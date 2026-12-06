/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import ArkLib.Interactive.Security.Composition.KnowledgeStateFunction

/-!
# Composing round-by-round knowledge bounds

This file cites no paper for this statement. Informally: let `V₁` be round-by-round knowledge
sound from `R_in` to `R_mid`, and every suffix verifier from `R_mid` to `R_out`. Then their
composition is round-by-round knowledge sound from `R_in` to `R_out`, and each challenge keeps
its stage's error. The proofs glue the two knowledge state functions with
`KnowledgeStateFunction.append` (`Composition/KnowledgeStateFunction.lean`).

## The results

* **Any role assignment.** `rbrKnowledgeSoundness_append_prefix` composes the security
  statements. Its seam relates the suffix input relation to the prefix output relation, for
  all inputs. `rbrKnowledgeSoundness_append_of_mid_prefix` is the case where the suffix
  input statement is a function `mid stmt tr₁` of the input and the prefix transcript. The
  forms without `_prefix` take node-indexed draws and errors. `rbrKnowledgeSoundness_append_view`
  takes draws that read only the verifier's view, choosing the suffix draw from the first
  stage's view.
* **Plain verifiers.** `Verifier.rbrKnowledgeSoundness_append_prefix` and
  `Verifier.rbrKnowledgeSoundness_append_of_pure_prefix` take the two verifiers' own theorems
  and require that every accepted prefix result be `mid stmt tr₁`. The forms without `_prefix`
  take node-indexed draws. `Verifier.validAcceptance_append` splits acceptance of the composed
  verifier into acceptance of each stage, with the ambient state at the seam.
* **Oracle verifiers.** There is no standalone oracle-verifier theorem.
  `OracleVerifier.validAcceptance_append` splits a composed acceptance into accepted prefix and
  suffix decisions on the routed oracle data, with the prefix's final ambient state as the
  suffix's initial one. A client combines it with the relation-level theorems.
-/

@[expose] public section

universe uA

namespace Interactive

open Interaction

open PFunctor FreeM Interaction.TwoParty.Lens OracleComp Oracle MeasureTheory
open scoped ENNReal

variable {P : PFunctor.{uA, 0}} (roles : PFunctor.Lens P rolePoly0)

namespace KnowledgeStateFunction

variable {roles} {StmtIn : Type}

section restrict

variable {protocol : FreeM P Unit} {WitIn : StmtIn → Type} {W : StmtIn → Generic.Transcript roles
    protocol
    → Type}
  {relIn : (stmt : StmtIn) → WitIn stmt → Prop} {validOutput : (stmt : StmtIn) → (tr :
      Generic.Transcript
    roles protocol) → W stmt
    tr → Prop}

/-- Conjoin a statement predicate to all states and to the extracted input relation.
The output obligation supplies the same predicate at every leaf cursor. -/
def condition (F : KnowledgeStateFunction roles protocol StmtIn W WitIn relIn
    validOutput)
    (gate : StmtIn → Prop)
    {validOutput' : (stmt : StmtIn) → (tr : Generic.Transcript roles protocol) → W stmt tr → Prop}
    (hout : ∀ stmt tr w, validOutput' stmt tr w → gate stmt ∧ validOutput stmt tr w) :
    KnowledgeStateFunction roles protocol StmtIn W WitIn (fun stmt w => gate stmt ∧ relIn
    stmt w)
      validOutput' where
  Witness := F.Witness
  toFun stmt {_} pathPrefix history w := gate stmt ∧ F.toFun stmt pathPrefix history w
  extractRoot := F.extractRoot
  extractStep := F.extractStep
  extractLeaf := F.extractLeaf
  emptyTranscript stmt w h := by
    obtain ⟨wit, he, hrel⟩ := F.emptyTranscript stmt w h.2
    exact ⟨wit, he, h.1, hrel⟩
  proverMove pathPrefix history stmt ho x w h := ⟨h.1, F.proverMove pathPrefix history stmt ho x w
    h.2⟩
  fullTranscript pathPrefix history stmt w h :=
    ⟨(hout stmt _ w h).1, F.fullTranscript pathPrefix history stmt w (hout stmt _ w h).2⟩

/-- Pull back statements and output witnesses, and map the extracted input witnesses. -/
def comap {StmtIn' : Type} {WitIn' : StmtIn' → Type} {W' : StmtIn' → Generic.Transcript roles
    protocol →
    Type}
    (f : StmtIn' → StmtIn) (F : KnowledgeStateFunction roles protocol StmtIn W WitIn
      relIn validOutput)
    (inputMap : ∀ stmt, WitIn (f stmt) → WitIn' stmt)
    (outputMap : ∀ stmt tr, W' stmt tr → W (f stmt) tr)
    {validOutput' : (stmt : StmtIn') → (tr : Generic.Transcript roles protocol) → W' stmt tr → Prop}
    (hout : ∀ stmt tr w, validOutput' stmt tr w →
      validOutput (f stmt) tr (outputMap stmt tr w)) :
    KnowledgeStateFunction roles protocol StmtIn' W' WitIn'
      (fun stmt w => ∃ v, relIn (f stmt) v ∧ inputMap stmt v = w) validOutput' where
  Witness stmt := F.Witness (f stmt)
  toFun stmt := F.toFun (f stmt)
  extractRoot stmt w := (F.extractRoot (f stmt) w).map (inputMap stmt)
  extractStep stmt := F.extractStep (f stmt)
  extractLeaf stmt pathPrefix history w := F.extractLeaf (f stmt) pathPrefix history
    (outputMap stmt _ w)
  emptyTranscript stmt w hw := by
    obtain ⟨wit, he, hrel⟩ := F.emptyTranscript (f stmt) w hw
    exact ⟨inputMap stmt wit, by rw [he, Option.map_some], wit, hrel, rfl⟩
  proverMove pathPrefix history stmt := F.proverMove pathPrefix history (f stmt)
  fullTranscript pathPrefix history stmt w h := F.fullTranscript pathPrefix history (f stmt) _
    (hout stmt _ w h)

end restrict

variable {P : PFunctor.{uA, 0}} {roles : PFunctor.Lens P rolePoly}

section restrictBounds

variable {protocol : FreeM P Unit} {WitIn : StmtIn → Type}
  {W : StmtIn → Generic.Transcript roles protocol → Type}
  {relIn : (stmt : StmtIn) → WitIn stmt → Prop}
  {validOutput : (stmt : StmtIn) → (tr : Generic.Transcript roles protocol) → W stmt tr → Prop}

/-- Conjoining a statement predicate does not enlarge the local bad-challenge event. -/
theorem BoundedAt.condition {F : KnowledgeStateFunction roles protocol StmtIn W WitIn
    relIn
    validOutput}
    {gate : StmtIn → Prop}
    {validOutput' : (stmt : StmtIn) → (tr : Generic.Transcript roles protocol) → W stmt tr → Prop}
    {hout : ∀ stmt tr w, validOutput' stmt tr w → gate stmt ∧ validOutput stmt tr w}
    {draw : PrefixDraw roles ProbComp protocol} {ε : PrefixError roles protocol} {stmt : StmtIn}
    (h : F.BoundedAt draw ε stmt) : (F.condition gate hout).BoundedAt draw ε stmt := by
  intro a next pathPrefix ho history
  refine le_trans (measure_mono ?_) (h a next pathPrefix ho history)
  rintro x ⟨w, hbad, hgood⟩
  exact ⟨w, fun h' => hbad ⟨hgood.1, h'⟩, hgood.2⟩

/-- Pulling back statements and witness maps keeps the original local bound. -/
theorem BoundedAt.comap {StmtIn' : Type} {WitIn' : StmtIn' → Type} {W' : StmtIn' →
    Generic.Transcript roles
    protocol → Type}
    {f : StmtIn' → StmtIn} {F : KnowledgeStateFunction roles protocol StmtIn W WitIn
      relIn validOutput}
    {inputMap : ∀ stmt, WitIn (f stmt) → WitIn' stmt}
    {outputMap : ∀ stmt tr, W' stmt tr → W (f stmt) tr}
    {validOutput' : (stmt : StmtIn') → (tr : Generic.Transcript roles protocol) → W' stmt tr → Prop}
    {hout : ∀ stmt tr w, validOutput' stmt tr w →
      validOutput (f stmt) tr (outputMap stmt tr w)}
    {draw : PrefixDraw roles ProbComp protocol} {ε : PrefixError roles protocol} {stmt : StmtIn'}
    (h : F.BoundedAt draw ε (f stmt)) :
    (F.comap f inputMap outputMap hout).BoundedAt draw ε stmt := h

end restrictBounds

section security

variable {protocol₁ : FreeM P Unit} {protocol₂ : Path protocol₁ → FreeM P Unit}
  {Wmid : StmtIn → Generic.Transcript roles protocol₁ → Type}
  {W : StmtIn → Generic.Transcript roles (protocol₁.append protocol₂) → Type} {WitIn : StmtIn →
      Type}
  {relIn : (stmt : StmtIn) → WitIn stmt → Prop}
  {validMid : (stmt : StmtIn) → (tr : Generic.Transcript roles protocol₁) → Wmid stmt tr → Prop}
  {relMid : (tr₁ : Generic.Transcript roles protocol₁) → (stmt : StmtIn) → Wmid stmt tr₁ → Prop}
  {validOutput : (stmt : StmtIn) → (tr : Generic.Transcript roles (protocol₁.append protocol₂))
    → W stmt tr → Prop}

/-- The composite local bound uses prefix errors at prefix challenges and suffix errors at suffix
challenges. A true suffix root state must extract a valid prefix output witness at the seam. -/
theorem LocallyBounded.append
    {F₁ : KnowledgeStateFunction roles protocol₁ StmtIn Wmid WitIn relIn validMid}
    {F₂ : (tr₁ : Generic.Transcript roles protocol₁) → KnowledgeStateFunction roles (protocol₂
      tr₁.path)
      StmtIn (fun stmt tr₂ => W stmt (Generic.Transcript.append protocol₁ protocol₂ tr₁ tr₂))
        (fun stmt => Wmid stmt tr₁)
      (relMid tr₁) (fun stmt tr₂ w => validOutput stmt (Generic.Transcript.append protocol₁
        protocol₂ tr₁
        tr₂) w)}
    (seam : ∀ tr₁ stmt w, (F₂ tr₁).toFun stmt (.root _) ⟨⟩ w →
      ∃ wit, (F₂ tr₁).extractRoot stmt w = some wit ∧ validMid stmt tr₁ wit)
    {draw₁ : PrefixDraw roles ProbComp protocol₁}
    {draw₂ : (tr₁ : Generic.Transcript roles protocol₁) →
      PrefixDraw roles ProbComp (protocol₂ tr₁.path)}
    {ε₁ : PrefixError roles protocol₁}
    {ε₂ : (tr₁ : Generic.Transcript roles protocol₁) → PrefixError roles (protocol₂ tr₁.path)}
    (h₁ : F₁.LocallyBounded draw₁ ε₁)
    (h₂ : ∀ tr₁, (F₂ tr₁).LocallyBounded (draw₂ tr₁)
      (ε₂ tr₁)) :
    (append F₁ F₂ seam).LocallyBounded (combinePrefixDraw roles protocol₁ protocol₂ draw₁ draw₂)
      (combinePrefixDraw (m := fun _ => ℝ≥0∞) roles protocol₁ protocol₂ ε₁ ε₂) :=
  fun stmt => BoundedAt.append F₁ F₂ seam draw₁ draw₂ ε₁ ε₂ stmt (h₁ stmt)
    fun tr₁ => h₂ tr₁ stmt

/-- Local bounds indexed by challenge node compose: the composite is bounded by `combineDraw` of
the prefix errors `ε₁` and the suffix errors `ε₂`. This is `LocallyBounded.append` for draws and
errors that depend only on the challenge node. -/
theorem LocallyBoundedOfNodes.append
    {F₁ : KnowledgeStateFunction roles protocol₁ StmtIn Wmid WitIn relIn validMid}
    {F₂ : (tr₁ : Generic.Transcript roles protocol₁) → KnowledgeStateFunction roles (protocol₂
      tr₁.path)
      StmtIn (fun stmt tr₂ => W stmt (Generic.Transcript.append protocol₁ protocol₂ tr₁ tr₂))
        (fun stmt => Wmid stmt tr₁)
      (relMid tr₁) (fun stmt tr₂ w => validOutput stmt (Generic.Transcript.append protocol₁
        protocol₂ tr₁
        tr₂) w)}
    (seam : ∀ tr₁ stmt w, (F₂ tr₁).toFun stmt (.root _) ⟨⟩ w →
      ∃ wit, (F₂ tr₁).extractRoot stmt w = some wit ∧ validMid stmt tr₁ wit)
    {draw₁ : QueryImpl (challengeSpec roles protocol₁) ProbComp}
    {draw₂ : (path : Path protocol₁) → QueryImpl (challengeSpec roles (protocol₂ path)) ProbComp}
    {ε₁ : ChallengeNode roles protocol₁ → ℝ≥0∞} {ε₂ : (path : Path protocol₁) → ChallengeNode roles
      (protocol₂ path) → ℝ≥0∞}
    (h₁ : F₁.LocallyBoundedOfNodes draw₁ ε₁)
    (h₂ : ∀ tr₁, (F₂ tr₁).LocallyBoundedOfNodes (draw₂ tr₁.path)
      (ε₂ tr₁.path)) :
    (append F₁ F₂ seam).LocallyBoundedOfNodes ⟨combineDraw roles protocol₁ protocol₂ draw₁ fun
      path => draw₂ path⟩
      (combineDraw (m := fun _ => ℝ≥0∞) roles protocol₁ protocol₂ ε₁ ε₂) := by
  simpa only [combinePrefixDraw_ofNodes (draw₂ := fun path => draw₂ path),
    combinePrefixError_ofNodes] using
    (LocallyBounded.append seam h₁ h₂)

end security

end KnowledgeStateFunction

variable {P : PFunctor.{uA, 0}} (roles : PFunctor.Lens P rolePoly)

section security

variable {protocol₁ : FreeM P Unit} {protocol₂ : Path protocol₁ → FreeM P Unit} {StmtIn : Type}
    {WitIn : StmtIn → Type}
  {Wmid : StmtIn → Generic.Transcript roles protocol₁ → Type} {W : StmtIn → Generic.Transcript roles
    (protocol₁.append protocol₂) → Type}
  {relIn : (stmt : StmtIn) → WitIn stmt → Prop}
  {validMid : (stmt : StmtIn) → (tr : Generic.Transcript roles protocol₁) → Wmid stmt tr → Prop}
  {validOutput : (stmt : StmtIn) → (tr : Generic.Transcript roles (protocol₁.append protocol₂))
    → W stmt tr → Prop}
  {draw₁ : PrefixDraw roles ProbComp protocol₁}
  {draw₂ : (tr₁ : Generic.Transcript roles protocol₁) →
      PrefixDraw roles ProbComp (protocol₂ tr₁.path)}
  {ε₁ : PrefixError roles protocol₁}
  {ε₂ : (tr₁ : Generic.Transcript roles protocol₁) → PrefixError roles (protocol₂ tr₁.path)}

/-- Round-by-round knowledge soundness composes sequentially. The suffix is knowledge sound at
every prefix transcript for a transcript-dependent intermediate relation that implies a valid
prefix output. The composite error is the prefix error at prefix challenges and the suffix error at
suffix challenges, selecting the suffix family by the full first transcript. -/
theorem rbrKnowledgeSoundness_append_prefix
    {relMid : (tr₁ : Generic.Transcript roles protocol₁) → (stmt : StmtIn) → Wmid stmt tr₁ → Prop}
    (h₁ : rbrKnowledgeSoundness roles protocol₁ relIn validMid draw₁ ε₁)
    (h₂ : ∀ tr₁, rbrKnowledgeSoundness roles (protocol₂ tr₁.path)
      (relMid tr₁) (fun stmt tr₂ w => validOutput stmt (Generic.Transcript.append protocol₁
        protocol₂ tr₁
        tr₂) w)
      (draw₂ tr₁) (ε₂ tr₁))
    (glue : ∀ tr₁ stmt w, relMid tr₁ stmt w → validMid stmt tr₁ w) :
    rbrKnowledgeSoundness roles (protocol₁.append protocol₂) relIn validOutput
      (combinePrefixDraw roles protocol₁ protocol₂ draw₁ draw₂) (combinePrefixDraw
      (m := fun _ => ℝ≥0∞) roles protocol₁ protocol₂ ε₁ ε₂) := by
  obtain ⟨F₁, hF₁⟩ := h₁
  choose F₂ hF₂ using h₂
  exact ⟨KnowledgeStateFunction.append F₁ F₂
      (fun tr₁ stmt w h => by
        obtain ⟨wit, he, hrel⟩ := (F₂ tr₁).emptyTranscript stmt w h
        exact ⟨wit, he, glue tr₁ stmt wit hrel⟩),
    KnowledgeStateFunction.LocallyBounded.append _ hF₁ hF₂⟩

/-- Sequential composition through a deterministic intermediate statement. The suffix is knowledge
sound for its own statements; `mid` computes the suffix statement from the input statement and
the prefix transcript, and composite valid outputs are suffix valid outputs at that statement. -/
theorem rbrKnowledgeSoundness_append_of_mid_prefix {T : Generic.Transcript roles protocol₁ → Type}
    (mid :
    (stmt : StmtIn) →
    (tr : Generic.Transcript roles protocol₁) → T tr)
    {Wmid₂ : (tr₁ : Generic.Transcript roles protocol₁) → T tr₁ → Type}
    {W₂ : (tr₁ : Generic.Transcript roles protocol₁) → T tr₁ →
      Generic.Transcript roles (protocol₂ tr₁.path) → Type}
    {relMid : (tr₁ : Generic.Transcript roles protocol₁) → (t : T tr₁) → Wmid₂ tr₁ t → Prop}
    {validOutput₂ : (tr₁ : Generic.Transcript roles protocol₁) → (t : T tr₁) →
      (tr₂ : Generic.Transcript roles (protocol₂ tr₁.path)) → W₂ tr₁ t tr₂ → Prop}
    (h₁ : rbrKnowledgeSoundness roles protocol₁ relIn
      (fun stmt tr w => validMid stmt tr w) draw₁ ε₁)
    (h₂ : ∀ tr₁, rbrKnowledgeSoundness roles (protocol₂ tr₁.path) (relMid tr₁) (validOutput₂ tr₁)
      (draw₂ tr₁) (ε₂ tr₁))
    (midWitness : ∀ stmt tr₁, Wmid₂ tr₁ (mid stmt tr₁) → Wmid stmt tr₁)
    (outWitness : ∀ stmt tr₁ tr₂,
      W stmt (Generic.Transcript.append protocol₁ protocol₂ tr₁ tr₂) → W₂ tr₁ (mid stmt tr₁) tr₂)
    (glue : ∀ tr₁ stmt w, relMid tr₁ (mid stmt tr₁) w →
      validMid stmt tr₁ (midWitness stmt tr₁ w))
    (hout : ∀ stmt tr₁ tr₂ w, validOutput stmt (Generic.Transcript.append protocol₁ protocol₂ tr₁
      tr₂) w →
      validOutput₂ tr₁ (mid stmt tr₁) tr₂ (outWitness stmt tr₁ tr₂ w)) :
    rbrKnowledgeSoundness roles (protocol₁.append protocol₂) relIn validOutput
      (combinePrefixDraw roles protocol₁ protocol₂ draw₁ draw₂)
      (combinePrefixDraw (m := fun _ => ℝ≥0∞) roles protocol₁ protocol₂ ε₁ ε₂) := by
  apply rbrKnowledgeSoundness_append_prefix roles
    (relMid := fun tr stmt w => ∃ v, relMid tr (mid stmt tr) v ∧ midWitness stmt tr v = w) h₁
  · intro tr₁
    obtain ⟨F, hF⟩ := h₂ tr₁
    exact ⟨F.comap (fun stmt => mid stmt tr₁) (fun stmt => midWitness stmt tr₁)
        (fun stmt tr₂ => outWitness stmt tr₁ tr₂) (fun stmt tr₂ w => hout stmt tr₁ tr₂ w),
      fun stmt => hF (mid stmt tr₁)⟩
  · rintro tr₁ stmt w ⟨v, hv, rfl⟩
    exact glue tr₁ stmt v hv

/-- `rbrKnowledgeSoundness_append_prefix` for draws and errors indexed by challenge node: the
composite draw and error are `combineDraw` of the stage draws and errors. -/
theorem rbrKnowledgeSoundness_append {draw₁ : QueryImpl (challengeSpec roles protocol₁) ProbComp}
    {draw₂ : (path : Path protocol₁) → QueryImpl (challengeSpec roles (protocol₂ path)) ProbComp}
    {ε₁ : ChallengeNode roles protocol₁ → ℝ≥0∞}
    {ε₂ : (path : Path protocol₁) → ChallengeNode roles (protocol₂ path) → ℝ≥0∞}
    {relMid : (tr₁ : Generic.Transcript roles protocol₁) → (stmt : StmtIn) → Wmid stmt tr₁ → Prop}
    (h₁ : rbrKnowledgeSoundnessOfNodes roles protocol₁ relIn validMid draw₁ ε₁)
    (h₂ : ∀ tr₁, rbrKnowledgeSoundnessOfNodes roles (protocol₂ tr₁.path)
      (relMid tr₁) (fun stmt tr₂ w => validOutput stmt (Generic.Transcript.append protocol₁
        protocol₂ tr₁
        tr₂) w)
      (draw₂ tr₁.path) (ε₂ tr₁.path))
    (glue : ∀ tr₁ stmt w, relMid tr₁ stmt w → validMid stmt tr₁ w) :
    rbrKnowledgeSoundnessOfNodes roles (protocol₁.append protocol₂) relIn validOutput
      ⟨combineDraw roles protocol₁ protocol₂ draw₁ fun path => draw₂ path⟩
      (combineDraw (m := fun _ => ℝ≥0∞) roles protocol₁ protocol₂ ε₁ ε₂) := by
  simpa only [combinePrefixDraw_ofNodes (draw₂ := fun path => draw₂ path),
    combinePrefixError_ofNodes] using
    (rbrKnowledgeSoundness_append_prefix roles (draw₁ := PrefixDraw.ofNodes roles draw₁)
      (draw₂ := fun tr => PrefixDraw.ofNodes roles (draw₂ tr.path))
      (ε₁ := PrefixError.ofNodes roles ε₁)
      (ε₂ := fun tr => PrefixError.ofNodes roles (ε₂ tr.path)) h₁ h₂ glue)

/-- `rbrKnowledgeSoundness_append_of_mid_prefix` for draws and errors indexed by challenge node:
the composite draw and error are `combineDraw` of the stage draws and errors. -/
theorem rbrKnowledgeSoundness_append_of_mid {draw₁ : QueryImpl (challengeSpec roles protocol₁)
    ProbComp}
    {draw₂ : (path : Path protocol₁) → QueryImpl (challengeSpec roles (protocol₂ path)) ProbComp}
    {ε₁ : ChallengeNode roles protocol₁ → ℝ≥0∞}
    {ε₂ : (path : Path protocol₁) → ChallengeNode roles (protocol₂ path) → ℝ≥0∞} {T :
      Generic.Transcript
      roles protocol₁ → Type} (mid :
    (stmt : StmtIn) →
    (tr : Generic.Transcript roles protocol₁) → T tr)
    {Wmid₂ : (tr₁ : Generic.Transcript roles protocol₁) → T tr₁ → Type}
    {W₂ : (tr₁ : Generic.Transcript roles protocol₁) → T tr₁ →
      Generic.Transcript roles (protocol₂ tr₁.path) → Type}
    {relMid : (tr₁ : Generic.Transcript roles protocol₁) → (t : T tr₁) → Wmid₂ tr₁ t → Prop}
    {validOutput₂ : (tr₁ : Generic.Transcript roles protocol₁) → (t : T tr₁) →
      (tr₂ : Generic.Transcript roles (protocol₂ tr₁.path)) → W₂ tr₁ t tr₂ → Prop}
    (h₁ : rbrKnowledgeSoundnessOfNodes roles protocol₁ relIn
      (fun stmt tr w => validMid stmt tr w) draw₁ ε₁)
    (h₂ : ∀ tr₁, rbrKnowledgeSoundnessOfNodes roles (protocol₂ tr₁.path) (relMid tr₁)
      (validOutput₂ tr₁) (draw₂ tr₁.path) (ε₂ tr₁.path))
    (midWitness : ∀ stmt tr₁, Wmid₂ tr₁ (mid stmt tr₁) → Wmid stmt tr₁)
    (outWitness : ∀ stmt tr₁ tr₂,
      W stmt (Generic.Transcript.append protocol₁ protocol₂ tr₁ tr₂) → W₂ tr₁ (mid stmt tr₁) tr₂)
    (glue : ∀ tr₁ stmt w, relMid tr₁ (mid stmt tr₁) w →
      validMid stmt tr₁ (midWitness stmt tr₁ w))
    (hout : ∀ stmt tr₁ tr₂ w, validOutput stmt (Generic.Transcript.append protocol₁ protocol₂ tr₁
      tr₂) w →
      validOutput₂ tr₁ (mid stmt tr₁) tr₂ (outWitness stmt tr₁ tr₂ w)) :
    rbrKnowledgeSoundnessOfNodes roles (protocol₁.append protocol₂) relIn validOutput
      ⟨combineDraw roles protocol₁ protocol₂ draw₁ fun path => draw₂ path⟩
      (combineDraw (m := fun _ => ℝ≥0∞) roles protocol₁ protocol₂ ε₁ ε₂) := by
  simpa only [combinePrefixDraw_ofNodes (draw₂ := fun path => draw₂ path),
    combinePrefixError_ofNodes] using
    (rbrKnowledgeSoundness_append_of_mid_prefix roles (draw₁ := PrefixDraw.ofNodes roles draw₁)
      (draw₂ := fun tr => PrefixDraw.ofNodes roles (draw₂ tr.path))
      (ε₁ := PrefixError.ofNodes roles ε₁)
      (ε₂ := fun tr => PrefixError.ofNodes roles (ε₂ tr.path)) mid h₁ h₂
      midWitness outWitness glue hout)

end security

section view

variable {protocol₁ : OracleProtocol} {protocol₂ : Path protocol₁ → OracleProtocol} {StmtIn : Type}
  {WitIn : StmtIn → Type} {Wmid : StmtIn → Generic.Transcript oracleRoles protocol₁ → Type}
  {W : StmtIn → Generic.Transcript oracleRoles (protocol₁.append protocol₂) → Type}
  {relIn : (stmt : StmtIn) → WitIn stmt → Prop}
  {validMid : (stmt : StmtIn) → (tr : Generic.Transcript oracleRoles protocol₁) → Wmid stmt tr →
      Prop}
  {validOutput : (stmt : StmtIn) → (tr : Generic.Transcript oracleRoles (protocol₁.append
      protocol₂))
    → W stmt tr → Prop}

/-- Round-by-round knowledge soundness composes for oracle protocols whose challenges read only
the verifier's view. The prefix draw reads the view of each prefix, and the suffix draw is chosen
from the shape path and the first stage's view (`combineViewPrefixDraw`). The errors, the state
functions and the seam keep the full prefix, oracle messages included. -/
theorem rbrKnowledgeSoundness_append_view
    {relMid : (tr₁ : Generic.Transcript oracleRoles protocol₁) → (stmt : StmtIn) → Wmid stmt tr₁ →
      Prop}
    {draw₁ : PrefixDraw viewRoles ProbComp protocol₁}
    {draw₂ : (path : Path protocol₁) → View protocol₁ path → PrefixDraw viewRoles ProbComp
      (protocol₂ path)}
    {ε₁ : PrefixError oracleRoles protocol₁}
    {ε₂ : (tr₁ : Generic.Transcript oracleRoles protocol₁) → PrefixError oracleRoles (protocol₂
      tr₁.path)}
    (h₁ : rbrKnowledgeSoundness oracleRoles protocol₁ relIn validMid
      (PrefixDraw.ofView draw₁) ε₁)
    (h₂ : ∀ tr₁, rbrKnowledgeSoundness oracleRoles (protocol₂ tr₁.path)
      (relMid tr₁) (fun stmt tr₂ w => validOutput stmt (Generic.Transcript.append protocol₁
        protocol₂ tr₁
        tr₂) w)
      (PrefixDraw.ofView (draw₂ tr₁.path (toView protocol₁ tr₁))) (ε₂ tr₁))
    (glue : ∀ tr₁ stmt w, relMid tr₁ stmt w → validMid stmt tr₁ w) :
    rbrKnowledgeSoundness oracleRoles (protocol₁.append protocol₂) relIn validOutput
      (PrefixDraw.ofView (combineViewPrefixDraw protocol₁ protocol₂ draw₁ draw₂))
      (combinePrefixDraw (m := fun _ => ℝ≥0∞) oracleRoles protocol₁ protocol₂ ε₁ ε₂) := by
  rw [ofView_combineViewPrefixDraw]
  exact rbrKnowledgeSoundness_append_prefix oracleRoles h₁ h₂ glue

end view

/-- Suppose `V₁.append V₂` accepts an appended transcript with an output in `outputLanguage`. Then
`V₁`'s decision accepts with some intermediate statement `mid` from some start state. From the
ambient state that `V₁`'s decision left, `V₂`'s decision accepts `mid` with an output in
`outputLanguage`. -/
theorem Verifier.validAcceptance_append {ι σ : Type} {StmtIn : Type}
    {ambient : OracleSpec ι} {protocol₁ : Protocol} {protocol₂ : Path protocol₁ → Protocol}
    {StmtOut : Path protocol₁ → Type} {U : (path : Path protocol₁) → Path (protocol₂ path) → Type}
    (V₁ : Verifier ambient protocol₁ StmtIn StmtOut)
    (V₂ : (path : Path protocol₁) → Verifier ambient (protocol₂ path) (StmtOut path) (U path))
    (impl : QueryImpl ambient (StateT σ ProbComp)) (stmt : StmtIn)
    (tr₁ : Generic.Transcript plainRoles protocol₁)
    (tr₂ : Generic.Transcript plainRoles (protocol₂ tr₁.path))
    (outputLanguage : Set (splitFamily U (Generic.Transcript.path (Generic.Transcript.append
      protocol₁
      protocol₂ tr₁ tr₂))))
    (h : (V₁.append V₂).validAcceptance impl stmt
      (Generic.Transcript.append protocol₁ protocol₂ tr₁ tr₂) outputLanguage) :
    ∃ state mid between out final original,
      (some mid, between) ∈ support ((simulateQ impl
        (V₁.decide stmt tr₁.path (toPlainView protocol₁ tr₁)).run).run state) ∧
      (some out, final) ∈ support ((simulateQ impl
        ((V₂ tr₁.path).decide mid
          tr₂.path (toPlainView _ tr₂)).run).run between) ∧
      HEq out original ∧ original ∈ outputLanguage := by
  obtain ⟨state, out, final, hr, ho⟩ := (Verifier.validAcceptance_iff_support ..).mp h
  obtain ⟨mid, between, hp, hs⟩ := V₁.support_append V₂ impl stmt _ _ state final out hr
  let pred := fun z : (ps : (path₁ : Path protocol₁) × Path (protocol₂ path₁)) ×
      TranscriptAt plainRoles protocol₁ ps.1 × TranscriptAt plainRoles (protocol₂ ps.1) ps.2 =>
    ∃ state mid between out final original,
      (some mid, between) ∈ support
        ((simulateQ impl (V₁.decide stmt z.1.1 z.2.1).run).run state) ∧
      (some out, final) ∈ support
        ((simulateQ impl ((V₂ z.1.1).decide mid z.1.2 z.2.2).run).run between) ∧
      HEq out original ∧ original ∈ outputLanguage
  have hp' : pred ⟨_, PlainView.split protocol₁ protocol₂ _
      (toPlainView _ (Generic.Transcript.append protocol₁ protocol₂ tr₁ tr₂))⟩ :=
    ⟨state, mid, between, out, final, out, hp, hs, HEq.rfl, ho⟩
  have he := TranscriptAt.split_pair plainRoles protocol₁ protocol₂ _
    (toPlainView _ (Generic.Transcript.append protocol₁ protocol₂ tr₁ tr₂))
  dsimp only [toPlainView] at he
  rw [Generic.Transcript.split_append] at he
  exact (congrArg pred he).mp hp'

/-- `V₁.append V₂` is round-by-round knowledge sound when `V₁` and every `V₂` are, and every
supported accepted result of `V₁`'s decision is the intermediate statement `mid stmt tr₁`. The
prefix decision may make ambient queries. The suffix hypothesis concerns only the suffix verifier
and its own output relation. -/
theorem Verifier.rbrKnowledgeSoundness_append_prefix {ι σ : Type} [Nonempty σ] {StmtIn : Type}
    {ambient : OracleSpec ι}
    {protocol₁ : Protocol} {protocol₂ : Path protocol₁ → Protocol}
    {StmtOut : Path protocol₁ → Type} {U : (path : Path protocol₁) → Path (protocol₂ path) → Type}
    {WitIn : StmtIn → Type} {Wmid : StmtIn → Generic.Transcript plainRoles protocol₁ → Type}
    {WitIn₂ : (tr₁ : Generic.Transcript plainRoles protocol₁) →
      StmtOut tr₁.path → Type}
    {W : StmtIn → Generic.Transcript plainRoles (protocol₁.append protocol₂) → Type}
    {W₂ : (tr₁ : Generic.Transcript plainRoles protocol₁) → StmtOut tr₁.path →
      Generic.Transcript plainRoles (protocol₂ tr₁.path) → Type}
    (V₁ : Verifier ambient protocol₁ StmtIn StmtOut) (V₂ : (path : Path protocol₁)
      → Verifier ambient (protocol₂ path) (StmtOut path) (U path))
    (impl : QueryImpl ambient (StateT σ ProbComp))
    {relIn : (stmt : StmtIn) → WitIn stmt → Prop}
    {relOut₁ : (stmt : StmtIn) → (tr : Generic.Transcript plainRoles protocol₁) → StmtOut tr.path
    → Wmid stmt tr → Prop}
    {relMid : (tr₁ : Generic.Transcript plainRoles protocol₁) → (t : StmtOut tr₁.path) → WitIn₂ tr₁
      t →
      Prop}
    {relOut₂ : (tr₁ : Generic.Transcript plainRoles protocol₁) → (t : StmtOut tr₁.path) →
      (tr₂ : Generic.Transcript plainRoles (protocol₂ tr₁.path)) →
      U tr₁.path tr₂.path → W₂ tr₁ t tr₂ → Prop}
    {relOut : (stmt : StmtIn) → (tr : Generic.Transcript plainRoles (protocol₁.append protocol₂)) →
      splitFamily U tr.path → W stmt tr → Prop}
    {draw₁ : PrefixDraw plainRoles ProbComp protocol₁}
    {draw₂ : (tr₁ : Generic.Transcript plainRoles protocol₁) →
      PrefixDraw plainRoles ProbComp (protocol₂ tr₁.path)}
    {ε₁ : PrefixError plainRoles protocol₁}
    {ε₂ : (tr₁ : Generic.Transcript plainRoles protocol₁) →
      PrefixError plainRoles (protocol₂ tr₁.path)}
    (mid : (stmt : StmtIn) → (tr₁ : Generic.Transcript plainRoles protocol₁) → StmtOut tr₁.path)
    (accepted : ∀ stmt tr state t final,
      (some t, final) ∈ support ((simulateQ impl
        (V₁.decide stmt (Generic.Transcript.path tr) (toPlainView protocol₁ tr)).run).run state) →
      t = mid stmt tr)
    (midWitness : ∀ stmt tr₁, WitIn₂ tr₁ (mid stmt tr₁) → Wmid stmt tr₁)
    (outWitness : ∀ stmt tr₁ tr₂,
      W stmt (Generic.Transcript.append protocol₁ protocol₂ tr₁ tr₂) → W₂ tr₁ (mid stmt tr₁) tr₂)
    (h₁ : Verifier.rbrKnowledgeSoundness V₁ impl relIn relOut₁ draw₁ ε₁)
    (h₂ : ∀ tr₁, Verifier.rbrKnowledgeSoundness
      (V₂ tr₁.path) impl (relMid tr₁) (relOut₂ tr₁) (draw₂ tr₁)
      (ε₂ tr₁))
    (glue : ∀ stmt tr₁ w, relMid tr₁ (mid stmt tr₁) w →
      relOut₁ stmt tr₁ (mid stmt tr₁) (midWitness stmt tr₁ w))
    (hout : ∀ stmt tr₁ tr₂ out original w, HEq out original →
      relOut stmt (Generic.Transcript.append protocol₁ protocol₂ tr₁ tr₂) original w →
      relOut₂ tr₁ (mid stmt tr₁) tr₂ out (outWitness stmt tr₁ tr₂ w)) :
    Verifier.rbrKnowledgeSoundness (V₁.append V₂) impl relIn relOut
      (combinePrefixDraw plainRoles protocol₁ protocol₂ draw₁ draw₂)
      (combinePrefixDraw (m := fun _ => ℝ≥0∞) plainRoles protocol₁ protocol₂ ε₁ ε₂) := by
  let valid := fun stmt tr w =>
    (V₁.append V₂).validAcceptance impl stmt tr {out | relOut stmt tr out w}
  let gate := fun tr₁ stmt => V₁.validAcceptance impl stmt tr₁ {t | t = mid stmt tr₁}
  have decompose : ∀ stmt tr₁ tr₂ w,
      valid stmt (Generic.Transcript.append protocol₁ protocol₂ tr₁ tr₂) w → gate tr₁ stmt ∧
      (V₂ tr₁.path).validAcceptance impl
        (mid stmt tr₁) tr₂
        {out | relOut₂ tr₁ (mid stmt tr₁) tr₂ out (outWitness stmt tr₁ tr₂ w)} := by
    intro stmt tr₁ tr₂ w h
    obtain ⟨state, t, between, out, final, original, hp, hs, he, ho⟩ :=
      V₁.validAcceptance_append V₂ impl stmt tr₁ tr₂ _ h
    obtain rfl := accepted stmt tr₁ state t between hp
    exact ⟨(Verifier.validAcceptance_iff_support ..).mpr ⟨state, _, between, hp, rfl⟩,
      (Verifier.validAcceptance_iff_support ..).mpr
        ⟨between, out, final, hs, hout stmt tr₁ tr₂ out original w he ho⟩⟩
  apply Interactive.rbrKnowledgeSoundness_append_prefix plainRoles h₁
    (relMid := fun tr₁ stmt w => gate tr₁ stmt ∧
      ∃ v, relMid tr₁ (mid stmt tr₁) v ∧ midWitness stmt tr₁ v = w)
  · intro tr₁
    obtain ⟨F, hF⟩ := h₂ tr₁
    let G := F.comap (fun stmt => mid stmt tr₁) (fun stmt => midWitness stmt tr₁)
      (fun stmt tr₂ => outWitness stmt tr₁ tr₂)
      (fun stmt tr₂ w h => (decompose stmt tr₁ tr₂ w h).2)
    exact ⟨G.condition (gate tr₁) (fun stmt tr₂ w h => ⟨(decompose stmt tr₁ tr₂ w h).1, h⟩),
      fun stmt => KnowledgeStateFunction.BoundedAt.condition (hF (mid stmt tr₁))⟩
  · rintro tr₁ stmt w ⟨hg, v, hv, rfl⟩
    obtain ⟨state, t, final, hp, ht⟩ := (Verifier.validAcceptance_iff_support ..).mp hg
    exact (Verifier.validAcceptance_iff_support ..).mpr
      ⟨state, t, final, hp, ht.symm ▸ glue stmt tr₁ v hv⟩

/-- `V₁.append V₂` is round-by-round knowledge sound when `V₁` and every `V₂` are, and `V₁`'s
decision returns the intermediate statement `mid stmt tr₁` without effects. -/
theorem Verifier.rbrKnowledgeSoundness_append_of_pure_prefix {ι σ : Type} [Nonempty σ]
    {StmtIn : Type} {ambient : OracleSpec ι}
    {protocol₁ : Protocol} {protocol₂ : Path protocol₁ → Protocol}
    {StmtOut : Path protocol₁ → Type} {U : (path : Path protocol₁) → Path (protocol₂ path) → Type}
    {WitIn : StmtIn → Type} {Wmid : StmtIn → Generic.Transcript plainRoles protocol₁ → Type}
    {WitIn₂ : (tr₁ : Generic.Transcript plainRoles protocol₁) →
      StmtOut tr₁.path → Type}
    {W : StmtIn → Generic.Transcript plainRoles (protocol₁.append protocol₂) → Type}
    {W₂ : (tr₁ : Generic.Transcript plainRoles protocol₁) → StmtOut tr₁.path →
      Generic.Transcript plainRoles (protocol₂ tr₁.path) → Type}
    (V₁ : Verifier ambient protocol₁ StmtIn StmtOut) (V₂ : (path : Path protocol₁)
      → Verifier ambient (protocol₂ path) (StmtOut path) (U path))
    (impl : QueryImpl ambient (StateT σ ProbComp))
    {relIn : (stmt : StmtIn) → WitIn stmt → Prop}
    {relOut₁ : (stmt : StmtIn) → (tr : Generic.Transcript plainRoles protocol₁) → StmtOut tr.path
    → Wmid stmt tr → Prop}
    {relMid : (tr₁ : Generic.Transcript plainRoles protocol₁) → (t : StmtOut tr₁.path) → WitIn₂ tr₁
      t →
      Prop}
    {relOut₂ : (tr₁ : Generic.Transcript plainRoles protocol₁) → (t : StmtOut tr₁.path) →
      (tr₂ : Generic.Transcript plainRoles (protocol₂ tr₁.path)) →
      U tr₁.path tr₂.path → W₂ tr₁ t tr₂ → Prop}
    {relOut : (stmt : StmtIn) → (tr : Generic.Transcript plainRoles (protocol₁.append protocol₂)) →
      splitFamily U tr.path → W stmt tr → Prop}
    {draw₁ : PrefixDraw plainRoles ProbComp protocol₁}
    {draw₂ : (tr₁ : Generic.Transcript plainRoles protocol₁) →
      PrefixDraw plainRoles ProbComp (protocol₂ tr₁.path)}
    {ε₁ : PrefixError plainRoles protocol₁}
    {ε₂ : (tr₁ : Generic.Transcript plainRoles protocol₁) →
      PrefixError plainRoles (protocol₂ tr₁.path)}
    (mid : (stmt : StmtIn) → (tr₁ : Generic.Transcript plainRoles protocol₁) → StmtOut tr₁.path)
    (decision : ∀ stmt tr, V₁.decide stmt (Generic.Transcript.path tr)
      (toPlainView protocol₁ tr) = pure (mid stmt tr))
    (midWitness : ∀ stmt tr₁, WitIn₂ tr₁ (mid stmt tr₁) → Wmid stmt tr₁)
    (outWitness : ∀ stmt tr₁ tr₂,
      W stmt (Generic.Transcript.append protocol₁ protocol₂ tr₁ tr₂) → W₂ tr₁ (mid stmt tr₁) tr₂)
    (h₁ : Verifier.rbrKnowledgeSoundness V₁ impl relIn relOut₁ draw₁ ε₁)
    (h₂ : ∀ tr₁, Verifier.rbrKnowledgeSoundness
      (V₂ tr₁.path) impl (relMid tr₁) (relOut₂ tr₁) (draw₂ tr₁)
      (ε₂ tr₁))
    (glue : ∀ stmt tr₁ w, relMid tr₁ (mid stmt tr₁) w →
      relOut₁ stmt tr₁ (mid stmt tr₁) (midWitness stmt tr₁ w))
    (hout : ∀ stmt tr₁ tr₂ out original w, HEq out original →
      relOut stmt (Generic.Transcript.append protocol₁ protocol₂ tr₁ tr₂) original w →
      relOut₂ tr₁ (mid stmt tr₁) tr₂ out (outWitness stmt tr₁ tr₂ w)) :
    Verifier.rbrKnowledgeSoundness (V₁.append V₂) impl relIn relOut
      (combinePrefixDraw plainRoles protocol₁ protocol₂ draw₁ draw₂)
      (combinePrefixDraw (m := fun _ => ℝ≥0∞) plainRoles protocol₁ protocol₂ ε₁ ε₂) := by
  apply Verifier.rbrKnowledgeSoundness_append_prefix V₁ V₂ impl mid _ midWitness outWitness
    h₁ h₂ glue hout
  intro stmt tr state t final h
  rw [decision] at h
  simp only [OptionT.run_pure, simulateQ_pure, StateT.run_pure, _root_.support_pure,
    Set.mem_singleton_iff,
    Prod.mk.injEq, Option.some.injEq] at h
  exact h.1

/-- `Verifier.rbrKnowledgeSoundness_append_prefix` for draws and errors indexed by challenge
node: the composite draw and error are `combineDraw` of the stage draws and errors. -/
theorem Verifier.rbrKnowledgeSoundness_append {ι σ : Type} [Nonempty σ] {StmtIn : Type}
    {ambient : OracleSpec ι}
    {protocol₁ : Protocol} {protocol₂ : Path protocol₁ → Protocol}
    {StmtOut : Path protocol₁ → Type} {U : (path : Path protocol₁) → Path (protocol₂ path) → Type}
    {WitIn : StmtIn → Type} {Wmid : StmtIn → Generic.Transcript plainRoles protocol₁ → Type}
    {WitIn₂ : (tr₁ : Generic.Transcript plainRoles protocol₁) →
      StmtOut tr₁.path → Type}
    {W : StmtIn → Generic.Transcript plainRoles (protocol₁.append protocol₂) → Type}
    {W₂ : (tr₁ : Generic.Transcript plainRoles protocol₁) → StmtOut tr₁.path →
      Generic.Transcript plainRoles (protocol₂ tr₁.path) → Type}
    (V₁ : Verifier ambient protocol₁ StmtIn StmtOut) (V₂ : (path : Path protocol₁)
      → Verifier ambient (protocol₂ path) (StmtOut path) (U path))
    (impl : QueryImpl ambient (StateT σ ProbComp))
    {relIn : (stmt : StmtIn) → WitIn stmt → Prop}
    {relOut₁ : (stmt : StmtIn) → (tr : Generic.Transcript plainRoles protocol₁) → StmtOut tr.path
    → Wmid stmt tr → Prop}
    {relMid : (tr₁ : Generic.Transcript plainRoles protocol₁) → (t : StmtOut tr₁.path) → WitIn₂ tr₁
      t →
      Prop}
    {relOut₂ : (tr₁ : Generic.Transcript plainRoles protocol₁) → (t : StmtOut tr₁.path) →
      (tr₂ : Generic.Transcript plainRoles (protocol₂ tr₁.path)) →
      U tr₁.path tr₂.path → W₂ tr₁ t tr₂ → Prop}
    {relOut : (stmt : StmtIn) → (tr : Generic.Transcript plainRoles (protocol₁.append protocol₂)) →
      splitFamily U tr.path → W stmt tr → Prop}
    {draw₁ : QueryImpl (challengeSpec plainRoles protocol₁) ProbComp}
    {draw₂ : (path : Path protocol₁) → QueryImpl (challengeSpec plainRoles (protocol₂ path))
      ProbComp}
    {ε₁ : ChallengeNode plainRoles protocol₁ → ℝ≥0∞}
    {ε₂ : (path : Path protocol₁) → ChallengeNode plainRoles (protocol₂ path) → ℝ≥0∞}
    (mid : (stmt : StmtIn) → (tr₁ : Generic.Transcript plainRoles protocol₁) → StmtOut tr₁.path)
    (accepted : ∀ stmt tr state t final,
      (some t, final) ∈ support ((simulateQ impl
        (V₁.decide stmt (Generic.Transcript.path tr) (toPlainView protocol₁ tr)).run).run state) →
      t = mid stmt tr)
    (midWitness : ∀ stmt tr₁, WitIn₂ tr₁ (mid stmt tr₁) → Wmid stmt tr₁)
    (outWitness : ∀ stmt tr₁ tr₂,
      W stmt (Generic.Transcript.append protocol₁ protocol₂ tr₁ tr₂) → W₂ tr₁ (mid stmt tr₁) tr₂)
    (h₁ : Verifier.rbrKnowledgeSoundnessOfNodes V₁
    impl relIn relOut₁ draw₁ ε₁)
    (h₂ : ∀ tr₁, Verifier.rbrKnowledgeSoundnessOfNodes
      (V₂ tr₁.path) impl (relMid tr₁) (relOut₂ tr₁) (draw₂ tr₁.path)
      (ε₂ tr₁.path))
    (glue : ∀ stmt tr₁ w, relMid tr₁ (mid stmt tr₁) w →
      relOut₁ stmt tr₁ (mid stmt tr₁) (midWitness stmt tr₁ w))
    (hout : ∀ stmt tr₁ tr₂ out original w, HEq out original →
      relOut stmt (Generic.Transcript.append protocol₁ protocol₂ tr₁ tr₂) original w →
      relOut₂ tr₁ (mid stmt tr₁) tr₂ out (outWitness stmt tr₁ tr₂ w)) :
    Verifier.rbrKnowledgeSoundnessOfNodes (V₁.append V₂)
    impl relIn relOut
      ⟨combineDraw plainRoles protocol₁ protocol₂ draw₁ fun path => draw₂ path⟩
      (combineDraw (m := fun _ => ℝ≥0∞) plainRoles protocol₁ protocol₂ ε₁ ε₂) := by
  simpa only [combinePrefixDraw_ofNodes (draw₂ := fun path => draw₂ path),
    combinePrefixError_ofNodes] using
    (Verifier.rbrKnowledgeSoundness_append_prefix (draw₁ := PrefixDraw.ofNodes plainRoles draw₁)
      (draw₂ := fun tr => PrefixDraw.ofNodes plainRoles (draw₂ tr.path))
      (ε₁ := PrefixError.ofNodes plainRoles ε₁)
      (ε₂ := fun tr => PrefixError.ofNodes plainRoles (ε₂ tr.path))
      V₁ V₂ impl mid accepted midWitness outWitness h₁ h₂ glue hout)

/-- `Verifier.rbrKnowledgeSoundness_append_of_pure_prefix` for draws and errors indexed by
challenge node: the composite draw and error are `combineDraw` of the stage draws and errors. -/
theorem Verifier.rbrKnowledgeSoundness_append_of_pure {ι σ : Type} [Nonempty σ] {StmtIn : Type}
    {ambient : OracleSpec ι}
    {protocol₁ : Protocol} {protocol₂ : Path protocol₁ → Protocol}
    {StmtOut : Path protocol₁ → Type} {U : (path : Path protocol₁) → Path (protocol₂ path) → Type}
    {WitIn : StmtIn → Type} {Wmid : StmtIn → Generic.Transcript plainRoles protocol₁ → Type}
    {WitIn₂ : (tr₁ : Generic.Transcript plainRoles protocol₁) →
      StmtOut tr₁.path → Type}
    {W : StmtIn → Generic.Transcript plainRoles (protocol₁.append protocol₂) → Type}
    {W₂ : (tr₁ : Generic.Transcript plainRoles protocol₁) → StmtOut tr₁.path →
      Generic.Transcript plainRoles (protocol₂ tr₁.path) → Type}
    (V₁ : Verifier ambient protocol₁ StmtIn StmtOut) (V₂ : (path : Path protocol₁)
      → Verifier ambient (protocol₂ path) (StmtOut path) (U path))
    (impl : QueryImpl ambient (StateT σ ProbComp))
    {relIn : (stmt : StmtIn) → WitIn stmt → Prop}
    {relOut₁ : (stmt : StmtIn) → (tr : Generic.Transcript plainRoles protocol₁) → StmtOut tr.path
    → Wmid stmt tr → Prop}
    {relMid : (tr₁ : Generic.Transcript plainRoles protocol₁) → (t : StmtOut tr₁.path) → WitIn₂ tr₁
      t →
      Prop}
    {relOut₂ : (tr₁ : Generic.Transcript plainRoles protocol₁) → (t : StmtOut tr₁.path) →
      (tr₂ : Generic.Transcript plainRoles (protocol₂ tr₁.path)) →
      U tr₁.path tr₂.path → W₂ tr₁ t tr₂ → Prop}
    {relOut : (stmt : StmtIn) → (tr : Generic.Transcript plainRoles (protocol₁.append protocol₂)) →
      splitFamily U tr.path → W stmt tr → Prop}
    {draw₁ : QueryImpl (challengeSpec plainRoles protocol₁) ProbComp}
    {draw₂ : (path : Path protocol₁) → QueryImpl (challengeSpec plainRoles (protocol₂ path))
      ProbComp}
    {ε₁ : ChallengeNode plainRoles protocol₁ → ℝ≥0∞}
    {ε₂ : (path : Path protocol₁) → ChallengeNode plainRoles (protocol₂ path) → ℝ≥0∞}
    (mid : (stmt : StmtIn) → (tr₁ : Generic.Transcript plainRoles protocol₁) → StmtOut tr₁.path)
    (decision : ∀ stmt tr, V₁.decide stmt (Generic.Transcript.path tr)
      (toPlainView protocol₁ tr) = pure (mid stmt tr))
    (midWitness : ∀ stmt tr₁, WitIn₂ tr₁ (mid stmt tr₁) → Wmid stmt tr₁)
    (outWitness : ∀ stmt tr₁ tr₂,
      W stmt (Generic.Transcript.append protocol₁ protocol₂ tr₁ tr₂) → W₂ tr₁ (mid stmt tr₁) tr₂)
    (h₁ : Verifier.rbrKnowledgeSoundnessOfNodes V₁
    impl relIn relOut₁ draw₁ ε₁)
    (h₂ : ∀ tr₁, Verifier.rbrKnowledgeSoundnessOfNodes
      (V₂ tr₁.path) impl (relMid tr₁) (relOut₂ tr₁) (draw₂ tr₁.path)
      (ε₂ tr₁.path))
    (glue : ∀ stmt tr₁ w, relMid tr₁ (mid stmt tr₁) w →
      relOut₁ stmt tr₁ (mid stmt tr₁) (midWitness stmt tr₁ w))
    (hout : ∀ stmt tr₁ tr₂ out original w, HEq out original →
      relOut stmt (Generic.Transcript.append protocol₁ protocol₂ tr₁ tr₂) original w →
      relOut₂ tr₁ (mid stmt tr₁) tr₂ out (outWitness stmt tr₁ tr₂ w)) :
    Verifier.rbrKnowledgeSoundnessOfNodes (V₁.append V₂)
    impl relIn relOut
      ⟨combineDraw plainRoles protocol₁ protocol₂ draw₁ fun path => draw₂ path⟩
      (combineDraw (m := fun _ => ℝ≥0∞) plainRoles protocol₁ protocol₂ ε₁ ε₂) := by
  simpa only [combinePrefixDraw_ofNodes (draw₂ := fun path => draw₂ path),
    combinePrefixError_ofNodes] using
    (Verifier.rbrKnowledgeSoundness_append_of_pure_prefix
    (draw₁ := PrefixDraw.ofNodes plainRoles draw₁)
      (draw₂ := fun tr => PrefixDraw.ofNodes plainRoles (draw₂ tr.path))
      (ε₁ := PrefixError.ofNodes plainRoles ε₁)
      (ε₂ := fun tr => PrefixError.ofNodes plainRoles (ε₂ tr.path))
      V₁ V₂ impl mid decision midWitness outWitness h₁ h₂ glue hout)

/-- Suppose `V₁.append V₂ compatible` accepts a transcript with an output in `outputLanguage`. Then
`V₁`'s decision accepts the routed prefix data with some intermediate statement `mid`. From the
ambient state that `V₁`'s decision left, `V₂`'s decision accepts `mid` and the routed suffix data
with an output in `outputLanguage`. -/
theorem OracleVerifier.validAcceptance_append {ι σ : Type} {StmtIn : Type}
    {ambient : OracleSpec ι} {protocol₁ : OracleProtocol} {protocol₂ : Path protocol₁ →
      OracleProtocol}
    {StmtOut : Path protocol₁ → Type} {U : (path : Path protocol₁) → Path (protocol₂ path) → Type}
    {inputOracles : OracleBundle}
    {middle : Path protocol₁ → OracleBundle}
    {outputOracles : (path₁ : Path protocol₁) → Path (protocol₂ path₁) → OracleBundle}
    (V₁ : OracleVerifier ambient protocol₁ StmtIn StmtOut inputOracles middle)
    (V₂ : (path : Path protocol₁) → OracleVerifier ambient (protocol₂ path) (StmtOut path) (U path)
      (middle path) (outputOracles path))
    (compatible : V₁.OutputCompatibility V₂) (impl : QueryImpl ambient (StateT σ ProbComp))
    (stmt : StmtIn × inputOracles.Data) (tr : Generic.Transcript oracleRoles (protocol₁.append
      protocol₂))
    (outputLanguage : Set (OracleVerifier.Output (splitFamily U) (OracleVerifier.splitOutputs
      outputOracles)
      tr.path))
    (h : (V₁.append V₂ compatible).validAcceptance impl stmt tr outputLanguage) :
    let path := tr.path
    let v := toView _ tr
    let data := (stmt.2, oracleMessages _ tr)
    ∃ state mid between out final,
      (some mid, between) ∈ support ((simulateQ impl
        (V₁.decideWith stmt.1 (Path.split protocol₁ protocol₂ path).1 (View.split protocol₁
          protocol₂ path v).1
          ((OracleVerifier.prefixRoute (inputOracles := inputOracles) path).f data))).run state) ∧
      (some out, final) ∈ support ((simulateQ impl
        ((V₂ (Path.split protocol₁ protocol₂ path).1).decideWith mid (Path.split protocol₁
          protocol₂ path).2
          (View.split protocol₁ protocol₂ path v).2
          ((OracleVerifier.suffixRoute V₁ stmt.1 path v).f data))).run between) ∧
      (out, ((V₂ (Path.split protocol₁ protocol₂ path).1).outputMap mid
        (Path.split protocol₁ protocol₂ path).2
        (View.split protocol₁ protocol₂ path v).2).f ((OracleVerifier.suffixRoute V₁ stmt.1 path
          v).f data)) ∈ outputLanguage := by
  obtain ⟨state, out, final, hr, ho⟩ := (OracleVerifier.validAcceptance_iff_support ..).mp h
  obtain ⟨mid, between, hp, hs⟩ := V₁.support_append V₂ compatible impl stmt.1
    tr.path (toView _ tr) ((stmt.2, oracleMessages _ tr))
    state final out hr
  have hp' : some mid ∈ support (V₁.decideWith stmt.1
      (Path.split protocol₁ protocol₂ tr.path).1
      (View.split protocol₁ protocol₂ _ (toView _ tr)).1
      ((OracleVerifier.prefixRoute (inputOracles := inputOracles)
        tr.path).f ((stmt.2, oracleMessages _ tr)))) := by
    apply OracleComp.support_simulateQ_run'_subset impl _ state
    rw [StateT.run'_eq, _root_.support_map]
    exact ⟨(some mid, between), hp, rfl⟩
  have he := compatible.agrees stmt.1 tr.path (toView _ tr)
    ((stmt.2, oracleMessages _ tr)) mid hp'
  change (out, (compatible.outputMap stmt.1 _ _).f _) ∈ outputLanguage at ho
  rw [he] at ho
  exact ⟨state, mid, between, out, final, hp, hs, ho⟩

end Interactive
