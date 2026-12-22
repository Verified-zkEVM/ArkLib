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

## Main definitions

* `KnowledgeStateFunction.condition`, `KnowledgeStateFunction.comap`,
  `KnowledgeStateFunction.restrictOutput`, `KnowledgeStateFunction.weakenInput`: restrictions of
  a state function, each with a `BoundedAtPrefixDraw` lemma.

## Main statements

* **Any role assignment.** `rbrKnowledgeSoundnessPrefixDraw_append_prefix` composes the security
  statements. Its seam relates the suffix input relation to the prefix output relation, for
  all inputs. `rbrKnowledgeSoundnessPrefixDraw_append_of_mid_prefix` is the case where the suffix
  input statement is a function `mid stmt tr₁` of the input and the prefix transcript. The
  forms without `_prefix` take node-indexed draws and errors.
  `rbrKnowledgeSoundnessPrefixDraw_append_view` takes draws that read only the verifier's view,
  choosing the suffix draw from the first stage's view.
* **Plain verifiers.** `Verifier.rbrKnowledgeSoundnessPrefixDraw_append_prefix` and
  `Verifier.rbrKnowledgeSoundnessPrefixDraw_append_of_pure_prefix` take the two verifiers' own
  theorems and require that every accepted prefix result be `mid stmt tr₁`. The forms without
  `_prefix` take node-indexed draws. `Verifier.validAcceptance_append` splits acceptance of the
  composed verifier into acceptance of each stage, with the ambient state at the seam.
* **Oracle verifiers.** There is no standalone oracle-verifier theorem.
  `OracleVerifier.validAcceptance_append` splits a composed acceptance into accepted prefix and
  suffix decisions on the routed oracle data. A client combines it with the relation-level theorems.
* **Restrictions.** `KnowledgeStateFunction.condition` conjoins a statement predicate,
  `KnowledgeStateFunction.comap` pulls back statements and witnesses, and
  `KnowledgeStateFunction.restrictOutput` requires stronger valid outputs, and
  `KnowledgeStateFunction.weakenInput` accepts a weaker input relation. Each keeps the local bound
  of the state function it restricts.
* **Bounds per statement.** `KnowledgeStateFunction.BoundedAt.append` composes bounds at one
  statement, as `KnowledgeStateFunction.LocallyBounded.append` does for all statements.
* **Extraction through restrictions.** `KnowledgeStateFunction.extractAlong_comap` reads the
  extractor of a pulled-back state function as the extractor of the original one, at the image
  statement and with the input map applied. `KnowledgeStateFunction.extractAlong_weakenInput`
  says that weakening the input relation leaves the extractor unchanged.

## References

* [Bünz, B., Chiesa, A., Fenzi, G., Wang, W., *Linear-Time Accumulation Schemes*, ePrint
  2025/753][BCFW25]
-/

@[expose] public section

universe uA

namespace Interactive

open Interaction

open PFunctor FreeM Interaction.TwoParty.Lens OracleComp MeasureTheory
open scoped ENNReal

variable {P : PFunctor.{uA, 0}} (roles : PFunctor.Lens P rolePoly0)

namespace KnowledgeStateFunction

variable {roles} {StmtIn : Type}

section restrict

variable {protocol : FreeM P Unit} {WitIn : StmtIn → Type}
  {W : StmtIn → Generic.Transcript roles protocol → Type}
  {relIn : (stmt : StmtIn) → WitIn stmt → Prop}
  {validOutput : (stmt : StmtIn) → (tr : Generic.Transcript roles protocol) → W stmt tr → Prop}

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
def comap {StmtIn' : Type} {WitIn' : StmtIn' → Type}
    {W' : StmtIn' → Generic.Transcript roles protocol → Type} (f : StmtIn' → StmtIn)
    (F : KnowledgeStateFunction roles protocol StmtIn W WitIn relIn validOutput)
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

/-- Require valid output witnesses that give valid output witnesses of `F`. The witnesses, the
states and the maps stay those of `F`. -/
def restrictOutput (F : KnowledgeStateFunction roles protocol StmtIn W WitIn relIn validOutput)
    {validOutput' : (stmt : StmtIn) → (tr : Generic.Transcript roles protocol) → W stmt tr → Prop}
    (hout : ∀ stmt tr w, validOutput' stmt tr w → validOutput stmt tr w) :
    KnowledgeStateFunction roles protocol StmtIn W WitIn relIn validOutput' where
  Witness := F.Witness
  toFun := F.toFun
  extractRoot := F.extractRoot
  extractStep := F.extractStep
  extractLeaf := F.extractLeaf
  emptyTranscript := F.emptyTranscript
  proverMove := F.proverMove
  fullTranscript pathPrefix history stmt w h :=
    F.fullTranscript pathPrefix history stmt w (hout stmt _ w h)

/-- Accept a weaker input relation. The witnesses, the states and the maps stay those of `F`. -/
def weakenInput (F : KnowledgeStateFunction roles protocol StmtIn W WitIn relIn validOutput)
    {relIn' : (stmt : StmtIn) → WitIn stmt → Prop}
    (hin : ∀ stmt w, relIn stmt w → relIn' stmt w) :
    KnowledgeStateFunction roles protocol StmtIn W WitIn relIn' validOutput where
  Witness := F.Witness
  toFun := F.toFun
  extractRoot := F.extractRoot
  extractStep := F.extractStep
  extractLeaf := F.extractLeaf
  emptyTranscript stmt w h :=
    (F.emptyTranscript stmt w h).imp fun _ h => ⟨h.1, hin stmt _ h.2⟩
  proverMove := F.proverMove
  fullTranscript := F.fullTranscript

/-! ### Extraction after a restriction -/

section extraction

variable {StmtIn' : Type} {WitIn' : StmtIn' → Type}
  {W' : StmtIn' → Generic.Transcript roles protocol → Type} {f : StmtIn' → StmtIn}
  {inputMap : ∀ stmt, WitIn (f stmt) → WitIn' stmt}
  {outputMap : ∀ stmt tr, W' stmt tr → W (f stmt) tr}
  {validOutput' : (stmt : StmtIn') → (tr : Generic.Transcript roles protocol) → W' stmt tr → Prop}

/-- **Backward extraction from a cursor after `comap`.** Below any cursor, backward extraction
with `F.comap f inputMap outputMap hout` at the statement `stmt` is backward extraction with `F`
at the statement `f stmt`, from the output witness that `outputMap` gives. -/
theorem extractFrom_comap
    (F : KnowledgeStateFunction roles protocol StmtIn W WitIn relIn validOutput)
    (hout : ∀ stmt tr w, validOutput' stmt tr w →
      validOutput (f stmt) tr (outputMap stmt tr w)) (stmt : StmtIn') :
    {t : FreeM P Unit} → (pathPrefix : Cursor.Spine protocol t) →
    (history : PartialTranscriptAt roles pathPrefix) → (tr : Generic.Transcript roles t) →
    (w : W' stmt (PartialTranscriptAt.completeWith roles pathPrefix history tr)) →
    (F.comap f inputMap outputMap hout).extractFrom stmt pathPrefix history tr w =
      F.extractFrom (f stmt) pathPrefix history tr (outputMap stmt _ w)
  | .pure _, _, _, _, _ => rfl
  | .liftBind _ _, pathPrefix, history, ⟨x, tr⟩, w =>
      congrArg (F.extractStep (f stmt) pathPrefix history x)
        (extractFrom_comap F hout stmt _ (PartialTranscriptAt.snoc roles pathPrefix history x) tr
          w)

/-- **Backward extraction after `comap`.** Along a full transcript `tr`, backward extraction with
`F.comap f inputMap outputMap hout` from the output witness `w` runs backward extraction with `F`
at the statement `f stmt` from the output witness `outputMap stmt tr w`, and maps the extracted
input witness with `inputMap stmt`. -/
theorem extractAlong_comap
    (F : KnowledgeStateFunction roles protocol StmtIn W WitIn relIn validOutput)
    (hout : ∀ stmt tr w, validOutput' stmt tr w →
      validOutput (f stmt) tr (outputMap stmt tr w))
    (stmt : StmtIn') (tr : Generic.Transcript roles protocol) (w : W' stmt tr) :
    (F.comap f inputMap outputMap hout).extractAlong stmt tr w =
      (F.extractAlong (f stmt) tr (outputMap stmt tr w)).map (inputMap stmt) := by
  have hcast : ∀ {tr₁ tr₂ : Generic.Transcript roles protocol} (e : tr₁ = tr₂) (w : W' stmt tr₁),
      outputMap stmt tr₂ (cast (congrArg (W' stmt) e) w) =
        cast (congrArg (W (f stmt)) e) (outputMap stmt tr₁ w) := by
    intro _ _ e _
    subst e
    rfl
  simp only [extractAlong]
  rw [extractFrom_comap F hout stmt, hcast (PartialTranscriptAt.completeWith_root roles tr).symm]
  rfl

/-- **Backward extraction after `weakenInput`** is backward extraction with `F`: the restriction
keeps the witnesses and the maps. -/
theorem extractAlong_weakenInput
    (F : KnowledgeStateFunction roles protocol StmtIn W WitIn relIn validOutput)
    {relIn' : (stmt : StmtIn) → WitIn stmt → Prop} (hin : ∀ stmt w, relIn stmt w → relIn' stmt w)
    (stmt : StmtIn) (tr : Generic.Transcript roles protocol) (w : W stmt tr) :
    (F.weakenInput hin).extractAlong stmt tr w = F.extractAlong stmt tr w :=
  rfl

end extraction

end restrict

variable {P : PFunctor.{uA, 0}} {roles : PFunctor.Lens P rolePoly}

section restrictBounds

variable {protocol : FreeM P Unit} {WitIn : StmtIn → Type}
  {W : StmtIn → Generic.Transcript roles protocol → Type}
  {relIn : (stmt : StmtIn) → WitIn stmt → Prop}
  {validOutput : (stmt : StmtIn) → (tr : Generic.Transcript roles protocol) → W stmt tr → Prop}

/-- Conjoining a statement predicate does not enlarge the local bad-challenge event. -/
theorem BoundedAtPrefixDraw.condition {F : KnowledgeStateFunction roles protocol StmtIn W WitIn
    relIn
    validOutput}
    {gate : StmtIn → Prop}
    {validOutput' : (stmt : StmtIn) → (tr : Generic.Transcript roles protocol) → W stmt tr → Prop}
    {hout : ∀ stmt tr w, validOutput' stmt tr w → gate stmt ∧ validOutput stmt tr w}
    {draw : PrefixDraw roles ProbComp protocol} {ε : PrefixError roles protocol} {stmt : StmtIn}
    (h : F.BoundedAtPrefixDraw draw ε stmt) : (F.condition gate hout).BoundedAtPrefixDraw draw ε
      stmt := by
  intro a next pathPrefix ho history
  refine le_trans (prEvent_mono _ _ _ ?_) (h a next pathPrefix ho history)
  rintro x ⟨w, hbad, hgood⟩
  exact ⟨w, fun h' => hbad ⟨hgood.1, h'⟩, hgood.2⟩

/-- Pulling back statements and witness maps keeps the original local bound. -/
theorem BoundedAtPrefixDraw.comap {StmtIn' : Type} {WitIn' : StmtIn' → Type}
    {W' : StmtIn' → Generic.Transcript roles protocol → Type} {f : StmtIn' → StmtIn}
    {F : KnowledgeStateFunction roles protocol StmtIn W WitIn relIn validOutput}
    {inputMap : ∀ stmt, WitIn (f stmt) → WitIn' stmt}
    {outputMap : ∀ stmt tr, W' stmt tr → W (f stmt) tr}
    {validOutput' : (stmt : StmtIn') → (tr : Generic.Transcript roles protocol) → W' stmt tr → Prop}
    {hout : ∀ stmt tr w, validOutput' stmt tr w →
      validOutput (f stmt) tr (outputMap stmt tr w)}
    {draw : PrefixDraw roles ProbComp protocol} {ε : PrefixError roles protocol} {stmt : StmtIn'}
    (h : F.BoundedAtPrefixDraw draw ε (f stmt)) :
    (F.comap f inputMap outputMap hout).BoundedAtPrefixDraw draw ε stmt := h

/-- Restricting the valid outputs keeps the local bound. -/
theorem BoundedAtPrefixDraw.restrictOutput
    {F : KnowledgeStateFunction roles protocol StmtIn W WitIn relIn validOutput}
    {validOutput' : (stmt : StmtIn) → (tr : Generic.Transcript roles protocol) → W stmt tr → Prop}
    {hout : ∀ stmt tr w, validOutput' stmt tr w → validOutput stmt tr w}
    {draw : PrefixDraw roles ProbComp protocol} {ε : PrefixError roles protocol} {stmt : StmtIn}
    (h : F.BoundedAtPrefixDraw draw ε stmt) : (F.restrictOutput hout).BoundedAtPrefixDraw draw ε
      stmt := h

/-- Weakening the input relation keeps the local bound. -/
theorem BoundedAtPrefixDraw.weakenInput
    {F : KnowledgeStateFunction roles protocol StmtIn W WitIn relIn validOutput}
    {relIn' : (stmt : StmtIn) → WitIn stmt → Prop}
    {hin : ∀ stmt w, relIn stmt w → relIn' stmt w}
    {draw : PrefixDraw roles ProbComp protocol} {ε : PrefixError roles protocol} {stmt : StmtIn}
    (h : F.BoundedAtPrefixDraw draw ε stmt) : (F.weakenInput hin).BoundedAtPrefixDraw draw ε stmt :=
      h

end restrictBounds

section security

variable {protocol₁ : FreeM P Unit} {protocol₂ : Path protocol₁ → FreeM P Unit}
  {Wmid : StmtIn → Generic.Transcript roles protocol₁ → Type}
  {W : StmtIn → Generic.Transcript roles (protocol₁.append protocol₂) → Type}
  {WitIn : StmtIn → Type}
  {relIn : (stmt : StmtIn) → WitIn stmt → Prop}
  {validMid : (stmt : StmtIn) → (tr : Generic.Transcript roles protocol₁) → Wmid stmt tr → Prop}
  {relMid : (tr₁ : Generic.Transcript roles protocol₁) → (stmt : StmtIn) → Wmid stmt tr₁ → Prop}
  {validOutput : (stmt : StmtIn) → (tr : Generic.Transcript roles (protocol₁.append protocol₂))
    → W stmt tr → Prop}

/-- The composite local bound uses prefix errors at prefix challenges and suffix errors at suffix
challenges. A true suffix root state must extract a valid prefix output witness at the seam. -/
theorem LocallyBoundedPrefixDraw.append
    {F₁ : KnowledgeStateFunction roles protocol₁ StmtIn Wmid WitIn relIn validMid}
    {F₂ : (tr₁ : Generic.Transcript roles protocol₁) →
      KnowledgeStateFunction roles (protocol₂ tr₁.path) StmtIn
      (fun stmt tr₂ => W stmt (Generic.Transcript.append protocol₁ protocol₂ tr₁ tr₂))
        (fun stmt => Wmid stmt tr₁)
      (relMid tr₁) (fun stmt tr₂ w => validOutput stmt
        (Generic.Transcript.append protocol₁ protocol₂ tr₁ tr₂) w)}
    (seam : ∀ tr₁ stmt w, (F₂ tr₁).toFun stmt (.root _) ⟨⟩ w →
      ∃ wit, (F₂ tr₁).extractRoot stmt w = some wit ∧ validMid stmt tr₁ wit)
    {draw₁ : PrefixDraw roles ProbComp protocol₁}
    {draw₂ : (tr₁ : Generic.Transcript roles protocol₁) →
      PrefixDraw roles ProbComp (protocol₂ tr₁.path)}
    {ε₁ : PrefixError roles protocol₁}
    {ε₂ : (tr₁ : Generic.Transcript roles protocol₁) → PrefixError roles (protocol₂ tr₁.path)}
    (h₁ : F₁.LocallyBoundedPrefixDraw draw₁ ε₁)
    (h₂ : ∀ tr₁, (F₂ tr₁).LocallyBoundedPrefixDraw (draw₂ tr₁)
      (ε₂ tr₁)) :
    (append F₁ F₂ seam).LocallyBoundedPrefixDraw
      (combinePrefixDraw roles protocol₁ protocol₂ draw₁ draw₂)
      (combinePrefixDraw (m := fun _ => ℝ≥0∞) roles protocol₁ protocol₂ ε₁ ε₂) :=
  fun stmt => BoundedAtPrefixDraw.append F₁ F₂ seam draw₁ draw₂ ε₁ ε₂ stmt (h₁ stmt)
    fun tr₁ => h₂ tr₁ stmt

/-- Local bounds indexed by challenge node compose: the composite is bounded by `combineDraw` of
the prefix errors `ε₁` and the suffix errors `ε₂`. This is `LocallyBoundedPrefixDraw.append` for
draws and errors that depend only on the challenge node. -/
theorem LocallyBounded.append
    {F₁ : KnowledgeStateFunction roles protocol₁ StmtIn Wmid WitIn relIn validMid}
    {F₂ : (tr₁ : Generic.Transcript roles protocol₁) →
      KnowledgeStateFunction roles (protocol₂ tr₁.path) StmtIn
      (fun stmt tr₂ => W stmt (Generic.Transcript.append protocol₁ protocol₂ tr₁ tr₂))
        (fun stmt => Wmid stmt tr₁)
      (relMid tr₁) (fun stmt tr₂ w => validOutput stmt
        (Generic.Transcript.append protocol₁ protocol₂ tr₁ tr₂) w)}
    (seam : ∀ tr₁ stmt w, (F₂ tr₁).toFun stmt (.root _) ⟨⟩ w →
      ∃ wit, (F₂ tr₁).extractRoot stmt w = some wit ∧ validMid stmt tr₁ wit)
    {draw₁ : QueryImpl (challengeSpec roles protocol₁) ProbComp}
    {draw₂ : (path : Path protocol₁) → QueryImpl (challengeSpec roles (protocol₂ path)) ProbComp}
    {ε₁ : ChallengeNode roles protocol₁ → ℝ≥0∞}
    {ε₂ : (path : Path protocol₁) → ChallengeNode roles (protocol₂ path) → ℝ≥0∞}
    (h₁ : F₁.LocallyBounded draw₁ ε₁)
    (h₂ : ∀ tr₁, (F₂ tr₁).LocallyBounded (draw₂ tr₁.path)
      (ε₂ tr₁.path)) :
    (append F₁ F₂ seam).LocallyBounded ⟨combineDraw roles protocol₁ protocol₂ draw₁ fun
      path => draw₂ path⟩
      (combineDraw (m := fun _ => ℝ≥0∞) roles protocol₁ protocol₂ ε₁ ε₂) := by
  simpa only [combinePrefixDraw_ofNodes (draw₂ := fun path => draw₂ path),
    combinePrefixError_ofNodes] using
    (LocallyBoundedPrefixDraw.append seam h₁ h₂)

/-- Bounds at one statement indexed by challenge node compose: if the prefix state function is
bounded at `stmt` and every suffix state function is bounded at `stmt`, the composite is bounded at
`stmt` by `combineDraw` of the errors. This is `LocallyBounded.append` for one statement. -/
theorem BoundedAt.append
    {F₁ : KnowledgeStateFunction roles protocol₁ StmtIn Wmid WitIn relIn validMid}
    {F₂ : (tr₁ : Generic.Transcript roles protocol₁) →
      KnowledgeStateFunction roles (protocol₂ tr₁.path) StmtIn
      (fun stmt tr₂ => W stmt (Generic.Transcript.append protocol₁ protocol₂ tr₁ tr₂))
        (fun stmt => Wmid stmt tr₁)
      (relMid tr₁) (fun stmt tr₂ w => validOutput stmt
        (Generic.Transcript.append protocol₁ protocol₂ tr₁ tr₂) w)}
    (seam : ∀ tr₁ stmt w, (F₂ tr₁).toFun stmt (.root _) ⟨⟩ w →
      ∃ wit, (F₂ tr₁).extractRoot stmt w = some wit ∧ validMid stmt tr₁ wit)
    {draw₁ : QueryImpl (challengeSpec roles protocol₁) ProbComp}
    {draw₂ : (path : Path protocol₁) → QueryImpl (challengeSpec roles (protocol₂ path)) ProbComp}
    {ε₁ : ChallengeNode roles protocol₁ → ℝ≥0∞}
    {ε₂ : (path : Path protocol₁) → ChallengeNode roles (protocol₂ path) → ℝ≥0∞}
    (stmt : StmtIn) (h₁ : F₁.BoundedAt draw₁ ε₁ stmt)
    (h₂ : ∀ tr₁, (F₂ tr₁).BoundedAt (draw₂ tr₁.path) (ε₂ tr₁.path) stmt) :
    (append F₁ F₂ seam).BoundedAt ⟨combineDraw roles protocol₁ protocol₂ draw₁ fun
      path => draw₂ path⟩
      (combineDraw (m := fun _ => ℝ≥0∞) roles protocol₁ protocol₂ ε₁ ε₂) stmt := by
  simpa only [combinePrefixDraw_ofNodes (draw₂ := fun path => draw₂ path),
    combinePrefixError_ofNodes] using
    (BoundedAtPrefixDraw.append F₁ F₂ seam _ _ _ _ stmt h₁ h₂)

end security

end KnowledgeStateFunction

variable {P : PFunctor.{uA, 0}} (roles : PFunctor.Lens P rolePoly)

section security

variable {protocol₁ : FreeM P Unit} {protocol₂ : Path protocol₁ → FreeM P Unit} {StmtIn : Type}
  {WitIn : StmtIn → Type} {Wmid : StmtIn → Generic.Transcript roles protocol₁ → Type}
  {W : StmtIn → Generic.Transcript roles (protocol₁.append protocol₂) → Type}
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
theorem rbrKnowledgeSoundnessPrefixDraw_append_prefix
    {relMid : (tr₁ : Generic.Transcript roles protocol₁) → (stmt : StmtIn) → Wmid stmt tr₁ → Prop}
    (h₁ : rbrKnowledgeSoundnessPrefixDraw roles protocol₁ relIn validMid draw₁ ε₁)
    (h₂ : ∀ tr₁, rbrKnowledgeSoundnessPrefixDraw roles (protocol₂ tr₁.path)
      (relMid tr₁) (fun stmt tr₂ w => validOutput stmt
        (Generic.Transcript.append protocol₁ protocol₂ tr₁ tr₂) w)
      (draw₂ tr₁) (ε₂ tr₁))
    (glue : ∀ tr₁ stmt w, relMid tr₁ stmt w → validMid stmt tr₁ w) :
    rbrKnowledgeSoundnessPrefixDraw roles (protocol₁.append protocol₂) relIn validOutput
      (combinePrefixDraw roles protocol₁ protocol₂ draw₁ draw₂) (combinePrefixDraw
      (m := fun _ => ℝ≥0∞) roles protocol₁ protocol₂ ε₁ ε₂) := by
  obtain ⟨F₁, hF₁⟩ := h₁
  choose F₂ hF₂ using h₂
  exact ⟨KnowledgeStateFunction.append F₁ F₂
      (fun tr₁ stmt w h => by
        obtain ⟨wit, he, hrel⟩ := (F₂ tr₁).emptyTranscript stmt w h
        exact ⟨wit, he, glue tr₁ stmt wit hrel⟩),
    KnowledgeStateFunction.LocallyBoundedPrefixDraw.append _ hF₁ hF₂⟩

/-- Sequential composition through a deterministic intermediate statement. The suffix is knowledge
sound for its own statements; `mid` computes the suffix statement from the input statement and
the prefix transcript, and composite valid outputs are suffix valid outputs at that statement. -/
theorem rbrKnowledgeSoundnessPrefixDraw_append_of_mid_prefix
    {T : Generic.Transcript roles protocol₁ → Type}
    (mid : (stmt : StmtIn) → (tr : Generic.Transcript roles protocol₁) → T tr)
    {Wmid₂ : (tr₁ : Generic.Transcript roles protocol₁) → T tr₁ → Type}
    {W₂ : (tr₁ : Generic.Transcript roles protocol₁) → T tr₁ →
      Generic.Transcript roles (protocol₂ tr₁.path) → Type}
    {relMid : (tr₁ : Generic.Transcript roles protocol₁) → (t : T tr₁) → Wmid₂ tr₁ t → Prop}
    {validOutput₂ : (tr₁ : Generic.Transcript roles protocol₁) → (t : T tr₁) →
      (tr₂ : Generic.Transcript roles (protocol₂ tr₁.path)) → W₂ tr₁ t tr₂ → Prop}
    (h₁ : rbrKnowledgeSoundnessPrefixDraw roles protocol₁ relIn
      (fun stmt tr w => validMid stmt tr w) draw₁ ε₁)
    (h₂ : ∀ tr₁, rbrKnowledgeSoundnessPrefixDraw roles (protocol₂ tr₁.path) (relMid tr₁)
      (validOutput₂ tr₁)
      (draw₂ tr₁) (ε₂ tr₁))
    (midWitness : ∀ stmt tr₁, Wmid₂ tr₁ (mid stmt tr₁) → Wmid stmt tr₁)
    (outWitness : ∀ stmt tr₁ tr₂,
      W stmt (Generic.Transcript.append protocol₁ protocol₂ tr₁ tr₂) → W₂ tr₁ (mid stmt tr₁) tr₂)
    (glue : ∀ tr₁ stmt w, relMid tr₁ (mid stmt tr₁) w →
      validMid stmt tr₁ (midWitness stmt tr₁ w))
    (hout : ∀ stmt tr₁ tr₂ w, validOutput stmt
      (Generic.Transcript.append protocol₁ protocol₂ tr₁ tr₂) w →
      validOutput₂ tr₁ (mid stmt tr₁) tr₂ (outWitness stmt tr₁ tr₂ w)) :
    rbrKnowledgeSoundnessPrefixDraw roles (protocol₁.append protocol₂) relIn validOutput
      (combinePrefixDraw roles protocol₁ protocol₂ draw₁ draw₂)
      (combinePrefixDraw (m := fun _ => ℝ≥0∞) roles protocol₁ protocol₂ ε₁ ε₂) := by
  apply rbrKnowledgeSoundnessPrefixDraw_append_prefix roles
    (relMid := fun tr stmt w => ∃ v, relMid tr (mid stmt tr) v ∧ midWitness stmt tr v = w) h₁
  · intro tr₁
    obtain ⟨F, hF⟩ := h₂ tr₁
    exact ⟨F.comap (fun stmt => mid stmt tr₁) (fun stmt => midWitness stmt tr₁)
        (fun stmt tr₂ => outWitness stmt tr₁ tr₂) (fun stmt tr₂ w => hout stmt tr₁ tr₂ w),
      fun stmt => hF (mid stmt tr₁)⟩
  · rintro tr₁ stmt w ⟨v, hv, rfl⟩
    exact glue tr₁ stmt v hv

/-- `rbrKnowledgeSoundnessPrefixDraw_append_prefix` for draws and errors indexed by challenge node:
the composite draw and error are `combineDraw` of the stage draws and errors. -/
theorem rbrKnowledgeSoundnessUsing_append
    {draw₁ : QueryImpl (challengeSpec roles protocol₁) ProbComp}
    {draw₂ : (path : Path protocol₁) → QueryImpl (challengeSpec roles (protocol₂ path)) ProbComp}
    {ε₁ : ChallengeNode roles protocol₁ → ℝ≥0∞}
    {ε₂ : (path : Path protocol₁) → ChallengeNode roles (protocol₂ path) → ℝ≥0∞}
    {relMid : (tr₁ : Generic.Transcript roles protocol₁) → (stmt : StmtIn) → Wmid stmt tr₁ → Prop}
    (h₁ : rbrKnowledgeSoundnessUsing roles protocol₁ relIn validMid draw₁ ε₁)
    (h₂ : ∀ tr₁, rbrKnowledgeSoundnessUsing roles (protocol₂ tr₁.path)
      (relMid tr₁) (fun stmt tr₂ w => validOutput stmt
        (Generic.Transcript.append protocol₁ protocol₂ tr₁ tr₂) w)
      (draw₂ tr₁.path) (ε₂ tr₁.path))
    (glue : ∀ tr₁ stmt w, relMid tr₁ stmt w → validMid stmt tr₁ w) :
    rbrKnowledgeSoundnessUsing roles (protocol₁.append protocol₂) relIn validOutput
      ⟨combineDraw roles protocol₁ protocol₂ draw₁ fun path => draw₂ path⟩
      (combineDraw (m := fun _ => ℝ≥0∞) roles protocol₁ protocol₂ ε₁ ε₂) := by
  simpa only [combinePrefixDraw_ofNodes (draw₂ := fun path => draw₂ path),
    combinePrefixError_ofNodes] using
    (rbrKnowledgeSoundnessPrefixDraw_append_prefix roles (draw₁ := PrefixDraw.ofNodes roles draw₁)
      (draw₂ := fun tr => PrefixDraw.ofNodes roles (draw₂ tr.path))
      (ε₁ := PrefixError.ofNodes roles ε₁)
      (ε₂ := fun tr => PrefixError.ofNodes roles (ε₂ tr.path)) h₁ h₂ glue)

/-- `rbrKnowledgeSoundnessPrefixDraw_append_of_mid_prefix` for draws and errors indexed by challenge
node: the composite draw and error are `combineDraw` of the stage draws and errors. -/
theorem rbrKnowledgeSoundnessUsing_append_of_mid {draw₁ : QueryImpl (challengeSpec roles protocol₁)
    ProbComp}
    {draw₂ : (path : Path protocol₁) → QueryImpl (challengeSpec roles (protocol₂ path)) ProbComp}
    {ε₁ : ChallengeNode roles protocol₁ → ℝ≥0∞}
    {ε₂ : (path : Path protocol₁) → ChallengeNode roles (protocol₂ path) → ℝ≥0∞}
    {T : Generic.Transcript roles protocol₁ → Type}
    (mid : (stmt : StmtIn) → (tr : Generic.Transcript roles protocol₁) → T tr)
    {Wmid₂ : (tr₁ : Generic.Transcript roles protocol₁) → T tr₁ → Type}
    {W₂ : (tr₁ : Generic.Transcript roles protocol₁) → T tr₁ →
      Generic.Transcript roles (protocol₂ tr₁.path) → Type}
    {relMid : (tr₁ : Generic.Transcript roles protocol₁) → (t : T tr₁) → Wmid₂ tr₁ t → Prop}
    {validOutput₂ : (tr₁ : Generic.Transcript roles protocol₁) → (t : T tr₁) →
      (tr₂ : Generic.Transcript roles (protocol₂ tr₁.path)) → W₂ tr₁ t tr₂ → Prop}
    (h₁ : rbrKnowledgeSoundnessUsing roles protocol₁ relIn
      (fun stmt tr w => validMid stmt tr w) draw₁ ε₁)
    (h₂ : ∀ tr₁, rbrKnowledgeSoundnessUsing roles (protocol₂ tr₁.path) (relMid tr₁)
      (validOutput₂ tr₁) (draw₂ tr₁.path) (ε₂ tr₁.path))
    (midWitness : ∀ stmt tr₁, Wmid₂ tr₁ (mid stmt tr₁) → Wmid stmt tr₁)
    (outWitness : ∀ stmt tr₁ tr₂,
      W stmt (Generic.Transcript.append protocol₁ protocol₂ tr₁ tr₂) → W₂ tr₁ (mid stmt tr₁) tr₂)
    (glue : ∀ tr₁ stmt w, relMid tr₁ (mid stmt tr₁) w →
      validMid stmt tr₁ (midWitness stmt tr₁ w))
    (hout : ∀ stmt tr₁ tr₂ w, validOutput stmt
      (Generic.Transcript.append protocol₁ protocol₂ tr₁ tr₂) w →
      validOutput₂ tr₁ (mid stmt tr₁) tr₂ (outWitness stmt tr₁ tr₂ w)) :
    rbrKnowledgeSoundnessUsing roles (protocol₁.append protocol₂) relIn validOutput
      ⟨combineDraw roles protocol₁ protocol₂ draw₁ fun path => draw₂ path⟩
      (combineDraw (m := fun _ => ℝ≥0∞) roles protocol₁ protocol₂ ε₁ ε₂) := by
  simpa only [combinePrefixDraw_ofNodes (draw₂ := fun path => draw₂ path),
    combinePrefixError_ofNodes] using
    (rbrKnowledgeSoundnessPrefixDraw_append_of_mid_prefix roles
      (draw₁ := PrefixDraw.ofNodes roles draw₁)
      (draw₂ := fun tr => PrefixDraw.ofNodes roles (draw₂ tr.path))
      (ε₁ := PrefixError.ofNodes roles ε₁)
      (ε₂ := fun tr => PrefixError.ofNodes roles (ε₂ tr.path)) mid h₁ h₂
      midWitness outWitness glue hout)

end security

section view

variable {protocol₁ : OracleProtocolSpec} {protocol₂ : Path protocol₁ → OracleProtocolSpec}
    {StmtIn : Type}
  {WitIn : StmtIn → Type} {Wmid : StmtIn → OracleTranscript protocol₁ → Type}
  {W : StmtIn → OracleTranscript (protocol₁.append protocol₂) → Type}
  {relIn : (stmt : StmtIn) → WitIn stmt → Prop}
  {validMid : (stmt : StmtIn) → (tr : OracleTranscript protocol₁) → Wmid stmt tr → Prop}
  {validOutput : (stmt : StmtIn) → (tr : OracleTranscript (protocol₁.append protocol₂))
    → W stmt tr → Prop}

/-- Round-by-round knowledge soundness composes for oracle protocols whose challenges read only
the verifier's view. The prefix draw reads the view of each prefix, and the suffix draw is chosen
from the view transcript of the first stage (`combineViewPrefixDraw`). The errors, the state
functions and the seam keep the full prefix, oracle messages included. -/
theorem rbrKnowledgeSoundnessPrefixDraw_append_view
    {relMid : (tr₁ : OracleTranscript protocol₁) → (stmt : StmtIn) → Wmid stmt tr₁ → Prop}
    {draw₁ : PrefixDraw viewRoles ProbComp protocol₁}
    {draw₂ : (view₁ : ViewTranscript protocol₁) →
      PrefixDraw viewRoles ProbComp (protocol₂ view₁.path)}
    {ε₁ : PrefixError oracleRoles protocol₁}
    {ε₂ : (tr₁ : OracleTranscript protocol₁) → PrefixError oracleRoles (protocol₂ tr₁.path)}
    (h₁ : rbrKnowledgeSoundnessPrefixDraw oracleRoles protocol₁ relIn validMid
      (PrefixDraw.ofView draw₁) ε₁)
    (h₂ : ∀ tr₁, rbrKnowledgeSoundnessPrefixDraw oracleRoles (protocol₂ tr₁.path)
      (relMid tr₁) (fun stmt tr₂ w => validOutput stmt
        (Generic.Transcript.append protocol₁ protocol₂ tr₁ tr₂) w)
      (PrefixDraw.ofView (atView protocol₁
        (F := fun path => PrefixDraw viewRoles ProbComp (protocol₂ path)) draw₂ tr₁)) (ε₂ tr₁))
    (glue : ∀ tr₁ stmt w, relMid tr₁ stmt w → validMid stmt tr₁ w) :
    rbrKnowledgeSoundnessPrefixDraw oracleRoles (protocol₁.append protocol₂) relIn validOutput
      (PrefixDraw.ofView (combineViewPrefixDraw protocol₁ protocol₂ draw₁ draw₂))
      (combinePrefixDraw (m := fun _ => ℝ≥0∞) oracleRoles protocol₁ protocol₂ ε₁ ε₂) := by
  rw [ofView_combineViewPrefixDraw]
  exact rbrKnowledgeSoundnessPrefixDraw_append_prefix oracleRoles h₁ h₂ glue

end view

/-- Suppose `V₁.append V₂` accepts an appended transcript with an output in `outputLanguage`. Then
`V₁`'s decision accepts with some intermediate statement `mid` from some start state. From the
ambient state that `V₁`'s decision left, `V₂`'s decision accepts `mid` with an output in
`outputLanguage`. -/
theorem Verifier.validAcceptance_append {ι σ : Type} {StmtIn : Type}
    {ambient : OracleSpec ι} {protocol₁ : ProtocolSpec} {protocol₂ : Path protocol₁ → ProtocolSpec}
    {StmtOut : Type} {U : Type}
    (V₁ : Verifier ambient protocol₁ StmtIn StmtOut)
    (V₂ : (path : Path protocol₁) → Verifier ambient (protocol₂ path) StmtOut U)
    (impl : QueryImpl ambient (StateT σ ProbComp)) (stmt : StmtIn)
    (tr₁ : Transcript protocol₁)
    (tr₂ : Transcript (protocol₂ tr₁.path))
    (outputLanguage : Set U)
    (h : (V₁.append V₂).validAcceptance impl stmt
      (Generic.Transcript.append protocol₁ protocol₂ tr₁ tr₂) outputLanguage) :
    ∃ state mid between out final original,
      (some mid, between) ∈ support ((simulateQ impl
        (V₁.verify stmt tr₁).run).run state) ∧
      (some out, final) ∈ support ((simulateQ impl
        ((V₂ tr₁.path).verify mid
          tr₂).run).run between) ∧
      HEq out original ∧ original ∈ outputLanguage := by
  obtain ⟨state, out, final, hr, ho⟩ := (Verifier.validAcceptance_iff_support ..).mp h
  obtain ⟨mid, between, hp, hs⟩ := V₁.support_append V₂ impl stmt _ state final out hr
  let pred := fun z : (tr₁ : Transcript protocol₁) × Transcript (protocol₂ tr₁.path) =>
    ∃ state mid between out final original,
      (some mid, between) ∈ support
        ((simulateQ impl (V₁.verify stmt z.1).run).run state) ∧
      (some out, final) ∈ support
        ((simulateQ impl ((V₂ z.1.path).verify mid z.2).run).run between) ∧
      HEq out original ∧ original ∈ outputLanguage
  have hp' : pred (Generic.Transcript.split protocol₁ protocol₂
      (Generic.Transcript.append protocol₁ protocol₂ tr₁ tr₂)) :=
    ⟨state, mid, between, out, final, out, hp, hs, HEq.rfl, ho⟩
  rw [Generic.Transcript.split_append] at hp'
  exact hp'

/-- `V₁.append V₂` is round-by-round knowledge sound when `V₁` and every `V₂` are, and every
supported accepted result of `V₁`'s decision is the intermediate statement `mid stmt tr₁`. The
prefix decision may make ambient queries. The suffix hypothesis concerns only the suffix verifier
and its own output relation. -/
theorem Verifier.rbrKnowledgeSoundnessPrefixDraw_append_prefix {ι σ : Type} [Nonempty σ]
    {StmtIn : Type}
    {ambient : OracleSpec ι}
    {protocol₁ : ProtocolSpec} {protocol₂ : Path protocol₁ → ProtocolSpec}
    {StmtOut : Type} {U : Type}
    {WitIn : StmtIn → Type} {Wmid : StmtIn → Transcript protocol₁ → Type}
    {WitIn₂ : (tr₁ : Transcript protocol₁) →
      StmtOut → Type}
    {W : StmtIn → Transcript (protocol₁.append protocol₂) → Type}
    {W₂ : (tr₁ : Transcript protocol₁) → StmtOut →
      Transcript (protocol₂ tr₁.path) → Type}
    (V₁ : Verifier ambient protocol₁ StmtIn StmtOut) (V₂ : (path : Path protocol₁)
      → Verifier ambient (protocol₂ path) StmtOut U)
    (impl : QueryImpl ambient (StateT σ ProbComp))
    {relIn : (stmt : StmtIn) → WitIn stmt → Prop}
    {relOut₁ : (stmt : StmtIn) → (tr : Transcript protocol₁) → StmtOut
    → Wmid stmt tr → Prop}
    {relMid : (tr₁ : Transcript protocol₁) → (t : StmtOut) → WitIn₂ tr₁ t →
      Prop}
    {relOut₂ : (tr₁ : Transcript protocol₁) → (t : StmtOut) →
      (tr₂ : Transcript (protocol₂ tr₁.path)) →
      U → W₂ tr₁ t tr₂ → Prop}
    {relOut : (stmt : StmtIn) → (tr : Transcript (protocol₁.append protocol₂)) →
      U → W stmt tr → Prop}
    {draw₁ : PrefixDraw plainRoles ProbComp protocol₁}
    {draw₂ : (tr₁ : Transcript protocol₁) →
      PrefixDraw plainRoles ProbComp (protocol₂ tr₁.path)}
    {ε₁ : PrefixError plainRoles protocol₁}
    {ε₂ : (tr₁ : Transcript protocol₁) →
      PrefixError plainRoles (protocol₂ tr₁.path)}
    (mid : (stmt : StmtIn) → (tr₁ : Transcript protocol₁) → StmtOut)
    (accepted : ∀ stmt tr state t final,
      (some t, final) ∈ support ((simulateQ impl
        (V₁.verify stmt tr).run).run state) →
      t = mid stmt tr)
    (midWitness : ∀ stmt tr₁, WitIn₂ tr₁ (mid stmt tr₁) → Wmid stmt tr₁)
    (outWitness : ∀ stmt tr₁ tr₂,
      W stmt (Generic.Transcript.append protocol₁ protocol₂ tr₁ tr₂) → W₂ tr₁ (mid stmt tr₁) tr₂)
    (h₁ : Verifier.rbrKnowledgeSoundnessPrefixDraw V₁ impl relIn relOut₁ draw₁ ε₁)
    (h₂ : ∀ tr₁, Verifier.rbrKnowledgeSoundnessPrefixDraw
      (V₂ tr₁.path) impl (relMid tr₁) (relOut₂ tr₁) (draw₂ tr₁)
      (ε₂ tr₁))
    (glue : ∀ stmt tr₁ w, relMid tr₁ (mid stmt tr₁) w →
      relOut₁ stmt tr₁ (mid stmt tr₁) (midWitness stmt tr₁ w))
    (hout : ∀ stmt tr₁ tr₂ out original w, HEq out original →
      relOut stmt (Generic.Transcript.append protocol₁ protocol₂ tr₁ tr₂) original w →
      relOut₂ tr₁ (mid stmt tr₁) tr₂ out (outWitness stmt tr₁ tr₂ w)) :
    Verifier.rbrKnowledgeSoundnessPrefixDraw (V₁.append V₂) impl relIn relOut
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
  apply Interactive.rbrKnowledgeSoundnessPrefixDraw_append_prefix plainRoles h₁
    (relMid := fun tr₁ stmt w => gate tr₁ stmt ∧
      ∃ v, relMid tr₁ (mid stmt tr₁) v ∧ midWitness stmt tr₁ v = w)
  · intro tr₁
    obtain ⟨F, hF⟩ := h₂ tr₁
    let G := F.comap (fun stmt => mid stmt tr₁) (fun stmt => midWitness stmt tr₁)
      (fun stmt tr₂ => outWitness stmt tr₁ tr₂)
      (fun stmt tr₂ w h => (decompose stmt tr₁ tr₂ w h).2)
    exact ⟨G.condition (gate tr₁) (fun stmt tr₂ w h => ⟨(decompose stmt tr₁ tr₂ w h).1, h⟩),
      fun stmt => KnowledgeStateFunction.BoundedAtPrefixDraw.condition (hF (mid stmt tr₁))⟩
  · rintro tr₁ stmt w ⟨hg, v, hv, rfl⟩
    obtain ⟨state, t, final, hp, ht⟩ := (Verifier.validAcceptance_iff_support ..).mp hg
    exact (Verifier.validAcceptance_iff_support ..).mpr
      ⟨state, t, final, hp, ht.symm ▸ glue stmt tr₁ v hv⟩

/-- `V₁.append V₂` is round-by-round knowledge sound when `V₁` and every `V₂` are, and `V₁`'s
decision returns the intermediate statement `mid stmt tr₁` without effects. -/
theorem Verifier.rbrKnowledgeSoundnessPrefixDraw_append_of_pure_prefix {ι σ : Type} [Nonempty σ]
    {StmtIn : Type} {ambient : OracleSpec ι}
    {protocol₁ : ProtocolSpec} {protocol₂ : Path protocol₁ → ProtocolSpec}
    {StmtOut : Type} {U : Type}
    {WitIn : StmtIn → Type} {Wmid : StmtIn → Transcript protocol₁ → Type}
    {WitIn₂ : (tr₁ : Transcript protocol₁) →
      StmtOut → Type}
    {W : StmtIn → Transcript (protocol₁.append protocol₂) → Type}
    {W₂ : (tr₁ : Transcript protocol₁) → StmtOut →
      Transcript (protocol₂ tr₁.path) → Type}
    (V₁ : Verifier ambient protocol₁ StmtIn StmtOut) (V₂ : (path : Path protocol₁)
      → Verifier ambient (protocol₂ path) StmtOut U)
    (impl : QueryImpl ambient (StateT σ ProbComp))
    {relIn : (stmt : StmtIn) → WitIn stmt → Prop}
    {relOut₁ : (stmt : StmtIn) → (tr : Transcript protocol₁) → StmtOut
    → Wmid stmt tr → Prop}
    {relMid : (tr₁ : Transcript protocol₁) → (t : StmtOut) → WitIn₂ tr₁ t →
      Prop}
    {relOut₂ : (tr₁ : Transcript protocol₁) → (t : StmtOut) →
      (tr₂ : Transcript (protocol₂ tr₁.path)) →
      U → W₂ tr₁ t tr₂ → Prop}
    {relOut : (stmt : StmtIn) → (tr : Transcript (protocol₁.append protocol₂)) →
      U → W stmt tr → Prop}
    {draw₁ : PrefixDraw plainRoles ProbComp protocol₁}
    {draw₂ : (tr₁ : Transcript protocol₁) →
      PrefixDraw plainRoles ProbComp (protocol₂ tr₁.path)}
    {ε₁ : PrefixError plainRoles protocol₁}
    {ε₂ : (tr₁ : Transcript protocol₁) →
      PrefixError plainRoles (protocol₂ tr₁.path)}
    (mid : (stmt : StmtIn) → (tr₁ : Transcript protocol₁) → StmtOut)
    (decision : ∀ stmt tr, V₁.verify stmt tr = pure (mid stmt tr))
    (midWitness : ∀ stmt tr₁, WitIn₂ tr₁ (mid stmt tr₁) → Wmid stmt tr₁)
    (outWitness : ∀ stmt tr₁ tr₂,
      W stmt (Generic.Transcript.append protocol₁ protocol₂ tr₁ tr₂) → W₂ tr₁ (mid stmt tr₁) tr₂)
    (h₁ : Verifier.rbrKnowledgeSoundnessPrefixDraw V₁ impl relIn relOut₁ draw₁ ε₁)
    (h₂ : ∀ tr₁, Verifier.rbrKnowledgeSoundnessPrefixDraw
      (V₂ tr₁.path) impl (relMid tr₁) (relOut₂ tr₁) (draw₂ tr₁)
      (ε₂ tr₁))
    (glue : ∀ stmt tr₁ w, relMid tr₁ (mid stmt tr₁) w →
      relOut₁ stmt tr₁ (mid stmt tr₁) (midWitness stmt tr₁ w))
    (hout : ∀ stmt tr₁ tr₂ out original w, HEq out original →
      relOut stmt (Generic.Transcript.append protocol₁ protocol₂ tr₁ tr₂) original w →
      relOut₂ tr₁ (mid stmt tr₁) tr₂ out (outWitness stmt tr₁ tr₂ w)) :
    Verifier.rbrKnowledgeSoundnessPrefixDraw (V₁.append V₂) impl relIn relOut
      (combinePrefixDraw plainRoles protocol₁ protocol₂ draw₁ draw₂)
      (combinePrefixDraw (m := fun _ => ℝ≥0∞) plainRoles protocol₁ protocol₂ ε₁ ε₂) := by
  apply Verifier.rbrKnowledgeSoundnessPrefixDraw_append_prefix V₁ V₂ impl mid _ midWitness
    outWitness
    h₁ h₂ glue hout
  intro stmt tr state t final h
  rw [decision] at h
  simp only [OptionT.run_pure, simulateQ_pure, StateT.run_pure, _root_.support_pure,
    Set.mem_singleton_iff,
    Prod.mk.injEq, Option.some.injEq] at h
  exact h.1

/-- `Verifier.rbrKnowledgeSoundnessPrefixDraw_append_prefix` for draws and errors indexed by
challenge node: the composite draw and error are `combineDraw` of the stage draws and errors. -/
theorem Verifier.rbrKnowledgeSoundnessUsing_append {ι σ : Type} [Nonempty σ] {StmtIn : Type}
    {ambient : OracleSpec ι}
    {protocol₁ : ProtocolSpec} {protocol₂ : Path protocol₁ → ProtocolSpec}
    {StmtOut : Type} {U : Type}
    {WitIn : StmtIn → Type} {Wmid : StmtIn → Transcript protocol₁ → Type}
    {WitIn₂ : (tr₁ : Transcript protocol₁) →
      StmtOut → Type}
    {W : StmtIn → Transcript (protocol₁.append protocol₂) → Type}
    {W₂ : (tr₁ : Transcript protocol₁) → StmtOut →
      Transcript (protocol₂ tr₁.path) → Type}
    (V₁ : Verifier ambient protocol₁ StmtIn StmtOut) (V₂ : (path : Path protocol₁)
      → Verifier ambient (protocol₂ path) StmtOut U)
    (impl : QueryImpl ambient (StateT σ ProbComp))
    {relIn : (stmt : StmtIn) → WitIn stmt → Prop}
    {relOut₁ : (stmt : StmtIn) → (tr : Transcript protocol₁) → StmtOut
    → Wmid stmt tr → Prop}
    {relMid : (tr₁ : Transcript protocol₁) → (t : StmtOut) → WitIn₂ tr₁ t →
      Prop}
    {relOut₂ : (tr₁ : Transcript protocol₁) → (t : StmtOut) →
      (tr₂ : Transcript (protocol₂ tr₁.path)) →
      U → W₂ tr₁ t tr₂ → Prop}
    {relOut : (stmt : StmtIn) → (tr : Transcript (protocol₁.append protocol₂)) →
      U → W stmt tr → Prop}
    {draw₁ : QueryImpl (challengeSpec plainRoles protocol₁) ProbComp}
    {draw₂ : (path : Path protocol₁) → QueryImpl (challengeSpec plainRoles (protocol₂ path))
      ProbComp}
    {ε₁ : ChallengeNode plainRoles protocol₁ → ℝ≥0∞}
    {ε₂ : (path : Path protocol₁) → ChallengeNode plainRoles (protocol₂ path) → ℝ≥0∞}
    (mid : (stmt : StmtIn) → (tr₁ : Transcript protocol₁) → StmtOut)
    (accepted : ∀ stmt tr state t final,
      (some t, final) ∈ support ((simulateQ impl
        (V₁.verify stmt tr).run).run state) →
      t = mid stmt tr)
    (midWitness : ∀ stmt tr₁, WitIn₂ tr₁ (mid stmt tr₁) → Wmid stmt tr₁)
    (outWitness : ∀ stmt tr₁ tr₂,
      W stmt (Generic.Transcript.append protocol₁ protocol₂ tr₁ tr₂) → W₂ tr₁ (mid stmt tr₁) tr₂)
    (h₁ : Verifier.rbrKnowledgeSoundnessUsing V₁
    impl relIn relOut₁ draw₁ ε₁)
    (h₂ : ∀ tr₁, Verifier.rbrKnowledgeSoundnessUsing
      (V₂ tr₁.path) impl (relMid tr₁) (relOut₂ tr₁) (draw₂ tr₁.path)
      (ε₂ tr₁.path))
    (glue : ∀ stmt tr₁ w, relMid tr₁ (mid stmt tr₁) w →
      relOut₁ stmt tr₁ (mid stmt tr₁) (midWitness stmt tr₁ w))
    (hout : ∀ stmt tr₁ tr₂ out original w, HEq out original →
      relOut stmt (Generic.Transcript.append protocol₁ protocol₂ tr₁ tr₂) original w →
      relOut₂ tr₁ (mid stmt tr₁) tr₂ out (outWitness stmt tr₁ tr₂ w)) :
    Verifier.rbrKnowledgeSoundnessUsing (V₁.append V₂)
    impl relIn relOut
      ⟨combineDraw plainRoles protocol₁ protocol₂ draw₁ fun path => draw₂ path⟩
      (combineDraw (m := fun _ => ℝ≥0∞) plainRoles protocol₁ protocol₂ ε₁ ε₂) := by
  simpa only [combinePrefixDraw_ofNodes (draw₂ := fun path => draw₂ path),
    combinePrefixError_ofNodes] using
    (Verifier.rbrKnowledgeSoundnessPrefixDraw_append_prefix
      (draw₁ := PrefixDraw.ofNodes plainRoles draw₁)
      (draw₂ := fun tr => PrefixDraw.ofNodes plainRoles (draw₂ tr.path))
      (ε₁ := PrefixError.ofNodes plainRoles ε₁)
      (ε₂ := fun tr => PrefixError.ofNodes plainRoles (ε₂ tr.path))
      V₁ V₂ impl mid accepted midWitness outWitness h₁ h₂ glue hout)

/-- `Verifier.rbrKnowledgeSoundnessPrefixDraw_append_of_pure_prefix` for draws and errors indexed by
challenge node: the composite draw and error are `combineDraw` of the stage draws and errors. -/
theorem Verifier.rbrKnowledgeSoundnessUsing_append_of_pure {ι σ : Type} [Nonempty σ] {StmtIn : Type}
    {ambient : OracleSpec ι}
    {protocol₁ : ProtocolSpec} {protocol₂ : Path protocol₁ → ProtocolSpec}
    {StmtOut : Type} {U : Type}
    {WitIn : StmtIn → Type} {Wmid : StmtIn → Transcript protocol₁ → Type}
    {WitIn₂ : (tr₁ : Transcript protocol₁) →
      StmtOut → Type}
    {W : StmtIn → Transcript (protocol₁.append protocol₂) → Type}
    {W₂ : (tr₁ : Transcript protocol₁) → StmtOut →
      Transcript (protocol₂ tr₁.path) → Type}
    (V₁ : Verifier ambient protocol₁ StmtIn StmtOut) (V₂ : (path : Path protocol₁)
      → Verifier ambient (protocol₂ path) StmtOut U)
    (impl : QueryImpl ambient (StateT σ ProbComp))
    {relIn : (stmt : StmtIn) → WitIn stmt → Prop}
    {relOut₁ : (stmt : StmtIn) → (tr : Transcript protocol₁) → StmtOut
    → Wmid stmt tr → Prop}
    {relMid : (tr₁ : Transcript protocol₁) → (t : StmtOut) → WitIn₂ tr₁ t →
      Prop}
    {relOut₂ : (tr₁ : Transcript protocol₁) → (t : StmtOut) →
      (tr₂ : Transcript (protocol₂ tr₁.path)) →
      U → W₂ tr₁ t tr₂ → Prop}
    {relOut : (stmt : StmtIn) → (tr : Transcript (protocol₁.append protocol₂)) →
      U → W stmt tr → Prop}
    {draw₁ : QueryImpl (challengeSpec plainRoles protocol₁) ProbComp}
    {draw₂ : (path : Path protocol₁) → QueryImpl (challengeSpec plainRoles (protocol₂ path))
      ProbComp}
    {ε₁ : ChallengeNode plainRoles protocol₁ → ℝ≥0∞}
    {ε₂ : (path : Path protocol₁) → ChallengeNode plainRoles (protocol₂ path) → ℝ≥0∞}
    (mid : (stmt : StmtIn) → (tr₁ : Transcript protocol₁) → StmtOut)
    (decision : ∀ stmt tr, V₁.verify stmt tr = pure (mid stmt tr))
    (midWitness : ∀ stmt tr₁, WitIn₂ tr₁ (mid stmt tr₁) → Wmid stmt tr₁)
    (outWitness : ∀ stmt tr₁ tr₂,
      W stmt (Generic.Transcript.append protocol₁ protocol₂ tr₁ tr₂) → W₂ tr₁ (mid stmt tr₁) tr₂)
    (h₁ : Verifier.rbrKnowledgeSoundnessUsing V₁
    impl relIn relOut₁ draw₁ ε₁)
    (h₂ : ∀ tr₁, Verifier.rbrKnowledgeSoundnessUsing
      (V₂ tr₁.path) impl (relMid tr₁) (relOut₂ tr₁) (draw₂ tr₁.path)
      (ε₂ tr₁.path))
    (glue : ∀ stmt tr₁ w, relMid tr₁ (mid stmt tr₁) w →
      relOut₁ stmt tr₁ (mid stmt tr₁) (midWitness stmt tr₁ w))
    (hout : ∀ stmt tr₁ tr₂ out original w, HEq out original →
      relOut stmt (Generic.Transcript.append protocol₁ protocol₂ tr₁ tr₂) original w →
      relOut₂ tr₁ (mid stmt tr₁) tr₂ out (outWitness stmt tr₁ tr₂ w)) :
    Verifier.rbrKnowledgeSoundnessUsing (V₁.append V₂)
    impl relIn relOut
      ⟨combineDraw plainRoles protocol₁ protocol₂ draw₁ fun path => draw₂ path⟩
      (combineDraw (m := fun _ => ℝ≥0∞) plainRoles protocol₁ protocol₂ ε₁ ε₂) := by
  simpa only [combinePrefixDraw_ofNodes (draw₂ := fun path => draw₂ path),
    combinePrefixError_ofNodes] using
    (Verifier.rbrKnowledgeSoundnessPrefixDraw_append_of_pure_prefix
    (draw₁ := PrefixDraw.ofNodes plainRoles draw₁)
      (draw₂ := fun tr => PrefixDraw.ofNodes plainRoles (draw₂ tr.path))
      (ε₁ := PrefixError.ofNodes plainRoles ε₁)
      (ε₂ := fun tr => PrefixError.ofNodes plainRoles (ε₂ tr.path))
      V₁ V₂ impl mid decision midWitness outWitness h₁ h₂ glue hout)

/-- Suppose `V₁.append V₂ compatible` accepts a transcript with an output in `outputLanguage`. Then
`V₁`'s decision accepts the routed prefix data with some intermediate statement `mid`, and `V₂`'s
decision accepts `mid` and the routed suffix data with an output in `outputLanguage`. -/
theorem OracleVerifier.validAcceptance_append {StmtIn : Type}
    {protocol₁ : OracleProtocolSpec} {protocol₂ : Path protocol₁ → OracleProtocolSpec}
    {StmtOut : Type} {U : Type}
    {inputOracles : OracleBundle}
    {middle : OracleBundle}
    {outputOracles : OracleBundle}
    (V₁ : OracleVerifier protocol₁ StmtIn StmtOut inputOracles middle)
    (V₂ : (path : Path protocol₁) → OracleVerifier (protocol₂ path) StmtOut U
      middle outputOracles)
    (compatible : V₁.OutputCompatibility V₂)
    (stmt : StmtIn × inputOracles.Data) (tr : OracleTranscript (protocol₁.append protocol₂))
    (outputLanguage : Set (OracleVerifier.Output U outputOracles))
    (h : (V₁.append V₂ compatible).validAcceptance stmt tr outputLanguage) :
    let v := toView _ tr
    let views := Generic.Transcript.split protocol₁ protocol₂ v
    let data := (stmt.2, viewMessages _ tr)
    ∃ mid out,
      V₁.verifyWith stmt.1 views.1
          ((OracleVerifier.prefixRoute (inputOracles := inputOracles) v).f data) = some mid ∧
      (V₂ views.1.path).verifyWith mid views.2
          ((OracleVerifier.suffixRoute V₁ stmt.1 v).f data) = some out ∧
      (out, ((V₂ views.1.path).outputMap mid views.2).f
        ((OracleVerifier.suffixRoute V₁ stmt.1 v).f data)) ∈ outputLanguage := by
  obtain ⟨out, hr, ho⟩ := (OracleVerifier.validAcceptance_iff_verifyWith ..).mp h
  rw [OracleVerifier.append_verifyWith] at hr
  obtain ⟨mid, hp, hs⟩ := Option.bind_eq_some_iff.mp hr
  have he := compatible.agrees stmt.1 (toView _ tr) ((stmt.2, viewMessages _ tr)) mid hp
  change (out, (compatible.outputMap stmt.1 _).f _) ∈ outputLanguage at ho
  rw [he] at ho
  exact ⟨mid, out, hp, hs, ho⟩

end Interactive
