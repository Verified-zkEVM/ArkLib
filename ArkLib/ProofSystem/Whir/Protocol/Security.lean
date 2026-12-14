/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import ArkLib.ProofSystem.Whir.Protocol.CloseSecurity
public import ArkLib.ProofSystem.Whir.Protocol.OverflowSecurity

/-!
# Round-by-round knowledge soundness of the generic WHIR protocol

This module proves round-by-round knowledge soundness of the generic WHIR protocol
(`ArkLib.ProofSystem.Whir.Protocol.Chain`) from named, computable knowledge state functions.
The generic composition follows the argument of [ACFY24], Theorem 5.2.

The input relation `whirInRel` asks that the claim holds on the message and that the message is a
candidate for the committed word: its interleaved encoding agrees with the word on at least `A`
positions. This definition works for any evaluable code. For the single-row representation
on a smooth coset FFT domain of size `2 ^ n`, with width `c ≤ n` and the `powMultilinear`
encoding, `Whir.mem_constrainedCode_iff` identifies the encoded messages satisfying a claim
with the corresponding constrained Reed–Solomon code. The
output relation `whirOutRel` is the output relation of the terminal stage: in the deferred mode it
asks that the final claim holds on the low coefficients, and in the direct mode it asks nothing.

The closing extractor rejoins the low and high coefficients and calls `supportedLoopExtract`.
The telescope combines each level with its suffix using `bindKnowledgeStateFunction`. The same
construction joins the telescope to the closing stage. Each `*_extractAlong` theorem identifies
the resulting extractor.

`WhirBounds` contains the executable search parameters. The node bounds use `WhirErrors`,
with index zero for closing and successive indices for the levels in transcript order.
The state function takes the proof `WhirTerminal` and the predicate `Marks`. Lean erases both
when it compiles the extractor.

## Main definitions

* `Whir.whirInRel`, `Whir.whirOutRel`: the input and output relations.
* `Whir.closeEndEvents`, `Whir.tailError`: bad transitions and errors of the optional tail.
* `Whir.CloseBounds`, `Whir.CloseSecurity`: the bounds and hypotheses of the closing stage.
* `Whir.closeBadEvents`, `Whir.closeExtract`, `Whir.closeStageKnowledgeStateFunction`: the state
  function of the closing stage.
* `Whir.Levels.Bounds`, `Whir.Levels.outThr`, `Whir.Levels.Secure`: the bounds and hypotheses of a
  telescope.
* `Whir.whirLevelsKnowledgeStateFunction`, `Whir.whirKnowledgeStateFunction`: the composed state
  functions.
* `Whir.closeRbrError`, `Whir.whirLevelsRbrError`, `Whir.whirRbrError`: the errors, node by node.
* `Whir.closeErrorSum`, `Whir.whirLevelsErrorSum`, `Whir.whirErrorSum`: their sums along a path.

## Main statements

* `Whir.whirInRel_iff`: the input relation unfolds to the claim and the agreement.
* `Whir.closeStageKnowledgeStateFunction_extractAlong`,
  `Whir.whirLevelsKnowledgeStateFunction_extractAlong`,
  `Whir.whirKnowledgeStateFunction_extractAlong`: the extractors, computed.
* `Whir.closeStageKnowledgeStateFunction_locallyBounded`,
  `Whir.whirLevelsKnowledgeStateFunction_locallyBounded`,
  `Whir.whirKnowledgeStateFunction_locallyBounded`: the local bounds.
* `Whir.whir_rbrKnowledgeSoundness`: round-by-round knowledge soundness of WHIR.
* `Whir.whirRbrError_sum_le`: the errors along a path sum to at most the sum of the level errors
  and the closing error.

## References

* [Arnon, G., Chiesa, A., Fenzi, G., and Yogev, E., *WHIR: Reed–Solomon Proximity Testing
    with Super-Fast Verification*][ACFY24]
-/

@[expose] public section

namespace Whir

open Interactive Interactive.Choreo OracleComp PFunctor Finset
open scoped ENNReal NNReal

/-! ## The levels -/

section Levels

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

/-- Uniform local bounds compose when the suffix sampler can vary with the prefix path. -/
private theorem boundedUniform_bind {In Mid Out : OracleBundle} {X Y Z P Q R A B C : Type}
    {p q : OracleProtocolSpec} (s : Choreo.OracleScript X In Y Mid p P Q)
    (t : Choreo.OracleScript Y Mid Z Out q Q R) {r : X × In.Data → A → Prop}
    {m : Y × Mid.Data → B → Prop} {z : Z × Out.Data → C → Prop}
    {G : (oracleVerifier s).KnowledgeStateFunction (W := fun _ _ => B) r (fun _ _ => m)}
    {H : (oracleVerifier t).KnowledgeStateFunction (W := fun _ _ => C) m (fun _ _ => z)}
    {e : ChallengeNode oracleRoles p → ℝ≥0∞} {f : ChallengeNode oracleRoles q → ℝ≥0∞}
    (hg : ∀ u : HasUniformChallenges p, KnowledgeStateFunction.LocallyBoundedOfNodes G
      ⟨u.uniform.draw⟩ e)
    (hh : ∀ u : HasUniformChallenges q, KnowledgeStateFunction.LocallyBoundedOfNodes H
      ⟨u.uniform.draw⟩ f)
    (u : UniformChallenges (p.append fun _ => q)) :
    KnowledgeStateFunction.LocallyBoundedOfNodes (bindKnowledgeStateFunction s t G H)
      ⟨u.draw⟩ (combineDraw (m := fun _ => ℝ≥0∞) oracleRoles p (fun _ => q) e fun _ => f) := by
  obtain ⟨v, w, rfl⟩ := split_uniform p q u
  rw [UniformChallenges.draw_append]
  exact locallyBoundedOfNodes_bindPathKnowledgeStateFunction (p₂ := fun _ => q)
    s (fun _ => t) _ _ G (fun _ => H) _ _ (hg ⟨v⟩) fun path => hh ⟨w path⟩

/-- **The bounds of a telescope** from the threshold `Ain` of the first word: for each level, the
threshold of its new word and its bounds. -/
def Levels.Bounds {D Df : FinDomain} {k kf n nf : ℕ} {C : EvaluableCode F n D.carrier}
    {Cf : EvaluableCode F nf Df.carrier} : Levels F D k C Df kf Cf → ℕ → Type
  | .nil _, _ => Unit
  | .cons L rest, Ain => (Amid : ℕ) × LevelBounds L Ain Amid × rest.Bounds Amid
  | .overflow L rest, Ain => (Amid : ℕ) × OverflowBounds L Ain Amid × rest.Bounds Amid

/-- **The threshold of the last word** of a telescope with the bounds `Ps`: the first threshold
with no level, and the threshold of the last level otherwise. -/
def Levels.outThr {D Df : FinDomain} {k kf n nf : ℕ} {C : EvaluableCode F n D.carrier}
    {Cf : EvaluableCode F nf Df.carrier} :
    (Ls : Levels F D k C Df kf Cf) → (Ain : ℕ) → Ls.Bounds Ain → ℕ
  | .nil _, Ain, _ => Ain
  | .cons _ rest, _, Ps => rest.outThr Ps.1 Ps.2.2
  | .overflow _ rest, _, Ps => rest.outThr Ps.1 Ps.2.2

/-- A proof-only predicate on the stage, fold index and conditional exceptional rate.
Stage zero is the close. Stages one and up are the levels in order. -/
abbrev Marks := ℕ → ℕ → ℝ≥0∞ → Prop

/-- Numerical bounds indexed by stage, with the same numbering as `Marks`. -/
abbrev WhirErrors := ℕ → StageErrors

/-- The policy for marking exceptional prefixes at all stages. -/
def WhirErrors.mark (es : WhirErrors) : Marks := fun i => (es i).mark

/-- **The hypotheses of round-by-round knowledge soundness of a telescope**: every level satisfies
the ordinary or overflow security hypotheses with its bounds. -/
def Levels.Secure {D Df : FinDomain} {k kf n nf : ℕ} {C : EvaluableCode F n D.carrier}
    {Cf : EvaluableCode F nf Df.carrier} :
    (Ls : Levels F D k C Df kf Cf) → (Ain : ℕ) → Ls.Bounds Ain → WhirErrors → Prop
  | .nil _, _, _, _ => True
  | .cons L rest, _, Ps, es =>
    LevelSecurity L Ps.2.1 (es 0) ∧ rest.Secure Ps.1 Ps.2.2 (es ∘ Nat.succ)
  | .overflow L rest, _, Ps, es =>
    OverflowSecurity L Ps.2.1 (es 0) ∧ rest.Secure Ps.1 Ps.2.2 (es ∘ Nat.succ)

/-- Terminal correctness requires only the existence of certificates. The numerical
estimates are absent from the executable state function. -/
def Levels.Terminal {D Df : FinDomain} {k kf n nf : ℕ} {C : EvaluableCode F n D.carrier}
    {Cf : EvaluableCode F nf Df.carrier} :
    (Ls : Levels F D k C Df kf Cf) → (Ain : ℕ) → Ls.Bounds Ain → Prop
  | .nil _, _, _ => True
  | .cons L rest, _, Ps => (∃ e, LevelSecurity L Ps.2.1 e) ∧ rest.Terminal Ps.1 Ps.2.2
  | .overflow L rest, _, Ps => (∃ e, OverflowSecurity L Ps.2.1 e) ∧ rest.Terminal Ps.1 Ps.2.2

/-- Forget the numerical estimates of the certified telescope. -/
theorem Levels.Secure.terminal {D Df : FinDomain} {k kf n nf : ℕ}
    {C : EvaluableCode F n D.carrier} {Cf : EvaluableCode F nf Df.carrier}
    {Ls : Levels F D k C Df kf Cf} {A : ℕ} {Ps : Ls.Bounds A} {es : WhirErrors}
    (hs : Ls.Secure A Ps es) : Ls.Terminal A Ps := by
  induction Ls generalizing A es with
  | nil => trivial
  | cons L rest ih | overflow L rest ih => exact ⟨⟨es 0, hs.1⟩, ih hs.2⟩

/-- **The extractor of a telescope.** With no level it is the identity. With a level it extracts
the next message from the suffix. An ordinary level then applies `levelExtract`. A split level
uses `overflowExtract` to rejoin the high part, undo the folds and trim the working rows. -/
def whirLevelsExtract (elems : List F) {D Df : FinDomain} {k kf n nf : ℕ}
    {C : EvaluableCode F n D.carrier} {Cf : EvaluableCode F nf Df.carrier} :
    (Ls : Levels F D k C Df kf Cf) → (Ain : ℕ) → Ls.Bounds Ain →
      LinearClaim F (k + n) × (wordSlot F D.carrier k).bundle.Data →
      OracleTranscript (whirLevelsSpec Ls) → (Fin (2 ^ (kf + nf)) → F) → Fin (2 ^ (k + n)) → F
  | .nil _, _, _, _, _, w => w
  | .cons L rest, _, Ps, x, tr, w =>
    let sp := Generic.Transcript.split (levelSpec L) (fun _ => whirLevelsSpec rest) tr
    let y := (((oracleAccepts (levelStep L)).claim x sp.1).1,
      ((oracleAccepts (levelStep L)).claim x sp.1).2)
    levelExtract L Ps.2.1 elems x sp.1 (whirLevelsExtract elems rest Ps.1 Ps.2.2 y sp.2 w)
  | .overflow L rest, _, Ps, x, tr, w =>
    let sp := Generic.Transcript.split (overflowSpec L) (fun _ => whirLevelsSpec rest) tr
    let y := (((oracleAccepts (overflowStep L)).claim x sp.1).1,
      ((oracleAccepts (overflowStep L)).claim x sp.1).2)
    overflowExtract L Ps.2.1 elems x sp.1 (whirLevelsExtract elems rest Ps.1 Ps.2.2 y sp.2 w)

/-- **The state function of a telescope**, from `wordRel C k Ain` to `wordRel Cf kf (outThr ..)`.
With no level it is the bad-event state function with no event and the identity extractor. With a
level it is `bindKnowledgeStateFunction` of the state function of the level and that of the
rest. -/
def whirLevelsKnowledgeStateFunction (elems : List F) (helems : ∀ a, a ∈ elems)
    {D Df : FinDomain} {k kf n nf : ℕ} {C : EvaluableCode F n D.carrier}
    {Cf : EvaluableCode F nf Df.carrier} :
    (Ls : Levels F D k C Df kf Cf) → (Ain : ℕ) → (Ps : Ls.Bounds Ain) →
      Marks → Ls.Terminal Ain Ps →
      (oracleVerifier (whirLevels Ls)).KnowledgeStateFunction
        (W := fun _ _ => Fin (2 ^ (kf + nf)) → F) (wordRel C k Ain)
        (fun _ _ => wordRel Cf kf (Ls.outThr Ain Ps))
  | .nil C, Ain, _, _, _ =>
    badEventsKnowledgeStateFunction (whirLevels (.nil C)) (wordRel C k Ain) (wordRel C k Ain)
      (fun _ => .done) (fun _ _ w => w) fun _ _ _ _ hout => Or.inl hout
  | .cons L rest, _, Ps, mark, hs =>
    bindKnowledgeStateFunction (levelStep L) (whirLevels rest)
      (levelStepKnowledgeStateFunction L Ps.2.1 (mark 0) hs.1 elems helems)
      (whirLevelsKnowledgeStateFunction elems helems rest Ps.1 Ps.2.2 (mark ∘ Nat.succ) hs.2)
  | .overflow L rest, _, Ps, mark, hs =>
    bindKnowledgeStateFunction (overflowStep L) (whirLevels rest)
      (overflowStepKnowledgeStateFunction L Ps.2.1 (mark 0) hs.1 elems helems)
      (whirLevelsKnowledgeStateFunction elems helems rest Ps.1 Ps.2.2 (mark ∘ Nat.succ) hs.2)

/-- **The extractor of the state function of a telescope is `whirLevelsExtract`**, along every
transcript. -/
theorem whirLevelsKnowledgeStateFunction_extractAlong (elems : List F) (helems : ∀ a, a ∈ elems)
    {D Df : FinDomain} {k kf n nf : ℕ} {C : EvaluableCode F n D.carrier}
    {Cf : EvaluableCode F nf Df.carrier} :
    (Ls : Levels F D k C Df kf Cf) → (Ain : ℕ) → (Ps : Ls.Bounds Ain) →
    (mark : Marks) → (hs : Ls.Terminal Ain Ps) →
    (x : LinearClaim F (k + n) × (wordSlot F D.carrier k).bundle.Data) →
    (tr : OracleTranscript (whirLevelsSpec Ls)) → (w : Fin (2 ^ (kf + nf)) → F) →
    (whirLevelsKnowledgeStateFunction elems helems Ls Ain Ps mark hs).extractAlong x tr w =
      some (whirLevelsExtract elems Ls Ain Ps x tr w)
  | .nil _, _, _, _, _, x, tr, w =>
     badEventsKnowledgeStateFunction_extractAlong _ _ _ _ _ _ x tr w
  | .cons L rest, _, Ps, mark, hs, x, tr, w => by
    obtain ⟨tr₁, tr₂, rfl⟩ : ∃ tr₁ tr₂,
        tr = Generic.Transcript.append (levelSpec L) (fun _ => whirLevelsSpec rest) tr₁ tr₂ :=
      ⟨_, _, (Generic.Transcript.append_split _ _ tr).symm⟩
    have h := bindKnowledgeStateFunction_extractAlong (levelStep L) (whirLevels rest)
      (levelStepKnowledgeStateFunction L Ps.2.1 (mark 0) hs.1 elems helems)
      (whirLevelsKnowledgeStateFunction elems helems rest Ps.1 Ps.2.2 (mark ∘ Nat.succ) hs.2)
      x tr₁ tr₂ w
    rw [whirLevelsKnowledgeStateFunction_extractAlong, Option.bind_some,
      levelStepKnowledgeStateFunction_extractAlong] at h
    refine h.trans ?_
    simp only [whirLevelsExtract, Generic.Transcript.split_append]
  | .overflow L rest, _, Ps, mark, hs, x, tr, w => by
    obtain ⟨tr₁, tr₂, rfl⟩ : ∃ tr₁ tr₂,
        tr = Generic.Transcript.append (overflowSpec L) (fun _ => whirLevelsSpec rest) tr₁ tr₂ :=
      ⟨_, _, (Generic.Transcript.append_split _ _ tr).symm⟩
    have h := bindKnowledgeStateFunction_extractAlong (overflowStep L) (whirLevels rest)
      (overflowStepKnowledgeStateFunction L Ps.2.1 (mark 0) hs.1 elems helems)
      (whirLevelsKnowledgeStateFunction elems helems rest Ps.1 Ps.2.2 (mark ∘ Nat.succ) hs.2)
      x tr₁ tr₂ w
    rw [whirLevelsKnowledgeStateFunction_extractAlong, Option.bind_some,
      overflowStepKnowledgeStateFunction_extractAlong] at h
    refine h.trans ?_
    simp only [whirLevelsExtract, Generic.Transcript.split_append]

/-- Each challenge in the telescope receives its level's error. Ordinary levels use
`levelRbrError`. Split levels use `overflowRbrError`, including any padding check. -/
noncomputable def whirLevelsRbrError {D Df : FinDomain} {k kf n nf : ℕ}
    {C : EvaluableCode F n D.carrier} {Cf : EvaluableCode F nf Df.carrier} :
    (Ls : Levels F D k C Df kf Cf) → (Ain : ℕ) → Ls.Bounds Ain → WhirErrors →
      ChallengeNode oracleRoles (whirLevelsSpec Ls) → ℝ≥0∞
  | .nil _, _, _, _ => fun _ => 0
  | .cons L rest, _, Ps, es =>
    combineDraw (m := fun _ => ℝ≥0∞) oracleRoles (levelSpec L) (fun _ => whirLevelsSpec rest)
      (levelRbrError L Ps.2.1 (es 0)) fun _ =>
        whirLevelsRbrError rest Ps.1 Ps.2.2 (es ∘ Nat.succ)
  | .overflow L rest, _, Ps, es =>
    combineDraw (m := fun _ => ℝ≥0∞) oracleRoles (overflowSpec L) (fun _ => whirLevelsSpec rest)
      (overflowRbrError L Ps.2.1 (es 0)) fun _ =>
        whirLevelsRbrError rest Ps.1 Ps.2.2 (es ∘ Nat.succ)

/-- Sum `levelErrorSum` for ordinary levels and `overflowErrorSum` for split levels. -/
noncomputable def whirLevelsErrorSum {D Df : FinDomain} {k kf n nf : ℕ}
    {C : EvaluableCode F n D.carrier} {Cf : EvaluableCode F nf Df.carrier} :
    (Ls : Levels F D k C Df kf Cf) → (Ain : ℕ) → Ls.Bounds Ain → WhirErrors → ℝ≥0∞
  | .nil _, _, _, _ => 0
  | .cons L rest, _, Ps, es =>
    levelErrorSum L Ps.2.1 (es 0) + whirLevelsErrorSum rest Ps.1 Ps.2.2 (es ∘ Nat.succ)
  | .overflow L rest, _, Ps, es =>
    overflowErrorSum L Ps.2.1 (es 0) + whirLevelsErrorSum rest Ps.1 Ps.2.2 (es ∘ Nat.succ)

omit [DecidableEq F] in
/-- **The errors along a path of a telescope** sum to at most `whirLevelsErrorSum`. -/
theorem whirLevelsRbrError_sum_le {D Df : FinDomain} {k kf n nf : ℕ}
    {C : EvaluableCode F n D.carrier} {Cf : EvaluableCode F nf Df.carrier} :
    (Ls : Levels F D k C Df kf Cf) → (Ain : ℕ) → (Ps : Ls.Bounds Ain) →
      (es : WhirErrors) → (path : FreeM.Path (whirLevelsSpec Ls)) →
      ∑ c ∈ challengeNodesOn oracleRoles (whirLevelsSpec Ls) path,
        whirLevelsRbrError Ls Ain Ps es c ≤ whirLevelsErrorSum Ls Ain Ps es
  | .nil _, _, _, _, _ => by simp [whirLevelsRbrError, whirLevelsErrorSum]
  | .cons L rest, _, Ps, es, path =>
    (sum_challengeNodesOn_combineDraw (levelSpec L) (fun _ => whirLevelsSpec rest) _ _
      path).le.trans (add_le_add (levelRbrError_sum_le L Ps.2.1 (es 0) _)
        (whirLevelsRbrError_sum_le rest Ps.1 Ps.2.2 (es ∘ Nat.succ) _))
  | .overflow L rest, _, Ps, es, path =>
    (sum_challengeNodesOn_combineDraw (overflowSpec L) (fun _ => whirLevelsSpec rest) _ _
      path).le.trans (add_le_add (overflowRbrError_sum_le L Ps.2.1 (es 0) _)
        (whirLevelsRbrError_sum_le rest Ps.1 Ps.2.2 (es ∘ Nat.succ) _))

/-- **The state function of a telescope is locally bounded**, with the uniform sampler and the
errors `whirLevelsRbrError`. -/
theorem whirLevelsKnowledgeStateFunction_locallyBounded (elems : List F)
    (helems : ∀ a, a ∈ elems) {D Df : FinDomain} {k kf n nf : ℕ}
    {C : EvaluableCode F n D.carrier} {Cf : EvaluableCode F nf Df.carrier}
    (Ls : Levels F D k C Df kf Cf) [HasUniformChallenges (whirLevelsSpec Ls)] (Ain : ℕ)
    (Ps : Ls.Bounds Ain) (es : WhirErrors) (hs : Ls.Secure Ain Ps es) :
    KnowledgeStateFunction.LocallyBoundedOfNodes
      (whirLevelsKnowledgeStateFunction elems helems Ls Ain Ps es.mark hs.terminal)
      ⟨uniformDraw (whirLevelsSpec Ls)⟩ (whirLevelsRbrError Ls Ain Ps es) := by
  rename_i u
  revert u Ain es
  induction Ls with
  | nil C =>
    intro _ _ _ _ _ _ _ _ spine
    cases spine
  | cons L rest ih =>
    intro u Ain Ps es hs
    exact boundedUniform_bind (levelStep L) (whirLevels rest)
      (fun _ => levelStepKnowledgeStateFunction_locallyBounded L Ps.2.1 (es 0) hs.1 elems helems)
      (fun v => @ih v _ Ps.2.2 _ hs.2) u.uniform
  | overflow L rest ih =>
    intro u Ain Ps es hs
    exact boundedUniform_bind (overflowStep L) (whirLevels rest)
      (fun _ => overflowStepKnowledgeStateFunction_locallyBounded L Ps.2.1 (es 0) hs.1 elems helems)
      (fun v => @ih v _ Ps.2.2 _ hs.2) u.uniform

end Levels

/-! ## The protocol -/

section Whir

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {D : FinDomain} {k n : ℕ}
  {C : EvaluableCode F n D.carrier}

/-- **The bounds of WHIR** from the threshold `A` of the first word. Each stage
specifies its encoding, degree bound and list sizes. Probability estimates use `WhirErrors`. -/
structure WhirBounds (W : WhirSpec F D k C) (A : ℕ) : Type where
  /-- The bounds of the levels. -/
  levels : W.levels.Bounds A
  /-- The bounds of the closing stage. -/
  close : CloseBounds W.close (W.levels.outThr A levels)

/-- **The hypotheses of round-by-round knowledge soundness of WHIR**: the levels are secure and
the closing stage is secure. -/
structure WhirSecurity (W : WhirSpec F D k C) {A : ℕ} (P : WhirBounds W A)
    (es : WhirErrors) : Prop where
  /-- The levels are secure. -/
  levels : W.levels.Secure A P.levels (es ∘ Nat.succ)
  /-- The closing stage is secure. -/
  close : CloseSecurity W.close P.close (es 0)

/-- Proof of terminal correctness for each stage, independent of all numerical estimates. -/
structure WhirTerminal (W : WhirSpec F D k C) {A : ℕ} (P : WhirBounds W A) : Prop where
  /-- Every level has a certificate. -/
  levels : W.levels.Terminal A P.levels
  /-- The closing stage has a certificate. -/
  close : ∃ e, CloseSecurity W.close P.close e

variable {A : ℕ}

/-- A security certificate supplies the proof argument of the executable extractor. -/
theorem WhirSecurity.terminal {W : WhirSpec F D k C} {P : WhirBounds W A} {es : WhirErrors}
    (h : WhirSecurity W P es) : WhirTerminal W P :=
  ⟨h.levels.terminal, es 0, h.close⟩

/-- **The extractor of WHIR.** It extracts the message of the last word with `closeExtract` from
the transcript of the closing stage, and then the first message with `whirLevelsExtract`. -/
def whirExtract (W : WhirSpec F D k C) (P : WhirBounds W A) (elems : List F)
    (x : LinearClaim F (k + n) × (wordSlot F D.carrier k).bundle.Data)
    (tr : OracleTranscript (whirSpec W)) (w : Unit) : Fin (2 ^ (k + n)) → F :=
  let sp := Generic.Transcript.split (whirLevelsSpec W.levels) (fun _ => closeSpec W.close) tr
  let y := (((oracleAccepts (whirLevels W.levels)).claim x sp.1).1,
    ((oracleAccepts (whirLevels W.levels)).claim x sp.1).2)
  whirLevelsExtract elems W.levels A P.levels x sp.1 (closeExtract W.close P.close elems y sp.2 w)

/-- **The state function of WHIR**, from `whirInRel C k A` to `whirOutRel`:
`bindKnowledgeStateFunction` of the state function of the levels and that of the closing
stage. -/
def whirKnowledgeStateFunction (W : WhirSpec F D k C) (P : WhirBounds W A)
    (mark : Marks) (hsec : WhirTerminal W P) (elems : List F) (helems : ∀ a, a ∈ elems) :
    (oracleVerifier (whir W)).KnowledgeStateFunction (W := fun _ _ => Unit)
      (whirInRel C k A) (fun _ _ => whirOutRel W.close.terminalMode) :=
  bindKnowledgeStateFunction (whirLevels W.levels) (closeStage W.close)
    (whirLevelsKnowledgeStateFunction elems helems W.levels A P.levels
      (mark ∘ Nat.succ) hsec.levels)
    (closeStageKnowledgeStateFunction W.close P.close (mark 0) hsec.close elems helems)

/-- **The extractor of the state function of WHIR is `whirExtract`**, along every transcript. -/
theorem whirKnowledgeStateFunction_extractAlong (W : WhirSpec F D k C) (P : WhirBounds W A)
    (mark : Marks) (hsec : WhirTerminal W P) (elems : List F) (helems : ∀ a, a ∈ elems)
    (x : LinearClaim F (k + n) × (wordSlot F D.carrier k).bundle.Data)
    (tr : OracleTranscript (whirSpec W)) (w : Unit) :
    (whirKnowledgeStateFunction W P mark hsec elems helems).extractAlong x tr w =
      some (whirExtract W P elems x tr w) := by
  obtain ⟨tr₁, tr₂, rfl⟩ : ∃ tr₁ tr₂, tr = Generic.Transcript.append (whirLevelsSpec W.levels)
      (fun _ => closeSpec W.close) tr₁ tr₂ :=
    ⟨_, _, (Generic.Transcript.append_split _ _ tr).symm⟩
  have h := bindKnowledgeStateFunction_extractAlong (whirLevels W.levels) (closeStage W.close)
    (whirLevelsKnowledgeStateFunction elems helems W.levels A P.levels
      (mark ∘ Nat.succ) hsec.levels)
    (closeStageKnowledgeStateFunction W.close P.close (mark 0) hsec.close elems helems) x tr₁ tr₂ w
  rw [closeStageKnowledgeStateFunction_extractAlong, Option.bind_some,
    whirLevelsKnowledgeStateFunction_extractAlong] at h
  refine h.trans ?_
  simp only [whirExtract, Generic.Transcript.split_append]

/-- **The round-by-round error of WHIR**, node by node: `whirLevelsRbrError` on the levels and
`closeRbrError` on the closing stage. -/
noncomputable def whirRbrError (W : WhirSpec F D k C) (P : WhirBounds W A) (es : WhirErrors) :
    ChallengeNode oracleRoles (whirSpec W) → ℝ≥0∞ :=
  combineDraw (m := fun _ => ℝ≥0∞) oracleRoles (whirLevelsSpec W.levels)
    (fun _ => closeSpec W.close) (whirLevelsRbrError W.levels A P.levels (es ∘ Nat.succ))
    fun _ => closeRbrError W.close P.close (es 0)

/-- **The sum of the errors of WHIR**: the errors of the levels and of the closing stage. -/
noncomputable def whirErrorSum (W : WhirSpec F D k C) (P : WhirBounds W A) (es : WhirErrors) :
    ℝ≥0∞ :=
  whirLevelsErrorSum W.levels A P.levels (es ∘ Nat.succ) + closeErrorSum W.close P.close (es 0)

omit [DecidableEq F] in
/-- The full path bound adds `levelErrorSum` for each ordinary level, `overflowErrorSum` for
each split level and `closeErrorSum` for the closing stage. -/
theorem whirRbrError_sum_le (W : WhirSpec F D k C) (P : WhirBounds W A) (es : WhirErrors)
    (path : FreeM.Path (whirSpec W)) :
    ∑ c ∈ challengeNodesOn oracleRoles (whirSpec W) path, whirRbrError W P es c ≤
      whirErrorSum W P es := by
  rw [whirRbrError, sum_challengeNodesOn_combineDraw]
  exact add_le_add (whirLevelsRbrError_sum_le _ _ _ _ _) (closeRbrError_sum_le _ _ _ _)

/-- **The state function of WHIR is locally bounded**, with the uniform sampler and the errors
`whirRbrError`. -/
theorem whirKnowledgeStateFunction_locallyBounded (W : WhirSpec F D k C)
    [HasUniformChallenges (whirSpec W)] (P : WhirBounds W A) (es : WhirErrors)
    (hsec : WhirSecurity W P es)
    (elems : List F) (helems : ∀ a, a ∈ elems) :
    KnowledgeStateFunction.LocallyBoundedOfNodes
      (whirKnowledgeStateFunction W P es.mark hsec.terminal elems helems)
      ⟨uniformDraw (whirSpec W)⟩ (whirRbrError W P es) := by
  exact boundedUniform_bind (whirLevels W.levels) (closeStage W.close)
    (fun _ => whirLevelsKnowledgeStateFunction_locallyBounded elems helems W.levels A
      P.levels (es ∘ Nat.succ) hsec.levels)
    (fun _ => closeStageKnowledgeStateFunction_locallyBounded W.close P.close (es 0) hsec.close
      elems helems) _

/-- **Round-by-round knowledge soundness of WHIR** from
`whirInRel C k A` to `whirOutRel`, with the uniform sampler and the errors `whirRbrError`. It is
derived from the named state function `whirKnowledgeStateFunction` and its local bound. Along every
path the errors sum to at most `whirErrorSum` (`whirRbrError_sum_le`). -/
theorem whir_rbrKnowledgeSoundness (W : WhirSpec F D k C) [HasUniformChallenges (whirSpec W)]
    (P : WhirBounds W A) (es : WhirErrors) (hsec : WhirSecurity W P es) :
    (oracleVerifier (whir W)).rbrKnowledgeSoundnessOfNodes (whirInRel C k A)
      (fun _ _ => whirOutRel W.close.terminalMode) ⟨uniformDraw (whirSpec W)⟩
      (whirRbrError W P es) := by
  have helems : ∀ a : F, a ∈ (Finset.univ : Finset F).toList := fun a => by simp
  exact (OracleVerifier.rbrKnowledgeSoundnessOfNodes_iff_exists_locallyBounded ..).mpr
    ⟨whirKnowledgeStateFunction W P es.mark hsec.terminal _ helems,
      whirKnowledgeStateFunction_locallyBounded W P es hsec _ helems⟩

end Whir

end Whir
