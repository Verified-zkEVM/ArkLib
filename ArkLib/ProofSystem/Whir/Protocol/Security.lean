/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import ArkLib.Interactive.Choreo.Moves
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
* `Whir.levelMoves`, `Whir.overflowMoves`, `Whir.closeMoves`, `Whir.whirLevelsMoves`,
  `Whir.whirMoves`: the number of moves of every transcript, by stage.
* `Whir.levelChallenges`, `Whir.overflowChallenges`, `Whir.closeChallenges`,
  `Whir.whirLevelsChallenges`, `Whir.whirChallenges`: the number of challenges on every path, by
  stage.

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
* `Whir.length_completeSpine_le_whirMoves`: every transcript has at most `whirMoves W` moves.
* `Whir.card_challengeNodesOn_le_whirChallenges`: every path meets at most `whirChallenges W`
  challenges.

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
    (hg : ∀ u : HasUniformChallenges p, KnowledgeStateFunction.LocallyBounded G
      ⟨u.uniform.draw⟩ e)
    (hh : ∀ u : HasUniformChallenges q, KnowledgeStateFunction.LocallyBounded H
      ⟨u.uniform.draw⟩ f)
    (u : UniformChallenges (p.append fun _ => q)) :
    KnowledgeStateFunction.LocallyBounded (bindKnowledgeStateFunction s t G H)
      ⟨u.draw⟩ (combineDraw (m := fun _ => ℝ≥0∞) oracleRoles p (fun _ => q) e fun _ => f) := by
  obtain ⟨v, w, rfl⟩ := split_uniform p q u
  rw [UniformChallenges.draw_append]
  exact locallyBounded_bindPathKnowledgeStateFunction (p₂ := fun _ => q)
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
def whirLevelsExtract {D Df : FinDomain} {k kf n nf : ℕ}
    {C : EvaluableCode F n D.carrier} {Cf : EvaluableCode F nf Df.carrier} :
    (Ls : Levels F D k C Df kf Cf) → (Ain : ℕ) → Ls.Bounds Ain →
      LinearClaim F (k + n) × (wordSlot F D.carrier k).bundle.Data →
      OracleTranscript (whirLevelsSpec Ls) → (Fin (2 ^ (kf + nf)) → F) → Fin (2 ^ (k + n)) → F
  | .nil _, _, _, _, _, w => w
  | .cons L rest, _, Ps, x, tr, w =>
    let sp := Generic.Transcript.split (levelSpec L) (fun _ => whirLevelsSpec rest) tr
    let y := (((oracleAccepts (levelStep L)).claim x sp.1).1,
      ((oracleAccepts (levelStep L)).claim x sp.1).2)
    levelExtract L Ps.2.1 x sp.1 (whirLevelsExtract rest Ps.1 Ps.2.2 y sp.2 w)
  | .overflow L rest, _, Ps, x, tr, w =>
    let sp := Generic.Transcript.split (overflowSpec L) (fun _ => whirLevelsSpec rest) tr
    let y := (((oracleAccepts (overflowStep L)).claim x sp.1).1,
      ((oracleAccepts (overflowStep L)).claim x sp.1).2)
    overflowExtract L Ps.2.1 x sp.1 (whirLevelsExtract rest Ps.1 Ps.2.2 y sp.2 w)

/-- **The state function of a telescope**, from `wordRel C k Ain` to `wordRel Cf kf (outThr ..)`.
With no level it is the bad-event state function with no event and the identity extractor. With a
level it is `bindKnowledgeStateFunction` of the state function of the level and that of the
rest. -/
def whirLevelsKnowledgeStateFunction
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
      (levelStepKnowledgeStateFunction L Ps.2.1 (mark 0) hs.1)
      (whirLevelsKnowledgeStateFunction rest Ps.1 Ps.2.2 (mark ∘ Nat.succ) hs.2)
  | .overflow L rest, _, Ps, mark, hs =>
    bindKnowledgeStateFunction (overflowStep L) (whirLevels rest)
      (overflowStepKnowledgeStateFunction L Ps.2.1 (mark 0) hs.1)
      (whirLevelsKnowledgeStateFunction rest Ps.1 Ps.2.2 (mark ∘ Nat.succ) hs.2)

/-- **The extractor of the state function of a telescope is `whirLevelsExtract`**, along every
transcript. -/
theorem whirLevelsKnowledgeStateFunction_extractAlong
    {D Df : FinDomain} {k kf n nf : ℕ} {C : EvaluableCode F n D.carrier}
    {Cf : EvaluableCode F nf Df.carrier} :
    (Ls : Levels F D k C Df kf Cf) → (Ain : ℕ) → (Ps : Ls.Bounds Ain) →
    (mark : Marks) → (hs : Ls.Terminal Ain Ps) →
    (x : LinearClaim F (k + n) × (wordSlot F D.carrier k).bundle.Data) →
    (tr : OracleTranscript (whirLevelsSpec Ls)) → (w : Fin (2 ^ (kf + nf)) → F) →
    (whirLevelsKnowledgeStateFunction Ls Ain Ps mark hs).extractAlong x tr w =
      some (whirLevelsExtract Ls Ain Ps x tr w)
  | .nil _, _, _, _, _, x, tr, w =>
     badEventsKnowledgeStateFunction_extractAlong _ _ _ _ _ _ x tr w
  | .cons L rest, _, Ps, mark, hs, x, tr, w => by
    obtain ⟨tr₁, tr₂, rfl⟩ : ∃ tr₁ tr₂,
        tr = Generic.Transcript.append (levelSpec L) (fun _ => whirLevelsSpec rest) tr₁ tr₂ :=
      ⟨_, _, (Generic.Transcript.append_split _ _ tr).symm⟩
    have h := bindKnowledgeStateFunction_extractAlong (levelStep L) (whirLevels rest)
      (levelStepKnowledgeStateFunction L Ps.2.1 (mark 0) hs.1)
      (whirLevelsKnowledgeStateFunction rest Ps.1 Ps.2.2 (mark ∘ Nat.succ) hs.2)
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
      (overflowStepKnowledgeStateFunction L Ps.2.1 (mark 0) hs.1)
      (whirLevelsKnowledgeStateFunction rest Ps.1 Ps.2.2 (mark ∘ Nat.succ) hs.2)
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
theorem whirLevelsKnowledgeStateFunction_locallyBounded {D Df : FinDomain} {k kf n nf : ℕ}
    {C : EvaluableCode F n D.carrier} {Cf : EvaluableCode F nf Df.carrier}
    (Ls : Levels F D k C Df kf Cf) [HasUniformChallenges (whirLevelsSpec Ls)] (Ain : ℕ)
    (Ps : Ls.Bounds Ain) (es : WhirErrors) (hs : Ls.Secure Ain Ps es) :
    KnowledgeStateFunction.LocallyBounded
      (whirLevelsKnowledgeStateFunction Ls Ain Ps es.mark hs.terminal)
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
      (fun _ => levelStepKnowledgeStateFunction_locallyBounded L Ps.2.1 (es 0) hs.1)
      (fun v => @ih v _ Ps.2.2 _ hs.2) u.uniform
  | overflow L rest ih =>
    intro u Ain Ps es hs
    exact boundedUniform_bind (overflowStep L) (whirLevels rest)
      (fun _ => overflowStepKnowledgeStateFunction_locallyBounded L Ps.2.1 (es 0) hs.1)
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
def whirExtract (W : WhirSpec F D k C) (P : WhirBounds W A)
    (x : LinearClaim F (k + n) × (wordSlot F D.carrier k).bundle.Data)
    (tr : OracleTranscript (whirSpec W)) (w : Unit) : Fin (2 ^ (k + n)) → F :=
  let sp := Generic.Transcript.split (whirLevelsSpec W.levels) (fun _ => closeSpec W.close) tr
  let y := (((oracleAccepts (whirLevels W.levels)).claim x sp.1).1,
    ((oracleAccepts (whirLevels W.levels)).claim x sp.1).2)
  whirLevelsExtract W.levels A P.levels x sp.1 (closeExtract W.close P.close y sp.2 w)

/-- **The state function of WHIR**, from `whirInRel C k A` to `whirOutRel`:
`bindKnowledgeStateFunction` of the state function of the levels and that of the closing
stage. -/
def whirKnowledgeStateFunction (W : WhirSpec F D k C) (P : WhirBounds W A)
    (mark : Marks) (hsec : WhirTerminal W P) :
    (oracleVerifier (whir W)).KnowledgeStateFunction (W := fun _ _ => Unit)
      (whirInRel C k A) (fun _ _ => whirOutRel W.close.terminalMode) :=
  bindKnowledgeStateFunction (whirLevels W.levels) (closeStage W.close)
    (whirLevelsKnowledgeStateFunction W.levels A P.levels
      (mark ∘ Nat.succ) hsec.levels)
    (closeStageKnowledgeStateFunction W.close P.close (mark 0) hsec.close)

/-- **The extractor of the state function of WHIR is `whirExtract`**, along every transcript. -/
theorem whirKnowledgeStateFunction_extractAlong (W : WhirSpec F D k C) (P : WhirBounds W A)
    (mark : Marks) (hsec : WhirTerminal W P)
    (x : LinearClaim F (k + n) × (wordSlot F D.carrier k).bundle.Data)
    (tr : OracleTranscript (whirSpec W)) (w : Unit) :
    (whirKnowledgeStateFunction W P mark hsec).extractAlong x tr w =
      some (whirExtract W P x tr w) := by
  obtain ⟨tr₁, tr₂, rfl⟩ : ∃ tr₁ tr₂, tr = Generic.Transcript.append (whirLevelsSpec W.levels)
      (fun _ => closeSpec W.close) tr₁ tr₂ :=
    ⟨_, _, (Generic.Transcript.append_split _ _ tr).symm⟩
  have h := bindKnowledgeStateFunction_extractAlong (whirLevels W.levels) (closeStage W.close)
    (whirLevelsKnowledgeStateFunction W.levels A P.levels
      (mark ∘ Nat.succ) hsec.levels)
    (closeStageKnowledgeStateFunction W.close P.close (mark 0) hsec.close) x tr₁ tr₂ w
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
    (hsec : WhirSecurity W P es) :
    KnowledgeStateFunction.LocallyBounded
      (whirKnowledgeStateFunction W P es.mark hsec.terminal)
      ⟨uniformDraw (whirSpec W)⟩ (whirRbrError W P es) := by
  exact boundedUniform_bind (whirLevels W.levels) (closeStage W.close)
    (fun _ => whirLevelsKnowledgeStateFunction_locallyBounded W.levels A
      P.levels (es ∘ Nat.succ) hsec.levels)
    (fun _ => closeStageKnowledgeStateFunction_locallyBounded W.close P.close (es 0) hsec.close) _

/-- **Round-by-round knowledge soundness of WHIR** from
`whirInRel C k A` to `whirOutRel`, with the uniform sampler and the errors `whirRbrError`. It is
derived from the named state function `whirKnowledgeStateFunction` and its local bound. Along every
path the errors sum to at most `whirErrorSum` (`whirRbrError_sum_le`). -/
theorem whir_rbrKnowledgeSoundness (W : WhirSpec F D k C) [HasUniformChallenges (whirSpec W)]
    (P : WhirBounds W A) (es : WhirErrors) (hsec : WhirSecurity W P es) :
    (oracleVerifier (whir W)).rbrKnowledgeSoundness (whirInRel C k A)
      (fun _ _ => whirOutRel W.close.terminalMode)
      (whirRbrError W P es) := by
  exact (OracleVerifier.rbrKnowledgeSoundnessUsing_iff_exists_locallyBounded ..).mpr
    ⟨whirKnowledgeStateFunction W P es.mark hsec.terminal,
      whirKnowledgeStateFunction_locallyBounded W P es hsec⟩

end Whir

/-! ## Moves and challenges -/

section Counts

open FreeM

section Modes

variable {F : Type}

/-- The moves of the out-of-domain stage in the mode `mode`: none, a block of challenges and its
answers, or `s` steps of one challenge and its answers. -/
def oodStageMoves : OodMode → ℕ
  | .none => 0
  | .block _ => 2
  | .seq s => 2 * s

/-- The challenges of the out-of-domain stage in the mode `mode`. -/
def oodStageChallenges : OodMode → ℕ
  | .none => 0
  | .block _ => 1
  | .seq s => s

/-- The moves of the reply stage in the mode `mode`: one message if the prover announces. -/
def replyStageMoves : ReplyMode → ℕ
  | .none => 0
  | .announce => 1

/-- The moves of the padding stage in the mode `mode`: one seed if it is randomized. The seed is a
challenge, so this is also the number of challenges. -/
def paddingMoves : PaddingMode → ℕ
  | .direct => 0
  | .randomized => 1

/-- The moves of the closing check in the mode `mode`: one seed if it is batched. The seed is a
challenge, so this is also the number of challenges. -/
def closeCheckMoves : CheckMode → ℕ
  | .direct => 0
  | .batched => 1

private theorem pathLength_oodSeqSpec_le (Chal : Type) (s len : ℕ) :
    ∀ path, Path.length (oodSeqSpec F Chal s len) path ≤ 2 * s := fun path =>
  (pathLength_repeatProtocolSpec_le (p := fun _ => oodStepSpec F Chal len) s _ (fun _ => 2) 0
    (fun _ => pathLength_liftBind_le fun _ => pathLength_liftBind_le fun _ =>
      pathLength_pure_le ()) (pathLength_pure_le ()) path).trans_eq (by simp [mul_comm])

private theorem card_oodSeqSpec_le (Chal : Type) (s len : ℕ) :
    ∀ path, (challengeNodesOn oracleRoles (oodSeqSpec F Chal s len) path).card ≤ s := fun path =>
  (card_challengeNodesOn_repeatProtocolSpec_le (p := fun _ => oodStepSpec F Chal len) s _
    (fun _ => 1) 0
    (fun _ => card_challengeNodesOn_receiver_le (by rfl) fun _ =>
      card_challengeNodesOn_sender_le (by rfl) fun _ => card_challengeNodesOn_pure_le ())
    (card_challengeNodesOn_pure_le ()) path).trans_eq (by simp)

private theorem pathLength_oodStageSpec_le (Chal : Type) (len : ℕ) :
    (mode : OodMode) →
      ∀ path, Path.length (oodStageSpec F Chal len mode) path ≤ oodStageMoves mode
  | .none => pathLength_pure_le ()
  | .block _ => pathLength_append_le
      (pathLength_liftBind_le fun _ => pathLength_liftBind_le fun _ => pathLength_pure_le ())
      (fun _ => pathLength_pure_le ()) (by simp [oodStageMoves])
  | .seq s => pathLength_append_le (pathLength_oodSeqSpec_le Chal s len)
      (fun _ => pathLength_pure_le ()) (by simp [oodStageMoves])

private theorem card_oodStageSpec_le (Chal : Type) (len : ℕ) :
    (mode : OodMode) → ∀ path,
      (challengeNodesOn oracleRoles (oodStageSpec F Chal len mode) path).card ≤
        oodStageChallenges mode
  | .none => card_challengeNodesOn_pure_le ()
  | .block _ => card_challengeNodesOn_append_le
      (card_challengeNodesOn_receiver_le (by rfl) fun _ =>
        card_challengeNodesOn_sender_le (by rfl) fun _ => card_challengeNodesOn_pure_le ())
      (fun _ => card_challengeNodesOn_pure_le ()) (by simp [oodStageChallenges])
  | .seq s => card_challengeNodesOn_append_le (card_oodSeqSpec_le Chal s len)
      (fun _ => card_challengeNodesOn_pure_le ()) (by simp [oodStageChallenges])

private theorem pathLength_replyStageSpec_le :
    (mode : ReplyMode) → ∀ path, Path.length (replyStageSpec F mode) path ≤ replyStageMoves mode
  | .none => pathLength_pure_le ()
  | .announce => pathLength_append_le (pathLength_liftBind_le fun _ => pathLength_pure_le ())
      (fun _ => pathLength_pure_le ()) (by simp [replyStageMoves])

private theorem card_replyStageSpec_le :
    (mode : ReplyMode) → ∀ path,
      (challengeNodesOn oracleRoles (replyStageSpec F mode) path).card ≤ 0
  | .none => card_challengeNodesOn_pure_le ()
  | .announce => card_challengeNodesOn_append_le
      (card_challengeNodesOn_sender_le (by rfl) fun _ => card_challengeNodesOn_pure_le ())
      (fun _ => card_challengeNodesOn_pure_le ()) le_rfl

private theorem pathLength_paddingSpec_le :
    (mode : PaddingMode) → ∀ path, Path.length (paddingSpec F mode) path ≤ paddingMoves mode
  | .direct => pathLength_pure_le ()
  | .randomized => pathLength_liftBind_le fun _ => pathLength_pure_le ()

private theorem card_paddingSpec_le :
    (mode : PaddingMode) → ∀ path,
      (challengeNodesOn oracleRoles (paddingSpec F mode) path).card ≤ paddingMoves mode
  | .direct => card_challengeNodesOn_pure_le ()
  | .randomized =>
    card_challengeNodesOn_receiver_le (by rfl) fun _ => card_challengeNodesOn_pure_le ()

private theorem pathLength_closeCheckSpec_le (Chal : Type) :
    (mode : CheckMode) → ∀ path, Path.length (closeCheckSpec Chal mode) path ≤ closeCheckMoves mode
  | .direct => pathLength_pure_le ()
  | .batched => pathLength_liftBind_le fun _ => pathLength_pure_le ()

private theorem card_closeCheckSpec_le (Chal : Type) :
    (mode : CheckMode) → ∀ path,
      (challengeNodesOn oracleRoles (closeCheckSpec Chal mode) path).card ≤ closeCheckMoves mode
  | .direct => card_challengeNodesOn_pure_le ()
  | .batched =>
    card_challengeNodesOn_receiver_le (by rfl) fun _ => card_challengeNodesOn_pure_le ()

private theorem pathLength_batchStageSpec_le (Chal : Type) :
    ∀ path, Path.length (batchStageSpec Chal) path ≤ 1 :=
  pathLength_append_le (pathLength_liftBind_le fun _ => pathLength_pure_le ())
    (fun _ => pathLength_pure_le ()) le_rfl

private theorem card_batchStageSpec_le (Chal : Type) :
    ∀ path, (challengeNodesOn oracleRoles (batchStageSpec Chal) path).card ≤ 1 :=
  card_challengeNodesOn_append_le
    (card_challengeNodesOn_receiver_le (by rfl) fun _ => card_challengeNodesOn_pure_le ())
    (fun _ => card_challengeNodesOn_pure_le ()) le_rfl

end Modes

variable {F : Type} [Field F] {ι ι' : Type} {k k' c' ℓ n : ℕ}

/-- The moves of the tail: a message and a challenge in each Sum-check round. -/
def tailMoves {c : ℕ} : TailMode F c → ℕ
  | .none => 0
  | .sumcheck T => 2 * T.rounds

/-- The challenges of the tail: one in each Sum-check round. -/
def tailChallenges {c : ℕ} : TailMode F c → ℕ
  | .none => 0
  | .sumcheck T => T.rounds

/-- **The moves of a level**: three per folding round, the commitment, those of the out-of-domain
stage, the positions, those of the reply stage and the batching seed. -/
def levelMoves {C₀ : EvaluableCode F (k' + c') ι} {C' : EvaluableCode F c' ι'}
    (L : LevelSpec F k k' C₀ C') : ℕ :=
  3 * k + oodStageMoves L.oodMode + replyStageMoves L.replyMode + 3

/-- **The challenges of a level**: two per folding round, those of the out-of-domain stage, the
positions and the batching seed. -/
def levelChallenges {C₀ : EvaluableCode F (k' + c') ι} {C' : EvaluableCode F c' ι'}
    (L : LevelSpec F k k' C₀ C') : ℕ :=
  2 * k + oodStageChallenges L.oodMode + 2

/-- **The moves of an overflow level**: those of the padding stage, three per folding round, the
commitment and the excess coefficients, those of the out-of-domain stage, the positions, those of
the reply stage and the batching seed. -/
def overflowMoves {C₀ : EvaluableCode F n ι} {C' : EvaluableCode F c' ι'}
    (L : OverflowSpec F k k' ℓ C₀ C') : ℕ :=
  paddingMoves L.padding + 3 * k + oodStageMoves L.oodMode + replyStageMoves L.replyMode + 4

/-- **The challenges of an overflow level**: those of the padding stage, two per folding round,
those of the out-of-domain stage, the positions and the batching seed. -/
def overflowChallenges {C₀ : EvaluableCode F n ι} {C' : EvaluableCode F c' ι'}
    (L : OverflowSpec F k k' ℓ C₀ C') : ℕ :=
  paddingMoves L.padding + 2 * k + oodStageChallenges L.oodMode + 2

/-- **The moves of the closing stage**: three per folding round, the message, the positions, those
of the closing check and those of the tail. -/
def closeMoves {C : EvaluableCode F n ι} (S : CloseSpec F k C) : ℕ :=
  3 * k + closeCheckMoves S.checkMode + tailMoves S.tailMode + 2

/-- **The challenges of the closing stage**: two per folding round, the positions, those of the
closing check and those of the tail. -/
def closeChallenges {C : EvaluableCode F n ι} (S : CloseSpec F k C) : ℕ :=
  2 * k + closeCheckMoves S.checkMode + tailChallenges S.tailMode + 1

/-- The moves of a telescope: those of its levels. -/
def whirLevelsMoves {D Df : FinDomain} {k kf n nf : ℕ} {C : EvaluableCode F n D.carrier}
    {Cf : EvaluableCode F nf Df.carrier} : Levels F D k C Df kf Cf → ℕ
  | .nil _ => 0
  | .cons L rest => levelMoves L + whirLevelsMoves rest
  | .overflow L rest => overflowMoves L + whirLevelsMoves rest

/-- The challenges of a telescope: those of its levels. -/
def whirLevelsChallenges {D Df : FinDomain} {k kf n nf : ℕ} {C : EvaluableCode F n D.carrier}
    {Cf : EvaluableCode F nf Df.carrier} : Levels F D k C Df kf Cf → ℕ
  | .nil _ => 0
  | .cons L rest => levelChallenges L + whirLevelsChallenges rest
  | .overflow L rest => overflowChallenges L + whirLevelsChallenges rest

/-- **The moves of WHIR**: those of the levels and of the closing stage. Every transcript of
`whirSpec W` has at most this many moves (`length_completeSpine_le_whirMoves`). -/
def whirMoves {D : FinDomain} {k n : ℕ} {C : EvaluableCode F n D.carrier}
    (W : WhirSpec F D k C) : ℕ :=
  whirLevelsMoves W.levels + closeMoves W.close

/-- **The challenges of WHIR**: those of the levels and of the closing stage. Every path of
`whirSpec W` meets at most this many challenges (`card_challengeNodesOn_le_whirChallenges`). -/
def whirChallenges {D : FinDomain} {k n : ℕ} {C : EvaluableCode F n D.carrier}
    (W : WhirSpec F D k C) : ℕ :=
  whirLevelsChallenges W.levels + closeChallenges W.close

private theorem pathLength_foldLoopSpec_le {c : ℕ} (R : FoldingRound F ι c) (k : ℕ) :
    ∀ path, Path.length (foldLoopSpec R k) path ≤ 3 * k := fun path =>
  (pathLength_repeatDownProtocolSpec_le (p := fun _ => foldRoundSpec R) k _ (fun _ => 3) 0
    (fun _ => pathLength_liftBind_le fun _ => pathLength_liftBind_le fun _ =>
      pathLength_liftBind_le fun _ => pathLength_pure_le ())
    (pathLength_pure_le ()) path).trans_eq (by simp [mul_comm])

private theorem card_foldLoopSpec_le {c : ℕ} (R : FoldingRound F ι c) (k : ℕ) :
    ∀ path, (challengeNodesOn oracleRoles (foldLoopSpec R k) path).card ≤ 2 * k := fun path =>
  (card_challengeNodesOn_repeatDownProtocolSpec_le (p := fun _ => foldRoundSpec R) k _
    (fun _ => 2) 0
    (fun _ => card_challengeNodesOn_receiver_le (by rfl) fun _ =>
      card_challengeNodesOn_sender_le (by rfl) fun _ =>
        card_challengeNodesOn_receiver_le (by rfl) fun _ => card_challengeNodesOn_pure_le ())
    (card_challengeNodesOn_pure_le ()) path).trans_eq (by simp [mul_comm])

private theorem pathLength_tailSpec_le {c : ℕ} :
    (t : TailMode F c) → ∀ path, Path.length (tailSpec t) path ≤ tailMoves t
  | .none => pathLength_pure_le ()
  | .sumcheck T => pathLength_append_le (fun path =>
      ((pathLength_repeatDownProtocolSpec_le (p := fun _ => T.codec.roundProtocolSpec) T.rounds _
        (fun _ => 2) 0
        (fun _ => pathLength_liftBind_le fun _ => pathLength_liftBind_le fun _ =>
          pathLength_pure_le ())
        (pathLength_pure_le ()) path).trans_eq (by simp [mul_comm]) :
          Path.length (T.codec.sumcheckProtocolSpec T.rounds) path ≤ 2 * T.rounds))
      (fun _ => pathLength_pure_le ()) (by simp [tailMoves])

private theorem card_tailSpec_le {c : ℕ} :
    (t : TailMode F c) → ∀ path,
      (challengeNodesOn oracleRoles (tailSpec t) path).card ≤ tailChallenges t
  | .none => card_challengeNodesOn_pure_le ()
  | .sumcheck T => card_challengeNodesOn_append_le (fun path =>
      ((card_challengeNodesOn_repeatDownProtocolSpec_le
        (p := fun _ => T.codec.roundProtocolSpec) T.rounds _ (fun _ => 1) 0
        (fun _ => card_challengeNodesOn_sender_le (by rfl) fun _ =>
          card_challengeNodesOn_receiver_le (by rfl) fun _ => card_challengeNodesOn_pure_le ())
        (card_challengeNodesOn_pure_le ()) path).trans_eq (by simp) :
          (challengeNodesOn oracleRoles (T.codec.sumcheckProtocolSpec T.rounds) path).card ≤
            T.rounds))
      (fun _ => card_challengeNodesOn_pure_le ()) (by simp [tailChallenges])

private theorem pathLength_levelSpec_le {C₀ : EvaluableCode F (k' + c') ι}
    {C' : EvaluableCode F c' ι'} (L : LevelSpec F k k' C₀ C') :
    ∀ path, Path.length (levelSpec L) path ≤ levelMoves L :=
  pathLength_append_le (pathLength_foldLoopSpec_le L.R k) (fun _ =>
    pathLength_append_le (pathLength_liftBind_le fun _ => pathLength_pure_le ()) (fun _ =>
    pathLength_append_le (pathLength_oodStageSpec_le _ _ L.oodMode) (fun _ =>
    pathLength_append_le (pathLength_liftBind_le fun _ => pathLength_pure_le ()) (fun _ =>
    pathLength_append_le (pathLength_replyStageSpec_le L.replyMode) (fun _ =>
    pathLength_append_le (pathLength_pure_le ()) (fun _ =>
      pathLength_batchStageSpec_le _) le_rfl) le_rfl) le_rfl) le_rfl) le_rfl)
    (by unfold levelMoves; omega)

private theorem card_levelSpec_le {C₀ : EvaluableCode F (k' + c') ι}
    {C' : EvaluableCode F c' ι'} (L : LevelSpec F k k' C₀ C') :
    ∀ path, (challengeNodesOn oracleRoles (levelSpec L) path).card ≤ levelChallenges L :=
  card_challengeNodesOn_append_le (card_foldLoopSpec_le L.R k) (fun _ =>
    card_challengeNodesOn_append_le
      (card_challengeNodesOn_sender_le (by rfl) fun _ => card_challengeNodesOn_pure_le ()) (fun _ =>
    card_challengeNodesOn_append_le (card_oodStageSpec_le _ _ L.oodMode) (fun _ =>
    card_challengeNodesOn_append_le
      (card_challengeNodesOn_receiver_le (by rfl) fun _ => card_challengeNodesOn_pure_le ())
      (fun _ =>
    card_challengeNodesOn_append_le (card_replyStageSpec_le L.replyMode) (fun _ =>
    card_challengeNodesOn_append_le (card_challengeNodesOn_pure_le ()) (fun _ =>
      card_batchStageSpec_le _) le_rfl) le_rfl) le_rfl) le_rfl) le_rfl)
    (by unfold levelChallenges; omega)

private theorem pathLength_overflowSpec_le {C₀ : EvaluableCode F n ι}
    {C' : EvaluableCode F c' ι'} (L : OverflowSpec F k k' ℓ C₀ C') :
    ∀ path, Path.length (overflowSpec L) path ≤ overflowMoves L :=
  pathLength_append_le (pathLength_pure_le ()) (fun _ =>
    pathLength_append_le (pathLength_paddingSpec_le L.padding) (fun _ =>
    pathLength_append_le (pathLength_foldLoopSpec_le L.R k) (fun _ =>
    pathLength_append_le (pathLength_pure_le ()) (fun _ =>
    pathLength_append_le
      (pathLength_liftBind_le fun _ => pathLength_liftBind_le fun _ => pathLength_pure_le ())
      (fun _ =>
    pathLength_append_le (pathLength_oodStageSpec_le _ _ L.oodMode) (fun _ =>
    pathLength_append_le (pathLength_liftBind_le fun _ => pathLength_pure_le ()) (fun _ =>
    pathLength_append_le (pathLength_replyStageSpec_le L.replyMode) (fun _ =>
    pathLength_append_le (pathLength_pure_le ()) (fun _ =>
      pathLength_batchStageSpec_le _) le_rfl) le_rfl) le_rfl) le_rfl) le_rfl) le_rfl) le_rfl)
      le_rfl)
    (by unfold overflowMoves; omega)

private theorem card_overflowSpec_le {C₀ : EvaluableCode F n ι}
    {C' : EvaluableCode F c' ι'} (L : OverflowSpec F k k' ℓ C₀ C') :
    ∀ path, (challengeNodesOn oracleRoles (overflowSpec L) path).card ≤ overflowChallenges L :=
  card_challengeNodesOn_append_le (card_challengeNodesOn_pure_le ()) (fun _ =>
    card_challengeNodesOn_append_le (card_paddingSpec_le L.padding) (fun _ =>
    card_challengeNodesOn_append_le (card_foldLoopSpec_le L.R k) (fun _ =>
    card_challengeNodesOn_append_le (card_challengeNodesOn_pure_le ()) (fun _ =>
    card_challengeNodesOn_append_le
      (card_challengeNodesOn_sender_le (by rfl) fun _ =>
        card_challengeNodesOn_sender_le (by rfl) fun _ => card_challengeNodesOn_pure_le ())
      (fun _ =>
    card_challengeNodesOn_append_le (card_oodStageSpec_le _ _ L.oodMode) (fun _ =>
    card_challengeNodesOn_append_le
      (card_challengeNodesOn_receiver_le (by rfl) fun _ => card_challengeNodesOn_pure_le ())
      (fun _ =>
    card_challengeNodesOn_append_le (card_replyStageSpec_le L.replyMode) (fun _ =>
    card_challengeNodesOn_append_le (card_challengeNodesOn_pure_le ()) (fun _ =>
      card_batchStageSpec_le _) le_rfl) le_rfl) le_rfl) le_rfl) le_rfl) le_rfl) le_rfl)
      le_rfl)
    (by unfold overflowChallenges; omega)

private theorem pathLength_closeSpec_le {C : EvaluableCode F n ι} (S : CloseSpec F k C) :
    ∀ path, Path.length (closeSpec S) path ≤ closeMoves S :=
  pathLength_append_le (pathLength_pure_le ()) (fun _ =>
    pathLength_append_le (pathLength_foldLoopSpec_le S.R k) (fun _ =>
    pathLength_append_le (pathLength_liftBind_le fun _ => pathLength_pure_le ()) (fun _ =>
    pathLength_append_le (pathLength_liftBind_le fun _ => pathLength_pure_le ()) (fun _ =>
    pathLength_append_le (pathLength_pure_le ()) (fun _ =>
    pathLength_append_le (pathLength_closeCheckSpec_le _ S.checkMode) (fun _ =>
    pathLength_append_le (pathLength_pure_le ()) (fun _ =>
      pathLength_tailSpec_le S.tailMode) le_rfl) le_rfl) le_rfl) le_rfl) le_rfl) le_rfl)
    (by unfold closeMoves; omega)

private theorem card_closeSpec_le {C : EvaluableCode F n ι} (S : CloseSpec F k C) :
    ∀ path, (challengeNodesOn oracleRoles (closeSpec S) path).card ≤ closeChallenges S :=
  card_challengeNodesOn_append_le (card_challengeNodesOn_pure_le ()) (fun _ =>
    card_challengeNodesOn_append_le (card_foldLoopSpec_le S.R k) (fun _ =>
    card_challengeNodesOn_append_le
      (card_challengeNodesOn_sender_le (by rfl) fun _ => card_challengeNodesOn_pure_le ())
      (fun _ =>
    card_challengeNodesOn_append_le
      (card_challengeNodesOn_receiver_le (by rfl) fun _ => card_challengeNodesOn_pure_le ())
      (fun _ =>
    card_challengeNodesOn_append_le (card_challengeNodesOn_pure_le ()) (fun _ =>
    card_challengeNodesOn_append_le (card_closeCheckSpec_le _ S.checkMode) (fun _ =>
    card_challengeNodesOn_append_le (card_challengeNodesOn_pure_le ()) (fun _ =>
      card_tailSpec_le S.tailMode) le_rfl) le_rfl) le_rfl) le_rfl) le_rfl) le_rfl)
    (by unfold closeChallenges; omega)

private theorem pathLength_whirLevelsSpec_le {D Df : FinDomain} {k kf n nf : ℕ}
    {C : EvaluableCode F n D.carrier} {Cf : EvaluableCode F nf Df.carrier} :
    (Ls : Levels F D k C Df kf Cf) →
      ∀ path, Path.length (whirLevelsSpec Ls) path ≤ whirLevelsMoves Ls
  | .nil _ => pathLength_pure_le ()
  | .cons L rest => pathLength_append_le (pathLength_levelSpec_le L)
      (fun _ => pathLength_whirLevelsSpec_le rest) le_rfl
  | .overflow L rest => pathLength_append_le (pathLength_overflowSpec_le L)
      (fun _ => pathLength_whirLevelsSpec_le rest) le_rfl

private theorem card_whirLevelsSpec_le {D Df : FinDomain} {k kf n nf : ℕ}
    {C : EvaluableCode F n D.carrier} {Cf : EvaluableCode F nf Df.carrier} :
    (Ls : Levels F D k C Df kf Cf) → ∀ path,
      (challengeNodesOn oracleRoles (whirLevelsSpec Ls) path).card ≤ whirLevelsChallenges Ls
  | .nil _ => card_challengeNodesOn_pure_le ()
  | .cons L rest => card_challengeNodesOn_append_le (card_levelSpec_le L)
      (fun _ => card_whirLevelsSpec_le rest) le_rfl
  | .overflow L rest => card_challengeNodesOn_append_le (card_overflowSpec_le L)
      (fun _ => card_whirLevelsSpec_le rest) le_rfl

/-- **Every transcript of WHIR has at most `whirMoves W` moves.** This is the move bound of the
measured state-restoration and Fiat–Shamir theorems. -/
theorem length_completeSpine_le_whirMoves {D : FinDomain} {k n : ℕ}
    {C : EvaluableCode F n D.carrier} (W : WhirSpec F D k C)
    (tr : OracleTranscript (whirSpec W)) :
    (completeSpine oracleRoles tr).length ≤ whirMoves W :=
  (length_completeSpine tr).trans_le (pathLength_append_le (pathLength_whirLevelsSpec_le W.levels)
    (fun _ => pathLength_closeSpec_le W.close) le_rfl _)

/-- **Every path of WHIR meets at most `whirChallenges W` challenges.** This is the challenge
bound of the measured Fiat–Shamir theorem and of the uniform form of the error. -/
theorem card_challengeNodesOn_le_whirChallenges {D : FinDomain} {k n : ℕ}
    {C : EvaluableCode F n D.carrier} (W : WhirSpec F D k C) (path : FreeM.Path (whirSpec W)) :
    (challengeNodesOn oracleRoles (whirSpec W) path).card ≤ whirChallenges W :=
  card_challengeNodesOn_append_le (card_whirLevelsSpec_le W.levels)
    (fun _ => card_closeSpec_le W.close) le_rfl path

end Counts

end Whir
