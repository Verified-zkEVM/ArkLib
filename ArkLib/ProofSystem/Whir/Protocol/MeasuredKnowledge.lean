/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import ArkLib.Interactive.Choreo.Extraction
public import ArkLib.Interactive.Choreo.FiatShamir
public import ArkLib.Interactive.Choreo.MeasuredFiatShamir
public import ArkLib.Interactive.Choreo.MeasuredKnowledge
public import ArkLib.Interactive.FiatShamir.MeasuredKnowledgeSoundness
public import ArkLib.ProofSystem.Whir.Protocol.Security
public import ArkLib.ProofSystem.Whir.Protocol.SupportedProgram
public import ArkLib.ToCompPoly.Univariate.Primitive

/-!
# Knowledge soundness of the generic WHIR protocol with a measured extractor

This module proves that the verifier of the generic WHIR protocol `whir`
(`ArkLib.ProofSystem.Whir.Protocol.Chain`) is non-adaptively knowledge sound with a straight-line
extractor (`OracleVerifier.nonAdaptiveKnowledgeSoundnessWithResources`), with every challenge
drawn uniformly. The extractor runs the composed state function `whirKnowledgeStateFunction`
from `ArkLib.ProofSystem.Whir.Protocol.Security`.

The measured program shares one weight table across all rounds of a level. To do this, it
runs the level search at the leaf. `MeasuredReadback.atLeaf` uses the composed state function's
bad events and its read-back theorem to certify that program. `MeasuredReadback.bind` composes
programs and proves that extraction still agrees with the composed state function on every
transcript. Each seam charges the preceding search and the root program of the suffix.

The error is the largest sum of the errors `whirRbrError` along a path of `whirSpec`, and the
corollary `whir_nonAdaptiveKnowledgeSoundnessWithResources_le` bounds it by `whirErrorSum`.

The state-restoration and Fiat–Shamir theorems are instances of the transfer from oracle to plain
verifiers (`ArkLib.Interactive.Choreo.MeasuredFiatShamir`). The state-restoration extractor runs
`whirExtract` on the completed view. The Fiat–Shamir extractor obtains that view from the verifier
log and fails when a required entry is missing. At query budget `Q` their error `whirSRError` is
`Q` times the largest node error plus the largest sum of node errors along a path. It is at most
`(Q + whirChallenges W) * e` when every node error is at most `e` (`whirSRError_le_uniform`). The
resource bounds use the number of moves `whirMoves W` of every transcript. Fiat–Shamir also
charges one log read for each of the `whirChallenges W` challenges on the selected path. The
declared read price covers one lookup, independent of the log size.

## Main definitions

* `Whir.MeasuredReadback`, `Whir.MeasuredReadback.atLeaf`, `Whir.MeasuredReadback.bind`:
  measured programs that agree with the extractors of the stage proofs.
* `Whir.foldLoopExtractProgram` and `Whir.supportedLoopExtractProgram` measure the searches.
* `Whir.levelStepMeasuredStages`, `Whir.overflowStepMeasuredStages`,
  `Whir.closeStageMeasuredStages`, `Whir.whirLevelsMeasuredStages`, `Whir.whirMeasuredStages`:
  the stage programs.
* `Whir.whirMeasuredKnowledgeStateFunction`: the measured state function of `whir`.
* `Whir.whirStraightLineExtractor`, `Whir.whirStraightLineProgram`: the straight-line extractor
  and the program that realizes it.
* `Whir.whirExtractCostBound` bounds the cost on a transcript.
* `Whir.whirMoveBudget` gives the corresponding bound for a fixed number of moves.
* `Whir.whirSRError`: the state-restoration error at a query budget.
* `Whir.whirSRExtractor` and `Whir.whirFiatShamirExtractor`: extractors for the plain verifier
  and its Fiat–Shamir transform.
* `Whir.whirSRProgram` runs the stage programs on the completed plain view.

## Main statements

* `Whir.run_whirStraightLineProgram`: the program returns `whirExtract` along the transcript.
* `Whir.whir_nonAdaptiveKnowledgeSoundnessWithResources`,
  `Whir.whir_nonAdaptiveKnowledgeSoundnessWithResources_le`: knowledge soundness with the measured
  extractor, with the error given by the path sums and by `whirErrorSum`.
* `Whir.whirSRError_le_uniform`, `Whir.whirSRError_le_errorSum`, `Whir.whirSRError_zero_le`:
  bounds on the state-restoration error.
* `Whir.whir_srKnowledgeSoundnessWithExtractor`,
  `Whir.whir_fiatShamir_knowledgeSoundnessWithExtractor`: state-restoration and Fiat–Shamir
  knowledge soundness for the named extractors, with error `whirSRError`.
* `Whir.whir_srKnowledgeSoundness_uniform`, `Whir.whir_fiatShamir_knowledgeSoundness_uniform`: the
  same with error `(Q + whirChallenges W) * e`.
* `Whir.whir_srKnowledgeSoundnessWithResources` and
  `Whir.whir_fiatShamir_knowledgeSoundnessWithResources` also bound the costs of their programs.

## Implementation notes

* **The Fiat–Shamir model.** The Fiat–Shamir results use the keyed lazy random oracle
  (`keyedChallengeSpec`), with no salt and no grinding. This is not the duplex sponge of leanVM.
  A duplex-sponge compiler starts from the state-restoration error of the source verifier, which
  `whir_srKnowledgeSoundnessWithExtractor` provides.
* **Output witness.** The extractor reads the sent message from the transcript and ignores the
  output witness. The same stages apply to every set of output pairs that implies
  `whirOutRel`. In deferred terminal mode, this condition requires the final claim to hold
  on the low coefficients.
* **What the budget charges.** Each level with at least one fold round builds one weight table,
  and all fold rounds of the level share it. At each domain point the
  encoding supplies `c` opaque evaluations `E.factor l (E.dom y)`. Each costs one lookup tick.
  The program charges two multiplications and two additions per bit for the two bit factors,
  then `c - 1` multiplications for each of the `N = 2 ^ c` tensor products in the row. The
  witness encodings, trial matrices and candidate encodings share this table.
  For loss `l`, at most `(N + l).choose l` trials read a matrix and all right-hand sides,
  charging one tick per entry before the scalar operations of simultaneous Gaussian elimination.
  The budget also covers the encoding multiply-adds, agreement tests, virtual symbol reads,
  fold lookups, folded message comparisons and any zero-padding checks.
* **What the budget does not charge.** The budget counts the instructions of a declared
  instruction set. It is not a running time: in the terms of
  `docs/design/03a-extractor-efficiency.md` it is a selected-operation certificate. The `nodeRead`
  coordinate counts calls to the folding rule, one per folded symbol in `.fold` and in
  `.positions`. No other WHIR instruction charges `nodeRead`, and the work inside the rule is not
  charged. The budget also leaves out the work inside supplied evaluators, the virtual reads
  (each folds a column through the history again), the computation of the next claim at each
  seam (free in `Choreo.bindMeasuredStages`), index operations, list construction and control
  flow. A protocol with no fold round therefore has budget zero. At fixed loss the budget is
  polynomial in `|ι|`, `2 ^ k` and `2 ^ c`.
* **Computability.** The extractor `whirExtract` is computable. The state function carries the
  proof `WhirTerminal` and the predicate `Marks`. Lean erases both during compilation. The
  resource theorems use `WhirErrors` for the probability bounds.

## References

* [Arnon, G., Chiesa, A., Fenzi, G., and Yogev, E., *WHIR: Reed–Solomon Proximity Testing
    with Super-Fast Verification*][ACFY24]
-/

@[expose] public section

namespace Whir

open Interactive Interactive.Choreo Interaction OracleComp PFunctor FreeM CompPoly
open KnowledgeStateFunction (MeasuredStages)
open scoped ENNReal

/-! ## Measuring the extractor of a composed state function -/

section Readback

variable {p : OracleProtocolSpec} {X Wit : Type} {W : X → OracleTranscript p → Type}
  {rel : Set (X × Wit)} {valid : (x : X) → (tr : OracleTranscript p) → W x tr → Prop}

/-- A measured implementation of the extractor of `K`. The implementation may group the
searches differently, but it must return the same result on every transcript. -/
structure MeasuredReadback
    (K : KnowledgeStateFunction oracleRoles p X W (fun _ => Wit)
      (fun x w => (x, w) ∈ rel) valid) where
  /-- The state function whose transitions the program implements. -/
  state : KnowledgeStateFunction oracleRoles p X W (fun _ => Wit)
      (fun x w => (x, w) ∈ rel) valid
  /-- The arithmetic programs for those transitions. -/
  stages : MeasuredStages state ArithmeticCost
  /-- The implementation agrees with the original extractor, including on rejected transcripts. -/
  extract_eq : state.extractAlong = K.extractAlong

/-- Run the program for a total extractor once at the leaf. Failed extraction on an accepted
transcript implies a bad challenge of the original state function. -/
def MeasuredReadback.atLeaf
    (K : KnowledgeStateFunction oracleRoles p X W (fun _ => Wit)
      (fun x w => (x, w) ∈ rel) valid)
    (leaf : (x : X) → (tr : OracleTranscript p) → W x tr → Wit)
    (hleaf : ∀ x tr w, K.extractAlong x tr w = some (leaf x tr w))
    (program : ∀ x tr, BudgetedProgram (leaf x tr) ArithmeticCost) :
    MeasuredReadback K :=
  have ht : ∀ x tr w, valid x tr w → (x, leaf x tr w) ∈ rel ∨ (K.badEvents x).Occurs tr :=
    fun x tr w hv => or_iff_not_imp_left.mpr fun hf =>
      K.badEvents_occurs x tr w (K.extraction_failure_implies_badChallengeAlong x tr w hv
        fun y hy => by
          rw [hleaf] at hy
          cases hy
          exact hf)
  ⟨KnowledgeStateFunction.ofBadEvents (fun x w => (x, w) ∈ rel) valid K.badEvents leaf ht,
    MeasuredStages.ofBadEvents (fun x w => (x, w) ∈ rel) valid K.badEvents leaf ht program,
    funext fun x => funext fun tr => funext fun w =>
      (KnowledgeStateFunction.extractAlong_ofBadEvents (fun x w => (x, w) ∈ rel) valid
        K.badEvents leaf ht x tr w).trans
        (hleaf x tr w).symm⟩

private theorem budgetAtMost_atLeaf
    (K : KnowledgeStateFunction oracleRoles p X W (fun _ => Wit)
      (fun x w => (x, w) ∈ rel) valid)
    (leaf : (x : X) → (tr : OracleTranscript p) → W x tr → Wit)
    (hleaf : ∀ x tr w, K.extractAlong x tr w = some (leaf x tr w))
    (program : ∀ x tr, BudgetedProgram (leaf x tr) ArithmeticCost)
    {cost : ArithmeticCost} (h : ∀ x tr, (program x tr).budget ≤ cost) :
    (MeasuredReadback.atLeaf K leaf hleaf program).stages.BudgetAtMost 0 0 cost :=
  ⟨fun _ => le_rfl, fun _ _ _ _ _ => le_rfl, fun x _ _ => h x _⟩

variable {In Mid Out : OracleBundle} {X₁ X₂ X₃ P Q R Wit₁ Wit₂ Wit₃ : Type}
  {rel₁ : Set ((X₁ × In.Data) × Wit₁)}
  {rel₂ : Set (OracleVerifier.Output X₂ Mid × Wit₂)}
  {rel₃ : Set (OracleVerifier.Output X₃ Out × Wit₃)}

/-- Compose two implementations. Both extractors run the suffix first and then recover the
input witness from the resulting intermediate witness. -/
def MeasuredReadback.bind {p₁ p₂ : OracleProtocolSpec}
    (s₁ : X₁ → Choreo .oracle (.base In) Mid P Q X₂ p₁)
    (s₂ : X₂ → Choreo .oracle (.base Mid) Out Q R X₃ p₂)
    {F₁ : (oracleVerifier s₁).KnowledgeStateFunction rel₁ rel₂}
    {F₂ : (oracleVerifier s₂).KnowledgeStateFunction rel₂ rel₃}
    (M₁ : MeasuredReadback F₁) (M₂ : MeasuredReadback F₂) (cost : ArithmeticCost)
    (h : OracleVerifier.AppendSeamAtMost (oracleAccepts s₁) M₁.stages (fun _ => M₂.stages) cost) :
    MeasuredReadback (bindKnowledgeStateFunction s₁ s₂ F₁ F₂) where
  state := bindKnowledgeStateFunction s₁ s₂ M₁.state M₂.state
  stages := bindMeasuredStages s₁ s₂ M₁.stages M₂.stages cost h
  extract_eq := by
    funext x tr w
    obtain ⟨t, u, rfl⟩ : ∃ t u, tr = Generic.Transcript.append p₁ (fun _ => p₂) t u :=
      ⟨_, _, (Generic.Transcript.append_split _ _ tr).symm⟩
    rw [bindKnowledgeStateFunction_extractAlong, bindKnowledgeStateFunction_extractAlong,
      M₁.extract_eq, M₂.extract_eq]

end Readback

/-! ## The stage programs of a level and of the closing stage -/

section Stages

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {ι ι' : Type} [Fintype ι]
  [DecidableEq ι] [LinearOrder ι] [Fintype ι'] {k k' c' : ℕ}
  {C₀ : EvaluableCode F (k' + c') ι} {C' : EvaluableCode F c' ι'} {Ain Aout : ℕ}

/-- A level recovers its input by searching for preimages of its folded output. -/
def levelExtractProgram (L : LevelSpec F k k' C₀ C') (Ain : ℕ)
    (E : ProductEncoding F (k' + c') ι)
    (x : LinearClaim F (k + (k' + c')) × (wordSlot F ι k).bundle.Data)
    (tr : OracleTranscript (levelSpec L)) :
    BudgetedProgram (levelExtract L Ain E x tr) ArithmeticCost :=
  foldLoopExtractProgram L.R E (foldThr Ain k L.R.loss) L.dom k (⟨x.1, []⟩, x.2)
    (Generic.Transcript.split (foldLoopSpec L.R k) _ tr).1

/-- The stage programs of a level run the search at the leaf. -/
def levelStepMeasuredStages (L : LevelSpec F k k' C₀ C') (P : LevelBounds L Ain Aout)
    (mark : ℕ → ℝ≥0∞ → Prop) (hsec : ∃ e, LevelSecurity L P e) :
    MeasuredReadback (levelStepKnowledgeStateFunction L P mark hsec) :=
  MeasuredReadback.atLeaf (levelStepKnowledgeStateFunction L P mark hsec)
    (levelExtract L Ain P.E)
    (levelStepKnowledgeStateFunction_extractAlong L P mark hsec)
    (levelExtractProgram L Ain P.E)

/-- Only the leaf of a level charges for the folding loop. -/
theorem budgetAtMost_levelStepMeasuredStages (L : LevelSpec F k k' C₀ C')
    (P : LevelBounds L Ain Aout)
    (mark : ℕ → ℝ≥0∞ → Prop) (hsec : ∃ e, LevelSecurity L P e) :
    (levelStepMeasuredStages L P mark hsec).stages.BudgetAtMost 0 0
      (foldExtractCost L.R.loss (Fintype.card ι) (k' + c') false k) :=
  budgetAtMost_atLeaf (levelStepKnowledgeStateFunction L P mark hsec) (levelExtract L Ain P.E)
    (levelStepKnowledgeStateFunction_extractAlong L P mark hsec)
    (levelExtractProgram L Ain P.E)
    fun _ _ => (foldLoopExtractProgram_budget _ _ _ _ _ _ _).le

variable {n : ℕ} {C : EvaluableCode F n ι} {A : ℕ}

variable {ℓ : ℕ}

/-- An overflow level rejoins the excess symbols from the transcript before searching. -/
def overflowExtractProgram (L : OverflowSpec F k k' ℓ C C') (Ain : ℕ)
    (x : LinearClaim F (k + n) × (wordSlot F ι k).bundle.Data)
    (tr : OracleTranscript (overflowSpec L)) :
    BudgetedProgram (overflowExtract L Ain x tr) ArithmeticCost :=
  let t := Generic.Transcript.split (paddingSpec F L.padding) _ tr
  let sp := Generic.Transcript.split (foldLoopSpec L.R k) _ t.2
  (BudgetedProgram.ofFun L.trim).comp
    ((supportedLoopExtractProgram L.R L.E (foldThr Ain k L.R.loss) L.E.dom
      (L.support L.padding) k
      (⟨L.initial x.1 L.padding t.1, []⟩, x.2) sp.1).contramap fun w => L.rejoin w sp.2.2.1)

/-- The stage programs of an overflow level run the search at the leaf. -/
def overflowStepMeasuredStages (L : OverflowSpec F k k' ℓ C C') (P : OverflowBounds L Ain Aout)
    (mark : ℕ → ℝ≥0∞ → Prop) (hsec : ∃ e, OverflowSecurity L P e) :
    MeasuredReadback (overflowStepKnowledgeStateFunction L P mark hsec) :=
  MeasuredReadback.atLeaf (overflowStepKnowledgeStateFunction L P mark hsec)
    (overflowExtract L Ain)
    (overflowStepKnowledgeStateFunction_extractAlong L P mark hsec)
    (overflowExtractProgram L Ain)

/-- Only the leaf of an overflow level charges for the folding loop. -/
theorem budgetAtMost_overflowStepMeasuredStages (L : OverflowSpec F k k' ℓ C C')
    (P : OverflowBounds L Ain Aout)
    (mark : ℕ → ℝ≥0∞ → Prop) (hsec : ∃ e, OverflowSecurity L P e) :
    (overflowStepMeasuredStages L P mark hsec).stages.BudgetAtMost 0 0
      (foldExtractCost L.R.loss (Fintype.card ι) L.p true k) :=
  budgetAtMost_atLeaf (overflowStepKnowledgeStateFunction L P mark hsec) (overflowExtract L Ain)
    (overflowStepKnowledgeStateFunction_extractAlong L P mark hsec)
    (overflowExtractProgram L Ain)
    fun _ _ => by
      simp only [overflowExtractProgram, BudgetedProgram.comp, BudgetedProgram.ofFun,
        BudgetedProgram.contramap, supportedLoopExtractProgram_budget, add_zero, le_refl]

/-- The closing search starts from the message sent after the last folding loop. -/
def closeExtractProgram (S : CloseSpec F k C) (A : ℕ) (E : ProductEncoding F S.p ι)
    (x : LinearClaim F (k + n) × (wordSlot F ι k).bundle.Data)
    (tr : OracleTranscript (closeSpec S)) :
    BudgetedProgram (closeExtract S A E x tr) ArithmeticCost :=
  let rest := (Generic.Transcript.split OracleProtocolSpec.done _ tr).2
  let sp := Generic.Transcript.split (foldLoopSpec S.R k) _ rest
  let msg := (Generic.Transcript.split (closeMessageSpec S) _ sp.2).1.1
  (BudgetedProgram.ofFun S.trim).comp
    ((supportedLoopExtractProgram S.R E (foldThr A k S.R.loss) S.dom S.support k
      (⟨S.initial x.1, []⟩, x.2) sp.1).contramap fun _ : Unit => S.rejoin msg)

/-- The stage programs of closing run the final search at the leaf. -/
def closeStageMeasuredStages (S : CloseSpec F k C) (P : CloseBounds S A)
    (mark : ℕ → ℝ≥0∞ → Prop) (hsec : ∃ e, CloseSecurity S P e) :
    MeasuredReadback (closeStageKnowledgeStateFunction S P mark hsec) :=
  MeasuredReadback.atLeaf (closeStageKnowledgeStateFunction S P mark hsec)
    (closeExtract S A P.E)
    (closeStageKnowledgeStateFunction_extractAlong S P mark hsec)
    (closeExtractProgram S A P.E)

/-- The closing leaf charges for the final folding loop. -/
theorem budgetAtMost_closeStageMeasuredStages (S : CloseSpec F k C) (P : CloseBounds S A)
    (mark : ℕ → ℝ≥0∞ → Prop) (hsec : ∃ e, CloseSecurity S P e) :
    (closeStageMeasuredStages S P mark hsec).stages.BudgetAtMost 0 0
      (foldExtractCost S.R.loss (Fintype.card ι) S.p true k) :=
  budgetAtMost_atLeaf (closeStageKnowledgeStateFunction S P mark hsec) (closeExtract S A P.E)
    (closeStageKnowledgeStateFunction_extractAlong S P mark hsec)
    (closeExtractProgram S A P.E)
    fun _ _ => by
      simp only [closeExtractProgram, BudgetedProgram.comp, BudgetedProgram.ofFun,
        BudgetedProgram.contramap, supportedLoopExtractProgram_budget, add_zero, le_refl]

end Stages

/-! ## The stage programs of the telescope and of WHIR -/

section Composed

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

/-- The sum of all level search bounds. A seam combines the root budget of the suffix
with the leaf budget of the preceding level. -/
def whirLevelsCost {D Df : FinDomain} {k kf n nf : ℕ}
    {C : EvaluableCode F n D.carrier} {Cf : EvaluableCode F nf Df.carrier} :
    Levels F D k C Df kf Cf → ArithmeticCost
  | .nil _ => 0
  | @Levels.cons _ _ _ _ _ _ k' c' _ _ _ _ _ L rest =>
    whirLevelsCost rest + foldExtractCost L.R.loss (Fintype.card D.carrier) (k' + c') false k
  | .overflow L rest =>
    whirLevelsCost rest + foldExtractCost L.R.loss (Fintype.card D.carrier) L.p true k

/-- The measured stages of a telescope. Roots and steps may run searches at the seams.
The identity script at the end has a free leaf. -/
def whirLevelsMeasuredStages {D Df : FinDomain}
    {k kf n nf : ℕ} {C : EvaluableCode F n D.carrier} {Cf : EvaluableCode F nf Df.carrier} :
    (Ls : Levels F D k C Df kf Cf) → (Ain : ℕ) → (Ps : Ls.Bounds Ain) →
    (mark : Marks) → (hs : Ls.Terminal Ain Ps) →
      { S : MeasuredReadback (whirLevelsKnowledgeStateFunction Ls Ain Ps mark hs) //
        S.stages.BudgetAtMost (whirLevelsCost Ls) (whirLevelsCost Ls) 0 }
  | .nil C, Ain, Ps, mark, hs =>
    let K := whirLevelsKnowledgeStateFunction (k := k) (.nil C) Ain Ps mark hs
    ⟨⟨K, MeasuredStages.zero K, rfl⟩, MeasuredStages.zero_budgetAtMost K⟩
  | .cons L rest, _, Ps, mark, hs =>
    let S₂ := whirLevelsMeasuredStages rest Ps.1 Ps.2.2 (mark ∘ Nat.succ) hs.2
    let h₁ := budgetAtMost_levelStepMeasuredStages L Ps.2.1 (mark 0) hs.1
    let hs' := OracleVerifier.AppendSeamAtMost.of_budgetAtMost (oracleAccepts (levelStep L))
      h₁ (fun _ => S₂.property)
    ⟨MeasuredReadback.bind (levelStep L) (whirLevels rest)
        (levelStepMeasuredStages L Ps.2.1 (mark 0) hs.1) S₂.val _ hs',
      (budgetAtMost_bindMeasuredStages (levelStep L) (whirLevels rest) (hseam := hs') h₁
        S₂.property (add_zero _).le le_self_add).mono (add_zero _).le le_rfl le_rfl⟩
  | .overflow L rest, _, Ps, mark, hs =>
    let S₂ := whirLevelsMeasuredStages rest Ps.1 Ps.2.2 (mark ∘ Nat.succ) hs.2
    let h₁ := budgetAtMost_overflowStepMeasuredStages L Ps.2.1 (mark 0) hs.1
    let hs' := OracleVerifier.AppendSeamAtMost.of_budgetAtMost (oracleAccepts (overflowStep L))
      h₁ (fun _ => S₂.property)
    ⟨MeasuredReadback.bind (overflowStep L) (whirLevels rest)
        (overflowStepMeasuredStages L Ps.2.1 (mark 0) hs.1) S₂.val _ hs',
      (budgetAtMost_bindMeasuredStages (overflowStep L) (whirLevels rest) (hseam := hs') h₁
        S₂.property (add_zero _).le le_self_add).mono (add_zero _).le le_rfl le_rfl⟩

variable {D : FinDomain} {k n : ℕ} {C : EvaluableCode F n D.carrier} {A : ℕ}

/-- **The stage programs of WHIR**: the stages of the levels and of the closing stage, composed
with `bindMeasuredStages` at the free seam. -/
def whirMeasuredStages (W : WhirSpec F D k C) (P : WhirBounds W A)
    (mark : Marks) (hsec : WhirTerminal W P) :
    MeasuredReadback (whirKnowledgeStateFunction W P mark hsec) :=
  MeasuredReadback.bind (whirLevels W.levels) (closeStage W.close)
    (whirLevelsMeasuredStages W.levels A P.levels (mark ∘ Nat.succ) hsec.levels).val
    (closeStageMeasuredStages W.close P.close (mark 0) hsec.close) _
    (OracleVerifier.AppendSeamAtMost.of_budgetAtMost (oracleAccepts (whirLevels W.levels))
      (whirLevelsMeasuredStages W.levels A P.levels (mark ∘ Nat.succ) hsec.levels).property
      (fun _ => budgetAtMost_closeStageMeasuredStages W.close P.close (mark 0) hsec.close))

/-- Each root or step charges at most the sum of all level searches. The leaf charges for
the closing search. Each level includes one weight table, and each round includes all trial
reads and solves. -/
def whirMoveBudget (W : WhirSpec F D k C) (moves : ℕ) : ArithmeticCost :=
  foldExtractCost W.close.R.loss (Fintype.card W.Df.carrier) W.close.p true W.kf +
    moves • whirLevelsCost W.levels + whirLevelsCost W.levels

/-- Charge the root, each move and the closing search, including their table and read costs. -/
def whirExtractCostBound (W : WhirSpec F D k C)
    (tr : OracleTranscript (whirSpec W)) : ArithmeticCost :=
  whirMoveBudget W (completeSpine oracleRoles tr).length

/-- The stage bounds separate the searches of the telescope and the closing search. -/
theorem budgetAtMost_whirMeasuredStages (W : WhirSpec F D k C) (P : WhirBounds W A)
    (mark : Marks) (hsec : WhirTerminal W P) :
    (whirMeasuredStages W P mark hsec).stages.BudgetAtMost
      (whirLevelsCost W.levels) (whirLevelsCost W.levels)
      (foldExtractCost W.close.R.loss (Fintype.card W.Df.carrier) W.close.p true W.kf) :=
  (budgetAtMost_bindMeasuredStages (whirLevels W.levels) (closeStage W.close)
    (hseam := OracleVerifier.AppendSeamAtMost.of_budgetAtMost (oracleAccepts (whirLevels W.levels))
      (whirLevelsMeasuredStages W.levels A P.levels (mark ∘ Nat.succ) hsec.levels).property
      (fun _ => budgetAtMost_closeStageMeasuredStages W.close P.close (mark 0) hsec.close))
    (whirLevelsMeasuredStages W.levels A P.levels (mark ∘ Nat.succ) hsec.levels).property
    (budgetAtMost_closeStageMeasuredStages W.close P.close (mark 0) hsec.close)
    (by simp) zero_le).mono (by simp) le_rfl le_rfl

/-- The measured state function of WHIR groups the searches by level. -/
def whirMeasuredKnowledgeStateFunction (W : WhirSpec F D k C) (P : WhirBounds W A)
    (mark : Marks) (hsec : WhirTerminal W P) :
    MeasuredKnowledgeStateFunction ArithmeticCostKind oracleRoles (whirSpec W)
      (LinearClaim F (k + n) × (wordSlot F D.carrier k).bundle.Data) (fun _ _ => Unit)
      (fun _ => Fin (2 ^ (k + n)) → F) (fun x w => (x, w) ∈ whirInRel C k A)
      (fun stmt tr w => (oracleVerifier (whir W)).validAcceptance stmt tr
        {out | (out, w) ∈ whirOutRel W.close.terminalMode}) where
  toKnowledgeStateFunction := (whirMeasuredStages W P mark hsec).state
  stages := (whirMeasuredStages W P mark hsec).stages

private theorem whirMeasured_extractAlong (W : WhirSpec F D k C) (P : WhirBounds W A)
    (mark : Marks) (hsec : WhirTerminal W P) :
    (whirMeasuredKnowledgeStateFunction W P mark hsec).extractAlong =
      (whirKnowledgeStateFunction W P mark hsec).extractAlong :=
  (whirMeasuredStages W P mark hsec).extract_eq

/-! ## The extractor and its program -/

/-- The claim and oracle input of the WHIR extractor. -/
abbrev ExtractInput (F : Type) [Field F] (D : FinDomain) (k n : ℕ) :=
  LinearClaim F (k + n) × (wordSlot F D.carrier k).bundle.Data

/-- The terminal claim, its low coefficients and the last committed word. -/
abbrev ExtractOutput (W : WhirSpec F D k C) :=
  OracleVerifier.Output (LinearClaim F W.nf × (Fin (2 ^ W.nf) → F))
    (wordSlot F W.Df.carrier W.kf).bundle

/-- The set of output pairs that keep the accepted statement and oracle data and replace
the decoded witness by the unit witness of the terminal relation. -/
def whirDecodedOutRel (W : WhirSpec F D k C) {DecodedWit : Type} :
    Set (ExtractOutput W × DecodedWit) :=
  (fun q => (q.1, ())) ⁻¹' whirOutRel W.close.terminalMode

omit [Fintype F] in
/-- Forgetting the decoded witness recovers the terminal condition. -/
theorem whirDecodedOutRel_terminal (W : WhirSpec F D k C) (DecodedWit : Type) :
    ∀ z ∈ whirDecodedOutRel W (DecodedWit := DecodedWit),
      (z.1, ()) ∈ whirOutRel W.close.terminalMode :=
  fun _ h => h

section Output

variable (W : WhirSpec F D k C) (P : WhirBounds W A) (mark : Marks) (hsec : WhirTerminal W P)
  {DecodedWit : Type} {outputRelation : Set (ExtractOutput W × DecodedWit)}
  (houtRel : ∀ z ∈ outputRelation, (z.1, ()) ∈ whirOutRel W.close.terminalMode)

/-- WHIR ignores the output witness. Any output relation that implies the terminal condition
therefore gives a state function with the same input relation and the same local bounds. -/
def whirStateForOutput
    (K : (oracleVerifier (whir W)).KnowledgeStateFunction (whirInRel C k A)
      (whirOutRel W.close.terminalMode)) :
    (oracleVerifier (whir W)).KnowledgeStateFunction (whirInRel C k A) outputRelation :=
  (K.comap (W' := fun _ _ => DecodedWit) (WitIn' := fun _ => Fin (2 ^ (k + n)) → F)
    (validOutput' := fun x tr w => (oracleVerifier (whir W)).validAcceptance x tr
      {out | (out, w) ∈ outputRelation})
    id (fun _ w => w) (fun _ _ _ => ())
    (fun _ _ w ⟨t, ht, hw⟩ => ⟨t, ht, houtRel (t, w) hw⟩)).weakenInput
      fun _ _ ⟨_, hv, rfl⟩ => hv

/-- The measured stages also ignore the output witness. They run the same searches for every
output relation that implies the terminal condition. -/
def whirMeasuredForOutput :
    MeasuredKnowledgeStateFunction ArithmeticCostKind oracleRoles (whirSpec W)
      (ExtractInput F D k n) (fun _ _ => DecodedWit) (fun _ => Fin (2 ^ (k + n)) → F)
      (fun x w => (x, w) ∈ whirInRel C k A)
      (fun x tr w => (oracleVerifier (whir W)).validAcceptance x tr
        {out | (out, w) ∈ outputRelation}) where
  toKnowledgeStateFunction := whirStateForOutput W houtRel
    (whirMeasuredKnowledgeStateFunction W P mark hsec).toKnowledgeStateFunction
  stages := ((whirMeasuredKnowledgeStateFunction W P mark hsec).stages.comap
    (W' := fun _ _ => DecodedWit) (WitIn' := fun _ => Fin (2 ^ (k + n)) → F)
    (validOutput' := fun x tr w => (oracleVerifier (whir W)).validAcceptance x tr
      {out | (out, w) ∈ outputRelation})
    id (fun _ w => w) (fun _ _ _ => ())
    (fun _ _ w ⟨t, ht, hw⟩ => ⟨t, ht, houtRel (t, w) hw⟩)).weakenInput
      fun _ _ ⟨_, hv, rfl⟩ => hv

private theorem whirStateForOutput_extractAlong (x : ExtractInput F D k n)
    (tr : OracleTranscript (whirSpec W)) (w : DecodedWit) :
    (whirStateForOutput W houtRel (whirKnowledgeStateFunction W P mark hsec)).extractAlong
      x tr w = some (whirExtract W P x tr ()) := by
  unfold whirStateForOutput
  rw [KnowledgeStateFunction.extractAlong_weakenInput, KnowledgeStateFunction.extractAlong_comap]
  exact congrArg (Option.map id) (whirKnowledgeStateFunction_extractAlong W P mark hsec x tr ())

private theorem whirMeasuredForOutput_extractAlong :
    (whirMeasuredForOutput W P mark hsec houtRel).extractAlong =
      (whirStateForOutput W houtRel (whirKnowledgeStateFunction W P mark hsec)).extractAlong := by
  funext x tr w
  unfold whirMeasuredForOutput whirStateForOutput
  simp only [KnowledgeStateFunction.extractAlong_weakenInput,
    KnowledgeStateFunction.extractAlong_comap]
  exact congrArg (Option.map id) (congrFun (congrFun (congrFun
    (whirMeasured_extractAlong W P mark hsec) x) tr) ())

private theorem whirMeasuredForOutput_budget :
    (whirMeasuredForOutput W P mark hsec houtRel).stages.BudgetAtMost
      (whirLevelsCost W.levels) (whirLevelsCost W.levels)
      (foldExtractCost W.close.R.loss (Fintype.card W.Df.carrier) W.close.p true W.kf) :=
  MeasuredStages.BudgetAtMost.weakenInput
    (MeasuredStages.BudgetAtMost.comap (budgetAtMost_whirMeasuredStages W P mark hsec))

end Output

/-- The straight-line extractor ignores the output witness and runs the backward extraction of
`whirKnowledgeStateFunction` along the oracle transcript. -/
def whirStraightLineExtractor (W : WhirSpec F D k C) (P : WhirBounds W A)
    (mark : Marks) (hsec : WhirTerminal W P)
    {DecodedWit : Type} :
    Extractor.OracleStraightLine (whirSpec W)
      (LinearClaim F (k + n) × (wordSlot F D.carrier k).bundle.Data) (Fin (2 ^ (k + n)) → F)
      DecodedWit :=
  (whirStateForOutput W (DecodedWit := DecodedWit)
    (whirDecodedOutRel_terminal W DecodedWit)
    (whirKnowledgeStateFunction W P mark hsec)).oracleStraightLineExtractor

/-- WHIR's straight-line program runs the measured stages along the oracle transcript. -/
def whirStraightLineProgram (W : WhirSpec F D k C) (P : WhirBounds W A)
    (mark : Marks) (hsec : WhirTerminal W P)
    {DecodedWit : Type} :
    Extractor.StraightLineProgram oracleRoles (whirSpec W)
      (LinearClaim F (k + n) × (wordSlot F D.carrier k).bundle.Data) (Fin (2 ^ (k + n)) → F)
      DecodedWit ArithmeticCost :=
  fun stmt tr => ((whirMeasuredForOutput W P mark hsec (DecodedWit := DecodedWit)
    (whirDecodedOutRel_terminal W DecodedWit)).straightLineProgram stmt tr).program

/-- **The program of the straight-line extractor returns `whirExtract`** along the transcript. -/
theorem run_whirStraightLineProgram (W : WhirSpec F D k C) (P : WhirBounds W A)
    (mark : Marks) (hsec : WhirTerminal W P)
    {DecodedWit : Type}
    (stmt : LinearClaim F (k + n) × (wordSlot F D.carrier k).bundle.Data)
    (tr : OracleTranscript (whirSpec W)) (out : DecodedWit) :
    (whirStraightLineProgram W P mark hsec (DecodedWit := DecodedWit) stmt tr).run out =
      some (whirExtract W P stmt tr ()) := by
  rw [whirStraightLineProgram, MeasuredKnowledgeStateFunction.run_straightLineProgram,
    whirMeasuredForOutput_extractAlong, whirStateForOutput_extractAlong]

/-- Every execution of the straight-line program respects the transcript's search bound. -/
theorem whirStraightLineProgram_costAtMost (W : WhirSpec F D k C) (P : WhirBounds W A)
    (mark : Marks) (hsec : WhirTerminal W P)
    {DecodedWit : Type}
    (stmt : LinearClaim F (k + n) × (wordSlot F D.carrier k).bundle.Data)
    (tr : OracleTranscript (whirSpec W)) :
    (whirStraightLineProgram W P mark hsec (DecodedWit := DecodedWit) stmt tr).CostAtMost
      (whirExtractCostBound W tr) := by
  exact MeasuredKnowledgeStateFunction.straightLineProgram_costAtMost _
    (whirMeasuredForOutput_budget W P mark hsec (DecodedWit := DecodedWit)
      (whirDecodedOutRel_terminal W DecodedWit)) stmt tr

/-! ## Knowledge soundness -/

/-- **Knowledge soundness of WHIR with a measured extractor.** The verifier of `whir`, with every
challenge drawn uniformly, is non-adaptively knowledge sound from `whirInRel` to every output
relation that implies `whirOutRel`, for every output decoder `dec`, with the straight-line extractor
`whirStraightLineExtractor`. The error is the largest sum of the errors `whirRbrError` along a path
of `whirSpec`. The extractor returns the run of `whirStraightLineProgram`, and every execution path
of that program costs at most `whirExtractCostBound`. -/
theorem whir_nonAdaptiveKnowledgeSoundnessWithResources (W : WhirSpec F D k C)
    [HasUniformChallenges (whirSpec W)] (P : WhirBounds W A) (es : WhirErrors)
    (hsec : WhirSecurity W P es)
    {ProverOut : OracleTranscript (whirSpec W) → Type} {DecodedWit : Type}
    (outputRelation : Set (OracleVerifier.Output (LinearClaim F W.nf × (Fin (2 ^ W.nf) → F))
      (wordSlot F W.Df.carrier W.kf).bundle × DecodedWit))
    (houtRel : ∀ z ∈ outputRelation, (z.1, ()) ∈ whirOutRel W.close.terminalMode)
    (dec : Extractor.OutputDecoder (roles := oracleRoles) (ProverOut := ProverOut)
      (OracleVerifier.Output (LinearClaim F W.nf × (Fin (2 ^ W.nf) → F))
        (wordSlot F W.Df.carrier W.kf).bundle) DecodedWit) :
    (oracleVerifier (whir W)).nonAdaptiveKnowledgeSoundnessWithResources
      (.ofStateless ⟨uniformDraw (whirSpec W)⟩) (whirInRel C k A) outputRelation dec
      (whirStraightLineExtractor W P es.mark hsec.terminal)
      (⨆ path : FreeM.Path (whirSpec W),
        ∑ c ∈ challengeNodesOn oracleRoles (whirSpec W) path, whirRbrError W P es c)
      (whirStraightLineProgram W P es.mark hsec.terminal)
      (fun _ tr => whirExtractCostBound W tr) :=
  ⟨OracleVerifier.nonAdaptiveKnowledgeSoundnessWithExtractor_of_rbrKnowledgeSoundnessUsing
    (V := oracleVerifier (whir W)) (inputRelation := whirInRel C k A)
    (outputRelation := outputRelation)
    (whirStateForOutput W houtRel (whirKnowledgeStateFunction W P es.mark hsec.terminal))
    (whirKnowledgeStateFunction_locallyBounded W P es hsec) dec,
    fun x tr out => congrArg pure
      ((whirStateForOutput_extractAlong W P es.mark hsec.terminal houtRel x tr out).trans
        (run_whirStraightLineProgram W P es.mark hsec.terminal x tr out).symm),
    whirStraightLineProgram_costAtMost W P es.mark hsec.terminal⟩

/-- **Knowledge soundness of WHIR with a measured extractor, summed error.** The statement of
`whir_nonAdaptiveKnowledgeSoundnessWithResources` holds with the error `whirErrorSum`, the sum of
the errors of the levels and of the closing stage (`whirRbrError_sum_le`), with the same
extractor, program and budget. -/
theorem whir_nonAdaptiveKnowledgeSoundnessWithResources_le (W : WhirSpec F D k C)
    [HasUniformChallenges (whirSpec W)] (P : WhirBounds W A) (es : WhirErrors)
    (hsec : WhirSecurity W P es)
    {ProverOut : OracleTranscript (whirSpec W) → Type} {DecodedWit : Type}
    (outputRelation : Set (OracleVerifier.Output (LinearClaim F W.nf × (Fin (2 ^ W.nf) → F))
      (wordSlot F W.Df.carrier W.kf).bundle × DecodedWit))
    (houtRel : ∀ z ∈ outputRelation, (z.1, ()) ∈ whirOutRel W.close.terminalMode)
    (dec : Extractor.OutputDecoder (roles := oracleRoles) (ProverOut := ProverOut)
      (OracleVerifier.Output (LinearClaim F W.nf × (Fin (2 ^ W.nf) → F))
        (wordSlot F W.Df.carrier W.kf).bundle) DecodedWit) :
    (oracleVerifier (whir W)).nonAdaptiveKnowledgeSoundnessWithResources
      (.ofStateless ⟨uniformDraw (whirSpec W)⟩) (whirInRel C k A) outputRelation dec
      (whirStraightLineExtractor W P es.mark hsec.terminal)
      (whirErrorSum W P es)
      (whirStraightLineProgram W P es.mark hsec.terminal)
      (fun _ tr => whirExtractCostBound W tr) :=
  (whir_nonAdaptiveKnowledgeSoundnessWithResources W P es hsec outputRelation houtRel dec).mono
    (iSup_le (whirRbrError_sum_le W P es)) fun _ _ => le_rfl

/-! ## The state-restoration error -/

section Error

/-- **The state-restoration error of WHIR** at query budget `Q`: `Q` times the largest node error
`whirRbrError`, plus the largest sum of node errors along a path of `whirSpec W`. It is the error
of `Verifier.srKnowledgeSoundnessWithExtractor_of_rbrKnowledgeSoundness` for the node errors
`whirRbrError`, read on the oracle protocol (`Choreo.toPlain_srKnowledgeSoundnessWithExtractor`).
`whirSRError_le_uniform` and `whirSRError_le_errorSum` bound it. -/
noncomputable def whirSRError (W : WhirSpec F D k C) (P : WhirBounds W A) (es : WhirErrors)
    (Q : ℕ) : ℝ≥0∞ :=
  Q * (⨆ c, whirRbrError W P es c) +
    ⨆ path, ∑ c ∈ challengeNodesOn oracleRoles (whirSpec W) path, whirRbrError W P es c

/-- **The uniform bound of the state-restoration error.** If every node error is at most `e`, the
error at query budget `Q` is at most `(Q + whirChallenges W) * e`. -/
theorem whirSRError_le_uniform (W : WhirSpec F D k C) (P : WhirBounds W A) (es : WhirErrors)
    {e : ℝ≥0∞} (hε : ∀ c, whirRbrError W P es c ≤ e) (Q : ℕ) :
    whirSRError W P es Q ≤ (Q + whirChallenges W : ℕ) * e :=
  OracleProtocolSpec.srError_le_uniform (whirSpec W) hε
    (card_challengeNodesOn_le_whirChallenges W) Q

/-- **The summed bound of the state-restoration error.** The error at query budget `Q` is at most
`Q` times the largest node error plus `whirErrorSum`, the sum of the errors of the levels and of
the closing stage (`whirRbrError_sum_le`). -/
theorem whirSRError_le_errorSum (W : WhirSpec F D k C) (P : WhirBounds W A) (es : WhirErrors)
    (Q : ℕ) :
    whirSRError W P es Q ≤ Q * (⨆ c, whirRbrError W P es c) + whirErrorSum W P es :=
  add_le_add le_rfl (iSup_le (whirRbrError_sum_le W P es))

/-- **The state-restoration error with no queries** is at most `whirErrorSum`. -/
theorem whirSRError_zero_le (W : WhirSpec F D k C) (P : WhirBounds W A) (es : WhirErrors) :
    whirSRError W P es 0 ≤ whirErrorSum W P es :=
  (whirSRError_le_errorSum W P es 0).trans_eq (by simp)

end Error

/-! ## The extractors of the plain verifier -/

section Corollaries

open OracleSpec

/-- The plain WHIR verifier has no external oracles. -/
abbrev whirAmbient := ([]ₒ : OracleSpec PEmpty.{1})

variable (W : WhirSpec F D k C) (P : WhirBounds W A) (mark : Marks) (hsec : WhirTerminal W P)

section StateRestoration

variable {DecodedWit : Type}

/-- **The state-restoration extractor of WHIR**: the completed-view extractor of
`whirKnowledgeStateFunction` on the plain protocol (`KnowledgeStateFunction.plainSRExtractor`). It
ignores the output witness and returns `whirExtract` on the oracle transcript of the
completed view. It uses neither the world nor either query log. -/
def whirSRExtractor : SRExtractor whirAmbient (ExtractInput F D k n) (whirSpec W).toPlain
    (Fin (2 ^ (k + n)) → F) DecodedWit :=
  (whirStateForOutput W (DecodedWit := DecodedWit)
    (whirDecodedOutRel_terminal W DecodedWit)
    (whirKnowledgeStateFunction W P mark hsec)).plainSRExtractor

/-- For any logs, the state-restoration extractor returns `some` of the `whirExtract` result on
the oracle transcript of the completed view. -/
theorem run_whirSRExtractor (x : ExtractInput F D k n) (path : FreeM.Path (whirSpec W).toPlain)
    (view : TranscriptAt plainRoles (whirSpec W).toPlain path) (out : DecodedWit)
    (proverLog : QueryLog (whirAmbient +
      keyedChallengeSpec (ExtractInput F D k n) (whirSpec W).toPlain))
    (verifyLog : QueryLog whirAmbient) :
    ((whirSRExtractor W P mark hsec (DecodedWit := DecodedWit)).extract
      x path view out proverLog verifyLog).run =
      pure (some (whirExtract W P x ((whirSpec W).ofPlainTranscript view.val) ())) :=
  congrArg pure (whirStateForOutput_extractAlong W P mark hsec
    (whirDecodedOutRel_terminal W DecodedWit)
    x ((whirSpec W).ofPlainTranscript view.val) out)

/-- **The program of the state-restoration extractor of WHIR**: the program of the completed-view
extractor of `whirMeasuredKnowledgeStateFunction` (`MeasuredKnowledgeStateFunction.plainSRProgram`).
It runs the stage programs `whirMeasuredStages` along the oracle
transcript of the completed view and ignores the output witness and both logs. -/
def whirSRProgram : SRExtractor.Program whirAmbient (ExtractInput F D k n) (whirSpec W).toPlain
    (Fin (2 ^ (k + n)) → F) DecodedWit ArithmeticCost :=
  (whirMeasuredForOutput W P mark hsec (DecodedWit := DecodedWit)
    (whirDecodedOutRel_terminal W DecodedWit)).plainSRProgram

end StateRestoration

section FiatShamir

variable {DecodedWit : Type}
  [DecidableEq (ExtractInput F D k n)] [DecidableEq (ChallengeNode plainRoles (whirSpec W).toPlain)]

/-- **The Fiat–Shamir extractor of WHIR**: `whirSRExtractor` on the view that it reconstructs from
the verifier log (`SRExtractor.toNARG`). It fails when a required entry is missing. -/
def whirFiatShamirExtractor :
    Extractor.StraightLine (whirAmbient +
      keyedChallengeSpec (ExtractInput F D k n) (whirSpec W).toPlain)
      (ProtocolSpec.narg (FreeM.Path (whirSpec W).toPlain)) (ExtractInput F D k n)
      (Fin (2 ^ (k + n)) → F) DecodedWit :=
  (whirSRExtractor W P mark hsec (DecodedWit := DecodedWit)).toNARG

/-- If the verifier log reconstructs the view, the Fiat–Shamir extractor returns `some` of the
`whirExtract` result on the oracle transcript of that view. -/
theorem run_whirFiatShamirExtractor (x : ExtractInput F D k n)
    (path : FreeM.Path (whirSpec W).toPlain)
    (view : TranscriptAt plainRoles (whirSpec W).toPlain path) (out : DecodedWit)
    (proverLog verifyLog : QueryLog (whirAmbient +
      keyedChallengeSpec (ExtractInput F D k n) (whirSpec W).toPlain))
    (h : completeFromLog x path verifyLog = some view) :
    (whirFiatShamirExtractor W P mark hsec (DecodedWit := DecodedWit)
      x ⟨path, ()⟩ out proverLog verifyLog).run =
      pure (some (whirExtract W P x ((whirSpec W).ofPlainTranscript view.val) ())) := by
  simp only [whirFiatShamirExtractor, SRExtractor.toNARG, h]
  exact run_whirSRExtractor W P mark hsec (DecodedWit := DecodedWit)
    x path view out proverLog verifyLog.fst

/-- If the verifier log lacks a required entry, the Fiat–Shamir extractor fails. -/
theorem whirFiatShamirExtractor_missing (x : ExtractInput F D k n)
    (path : FreeM.Path (whirSpec W).toPlain) (out : DecodedWit)
    (proverLog verifyLog : QueryLog (whirAmbient +
      keyedChallengeSpec (ExtractInput F D k n) (whirSpec W).toPlain))
    (h : completeFromLog x path verifyLog = none) :
    whirFiatShamirExtractor W P mark hsec (DecodedWit := DecodedWit)
      x ⟨path, ()⟩ out proverLog verifyLog = failure := by
  simp only [whirFiatShamirExtractor, SRExtractor.toNARG, h]

end FiatShamir

end Corollaries

/-! ## State restoration and Fiat–Shamir -/

section Transfers

open OracleSpec

/-- **State-restoration knowledge soundness of WHIR with the named extractor.** With uniform
challenges, the extractor `whirSRExtractor` makes the plain verifier of `whir W` state-restoration
knowledge sound from `whirInRel` to every output relation that implies `whirOutRel`, at every
query budget `Q`, with error `whirSRError W P es Q`. All keyed challenge queries must count toward
the budget. This is `Choreo.toPlain_srKnowledgeSoundnessWithExtractor` for
`whirKnowledgeStateFunction`. -/
theorem whir_srKnowledgeSoundnessWithExtractor (W : WhirSpec F D k C)
    [HasUniformChallenges (whirSpec W)]
    [∀ c, SampleableType (challengeSpec plainRoles (whirSpec W).toPlain c)]
    [DecidableEq (ChallengeNode plainRoles (whirSpec W).toPlain)]
    [DecidableEq (ExtractInput F D k n)]
    (P : WhirBounds W A) (es : WhirErrors) (hsec : WhirSecurity W P es) {DecodedWit : Type}
    {outputRelation : Set (ExtractOutput W × DecodedWit)}
    (houtRel : ∀ z ∈ outputRelation, (z.1, ()) ∈ whirOutRel W.close.terminalMode)
    {counts : ℕ ⊕ (PEmpty.{1} ⊕ (ExtractInput F D k n ×
      ChallengeNode plainRoles (whirSpec W).toPlain)) → Prop} [DecidablePred counts]
    {Payload : ExtractInput F D k n → FreeM.Path (whirSpec W).toPlain → Type}
    {statement : SROutcome whirAmbient (ExtractInput F D k n) (whirSpec W).toPlain Payload
      (ExtractOutput W) → Option (ExtractOutput W)}
    {witness : ∀ stmt path, TranscriptAt plainRoles (whirSpec W).toPlain path →
      ExtractOutput W → Payload stmt path → Option DecodedWit}
    (world : StatefulOracle unifSpec whirAmbient) [Nonempty world.State]
    (Q : ℕ) (hcounts : ∀ key, counts (.inr (.inr key))) :
    (oracleVerifier (whir W)).toPlain.srKnowledgeSoundnessWithExtractor (Out := Payload) world
      counts (whirInRel C k A) outputRelation statement witness
      (whirSRExtractor W P es.mark hsec.terminal) Q (whirSRError W P es Q) := by
  have hs := Choreo.toPlain_srKnowledgeSoundnessWithExtractor
    (inputRelation := whirInRel C k A) (outputRelation := outputRelation)
    (errorAt := whirRbrError W P es) (counts := counts) (Payload := Payload)
    (statement := statement) (witness := witness)
    (oracleVerifier (whir W)) world
    (whirStateForOutput W houtRel (whirKnowledgeStateFunction W P es.mark hsec.terminal))
    (whirKnowledgeStateFunction_locallyBounded W P es hsec) (fun x tr _ => whirExtract W P x tr ())
    (whirStateForOutput_extractAlong W P es.mark hsec.terminal houtRel) hcounts Q
  exact hs

/-- **State-restoration knowledge soundness of WHIR** at query budget `Q` with error
`whirSRError W P es Q`. -/
theorem whir_srKnowledgeSoundness (W : WhirSpec F D k C) [HasUniformChallenges (whirSpec W)]
    [∀ c, SampleableType (challengeSpec plainRoles (whirSpec W).toPlain c)]
    [DecidableEq (ChallengeNode plainRoles (whirSpec W).toPlain)]
    [DecidableEq (ExtractInput F D k n)]
    (P : WhirBounds W A) (es : WhirErrors) (hsec : WhirSecurity W P es) {DecodedWit : Type}
    {outputRelation : Set (ExtractOutput W × DecodedWit)}
    (houtRel : ∀ z ∈ outputRelation, (z.1, ()) ∈ whirOutRel W.close.terminalMode)
    {counts : ℕ ⊕ (PEmpty.{1} ⊕ (ExtractInput F D k n ×
      ChallengeNode plainRoles (whirSpec W).toPlain)) → Prop} [DecidablePred counts]
    {Payload : ExtractInput F D k n → FreeM.Path (whirSpec W).toPlain → Type}
    {statement : SROutcome whirAmbient (ExtractInput F D k n) (whirSpec W).toPlain Payload
      (ExtractOutput W) → Option (ExtractOutput W)}
    {witness : ∀ stmt path, TranscriptAt plainRoles (whirSpec W).toPlain path →
      ExtractOutput W → Payload stmt path → Option DecodedWit}
    (world : StatefulOracle unifSpec whirAmbient) [Nonempty world.State]
    (Q : ℕ) (hcounts : ∀ key, counts (.inr (.inr key))) :
    (oracleVerifier (whir W)).toPlain.srKnowledgeSoundness (Out := Payload) world counts
      (whirInRel C k A) outputRelation statement witness Q
      (whirSRError W P es Q) :=
  ⟨_, whir_srKnowledgeSoundnessWithExtractor W P es hsec houtRel world Q hcounts⟩

/-- **State-restoration knowledge soundness of WHIR with a uniform node bound.** If every node
error is at most `e`, the statement of `whir_srKnowledgeSoundness` holds with error
`(Q + whirChallenges W) * e` (`whirSRError_le_uniform`). -/
theorem whir_srKnowledgeSoundness_uniform (W : WhirSpec F D k C)
    [HasUniformChallenges (whirSpec W)]
    [∀ c, SampleableType (challengeSpec plainRoles (whirSpec W).toPlain c)]
    [DecidableEq (ChallengeNode plainRoles (whirSpec W).toPlain)]
    [DecidableEq (ExtractInput F D k n)]
    (P : WhirBounds W A) (es : WhirErrors) (hsec : WhirSecurity W P es) {DecodedWit : Type}
    {outputRelation : Set (ExtractOutput W × DecodedWit)}
    (houtRel : ∀ z ∈ outputRelation, (z.1, ()) ∈ whirOutRel W.close.terminalMode)
    {counts : ℕ ⊕ (PEmpty.{1} ⊕ (ExtractInput F D k n ×
      ChallengeNode plainRoles (whirSpec W).toPlain)) → Prop} [DecidablePred counts]
    {Payload : ExtractInput F D k n → FreeM.Path (whirSpec W).toPlain → Type}
    {statement : SROutcome whirAmbient (ExtractInput F D k n) (whirSpec W).toPlain Payload
      (ExtractOutput W) → Option (ExtractOutput W)}
    {witness : ∀ stmt path, TranscriptAt plainRoles (whirSpec W).toPlain path →
      ExtractOutput W → Payload stmt path → Option DecodedWit}
    (world : StatefulOracle unifSpec whirAmbient) [Nonempty world.State]
    (Q : ℕ) (hcounts : ∀ key, counts (.inr (.inr key))) {e : ℝ≥0∞}
    (hε : ∀ c, whirRbrError W P es c ≤ e) :
    (oracleVerifier (whir W)).toPlain.srKnowledgeSoundness (Out := Payload) world counts
      (whirInRel C k A) outputRelation statement witness Q
      ((Q + whirChallenges W : ℕ) * e) :=
  (oracleVerifier (whir W)).toPlain.srKnowledgeSoundness_mono world counts
    (whir_srKnowledgeSoundness W P es hsec houtRel world Q hcounts) le_rfl
    (whirSRError_le_uniform W P es hε Q)

/-- **Fiat–Shamir knowledge soundness of WHIR with the named extractor.** The extractor
`whirFiatShamirExtractor` makes the Fiat–Shamir transform of the plain verifier knowledge sound at
every query budget `Q`, with error `whirSRError W P es Q`. This is
`Choreo.toPlain_fiatShamir_knowledgeSoundnessWithExtractor` for `whirKnowledgeStateFunction`. -/
theorem whir_fiatShamir_knowledgeSoundnessWithExtractor (W : WhirSpec F D k C)
    [HasUniformChallenges (whirSpec W)]
    [∀ c, SampleableType (challengeSpec plainRoles (whirSpec W).toPlain c)]
    [DecidableEq (ChallengeNode plainRoles (whirSpec W).toPlain)]
    [DecidableEq (ExtractInput F D k n)]
    (P : WhirBounds W A) (es : WhirErrors) (hsec : WhirSecurity W P es) {DecodedWit : Type}
    {outputRelation : Set (ExtractOutput W × DecodedWit)}
    (houtRel : ∀ z ∈ outputRelation, (z.1, ()) ∈ whirOutRel W.close.terminalMode)
    {counts : ℕ ⊕ (PEmpty.{1} ⊕ (ExtractInput F D k n ×
      ChallengeNode plainRoles (whirSpec W).toPlain)) → Prop} [DecidablePred counts]
    {ProverOut : Transcript (ProtocolSpec.narg (FreeM.Path (whirSpec W).toPlain)) → Type}
    (world : StatefulOracle unifSpec whirAmbient) [Nonempty world.State]
    (dec : ExtractInput F D k n →
      Extractor.OutputDecoder (protocol := ProtocolSpec.narg (FreeM.Path (whirSpec W).toPlain))
        (roles := plainRoles) (ProverOut := ProverOut)
        (ExtractOutput W) DecodedWit)
    (hcounts : ∀ key, counts (.inr (.inr key))) (Q : ℕ) :
    NARG.Verifier.knowledgeSoundnessWithExtractor (oracleVerifier (whir W)).toPlain.fiatShamir
      (world.prod (.cached _)) counts (whirInRel C k A) outputRelation Q dec
      (whirFiatShamirExtractor W P es.mark hsec.terminal) (whirSRError W P es Q) := by
  have hs := Choreo.toPlain_fiatShamir_knowledgeSoundnessWithExtractor
    (inputRelation := whirInRel C k A) (outputRelation := outputRelation)
    (errorAt := whirRbrError W P es) (counts := counts) (ProverOut := ProverOut)
    (oracleVerifier (whir W)) world dec
    (whirStateForOutput W houtRel (whirKnowledgeStateFunction W P es.mark hsec.terminal))
    (whirKnowledgeStateFunction_locallyBounded W P es hsec) (fun x tr _ => whirExtract W P x tr ())
    (whirStateForOutput_extractAlong W P es.mark hsec.terminal houtRel) hcounts Q
  exact hs

/-- **Fiat–Shamir knowledge soundness of WHIR**: one extractor has error `whirSRError W P es Q` at
every query budget `Q`. -/
theorem whir_fiatShamir_knowledgeSoundness (W : WhirSpec F D k C)
    [HasUniformChallenges (whirSpec W)]
    [∀ c, SampleableType (challengeSpec plainRoles (whirSpec W).toPlain c)]
    [DecidableEq (ChallengeNode plainRoles (whirSpec W).toPlain)]
    [DecidableEq (ExtractInput F D k n)]
    (P : WhirBounds W A) (es : WhirErrors) (hsec : WhirSecurity W P es) {DecodedWit : Type}
    {outputRelation : Set (ExtractOutput W × DecodedWit)}
    (houtRel : ∀ z ∈ outputRelation, (z.1, ()) ∈ whirOutRel W.close.terminalMode)
    {counts : ℕ ⊕ (PEmpty.{1} ⊕ (ExtractInput F D k n ×
      ChallengeNode plainRoles (whirSpec W).toPlain)) → Prop} [DecidablePred counts]
    {ProverOut : Transcript (ProtocolSpec.narg (FreeM.Path (whirSpec W).toPlain)) → Type}
    (world : StatefulOracle unifSpec whirAmbient) [Nonempty world.State]
    (dec : ExtractInput F D k n →
      Extractor.OutputDecoder (protocol := ProtocolSpec.narg (FreeM.Path (whirSpec W).toPlain))
        (roles := plainRoles) (ProverOut := ProverOut)
        (ExtractOutput W) DecodedWit)
    (hcounts : ∀ key, counts (.inr (.inr key))) :
    NARG.Verifier.knowledgeSoundness (oracleVerifier (whir W)).toPlain.fiatShamir
      (world.prod (.cached _)) counts (whirInRel C k A) outputRelation dec
      (whirSRError W P es) :=
  ⟨_, whir_fiatShamir_knowledgeSoundnessWithExtractor W P es hsec houtRel world dec hcounts⟩

/-- **Fiat–Shamir knowledge soundness of WHIR with a uniform node bound.** If every node error is
at most `e`, the statement of `whir_fiatShamir_knowledgeSoundness` holds with error
`(Q + whirChallenges W) * e` at every query budget `Q` (`whirSRError_le_uniform`). -/
theorem whir_fiatShamir_knowledgeSoundness_uniform (W : WhirSpec F D k C)
    [HasUniformChallenges (whirSpec W)]
    [∀ c, SampleableType (challengeSpec plainRoles (whirSpec W).toPlain c)]
    [DecidableEq (ChallengeNode plainRoles (whirSpec W).toPlain)]
    [DecidableEq (ExtractInput F D k n)]
    (P : WhirBounds W A) (es : WhirErrors) (hsec : WhirSecurity W P es) {DecodedWit : Type}
    {outputRelation : Set (ExtractOutput W × DecodedWit)}
    (houtRel : ∀ z ∈ outputRelation, (z.1, ()) ∈ whirOutRel W.close.terminalMode)
    {counts : ℕ ⊕ (PEmpty.{1} ⊕ (ExtractInput F D k n ×
      ChallengeNode plainRoles (whirSpec W).toPlain)) → Prop} [DecidablePred counts]
    {ProverOut : Transcript (ProtocolSpec.narg (FreeM.Path (whirSpec W).toPlain)) → Type}
    (world : StatefulOracle unifSpec whirAmbient) [Nonempty world.State]
    (dec : ExtractInput F D k n →
      Extractor.OutputDecoder (protocol := ProtocolSpec.narg (FreeM.Path (whirSpec W).toPlain))
        (roles := plainRoles) (ProverOut := ProverOut)
        (ExtractOutput W) DecodedWit)
    (hcounts : ∀ key, counts (.inr (.inr key))) {e : ℝ≥0∞}
    (hε : ∀ c, whirRbrError W P es c ≤ e) :
    NARG.Verifier.knowledgeSoundness (oracleVerifier (whir W)).toPlain.fiatShamir
      (world.prod (.cached _)) counts (whirInRel C k A) outputRelation dec
      (fun Q => (Q + whirChallenges W : ℕ) * e) :=
  ⟨_, fun Q adv =>
    have h := whir_fiatShamir_knowledgeSoundnessWithExtractor W P es hsec houtRel world dec hcounts
      Q adv
    ⟨h.1, h.2.1, h.2.2.trans (whirSRError_le_uniform W P es hε Q)⟩⟩

/-- **Measured state-restoration knowledge soundness of WHIR.** The extractor `whirSRExtractor` has
error `whirSRError W P es Q` at every query budget `Q`. It returns the run of `whirSRProgram`,
and every completed path of that program costs at most `whirMoveBudget W (whirMoves W)`. -/
theorem whir_srKnowledgeSoundnessWithResources (W : WhirSpec F D k C)
    [HasUniformChallenges (whirSpec W)]
    [∀ c, SampleableType (challengeSpec plainRoles (whirSpec W).toPlain c)]
    [DecidableEq (ChallengeNode plainRoles (whirSpec W).toPlain)]
    [DecidableEq (ExtractInput F D k n)]
    (P : WhirBounds W A) (es : WhirErrors) (hsec : WhirSecurity W P es) {DecodedWit : Type}
    {outputRelation : Set (ExtractOutput W × DecodedWit)}
    (houtRel : ∀ z ∈ outputRelation, (z.1, ()) ∈ whirOutRel W.close.terminalMode)
    {counts : ℕ ⊕ (PEmpty.{1} ⊕ (ExtractInput F D k n ×
      ChallengeNode plainRoles (whirSpec W).toPlain)) → Prop} [DecidablePred counts]
    {Payload : ExtractInput F D k n → FreeM.Path (whirSpec W).toPlain → Type}
    {statement : SROutcome whirAmbient (ExtractInput F D k n) (whirSpec W).toPlain
      Payload (ExtractOutput W) → Option (ExtractOutput W)}
    {witness : ∀ stmt path, TranscriptAt plainRoles (whirSpec W).toPlain path →
      ExtractOutput W → Payload stmt path → Option DecodedWit}
    (world : StatefulOracle unifSpec whirAmbient) [Nonempty world.State]
    (hcounts : ∀ key, counts (.inr (.inr key))) :
    (oracleVerifier (whir W)).toPlain.srKnowledgeSoundnessWithResources
      (Out := Payload) world counts
      (whirInRel C k A) outputRelation statement witness
      (whirSRExtractor W P es.mark hsec.terminal) (whirSRError W P es)
      (whirSRProgram W P es.mark hsec.terminal)
      (fun _ _ => whirMoveBudget W (whirMoves W)) := by
  -- The named program uses the terminal condition and ignores the output witness.
  let R : Set (ExtractOutput W × DecodedWit) := whirDecodedOutRel W
  have hR := whirDecodedOutRel_terminal W DecodedWit
  have hs := Choreo.toPlain_srKnowledgeSoundnessWithResources
    (inputRelation := whirInRel C k A) (outputRelation := R)
    (errorAt := whirRbrError W P es) (counts := counts) (Payload := Payload)
    (statement := statement) (witness := witness)
    (oracleVerifier (whir W)) world
    (whirStateForOutput W hR (whirKnowledgeStateFunction W P es.mark hsec.terminal))
    (whirMeasuredForOutput W P es.mark hsec.terminal hR)
    (whirMeasuredForOutput_extractAlong W P es.mark hsec.terminal hR)
    (whirKnowledgeStateFunction_locallyBounded W P es hsec) (fun x tr _ => whirExtract W P x tr ())
    (whirStateForOutput_extractAlong W P es.mark hsec.terminal hR)
    (whirMeasuredForOutput_budget W P es.mark hsec.terminal hR)
    (length_completeSpine_le_whirMoves W) hcounts
  exact ⟨fun Q => whir_srKnowledgeSoundnessWithExtractor W P es hsec houtRel world Q hcounts,
    hs.2⟩

/-- **Measured Fiat–Shamir knowledge soundness of WHIR.** The extractor `whirFiatShamirExtractor`
has error `whirSRError W P es Q` at every query budget `Q`. It returns the run of
`FiatShamir.extractorProgram readCost (whirSRProgram …)`, which charges at most
`whirChallenges W` reads from the verifier log in addition to `whirMoveBudget W (whirMoves W)`. -/
theorem whir_fiatShamir_knowledgeSoundnessWithResources (W : WhirSpec F D k C)
    [HasUniformChallenges (whirSpec W)]
    [∀ c, SampleableType (challengeSpec plainRoles (whirSpec W).toPlain c)]
    [DecidableEq (ChallengeNode plainRoles (whirSpec W).toPlain)]
    [DecidableEq (ExtractInput F D k n)]
    (P : WhirBounds W A) (es : WhirErrors) (hsec : WhirSecurity W P es) {DecodedWit : Type}
    {outputRelation : Set (ExtractOutput W × DecodedWit)}
    (houtRel : ∀ z ∈ outputRelation, (z.1, ()) ∈ whirOutRel W.close.terminalMode)
    {counts : ℕ ⊕ (PEmpty.{1} ⊕ (ExtractInput F D k n ×
      ChallengeNode plainRoles (whirSpec W).toPlain)) → Prop} [DecidablePred counts]
    {ProverOut : Transcript (ProtocolSpec.narg (FreeM.Path (whirSpec W).toPlain)) → Type}
    (world : StatefulOracle unifSpec whirAmbient) [Nonempty world.State]
    (dec : ExtractInput F D k n →
      Extractor.OutputDecoder (protocol := ProtocolSpec.narg (FreeM.Path (whirSpec W).toPlain))
        (roles := plainRoles) (ProverOut := ProverOut)
        (ExtractOutput W) DecodedWit)
    (hcounts : ∀ key, counts (.inr (.inr key))) (readCost : ArithmeticCost) :
    NARG.Verifier.knowledgeSoundnessWithResources
      (oracleVerifier (whir W)).toPlain.fiatShamir
      (world.prod (.cached _)) counts (whirInRel C k A) outputRelation dec
      (whirFiatShamirExtractor W P es.mark hsec.terminal) (whirSRError W P es)
      (FiatShamir.extractorProgram readCost (whirSRProgram W P es.mark hsec.terminal))
      (fun _ _ => whirChallenges W • readCost + whirMoveBudget W (whirMoves W)) := by
  exact (oracleVerifier (whir W)).toPlain.fiatShamir_knowledgeSoundnessWithResources_of_sr
    world counts (whirInRel C k A) dec
    (whir_srKnowledgeSoundnessWithResources W P es hsec houtRel
      (statement := FiatShamir.srClaim dec) (witness := FiatShamir.srWitness dec) world hcounts)
    (fun _ => monotone_const) (fun _ _ => Nat.zero_le _) (fun _ => Nat.zero_le _)
    fun path => (OracleProtocolSpec.card_challengeNodesOn_pathOfPlain (whirSpec W) path).trans_le
      (card_challengeNodesOn_le_whirChallenges W _)

end Transfers

end Composed

end Whir
