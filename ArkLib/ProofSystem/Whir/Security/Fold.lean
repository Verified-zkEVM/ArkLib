/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import ArkLib.Data.Probability.MarkedFraction
public import ArkLib.Interactive.Choreo.Knowledge
public import ArkLib.Interactive.Choreo.KnowledgeBadEvents
public import ArkLib.ProofSystem.Whir.Security.Candidates
public import ArkLib.ProofSystem.Whir.Stage.Fold
public import ArkLib.ToCompPoly.LinearAlgebra.GaussJordan
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.List.Sublists
import VCVio.OracleComp.Constructions.SampleableType.Measure

/-!
# Round-by-round knowledge soundness of the WHIR folding rounds

The folding round `foldRoundOf` of a folding rule `R : FoldingRound F ι c` is round-by-round
knowledge sound from a candidate list at level `j + 1` to a candidate list at level `j`. The
statement of the round carries one linear claim. The input relation holds at a message `m` when
`m` is a candidate for the word of level `j + 1` and the claim holds on `m`. The output relation is
the same for the folded word at level `j` and the updated claim.

## Main definitions

* `Whir.foldRoundAt`: the round from `j + 1 + c` bits to `j + c` bits, the body of `foldLoop`.
* `Whir.foldRel`: the candidate relation of a statement with one claim.
* `Whir.FoldWordCompat`: the word of the output is the fold of the word of the input.
* `Whir.FoldingRound.McaBoundAt`: the mutual correlated agreement bound for one pre-challenge.
* `Whir.StageErrors`, `Whir.FoldingRound.McaEstimate`: the agreement errors of the rounds, with an
  optional cutoff, and the agreement bound they satisfy. Without a cutoff the bound is
  `McaBoundAt`, with a cutoff it is the joint bound `McaBound`.
* `Whir.FoldingRound.exceptionRate`, `Whir.foldRate`: the fraction of exceptional challenges at a
  pre-challenge.
* `Whir.FoldingRound.RowLiftCompat`: the fold of the interleaved word of recovered rows is the
  interleaved word of the folded message.
* `Whir.foldChalBad`, `Whir.foldRoundBadEvents`: the bad event at the challenge of the round.
* `Whir.splitRoundBadEvents`: the bad events of the round with a marking of the pre-challenges.
* `Whir.agreeSet`, `Whir.decodeTrials`: the folded agreements and the messages recovered from
  subsets of these positions.
* `Whir.foldRoundExtract`: the first decoded candidate that folds to the output witness.
* `Whir.foldRoundKnowledgeStateFunction`: the bad-event state function of the round.
* `Whir.foldLoopTailKnowledgeStateFunction`, `Whir.foldLoopKnowledgeStateFunction`: the state
  functions of the tail and of the loop.
* `Whir.foldChalError`, `Whir.splitRoundError`, `Whir.splitRoundSum`, `Whir.splitLoopError`: the
  errors of a challenge, of a round and of the loop.

## Main statements

* `Whir.FoldingRound.RowLiftCompat.of_growth_zero`: a fold with no growth satisfies
  `RowLiftCompat`.
* `Whir.FoldingRound.McaBoundAt.of_subsingleton`: for a trivial pre-challenge, `McaBound` gives
  `McaBoundAt`.
* `Whir.exists_fold_candidate`, `Whir.mem_decodeTrials`: a nonexceptional lift disagrees at
  most `R.loss` times on the folded agreements, so the trials include it when `2 ^ c + R.loss ≤ A`.
* `Whir.decodeTrials_length_le`: at most `(2 ^ c + R.loss).choose R.loss` messages are tried.
* `Whir.foldRoundExtract_spec`, `Whir.foldRoundExtract_eq_zero`: recovery given a qualifying
  lift, and the zero fallback when no candidate folds to the witness.
* `Whir.foldRound_knowledgeTerminal`: a valid output witness gives a valid input witness, or a
  bad event.
* `Whir.prob_marked_le`: a uniform pre-challenge is marked with probability at most `e.pre j`
  (`Finset.card_filter_fiber_gt_div_le`).
* `Whir.splitRoundBadEvents_occurs`: the split events cover the events of `foldRoundBadEvents`.
* `Whir.prob_unmarked_le`: at an unmarked pre-challenge, the challenge is bad with probability at
  most `e.main j + L * claimDegree / |F|`.
* `Whir.foldRoundKnowledgeStateFunction_locallyBounded_anyUniform`: the local bound of a round
  with any uniform sampler of the round.
* `Whir.foldRound_rbrKnowledgeSoundness`: round-by-round knowledge soundness of one round.
* `Whir.foldLoopKnowledgeStateFunction_extractAlong_zero`,
  `Whir.foldLoopKnowledgeStateFunction_extractAlong_succ`: the extractor of the loop undoes the
  cast of the tail and applies the leaves of the rounds.
* `Whir.foldLoopKnowledgeStateFunction_locallyBounded`,
  `Whir.foldLoopKnowledgeStateFunction_locallyBounded_anyUniform`: the local bound of the loop,
  with the uniform sampler of the instances or with any uniform sampler.
* `Whir.foldLoop_rbrKnowledgeSoundness`: round-by-round knowledge soundness of the loop, derived
  from `foldLoopKnowledgeStateFunction`.

## Implementation notes

* **Differences from [ACFY24].** The candidate relation counts agreement per whole column with an
  absolute threshold, which each round lowers by `R.loss`, and the round is proved round-by-round
  knowledge sound. Theorem 5.2 lists codewords pointwise and proves round-by-round soundness. See
  the implementation notes of `Security/Candidates.lean`.
* **The level of a round.** `foldRound R j` starts at `j + c + 1` bits, but the candidate relation
  at row level `j + 1` is on `(j + 1) + c` bits. The theorems use `foldRoundAt R j`, which is
  `foldRoundOf R j (Nat.add_right_comm j 1 c)` and is the body of `foldLoop`. Its input statement
  has `j + 1 + c` bits, so `foldRel R E (j + 1)` applies to it with no cast.
* **The two thresholds.** The threshold `A` is the agreement of the output level, the one that
  `exceptional`, `McaBoundAt` and `NonExceptionalWitnessLift` use for the folded word. A lift of an
  output candidate to the input word loses at most `R.loss` agreements, so the input relation has
  the threshold `A - R.loss`. In the loop the thresholds satisfy `thr (j + 1) = thr j - R.loss`.
* **The pre-challenge.** The pre-challenge and the challenge are separate nodes, because the
  prover's message sits between them. The bound `McaBound` is for the pair. A round bound needs
  the bound for a fixed pre-challenge, and `McaBoundAt` fixes it. The two agree when
  `PreChal = Unit`, which holds for the scalar fold and for the deployed affine fold
  (`McaBoundAt.of_subsingleton`). The equal-degree affine fold has a real pre-challenge, and its
  certificate is the joint bound `McaBound`. The exceptional fraction of challenges for a fixed
  pre-challenge can then be one.
* **The cutoff split.** For a joint bound `ε`, `StageErrors` sets a cutoff `δ`. The pre-challenge
  is bad (marked) when its exceptional fraction exceeds `δ`, which happens with probability at most
  `ε / δ` (`prob_marked_le`, Markov's inequality). At an unmarked pre-challenge the exceptional
  challenges are at most a `δ` fraction (`prob_unmarked_le`). Without a cutoff nothing is marked,
  and `McaEstimate` is `McaBoundAt` with error `0` at the pre-challenge. The state functions take
  the marking as a parameter. The bounds use the marking `e.mark` of the errors `e`.
* **The cutoff costs half the security bits.** With a joint bound `ε` and a cutoff `δ`, the
  pre-challenge costs `ε / δ` and the challenge costs `δ` plus the claim error. Since
  `ε / δ + δ ≥ 2 √ε`, even the best cutoff `δ = √ε` charges `2 √ε` per round: a joint bound
  `ε = 2 ^ (-100)` costs at least `2 ^ (-49)`. For the equal-degree fold, `main` has a split
  with no square root:
  `ReedSolomon.IsInterleavedEqualDegreeExceptional.isInterleavedAffineExceptional_or_exists`
  and `ReedSolomon.card_badInterleavedEqualDegreeChallenges_mul_le`. Because `StageErrors` fixes
  the pre-challenge charge at `foldErr j / δ`, it cannot express that split yet.
* **Degrees.** Take `hd : d + 1 = 2 ^ c`. A row of a message has `2 ^ c` coefficients, so it is a
  polynomial of degree at most `d`, and every message satisfies `RowsSupportLT k (d + 1)`
  (`rowsSupportLT_two_pow`). The lift of `NonExceptionalWitnessLift` gives rows with
  `RowDegreeBound d`, which is `degree < d` or `degree ≤ d`. Both are below `d + 1`, so the rows are
  those of a message of the code (`ProductEncoding.range_enc`).
* **The row lift.** The extractor folds the message of the recovered rows `Q`, and needs the fold
  of its interleaved word to be the interleaved word of its fold. `Complete.column` gives this only
  for a message with headroom (`RowsSupportLT (j + 1) D` and `D + growth ≤ 2 ^ c`). Recovered rows
  do not have it in general. `RowLiftCompat` states the identity for the recovered rows directly.
  It follows from `Complete` for a fold with no growth (`RowLiftCompat.of_growth_zero`). For the
  affine folds it holds when `d + 1 = 2 ^ c ≤ Fintype.card ι`, the basis is degree-ordered and the
  shift satisfies `MulX.Spec E`: then `rowDegreeStrict` leaves the headroom that `MulX.Spec`
  needs, and evaluation on the domain is injective. It is a hypothesis of the theorems, not a
  consequence of `SecurityProperties`.
* **The bad event.** At the pre-challenge it is the marking. At the challenge `ch`, given an
  unmarked pre-challenge `pre` and the prover's message `msg`, the event holds when `(pre, ch)` is
  exceptional for the word, or when a candidate `m` of the input that fails the claim or whose
  message is not honest still passes the updated claim on its fold. The first is bounded by
  `McaBoundAt` or by the cutoff. The second, for each of at most `L` candidates, by
  `ClaimSoundness`, with error `claimDegree / |F|`.
* **The extractor.** Take the first `2 ^ c + R.loss` folded agreements in domain order.
  Discarding the errors leaves at least `2 ^ c` correct positions. For each choice of positions
  to discard, `CompPoly.solveLinearMulti` recovers all rows with one reduction of the
  point-weight matrix. The number of trials is polynomial in the row size for fixed loss. The
  extractor checks the input agreement and fold of each decoded message and returns the first
  match, or zero.
* **The error term.** `foldChalError` is `noncomputable`: it states the probability bound with
  arithmetic on `ℝ≥0∞`. The extractor and the state functions never evaluate it.
* **The read-back.** The equation `K.extractAlong x tr w = some (leaf x tr w)` for a bad-event
  state function is `Choreo.badEventsKnowledgeStateFunction_extractAlong`, which
  `foldRoundKnowledgeStateFunction_extractAlong` specializes to this round.
* **The loop.** `foldLoopKnowledgeStateFunction` is
  `Choreo.repeatDownKnowledgeStateFunction` with `foldRel R E j (thr j) (word j)` at boundary `j`.
  The tail is the loop of no rounds, `foldLoop R 0`, which casts the bit count `0 + c` to `c`. The
  premises on the rounds (`hthr`, `hrow`, `hN`, `hword`, `hmca`, `hL`) are for `j : Fin k`, the
  rounds that the loop runs. A premise at an unused level would ask the starting word to come
  from a level that no round produces, and it can fail. The extractor of a loop of `k + 1` rounds
  extracts with the loop of `k` rounds first, and then applies the leaf of round `k`
  (`foldLoopKnowledgeStateFunction_extractAlong_succ`).

## References

* [Arnon, G., Chiesa, A., Fenzi, G., and Yogev, E., *WHIR: Reed–Solomon Proximity Testing
    with Super-Fast Verification*][ACFY24]
* [Bünz, B., Chiesa, A., Fenzi, G., Wang, W., *Linear-Time Accumulation Schemes*, ePrint
  2025/753][BCFW25]
-/

@[expose] public section

namespace Whir

open Interactive Interactive.Choreo OracleComp Finset
open scoped ENNReal

/-! ## Message bits and degrees -/

section Degrees

variable {F : Type} [Field F] {c : ℕ}

/-- **Every message has rows below `2 ^ c`.** A row has `2 ^ c` entries, so its support is below
`2 ^ c`. With `d + 1 = 2 ^ c`, every message satisfies `RowsSupportLT k (d + 1)`. -/
theorem rowsSupportLT_two_pow (k : ℕ) (m : Fin (2 ^ (k + c)) → F) : RowsSupportLT k (2 ^ c) m :=
  fun _ w hw => absurd w.isLt (Nat.not_lt.mpr hw)

end Degrees

/-! ## Bounds for one pre-challenge -/

namespace FoldingRound

variable {F : Type} [Field F] {ι : Type} {c : ℕ} (R : FoldingRound F ι c)

open Classical in
/-- **The mutual correlated agreement bound for one pre-challenge.** For every pre-challenge `pre`
and every received word `f`, the challenges `ch` with `(pre, ch)` exceptional are at most an `ε`
fraction of all challenges. The round uses it because the pre-challenge and the challenge are
separate nodes. -/
def McaBoundAt (dom : ι ↪ F) (j d A : ℕ) (ε : ℝ≥0∞) : Prop :=
  ∀ (pre : R.PreChal) (f : Fin (2 ^ (j + 1)) → ι → F),
    ((univ.filter fun ch : R.Chal => R.exceptional dom d A f (pre, ch)).card : ℝ≥0∞) /
      Fintype.card R.Chal ≤ ε

/-- **`McaBound` gives `McaBoundAt` for a trivial pre-challenge.** If the pre-challenge space has
one element, as for the scalar fold and for the deployed affine fold, the pairs of challenges are
the challenges. -/
theorem McaBoundAt.of_subsingleton [Subsingleton R.PreChal] {dom : ι ↪ F} {j d A : ℕ}
    {ε : ℝ≥0∞} (h : R.McaBound dom j d A ε) : R.McaBoundAt dom j d A ε := by
  classical
  intro pre f
  refine le_trans ?_ (h f)
  have hcard : Fintype.card (R.PreChal × R.Chal) = Fintype.card R.Chal := by
    have : Unique R.PreChal := uniqueOfSubsingleton pre
    rw [Fintype.card_prod, Fintype.card_unique, one_mul]
  rw [hcard]
  refine ENNReal.div_le_div_right ?_ _
  exact_mod_cast card_le_card_of_injOn (fun ch => (pre, ch))
    (fun ch hch => by simpa using hch) (fun a _ b _ hab => (Prod.mk.inj hab).2)

open Polynomial in
/-- **The fold of recovered rows is the fold of the code.** Let `m` be a message whose rows
`rows (j + 1) m` encode to the evaluations of polynomials `Q v` with `RowDegreeBound d`, as the lift
of `NonExceptionalWitnessLift` produces them. Then folding the columns of the interleaved word of
`m` by `(pre, ch)` gives the interleaved word of the folded message `R.foldMessage pre ch m`.

This is the statement of `Complete.column`, without the headroom hypothesis
`RowsSupportLT (j + 1) D m` with `D + growth ≤ 2 ^ c`. Recovered rows have no such room in
general, so the extractor cannot use `Complete.column`. The cases are:

* **The scalar fold.** It has `growth = 0`, so `Complete.column` at `D = 2 ^ c` applies to every
  message (`RowLiftCompat.of_growth_zero`).
* **The two affine folds.** Suppose that `d + 1 = 2 ^ c ≤ Fintype.card ι`, the basis is
  degree-ordered (as in the monomial and novel bases), and the shift satisfies `MulX.Spec E`.
  The deployed fold requires degree strictly below `d` only for the even row, which it passes
  to `MulX.mulX`. In the equal-degree fold, both rows have degree strictly below `d`,
  so their combination `F + θ G` passed to `MulX.mulX` does too. By injectivity of evaluation
  (`ProductEncoding.enc_injective`), each such input row has support below `2 ^ c - 1`, as
  required by `MulX.Spec`.
* **A product encoding whose basis is not degree-ordered.** The headroom can fail, and so can this
  statement. The hypothesis is then a genuine assumption on the pair of the round and the
  encoding. -/
def RowLiftCompat (R : FoldingRound F ι c) (E : ProductEncoding F c ι) (j d : ℕ) : Prop :=
  ∀ (pre : R.PreChal) (ch : R.Chal) (Q : Fin (2 ^ (j + 1)) → F[X])
    (m : Fin (2 ^ (j + c + 1)) → F),
    (∀ v, R.RowDegreeBound d v (Q v)) →
    (∀ v x, E.toEvaluableCode.enc (rows (j + 1) (castMessageBits j m) v) x =
      (Q v).eval (E.dom x)) →
    ∀ x, R.foldColumn pre ch (E.dom x)
        (E.toEvaluableCode.interleavedWord (j + 1) (castMessageBits j m) x) =
      E.toEvaluableCode.interleavedWord j (R.foldMessage pre ch m) x

/-- **A fold with no growth satisfies `RowLiftCompat`.** If `R.growth = 0`, then every message
meets the headroom hypothesis of `Complete.column` at `D = 2 ^ c`, since every message satisfies
`RowsSupportLT (j + 1) (2 ^ c)` (`rowsSupportLT_two_pow`). So `hC.column` gives the statement for
every message, and the polynomial rows are not needed. -/
theorem RowLiftCompat.of_growth_zero {R : FoldingRound F ι c} {E : ProductEncoding F c ι}
    {j d : ℕ} (hC : R.Complete E j) (hg : R.growth = 0) : R.RowLiftCompat E j d := by
  intro pre ch _ m _ _
  exact hC.column pre ch m (2 ^ c) (by simp [hg]) (rowsSupportLT_two_pow _ _)

end FoldingRound

/-! ## The cutoff split of a joint bound -/

/-- **The probability bounds of a level or a closing stage.** The extractors use none of them. -/
structure StageErrors where
  /-- The mutual correlated agreement error of round `j`. -/
  foldErr : ℕ → ℝ≥0∞
  /-- The position sampler's miss probability bound. -/
  missErr : ℝ≥0∞
  /-- A joint certificate uses `some δ`, a fixed-pre-challenge certificate uses `none`. -/
  cutoff : ℕ → Option ℝ≥0∞ := fun _ => none

/-- The pre-challenge is marked when the exceptional fraction exceeds its cutoff. -/
def StageErrors.mark (e : StageErrors) (j : ℕ) (rate : ℝ≥0∞) : Prop :=
  match e.cutoff j with
  | none => False
  | some δ => δ < rate

/-- The charge at the pre-challenge of round `j`. -/
noncomputable def StageErrors.pre (e : StageErrors) (j : ℕ) : ℝ≥0∞ :=
  match e.cutoff j with
  | none => 0
  | some δ => e.foldErr j / δ

/-- The exceptional fraction allowed at an unmarked pre-challenge. -/
def StageErrors.main (e : StageErrors) (j : ℕ) : ℝ≥0∞ :=
  (e.cutoff j).getD (e.foldErr j)

section Agreement

variable {F ι : Type} [Field F] {c : ℕ} (R : FoldingRound F ι c)

/-- **The agreement bound of round `j`.** Without a cutoff it is `McaBoundAt`, the bound for
every fixed pre-challenge. With a cutoff `δ` it is the joint bound `McaBound` and `0 < δ`. -/
def FoldingRound.McaEstimate (dom : ι ↪ F) (j d A : ℕ) (e : StageErrors) : Prop :=
  match e.cutoff j with
  | none => R.McaBoundAt dom j d A (e.foldErr j)
  | some δ => 0 < δ ∧ R.McaBound dom j d A (e.foldErr j)

open Classical in
/-- The fraction of exceptional challenges for the fixed pre-challenge `pre`. -/
noncomputable def FoldingRound.exceptionRate (dom : ι ↪ F) {j : ℕ} (d A : ℕ)
    (f : Fin (2 ^ (j + 1)) → ι → F) (pre : R.PreChal) : ℝ≥0∞ :=
  ((univ.filter fun ch => R.exceptional dom d A f (pre, ch)).card : ℝ≥0∞) /
    Fintype.card R.Chal

/-- **The marked pre-challenges are rare.** A uniform pre-challenge is marked with probability at
most `e.pre j`: `0` without a cutoff, and `foldErr j / δ` with a cutoff `δ`
(`Finset.card_filter_fiber_gt_div_le`). -/
theorem prob_marked_le [SampleableType R.PreChal] {dom : ι ↪ F} {j d A : ℕ}
    {e : StageErrors} (hmca : R.McaEstimate dom j d A e)
    (f : Fin (2 ^ (j + 1)) → ι → F) :
    Pr{let pre ← $ᵗ R.PreChal}[e.mark j (R.exceptionRate dom d A f pre)] ≤ e.pre j := by
  classical
  unfold FoldingRound.McaEstimate at hmca
  unfold StageErrors.mark StageErrors.pre
  cases h : e.cutoff j with
  | none => exact (prEvent_false _).le
  | some δ =>
    rw [h] at hmca
    rw [SampleableType.prEvent_uniformSample]
    exact Finset.card_filter_fiber_gt_div_le (R.exceptional dom d A f) hmca.1 (hmca.2 f)

end Agreement

/-! ## The relations of a round -/

section Relations

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {ι : Type} [Fintype ι] {c : ℕ}
  {B : OracleBundle} (R : FoldingRound F ι c) (E : ProductEncoding F c ι)

/-- **The folding round at row level `j`**, from `j + 1 + c` bits to `j + c` bits. It is
`foldRoundOf R j (Nat.add_right_comm j 1 c)`, the body of `foldLoop`. -/
abbrev foldRoundAt (j : ℕ) :
    Choreo.OracleScript (FoldStmt R (j + 1 + c)) B (FoldStmt R (j + c)) B (foldRoundSpec R)
      (Fin (2 ^ (j + 1 + c)) → F) (Fin (2 ^ (j + c)) → F) :=
  foldRoundOf R j (Nat.add_right_comm j 1 c)

/-- The set of statement-message pairs for a single claim. The message is a candidate with
threshold `A` for the word `word x` at row level `k`, and the claim of the statement holds on it. -/
abbrev foldRel (k A : ℕ) (word : FoldStmt R (k + c) × B.Data → ι → Fin (2 ^ k) → F) :
    Set ((FoldStmt R (k + c) × B.Data) × (Fin (2 ^ (k + c)) → F)) :=
  CandidateRel E.toEvaluableCode k A word (fun x => [x.1.claim])

@[simp]
theorem mem_foldRel_iff (k A : ℕ) (word : FoldStmt R (k + c) × B.Data → ι → Fin (2 ^ k) → F)
    (x : FoldStmt R (k + c) × B.Data) (m : Fin (2 ^ (k + c)) → F) :
    (x, m) ∈ foldRel R E k A word ↔
      m ∈ candidates E.toEvaluableCode k A (word x) ∧ AllHold [x.1.claim] m :=
  Iff.rfl

/-- **The word of the output is the fold of the word of the input.** The output word of the
statement after the round with challenges `(pre, ch)` and message `msg` is the fold of every column
of the input word by `(pre, ch)`, at the field value of the position. -/
def FoldWordCompat (j : ℕ) (word : FoldStmt R (j + 1 + c) × B.Data → ι → Fin (2 ^ (j + 1)) → F)
    (word' : FoldStmt R (j + c) × B.Data → ι → Fin (2 ^ j) → F) : Prop :=
  ∀ (s : FoldStmt R (j + 1 + c)) (o : B.Data) (pre : R.PreChal) (msg : R.Msg) (ch : R.Chal)
    (x : ι),
    word' (⟨R.updateClaim pre ch msg (s.claim.cast (Nat.add_right_comm j 1 c)),
        s.history ++ [(pre, ch)]⟩, o) x = R.foldColumn pre ch (E.dom x) (word (s, o) x)

end Relations

/-! ## Decoding trials -/

section Trials

variable {F ι : Type} [Field F] [DecidableEq F] [Fintype ι] {c : ℕ}
  (R : FoldingRound F ι c) (E : ProductEncoding F c ι) (j : ℕ)
  (pre : R.PreChal) (ch : R.Chal) (f : ι → Fin (2 ^ (j + 1)) → F)
  (w : Fin (2 ^ (j + c)) → F)

/-- Positions where the output witness agrees with the folded received word. -/
def agreeSet : Finset ι :=
  univ.filter fun x =>
    E.toEvaluableCode.interleavedWord j w x = R.foldColumn pre ch (E.dom x) (f x)

variable [LinearOrder ι]

/-- Recover all rows from the columns at `U`, provided there are exactly `2 ^ c` positions. -/
def decodeAt (U : Finset ι) : Option (Fin (2 ^ (j + 1 + c)) → F) :=
  if h : U.card = 2 ^ c then
    let pts := U.orderEmbOfFin h
    let A := fun i => (E.pointWeight (E.dom (pts i))).table
    let B := fun v i => f (pts i) v
    (CompPoly.solveLinearMulti A B).map (ofRows (j + 1))
  else none

omit [Fintype ι] in
private theorem decodeAt_eq {U : Finset ι} (hU : U.card = 2 ^ c)
    (m : Fin (2 ^ (j + 1 + c)) → F)
    (h : ∀ x ∈ U, E.toEvaluableCode.interleavedWord (j + 1) m x = f x) :
    decodeAt E j f U = some m := by
  unfold decodeAt
  rw [dite_eq_left hU]
  dsimp only
  rw [CompPoly.solveLinearMulti_spec _ _ (rows (j + 1) m) ?_ ?_, Option.map_some, ofRows_rows]
  · intro x y he
    apply E.eq_of_enc_eqOn hU.ge
    intro z hz
    obtain ⟨i, rfl⟩ := Set.mem_range.mp (show z ∈ Set.range (U.orderEmbOfFin hU) by
      rwa [range_orderEmbOfFin])
    exact he i
  · exact fun v i => congrFun (h _ (U.orderEmbOfFin_mem hU i)) v

/-- Try all ways to discard the excess positions in the first `2 ^ c + R.loss` agreements.
Enumerating discarded positions gives one trial at zero loss and at most `2 ^ c + 1` at
loss one. A shorter prefix still gives trials if it contains at least `2 ^ c` positions. -/
def decodeTrials : List (Fin (2 ^ (j + 1 + c)) → F) :=
  let T := ((agreeSet R E j pre ch f w).sort (· ≤ ·)).take (2 ^ c + R.loss)
  if 2 ^ c ≤ T.length then
    (T.sublistsLen (T.length - 2 ^ c)).filterMap fun drop =>
      decodeAt E j f (T.toFinset \ drop.toFinset)
  else []

/-- The number of decoded messages is bounded by the number of possible discarded subsets. -/
theorem decodeTrials_length_le :
    (decodeTrials R E j pre ch f w).length ≤ (2 ^ c + R.loss).choose R.loss := by
  unfold decodeTrials
  dsimp only
  split
  · rename_i h
    refine (List.length_filterMap_le _ _).trans ?_
    rw [List.length_sublistsLen, Nat.choose_symm h, ← Nat.choose_symm_add]
    exact Nat.choose_le_choose _ (by rw [List.length_take]; exact min_le_left _ _)
  · exact Nat.zero_le _

/-- Every message with at most `R.loss` errors on a sufficiently large agreement set occurs
among the decoding trials. -/
theorem mem_decodeTrials (m : Fin (2 ^ (j + 1 + c)) → F)
    (hsize : 2 ^ c + R.loss ≤ (agreeSet R E j pre ch f w).card)
    (herr : ((agreeSet R E j pre ch f w).filter fun x =>
      E.toEvaluableCode.interleavedWord (j + 1) m x ≠ f x).card ≤ R.loss) :
    m ∈ decodeTrials R E j pre ch f w := by
  let S := agreeSet R E j pre ch f w
  let T := (S.sort (· ≤ ·)).take (2 ^ c + R.loss)
  have ht : T.length = 2 ^ c + R.loss := by
    simp only [T, List.length_take, length_sort, min_eq_left hsize, S]
  have hd : T.Nodup := (sort_nodup _ _).take
  have hc : T.toFinset.card = T.length := List.toFinset_card_of_nodup hd
  have hs : T.toFinset ⊆ S := fun x hx =>
    (mem_sort _).mp (List.mem_of_mem_take (List.mem_toFinset.mp hx))
  let bad := S.filter fun x => E.toEvaluableCode.interleavedWord (j + 1) m x ≠ f x
  have hb : bad.card ≤ R.loss := herr
  have hg : 2 ^ c ≤ (T.toFinset \ bad).card :=
    le_trans (by omega : 2 ^ c ≤ T.toFinset.card - bad.card) (le_card_sdiff _ _)
  obtain ⟨U, hu, hU⟩ := exists_subset_card_eq hg
  have hsub : U ⊆ T.toFinset := hu.trans sdiff_subset
  let drop := T.filter fun x => decide (x ∉ U)
  have he : drop.toFinset = T.toFinset \ U := by ext; simp [drop]
  have hl : drop.length = T.length - 2 ^ c := by
    rw [← List.toFinset_card_of_nodup (hd.filter _), he, card_sdiff_of_subset hsub, hc, hU]
  unfold decodeTrials
  dsimp only
  rw [ite_eq_left (show 2 ^ c ≤ T.length by omega)]
  refine List.mem_filterMap.mpr ⟨drop, List.mem_sublistsLen.mpr ⟨List.filter_sublist, hl⟩, ?_⟩
  change decodeAt E j f (T.toFinset \ drop.toFinset) = some m
  rw [he, Finset.sdiff_sdiff_eq_self hsub]
  apply decodeAt_eq E j f hU
  intro x hx
  exact by_contra fun hn => (mem_sdiff.mp (hu hx)).2 (mem_filter.mpr ⟨hs (hsub hx), hn⟩)

end Trials

/-! ## The bad events of a round -/

section BadEvents

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {ι : Type} [Fintype ι] {c : ℕ}
  {B : OracleBundle} (R : FoldingRound F ι c) (E : ProductEncoding F c ι) (j d A : ℕ)
  (word : FoldStmt R (j + 1 + c) × B.Data → ι → Fin (2 ^ (j + 1)) → F)

/-- **The bad challenges of a round**, at the input `x`, for the pre-challenge `pre` and the
prover's message `msg`. The challenge `ch` is bad when `(pre, ch)` is exceptional for the word of
`x`, or when some candidate `m` of the input, with threshold `A - R.loss`, fails the claim or has a
message that is not the honest one, and the updated claim still holds on its fold. -/
def foldChalBad (x : FoldStmt R (j + 1 + c) × B.Data) (pre : R.PreChal) (msg : R.Msg)
    (ch : R.Chal) : Prop :=
  R.exceptional E.dom d A (fun v y => word x y v) (pre, ch) ∨
    ∃ m ∈ candidates E.toEvaluableCode (j + 1) (A - R.loss) (word x),
      ¬ ((x.1.claim.cast (Nat.add_right_comm j 1 c)).Holds
            (castMsg (Nat.add_right_comm j 1 c) m) ∧
          msg = R.honestMsg pre (x.1.claim.cast (Nat.add_right_comm j 1 c)).weight
            (castMsg (Nat.add_right_comm j 1 c) m)) ∧
        (R.updateClaim pre ch msg (x.1.claim.cast (Nat.add_right_comm j 1 c))).Holds
          (R.foldMessage pre ch (castMsg (Nat.add_right_comm j 1 c) m))

/-- **The bad events of a folding round.** There is none at the pre-challenge. At the challenge,
the event is `foldChalBad` for the pre-challenge and the message of the transcript. -/
def foldRoundBadEvents (x : FoldStmt R (j + 1 + c) × B.Data) :
    BadEventTree oracleRoles (foldRoundSpec R) :=
  .oracleChallenge (fun _ => False) fun pre =>
    .message fun msg =>
      .oracleChallenge (fun ch => foldChalBad R E j d A word x pre msg ch) fun _ => .done

/-- The fraction of exceptional challenges of the word of `x` at the pre-challenge `pre`. -/
noncomputable def foldRate (x : FoldStmt R (j + 1 + c) × B.Data) (pre : R.PreChal) : ℝ≥0∞ :=
  R.exceptionRate E.dom d A (fun v y => word x y v) pre

/-- **The split bad events of a folding round.** The pre-challenge is bad when `mark` holds at its
exceptional fraction. The challenge is bad when the pre-challenge is unmarked and `foldChalBad`
holds. With `mark` false this is `foldRoundBadEvents`. -/
def splitRoundBadEvents (mark : ℕ → ℝ≥0∞ → Prop) (x : FoldStmt R (j + 1 + c) × B.Data) :
    BadEventTree oracleRoles (foldRoundSpec R) :=
  .oracleChallenge (fun pre => mark j (foldRate R E j d A word x pre)) fun pre =>
    .message fun msg =>
      .oracleChallenge (fun ch => ¬ mark j (foldRate R E j d A word x pre) ∧
        foldChalBad R E j d A word x pre msg ch) fun _ => .done

/-- The split events cover every bad event of `foldRoundBadEvents`. -/
theorem splitRoundBadEvents_occurs (mark : ℕ → ℝ≥0∞ → Prop)
    (x : FoldStmt R (j + 1 + c) × B.Data) (tr : OracleTranscript (foldRoundSpec R))
    (h : (foldRoundBadEvents R E j d A word x).Occurs tr) :
    (splitRoundBadEvents R E j d A word mark x).Occurs tr := by
  obtain ⟨pre, msg, ch, ⟨⟩⟩ := tr
  by_cases hp : mark j (foldRate R E j d A word x pre)
  · exact Or.inl hp
  · exact Or.inr (Or.inl ⟨hp, (h.resolve_left id).resolve_right id⟩)

variable [LinearOrder ι]

/-- The first decoded candidate that folds to `w`, or zero if no trial qualifies. -/
def foldRoundExtract (x : FoldStmt R (j + 1 + c) × B.Data)
    (tr : OracleTranscript (foldRoundSpec R)) (w : Fin (2 ^ (j + c)) → F) :
    Fin (2 ^ (j + 1 + c)) → F :=
  ((decodeTrials R E j tr.1 tr.2.2.1 (word x) w).find? fun m =>
    decide (A - R.loss ≤ #(univ.filter fun y =>
      E.toEvaluableCode.interleavedWord (j + 1) m y = word x y) ∧
      R.foldMessage tr.1 tr.2.2.1 (castMsg (Nat.add_right_comm j 1 c) m) = w)).getD 0

/-- If sufficiently many positions agree after folding and some qualifying lift makes at
most `R.loss` errors there, the extractor returns a candidate folding to `w`. -/
theorem foldRoundExtract_spec
    (x : FoldStmt R (j + 1 + c) × B.Data) (tr : OracleTranscript (foldRoundSpec R))
    (w : Fin (2 ^ (j + c)) → F)
    (hsize : 2 ^ c + R.loss ≤ (agreeSet R E j tr.1 tr.2.2.1 (word x) w).card)
    (h : ∃ m ∈ candidates E.toEvaluableCode (j + 1) (A - R.loss) (word x),
      R.foldMessage tr.1 tr.2.2.1 (castMsg (Nat.add_right_comm j 1 c) m) = w ∧
      ((agreeSet R E j tr.1 tr.2.2.1 (word x) w).filter fun y =>
        E.toEvaluableCode.interleavedWord (j + 1) m y ≠ word x y).card ≤ R.loss) :
    foldRoundExtract R E j A word x tr w ∈
        candidates E.toEvaluableCode (j + 1) (A - R.loss) (word x) ∧
      R.foldMessage tr.1 tr.2.2.1
        (castMsg (Nat.add_right_comm j 1 c) (foldRoundExtract R E j A word x tr w)) = w := by
  simp only [mem_candidates] at h ⊢
  unfold foldRoundExtract
  cases hfind : List.find? _ _ with
  | none =>
    obtain ⟨m, hm, heq, herr⟩ := h
    exact False.elim (List.find?_eq_none.mp hfind m
      (mem_decodeTrials R E j _ _ _ _ m hsize herr)
      (decide_eq_true ⟨hm, heq⟩))
  | some m =>
    have hm := List.find?_some hfind
    exact of_decide_eq_true hm

/-- **The extractor returns zero when no message qualifies.** If no candidate of the input folds
to `w` under the challenges of the transcript, then `foldRoundExtract` returns the zero message. -/
theorem foldRoundExtract_eq_zero (x : FoldStmt R (j + 1 + c) × B.Data)
    (tr : OracleTranscript (foldRoundSpec R)) (w : Fin (2 ^ (j + c)) → F)
    (h : ¬ ∃ m ∈ candidates E.toEvaluableCode (j + 1) (A - R.loss) (word x),
      R.foldMessage tr.1 tr.2.2.1 (castMsg (Nat.add_right_comm j 1 c) m) = w) :
    foldRoundExtract R E j A word x tr w = 0 := by
  simp only [mem_candidates] at h
  unfold foldRoundExtract
  rw [List.find?_eq_none.mpr (fun m _ hm => h ⟨m, of_decide_eq_true hm⟩)]
  rfl

end BadEvents

/-! ## The terminal condition and the state function -/

section StateFunction

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {ι : Type} [Fintype ι] {c : ℕ}
  {B : OracleBundle} (R : FoldingRound F ι c) (E : ProductEncoding F c ι) (j d A : ℕ)
  (word : FoldStmt R (j + 1 + c) × B.Data → ι → Fin (2 ^ (j + 1)) → F)
  (word' : FoldStmt R (j + c) × B.Data → ι → Fin (2 ^ j) → F)

/-- Away from exceptional challenges, an output candidate lifts to an input candidate
whose fold is the output message and which disagrees on at most `R.loss` folded agreements. -/
theorem exists_fold_candidate (hd : d + 1 = 2 ^ c) (hcard : 2 ^ c ≤ Fintype.card ι)
    (hrow : R.RowLiftCompat E j d) (hN : R.NonExceptionalWitnessLift E.dom j d A)
    (f : ι → Fin (2 ^ (j + 1)) → F) (pre : R.PreChal) (ch : R.Chal)
    (hne : ¬ R.exceptional E.dom d A (fun v x => f x v) (pre, ch))
    (w : Fin (2 ^ (j + c)) → F)
    (hw : w ∈ candidates E.toEvaluableCode j A (fun x => R.foldColumn pre ch (E.dom x) (f x))) :
    ∃ m ∈ candidates E.toEvaluableCode (j + 1) (A - R.loss) f,
      R.foldMessage pre ch (castMsg (Nat.add_right_comm j 1 c) m) = w ∧
      ((agreeSet R E j pre ch f w).filter fun x =>
        E.toEvaluableCode.interleavedWord (j + 1) m x ≠ f x).card ≤ R.loss := by
  choose P hdeg heval using fun u =>
    ReedSolomon.mem_code_iff_eval.mp (E.interleavedWord_mem_code j w u)
  have hP (u) : (P u).degree ≤ d := by
    rw [← Polynomial.degree_lt_succ_iff, hd]
    exact hdeg u
  let S := univ.filter fun x => ∀ u,
    (P u).eval (E.dom x) = R.foldColumn pre ch (E.dom x) (f x) u
  have hS : A ≤ S.card := by
    refine ((mem_candidates _ _ _ _ _).mp hw).trans (card_le_card ?_)
    intro x hx
    exact mem_filter.mpr ⟨mem_univ _, fun u =>
      (heval u x).trans (congrFun (mem_filter.mp hx).2 u)⟩
  obtain ⟨Q, hQ, hfold, hloss⟩ :=
    hN (fun v x => f x v) (pre, ch) P hne hP hS
  have hrange (v) : (fun x => (Q v).eval (E.dom x)) ∈ LinearMap.range E.toEvaluableCode.enc := by
    rw [E.range_enc, ← hd]
    exact ReedSolomon.evalOnPoints_mem_code_succ_of_degree_le (hQ v).degree_le
  choose r hr using fun v => LinearMap.mem_range.mp (hrange v)
  let m := ofRows (j + 1) r
  have hm (v x) : E.toEvaluableCode.enc (rows (j + 1) m v) x = (Q v).eval (E.dom x) := by
    rw [show rows (j + 1) m = r from rows_ofRows _ _]
    exact congrFun (hr v) x
  refine ⟨m, (mem_candidates _ _ _ _ _).mpr ?_, ?_, ?_⟩
  · let mismatch (x : ι) := ∃ v, (Q v).eval (E.dom x) ≠ f x v
    have hb : (S.filter mismatch).card ≤ R.loss := hloss
    have ht := card_filter_add_card_filter_not (s := S) mismatch
    have hgood : A - R.loss ≤ (S.filter fun x => ¬ mismatch x).card := by omega
    refine hgood.trans (card_le_card ?_)
    intro x hx
    refine mem_filter.mpr ⟨mem_univ _, funext fun v => (hm v x).trans ?_⟩
    exact by_contra fun h => (mem_filter.mp hx).2 ⟨v, h⟩
  · apply E.toEvaluableCode.interleavedWord_injective (E.enc_injective hcard) j
    funext x
    have hcol := hrow pre ch Q (castMsg (Nat.add_right_comm j 1 c) m) hQ hm x
    refine hcol.symm.trans ?_
    have he : E.toEvaluableCode.interleavedWord (j + 1) m x =
        fun v => (Q v).eval (E.dom x) := funext fun v => hm v x
    change R.foldColumn pre ch (E.dom x) (E.toEvaluableCode.interleavedWord (j + 1) m x) = _
    rw [he]
    exact funext fun u => (hfold x u).symm.trans (heval u x)
  · refine le_trans (card_le_card ?_) hloss
    intro x hx
    obtain ⟨ha, hn⟩ := mem_filter.mp hx
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, fun u =>
      (heval u x).trans (congrFun (mem_filter.mp ha).2 u)⟩, ?_⟩
    by_contra! he
    exact hn (funext fun v => (hm v x).trans (he v))

variable [LinearOrder ι]

/-- **The terminal condition of a folding round.** Let `d` bound the output row degrees, with
`d + 1 = 2 ^ c`, let the domain have at least `2 ^ c` points, let the round satisfy the
row-lift compatibility `RowLiftCompat` and the witness lift at `j`, let `word'` be the fold of
`word`, and let `2 ^ c + R.loss ≤ A`. If the output witness `w` is a candidate for the
folded word with the updated claim, then the extracted message is a candidate for the input word
with the input claim, or a bad event occurred on the transcript. -/
theorem foldRound_knowledgeTerminal (hd : d + 1 = 2 ^ c) (hcard : 2 ^ c ≤ Fintype.card ι)
    (hrow : R.RowLiftCompat E j d) (hN : R.NonExceptionalWitnessLift E.dom j d A)
    (hword : FoldWordCompat R E j word word') (hA : 2 ^ c + R.loss ≤ A)
    (x : FoldStmt R (j + 1 + c) × B.Data)
    (tr : OracleTranscript (foldRoundSpec R)) (w : Fin (2 ^ (j + c)) → F)
    (hout : (((foldRoundAt (B := B) R j x.1).eval x.2 tr).2, w) ∈
      foldRel R E j A word') :
    (x, foldRoundExtract R E j A word x tr w) ∈ foldRel R E (j + 1) (A - R.loss) word ∨
      (foldRoundBadEvents R E j d A word x).Occurs tr := by
  obtain ⟨pre, msg, ch, ⟨⟩⟩ := tr
  by_cases hbad : foldChalBad R E j d A word x pre msg ch
  · exact Or.inr (Or.inr (Or.inl hbad))
  left
  let cl := x.1.claim.cast (Nat.add_right_comm j 1 c)
  have hw : w ∈ candidates E.toEvaluableCode j A
      (fun y => R.foldColumn pre ch (E.dom y) (word x y)) := by
    rw [← funext (hword x.1 x.2 pre msg ch)]
    exact hout.1
  have hlift := exists_fold_candidate R E j d A hd hcard hrow hN (word x) pre ch
    (fun h => hbad (.inl h)) w hw
  have hpass : (R.updateClaim pre ch msg cl).Holds w :=
    hout.2 _ (List.mem_singleton_self _)
  obtain ⟨hmem, heq⟩ := foldRoundExtract_spec R E j A word x
    ⟨pre, msg, ch, ⟨⟩⟩ w (hA.trans ((mem_candidates _ _ _ _ _).mp hw)) hlift
  refine ⟨hmem, ?_⟩
  simp only [AllHold, List.mem_singleton, forall_eq]
  apply (LinearClaim.holds_cast (Nat.add_right_comm j 1 c) _ _).mp
  by_contra hfail
  exact hbad (.inr ⟨_, hmem, fun h => hfail h.1, heq.symm ▸ hpass⟩)

/-- **The state function of a folding round**, from `foldRel R E (j + 1) (A - R.loss) word` to
`foldRel R E j A word'`: the bad-event state function of `splitRoundBadEvents` with the marking
`mark` of the pre-challenges, whose leaf is `foldRoundExtract`. The agreement threshold leaves
enough positions to decode all rows. -/
def foldRoundKnowledgeStateFunction (mark : ℕ → ℝ≥0∞ → Prop) (hd : d + 1 = 2 ^ c)
    (hcard : 2 ^ c ≤ Fintype.card ι) (hrow : R.RowLiftCompat E j d)
    (hN : R.NonExceptionalWitnessLift E.dom j d A) (hword : FoldWordCompat R E j word word')
    (hA : 2 ^ c + R.loss ≤ A) :
    (oracleVerifier (foldRoundAt (B := B) R j)).KnowledgeStateFunction
      (foldRel R E (j + 1) (A - R.loss) word)
      (foldRel R E j A word') :=
  badEventsKnowledgeStateFunction (foldRoundAt (B := B) R j)
    (foldRel R E (j + 1) (A - R.loss) word) (foldRel R E j A word')
    (splitRoundBadEvents R E j d A word mark) (foldRoundExtract R E j A word)
    (fun x tr w _ hout => (foldRound_knowledgeTerminal R E j d A word word' hd hcard hrow hN
      hword hA x tr w hout).imp_right (splitRoundBadEvents_occurs R E j d A word mark x tr))

/-- **The extractor of a folding round** reads the leaf `foldRoundExtract` back: along every
transcript the state function returns the message that the leaf extracts from the output
witness. -/
theorem foldRoundKnowledgeStateFunction_extractAlong (mark : ℕ → ℝ≥0∞ → Prop)
    (hd : d + 1 = 2 ^ c)
    (hcard : 2 ^ c ≤ Fintype.card ι) (hrow : R.RowLiftCompat E j d)
    (hN : R.NonExceptionalWitnessLift E.dom j d A) (hword : FoldWordCompat R E j word word')
    (hA : 2 ^ c + R.loss ≤ A) (x : FoldStmt R (j + 1 + c) × B.Data)
    (tr : OracleTranscript (foldRoundSpec R)) (w : Fin (2 ^ (j + c)) → F) :
    (foldRoundKnowledgeStateFunction R E j d A word word' mark hd hcard hrow hN hword
        hA).extractAlong x tr w = some (foldRoundExtract R E j A word x tr w) := by
  unfold foldRoundKnowledgeStateFunction
  rw [badEventsKnowledgeStateFunction_extractAlong]

end StateFunction

/-! ## Errors and the bound of a round -/

section Bounds

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {ι : Type} [Fintype ι] {c : ℕ}
  {B : OracleBundle} (R : FoldingRound F ι c) (E : ProductEncoding F c ι) (j d A : ℕ)
  (word : FoldStmt R (j + 1 + c) × B.Data → ι → Fin (2 ^ (j + 1)) → F)

/-- **The error at the challenge of a round**: the mutual correlated agreement error `ε` plus the
claim error `claimDegree / |F|` for each of the `L` candidates. -/
noncomputable def foldChalError (ε : ℝ≥0∞) (L : ℕ) : ℝ≥0∞ :=
  ε + L * R.claimDegree / Fintype.card F

/-- **The errors of folding round `i`**: `e.pre i` at the pre-challenge, and
`foldChalError R (e.main i) (L i)` at the challenge. -/
noncomputable def splitRoundError (e : StageErrors) (L : ℕ → ℕ) (i : ℕ) :
    ChallengeNode oracleRoles (foldRoundSpec R) → ℝ≥0∞ :=
  fun nd => if nd.val matches .inl _ then e.pre i else foldChalError R (e.main i) (L i)

/-- The total error of round `i` on every transcript. -/
noncomputable def splitRoundSum (e : StageErrors) (L : ℕ → ℕ) (i : ℕ) : ℝ≥0∞ :=
  e.pre i + foldChalError R (e.main i) (L i)

variable [SampleableType R.Chal]

/-- **The bound at the challenge of a round.** Let `McaEstimate` hold for `e`, let the claim bound
hold at `j`, and let the list of candidates of the input have at most `L` members. Then for every
unmarked pre-challenge and every message, a uniform challenge is bad with probability at most
`e.main j + L * claimDegree / |F|`. The first term bounds the exceptional challenges: by
`McaBoundAt` without a cutoff, and by the cutoff at an unmarked pre-challenge. The second is the
union over the candidates of `ClaimSoundness`. -/
theorem prob_unmarked_le {e : StageErrors} (hmca : R.McaEstimate E.dom j d A e)
    (hclaim : R.ClaimSoundness j) (x : FoldStmt R (j + 1 + c) × B.Data) {L : ℕ}
    (hL : (candidates E.toEvaluableCode (j + 1) (A - R.loss) (word x)).card ≤ L)
    (pre : R.PreChal) (msg : R.Msg) :
    Pr{let ch ← $ᵗ R.Chal}[¬ e.mark j (foldRate R E j d A word x pre) ∧
      foldChalBad R E j d A word x pre msg ch] ≤ foldChalError R (e.main j) L := by
  classical
  by_cases hp : e.mark j (foldRate R E j d A word x pre)
  · exact (prEvent_mono _ _ (fun _ => False) fun _ h => h.1 hp).trans
      ((prEvent_false _).le.trans zero_le)
  refine (prEvent_and_le_right _ _ _).trans ?_
  unfold foldChalBad foldChalError
  refine (prEvent_or_le _ _ _).trans (add_le_add ?_ ?_)
  · rw [SampleableType.prEvent_uniformSample]
    unfold FoldingRound.McaEstimate at hmca
    unfold StageErrors.mark at hp
    unfold StageErrors.main
    cases h : e.cutoff j with
    | none =>
      rw [h] at hmca
      exact hmca pre (fun v y => word x y v)
    | some δ =>
      rw [h] at hp
      exact le_of_not_gt hp
  · rw [mul_div_assoc]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hL) zero_le)
    refine prEvent_exists_finset_le_card_mul _ _ _ fun m _ => ?_
    let cl := x.1.claim.cast (Nat.add_right_comm j 1 c)
    let m' := castMsg (Nat.add_right_comm j 1 c) m
    by_cases h : cl.Holds m' ∧ msg = R.honestMsg pre cl.weight m'
    · exact (prEvent_mono _ _ (fun _ => False) fun _ he => he.1 h).trans
        ((prEvent_false _).le.trans zero_le)
    · refine (prEvent_and_le_right _ _ _).trans ?_
      rw [SampleableType.prEvent_uniformSample]
      convert hclaim pre cl m' msg h using 1
      congr! 4

variable [SampleableType R.PreChal] [LinearOrder ι]
  (word' : FoldStmt R (j + c) × B.Data → ι → Fin (2 ^ j) → F)

omit [SampleableType R.PreChal] [SampleableType R.Chal] in
/-- **The state function of a folding round is locally bounded with any uniform sampler** `u`
of the round, with the errors `splitRoundError R e L j`. The evidence `u` fixes a sampleable
instance of the pre-challenge and one of the challenge after each message, and the bounds
`prob_marked_le` and `prob_unmarked_le` hold for every such instance. -/
theorem foldRoundKnowledgeStateFunction_locallyBounded_anyUniform {e : StageErrors}
    (hd : d + 1 = 2 ^ c) (hcard : 2 ^ c ≤ Fintype.card ι) (hrow : R.RowLiftCompat E j d)
    (hN : R.NonExceptionalWitnessLift E.dom j d A) (hword : FoldWordCompat R E j word word')
    (hA : 2 ^ c + R.loss ≤ A) (hmca : R.McaEstimate E.dom j d A e)
    (hclaim : R.ClaimSoundness j) (L : ℕ → ℕ)
    (hL : ∀ y, (candidates E.toEvaluableCode (j + 1) (A - R.loss) (word y)).card ≤ L j)
    (u : HasUniformChallenges (foldRoundSpec R)) :
    KnowledgeStateFunction.LocallyBounded
      (foldRoundKnowledgeStateFunction R E j d A word word' e.mark hd hcard hrow hN hword hA)
      ⟨u.uniform.draw⟩ (splitRoundError R e L j) := by
  obtain ⟨v⟩ := u
  unfold foldRoundKnowledgeStateFunction
  refine locallyBounded_badEventsKnowledgeStateFunction _ _ _ _ _ (fun x => ?_) _
  obtain ⟨instPre, r, rfl⟩ := uniform_next v
  cases r with
  | message _ next =>
    refine ⟨prob_marked_le R hmca (fun v y => word x y v), fun pre _ msg => ?_⟩
    obtain ⟨inst, _, hv⟩ := uniform_next (next msg)
    refine ⟨?_, fun _ _ => trivial⟩
    change Pr{let ch ← (next msg).draw ⟨.inl ⟨⟩, rfl⟩}[
      ¬ e.mark j (foldRate R E j d A word x pre) ∧
      foldChalBad R E j d A word x pre msg ch] ≤ foldChalError R (e.main j) (L j)
    rw [hv]
    exact prob_unmarked_le R E j d A word hmca hclaim x (hL x) pre msg

/-- **The state function of a folding round is locally bounded**, with the uniform sampler and the
errors `splitRoundError R e L j`: `e.pre j` at the pre-challenge (`prob_marked_le`) and
`e.main j + L j * claimDegree / |F|` at the challenge (`prob_unmarked_le`). The marking of the
state function is `e.mark`. -/
theorem foldRoundKnowledgeStateFunction_locallyBounded {e : StageErrors}
    (hd : d + 1 = 2 ^ c) (hcard : 2 ^ c ≤ Fintype.card ι) (hrow : R.RowLiftCompat E j d)
    (hN : R.NonExceptionalWitnessLift E.dom j d A) (hword : FoldWordCompat R E j word word')
    (hA : 2 ^ c + R.loss ≤ A) (hmca : R.McaEstimate E.dom j d A e)
    (hclaim : R.ClaimSoundness j) (L : ℕ → ℕ)
    (hL : ∀ y, (candidates E.toEvaluableCode (j + 1) (A - R.loss) (word y)).card ≤ L j) :
    KnowledgeStateFunction.LocallyBounded
      (foldRoundKnowledgeStateFunction R E j d A word word' e.mark hd hcard hrow hN hword hA)
      ⟨uniformDraw (foldRoundSpec R)⟩ (splitRoundError R e L j) := by
  exact foldRoundKnowledgeStateFunction_locallyBounded_anyUniform R E j d A word word' hd hcard
    hrow hN hword hA hmca hclaim L hL inferInstance

/-- **Round-by-round knowledge soundness of one folding round**, from
`foldRel R E (j + 1) (A - R.loss) word` to `foldRel R E j A word'`, with the uniform sampler and
the errors `splitRoundError R e L j`. Without a cutoff (`McaBoundAt`) the error is `0` at the
pre-challenge and `foldErr j + L j * claimDegree / |F|` at the challenge. With a cutoff `δ` (a joint
bound `McaBound`, as for the equal-degree affine fold) it is `foldErr j / δ` at the pre-challenge
and `δ + L j * claimDegree / |F|` at the challenge. The hypotheses are the round's security
properties (`SecurityProperties`), row-lift compatibility `hrow`, the bound `McaEstimate`, the
compatibility `hword` of the words, the degree relation `d + 1 = 2 ^ c`, the threshold
`2 ^ c + R.loss ≤ A` and the bound `L j` on the candidate lists of the input. The extractor is
`foldRoundExtract`. -/
theorem foldRound_rbrKnowledgeSoundness {ε' : ℕ → ℕ → ℕ → ℝ≥0∞} {e : StageErrors}
    (hsec : R.SecurityProperties E ε') (hd : d + 1 = 2 ^ c) (hcard : 2 ^ c ≤ Fintype.card ι)
    (hrow : R.RowLiftCompat E j d) (hmca : R.McaEstimate E.dom j d A e)
    (hword : FoldWordCompat R E j word word') (hA : 2 ^ c + R.loss ≤ A) (L : ℕ → ℕ)
    (hL : ∀ y, (candidates E.toEvaluableCode (j + 1) (A - R.loss) (word y)).card ≤ L j) :
    (oracleVerifier (foldRoundAt (B := B) R j)).rbrKnowledgeSoundness
      (foldRel R E (j + 1) (A - R.loss) word) (foldRel R E j A word')
      (splitRoundError R e L j) := by
  have hN := hsec.nonExceptionalWitnessLift j d A
  exact (OracleVerifier.rbrKnowledgeSoundnessUsing_iff_exists_locallyBounded ..).mpr
    ⟨foldRoundKnowledgeStateFunction R E j d A word word' e.mark hd hcard hrow hN hword hA,
      foldRoundKnowledgeStateFunction_locallyBounded R E j d A word word' hd hcard hrow hN
        hword hA hmca (hsec.claimSoundness j) L hL⟩

end Bounds

/-! ## The folding loop -/

section Loop

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {ι : Type} [Fintype ι] {c : ℕ}
  {B : OracleBundle} (R : FoldingRound F ι c) (E : ProductEncoding F c ι)

/-- The set of output pairs of the folding loop. The statement and witness are cast
from `0 + c` to `c` bits. This is `foldRel R E 0 A word` read through the cast. -/
def foldLoopOutRel (A : ℕ) (word : FoldStmt R (0 + c) × B.Data → ι → Fin (2 ^ 0) → F) :
    Set ((OracleVerifier.Output (FoldStmt R c) B) × (Fin (2 ^ c) → F)) :=
  (fun q => ((q.1.1.cast (Nat.zero_add c).symm, q.1.2), castMsg (Nat.zero_add c).symm q.2)) ⁻¹'
    foldRel R E 0 A word

@[simp]
theorem mem_foldLoopOutRel_iff (A : ℕ)
    (word : FoldStmt R (0 + c) × B.Data → ι → Fin (2 ^ 0) → F)
    (x : OracleVerifier.Output (FoldStmt R c) B) (m : Fin (2 ^ c) → F) :
    (x, m) ∈ foldLoopOutRel R E A word ↔
      ((x.1.cast (Nat.zero_add c).symm, x.2), castMsg (Nat.zero_add c).symm m) ∈
        foldRel R E 0 A word :=
  Iff.rfl

/-- **The errors of the folding loop**: the errors `splitRoundError R e L j` of round `j`, and
none for the tail. -/
noncomputable def splitLoopError (k : ℕ) (e : StageErrors) (L : ℕ → ℕ) :
    ChallengeNode oracleRoles (foldLoopSpec R k) → ℝ≥0∞ :=
  repeatDownNodes (M := fun _ => ℝ≥0∞) k OracleProtocolSpec.done
    (fun j => splitRoundError R e L j) fun _ => 0

/-- **The terminal condition of the loop tail.** The tail of the loop, `foldLoop R 0`, makes no
check and casts the statement and the witness from `0 + c` to `c` bits. So the output relation
`foldLoopOutRel` at the cast witness is the input relation `foldRel R E 0` at the witness. -/
theorem foldLoopTail_knowledgeTerminal (A : ℕ)
    (word : FoldStmt R (0 + c) × B.Data → ι → Fin (2 ^ 0) → F)
    (x : FoldStmt R (0 + c) × B.Data) (tr : OracleTranscript (foldLoopSpec R 0))
    (w : Fin (2 ^ c) → F)
    (hout : (((foldLoop (B := B) R 0 x.1).eval x.2 tr).2, w) ∈
      foldLoopOutRel R E A word) :
    (x, castMsg (Nat.zero_add c).symm w) ∈ foldRel R E 0 A word ∨
      (BadEventTree.done : BadEventTree oracleRoles (foldLoopSpec R 0)).Occurs tr := by
  have hcast {n n' : ℕ} (h : n = n') (s : FoldStmt R n) : (s.cast h).cast h.symm = s := by
    subst h
    rfl
  change (((x.1.cast (Nat.zero_add c)).cast (Nat.zero_add c).symm, x.2),
    castMsg (Nat.zero_add c).symm w) ∈ foldRel R E 0 A word at hout
  rw [hcast] at hout
  exact Or.inl hout

/-- **The state function of the loop tail**, from `foldRel R E 0 A word` to `foldLoopOutRel`: the
bad-event state function of the script `foldLoop R 0`, with no bad event. Its leaf casts the
witness from `c` to `0 + c` bits. -/
def foldLoopTailKnowledgeStateFunction (A : ℕ)
    (word : FoldStmt R (0 + c) × B.Data → ι → Fin (2 ^ 0) → F) :
    (oracleVerifier (foldLoop (B := B) R 0)).KnowledgeStateFunction
      (foldRel R E 0 A word)
      (foldLoopOutRel R E A word) :=
  badEventsKnowledgeStateFunction (foldLoop (B := B) R 0)
    (foldRel R E 0 A word)
    (foldLoopOutRel R E A word)
    (fun _ => (.done : BadEventTree oracleRoles (foldLoopSpec R 0)))
    (fun _ _ w => castMsg (Nat.zero_add c).symm w)
    fun x tr w _ hout => foldLoopTail_knowledgeTerminal R E A word x tr w hout

/-- **The extractor of the loop tail** undoes the cast: along every transcript it returns the
output witness cast from `c` to `0 + c` bits. -/
theorem foldLoopTailKnowledgeStateFunction_extractAlong (A : ℕ)
    (word : FoldStmt R (0 + c) × B.Data → ι → Fin (2 ^ 0) → F)
    (x : FoldStmt R (0 + c) × B.Data) (tr : OracleTranscript (foldLoopSpec R 0))
    (w : Fin (2 ^ c) → F) :
    (foldLoopTailKnowledgeStateFunction R E A word).extractAlong x tr w =
      some (castMsg (Nat.zero_add c).symm w) := by
  unfold foldLoopTailKnowledgeStateFunction
  exact badEventsKnowledgeStateFunction_extractAlong (foldLoop (B := B) R 0) _ _ _ _ _ x tr w

/-- **The state function of the loop tail is locally bounded**, with every sampler and error `0`:
the tail has no challenge. -/
theorem foldLoopTailKnowledgeStateFunction_locallyBounded (A : ℕ)
    (word : FoldStmt R (0 + c) × B.Data → ι → Fin (2 ^ 0) → F)
    (draw : QueryImpl (challengeSpec oracleRoles OracleProtocolSpec.done) ProbComp) :
    KnowledgeStateFunction.LocallyBounded (foldLoopTailKnowledgeStateFunction R E A word)
      draw (fun _ => 0) := by
  unfold foldLoopTailKnowledgeStateFunction
  exact locallyBounded_badEventsKnowledgeStateFunction (foldLoop (B := B) R 0) _ _
    (fun _ => (.done : BadEventTree oracleRoles (foldLoopSpec R 0))) _ (fun _ => trivial) _

variable [LinearOrder ι]

/-- **The state function of the folding loop**, from `foldRel R E k (thr k) (word k)` to
`foldLoopOutRel` at `thr 0`. It is `Choreo.repeatDownKnowledgeStateFunction` of the state functions
`foldRoundKnowledgeStateFunction` of the rounds `j < k`, with the marking `mark`, and the state
function of the tail `foldLoopTailKnowledgeStateFunction`. The thresholds satisfy
`thr (j + 1) = thr j - R.loss` for `j < k`, the word of level `j` is the fold of the word of level
`j + 1`, and every round satisfies `RowLiftCompat` and the witness lift at the threshold `thr j`.
The hypotheses are for the rounds `j < k` that the loop runs, not for the other levels. Each such
threshold `thr j` is at least `2 ^ c + R.loss`. -/
def foldLoopKnowledgeStateFunction (d : ℕ) (hd : d + 1 = 2 ^ c)
    (hcard : 2 ^ c ≤ Fintype.card ι) (k : ℕ) (thr : ℕ → ℕ)
    (hthr : ∀ j : Fin k, thr ((j : ℕ) + 1) = thr j - R.loss)
    (word : (j : ℕ) → FoldStmt R (j + c) × B.Data → ι → Fin (2 ^ j) → F)
    (mark : ℕ → ℝ≥0∞ → Prop) (hrow : ∀ j : Fin k, R.RowLiftCompat E j d)
    (hN : ∀ j : Fin k, R.NonExceptionalWitnessLift E.dom j d (thr j))
    (hword : ∀ j : Fin k, FoldWordCompat R E j (word ((j : ℕ) + 1)) (word j))
    (hA : ∀ j : Fin k, 2 ^ c + R.loss ≤ thr j) :
    (oracleVerifier (foldLoop (B := B) R k)).KnowledgeStateFunction
      (foldRel R E k (thr k) (word k))
      (foldLoopOutRel R E (thr 0) (word 0)) :=
  repeatDownKnowledgeStateFunction (T := fun j => FoldStmt R (j + c)) (B := fun _ => B)
    (W := fun j => Fin (2 ^ (j + c)) → F) (Wit := fun j => Fin (2 ^ (j + c)) → F)
    (p := fun _ => foldRoundSpec R) (q := OracleProtocolSpec.done)
    (outputRelation := foldLoopOutRel R E (thr 0) (word 0)) k
    (fun j => foldRoundAt R j)
    (foldLoop (B := B) R 0) (fun j => foldRel R E j (thr j) (word j))
    (fun j => (foldRoundKnowledgeStateFunction R E j d (thr j) (word ((j : ℕ) + 1)) (word j)
        mark hd hcard (hrow j) (hN j) (hword j) (hA j)).weakenInput
      fun _ _ h => by rw [hthr j]; exact h)
    (foldLoopTailKnowledgeStateFunction R E (thr 0) (word 0))

/-- **The extractor of the folding loop with no round** is the extractor of the tail: it casts the
output witness from `c` to `0 + c` bits. -/
theorem foldLoopKnowledgeStateFunction_extractAlong_zero (d : ℕ) (hd : d + 1 = 2 ^ c)
    (hcard : 2 ^ c ≤ Fintype.card ι) (thr : ℕ → ℕ)
    (hthr : ∀ j : Fin 0, thr ((j : ℕ) + 1) = thr j - R.loss)
    (word : (j : ℕ) → FoldStmt R (j + c) × B.Data → ι → Fin (2 ^ j) → F)
    (mark : ℕ → ℝ≥0∞ → Prop) (hrow : ∀ j : Fin 0, R.RowLiftCompat E j d)
    (hN : ∀ j : Fin 0, R.NonExceptionalWitnessLift E.dom j d (thr j))
    (hword : ∀ j : Fin 0, FoldWordCompat R E j (word ((j : ℕ) + 1)) (word j))
    (hA : ∀ j : Fin 0, 2 ^ c + R.loss ≤ thr j)
    (x : FoldStmt R (0 + c) × B.Data) (tr : OracleTranscript (foldLoopSpec R 0))
    (w : Fin (2 ^ c) → F) :
    (foldLoopKnowledgeStateFunction R E d hd hcard 0 thr hthr word mark hrow hN hword
        hA).extractAlong x tr w = some (castMsg (Nat.zero_add c).symm w) := by
  exact foldLoopTailKnowledgeStateFunction_extractAlong R E (thr 0) (word 0) x tr w

/-- **The extractor of the folding loop with `k + 1` rounds** extracts with the loop of `k` rounds
first, and then applies the leaf of round `k`. The transcript is the transcript `tr₁` of round `k`
followed by the transcript `tr₂` of the loop of `k` rounds. The loop of `k` rounds extracts the
witness of level `k` from the output witness, at the statement that round `k` accepts. Then
`foldRoundExtract` for round `k` and `tr₁` gives the witness of level `k + 1`. This is the shape of
`Choreo.bindKnowledgeStateFunction_extractAlong`. By induction, the loop undoes the cast of the
tail, and then it applies the leaves of the rounds in the reverse order of the transcript. -/
theorem foldLoopKnowledgeStateFunction_extractAlong_succ (d : ℕ) (hd : d + 1 = 2 ^ c)
    (hcard : 2 ^ c ≤ Fintype.card ι) (k : ℕ) (thr : ℕ → ℕ)
    (hthr : ∀ j : Fin (k + 1), thr ((j : ℕ) + 1) = thr j - R.loss)
    (word : (j : ℕ) → FoldStmt R (j + c) × B.Data → ι → Fin (2 ^ j) → F)
    (mark : ℕ → ℝ≥0∞ → Prop) (hrow : ∀ j : Fin (k + 1), R.RowLiftCompat E j d)
    (hN : ∀ j : Fin (k + 1), R.NonExceptionalWitnessLift E.dom j d (thr j))
    (hword : ∀ j : Fin (k + 1), FoldWordCompat R E j (word ((j : ℕ) + 1)) (word j))
    (hA : ∀ j : Fin (k + 1), 2 ^ c + R.loss ≤ thr j)
    (x : FoldStmt R (k + 1 + c) × B.Data) (tr₁ : OracleTranscript (foldRoundSpec R))
    (tr₂ : OracleTranscript (foldLoopSpec R k)) (w : Fin (2 ^ c) → F) :
    (foldLoopKnowledgeStateFunction R E d hd hcard (k + 1) thr hthr word mark hrow hN hword
        hA).extractAlong x
      (Generic.Transcript.append (foldRoundSpec R) (fun _ => foldLoopSpec R k) tr₁ tr₂) w =
      ((foldLoopKnowledgeStateFunction R E d hd hcard k thr (fun j => hthr j.castSucc) word mark
          (fun j => hrow j.castSucc) (fun j => hN j.castSucc) (fun j => hword j.castSucc)
          (fun j => hA j.castSucc)).extractAlong
        ((oracleAccepts (foldRoundAt (B := B) R k)).claim x tr₁) tr₂ w).bind
        fun m => some (foldRoundExtract R E k (thr k) (word (k + 1)) x tr₁ m) := by
  unfold foldLoopKnowledgeStateFunction
  erw [repeatDownKnowledgeStateFunction, bindKnowledgeStateFunction_extractAlong]
  congr 1

/-- **The state function of the folding loop is locally bounded with any uniform sampler** `u`
of the loop, with the errors `splitRoundError R e L j` at round `j` (`splitLoopError`). The
proof is `Choreo.locallyBounded_repeatDownKnowledgeStateFunction_anyUniform` over
`foldRoundKnowledgeStateFunction_locallyBounded_anyUniform` and the bound of the tail. -/
theorem foldLoopKnowledgeStateFunction_locallyBounded_anyUniform (d : ℕ) (hd : d + 1 = 2 ^ c)
    (hcard : 2 ^ c ≤ Fintype.card ι) (k : ℕ) (thr : ℕ → ℕ)
    (hthr : ∀ j : Fin k, thr ((j : ℕ) + 1) = thr j - R.loss)
    (word : (j : ℕ) → FoldStmt R (j + c) × B.Data → ι → Fin (2 ^ j) → F)
    (hrow : ∀ j : Fin k, R.RowLiftCompat E j d)
    (hN : ∀ j : Fin k, R.NonExceptionalWitnessLift E.dom j d (thr j))
    (hword : ∀ j : Fin k, FoldWordCompat R E j (word ((j : ℕ) + 1)) (word j))
    (hA : ∀ j : Fin k, 2 ^ c + R.loss ≤ thr j) (e : StageErrors) (L : ℕ → ℕ)
    (hmca : ∀ j : Fin k, R.McaEstimate E.dom j d (thr j) e)
    (hclaim : ∀ j : Fin k, R.ClaimSoundness j)
    (hL : ∀ j : Fin k, ∀ y,
      (candidates E.toEvaluableCode ((j : ℕ) + 1) (thr ((j : ℕ) + 1)) (word ((j : ℕ) + 1) y)).card ≤
        L j)
    (u : UniformChallenges (foldLoopSpec R k)) :
    KnowledgeStateFunction.LocallyBounded
      (foldLoopKnowledgeStateFunction R E d hd hcard k thr hthr word e.mark hrow hN hword hA)
      ⟨u.draw⟩ (splitLoopError R k e L) := by
  unfold foldLoopKnowledgeStateFunction splitLoopError
  refine locallyBounded_repeatDownKnowledgeStateFunction_anyUniform
    (T := fun j => FoldStmt R (j + c)) (B := fun _ => B)
    (W := fun j => Fin (2 ^ (j + c)) → F) (Wit := fun j => Fin (2 ^ (j + c)) → F)
    (p := fun _ => foldRoundSpec R) (q := OracleProtocolSpec.done)
    k (fun j => foldRoundAt R j) (foldLoop (B := B) R 0)
    (fun j => foldRel R E j (thr j) (word j))
    (fun j => splitRoundError R e L j) (fun j v => ?_)
    (fun v => foldLoopTailKnowledgeStateFunction_locallyBounded R E (thr 0) (word 0) _) u
  have hlist := hL j
  rw [hthr j] at hlist
  exact foldRoundKnowledgeStateFunction_locallyBounded_anyUniform R E j d (thr j)
    (word (j.val + 1)) (word j) hd hcard (hrow j) (hN j) (hword j) (hA j) (hmca j) (hclaim j) L
    hlist v

variable [SampleableType R.PreChal] [SampleableType R.Chal]

/-- **The state function of the folding loop is locally bounded**, with the uniform sampler and
the errors `splitRoundError R e L j` at round `j` (`splitLoopError`). The marking of the state
function is `e.mark`. The proof is `Choreo.locallyBounded_repeatDownKnowledgeStateFunction_uniform`
over `foldRoundKnowledgeStateFunction_locallyBounded` and the bound of the tail. -/
theorem foldLoopKnowledgeStateFunction_locallyBounded (d : ℕ) (hd : d + 1 = 2 ^ c)
    (hcard : 2 ^ c ≤ Fintype.card ι) (k : ℕ) (thr : ℕ → ℕ)
    (hthr : ∀ j : Fin k, thr ((j : ℕ) + 1) = thr j - R.loss)
    (word : (j : ℕ) → FoldStmt R (j + c) × B.Data → ι → Fin (2 ^ j) → F)
    (hrow : ∀ j : Fin k, R.RowLiftCompat E j d)
    (hN : ∀ j : Fin k, R.NonExceptionalWitnessLift E.dom j d (thr j))
    (hword : ∀ j : Fin k, FoldWordCompat R E j (word ((j : ℕ) + 1)) (word j))
    (hA : ∀ j : Fin k, 2 ^ c + R.loss ≤ thr j) (e : StageErrors) (L : ℕ → ℕ)
    (hmca : ∀ j : Fin k, R.McaEstimate E.dom j d (thr j) e)
    (hclaim : ∀ j : Fin k, R.ClaimSoundness j)
    (hL : ∀ j : Fin k, ∀ y,
      (candidates E.toEvaluableCode ((j : ℕ) + 1) (thr ((j : ℕ) + 1)) (word ((j : ℕ) + 1) y)).card ≤
        L j) :
    KnowledgeStateFunction.LocallyBounded
      (foldLoopKnowledgeStateFunction R E d hd hcard k thr hthr word e.mark hrow hN hword hA)
      ⟨uniformDraw (foldLoopSpec R k)⟩ (splitLoopError R k e L) :=
  foldLoopKnowledgeStateFunction_locallyBounded_anyUniform R E d hd hcard k thr hthr word hrow hN
    hword hA e L hmca hclaim hL _

/-- **Round-by-round knowledge soundness of the folding loop.** Let the thresholds be
`thr : ℕ → ℕ` with `thr (j + 1) = thr j - R.loss` for `j < k`, and let `word j` be the word of row
level `j`, with the word of level `j` the fold of the word of level `j + 1` for `j < k`. Let every
round `j < k` satisfy `RowLiftCompat`, let it have `McaEstimate` for `e`, and let the candidate
lists of its input have at most `L j` members. The hypotheses are for the rounds that the loop
runs, so the loop of no rounds does not depend on the other levels. Then the loop is round-by-round
knowledge sound from `foldRel R E k (thr k) (word k)` to `foldLoopOutRel` at `thr 0`, with the
uniform sampler and the errors `splitLoopError R k e L`. Without cutoffs (`McaBoundAt` at every
round) the error at the challenge of round `j` is `foldErr j + L j * claimDegree / |F|`, and at its
pre-challenge `0`. The proof is derived from the named state function
`foldLoopKnowledgeStateFunction` and its local bound
`foldLoopKnowledgeStateFunction_locallyBounded`. Each round requires `2 ^ c + R.loss ≤ thr j`. -/
theorem foldLoop_rbrKnowledgeSoundness {ε' : ℕ → ℕ → ℕ → ℝ≥0∞} (hsec : R.SecurityProperties E ε')
    (d : ℕ) (hd : d + 1 = 2 ^ c) (hcard : 2 ^ c ≤ Fintype.card ι) (k : ℕ) (thr : ℕ → ℕ)
    (hthr : ∀ j : Fin k, thr ((j : ℕ) + 1) = thr j - R.loss)
    (word : (j : ℕ) → FoldStmt R (j + c) × B.Data → ι → Fin (2 ^ j) → F)
    (hrow : ∀ j : Fin k, R.RowLiftCompat E j d)
    (hword : ∀ j : Fin k, FoldWordCompat R E j (word ((j : ℕ) + 1)) (word j))
    (hA : ∀ j : Fin k, 2 ^ c + R.loss ≤ thr j) (e : StageErrors) (L : ℕ → ℕ)
    (hmca : ∀ j : Fin k, R.McaEstimate E.dom j d (thr j) e)
    (hL : ∀ j : Fin k, ∀ y,
      (candidates E.toEvaluableCode ((j : ℕ) + 1) (thr ((j : ℕ) + 1)) (word ((j : ℕ) + 1) y)).card ≤
        L j) :
    (oracleVerifier (foldLoop (B := B) R k)).rbrKnowledgeSoundness
      (foldRel R E k (thr k) (word k))
      (foldLoopOutRel R E (thr 0) (word 0))
      (splitLoopError R k e L) := by
  have hN (j : Fin k) := hsec.nonExceptionalWitnessLift j d (thr j)
  exact (OracleVerifier.rbrKnowledgeSoundnessUsing_iff_exists_locallyBounded ..).mpr
    ⟨foldLoopKnowledgeStateFunction R E d hd hcard k thr hthr word e.mark hrow hN hword hA,
      foldLoopKnowledgeStateFunction_locallyBounded R E d hd hcard k thr hthr word hrow hN
        hword hA e L hmca (fun j => hsec.claimSoundness j) hL⟩

end Loop

end Whir
