/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import ArkLib.Data.Fin.Tuple.EvenOdd
public import ArkLib.ProofSystem.Whir.Claim
public import ArkLib.ProofSystem.Whir.ProductEncoding

/-!
# Folding rounds of WHIR

A level of WHIR holds a message `m : Fin (2 ^ (k + c)) → F` with `k` row bits and `c` message
bits, and its interleaved word has `2 ^ k` rows. The prover folds the rows one bit at a time.
A *folding round* pairs row `2 u` with row `2 u + 1` for every `u` and combines each pair into
one row, so a word with `j + 1` row bits becomes a word with `j` row bits. The structure
`FoldingRound` holds everything that varies between WHIR systems in this step: what the verifier
samples, what the prover sends, how columns and messages fold, and how the running linear claim
updates.

One round has the shape *pre-challenge, round message, challenge*. The pre-challenge is drawn
before the prover sends its round message and is `Unit` for the scalar fold and the deployed affine
fold. The equal-degree affine fold draws its scalar `θ` there. The round message carries the
scalars the verifier cannot compute, as in a Sum-check round. The challenge is drawn after the
message.

Folds act exactly on row messages of `c` bits, with headroom. An affine fold combines two rows
of degree below `D` into one of degree below `D + 1`, so the folded row needs one more
coefficient. A level whose committed messages have `c₀` message bits therefore works with row
messages of `c ≥ c₀` bits, so that the folds of the level fit. The entries at indices `≥ 2 ^ c₀`
are the overflow coefficients, and the commit stage sends them. For the monomial shift
`MulX.monomial` and for other shifts proved to implement multiplication by `X` in the chosen basis,
a fold drops no coefficient as long as the rows stay below `2 ^ c - growth` (`RowsSupportLT`).
Linear claims weigh whichever coefficients their weights cover.

The `k` rounds of a level fold its `k` row bits. Their challenges form a history, oldest first,
and the oldest challenge folds the lowest row bit. `foldList` folds a column by a history and
`foldMsgs` folds a message. Under the completeness identity at every round, folding the columns
of the interleaved word gives the encoding of the folded message (`consistent_interleavedWord`).
For the scalar fold, `foldList` and `foldMsgs` are the folds `foldColumn` and `foldRows` of the
data layer, and the identity is `EvaluableCode.foldColumn_interleavedWord`
(`FoldingRound/Scalar.lean`).

## Main definitions

* `Whir.FoldingRound F ι c`: the data of a folding round. All fields are computable, and the
  exceptional challenges are given by a `Prop`.
* `Whir.RowsSupportLT`: every row of a message is supported on its first `D` coefficients.
* `Whir.FoldingRound.Complete`: the completeness identity, for columns, headroom and claims.
* `Whir.FoldingRound.ClaimSoundness`: the claim-root bound, at the degree of the claim
  polynomial of the folding round.
* `Whir.FoldingRound.McaBound`: the mutual-correlated-agreement bound at a threshold `A`, a
  degree `d` and an error `ε`. The error is a hypothesis, so no instance assumes the capacity
  conjecture.
* `Whir.FoldingRound.RowDegreeBound`: the per-row degree bound on a recovered witness.
* `Whir.FoldingRound.NonExceptionalWitnessLift`: outside the exceptional challenges, a candidate
  close to the folded word is the fold of a row tuple close to the received word.
* `Whir.FoldingRound.SecurityProperties`: the security properties together.
* `Whir.FoldingRound.foldList`: a column folded by a list of challenges, oldest first.
* `Whir.FoldingRound.foldMsgs`: a message folded by a list of challenges, oldest first.
* `Whir.FoldingRound.Consistent`: a word whose columns fold to the encoding of a message.
* `Whir.ofRows`, `Whir.castMessageBits`, `Whir.partialInner`: reindexing helpers shared by the
  instances.

## Main statements

* `Whir.ofRows_rows`: `ofRows` inverts `rows`.
* `Whir.FoldingRound.McaBound.mono`: a bound with error `ε` is a bound with any larger error.
* `Whir.FoldingRound.consistent_interleavedWord`: under `Complete` at every round and the
  headroom for `k` rounds, folding the columns of the interleaved word gives the encoding of the
  folded message.

## References

* [Arnon, G., Chiesa, A., Fenzi, G., and Yogev, E., *WHIR: Reed–Solomon Proximity Testing
    with Super-Fast Verification*][ACFY24]
* [Chiesa, A., Weissenberg, G., Yogev, E., and Zheng, K. Z.,
    *Affine combiners for Reed–Solomon proximity gaps*][CWYZ26]
-/

@[expose] public section

namespace Whir

open scoped BigOperators ENNReal
open Finset

universe u

variable {F : Type u} [Field F] {ι : Type*} {c : ℕ}

/-! ## Reindexing -/

/-- The message with rows `L`, as one table with the row bits lowest: the entry at `i` is entry
`i / 2 ^ k` of row `i % 2 ^ k`. -/
def ofRows (k : ℕ) (L : Fin (2 ^ k) → Fin (2 ^ c) → F) : Fin (2 ^ (k + c)) → F :=
  fun i => L ⟨i.val % 2 ^ k, Nat.mod_lt _ (Nat.two_pow_pos k)⟩
    ⟨i.val / 2 ^ k, by
      rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos k)]
      exact i.isLt.trans_eq (by rw [pow_add, mul_comm])⟩

/-- Splitting a message into its rows and putting the rows back gives the message. -/
theorem ofRows_rows (k : ℕ) (m : Fin (2 ^ (k + c)) → F) : ofRows k (rows k m) = m := by
  apply sub_eq_zero.mp
  funext i
  simp [ofRows, rows, Nat.mod_add_div]

/-- Putting rows into one table and splitting it again gives the rows. -/
theorem rows_ofRows (k : ℕ) (L : Fin (2 ^ k) → Fin (2 ^ c) → F) : rows k (ofRows k L) = L := by
  apply sub_eq_zero.mp
  funext u w
  simp [rows, ofRows, Nat.mod_eq_of_lt u.isLt, Nat.add_mul_div_left _ _ (Nat.two_pow_pos k),
    Nat.div_eq_of_lt u.isLt]

/-- A message of `j + c + 1` bits, read as a message with `j + 1` row bits and `c` message bits.
The index is unchanged, and only the split of the bits differs. -/
def castMessageBits (j : ℕ) (m : Fin (2 ^ (j + c + 1)) → F) : Fin (2 ^ ((j + 1) + c)) → F :=
  m ∘ Fin.cast (two_pow_succ_add_comm j c).symm

/-- Every row of the message `m` is supported on its first `D` coefficients. For a degree-graded
basis this means that every row has degree below `D`. -/
def RowsSupportLT (k D : ℕ) (m : Fin (2 ^ (k + c)) → F) : Prop :=
  ∀ u w, D ≤ w.val → rows k m u w = 0

/-- The pairing of the weight with lowest variable fixed to `a`, against the message with lowest
variable fixed to `b`. For `a, b ∈ {0, 1}` this is the inner product of the weight half `a` with
the row `b` of the message. -/
def partialInner {n : ℕ} (W : EvaluableWeight F (n + 1)) (a b : F) (m : Fin (2 ^ (n + 1)) → F) :
    F :=
  (W.partialEvalLow a).inner (partialEvalLow b m)

/-- Fixing the low bit interpolates between the even and odd entries. -/
theorem partialEvalLow_pair {n : ℕ} (r : F) (m : Fin (2 ^ (n + 1)) → F) :
    partialEvalLow r m = (1 - r) • Fin.evens m + r • Fin.odds m := rfl

/-- Restriction pairs consecutive rows, preserving the coefficient index. -/
theorem rows_partialEvalLow (j : ℕ) (r : F) (m : Fin (2 ^ (j + c + 1)) → F)
    (u : Fin (2 ^ j)) :
    rows j (partialEvalLow r m) u =
      (1 - r) • Fin.evens (rows (j + 1) (castMessageBits j m)) u +
        r • Fin.odds (rows (j + 1) (castMessageBits j m)) u := by
  funext w
  simp only [rows, partialEvalLow, castMessageBits, Function.comp_apply, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul, Fin.evens, Fin.odds]
  congr 3 <;> apply Fin.ext <;> simp only [Fin.val_cast, pow_succ] <;> ring

/-- The original claim pairs the two weight halves with the matching message halves. -/
theorem inner_split_low {n : ℕ} (W : EvaluableWeight F (n + 1)) (m : Fin (2 ^ (n + 1)) → F) :
    W.inner m = partialInner W 0 0 m + partialInner W 1 1 m := by
  let e : Fin (2 ^ n) × Fin 2 ≃ Fin (2 ^ (n + 1)) := finProdFinEquiv
  simp only [partialInner, EvaluableWeight.inner, EvaluableWeight.partialEvalLow, partialEvalLow,
    sub_zero, one_mul, zero_mul, add_zero, sub_self, zero_add]
  rw [← e.sum_comp, Fintype.sum_prod_type, ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rw [Fin.sum_univ_two]
  have he (b : Fin 2) : e (i, b) = ⟨2 * i.val + b.val, by rw [pow_succ]; omega⟩ :=
    Fin.ext (Nat.add_comm _ _)
  rw [he, he]
  rfl

/-- Restricting a weight interpolates its two inner products. -/
theorem inner_partialEvalLow {n : ℕ} (W : EvaluableWeight F (n + 1)) (r : F)
    (m : Fin (2 ^ n) → F) :
    (W.partialEvalLow r).inner m =
      (1 - r) * (W.partialEvalLow 0).inner m + r * (W.partialEvalLow 1).inner m := by
  simp [EvaluableWeight.inner, EvaluableWeight.partialEvalLow, partialEvalLow, add_mul, mul_sum,
    sum_add_distrib, mul_assoc]

/-- A dummy pre-challenge leaves the number of exceptional challenges unchanged. -/
theorem card_filter_punit {T : Type u} [Fintype T] (p : T → Prop) [DecidablePred p] :
    #{ch : PUnit.{u + 1} × T | p ch.2} = #{ch : T | p ch} := by
  rw [card_filter, card_filter, Fintype.sum_prod_type, Fintype.sum_unique]

open Polynomial in
/-- Bounds on both halves of a polynomial tuple give a bound on every row. -/
theorem degree_interleave {n d : ℕ} {U V : Fin n → F[X]}
    (hU : ∀ i, (U i).degree ≤ d) (hV : ∀ i, (V i).degree ≤ d) :
    ∀ v, (Fin.interleave U V v).degree ≤ d := by
  intro v
  unfold Fin.interleave
  split
  · exact hU _
  · exact hV _

open Polynomial in
/-- A mismatch in an interleaved tuple gives a mismatch in an even or odd row. -/
theorem mismatch_interleave {n : ℕ} (U V : Fin n → F[X]) (f : Fin (n * 2) → ι → F)
    (x : ι) (z : F) (h : ∃ v, (Fin.interleave U V v).eval z ≠ f v x) :
    ∃ u, (U u).eval z ≠ Fin.evens f u x ∨ (V u).eval z ≠ Fin.odds f u x := by
  obtain ⟨v, hv⟩ := h
  obtain ⟨u, he | ho⟩ := Fin.exists_eq_evens_or_eq_odds id v
  · change v = ⟨2 * u.val, _⟩ at he
    subst v
    change (Fin.evens (Fin.interleave U V) u).eval z ≠ Fin.evens f u x at hv
    exact ⟨u, Or.inl (by simpa using hv)⟩
  · change v = ⟨2 * u.val + 1, _⟩ at ho
    subst v
    change (Fin.odds (Fin.interleave U V) u).eval z ≠ Fin.odds f u x at hv
    exact ⟨u, Or.inr (by simpa using hv)⟩

/-! ## The interface -/

/-- A folding round over the field `F`, the positions `ι` and rows of `c` message bits. A round
folds `j + 1` row bits into `j` row bits.

The verifier draws `PreChal`, the prover sends `Msg`, and the verifier draws `Chal`. Both
challenge spaces are finite and nonempty. The predicate `exceptional` identifies the exceptional
challenge pairs for a received word, and `McaBound` bounds their fraction. -/
structure FoldingRound (F : Type u) [Field F] (ι : Type*) (c : ℕ) where
  /-- The challenge drawn before the round message. -/
  PreChal : Type u
  /-- The challenge drawn after the round message. -/
  Chal : Type u
  /-- The round message of the prover. -/
  Msg : Type u
  /-- The pre-challenge space is finite. -/
  [fintypePreChal : Fintype PreChal]
  /-- The challenge space is finite. -/
  [fintypeChal : Fintype Chal]
  /-- The pre-challenge space is nonempty. -/
  [nonemptyPreChal : Nonempty PreChal]
  /-- The challenge space is nonempty. -/
  [nonemptyChal : Nonempty Chal]
  /-- Fold one column of `2 ^ (j + 1)` row values at a position with field value `z`. Row
  `2 u` and row `2 u + 1` combine into row `u`. -/
  foldColumn : ∀ {j : ℕ}, PreChal → Chal → F → (Fin (2 ^ (j + 1)) → F) → Fin (2 ^ j) → F
  /-- The folded message: the message of `j + c + 1` bits folds to a message of `j + c` bits, row
  by row. -/
  foldMessage : ∀ {j : ℕ}, PreChal → Chal → (Fin (2 ^ (j + c + 1)) → F) → Fin (2 ^ (j + c)) → F
  /-- The round message an honest prover sends for the claim weight and the message. -/
  honestMsg : ∀ {j : ℕ}, PreChal → EvaluableWeight F (j + c + 1) →
    (Fin (2 ^ (j + c + 1)) → F) → Msg
  /-- The claim after the round, from the claim before it, the round message and the
  challenges. -/
  updateClaim : ∀ {j : ℕ}, PreChal → Chal → Msg → LinearClaim F (j + c + 1) →
    LinearClaim F (j + c)
  /-- The degree in the challenge of the difference between the folded claim and the claim the
  verifier computes. -/
  claimDegree : ℕ
  /-- The degree increase per round: rows below `D` fold to rows below `D + growth`. -/
  growth : ℕ
  /-- The agreement loss of the rule's correlated agreement. -/
  loss : ℕ
  /-- Whether recovered witness rows of a parity have degree strictly below the output degree
  `d` (`true`) or at most `d` (`false`). `rowDegreeStrict false` is for even rows `2 u`,
  `rowDegreeStrict true` for odd rows `2 u + 1`. -/
  rowDegreeStrict : Bool → Bool
  /-- The challenges `(pre, ch)` that are exceptional for the received word `f` on the domain
  `dom`, at output degree `d` and agreement threshold `A`: some candidate of degree at most `d`
  agrees with the folded word on `A` columns and has no witness among the rows of `f`. -/
  exceptional : ∀ {j : ℕ}, (ι ↪ F) → (d A : ℕ) → (Fin (2 ^ (j + 1)) → ι → F) →
    PreChal × Chal → Prop

attribute [instance] FoldingRound.fintypePreChal FoldingRound.fintypeChal
  FoldingRound.nonemptyPreChal FoldingRound.nonemptyChal

namespace FoldingRound

variable (R : FoldingRound F ι c)

/-- The completeness identity for the first round of a level, for a product encoding `E`.

* `column`: if every row of the message is below `D` and the fold has room for `growth` more
  coefficients, folding a column of the honest interleaved word gives the column of the folded
  message's interleaved word.
* `headroom`: under the same hypotheses, every row of the folded message is below `D + growth`.
* `claim`: if a claim holds on the message, the claim updated with the honest round message holds
  on the folded message. -/
structure Complete (E : ProductEncoding F c ι) (j : ℕ) : Prop where
  /-- Folding a column of the honest interleaved word. -/
  column : ∀ (pre : R.PreChal) (ch : R.Chal) (m : Fin (2 ^ (j + c + 1)) → F) (D : ℕ),
    D + R.growth ≤ 2 ^ c → RowsSupportLT (j + 1) D (castMessageBits j m) → ∀ x : ι,
      R.foldColumn pre ch (E.dom x)
          (E.toEvaluableCode.interleavedWord (j + 1) (castMessageBits j m) x) =
        E.toEvaluableCode.interleavedWord j (R.foldMessage pre ch m) x
  /-- The folded rows stay within the headroom. -/
  headroom : ∀ (pre : R.PreChal) (ch : R.Chal) (m : Fin (2 ^ (j + c + 1)) → F) (D : ℕ),
    D + R.growth ≤ 2 ^ c → RowsSupportLT (j + 1) D (castMessageBits j m) →
      RowsSupportLT j (D + R.growth) (R.foldMessage pre ch m)
  /-- The honest updated claim holds on the folded message. -/
  claim : ∀ (pre : R.PreChal) (ch : R.Chal) (cl : LinearClaim F (j + c + 1))
    (m : Fin (2 ^ (j + c + 1)) → F), cl.Holds m →
      (R.updateClaim pre ch (R.honestMsg pre cl.weight m) cl).Holds (R.foldMessage pre ch m)

open Classical in
/-- The claim-root bound at `j`: if the claim fails on the message, or the prover's round message
is not the honest one, then for each pre-challenge the updated claim holds on the folded message
for at most a `claimDegree / |F|` fraction of the challenges. -/
def ClaimSoundness [Fintype F] (j : ℕ) : Prop :=
  ∀ (pre : R.PreChal) (cl : LinearClaim F (j + c + 1)) (m : Fin (2 ^ (j + c + 1)) → F)
    (msg : R.Msg), ¬ (cl.Holds m ∧ msg = R.honestMsg pre cl.weight m) →
      ((univ.filter fun ch : R.Chal =>
          (R.updateClaim pre ch msg cl).Holds (R.foldMessage pre ch m)).card : ℝ≥0∞) /
        Fintype.card R.Chal ≤ (R.claimDegree : ℝ≥0∞) / Fintype.card F

open Classical in
/-- The mutual-correlated-agreement bound at `2 ^ j` pairs of rows, output degree `d`, threshold `A`
and error `ε`: for every received word, the exceptional pairs of challenges are at most an `ε`
fraction of all pairs. The error `ε` is a hypothesis or a certificate. -/
def McaBound (dom : ι ↪ F) (j d A : ℕ) (ε : ℝ≥0∞) : Prop :=
  ∀ f : Fin (2 ^ (j + 1)) → ι → F,
    ((univ.filter fun ch : R.PreChal × R.Chal => R.exceptional dom d A f ch).card : ℝ≥0∞) /
      Fintype.card (R.PreChal × R.Chal) ≤ ε

/-- A bound with error `ε` is a bound with any larger error. -/
theorem McaBound.mono {dom : ι ↪ F} {j d A : ℕ} {ε ε' : ℝ≥0∞}
    (h : R.McaBound dom j d A ε) (hε : ε ≤ ε') : R.McaBound dom j d A ε' := by
  exact fun f => (h f).trans hε

open Polynomial in
/-- The degree bound on witness row `v` at output degree `d`: below `d` when `rowDegreeStrict` is
set for the parity of `v`, otherwise at most `d`. -/
def RowDegreeBound {j : ℕ} (d : ℕ) (v : Fin (2 ^ (j + 1))) (q : F[X]) : Prop :=
  if R.rowDegreeStrict (v.val % 2 == 1) then q.degree < d else q.degree ≤ d

open Polynomial in
/-- Every row degree bound implies the weaker bound `degree ≤ d`. -/
theorem RowDegreeBound.degree_le {j d : ℕ} {v : Fin (2 ^ (j + 1))} {q : F[X]}
    (h : R.RowDegreeBound d v q) : q.degree ≤ d := by
  unfold RowDegreeBound at h
  split_ifs at h with hs
  · exact h.le
  · exact h

open Polynomial in
/-- The row degree bounds of an interleaved tuple follow from the bounds on its even and odd
halves, each with the bound of its parity. -/
theorem rowDegreeBound_interleave {j d : ℕ} {U V : Fin (2 ^ j) → F[X]}
    (hU : ∀ u, if R.rowDegreeStrict false then (U u).degree < d else (U u).degree ≤ d)
    (hV : ∀ u, if R.rowDegreeStrict true then (V u).degree < d else (V u).degree ≤ d) :
    ∀ v : Fin (2 ^ (j + 1)), R.RowDegreeBound d v (Fin.interleave U V v) := by
  intro v
  unfold RowDegreeBound Fin.interleave
  by_cases h : v.val % 2 = 0
  · have hb : (v.val % 2 == 1) = false := by simp [h]
    rw [hb]
    simp only [h, ↓reduceIte]
    exact hU _
  · have hb : (v.val % 2 == 1) = true := by simp; omega
    rw [hb]
    simp only [h, ↓reduceIte]
    exact hV _

open Polynomial in
/-- Outside the exceptional challenges, every candidate close to the folded word is the fold of a
row tuple that is close to the received word, losing at most `loss` agreements. The
candidate-list invariant uses this property.

For a received word `f`, a challenge `ch` that is not exceptional, and a tuple `P` of degree at
most `d` that agrees with the folded word on a set `S` of at least `A` positions, there is a
tuple `Q` whose fold is `P` at every position and that agrees with `f` on all of `S` but at most
`loss` positions. The rows of `Q` obey the per-row bound `RowDegreeBound`, which depends on the
folding round and on the parity of the row:

* the scalar fold has degree at most `d` in both rows,
* the deployed affine fold has degree below `d` in even rows and at most `d` in odd rows,
* the equal-degree affine fold has degree below `d` in both rows.

Polynomial degrees lie in `WithBot ℕ`. Only the zero polynomial has degree strictly below zero. -/
def NonExceptionalWitnessLift [Fintype ι] [DecidableEq F] (dom : ι ↪ F) (j d A : ℕ) : Prop :=
  ∀ (f : Fin (2 ^ (j + 1)) → ι → F) (ch : R.PreChal × R.Chal) (P : Fin (2 ^ j) → F[X]),
    ¬ R.exceptional dom d A f ch → (∀ u, (P u).degree ≤ d) →
      A ≤ #(univ.filter fun x => ∀ u,
        (P u).eval (dom x) = R.foldColumn ch.1 ch.2 (dom x) (fun v => f v x) u) →
      ∃ Q : Fin (2 ^ (j + 1)) → F[X], (∀ v, R.RowDegreeBound d v (Q v)) ∧
        (∀ x u, (P u).eval (dom x) =
          R.foldColumn ch.1 ch.2 (dom x) (fun v => (Q v).eval (dom x)) u) ∧
        #((univ.filter fun x => ∀ u,
            (P u).eval (dom x) = R.foldColumn ch.1 ch.2 (dom x) (fun v => f v x) u).filter
          fun x => ∃ v, (Q v).eval (dom x) ≠ f v x) ≤ R.loss

/-- The security properties of a folding round, for the product encoding `E` and an error
certificate `ε j d A` for the mutual-correlated-agreement bound at each round `j`, degree `d` and
threshold `A`. -/
structure SecurityProperties [Fintype F] [Fintype ι] [DecidableEq F] (E : ProductEncoding F c ι)
    (ε : ℕ → ℕ → ℕ → ℝ≥0∞) : Prop where
  /-- The completeness identity at every round. -/
  complete : ∀ j, R.Complete E j
  /-- The claim-root bound at every round. -/
  claimSoundness : ∀ j, R.ClaimSoundness j
  /-- The mutual-correlated-agreement bound at every round, degree and threshold. -/
  mca : ∀ j d A, R.McaBound E.dom j d A (ε j d A)
  /-- Soundness of the non-exceptional challenges at every round, degree and threshold. -/
  nonExceptionalWitnessLift : ∀ j d A, R.NonExceptionalWitnessLift E.dom j d A

/-! ## Folding by a list of challenges -/

/-- A column of row values folded by the challenges of a list, oldest first, at the position with
field value `z`. Each challenge folds the lowest row bit with `foldColumn`, and the result is the
value of the one row left. If the list is longer or shorter than the row bits, the result is
junk. An honest transcript has as many challenges as row bits. -/
def foldList (z : F) : List (R.PreChal × R.Chal) → {n : ℕ} → (Fin (2 ^ n) → F) → F
  | [], n, col => col ⟨0, Nat.two_pow_pos n⟩
  | _ :: _, 0, col => col ⟨0, Nat.two_pow_pos 0⟩
  | p :: hs, _ + 1, col => foldList z hs (R.foldColumn p.1 p.2 z col)

/-- A message with `k` row bits folded by the challenges of a list, oldest first. Each challenge
folds the lowest row bit with `foldMessage`, and the result is the message with no row bits. If
the list is longer or shorter than `k`, the result is junk. An honest transcript has `k`
challenges. -/
def foldMsgs : List (R.PreChal × R.Chal) → {k : ℕ} → (Fin (2 ^ (k + c)) → F) → Fin (2 ^ c) → F
  | [], k, m => fun w =>
      m ⟨w.val, w.isLt.trans_le (Nat.pow_le_pow_right two_pos (Nat.le_add_left c k))⟩
  | _ :: _, 0, m => fun w =>
      m ⟨w.val, w.isLt.trans_le (Nat.pow_le_pow_right two_pos (Nat.le_add_left c 0))⟩
  | p :: hs, k + 1, m =>
      foldMsgs hs (R.foldMessage p.1 p.2 (m ∘ Fin.cast (two_pow_succ_add_comm k c)))

/-- The word `f` is consistent with the message `m` under the challenges `hist`: folding the column
of `f` at every position `x` by `hist`, with `dom x` as the field value of `x`, gives the encoding
of `m` under the evaluable code `C` at `x`. This is the relation between the old word and the
folded message after a folding loop. The code need not be a product encoding. -/
def Consistent (dom : ι → F) (C : EvaluableCode F c ι) (hist : List (R.PreChal × R.Chal))
    {k : ℕ} (f : ι → Fin (2 ^ k) → F) (m : Fin (2 ^ c) → F) : Prop :=
  ∀ x, R.foldList (dom x) hist (f x) = C.enc m x

/-- **The folded word reads as the encoding of the folded message.** Take `k` row bits, a message
`m` whose rows are below `D`, and the row bound with room for `k` rounds of growth. Folding the
columns of the honest interleaved word by `k` challenges gives the encoding of the message folded
by the same challenges, at every position. This is the relation that the read phase of WHIR
assumes between the old word and the folded message. For the scalar fold it holds for every
message and every evaluable code (`FoldingRound.scalar_consistent_interleavedWord`). -/
theorem consistent_interleavedWord (E : ProductEncoding F c ι) (hC : ∀ j, R.Complete E j)
    (hist : List (R.PreChal × R.Chal)) (k D : ℕ) (hlen : hist.length = k)
    (hD : D + k * R.growth ≤ 2 ^ c) (m : Fin (2 ^ (k + c)) → F) (hm : RowsSupportLT k D m) :
    R.Consistent E.dom E.toEvaluableCode hist (E.toEvaluableCode.interleavedWord k m)
      (R.foldMsgs hist m) := by
  induction hist generalizing k D with
  | nil =>
    subst k
    intro x
    rw [foldList, EvaluableCode.interleavedWord]
    have hrow : rows 0 m ⟨0, Nat.two_pow_pos 0⟩ = R.foldMsgs [] m := by
      funext w
      simp [rows, foldMsgs]
    exact congrArg (fun v => E.toEvaluableCode.enc v x) hrow
  | cons p hist ih =>
    cases k with
    | zero => simp at hlen
    | succ j =>
      have hrest : D + R.growth + j * R.growth ≤ 2 ^ c := by
        rw [Nat.succ_mul] at hD
        omega
      have hstep : D + R.growth ≤ 2 ^ c := by omega
      let m' := m ∘ Fin.cast (two_pow_succ_add_comm j c)
      have hcol := (hC j).column p.1 p.2 m' D hstep hm
      have hrows := (hC j).headroom p.1 p.2 m' D hstep hm
      intro x
      rw [foldList, foldMsgs]
      exact (congrArg (R.foldList (E.dom x) hist) (hcol x)).trans
        (ih j _ (by simpa using hlen) hrest _ hrows x)

end FoldingRound

end Whir
