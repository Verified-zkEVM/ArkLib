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

A level of WHIR holds a message `m : Fin (2 ^ (k + c)) → F` with `k` lane bits and `c` message
bits, and its interleaved word has `2 ^ k` lanes. The prover folds the lanes one bit at a time.
A *folding round* pairs lane `2 u` with lane `2 u + 1` for every `u` and combines each pair into
one lane, so a word with `j + 1` lane bits becomes a word with `j` lane bits. The structure
`FoldingRound` holds everything that varies between WHIR systems in this step: what the verifier
samples, what the prover sends, how columns and messages fold, and how the running linear claim
updates.

One round has the shape *pre-challenge, round message, challenge*. The pre-challenge is drawn
before the prover sends its round message and is `Unit` for the scalar fold and the deployed affine
fold. The equal-degree affine fold draws its scalar `θ` there. The round message carries the
scalars the verifier cannot compute, as in a Sum-check round. The challenge is drawn after the
message.

Folds act exactly on lane messages of `c` bits, with headroom. An affine fold combines two lanes
of degree below `D` into one of degree below `D + 1`, so the folded lane needs one more
coefficient. A level whose committed messages have `c₀` message bits therefore works with lane
messages of `c ≥ c₀` bits, so that the folds of the level fit. The entries at indices `≥ 2 ^ c₀`
are the overflow coefficients, and the commit stage sends them. For the monomial shift
`XShift.pow` and for other shifts proved to implement multiplication by `X` in the chosen basis,
a fold drops no coefficient as long as the lanes stay below `2 ^ c - growth` (`LanesBelow`).
Linear claims weigh whichever coefficients their weights cover.

## Main definitions

* `Whir.FoldingRound F ι c`: the data of a folding round. All fields are computable, and the
  exceptional challenges are given by a `Prop`.
* `Whir.LanesBelow`: every lane of a message is supported on its first `D` coefficients.
* `Whir.FoldingRound.Complete`: the completeness identity, for columns, headroom and claims.
* `Whir.FoldingRound.ClaimRootBound`: the claim-root bound, at the degree of the claim
  polynomial of the folding round.
* `Whir.FoldingRound.McaBound`: the mutual-correlated-agreement bound at a threshold `A`, a
  degree `d` and an error `ε`. The error is a hypothesis, so no instance assumes the capacity
  conjecture.
* `Whir.FoldingRound.LaneDegreeOk`: the per-lane degree bound on a recovered witness.
* `Whir.FoldingRound.ExceptionalSound`: outside the exceptional challenges, a candidate close to
  the folded word is the fold of a lane tuple close to the received word.
* `Whir.FoldingRound.SecurityProperties`: the security properties together.
* `Whir.unlanes`, `Whir.asLevel`, `Whir.sliceInner`: reindexing helpers shared by the instances.

## Main statements

* `Whir.unlanes_lanes`: `unlanes` inverts `lanes`.
* `Whir.FoldingRound.McaBound.mono`: a bound with error `ε` is a bound with any larger error.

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

/-- The message with lanes `L`, as one table with the lane bits lowest: the entry at `i` is entry
`i / 2 ^ k` of lane `i % 2 ^ k`. -/
def unlanes (k : ℕ) (L : Fin (2 ^ k) → Fin (2 ^ c) → F) : Fin (2 ^ (k + c)) → F :=
  fun i => L ⟨i.val % 2 ^ k, Nat.mod_lt _ (Nat.two_pow_pos k)⟩
    ⟨i.val / 2 ^ k, by
      rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos k)]
      exact i.2.trans_eq (by rw [pow_add, mul_comm])⟩

/-- Splitting a message into its lanes and putting the lanes back gives the message. -/
theorem unlanes_lanes (k : ℕ) (m : Fin (2 ^ (k + c)) → F) : unlanes k (lanes k m) = m := by
  apply sub_eq_zero.mp
  funext i
  simp [unlanes, lanes, Nat.mod_add_div]

/-- Putting lanes into one table and splitting it again gives the lanes. -/
theorem lanes_unlanes (k : ℕ) (L : Fin (2 ^ k) → Fin (2 ^ c) → F) : lanes k (unlanes k L) = L := by
  apply sub_eq_zero.mp
  funext u w
  simp [lanes, unlanes, Nat.mod_eq_of_lt u.isLt, Nat.add_mul_div_left _ _ (Nat.two_pow_pos k),
    Nat.div_eq_of_lt u.isLt]

/-- A message of `j + c + 1` bits, read as a message with `j + 1` lane bits and `c` message bits.
The index is unchanged, and only the split of the bits differs. -/
def asLevel (j : ℕ) (m : Fin (2 ^ (j + c + 1)) → F) : Fin (2 ^ ((j + 1) + c)) → F :=
  m ∘ Fin.cast (two_pow_succ_add_comm j c).symm

/-- Every lane of the message `m` is supported on its first `D` coefficients. For a degree-graded
basis this means that every lane has degree below `D`. -/
def LanesBelow (k D : ℕ) (m : Fin (2 ^ (k + c)) → F) : Prop :=
  ∀ u w, D ≤ w.val → lanes k m u w = 0

/-- The pairing of the weight with lowest variable fixed to `a`, against the message with lowest
variable fixed to `b`. For `a, b ∈ {0, 1}` this is the inner product of the weight half `a` with
the lane `b` of the message. -/
def sliceInner {n : ℕ} (W : EvaluableWeight F (n + 1)) (a b : F) (m : Fin (2 ^ (n + 1)) → F) :
    F :=
  (W.restrictLow a).inner (restrictLow b m)

/-- Fixing the low bit interpolates between the even and odd entries. -/
theorem restrictLow_pair {n : ℕ} (r : F) (m : Fin (2 ^ (n + 1)) → F) :
    restrictLow r m = (1 - r) • Fin.evens m + r • Fin.odds m := rfl

/-- Restriction pairs consecutive lanes, preserving the coefficient index. -/
theorem lanes_restrictLow (j : ℕ) (r : F) (m : Fin (2 ^ (j + c + 1)) → F)
    (u : Fin (2 ^ j)) :
    lanes j (restrictLow r m) u =
      (1 - r) • Fin.evens (lanes (j + 1) (asLevel j m)) u +
        r • Fin.odds (lanes (j + 1) (asLevel j m)) u := by
  funext w
  simp only [lanes, restrictLow, asLevel, Function.comp_apply, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, Fin.evens, Fin.odds]
  congr 3 <;> apply Fin.ext <;> simp only [Fin.val_cast, pow_succ] <;> ring

/-- The original claim pairs the two weight halves with the matching message halves. -/
theorem inner_split_low {n : ℕ} (W : EvaluableWeight F (n + 1)) (m : Fin (2 ^ (n + 1)) → F) :
    W.inner m = sliceInner W 0 0 m + sliceInner W 1 1 m := by
  let e : Fin (2 ^ n) × Fin 2 ≃ Fin (2 ^ (n + 1)) := finProdFinEquiv
  simp only [sliceInner, EvaluableWeight.inner, EvaluableWeight.restrictLow, restrictLow,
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
theorem inner_restrictLow {n : ℕ} (W : EvaluableWeight F (n + 1)) (r : F)
    (m : Fin (2 ^ n) → F) :
    (W.restrictLow r).inner m =
      (1 - r) * (W.restrictLow 0).inner m + r * (W.restrictLow 1).inner m := by
  simp [EvaluableWeight.inner, EvaluableWeight.restrictLow, restrictLow, add_mul, mul_sum,
    sum_add_distrib, mul_assoc]

/-- A dummy pre-challenge leaves the number of exceptional challenges unchanged. -/
theorem card_filter_punit {T : Type u} [Fintype T] (p : T → Prop) [DecidablePred p] :
    #{ch : PUnit.{u + 1} × T | p ch.2} = #{ch : T | p ch} := by
  rw [card_filter, card_filter, Fintype.sum_prod_type, Fintype.sum_unique]

open Polynomial in
/-- Bounds on both halves of a polynomial tuple give a bound on every lane. -/
theorem degree_interleave {n d : ℕ} {U V : Fin n → F[X]}
    (hU : ∀ i, (U i).degree ≤ d) (hV : ∀ i, (V i).degree ≤ d) :
    ∀ v, (Fin.interleave U V v).degree ≤ d := by
  intro v
  unfold Fin.interleave
  split
  · exact hU _
  · exact hV _

open Polynomial in
/-- A mismatch in an interleaved tuple gives a mismatch in an even or odd lane. -/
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

/-- A folding round over the field `F`, the positions `ι` and lanes of `c` message bits. A round
folds `j + 1` lane bits into `j` lane bits.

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
  /-- Fold one column of `2 ^ (j + 1)` lane values at a position with field value `z`. Lane
  `2 u` and lane `2 u + 1` combine into lane `u`. -/
  foldColumn : ∀ {j : ℕ}, PreChal → Chal → F → (Fin (2 ^ (j + 1)) → F) → Fin (2 ^ j) → F
  /-- The folded message: the message of `j + c + 1` bits folds to a message of `j + c` bits, lane
  by lane. -/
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
  /-- The degree increase per round: lanes below `D` fold to lanes below `D + growth`. -/
  growth : ℕ
  /-- The agreement loss of the rule's correlated agreement. -/
  loss : ℕ
  /-- Whether recovered witness lanes of a parity have degree strictly below the output degree
  `d` (`true`) or at most `d` (`false`). `laneStrict false` is for even lanes `2 u`,
  `laneStrict true` for odd lanes `2 u + 1`. -/
  laneStrict : Bool → Bool
  /-- The challenges `(pre, ch)` that are exceptional for the received word `f` on the domain
  `dom`, at output degree `d` and agreement threshold `A`: some candidate of degree at most `d`
  agrees with the folded word on `A` columns and has no witness among the lanes of `f`. -/
  exceptional : ∀ {j : ℕ}, (ι ↪ F) → (d A : ℕ) → (Fin (2 ^ (j + 1)) → ι → F) →
    PreChal × Chal → Prop

attribute [instance] FoldingRound.fintypePreChal FoldingRound.fintypeChal
  FoldingRound.nonemptyPreChal FoldingRound.nonemptyChal

namespace FoldingRound

variable (R : FoldingRound F ι c)

/-- The completeness identity for the first round of a level, for a product encoding `E`.

* `column`: if every lane of the message is below `D` and the fold has room for `growth` more
  coefficients, folding a column of the honest level word gives the column of the folded
  message's level word.
* `room`: under the same hypotheses, every lane of the folded message is below `D + growth`.
* `claim`: if a claim holds on the message, the claim updated with the honest round message holds
  on the folded message. -/
structure Complete (E : ProductEncoding F c ι) (j : ℕ) : Prop where
  /-- Folding a column of the honest level word. -/
  column : ∀ (pre : R.PreChal) (ch : R.Chal) (m : Fin (2 ^ (j + c + 1)) → F) (D : ℕ),
    D + R.growth ≤ 2 ^ c → LanesBelow (j + 1) D (asLevel j m) → ∀ x : ι,
      R.foldColumn pre ch (E.dom x) (E.toLaneCode.levelWord (j + 1) (asLevel j m) x) =
        E.toLaneCode.levelWord j (R.foldMessage pre ch m) x
  /-- The folded lanes stay within the headroom. -/
  room : ∀ (pre : R.PreChal) (ch : R.Chal) (m : Fin (2 ^ (j + c + 1)) → F) (D : ℕ),
    D + R.growth ≤ 2 ^ c → LanesBelow (j + 1) D (asLevel j m) →
      LanesBelow j (D + R.growth) (R.foldMessage pre ch m)
  /-- The honest updated claim holds on the folded message. -/
  claim : ∀ (pre : R.PreChal) (ch : R.Chal) (cl : LinearClaim F (j + c + 1))
    (m : Fin (2 ^ (j + c + 1)) → F), cl.Holds m →
      (R.updateClaim pre ch (R.honestMsg pre cl.weight m) cl).Holds (R.foldMessage pre ch m)

open Classical in
/-- The claim-root bound at `j`: if the claim fails on the message, or the prover's round message
is not the honest one, then for each pre-challenge the updated claim holds on the folded message
for at most a `claimDegree / |F|` fraction of the challenges. -/
def ClaimRootBound [Fintype F] (j : ℕ) : Prop :=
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
/-- The degree bound on witness lane `v` at output degree `d`: below `d` when `laneStrict` is set
for the parity of `v`, otherwise at most `d`. -/
def LaneDegreeOk {j : ℕ} (d : ℕ) (v : Fin (2 ^ (j + 1))) (q : F[X]) : Prop :=
  if R.laneStrict (v.val % 2 == 1) then q.degree < d else q.degree ≤ d

open Polynomial in
/-- Every lane degree bound implies the weaker bound `degree ≤ d`. -/
theorem LaneDegreeOk.degree_le {j d : ℕ} {v : Fin (2 ^ (j + 1))} {q : F[X]}
    (h : R.LaneDegreeOk d v q) : q.degree ≤ d := by
  unfold LaneDegreeOk at h
  split_ifs at h with hs
  · exact h.le
  · exact h

open Polynomial in
/-- The lane degree bounds of an interleaved tuple follow from the bounds on its even and odd
halves, each with the bound of its parity. -/
theorem laneDegreeOk_interleave {j d : ℕ} {U V : Fin (2 ^ j) → F[X]}
    (hU : ∀ u, if R.laneStrict false then (U u).degree < d else (U u).degree ≤ d)
    (hV : ∀ u, if R.laneStrict true then (V u).degree < d else (V u).degree ≤ d) :
    ∀ v : Fin (2 ^ (j + 1)), R.LaneDegreeOk d v (Fin.interleave U V v) := by
  intro v
  unfold LaneDegreeOk Fin.interleave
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
lane tuple that is close to the received word, losing at most `loss` agreements. The
candidate-list invariant uses this property.

For a received word `f`, a challenge `ch` that is not exceptional, and a tuple `P` of degree at
most `d` that agrees with the folded word on a set `S` of at least `A` positions, there is a
tuple `Q` whose fold is `P` at every position and that agrees with `f` on all of `S` but at most
`loss` positions. The lanes of `Q` obey the per-lane bound `LaneDegreeOk`, which depends on the
folding round and on the parity of the lane:

* the scalar fold has degree at most `d` in both lanes,
* the deployed affine fold has degree below `d` in even lanes and at most `d` in odd lanes,
* the equal-degree affine fold has degree below `d` in both lanes.

Polynomial degrees lie in `WithBot ℕ`. Only the zero polynomial has degree strictly below zero. -/
def ExceptionalSound [Fintype ι] [DecidableEq F] (dom : ι ↪ F) (j d A : ℕ) : Prop :=
  ∀ (f : Fin (2 ^ (j + 1)) → ι → F) (ch : R.PreChal × R.Chal) (P : Fin (2 ^ j) → F[X]),
    ¬ R.exceptional dom d A f ch → (∀ u, (P u).degree ≤ d) →
      A ≤ #(univ.filter fun x => ∀ u,
        (P u).eval (dom x) = R.foldColumn ch.1 ch.2 (dom x) (fun v => f v x) u) →
      ∃ Q : Fin (2 ^ (j + 1)) → F[X], (∀ v, R.LaneDegreeOk d v (Q v)) ∧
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
  claimRoot : ∀ j, R.ClaimRootBound j
  /-- The mutual-correlated-agreement bound at every round, degree and threshold. -/
  mca : ∀ j d A, R.McaBound E.dom j d A (ε j d A)
  /-- Soundness of the non-exceptional challenges at every round, degree and threshold. -/
  exceptionalSound : ∀ j d A, R.ExceptionalSound E.dom j d A

end FoldingRound

end Whir
