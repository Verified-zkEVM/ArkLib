/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import ArkLib.ProofSystem.Whir.Claim
public import ArkLib.ProofSystem.Whir.ProductEncoding

/-!
# Fold rules for one WHIR fold round

A level of WHIR holds a message `m : Fin (2 ^ (k + c)) → F` with `k` lane bits and `c` message
bits, and its interleaved word has `2 ^ k` lanes. The prover folds the lanes one bit at a time.
A *fold round* pairs lane `2 u` with lane `2 u + 1` for every `u` and combines each pair into one
lane, so a word with `j + 1` lane bits becomes a word with `j` lane bits. A *fold rule* is
everything that varies between WHIR systems in this step: what the verifier samples, what the
prover sends, how columns and messages fold, and how the running linear claim updates.

One round has the shape *pre-challenge, round message, challenge*. The pre-challenge is drawn
before the prover sends its round message and is `Unit` for the scalar fold and the deployed affine
fold. The equal-degree affine fold draws its scalar `θ` there. The round message carries the
scalars the verifier cannot compute, as in a Sum-check round. The challenge is drawn after the
message.

Folded words can leave the code. An affine fold combines two polynomials of degree below `2 ^ c`
into one of degree at most `2 ^ c`. The folded message `foldMessage` is the *low part* of the
folded polynomial: its coefficients below `2 ^ c`. The *high part* `foldHigh` lists, for each
remaining lane, the coefficient that overflows. Linear claims on the folded message see only the
low part, and the round message corrects the claim by the overflow.

## Main definitions

* `Whir.FoldRule F ι c`: the data of a fold rule. All fields are computable, and the exceptional
  challenges are given by a `Prop`.
* `Whir.FoldRule.Complete`: the completeness identity, for columns and for claims.
* `Whir.FoldRule.ClaimRootBound`: the claim-root bound, at the degree of the rule's claim
  polynomial.
* `Whir.FoldRule.McaBound`: the mutual-correlated-agreement bound at a threshold `A`, a degree `d`
  and an error `ε`. The error is a hypothesis, so no instance assumes the capacity conjecture.
* `Whir.FoldRule.Lawful`: the three laws together.
* `Whir.unlanes`, `Whir.asLevel`, `Whir.sliceInner`: reindexing helpers shared by the instances.

## Main statements

* `Whir.unlanes_lanes`: `unlanes` inverts `lanes`.
* `Whir.FoldRule.McaBound.mono`: a bound with error `ε` is a bound with any larger error.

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
  sorry

/-- Putting lanes into one table and splitting it again gives the lanes. -/
theorem lanes_unlanes (k : ℕ) (L : Fin (2 ^ k) → Fin (2 ^ c) → F) : lanes k (unlanes k L) = L := by
  sorry

/-- A message of `j + c + 1` bits, read as a message with `j + 1` lane bits and `c` message bits.
The index is unchanged, and only the split of the bits differs. -/
def asLevel (j : ℕ) (m : Fin (2 ^ (j + c + 1)) → F) : Fin (2 ^ ((j + 1) + c)) → F :=
  m ∘ Fin.cast (two_pow_succ_add_comm j c).symm

/-- The pairing of the weight with lowest variable fixed to `a`, against the message with lowest
variable fixed to `b`. For `a, b ∈ {0, 1}` this is the inner product of the weight half `a` with
the lane `b` of the message. -/
def sliceInner {n : ℕ} (W : EvaluableWeight F (n + 1)) (a b : F) (m : Fin (2 ^ (n + 1)) → F) :
    F :=
  (W.restrictLow a).inner (restrictLow b m)

/-! ## The interface -/

/-- A fold rule for one fold round, over the field `F`, the positions `ι` and lanes of `c` message
bits. A round folds `j + 1` lane bits into `j` lane bits.

The shape of a round is: the verifier draws `PreChal`, the prover sends `Msg`, the verifier draws
`Chal`. The fields are computable. `exceptional` is the only `Prop` field. It says which
challenges are exceptional for a received word, and `McaBound` bounds how many there are. -/
structure FoldRule (F : Type u) [Field F] (ι : Type*) (c : ℕ) where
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
  /-- Fold one column of `2 ^ (j + 1)` lane values at a position with field value `z`. Lane
  `2 u` and lane `2 u + 1` combine into lane `u`. -/
  foldColumn : ∀ {j : ℕ}, PreChal → Chal → F → (Fin (2 ^ (j + 1)) → F) → Fin (2 ^ j) → F
  /-- The low part of the folded message: the message of `j + c + 1` bits folds to a message
  of `j + c` bits. -/
  foldMessage : ∀ {j : ℕ}, PreChal → Chal → (Fin (2 ^ (j + c + 1)) → F) → Fin (2 ^ (j + c)) → F
  /-- The high part of the fold: for each remaining lane, the coefficient above the low part. It is
  zero when the folded lanes stay in the code. -/
  foldHigh : ∀ {j : ℕ}, PreChal → Chal → (Fin (2 ^ (j + c + 1)) → F) → Fin (2 ^ j) → F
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
  /-- The challenges `(pre, ch)` that are exceptional for the received word `f` on the domain
  `dom`, at output degree `d` and agreement threshold `A`: some candidate of degree at most `d`
  agrees with the folded word on `A` columns and has no witness among the lanes of `f`. -/
  exceptional : ∀ {j : ℕ}, (ι ↪ F) → (d A : ℕ) → (Fin (2 ^ (j + 1)) → ι → F) →
    PreChal × Chal → Prop

attribute [instance] FoldRule.fintypePreChal FoldRule.fintypeChal

namespace FoldRule

variable (R : FoldRule F ι c)

/-- The completeness identity for the first round of a level, for a product encoding `E` and the
value `top x` of the first overflow basis polynomial at position `x`.

* `column`: folding a column of the honest level word gives the column of the low part's level
  word, plus `top x` times the high part.
* `claim`: if a claim holds on the message, the claim updated with the honest round message holds
  on the folded message. -/
structure Complete (E : ProductEncoding F c ι) (top : ι → F) (j : ℕ) : Prop where
  /-- Folding a column of the honest level word. -/
  column : ∀ (pre : R.PreChal) (ch : R.Chal) (m : Fin (2 ^ (j + c + 1)) → F) (x : ι),
    R.foldColumn pre ch (E.dom x) (E.toLaneCode.levelWord (j + 1) (asLevel j m) x) =
      E.toLaneCode.levelWord j (R.foldMessage pre ch m) x + top x • R.foldHigh pre ch m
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
/-- The mutual-correlated-agreement bound at `j` rows of pairs, output degree `d`, threshold `A`
and error `ε`: for every received word, the exceptional pairs of challenges are at most an `ε`
fraction of all pairs. The error `ε` is a hypothesis or a certificate. -/
def McaBound [Fintype F] (dom : ι ↪ F) (j d A : ℕ) (ε : ℝ≥0∞) : Prop :=
  ∀ f : Fin (2 ^ (j + 1)) → ι → F,
    ((univ.filter fun ch : R.PreChal × R.Chal => R.exceptional dom d A f ch).card : ℝ≥0∞) /
      Fintype.card (R.PreChal × R.Chal) ≤ ε

/-- A bound with error `ε` is a bound with any larger error. -/
theorem McaBound.mono [Fintype F] {dom : ι ↪ F} {j d A : ℕ} {ε ε' : ℝ≥0∞}
    (h : R.McaBound dom j d A ε) (hε : ε ≤ ε') : R.McaBound dom j d A ε' := by
  sorry

/-- The three laws of a fold rule, for the product encoding `E`, the overflow values `top`, and an
error certificate `ε j d A` for the mutual-correlated-agreement bound at each round `j`, degree
`d` and threshold `A`. -/
structure Lawful [Fintype F] (E : ProductEncoding F c ι) (top : ι → F)
    (ε : ℕ → ℕ → ℕ → ℝ≥0∞) : Prop where
  /-- The completeness identity at every round. -/
  complete : ∀ j, R.Complete E top j
  /-- The claim-root bound at every round. -/
  claimRoot : ∀ j, R.ClaimRootBound j
  /-- The mutual-correlated-agreement bound at every round, degree and threshold. -/
  mca : ∀ j d A, R.McaBound E.dom j d A (ε j d A)

end FoldRule

end Whir
