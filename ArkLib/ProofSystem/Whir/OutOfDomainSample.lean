/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tom Wambsgans, scaraven, Quang Dao

Derived-source notice:
Copyright (c) 2026 leanEthereum
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tom Wambsgans, scaraven
Modified for ArkLib: generalizes multilinear collisions to arbitrary out-of-domain sample weights
Source: https://github.com/leanEthereum/leanVM/tree/273ee9794677b73d2051d8882ae478e30afbd937
formal/lean_vm/LeanVM/Protocol/ToArkLib/Whir/Ood.lean
-/
module

public import ArkLib.Data.Finset.QueryCount
public import ArkLib.Data.MvPolynomial.MultilinearCollision
public import ArkLib.Data.Polynomial.CoefficientAgreement
public import ArkLib.ProofSystem.Whir.ProductEncoding

/-!
# Out-of-domain samples

WHIR's verifier makes the prover commit to its answers at random out-of-domain points, so that,
outside the collision event, at most one candidate message fits an answer [ACFY24]. This file
generalizes that out-of-domain sample to several weights per challenge. An *out-of-domain sample*
draws a challenge `z` and turns it into evaluable weights `weights z j`, one for each answer
index `j`. The prover answers with the inner products of its message with these weights. Two
distinct messages *collide* at `z` when they have the same answers. The weights cover the
univariate monomial, power-curve multilinear and novel basis encodings, and the multilinear `eq`
weight.

An out-of-domain sample is computable data: the weights and a bound `maxCollisions` on the number
of challenges at which one pair of distinct messages collides. Its collision bound
`OutOfDomainSample.CollisionBound` is a separate statement in `Prop`: for every pair of distinct
messages, at most `maxCollisions` challenges make the pair collide. A union bound over the pairs of
a finite list gives the bound for the list (`OutOfDomainSample.CollisionBound.collision_le`),
which is what the candidate-list invariant of a stage lemma uses.

## Main definitions

* `Whir.OutOfDomainSample F c Chal Idx`: an out-of-domain sample over the challenge space `Chal`
  with answer indices `Idx`, with its pairwise collision bound `maxCollisions`.
* `Whir.OutOfDomainSample.CollisionBound`: the pairwise collision bound of a sample.
* `Whir.OutOfDomainSample.collisionProbBound`: the collision count bound for a list of a given size
  divided by the size of the challenge space, as a rational number. If `P.CollisionBound` holds,
  fix a list of `n` messages before the draw. For a uniform challenge from a nonempty challenge
  space, `P.collisionProbBound n` bounds the probability that two distinct messages of the list
  collide.
* `Whir.oodAnswer P idx z m`: the honest answer to the challenge `z`, the inner products of the
  message `m` with the weights of the indices `idx`.
* `Whir.CoversIdx idx`: every answer index occurs in the list `idx`.
* `Whir.OutOfDomainSample.ofProductEncoding E`: the univariate sample at a point `y : F`. The
  weight is `E.pointWeight y`, so the answer is `E.evalAt m y`. For the product encodings
  `monomial`, `powMultilinear` and `novelBasis` the samples have the same names in this namespace.
* `Whir.OutOfDomainSample.eq F κ`: the multilinear sample at `z : Fin κ → F`. The weight is
  `EvaluableWeight.eq z`, so the answer is the multilinear value of the message at `z`.
* `Whir.OutOfDomainSample.block P s`: `s` independent copies of the sample `P` drawn together.

## Main statements

* `Whir.OutOfDomainSample.CollisionBound.collision_le`: at most
  `choose |L| 2 * maxCollisions` challenges make two distinct members of a finite list `L`
  collide.
* `Whir.agreeOnWeights_iff_oodAnswer`: if `idx` covers every answer index, two messages agree on
  the weights of a challenge exactly when their answers at `idx` are equal.
* `Whir.OutOfDomainSample.block_collisionBound`: a block of `s` samples obeys the collision bound
  with the bound `maxCollisions ^ s`.
* `Whir.OutOfDomainSample.ofProductEncoding_collisionBound`: the univariate sample obeys the
  collision bound with the bound `2 ^ c - 1`.
* `Whir.OutOfDomainSample.eq_collisionBound`: the multilinear sample obeys the collision bound
  with the bound `κ * |F| ^ (κ - 1)`.

## Implementation notes

The collision bounds count challenges instead of using the probability monad. A sample holds no
proofs, so it evaluates even while a collision bound is unproved. A sequential sample (`s` rounds,
each with its own challenge and answer) applies the pairwise collision bound of `P` at each round
to the candidate list of that round, so it needs no combinator.

## References

* [Arnon, G., Chiesa, A., Fenzi, G., and Yogev, E., *WHIR: Reed–Solomon Proximity Testing
    with Super-Fast Verification*][ACFY24]
* leanVM, `formal/lean_vm/LeanVM/Protocol/ToArkLib/Whir/Ood.lean` at commit `273ee9794`, the
  source of the collision counts.
-/

@[expose] public section

namespace Whir

open Finset

/-- Two messages agree on the weights `W` when every answer index gives the same inner product. -/
def AgreeOnWeights {F : Type*} [Field F] {c : ℕ} {Idx : Type*}
    (W : Idx → EvaluableWeight F c) (m m' : Fin (2 ^ c) → F) : Prop :=
  ∀ j, (W j).inner m = (W j).inner m'

/-- Agreement on finitely many weights is decidable when equality in the field is decidable: the
check compares the inner products for each answer index. -/
instance {F : Type*} [Field F] [DecidableEq F] {c : ℕ} {Idx : Type*} [Fintype Idx]
    (W : Idx → EvaluableWeight F c) (m m' : Fin (2 ^ c) → F) : Decidable (AgreeOnWeights W m m') :=
  inferInstanceAs (Decidable (∀ j, (W j).inner m = (W j).inner m'))

/-- An out-of-domain sample over the challenge space `Chal`. A challenge `z` gives the weights
`weights z j` for the answer indices `j : Idx`. At most `maxCollisions` challenges are meant to
make a fixed pair of distinct messages agree on all the weights;
`OutOfDomainSample.CollisionBound` states this. -/
structure OutOfDomainSample (F : Type*) [Field F] (c : ℕ) (Chal : Type*) (Idx : Type*) where
  /-- The weights that the challenge `z` selects, one for each answer index. -/
  weights : Chal → Idx → EvaluableWeight F c
  /-- The bound on the number of challenges at which one pair of distinct messages collides. -/
  maxCollisions : ℕ

namespace OutOfDomainSample

variable {F : Type*} [Field F] {c : ℕ} {Chal : Type*} {Idx : Type*}

/-- **Pairwise collision bound.** For every pair of distinct messages, at most `maxCollisions`
challenges make the pair agree on all the weights of the sample. -/
structure CollisionBound [DecidableEq F] [Fintype Chal] [Fintype Idx]
    (P : OutOfDomainSample F c Chal Idx) : Prop where
  /-- At most `maxCollisions` challenges make a fixed pair of distinct messages agree. -/
  pair_le : ∀ m m' : Fin (2 ^ c) → F, m ≠ m' →
    (univ.filter fun z : Chal => AgreeOnWeights (P.weights z) m m').card ≤ P.maxCollisions

/-- The collision error of an out-of-domain sample for a candidate list of `n` messages, as a
fraction of the challenge space: `choose n 2 * maxCollisions / |Chal|`. If `P.CollisionBound`
holds, fix a list of `n` messages before the draw. For a uniform challenge from a nonempty
challenge space, it bounds the probability that two distinct messages of the list collide. -/
def collisionProbBound [Fintype Chal] (P : OutOfDomainSample F c Chal Idx) (n : ℕ) : ℚ :=
  (n.choose 2 * P.maxCollisions : ℕ) / Fintype.card Chal

/-- **List collision bound.** For a finite list `L` of messages, at most
`choose |L| 2 * maxCollisions` challenges make two distinct members of `L` agree on the weights
of the sample. -/
theorem CollisionBound.collision_le [DecidableEq F] [Fintype Chal] [Fintype Idx]
    {P : OutOfDomainSample F c Chal Idx} (hP : P.CollisionBound) (L : Finset (Fin (2 ^ c) → F)) :
    (univ.filter fun z : Chal =>
      ∃ m ∈ L, ∃ m' ∈ L, m ≠ m' ∧ AgreeOnWeights (P.weights z) m m').card ≤
        L.card.choose 2 * P.maxCollisions := by
  classical
  let bad (A : Finset (Fin (2 ^ c) → F)) (z : Chal) :=
    ∀ m ∈ A, ∀ m' ∈ A, AgreeOnWeights (P.weights z) m m'
  rw [← card_powersetCard]
  refine le_trans ?_ (card_filter_exists_le (L.powersetCard 2) bad ?_)
  · refine card_le_card fun z hz => ?_
    obtain ⟨m, hm, m', hm', hne, h⟩ := (mem_filter.mp hz).2
    refine mem_filter.mpr ⟨mem_univ _, {m, m'}, mem_powersetCard.mpr ?_, ?_⟩
    · exact ⟨insert_subset hm (singleton_subset_iff.mpr hm'), card_pair hne⟩
    · simp only [bad, mem_insert, mem_singleton]
      rintro a (rfl | rfl) b (rfl | rfl) j <;> simp [h j]
  · intro A hA
    obtain ⟨m, m', hne, rfl⟩ := card_eq_two.mp (mem_powersetCard.mp hA).2
    refine (card_le_card fun z hz => ?_).trans (hP.pair_le m m' hne)
    exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hz).2 m (by simp) m' (by simp)⟩

/-- The count of colliding challenges for a list of `n` messages, divided by the size of the
challenge space, is at most `P.collisionProbBound n`. For a uniform draw from a nonempty challenge
space, this bounds the probability of a collision. -/
theorem CollisionBound.collision_prob_le [DecidableEq F] [Fintype Chal] [Fintype Idx]
    {P : OutOfDomainSample F c Chal Idx} (hP : P.CollisionBound) (L : Finset (Fin (2 ^ c) → F)) :
    ((univ.filter fun z : Chal =>
      ∃ m ∈ L, ∃ m' ∈ L, m ≠ m' ∧ AgreeOnWeights (P.weights z) m m').card : ℚ) /
        Fintype.card Chal ≤ P.collisionProbBound L.card := by
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (hP.collision_le L))
    (Nat.cast_nonneg _)

end OutOfDomainSample

/-! ### Answers -/

section Answers

variable {F : Type*} [Field F] {c : ℕ} {Chal : Type*} {Idx : Type*}

/-- The honest answer to the challenge `z` at the answer indices `idx`: the inner product of the
message `m` with the weight of each index of `idx`. -/
def oodAnswer (P : OutOfDomainSample F c Chal Idx) (idx : List Idx) (z : Chal)
    (m : Fin (2 ^ c) → F) : Fin idx.length → F :=
  fun a => (P.weights z (idx.get a)).inner m

/-- Every answer index occurs in the list `idx`. The weights of a sample at the indices of `idx`
are then all its weights. -/
def CoversIdx (idx : List Idx) : Prop :=
  ∀ j, j ∈ idx

/-- **Agreement on the answers is agreement on the weights.** If the list `idx` covers all answer
indices, two messages have the same inner product with every weight of the challenge `z` exactly
when they have the same answers at `idx`. -/
theorem agreeOnWeights_iff_oodAnswer (P : OutOfDomainSample F c Chal Idx) (idx : List Idx)
    (hidx : CoversIdx idx) (z : Chal) (m m' : Fin (2 ^ c) → F) :
    AgreeOnWeights (P.weights z) m m' ↔ oodAnswer P idx z m = oodAnswer P idx z m' := by
  constructor
  · exact fun h => funext fun i => h (idx.get i)
  · intro h j
    obtain ⟨i, rfl⟩ := List.mem_iff_get.mp (hidx j)
    exact congrFun h i

end Answers

namespace ProductEncoding

variable {F : Type*} [Field F] {c : ℕ} {ι : Type*}

/-- **Out-of-domain collision count.** Over a finite field, two distinct messages of a product
encoding have the same value at no more than `2 ^ c - 1` points of `F`. The values are those of
two distinct polynomials of degree below `2 ^ c`, so this is the Schwartz–Zippel bound for one
variable (`Polynomial.card_polyEval_eq_le`, with the change of basis of the encoding). -/
theorem card_evalAt_agree_le [Fintype F] [DecidableEq F] (E : ProductEncoding F c ι)
    {m m' : Fin (2 ^ c) → F} (hne : m ≠ m') :
    (univ.filter fun y : F => E.evalAt m y = E.evalAt m' y).card ≤ 2 ^ c - 1 := by
  let A := univ.filter fun y : F => E.evalAt m y = E.evalAt m' y
  let E' : ProductEncoding F c A :=
    ⟨⟨Subtype.val, Subtype.val_injective⟩, E.factor, E.coeff, E.factor_poly, E.coeff_det⟩
  apply Nat.le_pred_of_lt
  by_contra! h
  apply hne
  apply E'.enc_injective (by rwa [Fintype.card_coe])
  funext y
  exact (mem_filter.mp y.property).2

end ProductEncoding

namespace OutOfDomainSample

variable {F : Type*} [Field F] {c : ℕ} {Chal : Type*} {Idx : Type*}

/-- The univariate out-of-domain sample of a product encoding. The challenge is a point `y : F`,
the single weight is `E.pointWeight y`, and the answer is the out-of-domain value `E.evalAt m y`.
Two distinct messages collide at no more than `2 ^ c - 1` points
(`ofProductEncoding_collisionBound`). -/
def ofProductEncoding {ι : Type*} (E : ProductEncoding F c ι) : OutOfDomainSample F c F Unit where
  weights := fun y _ => E.pointWeight y
  maxCollisions := 2 ^ c - 1

/-- **Collision bound of the univariate sample.** Two distinct messages collide at no more than
`2 ^ c - 1` points. -/
theorem ofProductEncoding_collisionBound {ι : Type*} [DecidableEq F] [Fintype F]
    (E : ProductEncoding F c ι) :
    (ofProductEncoding E).CollisionBound where
  pair_le := fun m m' hne => by
    refine le_trans (Finset.card_le_card fun y hy => ?_) (E.card_evalAt_agree_le hne)
    rw [mem_filter] at hy ⊢
    exact ⟨mem_univ _, hy.2 ()⟩

/-- The univariate out-of-domain sample of the monomial encoding over the power factors, where
`evalAt m y = ∑ w, m w * y ^ w`. -/
def monomial {ι : Type*} (dom : ι ↪ F) (c : ℕ) : OutOfDomainSample F c F Unit :=
  ofProductEncoding (ProductEncoding.monomial dom c)

/-- The univariate out-of-domain sample of the multilinear encoding over the power factors, where
`evalAt m y` is the multilinear value of `m` at `(y, y ^ 2, y ^ 4, …)`. -/
def powMultilinear {ι : Type*} (dom : ι ↪ F) (c : ℕ) : OutOfDomainSample F c F Unit :=
  ofProductEncoding (ProductEncoding.powMultilinear dom c)

/-- The univariate out-of-domain sample of the monomial encoding over the novel basis `β`, where
`evalAt m y` evaluates `m` in the novel polynomial basis at `y`. -/
def novelBasis {ι : Type*} (dom : ι ↪ F) (c : ℕ) (β : ℕ → F)
    (hβ : AdditiveNTT.Coset.Independent β c) : OutOfDomainSample F c F Unit :=
  ofProductEncoding (ProductEncoding.novelBasis dom c β hβ)

/-- The sample of `monomial` obeys the collision bound. -/
theorem monomial_collisionBound {ι : Type*} [DecidableEq F] [Fintype F] (dom : ι ↪ F)
    (c : ℕ) :
    (monomial dom c).CollisionBound :=
  ofProductEncoding_collisionBound _

/-- The sample of `powMultilinear` obeys the collision bound. -/
theorem powMultilinear_collisionBound {ι : Type*} [DecidableEq F] [Fintype F] (dom : ι ↪ F)
    (c : ℕ) :
    (powMultilinear dom c).CollisionBound :=
  ofProductEncoding_collisionBound _

/-- The sample of `novelBasis` obeys the collision bound. -/
theorem novelBasis_collisionBound {ι : Type*} [DecidableEq F] [Fintype F] (dom : ι ↪ F)
    (c : ℕ) (β : ℕ → F) (hβ : AdditiveNTT.Coset.Independent β c) :
    (novelBasis dom c β hβ).CollisionBound :=
  ofProductEncoding_collisionBound _

/-- Every univariate sample has the pair bound `2 ^ c - 1`. -/
@[simp]
theorem ofProductEncoding_maxCollisions {ι : Type*} (E : ProductEncoding F c ι) :
    (ofProductEncoding E).maxCollisions = 2 ^ c - 1 := rfl

/-- The weight of the univariate sample at `y` is the point weight of the encoding at `y`. -/
@[simp]
theorem ofProductEncoding_weights {ι : Type*} (E : ProductEncoding F c ι) (y : F)
    (j : Unit) : (ofProductEncoding E).weights y j = E.pointWeight y := rfl

/-! ## Multilinear samples -/

/-- **Multilinear collision count.** Over a finite field, two distinct messages of length `2 ^ κ`
have the same multilinear value at no more than `κ * |F| ^ (κ - 1)` points of `Fin κ → F`. This
is `MvPolynomial.card_eval_MLE'_eq_le` for the equality weights. -/
theorem card_eq_pair_le [DecidableEq F] [Fintype F] (κ : ℕ) {m m' : Fin (2 ^ κ) → F}
    (hne : m ≠ m') :
    (univ.filter fun z : Fin κ → F =>
      AgreeOnWeights (fun _ : Unit => EvaluableWeight.eq z) m m').card ≤
        κ * Fintype.card F ^ (κ - 1) := by
  refine (card_le_card fun z hz => ?_).trans (MvPolynomial.card_eval_MLE'_eq_le hne)
  refine mem_filter.mpr ⟨mem_univ _, ?_⟩
  rw [← tableEval_eq_eval_MLE', ← tableEval_eq_eval_MLE']
  exact (mem_filter.mp hz).2 ()

/-- The multilinear out-of-domain sample at `z : Fin κ → F`. The weight is
`EvaluableWeight.eq z`, so the answer is the multilinear value of the message at `z`. Two
distinct messages collide at no more than `κ * |F| ^ (κ - 1)` points (`eq_collisionBound`). -/
def eq (F : Type*) [Field F] [Fintype F] (κ : ℕ) :
    OutOfDomainSample F κ (Fin κ → F) Unit where
  weights := fun z _ => EvaluableWeight.eq z
  maxCollisions := κ * Fintype.card F ^ (κ - 1)

/-- **Collision bound of the multilinear sample.** Two distinct messages collide at no more than
`κ * |F| ^ (κ - 1)` points. -/
theorem eq_collisionBound [DecidableEq F] [Fintype F] (κ : ℕ) : (eq F κ).CollisionBound where
  pair_le := fun _ _ hne => card_eq_pair_le κ hne

/-- The weight of the multilinear sample at `z` is the equality weight at `z`. -/
@[simp]
theorem eq_weights [Fintype F] (κ : ℕ) (z : Fin κ → F) (j : Unit) :
    (eq F κ).weights z j = EvaluableWeight.eq z := rfl

/-! ## Block samples -/

/-- A block of `s` out-of-domain samples drawn together. The challenge is a tuple
`z : Fin s → Chal` and the answers are those of all `s` samples. A pair collides in the block only
if it collides in each sample, so the pair bound is `P.maxCollisions ^ s`. -/
def block (P : OutOfDomainSample F c Chal Idx) (s : ℕ) :
    OutOfDomainSample F c (Fin s → Chal) (Fin s × Idx) where
  weights := fun z i => P.weights (z i.1) i.2
  maxCollisions := P.maxCollisions ^ s

/-- The weights of a block at `z` are those of `P` at the coordinates of `z`. -/
@[simp]
theorem block_weights (P : OutOfDomainSample F c Chal Idx) (s : ℕ) (z : Fin s → Chal)
    (i : Fin s × Idx) :
    (P.block s).weights z i = P.weights (z i.1) i.2 := rfl

/-- The pair bound of a block is the `s`-th power of the pair bound of the sample. -/
@[simp]
theorem block_maxCollisions (P : OutOfDomainSample F c Chal Idx) (s : ℕ) :
    (P.block s).maxCollisions = P.maxCollisions ^ s := rfl

/-- **Block pair bound.** A fixed pair of distinct messages agrees on all the weights of a tuple
of `s` challenges only if it agrees at each coordinate, so at most `maxCollisions ^ s` tuples
make it collide (`Finset.card_filter_forall_mem_fin` on the bad set of one sample, enlarged to the
bound). -/
theorem block_pair_le [DecidableEq F] [Fintype Chal] [Fintype Idx]
    {P : OutOfDomainSample F c Chal Idx} (hP : P.CollisionBound) (s : ℕ) (m m' : Fin (2 ^ c) → F)
    (hne : m ≠ m') :
    (univ.filter fun z : Fin s → Chal => AgreeOnWeights ((P.block s).weights z) m m').card ≤
      P.maxCollisions ^ s := by
  classical
  let A := univ.filter fun z : Chal => AgreeOnWeights (P.weights z) m m'
  refine le_trans ?_ (Nat.pow_le_pow_left (hP.pair_le m m' hne) s)
  rw [← card_filter_forall_mem_fin A s]
  refine card_le_card fun z hz => mem_filter.mpr ⟨mem_univ _, fun i => ?_⟩
  exact mem_filter.mpr ⟨mem_univ _, fun j => (mem_filter.mp hz).2 (i, j)⟩

/-- **Collision bound of a block.** A block of `s` samples that obey the collision bound obeys it
with the bound `maxCollisions ^ s`. -/
theorem block_collisionBound [DecidableEq F] [Fintype Chal] [Fintype Idx]
    {P : OutOfDomainSample F c Chal Idx} (hP : P.CollisionBound) (s : ℕ) :
    (P.block s).CollisionBound where
  pair_le := block_pair_le hP s

end OutOfDomainSample

end Whir
