/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tom Wambsgans, scaraven, Quang Dao

Derived-source notice:
Copyright (c) 2026 leanEthereum
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tom Wambsgans, scaraven
Modified for ArkLib: generalizes multilinear collisions to arbitrary probe weights
Source: https://github.com/leanEthereum/leanVM/tree/273ee9794677b73d2051d8882ae478e30afbd937
formal/lean_vm/LeanVM/Protocol/ToArkLib/Whir/Ood.lean
-/
module

public import ArkLib.Data.Finset.QueryCount
public import ArkLib.Data.MvPolynomial.MultilinearCollision
public import ArkLib.Data.Polynomial.CoefficientAgreement
public import ArkLib.ProofSystem.Whir.ProductEncoding

/-!
# Out-of-domain probe laws

WHIR's verifier makes the prover commit to its answers at random out-of-domain points, so that,
outside the collision event, at most one candidate message fits an answer. A *probe* draws a
challenge `z` and turns it into evaluable weights `weights z j`, one for each answer index `j`.
The prover answers with the inner products of its message with these weights. Two distinct
messages *collide* at `z` when they have the same answers.

A probe is computable data: the weights and a bound `pairBound` on the number of challenges at
which one pair of distinct messages collides. Its collision law `Probe.Law` is a separate
statement in `Prop`: for every pair of distinct messages, at most `pairBound` challenges make the
pair collide. A union bound over the pairs of a finite list gives the bound for the list
(`Probe.Law.collision_le`), which is what the candidate-list invariant of a stage lemma uses.

## Main definitions

* `Whir.Probe F c Chal Idx`: a probe over the challenge space `Chal` with answer indices `Idx`,
  with its pairwise collision bound.
* `Whir.Probe.Law`: the pairwise collision law of a probe.
* `Whir.Probe.error`: the collision count bound for a list of a given size divided by the size
  of the challenge space, as a rational number. If `P.Law` holds, fix a list of `n` messages
  before the draw. For a uniform challenge from a nonempty challenge space, `P.error n` bounds
  the probability that two distinct messages of the list collide.
* `Whir.Probe.ofProductEncoding E`: the univariate probe at a point `y : F`. The weight is
  `E.pointWeight y`, so the answer is `E.evalAt m y`. For `powMonomial`, `powLagrange` and
  `novelMonomial` the instances are `powMonomialProbe`, `powLagrangeProbe` and
  `novelMonomialProbe`.
* `Whir.Probe.eqProbe F κ`: the multilinear probe at `z : Fin κ → F`. The weight is
  `EvaluableWeight.eq z`, so the answer is the multilinear value of the message at `z`.
* `Whir.Probe.block P s`: `s` independent copies of the probe `P` drawn together.

## Main statements

* `Whir.Probe.Law.collision_le`: at most `choose |L| 2 * pairBound` challenges make two distinct
  members of a finite list `L` collide.
* `Whir.Probe.block_law`: a block of `s` probes obeys the law with the bound `pairBound ^ s`.
* `Whir.Probe.ofProductEncoding_law`: the univariate probe obeys the law with the bound
  `2 ^ c - 1`.
* `Whir.Probe.eqProbe_law`: the multilinear probe obeys the law with the bound
  `κ * |F| ^ (κ - 1)`.

## Implementation notes

The laws count challenges instead of using the probability monad. A probe holds no proofs, so
it evaluates even while a law is unproved. A sequential probe (`s` rounds, each with its own
challenge and answer) applies the pairwise law of `P` at each round to the candidate list of that
round, so it needs no combinator.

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
def AgreeOn {F : Type*} [Field F] {c : ℕ} {Idx : Type*}
    (W : Idx → EvaluableWeight F c) (m m' : Fin (2 ^ c) → F) : Prop :=
  ∀ j, (W j).inner m = (W j).inner m'

/-- Agreement on finitely many weights is decidable when equality in the field is decidable: the
check compares the inner products for each answer index. -/
instance {F : Type*} [Field F] [DecidableEq F] {c : ℕ} {Idx : Type*} [Fintype Idx]
    (W : Idx → EvaluableWeight F c) (m m' : Fin (2 ^ c) → F) : Decidable (AgreeOn W m m') :=
  inferInstanceAs (Decidable (∀ j, (W j).inner m = (W j).inner m'))

/-- A probe over the challenge space `Chal`. A challenge `z` gives the weights `weights z j`
for the answer indices `j : Idx`. At most `pairBound` challenges are meant to make a fixed pair of
distinct messages agree on all the weights; `Probe.Law` states this. -/
structure Probe (F : Type*) [Field F] (c : ℕ) (Chal : Type*) (Idx : Type*) where
  /-- The weights that the challenge `z` selects, one for each answer index. -/
  weights : Chal → Idx → EvaluableWeight F c
  /-- The bound on the number of challenges at which one pair of distinct messages collides. -/
  pairBound : ℕ

namespace Probe

variable {F : Type*} [Field F] {c : ℕ} {Chal : Type*} {Idx : Type*}

/-- **Pairwise collision law.** For every pair of distinct messages, at most `pairBound`
challenges make the pair agree on all the probe weights. -/
structure Law [DecidableEq F] [Fintype Chal] [Fintype Idx] (P : Probe F c Chal Idx) : Prop where
  /-- At most `pairBound` challenges make a fixed pair of distinct messages agree. -/
  pair_le : ∀ m m' : Fin (2 ^ c) → F, m ≠ m' →
    (univ.filter fun z : Chal => AgreeOn (P.weights z) m m').card ≤ P.pairBound

/-- The collision error of a probe for a candidate list of `n` messages, as a fraction of the
challenge space: `choose n 2 * pairBound / |Chal|`. If `P.Law` holds, fix a list of `n` messages
before the draw. For a uniform challenge from a nonempty challenge space, it bounds the
probability that two distinct messages of the list collide. -/
def error [Fintype Chal] (P : Probe F c Chal Idx) (n : ℕ) : ℚ :=
  (n.choose 2 * P.pairBound : ℕ) / Fintype.card Chal

/-- **List collision law.** For a finite list `L` of messages, at most `choose |L| 2 * pairBound`
challenges make two distinct members of `L` agree on the probe weights. -/
theorem Law.collision_le [DecidableEq F] [Fintype Chal] [Fintype Idx]
    {P : Probe F c Chal Idx} (_hP : P.Law) (L : Finset (Fin (2 ^ c) → F)) :
    (univ.filter fun z : Chal =>
      ∃ m ∈ L, ∃ m' ∈ L, m ≠ m' ∧ AgreeOn (P.weights z) m m').card ≤
        L.card.choose 2 * P.pairBound := by
  classical
  let bad (A : Finset (Fin (2 ^ c) → F)) (z : Chal) :=
    ∀ m ∈ A, ∀ m' ∈ A, AgreeOn (P.weights z) m m'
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
    refine (card_le_card fun z hz => ?_).trans (_hP.pair_le m m' hne)
    exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hz).2 m (by simp) m' (by simp)⟩

/-- The count of colliding challenges for a list of `n` messages, divided by the size of the
challenge space, is at most `P.error n`. For a uniform draw from a nonempty challenge space, this
bounds the probability of a collision. -/
theorem Law.collision_prob_le [DecidableEq F] [Fintype Chal] [Fintype Idx]
    {P : Probe F c Chal Idx} (_hP : P.Law) (L : Finset (Fin (2 ^ c) → F)) :
    ((univ.filter fun z : Chal =>
      ∃ m ∈ L, ∃ m' ∈ L, m ≠ m' ∧ AgreeOn (P.weights z) m m').card : ℚ) /
        Fintype.card Chal ≤ P.error L.card := by
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (_hP.collision_le L))
    (Nat.cast_nonneg _)

end Probe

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

namespace Probe

variable {F : Type*} [Field F] {c : ℕ} {Chal : Type*} {Idx : Type*}

/-- The univariate probe of a product encoding. The challenge is a point `y : F`, the single
weight is `E.pointWeight y`, and the answer is the out-of-domain value `E.evalAt m y`. Two
distinct messages collide at no more than `2 ^ c - 1` points (`ofProductEncoding_law`). -/
def ofProductEncoding {ι : Type*} (E : ProductEncoding F c ι) : Probe F c F Unit where
  weights := fun y _ => E.pointWeight y
  pairBound := 2 ^ c - 1

/-- **Law of the univariate probe.** Two distinct messages collide at no more than `2 ^ c - 1`
points. -/
theorem ofProductEncoding_law {ι : Type*} [DecidableEq F] [Fintype F] (E : ProductEncoding F c ι) :
    (ofProductEncoding E).Law where
  pair_le := fun m m' hne => by
    refine le_trans (Finset.card_le_card fun y hy => ?_) (E.card_evalAt_agree_le hne)
    rw [mem_filter] at hy ⊢
    exact ⟨mem_univ _, hy.2 ()⟩

/-- The univariate probe of the monomial encoding over the power factors, where
`evalAt m y = ∑ w, m w * y ^ w`. -/
def powMonomialProbe {ι : Type*} (dom : ι ↪ F) (c : ℕ) : Probe F c F Unit :=
  ofProductEncoding (ProductEncoding.powMonomial dom c)

/-- The univariate probe of the multilinear encoding over the power factors, where `evalAt m y` is
the multilinear value of `m` at `(y, y ^ 2, y ^ 4, …)`. -/
def powLagrangeProbe {ι : Type*} (dom : ι ↪ F) (c : ℕ) : Probe F c F Unit :=
  ofProductEncoding (ProductEncoding.powLagrange dom c)

/-- The univariate probe of the monomial encoding over the novel basis `β`, where `evalAt m y`
evaluates `m` in the novel polynomial basis at `y`. -/
def novelMonomialProbe {ι : Type*} (dom : ι ↪ F) (c : ℕ) (β : ℕ → F)
    (hβ : AdditiveNTT.Coset.Independent β c) : Probe F c F Unit :=
  ofProductEncoding (ProductEncoding.novelMonomial dom c β hβ)

/-- The probe of `powMonomial` obeys the collision law. -/
theorem powMonomialProbe_law {ι : Type*} [DecidableEq F] [Fintype F] (dom : ι ↪ F) (c : ℕ) :
    (powMonomialProbe dom c).Law :=
  ofProductEncoding_law _

/-- The probe of `powLagrange` obeys the collision law. -/
theorem powLagrangeProbe_law {ι : Type*} [DecidableEq F] [Fintype F] (dom : ι ↪ F) (c : ℕ) :
    (powLagrangeProbe dom c).Law :=
  ofProductEncoding_law _

/-- The probe of `novelMonomial` obeys the collision law. -/
theorem novelMonomialProbe_law {ι : Type*} [DecidableEq F] [Fintype F] (dom : ι ↪ F) (c : ℕ)
    (β : ℕ → F) (hβ : AdditiveNTT.Coset.Independent β c) : (novelMonomialProbe dom c β hβ).Law :=
  ofProductEncoding_law _

/-- Every univariate probe has the pair bound `2 ^ c - 1`. -/
@[simp]
theorem ofProductEncoding_pairBound {ι : Type*} (E : ProductEncoding F c ι) :
    (ofProductEncoding E).pairBound = 2 ^ c - 1 := rfl

/-- The weight of the univariate probe at `y` is the point weight of the encoding at `y`. -/
@[simp]
theorem ofProductEncoding_weights {ι : Type*} (E : ProductEncoding F c ι) (y : F)
    (j : Unit) : (ofProductEncoding E).weights y j = E.pointWeight y := rfl

/-! ## Multilinear probes -/

/-- **Multilinear collision count.** Over a finite field, two distinct messages of length `2 ^ κ`
have the same multilinear value at no more than `κ * |F| ^ (κ - 1)` points of `Fin κ → F`. This is
`MvPolynomial.card_eval_MLE'_eq_le` for the equality weights. -/
theorem card_eqProbe_pair_le [DecidableEq F] [Fintype F] (κ : ℕ) {m m' : Fin (2 ^ κ) → F}
    (hne : m ≠ m') :
    (univ.filter fun z : Fin κ → F =>
      AgreeOn (fun _ : Unit => EvaluableWeight.eq z) m m').card ≤
        κ * Fintype.card F ^ (κ - 1) := by
  refine (card_le_card fun z hz => ?_).trans (MvPolynomial.card_eval_MLE'_eq_le hne)
  refine mem_filter.mpr ⟨mem_univ _, ?_⟩
  rw [← tableEval_eq_eval_MLE', ← tableEval_eq_eval_MLE']
  exact (mem_filter.mp hz).2 ()

/-- The multilinear probe at `z : Fin κ → F`. The weight is `EvaluableWeight.eq z`, so the
answer is the multilinear value of the message at `z`. Two distinct messages collide at no more
than `κ * |F| ^ (κ - 1)` points (`eqProbe_law`). -/
def eqProbe (F : Type*) [Field F] [Fintype F] (κ : ℕ) : Probe F κ (Fin κ → F) Unit where
  weights := fun z _ => EvaluableWeight.eq z
  pairBound := κ * Fintype.card F ^ (κ - 1)

/-- **Law of the multilinear probe.** Two distinct messages collide at no more than
`κ * |F| ^ (κ - 1)` points. -/
theorem eqProbe_law [DecidableEq F] [Fintype F] (κ : ℕ) : (eqProbe F κ).Law where
  pair_le := fun _ _ hne => card_eqProbe_pair_le κ hne

/-- The weight of the multilinear probe at `z` is the equality weight at `z`. -/
@[simp]
theorem eqProbe_weights [Fintype F] (κ : ℕ) (z : Fin κ → F) (j : Unit) :
    (eqProbe F κ).weights z j = EvaluableWeight.eq z := rfl

/-! ## Block probes -/

/-- A block of `s` probes drawn together. The challenge is a tuple `z : Fin s → Chal` and the
answers are those of all `s` probes. A pair collides in the block only if it collides in each
probe, so the pair bound is `P.pairBound ^ s`. -/
def block (P : Probe F c Chal Idx) (s : ℕ) : Probe F c (Fin s → Chal) (Fin s × Idx) where
  weights := fun z i => P.weights (z i.1) i.2
  pairBound := P.pairBound ^ s

/-- The weights of a block at `z` are those of `P` at the coordinates of `z`. -/
@[simp]
theorem block_weights (P : Probe F c Chal Idx) (s : ℕ) (z : Fin s → Chal) (i : Fin s × Idx) :
    (P.block s).weights z i = P.weights (z i.1) i.2 := rfl

/-- The pair bound of a block is the `s`-th power of the pair bound of the probe. -/
@[simp]
theorem block_pairBound (P : Probe F c Chal Idx) (s : ℕ) :
    (P.block s).pairBound = P.pairBound ^ s := rfl

/-- **Block pair bound.** A fixed pair of distinct messages agrees on all the weights of a tuple
of `s` challenges only if it agrees at each coordinate, so at most `pairBound ^ s` tuples make it
collide (`Finset.card_filter_forall_mem_fin` on the bad set of one probe, enlarged to the bound). -/
theorem block_pair_le [DecidableEq F] [Fintype Chal] [Fintype Idx] {P : Probe F c Chal Idx}
    (hP : P.Law) (s : ℕ) (m m' : Fin (2 ^ c) → F) (hne : m ≠ m') :
    (univ.filter fun z : Fin s → Chal => AgreeOn ((P.block s).weights z) m m').card ≤
      P.pairBound ^ s := by
  classical
  let A := univ.filter fun z : Chal => AgreeOn (P.weights z) m m'
  refine le_trans ?_ (Nat.pow_le_pow_left (hP.pair_le m m' hne) s)
  rw [← card_filter_forall_mem_fin A s]
  refine card_le_card fun z hz => mem_filter.mpr ⟨mem_univ _, fun i => ?_⟩
  exact mem_filter.mpr ⟨mem_univ _, fun j => (mem_filter.mp hz).2 (i, j)⟩

/-- **Law of a block.** A block of `s` probes that obey the law obeys it with the bound
`pairBound ^ s`. -/
theorem block_law [DecidableEq F] [Fintype Chal] [Fintype Idx] {P : Probe F c Chal Idx}
    (hP : P.Law) (s : ℕ) : (P.block s).Law where
  pair_le := block_pair_le hP s

end Probe

end Whir
