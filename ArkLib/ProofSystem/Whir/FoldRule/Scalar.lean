/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import ArkLib.Data.Fin.Tuple.EvenOdd
public import ArkLib.ProofSystem.Whir.FoldRule
public import
  ArkLib.Data.CodingTheory.ReedSolomon.MutualCorrelatedAgreement.AffineCombiner.Interleaved

/-!
# The scalar fold rule

The scalar fold fixes the lowest lane bit to a challenge `r`: lane `u` of the folded word is
`(1 - r) f_{2u} + r f_{2u+1}`. On columns it is `Whir.restrictLow r`. On messages it is the
same map, since the lane bits are the lowest bits. The folded word stays in the code, so the
scalar fold needs no headroom: `growth` is zero.

A linear claim `⟨W, m⟩ = σ` splits over the two lanes. Write `W_a` for the weight with lowest
variable `a`, and `m_b` for the lane `b` of the message. Then `σ = ⟨W₀, m₀⟩ + ⟨W₁, m₁⟩`. The
folded claim is `⟨W_r, m_r⟩`, where `W_r = (1 - r) W₀ + r W₁` and `m_r = (1 - r) m₀ + r m₁`.
It is a quadratic in `r` with coefficients `a = ⟨W₀, m₀⟩`, `b = ⟨W₀, m₁⟩ + ⟨W₁, m₀⟩` and
`σ - a = ⟨W₁, m₁⟩`:
`(1 - r)² a + r (1 - r) b + r² (σ - a)`.
The round message is the pair `(a, b)`, the two free coefficients of a Sum-check round
polynomial of degree two.

The mutual correlated agreement of the scalar fold is the one of ACFY24 for the interleaved
Reed–Solomon code: at loss zero, if the folded word agrees with a degree-`d` polynomial tuple on
`A` positions, then both lane tuples agree with polynomial tuples on those positions.

## Main definitions

* `Whir.scalarFoldValue`: the claim value after a scalar fold.
* `Whir.IsInterleavedScalarExceptional`: an exceptional challenge of the interleaved scalar
  combiner, in the style of the affine combiner's exceptional predicate.
* `Whir.interleavedScalarMcaError`: the worst-case probability of an exceptional scalar challenge.
* `Whir.scalar`: the scalar fold rule.

## Main statements

* `Whir.scalar_complete`: the completeness identity, with headroom and claims.
* `Whir.scalar_claimRootBound`: the claim-root bound at degree two.
* `Whir.scalar_mcaBound`: the mutual-correlated-agreement bound with the scalar error.
* `Whir.scalar_exceptionalSound`: soundness of the non-exceptional challenges, with loss zero.
* `Whir.scalar_lawful`: the laws together.
* `Whir.interleavedScalarMcaError_one`: one row is the scalar error of the affine combiner module.

## References

* [Arnon, G., Chiesa, A., Fenzi, G., and Yogev, E., *WHIR: Reed–Solomon Proximity Testing
    with Super-Fast Verification*][ACFY24]
* [Chiesa, A., Weissenberg, G., Yogev, E., and Zheng, K. Z.,
    *Affine combiners for Reed–Solomon proximity gaps*][CWYZ26]
-/

@[expose] public section

namespace Whir

open scoped BigOperators ENNReal
open Finset Polynomial ReedSolomon

universe u

variable {F : Type u} [Field F] {ι : Type*} {c : ℕ}

/-- The claim value after a scalar fold by `r`, from the claim value `σ` and the round message
`(a, b)`: `(1 - r)² a + r (1 - r) b + r² (σ - a)`. -/
def scalarFoldValue (σ r a b : F) : F :=
  (1 - r) ^ 2 * a + r * (1 - r) * b + r ^ 2 * (σ - a)

/-- The challenge `α` is exceptional for the interleaved scalar combiner at loss `s` because of
`P`.

Every row of `P` has degree at most `d`, and at least `A` positions are shared agreements with
the rows `f r + α g r`. Consider witness tuples `F₀`, `G₀` of degree at most `d` with
`P r = F₀ r + α G₀ r` in every row. No such tuples lose at most `s` shared agreements. -/
def IsInterleavedScalarExceptional [DecidableEq F] [Fintype ι] {t : ℕ} (domain : ι ↪ F)
    (f g : Fin t → ι → F) (d A s : ℕ) (α : F) (P : Fin t → F[X]) : Prop :=
  (∀ r, (P r).degree ≤ d) ∧ A ≤ #(interleavedAgreementSet domain f g α 0 P) ∧
    ∀ F₀ G₀ : Fin t → F[X], (∀ r, (F₀ r).degree ≤ d) → (∀ r, (G₀ r).degree ≤ d) →
      ¬ IsInterleavedLossWitness domain f g s α 0 P F₀ G₀

open Classical in
/-- The worst-case probability, over row tuples `(f, g)`, that a uniform scalar challenge has an
exceptional tuple, at `t` rows, output degree `d`, threshold `A` and loss `s`. -/
noncomputable def interleavedScalarMcaError [Fintype F] [DecidableEq F] [Fintype ι]
    (domain : ι ↪ F) (t d A s : ℕ) : ℝ≥0∞ :=
  ⨆ w : (Fin t → ι → F) × (Fin t → ι → F),
    ENNReal.ofReal
      ((#{α : F | ∃ P, IsInterleavedScalarExceptional domain w.1 w.2 d A s α P} : ℝ) /
        (Fintype.card F : ℝ))

/-- One row is the scalar combiner of the affine combiner module. -/
theorem interleavedScalarMcaError_one [Fintype F] [DecidableEq F] [Fintype ι]
    (domain : ι ↪ F) (d A s : ℕ) :
    interleavedScalarMcaError domain 1 d A s = scalarMcaError domain d A s := by
  sorry

/-- The scalar fold rule. The challenge is `r : F`, the round message is the pair `(a, b)` of
`scalarFoldValue`, and there is no pre-challenge. The fold pairs lane `2 u` with lane `2 u + 1`
and its exceptional challenges are those of the interleaved scalar combiner on the rows
`f_{2u}` and `f_{2u+1} - f_{2u}`, at loss zero. -/
def scalar (F : Type u) [Field F] [Fintype F] [DecidableEq F] (ι : Type*) [Fintype ι] (c : ℕ) :
    FoldRule F ι c where
  PreChal := PUnit
  Chal := F
  Msg := F × F
  foldColumn := fun _ r _ col => restrictLow r col
  foldMessage := fun _ r m => restrictLow r m
  honestMsg := fun _ W m => (sliceInner W 0 0 m, sliceInner W 0 1 m + sliceInner W 1 0 m)
  updateClaim := fun _ r msg cl =>
    ⟨cl.weight.restrictLow r, scalarFoldValue cl.value r msg.1 msg.2⟩
  claimDegree := 2
  growth := 0
  loss := 0
  exceptional := fun dom d A f ch =>
    ∃ P, IsInterleavedScalarExceptional dom (Fin.evens f)
      (fun u i => Fin.odds f u i - Fin.evens f u i) d A 0 ch.2 P

variable [Fintype F] [DecidableEq F] [Fintype ι]

/-- Completeness of the scalar fold: columns of the honest level word fold to the level word of the
folded message, the lanes stay below the same bound, and the honest claim update holds on the
folded message. The first part is
`LaneCode.foldColumn_levelWord` for one lane bit. -/
theorem scalar_complete (E : ProductEncoding F c ι) (j : ℕ) :
    (scalar F ι c).Complete E j := by
  sorry

/-- The claim-root bound of the scalar fold: a false claim, or a dishonest round message, survives
a uniform challenge with probability at most `2 / |F|`. -/
theorem scalar_claimRootBound (j : ℕ) : (scalar F ι c).ClaimRootBound j := by
  sorry

/-- The mutual-correlated-agreement bound of the scalar fold, with the error of the interleaved
scalar combiner at `2 ^ j` rows and loss zero. Any proved bound on that error gives a bound on the
fold through `FoldRule.McaBound.mono`. -/
theorem scalar_mcaBound (dom : ι ↪ F) (j d A : ℕ) :
    (scalar F ι c).McaBound dom j d A (interleavedScalarMcaError dom (2 ^ j) d A 0) := by
  sorry

/-- Soundness of the non-exceptional challenges of the scalar fold, with loss zero: a tuple close
to the folded word is the fold of a lane tuple that agrees with the received word on the same
positions. -/
theorem scalar_exceptionalSound (dom : ι ↪ F) (j d A : ℕ) :
    (scalar F ι c).ExceptionalSound dom j d A := by
  sorry

/-- The laws of the scalar fold. -/
theorem scalar_lawful (E : ProductEncoding F c ι) :
    (scalar F ι c).Lawful E (fun j d A => interleavedScalarMcaError E.dom (2 ^ j) d A 0) :=
  ⟨scalar_complete E, scalar_claimRootBound, fun j d A => scalar_mcaBound E.dom j d A,
    fun j d A => scalar_exceptionalSound E.dom j d A⟩

end Whir
