/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
import ArkLib.ProofSystem.Whir.BatchSchedule
import ArkLib.ProofSystem.Whir.OutOfDomainSample
import ArkLib.ProofSystem.Whir.PositionSampler
import ArkLib.Data.Polynomial.FrobeniusMap
import ArkLibTest.ProofSystem.Whir.EvaluableCode
import Mathlib.Algebra.Field.ZMod

/-!
# Tests for out-of-domain samples, position samplers and batching schedules

These tests cover `ArkLib.ProofSystem.Whir.OutOfDomainSample`,
`ArkLib.ProofSystem.Whir.PositionSampler` and `ArkLib.ProofSystem.Whir.BatchSchedule` over
`ZMod 17`. The file contains four kinds of check.

* **Value checks** evaluate the executable parameters: out-of-domain sample weights and
  evaluators, sampled positions, and batching coefficients.
* **Event counts** count the challenges in the event that a bound covers, for example the
  challenges at which two messages collide or all positions miss. Some counts meet the bound
  exactly, and none exceeds it.
* **Bound applications** apply a bound structure (`OutOfDomainSample.CollisionBound`,
  `PositionSampler.MissBound` or `BatchSchedule.IsZeroEvading`) to a concrete instance, to check
  that the stated bound holds on that input.
* **Axiom checks** print the axioms of the main theorems, which must be among `propext`,
  `Classical.choice` and `Quot.sound`.

## References

* `ArkLib.ProofSystem.Whir.OutOfDomainSample`
* `ArkLib.ProofSystem.Whir.PositionSampler`
* `ArkLib.ProofSystem.Whir.BatchSchedule`
-/

namespace WhirSamplingAndBatchingTest

open Whir Finset

private instance : Fact (Nat.Prime 17) := ⟨by decide⟩

open WhirTest (F dom msg)

/-- `msg` plus `X ^ 3`: the difference has the single root `0`. -/
def msgCubic : Fin (2 ^ 2) → F := ![3, 1, 4, 2]

/-- `msg` plus `X ^ 2 - 1`: the difference has the two roots `1` and `-1`. -/
def msgQuad : Fin (2 ^ 2) → F := ![2, 1, 5, 1]

/-! ## Out-of-domain samples -/

/-- The univariate out-of-domain sample of `monomial`. -/
def monoSample : OutOfDomainSample F 2 F Unit := OutOfDomainSample.monomial dom 2

/-- The univariate out-of-domain sample of `powMultilinear`. -/
def lagSample : OutOfDomainSample F 2 F Unit := OutOfDomainSample.powMultilinear dom 2

/-- The multilinear out-of-domain sample. -/
def mlSample : OutOfDomainSample F 2 (Fin 2 → F) Unit := OutOfDomainSample.eq F 2

/-- The number of challenges at which `m` and `m'` agree on the sample `P`. -/
def collisions {Chal Idx : Type} [Fintype Chal] [Fintype Idx] (P : OutOfDomainSample F 2 Chal Idx)
    (m m' : Fin (2 ^ 2) → F) : ℕ :=
  (univ.filter fun z : Chal => AgreeOnWeights (P.weights z) m m').card

-- The weight of `monomial` at `y = 3` is `(1, 3, 9, 27) = (1, 3, 9, 10)`, and its inner
-- product with `msg` is `3 + 3 + 36 + 10 = 52 = 1`.
/-- info: ([1, 3, 9, 10], 1, 1) -/
#guard_msgs in
#eval (List.ofFn (monoSample.weights 3 ()).table, (monoSample.weights 3 ()).inner msg,
  (ProductEncoding.monomial dom 2).evalAt msg 3)

-- The weight of `powMultilinear` at `y = 3` is the table of `(1 - y)(1 - y ^ 2)`, `y (1 - y ^ 2)`,
-- `(1 - y) y ^ 2`, `y ^ 3`, which is `(16, 10, 16, 10)`. Its evaluator at `(1, 0)` is
-- `y (1 - y ^ 2) = 10`, the entry at index `1`.
/-- info: ([16, 10, 16, 10], 10) -/
#guard_msgs in
#eval (List.ofFn (lagSample.weights 3 ()).table, (lagSample.weights 3 ()).eval ![1, 0])

-- At 3 the two novel basis factors are 3 and 3 * (3 - 1) / 2 = 3.
/-- info: ([1, 3, 3, 9], 10) -/
#guard_msgs in
#eval
  let P := OutOfDomainSample.novelBasis dom 2 WhirTest.β WhirTest.hβ
  (List.ofFn (P.weights 3 ()).table, (P.weights 3 ()).inner msg)

-- The equality weight at `(2, 5)` has the evaluator `eqKernel (2, 5) (1, 0) = 2 * (-4) = 9`.
/-- info: 9 -/
#guard_msgs in
#eval (mlSample.weights ![2, 5] ()).eval ![1, 0]

-- `msg` and `msgCubic` differ by `X ^ 3`, which vanishes only at `0`: one collision, and the pair
-- bound is `2 ^ 2 - 1 = 3`.
/-- info: (1, 3) -/
#guard_msgs in
#eval (collisions monoSample msg msgCubic, monoSample.maxCollisions)

-- `msg` and `msgQuad` differ by `X ^ 2 - 1`, which vanishes at `1` and `-1`.
/-- info: 2 -/
#guard_msgs in
#eval collisions monoSample msg msgQuad

-- A pair one below the multilinear sample bound: the difference `X₀ X₁` of `msg` and
-- `msgCubic` vanishes on `17 + 17 - 1 = 33` of the `289` points, and the bound is
-- `2 * 17 = 34`.
/-- info: (33, 34) -/
#guard_msgs in
#eval (collisions mlSample msg msgCubic, mlSample.maxCollisions)

-- A block of two samples: a pair collides only when both challenges are roots, so the count is
-- the square of the single count.
/-- info: (4, 9) -/
#guard_msgs in
#eval (collisions (monoSample.block 2) msg msgQuad, (monoSample.block 2).maxCollisions)

-- The collision error for a list of `3` messages: `choose 3 2 * 3 / 17`.
/-- info: 9 / 17 -/
#guard_msgs in
#eval monoSample.collisionProbBound 3

/-- The pair bound of the univariate sample, as a statement about its collision bound. -/
example : ∀ m m' : Fin (2 ^ 2) → F, m ≠ m' →
    (univ.filter fun z : F => AgreeOnWeights (monoSample.weights z) m m').card ≤ 3 :=
  (OutOfDomainSample.monomial_collisionBound dom 2).pair_le

/-- The power-curve multilinear sample has at most three collisions for this pair. -/
example : collisions lagSample msg msgCubic ≤ 3 :=
  (OutOfDomainSample.powMultilinear_collisionBound dom 2).pair_le msg msgCubic (by decide)

/-- The novel basis sample has at most three collisions for the same pair. -/
example :
    collisions (OutOfDomainSample.novelBasis dom 2 WhirTest.β WhirTest.hβ) msg msgCubic ≤ 3 :=
  (OutOfDomainSample.novelBasis_collisionBound dom 2 WhirTest.β WhirTest.hβ).pair_le
    msg msgCubic (by decide)

/-- At most nine pairs of challenges make both monomial samples collide. -/
example : collisions (monoSample.block 2) msg msgQuad ≤ 9 :=
  (OutOfDomainSample.block_collisionBound (OutOfDomainSample.monomial_collisionBound dom 2)
    2).pair_le msg msgQuad (by decide)

/-- The list collision bound of the multilinear sample, for a list of two messages. -/
example : (univ.filter fun z : Fin 2 → F => ∃ m ∈ ({msg, msgCubic} : Finset _),
    ∃ m' ∈ ({msg, msgCubic} : Finset _), m ≠ m' ∧ AgreeOnWeights (mlSample.weights z) m m').card ≤
      Nat.choose 2 2 * (2 * 17 ^ 1) :=
  (OutOfDomainSample.eq_collisionBound 2).collision_le _

/-! ## Position samplers -/

/-- The sampled positions of one challenge, as a sorted list. -/
def positions {ι C : Type} [LinearOrder ι] (S : PositionSampler ι C) (c : C) : List ι :=
  (S.sample c).sort (· ≤ ·)

-- One challenge of each sampler on the domain `Fin 4`: the repeated query `1` is kept by `iid`
-- and removed by `dedup`.
/-- info: ([1, 1], [1], [0, 3], [0, 1, 2, 3]) -/
#guard_msgs in
#eval (positions (PositionSampler.iid (Fin 4) 2) ![1, 1],
  positions (PositionSampler.dedup (Fin 4) 2) ![1, 1],
  positions (PositionSampler.subset (Fin 4) 2)
    ⟨{0, 3}, by simp [mem_powersetCard]⟩,
  positions (PositionSampler.full (Fin 4)) ())

-- The miss counts for `good = {0, 1}` (`|good| = 2` of `4`): `iid` and `dedup` miss for `2 ^ 2`
-- of the `16` challenges, `subset` for `choose 2 2 = 1` of the `6`, and `full` never.
/-- info: (4, 4, 1, 0) -/
#guard_msgs in
#eval ((PositionSampler.iid (Fin 4) 2).missCount {0, 1},
  (PositionSampler.dedup (Fin 4) 2).missCount {0, 1},
  (PositionSampler.subset (Fin 4) 2).missCount {0, 1},
  (PositionSampler.full (Fin 4)).missCount {0, 1})

-- With three good positions, `iid` misses for `3 ^ 2 = 9` challenges and `subset` for
-- `choose 3 2 = 3`.
/-- info: (9, 3, 0) -/
#guard_msgs in
#eval ((PositionSampler.iid (Fin 4) 2).missCount {0, 1, 2},
  (PositionSampler.subset (Fin 4) 2).missCount {0, 1, 2},
  (PositionSampler.full (Fin 4)).missCount {0, 1, 2})

-- The empty subset always misses. A subset larger than the domain has no challenges.
/-- info: (1, 0) -/
#guard_msgs in
#eval ((PositionSampler.subset (Fin 0) 0).missCount ∅,
  (PositionSampler.subset (Fin 2) 3).missCount univ)

-- Only when `good` is the whole domain does the full sampler miss, with probability one.
/-- info: (1, 16) -/
#guard_msgs in
#eval ((PositionSampler.full (Fin 4)).missCount univ,
  (PositionSampler.iid (Fin 4) 2).missCount univ)

-- The miss bounds at `|good| = 2` and `3` of `4`: `(2 / 4) ^ 2 = 1 / 4`, `(3 / 4) ^ 2 = 9 / 16`,
-- and `0` for the full sampler.
/-- info: (1 / 4, 9 / 16, 0, 1) -/
#guard_msgs in
#eval ((PositionSampler.iid (Fin 4) 2).miss 2, (PositionSampler.subset (Fin 4) 2).miss 3,
  (PositionSampler.full (Fin 4)).miss 3, (PositionSampler.full (Fin 4)).miss 4)

/-- The miss bound of `iid` for `good = {0, 1}`. -/
example : (((PositionSampler.iid (Fin 4) 2).missCount {0, 1} : ℕ) : ℚ) /
    Fintype.card (Fin 2 → Fin 4) ≤ (PositionSampler.iid (Fin 4) 2).miss 2 :=
  (PositionSampler.iid_missBound 2).miss_le {0, 1}

/-- Deduplication keeps the original two draws as the challenge. -/
example : ((PositionSampler.dedup (Fin 4) 2).missCount {0, 1} : ℚ) /
    Fintype.card (Fin 2 → Fin 4) ≤ (PositionSampler.dedup (Fin 4) 2).miss 2 :=
  (PositionSampler.dedup_missBound 2).miss_le {0, 1}

/-- The subset sampler draws from the six two-element subsets of four positions. -/
example : ((PositionSampler.subset (Fin 4) 2).missCount {0, 1} : ℚ) /
    Fintype.card (powersetCard 2 (univ : Finset (Fin 4)) : Finset (Finset (Fin 4))) ≤
      (PositionSampler.subset (Fin 4) 2).miss 2 :=
  (PositionSampler.subset_missBound 2).miss_le {0, 1}

/-- Full enumeration has one challenge and cannot miss when only two positions are good. -/
example : ((PositionSampler.full (Fin 4)).missCount {0, 1} : ℚ) /
    Fintype.card Unit ≤ (PositionSampler.full (Fin 4)).miss 2 :=
  (PositionSampler.full_missBound).miss_le {0, 1}

/-! ## Batching schedules -/

/-- The powers of one challenge, for three claims. -/
def powerB : BatchSchedule F F 3 := BatchSchedule.power F 3

/-- Independent coefficients, for two claims. -/
def indepB : BatchSchedule F (Fin 2 → F) 2 := BatchSchedule.independent F 2

/-- The equality tensor on the cube `{0, 1} ^ 2`. -/
def tensorB : BatchSchedule F (Fin 2 → F) (2 ^ 2) := BatchSchedule.eqTensor F 2

-- Coefficients: the powers `(1, 2, 4)` of the seed `2`, the seed `(5, 6)` itself, and the
-- equality tensor at `(1, 0)`, which is the indicator of the point `(1, 0)` (index `1`).
/-- info: ([1, 2, 4], [5, 6], [0, 1, 0, 0]) -/
#guard_msgs in
#eval (List.ofFn (powerB.coeffs 2), List.ofFn (indepB.coeffs ![5, 6]),
  List.ofFn (tensorB.coeffs ![1, 0]))

-- The nonzero error `(-1, 0, 1)` makes `ρ ^ 2 - 1` vanish at the two seeds `±1`, which meets the
-- bound `t - 1 = 2`. The error `(1, 1, 1)` has `ρ ^ 2 + ρ + 1` with no root modulo `17`.
/-- info: (2, 2, 0) -/
#guard_msgs in
#eval (powerB.evasionCount ![16, 0, 1], powerB.evasionBound, powerB.evasionCount ![1, 1, 1])

-- Independent coefficients: `ρ₀ + ρ₁ = 0` has `17` solutions, the bound `17 ^ (2 - 1)`.
/-- info: (17, 17) -/
#guard_msgs in
#eval (indepB.evasionCount ![1, 1], indepB.evasionBound)

-- The equality tensor: the error `(0, 0, 0, 1)` has the value `τ₀ τ₁`, which vanishes at
-- `33` of the `289` seeds, below the bound `2 * 17 = 34`.
/-- info: (33, 34) -/
#guard_msgs in
#eval (tensorB.evasionCount ![0, 0, 0, 1], tensorB.evasionBound)

-- The errors as fractions of the seed space: `2 / 17`, `17 / 289 = 1 / 17`, `34 / 289 = 2 / 17`.
/-- info: (2 / 17, 1 / 17, 2 / 17) -/
#guard_msgs in
#eval (powerB.evasionProbBound, indepB.evasionProbBound, tensorB.evasionProbBound)

/-- The zero-evading property of the powers schedule on a reachable nonzero error vector. -/
example (v : Fin 3 → F) (hv : v ≠ 0) : powerB.evasionCount v ≤ 2 :=
  (BatchSchedule.power_isZeroEvading 3).zero_evasion v trivial hv

/-- At most 17 independent coefficient pairs cancel the error vector `(1, 1)`. -/
example : indepB.evasionCount ![1, 1] ≤ 17 :=
  (BatchSchedule.independent_isZeroEvading 2).zero_evasion _ trivial (by decide)

/-- The zero-evading property of the equality tensor on a reachable nonzero error vector. -/
example (v : Fin (2 ^ 2) → F) (hv : v ≠ 0) : tensorB.evasionCount v ≤ 2 * 17 ^ 1 :=
  (BatchSchedule.eqTensor_isZeroEvading 2).zero_evasion v trivial hv

end WhirSamplingAndBatchingTest

/-! ## Axiom checks -/

/--
info: 'Whir.OutOfDomainSample.CollisionBound.collision_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Whir.OutOfDomainSample.CollisionBound.collision_le

/--
info: 'Whir.OutOfDomainSample.CollisionBound.collision_prob_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Whir.OutOfDomainSample.CollisionBound.collision_prob_le

/--
info: 'Whir.ProductEncoding.card_evalAt_agree_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Whir.ProductEncoding.card_evalAt_agree_le

/--
info: 'Whir.OutOfDomainSample.ofProductEncoding_collisionBound' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Whir.OutOfDomainSample.ofProductEncoding_collisionBound

/--
info: 'Whir.OutOfDomainSample.monomial_collisionBound' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Whir.OutOfDomainSample.monomial_collisionBound

/--
info: 'Whir.OutOfDomainSample.powMultilinear_collisionBound' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Whir.OutOfDomainSample.powMultilinear_collisionBound

/--
info: 'Whir.OutOfDomainSample.novelBasis_collisionBound' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Whir.OutOfDomainSample.novelBasis_collisionBound

/--
info: 'Whir.OutOfDomainSample.eq_collisionBound' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Whir.OutOfDomainSample.eq_collisionBound

/--
info: 'Whir.OutOfDomainSample.block_collisionBound' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Whir.OutOfDomainSample.block_collisionBound

/--
info: 'Whir.PositionSampler.card_miss_exists_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Whir.PositionSampler.card_miss_exists_le

/--
info: 'Whir.PositionSampler.iid_missBound' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Whir.PositionSampler.iid_missBound

/--
info: 'Whir.PositionSampler.iid_miss_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Whir.PositionSampler.iid_miss_le

/--
info: 'Whir.PositionSampler.dedup_missBound' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Whir.PositionSampler.dedup_missBound

/--
info: 'Whir.PositionSampler.dedup_miss_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Whir.PositionSampler.dedup_miss_le

/--
info: 'Whir.PositionSampler.subset_missBound' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Whir.PositionSampler.subset_missBound

/--
info: 'Whir.PositionSampler.subset_miss_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Whir.PositionSampler.subset_miss_le

/--
info: 'Whir.PositionSampler.full_missBound' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Whir.PositionSampler.full_missBound

/--
info: 'Whir.PositionSampler.full_miss_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Whir.PositionSampler.full_miss_le

/--
info: 'Whir.PositionSampler.full_miss_eq_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Whir.PositionSampler.full_miss_eq_zero

/--
info: 'Whir.BatchSchedule.IsZeroEvading.evasion_prob_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Whir.BatchSchedule.IsZeroEvading.evasion_prob_le

/--
info: 'Whir.BatchSchedule.power_isZeroEvading' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Whir.BatchSchedule.power_isZeroEvading

/--
info: 'Whir.BatchSchedule.power_evasionProbBound' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Whir.BatchSchedule.power_evasionProbBound

/--
info: 'Whir.BatchSchedule.power_coeffs_eq_generator' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Whir.BatchSchedule.power_coeffs_eq_generator

/--
info: 'Whir.BatchSchedule.independent_isZeroEvading' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Whir.BatchSchedule.independent_isZeroEvading

/--
info: 'FrobeniusMap.card_linear_zero_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FrobeniusMap.card_linear_zero_le

/--
info: 'Whir.BatchSchedule.independent_evasionProbBound_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Whir.BatchSchedule.independent_evasionProbBound_le

/--
info: 'Whir.BatchSchedule.eqTensor_isZeroEvading' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Whir.BatchSchedule.eqTensor_isZeroEvading

/--
info: 'Whir.BatchSchedule.eqTensor_evasionProbBound_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Whir.BatchSchedule.eqTensor_evasionProbBound_le
