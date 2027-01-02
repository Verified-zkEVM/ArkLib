/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen
-/
import ArkLib.ProofSystem.Binius.BinaryBasefold.LiftedMultiOpening.Completeness
import ArkLib.ProofSystem.Binius.BinaryBasefold.LiftedMultiOpening.Soundness
import ArkLib.Interactive.Choreo.Draw
import CompPoly.Fields.Binary.Tower.Fast

/-!
# Executable tests for domain-agnostic RS lifting and generic lifted multi-opening

Exercises `ArkLib.Data.CodingTheory.ReedSolomon.Lift` and
`Binius.BinaryBasefold.LiftedMultiOpening` over `GF(2^8)` (CompPoly's `BT8`, basis `β_k = 2^k`):

1. **Standard axioms only:** `#guard_msgs` `#print axioms` pins on
   `ReedSolomon.exists_eq_comp_of_symmetry_close`,
   `liftedMultiOpening_completeness`, `liftedMultiOpening_rbrKnowledgeSoundness`,
   `liftedMultiOpening_rbrSoundness`, `liftedMultiOpening_nonAdaptiveKnowledgeSoundness`,
   `closeToLocalOracle_of_closeToMultiOracle`, and `prob_maskStepBadEvent_le`.
2. **Unmasked heterogeneous lifted schedule** (`3` committed oracles with mixed lift factors
   `Δ ∈ {0, 1, 2}` and later lanes, `widths = [2, 1]`, `logTerm = 1`, `2` Horner-batched
   relations): verifies honest acceptance, false-claim rejection, and lifted-oracle corruption
   rejection.
3. **Masked lifted schedule** (`3` committed oracles mixing `1`-bit masked and unmasked lifted
   oracles, `2` Horner-batched relations): verifies honest acceptance, false-claim rejection, and
   corruption of a mask lane.

## Main definitions

* `Binius.BinaryBasefold.LiftedMultiOpeningTest.liftedAccepts`: runs the honest prover against
  the verifier of `liftedMultiOpeningProtocol` on deterministic coins.

## References

* [Diamond, B. E., and Posen, J., *Polylogarithmic Proofs for Multilinears over Binary
  Towers*][DP24], Section 4.

Parts of this file were produced with Antigravity, Claude, and Codex.
-/

/--
info: 'ReedSolomon.exists_eq_comp_of_symmetry_close' depends on axioms: [propext, Classical.choice,
Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ReedSolomon.exists_eq_comp_of_symmetry_close

/--
info: 'Binius.BinaryBasefold.LiftedMultiOpening.liftedMultiOpening_completeness' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Binius.BinaryBasefold.LiftedMultiOpening.liftedMultiOpening_completeness

/--
info: 'Binius.BinaryBasefold.LiftedMultiOpening.liftedMultiOpening_rbrKnowledgeSoundness' depends
on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Binius.BinaryBasefold.LiftedMultiOpening.liftedMultiOpening_rbrKnowledgeSoundness

/--
info: 'Binius.BinaryBasefold.LiftedMultiOpening.liftedMultiOpening_rbrSoundness' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Binius.BinaryBasefold.LiftedMultiOpening.liftedMultiOpening_rbrSoundness

/--
info: 'Binius.BinaryBasefold.LiftedMultiOpening.liftedMultiOpening_nonAdaptiveKnowledgeSoundness'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  Binius.BinaryBasefold.LiftedMultiOpening.liftedMultiOpening_nonAdaptiveKnowledgeSoundness

/--
info: 'Binius.BinaryBasefold.LiftedMultiOpening.closeToLocalOracle_of_closeToMultiOracle' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Binius.BinaryBasefold.LiftedMultiOpening.closeToLocalOracle_of_closeToMultiOracle

/--
info: 'Binius.BinaryBasefold.LiftedMultiOpening.prob_maskStepBadEvent_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Binius.BinaryBasefold.LiftedMultiOpening.prob_maskStepBadEvent_le

namespace Binius.BinaryBasefold.LiftedMultiOpeningTest

open CPoly Interactive Interactive.Choreo OracleComp OracleSpec
open Binius.BinaryBasefold Binius.BinaryBasefold.Scheduled
open Binius.BinaryBasefold.LiftedMultiOpening
open ConcreteBinaryTower.Fast

/-- The test field `GF(2^8)`, CompPoly's packed binary tower field at level `3`. -/
abbrev L := BT8

/-- Bijection between `Fin 256` and `BT8` by bit patterns. -/
def bt8Equiv : Fin 256 ≃ L where
  toFun i := ofNat 3 i
  invFun x := ⟨x.toNat, x.isLt⟩
  left_inv i := by
    apply Fin.ext
    simp only [ofNat, FastBT.toNat, UInt64.toNat_ofNat']
    omega
  right_inv x := by
    obtain ⟨v, h⟩ := x
    simp only [ofNat, FastBT.toNat, FastBT.mk.injEq]
    rw [Nat.mod_eq_of_lt h, UInt64.ofNat_toNat]

/-- Uniform sampler on `BT8`. -/
instance : SampleableType L := SampleableType.ofEquiv bt8Equiv

/-- Element of `BT8` with bit pattern `n`. -/
abbrev el (n : ℕ) : L := ofNat 3 n

/-- Standard `F₂`-basis `β_k = 2^k` of `BT8`, with `β₀ = 1`. -/
def β : ℕ → L := fun k => el (2 ^ k)

/-- Deterministic coins for executable runs. -/
def coins : QueryImpl unifSpec (StateM ℕ) where
  toFun n := modifyGet fun j => (⟨(37 * j + 11) % (n + 1), Nat.mod_lt _ n.succ_pos⟩, j + 1)

/-- Uniform challenge sampler for `liftedMultiOpeningProtocolSpec L cfg` on deterministic coins. -/
def liftedChallenges (cfg : LiftedSchedule) :
    QueryImpl (challengeSpec oracleRoles (liftedMultiOpeningProtocolSpec L cfg)) (StateM ℕ) where
  toFun c := simulateQ coins (Choreo.uniformDraw (liftedMultiOpeningProtocolSpec L cfg) c)

/-- Construct a deterministic honest `LiftedWitness` matching `cfg`'s mask layout. -/
def sampleWitness (cfg : LiftedSchedule) : LiftedWitness L cfg where
  message i x := el (3 + 7 * i.val + 11 * x.val + x.val ^ 2)
  mask i :=
    if cfg.oracles[i].logEarlyBatchSize == 1 then
      some fun x => el (5 + 13 * i.val + 17 * x.val)
    else none

/-- Construct a deterministic honest `LiftedRelation` holding on `w`. -/
def sampleRelation (cfg : LiftedSchedule) (w : LiftedWitness L cfg) (seed : ℕ) :
    LiftedRelation L cfg :=
  let tr : (i : Fin cfg.oracles.length) → LocalTable L cfg i :=
    fun i x => el (seed + 19 * i.val + 23 * x.val)
  { transparent := tr
    claim := ∑ i : Fin cfg.oracles.length, ∑ x, w.message i x * tr i x }

/-- Run the honest prover against the verifier of `liftedMultiOpeningProtocol` on deterministic
coins. -/
def liftedAccepts (cfg : LiftedSchedule) (relations : List (LiftedRelation L cfg))
    (data : (multiOracleBundle L cfg).Data) (w : LiftedWitness L cfg) : Bool :=
  let script := liftedMultiOpeningProtocol β cfg
  ((simulateQ (coins + liftedChallenges cfg)
    ((Choreo.oracleVerifier script).run relations data
      ((Choreo.oracleProver script) relations (encodeMultiOracle β cfg w) w))).run' 0).2.2.isSome

-- Unmasked heterogeneous lifted schedule: 3 committed oracles with mixed lift factors
-- Δ ∈ {0, 1, 2} and later lanes, 2 Horner-batched relations (`logDomain = 5 < 8`):
-- opening profile holds, honest accepts, false claim rejects, corrupted lifted oracle rejects.
/-- info: (true, true, true, true) -/
#guard_msgs in
#eval
  let cfg : LiftedSchedule :=
    { oracles := [⟨0, 0, 1⟩, ⟨1, 0, 0⟩, ⟨2, 0, 0⟩]
      widths := [2, 1]
      logTerm := 1
      logInvRate := 1
      queryCount := 2 }
  let w := sampleWitness cfg
  let r0 := sampleRelation cfg w 1
  let r1 := sampleRelation cfg w 9
  let rels := [r0, r1]
  let badRels := [r0, { r1 with claim := r1.claim + 1 }]
  let data := encodeMultiOracle β cfg w
  let badData : (multiOracleBundle L cfg).Data :=
    fun i y u => if i.val == 1 then data i y u + 1 else data i y u
  (cfg.hasOpeningProfile,
   liftedAccepts cfg rels data w,
   !liftedAccepts cfg badRels data w,
   !liftedAccepts cfg rels badData w)

-- Masked lifted schedule: 3 committed oracles mixing 1-bit masked (Δ = 0, Δ = 1) and unmasked
-- lifted (Δ = 2) oracles, 2 Horner-batched relations (`logDomain = 5 < 8`):
-- opening profile holds, masked mode active, honest accepts, false claim rejects,
-- corrupting the 1-bit mask lane (lane 1) of oracle 0 rejects.
/-- info: (true, true, true, true, true) -/
#guard_msgs in
#eval
  let cfg : LiftedSchedule :=
    { oracles := [⟨0, 1, 0⟩, ⟨1, 1, 0⟩, ⟨2, 0, 0⟩]
      widths := [2, 1]
      logTerm := 1
      logInvRate := 1
      queryCount := 2 }
  let w := sampleWitness cfg
  let r0 := sampleRelation cfg w 2
  let r1 := sampleRelation cfg w 11
  let rels := [r0, r1]
  let badRels := [{ r0 with claim := r0.claim + 1 }, r1]
  let data := encodeMultiOracle β cfg w
  let badMask : (multiOracleBundle L cfg).Data :=
    fun i y u => if i.val == 0 && u.val == 1 then data i y u + 1 else data i y u
  (cfg.hasOpeningProfile,
   cfg.isMasked,
   liftedAccepts cfg rels data w,
   !liftedAccepts cfg badRels data w,
   !liftedAccepts cfg rels badMask w)

end Binius.BinaryBasefold.LiftedMultiOpeningTest
