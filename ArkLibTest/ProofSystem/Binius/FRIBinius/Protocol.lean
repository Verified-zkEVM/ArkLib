/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen
-/
import ArkLib.ProofSystem.Binius.FRIBinius.Protocol
import ArkLib.Interactive.Choreo.Draw
import CompPoly.Fields.Binary.Tower.Fast
import Mathlib.Algebra.Algebra.ZMod
import Mathlib.Algebra.Field.ZMod

/-!
# Executable tests for general-multiplier Binary Basefold and native unrolled FRI-Binius

Exercises `Binius.BinaryBasefold.basefoldTable` and `Binius.FRIBinius.Protocol.fribiniusScript`
([DP24], Constructions 4.12 and 5.1) over `GF(2^8)` (CompPoly's `BT8`, `κ = 3` over `ZMod 2`):

1. **Standard axioms only:** `#guard_msgs` `#print axioms` pins on `basefoldTable_completeness`,
   `basefoldTable_rbrKnowledgeSoundness`, `fribinius_completeness`,
   `fribinius_rbrKnowledgeSoundness`, and `sum_challengeNodesOn_fribiniusKnowledgeError_le`.
2. **General-multiplier Binary Basefold (`basefoldTable`):** runs on a non-`eqTable` multiplier
   table `A`, checking honest acceptance and rejection of false claims and corrupted initial
   oracles.
3. **Native unrolled FRI-Binius (`fribiniusScript`):** runs both a full-cube DP24 Construction 5.1
   claim (`nPack = 4, s = 0`) and a truncated-prefix + surplus claim (`nPack = 3, s = 1`) over
   `BT8` with `ϑ = 1`, `k = 1`, `R = 1`, `γ = 2`, checking honest acceptance and rejection of
   false claims and corrupted commitments.

## Main definitions

* `Binius.FRIBinius.ProtocolTest.bt8Basis`: computable `ZMod 2`-basis of `BT8` (`κ = 3`).
* `Binius.FRIBinius.ProtocolTest.fribiniusAccepts`: runs the honest prover against the verifier
  of `fribiniusScript` on deterministic coins.

## References

* [Diamond, B. E., and Posen, J., *Polylogarithmic Proofs for Multilinears over Binary
  Towers*][DP24], Constructions 3.1, 4.12, and 5.1.

Parts of this file were produced with Antigravity, Claude, and Codex.
-/

/--
info: 'Binius.BinaryBasefold.basefoldTable_completeness' depends on axioms: [propext,
Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Binius.BinaryBasefold.basefoldTable_completeness

/--
info: 'Binius.BinaryBasefold.basefoldTable_rbrKnowledgeSoundness' depends on axioms: [propext,
Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Binius.BinaryBasefold.basefoldTable_rbrKnowledgeSoundness

/--
info: 'Binius.FRIBinius.Protocol.fribinius_completeness' depends on axioms: [propext,
Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Binius.FRIBinius.Protocol.fribinius_completeness

/--
info: 'Binius.FRIBinius.Protocol.fribinius_rbrKnowledgeSoundness' depends on axioms: [propext,
Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Binius.FRIBinius.Protocol.fribinius_rbrKnowledgeSoundness

/--
info: 'Binius.FRIBinius.Protocol.sum_challengeNodesOn_fribiniusKnowledgeError_le' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Binius.FRIBinius.Protocol.sum_challengeNodesOn_fribiniusKnowledgeError_le

namespace Binius.FRIBinius.ProtocolTest

open CPoly Interactive Interactive.Choreo Interaction OracleComp OracleSpec
open Binius.BinaryBasefold
open Binius.FRIBinius.Protocol
open RingSwitching.PrefixHead
open ConcreteBinaryTower.Fast
open Sumcheck (Input)
open Fri (historySlot)

/-! ### `GF(2^8)` field and computable `ZMod 2`-basis (`κ = 3`) -/

/-- The test field `GF(2^8)`, CompPoly's packed binary tower field at level `3`. -/
abbrev L := BT8

/-- Primality witness for `Field (ZMod 2)`. -/
instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

/-- Characteristic `2` of `BT8`. -/
instance : CharP L 2 := by
  refine ⟨fun n => ?_⟩
  have h2 : (2 : L) = 0 := by decide
  have h1 : (1 : L) ≠ 0 := by decide
  have hmod : (n : L) = ((n % 2 : ℕ) : L) := by
    conv_lhs => rw [← Nat.div_add_mod n 2]
    push_cast
    rw [h2, zero_mul, zero_add]
  rw [hmod, Nat.dvd_iff_mod_eq_zero]
  rcases Nat.mod_two_eq_zero_or_one n with h | h <;> simp [h, h1]

/-- `ZMod 2`-algebra structure on `BT8` via `CharP BT8 2`. -/
instance : Algebra (ZMod 2) L := ZMod.algebra L 2

/-- The elements of `GF(2^8)` as numbers below `256`, by bit patterns. -/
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

/-- Uniform sampler of `GF(2^8)` through `bt8Equiv`. -/
instance : SampleableType L := SampleableType.ofEquiv bt8Equiv

/-- The element of `GF(2^8)` with bit pattern `n`. -/
abbrev el (n : ℕ) : L := ofNat 3 n

/-- The `F₂`-basis `β_k = 2^k` of `GF(2^8)`, with `β₀ = 1`. -/
def β : ℕ → L := fun k => el (2 ^ k)

/-- Bit `i` of a `BT8` element as a `ZMod 2` coordinate. -/
def bt8Coord (x : L) (i : Fin 8) : ZMod 2 :=
  if x.toNat.testBit i.val then 1 else 0

/-- Standard bit-basis vector `2^j` in `BT8`. -/
def bt8BasisVec (j : Fin 8) : L := el (2 ^ j.val)

private theorem bt8_coord_zero (i : Fin 8) : bt8Coord 0 i = 0 := by
  fin_cases i <;> decide

private theorem bt8_coord_add (x y : L) (i : Fin 8) :
    bt8Coord (x + y) i = bt8Coord x i + bt8Coord y i := by
  have hx : x.toNat < 256 := x.isLt
  have hy : y.toNat < 256 := y.isLt
  have hxor : (x + y).toNat = x.toNat ^^^ y.toNat := by
    change (x.val ^^^ y.val).toNat = x.val.toNat ^^^ y.val.toNat
    simp
  simp only [bt8Coord, hxor, Nat.testBit_xor]
  cases x.toNat.testBit i.val <;> cases y.toNat.testBit i.val <;> decide

private theorem bt8_coord_smul (c : ZMod 2) (x : L) (i : Fin 8) :
    bt8Coord (algebraMap (ZMod 2) L c * x) i = c * bt8Coord x i := by
  fin_cases c
  · change bt8Coord (algebraMap (ZMod 2) L 0 * x) i = 0 * bt8Coord x i
    rw [_root_.map_zero, zero_mul, zero_mul, bt8_coord_zero]
  · change bt8Coord (algebraMap (ZMod 2) L 1 * x) i = 1 * bt8Coord x i
    rw [_root_.map_one, one_mul, one_mul]

private theorem bt8_coord_basis (i j : Fin 8) :
    bt8Coord (bt8BasisVec j) i = if i = j then 1 else 0 := by
  fin_cases i <;> fin_cases j <;> decide

private theorem bt8_reconstruct (x : L) :
    ∑ i : Fin 8, algebraMap (ZMod 2) L (bt8Coord x i) * bt8BasisVec i = x := by
  have hterm : ∀ i : Fin 8,
      algebraMap (ZMod 2) L (bt8Coord x i) * bt8BasisVec i =
        if x.toNat.testBit i.val then bt8BasisVec i else 0 := fun i => by
    unfold bt8Coord
    split_ifs <;> simp [_root_.map_zero, _root_.map_one]
  simp_rw [hterm]
  have hval : (∑ i : Fin 8, if x.toNat.testBit i.val then bt8BasisVec i else 0).val = x.val := by
    apply UInt64.eq_of_toBitVec_eq
    apply BitVec.eq_of_getLsbD_eq
    intro k
    have hx : x.toNat < 256 := x.isLt
    have hadd : ∀ a b : L, (a + b).val.toBitVec = a.val.toBitVec ^^^ b.val.toBitVec :=
      fun _ _ => rfl
    have hbit : ∀ (j : Fin 8),
        (if x.toNat.testBit j.val then bt8BasisVec j else 0).val.toBitVec.getLsbD k =
          (x.toNat.testBit j.val && decide (k = j.val)) := fun j => by
      cases h : x.toNat.testBit j.val
      · simp
      · simp only [Bool.true_and, ite_true]
        have hvec : (bt8BasisVec j).val.toBitVec.getLsbD k = (2 ^ j.val).testBit k := by
          fin_cases j <;> simp [bt8BasisVec, el, ofNat, BitVec.getLsbD]
        rw [hvec, Nat.testBit_two_pow]
        simp [eq_comm]
    have hxbit : x.val.toBitVec.getLsbD k = x.toNat.testBit k := by
      simp only [FastBT.toNat, UInt64.toNat, BitVec.getLsbD]
    simp only [Fin.sum_univ_eight, hadd, BitVec.getLsbD_xor, hbit, hxbit]
    by_cases hk : k < 8
    · interval_cases k <;> simp
    · have hge : 8 ≤ k := by omega
      have hpow : 256 ≤ 2 ^ k := by
        simpa using Nat.pow_le_pow_right (show 0 < 2 by omega) hge
      have hx0 : x.toNat.testBit k = false :=
        Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hx hpow)
      simp [hx0, show k ≠ 0 ∧ k ≠ 1 ∧ k ≠ 2 ∧ k ≠ 3 ∧ k ≠ 4 ∧ k ≠ 5 ∧ k ≠ 6 ∧ k ≠ 7 by omega]
  cases hx' : (∑ i : Fin 8, if x.toNat.testBit i.val then bt8BasisVec i else 0)
  cases x
  simp only [hx', FastBT.mk.injEq] at hval ⊢
  exact hval

/-- Computable `ZMod 2`-basis of `BT8` (`κ = 3`, degree `2 ^ 3 = 8`). -/
def bt8Basis : ComputableBasis (ZMod 2) L 3 where
  coord := bt8Coord
  basis := bt8BasisVec
  coord_zero := bt8_coord_zero
  coord_add := bt8_coord_add
  coord_smul := bt8_coord_smul
  coord_basis := bt8_coord_basis
  reconstruct := bt8_reconstruct

/-- A sample multilinear polynomial in `n` variables over `GF(2^8)`. -/
def tOf (n : ℕ) : Input L 1 n :=
  ⟨CMvPolynomial.MLE fun w => el (3 + 5 * (∑ i, (w i : ℕ) * 2 ^ (i : ℕ)) +
      (∑ i, (w i : ℕ) * 2 ^ (i : ℕ)) ^ 2), CMvPolynomial.degreeOf_MLE_le _⟩

/-- Deterministic coins for executable runs. -/
def coins : QueryImpl unifSpec (StateM ℕ) where
  toFun n := modifyGet fun j => (⟨(37 * j + 11) % (n + 1), Nat.mod_lt _ n.succ_pos⟩, j + 1)

/-! ### General-multiplier Binary Basefold runs (`basefoldTable`) -/

section BasefoldTableRuns

/-- A non-`eqTable` multiplier table `A : ℕ → L`. -/
def sampleMultiplier (j : ℕ) : L := el (19 * j + 7)

/-- Uniform challenge sampler for `basefoldProtocolSpec` on deterministic coins. -/
def basefoldChallenges (ϑ k R γ : ℕ) :
    QueryImpl (challengeSpec oracleRoles (basefoldProtocolSpec L ϑ k R γ)) (StateM ℕ) where
  toFun c := simulateQ coins (Choreo.uniformDraw (basefoldProtocolSpec L ϑ k R γ) c)

/-- Run the honest prover against the verifier of `basefoldTable` on `(s, A)` and initial oracle
`f`. -/
def basefoldTableAccepts (ϑ k R γ : ℕ) (s : L) (A : ℕ → L) (f : L → L) : Bool :=
  let t := tOf (ϑ * (k + 1))
  let script := basefoldTable β (ϑ := ϑ) (k := k) R γ
  ((simulateQ (coins + basefoldChallenges ϑ k R γ)
    ((Choreo.oracleVerifier script).run (s, A) (fun _ => f)
      ((Choreo.oracleProver script) (s, A) (fun _ => encode β t) t))).run' 0).2.2.isSome

-- `basefoldTable` accepts the true inner product on `sampleMultiplier` and rejects a false claim
-- or corrupted commitment (`ϑ = 1, k = 1, R = 1, γ = 2`).
/-- info: (true, true, true) -/
#guard_msgs in
#eval
  let t := tOf 2
  let s := tableInnerProduct 2 sampleMultiplier t
  (basefoldTableAccepts 1 1 1 2 s sampleMultiplier (encode β t),
   !basefoldTableAccepts 1 1 1 2 (s + 1) sampleMultiplier (encode β t),
   !basefoldTableAccepts 1 1 1 2 s sampleMultiplier (fun x => encode β t x + 1))

end BasefoldTableRuns

/-! ### Native unrolled FRI-Binius runs (`fribiniusScript`) -/

section FRIBiniusRuns

/-- Uniform challenge sampler for `fribiniusProtocolSpec` on deterministic coins. -/
def fribiniusChallenges (ϑ k R γ : ℕ) :
    QueryImpl (challengeSpec oracleRoles (fribiniusProtocolSpec 3 L ϑ k R γ)) (StateM ℕ) where
  toFun c := simulateQ coins (Choreo.uniformDraw (fribiniusProtocolSpec 3 L ϑ k R γ) c)

/-- Run the honest prover against the verifier of `fribiniusScript` on `stmt` and initial oracle
`f`. -/
def fribiniusAccepts (ϑ k s R γ : ℕ) (stmt : Statement L 3 (ϑ * (k + 1)) s) (f : L → L) : Bool :=
  let t := tOf (ϑ * (k + 1))
  let script := fribiniusScript bt8Basis β (ϑ := ϑ) (k := k) (s := s) R γ
  ((simulateQ (coins + fribiniusChallenges ϑ k R γ)
    ((Choreo.oracleVerifier script).run stmt (fun _ => f)
      ((Choreo.oracleProver script) stmt (fun _ => encode β t) t))).run' 0).2.2.isSome

-- Full-cube DP24 Construction 5.1 (`nPack = 4, s = 0`, `ϑ = 1, k = 1, R = 1, γ = 2`):
-- honest accepts, false claim rejects, corrupted commitment rejects.
/-- info: (true, true, true) -/
#guard_msgs in
#eval
  let t := tOf 2
  let zLow : Fin 3 → L := ![el 13, el 47, el 91]
  let z : Fin 2 → L := ![el 23, el 71]
  let surplus : Fin 0 → L := Fin.elim0
  let v := sourceEvaluation bt8Basis 4 zLow z surplus (packedOfInput t)
  let stmt : Statement L 3 2 0 := ⟨zLow, z, surplus, 4, v⟩
  let badStmt : Statement L 3 2 0 := ⟨zLow, z, surplus, 4, v + 1⟩
  (fribiniusAccepts 1 1 0 1 2 stmt (encode β t),
   !fribiniusAccepts 1 1 0 1 2 badStmt (encode β t),
   !fribiniusAccepts 1 1 0 1 2 stmt (fun x => encode β t x + 1))

-- Truncated prefix + surplus coordinate (`nPack = 3, s = 1`, `ϑ = 1, k = 1, R = 1, γ = 2`):
-- honest accepts, false claim rejects.
/-- info: (true, true) -/
#guard_msgs in
#eval
  let t := tOf 2
  let zLow : Fin 3 → L := ![el 5, el 31, el 109]
  let z : Fin 2 → L := ![el 17, el 83]
  let surplus : Fin 1 → L := ![el 42]
  let v := sourceEvaluation bt8Basis 3 zLow z surplus (packedOfInput t)
  let stmt : Statement L 3 2 1 := ⟨zLow, z, surplus, 3, v⟩
  let badStmt : Statement L 3 2 1 := ⟨zLow, z, surplus, 3, v + 1⟩
  (fribiniusAccepts 1 1 1 1 2 stmt (encode β t),
   !fribiniusAccepts 1 1 1 1 2 badStmt (encode β t))

end FRIBiniusRuns

end Binius.FRIBinius.ProtocolTest
