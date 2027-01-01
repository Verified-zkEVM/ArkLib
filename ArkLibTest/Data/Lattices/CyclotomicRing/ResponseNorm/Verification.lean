/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nico Arqueros
-/
import ArkLib.Data.Lattices.CyclotomicRing.ResponseNorm.Verification

/-!
# Decoded energy checks for constant polynomials

In `(ℤ/23ℤ)[X]/(X² + 1)`, the base-two digits `(-1, 1)` represent one. The base-five
digits `(-1, 0, 1)` represent 24, which reduces to the same coefficient. The squared norm
is one in both cases. The expanded check must recover the integer square 576.

In `(ℤ/17ℤ)[X]/(X² + 1)`, the base-four digits `(1, 1)` represent five. The expanded
check accepts the integer square 25 and rejects its residue 8 modulo 17.

Parts of this file were produced with OpenAI Codex.
-/

namespace ArkLib.Lattices.CyclotomicModulus.ResponseNorm

local instance : Fact (Nat.Prime 23) := ⟨by decide⟩

private abbrev Φ : CyclotomicModulus (ZMod 23) := powTwoCyclotomic 1

private theorem degree : Φ.φ.natDegree = 2 := powTwoCyclotomic_natDegree 1

private def response : PolyVec (Rq Φ) 1 := fun _ ↦ 1

private def directDigits (u : Fin 1 × Fin Φ.φ.natDegree) : Fin 2 → ZMod 23 :=
  if u.2.val = 0 then ![-1, 1] else 0

example : ValidClaim 2 response directDigits 1 24 := by
  refine (checkDirect_iff_validClaim response directDigits (B := fun _ ↦ 1)
    (s := 1) ?_ ?_ ?_ ?_).mp (by decide)
  · unfold directDigits
    rw [degree]
    decide
  · intro i k
    rw [response, Rq.one_val Φ (by rw [degree]; decide), CompPoly.CPolynomial.coeff_one]
    by_cases h : k.val = 0 <;>
      simp only [recompose, directDigits, h, ite_true, ite_false] <;> decide
  · rw [degree]
    decide
  · unfold directDigits
    rw [degree]
    decide

private def directSum (low : ZMod 23) : ZMod 23 :=
  (∑ a : Fin 2, (2 : ZMod 23) ^ a.val * ![low, 1] a) ^ 2

example : checkDirect (directSum (-1)) 1 1 = true := by decide
example : checkDirect (directSum 0) 1 1 = false := by decide
example : checkDirect (directSum (-1)) 0 1 = false := by decide
example : checkDirect (directSum (-1)) 1 0 = false := by decide
example : checkDirect (directSum (-1)) 1 24 = true := by decide
example : checkDirect (directSum (-1)) 24 24 = false := by decide

private def expandedDigits (u : Fin 1 × Fin Φ.φ.natDegree) : Fin 3 → ZMod 23 :=
  if u.2.val = 0 then ![-1, 0, 1] else 0

private def claims (cross : ZMod 23) (_ : Unit) (a a' : Fin 3) : ZMod 23 :=
  if a = 1 ∨ a' = 1 then 0 else if a = a' then 1 else if a < a' then cross else 0

example : ValidClaim 5 response expandedDigits 576 576 := by
  refine (checkExpanded_iff_validClaim response expandedDigits (fun _ ↦ ())
    (B := fun _ ↦ 1) (p := claims (-1)) ?_ ?_ ?_ ?_).mp (by decide)
  · unfold expandedDigits
    rw [degree]
    decide
  · intro i k
    rw [response, Rq.one_val Φ (by rw [degree]; decide), CompPoly.CPolynomial.coeff_one]
    by_cases h : k.val = 0 <;>
      simp only [recompose, expandedDigits, h, ite_true, ite_false] <;> decide
  · rw [degree]
    decide
  · unfold expandedDigits
    rw [degree]
    decide

example : checkExpanded 5 (claims (-1)) 576 576 = true := by decide
example : checkExpanded 5 (claims (-1)) 1 576 = false := by decide
example : checkExpanded 5 (claims (-1)) 576 575 = false := by decide
example : checkExpanded 5 (claims 0) 576 576 = false := by decide

private def negative (_ : Unit) (_ _ : Fin 1) : ZMod 23 := -1

example : checkExpanded 5 negative 0 576 = false := by decide

namespace BaseFour

local instance : Fact (Nat.Prime 17) := ⟨by decide⟩

private abbrev Φ : CyclotomicModulus (ZMod 17) := powTwoCyclotomic 1

private theorem degree : Φ.φ.natDegree = 2 := powTwoCyclotomic_natDegree 1

private def response : PolyVec (Rq Φ) 1 := fun _ ↦ Rq.constRq Φ 5

private def digits (u : Fin 1 × Fin Φ.φ.natDegree) : Fin 2 → ZMod 17 :=
  if u.2.val = 0 then ![1, 1] else 0

private def planes (_ : Unit) (a a' : Fin 2) : ZMod 17 := if a ≤ a' then 1 else 9

example : ValidClaim 4 response digits 25 25 := by
  refine (checkExpanded_iff_validClaim response digits (fun _ ↦ ())
    (B := fun _ ↦ 2) (p := planes) ?_ ?_ ?_ ?_).mp (by decide)
  · unfold digits
    rw [degree]
    decide
  · intro i k
    rw [response, Rq.constRq_val Φ (by rw [degree]; decide)]
    have h : k.val < 2 := by rw [← degree]; exact k.isLt
    have hk : k.val = 0 ∨ k.val = 1 := by omega
    rcases hk with he | he <;> simp only [recompose, digits, he] <;> decide +kernel
  · rw [degree]
    decide
  · unfold digits
    rw [degree]
    decide

example : checkExpanded 4 planes 25 25 = true := by decide
example : checkExpanded 4 planes 8 25 = false := by decide
example : checkExpanded 4 planes 25 24 = false := by decide

end BaseFour

/--
info: 'ArkLib.Lattices.CyclotomicModulus.ResponseNorm.checkDirect_iff_validClaim'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms checkDirect_iff_validClaim

/--
info: 'ArkLib.Lattices.CyclotomicModulus.ResponseNorm.checkExpanded_iff_validClaim'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms checkExpanded_iff_validClaim

end ArkLib.Lattices.CyclotomicModulus.ResponseNorm
