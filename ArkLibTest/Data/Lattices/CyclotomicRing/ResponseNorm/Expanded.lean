/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nico Arqueros
-/
import ArkLib.Data.Lattices.CyclotomicRing.ResponseNorm.Expanded

/-!
# Tests for digit plane reconstruction

The base-four digits `(-1, 1)` represent three. Their cross term is negative,
and their squared value exceeds the modulus seven. The unused lower triangle
contains zero to test that the verifier reads only upper triangle claims.

Parts of this file were produced with OpenAI Codex.
-/

namespace ArkLib.Lattices.CyclotomicModulus.ResponseNorm

private def digits (_ : Unit) : Fin 2 → ZMod 7 := ![6, 1]

private def claims (_ : Unit) (a a' : Fin 2) : ZMod 7 :=
  if a = a' then 1 else if a < a' then -1 else 0

example : (claims () 0 1).valMinAbs = -1 := by decide

example : expandedEnergy 4 claims = 9 := by decide

example : expandedEnergy 4 claims = energy 4 (fun u a ↦ (digits u a).valMinAbs) :=
  expandedEnergy_eq_centered_energy 4 (fun _ ↦ ()) digits (fun _ ↦ 1) claims
    (by decide) (by decide) (by decide)

example : (∑ _ : Unit, (2 : ZMod 7) * 2).valMinAbs ≠ ∑ _ : Unit, (2 : ℤ) * 2 := by
  decide

private def rows (_ : Fin 3) (a : Fin 2) : ℤ := if a = 0 then 1 else -2

private def segment (u : Fin 3) : Fin 2 := if u ≠ 1 then 0 else 1

private def segmentClaims (t : Fin 2) (a a' : Fin 2) : ZMod 17 :=
  (if t = 0 then 2 else 1) * (if a = 0 then 1 else -2) * (if a' = 0 then 1 else -2)

example : expandedEnergy 4 segmentClaims = energy 4 rows :=
  expandedEnergy_eq_energy 4 segment rows (fun _ => 2) segmentClaims
    (by decide) (by decide) (by decide)

example : expandedEnergy 4 segmentClaims = 147 := by decide

private def oneSegment (_ : Unit) (a a' : Fin 2) : ZMod 17 :=
  segmentClaims 0 a a' + segmentClaims 1 a a'

example : expandedEnergy 4 oneSegment = -125 := by decide

end ArkLib.Lattices.CyclotomicModulus.ResponseNorm
