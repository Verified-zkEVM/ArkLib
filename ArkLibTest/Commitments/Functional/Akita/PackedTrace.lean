/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nico Arqueros
-/
import ArkLib.Commitments.Functional.Akita.PackedTrace

/-!
# Evaluating a padded packed table over the field of order five

The Boolean checks cover each basis vector of the twelve stored coordinates.
In the off-cube check the selected coordinate has index $1 + 2(0 + 2·2) = 9$.
Index 13 lies in the absent fourth block.

In degree four, $u = Y - Y^3$ has $u^2 = 2$. At packing point $u$, the
message $uY^2 = ψ(0,u)$ evaluates to two.

Parts of this file were produced with OpenAI Codex.
-/

open Akita ArkLib.Lattices ArkLib.Lattices.CyclotomicModulus CompPoly

namespace ArkLibTest.PackedTrace

private instance : Fact (Nat.Prime 5) := ⟨by decide⟩
/-- The degree-two ring over the field of order five. -/
private abbrev R := PrimePowTwoRing 5 1
/-- The class of the indeterminate in the degree-two ring. -/
private def X : R := Xpow (primePowTwoModulus 5 1) 1

/-- Embed a natural number into the constant subring. -/
private def scalar (n : ℕ) : PackedScalar 5 1 0 := ⟨(n : R), by simp⟩

/-- Three stored blocks, with one block of padding. -/
private def layout : PackedShape 5 1 0 2 3 :=
  ⟨by decide, by decide, 1, 2, rfl, by decide⟩

/-- Select the second packing coordinate of position zero in the last stored block. -/
private def padded : PackedPoint 5 1 0 2 3 :=
  ⟨layout, #v[scalar 1], #v[scalar 0], #v[scalar 0, scalar 1]⟩

/-- The only nonzero entry gives the decoded table a single one at index nine. -/
private def msg : Fin 3 → PolyVec R 2 := fun i j ↦ if i = 2 ∧ j = 0 then X else 0

example : (layout.decode msg).get 9 = 1 := by
  have h := layout.decode_get msg 2 0 (1 : Fin 2)
  have hv : (psiLinearEquiv 5 1 0 padded.h2 padded.hk).symm X = ![0, 1] := by
    rw [LinearEquiv.symm_apply_eq]
    decide +kernel
  exact h.trans (congrFun hv (1 : Fin 2))

example : (layout.decode msg).get 13 = 0 :=
  layout.decode_padding msg 3 1 (by decide)

example : (layout.decode msg).eval padded.point = 1 := by
  have hb : padded.blockWeights = ![0, 0, 1] := by
    funext i
    fin_cases i <;> decide +kernel
  have hx : dot padded.positionWeights (msg 2) = X := by decide +kernel
  have ho : padded.observe X = 1 := (padded.trace_eq_iff X 1).mp (by decide +kernel)
  refine (padded.row_eq_eval msg).symm.trans ?_
  rw [hb, dot_eq_sum, Fin.sum_univ_three]
  simp [hx, ho]

example : padded.observe X ≠ 0 := by
  apply mt (padded.trace_eq_iff X 0).mpr
  decide +kernel

example : scaledTrace 1 0 X X = 2 := by decide +kernel
example : scaledTrace 1 0 1 X = 0 := by decide +kernel

/-- The class of the indeterminate in the degree-four ring. -/
private def Y : PrimePowTwoRing 5 2 := Xpow (primePowTwoModulus 5 2) 1

/-- A point with both packing coordinates outside the Boolean cube. -/
private def offCube : PackedPoint 5 2 0 1 1 :=
  ⟨⟨by decide, by decide, 0, 0, rfl, by decide⟩, #v[⟨2, by simp⟩, ⟨3, by simp⟩], #v[], #v[]⟩

/-- A fixed scalar whose square is two in the quadratic extension. -/
private def u : PackedScalar 5 2 1 :=
  ⟨Y - Xpow (primePowTwoModulus 5 2) 3, by
    rw [sub_eq_add_neg]
    have h := mem_fixed_symm (R := ZMod 5) 2 1 (e := 1) (by decide)
    rw [conjAut_Xpow_eq_neg 2 (by decide)] at h
    exact h⟩

/-- Use the quadratic scalar as the one packing coordinate. -/
private def quadratic : PackedPoint 5 2 1 1 1 :=
  ⟨⟨by decide, by decide, 0, 0, rfl, by decide⟩, #v[u], #v[], #v[]⟩

/-- The image of `(0, u)` under the packing map. -/
private def packed : PrimePowTwoRing 5 2 := u.val * Y ^ 2

example : scaledTrace 2 1 packed (Y ^ 2) = 2 * u.val := by
  have hz : packed = psi 2 2 ![0, u] := by decide +kernel
  have hw : Y ^ 2 = psi 2 2 ![0, 1] := by decide +kernel
  rw [hz, hw, scaledTrace, traceHComp_eq]
  have h := traceH_psi_mul_conj 2 2 quadratic.h2 (by decide) ![0, u] ![0, 1]
  change _ = (2 : ℕ) • ((_ : PackedScalar 5 2 1) : PrimePowTwoRing 5 2) at h
  simpa [Fin.sum_univ_two, nsmul_eq_mul] using! h

example : (quadratic.toPackedShape.decode (fun _ _ ↦ packed)).get 1 = u := by
  have h := quadratic.toPackedShape.decode_get (fun _ _ ↦ packed) 0 0 (1 : Fin 2)
  have hv : (psiLinearEquiv 5 2 1 quadratic.h2 quadratic.hk).symm packed = ![0, u] := by
    rw [LinearEquiv.symm_apply_eq]
    decide +kernel
  exact h.trans (congrFun hv (1 : Fin 2))

/-- Check the observation in two scalar degrees and the stored and padded coordinates. -/
private def checkRuntime : IO Unit := do
  unless (offCube.observe Y).val == (1 : PrimePowTwoRing 5 2) do
    throw <| IO.userError "the weight of Y at (2,3) should be 2 times (1 - 3) modulo five"
  unless scaledTrace 2 1 packed (Y ^ 2) == 2 * u.val do
    throw <| IO.userError "incorrect unnormalized quadratic trace"
  let ext := quadratic.toPackedShape.decode fun _ _ ↦ packed
  unless (quadratic.observe packed).val == 2 && (ext.get 1).val == u.val do
    throw <| IO.userError "wrong evaluation or decoded coordinate over the quadratic extension"
  let table := layout.decode msg
  unless (table.get 9).val == (1 : R) && (table.get 13).val == (0 : R) do
    throw <| IO.userError "wrong packed index or nonzero padding"

/-- The weights of the three stored blocks are 3, 4 and 1. At packing point 2
and position point $u$, their observations are $3+u$, $2+u$ and $1+2u$. -/
private def checkExtension : IO Unit := do
  let ρ : PackedPoint 5 2 1 2 3 :=
    ⟨⟨by decide, by decide, 1, 2, rfl, by decide⟩, #v[⟨2, by simp⟩], #v[u],
      #v[⟨2, by simp⟩, ⟨4, by simp⟩]⟩
  let m := ![![1, packed], ![u.val, Y ^ 2], ![Y ^ 2 + u.val, u.val + packed]]
  unless (ρ.evalRow m).val == 3 + 4 * u.val do
    throw <| IO.userError "incorrect weighted trace over the quadratic extension"

/-- Each of the twelve basis tables selects exactly one Boolean point.
The four vertices of the absent block must give zero for every basis table. -/
private def checkBasis : IO Unit := do
  for j in [:12] do
    let m : Fin 3 → PolyVec R 2 := fun i x ↦
      if 2 * i.val + x.val = j / 2 then (if j % 2 = 0 then 1 else X) else 0
    let table := layout.decode m
    for v in List.finRange 16 do
      let bit := fun n : ℕ ↦ scalar (v.val / 2 ^ n % 2)
      let ρ : PackedPoint 5 1 0 2 3 :=
        { padded with pack := #v[bit 0], position := #v[bit 1], block := #v[bit 2, bit 3] }
      let expected : R := if v.val = j then 1 else 0
      unless (table.get v).val == expected && (ρ.evalRow m).val == expected do
        throw <| IO.userError s!"wrong packed basis at index {j}, vertex {v.val}"

/-- Index nine has bits `1, 0, 0, 1` from low to high. Its multilinear weight is
`a * (1 - c) * (1 - l) * h` at the point `(a, c, l, h)`. -/
private def checkRow : IO Unit := do
  for a in [:5] do
    for c in [:5] do
      for l in [:5] do
        for h in [:5] do
          let ρ : PackedPoint 5 1 0 2 3 :=
            { padded with
              pack := #v[scalar a]
              position := #v[scalar c]
              block := #v[scalar l, scalar h] }
          let expected : R := a * (1 - (c : R)) * (1 - (l : R)) * h
          unless (ρ.evalRow msg).val == expected do
            throw <| IO.userError s!"wrong trace row at ({a}, {c}, {l}, {h})"

end ArkLibTest.PackedTrace

/-- Check packing over base and extension scalars and the layout of a padded table. -/
def main : IO Unit := do
  ArkLibTest.PackedTrace.checkRuntime
  ArkLibTest.PackedTrace.checkExtension
  ArkLibTest.PackedTrace.checkBasis
  ArkLibTest.PackedTrace.checkRow
