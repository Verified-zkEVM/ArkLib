/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nico Arqueros
-/
import ArkLib.Commitments.Functional.Akita.PackedTrace

/-!
# Evaluating a padded packed table over the field of order five

In the padded table the selected coordinate has index $1 + 2(0 + 2·2) = 9$.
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
private def scalar (n : ℕ) : PackedScalar 5 0 1 := ⟨(n : R), by simp⟩

/-- Select the second packing coordinate of position zero in the last stored block. -/
private def padded : PackedPoint 5 0 1 2 3 :=
  ⟨by decide, by decide, 1, 2, rfl, by decide, #v[scalar 1], #v[scalar 0], #v[scalar 0, scalar 1]⟩

/-- The only nonzero entry gives the decoded table a single one at index nine. -/
private def msg : Fin 3 → PolyVec R 2 := fun i j ↦ if i = 2 ∧ j = 0 then X else 0

example : (padded.decode msg).get 9 = 1 := by
  have h := padded.decode_get msg 2 0 (1 : Fin 2)
  have hv : (psiLinearEquiv 5 1 0 padded.h2 padded.hk).symm X = ![0, 1] := by
    rw [LinearEquiv.symm_apply_eq]
    decide +kernel
  exact h.trans (congrFun hv (1 : Fin 2))

example : (padded.decode msg).get 13 = 0 :=
  padded.decode_padding msg 3 1 (by decide)

example : (padded.decode msg).eval padded.point = 1 := by
  have hb : padded.blockWeights = ![0, 0, 1] := by
    funext i
    fin_cases i <;> decide +kernel
  have hx : dot padded.positionWeights (msg 2) = X := by decide +kernel
  have ho : padded.observe X = 1 := (padded.trace_eq_iff X 1).mp (by decide +kernel)
  rw [← padded.row_eq_eval, hb, dot_eq_sum, Fin.sum_univ_three]
  simp [hx, ho]

example : scaledTrace 1 0 X X = 2 := by decide +kernel
example : scaledTrace 1 0 1 X = 0 := by decide +kernel

/-- The class of the indeterminate in the degree-four ring. -/
private def Y : PrimePowTwoRing 5 2 := Xpow (primePowTwoModulus 5 2) 1

example : scaledTrace 2 1 ((Y - Y ^ 3) * Y ^ 2) (Y ^ 2) = 2 * (Y - Y ^ 3) := by decide +kernel

/-- A point with both packing coordinates outside the Boolean cube. -/
private def offCube : PackedPoint 5 0 2 1 1 :=
  ⟨by decide, by decide, 0, 0, rfl, by decide, #v[⟨2, by simp⟩, ⟨3, by simp⟩], #v[], #v[]⟩

/-- A fixed scalar whose square is two in the quadratic extension. -/
private def u : PackedScalar 5 1 2 :=
  ⟨Y - Y ^ 3, by rw [mem_fixedSubring_iff]; decide +kernel⟩

/-- Use the quadratic scalar as the one packing coordinate. -/
private def quadratic : PackedPoint 5 1 2 1 1 :=
  ⟨by decide, by decide, 0, 0, rfl, by decide, #v[u], #v[], #v[]⟩

/-- The image of `(0, u)` under the packing map. -/
private def packed : PrimePowTwoRing 5 2 := u.val * Y ^ 2

example : (quadratic.decode (fun _ _ ↦ packed)).get 1 = u := by
  have h := quadratic.decode_get (fun _ _ ↦ packed) 0 0 (1 : Fin 2)
  have hv : (psiLinearEquiv 5 2 1 quadratic.h2 quadratic.hk).symm packed = ![0, u] := by
    rw [LinearEquiv.symm_apply_eq]
    decide +kernel
  exact h.trans (congrFun hv (1 : Fin 2))

/-- Check the observation in two scalar degrees and the stored and padded coordinates. -/
private def checkRuntime : IO Unit := do
  unless (offCube.observe Y).val == (1 : PrimePowTwoRing 5 2) do
    throw <| IO.userError "the weight of Y at (2,3) should be 2 times (1 - 3) modulo five"
  let ext := quadratic.decode fun _ _ ↦ packed
  unless (quadratic.observe packed).val == 2 && (ext.get 1).val == u.val do
    throw <| IO.userError "wrong evaluation or decoded coordinate over the quadratic extension"
  let table := padded.decode msg
  unless (table.get 9).val == (1 : R) && (table.get 13).val == (0 : R) do
    throw <| IO.userError "wrong packed index or nonzero padding"

/-- Compute the scalar row in the ambient ring, where arithmetic is executable. -/
private def row (ρ : PackedPoint 5 0 1 2 3) : R :=
  dot (fun i ↦ (ρ.blockWeights i).val) fun i ↦ (ρ.observe (dot ρ.positionWeights (msg i))).val

example (ρ : PackedPoint 5 0 1 2 3) : row ρ = ((ρ.decode msg).eval ρ.point).val := by
  rw [← ρ.row_eq_eval]
  simp [row, dot_eq_sum]

/-- Index nine has bits `1, 0, 0, 1` from low to high. Its multilinear weight is
`a * (1 - c) * (1 - l) * h` at the point `(a, c, l, h)`. -/
private def checkRow : IO Unit := do
  for a in [:5] do
    for c in [:5] do
      for l in [:5] do
        for h in [:5] do
          let ρ : PackedPoint 5 0 1 2 3 :=
            { padded with
              pack := #v[scalar a]
              position := #v[scalar c]
              block := #v[scalar l, scalar h] }
          let expected : R := a * (1 - (c : R)) * (1 - (l : R)) * h
          unless row ρ == expected do
            throw <| IO.userError s!"wrong trace row at ({a}, {c}, {l}, {h})"

end ArkLibTest.PackedTrace

/-- Check packing over base and extension scalars and the layout of a padded table. -/
def main : IO Unit := do
  ArkLibTest.PackedTrace.checkRuntime
  ArkLibTest.PackedTrace.checkRow
