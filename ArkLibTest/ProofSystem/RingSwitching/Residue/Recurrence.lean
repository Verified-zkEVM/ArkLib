/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nico Arqueros
-/

import ArkLib.ProofSystem.RingSwitching.Residue.Recurrence

/-!
# Residue kernel tables over $\mathbb F_{17}$

The four shifts of $1 + 3X + 5X^2 + 7X^3$ use $X^4 = -1$. At zero the weights are
the constant coefficients of those shifts. At the root $2$ of $X^4 + 1$ each weight
is twice the preceding weight.

Parts of this file were produced with OpenAI Codex.
-/

open ArkLib.Lattices.CyclotomicModulus CompPoly

namespace RingSwitching.Residue.Test

local instance : Fact (Nat.Prime 17) := ⟨by decide⟩

local notation "K" => ZMod 17
local notation "Φ" => powTwoCyclotomic (R := K) 2

private def multiplier : Rq Φ := Rq.mk Φ (CPolynomial.ofArray #[1, 3, 5, 7])

/-- info: [6, 5, 13, 14] -/
#guard_msgs in
#eval kernelTable (RingHom.id K) 3 multiplier

/-- info: (9, 9) -/
#guard_msgs in
#eval
  let W := Rq.mk Φ (CPolynomial.ofArray #[1, 2, 3, 4])
  let coeffs := List.ofFn fun j : Fin (2 ^ 2) => W.val.coeff j
  let weights := kernelTable (RingHom.id K) 3 multiplier
  ((List.zipWith (· * ·) coeffs weights).sum, (multiplier * W).val.evalHorner 3)

/-- info: [10, 16, 14, 8] -/
#guard_msgs in
#eval kernelTable (RingHom.id K) 3 (Xpow Φ 3)

/-- info: [1, 10, 12, 14] -/
#guard_msgs in
#eval kernelTable (RingHom.id K) 0 multiplier

example : (2 : K) ^ 4 + 1 = 0 := by decide

/-- info: [15, 13, 9, 1] -/
#guard_msgs in
#eval kernelTable (RingHom.id K) 2 multiplier

/-- info: [14, 8, 7, 16] -/
#guard_msgs in
#eval kernelTable (RingHom.id K) 3 (Rq.mk Φ (CPolynomial.ofArray #[2, 4]))

/-- info: [11] -/
#guard_msgs in
#eval kernelTable (RingHom.id K) 3 (Rq.constRq (powTwoCyclotomic 0) 11)

/-- info: [(1, 15), (10, 13), (12, 9), (14, 1)] -/
#guard_msgs in
#eval kernelTable ((RingHom.id K).prod (RingHom.id K)) ((0, 2) : K × K) multiplier

end RingSwitching.Residue.Test
