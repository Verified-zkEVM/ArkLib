/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca, Tom Wambsgans, XC0R

Derived-source notice:
Copyright 2026 Succinct Labs, Benedikt Bunz, and William Wang
Licensed under the Apache License, Version 2.0.
Copyright (c) 2026 leanEthereum
Copyright (c) 2026 leanerVM Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca, Tom Wambsgans
Copyright (c) 2026 Leanth Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca, Aristotle (Harmonic)
Modified for ArkLib: classic test file, `open MvPolynomial`, comments rewritten, `ℕ` example.
Source:
https://github.com/leanEthereum/leanVM/blob/c5d7cdbbe949ffa795ff31eab884b24ef903a3fe/formal/lean_vm/tests/LeanVMTests/Protocol/Fingerprint.lean
-/

import ArkLib.Data.MvPolynomial.Fingerprint
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.NormNum

/-!
# Linear fingerprints: acceptance tests

A sixteen-slot fingerprint and its factor have total degree at most one. Tuples that differ in
one slot have different fingerprints over every commutative ring, and over `ℕ`. Evaluation weighs
slot $i$ by coordinate $i$. A noninjective coefficient map can identify distinct fingerprints.
-/

open MvPolynomial

example {R : Type*} [CommRing R] (t : Vector R 16) : (fingerprintPoly t).totalDegree ≤ 1 :=
  totalDegree_fingerprintPoly t

example {R : Type*} [CommRing R] (t : Vector R 16) :
    (fingerprintFactorPoly t).totalDegree ≤ 1 := totalDegree_fingerprintFactorPoly t

example {R : Type*} [CommRing R] (t u : Vector R 16) (h : t[0] ≠ u[0]) :
    fingerprintPoly t ≠ fingerprintPoly u := by
  intro hp
  exact h (congrArg (fun v : Vector R 16 ↦ v[0]) (fingerprintPoly_injective hp))

-- Over `ℕ`, a commutative semiring that is not a ring.
example (t u : Vector ℕ 16) (h : t[0] ≠ u[0]) : fingerprintPoly t ≠ fingerprintPoly u := by
  intro hp
  exact h (congrArg (fun v : Vector ℕ 16 ↦ v[0]) (fingerprintPoly_injective hp))

-- Slot `i` is weighed by coordinate `i`: `3 * 2 + 7 * 5`, not `3 * 5 + 7 * 2`.
example : MvPolynomial.eval ![(3 : ℚ), 7] (fingerprintPoly (#v[2, 5] : Vector ℚ 2)) = 41 := by
  rw [MvPolynomial.eval, MvPolynomial.coe_eval₂Hom, eval₂_fingerprintPoly]
  norm_num [Fin.sum_univ_two]

example : MvPolynomial.eval (fun i : Option (Fin 2) ↦ i.elim (50 : ℚ) ![3, 7])
    (fingerprintFactorPoly (#v[2, 5] : Vector ℚ 2)) = 9 := by
  rw [MvPolynomial.eval, MvPolynomial.coe_eval₂Hom, eval₂_fingerprintFactorPoly]
  norm_num [Fin.sum_univ_two]

-- A noninjective coefficient map can identify distinct fingerprints.
example : fingerprintPoly (#v[(0 : ℤ)] : Vector ℤ 1) ≠ fingerprintPoly #v[(2 : ℤ)] ∧
    MvPolynomial.map (Int.castRingHom (ZMod 2)) (fingerprintPoly (#v[(0 : ℤ)] : Vector ℤ 1)) =
      MvPolynomial.map (Int.castRingHom (ZMod 2)) (fingerprintPoly #v[(2 : ℤ)]) := by
  constructor
  · intro h
    have := congrArg (fun v : Vector ℤ 1 ↦ v[0]) (fingerprintPoly_injective h)
    norm_num at this
  · rw [map_fingerprintPoly, map_fingerprintPoly]
    congr 1
    apply Vector.ext
    intro i hi
    have hi0 : i = 0 := by omega
    subst i
    simpa using (show (0 : ZMod 2) = 2 by decide)
