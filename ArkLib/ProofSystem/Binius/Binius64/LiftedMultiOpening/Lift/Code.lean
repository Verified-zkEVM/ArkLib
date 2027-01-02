/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen
-/
module

public import ArkLib.ProofSystem.Binius.Binius64.LiftedMultiOpening.Lift.Distance
public import ArkLib.ProofSystem.Binius.Binius64.Domain.TypedFold
public import ArkLib.ProofSystem.Binius.BinaryBasefold.Code

/-!
# Projecting a lifted Gao–Mateer codeword

Folding a word that repeats a value on each lift fiber at zero challenges
returns that value on the corresponding smaller domain.

## Main statements

* `reedSolomon_mem_of_lift_mem`
* `exists_reedSolomon_projection_of_near_lift`

## References

* [Diamond, B. E., and Posen, J., *Polylogarithmic Proofs for Multilinears over
  Binary Towers*][DP24]

Parts of this file were produced with Antigravity, Claude, and Codex.
-/

@[expose] public section

namespace Binius.Binius64.Encoding

open AdditiveNTT BinaryBasefold
open scoped Binius.Binius64

local instance : Fact (Fintype.card (ZMod 2) = 2) := ⟨ZMod.card 2⟩
local instance : Fact (Nat.Prime (ringChar (ZMod 2))) := ⟨CharP.prime_ringChar _⟩
local instance : Fact (LinearIndependent (ZMod 2) gaoMateerBasis) :=
  ⟨linearIndependent_gaoMateerBasis⟩
local instance : Fact (gaoMateerBasis 0 = 1) := ⟨gaoMateerBasis_zero⟩

private theorem foldAt_zero_of_repeated {F : Type} [CommRing F]
    (twiddle : ℕ → ℕ → F) (depth steps : ℕ) (u : ℕ → F) (i : ℕ) :
    AdditiveFri.foldAt twiddle depth (fun j => u (j / 2 ^ steps)) (fun _ => 0) steps i = u i := by
  induction steps generalizing u i with
  | zero => simp [AdditiveFri.foldAt]
  | succ steps ih =>
    let half := fun q => u (q / 2)
    have hInput : (fun j => u (j / 2 ^ (steps + 1))) =
        (fun j => half (j / 2 ^ steps)) := by
      funext j
      change u (j / 2 ^ (steps + 1)) = u ((j / 2 ^ steps) / 2)
      rw [Nat.div_div_eq_div_mul, pow_succ]
    conv_lhs => unfold AdditiveFri.foldAt
    dsimp only
    rw [hInput, ih half (2 * i), ih half (2 * i + 1)]
    simp [half, show 2 * i / 2 = i by omega, show (2 * i + 1) / 2 = i by omega,
      AdditiveFri.foldPair, AdditiveFri.evalBooleanPair]

/-- If an exactly repeated word belongs to the wider Gao–Mateer Reed–Solomon
code, its values on the lift quotient belong to the smaller code at the same rate. -/
theorem reedSolomon_mem_of_lift_mem {dim invRate lift : ℕ} [NeZero invRate]
    (hWidth : dim + invRate < 128) (hLift : lift ≤ dim)
    (wide : Fin (2 ^ (dim + invRate)) ↪ Ghash)
    (small : Fin (2 ^ (dim + invRate - lift)) ↪ Ghash)
    (hWide : ∀ i, wide i = gaoMateerPoint (dim + invRate) i.val)
    (hSmall : ∀ i, small i = gaoMateerPoint (dim + invRate - lift) i.val)
    (u : Fin (2 ^ (dim + invRate - lift)) → Ghash)
    (hCode : u ∘ dropLowOfLe (by omega : lift ≤ dim + invRate) ∈
      ReedSolomon.code wide (2 ^ dim)) :
    u ∈ ReedSolomon.code small (2 ^ (dim - lift)) := by
  obtain ⟨p, hDegree, hEval⟩ := ReedSolomon.mem_code_iff_eval.mp hCode
  let source : Fin 128 := 0
  let target : Fin 128 := ⟨lift, by omega⟩
  have hSource : source.val ≤ dim := Nat.zero_le _
  have hTarget : target.val = source.val + lift := by simp [source, target]
  have hTargetLe : target.val ≤ dim := hLift
  let word : sDomain (ZMod 2) gaoMateerBasis hWidth source → Ghash := fun x => p.eval x.val
  have hWord : word ∈ BinaryBasefold.code (ZMod 2) gaoMateerBasis
      (h_ℓ_add_R_rate := hWidth) source := by
    unfold BinaryBasefold.code
    exact ReedSolomon.mem_code_iff_eval.mpr ⟨p, by simpa [source] using hDegree, fun _ => rfl⟩
  let value (j : ℕ) : Ghash :=
    if hj : j < 2 ^ (dim + invRate - lift) then u ⟨j, hj⟩ else 0
  let indexed := fun i : ℕ => value (i / 2 ^ lift)
  have hIndexed (i : Fin (2 ^ (dim + invRate - source.val))) :
      word (finToSDomain (ZMod 2) gaoMateerBasis hWidth source
        (lt_rounds_add_rate_of_le_rounds hSource) i) = indexed i.val := by
    let j : Fin (2 ^ (dim + invRate)) := i
    change p.eval _ = value (j.val / 2 ^ lift)
    rw [finToSDomain_val_eq_gaoMateerPoint hWidth]
    change p.eval (gaoMateerPoint (dim + invRate) j.val) = _
    rw [← hWide j, hEval j]
    have hIndex : j.val / 2 ^ lift < 2 ^ (dim + invRate - lift) :=
      (dropLowOfLe (by omega : lift ≤ dim + invRate) j).isLt
    simp only [value, dite_eq_left hIndex, Function.comp_apply]
    rfl
  let folded := BinaryBasefold.iteratedFold (ZMod 2) gaoMateerBasis
    (h_ℓ_add_R_rate := hWidth) source lift hTarget hTargetLe word (fun _ => 0)
  have hFoldCode : folded ∈ BinaryBasefold.code (ZMod 2) gaoMateerBasis
      (h_ℓ_add_R_rate := hWidth) target :=
    BinaryBasefold.iteratedFold_mem_code (ZMod 2) gaoMateerBasis source
      lift hTarget hTargetLe ⟨word, hWord⟩ (fun _ => 0)
  unfold BinaryBasefold.code at hFoldCode
  obtain ⟨q, hDegreeQ, hEvalQ⟩ := ReedSolomon.mem_code_iff_eval.mp hFoldCode
  refine ReedSolomon.mem_code_iff_eval.mpr ⟨q, hDegreeQ, ?_⟩
  intro i
  rw [hSmall i, ← finToSDomain_val_eq_gaoMateerPoint hWidth target
    (lt_rounds_add_rate_of_le_rounds hTargetLe) i]
  let x := finToSDomain (ZMod 2) gaoMateerBasis hWidth target
    (lt_rounds_add_rate_of_le_rounds hTargetLe) i
  change q.eval x.val = _
  have hEvalFold : q.eval x.val = folded x := hEvalQ x
  rw [hEvalFold]
  change iteratedFold (ZMod 2) gaoMateerBasis source lift hTarget hTargetLe word (fun _ => 0)
    (finToSDomain (ZMod 2) gaoMateerBasis hWidth target
      (lt_rounds_add_rate_of_le_rounds hTargetLe) i) = u i
  rw [iteratedFold_finToSDomain_eq_foldAt hWidth source hSource word indexed (fun _ => 0)
    hIndexed lift target hTarget hTargetLe i]
  change AdditiveFri.foldAt gaoMateerTwiddle (dim + invRate)
    (fun j => value (j / 2 ^ lift)) (fun _ => 0) lift i.val = u i
  rw [foldAt_zero_of_repeated]
  simp [value, i.isLt]

/-- A codeword within the unique-decoding radius of a lifted word is itself the lift
of a codeword on the smaller Gao–Mateer domain at the same rate. -/
theorem exists_reedSolomon_projection_of_near_lift {dim invRate lift : ℕ} [NeZero invRate]
    (hWidth : dim + invRate < 128) (hLift : lift ≤ dim)
    (wide : Fin (2 ^ (dim + invRate)) ↪ Ghash)
    (small : Fin (2 ^ (dim + invRate - lift)) ↪ Ghash)
    (hWide : ∀ i, wide i = gaoMateerPoint (dim + invRate) i.val)
    (hSmall : ∀ i, small i = gaoMateerPoint (dim + invRate - lift) i.val)
    (u : Fin (2 ^ (dim + invRate - lift)) → Ghash)
    (v : Fin (2 ^ (dim + invRate)) → Ghash)
    (hv : v ∈ ReedSolomon.code wide (2 ^ dim))
    (hNear : 2 * hammingDist (u ∘ dropLowOfLe (by omega : lift ≤ dim + invRate)) v <
      Code.dist (ReedSolomon.code wide (2 ^ dim) : Set (Fin (2 ^ (dim + invRate)) → Ghash))) :
    ∃ vLocal : Fin (2 ^ (dim + invRate - lift)) → Ghash,
      v = vLocal ∘ dropLowOfLe (by omega : lift ≤ dim + invRate) ∧
        vLocal ∈ ReedSolomon.code small (2 ^ (dim - lift)) := by
  obtain ⟨vLocal, hEq⟩ := exists_eq_comp_dropLowOfLe_of_rs_close hWidth.le (by omega) wide
    hWide (2 ^ dim) u v hv hNear
  refine ⟨vLocal, hEq, ?_⟩
  apply reedSolomon_mem_of_lift_mem hWidth hLift wide small hWide hSmall vLocal
  rw [← hEq]
  exact hv

end Binius.Binius64.Encoding
