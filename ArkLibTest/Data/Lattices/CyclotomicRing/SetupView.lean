/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nico Arqueros
-/
import ArkLib.Data.Lattices.CyclotomicRing.SetupView
import VCVio.EvalDist.ProbabilityBounds

/-!
# Overlapping views of four coefficients

A one-entry matrix and an exact-fit two-entry matrix share their first entry.
Two independent matrix samples agree there with probability only $1/25$.

Parts of this file were produced with OpenAI Codex.
-/

namespace ArkLib.Lattices.SetupView

open CyclotomicModulus OracleComp

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

private abbrev Entry := Rq (powTwoCyclotomic (R := ZMod 5) 1)

local instance : SampleableType Entry :=
  SampleableType.ofEquiv (Rq.powTwoCoeffEquiv 1).symm

example (s : Fin 4 → ZMod 5) :
    read 1 1 1 (by decide) s 0 0 = read 1 1 2 (by decide) s 0 0 := by
  apply (Rq.powTwoCoeffEquiv 1).injective
  funext k
  change (read 1 1 1 _ s 0 0).val.coeff k.val = (read 1 1 2 _ s 0 0).val.coeff k.val
  rw [read_coeff, read_coeff]
  rfl

example :
    (do let s ← $ᵗ (Fin 4 → ZMod 5); pure (read 1 1 2 (by decide) s)) =ᵈ
      ($ᵗ (PolyMatrix Entry 1 2) : ProbComp _) :=
  read_uniform 1 1 2 (by decide)

example :
    (do
      let M ← $ᵗ (PolyMatrix Entry 1 1)
      let s ← $ᵗ (Fin 4 → ZMod 5)
      let t := replace 1 1 1 (by decide) s M
      pure (read 1 1 1 (by decide) t, read 1 1 2 (by decide) t)) =ᵈ
    (do
      let s ← $ᵗ (Fin 4 → ZMod 5)
      pure (read 1 1 1 (by decide) s, read 1 1 2 (by decide) s)) :=
  read_pair_replace_uniform 1 1 1 (by decide) 1 1 1 (by decide) 1 1 2 (by decide)

private theorem independent_match {A B X : Type} [SampleableType A] [SampleableType B]
    [SampleableType X] [Fintype X] (e : A ≃ X) (f : B → X) :
    Pr{let b ← $ᵗ B; let a ← $ᵗ A}[e a = f b] = (Fintype.card X : ENNReal)⁻¹ := by
  have h := prEvent_bind_eq_of_forall_eq ($ᵗ B) (prEvent_true_eq_one ($ᵗ B))
    (fun b ↦ do let a ← $ᵗ A; pure (e a = f b)) id
    (ε := (Fintype.card X : ENNReal)⁻¹) fun b ↦ by
      simpa only [prEvent_norm, id_eq] using
        (SampleableType.prEvent_uniformSample_equiv e (fun x ↦ x = f b)).trans
          (SampleableType.prEvent_uniformSample_eq_singleton _)
  simpa only [prEvent_norm, id_eq] using h

example : Pr{let B ← $ᵗ (PolyMatrix Entry 1 2); let A ← $ᵗ (PolyMatrix Entry 1 1)}[
    A 0 0 = B 0 0] = 1 / 25 := by
  let e : PolyMatrix Entry 1 1 ≃ Entry :=
    Matrix.of.symm.trans ((Equiv.funUnique _ _).trans (Equiv.funUnique _ _))
  have h := independent_match e (fun B : PolyMatrix Entry 1 2 ↦ B 0 0)
  rw [show Fintype.card Entry = 25 by
    unfold Entry
    rw [Rq.card_powTwo, ZMod.card]
    decide] at h
  norm_num [one_div] at h ⊢
  exact h

/-- info: [[4, 0], [2, 3]] -/
#guard_msgs in
#eval show List (List ℕ) from
  let s : Fin 4 → ZMod 5 := ![0, 1, 2, 3]
  let M : PolyMatrix Entry 1 1 := Matrix.of fun _ _ ↦ (Rq.powTwoCoeffEquiv 1).symm ![4, 0]
  let t := replace 1 1 1 (by decide) s M
  let B := read 1 1 2 (by decide) t
  List.ofFn fun j ↦ List.ofFn fun k ↦ (Rq.powTwoCoeffEquiv 1 (B 0 j) k).val

end ArkLib.Lattices.SetupView
