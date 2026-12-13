/-
Copyright (c) 2024-2025 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: František Silváši, Julian Sutherland, Ilia Vlasov
-/
module

/-!
# ArkLib.ToMathlib.List.Basic

Definitions and results for this component of ArkLib.
-/

@[expose] public section

@[simp, grind =]
theorem List.take_one_eq_head.{u} {α : Type u} {l : List α} (h : l ≠ []) :
    l.take 1 = [l.head h] := by grind [cases List]

/-- **Reversing the list of a tuple.** `List.ofFn (r ∘ Fin.rev)` is `List.ofFn r` reversed. -/
theorem List.ofFn_comp_rev.{u} {α : Type u} {n : Nat} (r : Fin n → α) :
    List.ofFn (r ∘ Fin.rev) = (List.ofFn r).reverse :=
  List.ext_getElem (by simp) fun i h₁ h₂ => by
    simp only [List.getElem_ofFn, Function.comp_apply, List.getElem_reverse, Fin.rev]
    congr 2
    simp only [List.length_ofFn] at h₁ h₂ ⊢
    omega
