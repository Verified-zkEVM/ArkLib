/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Julian Sutherland
-/
module

public import ArkLib.ProofSystem.Zook.SoundnessRelations

/-! # ZOOK: facts used by the soundness bounds

The flat interleaved encoding is injective and lands in the interleaved code, and a nonzero
polynomial of degree below `2` vanishes at a uniform challenge with probability at most
`ϵ_pil(C, 1, 2)`. -/

@[expose] public section

namespace Whir

namespace Zook

open OracleComp
open scoped ENNReal RightActions

variable {R M «Σ» ι : Type} {ℓ a dₘ dₛ r : ℕ}

/-- Two appended tuples are equal only if their parts are. -/
theorem append_eq_append {α : Type} {m n : ℕ} {x x' : Fin m → α} {y y' : Fin n → α}
    (h : Fin.append x y = Fin.append x' y') : x = x' ∧ y = y' :=
  ⟨funext fun i ↦ by simpa using congrFun h (Fin.castAdd n i),
    funext fun i ↦ by simpa using congrFun h (Fin.natAdd m i)⟩

section Flat

variable {k : ℕ} (Enc_C : MessageWithRandomness R ℓ a (p dₘ dₛ) r → ι → «Σ»)

/-- Every row of a flat interleaved encoding is a codeword. -/
theorem Enc_C_flat_mem_ic (f : Fin (2 ^ k * ℓ + 2 ^ k * a) → R)
    (rand : Fin (2 ^ k * (p dₘ dₛ + r)) → R) :
    Enc_C_flat Enc_C f rand ∈ ic (Set.range Enc_C) (BHypercube k) := by
  intro b
  exact ⟨_, rfl⟩

/-- The flat interleaved encoding of an injective encoding is injective. -/
theorem Enc_C_flat_injective (h_inj : Function.Injective Enc_C)
    {f f' : Fin (2 ^ k * ℓ + 2 ^ k * a) → R}
    {rand rand' : Fin (2 ^ k * (p dₘ dₛ + r)) → R}
    (h : Enc_C_flat Enc_C f rand = Enc_C_flat Enc_C f' rand') :
    f = f' ∧ rand = rand' := by
  have h_row (b : BHypercube k) :
      (Fin.append (rowBlocks R k ℓ (fun i ↦ f (Fin.castAdd _ i)) b)
          (rowBlocks R k a (fun i ↦ f (Fin.natAdd _ i)) b) =
        Fin.append (rowBlocks R k ℓ (fun i ↦ f' (Fin.castAdd _ i)) b)
          (rowBlocks R k a (fun i ↦ f' (Fin.natAdd _ i)) b)) ∧
      rowBlocks R k (p dₘ dₛ + r) rand b = rowBlocks R k (p dₘ dₛ + r) rand' b := by
    have h_b := (equivAppend R ℓ a (p dₘ dₛ) r).symm.injective
      (h_inj (funext fun i ↦ congrFun (congrFun h i) b))
    refine ⟨congrArg Prod.fst h_b, ?_⟩
    have h_2 := congrArg Prod.snd h_b
    rw [← Fin.append_castAdd_natAdd (f := rowBlocks R k (p dₘ dₛ + r) rand b),
      ← Fin.append_castAdd_natAdd (f := rowBlocks R k (p dₘ dₛ + r) rand' b)]
    exact h_2
  have h_main : (fun i ↦ f (Fin.castAdd _ i)) = fun i ↦ f' (Fin.castAdd _ i) :=
    (rowBlocks R k ℓ).injective (funext fun b ↦ (append_eq_append (h_row b).1).1)
  have h_aux : (fun i ↦ f (Fin.natAdd _ i)) = fun i ↦ f' (Fin.natAdd _ i) :=
    (rowBlocks R k a).injective (funext fun b ↦ (append_eq_append (h_row b).1).2)
  refine ⟨funext fun i ↦ ?_, (rowBlocks R k (p dₘ dₛ + r)).injective
    (funext fun b ↦ (h_row b).2)⟩
  refine Fin.addCases (fun i ↦ congrFun h_main i) (fun i ↦ congrFun h_aux i) i

end Flat

section Pil

variable [Ring R] [AddCommGroup M] [Module Rᵐᵒᵖ M] (Ch : Set R) [SampleableType Ch] [Finite Ch]

omit [Ring R] in
/-- A uniform challenge and a uniform one-entry vector of challenges give an event the same
probability. -/
theorem prEvent_uniformSample_fin_one (Q : Ch → Prop) :
    Pr{let τ ← $ᵗ (Fin 1 → Ch)}[Q (τ 0)] = Pr{let ε ← $ᵗ Ch}[Q ε] := by
  classical
  have := Fintype.ofFinite Ch
  rw [SampleableType.prEvent_uniformSample, SampleableType.prEvent_uniformSample,
    Fintype.card_congr (Equiv.funUnique (Fin 1) Ch)]
  congr 2
  exact Finset.card_equiv (Equiv.funUnique (Fin 1) Ch) fun τ ↦ by simp

/-- A nonzero polynomial `c₀ + c₁ · X` vanishes at a uniform challenge with probability at most
`ϵ_pil(C, 1, 2)`. -/
theorem prEvent_affine_eq_zero_le (c₀ c₁ : M) (h : c₁ ≠ 0) :
    Pr{let ε ← $ᵗ Ch}[c₀ + c₁ <• (ε : R) = 0] ≤ ϵ_pil M Ch 1 2 := by
  let P : (Fin 1 → Fin 2) → M := fun e ↦ if e 0 = 0 then c₀ else c₁
  have h_P : P ≠ 0 := fun h_0 ↦ h (by simpa [P] using congrFun h_0 fun _ ↦ 1)
  have h_eval (τ : Fin 1 → Ch) :
      eval P (fun j ↦ (τ j : R)) = c₀ + c₁ <• (τ 0 : R) := by
    unfold eval
    rw [← (Equiv.funUnique (Fin 1) (Fin 2)).symm.sum_comp, Fin.sum_univ_two]
    simp [P, show List.finRange 1 = [0] from rfl]
  rw [← prEvent_uniformSample_fin_one Ch fun ε ↦ c₀ + c₁ <• (ε : R) = 0]
  simp only [← h_eval]
  exact le_iSup₂ (f := fun (p : (Fin 1 → Fin 2) → M) (_ : p ≠ 0) ↦
    Pr{let τ ← $ᵗ (Fin 1 → Ch)}[eval p (fun j ↦ (τ j : R)) = 0]) P h_P

end Pil

section Code

variable {A : Type} [Fintype ι] [Nonempty ι] [DecidableEq A]

/-- Two words are `δ`-close exactly when they agree on a set of relative size `1 - δ`. -/
theorem relHammingDist_le_iff_exists_agree (u v : ι → A) (δ : ℝ) :
    (δᵣ(u, v) : ℝ) ≤ δ ↔
      ∃ S : Finset ι, (1 - δ) * Fintype.card ι ≤ S.card ∧ ∀ x ∈ S, u x = v x := by
  classical
  have h_card : ((Finset.univ.filter fun x ↦ u x = v x).card : ℝ) + hammingDist u v =
      Fintype.card ι := by
    unfold hammingDist
    exact_mod_cast Finset.card_filter_add_card_filter_not (s := Finset.univ)
      fun x ↦ u x = v x
  rw [Code.relHammingDist_coe, div_le_iff₀ (Nat.cast_pos.mpr Fintype.card_pos)]
  constructor
  · intro h
    exact ⟨Finset.univ.filter fun x ↦ u x = v x, by linarith,
      fun x h_x ↦ (Finset.mem_filter.mp h_x).2⟩
  · rintro ⟨S, h_S, h_agree⟩
    have h_le : (S.card : ℝ) ≤ (Finset.univ.filter fun x ↦ u x = v x).card := by
      exact_mod_cast Finset.card_le_card fun x h_x ↦
        Finset.mem_filter.mpr ⟨Finset.mem_univ x, h_agree x h_x⟩
    linarith

/-- Below the minimum distance, interleaved codewords that agree on a set of relative size
`1 - δ` are equal. -/
theorem eq_of_agree_of_lt_minDist {κ : Type} (C : Set (ι → A)) (δ : ℝ)
    (h_δ : δ < (Code.minRelHammingDistCode C : ℝ)) (u v : ι → κ → A) (h_u : u ∈ ic C κ)
    (h_v : v ∈ ic C κ) (S : Finset ι) (h_S : (1 - δ) * Fintype.card ι ≤ S.card)
    (h_agree : ∀ x ∈ S, u x = v x) : u = v := by
  by_contra h_ne
  obtain ⟨b, h_b⟩ : ∃ b, (fun z ↦ u z b) ≠ fun z ↦ v z b := by
    by_contra h_all
    simp only [not_exists, not_not] at h_all
    exact h_ne (funext fun z ↦ funext fun b ↦ congrFun (h_all b) z)
  have h_min : Code.minRelHammingDistCode C ≤ δᵣ(fun z ↦ u z b, fun z ↦ v z b) :=
    Code.minRelHammingDistCode_le ⟨(_, _), ⟨h_u b, h_v b, h_b⟩, rfl⟩
  have h_close : (δᵣ(fun z ↦ u z b, fun z ↦ v z b) : ℝ) ≤ δ :=
    (relHammingDist_le_iff_exists_agree _ _ δ).mpr
      ⟨S, h_S, fun x h_x ↦ congrFun (h_agree x h_x) b⟩
  have h_cast : (Code.minRelHammingDistCode C : ℝ) ≤ δᵣ(fun z ↦ u z b, fun z ↦ v z b) := by
    exact_mod_cast h_min
  linarith

end Code

section Halves

variable {A : Type} {k : ℕ}

/-- The word with `2 ^ (k + 1)` rows whose two halves are the given words. -/
def joinHalves (c : (ι → BHypercube k → A) × (ι → BHypercube k → A)) : ι → BHypercube (k + 1) → A :=
  fun z b ↦ if b 0 = 0 then c.1 z (Fin.tail b) else c.2 z (Fin.tail b)

theorem joinHalves_cons_zero (c : (ι → BHypercube k → A) × (ι → BHypercube k → A)) (z : ι)
    (b : BHypercube k) : joinHalves c z (Fin.cons 0 b) = c.1 z b := by
  simp [joinHalves]

theorem joinHalves_cons_one (c : (ι → BHypercube k → A) × (ι → BHypercube k → A)) (z : ι)
    (b : BHypercube k) : joinHalves c z (Fin.cons 1 b) = c.2 z b := by
  simp [joinHalves]

theorem joinHalves_injective :
    Function.Injective (joinHalves : (ι → BHypercube k → A) × (ι → BHypercube k → A) → _) := by
  intro c c' h
  refine Prod.ext (funext fun z ↦ funext fun b ↦ ?_) (funext fun z ↦ funext fun b ↦ ?_)
  · rw [← joinHalves_cons_zero c, h, joinHalves_cons_zero]
  · rw [← joinHalves_cons_one c, h, joinHalves_cons_one]

theorem eq_joinHalves (F : ι → BHypercube (k + 1) → A)
    (c : (ι → BHypercube k → A) × (ι → BHypercube k → A)) (z : ι)
    (h₀ : (fun b ↦ F z (Fin.cons 0 b)) = c.1 z) (h₁ : (fun b ↦ F z (Fin.cons 1 b)) = c.2 z) :
    F z = joinHalves c z := by
  funext b
  rw [← Fin.cons_self_tail b]
  by_cases h_b : b 0 = 0
  · rw [h_b, joinHalves_cons_zero, ← h₀]
  · rw [Fin.eq_one_of_ne_zero _ h_b, joinHalves_cons_one, ← h₁]

theorem joinHalves_mem_ic (C : Set (ι → A)) (c : (ι → BHypercube k → A) × (ι → BHypercube k → A))
    (h₁ : c.1 ∈ ic C (BHypercube k)) (h₂ : c.2 ∈ ic C (BHypercube k)) :
    joinHalves c ∈ ic C (BHypercube (k + 1)) := by
  intro b
  by_cases h_b : b 0 = 0
  · have h_row : (fun z ↦ joinHalves c z b) = fun z ↦ c.1 z (Fin.tail b) := by
      funext z
      simp [joinHalves, h_b]
    change (fun z ↦ joinHalves c z b) ∈ C
    rw [h_row]
    exact h₁ (Fin.tail b)
  · have h_row : (fun z ↦ joinHalves c z b) = fun z ↦ c.2 z (Fin.tail b) := by
      funext z
      simp [joinHalves, h_b]
    change (fun z ↦ joinHalves c z b) ∈ C
    rw [h_row]
    exact h₂ (Fin.tail b)

end Halves

section Range

variable {k : ℕ}

/-- Every word of the interleaved code is a flat interleaved encoding. -/
theorem exists_Enc_C_flat_eq (Enc_C : MessageWithRandomness R ℓ a (p dₘ dₛ) r → ι → «Σ»)
    (v : InterleavedWord ι «Σ» k) (h_v : v ∈ ic (Set.range Enc_C) (BHypercube k)) :
    ∃ f rand, Enc_C_flat Enc_C f rand = v := by
  choose w h_w using h_v
  refine ⟨Fin.append ((rowBlocks R k ℓ).symm fun b ↦ (w b).main)
      ((rowBlocks R k a).symm fun b ↦ (w b).aux),
    (rowBlocks R k (p dₘ dₛ + r)).symm fun b ↦ Fin.append (w b).mask (w b).seed, ?_⟩
  funext z b
  rw [Enc_C_flat_apply]
  exact congrFun (h_w b) z

variable [Ring R] [AddCommMonoid «Σ»] [Module Rᵐᵒᵖ «Σ»] {κ : Type}
  (Enc_C : MessageWithRandomness R ℓ a (p dₘ dₛ) r →ₗ[Rᵐᵒᵖ] (ι → «Σ»))

theorem add_mem_ic_range (u v : ι → κ → «Σ») (h_u : u ∈ ic (Set.range Enc_C) κ)
    (h_v : v ∈ ic (Set.range Enc_C) κ) : u + v ∈ ic (Set.range Enc_C) κ := by
  intro b
  obtain ⟨w, h_w⟩ := h_u b
  obtain ⟨w', h_w'⟩ := h_v b
  exact ⟨w + w', by rw [map_add, h_w, h_w']; rfl⟩

theorem comb_mem_ic_range (u v : ι → κ → «Σ») (h_u : u ∈ ic (Set.range Enc_C) κ)
    (h_v : v ∈ ic (Set.range Enc_C) κ) (x y : R) :
    (fun z ↦ u z <• x + v z <• y) ∈ ic (Set.range Enc_C) κ := by
  intro b
  obtain ⟨w, h_w⟩ := h_u b
  obtain ⟨w', h_w'⟩ := h_v b
  exact ⟨w <• x + w' <• y, by rw [map_add, map_smul, map_smul, h_w, h_w']; rfl⟩

end Range

end Zook

end Whir

end
