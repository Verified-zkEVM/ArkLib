/-
Copyright (c) 2024-2025 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ilia Vlasov, František Silváši
-/
module

public import ArkLib.Data.CodingTheory.JohnsonBound.Expectations
/-! # Johnson Bound Lemmas -/

@[expose] public section


namespace JohnsonBound

open Real Fintype
open Finset hiding card

/-- The `q`-ary Johnson bound function `J_q`. -/
noncomputable def J (q δ : ℚ) : ℝ :=
  let frac := q / (q - 1)
  (1 / frac) * (1 - √(1 - frac * δ))

/-- Rationalisation identity `a - √b = (a² - b) / (a + √b)`. -/
lemma division_by_conjugate' {a b : ℝ} (hpos : 0 ≤ b) (hnonzero : a + b.sqrt ≠ 0) :
    a - b.sqrt = (a ^ 2 - b) / (a + b.sqrt) := by
  grind only [usr sq_sqrt', = max_def]

section

variable {n : ℕ} {F : Type*} [Fintype F] [DecidableEq F]
  {B : Finset (Fin n → F)} {i : Fin n}

/-- `Fi B i α` is the subset of codewords in `B` whose `i`-th coordinate equals `α`. -/
def Fi (B : Finset (Fin n → F)) (i : Fin n) (α : F) : Finset (Fin n → F) :=
  {x | x ∈ B ∧ x i = α}

/-- `K B i α` is the cardinality of `Fi B i α`. -/
abbrev K (B : Finset (Fin n → F)) (i : Fin n) (α : F) : ℕ :=
  (Fi B i α).card

/-- The sets `Fi B i α` partition `B` as `α` ranges over `F`. -/
lemma Fis_cover_B : B = univ.biUnion (Fi B i) := by
  ext x
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Fi, Finset.mem_filter]
  constructor
  · exact fun hx ↦ ⟨x i, hx, rfl⟩
  · exact fun ⟨_, hx, _⟩ ↦ hx

/-- The sets `Fi B i α` are pairwise disjoint. -/
@[simp]
lemma Fis_pairwise_disjoint : Set.PairwiseDisjoint Set.univ (Fi B i) := by
  intro a _ b _ hab
  change Disjoint (Fi B i a) (Fi B i b)
  rw [Finset.disjoint_left]
  intro x hxa hxb
  simp only [Fi, Finset.mem_filter, Finset.mem_univ, true_and] at hxa hxb
  exact hab (hxa.2.symm.trans hxb.2)

/-- The cardinalities `K B i α` sum to `|B|`. -/
@[simp]
lemma sum_K_eq_card : ∑ α : F, K B i α = B.card := by
  rw (occs := [2]) [Fis_cover_B (B := B) (i := i)]
  rw [card_biUnion (by rw [coe_univ]; exact Fis_pairwise_disjoint)]

/-- `K B i α` expressed as a sum of indicators over `B`. -/
@[simp]
lemma K_eq_sum {α : F} :
    K B i α = ∑ x : B, if x.val i = α then 1 else 0 := by
  rw [sum_coe_sort B (fun x ↦ if x i = α then 1 else 0), sum_boole, Nat.cast_id, K, Fi]
  congr 1
  ext x
  simp only [mem_filter, mem_univ, true_and]

/-- Each `K B i α` is at most `|B|`. -/
@[simp]
lemma K_le_card {α : F} : K B i α ≤ B.card :=
  card_le_card fun _ ha ↦ (mem_filter.1 ha).2.1

/-- Jensen's inequality applied to `choose_2` for nonzero coordinates. -/
lemma sum_choose_K' [Zero F] :
    (card F - 1) * choose_2 ((B.card - K B i 0) / (card F - 1)) ≤
    ∑ α with α ≠ 0, choose_2 (K B i α) := by
  by_cases hsmall : card F ≤ 1
  · have hc : card F = 1 := by have := Fintype.card_pos (α := F); omega
    have : Subsingleton F := Fintype.card_le_one_iff_subsingleton.mp hc.le
    simp [hc, show ∀ α : F, α = 0 from fun α ↦ Subsingleton.elim α 0]
  have h_card : 2 ≤ card F := by omega
  have hx1 : (0 : ℚ) < card F - 1 := sub_pos.2 (by exact_mod_cast h_card)
  have hsum : (B.card : ℚ) - K B i 0 = ∑ α ∈ univ.erase 0, (K B i α : ℚ) := by
    rw [← sum_K_eq_card (i := i), Nat.cast_sum, ← add_sum_erase _ _ (mem_univ (0 : F)),
      add_sub_cancel_left]
  have jensen := ConvexOn.map_sum_le choose_2_convex
    (t := univ.erase (0 : F)) (w := fun _ ↦ (card F - 1 : ℚ)⁻¹) (p := fun α ↦ (K B i α : ℚ))
    (fun _ _ ↦ inv_nonneg.2 hx1.le)
    (by rw [sum_const, card_erase_of_mem (mem_univ _), card_univ, nsmul_eq_mul,
      Nat.cast_sub (by omega), Nat.cast_one, mul_inv_cancel₀ hx1.ne'])
    (fun _ _ ↦ Set.mem_univ _)
  simp only [smul_eq_mul] at jensen
  rw [← mul_sum, ← mul_sum] at jensen
  rw [filter_ne', hsum, div_eq_inv_mul]
  exact (mul_le_mul_of_nonneg_left jensen hx1.le).trans_eq
    (by rw [← mul_assoc, mul_inv_cancel₀ hx1.ne', one_mul])

/-- Total `choose_2` over all coordinates at position `i`. -/
@[simp, grind]
def sum_choose_K_i (B : Finset (Fin n → F)) (i : Fin n) : ℚ :=
  ∑ α : F, choose_2 (K B i α)

/-- Lower bound on `sum_choose_K_i` via convexity. -/
@[simp]
lemma le_sum_choose_K [Zero F] :
    choose_2 (K B i 0) + (card F - 1) *
    choose_2 ((B.card - K B i 0) / (card F - 1)) ≤ sum_choose_K_i B i := by
  simp only [sum_choose_K_i]
  have : ∑ α, choose_2 ↑(K B i α) =
      choose_2 ↑(K B i 0) + ∑ α with α ≠ 0, choose_2 ↑(K B i α) := by
    rw [sum_eq_sum_sdiff_singleton_add (i := (0 : F)) (by simp), add_comm]
    exact congr_arg _ (sum_congr
      (by ext x; simp [mem_sdiff, mem_singleton, mem_filter]) fun _ _ ↦ rfl)
  linarith [sum_choose_K' (B := B) (i := i)]

/-- Average number of zero coordinates across positions, normalised by `n`. -/
def k [Zero F] (B : Finset (Fin n → F)) : ℚ :=
  (1 : ℚ) / n * ∑ i, K B i 0

omit [Fintype F] in
/-- Hamming weight as a sum of coordinate indicators. -/
lemma hamming_weight_eq_sum [Zero F] {x : Fin n → F} :
    ‖x‖₀ = ∑ i, if x i = 0 then 0 else 1 := by
  rw [hammingNorm, card_filter]
  exact sum_congr rfl fun i _ ↦ ite_not _ _ _

/-- Sum of Hamming weights equals `n · |B|` minus total zero-coordinate counts. -/
@[simp]
lemma sum_hamming_weight_sum [Zero F] :
    ∑ x ∈ B, (‖x‖₀ : ℚ) = n * B.card - ∑ i, K B i 0 := by
  simp only [hamming_weight_eq_sum, Nat.cast_sum, Nat.cast_ite, CharP.cast_eq_zero, Nat.cast_one,
    K_eq_sum, sum_boole, Nat.cast_id]
  simp_rw [card_filter]
  rw [sum_comm, eq_sub_iff_add_eq]
  simp_rw [Nat.cast_sum, Nat.cast_ite]
  conv in Finset.sum _ _ => arg 2; ext; arg 2; ext; rw [← ite_not]
  simp_rw [univ_eq_attach, sum_attach_eq_sum_dite]
  simp only [Nat.cast_one, CharP.cast_eq_zero, dite_eq_ite, Finset.sum_ite_mem, univ_inter]
  rw [← sum_add_distrib]
  simp_rw [← sum_filter, add_comm, sum_filter_add_sum_filter_not]
  simp_all only [sum_const, nsmul_eq_mul, mul_one, card_univ, Fintype.card_fin]

/-- Relation between `k` and the average radius `e`. -/
@[simp]
lemma k_and_e [Zero F] :
    k B = B.card * (n - e B 0) / n := by
  by_cases h_n : n = 0
  · subst n
    simp [k]
  by_cases h_B : B.card = 0
  · have h_empty : B = ∅ := card_eq_zero.mp h_B
    simp [h_empty, k, K, Fi]
  have hB : (B.card : ℚ) ≠ 0 := Nat.cast_ne_zero.2 h_B
  have hH : ((∑ x ∈ B, Δ₀((0 : Fin n → F), x) : ℕ) : ℚ) = n * B.card - ∑ i, K B i 0 := by
    rw [Nat.cast_sum]
    simp only [hammingDist_zero_left]
    exact sum_hamming_weight_sum
  have hn : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.2 h_n
  rw [k, e, hH, mul_sub, ← mul_assoc (B.card : ℚ), mul_one_div_cancel hB, one_mul, eq_div_iff hn,
    mul_right_comm, one_div_mul_cancel hn, one_mul]
  ring

/-- `k / |B|` equals `(n - e) / n`. -/
@[simp]
lemma k_and_e' [Zero F] (h_B : B.card ≠ 0) :
    k B / B.card = (n - e B 0) / n := by
  rw [k_and_e, mul_div_assoc, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.2 h_B)]

/-- Jensen's inequality for `choose_2 ∘ K` at the zero coordinate. -/
@[simp]
lemma k_choose_2 [Zero F] :
    n * choose_2 (k B) ≤ ∑ i, choose_2 (K B i 0) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have hn_pos : (0 : ℚ) < n := by exact_mod_cast hn
  have jensen := ConvexOn.map_sum_le choose_2_convex
    (t := univ (α := Fin n)) (w := fun _ ↦ (n : ℚ)⁻¹) (p := fun i ↦ (K B i 0 : ℚ))
    (fun _ _ ↦ inv_nonneg.mpr hn_pos.le)
    (by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_inv_cancel₀ hn_pos.ne'])
    (fun _ _ ↦ Set.mem_univ _)
  simp only [smul_eq_mul] at jensen
  rw [← mul_sum, ← mul_sum] at jensen
  calc (n : ℚ) * choose_2 (k B) = n * choose_2 ((n : ℚ)⁻¹ * ∑ i, (K B i 0 : ℚ)) := by
        rw [k, one_div, Nat.cast_sum]
    _ ≤ n * ((n : ℚ)⁻¹ * ∑ i, choose_2 (K B i 0)) := mul_le_mul_of_nonneg_left jensen hn_pos.le
    _ = _ := by rw [← mul_assoc, mul_inv_cancel₀ hn_pos.ne', one_mul]

/-- Auxiliary fraction `(|B| - x) / (|F| - 1)`. -/
@[simp, grind]
def aux_frac (B : Finset (Fin n → F)) (x : ℚ) : ℚ :=
  (B.card - x) / (card F - 1)

/-- The average of `aux_frac` over coordinates equals `aux_frac` at `k`. -/
@[simp]
lemma sum_1_over_n_aux_frac_k_i [Zero F] (h_n : 0 < n) :
    (1 : ℚ) / n * ∑ i, aux_frac B (K B i 0) = aux_frac B (k B) := by
  have hn0 : (n : ℚ) ≠ 0 := by exact_mod_cast h_n.ne'
  simp only [aux_frac]
  rw [← sum_div, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, k,
    mul_div_assoc', mul_sub, ← mul_assoc, one_div_mul_cancel hn0, one_mul, Nat.cast_sum]

lemma le_sum_sum_choose_K [Zero F] :
    n * (choose_2 (k B) + (card F - 1) *
    choose_2 ((B.card - k B) / (card F - 1))) ≤ ∑ i, sum_choose_K_i B i := by
  rcases Nat.eq_zero_or_pos n with rfl | h_n
  · simp
  by_cases hsmall : card F ≤ 1
  · have hc : card F = 1 := by have := Fintype.card_pos (α := F); omega
    have : Subsingleton F := Fintype.card_le_one_iff_subsingleton.mp hc.le
    simpa [hc, sum_choose_K_i, Fintype.sum_subsingleton (a := (0 : F))] using
      (k_choose_2 (B := B))
  have h_card : 2 ≤ card F := by omega
  have h_ineq1 : n * choose_2 (k B) ≤ ∑ i, choose_2 (K B i 0) :=
    k_choose_2
  have h_ineq2 : n * ((card F - 1 : ℚ) *
      choose_2 ((B.card - k B) / (card F - 1))) ≤
      ∑ i, ((Fintype.card F - 1 : ℚ) *
        choose_2 ((B.card - K B i 0) / (card F - 1))) := by
    have hc : (0 : ℚ) < card F - 1 := by
      rw [sub_pos, Nat.one_lt_cast]; omega
    have hn0 : (n : ℚ) ≠ 0 := by exact_mod_cast h_n.ne'
    rw [mul_left_comm, ← mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ hc.le
    have h_jensen := choose_2_convex.map_sum_le (t := univ) (w := fun _ : Fin n ↦ (1 / n : ℚ))
      (p := fun i ↦ ((B.card - K B i 0) / (card F - 1) : ℚ)) (fun _ _ ↦ by positivity)
      (by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one_div_cancel hn0])
      (fun _ _ ↦ Set.mem_univ _)
    simp only [smul_eq_mul] at h_jensen
    have hmean : ∑ i, (1 / n : ℚ) * ((B.card - K B i 0) / (card F - 1)) =
        (B.card - k B) / (card F - 1) :=
      (mul_sum _ _ _).symm.trans (sum_1_over_n_aux_frac_k_i h_n)
    rw [← hmean]
    calc (n : ℚ) * choose_2 (∑ i, (1 / n : ℚ) * ((B.card - K B i 0) / (card F - 1)))
        ≤ n * ∑ i, (1 / n : ℚ) * choose_2 ((B.card - K B i 0) / (card F - 1)) :=
          mul_le_mul_of_nonneg_left h_jensen (Nat.cast_nonneg n)
      _ = _ := by rw [← mul_sum, ← mul_assoc, mul_one_div_cancel hn0, one_mul]
  have h_combined : ∑ i : Fin n, sum_choose_K_i B i ≥
      ∑ i : Fin n, (choose_2 (K B i 0) +
      (card F - 1) * choose_2 ((B.card - K B i 0) / (card F - 1))) :=
    sum_le_sum fun i _ ↦ le_trans le_sum_choose_K le_rfl
  rw [sum_add_distrib] at h_combined
  linarith

/-- `F2i B i α` is the set of ordered pairs from `B` that agree at position `i` with value `α`. -/
def F2i (B : Finset (Fin n → F)) (i : Fin n) (α : F) :
    Finset ((Fin n → F) × (Fin n → F)) :=
  {x | x ∈ B ×ˢ B ∧ x.1 ≠ x.2 ∧ x.1 i = α ∧ x.2 i = α}

/-- The sets `F2i B i α` are pairwise disjoint over `α`. -/
lemma F2i_disjoint : Set.PairwiseDisjoint Set.univ (F2i B i) := by
  intros a _ b _ hab
  simp only [disjoint_left, Prod.forall]
  intro x y hxa hxb
  simp only [F2i, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_product] at hxa hxb
  exact hab (hxa.2.2.1.symm.trans hxb.2.2.1)

/-- `|F2i B i α| = K(α) · (K(α) - 1)`. -/
lemma F2i_card {α : F} : (F2i B i α).card = K B i α * (K B i α - 1) := by
  have h : F2i B i α = (Fi B i α).offDiag := by
    ext x
    simp only [F2i, Fi, mem_filter, mem_univ, true_and, mem_product, mem_offDiag]
    tauto
  rw [h, offDiag_card, Nat.mul_sub_one]

/-- `Bi B i` is the set of distinct ordered pairs from `B` agreeing at position `i`. -/
def Bi (B : Finset (Fin n → F)) (i : Fin n) :=
  {x ∈ B ×ˢ B | x.1 ≠ x.2 ∧ x.1 i = x.2 i}

/-- `Bi` decomposes as a disjoint union of `F2i` over all field elements. -/
lemma Bi_biUnion_F2i : Bi B i = univ.biUnion (F2i B i) := by
  ext x
  simp only [Bi, F2i, Finset.mem_filter, Finset.mem_product, Finset.mem_biUnion,
    Finset.mem_univ, true_and]
  constructor
  · rintro ⟨hmem, hne, heq⟩
    exact ⟨x.1 i, hmem, hne, rfl, heq.symm⟩
  · rintro ⟨a, hmem, hne, hxa, hya⟩
    exact ⟨hmem, hne, hxa.trans hya.symm⟩

/-- `|Bi B i| = ∑ α, K(α) · (K(α) - 1)`. -/
lemma Bi_card : (Bi B i).card = ∑ α : F, K B i α * (K B i α - 1) := by
  rw [Bi_biUnion_F2i, card_biUnion (by rw [coe_univ]; exact F2i_disjoint)]
  simp_rw [F2i_card]

/-- `m (m - 1) = 2 · C₂(m)` for a natural number `m`, with truncated subtraction. -/
private lemma cast_mul_pred_eq_two_choose_2 (m : ℕ) : ((m * (m - 1) : ℕ) : ℚ) = 2 * choose_2 m := by
  rcases m with _ | m
  · simp [choose_2]
  · rw [Nat.add_sub_cancel, choose_2]; push_cast; ring

/-- Counting pairs that disagree at position `i` in terms of `choose_2`. -/
lemma sum_of_not_equals :
    ∑ x ∈ B ×ˢ B with x.1 ≠ x.2, (if x.1 i ≠ x.2 i then 1 else 0) =
    2 * choose_2 #B - 2 * ∑ α, choose_2 (K B i α) := by
  rw [sum_boole, filter_not, card_sdiff, inter_eq_left.mpr (filter_subset _ _),
    Nat.cast_sub (card_filter_le _ _), filter_filter]
  have hoff : ({x ∈ B ×ˢ B | x.1 ≠ x.2} : Finset _) = B.offDiag := by
    ext; simp only [mem_filter, mem_product, mem_offDiag, and_assoc]
  rw [hoff]
  change ((#B.offDiag : ℕ) : ℚ) - ((#(Bi B i) : ℕ) : ℚ) = _
  rw [Bi_card, offDiag_card, ← Nat.mul_sub_one, cast_mul_pred_eq_two_choose_2, Nat.cast_sum,
    mul_sum]
  simp only [cast_mul_pred_eq_two_choose_2]

omit [Fintype F] in
/-- Hamming distance as a sum of coordinate indicators. -/
lemma hamming_dist_eq_sum {x y : Fin n → F} :
    Δ₀(x, y) = ∑ i, if x i = y i then 0 else 1 := by
  rw [hammingDist, card_filter]
  exact sum_congr rfl fun i _ ↦ ite_not _ _ _

omit [Fintype F] [DecidableEq F] in
/-- `choose_2` of a code of size `≥ 2` is nonzero. -/
lemma choose_2_card_ne_zero (h : 2 ≤ B.card) : choose_2 ↑B.card ≠ 0 := by
  have hcard : (2 : ℚ) ≤ B.card := by exact_mod_cast h
  exact (div_pos (mul_pos (by linarith) (by linarith)) two_pos).ne'

omit [Fintype F] in
/-- The average distance `d` expressed as a double sum of coordinate disagreements. -/
lemma d_eq_sum :
    2 * choose_2 B.card * d B =
    ∑ i, ∑ x ∈ B ×ˢ B with x.1 ≠ x.2, (if x.1 i ≠ x.2 i then 1 else 0) := by
  by_cases hsmall : B.card ≤ 1
  · have hoff : {x ∈ B ×ˢ B | x.1 ≠ x.2} = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro x hx
      obtain ⟨hx, hne⟩ := mem_filter.mp hx
      exact hne (card_le_one.mp hsmall x.1 (mem_product.mp hx).1
        x.2 (mem_product.mp hx).2)
    have hc : B.card = 0 ∨ B.card = 1 := by omega
    rcases hc with hc | hc <;> simp [hc, choose_2, hoff]
  have h_B : 2 ≤ B.card := by omega
  have hc : 2 * choose_2 (B.card : ℚ) ≠ 0 := mul_ne_zero two_ne_zero (choose_2_card_ne_zero h_B)
  rw [d, ← mul_assoc, mul_one_div_cancel hc, one_mul, Nat.cast_sum, sum_comm]
  refine sum_congr rfl fun y _ ↦ ?_
  rw [hamming_dist_eq_sum, Nat.cast_sum]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [Nat.cast_ite, Nat.cast_zero, Nat.cast_one]
  exact (ite_not _ _ _).symm

/-- Total `choose_2` over all coordinates equals `choose_2(|B|) · (n - d)`. -/
lemma sum_sum_K_i_eq_n_sub_d :
    ∑ i, sum_choose_K_i B i = choose_2 B.card * (n - d B) := by
  have hd_eq_sum : 2 * choose_2 (B.card : ℚ) * d B =
      n * 2 * choose_2 (B.card : ℚ) - 2 * ∑ i, ∑ α, choose_2 (K B i α) := by
    have h_sum : ∑ i, ∑ x ∈ B ×ˢ B with x.1 ≠ x.2,
        (if x.1 i ≠ x.2 i then 1 else 0) =
        2 * choose_2 (B.card : ℚ) * n - 2 * ∑ i, ∑ α, choose_2 (K B i α) := by
      have h_sum_rewrite :
          ∑ i : Fin n, ∑ x ∈ B ×ˢ B with x.1 ≠ x.2,
            (if x.1 i ≠ x.2 i then 1 else 0) =
          ∑ i : Fin n,
            (2 * choose_2 (B.card : ℚ) - 2 * ∑ α : F, choose_2 (K B i α)) :=
        sum_congr rfl fun i _ ↦ sum_of_not_equals |>.trans (by ring)
      rw [h_sum_rewrite, Finset.sum_sub_distrib, mul_sum _ _ _, sum_const,
        Finset.card_fin, nsmul_eq_mul]; ring!
    convert h_sum using 1 <;> ring_nf!
    convert d_eq_sum (B := B) using 1; ring!
  simp only [sum_choose_K_i]
  linear_combination hd_eq_sum / 2

/-- Pre-Johnson bound: convexity yields `n · (C₂(k) + (q-1) · C₂(…)) ≤ C₂(|B|) · (n - d)`. -/
lemma almost_johnson [Zero F] :
    n * (choose_2 (k B) + (card F - 1) *
      choose_2 ((B.card - k B) / (card F - 1))) ≤
    choose_2 B.card * (n - d B) :=
  le_trans le_sum_sum_choose_K
    ((sum_sum_K_i_eq_n_sub_d (B := B)) ▸ le_refl _)

/-- `choose_2`-free form of `almost_johnson`. -/
lemma almost_johnson_choose_2_elimed [Zero F]
    (h_B : 2 ≤ B.card) :
    (k B * (k B - 1) +
      (B.card - k B) * ((B.card - k B) / (card F - 1) - 1)) ≤
    B.card * (B.card - 1) * (n - d B) / n := by
  have h_n : 0 < n := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · have := B.card_le_one_of_subsingleton
      omega
    · exact hn
  have h_card : 2 ≤ card F := by
    by_contra h
    have : Subsingleton F := Fintype.card_le_one_iff_subsingleton.mp (by omega)
    have := B.card_le_one_of_subsingleton
    omega
  have hc : (card F - 1 : ℚ) ≠ 0 := sub_ne_zero_of_ne (by norm_cast; omega)
  have hn : (0 : ℚ) < n := by exact_mod_cast h_n
  have hj := almost_johnson (B := B)
  have hcx : (card F - 1 : ℚ) * ((B.card - k B) / (card F - 1)) = B.card - k B :=
    mul_div_cancel₀ _ hc
  simp only [choose_2] at hj
  rw [le_div_iff₀ hn]
  linear_combination 2 * hj - n * ((B.card - k B) / (card F - 1) - 1) * hcx

/-- LHS of the almost-Johnson bound divided by `|B|` in terms of `e` and `d`. -/
lemma almost_johnson_lhs_div_B_card [Zero F] (h_B : 2 ≤ B.card) :
    (k B * (k B - 1) + (B.card - k B) * ((B.card - k B) / (card F - 1) - 1)) / B.card =
    (1 - e B 0 / n) ^ 2 * B.card + B.card * (e B 0) ^ 2 / ((card F - 1) * n ^ 2) - 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | h_n
  · have := B.card_le_one_of_subsingleton
    omega
  have hM0 : (B.card : ℚ) ≠ 0 := by exact_mod_cast (by omega : B.card ≠ 0)
  have hk : k B = B.card * (1 - e B 0 / n) := by
    rw [k_and_e, mul_div_assoc, sub_div,
      div_self (by exact_mod_cast h_n.ne' : (n : ℚ) ≠ 0)]
  rw [hk, div_eq_iff hM0, ← div_div]
  ring

/-- Unrefined Johnson bound in terms of `e`, `d`, and `|B|`. -/
lemma johnson_unrefined [Zero F]
    (h_B : 2 ≤ B.card) :
    (1 - e B 0 / n) ^ 2 * B.card + B.card * (e B 0) ^ 2 /
      ((card F - 1) * n ^ 2) - 1 ≤
    (B.card - 1) * (1 - d B / n) := by
  rcases Nat.eq_zero_or_pos n with rfl | h_n
  · have := B.card_le_one_of_subsingleton
    omega
  have h_rewrite : (k B * (k B - 1) + (B.card - k B) *
      ((B.card - k B) / (card F - 1) - 1)) / B.card ≤ (B.card - 1) *
      (1 - d B / n) := by
    have this := almost_johnson_choose_2_elimed h_B
    rw [div_le_iff₀ (by positivity)]
    convert this using 1
    rw [one_sub_div (Nat.cast_ne_zero.2 h_n.ne')]
    ring
  convert h_rewrite using 1
  convert almost_johnson_lhs_div_B_card h_B |> Eq.symm using 1

/-- Johnson bound multiplied through by `|B|`. -/
lemma johnson_unrefined_by_M [Zero F]
    (h_B : 2 ≤ B.card) :
    B.card * ((1 - e B 0 / n) ^ 2 + (e B 0) ^ 2 /
      ((card F - 1) * n ^ 2) - 1 + d B / n) ≤ d B / n := by
  suffices B.card * ((1 - e B 0 / n) ^ 2 + e B 0 ^ 2 /
      ((card F - 1) * n ^ 2)) - B.card * (1 - d B / n) + -1 +
    B.card * (1 - d B / n) ≤ (B.card - 1) * (1 - d B / n) by linarith
  exact le_trans (le_of_eq (by ring)) (johnson_unrefined h_B)

/-- Johnson bound scaled by `|F| / (|F| - 1)`. -/
lemma johnson_unrefined_by_M' [Zero F]
    (h_B : 2 ≤ B.card) (h_card : 2 ≤ card F) :
    B.card * (card F / (card F - 1)) *
      ((1 - e B 0 / n) ^ 2 + e B 0 ^ 2 /
        ((card F - 1) * n ^ 2) - 1 + d B / n) ≤
    (card F / (card F - 1)) * d B / n := by
  rw [mul_comm (B.card : ℚ), mul_assoc, ← mul_div]
  exact mul_le_mul_of_nonneg_left (johnson_unrefined_by_M h_B)
    (le_of_lt (div_pos (by exact_mod_cast lt_of_lt_of_le (by decide : 0 < 2) h_card)
      (by linarith [show (2 : ℚ) ≤ (card F : ℚ) from by exact_mod_cast h_card])))

/-- Algebraic identity expressing the Johnson LHS as a difference of squares. -/
lemma johnson_denom [Zero F] :
    (card F / (card F - 1)) *
    ((1 - e B 0 / n) ^ 2 + (e B 0) ^ 2 /
      ((card F - 1) * n ^ 2) - 1 + d B / n) =
    (1 - (card F / (card F - 1)) *
    (e B 0 / n)) ^ 2 - (1 - (card F / (card F - 1)) * (d B / n)) := by
  by_cases hc : card F ≤ 1
  · have hc1 : card F = 1 := by have := Fintype.card_pos (α := F); omega
    simp [hc1]
  have h_card : 2 ≤ card F := by omega
  set c := card F; set c1 := (c : ℚ) - 1
  have n₂ : c1 ≠ 0 := sub_ne_zero.2 (Nat.one_lt_cast.2 h_card).ne'
  suffices c / c1 * (d B / n - 2 * e B 0 / n + c / c1 * e B 0 ^ 2 / n ^ 2) =
      (1 - c / c1 * (e B 0 / n)) ^ 2 - (1 - c / c1 * (d B / n)) by
    rw [← this]
    have : c / c1 = 1 + 1 / c1 := by
      calc
        c / c1 = (c1 + 1) / c1 := by
          congr 1
          simp only [c1]
          ring
        _ = 1 + 1 / c1 := by rw [add_div, div_self n₂]
    rw [this]
    ring_nf
  ring_nf

/-- Johnson bound in squared-deviation form, at the zero vector. -/
lemma johnson_bound₀ [Zero F] (h_B : 2 ≤ B.card) :
    B.card * ((1 - ((card F : ℚ) / (card F - 1)) * (e B 0 / n)) ^ 2 -
      (1 - ((card F : ℚ) / (card F - 1)) * (d B / n))) ≤
    ((card F : ℚ) / (card F - 1)) * d B / n := by
  have h_card : 2 ≤ card F := by
    by_contra h
    have : Subsingleton F := Fintype.card_le_one_iff_subsingleton.mp (by omega)
    have := B.card_le_one_of_subsingleton
    omega
  rw [← johnson_denom, ← mul_assoc]
  exact johnson_unrefined_by_M' h_B h_card

/-- The Johnson bound at an arbitrary centre `v`.

Recentering is done by a coordinatewise transport along `Equiv.piCongrRight` rather than by
the field subtraction `x ↦ x - v`, so no field structure is needed: each `σ i` sends `v i` to
the symbol `0` of `Fin (card F)`, and the transport preserves Hamming distance, hence `e`,
`d`, and cardinalities. -/
protected lemma johnson_bound_lemma {v : Fin n → F} (h_B : 2 ≤ B.card) :
    B.card * ((1 - ((card F : ℚ) / (card F - 1)) * (e B v / n)) ^ 2 -
      (1 - ((card F : ℚ) / (card F - 1)) * (d B / n))) ≤
    ((card F : ℚ) / (card F - 1)) * d B / n := by
  have h_card : 2 ≤ card F := by
    by_contra h
    have : Subsingleton F := Fintype.card_le_one_iff_subsingleton.mp (by omega)
    have := B.card_le_one_of_subsingleton
    omega
  have : NeZero (card F) := ⟨by omega⟩
  set eF : F ≃ Fin (card F) := Fintype.equivFin F with heF
  set σ : Fin n → (F ≃ Fin (card F)) :=
    fun i => eF.trans (Equiv.swap (eF (v i)) 0) with hσ
  set B' : Finset (Fin n → Fin (card F)) := B.image (Equiv.piCongrRight σ) with hB'
  have hv0 : Equiv.piCongrRight σ v = 0 := by
    funext i
    change (σ i) (v i) = 0
    simp only [hσ, Equiv.trans_apply, Equiv.swap_apply_left]
  have hcardF' : card (Fin (card F)) = card F := Fintype.card_fin _
  have hcardB' : B'.card = B.card := card_image_piCongrRight σ B
  have h_e : e B' (Equiv.piCongrRight σ v) = e B v := e_image_piCongrRight σ B v
  have h_d : d B' = d B := d_image_piCongrRight σ B
  rw [← h_e, ← h_d, hv0, ← hcardB']
  -- rewrite `card F` to `card (Fin (card F))` in the numeric factors
  rw [show (card F : ℚ) = (card (Fin (card F)) : ℚ) by rw [hcardF']]
  exact johnson_bound₀ (hcardB' ▸ h_B)

/-- The normalised Hamming distance scaled by `q/(q-1)` stays in `[-1, 1]`. -/
protected lemma abs_one_sub_div_le_one {v a : Fin n → F} :
    |1 - (1 + 1 / ((card F : ℚ) - 1)) * Δ₀(v, a) / n| ≤ 1 := by
  by_cases hc : card F ≤ 1
  · have : Subsingleton F := Fintype.card_le_one_iff_subsingleton.mp hc
    simp [Subsingleton.elim v a]
  have h_card : 2 ≤ card F := by omega
  have hq1 : (1 : ℚ) ≤ card F - 1 := le_sub_iff_add_le.2 (by exact_mod_cast h_card)
  have hc0 : 0 ≤ 1 / ((card F : ℚ) - 1) := one_div_nonneg.2 (zero_le_one.trans hq1)
  have hc1 : 1 / ((card F : ℚ) - 1) ≤ 1 := (div_le_one (zero_lt_one.trans_le hq1)).2 hq1
  have hΔ : (Δ₀(v, a) : ℚ) ≤ n := by
    exact_mod_cast hammingDist_le_card_fintype.trans_eq (Fintype.card_fin n)
  have ht0 : 0 ≤ (1 + 1 / ((card F : ℚ) - 1)) * Δ₀(v, a) / n :=
    div_nonneg (mul_nonneg (add_nonneg zero_le_one hc0) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
  have ht2 : (1 + 1 / ((card F : ℚ) - 1)) * Δ₀(v, a) / n ≤ 1 + 1 :=
    div_le_of_le_mul₀ (Nat.cast_nonneg _) (by positivity)
      (mul_le_mul (add_le_add_right hc1 1) hΔ (Nat.cast_nonneg _) (by positivity))
  exact abs_le.2 ⟨neg_le_sub_iff_le_add.2 ht2, sub_le_self 1 ht0⟩

/-- If `e ≤ n - √(n(n-d))` then `1 - d/n ≤ (1 - e/n)²`. -/
lemma johnson_hyp_implies_div_ineq {n d e : ℕ}
    (h : (e : ℝ) ≤ n - √(n * (n - d))) :
    1 - (d : ℝ) / n ≤ (1 - (e : ℝ) / n) ^ 2 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  by_cases hbig : n < d
  · have hdn : (n : ℝ) ≤ d := by exact_mod_cast hbig.le
    exact (sub_nonpos.mpr ((one_le_div hn').mpr hdn)).trans (sq_nonneg _)
  have h_dn : d ≤ n := Nat.le_of_not_gt hbig
  have hnn : 0 ≤ (n : ℝ) * (n - d) :=
    mul_nonneg (Nat.cast_nonneg _) (sub_nonneg_of_le (mod_cast h_dn))
  have h_mul : (n : ℝ) * (n - d) ≤ (n - e) ^ 2 :=
    (sq_sqrt hnn).symm.trans_le (pow_le_pow_left₀ (sqrt_nonneg _) (by linarith) 2)
  rw [one_sub_div hn'.ne', one_sub_div hn'.ne', div_pow, sq (n : ℝ),
    ← mul_div_mul_left _ _ hn'.ne']
  exact div_le_div_of_nonneg_right h_mul (mul_self_nonneg _)

/-- `1 - √(1 - δ) = (1 / f) (1 - √(1 - f δ))` is impossible for `f > 1`, `0 < δ`, `f δ ≤ 1`. -/
private lemma one_sub_sqrt_ne_of_one_lt {f δ : ℝ} (hf : 1 < f) (hδ : 0 < δ) (hfδ : f * δ ≤ 1)
    (h : 1 - √(1 - δ) = 1 / f * (1 - √(1 - f * δ))) : False := by
  have hδ1 : δ ≤ 1 := (le_mul_of_one_le_left hδ.le hf.le).trans hfδ
  have hs : √(1 - δ) ^ 2 = 1 - δ := sq_sqrt (by linarith)
  have ht : √(1 - f * δ) ^ 2 = 1 - f * δ := sq_sqrt (by linarith)
  have heq : f * (1 - √(1 - δ)) = 1 - √(1 - f * δ) := by
    rw [h, ← mul_assoc, mul_one_div_cancel (zero_lt_one.trans hf).ne', one_mul]
  have key : f * (f - 1) * (1 - √(1 - δ)) ^ 2 = 0 := by
    linear_combination (f * (1 - √(1 - δ)) - 1 - √(1 - f * δ)) * heq + ht - f * hs
  have h0 := (mul_eq_zero.mp key).resolve_left
    (mul_pos (zero_lt_one.trans hf) (by linarith)).ne'
  rw [sub_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp h0) |>.symm] at hs
  linarith

/-- The ratio `e/n` cannot equal `J(q, d/n)` under the Johnson hypothesis. -/
lemma johnson_e_div_ne_J {n d e : ℕ} {q : ℚ}
    (hn_pos : 0 < n) (hd_pos : 0 < d) (hq : 1 < q)
    (h_muln : ((e : ℚ) / n : ℝ) ≤ 1 - ((1 - (d : ℚ) / n) : ℝ).sqrt)
    (h_J_bound : 1 - ((1 - (d : ℚ) / n) : ℝ).sqrt ≤ J q (d / n))
    (hqx : q / (q - 1) * (d / n) ≤ 1) :
    ((e : ℚ) / n : ℝ) ≠ J q (d / n) := by
  intro h_eq
  have hX := le_antisymm h_J_bound (h_eq.symm.le.trans h_muln)
  simp only [J] at hX
  push_cast at hX
  have hq' : (1 : ℝ) < q := by exact_mod_cast hq
  exact one_sub_sqrt_ne_of_one_lt ((one_lt_div (sub_pos.2 hq')).2 (sub_one_lt _))
    (div_pos (by exact_mod_cast hd_pos) (by exact_mod_cast hn_pos))
    (by simpa using (Rat.cast_le (K := ℝ)).mpr hqx) hX

/-- Monotonicity of the quotient `D / (D - 2b + f b²)` in the abstract variables. -/
private lemma worst_case_quot_le {D δ a b f : ℚ} (ha0 : 0 ≤ a) (hba : b ≤ a) (haδ : a ≤ δ)
    (hδD : δ ≤ D) (hfδ : f * δ ≤ 1) (hf : 1 < f) (hδ : 0 < δ)
    (hquad : 0 ≤ δ - 2 * a + a ^ 2) (hden1 : 0 < D - 2 * b + f * b ^ 2) :
    D / (D - 2 * b + f * b ^ 2) ≤ δ / (δ - 2 * a + f * a ^ 2) := by
  have hfa : f * a ≤ 1 := (mul_le_mul_of_nonneg_left haδ (by linarith)).trans hfδ
  have hfb : f * b ≤ f * a := mul_le_mul_of_nonneg_left hba (by linarith)
  have hden2 : 0 < δ - 2 * a + f * a ^ 2 := by
    rcases ha0.eq_or_lt with rfl | ha
    · linarith [mul_nonneg (zero_le_one.trans hf.le) (sq_nonneg (0 : ℚ))]
    · linarith [lt_mul_of_one_lt_left (pow_pos ha 2) hf]
  rw [div_le_div_iff₀ hden1 hden2]
  have h1 : 0 ≤ a * (2 - f * a) := mul_nonneg ha0 (by linarith)
  have h2 : 0 ≤ (a - b) * (2 - f * (a + b)) := mul_nonneg (by linarith) (by linarith)
  linarith [mul_le_mul_of_nonneg_right hδD h1, mul_nonneg hδ.le h2]

/-- Monotonicity of the worst-case Johnson quotient. -/
lemma johnson_worst_case_bound {n : ℕ} {F : Type*} [DecidableEq F]
    {B : Finset (Fin n → F)} {v : Fin n → F} {d e : ℕ} {frac : ℚ}
    (hd_pos : 0 < d) (d_le_n : d ≤ n)
    (h : (e : ℝ) ≤ n - ((n * (n - d)) : ℝ).sqrt)
    (h_d_close_n : frac * (d / n : ℚ) ≤ 1)
    (hfrac_gt1 : (1 : ℚ) < frac)
    (e_ineq : JohnsonBound.e B v ≤ e)
    (d_ineq : (d : ℚ) ≤ JohnsonBound.d B)
    (quad_nonneg : (0 : ℚ) ≤ (d / n : ℚ) - 2 * (e / n : ℚ) + (e / n : ℚ) ^ 2)
    (hden1_pos :
      (0 : ℚ) < JohnsonBound.d B / n - 2 * JohnsonBound.e B v / n +
        frac * (JohnsonBound.e B v / n) ^ 2) :
    (JohnsonBound.d B / n) /
      (JohnsonBound.d B / n - 2 * JohnsonBound.e B v / n +
      frac * (JohnsonBound.e B v / n) ^ 2) ≤
    (d / n) / (d / n - 2 * e / n + frac * (e / n) ^ 2) := by
  have hn_pos : (0 : ℚ) < n := by exact_mod_cast hd_pos.trans_le d_le_n
  have hn0 : (0 : ℚ) ≤ n := hn_pos.le
  have h_e_le_d : (e : ℚ) ≤ d := by
    have hdn : (d : ℝ) ≤ n := by exact_mod_cast d_le_n
    have hsq : (n : ℝ) - d ≤ √(n * (n - d)) :=
      Real.le_sqrt_of_sq_le (by
        rw [sq]
        exact mul_le_mul_of_nonneg_right (sub_le_self _ d.cast_nonneg) (sub_nonneg.2 hdn))
    exact_mod_cast (h.trans (sub_le_sub_left hsq _)).trans_eq (sub_sub_cancel _ _)
  have key := worst_case_quot_le (D := JohnsonBound.d B / n) (δ := d / n) (a := e / n)
    (b := JohnsonBound.e B v / n) (f := frac) (div_nonneg e.cast_nonneg hn0)
    (div_le_div_of_nonneg_right (by exact_mod_cast e_ineq) hn0)
    (div_le_div_of_nonneg_right h_e_le_d hn0) (div_le_div_of_nonneg_right d_ineq hn0)
    h_d_close_n hfrac_gt1 (div_pos (by exact_mod_cast hd_pos) hn_pos) quad_nonneg
    (by rwa [mul_div_assoc] at hden1_pos)
  simpa only [mul_div_assoc] using key

/-- The Johnson denominator is bounded below by `q/(q-1) · d/n - 1`. -/
lemma johnson_den_ge_frac_d {n : ℕ} {F : Type*} [Fintype F] [DecidableEq F]
    {B : Finset (Fin n → F)} {v : Fin n → F} :
    (1 - ((card F : ℚ) / (card F - 1)) * (JohnsonBound.e B v / n)) ^ 2 -
      (1 - ((card F : ℚ) / (card F - 1)) * (JohnsonBound.d B / n)) ≥
    ((card F : ℚ) / (card F - 1)) * (JohnsonBound.d B / n) - 1 := by
  nlinarith [sq_nonneg (1 - ((card F : ℚ) / (card F - 1)) * (JohnsonBound.e B v / n))]

/-- When `q · d / ((q-1) · n) > 1`, there is a positive gap of size `≥ 1/((q-1)·n)`. -/
lemma johnson_gap_frac_d_gt_one {n d : ℕ} {F : Type*} [Fintype F] [DecidableEq F]
    {B : Finset (Fin n → F)}
    (h_d_close_n : ((card F : ℚ) / (card F - 1)) * (d / n : ℚ) > 1)
    (hd_le_dB : (d : ℚ) ≤ JohnsonBound.d B) :
    (1 : ℚ) / ((n : ℚ) * ((card F : ℚ) - 1)) ≤
    ((card F : ℚ) / (card F - 1)) * (JohnsonBound.d B) / n - 1 := by
  have hq2 : 2 ≤ card F := by
    by_contra hq
    have hc : card F = 0 ∨ card F = 1 := by omega
    rcases hc with hc | hc <;> norm_num [hc] at h_d_close_n
  have hn : n ≠ 0 := by
    rintro rfl
    norm_num at h_d_close_n
  have hq1 : (0 : ℚ) < card F - 1 := sub_pos.mpr (by exact_mod_cast hq2)
  have hn : (0 : ℚ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hqn : (0 : ℚ) < (card F - 1) * n := mul_pos hq1 hn
  have h_qd_ge : (card F : ℚ) * d ≥ (card F - 1) * n + 1 := by
    have : (card F : ℚ) * d > (card F - 1) * n := by
      rwa [div_mul_div_comm, gt_iff_lt, one_lt_div hqn] at h_d_close_n
    exact_mod_cast this
  have hD : (card F : ℚ) * d ≤ card F * JohnsonBound.d B :=
    mul_le_mul_of_nonneg_left hd_le_dB (Nat.cast_nonneg _)
  rw [mul_comm (n : ℚ), div_mul_eq_mul_div, div_div, le_sub_iff_add_le, div_add_one hqn.ne',
    div_le_div_iff_of_pos_right hqn]
  linarith

/-- Lower bound on `d/n` when `e = 0`. -/
lemma johnson_den_lb_e_zero {n d : ℕ} {q : ℚ}
    (hq_ge1 : (1 : ℚ) ≤ q) (hd_ge1 : (1 : ℚ) ≤ (d : ℚ)) :
    (1 : ℚ) / (q * (n : ℚ) ^ 2) ≤ (d : ℚ) / n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · simp
  gcongr
  nlinarith [show (n : ℚ) ≥ 1 from by exact_mod_cast hn_pos,
    show (q : ℚ) ≥ 1 from by exact_mod_cast hq_ge1,
    show (d : ℚ) ≥ 1 from by exact_mod_cast hd_ge1]

/-- Lower bound on the Johnson denominator when `e > 0`. -/
lemma johnson_den_lb_e_pos {n d e : ℕ} {q frac : ℚ}
    (he0 : e ≠ 0)
    (one_div_q_le : (1 : ℚ) / q ≤ frac - 1) (hfrac1_pos : (0 : ℚ) < frac - 1)
    (hbase_nonneg : (0 : ℚ) ≤ (d / n : ℚ) - 2 * (e / n : ℚ) + (e / n : ℚ) ^ 2) :
    (1 : ℚ) / (q * (n : ℚ) ^ 2) ≤
    (d / n : ℚ) - 2 * (e / n : ℚ) + frac * (e / n : ℚ) ^ 2 := by
  have h_e_div_n_ge : 1 / (n : ℚ) ^ 2 ≤ (e / n : ℚ) ^ 2 := by
    rw [div_pow]
    exact div_le_div_of_nonneg_right
      (one_le_pow₀ (by exact_mod_cast Nat.one_le_iff_ne_zero.2 he0)) (sq_nonneg _)
  calc (1 : ℚ) / (q * (n : ℚ) ^ 2) = 1 / q * (1 / (n : ℚ) ^ 2) := (one_div_mul_one_div _ _).symm
    _ ≤ (frac - 1) * (e / n : ℚ) ^ 2 :=
      mul_le_mul one_div_q_le h_e_div_n_ge (by positivity) hfrac1_pos.le
    _ ≤ _ := by linarith

/-- `q · d · n ≥ 2` when `q ≥ 2`, `d ≥ 1`, `n ≥ 1`. -/
lemma johnson_qdn_ge_two {q : ℚ} {d n : ℕ}
    (hq : (2 : ℚ) ≤ q) (hd : 1 ≤ d) (hn : 1 ≤ n) :
    (2 : ℚ) ≤ q * (d : ℚ) * (n : ℚ) := by
  have : (1 : ℚ) ≤ (d : ℚ) * (n : ℚ) :=
    by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
  nlinarith

/-- The average pairwise distance `d(B)` is at most `n`. -/
lemma johnson_d_le_n {n : ℕ} {F : Type*} [DecidableEq F]
    {B : Finset (Fin n → F)} :
    JohnsonBound.d B ≤ (n : ℚ) := by
  by_cases hsmall : B.card ≤ 1
  · have hc : B.card = 0 ∨ B.card = 1 := by omega
    rcases hc with hc | hc <;> simp [d, hc, choose_2, Nat.cast_nonneg]
  have h2 : (2 : ℚ) ≤ B.card := by exact_mod_cast (show 2 ≤ B.card by omega)
  have hoff : ({x ∈ B ×ˢ B | x.1 ≠ x.2} : Finset _) = B.offDiag := by
    ext; simp only [mem_filter, mem_product, mem_offDiag, and_assoc]
  have hpairs : ((B.offDiag.card : ℕ) : ℚ) = 2 * choose_2 B.card := by
    rw [offDiag_card, Nat.cast_sub (Nat.le_mul_self _), Nat.cast_mul, choose_2]
    ring
  have hpos : (0 : ℚ) < 2 * choose_2 B.card := by
    rw [← hpairs, offDiag_card, Nat.cast_sub (Nat.le_mul_self _), Nat.cast_mul]
    nlinarith
  have h_sum_le : ∑ x ∈ B.offDiag, Δ₀(x.1, x.2) ≤ B.offDiag.card • n :=
    sum_le_card_nsmul _ _ _ fun _ _ ↦ hammingDist_le_card_fintype.trans_eq (Fintype.card_fin n)
  rw [d, hoff, one_div, inv_mul_le_iff₀ hpos, ← hpairs]
  exact_mod_cast h_sum_le

end

end JohnsonBound
