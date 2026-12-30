/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nico Arqueros
-/
module

public import ArkLib.Data.Lattices.CyclotomicRing.NormBounds.Basic
public import ArkLib.ProofSystem.RingSwitching.Packing.Batching
public import ArkLib.ProofSystem.Sumcheck.Basic

/-!
# Balanced digit range checks

A product tree pairs each digit $j$ with $-(j+1)$. The weighted sum interpolates the root
values after evaluating the entire tree separately at each Boolean point.
The alphabet is the image of the integer interval in the field, so the result also
applies when distinct digits coincide in small characteristic.

A degree-bounded polynomial represents the range sum in Sum-check if its Boolean
evaluations agree with the weighted residuals.

## Main results

* `balanced_of_vanishes` shows that vanishing on a distinct evaluation tree forces
  every table entry to be balanced.
* `Balanced.map_iff` shows that an injective ring homomorphism preserves and reflects
  membership in the balanced alphabet.
* `valMinAbs_natAbs_le_of_vanishes_map` bounds the centered magnitude of each prime-field
  digit by half the base when the challenges lie in an extension field.
  `valMinAbs_natAbs_le_of_vanishes` specializes this bound to prime-field challenges.

## References

* [Dao, Q., Bodaghi, O., Khajehpour, A., Vitto, G., Badakhshan, M., Georghiades, M.,
  Liu, F., Zhang, J., and Thaler, J., *Akita: A High-Performance Lattice-Based
  Polynomial Commitment Scheme*][DBKVBGLZT26], §6.1, equations (79) and (80), and
  Lemma 10.37(i).

Parts of this file were produced with OpenAI Codex.
-/

@[expose] public section

namespace VanishingCheck.DigitRange

open RingSwitching.Packing MvPolynomial Probability ProbabilityTheory
open scoped NNReal ENNReal

/-- The five common bounds for the digit alphabet. -/
inductive Base where
  | b4 | b8 | b16 | b32 | b64

/-- A uniform product tree with one arity for each internal level. -/
inductive Tree where
  | leaf
  | binary (child : Tree)
  | quaternary (child : Tree)

/-- The product tree for each alphabet pairs two digits at each leaf. -/
def Base.tree : Base → Tree
  | .b4 => .binary .leaf
  | .b8 => .quaternary .leaf
  | .b16 => .binary (.quaternary .leaf)
  | .b32 => .quaternary (.quaternary .leaf)
  | .b64 => .binary (.quaternary (.quaternary .leaf))

/-- Product degrees in order from root to leaves. Leaves have no children. -/
def Tree.degrees : Tree → List ℕ
  | .leaf => [0]
  | .binary t => 2 :: t.degrees
  | .quaternary t => 4 :: t.degrees

/-- Number of paired factors evaluated by a subtree. -/
def Tree.width : Tree → ℕ
  | .leaf => 1
  | .binary t => 2 * t.width
  | .quaternary t => 4 * t.width

variable {E : Type} [CommRing E]

/-- The map identifying the two digits in each pair. -/
def paired (w : E) : E := w * (w + 1)

/-- Evaluate a subtree on the derived value `s`, starting at representative `a`. -/
def Tree.eval (s : E) : Tree → ℕ → E
  | .leaf, a => s - paired (a : E)
  | .binary t, a => ∏ i ∈ Finset.range 2, t.eval s (a + i * t.width)
  | .quaternary t, a => ∏ i ∈ Finset.range 4, t.eval s (a + i * t.width)

private theorem prod_blocks (f : ℕ → E) (a d k : ℕ) :
    (∏ i ∈ Finset.range k, ∏ j ∈ Finset.range d, f (a + i * d + j)) =
      ∏ j ∈ Finset.range (k * d), f (a + j) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.prod_range_succ, ih, Nat.succ_mul, Finset.prod_range_add]
    simp only [Nat.add_assoc]

/-- The children partition a contiguous interval of representatives into equal blocks. -/
theorem Tree.eval_eq_prod (t : Tree) (s : E) (a : ℕ) :
    t.eval s a = ∏ j ∈ Finset.range t.width, (s - paired ((a + j : ℕ) : E)) := by
  induction t generalizing a with
  | leaf => simp [eval, width]
  | binary t ih | quaternary t ih =>
    simp only [eval, width, ih]
    exact prod_blocks (fun j => s - paired (j : E)) a t.width _

/-- The size of the common digit alphabet before mapping to the field. -/
def Base.size : Base → ℕ
  | .b4 => 4
  | .b8 => 8
  | .b16 => 16
  | .b32 => 32
  | .b64 => 64

/-- Each leaf accounts for exactly two integer digits. -/
theorem Base.width_tree (b : Base) : b.tree.width = b.size / 2 := by
  cases b <;> rfl

/-- Root residual of the range check for one witness entry. -/
def residual (b : Base) (w : E) : E := b.tree.eval (paired w) 0

/-- The tree computes the half-length product in the derived value. -/
theorem residual_eq_prod (b : Base) (w : E) :
    residual b w = ∏ j ∈ Finset.range (b.size / 2), (paired w - paired (j : E)) := by
  simp only [residual, Tree.eval_eq_prod, Base.width_tree, Nat.zero_add]

/-- Each derived factor represents the two linear factors indexed by `j` and `-(j + 1)`. -/
theorem paired_sub_paired (w j : E) :
    paired w - paired j = (w - j) * (w - -(j + 1)) := by
  unfold paired
  ring

/-- Membership in the field image of the half-open integer interval $[-b/2,b/2)$. -/
def Balanced (b : Base) (w : E) : Prop :=
  ∃ j : ℕ, j < b.size / 2 ∧ (w = (j : E) ∨ w = -((j : E) + 1))

/-- An injective ring homomorphism preserves and reflects balancedness. -/
theorem Balanced.map_iff {R S : Type} [CommRing R] [CommRing S] (b : Base)
    (φ : R →+* S) (hφ : Function.Injective φ) (x : R) :
    Balanced b (φ x) ↔ Balanced b x := by
  unfold Balanced
  refine exists_congr fun j ↦ and_congr_right fun _ ↦ or_congr ?_ ?_
  · rw [← map_natCast φ j, hφ.eq_iff]
  · rw [← map_natCast φ j, ← map_one φ, ← map_add φ, ← map_neg φ, hφ.eq_iff]

variable {n : ℕ}

/-- Interpolate the table of residuals, multiplying the factors at each Boolean index. -/
def rangeSum (b : Base) (w : (Fin n → Fin 2) → E) (τ : Fin n → E) : E :=
  ∑ x : Fin n → Fin 2,
    (∏ i, ((x i : E) * τ i + (1 - (x i : E)) * (1 - τ i))) * residual b (w x)

/-- The executable sum uses the multilinear equality weights. -/
theorem rangeSum_eq (b : Base) (w : (Fin n → Fin 2) → E) (τ : Fin n → E) :
    rangeSum b w τ =
      ∑ x : Fin n → Fin 2, eqTilde (x : Fin n → E) τ * residual b (w x) := by
  simp only [rangeSum, eqTilde_eq_prod]

/-- Agreement at Boolean points suffices to present the range sum as a Sum-check claim. -/
theorem mem_sumcheckLang_iff_rangeSum_eq {deg : ℕ} (b : Base) (w : (Fin n → Fin 2) → E)
    (τ : Fin n → E) (p : Sumcheck.Input E deg n)
    (hp : ∀ x : Fin n → Fin 2, p.val.eval ((fun i : Fin 2 ↦ (i : E)) ∘ x) =
      eqTilde (x : Fin n → E) τ * residual b (w x)) (t : E) :
    (t, p) ∈ Sumcheck.sumcheckLang deg (fun i : Fin 2 ↦ (i : E)) n ↔
      rangeSum b w τ = t := by
  simp only [Sumcheck.sumcheckLang, Set.mem_ofPred_eq, hp, rangeSum_eq]

section Field

variable {F : Type} [Field F]

/-- A root residual vanishes exactly on the balanced alphabet. -/
theorem residual_eq_zero_iff (b : Base) (w : F) :
    residual b w = 0 ↔ Balanced b w := by
  simp only [residual_eq_prod, Finset.prod_eq_zero_iff, Finset.mem_range,
    paired_sub_paired, mul_eq_zero, sub_eq_zero, Balanced]

/-- A balanced witness passes at every challenge point. -/
theorem rangeSum_eq_zero (b : Base) (w : (Fin n → Fin 2) → F)
    (hw : ∀ x, Balanced b (w x)) (τ : Fin n → F) : rangeSum b w τ = 0 := by
  have h x := (residual_eq_zero_iff b (w x)).mpr (hw x)
  simp [rangeSum, h]

/-- If the sum vanishes along every path with two distinct challenges per node,
multilinear interpolation forces every digit into the balanced alphabet. -/
theorem balanced_of_vanishes (b : Base) (w : (Fin n → Fin 2) → F)
    (tree : NestedEvaluationTree F n (fun _ => 2)) (hd : tree.IsDistinct)
    (hv : tree.Vanishes (rangeSum b w)) : ∀ x, Balanced b (w x) := by
  let table := fun x => residual b (w x)
  have hsum : rangeSum b w = fun τ => eval (τ ∘ id) (MLE table) := by
    funext τ
    rw [rangeSum_eq, MLE_eval]
    rfl
  rw [hsum] at hv
  have hz := NestedEvaluationTree.eq_zero_of_vanishes_comp (m := 0)
    (fun _ => Nat.zero_lt_succ _) tree (MLE table) id (fun i => (Nat.zero_add i.val).symm)
    (fun i => Nat.lt_succ_of_le (MLE_degreeOf table i)) hd hv
  exact fun x => (residual_eq_zero_iff b _).mp ((MLE_eq_zero_iff table).mp hz x)

/-- A fixed witness with any out-of-range digit passes a uniform challenge
with probability at most the number of coordinates divided by the field size. -/
theorem pr_rangeSum_eq_zero_le [Fintype F] [SampleableType F]
    (b : Base) (w : (Fin n → Fin 2) → F) (hw : ∃ x, ¬ Balanced b (w x)) :
    Pr{let τ ← $ᵗ (Fin n → F)}[rangeSum b w τ = 0] ≤
      ((n : ℝ≥0) / (Fintype.card F : ℝ≥0) : ℝ≥0) := by
  obtain ⟨x, hx⟩ := hw
  have hne : (fun y => residual b (w y)) ≠ fun _ => 0 :=
    fun h => hx ((residual_eq_zero_iff b _).mp (congrFun h x))
  refine (prEvent_congr _ _ _ fun τ => ?_).trans_le
    ((BatchingStrategy.eqFold F n).separates _ _ hne)
  rw [rangeSum_eq]
  simp only [mul_zero, Finset.sum_const_zero]
  rfl

end Field

/-- A balanced digit has a centered representative of magnitude at most half the base,
even if several digits represent the same residue. -/
theorem Balanced.valMinAbs_natAbs_le {q : ℕ} {b : Base} {x : ZMod q} (h : Balanced b x) :
    x.valMinAbs.natAbs ≤ b.size / 2 := by
  rcases h with ⟨j, hj, rfl | rfl⟩
  · exact (ArkLib.Lattices.CyclotomicModulus.valMinAbs_natAbs_le (j : ℤ) (by simp)).trans
      (by simpa using hj.le)
  · exact (ArkLib.Lattices.CyclotomicModulus.valMinAbs_natAbs_le (-↑(j + 1 : ℕ)) (by simp)).trans
      (by simpa only [Int.natAbs_neg, Int.natAbs_natCast] using Nat.succ_le_of_lt hj)

/-- Vanishing on a distinct tree over an extension field bounds the centered digits
of the original prime-field table. -/
theorem valMinAbs_natAbs_le_of_vanishes_map {q : ℕ} [Fact (Nat.Prime q)] {F : Type} [Field F]
    {U : Type*} {d : ℕ} (b : Base) (φ : ZMod q →+* F) (table : (Fin n → Fin 2) → ZMod q)
    (loc : U × Fin d → Fin n → Fin 2) (tree : NestedEvaluationTree F n (fun _ ↦ 2))
    (hd : tree.IsDistinct) (hv : tree.Vanishes (rangeSum b (φ ∘ table))) :
    ∀ u a, (table (loc (u, a))).valMinAbs.natAbs ≤ b.size / 2 := by
  intro u a
  have h := balanced_of_vanishes b (φ ∘ table) tree hd hv (loc (u, a))
  exact ((Balanced.map_iff b φ φ.injective (table (loc (u, a)))).mp h).valMinAbs_natAbs_le

/-- Vanishing on a distinct tree bounds the centered digits read through any index map.
Multiple digit positions may read the same entry. -/
theorem valMinAbs_natAbs_le_of_vanishes {q : ℕ} [Fact (Nat.Prime q)] {U : Type*} {d : ℕ}
    (b : Base) (table : (Fin n → Fin 2) → ZMod q) (loc : U × Fin d → Fin n → Fin 2)
    (tree : NestedEvaluationTree (ZMod q) n (fun _ ↦ 2)) (hd : tree.IsDistinct)
    (hv : tree.Vanishes (rangeSum b table)) :
    ∀ u a, (table (loc (u, a))).valMinAbs.natAbs ≤ b.size / 2 :=
  valMinAbs_natAbs_le_of_vanishes_map b (RingHom.id (ZMod q)) table loc tree hd hv

end VanishingCheck.DigitRange
