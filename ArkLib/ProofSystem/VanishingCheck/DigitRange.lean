/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nico Arqueros
-/
module

public import ArkLib.Data.CodingTheory.ProximityGenerator.ZeroEvading
public import ArkLib.Data.Lattices.CyclotomicRing.NormBounds.Basic
public import ArkLib.Data.MvPolynomial.NestedEvaluationTree

/-!
# Balanced digit range checks

The map `paired w = w * (w + 1)` sends the digits `j` and `-(j + 1)` to the same value.
A product tree multiplies the resulting `b / 2` factors at each Boolean point. The tree
only sets the evaluation order. The range sum interpolates the resulting residuals.
The alphabet is the image of the integer interval in the field, so the result also
applies when distinct digits coincide in small characteristic.

This file proves the product identity (79), the zero test for (80) on a nested challenge
tree in Lemma 10.37(i), and the probability bound for a fixed witness. `DigitRangeStage.lean`
gives the Sum-check for each product level. Binding the claim on `s̃` to the committed
witness `w` and proving the interactive knowledge error (187) remain open.

## Main results

* `residual_eq_prod` expands the product tree. `residual_eq_zero_iff` identifies its roots
  with the balanced alphabet.
* `rangeSum_eq` expresses the sum as an interpolation with equality weights.
  `rangeSum_eq_zero` shows that a balanced table gives zero at every point.
* `balanced_of_vanishes` shows that vanishing on a challenge tree with distinct sibling
  labels forces every table entry to be balanced.
* `prEvent_rangeSum_eq_zero_le` bounds the probability of a zero sum at a uniform point
  by `n / |F|` if the table has an out-of-range digit.
* `Balanced.map_iff` shows that an injective ring homomorphism preserves and reflects
  membership in the balanced alphabet.
* `valMinAbs_natAbs_le_of_vanishes_map` bounds the centered magnitude of each prime-field
  digit by half the base when the challenges lie in an extension field.
  `valMinAbs_natAbs_le_of_vanishes` specializes this bound to prime-field challenges.

## References

* [Dao, Q., Bodaghi, O., Khajehpour, A., Vitto, G., Badakhshan, M., Georghiades, M.,
  Liu, F., Zhang, J., and Thaler, J., *Akita: A High-Performance Lattice-Based
  Polynomial Commitment Scheme*][DBKVBGLZT26], §6.1, Remark 6.1, equations (79) and (80),
  and Lemma 10.37(i).

Parts of this file were produced with OpenAI Codex.
-/

@[expose] public section

namespace VanishingCheck.DigitRange

open MvPolynomial ProbabilityTheory
open scoped ENNReal

/-- The five digit bases for the balanced alphabet. -/
inductive Base where
  | b4 | b8 | b16 | b32 | b64

/-- A uniform product tree with one arity for each internal level. -/
inductive Tree where
  | leaf
  | binary (child : Tree)
  | quaternary (child : Tree)

/-- The product tree for each base has one leaf per digit pair. -/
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
  CoreDefinitions.eqGenerator E n τ ⬝ᵥ (residual b ∘ w)

/-- The executable sum uses the multilinear equality weights. -/
theorem rangeSum_eq (b : Base) (w : (Fin n → Fin 2) → E) (τ : Fin n → E) :
    rangeSum b w τ =
      ∑ x : Fin n → Fin 2, eqTilde (x : Fin n → E) τ * residual b (w x) := by
  rw [rangeSum, CoreDefinitions.dotProduct_eqGenerator, MLE_eval]
  rfl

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
  simp [rangeSum_eq, h]

/-- If the sum vanishes along every path with two distinct challenges per node,
multilinear interpolation forces every digit into the balanced alphabet. -/
theorem balanced_of_vanishes (b : Base) (w : (Fin n → Fin 2) → F)
    (tree : NestedEvaluationTree F n (fun _ => 2)) (hd : tree.IsDistinct)
    (hv : tree.Vanishes (rangeSum b w)) : ∀ x, Balanced b (w x) := by
  let table := fun x => residual b (w x)
  have hsum : rangeSum b w = fun τ => eval (τ ∘ id) (MLE table) := by
    funext τ
    exact CoreDefinitions.dotProduct_eqGenerator τ table
  rw [hsum] at hv
  have hz := NestedEvaluationTree.eq_zero_of_vanishes_comp (m := 0)
    (fun _ => Nat.zero_lt_succ _) tree (MLE table) id (fun i => (Nat.zero_add i.val).symm)
    (fun i => Nat.lt_succ_of_le (MLE_degreeOf table i)) hd hv
  exact fun x => (residual_eq_zero_iff b _).mp ((MLE_eq_zero_iff table).mp hz x)

/-- If some digit lies outside the alphabet, the range sum vanishes at a uniform point
with probability at most `n / |F|`. -/
theorem prEvent_rangeSum_eq_zero_le [Fintype F] [SampleableType F]
    (b : Base) (w : (Fin n → Fin 2) → F) (hw : ∃ x, ¬ Balanced b (w x)) :
    Pr{let τ ← $ᵗ (Fin n → F)}[rangeSum b w τ = 0] ≤ (n : ℝ≥0∞) / Fintype.card F := by
  obtain ⟨x, hx⟩ := hw
  apply CoreDefinitions.prob_dotProduct_eqGenerator_eq_zero_le (residual b ∘ w)
  exact fun h ↦ hx ((residual_eq_zero_iff b _).mp (congrFun h x))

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

/-- Vanishing on a challenge tree with distinct sibling labels over an extension field
bounds every centered digit of the original prime-field table. -/
theorem valMinAbs_natAbs_le_of_vanishes_map {q : ℕ} [Fact (Nat.Prime q)] {F : Type} [Field F]
    (b : Base) (φ : ZMod q →+* F) (table : (Fin n → Fin 2) → ZMod q)
    (tree : NestedEvaluationTree F n (fun _ ↦ 2)) (hd : tree.IsDistinct)
    (hv : tree.Vanishes (rangeSum b (φ ∘ table))) :
    ∀ x, (table x).valMinAbs.natAbs ≤ b.size / 2 := by
  intro x
  have h := balanced_of_vanishes b (φ ∘ table) tree hd hv x
  exact ((Balanced.map_iff b φ φ.injective (table x)).mp h).valMinAbs_natAbs_le

/-- Vanishing on a prime-field challenge tree with distinct sibling labels bounds
every centered digit of the table. -/
theorem valMinAbs_natAbs_le_of_vanishes {q : ℕ} [Fact (Nat.Prime q)]
    (b : Base) (table : (Fin n → Fin 2) → ZMod q)
    (tree : NestedEvaluationTree (ZMod q) n (fun _ ↦ 2)) (hd : tree.IsDistinct)
    (hv : tree.Vanishes (rangeSum b table)) :
    ∀ x, (table x).valMinAbs.natAbs ≤ b.size / 2 :=
  valMinAbs_natAbs_le_of_vanishes_map b (RingHom.id (ZMod q)) table tree hd hv

end VanishingCheck.DigitRange
