/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nico Arqueros
-/
module

public import ArkLib.Commitments.Functional.Akita.TraceFold
public import ArkLib.ProofSystem.VanishingCheck.DigitRangeLift

/-!
# Batching the evaluation-trace fold

`Plan.rows` lays out the ring rows, the scalar opening and zero padding on a Boolean
cube. Only ring rows have quotient segments. Their widths depend on the native degree
and the scheduled digit count as in (76) and (348). The prover fixes one table before
the shared point and the batching coordinates are drawn.

## From the fold to the fused check

1. The first quotient starts at `Shape.quotientStart`. For each ring row,
   `Instance.quotientRead` reads one segment with the row's native coefficient
   width. `Plan.quotient_lt` puts every address inside the table.
2. At α, `Plan.rows` evaluates the ring rows in Figure 5 order. The next slot
   holds the scalar equation unchanged. The remaining slots have zero weights
   and target. These are padding equations, independent of unused table cells.
3. At τ₁, `batch` combines these slots into the public row and target of (123).
   The verifier in `Fusion.lifted` sends (α, τ₁) to the prover before the range
   tree draws τ₀. Figure 6 (p. 59) and Figure 4, step 4 draw α, τ₀, τ₁.
   The fixed-table bound is unchanged because the draws are independent and
   uniform and no prover message intervenes. The range tree produces a paired
   evaluation claim. The fused Sum-check checks it and the row on the same table.

## Results and scope

* `Plan.rows_complete` assumes the table contains the honest quotients.
* `Plan.holds_of_trees` recovers the fold from full binary trees with distinct sibling labels.
* `Plan.prEvent_batch_le` charges once for a failed equation, regardless of the number
  of ring rows or the quotient digits. `Plan.nonAdaptiveSoundness` bounds acceptance
  with a true final evaluation for every prover of the entire lifted script.

The computations use dense linear reads. The table size and slot count can exceed
the minimum. The row checks ignore unused cells. They do not enforce zero padding
of the committed table or produce an opening proof.

## References

* [Dao, Q., Bodaghi, O., Khajehpour, A., Vitto, G., Badakhshan, M., Georghiades, M.,
  Liu, F., Zhang, J., and Thaler, J., *Akita: A High-Performance Lattice-Based
  Polynomial Commitment Scheme*][DBKVBGLZT26], §§7.2–7.4 and Appendix L.2.

Parts of this file were produced with OpenAI Codex.
-/

@[expose] public section

namespace Akita.TraceFold

open ArkLib.Lattices ArkLib.Lattices.CyclotomicModulus
open RingSwitching.Lift RingSwitching.Lift.Batching OracleComp
open VanishingCheck.DigitRange.Fusion (Cube)
open scoped ENNReal ProbabilityTheory

variable {q : ℕ} [Fact (Nat.Prime q)] {k s : ℕ} {p : Shape} {E : Type} [Field E]

namespace Equation

variable (r : Equation q k) (Q : Column q k r.exponent)

/-- Quotient digits accompany the columns of exactly one equation. -/
def layout : Layout (ZMod q) (Cube k) r.width
    (powTwoCyclotomic (R := ZMod q) r.exponent).φ.natDegree :=
  ⟨r.columns, Q⟩

/-- All witness columns decode to the representatives used in the native equation. -/
theorem encodes (w : Cube k → ZMod q) : Encodes (r.atTable w) (r.layout Q) w :=
  fun j ↦ decode_readRq _ (r.columns j) w

/-- Compute a row from public data before reading the table. -/
def evaluated (φ : ZMod q →+* E) (a : E) : Row E (Cube k) :=
  publicRow φ a (powTwoCyclotomic (R := ZMod q) r.exponent).φ
    (fun j ↦ (r.coeff j).val) r.target.val (r.layout Q)

/-- The public computation agrees with projection for every substituted table. -/
theorem evaluated_eq (φ : ZMod q →+* E) (a : E) (w : Cube k → ZMod q) :
    r.evaluated Q φ a = project (r.atTable w) (r.layout Q) φ a := rfl

end Equation

namespace Shape

variable (p : Shape) (Q : Fin p.ringCount → Encoding)

/-- Address after the first `n` quotient segments, starting at the end of the main prefix. -/
def quotientOffset (n : ℕ) : ℕ :=
  p.quotientStart + ∑ j : Fin p.ringCount,
    if j.val < n then (Q j).depth.val * 2 ^ p.exponent j else 0

/-- Consecutive quotient segments meet exactly, including when the native dimension changes. -/
theorem quotientOffset_succ (i : Fin p.ringCount) :
    p.quotientOffset Q (i.val + 1) = p.quotientOffset Q i.val +
      (Q i).depth.val * 2 ^ p.exponent i := by
  have step (j : Fin p.ringCount) (z : ℕ) :
      (if j.val < i.val + 1 then z else 0) =
      (if j.val < i.val then z else 0) + (if j = i then z else 0) := by
    split_ifs <;> omega
  simp only [quotientOffset, step, Finset.sum_add_distrib, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, Nat.add_assoc]

/-- No quotient segment overlaps a later one. -/
theorem quotientOffset_mono : Monotone (p.quotientOffset Q) := by
  intro i j hij
  apply Nat.add_le_add_left
  apply Finset.sum_le_sum
  intro l _
  split_ifs <;> omega

end Shape

namespace Instance

variable (x : Instance q p) (k : ℕ) (Q : Fin p.ringCount → Encoding)

/-- Within a quotient digit, the ring coefficient changes fastest. -/
def quotientRead (i : Fin p.ringCount) : Column q k (x.equations (k := k) i).exponent :=
  fun j t ↦ ∑ u : Fin (Q i).depth.val, ((Q i).base : ZMod q) ^ u.val *
    cell q k (p.quotientOffset Q i.val + u.val * 2 ^ p.exponent i +
      j.val) t

end Instance

/-- The public data and schedule for a table of `2^k` digits and a batch of `2^s` slots.
The scalar slot follows the last quotient-bearing row. -/
structure Plan (q : ℕ) [Fact (Nat.Prime q)] (p : Shape) (E : Type) [Field E] (k s : ℕ) where
  /-- Public challenge, matrices and payloads. -/
  inst : Instance q p
  /-- Public scalar opening data. -/
  opening : Opening q p E
  /-- The schedule chooses a radix and digit count for each ring row. -/
  quotient : Fin p.ringCount → Encoding
  /-- The table fits the main prefix and every quotient digit. -/
  space : p.quotientOffset quotient p.ringCount ≤ 2 ^ k
  /-- There is room for every ring row and the scalar row. -/
  slots : p.ringCount < 2 ^ s

namespace Plan

variable (P : Plan q p E k s) (φ : ZMod q →+* E)

/-- Each coefficient of each quotient digit fits in the table, including the
last coefficient of the final segment. -/
theorem quotient_lt (i : Fin p.ringCount) (u : Fin (P.quotient i).depth.val)
    (j : Fin (2 ^ p.exponent i)) :
    p.quotientOffset P.quotient i.val +
      u.val * 2 ^ p.exponent i + j.val < 2 ^ k := by
  apply lt_of_lt_of_le _ P.space
  apply lt_of_lt_of_le (b := p.quotientOffset P.quotient (i.val + 1))
  · rw [Shape.quotientOffset_succ, Nat.add_assoc]
    apply Nat.add_lt_add_left
    have h := Nat.mul_le_mul_right (2 ^ p.exponent i) u.isLt
    rw [Nat.succ_mul] at h
    exact lt_of_lt_of_le (Nat.add_lt_add_left j.isLt _) h
  · exact p.quotientOffset_mono P.quotient i.isLt

/-- Slot of a ring equation in the batch. -/
def ringSlot (i : Fin p.ringCount) : Cube s :=
  finFunctionFinEquiv.symm ⟨i.val, i.isLt.trans P.slots⟩

/-- Slot of the unique scalar equation. -/
def scalarSlot : Cube s := finFunctionFinEquiv.symm ⟨p.ringCount, P.slots⟩

/-- Evaluate the ring equations at one point, append the scalar equation unchanged,
and fill unused slots with zero equations. -/
def rows (a : E) (i : Cube s) : Row E (Cube k) :=
  let n := (finFunctionFinEquiv i).val
  if h : n < p.ringCount then
    (P.inst.equations ⟨n, h⟩).evaluated (P.inst.quotientRead k P.quotient ⟨n, h⟩) φ a
  else if n = p.ringCount then P.opening.scalar φ else ⟨0, 0⟩

/-- Evaluating a ring slot uses just that row's quotient. -/
theorem rows_ring (a : E) (i : Fin p.ringCount) (w : Cube k → ZMod q) :
    P.rows φ a (P.ringSlot i) = project ((P.inst.equations i).atTable w)
      ((P.inst.equations i).layout (P.inst.quotientRead k P.quotient i)) φ a := by
  unfold rows ringSlot
  rw [Equiv.apply_symm_apply]
  dsimp only
  rw [dite_eq_left i.isLt]
  exact Equation.evaluated_eq _ _ φ a w

/-- Changing the evaluation point leaves the scalar slot unchanged. -/
theorem rows_scalar (a : E) : P.rows φ a P.scalarSlot = P.opening.scalar φ := by
  simp only [rows, scalarSlot, Equiv.apply_symm_apply, lt_self_iff_false, ↓reduceDIte, ite_true]

/-- The four ring families and the scalar equation on one table. -/
def Holds (w : Cube k → ZMod q) : Prop :=
  P.inst.Holds w ∧ P.opening.Holds φ w

/-- The table's quotient digits recompose to the honest polynomials of the ring equations. -/
def Honest (w : Cube k → ZMod q) : Prop :=
  ∀ i, decode (P.inst.quotientRead k P.quotient i) w =
    ((P.inst.equations i).atTable w).honestQuotient

variable {w : Cube k → ZMod q}

/-- A true fold with honest quotients satisfies the whole row table at every point. -/
theorem rows_complete (h : P.Holds φ w) (hq : P.Honest w) (a : E) (i : Cube s) :
    (P.rows φ a i).residual (φ ∘ w) = 0 := by
  unfold rows
  dsimp only
  split
  · rename_i hi
    let j : Fin p.ringCount := ⟨_, hi⟩
    exact residual_project_eq_zero ((P.inst.equations j).encodes _ w)
      ((P.inst.equations_iff w).mpr h.1 j) (hq j) φ a
  · split
    · exact (P.opening.scalar_iff φ w).mpr h.2
    · simp [Row.residual]

private theorem degree_le (i : Fin p.ringCount) (w : Cube k → ZMod q) :
    ((P.inst.equations i).atTable w).degree ≤ 2 ^ p.a := by
  change (powTwoCyclotomic (R := ZMod q) (P.inst.equations (k := k) i).exponent).φ.natDegree ≤ _
  rw [powTwoCyclotomic_natDegree]
  exact Nat.pow_le_pow_right (by decide) (P.inst.exponent_le i)

/-- Recover all five equations for a fixed table. Each of the distinct evaluation
points can have its own full binary tree of batching challenges with distinct sibling labels. -/
theorem holds_of_trees {S : Finset E} (hS : 2 * 2 ^ p.a ≤ S.card)
    (ht : ∀ a ∈ S, ∃ tree : NestedEvaluationTree E s (fun _ ↦ 2),
      tree.IsDistinct ∧ tree.Vanishes (fun τ ↦ (batch (P.rows φ a) τ).residual (φ ∘ w))) :
    P.Holds φ w := by
  constructor
  · apply (P.inst.equations_iff w).mp
    intro i
    exact Batching.holds_of_trees φ.injective ((P.inst.equations i).encodes _ w)
      (P.rows φ) (P.ringSlot i) ((Nat.mul_le_mul_left _ (P.degree_le i w)).trans hS)
      (fun a _ ↦ P.rows_ring φ a i w) ht
  · obtain ⟨a, ha⟩ := Finset.card_pos.mp (lt_of_lt_of_le (by positivity) hS)
    obtain ⟨tree, hd, hv⟩ := ht a ha
    have hs := rows_of_vanishes _ _ tree hd hv P.scalarSlot
    rwa [P.rows_scalar, Opening.scalar_iff] at hs

open Interactive VanishingCheck.DigitRange VanishingCheck.DigitRange.Fusion

/-- Every coefficient table mapping to the input satisfies the four ring families and
the scalar equation. The caller must establish that the input lies in the image of `φ`. -/
def foldInput : Set (Unit × (Reduction.table E k).Data) :=
  {x | ∀ w, φ ∘ w = x.2 → P.Holds φ w}

/-- On embedded tables, the input language is exactly the fold relation. -/
theorem mem_foldInput_iff (w : Cube k → ZMod q) :
    ((), φ ∘ w) ∈ P.foldInput φ ↔ P.Holds φ w := by
  refine ⟨fun h ↦ h w rfl, fun h v hv ↦ ?_⟩
  have he : v = w := funext fun i ↦ φ.injective (congrFun hv i)
  exact he.symm ▸ h

variable [Fintype E] [SampleableType E]

/-- The scalar equation is independent of α. If it fails, only batching contributes error. -/
theorem prEvent_batch_le_of_scalar (h : ¬ P.opening.Holds φ w) :
    Pr{let (a, τ) ← challenges E s}[(batch (P.rows φ a) τ).residual (φ ∘ w) = 0] ≤
      (s : ℝ≥0∞) / Fintype.card E := by
  apply Batching.prEvent_batch_le_of_scalar _ P.scalarSlot
  intro a
  rwa [P.rows_scalar, Ne, Opening.scalar_iff]

/-- If any of the five equations fails, the batch passes with probability at most
`(2 * d_A - 1 + s) / |E|`. The table is fixed before both draws. No assumption on the
quotients is needed. -/
theorem prEvent_batch_le (h : ¬ P.Holds φ w) :
    Pr{let (a, τ) ← challenges E s}[(batch (P.rows φ a) τ).residual (φ ∘ w) = 0] ≤
      ((2 * 2 ^ p.a - 1 + s : ℕ) : ℝ≥0∞) / Fintype.card E := by
  by_cases hs : P.opening.Holds φ w
  · have hf : ¬ ∀ i, ((P.inst.equations i).atTable w).Holds :=
      fun he ↦ h ⟨(P.inst.equations_iff w).mp he, hs⟩
    obtain ⟨i, hi⟩ := not_forall.mp hf
    refine (prEvent_batch_le_of_not_holds φ.injective ((P.inst.equations i).encodes _ w)
      hi (P.rows φ) (P.ringSlot i) (fun a ↦ P.rows_ring φ a i w)).trans
      (ENNReal.div_le_div_right (Nat.cast_le.mpr ?_) _)
    have := P.degree_le i w
    omega
  · exact (P.prEvent_batch_le_of_scalar φ hs).trans
      (ENNReal.div_le_div_right (Nat.cast_le.mpr (Nat.le_add_left _ _)) _)

/-- For every prover, a false fold adds the batch error to the range and fusion
errors for acceptance with a true final evaluation. The verifier draws the row
challenges as part of the script. -/
theorem nonAdaptiveSoundness [DecidableEq E] (I : Finset (Cube k)) (b : Base) :
    (Choreo.oracleVerifier (lifted (P.rows φ) I b)).nonAdaptiveSoundness
      (P.foldInput φ) (output E k)
      (((2 * 2 ^ p.a - 1 + s + (Reduction.numerator k b + numerator I) : ℕ) : ℝ≥0∞) /
        Fintype.card E) := by
  apply lifted_nonAdaptiveSoundness
  intro v hv
  simp only [foldInput, Set.mem_ofPred_eq] at hv
  push Not at hv
  obtain ⟨w, rfl, hw⟩ := hv
  exact P.prEvent_batch_le φ hw

end Plan
end Akita.TraceFold
