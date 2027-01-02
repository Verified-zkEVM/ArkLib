/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nico Arqueros
-/
module

public import ArkLib.ProofSystem.RingSwitching.Lift.MixedDegree
public import ArkLib.ProofSystem.RingSwitching.Residue.Soundness
public import ArkLib.Data.MvPolynomial.NestedEvaluationTree

/-!
# A public row for the quotient lift

Each ring equation contributes one field row at a shared point. The verifier reads only
the modulus, the public matrix and target representatives and the layout. The layout says
how to recover each coefficient from a fixed table. It can reuse a digit, scale it or sum
several digits. A row of modulus degree $d$ reads $d$ quotient coefficients from the
same table, including any leading zeros.

* `residual_project` identifies the public row with the discrepancy in (116).
* `batch` computes the weights and target in (123) with `Residue.batchValue`.
  The list of rows can include scalar equations and zero padding.
* `prEvent_batch_le_of_not_holds` charges for one false row and one batching challenge.
  `holds_of_trees` proves the interpolation step of Theorem 10.36 on supplied trees.

## From a table to a row

1. Fix the table and its layout. `decode` interprets each window of reads as a
   polynomial. This mathematical view uses Mathlib's noncomputable polynomial
   constructors. The executable verifier works directly with `CPolynomial` and `weight`.
2. At the shared point `a`, `publicRow` multiplies each witness weight by its public
   matrix entry evaluated at `a`. It subtracts the quotient weight times the modulus
   evaluated at `a`. The target is the public right-hand side at the same point.
3. At `τ`, `batch` evaluates each column and the target as multilinear extensions of
   the slot table. The verifier can compute both without the witness or quotient.

| Lean | [DBKVBGLZT26, §§7.3–7.4] |
| --- | --- |
| `a`, `τ` | Evaluation point α and row-batching point τ₁ |
| `Layout.quotient` | Coefficient reads for the quotient in (116) |
| `(batch rows τ).weight` | Public row m_τ₁ of (123) |
| `(batch rows τ).target` | Batched target V_{α,τ₁} of (123) |

The verifier uses dense weights and direct powers. The caller supplies the layout
and the slot assignment. These results do not construct the commitment.

## References

* [Dao, Q., Bodaghi, O., Khajehpour, A., Vitto, G., Badakhshan, M., Georghiades, M.,
  Liu, F., Zhang, J., and Thaler, J., *Akita: A High-Performance Lattice-Based
  Polynomial Commitment Scheme*][DBKVBGLZT26], §§7.3–7.4 and Theorem 10.36.

Parts of this file were produced with OpenAI Codex.
-/

@[expose] public section

namespace RingSwitching.Lift.Batching

open CompPoly Polynomial OracleComp
open scoped ENNReal ProbabilityTheory

variable {R F : Type} [CommRing R] {ι : Type} [Fintype ι] {d n s : ℕ}

/-- Each coefficient is a public linear combination of entries of the digit table. -/
abbrev Reads (R : Type) (ι : Type) (d : ℕ) := Fin d → ι → R

/-- The polynomial represented by the selected digits. This mathematical view uses
Mathlib's noncomputable polynomial constructors. -/
noncomputable def decode (A : Reads R ι d) (w : ι → R) : R[X] :=
  ∑ i, C (w ⬝ᵥ A i) * X ^ i.val

/-- Reading only the first `d` coefficients enforces the quotient degree bound. -/
theorem natDegree_decode_lt (A : Reads R ι d) (w : ι → R) (hd : 0 < d) :
    (decode A w).natDegree < d := by
  refine lt_of_le_of_lt (natDegree_sum_le_of_forall_le _ _ (n := d - 1) ?_) (by omega)
  exact fun i _ ↦ (natDegree_C_mul_X_pow_le _ _).trans (Nat.le_sub_one_of_lt i.isLt)

/-- A table encodes a given polynomial when each coefficient read agrees in the
degree window and the polynomial has no higher coefficients. -/
theorem decode_eq {A : Reads R ι d} {w : ι → R} {p : R[X]} (hp : p.natDegree < d)
    (h : ∀ i, w ⬝ᵥ A i = p.coeff i.val) : decode A w = p := by
  simp only [decode, h]
  rw [Fin.sum_univ_eq_sum_range (fun i ↦ C (p.coeff i) * X ^ i)]
  exact (p.as_sum_range_C_mul_X_pow' hp).symm

section Cyclotomic

open ArkLib.Lattices ArkLib.Lattices.CyclotomicModulus

variable {K : Type} [Field K] [DecidableEq K] (Φ : CyclotomicModulus K) [IsCyclotomic Φ]

/-- Construct a cyclotomic ring element directly from a column's coefficient reads. -/
def readRq (A : Reads K ι Φ.φ.natDegree) (w : ι → K) : Rq Φ :=
  Rq.ofFinCoeff Φ Φ.φ.natDegree fun i ↦ if h : i < Φ.φ.natDegree then w ⬝ᵥ A ⟨i, h⟩ else 0

/-- The canonical representative of the constructed element agrees with the decoded
polynomial. This supplies the encoding condition for each cyclotomic witness column. -/
theorem decode_readRq (A : Reads K ι Φ.φ.natDegree) (w : ι → K) :
    decode A w = (readRq Φ A w).val.toPoly := by
  have h : (Φ.φ.natDegree : WithBot ℕ) ≤ Φ.φ.toPoly.degree := by
    rw [degree_eq_natDegree (IsCyclotomic.monic (Φ := Φ)).ne_zero, CPolynomial.natDegree_toPoly]
  ext j
  rw [← CPolynomial.coeff_toPoly, readRq, Rq.ofFinCoeff_coeff _ _ h, decode, finsetSum_coeff]
  by_cases hj : j < Φ.φ.natDegree
  · rw [Finset.sum_eq_single (⟨j, hj⟩ : Fin Φ.φ.natDegree)]
    · simp [hj]
    · intro i _ hi
      have hne : i.val ≠ j := fun he ↦ hi (Fin.ext he)
      simp [Ne.symm hne]
    · simp
  · have hne (i : Fin Φ.φ.natDegree) : i.val ≠ j := ne_of_lt (i.isLt.trans_le (not_lt.mp hj))
    simp [hj, fun i ↦ Ne.symm (hne i)]

end Cyclotomic

variable [CommRing F]

/-- Weight of each table entry in the evaluation at `a`. -/
def weight (φ : R →+* F) (a : F) (A : Reads R ι d) (x : ι) : F :=
  ∑ i, φ (A i x) * a ^ i.val

/-- Applying the public weights gives the evaluation of the decoded polynomial. -/
theorem row_weight (φ : R →+* F) (a : F) (A : Reads R ι d) (w : ι → R) :
    (φ ∘ w) ⬝ᵥ weight φ a A = evalAt φ a (decode A w) := by
  have hc (x : R) : evalAt φ a (C x) = φ x := by simp [evalAt_apply]
  have hx : evalAt φ a X = a := by simp [evalAt_apply]
  simp only [weight, decode, dotProduct, map_sum, map_mul, hc, map_pow, hx,
    Function.comp_apply, Finset.mul_sum, Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]

/-- The public coefficient layout for a lifted row of width `n` and modulus degree `d`. -/
structure Layout (R : Type) (ι : Type) (n d : ℕ) where
  /-- One coefficient map per witness column. -/
  witness : Fin n → Reads R ι d
  /-- The quotient reads the same table. Its entries may overlap other reads. -/
  quotient : Reads R ι d

/-- A linear equation on a table. Scalar equations use fixed weights and targets.
Zero weights and target give a padding slot. -/
structure Row (F : Type) (ι : Type) where
  /-- Coefficient of each digit. -/
  weight : ι → F
  /-- Right-hand side. -/
  target : F

/-- Move the modulus times the quotient to the left before batching. Only the public
representatives, layout and evaluation point enter this computation. -/
def publicRow (φ : R →+* F) (a : F) (p : CPolynomial R) (M : Fin n → CPolynomial R)
    (y : CPolynomial R) (L : Layout R ι n p.natDegree) : Row F ι where
  weight x := (∑ j, (M j).eval₂Horner φ a * weight φ a (L.witness j) x) -
    p.eval₂Horner φ a * weight φ a L.quotient x
  target := y.eval₂Horner φ a

/-- The discrepancy in the row equation tested by the fused Sum-check. -/
def Row.residual (r : Row F ι) (w : ι → F) : F :=
  w ⬝ᵥ r.weight - r.target

private theorem horner (φ : R →+* F) (a : F) (p : CPolynomial R) :
    p.eval₂Horner φ a = evalAt φ a p.toPoly := by
  rw [CPolynomial.eval₂_horner_eq_eval₂, CPolynomial.eval₂_toPoly, evalAt_apply, eval_map]

variable {r : RingRow R} {w : ι → R}

/-- The table encodes each witness column of the given ring equation. -/
def Encodes (r : RingRow R) (L : Layout R ι r.width r.degree) (w : ι → R) : Prop :=
  ∀ j, decode (L.witness j) w = (r.P.rep (r.z j)).toPoly

/-- Specialize the public computation to the public projections of a `RingRow`. -/
def project (r : RingRow R) (L : Layout R ι r.width r.degree) (φ : R →+* F) (a : F) : Row F ι :=
  publicRow φ a r.P.modulus (fun j ↦ r.P.rep (r.M r.i j)) (r.P.rep (r.y r.i)) L

variable {L : Layout R ι r.width r.degree}

/-- The computed row has the same residual as the lifted equation for any quotient.
The table fixes the quotient polynomial before the point is chosen. -/
theorem residual_project (h : Encodes r L w) (φ : R →+* F) (a : F) :
    (project r L φ a).residual (φ ∘ w) =
      evalAt φ a (r.P.rowSum r.M r.z r.i) - (evalAt φ a (r.P.rep (r.y r.i)).toPoly +
        evalAt φ a r.P.modulus.toPoly * evalAt φ a (decode L.quotient w)) := by
  have weights : (project r L φ a).weight =
      (∑ j, (r.P.rep (r.M r.i j)).eval₂Horner φ a • weight φ a (L.witness j)) -
        r.P.modulus.eval₂Horner φ a • weight φ a L.quotient := by
    ext x
    simp only [project, publicRow, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rfl
  rw [Row.residual, weights, dotProduct_sub, dotProduct_sum]
  simp only [dotProduct_smul, smul_eq_mul, row_weight, project, publicRow,
    Presentation.rowSum, map_sum, map_mul, horner]
  rw [sub_sub, add_comm]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  exact congrArg (fun p ↦ evalAt φ a (r.P.rep (r.M r.i j)).toPoly * evalAt φ a p) (h j)

/-- If the original equation holds and the table carries the honest quotient, every
evaluation point gives a true row. -/
theorem residual_project_eq_zero (h : Encodes r L w) (hr : r.Holds)
    (hq : decode L.quotient w = r.honestQuotient) (φ : R →+* F) (a : F) :
    (project r L φ a).residual (φ ∘ w) = 0 := by
  rw [residual_project h, hq, r.P.rowSum_eq_of_mulVec_eq hr, map_add, map_mul,
    RingRow.honestQuotient, sub_self]

/-- Batch each column and the target with the same multilinear weights. -/
def batch (rows : (Fin s → Fin 2) → Row F ι) (τ : Fin s → F) : Row F ι where
  weight x := Residue.batchValue (fun i ↦ (rows i).weight x) τ
  target := Residue.batchValue (fun i ↦ (rows i).target) τ

/-- Evaluating the batched public row equals batching all individual residuals. -/
theorem residual_batch (rows : (Fin s → Fin 2) → Row F ι) (τ : Fin s → F) (v : ι → F) :
    (batch rows τ).residual v = Residue.batchValue (fun i ↦ (rows i).residual v) τ := by
  simp only [Row.residual, batch, Residue.batchValue, dotProduct, mul_sub,
    Finset.mul_sum, Finset.sum_sub_distrib]
  rw [Finset.sum_comm]
  simp only [mul_left_comm]

/-- Pointwise completeness of the row check, including scalar and padding slots. -/
theorem row_batch (rows : (Fin s → Fin 2) → Row F ι) (τ : Fin s → F) {v : ι → F}
    (h : ∀ i, (rows i).residual v = 0) :
    v ⬝ᵥ (batch rows τ).weight = (batch rows τ).target := by
  apply sub_eq_zero.mp
  change (batch rows τ).residual v = 0
  simp [residual_batch, h, Residue.batchValue]

open MvPolynomial in
/-- At a fixed evaluation point, true batch equations on a full binary tree with distinct
sibling labels force every slot to hold. Labels may depend on the preceding path. -/
theorem rows_of_vanishes [IsDomain F] (rows : (Fin s → Fin 2) → Row F ι) (v : ι → F)
    (tree : NestedEvaluationTree F s (fun _ ↦ 2)) (hd : tree.IsDistinct)
    (hv : tree.Vanishes (fun τ ↦ (batch rows τ).residual v)) :
    ∀ i, (rows i).residual v = 0 := by
  let table := fun i ↦ (rows i).residual v
  have he : (fun τ ↦ (batch rows τ).residual v) = fun τ ↦ eval (τ ∘ id) (MLE table) := by
    funext τ
    rw [residual_batch, Residue.batchValue, CoreDefinitions.dotProduct_eqGenerator]
    rfl
  rw [he] at hv
  have hz := NestedEvaluationTree.eq_zero_of_vanishes_comp (m := 0)
    (fun _ ↦ Nat.zero_lt_succ _) tree (MLE table) id (fun i ↦ (Nat.zero_add i.val).symm)
    (fun i ↦ Nat.lt_succ_of_le (MLE_degreeOf table i)) hd hv
  exact (MLE_eq_zero_iff table).mp hz

variable {F : Type} [Field F]

private theorem card_project {φ : R →+* F} (hφ : Function.Injective φ)
    (h : Encodes r L w) (hr : ¬ r.Holds) {S : Finset F}
    (hS : ∀ a ∈ S, (project r L φ a).residual (φ ∘ w) = 0) :
    S.card < 2 * r.degree := by
  classical
  have hd : 0 < r.degree := by
    rw [RingRow.degree, CPolynomial.natDegree_toPoly]
    exact r.P.natDegree_modulus_pos
  refine lt_of_le_of_lt ?_ (show 2 * r.degree - 1 < 2 * r.degree by omega)
  refine RingRow.card_le_of_not_holds (rows := fun _ : Unit ↦ r)
    (ρ := fun _ ↦ decode L.quotient w) (j := ()) hφ (natDegree_decode_lt _ _ hd) ?_ hr
  intro a ha _
  exact sub_eq_zero.mp ((residual_project h φ a).symm.trans (hS a ha))

/-- If the batch holds on a full binary tree with distinct sibling labels at each of
`2d` distinct points, the original ring equation of degree `d` holds. The table, layout and
slot stay fixed across all paths. -/
theorem holds_of_trees {φ : R →+* F} (hφ : Function.Injective φ)
    (h : Encodes r L w) (rows : F → (Fin s → Fin 2) → Row F ι) (i : Fin s → Fin 2)
    {S : Finset F} (hS : 2 * r.degree ≤ S.card) (hi : ∀ a ∈ S, rows a i = project r L φ a)
    (ht : ∀ a ∈ S, ∃ tree : NestedEvaluationTree F s (fun _ ↦ 2),
      tree.IsDistinct ∧ tree.Vanishes (fun τ ↦ (batch (rows a) τ).residual (φ ∘ w))) :
    r.Holds := by
  by_contra hr
  refine (not_lt_of_ge hS) (card_project hφ h hr fun a ha ↦ ?_)
  obtain ⟨tree, hd, hv⟩ := ht a ha
  rw [← hi a ha]
  exact rows_of_vanishes _ _ tree hd hv i

variable [SampleableType F]

/-- Sample a shared evaluation point, then an independent row challenge. -/
def challenges (F : Type) [SampleableType F] (s : ℕ) : ProbComp (F × (Fin s → F)) := do
  let a ← $ᵗ F
  let τ ← $ᵗ (Fin s → F)
  return (a, τ)

private theorem prEvent_batch (rows : F → (Fin s → Fin 2) → Row F ι) (v : ι → F) :
    Pr{let (a, τ) ← challenges F s}[(batch (rows a) τ).residual v = 0] =
      Pr{let y ← Residue.batch (fun a i ↦ (rows a i).residual v)}[y = 0] := by
  simp only [challenges, Residue.batch, prEvent_norm, residual_batch]

variable [Fintype F]

/-- If one fixed slot encodes a false ring equation, the chance of a true batched row is
at most $(2d-1+s)/|F|$ for that row's degree `d`. Other slots may use different degrees.
The quotient is arbitrary but fixed by the table and the layout before both draws. -/
theorem prEvent_batch_le_of_not_holds {φ : R →+* F} (hφ : Function.Injective φ)
    (h : Encodes r L w) (hr : ¬ r.Holds) (rows : F → (Fin s → Fin 2) → Row F ι)
    (i : Fin s → Fin 2) (hi : ∀ a, rows a i = project r L φ a) :
    Pr{let (a, τ) ← challenges F s}[(batch (rows a) τ).residual (φ ∘ w) = 0] ≤
      ((2 * r.degree - 1 + s : ℕ) : ℝ≥0∞) / Fintype.card F := by
  classical
  rw [prEvent_batch, Nat.cast_add, ENNReal.add_div]
  apply Residue.prEvent_batch_eq_zero_le
  rw [SampleableType.prEvent_uniformSample_le_div_iff]
  refine Nat.le_sub_one_of_lt (card_project hφ h hr ?_)
  intro a ha
  rw [← hi a]
  exact congrFun (Finset.mem_filter.mp ha).2 i

/-- The scalar residual is nonzero at every evaluation point, so only row batching
contributes error. -/
theorem prEvent_batch_le_of_scalar (rows : F → (Fin s → Fin 2) → Row F ι) (i : Fin s → Fin 2)
    (v : ι → F) (hi : ∀ a, (rows a i).residual v ≠ 0) :
    Pr{let (a, τ) ← challenges F s}[(batch (rows a) τ).residual v = 0] ≤
      (s : ℝ≥0∞) / Fintype.card F := by
  rw [prEvent_batch]
  exact Residue.prEvent_batch_eq_zero_le_of_scalar _ i hi

end RingSwitching.Lift.Batching
