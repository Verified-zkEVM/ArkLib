/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nico Arqueros
-/
module

public import ArkLib.ProofSystem.Sumcheck.Sum
public import ArkLib.ProofSystem.Sumcheck.ZeroCheckGruen
public import ArkLib.ProofSystem.VanishingCheck.DigitRange

/-!
# Equality-factored Sum-check for a level of the digit range tree

A stage batches `m` parent nodes with coefficients `a`. Each parent has `d` children.
The input claim interpolates the parent tables at a common point `τ`. Each table
multiplies its children at each Boolean index before interpolation. The final claim
evaluates the child interpolants at the challenges `r` before multiplying them.
These two orders of evaluation can differ away from the Boolean cube.

`productSummand` keeps a separate oracle for each child. The degree bound of
`stage d a` is `d` because the equality factors are the weights of the sum.
`childOracles` constructs the multilinear polynomials from the witness table.
`mem_next_stage_language` expresses the following level's input at any point as
a weighted sum of the child evaluations there, in parent order.

With `Codec.omitCoeff 0` the prover sends `d` coefficients per round. The verifier
recovers the constant from the current target. `validAcceptance_stage_iff` identifies
the final claim on any such transcript. `pr_stage_valid_le` bounds the probability of
reaching a true final claim from a fixed false aggregate. At the root, `pr_root_valid_le`
also accounts for drawing the initial point. Both bounds concern a single stage
with fixed oracles. Neither includes a fresh batching challenge or extraction.

## References

* [Dao, Q., Bodaghi, O., Khajehpour, A., Vitto, G., Badakhshan, M., Georghiades, M.,
  Liu, F., Zhang, J., and Thaler, J., *Akita: A High-Performance Lattice-Based
  Polynomial Commitment Scheme*][DBKVBGLZT26], §§3.5 and 6.1.

Parts of this file were produced with OpenAI Codex.
-/

@[expose] public section

namespace VanishingCheck.DigitRange

open CPoly Interactive Sumcheck

variable {R : Type} [CommRing R] {m k : ℕ}

/-- Values on the Boolean cube of the subtree starting at representative `u`. -/
def nodeTable (t : Tree) (w : (Fin k → Fin 2) → R) (u : ℕ) (x : Fin k → Fin 2) : R :=
  t.eval (paired (w x)) u

/-- Pointwise product of the `d` child tables in consecutive blocks of width `t.width`. -/
def parentTable (d : ℕ) (t : Tree) (w : (Fin k → Fin 2) → R) (u : ℕ) (x : Fin k → Fin 2) : R :=
  ∏ j : Fin d, nodeTable t w (u + j.val * t.width) x

/-- Two child blocks form a binary node. -/
theorem parentTable_two (t : Tree) (w : (Fin k → Fin 2) → R) (u : ℕ) :
    parentTable 2 t w u = nodeTable (.binary t) w u :=
  rfl

/-- Four child blocks form a quaternary node. -/
theorem parentTable_four (t : Tree) (w : (Fin k → Fin 2) → R) (u : ℕ) :
    parentTable 4 t w u = nodeTable (.quaternary t) w u :=
  rfl

variable [DecidableEq R]

/-- Child `j` of parent `i` holds the multilinear extension of its own Boolean table.
The parent starts at representative `start i`. -/
def childOracles (d : ℕ) (t : Tree) (w : (Fin k → Fin 2) → R) (start : Fin m → ℕ) :
    Fin m → Fin d → Input R 1 k :=
  fun i j ↦ ⟨CMvPolynomial.MLE (nodeTable t w (start i + j.val * t.width)),
    CMvPolynomial.degreeOf_MLE_le _⟩

/-- A product of `d` multilinear inputs. Fixing a variable fixes it in every child oracle. -/
def productSummand (R : Type) [CommRing R] [DecidableEq R] (d : ℕ) : Summand R d where
  Stmt _ := Unit
  Oracle k := OracleBundle.indexed fun _ : Fin d ↦ input R 1 k
  poly _ o := ⟨∏ j, (o j).val, fun i ↦ by
    rw [congrFun (degreeOf_equiv (S := R)) i, CMvPolynomial.fromCMvPolynomial_prod]
    refine (MvPolynomial.degreeOf_prod_le i _ _).trans ?_
    calc
      _ ≤ ∑ _ : Fin d, 1 := Finset.sum_le_sum fun j _ ↦ by
        rw [← congrFun (degreeOf_equiv (S := R)) i]
        exact (o j).property i
      _ = d := by simp⟩
  fixStmt _ _ := ()
  fixOracle r := OracleMap.tuple fun j ↦ (fixFirstVar r).comp (OracleMap.component _ j)
  poly_fix r _ _ := by
    rw [← CMvPolynomial.partialEvalFirstHom_apply, map_prod]
    rfl

/-- A linear combination of the products at `m` parents with fixed coefficients `a`. -/
def batchSummand (d : ℕ) (a : Fin m → R) : Summand R d :=
  Summand.sum a fun _ ↦ productSummand R d

/-- A stage of degree at most `d` shares one equality point across all `m` parents. -/
def stage (d : ℕ) (a : Fin m → R) : WeightedSummand R d 2 :=
  (batchSummand d a).eqFactored

variable (d : ℕ) (a : Fin m → R) (t : Tree) (w : (Fin k → Fin 2) → R) (start : Fin m → ℕ)

/-- The batched polynomial multiplies child evaluations separately for each parent. -/
theorem eval_batchSummand (r : Fin k → R) :
    ((batchSummand d a).poly (fun _ ↦ ()) (childOracles d t w start)).val.eval r =
      ∑ i, a i * ∏ j : Fin d,
        (CMvPolynomial.MLE (nodeTable t w (start i + j.val * t.width))).eval r := by
  simp only [batchSummand, Summand.sum, productSummand, childOracles, CMvPolynomial.eval_sum,
    CMvPolynomial.eval_mul, CMvPolynomial.eval_C, CMvPolynomial.eval_prod]

private theorem eval_MLE_eq_sum (τ : Fin k → R) (v : (Fin k → Fin 2) → R) :
    (CMvPolynomial.MLE v).eval τ =
      ∑ x : Fin k → Fin 2, (∏ i, ![1 - τ i, τ i] (x i)) * v x := by
  rw [eval_equiv, CMvPolynomial.fromCMvPolynomial_MLE, MvPolynomial.MLE_eval]
  refine Finset.sum_congr rfl fun x _ ↦ congrArg (· * v x) ?_
  rw [MvPolynomial.eqTilde_eq_prod]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  generalize x i = b
  fin_cases b <;> simp

omit [DecidableEq R] in
private theorem boolean_grid (x : Fin k → Fin 2) :
    (![0, 1] : Fin 2 → R) ∘ x = fun i ↦ ((x i : ℕ) : R) := by
  funext i
  rw [Function.comp_apply]
  generalize x i = b
  fin_cases b <;> simp

/-- A stage starts with a linear combination of the parent interpolants at `τ`. -/
theorem mem_stage_language (τ : Fin k → R) (target : R) :
    ((target, (fun _ : Fin m ↦ (), τ)), childOracles d t w start) ∈ (stage d a).language k ↔
      ∑ i, a i * (CMvPolynomial.MLE (parentTable d t w (start i))).eval τ = target := by
  refine ((batchSummand d a).mem_eqFactored_language target (fun _ ↦ ()) τ
    (childOracles d t w start)).trans ?_
  simp only [eval_batchSummand, boolean_grid, CMvPolynomial.eval_MLE_boolean, eval_MLE_eq_sum τ,
    parentTable, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [mul_left_comm]

/-- After fixing every variable to `r`, the final claim multiplies the interpolated child
values at `r` and combines the products with the original coefficients. -/
theorem mem_stage_language_fixStmts (τ r : Fin k → R) (target : R) :
    ((target, (stage d a).fixStmts r (fun _ : Fin m ↦ (), τ)),
      ((stage d a).fixOracles r).f (childOracles d t w start)) ∈ (stage d a).language 0 ↔
      ∑ i, a i * ∏ j : Fin d,
        (CMvPolynomial.MLE (nodeTable t w (start i + j.val * t.width))).eval r = target := by
  refine ((batchSummand d a).mem_eqFactored_language_fixStmts target r (fun _ ↦ ()) τ
    (childOracles d t w start)).trans ?_
  rw [eval_batchSummand]

/-- Index the next level by listing each parent's children in order. -/
def childStarts (d : ℕ) (t : Tree) (start : Fin m → ℕ) (l : Fin (m * d)) : ℕ :=
  let (i, j) := finProdFinEquiv.symm l
  start i + j.val * t.width

/-- Contiguous parents give contiguous children, each covering `t.width` representatives. -/
theorem childStarts_contiguous (d : ℕ) (t : Tree) :
    childStarts d t (fun i : Fin m ↦ i.val * (d * t.width)) =
      fun l ↦ l.val * t.width := by
  funext l
  obtain ⟨⟨i, j⟩, rfl⟩ := finProdFinEquiv.surjective l
  rw [childStarts, Equiv.symm_apply_apply]
  change i.val * (d * t.width) + j.val * t.width = (j.val + d * i.val) * t.width
  ring

/-- A quaternary level at `r` takes a weighted sum of the preceding child evaluations
at `r`, in parent order. The identity holds at any point and for any fixed weights. -/
theorem mem_next_stage_language (a' : Fin (m * d) → R) (r : Fin k → R) (target : R) :
    ((target, (fun _ : Fin (m * d) ↦ (), r)),
      childOracles 4 t w (childStarts d (.quaternary t) start)) ∈ (stage 4 a').language k ↔
      ∑ i, ∑ j, a' (finProdFinEquiv (i, j)) *
        (childOracles d (.quaternary t) w start i j).val.eval r = target := by
  rw [mem_stage_language, ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
  simp only [childStarts, Equiv.symm_apply_apply, parentTable_four, childOracles]

/-- Each leaf value at any challenge point is the interpolant of the paired witness
minus the constant for that leaf's representative. -/
theorem eval_MLE_leaf (u : ℕ) (r : Fin k → R) :
    (CMvPolynomial.MLE (nodeTable .leaf w u)).eval r =
      (CMvPolynomial.MLE (paired ∘ w)).eval r - paired (u : R) := by
  have h : MvPolynomial.MLE (paired ∘ w) - MvPolynomial.C (paired (u : R)) =
      MvPolynomial.MLE (nodeTable .leaf w u) := by
    apply MvPolynomial.eq_MLE_of_degreeOf_le_one_of_eval_zeroOne_eq
    · intro i
      exact (MvPolynomial.degreeOf_sub_le i _ _).trans
        (max_le (MvPolynomial.MLE_degreeOf _ i) (by simp))
    · intro x
      rw [MvPolynomial.eval_sub, MvPolynomial.MLE_eval_zeroOne, MvPolynomial.eval_C]
      rfl
  simp only [eval_equiv, CMvPolynomial.fromCMvPolynomial_MLE, ← h, MvPolynomial.eval_sub,
    MvPolynomial.eval_C]

/-- At the last stage, the final claim depends on just one interpolated value of the
paired witness, shared across all parents and children. -/
theorem mem_leaf_stage_language_fixStmts (τ r : Fin k → R) (target : R) :
    ((target, (stage d a).fixStmts r (fun _ : Fin m ↦ (), τ)),
      ((stage d a).fixOracles r).f (childOracles d .leaf w start)) ∈ (stage d a).language 0 ↔
      ∑ i, a i * ∏ j : Fin d,
        ((CMvPolynomial.MLE (paired ∘ w)).eval r - paired ((start i + j.val : ℕ) : R)) =
          target := by
  rw [mem_stage_language_fixStmts]
  simp only [eval_MLE_leaf, Tree.width, Nat.mul_one]

/-- The number of child blocks at the root. -/
def Base.rootArity : Base → ℕ
  | .b4 | .b16 | .b64 => 2
  | .b8 | .b32 => 4

/-- The subtree at each child of the root. -/
def Base.rootChild : Base → Tree
  | .b4 | .b8 => .leaf
  | .b16 | .b32 => Base.b8.tree
  | .b64 => Base.b32.tree

/-- Splitting the root recovers the product tree of the chosen alphabet. -/
theorem Base.root_cases (b : Base) :
    (b.rootArity = 2 ∧ b.tree = .binary b.rootChild) ∨
    (b.rootArity = 4 ∧ b.tree = .quaternary b.rootChild) := by
  cases b <;> simp [Base.rootArity, Base.rootChild, Base.tree]

/-- The child blocks span exactly the paired representatives of the alphabet. -/
theorem Base.root_width (b : Base) : b.rootArity * b.rootChild.width = b.size / 2 := by
  rw [← b.width_tree]
  rcases b.root_cases with ⟨ha, ht⟩ | ⟨ha, ht⟩ <;> rw [ha, ht] <;> rfl

omit [DecidableEq R] in
/-- The parent table at the root contains the range residual of every witness entry. -/
theorem parentTable_root (b : Base) (w : (Fin k → Fin 2) → R) :
    parentTable b.rootArity b.rootChild w 0 = residual b ∘ w := by
  rcases b.root_cases with ⟨ha, ht⟩ | ⟨ha, ht⟩ <;>
    simp only [ha, parentTable_two, parentTable_four, Function.comp_def, residual, ht] <;> rfl

/-- For every supported base, the single root with coefficient one gives the range sum. -/
theorem mem_root_stage_language (b : Base) (w : (Fin k → Fin 2) → R) (τ : Fin k → R)
    (target : R) :
    ((target, (fun _ : Fin 1 ↦ (), τ)), childOracles b.rootArity b.rootChild w (fun _ ↦ 0)) ∈
      (stage b.rootArity (fun _ : Fin 1 ↦ (1 : R))).language k ↔ rangeSum b w τ = target := by
  rw [mem_stage_language, Fintype.sum_unique, one_mul, parentTable_root, eval_equiv,
    CMvPolynomial.fromCMvPolynomial_MLE, MvPolynomial.MLE_eval, rangeSum_eq]
  rfl

open Interaction OracleComp Probability ProbabilityTheory
open scoped ENNReal NNReal

/-- For every transcript, valid acceptance means the decoded target equals the weighted
sum of products of child evaluations at the challenges. -/
theorem validAcceptance_stage_iff [Nontrivial R] (τ : Fin k → R) (target : R)
    (tr : OracleTranscript ((Codec.omitCoeff 0 : Codec R d).sumcheckProtocolSpec k)) :
    let S := stage d a
    let C := (Codec.omitCoeff 0 : Codec R d)
    let c := (target, (fun _ : Fin m ↦ (), τ))
    let full := S.decodeTranscript C k c tr
    let r := sumcheckChallenges R d k full
    (Choreo.oracleVerifier (S.sumcheckWith C k)).validAcceptance
        (c, childOracles d t w start) tr (S.language 0) ↔
      ∑ i, a i * ∏ j : Fin d,
        (CMvPolynomial.MLE (nodeTable t w (start i + j.val * t.width))).eval r =
      sumcheckTarget R d k target full := by
  intro S C c full r
  refine (S.validAcceptance_sumcheckWith_iff_of_determines C k c _ tr
    (fun _ x ↦ (batchSummand d a).eqFactored_omitCoeff_zero_determines x)).trans ?_
  exact mem_stage_language_fixStmts d a t w start τ r _

/-- If the fixed weighted parent claim is false, a prover facing independent uniform
challenges can reach a true output with probability at most `k * d / |R|`. This conditions
on the chosen batch and does not charge for drawing its coefficients. -/
theorem pr_stage_valid_le [IsDomain R] [Fintype R] [SampleableType R]
    (τ : Fin k → R) (target : R)
    (h : ∑ i, a i * (CMvPolynomial.MLE (parentTable d t w (start i))).eval τ ≠ target)
    {P : OracleTranscript ((Codec.omitCoeff 0 : Codec R d).sumcheckProtocolSpec k) → Type}
    (prover : OracleProverStrategy unifSpec _ P) :
    let S := stage d a
    let C := (Codec.omitCoeff 0 : Codec R d)
    let V := Choreo.oracleVerifier (S.sumcheckWith C k)
    let oracle := StatefulOracle.fresh
      (challengeSpec oracleRoles (C.sumcheckProtocolSpec k))
    let c := (target, (fun _ : Fin m ↦ (), τ))
    Pr{let ⟨_, _, decision⟩ ← oracle.experiment (V.run c (childOracles d t w start) prover)}[
      ∃ out, decision = some out ∧ out ∈ S.language 0] ≤
      (k : ℝ≥0∞) * (((d : ℝ≥0) / Fintype.card R : ℝ≥0) : ℝ≥0∞) := by
  intro S C V oracle c
  let : MeasurableSpace (Outcome oracleRoles (C.sumcheckProtocolSpec k) P
      (OracleVerifier.Output (R × S.Stmt 0) (S.Oracle 0))) := ⊤
  rw [prEvent_eq_evalDist_of_discrete]
  exact (V.nonAdaptiveSoundness_iff oracle _ _ _).mp
    (S.sumcheckWith_nonAdaptiveSoundness C k) P (c, childOracles d t w start)
    (fun hmem ↦ h ((mem_stage_language d a t w start τ target).mp hmem)) prover

variable {F : Type} [Field F] [DecidableEq F]

/-- With the canonical child oracles, the root zero-check asks that every witness
entry belongs to the balanced alphabet. -/
theorem mem_root_zeroCheckLanguage (b : Base) (w : (Fin k → Fin 2) → F) :
    ((fun _ : Fin 1 ↦ ()), childOracles b.rootArity b.rootChild w (fun _ ↦ 0)) ∈
      (batchSummand b.rootArity (fun _ : Fin 1 ↦ (1 : F))).zeroCheckLanguage k ↔
      ∀ x, Balanced b (w x) := by
  refine forall_congr' fun x ↦ ?_
  simp only [eval_batchSummand, boolean_grid, CMvPolynomial.eval_MLE_boolean,
    Fintype.sum_unique, one_mul]
  rw [← parentTable, parentTable_root, Function.comp_apply, residual_eq_zero_iff]

/-- The root reduction samples the equality point before the round challenges. Fix a
table with a digit outside the alphabet. The first draw contributes `k / |F|` to the error.
The rounds contribute `k * d / |F|`, where `d` is the root arity. The output claim about the
canonical child oracles still needs to be checked. -/
theorem pr_root_valid_le [Fintype F] [SampleableType F] (b : Base)
    (w : (Fin k → Fin 2) → F) (hw : ∃ x, ¬ Balanced b (w x))
    {P : OracleTranscript
      ((Codec.omitCoeff 0 : Codec F b.rootArity).gruenZeroCheckReductionProtocolSpec k) → Type}
    (prover : OracleProverStrategy unifSpec _ P) :
    let G := batchSummand b.rootArity (fun _ : Fin 1 ↦ (1 : F))
    let C := (Codec.omitCoeff 0 : Codec F b.rootArity)
    let V := Choreo.oracleVerifier (G.gruenZeroCheckReduction C k)
    let oracle := StatefulOracle.fresh
      (challengeSpec oracleRoles (C.gruenZeroCheckReductionProtocolSpec k))
    Pr{let ⟨_, _, decision⟩ ← oracle.experiment (V.run (fun _ : Fin 1 ↦ ())
        (childOracles b.rootArity b.rootChild w (fun _ ↦ 0)) prover)}[
      ∃ out, decision = some out ∧ out ∈ G.eqFactored.language 0] ≤
      (((k : ℝ≥0) / Fintype.card F : ℝ≥0) : ℝ≥0∞) +
        (k : ℝ≥0∞) * (((b.rootArity : ℝ≥0) / Fintype.card F : ℝ≥0) : ℝ≥0∞) := by
  intro G C V oracle
  obtain ⟨x, hx⟩ := hw
  let : MeasurableSpace (Outcome oracleRoles (C.gruenZeroCheckReductionProtocolSpec k) P
      (OracleVerifier.Output (F × G.eqFactored.Stmt 0) (G.eqFactored.Oracle 0))) := ⊤
  rw [prEvent_eq_evalDist_of_discrete]
  exact (V.nonAdaptiveSoundness_iff oracle _ _ _).mp
    (G.gruenZeroCheckReduction_nonAdaptiveSoundness C k) P
    ((fun _ : Fin 1 ↦ ()), childOracles b.rootArity b.rootChild w (fun _ ↦ 0))
    (fun hmem ↦ hx ((mem_root_zeroCheckLanguage b w).mp hmem x)) prover

end VanishingCheck.DigitRange
