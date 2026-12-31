/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nico Arqueros
-/

import ArkLib.ProofSystem.VanishingCheck.DigitRangeStage

/-!
# Digit range Sum-check examples

For base four over `ZMod 17`, take the XOR table. The residual vanishes everywhere
on the cube. At `(2, 3)` the interpolated paired value is `3` and the two leaf values
multiply to `3`. Pairing the interpolated witness instead gives `8`.

At the second level of the base sixteen tree there are two products of four factors.
At Boolean index `0` their values are `(0, 8)`, and at `1` they are `(15, 0)`.
With weights `(1, 3)`, the weighted sum interpolates to `14` at `3`. Evaluating the
leaves first at that same point gives products `(6, 11)` and weighted sum `5`.

For the invalid one-variable table `(0, 2)`, the product is `6X(6X − 2)`. At
`τ = 0` the prover sends this polynomial. Otherwise it sends `24X(X − 1)`, which
agrees with the product only at `0` and `-1`. Thus the false aggregate reaches a
true output on exactly two of the seventeen challenges for each nonzero `τ`.

For prime `q`, a digit table over `ZMod q` and a ring homomorphism into a challenge field `E`,
the root language characterizes the original balanced digits. The homomorphism is injective
because `ZMod q` is a field. The centered bounds of the digits use `ZMod q`, while the
probability bound for an invalid digit uses the size of `E`.

Parts of this file were produced with OpenAI Codex.
-/

open CPoly Interactive Interaction OracleComp Sumcheck VanishingCheck.DigitRange

/--
info: 'VanishingCheck.DigitRange.pr_stage_valid_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms VanishingCheck.DigitRange.pr_stage_valid_le

/--
info: 'VanishingCheck.DigitRange.pr_root_valid_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms VanishingCheck.DigitRange.pr_root_valid_le

namespace DigitRangeStageTest

private instance : Fact (Nat.Prime 17) := ⟨by decide⟩
private abbrev F := ZMod 17
private abbrev C : Codec F 2 := .omitCoeff 0
private abbrev G := batchSummand 2 (fun _ : Fin 1 ↦ (1 : F))

private def w (x : Fin 2 → Fin 2) : F := if x 0 = x 1 then 0 else 1

private def children := childOracles 2 .leaf w (fun _ : Fin 1 ↦ 0)

example (oracle : StatefulOracle unifSpec
    (challengeSpec oracleRoles (C.gruenZeroCheckReductionProtocolSpec 2))) :
    (Choreo.oracleReduction (G.gruenZeroCheckReduction C 2)).completenessWithOracle oracle
      {q | q.1 ∈ G.zeroCheckLanguage 2} {q | q.1 ∈ G.eqFactored.language 0} 0 :=
  G.gruenZeroCheckReduction_completeness C Codec.omitCoeff_zero_lawful_gruen 2 oracle

example : ((fun _ : Fin 1 ↦ ()), children) ∈ G.zeroCheckLanguage 2 := by
  apply (mem_root_zeroCheckLanguage .b4 w).mpr
  intro x
  unfold w
  split
  · exact ⟨0, by decide, Or.inl (by simp)⟩
  · exact ⟨1, by decide, Or.inl (by simp)⟩

example : ((fun _ : Fin 1 ↦ ()), childOracles 2 .leaf (fun _ : Fin 1 → Fin 2 ↦ (2 : F))
    (fun _ ↦ 0)) ∉ G.zeroCheckLanguage 1 := by
  intro h
  have hd := (mem_root_zeroCheckLanguage .b4 _).mp h ![0]
  have := (residual_eq_zero_iff .b4 (2 : F)).mpr hd
  exact absurd this (by decide)

/-- info: true -/
#guard_msgs in
#eval
  let r : Fin 2 → F := ![2, 3]
  rangeSum .b4 w r == 0 && paired ((CMvPolynomial.MLE w).eval r) == 8 &&
    (CMvPolynomial.MLE (paired ∘ w)).eval r == 3 &&
    (G.poly (fun _ ↦ ()) children).val.eval r == 3

private def compressed : OracleTranscript (C.sumcheckProtocolSpec 2) :=
  ⟨![-4, 4], (2 : F), ![-36, 36], (3 : F), ⟨⟩⟩

/-- info: true -/
#guard_msgs in
#eval
  let S := G.eqFactored
  let x := (fun _ : Fin 1 ↦ (), (![0, 1] : Fin 2 → F))
  let h₀ := S.honestMessage x children
  let h₁ := S.honestMessage (S.fixStmt 2 x) ((S.fixOracle 2).f children)
  let full := S.decodeTranscript C 2 (0, x) compressed
  List.ofFn (C.encode h₀) == [-4, 4] && List.ofFn (C.encode h₁) == [-36, 36] &&
    (sumcheckMessages F 2 2 full 0).val.coeff 0 == 0 &&
    (sumcheckMessages F 2 2 full 1).val.coeff 0 == 8 &&
    List.ofFn (sumcheckChallenges F 2 2 full) == [2, 3]

private def checkTranscript (target expected : F) : Bool :=
  let x := (fun _ : Fin 1 ↦ (), (![0, 1] : Fin 2 → F))
  let out := (G.eqFactored.sumcheckWith C 2 Unit (target, x)).eval children compressed
  let left := (out.2.2 (0 : Fin 1) (0 : Fin 2)).val.eval Fin.elim0
  let right := (out.2.2 (0 : Fin 1) (1 : Fin 2)).val.eval Fin.elim0
  out.1.map (·.holds) == [true, true] && out.2.1.1 == expected && left == 3 && right == 1

/-- info: true -/
#guard_msgs in
#eval checkTranscript 0 3 && checkTranscript 1 4

/-- info: true -/
#guard_msgs in
#eval
  let v : (Fin 1 → Fin 2) → F := fun x ↦ if x 0 = 0 then 2 else 5
  let a : Fin 2 → F := ![1, 3]
  let start := childStarts 2 (.quaternary .leaf) (fun _ : Fin 1 ↦ 0)
  let p := ((batchSummand 4 a).poly (fun _ ↦ ()) (childOracles 4 .leaf v start)).val
  let inputs := ∑ i, a i * (CMvPolynomial.MLE (parentTable 4 .leaf v (start i))).eval ![3]
  inputs == 14 && p.eval ![3] == 5

/-- info: true -/
#guard_msgs in
#eval
  let second := childStarts Base.b64.rootArity Base.b64.rootChild (fun _ : Fin 1 ↦ 0)
  let third := childStarts 4 (.quaternary .leaf) second
  List.ofFn second == [0, 16] && List.ofFn third == [0, 4, 8, 12, 16, 20, 24, 28] &&
    List.ofFn (childStarts 4 .leaf third) == List.range 32

private def rootMatches (b : Base) (z : ZMod 97) : Bool :=
  let v := fun _ : Fin 0 → Fin 2 ↦ z
  let o := childOracles b.rootArity b.rootChild v (fun _ : Fin 1 ↦ 0)
  let p := (batchSummand b.rootArity (fun _ : Fin 1 ↦ (1 : ZMod 97))).poly (fun _ ↦ ()) o
  p.val.eval Fin.elim0 ==
    ∏ j ∈ Finset.range (b.size / 2), (z - j) * (z + j + 1)

/-- info: true -/
#guard_msgs in
#eval
  [Base.b4, .b8, .b16, .b32, .b64].all fun b ↦
    let h : ZMod 97 := (b.size / 2 : ℕ)
    [h - 1, -h, h, -h - 1, 41].all (rootMatches b)

private def bad (x : Fin 1 → Fin 2) : F := if x 0 = 0 then 0 else 2

private def outputTrue (τ r : F) : Bool :=
  let o := childOracles 2 .leaf bad (fun _ : Fin 1 ↦ 0)
  let msg : Fin 2 → F := if τ = 0 then ![-12, 36] else ![-24, 24]
  let tr : OracleTranscript (C.sumcheckProtocolSpec 1) := ⟨msg, r, ⟨⟩⟩
  let c := (0, (fun _ : Fin 1 ↦ (), ![τ]))
  let out := (G.eqFactored.sumcheckWith C 1 Unit c).eval o tr
  out.1.map (·.holds) == [true] && out.2.1.1 == 6 * r * (6 * r - 2)

/-- info: true -/
#guard_msgs in
#eval
  let field := (List.range 17).map fun i ↦ (i : F)
  field.all fun τ ↦
    let hits := field.filter (outputTrue τ)
    if τ == 0 then hits == field else hits == [0, -1]

example :
    let c := ((0 : F), (fun _ : Fin 1 ↦ (), (![0, 1] : Fin 2 → F)))
    let full := G.eqFactored.decodeTranscript C 2 c compressed
    let r := sumcheckChallenges F 2 2 full
    (Choreo.oracleVerifier (G.eqFactored.sumcheckWith C 2)).validAcceptance
        (c, children) compressed (G.eqFactored.language 0) ↔
      ∏ j : Fin 2, (CMvPolynomial.MLE (nodeTable .leaf w j.val)).eval r =
        sumcheckTarget F 2 2 0 full := by
  simpa only [stage, children, Fintype.sum_unique, one_mul, Tree.width, Nat.mul_one, zero_add] using
    validAcceptance_stage_iff 2 (fun _ : Fin 1 ↦ (1 : F)) .leaf w (fun _ ↦ 0) ![0, 1] 0 compressed

example (v : (Fin 1 → Fin 2) → F) (target : F) :
    let start := fun _ : Fin 1 ↦ 0
    let a : Fin (1 * 2) → F := ![1, 3]
    ((target, (fun _ : Fin (1 * 2) ↦ (), ![3])),
      childOracles 4 .leaf v (childStarts 2 (.quaternary .leaf) start)) ∈
        (stage 4 a).language 1 ↔
      ∑ i, ∑ j, a (finProdFinEquiv (i, j)) *
        (childOracles 2 (.quaternary .leaf) v start i j).val.eval ![3] = target :=
  mem_next_stage_language 2 .leaf v _ _ _ _

open scoped ENNReal NNReal
open Probability ProbabilityTheory

private instance : SampleableType F := inferInstanceAs (SampleableType (Fin 17))

private theorem bad_digit : ¬ Balanced .b4 (bad (fun _ ↦ 1)) := by
  rw [← residual_eq_zero_iff]
  decide

example {P : OracleTranscript (C.gruenZeroCheckReductionProtocolSpec 1) → Type}
    (prover : OracleProverStrategy unifSpec _ P) :
    let V := Choreo.oracleVerifier (G.gruenZeroCheckReduction C 1)
    let oracle := StatefulOracle.fresh (challengeSpec oracleRoles
      (C.gruenZeroCheckReductionProtocolSpec 1))
    Pr{let ⟨_, _, decision⟩ ← oracle.experiment (V.run (fun _ : Fin 1 ↦ ())
        (childOracles 2 .leaf bad (fun _ ↦ 0)) prover)}[
      ∃ out, decision = some out ∧ out ∈ G.eqFactored.language 0] ≤
        (((3 : ℝ≥0) / 17 : ℝ≥0) : ℝ≥0∞) := by
  refine le_trans (pr_root_valid_le .b4 bad ⟨fun _ ↦ 1, bad_digit⟩ prover) ?_
  rw [Nat.cast_one, Nat.cast_one, one_mul, ← ENNReal.coe_add, ENNReal.coe_le_coe]
  norm_num [F, Base.rootArity, ZMod.card]

example {P : OracleTranscript (C.sumcheckProtocolSpec 1) → Type}
    (prover : OracleProverStrategy unifSpec _ P) :
    let V := Choreo.oracleVerifier (G.eqFactored.sumcheckWith C 1)
    let oracle := StatefulOracle.fresh (challengeSpec oracleRoles (C.sumcheckProtocolSpec 1))
    Pr{let ⟨_, _, decision⟩ ← oracle.experiment
        (V.run (0, (fun _ : Fin 1 ↦ (), fun _ ↦ 1))
          (childOracles 2 .leaf bad (fun _ ↦ 0)) prover)}[
      ∃ out, decision = some out ∧ out ∈ G.eqFactored.language 0] ≤
        (((2 : ℝ≥0) / 17 : ℝ≥0) : ℝ≥0∞) := by
  let τ := fun _ : Fin 1 ↦ (1 : F)
  have h : ∑ _ : Fin 1, (1 : F) * (CMvPolynomial.MLE (parentTable 2 .leaf bad 0)).eval τ ≠ 0 := by
    have he := CMvPolynomial.eval_MLE_boolean (parentTable 2 .leaf bad 0) (fun _ ↦ 1)
    simp only [Fin.val_one, Nat.cast_one] at he
    rw [Fintype.sum_unique, one_mul, he]
    exact mt (residual_eq_zero_iff .b4 _).mp bad_digit
  refine le_trans (pr_stage_valid_le 2 (fun _ : Fin 1 ↦ (1 : F)) .leaf bad (fun _ ↦ 0)
    τ 0 h prover) ?_
  simp [F, ZMod.card]

section ExtensionField

variable {q n : ℕ} [Fact (Nat.Prime q)] {E : Type} [Field E] [DecidableEq E]
    (φ : ZMod q →+* E) (b : Base) (table : (Fin n → Fin 2) → ZMod q)

private theorem root_iff_balanced_map :
    ((fun _ : Fin 1 ↦ ()), childOracles b.rootArity b.rootChild (φ ∘ table) (fun _ ↦ 0)) ∈
      (batchSummand b.rootArity (fun _ : Fin 1 ↦ (1 : E))).zeroCheckLanguage n ↔
      ∀ x, Balanced b (table x) := by
  rw [mem_root_zeroCheckLanguage]
  exact forall_congr' fun x ↦ Balanced.map_iff b φ φ.injective (table x)

example
    (h : ((fun _ : Fin 1 ↦ ()), childOracles b.rootArity b.rootChild (φ ∘ table) (fun _ ↦ 0)) ∈
      (batchSummand b.rootArity (fun _ : Fin 1 ↦ (1 : E))).zeroCheckLanguage n) :
    ∀ x, (table x).valMinAbs.natAbs ≤ b.size / 2 :=
  fun x ↦ ((root_iff_balanced_map φ b table).mp h x).valMinAbs_natAbs_le

example [Fintype E] [SampleableType E]
    (hw : ∃ x, ¬ Balanced b (table x))
    {P : OracleTranscript
      ((Codec.omitCoeff 0 : Codec E b.rootArity).gruenZeroCheckReductionProtocolSpec n) → Type}
    (prover : OracleProverStrategy unifSpec _ P) :
    let G := batchSummand b.rootArity (fun _ : Fin 1 ↦ (1 : E))
    let C := (Codec.omitCoeff 0 : Codec E b.rootArity)
    let V := Choreo.oracleVerifier (G.gruenZeroCheckReduction C n)
    let oracle := StatefulOracle.fresh (challengeSpec oracleRoles
      (C.gruenZeroCheckReductionProtocolSpec n))
    Pr{let ⟨_, _, decision⟩ ← oracle.experiment (V.run (fun _ : Fin 1 ↦ ())
        (childOracles b.rootArity b.rootChild (φ ∘ table) (fun _ ↦ 0)) prover)}[
      ∃ out, decision = some out ∧ out ∈ G.eqFactored.language 0] ≤
      (((n : ℝ≥0) / Fintype.card E : ℝ≥0) : ℝ≥0∞) +
        (n : ℝ≥0∞) * (((b.rootArity : ℝ≥0) / Fintype.card E : ℝ≥0) : ℝ≥0∞) := by
  obtain ⟨x, hx⟩ := hw
  exact pr_root_valid_le b (φ ∘ table)
    ⟨x, mt (Balanced.map_iff b φ φ.injective (table x)).mp hx⟩ prover

end ExtensionField

end DigitRangeStageTest
