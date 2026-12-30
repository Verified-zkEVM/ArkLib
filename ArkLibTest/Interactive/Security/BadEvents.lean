/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/

import ArkLib.Interactive.Security.Implications.BadEvents
import ArkLib.Interactive.Choreo.Notation
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.Roots

/-!
# Acceptance tests for bad-event round-by-round soundness

The script `foldZeroTest` is a toy FRI written in the `protocol` notation. Its input oracles are two
polynomials `f₀, f₁` of degree at most `d`, and it tests that both are zero:

```text
protocol
  input (), oracles f
  verifier sends challenge α : R
  prover sends oracle g : R⦃≤ d⦄[X] := f.1 + α • f.2
  verifier sends challenge z : R
  verifier queries f₀z : R := f (Sum.inl z)
  verifier queries f₁z : R := f (Sum.inr z)
  verifier queries gz : R := g z
  verifier checks "fold" : gz = f₀z + α * f₁z
  verifier checks "zero" : gz = 0
  output ()
```

Its security proof follows the script line by line, as FRI's does:

* the fold challenge `α` is bad when `f₀ + α f₁ = 0`. When `(f₀, f₁) ≠ 0` this has probability at
  most `1 / |R|`, on every transcript before it;
* the prover's oracle line carries no event;
* the query challenge `z` is bad when `z` is a root of `f₀ + α f₁`. This has probability at most
  `d / |R|` when the fold challenge was not bad, since `f₀ + α f₁` is then a nonzero polynomial of
  degree at most `d`;
* if both checks pass, `z` is a root of `f₀ + α f₁`, which is the bad event of `z`.

The tests prove round-by-round soundness of `Choreo.oracleVerifier foldZeroTest` with errors
`1 / |R|` and `d / |R|` through `Choreo.oracleVerifier_rbrSoundnessUsing_of_badEvents`, and
soundness with error `(1 + d) / |R|` through
`Choreo.oracleVerifier_nonAdaptiveSoundness_of_badEvents`, then instantiate both over `ZMod 5`.

The plain script `agreeTest` covers two cases that `foldZeroTest` does not. It draws two bits and
checks that they agree, and its output language is `{true}`, not `Set.univ`:

```text
protocol
  input ()
  verifier sends challenge r₁ : Bool
  verifier sends challenge r₂ : Bool
  verifier checks "agree" : r₁ = r₂
  output r₂
```

* The first challenge is bad when `r₁ = true`, which has probability `1 / 2`. The second carries the
  event `False`, with error `0`. On a transcript that the verifier validly accepts into `{true}`,
  the first event alone occurs, so the terminal proof uses the earlier event.
* The transcript `(false, false)` passes every check and outputs `false`, outside `{true}`. No bad
  event occurs on it, and the terminal obligation needs none there.

The tests prove round-by-round soundness of `Choreo.verifier agreeTest` with errors `1 / 2` and
`0`, and soundness with error `1 / 2`, for every input, since the input language is empty.
-/

open scoped ENNReal NNReal
open Polynomial PFunctor FreeM Interactive Interaction Interaction.TwoParty.Lens
  OracleComp OracleSpec
open scoped Interactive.Choreo.ProtocolNotation

namespace Security.BadEventsTests

variable (R : Type) [Field R] [DecidableEq R] (d : ℕ)

/-! ### The script -/

/-- The input oracles: two polynomials of degree at most `d`, queried by evaluation. -/
abbrev zeroSlot : Choreo.OracleSlot :=
  ⟨R⦃≤ d⦄[X] × R⦃≤ d⦄[X], OracleInterface.instProd⟩

/-- The protocol spec of `foldZeroTest`: a challenge `α`, an oracle message, then a
challenge `z`. -/
abbrev foldZeroProtocolSpec : OracleProtocolSpec :=
  OracleProtocolSpec.challenge R
    (OracleProtocolSpec.oracle R⦃≤ d⦄[X] inferInstance
      (OracleProtocolSpec.challenge R OracleProtocolSpec.done))

/-- **The batched zero test.** The verifier folds the input polynomials `f₀, f₁` into
`g = f₀ + α f₁` with a random `α`, checks `g` against the fold at a random point `z`, and checks
`g(z) = 0`. -/
noncomputable def foldZeroTest :
    Choreo.OracleScript Unit (zeroSlot R d).bundle Unit OracleBundle.empty
      (foldZeroProtocolSpec R d) :=
  protocol
    input (), oracles f
    verifier sends challenge α : R
    prover sends oracle g : R⦃≤ d⦄[X] := f.1 + α • f.2
    verifier sends challenge z : R
    verifier queries f₀z : R := f (Sum.inl z)
    verifier queries f₁z : R := f (Sum.inr z)
    verifier queries gz : R := g z
    verifier checks "fold" : gz = f₀z + α * f₁z
    verifier checks "zero" : gz = 0
    output ()

/-- On the transcript `(α, g, z)`, the script checks `g(z) = f₀(z) + α f₁(z)` and `g(z) = 0`. -/
theorem eval_foldZeroTest (f₀ f₁ g : R⦃≤ d⦄[X]) (α z : R) :
    ((foldZeroTest R d ()).eval (f₀, f₁) ⟨α, ⟨g, ⟨z, ⟨⟩⟩⟩⟩).1 =
      [⟨"fold", decide (g.val.eval z = f₀.val.eval z + α * f₁.val.eval z)⟩,
        ⟨"zero", decide (g.val.eval z = 0)⟩] :=
  rfl

variable [Fintype R] [SampleableType R]

/-- The input language: both input polynomials are zero. -/
def zeroLanguage : Set (Unit × (zeroSlot R d).bundle.Data) :=
  {x | x.2 = (0, 0)}

/-- Uniform draws at both challenge nodes of `foldZeroProtocolSpec`. -/
def foldZeroDraw : QueryImpl (challengeSpec oracleRoles (foldZeroProtocolSpec R d)) ProbComp :=
  ⟨fun
    | ⟨.inl ⟨⟩, _⟩ => (SampleableType.selectElem : ProbComp R)
    | ⟨.inr ⟨_, .inl ⟨⟩⟩, h⟩ => nomatch h
    | ⟨.inr ⟨_, .inr ⟨⟨⟩, .inl ⟨⟩⟩⟩, _⟩ => (SampleableType.selectElem : ProbComp R)
    | ⟨.inr ⟨_, .inr ⟨⟨⟩, .inr ⟨_, n⟩⟩⟩, _⟩ => n.elim⟩

/-- The errors: `1 / |R|` at the fold challenge `α` and `d / |R|` at the query challenge `z`. -/
noncomputable def foldZeroErr : ChallengeNode oracleRoles (foldZeroProtocolSpec R d) → ℝ≥0∞
  | ⟨.inl ⟨⟩, _⟩ => (Fintype.card R : ℝ≥0∞)⁻¹
  | ⟨.inr ⟨_, .inl ⟨⟩⟩, h⟩ => nomatch h
  | ⟨.inr ⟨_, .inr ⟨⟨⟩, .inl ⟨⟩⟩⟩, _⟩ => (d : ℝ≥0∞) / Fintype.card R
  | ⟨.inr ⟨_, .inr ⟨⟨⟩, .inr ⟨_, n⟩⟩⟩, _⟩ => n.elim

/-! ### The bad events -/

/-- The bad events of `foldZeroTest` on the input oracles `(f₀, f₁)`: the fold challenge `α` is bad
when `f₀ + α f₁ = 0`, and the query challenge `z` is bad when `z` is a root of `f₀ + α f₁`. -/
def foldZeroBad (x : Unit × (zeroSlot R d).bundle.Data) :
    BadEventTree oracleRoles (foldZeroProtocolSpec R d) :=
  .oracleChallenge (fun α : R => x.2.1 + α • x.2.2 = 0) fun α =>
  .oracle fun _ =>
  .oracleChallenge (fun z : R => (x.2.1 + α • x.2.2).val.eval z = 0) fun _ =>
  .done

variable {R d}

omit [DecidableEq R] in
/-- A fold of two polynomials that are not both zero vanishes for at most one `α`. -/
theorem prob_fold_eq_zero_le (f₀ f₁ : R⦃≤ d⦄[X]) (h : ¬ (f₀ = 0 ∧ f₁ = 0)) :
    Pr{let α ← $ᵗ R}[f₀ + α • f₁ = 0] ≤ (Fintype.card R : ℝ≥0∞)⁻¹ := by
  classical
  rw [SampleableType.prEvent_uniformSample, ENNReal.div_eq_inv_mul]
  refine mul_le_of_le_one_right zero_le ?_
  have hcard : (Finset.univ.filter fun α : R => f₀ + α • f₁ = 0).card ≤ 1 := by
    refine Finset.card_le_one.mpr fun a ha b hb => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
    have ha' := congrArg Subtype.val ha
    have hb' := congrArg Subtype.val hb
    simp only [Submodule.coe_add, Submodule.coe_smul, Submodule.coe_zero] at ha' hb'
    have hdiff : (a - b) • f₁.val = 0 := by
      rw [sub_smul, sub_eq_zero]
      exact add_left_cancel (ha'.trans hb'.symm)
    rcases smul_eq_zero.mp hdiff with hab | hf₁
    · exact sub_eq_zero.mp hab
    · refine absurd ⟨Subtype.ext ?_, Subtype.ext hf₁⟩ h
      simpa [hf₁] using ha'
  exact_mod_cast hcard

omit [DecidableEq R] in
/-- A nonzero polynomial of degree at most `d` vanishes at a uniform point with probability at most
`d / |R|`. -/
theorem prob_eval_eq_zero_le (q : R⦃≤ d⦄[X]) (hq : q ≠ 0) :
    Pr{let z ← $ᵗ R}[q.val.eval z = 0] ≤ (d : ℝ≥0∞) / Fintype.card R := by
  classical
  have hq' : q.val ≠ 0 := fun h => hq (Subtype.ext h)
  have hsub : (Finset.univ.filter fun z : R => q.val.eval z = 0) ⊆ q.val.roots.toFinset := by
    intro z hz
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz
    simpa [Multiset.mem_toFinset, Polynomial.mem_roots hq'] using hz
  have hdeg : q.val.natDegree ≤ d :=
    Polynomial.natDegree_le_of_degree_le (Polynomial.mem_degreeLE.mp q.property)
  rw [SampleableType.prEvent_uniformSample]
  gcongr
  exact_mod_cast (Finset.card_le_card hsub).trans
    ((Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans hdeg))

omit [DecidableEq R] in
/-- The bad events of `foldZeroTest` are bounded by `foldZeroErr` on every input outside
`zeroLanguage`. The bound at `z` uses that the fold challenge was not bad. -/
theorem foldZeroBad_bounded (x : Unit × (zeroSlot R d).bundle.Data)
    (hx : x ∉ zeroLanguage R d) :
    (foldZeroBad R d x).Bounded (foldZeroDraw R d) (foldZeroErr R d) := by
  obtain ⟨⟨⟩, f₀, f₁⟩ := x
  refine ⟨?_, fun (α : R) hα g => ⟨?_, fun _ _ => trivial⟩⟩
  · change Pr{let α ← $ᵗ R}[f₀ + α • f₁ = 0] ≤ (Fintype.card R : ℝ≥0∞)⁻¹
    refine prob_fold_eq_zero_le f₀ f₁ fun h => hx ?_
    simp only [zeroLanguage, Set.mem_ofPred_eq, h.1, h.2]
  · change Pr{let z ← $ᵗ R}[(f₀ + α • f₁).val.eval z = 0] ≤ (d : ℝ≥0∞) / Fintype.card R
    exact prob_eval_eq_zero_le _ hα

omit [Fintype R] [SampleableType R] in
/-- If both checks of `foldZeroTest` pass, `z` is a root of `f₀ + α f₁`: the bad event of `z` has
occurred. -/
theorem foldZeroBad_occurs (x : Unit × (zeroSlot R d).bundle.Data)
    (tr : OracleTranscript (foldZeroProtocolSpec R d))
    (hchecks : ∀ chk ∈ ((foldZeroTest R d x.1).eval x.2 tr).1, chk.holds = true) :
    (foldZeroBad R d x).Occurs tr := by
  obtain ⟨⟨⟩, f₀, f₁⟩ := x
  obtain ⟨α, g, z, ⟨⟩⟩ := tr
  rw [eval_foldZeroTest] at hchecks
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
    decide_eq_true_eq] at hchecks
  refine .inr (.inl ?_)
  simp only [Submodule.coe_add, Submodule.coe_smul, Polynomial.eval_add, Polynomial.eval_smul,
    smul_eq_mul]
  rw [← hchecks.1]
  exact hchecks.2

/-! ### Round-by-round soundness and soundness -/

/-- **Round-by-round soundness of the batched zero test**, with error `1 / |R|` at the fold
challenge and `d / |R|` at the query challenge, through
`Choreo.oracleVerifier_rbrSoundnessUsing_of_badEvents`. -/
theorem foldZeroTest_rbrSoundnessUsing :
    (Choreo.oracleVerifier (foldZeroTest R d)).rbrSoundnessUsing
      (foldZeroDraw R d) (zeroLanguage R d) Set.univ (foldZeroErr R d) :=
  Choreo.oracleVerifier_rbrSoundnessUsing_of_badEvents _ _ _ _ _ (foldZeroBad R d)
    foldZeroBad_bounded fun x _ tr hchecks _ => foldZeroBad_occurs x tr hchecks

omit [DecidableEq R] [SampleableType R] in
/-- Every path of `foldZeroProtocolSpec` meets both challenges, and their errors sum to
`(1 + d) / |R|`. -/
theorem iSup_sum_foldZeroErr_le :
    (⨆ path : Path (foldZeroProtocolSpec R d),
        ∑ c ∈ challengeNodesOn oracleRoles (foldZeroProtocolSpec R d) path, foldZeroErr R d c) ≤
      (1 + d : ℝ≥0∞) / Fintype.card R := by
  refine iSup_le fun ⟨α, ⟨g, ⟨z, ⟨⟩⟩⟩⟩ => ?_
  rw [sum_challengeNodesOn_receiver (h := rfl), sum_challengeNodesOn_sender (h := rfl),
    sum_challengeNodesOn_receiver (h := rfl), challengeNodesOn_pure, Finset.sum_empty, add_zero,
    ENNReal.add_div, one_div]
  rfl

/-- **Soundness of the batched zero test** with error `(1 + d) / |R|`, through
`Choreo.oracleVerifier_nonAdaptiveSoundness_of_badEvents`. -/
theorem foldZeroTest_nonAdaptiveSoundness :
    (Choreo.oracleVerifier (foldZeroTest R d)).nonAdaptiveSoundnessUsing
      (foldZeroDraw R d)
      (zeroLanguage R d) Set.univ ((1 + d : ℝ≥0∞) / Fintype.card R) := by
  have hs := Choreo.oracleVerifier_nonAdaptiveSoundness_of_badEvents (foldZeroTest R d)
    (zeroLanguage R d)
    Set.univ (foldZeroDraw R d) (foldZeroErr R d) (foldZeroBad R d) foldZeroBad_bounded
    fun x _ tr hchecks _ => foldZeroBad_occurs x tr hchecks
  rw [OracleVerifier.nonAdaptiveSoundnessUsing, OracleVerifier.nonAdaptiveSoundness_iff] at hs ⊢
  intro ProverOut stmt hlang p
  exact (hs ProverOut stmt hlang p).trans iSup_sum_foldZeroErr_le

/-! ### Over `ZMod 5` -/

private instance : Fact (Nat.Prime 5) := ⟨by decide⟩

/-- Over `ZMod 5` with linear inputs, the batched zero test is sound with error `2 / 5`. -/
theorem foldZeroTest_nonAdaptiveSoundness_zmod5 :
    (Choreo.oracleVerifier (foldZeroTest (ZMod 5) 1)).nonAdaptiveSoundnessUsing
      (foldZeroDraw (ZMod 5) 1) (zeroLanguage (ZMod 5) 1) Set.univ (2 / 5) := by
  have hs := foldZeroTest_nonAdaptiveSoundness (R := ZMod 5) (d := 1)
  norm_num [ZMod.card] at hs
  exact hs

example : (2 / 5 : ℝ≥0∞) < 1 := by
  rw [ENNReal.div_lt_iff (by norm_num) (by norm_num)]
  norm_num

/-! ### A plain script with an output language -/

section Agree

/-- The plain protocol of `agreeTest`: two challenges. -/
abbrev agreeProtocolSpec : ProtocolSpec :=
  ProtocolSpec.challenge Bool (ProtocolSpec.challenge Bool ProtocolSpec.done)

/-- **The agreement test.** The verifier draws two bits `r₁, r₂`, checks that they agree, and
outputs `r₂`. -/
def agreeTest : Choreo.PlainScript Unit Bool agreeProtocolSpec :=
  protocol
    input ()
    verifier sends challenge r₁ : Bool
    verifier sends challenge r₂ : Bool
    verifier checks "agree" : r₁ = r₂
    output r₂

/-- On the transcript `(r₁, r₂)`, the script checks `r₁ = r₂` and outputs `r₂`. -/
theorem eval_agreeTest (r₁ r₂ : Bool) :
    (agreeTest ()).eval () ⟨r₁, ⟨r₂, ⟨⟩⟩⟩ = ([⟨"agree", decide (r₁ = r₂)⟩], r₂, ()) :=
  rfl

/-- Uniform draws at both challenge nodes of `agreeProtocolSpec`. -/
def agreeDraw : QueryImpl (challengeSpec plainRoles agreeProtocolSpec) ProbComp :=
  ⟨fun
    | ⟨.inl ⟨⟩, _⟩ => (SampleableType.selectElem : ProbComp Bool)
    | ⟨.inr ⟨_, .inl ⟨⟩⟩, _⟩ => (SampleableType.selectElem : ProbComp Bool)
    | ⟨.inr ⟨_, .inr ⟨_, n⟩⟩, _⟩ => n.elim⟩

/-- The errors: `1 / 2` at the first challenge and `0` at the second. -/
noncomputable def agreeErr : ChallengeNode plainRoles agreeProtocolSpec → ℝ≥0∞
  | ⟨.inl ⟨⟩, _⟩ => 2⁻¹
  | ⟨.inr ⟨_, .inl ⟨⟩⟩, _⟩ => 0
  | ⟨.inr ⟨_, .inr ⟨_, n⟩⟩, _⟩ => n.elim

/-- The bad events of `agreeTest`: the first challenge is bad when `r₁ = true`, and the second
challenge is never bad. -/
def agreeBad (_ : Unit) : BadEventTree plainRoles agreeProtocolSpec :=
  .plainChallenge (fun r₁ : Bool => r₁ = true) fun _ =>
  .plainChallenge (fun _ : Bool => False) fun _ =>
  .done

/-- The bad events of `agreeTest` are bounded by `agreeErr`: a uniform bit is `true` with
probability `1 / 2`, and the event `False` has probability `0`. -/
theorem agreeBad_bounded (x : Unit) : (agreeBad x).Bounded agreeDraw agreeErr := by
  refine ⟨?_, fun _ _ => ⟨?_, fun _ _ => trivial⟩⟩
  · change Pr{let r ← $ᵗ Bool}[r = true] ≤ 2⁻¹
    have hcard : (Finset.univ.filter fun r : Bool => r = true).card = 1 := by decide
    rw [SampleableType.prEvent_uniformSample, hcard, Fintype.card_bool, Nat.cast_one, one_div,
      Nat.cast_ofNat]
  · change Pr{let r ← $ᵗ Bool}[False] ≤ 0
    simp

/-- If the check of `agreeTest` passes and the output `r₂` is `true`, then `r₁ = true`: the bad
event of the first challenge has occurred. The proof uses only this earlier event. -/
theorem agreeBad_occurs (x : Unit) (tr : Transcript agreeProtocolSpec)
    (hchecks : ∀ chk ∈ ((agreeTest x).eval () tr).1, chk.holds = true)
    (hout : ((agreeTest x).eval () tr).2.1 ∈ ({true} : Set Bool)) :
    (agreeBad x).Occurs tr := by
  obtain ⟨r₁, r₂, ⟨⟩⟩ := tr
  rw [eval_agreeTest] at hchecks hout
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq, decide_eq_true_eq] at hchecks
  exact .inl (hchecks.trans hout)

/-- The transcript `(false, false)` passes every check of `agreeTest`, its output `false` lies
outside `{true}`, and no bad event occurs on it. The terminal obligation of `agreeTest` therefore
holds only because it is restricted to outputs in the output language. -/
example :
    (∀ chk ∈ ((agreeTest ()).eval () ⟨false, ⟨false, ⟨⟩⟩⟩).1, chk.holds = true) ∧
      ((agreeTest ()).eval () ⟨false, ⟨false, ⟨⟩⟩⟩).2.1 ∉ ({true} : Set Bool) ∧
      ¬ (agreeBad ()).Occurs ⟨false, ⟨false, ⟨⟩⟩⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · rw [eval_agreeTest]
    simp
  · rw [eval_agreeTest]
    simp
  · rintro (h | h | h)
    · exact Bool.false_ne_true h
    · exact h
    · exact h

/-- A bad event of `agreeTest` occurs exactly when the first challenge is `true`. The second
challenge never contributes, so on a transcript validly accepted into `{true}` the earlier event
alone occurs. -/
example (r₁ r₂ : Bool) : (agreeBad ()).Occurs ⟨r₁, ⟨r₂, ⟨⟩⟩⟩ ↔ r₁ = true := by
  constructor
  · rintro (h | h | h)
    · exact h
    · exact h.elim
    · exact h.elim
  · exact .inl

/-- **Round-by-round soundness of the agreement test** for the output language `{true}`, with error
`1 / 2` at the first challenge and `0` at the second, through
`Choreo.verifier_rbrSoundnessUsing_of_badEvents`. -/
theorem agreeTest_rbrSoundnessUsing
    (world : StatefulOracle unifSpec ([]ₒ : OracleSpec PEmpty.{1})) [Nonempty world.State] :
    (Choreo.verifier agreeTest).rbrSoundnessUsing world agreeDraw ∅ {true} agreeErr :=
  Choreo.verifier_rbrSoundnessUsing_of_badEvents agreeTest world ∅ {true} agreeDraw agreeErr
    agreeBad
    (fun x _ => agreeBad_bounded x) fun x _ tr hchecks hout => agreeBad_occurs x tr hchecks hout

/-- Every path of `agreeProtocolSpec` meets both challenges, and their errors sum to `1 / 2 + 0`. -/
theorem iSup_sum_agreeErr_le :
    (⨆ path : Path agreeProtocolSpec,
        ∑ c ∈ challengeNodesOn plainRoles agreeProtocolSpec path, agreeErr c) ≤ 2⁻¹ := by
  refine iSup_le fun ⟨r₁, ⟨r₂, ⟨⟩⟩⟩ => ?_
  rw [sum_challengeNodesOn_receiver (h := rfl), sum_challengeNodesOn_receiver (h := rfl),
    challengeNodesOn_pure, Finset.sum_empty, add_zero]
  change (2⁻¹ : ℝ≥0∞) + 0 ≤ 2⁻¹
  rw [add_zero]

/-- **Soundness of the agreement test** for the output language `{true}`, with error `1 / 2`,
through `Choreo.verifier_nonAdaptiveSoundness_of_badEvents`. -/
theorem agreeTest_nonAdaptiveSoundness
    (world : StatefulOracle unifSpec ([]ₒ : OracleSpec PEmpty.{1}))
    [Nonempty world.State] :
    (Choreo.verifier agreeTest).nonAdaptiveSoundnessUsing world agreeDraw ∅ {true}
      2⁻¹ := by
  have hs := Choreo.verifier_nonAdaptiveSoundness_of_badEvents agreeTest world ∅ {true} agreeDraw
    agreeErr
    agreeBad (fun x _ => agreeBad_bounded x)
    fun x _ tr hchecks hout => agreeBad_occurs x tr hchecks hout
  unfold Verifier.nonAdaptiveSoundnessUsing at hs ⊢
  rw [Verifier.nonAdaptiveSoundness_iff] at hs ⊢
  intro ProverOut stmt hlang p
  exact (hs ProverOut stmt hlang p).trans iSup_sum_agreeErr_le

end Agree

end Security.BadEventsTests

/-! ### Axiom checks -/

run_cmd do
  for decl in [``Interactive.RBRSoundnessTree.ofBadEvents,
      ``Interactive.rbrSoundnessUsing_of_badEvents,
      ``Interactive.Verifier.rbrSoundnessUsing_of_badEvents,
      ``Interactive.OracleVerifier.rbrSoundnessUsing_of_badEvents,
      ``Interactive.Verifier.nonAdaptiveSoundness_of_badEvents,
      ``Interactive.OracleVerifier.nonAdaptiveSoundness_of_badEvents,
      ``Interactive.Choreo.verifier_rbrSoundnessUsing_of_badEvents,
      ``Interactive.Choreo.verifier_nonAdaptiveSoundness_of_badEvents,
      ``Interactive.Choreo.oracleVerifier_rbrSoundnessUsing_of_badEvents,
      ``Interactive.Choreo.oracleVerifier_nonAdaptiveSoundness_of_badEvents,
      ``Security.BadEventsTests.foldZeroTest_rbrSoundnessUsing,
      ``Security.BadEventsTests.foldZeroTest_nonAdaptiveSoundness,
      ``Security.BadEventsTests.foldZeroTest_nonAdaptiveSoundness_zmod5,
      ``Security.BadEventsTests.agreeTest_rbrSoundnessUsing,
      ``Security.BadEventsTests.agreeTest_nonAdaptiveSoundness] do
    for ax in ← Lean.collectAxioms decl do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax} in {decl}"
