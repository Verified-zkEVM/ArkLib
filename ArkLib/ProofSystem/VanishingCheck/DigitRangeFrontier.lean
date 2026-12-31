/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nico Arqueros
-/
module

public import ArkLib.Interactive.Security.RoundByRound.SoundnessOfKnowledge
public import ArkLib.ProofSystem.Batching.Knowledge
public import ArkLib.ProofSystem.VanishingCheck.DigitRangeStage

/-!
# Batching between digit range stages

At the end of one stage, the verifier needs a weighted sum of products of child
evaluations at the challenge point `r`. Each child is a quaternary node in the
next stage. Its value at `r` interpolates the pointwise product of its four child
tables. The two stages use the same vector of values in parent order.

`transition` receives all `n` child claims and checks their weighted products against
the previous target. Only then does it sample one seed `ρ`. It uses the weights
`1, ρ, …, ρ^(n-1)` at the same point `r` and runs the next equality-factored Sum-check.
The child oracles stay fixed during reporting and batching.

`transition_rbrKnowledgeSoundness` uses witness `Unit` for the oracle claims.
`pr_transition_valid_le` bounds the chance of a true accepted output for a fixed
false input. On canonical oracles, `validAcceptance_stage_iff_mem` identifies the
input after the first stage. For later levels, `validAcceptance_transition_iff_mem`
recovers the next point and weights from the transcript. The output statement
alone does not carry this point. `DigitRangeReduction` keeps the point in the public
statement as it composes all levels. No norm term is fused into these rounds.

The verifier and honest prover are executable. The proof uses `error` only to
bound probabilities. It is noncomputable because division in `ℝ≥0∞` is noncomputable.

## References

* [Dao, Q., Bodaghi, O., Khajehpour, A., Vitto, G., Badakhshan, M., Georghiades, M.,
  Liu, F., Zhang, J., and Thaler, J., *Akita: A High-Performance Lattice-Based
  Polynomial Commitment Scheme*][DBKVBGLZT26], §§3.5, 6.1 and Lemma 10.37.

Parts of this file were produced with OpenAI Codex.
-/

@[expose] public section

namespace VanishingCheck.DigitRange.Frontier

open CPoly Interactive Sumcheck
open PFunctor FreeM Interaction OracleComp CoreDefinitions
open scoped ENNReal NNReal Interactive.Choreo.ProtocolNotation

variable {n k m : ℕ}

section Algebra

variable {F : Type} [CommRing F] [DecidableEq F]

/-- A batch of `n` quaternary products with coefficients supplied in the statement. -/
def products (F : Type) [CommRing F] [DecidableEq F] (n : ℕ) : Summand F 4 :=
  Summand.sumOf fun _ : Fin n ↦ productSummand F 4

/-- Interpolate each group's pointwise product on the Boolean cube at `r`. -/
def values (r : Fin k → F) (o : Fin n → Fin 4 → Input F 1 k) : Fin n → F :=
  fun i ↦ ∑ x : Fin k → Fin 2, (∏ l, ![1 - r l, r l] (x l)) *
    ∏ j, (o i j).val.eval ((![0, 1] : Fin 2 → F) ∘ x)

/-- The next stage claims the dot product of the public coefficients with the interpolants. -/
theorem mem_products_iff (a : Fin n → F) (r : Fin k → F) (target : F)
    (o : Fin n → Fin 4 → Input F 1 k) :
    ((target, ((a, fun _ : Fin n ↦ ()), r)), o) ∈ (products F n).eqFactored.language k ↔
      target = a ⬝ᵥ values r o := by
  refine ((products F n).mem_eqFactored_language target (a, fun _ ↦ ()) r o).trans ?_
  rw [eq_comm]
  simp only [products, Summand.sumOf, Summand.sum, productSummand, CMvPolynomial.eval_sum,
    CMvPolynomial.eval_mul, CMvPolynomial.eval_C, CMvPolynomial.eval_prod, dotProduct, values,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [mul_left_comm]

/-- The entry for child `j` of parent `i` equals the previous stage's child evaluation at `r`. -/
theorem values_children (d : ℕ) (t : Tree) (w : (Fin k → Fin 2) → F) (start : Fin m → ℕ)
    (r : Fin k → F) (i : Fin m) (j : Fin d) :
    values r (childOracles 4 t w (childStarts d (.quaternary t) start)) (finProdFinEquiv (i, j)) =
      (childOracles d (.quaternary t) w start i j).val.eval r := by
  let a : Fin (m * d) → F := Pi.single (finProdFinEquiv (i, j)) (1 : F)
  have h := (mem_products_iff a r _ (childOracles 4 t w (childStarts d (.quaternary t) start))).mp
    ((mem_stage_language 4 a t w (childStarts d (.quaternary t) start) r _).mpr rfl)
  rw [single_dotProduct, one_mul] at h
  simp [a, Pi.single_apply] at h
  simpa only [childStarts, Equiv.symm_apply_apply, parentTable_four, childOracles] using h.symm

/-- Grouping the next stage's values by parent recovers the previous stage's final claim. -/
theorem mem_stage_language_fixStmts_iff_values (d : ℕ) (a : Fin m → F) (t : Tree)
    (w : (Fin k → Fin 2) → F) (start : Fin m → ℕ) (τ r : Fin k → F) (target : F) :
    ((target, (stage d a).fixStmts r (fun _ : Fin m ↦ (), τ)),
      ((stage d a).fixOracles r).f (childOracles d (.quaternary t) w start)) ∈
        (stage d a).language 0 ↔
      ∑ i, a i * ∏ j : Fin d,
        values r (childOracles 4 t w (childStarts d (.quaternary t) start))
          (finProdFinEquiv (i, j)) = target := by
  rw [mem_stage_language_fixStmts]
  simp only [values_children, childOracles]

/-- Weighted sum of the products of each parent's reported children. -/
def combine {F : Type} [CommSemiring F] (d : ℕ) (a : Fin m → F) (v : Fin (m * d) → F) : F :=
  ∑ i, a i * ∏ j : Fin d, v (finProdFinEquiv (i, j))

/-- The incoming claim says that the weighted products of the true child values give
the target at the preceding point. -/
def language (d : ℕ) (a : Fin m → F) (k : ℕ) :
    Set ((F × (Fin k → F)) × ((products F (m * d)).Oracle k).Data) :=
  {c | combine d a (values c.1.2 c.2) = c.1.1}

/-- On canonical oracles, the preceding compressed transcript gives a true accepted
output exactly when its decoded target and challenges satisfy the input claim. -/
theorem validAcceptance_stage_iff_mem [Nontrivial F] (d : ℕ) (a : Fin m → F) (t : Tree)
    (w : (Fin k → Fin 2) → F) (start : Fin m → ℕ) (τ : Fin k → F) (target : F)
    (tr : OracleTranscript ((Codec.omitCoeff 0 : Codec F d).sumcheckProtocolSpec k)) :
    let S := stage d a
    let C := (Codec.omitCoeff 0 : Codec F d)
    let c := (target, (fun _ : Fin m ↦ (), τ))
    let full := S.decodeTranscript C k c tr
    (Choreo.oracleVerifier (S.sumcheckWith C k)).validAcceptance
        (c, childOracles d (.quaternary t) w start) tr (S.language 0) ↔
      ((sumcheckTarget F d k target full, sumcheckChallenges F d k full),
        childOracles 4 t w (childStarts d (.quaternary t) start)) ∈ language d a k := by
  intro S C c full
  refine (validAcceptance_stage_iff d a (.quaternary t) w start τ target tr).trans ?_
  change _ ↔ combine d a (values (sumcheckChallenges F d k full)
    (childOracles 4 t w (childStarts d (.quaternary t) start))) = sumcheckTarget F d k target full
  simp only [combine, values_children, childOracles]
  rfl

end Algebra

variable {F : Type} [Field F] [DecidableEq F]

/-- The prover sends all child values before the verifier samples the batching seed. -/
def report (d : ℕ) (a : Fin m → F) (k : ℕ) :
    Choreo.OracleScript (F × (Fin k → F)) ((products F (m * d)).Oracle k)
      ((Fin (m * d) → F) × (Fin k → F)) ((products F (m * d)).Oracle k)
      (OracleProtocolSpec.message (Fin (m * d) → F) fun _ ↦ OracleProtocolSpec.done) Unit Unit :=
  Choreo.sendChecked _ (fun c o _ ↦ values c.2 o)
    (fun c v ↦ decide (combine d a v = c.1)) (fun c v ↦ (v, c.2))

/-- Keep the equality point and use the powers of one fresh seed as the weights
of the next sum-check. -/
def batch (F : Type) [Field F] [DecidableEq F] (n k : ℕ) :
    Choreo.OracleScript ((Fin n → F) × (Fin k → F)) ((products F n).Oracle k)
      (F × (products F n).eqFactored.Stmt k) ((products F n).Oracle k)
      (Batching.combineClaimsProtocolSpec F) Unit Unit :=
  Batching.batch _ F n Prod.fst fun c ρ t ↦
    (t, (powerBatchGenerator F n ρ, fun _ ↦ ()), c.2)

/-- A vector of child claims, a single seed, then four coefficients per round. -/
abbrev transitionProtocolSpec (F : Type) [Field F] [DecidableEq F] (n k : ℕ) : OracleProtocolSpec :=
  FreeM.append (OracleProtocolSpec.message (Fin n → F) fun _ ↦ OracleProtocolSpec.done)
    fun _ ↦ FreeM.append (Batching.combineClaimsProtocolSpec F)
      fun _ ↦ (Codec.omitCoeff 0 : Codec F 4).sumcheckProtocolSpec k

/-- Move from a product check of arity `d` to the output of the next quaternary level.
The verifier compares the reported products with the incoming target before batching. -/
def transition (d : ℕ) (a : Fin m → F) (k : ℕ) :
    Choreo.OracleScript (F × (Fin k → F)) ((products F (m * d)).Oracle k)
      (F × (products F (m * d)).eqFactored.Stmt 0) ((products F (m * d)).eqFactored.Oracle 0)
      (transitionProtocolSpec F (m * d) k) Unit Unit :=
  protocol
    input c
    run report d a k
    run batch F (m * d) k
    run (products F (m * d)).eqFactored.sumcheckWith (.omitCoeff 0) k

/-- The two checks for valid acceptance on any transcript. The reported children must
give the previous target. At the new challenges, the products of oracle evaluations
with the new weights must give the decoded target. -/
theorem validAcceptance_transition_iff (d : ℕ) (a : Fin m → F) (target : F) (r : Fin k → F)
    (o : ((products F (m * d)).Oracle k).Data) (v : Fin (m * d) → F) (ρ : F)
    (tr : OracleTranscript ((Codec.omitCoeff 0 : Codec F 4).sumcheckProtocolSpec k)) :
    let S := (products F (m * d)).eqFactored
    let b := powerBatchGenerator F (m * d) ρ
    let c := (b ⬝ᵥ v, (b, fun _ : Fin (m * d) ↦ ()), r)
    let full := S.decodeTranscript (.omitCoeff 0) k c tr
    let u := sumcheckChallenges F 4 k full
    (Choreo.oracleVerifier (transition d a k)).validAcceptance ((target, r), o)
        ⟨v, ρ, tr⟩ (S.language 0) ↔
      combine d a v = target ∧
        ∑ i, b i * ∏ j : Fin 4, (o i j).val.eval u = sumcheckTarget F 4 k c.1 full := by
  intro S b c full u
  have hfinal : (Choreo.oracleVerifier (S.sumcheckWith (.omitCoeff 0) k)).validAcceptance
      (c, o) tr (S.language 0) ↔
      ∑ i, b i * ∏ j : Fin 4, (o i j).val.eval u = sumcheckTarget F 4 k c.1 full := by
    refine (S.validAcceptance_sumcheckWith_iff_of_determines (.omitCoeff 0) k c o tr
      (fun _ x ↦ (products F (m * d)).eqFactored_omitCoeff_zero_determines x)).trans ?_
    refine ((products F (m * d)).mem_eqFactored_language_fixStmts _ u
      (b, fun _ ↦ ()) r o).trans ?_
    simp only [products, Summand.sumOf, Summand.sum, productSummand, CMvPolynomial.eval_sum,
      CMvPolynomial.eval_mul, CMvPolynomial.eval_C, CMvPolynomial.eval_prod]
    rfl
  refine (Choreo.oracleVerifier_validAcceptance_iff (transition d a k) (target, r) o
    ⟨v, ρ, tr⟩ (S.language 0)).trans ?_
  refine Iff.trans ?_ (and_congr_right' ((Choreo.oracleVerifier_validAcceptance_iff
    (S.sumcheckWith (.omitCoeff 0) k) c o tr (S.language 0)).symm.trans hfinal))
  let loop := S.sumcheckWith (.omitCoeff 0) k Unit
  have h₁ := Choreo.eval_bind (report d a k (target, r))
    (fun x ↦ (batch F (m * d) k x).bind loop) o ⟨v, ⟨⟩⟩ ⟨ρ, tr⟩
  have h₂ := Choreo.eval_bind (batch F (m * d) k (v, r)) loop o ⟨ρ, ⟨⟩⟩ tr
  erw [h₁]
  unfold report
  rw [Choreo.eval_sendChecked]
  dsimp only
  erw [h₂]
  unfold batch Batching.batch
  erw [Choreo.eval_sampleChallenge]
  simp only [List.singleton_append, List.forall_mem_cons, decide_eq_true_eq, true_and, and_assoc]
  rfl

/-- If another product level follows, the new seed fixes its incoming weights. With
canonical oracles the current transcript gives a true accepted output exactly when
the report passes and the next transition starts with a true input. -/
theorem validAcceptance_transition_iff_mem (d : ℕ) (a : Fin m → F) (target : F)
    (r : Fin k → F) (t : Tree) (w : (Fin k → Fin 2) → F) (start : Fin (m * d) → ℕ)
    (v : Fin (m * d) → F) (ρ : F)
    (tr : OracleTranscript ((Codec.omitCoeff 0 : Codec F 4).sumcheckProtocolSpec k)) :
    let S := (products F (m * d)).eqFactored
    let b := powerBatchGenerator F (m * d) ρ
    let c := (b ⬝ᵥ v, (b, fun _ : Fin (m * d) ↦ ()), r)
    let full := S.decodeTranscript (.omitCoeff 0) k c tr
    (Choreo.oracleVerifier (transition d a k)).validAcceptance
        ((target, r), childOracles 4 (.quaternary t) w start) ⟨v, ρ, tr⟩ (S.language 0) ↔
      combine d a v = target ∧
        ((sumcheckTarget F 4 k c.1 full, sumcheckChallenges F 4 k full),
          childOracles 4 t w (childStarts 4 (.quaternary t) start)) ∈ language 4 b k := by
  intro S b c full
  refine (validAcceptance_transition_iff d a target r _ v ρ tr).trans ?_
  refine and_congr_right' ?_
  change _ ↔ combine 4 b (values (sumcheckChallenges F 4 k full)
    (childOracles 4 t w (childStarts 4 (.quaternary t) start))) = sumcheckTarget F 4 k c.1 full
  simp only [combine, values_children, childOracles]
  rfl

private def reported (F : Type) [Field F] [DecidableEq F] (n k : ℕ) :
    Set (((Fin n → F) × (Fin k → F)) × ((products F n).Oracle k).Data) :=
  {c | c.1.1 = values c.1.2 c.2}

private theorem report_complete (d : ℕ) (a : Fin m → F) (k : ℕ) :
    Choreo.PerfectlyComplete (report d a k)
      (language d a k).unitRelation (reported F (m * d) k).unitRelation := by
  apply Choreo.sendChecked_perfectlyComplete
  intro c o u h
  exact ⟨decide_eq_true h, rfl⟩

private theorem batch_complete (F : Type) [Field F] [DecidableEq F] (n k : ℕ) :
    Choreo.PerfectlyComplete (batch F n k)
      (reported F n k).unitRelation ((products F n).eqFactored.language k).unitRelation := by
  apply Batching.batch_perfectlyComplete
  intro c o u h ρ
  exact (mem_products_iff _ c.2 _ o).mpr (congrArg (powerBatchGenerator F n ρ ⬝ᵥ ·) h)

/-- Honest reporting and batching preserve the claim through all rounds for every seed
and every sequence of challenges. -/
theorem transition_perfectlyComplete (d : ℕ) (a : Fin m → F) (k : ℕ) :
    Choreo.PerfectlyComplete (transition d a k)
      (language d a k).unitRelation ((products F (m * d)).eqFactored.language 0).unitRelation := by
  have h := (products F (m * d)).eqFactored.sumcheckWith_perfectlyComplete
    (.omitCoeff 0) k (fun _ ↦ (products F (m * d)).eqFactored_omitCoeff_zero_lawful)
    (W := Unit) ⊤ Summand.IsFixInvariant.top
  rw [WeightedSummand.relation_top, WeightedSummand.relation_top] at h
  exact Choreo.PerfectlyComplete.bind (report_complete d a k)
    (Choreo.PerfectlyComplete.bind (batch_complete F (m * d) k) h)

/-- The challenge for `n` children costs at most `(n - 1) / |F|`. Each challenge of
the next level costs at most `4 / |F|`. The seed uses `Nat.card` as in
`Batching.batch_rbrKnowledgeSoundness`. The sum in `sum_error_le` uses `Fintype.card`. -/
noncomputable def error (F : Type) [Field F] [DecidableEq F] [Fintype F] (n k : ℕ) :
    ChallengeNode oracleRoles (transitionProtocolSpec F n k) → ℝ≥0∞ :=
  combineDraw (m := fun _ ↦ ℝ≥0∞) oracleRoles
    (OracleProtocolSpec.message (Fin n → F) fun _ ↦ OracleProtocolSpec.done)
    (fun _ ↦ FreeM.append (Batching.combineClaimsProtocolSpec F)
      fun _ ↦ (Codec.omitCoeff 0 : Codec F 4).sumcheckProtocolSpec k)
    (fun _ ↦ 0) fun _ ↦
      combineDraw (m := fun _ ↦ ℝ≥0∞) oracleRoles (Batching.combineClaimsProtocolSpec F)
        (fun _ ↦ (Codec.omitCoeff 0 : Codec F 4).sumcheckProtocolSpec k)
        (fun _ ↦ ((n - 1 : ℕ) : ℝ≥0∞) / (Nat.card F : ℝ≥0∞))
        fun _ ↦ (Codec.omitCoeff 0 : Codec F 4).sumcheckRbrError k

private theorem report_sound (d : ℕ) (a : Fin m → F) (k : ℕ) :
    (Choreo.oracleVerifier (report d a k)).rbrKnowledgeSoundness
      (language d a k).unitRelation
      (reported F (m * d) k).unitRelation (fun _ ↦ 0) := by
  apply Choreo.sendChecked_rbrKnowledgeSoundnessUsing
  intro c o u v hc hv
  change v = values c.2 o at hv
  subst v
  change combine d a (values c.2 o) = c.1
  exact of_decide_eq_true hc

private theorem batch_sound [SampleableType F] (n k : ℕ) :
    (Choreo.oracleVerifier (batch F n k)).rbrKnowledgeSoundness
      (reported F n k).unitRelation
      ((products F n).eqFactored.language k).unitRelation
      (fun _ ↦ ((n - 1 : ℕ) : ℝ≥0∞) / (Nat.card F : ℝ≥0∞)) := by
  apply Batching.batch_rbrKnowledgeSoundness
  intro c o
  refine ⟨values c.2 o, fun u ρ hfalse htrue ↦ ⟨fun he ↦ hfalse he.symm, ?_⟩⟩
  exact (mem_products_iff _ c.2 _ o).mp htrue

/-- The batching seed and all subsequent round challenges admit uniform draws. -/
instance hasUniformChallenges [SampleableType F] (n k : ℕ) :
    Choreo.HasUniformChallenges (transitionProtocolSpec F n k) :=
  @Choreo.HasUniformChallenges.append _ _ inferInstance fun _ ↦
    @Choreo.HasUniformChallenges.append _ _ inferInstance fun _ ↦ inferInstance

section Soundness
variable [Fintype F] [SampleableType F]

/-- Round-by-round knowledge soundness for the oracle claims. The witness is `Unit`
and the final claim still has to be checked. -/
theorem transition_rbrKnowledgeSoundness (d : ℕ) (a : Fin m → F) (k : ℕ) :
    (Choreo.oracleVerifier (transition d a k)).rbrKnowledgeSoundness
      (language d a k).unitRelation
      ((products F (m * d)).eqFactored.language 0).unitRelation
      (error F (m * d) k) := by
  have h := Choreo.rbrKnowledgeSoundnessUsing_bind (batch F (m * d) k)
    ((products F (m * d)).eqFactored.sumcheckWith (.omitCoeff 0) k)
    (batch_sound (m * d) k)
    ((products F (m * d)).eqFactored.sumcheckWith_rbrKnowledgeSoundness (.omitCoeff 0) k)
  rw [Choreo.rbrKnowledgeSoundness_iff_uniformDraw]
  unfold transitionProtocolSpec
  rw [Choreo.uniformDraw_append, Choreo.uniformDraw_append]
  exact Choreo.rbrKnowledgeSoundnessUsing_bind (report d a k) _ (report_sound d a k) h

omit [SampleableType F] in
/-- The verifier samples one batching seed and then `k` round challenges. -/
theorem sum_error_le (n k : ℕ) (path : Path (transitionProtocolSpec F n k)) :
    ∑ c ∈ challengeNodesOn oracleRoles (transitionProtocolSpec F n k) path, error F n k c ≤
      ((n - 1 + k * 4 : ℕ) : ℝ≥0∞) / Fintype.card F := by
  rw [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, ENNReal.add_div, error,
    sum_challengeNodesOn_combineDraw, Finset.sum_const_zero, zero_add,
    sum_challengeNodesOn_combineDraw]
  have bound := (Codec.omitCoeff 0 : Codec F 4).sum_challengeNodesOn_sumcheckRbrError_le k
  refine add_le_add ?_ ((bound _).trans_eq ?_)
  · generalize (Path.split _ _ _).1 = p
    obtain ⟨_, ⟨⟩⟩ := p
    rw [sum_challengeNodesOn_receiver (h := rfl), challengeNodesOn_pure, Finset.sum_empty,
      add_zero, Nat.card_eq_fintype_card]
  · rw [ENNReal.coe_div (by simp), ENNReal.coe_natCast, ENNReal.coe_natCast, div_eq_mul_inv,
      div_eq_mul_inv, mul_assoc, Nat.cast_ofNat]

/-- Round-by-round soundness for the input and output languages. With only one
possible witness, the knowledge state also defines a soundness state. -/
theorem transition_rbrSoundness (d : ℕ) (a : Fin m → F) (k : ℕ) :
    (Choreo.oracleVerifier (transition d a k)).rbrSoundness
      (language d a k) ((products F (m * d)).eqFactored.language 0) (error F (m * d) k) := by
  apply (OracleVerifier.rbrSoundnessUsing_iff ..).mpr
  exact Interactive.rbrSoundnessUsing_of_rbrKnowledgeSoundnessUsing_unit
    ((OracleVerifier.rbrKnowledgeSoundnessUsing_iff ..).mp
      (transition_rbrKnowledgeSoundness d a k))

/-- For fixed input oracles and an incorrect target, this bounds the probability that
the verifier accepts and outputs a true claim. -/
theorem transition_nonAdaptiveSoundness (d : ℕ) (a : Fin m → F) (k : ℕ) :
    (Choreo.oracleVerifier (transition d a k)).nonAdaptiveSoundness
      (language d a k) ((products F (m * d)).eqFactored.language 0)
      (((m * d - 1 + k * 4 : ℕ) : ℝ≥0∞) / Fintype.card F) :=
  Choreo.nonAdaptiveSoundness_of_rbrSoundnessUsing_le (transition_rbrSoundness d a k)
    (sum_error_le (m * d) k)

open Probability ProbabilityTheory

/-- With any fixed false input, including weights determined by earlier challenges,
this bounds the chance of a true accepted output over just the new draws. -/
theorem pr_transition_valid_le (d : ℕ) (a : Fin m → F) (target : F) (r : Fin k → F)
    (o : ((products F (m * d)).Oracle k).Data) (h : ((target, r), o) ∉ language d a k)
    {P : OracleTranscript (transitionProtocolSpec F (m * d) k) → Type}
    (prover : OracleProverStrategy unifSpec _ P) :
    let V := Choreo.oracleVerifier (transition d a k)
    let oracle := StatefulOracle.fresh (challengeSpec oracleRoles
      (transitionProtocolSpec F (m * d) k))
    Pr{let ⟨_, _, decision⟩ ← oracle.experiment (V.run (target, r) o prover)}[
      ∃ out, decision = some out ∧ out ∈ (products F (m * d)).eqFactored.language 0] ≤
      ((m * d - 1 + k * 4 : ℕ) : ℝ≥0∞) / Fintype.card F := by
  intro V oracle
  let S := (products F (m * d)).eqFactored
  let : MeasurableSpace (Outcome oracleRoles (transitionProtocolSpec F (m * d) k) P
      (OracleVerifier.Output (F × S.Stmt 0) (S.Oracle 0))) := ⊤
  rw [prEvent_eq_evalDist_of_discrete]
  exact (V.nonAdaptiveSoundness_iff oracle _ _ _).mp
    (transition_nonAdaptiveSoundness d a k) P ((target, r), o) h prover

end Soundness

end VanishingCheck.DigitRange.Frontier
