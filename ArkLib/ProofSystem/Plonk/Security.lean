/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import ArkLib.Interactive.Choreo.Soundness
public import ArkLib.ProofSystem.Plonk.Protocol

/-!
# Round-by-round soundness and knowledge of PLONK

This file proves that the PLONK block `Plonk.plonk` is round-by-round sound and round-by-round
knowledge sound for the input relation `Plonk.wireRelation`. It also proves that PLONK is sound
with error `(7N - 3) / |F|`, where `N` is the number of rows, and knowledge sound with the same
error and the computable straight-line extractor `Plonk.plonkExtractor`. Every proof composes
the theorems of the five stages with `Choreo.rbrSoundnessUsing_bind` and
`Choreo.attachWitness_bind_extractAlong`. No proof unfolds the whole script, and no proof uses the
legacy PLONK reductions.

## Proof map

The proof splits PLONK after round 1, in which the prover sends the wire table `a`:

* Line 1 (`Choreo.attachWitness`) is sound with error `0`
  (`Choreo.attachWitness_rbrSoundnessUsing`). Its extractor reads the wire table from the oracle
  message.
* Lines 2 to 5 have no private witness. They are round-by-round sound from `wireLanguage ix` to
  acceptance (`Plonk.plonkAfterWitness_rbrSoundness`), by the theorems of the stages:
  - the copy fingerprint (`Plonk.copyFingerprint_rbrSoundness`) from `wireLanguage ix` to
    `fingerprintLanguage ix`;
  - the grand product (`VanishingCheck.Univariate.grandProduct_rbrSoundnessUsing`) from
    `(accumulatorFactors ix).inLanguage H` to `(accumulatorFactors ix).outLanguage ω N H`;
  - the power batch (`Plonk.plonkPowerBatch_rbrSoundness`) from the claims in which `gate`,
    `perm` and `bnd` vanish on `H` to the claims in which the batch `B` vanishes on `H`;
  - the zero test (`Plonk.plonkZeroTest_rbrSoundness`) from the claims in which `B` vanishes on
    `H` to acceptance.

Two seams join a PLONK language to a generic one (D20, section 4.6).
`Plonk.copyFingerprint_outLanguage` states that `fingerprintLanguage ix` is the input language of
the grand product, by definition. `Plonk.grandProduct_outLanguage_eq` states that the output
language of the grand product is the input language of the power batch: the normalization
`Z(1) = 1` is the vanishing of `bnd`, and the generic recurrence residual is `-perm`.

`Choreo.attachWitness_rbrSoundnessUsing` and `Choreo.rbrSoundnessUsing_bind` give
`Plonk.plonk_rbrSoundness`. `Choreo.nonAdaptiveSoundness_of_rbrSoundnessUsing_le` and
`Plonk.sum_plonkError_le` give `Plonk.plonk_nonAdaptiveSoundness`.
`Choreo.attachWitness_bind_extractAlong`, applied to `Plonk.plonkAfterWitness_rbrSoundness`, gives
`Plonk.plonk_extractAlong`, and `Plonk.plonk_rbrKnowledgeSoundness` forgets its extractor equation.
`OracleVerifier.nonAdaptiveKnowledgeSoundnessWith_of_rbrKnowledgeSoundnessUsing` turns the state
function of `Plonk.plonk_extractAlong` into knowledge soundness with its straight-line extractor.
The extractor equation identifies that extractor with `Plonk.plonkExtractor`
(`Plonk.nonAdaptiveKnowledgeSoundnessWith_of_extractAlong`), and `Plonk.sum_plonkError_le` bounds
the error. This gives `Plonk.plonk_nonAdaptiveKnowledgeSoundnessWith`.

## The error ledger

The node error `Plonk.plonkError ix` charges each challenge the error of its stage (D20,
section 6.4):

* `(β, γ)`: `(3N - 1) / |F|`. The bad event is that the copy constraints fail, but
  `∏_H N_βγ = ∏_H Q_βγ` (`copyFingerprint_rbrSoundness`).
* `α`: `2 / |F|`. The bad event is that `gate`, `perm` or `bnd` fails on `H`, but the batch `B`
  vanishes on `H` (`plonkPowerBatch_rbrSoundness`).
* `ζ`: `4 (N - 1) / |F|`. The bad event is that `B ≠ t · (X ^ N - 1)`, but the two agree at `ζ`
  (`plonkZeroTest_rbrSoundness`).

Lines 1 and 3, the oracle messages `a` and `Z`, draw no challenge and add no error. Along every
path the errors sum to `(7N - 3) / |F|` (`Plonk.sum_plonkError_le`, from
`Plonk.Assembly.error_sum`). The bound `(3N - 1) / |F|` at `(β, γ)` is the joint bound of the
labeled permutation fingerprint for a uniform pair
(`Plonk.ConstraintSystem.prob_fingerprint_eq_zero_le`, D20 decision 5).

## Main definitions

* `Plonk.plonkAfterWitnessError ix`: the node error of lines 2 to 5.
* `Plonk.plonkError ix`: the node error of PLONK, `0` for round 1 and then
  `plonkAfterWitnessError ix`.
* `Plonk.plonkExtractor ix`: the straight-line extractor that returns the wire table of round 1.
* `Plonk.plonkDecoder ix`, `Plonk.plonkOutputRelation`: the output decoder and the output relation
  of PLONK. On acceptance, `plonkDecoder ix` returns the unit witness, and `plonkOutputRelation`
  imposes no further condition.
* `Plonk.hasUniformChallenges_plonkProtocolSpec`: the challenges of PLONK are uniform.
* `Plonk.plonkChallenges`: the number of challenges on a path.

## Main statements

* `Plonk.wireRelation_iff`: the input relation is the vanishing of the gate residual on `H` and
  the copy constraints of the prepared circuit.
* `Plonk.prob_mem_fingerprintLanguage_le`: for a wire table that fails the input relation, a
  uniform `(β, γ)` gives a claim of `fingerprintLanguage ix` with probability at most
  `(3N - 1) / |F|`.
* `Plonk.copyFingerprint_rbrSoundness`: round-by-round soundness of the copy fingerprint.
* `Plonk.grandProduct_outLanguage_eq`: the seam after the grand product.
* `Plonk.plonkAfterWitness_rbrSoundness`: round-by-round soundness of lines 2 to 5.
* `Plonk.plonk_rbrSoundness`: round-by-round soundness of PLONK, from the public inputs that have
  a wire table in `wireRelation ix`.
* `Plonk.sum_plonkError_le`: the errors along a path sum to `(7N - 3) / |F|`.
* `Plonk.plonkError_le`: every node error is at most `max (3N - 1) (4 (N - 1)) / |F|`.
* `Plonk.card_challengeNodesOn_le_plonkChallenges`: every path meets at most `plonkChallenges`
  challenges.
* `Plonk.plonk_nonAdaptiveSoundness`: soundness with error `(7N - 3) / |F|`.
* `Plonk.plonk_extractAlong`: a locally bounded knowledge state function from `wireRelation ix`
  whose extractor returns the wire table of round 1, `tr.1`.
* `Plonk.plonk_rbrKnowledgeSoundness`: round-by-round knowledge soundness from
  `wireRelation ix`.
* `Plonk.plonkDecoder_judgement_valid_iff`: an outcome of PLONK decodes to a valid output exactly
  when the verifier accepts.
* `Plonk.nonAdaptiveKnowledgeSoundnessWith_of_extractAlong`: knowledge soundness of a PLONK verifier
  with error `(7N - 3) / |F|`, from a locally bounded state function whose extractor is a fixed
  function `e stmt tr` of the statement and the transcript.
* `Plonk.plonk_nonAdaptiveKnowledgeSoundnessWith`: knowledge soundness from `wireRelation ix` with
  `plonkExtractor ix` and error `(7N - 3) / |F|` (D20, section 6.2).
* `Plonk.plonk_nonAdaptiveKnowledgeSoundness`: knowledge soundness with some straight-line
  extractor.

Every theorem uses the stateless uniform sampler `Choreo.uniformDraw (plonkProtocolSpec ix)`. The
sampler equation that `Choreo.rbrSoundnessUsing_bind` needs is `Choreo.uniformDraw_append`.

## Implementation notes

* **The errors follow the composition.** `plonkAfterWitnessError` nests `combineDraw` in the
  order of the binds in `plonkAfterWitness_eq_bind`. The composed theorem of
  `Choreo.rbrSoundnessUsing_bind` then has exactly this error, and no rewriting of errors is needed.
* **The errors are extended reals.** The node errors are `k / |F|` in `ℝ≥0∞`, the form of the
  stage theorems of `VanishingCheck.Univariate`. The path bound is stated with the division in
  `ℝ≥0`, the form of `Plonk.Assembly.error_sum`.
* **The copy constraints do not depend on the public input.** `wireRelation` states the copy
  constraints of the circuit prepared with the public input `x`, and the fingerprint uses the
  circuit `ix.prepared`, prepared with zero public constants. Both have the same wiring
  (`Plonk.Assembly.prepared_wireAt_eq`, through
  `Plonk.Assembly.inputRelation_iff_polynomialRelation`).
* **A named instance for the protocol spec.** The `SampleableType` instances of the challenges of
  `plonkProtocolSpec ix`, which the round-by-round security notions use, come from
  `HasUniformChallenges (plonkProtocolSpec ix)`. The term that instance search builds for it from
  the instances of the parts exceeds the size limit of instance search. The named instance
  `hasUniformChallenges_plonkProtocolSpec` keeps the term small.

## References

* [Gabizon, A., Williamson, Z. J., and Ciobotaru, O., *PLONK: Permutations over Lagrange-bases
  for Oecumenical Noninteractive arguments of Knowledge*][GWZC19], Sections 5 and 8.3.
* Design record D20, `docs/design/interaction-rebuild/D20-plonk.md`, sections 4.6, 6.2, 6.4
  and 8.2.
-/

@[expose] public section

namespace Plonk

open scoped ENNReal NNReal ProbabilityTheory
open CompPoly Interactive Interactive.Choreo Interaction OracleComp PFunctor FreeM

variable {F : Type} [Field F] [DecidableEq F] (ix : Index F)

/-! ### The claims after round 1 -/

section Claims

variable {ix}

/-- **The input relation as gates and copies.** The wire table `a` satisfies `wireRelation ix`
with public input `x` exactly when the gate residual with public input `x` vanishes on `H` and
the values of the wire polynomials on `H` satisfy the copy constraints of the prepared circuit
`ix.prepared`. The copy constraints of the prepared circuit do not depend on its public
constants (`Plonk.Assembly.prepared_wireAt_eq`). -/
theorem wireRelation_iff (x : Fin ix.ℓ → F) (a : Wires ix) :
    wireRelation ix (x, ()) a ↔
      Polynomial.ZeroOn ix.points (gateResidual ix x a).val.toPoly ∧
        ix.prepared.CopyConstraintsSatisfied
          (polynomialOccurrences ix.domain fun c => (a c).toPoly) := by
  rw [wireRelation, ← GrandProduct.wires_eq_toPoly,
    ← Plonk.Assembly.inputRelation_iff_polynomialRelation, Plonk.GrandProduct.InputRelation,
    EvaluationDomain.vanishes_iff_zeroOn]
  rfl

/-- **Equal products give a zero fingerprint.** If the claim `((x, (β, γ)), ((), a))` lies in
`fingerprintLanguage ix`, then the labeled permutation fingerprint of the values of `a` on `H` is
zero at `(β, γ)`. The difference of the two products over `H` is the fingerprint
(`Plonk.accumulator_products_sub_eq_fingerprint`). -/
theorem fingerprint_eq_zero_of_mem_fingerprintLanguage {x : Fin ix.ℓ → F} {a : Wires ix}
    {β γ : F} (h : ((x, (β, γ)), ((), a)) ∈ fingerprintLanguage ix) :
    PermutationFingerprint.fingerprint (polynomialOccurrences ix.domain fun c => (a c).toPoly)
      ix.labels.labelEmbedding ix.prepared.perm β γ = 0 := by
  have hprod := h.2
  rw [EvaluationDomain.prod_points, EvaluationDomain.prod_points,
    Plonk.GrandProduct.numerator_toPoly, Plonk.GrandProduct.denominator_toPoly,
    GrandProduct.wires_eq_toPoly] at hprod
  rw [← accumulator_products_sub_eq_fingerprint ix.domain ix.prepared ix.labels]
  exact sub_eq_zero.mpr hprod

variable [Fintype F] [SampleableType F]

/-- **The bad event of the copy fingerprint.** Let the wire table `a` fail `wireRelation ix` with
public input `x`. For a uniform `(β, γ)`, the claim `((x, (β, γ)), ((), a))` lies in
`fingerprintLanguage ix` with probability at most `(3N - 1) / |F|`.

If the gate residual fails on `H`, no `(β, γ)` puts the claim in the language. Otherwise the copy
constraints fail, and the claim lies in the language only if the fingerprint of the wire values
is zero at `(β, γ)` (`fingerprint_eq_zero_of_mem_fingerprintLanguage`). The fingerprint is a
nonzero polynomial in `(β, γ)`, which vanishes at a uniform pair with probability at most
`(3N - 1) / |F|` (`Plonk.ConstraintSystem.prob_fingerprint_eq_zero_le`). -/
theorem prob_mem_fingerprintLanguage_le (x : Fin ix.ℓ → F) (a : Wires ix)
    (h : ¬ wireRelation ix (x, ()) a) :
    Pr{let βγ ← $ᵗ (F × F)}[((x, βγ), ((), a)) ∈ fingerprintLanguage ix] ≤
      ((3 * ix.N - 1 : ℕ) : ℝ≥0∞) / Fintype.card F := by
  rw [wireRelation_iff] at h
  by_cases hgate : Polynomial.ZeroOn ix.points (gateResidual ix x a).val.toPoly
  · have hcopy : ¬ ix.prepared.CopyConstraintsSatisfied
        (polynomialOccurrences ix.domain fun c => (a c).toPoly) := fun hc => h ⟨hgate, hc⟩
    refine (prEvent_mono _ _ _ fun βγ hβγ =>
      fingerprint_eq_zero_of_mem_fingerprintLanguage (β := βγ.1) (γ := βγ.2) hβγ).trans ?_
    refine (ix.prepared.prob_fingerprint_eq_zero_le ix.labels _ hcopy).trans_eq ?_
    rw [ENNReal.coe_div (Nat.cast_ne_zero.mpr Fintype.card_ne_zero), ENNReal.coe_natCast,
      ENNReal.coe_natCast]
  · refine (prEvent_mono _ _ (fun _ => False) fun _ hβγ => hgate hβγ.1).trans ?_
    simp

end Claims

/-! ### The stage of the copy fingerprint -/

section CopyFingerprint

variable [Fintype F] [SampleableType F]

/-- **Round-by-round soundness of the copy fingerprint**, with error `(3N - 1) / |F|` at the
challenge `(β, γ)`, when `(β, γ)` is uniform on `F × F`. The stage is sound from `wireLanguage ix`
to `fingerprintLanguage ix`. Let the wire table `a` fail the input relation with public input
`x`. The claim after the stage holds only if the gate residual vanishes on `H` and the two
products over `H` agree. When the copy constraints fail, the products agree with probability at
most `(3N - 1) / |F|` (`prob_mem_fingerprintLanguage_le`). -/
theorem copyFingerprint_rbrSoundness :
    (oracleVerifier (copyFingerprint ix)).rbrSoundness (wireLanguage ix) (fingerprintLanguage ix)
      (fun _ => ((3 * ix.N - 1 : ℕ) : ℝ≥0∞) / Fintype.card F) := by
  refine RBRSoundnessTree.oracleVerifier_rbrSoundnessUsing _ _ _ _ _ fun ⟨x, ((), a)⟩ hfalse => ?_
  refine .oracleChallenge (fun βγ => ((x, βγ), ((), a)) ∈ fingerprintLanguage ix) (fun _ => ?_)
    fun βγ => .done fun hbad hacc => hbad ?_
  · exact prob_mem_fingerprintLanguage_le x a hfalse
  · rw [oracleVerifier_validAcceptance_iff, eval_copyFingerprint] at hacc
    exact hacc.2

end CopyFingerprint

/-! ### The seam after the grand product -/

section Seams

variable {ix}

/-- The permutation residual vanishes on `H` exactly when the recurrence residual of the grand
product of `accumulatorFactors ix` does: the two are negations of each other
(`permResidual_toPoly`). -/
private theorem zeroOn_permResidual_iff (s : FingerprintStmt ix) (a : Wires ix)
    (Z : CPolynomial.DegreeLT F ix.N) :
    Polynomial.ZeroOn ix.points (permResidual ix s.2.1 s.2.2 a Z).val.toPoly ↔
      Polynomial.ZeroOn ix.points (CyclicAccumulator.recurrenceResidual ix.ω
        ((accumulatorFactors ix).num s ((), a)).val.toPoly
        ((accumulatorFactors ix).den s ((), a)).val.toPoly Z.val.toPoly) := by
  simp only [permResidual_toPoly, accumulatorFactors, Plonk.GrandProduct.numerator_toPoly,
    Plonk.GrandProduct.denominator_toPoly, GrandProduct.wires_eq_toPoly, Polynomial.ZeroOn,
    Polynomial.eval_neg, neg_eq_zero]

/-- The boundary residual `L₀ · (Z - 1)` vanishes on `H` exactly when `Z(1) = 1`
(`CyclicAccumulator.vanishes_boundaryResidual_iff`): the first row sits at `ω ^ 0 = 1`. -/
private theorem zeroOn_boundary_iff (Z : CPolynomial.DegreeLT F ix.N) :
    Polynomial.ZeroOn ix.points
        (Plonk.GrandProduct.boundary ix.ω ix.hω ix.two_le Z).val.toPoly ↔
      Z.val.toPoly.eval 1 = 1 := by
  rw [Plonk.GrandProduct.boundary_toPoly, ← EvaluationDomain.vanishes_iff_zeroOn,
    CyclicAccumulator.vanishes_boundaryResidual_iff, EvaluationDomain.primitiveRoot_node,
    pow_zero]

variable (ix)

/-- **The seam after the grand product.** The output claims of the grand product of
`accumulatorFactors ix` on `H` are exactly the claims in which the three residuals of PLONK
vanish on `H`, the input claims of the power batch of `plonkResiduals ix`. The frame of
`accumulatorFactors ix` is the vanishing of the gate residual. The normalization `Z(1) = 1` is
the vanishing of the boundary residual, and the recurrence residual of the grand product is the
negation of the permutation residual `perm`. -/
theorem grandProduct_outLanguage_eq :
    (accumulatorFactors ix).outLanguage ix.ω ix.N ix.points =
      VanishingCheck.Univariate.familyLanguage (plonkResiduals ix) ix.points := by
  ext ⟨s, ⟨⟨⟨⟩, a⟩, Z⟩⟩
  rw [VanishingCheck.Univariate.GrandProduct.mem_outLanguage]
  constructor
  · rintro ⟨hgate, hone, hrec⟩ i
    fin_cases i
    · exact hgate
    · exact (zeroOn_permResidual_iff s a Z).mpr hrec
    · exact (zeroOn_boundary_iff Z).mpr hone
  · intro h
    exact ⟨h 0, (zeroOn_boundary_iff Z).mp (h 2), (zeroOn_permResidual_iff s a Z).mp (h 1)⟩

end Seams

/-! ### The errors -/

section Error

variable [Fintype F]

/-- **The round-by-round error of PLONK after round 1**: `(3N - 1) / |F|` at the challenge
`(β, γ)` of the copy fingerprint, nothing for the accumulator, `2 / |F|` at the batching
challenge `α`, and `4 (N - 1) / |F|` at the point `ζ` of the zero test. It is noncomputable only
because the error is an extended real number. -/
noncomputable def plonkAfterWitnessError :
    ChallengeNode oracleRoles (plonkAfterWitnessProtocolSpec ix) → ℝ≥0∞ :=
  combineDraw (m := fun _ => ℝ≥0∞) oracleRoles (OracleProtocolSpec.challenge (F × F) .done)
    (fun _ => FreeM.append (VanishingCheck.Univariate.grandProductProtocolSpec F ix.N) fun _ =>
      FreeM.append (OracleProtocolSpec.challenge F .done) fun _ =>
        VanishingCheck.Univariate.zeroTestProtocolSpec F ix.subgroupDomain (4 * (ix.N - 1)))
    (fun _ => ((3 * ix.N - 1 : ℕ) : ℝ≥0∞) / Fintype.card F) fun _ =>
  combineDraw (m := fun _ => ℝ≥0∞) oracleRoles
    (VanishingCheck.Univariate.grandProductProtocolSpec F ix.N)
    (fun _ => FreeM.append (OracleProtocolSpec.challenge F .done) fun _ =>
      VanishingCheck.Univariate.zeroTestProtocolSpec F ix.subgroupDomain (4 * (ix.N - 1)))
    0 fun _ =>
  combineDraw (m := fun _ => ℝ≥0∞) oracleRoles (OracleProtocolSpec.challenge F .done)
    (fun _ => VanishingCheck.Univariate.zeroTestProtocolSpec F ix.subgroupDomain (4 * (ix.N - 1)))
    (fun _ => 2 / Fintype.card F)
    fun _ _ => ((4 * (ix.N - 1) : ℕ) : ℝ≥0∞) / Fintype.card F

/-- **The round-by-round error of PLONK**: nothing for round 1, which draws no challenge, then
`plonkAfterWitnessError ix`. Along a path, the error is `(3N - 1) / |F|` at `(β, γ)`, `2 / |F|` at
`α`, `4 (N - 1) / |F|` at `ζ` and `0` at every other node. It is noncomputable only because the
error is an extended real number. -/
noncomputable def plonkError : ChallengeNode oracleRoles (plonkProtocolSpec ix) → ℝ≥0∞ :=
  combineDraw (m := fun _ => ℝ≥0∞) oracleRoles
    (OracleProtocolSpec.oracle (Wires ix) (wireInterface ix) OracleProtocolSpec.done)
    (fun _ => plonkAfterWitnessProtocolSpec ix) 0 fun _ => plonkAfterWitnessError ix

omit [DecidableEq F] in
/-- A path through one challenge and no other move meets that challenge once. -/
theorem sum_challengeNodesOn_challenge {C : Type} (e : ℝ≥0∞)
    (path : Path (OracleProtocolSpec.challenge C OracleProtocolSpec.done)) :
    ∑ _c ∈ challengeNodesOn oracleRoles (OracleProtocolSpec.challenge C OracleProtocolSpec.done)
      path,
      e = e := by
  obtain ⟨_, ⟨⟩⟩ := path
  rw [sum_challengeNodesOn_receiver (h := rfl), challengeNodesOn_pure, Finset.sum_empty, add_zero]

omit [DecidableEq F] in
/-- A path through an oracle message and then one challenge meets that challenge once. -/
private theorem sum_challengeNodesOn_oracle_challenge {X C : Type} {I : OracleInterface X}
    (e : ℝ≥0∞)
    (path : Path (OracleProtocolSpec.oracle X I
      (OracleProtocolSpec.challenge C OracleProtocolSpec.done))) :
    ∑ _c ∈ challengeNodesOn oracleRoles
      (OracleProtocolSpec.oracle X I (OracleProtocolSpec.challenge C OracleProtocolSpec.done)) path,
      e = e := by
  obtain ⟨_, path⟩ := path
  rw [sum_challengeNodesOn_sender (h := rfl)]
  exact sum_challengeNodesOn_challenge e path

omit [DecidableEq F] in
/-- **The error along a path of PLONK after round 1.** Every path meets `(β, γ)`, `α` and `ζ`
once each, and the errors along it sum to `(7N - 3) / |F|` (`Plonk.Assembly.error_sum`). -/
theorem sum_plonkAfterWitnessError_le (path : Path (plonkAfterWitnessProtocolSpec ix)) :
    ∑ c ∈ challengeNodesOn oracleRoles (plonkAfterWitnessProtocolSpec ix) path,
        plonkAfterWitnessError ix c ≤
      ((((7 * ix.N - 3 : ℕ) : ℝ≥0) / Fintype.card F : ℝ≥0) : ℝ≥0∞) := by
  simp only [plonkAfterWitnessError, sum_challengeNodesOn_combineDraw, Pi.zero_apply,
    Finset.sum_const_zero, zero_add, sum_challengeNodesOn_challenge,
    sum_challengeNodesOn_oracle_challenge]
  have hcard : (Fintype.card F : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [← Plonk.Assembly.error_sum ix.N ix.two_le, ENNReal.coe_add, ENNReal.coe_add,
    ENNReal.coe_div hcard, ENNReal.coe_div hcard, ENNReal.coe_div hcard, ENNReal.coe_natCast,
    ENNReal.coe_natCast, ENNReal.coe_natCast, ENNReal.coe_ofNat]
  exact (add_assoc _ _ _).symm.le

omit [DecidableEq F] in
/-- **The error along a path of PLONK.** Round 1 adds nothing, and the errors along every path
sum to `(7N - 3) / |F|` (`sum_plonkAfterWitnessError_le`). -/
theorem sum_plonkError_le (path : Path (plonkProtocolSpec ix)) :
    ∑ c ∈ challengeNodesOn oracleRoles (plonkProtocolSpec ix) path, plonkError ix c ≤
      ((((7 * ix.N - 3 : ℕ) : ℝ≥0) / Fintype.card F : ℝ≥0) : ℝ≥0∞) := by
  simp only [plonkError, sum_challengeNodesOn_combineDraw, Pi.zero_apply, Finset.sum_const_zero,
    zero_add]
  exact sum_plonkAfterWitnessError_le ix _

omit [DecidableEq F] in
/-- **A bound on every node error of PLONK.** Every challenge node has error at most
`max (3N - 1) (4 (N - 1)) / |F|`. The errors at `(β, γ)` and `ζ` are the two arguments of the
maximum, and the error `2 / |F|` at `α` is at most `(3N - 1) / |F|`, since `1 ≤ N`. -/
theorem plonkError_le (c : ChallengeNode oracleRoles (plonkProtocolSpec ix)) :
    plonkError ix c ≤
      ((((max (3 * ix.N - 1) (4 * (ix.N - 1)) : ℕ) : ℝ≥0) / Fintype.card F : ℝ≥0) : ℝ≥0∞) := by
  have hle {k M : ℕ} (h : k ≤ M) :
      (k : ℝ≥0∞) / Fintype.card F ≤ (((M : ℝ≥0) / Fintype.card F : ℝ≥0) : ℝ≥0∞) := by
    rw [ENNReal.coe_div (Nat.cast_ne_zero.mpr Fintype.card_ne_zero), ENNReal.coe_natCast,
      ENNReal.coe_natCast]
    exact ENNReal.div_le_div_right (Nat.cast_le.mpr h) _
  have hα : (2 : ℝ≥0∞) / Fintype.card F ≤
      ((((max (3 * ix.N - 1) (4 * (ix.N - 1)) : ℕ) : ℝ≥0) / Fintype.card F : ℝ≥0) : ℝ≥0∞) := by
    have h := hle (k := 2) (M := max (3 * ix.N - 1) (4 * (ix.N - 1)))
      (by have := ix.N_pos; omega)
    rwa [Nat.cast_ofNat] at h
  refine combineDraw_le oracleRoles _ _ _ _ (fun _ => bot_le) (fun _ => ?_) c
  refine combineDraw_le oracleRoles _ _ _ _ (fun _ => hle (le_max_left _ _)) (fun _ => ?_)
  refine combineDraw_le oracleRoles _ _ _ _ (fun _ => bot_le) (fun _ => ?_)
  exact combineDraw_le oracleRoles _ _ _ _ (fun _ => hα) fun _ _ => hle (le_max_right _ _)

end Error

/-! ### The challenges -/

section Counts

/-- **The challenges of PLONK**: `(β, γ)`, `α` and `ζ`. Every path of `plonkProtocolSpec ix`
meets at most this many challenges (`card_challengeNodesOn_le_plonkChallenges`). -/
def plonkChallenges : ℕ :=
  3

omit [DecidableEq F] in
/-- **Every path of PLONK meets at most `plonkChallenges` challenges**: the oracle messages `a`,
`Z` and `t` have none, and `(β, γ)`, `α` and `ζ` one each. This is the challenge count of the
uniform form of the state-restoration error. -/
theorem card_challengeNodesOn_le_plonkChallenges (path : Path (plonkProtocolSpec ix)) :
    (challengeNodesOn oracleRoles (plonkProtocolSpec ix) path).card ≤ plonkChallenges :=
  le_rfl

end Counts

/-! ### Round-by-round soundness -/

section Soundness

variable [Fintype F] [SampleableType F]

/-- The challenges of PLONK are uniform. Naming this instance keeps the instance term of the
round-by-round security notions of `oracleVerifier (plonk ix)` within the size limit of instance
search. -/
instance hasUniformChallenges_plonkProtocolSpec : HasUniformChallenges (plonkProtocolSpec ix) :=
  inferInstance

omit [DecidableEq F] [Fintype F] [SampleableType F] in
/-- The domain `H` of the zero test has `N ≤ 4 (N - 1)` points, since `2 ≤ N`. -/
private theorem card_points_le : ix.subgroupDomain.points.card ≤ 4 * (ix.N - 1) := by
  rw [show ix.subgroupDomain.points = ix.domain.points from rfl, EvaluationDomain.card_points]
  have := ix.two_le
  change ix.ℓ + ix.n ≤ 4 * (ix.ℓ + ix.n - 1)
  omega

/-- **Round-by-round soundness of the power batch of PLONK**, with error `2 / |F|` at `α`: the
power batch of the three residuals at `k = 3` (`VanishingCheck.Univariate.powerBatch_rbrSoundness`).
It is sound from the claims in which the three residuals vanish on `H` to the claims in which the
batch vanishes on `H`. -/
theorem plonkPowerBatch_rbrSoundness :
    (oracleVerifier (VanishingCheck.Univariate.powerBatch (plonkResiduals ix) (plonkBatch ix)
        (plonkBatch_toPoly ix))).rbrSoundness
      (VanishingCheck.Univariate.familyLanguage (plonkResiduals ix) ix.points)
      ((plonkBatch ix).language ix.points)
      (fun _ => 2 / Fintype.card F) := by
  have h := VanishingCheck.Univariate.powerBatch_rbrSoundness (plonkResiduals ix) (plonkBatch ix)
    (plonkBatch_toPoly ix) ix.points
  rwa [show ((3 - 1 : ℕ) : ℝ≥0∞) = 2 by norm_num] at h

/-- **Round-by-round soundness of the zero test of PLONK**, with error `4 (N - 1) / |F|` at `ζ`:
the zero test of the batch on `H` at the degree bound `4 (N - 1)`
(`VanishingCheck.Univariate.zeroTest_rbrSoundness`). Its hypothesis `|H| ≤ 4 (N - 1)` holds
since `2 ≤ N`. -/
theorem plonkZeroTest_rbrSoundness :
    (oracleVerifier
        (VanishingCheck.Univariate.zeroTest (plonkBatch ix) ix.subgroupDomain)).rbrSoundness
      ((plonkBatch ix).language ix.points) Set.univ
      (fun _ => ((4 * (ix.N - 1) : ℕ) : ℝ≥0∞) / Fintype.card F) :=
  VanishingCheck.Univariate.zeroTest_rbrSoundness (plonkBatch ix) ix.subgroupDomain
    (card_points_le ix)

/-- **Round-by-round soundness of PLONK after round 1**, with the error
`plonkAfterWitnessError ix`, when `F` is finite and the challenges are uniform. From a claim
`(x, ((), a))` in which the wire table `a` fails the input relation, the verifier accepts only
after a bad challenge. The proof composes the copy fingerprint
(`copyFingerprint_rbrSoundness`), the grand product
(`VanishingCheck.Univariate.grandProduct_rbrSoundnessUsing`), the power batch
(`plonkPowerBatch_rbrSoundness`) and the zero test (`plonkZeroTest_rbrSoundness`) with
`Choreo.rbrSoundnessUsing_bind`, joined at the seams `copyFingerprint_outLanguage` and
`grandProduct_outLanguage_eq`. -/
theorem plonkAfterWitness_rbrSoundness :
    (oracleVerifier (plonkAfterWitness ix)).rbrSoundness (wireLanguage ix) Set.univ
      (plonkAfterWitnessError ix) := by
  have h₂ := VanishingCheck.Univariate.grandProduct_rbrSoundnessUsing (accumulatorFactors ix) ix.ω
    ix.hω ⟨uniformDraw (VanishingCheck.Univariate.grandProductProtocolSpec F ix.N)⟩
  rw [grandProduct_outLanguage_eq] at h₂
  have h₁ := copyFingerprint_rbrSoundness ix
  rw [copyFingerprint_outLanguage] at h₁
  have h := rbrSoundnessUsing_bind (copyFingerprint ix) _ h₁
    (rbrSoundnessUsing_bind ((accumulatorFactors ix).grandProduct ix.ω ix.hω) _ h₂
      (rbrSoundnessUsing_bind _ _ (plonkPowerBatch_rbrSoundness ix)
        (plonkZeroTest_rbrSoundness ix)))
  rw [plonkAfterWitness_eq_bind, Choreo.rbrSoundness_iff_uniformDraw]
  simp only [uniformDraw_append]
  exact h

/-- **Round-by-round soundness of PLONK**, with the error `plonkError ix`, when `F` is finite and
the challenges are uniform. From a public input `x` for which no wire table satisfies the input
relation, the verifier accepts only after a bad challenge. Round 1 is sound with error `0`
(`Choreo.attachWitness_rbrSoundnessUsing`), and the later rounds by
`plonkAfterWitness_rbrSoundness`. -/
theorem plonk_rbrSoundness :
    (oracleVerifier (plonk ix)).rbrSoundness {q | ∃ a, wireRelation ix q a} Set.univ
      (plonkError ix) := by
  have h := rbrSoundnessUsing_bind (attachWitness (wireInterface ix)) (plonkAfterWitness ix)
    (attachWitness_rbrSoundnessUsing (L := wireLanguage ix) (rel := wireRelation ix)
      (fun _ _ a h => ⟨a, h⟩)
      ⟨uniformDraw _⟩)
    (plonkAfterWitness_rbrSoundness ix)
  rw [plonk_eq_bind, Choreo.rbrSoundness_iff_uniformDraw, uniformDraw_append]
  exact h

/-- **Soundness of PLONK**, with error `(7N - 3) / |F|`, when `F` is finite and the challenges are
uniform. Let no wire table satisfy the input relation with public input `x`. On `x`, every prover
makes the verifier accept with probability at most `(7N - 3) / |F|`. The errors of
`plonk_rbrSoundness` sum to this bound along every path (`sum_plonkError_le`). -/
theorem plonk_nonAdaptiveSoundness :
    (oracleVerifier (plonk ix)).nonAdaptiveSoundness
      (.ofStateless ⟨uniformDraw (plonkProtocolSpec ix)⟩)
      {q | ∃ a, wireRelation ix q a} Set.univ
      ((((7 * ix.N - 3 : ℕ) : ℝ≥0) / Fintype.card F : ℝ≥0) : ℝ≥0∞) :=
  nonAdaptiveSoundness_of_rbrSoundnessUsing_le (plonk_rbrSoundness ix) (sum_plonkError_le ix)

/-! ### Knowledge -/

/-- **The certified extractor of PLONK.** Let `F` be finite and the challenges uniform. The
verifier of PLONK has a knowledge state function `K` from `wireRelation ix` that is locally
bounded with the error `plonkError ix`. The extractor of `K` returns the wire table of round 1:
along every full transcript `tr`, `K.extractAlong stmt tr ()` is `some tr.1`.

The state function is that of `Choreo.attachWitness_bind_extractAlong`: the certificate of
round 1 followed by the knowledge state function of the round-by-round soundness of the later
rounds (`plonkAfterWitness_rbrSoundness`). Its hypothesis `hL` holds by definition: a claim
`(x, ((), a))` lies in `wireLanguage ix` exactly when `wireRelation ix (x, ()) a`. -/
theorem plonk_extractAlong :
    ∃ K : KnowledgeStateFunction oracleRoles (plonkProtocolSpec ix)
        ((Fin ix.ℓ → F) × OracleBundle.empty.Data) (fun _ _ => Unit) (fun _ => Wires ix)
        (wireRelation ix)
        (fun stmt tr _ => (oracleVerifier (plonk ix)).validAcceptance stmt tr
          {out | out ∈ Set.univ}),
      K.LocallyBounded ⟨uniformDraw (plonkProtocolSpec ix)⟩ (plonkError ix) ∧
      ∀ stmt tr, K.extractAlong stmt tr () = some tr.1 := by
  rw [plonk_eq_bind, uniformDraw_append]
  exact attachWitness_bind_extractAlong (plonkAfterWitness ix) (fun _ _ _ h => h) _
    (plonkAfterWitness_rbrSoundness ix)

/-- **Round-by-round knowledge soundness of PLONK**, from `wireRelation ix`, with the error
`plonkError ix`, when `F` is finite and the challenges are uniform. The theorem forgets the
extractor equation of `plonk_extractAlong`. -/
theorem plonk_rbrKnowledgeSoundness :
    (oracleVerifier (plonk ix)).rbrKnowledgeSoundness (wireRelation ix)
      (fun _ _ out (_ : Unit) => out ∈ Set.univ)
      (plonkError ix) := by
  obtain ⟨K, hK, -⟩ := plonk_extractAlong ix
  exact (OracleVerifier.rbrKnowledgeSoundnessUsing_iff _ _ _ _ _).mpr ⟨K, hK⟩

end Soundness

/-! ### Straight-line knowledge -/

section StraightLine

/-- **The straight-line extractor of PLONK** (D20, section 6.3). On a full transcript `tr` it
returns the wire table `tr.1` of round 1. It ignores the prover's output and draws no coins. -/
def plonkExtractor :
    Extractor.OracleStraightLine (plonkProtocolSpec ix) ((Fin ix.ℓ → F) × OracleBundle.empty.Data)
      (Wires ix) (fun _ => Unit) :=
  fun _ tr _ => OptionT.mk (pure (some tr.1))

/-- **The output decoder of PLONK** (D20, section 6.3). The verifier outputs `()` with no oracle,
and the prover outputs `()`. The decoder reads no claim, reads the output witness `()` from every
accepted run, and converts it to `()`. -/
def plonkDecoder :
    Extractor.OutputDecoder (roles := oracleRoles) («protocol» := plonkProtocolSpec ix)
      (ProverOut := fun _ => Unit) (WitOut := fun _ => Unit)
      (OracleVerifier.Output Unit OracleBundle.empty) Unit where
  claim _ _ := none
  witness _ _ _ := some ()
  convert _ _ _ := ()

/-- **The output relation of PLONK**: every output pair. The verifier's check is the only
condition on an accepted run. -/
def plonkOutputRelation : Set (OracleVerifier.Output Unit OracleBundle.empty × Unit) := Set.univ

omit [DecidableEq F] in
/-- **A PLONK output is valid exactly when the verifier accepts.** An outcome `obs` of `plonk ix`
decodes to a valid output of `plonkOutputRelation` exactly when its verdict `obs.2.2` is `some`.
The knowledge theorems below therefore bound the probability that the verifier accepts while the
extracted wire table fails the input relation. -/
theorem plonkDecoder_judgement_valid_iff
    (obs : Outcome oracleRoles (plonkProtocolSpec ix) (fun _ => Unit)
      (OracleVerifier.Output Unit OracleBundle.empty)) :
    (plonkDecoder ix).judgement.valid plonkOutputRelation obs ↔ obs.2.2.isSome := by
  constructor
  · rintro ⟨stmt, h, -⟩
    exact Option.isSome_iff_exists.2 ⟨stmt, h⟩
  · intro h
    obtain ⟨stmt, hs⟩ := Option.isSome_iff_exists.1 h
    exact ⟨stmt, hs, (), rfl, Set.mem_univ _⟩

variable [Fintype F] [SampleableType F]

omit [DecidableEq F] in
/-- **Straight-line knowledge from a certified extractor** (the four steps of D20, section 6.3).
Let `V` be a verifier of the protocol spec of PLONK, and let `K` be a knowledge state function of
`V` from `inputRelation` that is locally bounded with the error `plonkError ix`. Suppose that
backward extraction with `K` along every full transcript `tr` returns `e stmt tr`. Then the
extractor that returns `e stmt tr` makes `V` knowledge sound with the decoder `plonkDecoder ix`, the
output relation `plonkOutputRelation` and the error `(7N - 3) / |F|`.

The proof applies `OracleVerifier.nonAdaptiveKnowledgeSoundnessWith_of_rbrKnowledgeSoundnessUsing`
to `K` with the decoder map that returns `()`, rewrites its extractor with the extraction equation,
and bounds the path sums of `plonkError ix` with `sum_plonkError_le`. -/
theorem nonAdaptiveKnowledgeSoundnessWith_of_extractAlong {WitIn : Type}
    {V : OracleVerifier (plonkProtocolSpec ix) (Fin ix.ℓ → F) Unit OracleBundle.empty
      OracleBundle.empty}
    {inputRelation : Set (((Fin ix.ℓ → F) × OracleBundle.empty.Data) × WitIn)}
    (K : KnowledgeStateFunction oracleRoles (plonkProtocolSpec ix)
      ((Fin ix.ℓ → F) × OracleBundle.empty.Data) (fun _ _ => Unit) (fun _ => WitIn)
      (fun stmt w => (stmt, w) ∈ inputRelation)
      (fun stmt tr _ => V.validAcceptance stmt tr {out | out ∈ Set.univ}))
    (hK : K.LocallyBounded ⟨uniformDraw (plonkProtocolSpec ix)⟩ (plonkError ix))
    (e : (Fin ix.ℓ → F) × OracleBundle.empty.Data → OracleTranscript (plonkProtocolSpec ix) → WitIn)
    (hext : ∀ stmt tr, K.extractAlong stmt tr () = some (e stmt tr)) :
    V.nonAdaptiveKnowledgeSoundnessWith (.ofStateless ⟨uniformDraw (plonkProtocolSpec ix)⟩)
      inputRelation plonkOutputRelation (plonkDecoder ix)
      (fun stmt tr _ => OptionT.mk (pure (some (e stmt tr))))
      ((((7 * ix.N - 3 : ℕ) : ℝ≥0) / Fintype.card F : ℝ≥0) : ℝ≥0∞) := by
  have h := OracleVerifier.nonAdaptiveKnowledgeSoundnessWith_of_rbrKnowledgeSoundnessUsing
    (outputRelation := plonkOutputRelation) (relOut := fun _ _ out (_ : Unit) => out ∈ Set.univ)
    K hK (plonkDecoder ix) (fun _ _ _ => some ()) fun _ _ _ _ _ _ _ _ => ⟨(), rfl, trivial⟩
  have hE : K.oracleStraightLineExtractor (WitOut := fun _ => Unit) (fun _ _ _ => some ()) =
      fun stmt tr _ => OptionT.mk (pure (some (e stmt tr))) := by
    funext stmt tr out
    simp only [KnowledgeStateFunction.oracleStraightLineExtractor, Option.bind_some, hext]
  rw [hE, OracleVerifier.nonAdaptiveKnowledgeSoundnessWith_iff] at h
  rw [OracleVerifier.nonAdaptiveKnowledgeSoundnessWith_iff]
  exact AdversaryModel.knowledgeSoundnessWith_mono h (iSup_le (sum_plonkError_le ix))

/-- **Knowledge soundness of PLONK, with its extractor**, with error `(7N - 3) / |F|`, when `F` is
finite and the challenges are uniform (D20, section 6.2). For every prover and every public input,
the probability that the verifier accepts but `plonkExtractor ix` does not return a wire table in
`wireRelation ix` is at most `(7N - 3) / |F|`. The extractor reads the wire table of round 1
from the transcript.

The proof applies `nonAdaptiveKnowledgeSoundnessWith_of_extractAlong` to the knowledge state
function of `plonk_extractAlong`, whose extractor returns `tr.1`. The bound keeps the exact sum of
the node errors along each path. -/
theorem plonk_nonAdaptiveKnowledgeSoundnessWith :
    (oracleVerifier (plonk ix)).nonAdaptiveKnowledgeSoundnessWith
      (.ofStateless ⟨uniformDraw (plonkProtocolSpec ix)⟩)
      {q | wireRelation ix q.1 q.2} plonkOutputRelation (plonkDecoder ix) (plonkExtractor ix)
      ((((7 * ix.N - 3 : ℕ) : ℝ≥0) / Fintype.card F : ℝ≥0) : ℝ≥0∞) := by
  obtain ⟨K, hK, hext⟩ := plonk_extractAlong ix
  exact nonAdaptiveKnowledgeSoundnessWith_of_extractAlong ix K hK (fun _ tr => tr.1) hext

/-- **Knowledge soundness of PLONK**, with error `(7N - 3) / |F|`, when `F` is finite and the
challenges are uniform (D20, section 6.2). It forgets the extractor of
`plonk_nonAdaptiveKnowledgeSoundnessWith`. -/
theorem plonk_nonAdaptiveKnowledgeSoundness :
    (oracleVerifier (plonk ix)).nonAdaptiveKnowledgeSoundness
      (.ofStateless ⟨uniformDraw (plonkProtocolSpec ix)⟩)
      {q | wireRelation ix q.1 q.2} plonkOutputRelation (plonkDecoder ix)
      ((((7 * ix.N - 3 : ℕ) : ℝ≥0) / Fintype.card F : ℝ≥0) : ℝ≥0∞) :=
  (OracleVerifier.nonAdaptiveKnowledgeSoundness_iff _ _ _ _ _ _).mpr
    ⟨_, (OracleVerifier.nonAdaptiveKnowledgeSoundnessWith_iff _ _ _ _ _ _ _).mp
      (plonk_nonAdaptiveKnowledgeSoundnessWith ix)⟩

end StraightLine

end Plonk
