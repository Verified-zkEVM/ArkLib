/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import ArkLib.Interactive.Choreo.CompletenessError
public import ArkLib.ProofSystem.Plonk.Security

/-!
# Completeness of PLONK

This file proves that the PLONK block `Plonk.plonk` is complete for the input relation
`Plonk.wireRelation`, with error `3N / |F|`, where `N` is the number of rows (D20, sections 6.2
and 8.1). The honest prover fails only when one of the `3N` affine factors
`a_c(h) + β S_σc(h) + γ` of the denominator of the accumulator vanishes at the challenges
`(β, γ)` (GWZC19, Section 5, footnote 9). The paper's prover aborts in that case. The prover of
the port continues with totalized division and may still be accepted, but the theorem claims
acceptance only outside that event.

## Proof map

The proof composes the completeness theorems of the five stages (D20, section 8.2):

| Line | Output claim | Stage theorem |
|---|---|---|
| 1 | `wireLanguage ix` | `Plonk.attachWires_perfectlyComplete` |
| 2 | `(accumulatorFactors ix).honestInLanguage H` | `Plonk.copyFingerprint_completeOutside` |
| 3 | the residuals vanish on `H` | `Plonk.plonkGrandProduct_perfectlyComplete` |
| 4 | the batch vanishes on `H` | `Plonk.plonkPowerBatch_perfectlyComplete` |
| 5 | every claim | `Plonk.plonkZeroTest_perfectlyComplete` |

Lines 1, 3, 4 and 5 are perfectly complete. Line 2 is complete outside the bad event
`Plonk.GrandProduct.BadChallenge` at `(β, γ)`: a zero factor of the denominator. Outside it, the
denominator has no zero on `H`, which the grand product needs to build the accumulator. The
seam after line 3 is `Plonk.grandProduct_outLanguage_eq`.

`Choreo.PerfectlyComplete.bind` joins lines 3 to 5, and `Choreo.CompleteOutside.bind` adds lines
2 and 1 (`Plonk.plonkAfterWitness_completeOutside`, `Plonk.plonk_completeOutside`). The bad
events of PLONK are the bad events of line 2, read at the wire table that line 1 sends
(`Plonk.plonkBadEvents`). For every wire table, honest or not, a uniform `(β, γ)` is bad with
probability at most `3N / |F|` (`Plonk.prob_badChallenge_le`). This uniform bound is the
premise of `BadEventTree.bounded_append` (`Plonk.plonkBadEvents_bounded`).
`Choreo.CompleteOutside.completeness` then gives `Plonk.plonk_completeness`.

## Main definitions

* `Plonk.fingerprintBadEvents ix q`: the bad event of the copy fingerprint at the claim `q`.
* `Plonk.plonkAfterWitnessBadEvents ix q`, `Plonk.plonkBadEvents ix q`: the bad events of PLONK
  after round 1 and of PLONK.
* `Plonk.plonkCompletenessError ix`: the node error of completeness, `3N / |F|` at `(β, γ)` and
  `0` at every other node.

## Main statements

* `Plonk.copyFingerprint_completeOutside`: the copy fingerprint is complete outside
  `Plonk.GrandProduct.BadChallenge`, from `wireLanguage ix` to the honest input claims of the
  grand product.
* `Plonk.fingerprintBadEvents_bounded`: the bad event of the copy fingerprint has probability at
  most `3N / |F|` at every claim.
* `Plonk.plonk_completeOutside`: PLONK is complete outside `plonkBadEvents ix`.
* `Plonk.sum_plonkCompletenessError_le`: the completeness errors along a path sum to `3N / |F|`.
* `Plonk.plonk_completeness`: completeness of PLONK with error `3N / |F|`.

## References

* [Gabizon, A., Williamson, Z. J., and Ciobotaru, O., *PLONK: Permutations over Lagrange-bases
  for Oecumenical Noninteractive arguments of Knowledge*][GWZC19], Sections 5 and 8.3.
* Design record D20, `docs/design/interaction-rebuild/D20-plonk.md`, sections 4.2, 6.2, 8.1
  and 8.2.
-/

@[expose] public section

namespace Plonk

open scoped ENNReal NNReal ProbabilityTheory
open CompPoly Interactive Interactive.Choreo Interaction OracleComp PFunctor FreeM

variable {F : Type} [Field F] [DecidableEq F] (ix : Index F)

/-! ### The stages -/

section Stages

/-- **Round 1 is perfectly complete.** If the wire table `a` satisfies `wireRelation ix` on the
input claim `(x, ())`, the prover sends `a` and the claim `(x, ((), a))` lies in
`wireLanguage ix` (`Choreo.attachWitness_perfectlyComplete`). -/
theorem attachWires_perfectlyComplete :
    PerfectlyComplete (attachWitness (StmtIn := Fin ix.ℓ → F) (In := OracleBundle.empty)
      (wireInterface ix)) {q | wireRelation ix q.1 q.2} {q | q.1 ∈ wireLanguage ix} :=
  attachWitness_perfectlyComplete fun _ _ _ h => h

/-- **The bad event of the copy fingerprint** at the claim `q = (x, ((), a))`: the challenges
`(β, γ)` make a factor `a_c(h) + β S_σc(h) + γ` of the denominator zero at a point `h` of `H`
(`Plonk.GrandProduct.BadChallenge`). The event reads only the wire table `a`. -/
def fingerprintBadEvents (q : (Fin ix.ℓ → F) × (WireBundle ix).Data) :
    BadEventTree oracleRoles (OracleProtocol.challenge (F × F) .done) :=
  .oracleChallenge (fun βγ => Plonk.GrandProduct.BadChallenge ix.ω ix.hω ix.prepared ix.labels
    q.2.2 βγ.1 βγ.2) fun _ => .done

/-- **Completeness of the copy fingerprint outside a zero denominator** (D20, section 4.2). Let
the claim `(x, ((), a))` lie in `wireLanguage ix`, and let the challenges `(β, γ)` avoid
`fingerprintBadEvents ix`. Then the output claim `((x, (β, γ)), ((), a))` lies in the honest input
language of the grand product of `accumulatorFactors ix` on `H`:

* the gate residual vanishes on `H`, by `wireRelation_iff`;
* the products of the numerator and the denominator over `H` agree, since the wire values satisfy
  the copy constraints (`Plonk.accumulator_products_eq_of_copy`);
* the denominator has no zero on `H`, since no factor vanishes
  (`Plonk.accumulatorDenominator_ne_zero`). -/
theorem copyFingerprint_completeOutside :
    CompleteOutside (copyFingerprint ix) {q | q.1 ∈ wireLanguage ix}
      {q | q.1 ∈ (accumulatorFactors ix).honestInLanguage ix.points}
      (fingerprintBadEvents ix) := by
  rintro ⟨x, d, a⟩ w hrel obs hobs hclean
  simp only [Choreo.jointRun, copyFingerprint, Choreo.withInputOracles,
    Choreo.jointRunAux_challenge, Choreo.jointRunAux_finish, simulateQ_pure,
    mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hobs
  obtain ⟨βγ, -, _, rfl, rfl⟩ := hobs
  have hgood : ¬ Plonk.GrandProduct.BadChallenge ix.ω ix.hω ix.prepared ix.labels a βγ.1 βγ.2 :=
    fun hbad => hclean (Or.inl hbad)
  obtain ⟨hgate, hcopy⟩ := (wireRelation_iff x a).1 hrel
  have hw : Plonk.GrandProduct.wires a = fun c => (a c).toPoly :=
    funext fun c => Subtype.ext (CPolynomial.DegreeLT.coe_toPoly (a c)).symm
  rw [← hw] at hcopy
  refine ⟨rfl, ⟨hgate, ?_⟩, fun h hh => ?_⟩
  · change ∏ h ∈ ix.domain.points,
        (Plonk.GrandProduct.numerator ix.ω ix.hω ix.labels a βγ.1 βγ.2).toPoly.eval h =
      ∏ h ∈ ix.domain.points,
        (Plonk.GrandProduct.denominator ix.ω ix.hω ix.prepared ix.labels a βγ.1 βγ.2).toPoly.eval h
    rw [EvaluationDomain.prod_points, EvaluationDomain.prod_points,
      Plonk.GrandProduct.numerator_toPoly, Plonk.GrandProduct.denominator_toPoly]
    exact accumulator_products_eq_of_copy ix.domain ix.prepared ix.labels _ hcopy _ _
  · obtain ⟨i, rfl⟩ := EvaluationDomain.mem_points.1 hh
    change (Plonk.GrandProduct.denominator ix.ω ix.hω ix.prepared ix.labels a βγ.1
      βγ.2).toPoly.eval (ix.domain.node i) ≠ 0
    rw [Plonk.GrandProduct.denominator_toPoly]
    exact accumulatorDenominator_ne_zero ix.domain _ _ _ _ hgood i

/-- **The grand product of PLONK is perfectly complete**
(`VanishingCheck.Univariate.grandProduct_perfectlyComplete`). From a claim whose gate residual
vanishes on `H`, whose products agree and whose denominator has no zero on `H`, the honest
accumulator gives a claim in which the three residuals of PLONK vanish on `H`. The seam is
`grandProduct_outLanguage_eq`. -/
theorem plonkGrandProduct_perfectlyComplete :
    PerfectlyComplete ((accumulatorFactors ix).grandProduct ix.ω ix.hω)
      {q | q.1 ∈ (accumulatorFactors ix).honestInLanguage ix.points}
      {q | q.1 ∈ VanishingCheck.Univariate.familyLanguage (plonkResiduals ix) ix.points} := by
  have h := VanishingCheck.Univariate.grandProduct_perfectlyComplete (accumulatorFactors ix)
    (ω := ix.ω) (hω := ix.hω) ix.N_pos
  rwa [grandProduct_outLanguage_eq] at h

/-- **The power batch of PLONK is perfectly complete**
(`VanishingCheck.Univariate.generatorBatch_perfectlyComplete`): if the three residuals vanish on
`H`, their batch `B` also vanishes on `H`. -/
theorem plonkPowerBatch_perfectlyComplete :
    PerfectlyComplete (VanishingCheck.Univariate.powerBatch (plonkResiduals ix) (plonkBatch ix)
        (plonkBatch_toPoly ix))
      {q | q.1 ∈ VanishingCheck.Univariate.familyLanguage (plonkResiduals ix) ix.points}
      {q | q.1 ∈ (plonkBatch ix).language ix.points} :=
  VanishingCheck.Univariate.generatorBatch_perfectlyComplete _ _ _ _ ix.points

/-- **The zero test of PLONK is perfectly complete**
(`VanishingCheck.Univariate.zeroTest_perfectlyComplete`): if the batch `B` vanishes on `H`, the
honest quotient passes the check at every `ζ`. -/
theorem plonkZeroTest_perfectlyComplete :
    PerfectlyComplete (VanishingCheck.Univariate.zeroTest (plonkBatch ix) ix.subgroupDomain)
      {q | q.1 ∈ (plonkBatch ix).language ix.points} Set.univ :=
  VanishingCheck.Univariate.zeroTest_perfectlyComplete (plonkBatch ix) ix.subgroupDomain

end Stages

/-! ### The composition -/

section Composition

/-- **The bad events of PLONK after round 1** at the claim `q`: the bad event of the copy
fingerprint (`fingerprintBadEvents`), and no bad event at the later challenges. -/
def plonkAfterWitnessBadEvents (q : (Fin ix.ℓ → F) × (WireBundle ix).Data) :
    BadEventTree oracleRoles (plonkAfterWitnessProtocol ix) :=
  (fingerprintBadEvents ix q).append fun _ => BadEventTree.none _

/-- **The bad events of PLONK** on the input claim `q = (x, ())`: after the wire table `a` of
round 1, the bad events of `plonkAfterWitnessBadEvents` at the claim `(x, ((), a))`. -/
def plonkBadEvents (q : (Fin ix.ℓ → F) × OracleBundle.empty.Data) :
    BadEventTree oracleRoles (plonkProtocol ix) :=
  (BadEventTree.none _).append fun tr => plonkAfterWitnessBadEvents ix (q.1, (q.2, tr.1))

/-- **PLONK after round 1 is complete outside its bad events**, from `wireLanguage ix` to every
output. The copy fingerprint (`copyFingerprint_completeOutside`) is followed by the perfectly
complete grand product, power batch and zero test. -/
theorem plonkAfterWitness_completeOutside :
    CompleteOutside (plonkAfterWitness ix) {q | q.1 ∈ wireLanguage ix} Set.univ
      (plonkAfterWitnessBadEvents ix) := by
  rw [plonkAfterWitness_eq_bind]
  exact (copyFingerprint_completeOutside ix).bind
    ((plonkGrandProduct_perfectlyComplete ix).bind
      ((plonkPowerBatch_perfectlyComplete ix).bind
        (plonkZeroTest_perfectlyComplete ix))).completeOutside

/-- **PLONK is complete outside its bad events**, from `wireRelation ix` to every output. Round 1
(`attachWires_perfectlyComplete`) is followed by `plonkAfterWitness_completeOutside`. -/
theorem plonk_completeOutside :
    CompleteOutside (plonk ix) {q | wireRelation ix q.1 q.2} Set.univ (plonkBadEvents ix) := by
  rw [plonk_eq_bind]
  exact (attachWires_perfectlyComplete ix).completeOutside.bind
    (plonkAfterWitness_completeOutside ix)

end Composition

/-! ### The error -/

section Error

variable [Fintype F]

/-- **The node error of completeness after round 1**: `3N / |F|` at `(β, γ)` and `0` at every
later node. It is noncomputable only because the error is an extended real number. -/
noncomputable def plonkAfterWitnessCompletenessError :
    ChallengeNode oracleRoles (plonkAfterWitnessProtocol ix) → ℝ≥0∞ :=
  combineDraw (m := fun _ => ℝ≥0∞) oracleRoles (OracleProtocol.challenge (F × F) .done)
    (fun _ => FreeM.append (VanishingCheck.Univariate.grandProductProtocol F ix.N) fun _ =>
      FreeM.append (OracleProtocol.challenge F .done) fun _ =>
        VanishingCheck.Univariate.zeroTestProtocol F ix.subgroupDomain (4 * (ix.N - 1)))
    (fun _ => ((((3 * ix.N : ℕ) : ℝ≥0) / Fintype.card F : ℝ≥0) : ℝ≥0∞)) fun _ => 0

/-- **The node error of completeness of PLONK**: nothing for round 1, then
`plonkAfterWitnessCompletenessError ix`. Along every path, the error is `3N / |F|` at `(β, γ)`
and `0` at every other node. It is noncomputable only because the error is an extended real
number. -/
noncomputable def plonkCompletenessError : ChallengeNode oracleRoles (plonkProtocol ix) → ℝ≥0∞ :=
  combineDraw (m := fun _ => ℝ≥0∞) oracleRoles
    (OracleProtocol.oracle (Wires ix) (wireInterface ix) OracleProtocol.done)
    (fun _ => plonkAfterWitnessProtocol ix) 0 fun _ => plonkAfterWitnessCompletenessError ix

omit [DecidableEq F] in
/-- A path through one challenge and no other move meets that challenge once. -/
private theorem sum_challengeNodesOn_challenge' {C : Type} (e : ℝ≥0∞)
    (path : Path (OracleProtocol.challenge C OracleProtocol.done)) :
    ∑ _c ∈ challengeNodesOn oracleRoles (OracleProtocol.challenge C OracleProtocol.done) path,
      e = e := by
  obtain ⟨_, ⟨⟩⟩ := path
  rw [sum_challengeNodesOn_receiver (h := rfl), challengeNodesOn_pure, Finset.sum_empty, add_zero]

omit [DecidableEq F] in
/-- **The completeness error along a path of PLONK.** Every path meets `(β, γ)` once, and the
errors along it sum to `3N / |F|`. -/
theorem sum_plonkCompletenessError_le (path : Path (plonkProtocol ix)) :
    ∑ c ∈ challengeNodesOn oracleRoles (plonkProtocol ix) path, plonkCompletenessError ix c ≤
      ((((3 * ix.N : ℕ) : ℝ≥0) / Fintype.card F : ℝ≥0) : ℝ≥0∞) := by
  simp only [plonkCompletenessError, plonkAfterWitnessCompletenessError,
    sum_challengeNodesOn_combineDraw, Pi.zero_apply, Finset.sum_const_zero, zero_add, add_zero,
    sum_challengeNodesOn_challenge', le_refl]

variable [SampleableType F]

/-- **The bad event of the copy fingerprint is rare** at every claim `q`, honest or not. For a
uniform `(β, γ)`, a factor of the denominator vanishes on `H` with probability at most
`3N / |F|` (`Plonk.prob_badChallenge_le`). -/
theorem fingerprintBadEvents_bounded (q : (Fin ix.ℓ → F) × (WireBundle ix).Data) :
    (fingerprintBadEvents ix q).Bounded ⟨uniformDraw (OracleProtocol.challenge (F × F) .done)⟩
      fun _ => ((((3 * ix.N : ℕ) : ℝ≥0) / Fintype.card F : ℝ≥0) : ℝ≥0∞) :=
  ⟨prob_badChallenge_le ix.domain _ _, fun _ _ => trivial⟩

/-- **The bad events of PLONK are bounded** by `plonkCompletenessError ix` under the uniform
sampler, at every input claim. Round 1 and the stages after the copy fingerprint have no bad
event (`BadEventTree.bounded_none`). The copy fingerprint is bounded at every wire table
(`fingerprintBadEvents_bounded`), which is the premise of `BadEventTree.bounded_append`. -/
theorem plonkBadEvents_bounded (q : (Fin ix.ℓ → F) × OracleBundle.empty.Data) :
    (plonkBadEvents ix q).Bounded ⟨uniformDraw (plonkProtocol ix)⟩ (plonkCompletenessError ix) := by
  simp only [plonkProtocol, plonkAfterWitnessProtocol, uniformDraw_append]
  exact BadEventTree.bounded_append _ _ _ _ _ _ (BadEventTree.bounded_none _) fun tr _ =>
    BadEventTree.bounded_append _ _ _ _ _ _ (fingerprintBadEvents_bounded ix _) fun _ _ =>
      BadEventTree.bounded_none _

/-- **Completeness of PLONK**, with error `3N / |F|`, when `F` is finite and the challenges are
uniform (D20, section 6.2). For every public input `x` and wire table `a` that satisfies
`wireRelation ix`, the honest run is accepted with probability at least `1 - 3N / |F|`. The honest
prover fails only when a factor of the denominator of the accumulator vanishes at `(β, γ)`.

The proof applies `Choreo.CompleteOutside.completeness` to `plonk_completeOutside` with the bound
`plonkBadEvents_bounded`, and sums the errors along each path with
`sum_plonkCompletenessError_le`. -/
theorem plonk_completeness :
    (oracleReduction (plonk ix)).completeness (.ofStateless ⟨uniformDraw (plonkProtocol ix)⟩)
      {q | wireRelation ix q.1 q.2} Set.univ
      ((((3 * ix.N : ℕ) : ℝ≥0) / Fintype.card F : ℝ≥0) : ℝ≥0∞) :=
  OracleReduction.completeness_mono
    ((plonk_completeOutside ix).completeness fun stmt _ _ => plonkBadEvents_bounded ix stmt)
    (iSup_le (sum_plonkCompletenessError_le ix))

end Error

end Plonk
