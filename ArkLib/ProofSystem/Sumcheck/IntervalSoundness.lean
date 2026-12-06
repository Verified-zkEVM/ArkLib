/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import ArkLib.ProofSystem.Sumcheck.Indexed

/-! # Interaction-layer suffix Sumcheck soundness

The round-by-round state records the truth of the remaining indexed sum. The generic oracle
verifier implication bounds the actual run by the number of remaining challenges times the
single-round polynomial agreement bound.

`intervalVerifier_soundness` covers suffixes only: it assumes `start + count = n` and fresh
uniform challenges. It bounds the probability that the run returns an accepted **true** output
claim from a false input claim. The list and injective corollaries specialize this theorem.
`intervalRoundExecute_soundness` in `IntervalRoundSoundness` gives the local one-round bound at
every variable position. A soundness theorem for an interior endpoint `start + count < n` is
follow-up work.

The remaining-claim recurrence and the agreement bound at a fresh challenge follow the sum-check
analysis of [LFKN92] in the form of [Thaler2023], §4.1 and Proposition 4.1. Three details differ
here. Domain indices keep repetitions, so the domain map need not be injective. The verifier
returns the endpoint claim instead of querying the input polynomial. The application checks that
claim in its output relation.

## References

* [Lund, C., Fortnow, L., Karloff, H., and Nisan, N., *Algebraic methods for interactive
    proof systems*][LFKN92]
* [Thaler, J., *Proofs, Arguments, and Zero-Knowledge*][Thaler2023]
-/

@[expose] public section

namespace Sumcheck
open scoped ENNReal NNReal
open Polynomial MvPolynomial PFunctor FreeM Interactive Interaction Interaction.TwoParty.Lens
  Interactive.Oracle OracleComp OracleSpec

variable {R : Type} [CommSemiring R] [DecidableEq R] {deg n d : ℕ} (D : Fin d → R)

/-- The indexed relation at any starting round, with the original polynomial as oracle data. -/
def intervalInputRelation (i : Fin (n + 1)) : Relation
    (RoundStatement R n i × (∀ j, PolynomialData R n deg j)) where
  Witness _ := Unit
  rel stmt _ := indexedRelation D i stmt.1 (stmt.2 ())

/-- The endpoint relation, with the same polynomial retained as output oracle data. -/
def intervalOutputRelation (stop : Fin (n + 1)) (count : ℕ) (_ : Path (protocol R deg count)) :
    Relation (RoundStatement R n stop × (∀ j, PolynomialData R n deg j)) where
  Witness _ := Unit
  rel stmt _ := indexedRelation D stop stmt.1 (stmt.2 ())

/-- A valid accepting decision returns a true endpoint claim of the actual transcript. -/
theorem interval_validAcceptance {ι σ : Type} {ambient : OracleSpec ι}
    (impl : QueryImpl ambient (StateT σ ProbComp)) (start count : ℕ)
    (bound : start + count ≤ n)
    (stmt : RoundStatement R n ⟨start, by omega⟩ × (∀ i, PolynomialData R n deg i))
    (tr : Generic.Transcript oracleRoles (protocol R deg count)) :
    (intervalVerifier R deg n D ambient start count bound).validAcceptance impl stmt tr
        ((intervalOutputRelation D ⟨count + start, by omega⟩ count tr.path).language) →
      ∃ t, intervalVerdict D count (intervalInitial start count bound stmt.1) tr = some t ∧
        indexedRelation D _ t (stmt.2 ()) := by
  unfold OracleVerifier.validAcceptance
  dsimp only
  rw [simulateQ_intervalVerifier_decide]
  intro h
  obtain ⟨state, hs⟩ := h
  classical
  by_contra hf
  let : MeasurableSpace (Option (RoundStatement R n ⟨count + start, by omega⟩)) := ⊤
  simp only [StateT.run'_eq, StateT.run_pure, LawfulApplicative.map_pure, evalDist_pure] at hs
  rw [MeasureTheory.Measure.dirac_apply, Set.indicator_of_notMem] at hs
  · exact (lt_irrefl 0) hs
  · rintro ⟨t, ht, _, hrel⟩
    exact hf ⟨t, ht, hrel⟩

/-- The suffix state follows the parent's interaction-layer indexed remaining-sum invariant. -/
noncomputable def intervalStateFunction {ι σ : Type} {ambient : OracleSpec ι}
    (start count : ℕ) (impl : QueryImpl ambient (StateT σ ProbComp)) :
    StateFunction oracleRoles (protocol R deg count)
      (RoundStatement R (count + start) ⟨start, by omega⟩ ×
        (∀ i, PolynomialData R (count + start) deg i))
      ((intervalInputRelation D ⟨start, by omega⟩).language)
      (fun stmt tr =>
        (intervalVerifier R deg (count + start) D ambient start count (by omega)).validAcceptance
          impl stmt tr
        ((intervalOutputRelation D (Fin.last (count + start)) count tr.path).language)) where
  toFun sp history stmt := foldPrefix (indexedGood D (stmt.2 ())) (fun _ => indexedNext D)
    count (some (intervalInitial start count (by omega) stmt.1 :
      IndexedClaim R (count + start) count)) sp history
  emptyTranscript stmt h := by
    refine ⟨(), ?_⟩
    change indexedRelation D _ stmt.1 (stmt.2 ())
    cases count with
    | zero => simpa [foldPrefix, indexedGood, intervalInitial] using h
    | succ count =>
      simpa [foldPrefix, indexedGood, intervalInitial] using h
  proverMove sp history stmt howner hfalse x := by
    rwa [foldPrefix_send _ _ _ _ _ _ howner x]
  fullTranscript sp history stmt hfalse hacc := by
    obtain ⟨t, ht, hrel⟩ := interval_validAcceptance D impl start count (by omega) stmt _ hacc
    exact hfalse ((foldPrefix_indexed_leaf D (stmt.2 ()) count _ sp history).mpr
      ⟨t, ht, (indexedRelation_last D t (stmt.2 ())).mp hrel⟩)

/-- Every suffix has interaction-layer round-by-round soundness, with one polynomial error per
challenge. -/
theorem intervalVerifier_rbrSoundness [IsDomain R] [Fintype R] [SampleableType R]
    {ι σ : Type} [Nonempty σ] (ambient : OracleSpec ι)
      (impl : QueryImpl ambient (StateT σ ProbComp))
    (start count : ℕ) (finish : start + count = n) :
    (intervalVerifier R deg n D ambient start count finish.le).rbrSoundness impl
      (intervalInputRelation D ⟨start, by omega⟩).language
      (Relation.Family.language (intervalOutputRelation D ⟨count + start, by omega⟩ count))
      (indexedDraw (R := R) (deg := deg) count)
      (fun _ => (((deg : ℝ≥0) / Fintype.card R : ℝ≥0) : ℝ≥0∞)) := by
  have hn : n = count + start := by omega
  subst hn
  refine ⟨intervalStateFunction D start count impl, fun stmt _ a rest sp h history => ?_⟩
  exact foldPrefix_indexed_flip_le D (stmt.2 ()) count _ sp h history

/-- The actual suffix run is sound with error `count * (deg / |R|)`, at every start. -/
theorem intervalVerifier_soundness [IsDomain R] [Fintype R] [SampleableType R]
    {ι : Type} (ambient : OracleSpec ι) (world : StatefulOracle unifSpec ambient)
    (start count : ℕ) (finish : start + count = n) :
    (intervalVerifier R deg n D ambient start count finish.le).soundness
      (world.prod (.ofStateless (indexedDraw (R := R) (deg := deg) count)))
      (intervalInputRelation D ⟨start, by omega⟩).language
      (Relation.Family.language (intervalOutputRelation D ⟨count + start, by omega⟩ count))
      ((count : ℝ≥0∞) * (((deg : ℝ≥0) / Fintype.card R : ℝ≥0) : ℝ≥0∞)) := by
  let : Nonempty world.State := ⟨Classical.choose (OracleComp.support_nonempty world.init)⟩
  simpa only [nsmul_eq_mul] using
    (OracleVerifier.soundness_of_rbrSoundness_uniform (world := world)
      (intervalVerifier_rbrSoundness D ambient world.impl start count finish) (fun _ => le_rfl)
      (fun path => (card_challengeNodesOn_protocol count path).le))

/-- A list domain keeps repetitions in the interaction-layer suffix verifier. -/
theorem intervalVerifier_soundness_list [IsDomain R] [Fintype R] [SampleableType R]
    (domain : List R) {ι : Type} (ambient : OracleSpec ι) (world : StatefulOracle unifSpec ambient)
    (start count : ℕ) (finish : start + count = n) :
    (intervalVerifier R deg n domain.get ambient start count finish.le).soundness (world.prod
      (.ofStateless (indexedDraw (R := R) (deg := deg) count)))
      (intervalInputRelation domain.get ⟨start, by omega⟩).language
      (Relation.Family.language (intervalOutputRelation domain.get ⟨count + start, by omega⟩ count))
      ((count : ℝ≥0∞) * (((deg : ℝ≥0) / Fintype.card R : ℝ≥0) : ℝ≥0∞)) :=
  intervalVerifier_soundness domain.get ambient world start count finish

/-- The injective-domain form is a specialization of interaction-layer indexed suffix soundness. -/
theorem intervalVerifier_soundness_injective [IsDomain R] [Fintype R] [SampleableType R]
    (embedding : Fin d ↪ R) {ι : Type} (ambient : OracleSpec ι)
    (world : StatefulOracle unifSpec ambient)
    (start count : ℕ) (finish : start + count = n) :
    (intervalVerifier R deg n (⇑embedding) ambient start count finish.le).soundness (world.prod
      (.ofStateless (indexedDraw (R := R) (deg := deg) count)))
      (intervalInputRelation (⇑embedding) ⟨start, by omega⟩).language
      (Relation.Family.language
        (intervalOutputRelation (⇑embedding) ⟨count + start, by omega⟩ count))
      ((count : ℝ≥0∞) * (((deg : ℝ≥0) / Fintype.card R : ℝ≥0) : ℝ≥0∞)) :=
  intervalVerifier_soundness (⇑embedding) ambient world start count finish


/-- The full interaction-layer run is the interval from zero through all variables, after
identifying its endpoint with `n`. -/
theorem intervalVerifier_full_run {ι : Type} (ambient : OracleSpec ι)
    (stmt : RoundStatement R n 0) (data : ∀ i, PolynomialData R n deg i)
    {Out : Generic.Transcript oracleRoles (protocol R deg n) → Type}
    (prover : Generic.Prover oracleRoles ambient (protocol R deg n) Out) :
    (intervalVerifier R deg n D ambient 0 n (by omega)).run stmt data prover =
      (indexedVerifier R deg n D ambient).run stmt data prover := by
  rw [indexedVerifier_run]
  erw [intervalVerifier_run, Interpreted.verifier_run]
  rfl

end Sumcheck
