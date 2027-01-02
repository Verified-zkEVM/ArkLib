/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import ArkLib.Commitments.FunctionalCommitment.Batch
public import ArkLib.Interactive.Choreo.Completeness

/-!
# Functional commitments whose openings are plain scripts

A functional commitment opens a commitment `cm` to the answer `r` of a query `q` by an
interactive protocol. This file builds the opening from a plain `Choreo` script: the verifier
runs the script's checks, and the honest prover is the script's prover projection. It then
derives correctness of the commitment scheme from perfect completeness of the scripts.

Correctness of a functional commitment says that the verifier accepts every honest opening
[KZG10]. For a scheme built here, it follows from two facts:

* every honest setup and commitment to `d` puts the opening claim `(pp, cm, I.answer d q)` and
  the committer's state `(d, aux)` into an input relation `rel q`;
* the opening script for `q` is perfectly complete from `rel q` (`Choreo.PerfectlyComplete`):
  every honest joint run passes every check.

This is the interaction-layer counterpart of the legacy
`Commitment.perfectCorrectness_of_opening_perfectCompleteness`.

## Main definitions

* `FunctionalCommitment.openingProver`: the honest prover of a plain script, with private coins
  `unifSpec` and the shared oracle `ambient`, returning `PUnit`.
* `FunctionalCommitment.openingVerifier`: the verifier of a plain script over `ambient`. It
  accepts with `PUnit.unit` exactly when every check of `Choreo.eval` holds.
* `FunctionalCommitment.ofPlainScript`: the functional commitment with the given setup and
  commit algorithms whose opening for each query is a plain script.

## Main statements

* `FunctionalCommitment.openingAccepts_of_perfectlyComplete`: a perfectly complete plain script
  accepts its honest opening on every input in its input relation, for every fixed answer table
  and every challenge sampler.
* `FunctionalCommitment.fixedOracleCorrectness_ofPlainScript_of_perfectlyComplete`: honest setup
  and commitment land in the input relations, and the scripts are perfectly complete, so the
  scheme satisfies `FixedOracleCorrectness` for every challenge sampler.
* `FunctionalCommitment.correctness_ofPlainScript_of_perfectlyComplete`: the same hypotheses give
  correctness with error `0` under the lazy random oracle.

## Implementation notes

* A plain script makes no query to the shared oracle `ambient`. The fixed answer table of
  `FixedOracleCorrectness` therefore matters only for setup and commit, and it enters the
  hypothesis on the input relation.
* The challenge sampler of `FixedOracleCorrectness` is arbitrary, while `Choreo.jointRun` queries
  the challenge oracle. Answering queries can only shrink the support
  (`OracleComp.support_simulateQ_subset`), so every transcript of the sampled run is a transcript
  of the joint run (`Choreo.run_toProverStrategy_eq_jointRunAux`).
* The verifier reads the checks off `Choreo.eval` rather than lifting `Choreo.verifier` from the
  empty oracle spec. `Choreo.verifier_verify_eq` shows that `Choreo.verifier` makes the same
  decision.

## References

* [Kate, A., Zaverucha, G. M., and Goldberg, I.,
  *Constant-Size Commitments to Polynomials and Their Applications*][KZG10]
-/

@[expose] public section

open OracleComp OracleSpec Interactive Interaction PFunctor FreeM Interaction.TwoParty.Lens Choreo

namespace FunctionalCommitment

section Opening

variable {ι : Type} (ambient : OracleSpec.{0, 0} ι)
variable {StmtIn P Q StmtOut : Type} {p : ProtocolSpec}

/-- **The honest opening prover of a plain script.** It runs the prover projection
`Choreo.toProverStrategy` of `s stmt` from the private state `wit`, with its private coins
answered by the coin summand of `unifSpec + ambient`, and outputs `PUnit.unit`. -/
def openingProver (s : StmtIn → PlainChoreo P Q StmtOut p) (stmt : StmtIn) (wit : P) :
    ProverStrategy (unifSpec + ambient) p (fun _ => PUnit) :=
  Strategy.mapOutput (fun _ _ => PUnit.unit)
    (((s stmt).toProverStrategy wit ()).simulate
      (QueryImpl.ofLift unifSpec (OracleComp (unifSpec + ambient))))

/-- **The opening verifier of a plain script.** On the statement `stmt` and the transcript `tr`
it accepts with `PUnit.unit` exactly when every check of `(s stmt).eval () tr` holds. It makes
no oracle query. -/
def openingVerifier (s : StmtIn → PlainChoreo P Q StmtOut p) :
    Verifier ambient p StmtIn PUnit where
  verify stmt tr := OptionT.mk (pure
    (if ((s stmt).eval () tr).1.all VerifierCheck.holds then some PUnit.unit else none))

/-- The opening verifier's decision, unfolded. -/
theorem openingVerifier_verify_run (s : StmtIn → PlainChoreo P Q StmtOut p) (stmt : StmtIn)
    (tr : Transcript p) :
    ((openingVerifier ambient s).verify stmt tr).run =
      pure (if ((s stmt).eval () tr).1.all VerifierCheck.holds then some PUnit.unit else none) :=
  rfl

variable {ambient}

/-- The coins of the prover projection and the challenge draws of a sampler `draw`, as one
handler for the queries of `Choreo.jointRun`. -/
private def jointRunHandler (p : ProtocolSpec)
    (draw : (c : ChallengeNode plainRoles p) → ProbComp (challengeSpec plainRoles p c)) :
    QueryImpl (unifSpec + challengeSpec plainRoles p) (OracleComp (unifSpec + ambient)) :=
  QueryImpl.ofLift unifSpec (OracleComp (unifSpec + ambient)) +
    (⟨fun c => liftComp (draw c) (unifSpec + ambient)⟩ :
      QueryImpl (challengeSpec plainRoles p) (OracleComp (unifSpec + ambient)))

/-- Answering the joint run's coin and challenge queries by `jointRunHandler` turns the raw run
of a prover projection into its run against the sampler `draw`. -/
private theorem simulateQ_jointRunHandler_run (p : ProtocolSpec)
    (draw : (c : ChallengeNode plainRoles p) → ProbComp (challengeSpec plainRoles p c))
    {ProverOut : Transcript p → Type} (K : Generic.ProverStrategy plainRoles unifSpec p ProverOut) :
    simulateQ (jointRunHandler (ambient := ambient) p draw)
        (TwoParty.Lens.run p (K.simulate (Choreo.liftUnifImpl plainRoles p))
          (sampler plainRoles p fun ch =>
            liftM ((unifSpec + challengeSpec plainRoles p).query (.inr ch)))) =
      TwoParty.Lens.run p (K.simulate (QueryImpl.ofLift unifSpec (OracleComp (unifSpec + ambient))))
        (sampler plainRoles p fun c => liftComp (draw c) (unifSpec + ambient)) := by
  rw [simulateQ_run_simulate_sampler]
  congr 2
  ext q
  simp [jointRunHandler]

/-- **A perfectly complete plain script accepts its honest opening.** Let `s` be perfectly
complete from `rel` to some output relation, and let `((stmt, ()), wit) ∈ rel`. Then for every
fixed answer table and every challenge sampler `draw`, every run of the honest opening prover
against `draw` ends in a transcript that the opening verifier accepts. -/
theorem openingAccepts_of_perfectlyComplete {s : StmtIn → PlainChoreo P Q StmtOut p}
    {rel : Set ((StmtIn × Unit) × P)} {relOut : Set ((StmtOut × Unit) × Q)}
    (h : Choreo.PerfectlyComplete s rel relOut) {stmt : StmtIn} {wit : P}
    (hmem : ((stmt, ()), wit) ∈ rel) (table : QueryImpl ambient Id)
    (draw : (c : ChallengeNode plainRoles p) → ProbComp (challengeSpec plainRoles p c)) :
    Batch.Accepts table p (openingProver ambient s stmt wit) draw
      ⟨fun _ => (openingVerifier ambient s).verify stmt⟩ := by
  intro result hresult
  rw [openingProver, run_mapOutput_focal, simulateQ_map, map_eq_bind_pure_comp,
    mem_support_bind_iff] at hresult
  obtain ⟨r, hr, hres⟩ := hresult
  rw [Function.comp_apply, mem_support_pure_iff] at hres
  subst hres
  have hraw : r ∈ support (TwoParty.Lens.run p
      (((s stmt).toProverStrategy wit ()).simulate (Choreo.liftUnifImpl plainRoles p))
      (sampler plainRoles p fun ch =>
        liftM ((unifSpec + challengeSpec plainRoles p).query (.inr ch)))) := by
    have h₁ := support_simulateQ_subset _ _ hr
    rw [← simulateQ_jointRunHandler_run p draw] at h₁
    exact support_simulateQ_subset _ _ h₁
  obtain ⟨tr, out, v⟩ := r
  have hjoint := Choreo.run_toProverStrategy_eq_jointRunAux (s stmt) wit () true
  have hobs : (⟨tr, out,
      if true && ((s stmt).eval () tr).1.all VerifierCheck.holds then
        some (((s stmt).eval () tr).2.1, ((s stmt).eval () tr).2.2) else none⟩ :
      Outcome plainRoles p (fun _ => (StmtOut × Unit) × Q) (StmtOut × Unit)) ∈
      support (Choreo.jointRun s stmt () wit) := by
    rw [Choreo.jointRun, ← hjoint]
    exact (mem_support_bind_iff _ _ _).2 ⟨_, hraw, (mem_support_pure_iff _ _).2 rfl⟩
  obtain ⟨hverdict, -⟩ := h (stmt, ()) wit hmem _ hobs
  have hall : ((s stmt).eval () tr).1.all VerifierCheck.holds = true := by
    by_contra hne
    simp [hne] at hverdict
  change evalWithAnswerFn table (pure
    (if ((s stmt).eval () tr).1.all VerifierCheck.holds then some PUnit.unit else none)) = _
  rw [evalWithAnswerFn_pure]
  simp [hall]

end Opening

section Scheme

variable {ι : Type} {ambient : OracleSpec.{0, 0} ι} {Data : Type} {I : OracleInterface Data}
variable {PP Cm Aux : Type} {Q StmtOut : I.Query → Type}

/-- **A functional commitment whose openings are plain scripts.** Setup and commit are the given
algorithms. For each query `q`, the opening protocol spec is `openSpec q`, and the honest prover
and the verifier are those of the script family `script q`, whose statement is the opening claim
`(pp, cm, r)` and whose prover holds the data and the committer's auxiliary state. -/
def ofPlainScript (setup : OracleComp (unifSpec + ambient) PP)
    (commit : PP → Data → OracleComp (unifSpec + ambient) (Cm × Aux))
    (openSpec : I.Query → ProtocolSpec)
    (script : (q : I.Query) → PP × Cm × I.spec q →
      PlainChoreo (Data × Aux) (Q q) (StmtOut q) (openSpec q)) :
    FunctionalCommitment ambient Data I where
  PP := PP
  Cm := Cm
  Aux := Aux
  setup := setup
  commit := commit
  openProtocolSpec := openSpec
  prover q pp cm r d aux := openingProver ambient (script q) (pp, cm, r) (d, aux)
  verifier q := openingVerifier ambient (script q)

variable {setup : OracleComp (unifSpec + ambient) PP}
  {commit : PP → Data → OracleComp (unifSpec + ambient) (Cm × Aux)}
  {openSpec : I.Query → ProtocolSpec}
  {script : (q : I.Query) → PP × Cm × I.spec q →
    PlainChoreo (Data × Aux) (Q q) (StmtOut q) (openSpec q)}

/-- **Correctness from perfectly complete openings.** Suppose that for every fixed answer table,
every possible setup output `pp`, every data `d`, every possible commitment `(cm, aux)` to `d`
and every query `q`, the opening claim `(pp, cm, I.answer d q)` with the state `(d, aux)` lies in
`rel q`. Suppose also that the opening script for every query is perfectly complete from `rel q`.
Then the scheme satisfies `FixedOracleCorrectness` for every challenge sampler. -/
theorem fixedOracleCorrectness_ofPlainScript_of_perfectlyComplete
    (rel : (q : I.Query) → Set (((PP × Cm × I.spec q) × Unit) × (Data × Aux)))
    {relOut : (q : I.Query) → Set ((StmtOut q × Unit) × Q q)}
    (hRel : ∀ table : QueryImpl ambient Id,
      ∀ pp ∈ support (simulateQ (unifFwdAnswerImpl table) setup), ∀ data : Data,
      ∀ committed ∈ support (simulateQ (unifFwdAnswerImpl table) (commit pp data)),
      ∀ query : I.Query,
        (((pp, committed.1, I.answer data query), ()), (data, committed.2)) ∈ rel query)
    (hComplete : ∀ q, Choreo.PerfectlyComplete (script q) (rel q) (relOut q))
    (chal : (ofPlainScript setup commit openSpec script).ChallengeSampler) :
    (ofPlainScript setup commit openSpec script).FixedOracleCorrectness chal :=
  fun table pp hpp data committed hcommitted query =>
    openingAccepts_of_perfectlyComplete (hComplete query)
      (hRel table pp hpp data committed hcommitted query) table (chal query)

/-- **Correctness with error `0` from perfectly complete openings.** Under the hypotheses of
`fixedOracleCorrectness_ofPlainScript_of_perfectlyComplete`, every class of data choosers wins
the correctness game with probability one under the lazy random oracle, from any initial
cache. -/
theorem correctness_ofPlainScript_of_perfectlyComplete [DecidableEq ι]
    [∀ query, SampleableType (ambient query)]
    (rel : (q : I.Query) → Set (((PP × Cm × I.spec q) × Unit) × (Data × Aux)))
    {relOut : (q : I.Query) → Set ((StmtOut q × Unit) × Q q)}
    (hRel : ∀ table : QueryImpl ambient Id,
      ∀ pp ∈ support (simulateQ (unifFwdAnswerImpl table) setup), ∀ data : Data,
      ∀ committed ∈ support (simulateQ (unifFwdAnswerImpl table) (commit pp data)),
      ∀ query : I.Query,
        (((pp, committed.1, I.answer data query), ()), (data, committed.2)) ∈ rel query)
    (hComplete : ∀ q, Choreo.PerfectlyComplete (script q) (rel q) (relOut q))
    (chal : (ofPlainScript setup commit openSpec script).ChallengeSampler)
    (cache : ambient.QueryCache)
    (choosers : Set (ofPlainScript setup commit openSpec script).DataChooser) :
    (ofPlainScript setup commit openSpec script).Correctness (pure cache) ambient.randomOracle
      chal choosers 0 :=
  (fixedOracleCorrectness_ofPlainScript_of_perfectlyComplete rel hRel hComplete chal).correctness
    cache choosers

end Scheme

end FunctionalCommitment
