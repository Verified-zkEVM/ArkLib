/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import ArkLib.Interactive.BCS.General.Execution
public import ArkLib.Interactive.Security.Completeness
public import ArkLib.Interactive.Security.RunPrivateDraws
public import ArkLib.ToVCVio.RandomOracleLowerBound

/-!
# Completeness of general BCS

If the source reduction is complete with error `ε` and the opening phase is correct with error at
most `δ` on every source path, then the compiled reduction is complete with error `ε + δ`. With the
sequential opening phase, `δ` is the supremum over all source paths of the sum of the commitment
errors along the path ([ChiesaYogev2024, Chapter 24] for Merkle commitments).

## Main definitions

* `AmbientOracleReduction.completeness R world inputRelation outputRelation ε`: completeness of an
  oracle reduction beside an ambient oracle that `world` answers.

## Main statements

* `compile_run_evalDistEq`: at a fixed table, the output and the verdict of a compiled run have the
  distribution of a source run whose verdict is kept if the honest openings are accepted.
* `compile_completeness_fixed`: completeness at a fixed table of ambient answers.
* `compile_completeness_of_fixed`: if completeness holds at every table that extends a cache, it
  holds with a lazy random oracle that starts from this cache.
* `compile_completeness`: completeness with a lazy random oracle that starts from any cache.
* `compile_completeness_sequential`: completeness for the sequential opening phase, where the errors
  of the commitments add up along the source path.

## Implementation notes

The proof first fixes the ambient answers. Then the prover and the verifier see the same answers,
and the commit phases are independent of the later source moves
(`run_commitProver_evalDistEq`). A bound that holds for every table extending a cache holds for the
lazy random oracle that starts from this cache.

A correct claim is enough for completeness, and the honest claims are correct because the prover
computes them from the source messages. The replay then returns the decision of the source verifier
(`checkedReplay_claimsFor`), also if the source verifier rejects.

## References

* [Ben-Sasson, E., Chiesa, A., and Spooner, N., *Interactive Oracle Proofs*][BCS16]
* [Chiesa, A., and Yogev, E., *Building Cryptographic Proofs from Hash Functions*][ChiesaYogev2024],
  Construction 24.1.1.

Parts of this file were produced with Claude (Anthropic).
-/

@[expose] public section

namespace Interactive

open Interaction PFunctor FreeM Interaction.TwoParty.Lens OracleComp OracleSpec MeasureTheory
open scoped ENNReal

/-- Completeness of an oracle reduction `R` beside an ambient oracle, with error `ε`.

For every input statement `x`, input oracle data `d` and witness `w` with
`((x, d), w) ∈ inputRelation`, run the honest prover against the verifier with fresh uniform
challenges, and let `world` answer the ambient queries of both. With probability at least `1 - ε`,
the verifier accepts with an output that the prover also returns, and this output and the witness of
the prover are in `outputRelation`. This is the definition `OracleReduction.completeness` for
parties that may also query the ambient oracle. -/
abbrev AmbientOracleReduction.completeness {ι : Type} {ambient : OracleSpec.{0, 0} ι}
    {protocol : OracleProtocolSpec} {StmtIn WitIn StmtOut WitOut : Type}
    {inputOracles outputOracles : OracleBundle}
    [∀ c, SampleableType (challengeSpec oracleRoles protocol c)]
    (R : AmbientOracleReduction ambient protocol StmtIn inputOracles WitIn StmtOut outputOracles
      WitOut)
    (world : StatefulOracle unifSpec ambient)
    (inputRelation : Set ((StmtIn × inputOracles.Data) × WitIn))
    (outputRelation : Set (OracleVerifier.Output StmtOut outputOracles × WitOut))
    (ε : ℝ≥0∞) : Prop :=
  letI : MeasurableSpace (Outcome oracleRoles protocol
    (fun _ => OracleVerifier.Output StmtOut outputOracles × WitOut)
      (OracleVerifier.Output StmtOut outputOracles)) := ⊤
  Interactive.completeness inputRelation outputRelation OutputJudgement.ofPair
    (fun x wit => 𝒟[world.experiment
      (R.runWith (challengeQueryImpl oracleRoles protocol) x.1 x.2 wit)]) ε

namespace BCS.General

variable {ι : Type} {ambient : OracleSpec.{0, 0} ι} {p : OracleProtocolSpec}
  {S W T U D β : Type} {B : OracleBundle}

variable (s : CommitPlan ambient p) (phase : OpeningPhase s)

/-- The decision of the compiled verifier as a function of the parsed run: the replay, and then the
verifier of the opening phase if the replay accepts. -/
private def decideRun (V : OracleVerifier p S T B .empty) (stmt : S) (data : B.Data)
    (run : ParsedRun s (claimsThenOpening s phase)) : OracleComp ambient (Option T) :=
  match (simulateQ ((B.sum (commitmentOracles s run.source.path
      run.commitmentViews.toCommitments)).answer (data, run.oracles))
      (checkedReplay s V stmt run.source run.commitmentViews.toCommitments run.rest.view.1).run :
        Id (Option T)) with
  | none => pure none
  | some out => Option.map (fun _ => out) <$>
    ((phase.verifier run.source.path run.commitmentViews run.rest.view.1).verifyWith ⟨⟩
      run.rest.view.2 (run.oracles, run.rest.messages)).run

/-- The compiled verifier decides by `decideRun`. -/
private theorem verifier_verifyWith_eq_decideRun (V : OracleVerifier p S T B .empty) (stmt : S)
    (data : B.Data) (tr : OracleTranscript (protocolWith s phase)) :
    ((verifier s phase V).verifyWith stmt (toView _ tr) (data, viewMessages _ tr)).run =
      decideRun s phase V stmt data (parseRun s (claimsThenOpening s phase)
        (viewWithMessages _ tr)) :=
  congrArg OptionT.run (verifier_verifyWith s phase V stmt (toView _ tr) (data, viewMessages _ tr))

/-- The honest prover sends the claims and then runs the prover of the opening phase. -/
private theorem run_claimsThenOpeningProver (V : OracleVerifier p S T B .empty) (stmt : S)
    (data : B.Data) (v : ViewTranscript p) (messages : (oracleMessageBundle p v.path).Data)
    (states : CommitterStates s v.path) (out : D)
    (draw : ChallengeDraw (claimsThenOpening s phase v.path states.toViews.toCommitments))
    (g : ViewWithMessages (claimsThenOpening s phase v.path states.toViews.toCommitments) → D →
      OracleComp (unifSpec + ambient) β) :
    let c := claimsFor s v.path messages (sourceQueries V stmt data v messages)
    (runWithDraws _ (claimsThenOpeningProver s phase V stmt data v messages states out) draw >>=
      fun z => g (viewWithMessages _ z.1) z.2.1) =
    (runWithDraws _ (phase.prover v.path messages states c) (ChallengeDraw.child draw c) >>=
      fun z => g ⟨⟨c, toView _ z.1⟩, viewMessages _ z.1⟩ out) := by
  intro c
  unfold runWithDraws
  erw [run_sampler_sender (roles := oracleRoles) (a := .message (Claims s v.path))
    (next := phase.spec v.path states.toViews.toCommitments) rfl, cast_eq,
    claimsThenOpeningProver, LawfulMonad.pure_bind, run_mapOutput_focal, bind_map_left]
  rfl

/-- Replace the first of two computations with equal distributions by an equal computation. -/
private theorem evalDistEq_trans_of_eq {α : Type} {program program' other : ProbComp α}
    (h : program = program') (h' : program' =ᵈ other) : program =ᵈ other := h ▸ h'

/-- After the source run, the compiled run commits, opens, and keeps the verdict of the source
verifier if the opening phase accepts. -/
private theorem openings_evalDistEq (table : QueryImpl ambient Id)
    (V : OracleVerifier p S T B .empty) (stmt : S) (data : B.Data) (v : ViewTranscript p)
    (messages : (oracleMessageBundle p v.path).Data) (out : D) (commitDraws : CommitDraws s v.path)
    (draw : (commitments : Commitments s v.path) →
      ChallengeDraw (claimsThenOpening s phase v.path commitments)) :
    let c := claimsFor s v.path messages (sourceQueries V stmt data v messages)
    simulateQ (unifFwdAnswerImpl table) (do
      let states ← commitAll s v.path commitDraws messages
      let z ← runWithDraws _ (claimsThenOpeningProver s phase V stmt data v messages states out)
        (draw states.toViews.toCommitments)
      let verdict ← liftCompRight (decideRun s phase V stmt data
        ⟨v, states.toViews, states.oracles messages, viewWithMessages _ z.1⟩)
      pure (z.2.1, verdict.map fun t => (t, ()))) =ᵈ
    (do
      let accepted ← simulateQ (unifFwdAnswerImpl table) (phase.commitThenOpen v.path messages c
        commitDraws fun states => ChallengeDraw.child (draw states.toViews.toCommitments) c)
      pure (out, accepted.bind fun _ =>
        (V.verifyWith stmt v (data, messages)).map fun t => (t, ()))) := by
  intro c
  unfold OpeningPhase.commitThenOpen
  rw [simulateQ_bind, simulateQ_bind, bind_assoc]
  refine EvalDistEq.bind_right _ fun states => ?_
  have run := run_claimsThenOpeningProver s phase V stmt data v messages states out
    (draw states.toViews.toCommitments) fun seen out => do
      let verdict ← liftCompRight (decideRun s phase V stmt data
        ⟨v, states.toViews, states.oracles messages, seen⟩)
      pure (out, verdict.map fun t => (t, ()))
  refine evalDistEq_trans_of_eq (congrArg (simulateQ (unifFwdAnswerImpl table)) run) ?_
  unfold runOpening
  rw [simulateQ_bind, simulateQ_bind, bind_assoc]
  refine EvalDistEq.bind_right _ fun z => ?_
  have replay := checkedReplay_claimsFor s V stmt v states.toViews.toCommitments data
    (states.oracles messages) (committedMessages s v.path messages)
  rw [sourceMessages_oracles] at replay
  let opening := ((phase.verifier v.path states.toViews c).verifyWith ⟨⟩ (toView _ z.1)
    (states.oracles messages, viewMessages _ z.1)).run
  have decision : decideRun s phase V stmt data ⟨v, states.toViews, states.oracles messages,
      ⟨⟨c, toView _ z.1⟩, viewMessages _ z.1⟩⟩ =
      match V.verifyWith stmt v (data, messages) with
      | none => pure none
      | some out => Option.map (fun _ => out) <$> opening :=
    congrArg (fun verdict : Option T => match verdict with
      | none => pure none
      | some out => Option.map (fun _ => out) <$> opening) replay
  refine evalDistEq_trans_of_eq ?_ (.refl _)
  rw [simulateQ_bind, decision]
  erw [simulateQ_unifFwdAnswerImpl_liftCompRight, simulateQ_unifFwdAnswerImpl_liftCompRight]
  refine (LawfulMonad.pure_bind _ _).trans ((simulateQ_pure _ _).trans
    (Eq.trans ?_ (LawfulMonad.pure_bind _ _).symm))
  refine congrArg (fun verdict => pure (out, verdict)) ?_
  cases V.verifyWith stmt v (data, messages) with
  | none =>
    cases evalWithAnswerFn table opening <;> rfl
  | some value =>
    dsimp only
    rw [evalWithAnswerFn_map]
    cases evalWithAnswerFn table opening <;> rfl

/-- At a fixed table and under uniform challenges, the output and the verdict of a compiled run have
the distribution of the following run. First the source protocol runs. Then the prover commits to
the source messages and opens the honest claims. The verdict is the one of the source verifier if
the opening phase accepts, and a rejection otherwise. -/
theorem compile_run_evalDistEq (table : QueryImpl ambient Id)
    (R : OracleReduction p S B W T .empty U) (stmt : S) (data : B.Data) (wit : W)
    {draw : ChallengeDraw (protocolWith s phase)} {sourceDraw : ChallengeDraw p}
    (h : draw.IsUniform) (hsource : sourceDraw.IsUniform) :
    simulateQ (unifFwdAnswerImpl table) (do
      let z ← (compile s phase R).runWith draw stmt data wit
      pure z.2) =ᵈ
    (do
      let z ← (Interaction.TwoParty.Lens.run p (R.prover stmt data wit)
        (sampler oracleRoles p sourceDraw) : ProbComp _)
      let v := toView p z.1
      let messages := viewMessages p z.1
      let c := claimsFor s v.path messages (sourceQueries R.verifier stmt data v messages)
      let accepted ← simulateQ (unifFwdAnswerImpl table) (phase.commitThenOpen v.path messages c
        (commitDraws s (claimsThenOpening s phase) draw v.path) fun states =>
          ChallengeDraw.child (restDraws s (claimsThenOpening s phase) draw v.path
            states.toViews.toCommitments) c)
      pure (z.2.1, accepted.bind fun _ =>
        (R.verifier.verifyWith stmt v (data, messages)).map fun t => (t, ()))) := by
  have reordered := run_commitProver_evalDistEq table s (claimsThenOpening s phase)
    (claimsThenOpeningProver s phase R.verifier stmt data) (R.prover stmt data wit) h hsource
    fun run out => do
      let verdict ← liftCompRight (decideRun s phase R.verifier stmt data run)
      pure (out, verdict.map fun t => (t, ()))
  refine evalDistEq_trans_of_eq (congrArg (simulateQ (unifFwdAnswerImpl table)) ?_)
    (reordered.trans (EvalDistEq.bind_right _ fun z => openings_evalDistEq s phase table R.verifier
      stmt data (toView p z.1) (viewMessages p z.1) z.2.1 _ _))
  refine (bind_assoc _ _ _).trans (bind_congr fun ⟨tr, out, _⟩ => ?_)
  refine (bind_assoc _ _ _).trans ?_
  dsimp only [compile]
  rw [verifier_verifyWith_eq_decideRun]
  exact bind_congr fun _ => LawfulMonad.pure_bind _ _

/-! ### Completeness -/

variable (R : OracleReduction p S B W T .empty U)
  [∀ c, SampleableType (challengeSpec oracleRoles p c)]
  [sampleable : ∀ c, SampleableType (challengeSpec oracleRoles (protocolWith s phase) c)]
  (input : Set ((S × B.Data) × W)) (output : Set (OracleVerifier.Output T .empty × U))
  (ε δ : ℝ≥0∞)

/-- **Completeness of general BCS at a fixed table of ambient answers.** If the source reduction is
complete with error `ε`, and the opening phase is correct with an error of at most `δ` on every
source path, then the compiled reduction is complete with error `ε + δ`. -/
theorem compile_completeness_fixed (table : QueryImpl ambient Id)
    (source : R.completeness input output ε) {error : Path p → ℝ≥0∞}
    (openings : phase.Correct table error) (bound : ∀ r, error r ≤ δ) :
    (compile s phase R).completeness (.ofStateless (table.liftTarget ProbComp))
      input output (ε + δ) := by
  let : MeasurableSpace (Outcome oracleRoles (protocolWith s phase)
    (fun _ => OracleVerifier.Output T .empty × U) (OracleVerifier.Output T .empty)) := ⊤
  let : MeasurableSpace (Outcome oracleRoles p
    (fun _ => OracleVerifier.Output T .empty × U) (OracleVerifier.Output T .empty)) := ⊤
  rintro ⟨stmt, data⟩ wit hx
  let event := fun z : (OracleVerifier.Output T .empty × U) ×
      Option (OracleVerifier.Output T .empty) =>
    ∃ t, z.2 = some t ∧ z.1.1 = t ∧ (t, z.1.2) ∈ output
  let draw := challengeQueryImpl oracleRoles (protocolWith s phase)
  let sourceDraw := challengeQueryImpl oracleRoles p
  have hdraw : ChallengeDraw.IsUniform draw := fun c => ⟨sampleable c, rfl⟩
  have hsource : ChallengeDraw.IsUniform sourceDraw := fun c => ⟨inferInstance, rfl⟩
  change _ ≤ 𝒟[(StatefulOracle.ofStateless (table.liftTarget ProbComp)).experiment
    ((compile s phase R).runWith draw stmt data wit)] {z | OutputJudgement.ofPair.honest output z}
  rw [← prEvent_eq_evalDist_of_discrete, experiment_ofStateless]
  refine le_trans ?_ (prEvent_mono_of_support _ (fun z => event z.2) _
    fun _ _ => OutputJudgement.ofPair_honest_iff.mpr)
  have run := (compile_run_evalDistEq s phase table R stmt data wit hdraw hsource).prEvent_eq event
  have forget {α γ : Type} (program : OracleComp (unifSpec + ambient) α) (f : α → γ)
      (q : γ → Prop) :
      Pr{let z ← simulateQ (unifFwdAnswerImpl table) program}[q (f z)] =
        Pr{let z ← simulateQ (unifFwdAnswerImpl table) (do let z ← program; pure (f z))}[q z] := by
    rw [LawfulMonad.bind_pure_comp, simulateQ_map, prEvent_map]
  refine le_trans ?_ ((forget ((compile s phase R).runWith draw stmt data wit)
    (fun z => z.2) event).trans run).ge
  let sourceRun : ProbComp _ := Interaction.TwoParty.Lens.run p (R.prover stmt data wit)
    (sampler oracleRoles p sourceDraw)
  let good := fun z : (tr : OracleTranscript p) × (OracleVerifier.Output T .empty × U) × Unit =>
    event (z.2.1, (R.verifier.verifyWith stmt (toView p z.1) (data, viewMessages p z.1)).map
      fun t => (t, ()))
  have hs : 1 - ε ≤ Pr{let z ← sourceRun}[good z] := by
    have h := source (stmt, data) wit hx
    rw [← prEvent_eq_evalDist_of_discrete, OracleReduction.runOutcome,
      OracleVerifier.experiment_run_ofStateless, LawfulMonad.bind_pure_comp, prEvent_map] at h
    exact h.trans (prEvent_mono _ _ _ fun _ => OutputJudgement.ofPair_honest_iff.mp)
  have fail : Pr{let z ← sourceRun}[¬ good z] ≤ ε := by
    rw [prEvent_not_eq_one_sub]
    exact (tsub_le_tsub_left hs 1).trans tsub_tsub_le
  suffices h : Pr{let z ← (sourceRun >>= fun z => do
      let v := toView p z.1
      let messages := viewMessages p z.1
      let c := claimsFor s v.path messages (sourceQueries R.verifier stmt data v messages)
      let accepted ← simulateQ (unifFwdAnswerImpl table) (phase.commitThenOpen v.path messages c
        (commitDraws s (claimsThenOpening s phase) draw v.path) fun states =>
          ChallengeDraw.child (restDraws s (claimsThenOpening s phase) draw v.path
            states.toViews.toCommitments) c)
      pure (z.2.1, accepted.bind fun _ =>
        (R.verifier.verifyWith stmt v (data, messages)).map fun t => (t, ())))}[¬ event z]
      ≤ ε + δ by
    rw [prEvent_not_eq_one_sub] at h
    exact (tsub_le_tsub_left h 1).trans tsub_tsub_le
  refine le_trans ?_ (add_le_add_left fail δ)
  refine prEvent_bind_le_prEvent_add _ _ _ _ ?_
  rintro ⟨tr, out, _⟩ h
  have accepts := not_not.mp h
  let v := toView p tr
  let messages := viewMessages p tr
  let c := claimsFor s v.path messages (sourceQueries R.verifier stmt data v messages)
  have ok := openings v.path messages c (claimsAgree_claimsFor s v.path messages _)
    (commitDraws s (claimsThenOpening s phase) draw v.path)
    (fun states => ChallengeDraw.child (restDraws s (claimsThenOpening s phase) draw v.path
      states.toViews.toCommitments) c)
    (commitDraws_isUniform s (claimsThenOpening s phase) hdraw v.path)
    (fun _ => (restDraws_isUniform s (claimsThenOpening s phase) hdraw v.path _).child c)
  obtain ⟨t, ht, hout, hrel⟩ := accepts
  dsimp only
  rw [LawfulMonad.bind_pure_comp, prEvent_map, prEvent_not_eq_one_sub]
  refine le_trans (tsub_le_tsub_left ((tsub_le_tsub_left (bound _) 1).trans
    (ok.trans ?_)) 1) tsub_tsub_le
  refine prEvent_mono _ _ _ fun accepted haccepted => ?_
  cases accepted with
  | none => cases haccepted
  | some _ => exact ⟨t, ht, hout, hrel⟩

variable [DecidableEq ι] [∀ q, SampleableType (ambient q)] (cache : ambient.QueryCache)

omit [∀ c, SampleableType (challengeSpec oracleRoles p c)] in
/-- A completeness error that holds for every table extending `cache` also holds for the lazy
random oracle that starts from `cache`. -/
theorem compile_completeness_of_fixed
    (fixed : ∀ table : QueryImpl ambient Id, cache.AgreesWithFn table →
      (compile s phase R).completeness (.ofStateless (table.liftTarget ProbComp))
        input output ε) :
    (compile s phase R).completeness (.ofHandler ambient.randomOracle cache) input output ε := by
  let : MeasurableSpace (Outcome oracleRoles (protocolWith s phase)
    (fun _ => OracleVerifier.Output T .empty × U) (OracleVerifier.Output T .empty)) := ⊤
  intro x wit hx
  let program := (compile s phase R).runWith
    (challengeQueryImpl oracleRoles (protocolWith s phase)) x.1 x.2 wit
  let event := (OutputJudgement.ofPair (protocol := protocolWith s phase)
    (roles := oracleRoles)).honest output
  let lazyWorld : StatefulOracle unifSpec ambient := .ofHandler ambient.randomOracle cache
  change 1 - ε ≤ 𝒟[lazyWorld.experiment program] {z | event z}
  rw [← prEvent_eq_evalDist_of_discrete]
  have bound := le_prEvent_romImpl_of_forall_tables program event cache (1 - ε) (by
    intro table agrees
    have h := fixed table agrees x wit hx
    rw [← prEvent_eq_evalDist_of_discrete, experiment_ofStateless] at h
    exact h)
  simp only [lazyWorld, StatefulOracle.experiment, StatefulOracle.runGame,
    StatefulOracle.ofHandler, LawfulMonad.pure_bind]
  exact bound

/-- **Completeness of general BCS with a random oracle.** Let the source reduction be complete with
error `ε`. Let the opening phase be correct for every table of ambient answers that extends `cache`,
with an error of at most `δ` on every source path. Then the compiled reduction is complete with
error `ε + δ` beside the lazy random oracle that starts from `cache`. -/
theorem compile_completeness (source : R.completeness input output ε)
    {error : Path p → ℝ≥0∞}
    (openings : ∀ table : QueryImpl ambient Id, cache.AgreesWithFn table →
      phase.Correct table error)
    (bound : ∀ r, error r ≤ δ) :
    (compile s phase R).completeness (.ofHandler ambient.randomOracle cache)
      input output (ε + δ) :=
  compile_completeness_of_fixed s phase R input output (ε + δ) cache fun table agrees =>
    compile_completeness_fixed s phase R input output ε δ table source (openings table agrees) bound

omit sampleable in
/-- **Completeness of general BCS with one opening per commitment.** Let the source reduction be
complete with error `ε`. Let every commitment of the plan be correct for every table of ambient
answers that extends `cache`, with the error that `errors` assigns to its oracle message. Then the
compiled reduction with the sequential opening phase is complete beside the lazy random oracle that
starts from `cache`. Its error is `ε` plus the supremum of the path sums of `errors`
(`OracleErrors.sumAlong`).

The path sums include the errors that `errors` assigns to kept messages. Assign zero to them, which
`correct` always allows. -/
theorem compile_completeness_sequential
    [∀ c, SampleableType
      (challengeSpec oracleRoles (protocolWith s (sequentialOpeningPhase s)) c)]
    (source : R.completeness input output ε) (errors : OracleErrors p)
    (correct : ∀ table : QueryImpl ambient Id, cache.AgreesWithFn table →
      s.Correct table errors) :
    (compile s (sequentialOpeningPhase s) R).completeness (.ofHandler ambient.randomOracle cache)
      input output (ε + ⨆ r, errors.sumAlong r) :=
  compile_completeness s (sequentialOpeningPhase s) R input output ε _ cache source
    (fun table agrees => sequentialOpeningPhase_correct table s errors (correct table agrees))
    (le_iSup errors.sumAlong)

end BCS.General

end Interactive
