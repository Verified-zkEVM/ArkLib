/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao, Chung Thai Nguyen, Yuxi Zheng, Michele Orrù
-/
module

public import ArkLib.Interactive.FiatShamir.DuplexSponge.Completeness.Replay
public import ArkLib.Interactive.Security.Completeness

/-!
# Completeness of duplex-sponge Fiat–Shamir

The compiled verifier replays the honest transcript for a fixed public sponge realization.
Each result fixes the salt, the hash, and the permutation and keeps the source ambient state.

## Main results

* `Reduction.experiment_duplexSpongeFiatShamir_fixed` identifies the compiled honest outcome
  with the source outcome after packaging the salt and prover-message path.
* `Reduction.duplexSpongeFiatShamir_completeness_fixed` preserves the completeness error of
  the source reduction under the same sponge-derived verifier messages.
* `Reduction.duplexSpongeFiatShamir_perfectCompleteness_fixed` preserves perfect completeness
  of a source reduction under fresh uniform verifier messages.

Parts of this file were produced with Codex.
-/

@[expose] public section

namespace Interactive.DuplexSponge

open Interaction PFunctor FreeM Interaction.TwoParty.Lens OracleComp OracleSpec
open MeasureTheory
open scoped ENNReal

variable {ι StmtIn U : Type} {ambient : OracleSpec ι} {protocol : ProtocolSpec}
  [SpongeUnit U] [SpongeSize U] {WitIn StmtOut WitOut : Type}

private abbrev runRouting (f : DuplexSpongeOracleFamily StmtIn U) :
    QueryImpl (unifSpec + (ambient + duplexSpongeOracle StmtIn U))
      (OracleComp (unifSpec + ambient)) :=
  (QueryImpl.id' unifSpec).addLift (fixedSpongeRouting f)

omit [SpongeUnit U] in
private theorem runRouting_eq (f : DuplexSpongeOracleFamily StmtIn U) :
    runRouting (ambient := ambient) f =
      fixedSpongeImpl (QueryImpl.id' (unifSpec + ambient)) f.realizationAnswer := by
  ext q
  rcases q with q | q | q <;> rfl

private theorem experiment_route {κ α : Type} {spec : OracleSpec κ}
    (world : StatefulOracle unifSpec ambient) (routing : QueryImpl spec (OracleComp ambient))
    (program : OracleComp (unifSpec + spec) α) :
    (world.route routing).experiment program =
      world.experiment (simulateQ ((QueryImpl.id' unifSpec).addLift routing) program) := by
  simp only [StatefulOracle.experiment_eq_map_experimentWithState,
    StatefulOracle.experimentWithState_simulateQ]

private theorem simulateQ_fixed_start (f : DuplexSpongeOracleFamily StmtIn U) (stmt : StmtIn) :
    simulateQ (runRouting (ambient := ambient) f)
      (liftM (_root_.DuplexSponge.start stmt : OracleComp _ (CanonicalDuplexSponge U))) =
      pure (evalWithAnswerFn f.1 (_root_.DuplexSponge.start stmt)) := by
  unfold _root_.DuplexSponge.start
  simp only [_root_.liftM_bind, _root_.liftM_pure, simulateQ_bind, evalWithAnswerFn_bind,
    evalWithAnswerFn_pure, simulateQ_pure]
  have hquery : simulateQ (runRouting (ambient := ambient) f)
      (liftM (query stmt : OracleComp (StmtIn →ₒ Vector U (SpongeSize.C U)) _)) =
        pure (f.1 stmt) := by
    exact simulateQ_spec_query (runRouting f) (.inr (.inr (.inl stmt)))
  rw [hquery, LawfulMonad.pure_bind, evalWithAnswerFn_query]

private theorem simulateQ_fixed_runProverFromStart {δ : Nat} {Out : Type}
    (f : DuplexSpongeOracleFamily StmtIn U) (codec : Codec protocol U)
    (stmt : StmtIn) (salt : Vector U δ)
    (p : ProverStrategy (unifSpec + ambient) protocol (fun _ => Out)) :
    simulateQ (runRouting f) (runProverFromStart codec (pure salt) stmt p) =
      (fun obs => ((salt, obs.1.path), obs.2)) <$>
        runProverTranscript (fixedForwardImpl f.realizationAnswer) protocol codec p
          (fixedSpongeStart f stmt salt) := by
  unfold runProverFromStart
  simp only [simulateQ_bind, simulateQ_fixed_start, LawfulMonad.pure_bind]
  simp only [runRouting_eq, simulateQ_fixedSpongeImpl_liftAmbient, simulateQ_id', simulateQ_pure,
    simulateQ_fixedSpongeImpl_liftForwardPermutation,
    simulateQ_runProverSponge_eq_map, map_eq_bind_pure_comp, bind_assoc,
    Function.comp_apply, LawfulMonad.pure_bind]
  rfl

private def forwardAnswers (f : DuplexSpongeOracleFamily StmtIn U) :
    QueryImpl (duplexSpongeForwardOracle StmtIn U) Id :=
  ⟨fun
    | .inl stmt => f.1 stmt
    | .inr input => f.2 input⟩

private theorem eval_fixed_completeFromStart {δ : Nat}
    (f : DuplexSpongeOracleFamily StmtIn U) (codec : Codec protocol U)
    (stmt : StmtIn) (salt : Vector U δ) (path : Path protocol) :
    evalWithAnswerFn (forwardAnswers f) (completeFromStart protocol codec stmt salt path) =
      evalWithAnswerFn (fixedForwardImpl f.realizationAnswer)
        (completeSponge protocol codec path (fixedSpongeStart f stmt salt)) := by
  simp only [completeFromStart, evalWithAnswerFn_bind, ← liftComp_eq_liftM,
    liftComp_def, evalWithAnswerFn_simulateQ]
  rfl

private theorem simulateQ_fixed_verify {δ : Nat}
    (f : DuplexSpongeOracleFamily StmtIn U)
    (V : Interactive.Verifier ambient protocol StmtIn StmtOut)
    (codec : Codec protocol U) (stmt : StmtIn) (payload : Proof U δ protocol) :
    simulateQ (runRouting f)
      (liftComp ((Verifier.duplexSpongeFiatShamir V codec δ).verify stmt ⟨payload, ()⟩).run
        (unifSpec + (ambient + duplexSpongeOracle StmtIn U))) =
      liftComp (V.verify stmt
        (evalWithAnswerFn (fixedForwardImpl f.realizationAnswer)
          (completeSponge protocol codec payload.2 (fixedSpongeStart f stmt payload.1))).1.1).run
        (unifSpec + ambient) := by
  have h :
      simulateQ (runRouting (ambient := ambient) f)
        (liftComp
          (liftComp (simulateQ
            (QueryImpl.id' (ambient + duplexSpongeForwardOracle StmtIn U)).restrictRight
            (completeFromStart protocol codec stmt payload.1 payload.2))
            (ambient + duplexSpongeOracle StmtIn U))
          (unifSpec + (ambient + duplexSpongeOracle StmtIn U))) =
        pure (evalWithAnswerFn (forwardAnswers f)
          (completeFromStart protocol codec stmt payload.1 payload.2)) := by
    rw [← simulateQ_pure_eq_evalWithAnswerFn]
    simp only [liftComp_def, ← QueryImpl.simulateQ_compose]
    congr 1
    apply QueryImpl.ext
    rintro (q | q)
    · change simulateQ (runRouting (ambient := ambient) f)
        (query (spec := unifSpec + (ambient + duplexSpongeOracle StmtIn U))
          (.inr (.inr (.inl q)))) = pure (f.1 q)
      exact simulateQ_spec_query (runRouting f) _
    · change simulateQ (runRouting (ambient := ambient) f)
        (query (spec := unifSpec + (ambient + duplexSpongeOracle StmtIn U))
          (.inr (.inr (.inr (.inl q))))) = pure (f.2 q)
      exact simulateQ_spec_query (runRouting f) _
  simp only [Interactive.DuplexSponge.Verifier.duplexSpongeFiatShamir,
    Interactive.Verifier.liftWorld, Interactive.DuplexSponge.Verifier.duplexSpongeFiatShamirForward,
    OptionT.run_mk, liftComp_bind, simulateQ_bind]
  erw [h, LawfulMonad.pure_bind, eval_fixed_completeFromStart]
  simp only [liftComp_def, ← QueryImpl.simulateQ_compose]
  congr 1

/-- Package the source outcome with the sent salt and prover-message path. The prover's output
and the verifier's verdict are preserved. -/
def ofOutcome {δ : Nat} {Out : Type} (salt : Vector U δ)
    (obs : Outcome plainRoles protocol (fun _ => Out) StmtOut) :
    Outcome plainRoles (ProtocolSpec.narg (Proof U δ protocol)) (fun _ => Out) StmtOut :=
  ⟨⟨(salt, obs.1.path), ()⟩, obs.2.1, obs.2.2⟩

private theorem experiment_compiled {δ : Nat}
    (R : Interactive.Reduction ambient protocol StmtIn WitIn StmtOut WitOut)
    (world : StatefulOracle unifSpec ambient) (f : DuplexSpongeOracleFamily StmtIn U)
    (codec : Codec protocol U) (stmt : StmtIn) (wit : WitIn) (salt : Vector U δ) :
    ((fixedSpongeWorld world f).prod (.fresh _)).experiment
        ((Reduction.duplexSpongeFiatShamir R codec δ (pure salt)).runOutcome stmt wit) =
      world.experiment (do
        let (tr, out) ← runProverTranscript (fixedForwardImpl f.realizationAnswer) protocol
          codec (R.prover stmt wit) (fixedSpongeStart f stmt salt)
        let verdict ← liftComp (R.verifier.verify stmt tr).run (unifSpec + ambient)
        pure (ofOutcome salt ⟨tr, out, verdict⟩)) := by
  let compiled := fixedSpongeWorld world f
  rw [Interactive.Reduction.runOutcome, NARG.Verifier.runWithCoins_eq,
    ProtocolSpec.narg.experiment_prod compiled (.fresh _) PUnit.unit rfl]
  simp only [compiled, fixedSpongeWorld, experiment_route]
  apply congrArg world.experiment
  change simulateQ (runRouting f) _ = _
  simp only [Reduction.duplexSpongeFiatShamir, bind_assoc, simulateQ_bind,
    simulateQ_fixed_runProverFromStart, bind_map_left]
  apply bind_congr_of_forall_mem_support
  rintro ⟨tr, out⟩ h
  erw [simulateQ_pure, LawfulMonad.pure_bind]
  dsimp only
  erw [simulateQ_bind, simulateQ_pure, LawfulMonad.pure_bind,
    simulateQ_bind, simulateQ_fixed_verify]
  dsimp only
  rw [completeSponge_eq_of_mem_support_runProverTranscript
    (fixedForwardImpl f.realizationAnswer) protocol codec (R.prover stmt wit)
    (fixedSpongeStart f stmt salt) h]
  apply bind_congr
  intro verdict
  exact simulateQ_pure _ _

/-- With a fixed hash, permutation and salt, the compiled honest run has the same outcome as
the source run fed by the corresponding sponge verifier messages, after packaging the salt and
prover-message path. Both runs use the same ambient oracle. -/
theorem Reduction.experiment_duplexSpongeFiatShamir_fixed {δ : Nat}
    (R : Interactive.Reduction ambient protocol StmtIn WitIn StmtOut WitOut)
    (world : StatefulOracle unifSpec ambient) (f : DuplexSpongeOracleFamily StmtIn U)
    (codec : Codec protocol U) (stmt : StmtIn) (wit : WitIn) (salt : Vector U δ) :
    ((fixedSpongeWorld world f).prod (.fresh _)).experiment
        ((Reduction.duplexSpongeFiatShamir R codec δ (pure salt)).runOutcome stmt wit) =
      ofOutcome salt <$>
        (fixedChallengeWorld world f codec stmt salt).experiment (R.runOutcome stmt wit) := by
  rw [experiment_compiled, fixedChallengeWorld, experiment_route,
    simulateQ_runOutcome_fixedChallenge, ← StatefulOracle.experiment_map]
  apply congrArg world.experiment
  simp only [map_eq_bind_pure_comp, bind_assoc, Function.comp_apply, LawfulMonad.pure_bind]

/-- With a fixed hash, permutation and salt, duplex-sponge Fiat–Shamir preserves the source
completeness error for verifier messages generated by replaying the corresponding sponge
prefixes. The source assumption at each statement is for witnesses related to that statement.
Both experiments keep the state of the ambient oracle. -/
theorem Reduction.duplexSpongeFiatShamir_completeness_fixed {δ : Nat}
    (R : Interactive.Reduction ambient protocol StmtIn WitIn StmtOut WitOut)
    (world : StatefulOracle unifSpec ambient) (f : DuplexSpongeOracleFamily StmtIn U)
    (codec : Codec protocol U) (salt : Vector U δ)
    {inputRelation : Set (StmtIn × WitIn)} {outputRelation : Set (StmtOut × WitOut)}
    {ε : ℝ≥0∞}
    (h : ∀ stmt, R.completeness (fixedChallengeWorld world f codec stmt salt)
      {x ∈ inputRelation | x.1 = stmt} outputRelation ε) :
    (Reduction.duplexSpongeFiatShamir R codec δ (pure salt)).completeness
      ((fixedSpongeWorld world f).prod (.fresh _)) inputRelation outputRelation ε := by
  intro stmt wit hrel
  have hbound := h stmt stmt wit ⟨hrel, rfl⟩
  dsimp only at hbound ⊢
  let _ : MeasurableSpace (Outcome plainRoles protocol (fun _ => StmtOut × WitOut) StmtOut) := ⊤
  let _ : MeasurableSpace (Outcome plainRoles (ProtocolSpec.narg (Proof U δ protocol))
      (fun _ => StmtOut × WitOut) StmtOut) := ⊤
  have hf : @Measurable _ _ ⊤ ⊤ (ofOutcome (protocol := protocol)
    (Out := StmtOut × WitOut) (StmtOut := StmtOut) salt) :=
    Measurable.of_discrete
  rw [Reduction.experiment_duplexSpongeFiatShamir_fixed R world f codec stmt wit salt,
    evalDist_map _ hf, Measure.map_apply hf MeasurableSpace.measurableSet_top]
  exact hbound

private theorem support_experiment_route_subset_fresh
    {ι κ α : Type} {ambient : OracleSpec ι} {challenges : OracleSpec κ}
    [∀ c, SampleableType (challenges.Range c)]
    (world : StatefulOracle unifSpec ambient)
    (answers : QueryImpl challenges Id)
    (program : OracleComp (unifSpec + (ambient + challenges)) α) :
    support ((world.route ((QueryImpl.id' ambient).addLift
      (⟨fun q => (pure (answers q) : OracleComp ambient _)⟩ :
        QueryImpl challenges (OracleComp ambient)))).experiment program) ⊆
      support ((world.prod (.fresh challenges)).experiment program) := by
  let routing : QueryImpl (ambient + challenges) (OracleComp ambient) :=
    (QueryImpl.id' ambient).addLift ⟨fun q => (pure (answers q) : OracleComp ambient _)⟩
  let selected := world.route routing
  let uniform := world.prod (.fresh challenges)
  let related : selected.State → uniform.State → Prop := fun s t => s = t.1
  change support (selected.experiment program) ⊆ support (uniform.experiment program)
  have step : ∀ (q : (unifSpec + (ambient + challenges)).Domain)
      (s : selected.State) (t : uniform.State), related s t →
      ∀ (reply : (unifSpec + (ambient + challenges)).Range q) (next : selected.State),
        (reply, next) ∈ support ((selected.withImports.impl q).run s) →
        ∃ next', (reply, next') ∈ support ((uniform.withImports.impl q).run t) ∧
          related next next' := by
    intro q s t hst reply next hnext
    obtain ⟨t, ⟨⟩⟩ := t
    change s = t at hst
    subst t
    refine ⟨(next, PUnit.unit), ?_, rfl⟩
    rcases q with q | q | q
    · have hmap :
          (uniform.withImports.impl (.inl q)).run (s, PUnit.unit) =
            (fun z => (z.1, z.2, PUnit.unit)) <$>
              (selected.withImports.impl (.inl q)).run s := by
        simp [uniform, selected, StatefulOracle.withImports, OracleSpec.passthrough,
          Functor.map_map]
      rw [hmap, _root_.support_map]
      exact ⟨(reply, next), hnext, rfl⟩
    · have hmap :
          (uniform.withImports.impl (.inr (.inl q))).run (s, PUnit.unit) =
            (fun z => (z.1, z.2, PUnit.unit)) <$>
              (selected.withImports.impl (.inr (.inl q))).run s := by
        simp [uniform, selected, routing, StatefulOracle.withImports, StatefulOracle.route,
          StatefulOracle.prod, QueryImpl.parallelStateT_apply, QueryImpl.addLift_def, Prod.map_def]
      rw [hmap, _root_.support_map]
      exact ⟨(reply, next), hnext, rfl⟩
    · have hselected :
          (selected.withImports.impl (.inr (.inr q))).run s = pure (answers q, s) := by
        simp [selected, routing, StatefulOracle.withImports, StatefulOracle.route,
          QueryImpl.addLift_def]
      rw [hselected, support_pure, Set.mem_singleton_iff] at hnext
      obtain ⟨hreply, hstate⟩ := Prod.mk.inj hnext
      subst reply
      subst next
      have huniform :
          (uniform.withImports.impl (.inr (.inr q))).run (s, PUnit.unit) =
            (fun b => (b, s, PUnit.unit)) <$> ($ᵗ (challenges.Range q)) := by
        simp [uniform, StatefulOracle.withImports, StatefulOracle.prod, StatefulOracle.fresh,
          StatefulOracle.ofStateless, StatefulOracle.ofHandler, QueryImpl.parallelStateT_apply,
          QueryImpl.Stateful.ofStateless, Functor.map_map, uniformSampleImpl]
      rw [huniform, _root_.support_map]
      exact ⟨answers q, mem_support_uniformSample _, rfl⟩
  intro outcome h
  rw [StatefulOracle.experiment_eq_map_experimentWithState, _root_.support_map] at h ⊢
  obtain ⟨⟨outcome, final⟩, hr, rfl⟩ := h
  unfold StatefulOracle.experimentWithState at hr
  obtain ⟨initial, hi, ho⟩ := (mem_support_bind_iff _ _ _).mp hr
  obtain ⟨uniformFinal, hrun, _⟩ := simulateQ_run_support_refinement
    selected.withImports.impl uniform.withImports.impl related step
    program initial (initial, PUnit.unit) rfl outcome final ho
  refine ⟨(outcome, uniformFinal), ?_, rfl⟩
  unfold StatefulOracle.experimentWithState
  refine (mem_support_bind_iff _ _ _).mpr ⟨(initial, PUnit.unit), ?_, hrun⟩
  change (initial, PUnit.unit) ∈ support (do return (← world.init, PUnit.unit))
  rw [mem_support_bind_iff]
  exact ⟨initial, hi, by simp⟩

private theorem perfectCompleteness_route_of_fresh
    {ι StmtIn WitIn StmtOut WitOut : Type} {ambient : OracleSpec ι} {protocol : ProtocolSpec}
    [∀ c, SampleableType (challengeSpec plainRoles protocol c)]
    (R : Reduction ambient protocol StmtIn WitIn StmtOut WitOut)
    (world : StatefulOracle unifSpec ambient)
    (answers : QueryImpl (challengeSpec plainRoles protocol) Id)
    {inputRelation : Set (StmtIn × WitIn)} {outputRelation : Set (StmtOut × WitOut)}
    (h : R.completeness (world.prod (.fresh _)) inputRelation outputRelation 0) :
    R.completeness (world.route ((QueryImpl.id' ambient).addLift
      (⟨fun q => (pure (answers q) : OracleComp ambient _)⟩ :
        QueryImpl (challengeSpec plainRoles protocol) (OracleComp ambient))))
          inputRelation outputRelation 0 := by
  intro stmt wit hinput
  let Result := Outcome plainRoles protocol (fun _ => StmtOut × WitOut) StmtOut
  let : MeasurableSpace Result := ⊤
  have hfull := h stmt wit hinput
  let P : Result → Prop := OutputJudgement.ofPair.honest outputRelation
  change 1 - 0 ≤ 𝒟[(world.prod (.fresh _)).experiment (R.runOutcome stmt wit)] {o | P o}
    at hfull
  change 1 - 0 ≤ 𝒟[_] {o | P o}
  rw [tsub_zero, ← prEvent_eq_evalDist_of_discrete] at hfull ⊢
  have hsupport := (OracleComp.prEvent_eq_one_iff _ P).mp
    (le_antisymm (prEvent_le_one _) hfull)
  exact ((OracleComp.prEvent_eq_one_iff _ P).mpr fun o ho =>
    hsupport o (support_experiment_route_subset_fresh world answers _ ho)).ge

/-- If the source reduction is perfectly complete with fresh uniform verifier messages, then the
compiled reduction is perfectly complete at every fixed salt and sponge realization. Every
verifier message selected by the fixed sponge is in the support of the corresponding uniform
draw. The prover and verifier keep their shared ambient state. -/
theorem Reduction.duplexSpongeFiatShamir_perfectCompleteness_fixed
    (R : Interactive.Reduction ambient protocol StmtIn WitIn StmtOut WitOut)
    [∀ c, SampleableType (challengeSpec plainRoles protocol c)]
    (world : StatefulOracle unifSpec ambient) (f : DuplexSpongeOracleFamily StmtIn U)
    (codec : Codec protocol U) {δ : Nat} (salt : Vector U δ)
    {inputRelation : Set (StmtIn × WitIn)} {outputRelation : Set (StmtOut × WitOut)}
    (h : R.completeness (world.prod (.fresh _)) inputRelation outputRelation 0) :
    (Reduction.duplexSpongeFiatShamir R codec δ (pure salt)).completeness
      ((fixedSpongeWorld world f).prod (.fresh _)) inputRelation outputRelation 0 := by
  apply Reduction.duplexSpongeFiatShamir_completeness_fixed R world f codec salt
  intro stmt
  let answers : QueryImpl (challengeSpec plainRoles protocol) Id :=
    ⟨fixedChallenge ⟨fun x => f.2 x⟩ protocol codec (fixedSpongeStart f stmt salt)⟩
  have hs := perfectCompleteness_route_of_fresh R world answers h
  intro stmt' wit hinput
  exact hs stmt' wit hinput.1

end Interactive.DuplexSponge
