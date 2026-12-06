/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ArkLib Contributors
-/
module

public import ArkLib.Interactive.Security.Composition.Experiment
public import ArkLib.Interactive.Security.ZeroKnowledge
public import ArkLib.Interactive.Legacy.Security
public import ArkLib.OracleReduction.InteractiveProof.ZeroKnowledge
public import ArkLib.OracleReduction.Security.ChallengePresampling

/-!
# Honest-verifier views of embedded legacy protocols

The ambient oracle uses a stateless handler in both executions. The legacy view samples the whole
challenge tuple before running the prover. The tree draws each challenge at its node. After
encoding the legacy transcript, both executions give the same transcript distribution. Running
the embedded verifier's decision on that transcript adds its query log to the view.
-/

@[expose] public section

namespace Interactive.Legacy

open OracleComp OracleSpec ProtocolSpec PFunctor FreeM Interaction.TwoParty.Lens Oracle
open scoped ENNReal ProbabilityTheory

variable {n : ℕ} {pSpec : ProtocolSpec n} {ι : Type} {ambient : OracleSpec ι}
  {StmtIn W T U : Type}

/-- In every reachable prover state at round `k`, the transcript records the prescribed value
from `c` for each challenge before round `k`. -/
private theorem fixed_transcript (P : _root_.Prover ambient StmtIn W T U pSpec)
    (stmt : StmtIn) (wit : W) (c : pSpec.Challenges) (k : Fin (n + 1))
    (z : pSpec.Transcript k × P.PrvState k)
    (hz : z ∈ support (simulateQ (fixedChallengeImpl c) (P.runToRound k stmt wit)))
    (q : pSpec.ChallengeIdx) (hq : q.1.val < k.val) :
    HEq (z.1 ⟨q.1.val, hq⟩) (c q) := by
  induction k using Fin.induction with
  | zero => exact (Nat.not_lt_zero _ hq).elim
  | succ j ih =>
    rw [Prover.runToRound_succ] at hz
    cases hd : pSpec.dir j with
    | P_to_V =>
      rw [Prover.processRound_of_dir_eq_P_to_V _ hd] at hz
      simp only [simulateQ_bind, simulateQ_pure, mem_support_bind_iff,
        support_pure, Set.mem_singleton_iff] at hz
      obtain ⟨prev, hp, msg, _, rfl⟩ := hz
      have hne : q.1 ≠ j := fun he => by simp [← he, q.2] at hd
      have hlt : q.1.val < j.val := by
        have := Fin.val_ne_of_ne hne
        exact Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hq) this
      exact (Transcript.concat_apply_lt _ _ _ hlt hq).trans (ih prev hp hlt)
    | V_to_P =>
      rw [Prover.processRound_of_dir_eq_V_to_P _ hd] at hz
      simp only [simulateQ_bind, simulateQ_fixed_challenge, simulateQ_pure,
        mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hz
      obtain ⟨prev, hp, _, rfl, _, _, rfl⟩ := hz
      by_cases he : q.1.val = j.val
      · have hidx : q = ⟨j, hd⟩ := Subtype.ext (Fin.ext he)
        subst q
        exact Transcript.concat_apply_last _ _ _ rfl _
      · have hlt := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hq) he
        exact (Transcript.concat_apply_lt _ _ _ hlt hq).trans (ih prev hp hlt)

/-- With challenges fixed to `c`, applying `f` to the transcript assembled from the prover's
messages and `c` gives the same computation as applying `f` to the final-round transcript. -/
private theorem fixed_view (impl : QueryImpl ambient ProbComp)
    (P : _root_.Prover ambient StmtIn W T U pSpec) (stmt : StmtIn) (wit : W) (c : pSpec.Challenges)
    {β : Type} (f : pSpec.FullTranscript → β) :
    (do let m ← _root_.Reduction.runProverWithChallenges impl P stmt wit c
        pure (f (FullTranscript.ofMessagesChallenges m c))) =
    (do let z ← simulateQ impl (simulateQ (fixedChallengeImpl c)
          (P.runToRound (Fin.last n) stmt wit))
        pure (f z.1)) := by
  let fixed : QueryImpl [pSpec.Challenge]ₒ ProbComp := ⟨fun q => pure (c q.1)⟩
  have hs : simulateQ impl (simulateQ (fixedChallengeImpl c) (P.runToRound (Fin.last n) stmt wit)) =
      simulateQ (impl + fixed) (P.runToRound (Fin.last n) stmt wit) := by
    apply QueryImpl.simulateQ_simulateQ_eq_of_apply
    rintro (q | q)
    · exact simulateQ_spec_query impl q
    · exact simulateQ_pure _ _
  unfold _root_.Reduction.runProverWithChallenges
  change ((simulateQ (impl + fixed) _) >>= _) >>= _ = _
  rw [← hs]
  rw [bind_assoc]
  apply bind_congr_of_forall_mem_support
  intro z hz
  have h : z.1.challenges = c := funext fun q => eq_of_heq
    (fixed_transcript P stmt wit c _ z (support_simulateQ_subset _ _ hz) q q.1.isLt)
  rw [← h]
  exact congrArg (fun tr => (pure (f tr) : ProbComp β))
    ((FullTranscript.equivMessagesChallenges (pSpec := pSpec)).left_inv z.1)

/-- For an oracle specified by a stateless handler, drawing challenges as the prover requests
them gives the legacy view distribution. -/
private theorem presampled_view [∀ i, Fintype (pSpec.Challenge i)]
    [∀ i, Inhabited (pSpec.Challenge i)] [∀ i, SampleableType (pSpec.Challenge i)]
    (impl : QueryImpl ambient ProbComp) (P : _root_.Prover ambient StmtIn W T U pSpec)
    (stmt : StmtIn) (wit : W) :
    _root_.Reduction.honestVerifierView impl P stmt wit =ᵈ
      (fun z => ((stmt, z.1) : _root_.Reduction.IPVerifierView StmtIn pSpec)) <$>
        simulateQ (impl + ProtocolSpec.challengeQueryImpl)
          (P.runToRound (Fin.last n) stmt wit) := by
  let : Nonempty pSpec.Challenges := ⟨fun _ => default⟩
  let : SampleableType pSpec.Challenges := SampleableType.ofFintype _
  have hp := (P.orderedChallenges_runToRound (Fin.last n) stmt wit).presample
    (impl.liftTarget (StateT Unit ProbComp)) ()
  have liftEq : (impl.liftTarget (StateT Unit ProbComp)).addLift ProtocolSpec.challengeQueryImpl =
      (impl + ProtocolSpec.challengeQueryImpl (pSpec := pSpec)).liftTarget
        (StateT Unit ProbComp) := by
    ext (q | q) <;> rfl
  rw [liftEq, simulateQ_liftTarget] at hp
  simp only [simulateQ_liftTarget, StateT.run_monadLift, monadLift_self] at hp
  have hh := hp.map (fun z => ((stmt, z.1.1) : _root_.Reduction.IPVerifierView StmtIn pSpec))
  convert hh using 1
  · unfold _root_.Reduction.honestVerifierView
    simp only [_root_.map_bind, LawfulApplicative.map_pure]
    apply bind_congr
    intro c
    exact fixed_view impl P stmt wit c (Prod.mk stmt)
  · simp only [map_eq_bind_pure_comp, bind_assoc, Function.comp_apply, LawfulMonad.pure_bind]
    rfl

variable [∀ i, SampleableType (pSpec.Challenge i)]
  [∀ c, SampleableType (challengeSpec plainRoles (protocol pSpec) c)]

/-- Reindexing a uniform legacy challenge preserves its distribution at each tree node. -/
private theorem fresh_reindex {α : Type} (world : StatefulOracle unifSpec ambient)
    (x : OracleComp (ambient + challengeSpec plainRoles (protocol pSpec)) α) :
    (world.prod (.fresh (challengeSpec plainRoles (protocol pSpec)))).experiment (liftComp x _) =ᵈ
      (world.prod (.ofStateless
        (plainChallengeImpl (pSpec := pSpec) ProtocolSpec.challengeQueryImpl))).experiment
        (liftComp x _) := by
  apply experiment_prod_ofStateless_evalDistEq
  intro st
  apply evalDistEq_simulateQ_run
  rintro (q | c) state
  · exact .refl _
  · let e := (plainLayout pSpec).challengeMove 0 n (Nat.zero_add n) c
    have h := SampleableType.map_uniformSample_evalDistEq_of_bijective e.symm.bijective
    change (StateT.lift _).run state =ᵈ (StateT.lift _).run state
    simp only [StateT.lift, StateT.run, monadLift_self]
    apply EvalDistEq.bind _ (fun _ => .refl _)
    exact h.symm

/-- Encode a legacy transcript and reconstruct the embedded verifier's query log under `impl`.
The verifier decides on the supplied statement, not the statement recorded in the view. -/
def encodeVerifierView (impl : QueryImpl ambient ProbComp)
    (R : _root_.Reduction ambient StmtIn W T U pSpec) (stmt : StmtIn)
    (v : _root_.Reduction.IPVerifierView StmtIn pSpec) :
    ProbComp (HonestVerifierView ambient (protocol pSpec)) := do
  let tr := (transcriptEquiv pSpec).symm v.2
  let view := toPlainView _ tr
  let (_, log) ← simulateQ impl
    ((embedReduction R).verifier.decide stmt tr.path view).run.withQueryLog
  pure ⟨tr.path, view, log⟩

/-- Running the embedded prover gives the encoded legacy transcript under the stateless
handler. -/
private theorem honestTranscript_embedReduction [∀ i, Fintype (pSpec.Challenge i)]
    [∀ i, Inhabited (pSpec.Challenge i)] (impl : QueryImpl ambient ProbComp)
    (R : _root_.Reduction ambient StmtIn W T U pSpec) (stmt : StmtIn) (wit : W) :
    ((StatefulOracle.ofStateless impl).prod (.fresh _)).experiment
      ((fun r => r.1) <$> Interaction.TwoParty.Lens.run (protocol pSpec)
        ((embedProver R.prover stmt wit).withCoins.simulate QueryImpl.proverWithCoins)
        (sampler plainRoles (protocol pSpec) QueryImpl.challengeWithCoins)) =ᵈ
      (fun v : _root_.Reduction.IPVerifierView StmtIn pSpec =>
        (transcriptEquiv pSpec).symm v.2) <$>
          _root_.Reduction.honestVerifierView impl R.prover stmt wit := by
  let protocol' := protocol pSpec
  let p := embedProver R.prover stmt wit
  let world := StatefulOracle.ofStateless impl
  let ch := ProtocolSpec.challengeQueryImpl (pSpec := pSpec)
  let spec := ambient + challengeSpec plainRoles protocol'
  let core := Interaction.TwoParty.Lens.run protocol'
    (p.simulate (QueryImpl.ofLift ambient (OracleComp spec)))
    (sampler plainRoles protocol' (QueryImpl.ofLift (challengeSpec plainRoles protocol')
      (OracleComp spec)))
  have hl := liftComp_run_liftProver
    (QueryImpl.ofLift ambient (OracleComp spec))
    (QueryImpl.ofLift (challengeSpec plainRoles protocol') (OracleComp spec))
    (fun _ => rfl) (fun _ => rfl) p
  change (world.prod (.fresh (challengeSpec plainRoles protocol'))).experiment
    ((fun r => r.1) <$> Interaction.TwoParty.Lens.run protocol'
      (p.withCoins.simulate QueryImpl.proverWithCoins)
      (sampler plainRoles protocol' QueryImpl.challengeWithCoins)) =ᵈ _
  rw [← hl, ← liftComp_map]
  change (world.prod (.fresh _)).experiment (liftComp ((fun r => r.1) <$> core) _) =ᵈ _
  refine (fresh_reindex world _).trans ?_
  rw [experiment_challengeReindex, simulateQ_map]
  dsimp only [core]
  erw [simulateQ_challengeReindex_run p]
  let legacyRun order := runWith order protocol' (p.simulate (liftShared ambient pSpec))
    (legacySampler pSpec (challengeOracle ambient pSpec))
  have exch : DistEqFrom world.impl ch (legacyRun .focalFirst) (legacyRun .counterpartFirst) :=
    distEqFrom_runWith world.impl ch _ _ _ fun _ =>
      (stateless_challengeOracle world.impl ch _).map _
  refine (experiment_prod_ofStateless_evalDistEq world ch ch
    (exch.map (fun r => r.1))).trans ?_
  rw [StatefulOracle.experiment_prod_ofStateless_ofStateless]
  have hd := decode_runWith_counterpartFirst R.prover stmt wit
  change (fun r => (decode pSpec r.1, r.2.1)) <$> legacyRun .counterpartFirst = _ at hd
  let recover (z : pSpec.FullTranscript × T × U) := (transcriptEquiv pSpec).symm z.1
  have hr : (fun r => r.1) <$> legacyRun .counterpartFirst =
      recover <$> R.prover.run stmt wit := by
    rw [← hd, Functor.map_map]
    apply congrArg (· <$> _)
    funext r
    exact ((transcriptEquiv pSpec).symm_apply_apply r.1).symm
  rw [hr, simulateQ_map]
  refine EvalDistEq.trans ?_ ((presampled_view impl R.prover stmt wit).map
    (fun v => (transcriptEquiv pSpec).symm v.2)).symm
  simp only [_root_.Prover.run, simulateQ_bind, simulateQ_pure, map_eq_bind_pure_comp,
    bind_assoc, Function.comp_apply, LawfulMonad.pure_bind]
  apply EvalDistEq.bind_right
  intro z
  exact OracleComp.EvalDistEq.bind_const
    (simulateQ (impl + ch) (liftM (R.prover.output z.2)))
    (pure ((transcriptEquiv pSpec).symm z.1) : ProbComp _)

/-- Under the stateless handler `impl`, the embedded honest-verifier view has the distribution
of the legacy view followed by transcript encoding and the embedded verifier's logged decision. -/
theorem honestVerifierView_embedReduction [∀ i, Fintype (pSpec.Challenge i)]
    [∀ i, Inhabited (pSpec.Challenge i)] (impl : QueryImpl ambient ProbComp)
    (R : _root_.Reduction ambient StmtIn W T U pSpec) (stmt : StmtIn) (wit : W) :
    (embedReduction R).honestVerifierView (.ofStateless impl) stmt wit =ᵈ
      (_root_.Reduction.honestVerifierView impl R.prover stmt wit >>=
        encodeVerifierView impl R stmt) := by
  let ch := uniformSampleImpl (spec := challengeSpec plainRoles (protocol pSpec))
  let handler := QueryImpl.id' unifSpec + (impl + ch)
  have experiment_eq {α : Type}
      (program : OracleComp (unifSpec + (ambient + challengeSpec plainRoles (protocol pSpec))) α) :
      ((StatefulOracle.ofStateless impl).prod (.fresh _)).experiment program =
        simulateQ handler program := by
    unfold StatefulOracle.fresh
    erw [StatefulOracle.experiment_stateless_withImports (pure (PUnit.unit : PUnit)) _ _,
      LawfulMonad.pure_bind]
  have h := honestTranscript_embedReduction impl R stmt wit
  rw [experiment_eq] at h
  let finish (tr : Interactive.Generic.Transcript plainRoles (protocol pSpec)) :
      ProbComp (HonestVerifierView ambient (protocol pSpec)) := do
    let view := toPlainView _ tr
    let (_, log) ← simulateQ impl
      ((embedReduction R).verifier.decide stmt tr.path view).run.withQueryLog
    pure ⟨tr.path, view, log⟩
  refine EvalDistEq.trans ?_ ((h.bind_left finish).trans ?_)
  · unfold Reduction.honestVerifierView
    rw [Reduction.viewProgram_eq_bind, experiment_eq, simulateQ_bind, simulateQ_map,
      bind_map_left]
    apply EvalDistEq.bind_right
    intro result
    simp only [simulateQ_bind, simulateQ_pure, run_withLogging_verifierWithCoins]
    rw [liftComp_def, liftComp_def, ← QueryImpl.simulateQ_compose]
    have hroute (q : ambient.Domain) :
        simulateQ (handler ∘ₛ ⟨fun t => liftM ((unifSpec + ambient).query t)⟩)
          (liftM ((unifSpec + ambient).query (.inr q))) = impl q := by
      rw [simulateQ_spec_query, QueryImpl.apply_compose]
      exact simulateQ_spec_query handler (.inr (.inl q))
    erw [QueryImpl.simulateQ_simulateQ_eq_of_apply (impl := impl) hroute]
  · rw [bind_map_left]
    exact EvalDistEq.refl _

/-- Encoding a legacy simulator's transcript and running the embedded verifier's logged
decision preserves the legacy simulator's error bound under the stateless handler. -/
theorem hvzkWith_embedReduction [∀ i, Fintype (pSpec.Challenge i)]
    [∀ i, Inhabited (pSpec.Challenge i)] (impl : QueryImpl ambient ProbComp)
    (R : _root_.Reduction ambient StmtIn W T U pSpec)
    (sim : _root_.Reduction.HonestVerifierSimulator StmtIn pSpec) (rel : Set (StmtIn × W))
    (error : StmtIn → ℝ≥0∞)
    (h : _root_.Reduction.honestVerifierZeroKnowledgeWithSimulator impl R.prover sim rel error) :
    (embedReduction R).hvzkWith (.ofStateless impl) (legacyRel rel) (fun _ w => w)
      (fun stmt => some <$> (sim stmt >>= encodeVerifierView impl R stmt)) error := by
  intro stmt wit hw
  apply le_trans _ (h stmt wit hw)
  apply ENNReal.ofReal_le_ofReal
  have heq := (honestVerifierView_embedReduction impl R stmt wit).map some
  refine (discreteTVDist.triangle _
    (some <$> (_root_.Reduction.honestVerifierView impl R.prover stmt wit >>=
      encodeVerifierView impl R stmt)) _).trans ?_
  rw [discreteTVDist.eq_zero_of_evalDistEq heq, zero_add]
  exact (discreteTVDist.map_le _ _ some).trans (discreteTVDist.bind_le _ _ _)

end Interactive.Legacy
