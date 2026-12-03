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
challenge tuple before running the prover. The tree draws each challenge at its node.
Both executions give the same distribution for the public transcript, after encoding the legacy
transcript on the tree.
-/

@[expose] public section

namespace Interactive.Legacy

open OracleComp OracleSpec ProtocolSpec PFunctor FreeM Interaction.TwoParty.Lens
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

/-- Encode the public transcript of a legacy view at its own tree path. -/
def encodeVerifierView (v : _root_.Reduction.IPVerifierView StmtIn pSpec) :
    HonestVerifierView (protocol pSpec) :=
  let tr := (transcriptEquiv pSpec).symm v.2
  ⟨Transcript.path tr, toPlainView _ tr⟩

/-- Under the stateless ambient handler `impl`, the embedded reduction's honest-verifier view
has the same distribution as the encoded legacy view. -/
theorem honestVerifierView_embedReduction [∀ i, Fintype (pSpec.Challenge i)]
    [∀ i, Inhabited (pSpec.Challenge i)] (impl : QueryImpl ambient ProbComp)
    (R : _root_.Reduction ambient StmtIn W T U pSpec) (stmt : StmtIn) (wit : W) :
    (embedReduction R).honestVerifierView (.ofStateless impl) stmt wit =ᵈ
      encodeVerifierView <$> _root_.Reduction.honestVerifierView impl R.prover stmt wit := by
  let protocol' := protocol pSpec
  let p := embedProver R.prover stmt wit
  let world := StatefulOracle.ofStateless impl
  let ch := ProtocolSpec.challengeQueryImpl (pSpec := pSpec)
  let spec := ambient + challengeSpec plainRoles protocol'
  let core := Interaction.TwoParty.Lens.run protocol'
    (p.simulate (QueryImpl.ofLift ambient (OracleComp spec)))
    (sampler plainRoles protocol' (QueryImpl.ofLift (challengeSpec plainRoles protocol')
      (OracleComp spec)))
  let view (tr : Interactive.Transcript plainRoles protocol') :=
    (⟨Transcript.path tr, toPlainView protocol' tr⟩ : HonestVerifierView protocol')
  have hl := liftComp_run_liftProver
    (QueryImpl.ofLift ambient (OracleComp spec))
    (QueryImpl.ofLift (challengeSpec plainRoles protocol') (OracleComp spec))
    (fun _ => rfl) (fun _ => rfl) p
  change (world.prod (.fresh (challengeSpec plainRoles protocol'))).experiment
    ((fun r => view r.1) <$> Interaction.TwoParty.Lens.run protocol'
      (p.withCoins.simulate QueryImpl.proverWithCoins)
      (sampler plainRoles protocol' QueryImpl.challengeWithCoins)) =ᵈ _
  rw [← hl, ← liftComp_map]
  change (world.prod (.fresh _)).experiment (liftComp ((fun r => view r.1) <$> core) _) =ᵈ _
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
    (exch.map (fun r => view r.1))).trans ?_
  rw [StatefulOracle.experiment_prod_ofStateless_ofStateless]
  have hd := decode_runWith_counterpartFirst R.prover stmt wit
  change (fun r => (decode pSpec r.1, r.2.1)) <$> legacyRun .counterpartFirst = _ at hd
  let recover (z : pSpec.FullTranscript × T × U) := encodeVerifierView (stmt, z.1)
  have hr : (fun r => view r.1) <$> legacyRun .counterpartFirst =
      recover <$> R.prover.run stmt wit := by
    rw [← hd, Functor.map_map]
    apply congrArg (· <$> _)
    funext r
    exact congrArg view ((transcriptEquiv pSpec).symm_apply_apply r.1).symm
  rw [hr, simulateQ_map]
  refine EvalDistEq.trans ?_ ((presampled_view impl R.prover stmt wit).map encodeVerifierView).symm
  simp only [_root_.Prover.run, simulateQ_bind, simulateQ_pure, map_eq_bind_pure_comp,
    bind_assoc, Function.comp_apply, LawfulMonad.pure_bind]
  apply EvalDistEq.bind_right
  intro z
  exact OracleComp.EvalDistEq.bind_const
    (simulateQ (impl + ch) (liftM (R.prover.output z.2)))
    (pure (encodeVerifierView (stmt, z.1)) : ProbComp _)

/-- If `sim` achieves legacy statistical honest-verifier zero knowledge with error `error`
under `impl`, encoding its output with `encodeVerifierView` achieves the same bound for the
embedded reduction. -/
theorem hvzkWith_embedReduction [∀ i, Fintype (pSpec.Challenge i)]
    [∀ i, Inhabited (pSpec.Challenge i)] (impl : QueryImpl ambient ProbComp)
    (R : _root_.Reduction ambient StmtIn W T U pSpec)
    (sim : _root_.Reduction.HonestVerifierSimulator StmtIn pSpec) (rel : Set (StmtIn × W))
    (error : StmtIn → ℝ≥0∞)
    (h : _root_.Reduction.honestVerifierZeroKnowledgeWithSimulator impl R.prover sim rel error) :
    (embedReduction R).hvzkWith (.ofStateless impl) (legacyRel rel) (fun _ w => w)
      (fun stmt => encodeVerifierView <$> sim stmt) error := by
  intro stmt wit hw
  apply le_trans _ (h stmt wit hw)
  apply ENNReal.ofReal_le_ofReal
  have heq := honestVerifierView_embedReduction impl R stmt wit
  refine (discreteTVDist.triangle _
    (encodeVerifierView <$> _root_.Reduction.honestVerifierView impl R.prover stmt wit) _).trans ?_
  rw [discreteTVDist.eq_zero_of_evalDistEq heq, zero_add]
  exact discreteTVDist.map_le _ _ encodeVerifierView

end Interactive.Legacy
