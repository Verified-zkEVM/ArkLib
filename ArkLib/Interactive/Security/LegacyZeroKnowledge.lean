/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ArkLib Contributors
-/
module

public import ArkLib.Interactive.Security.ZeroKnowledge
public import ArkLib.Interactive.Legacy.Security
public import ArkLib.OracleReduction.InteractiveProof.ZeroKnowledge
public import ArkLib.OracleReduction.Security.ChallengePresampling

/-!
# Honest-verifier views of embedded legacy protocols

The legacy view samples the whole challenge tuple before running the prover. The tree draws
each challenge at its node. Both executions give the same law for the public transcript.
-/

@[expose] public section

namespace Interactive.Legacy

open OracleComp OracleSpec ProtocolSpec PFunctor FreeM Interaction.TwoParty.Lens
open scoped ENNReal ProbabilityTheory

variable {n : ℕ} {pSpec : ProtocolSpec n} {ι : Type} {ambient : OracleSpec ι}
  {S W T U : Type}

/-- Each challenge recorded by the prover comes from the fixed tuple. -/
private theorem fixed_transcript (P : _root_.Prover ambient S W T U pSpec)
    (stmt : S) (wit : W) (c : pSpec.Challenges) (k : Fin (n + 1))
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

/-- The legacy view with presampled challenges records the complete transcript. -/
private theorem fixed_view (impl : QueryImpl ambient ProbComp)
    (P : _root_.Prover ambient S W T U pSpec) (stmt : S) (wit : W) (c : pSpec.Challenges)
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
them gives the legacy view law. -/
private theorem presampled_view [∀ i, Fintype (pSpec.Challenge i)]
    [∀ i, Inhabited (pSpec.Challenge i)] [∀ i, SampleableType (pSpec.Challenge i)]
    (impl : QueryImpl ambient ProbComp) (P : _root_.Prover ambient S W T U pSpec)
    (stmt : S) (wit : W) :
    _root_.Reduction.honestVerifierView impl P stmt wit =ᵈ
      (fun z => ((stmt, z.1) : _root_.Reduction.IPVerifierView S pSpec)) <$>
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
  have hh := hp.map (fun z => ((stmt, z.1.1) : _root_.Reduction.IPVerifierView S pSpec))
  convert hh using 1
  · unfold _root_.Reduction.honestVerifierView
    simp only [_root_.map_bind, LawfulApplicative.map_pure]
    apply bind_congr
    intro c
    exact fixed_view impl P stmt wit c (Prod.mk stmt)
  · simp only [map_eq_bind_pure_comp, bind_assoc, Function.comp_apply, LawfulMonad.pure_bind]
    rfl

/-- Stateless ambient and challenge handlers interpret the two query slots directly. -/
private theorem stateless_experiment {κ α : Type} {chal : OracleSpec κ}
    (impl : QueryImpl ambient ProbComp) (ch : QueryImpl chal ProbComp)
    (x : OracleComp (ambient + chal) α) :
    experiment ((StatefulOracle.ofStateless impl).prod (.ofStateless ch)) (liftComp x _) =
      simulateQ (impl + ch) x := by
  rw [experiment_prod_ofStateless]
  have hl : (impl.liftTarget (StateT PUnit ProbComp)).addLift ch =
      (impl + ch).liftTarget (StateT PUnit ProbComp) := by ext (q | q) <;> rfl
  have h : StateT.run' (simulateQ ((impl.liftTarget (StateT PUnit ProbComp)).addLift ch) x)
      PUnit.unit = simulateQ (impl + ch) x := by
    rw [hl, simulateQ_liftTarget]
    exact StateT.run'_lift' _ _
  simp only [StatefulOracle.ofStateless, LawfulMonad.pure_bind]
  exact h

variable [∀ i, SampleableType (pSpec.Challenge i)]
  [∀ c, SampleableType (challengeSpec plainSig (protocol pSpec) c)]

/-- Reindexing a uniform legacy challenge preserves its law at each tree node. -/
private theorem fresh_reindex {α : Type} (world : StatefulOracle ambient)
    (x : OracleComp (ambient + challengeSpec plainSig (protocol pSpec)) α) :
    experiment (world.prod (.fresh (challengeSpec plainSig (protocol pSpec)))) (liftComp x _) =ᵈ
      experiment (world.prod (.ofStateless
        (plainChallengeImpl (pSpec := pSpec) ProtocolSpec.challengeQueryImpl)))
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
def encodeVerifierView (v : _root_.Reduction.IPVerifierView S pSpec) :
    (p : Path (protocol pSpec)) × PlainView (protocol pSpec) p :=
  let tr := (transcriptEquiv pSpec).symm v.2
  ⟨Transcript.path tr, toPlainView _ tr⟩

/-- The pre-decision view of an embedded prover, with the legacy view encoded on the tree. -/
theorem honestVerifierView_embedReduction [∀ i, Fintype (pSpec.Challenge i)]
    [∀ i, Inhabited (pSpec.Challenge i)] (impl : QueryImpl ambient ProbComp)
    (R : _root_.Reduction ambient S W T U pSpec) (stmt : S) (wit : W) :
    (embedReduction R).honestVerifierView (.ofStateless impl) stmt wit =ᵈ
      encodeVerifierView <$> _root_.Reduction.honestVerifierView impl R.prover stmt wit := by
  let s := protocol pSpec
  let p := embedProver R.prover stmt wit
  let world := StatefulOracle.ofStateless impl
  let ch := ProtocolSpec.challengeQueryImpl (pSpec := pSpec)
  let spec := ambient + challengeSpec plainSig s
  let core := Interaction.TwoParty.Lens.run s
    (p.simulate (QueryImpl.ofLift ambient (OracleComp spec)))
    (sampler plainSig s (QueryImpl.ofLift (challengeSpec plainSig s) (OracleComp spec)))
  let view (tr : Interactive.Transcript plainSig s) :=
    (⟨Transcript.path tr, toPlainView s tr⟩ : (path : Path s) × PlainView s path)
  have hl := liftComp_run_liftProver
    (QueryImpl.ofLift ambient (OracleComp spec))
    (QueryImpl.ofLift (challengeSpec plainSig s) (OracleComp spec))
    (fun _ => rfl) (fun _ => rfl) p
  change experiment (world.prod (.fresh (challengeSpec plainSig s)))
    ((fun r => view r.1) <$> Interaction.TwoParty.Lens.run s
      (p.withCoins.simulate QueryImpl.proverWithCoins)
      (sampler plainSig s QueryImpl.challengeWithCoins)) =ᵈ _
  rw [← hl, ← liftComp_map]
  change experiment (world.prod (.fresh _)) (liftComp ((fun r => view r.1) <$> core) _) =ᵈ _
  refine (fresh_reindex world _).trans ?_
  rw [experiment_challengeReindex, simulateQ_map]
  dsimp only [core]
  erw [simulateQ_challengeReindex_run p]
  let legacyRun order := runWith order s (p.simulate (liftShared ambient pSpec))
    (legacySampler pSpec (challengeOracle ambient pSpec))
  have exch : DistEqFrom world.impl ch (legacyRun .focalFirst) (legacyRun .counterpartFirst) :=
    distEqFrom_runWith world.impl ch _ _ _ fun _ =>
      (stateless_challengeOracle world.impl ch _).map _
  refine (experiment_prod_ofStateless_evalDistEq world ch ch
    (exch.map (fun r => view r.1))).trans ?_
  rw [stateless_experiment]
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

/-- Statistical HVZK transfers from the legacy prover to its embedding. Dropping the simulator's
statement field and encoding its transcript can only decrease total variation distance. -/
theorem hvzkWith_embedReduction [∀ i, Fintype (pSpec.Challenge i)]
    [∀ i, Inhabited (pSpec.Challenge i)] (impl : QueryImpl ambient ProbComp)
    (R : _root_.Reduction ambient S W T U pSpec)
    (sim : _root_.Reduction.HonestVerifierSimulator S pSpec) (rel : Set (S × W))
    (error : S → ℝ≥0∞)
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
