/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen, Yuxi Zheng, Michele Orrù
-/
module

public import ArkLib.Interactive.FiatShamir.DuplexSponge.ZeroKnowledge.FirstHybridBound
public import ArkLib.Interactive.FiatShamir.DuplexSponge.ZeroKnowledge.ReplayWarmup

/-!
# The first-hybrid bound for the full salt

Before programming starts, the honest prover may replay chooser edges while absorbing the
salt and prover messages. If the first productive squeeze reuses a chooser input during
replay, the input identifies a candidate for the entire salt. A chooser capacity forest
gives at most one candidate per old edge. A fresh execution uses the usual native capacity
monitor from that point onward.

## Main results

* `zkRealExp_tv_programmedHonestGame_le_fullSalt` bounds the first transition by
  `min 1 (Q / |U|^δ + (Q + H)² / |U|^C)`.
-/

@[expose] public section

namespace Interactive.DuplexSponge.ReplayWarmup

open OracleSpec OracleComp PermutationConditioning
open HonestTraversal AbsorbTraceProof

variable {U : Type} [SpongeUnit U] [SpongeSize U] [DecidableEq U]
  [Fintype (CanonicalSpongeState U)] [SampleableType (CanonicalSpongeState U)]
  {ι σ : Type} {aux : OracleSpec ι}

local notation "State" => CanonicalSpongeState U
local notation "History" => CapacityMonitor.History State

omit [SpongeUnit U] in
/-- Retarget the inert auxiliary state of a forward-only monitored computation. -/
private theorem forward_run_retarget_auxState
    (auxImpl : QueryImpl aux (StateT σ ProbComp)) (kind : CapacityMonitor.Kind)
    {α : Type} (oa : OracleComp (forwardPermutationOracle State) α)
    (s : σ) (h : History) (f : Bool)
    {z : α × σ × History × Bool}
    (hz : z ∈ support ((simulateQ (forwardMonitor auxImpl kind) oa).run (s, h, f))) :
    z.2.1 = s ∧ ∀ s',
      (z.1, s', z.2.2) ∈ support ((simulateQ (forwardMonitor auxImpl kind) oa).run (s', h, f)) := by
  induction oa using OracleComp.inductionOn generalizing s h f with
  | pure a =>
    simp only [simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at hz
    subst z
    simp
  | query_bind input next ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, mem_support_bind_iff] at hz
    obtain ⟨v, hv, hz⟩ := hz
    simp only [forwardMonitor, CapacityMonitor.monitor, StateT.run_mk, support_map,
      Set.mem_image] at hv
    obtain ⟨w, hw, rfl⟩ := hv
    obtain ⟨hs, htail⟩ := ih _ _ _ _ hz
    refine ⟨hs, fun s' => ?_⟩
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, mem_support_bind_iff]
    refine ⟨(w.1, s', w.2, _), ?_, htail s'⟩
    simp only [forwardMonitor, CapacityMonitor.monitor, StateT.run_mk, support_map, Set.mem_image]
    exact ⟨w, hw, rfl⟩

/-- Two consecutive absorbing computations still realize one contiguous absorbed word,
even when an auxiliary operation ran between them. -/
private theorem absorb_run_append (auxImpl : QueryImpl aux (StateT σ ProbComp))
    (origin : CanonicalDuplexSponge U) (words suffix : List U) (s s' : σ)
    (h₀ : History) (f₀ : Bool)
    {mid fin : CanonicalDuplexSponge U × σ × History × Bool}
    (hm : mid ∈ support ((simulateQ (forwardMonitor auxImpl .normal) (origin.absorb words)).run
      (s, h₀, f₀)))
    (hf : fin ∈ support ((simulateQ (forwardMonitor auxImpl .normal)
      (mid.1.absorb suffix)).run (s', mid.2.2))) :
    fin ∈ support ((simulateQ (forwardMonitor auxImpl .normal)
      (origin.absorb (words ++ suffix))).run (fin.2.1, h₀, f₀)) := by
  have hmid := (forward_run_retarget_auxState auxImpl .normal _ _ _ _ hm).2 fin.2.1
  have hfin := (forward_run_retarget_auxState auxImpl .normal _ _ _ _ hf).2 fin.2.1
  simp only [DuplexSponge.absorb_append, simulateQ_bind, StateT.run_bind, mem_support_bind_iff]
  exact ⟨(mid.1, fin.2.1, mid.2.2), hmid, hfin⟩

/-- A zero-length squeeze leaves warmup unchanged. An armed positive squeeze either
uses an old input in warmup or allows the ordinary honest traversal to continue. -/
private theorem squeeze_warmup (auxImpl : QueryImpl aux (StateT σ ProbComp))
    (trace : List (State × State)) (n : Nat) (sp : CanonicalDuplexSponge U)
    (s : σ) (h : History) (f : Bool)
    (harmed : sp.squeezePos = Fin.last (SpongeSize.R U))
    (hstatus : Status trace h f sp.state)
    {z : (Vector U n × CanonicalDuplexSponge U) × σ × History × Bool}
    (hz : z ∈ support ((simulateQ (forwardMonitor auxImpl .program) (sp.squeeze n)).run
      (s, h, f))) :
    (z.1.2 = sp ∧ z.2 = (s, h, f)) ∨
      ((∃ e ∈ h.original, e.1 = sp.state) ∧ h.original ⊆ trace ∧ h.programmed = []) ∨
      Inv (emptyHistory State) [] z.2.2.1 z.2.2.2 z.1.2 [] := by
  cases n with
  | zero =>
    simp only [DuplexSponge.squeeze, simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at hz
    subst z
    exact Or.inl ⟨rfl, rfl⟩
  | succ n =>
    exact Or.inr (armed_squeeze_replay_or_fresh auxImpl trace n sp s h f harmed hstatus hz)

end Interactive.DuplexSponge.ReplayWarmup

namespace Interactive.DuplexSponge.FullSaltBound

open OracleSpec OracleComp Interaction PFunctor FreeM
open HonestTraversal ReplayWarmup AbsorbTraceProof

variable {U : Type} [SpongeUnit U] [SpongeSize U] [DecidableEq U]
  [Fintype (CanonicalSpongeState U)] [SampleableType (CanonicalSpongeState U)]
  {ι StmtIn σ : Type} {ambient : OracleSpec ι}

local notation "State" => CanonicalSpongeState U
local notation "History" => CapacityMonitor.History State

/-- No replay error remains at the end of the tagged traversal. -/
private def Safe (h : History) (f : Bool) : Prop :=
  f = true ∨ h.programmed = [] ∨ ∃ current, HonestFreshness.Invariant h capacity current

omit [SpongeUnit U] [DecidableEq U] [Fintype (CanonicalSpongeState U)]
    [SampleableType (CanonicalSpongeState U)] in
private theorem safe_of_status (trace : List (State × State)) (h : History)
    (f : Bool) (x : State) (hs : Status trace h f x) : Safe h f := by
  rcases hs with hf | ⟨_, hn⟩ | hh
  · exact Or.inl hf
  · exact Or.inr (Or.inl hn)
  · exact Or.inr (Or.inr ⟨x, hh⟩)

omit [SpongeUnit U] [DecidableEq U] [Fintype (CanonicalSpongeState U)]
    [SampleableType (CanonicalSpongeState U)] in
private theorem safe_of_final (h : History) (f : Bool) (hf : Final (emptyHistory State) h f) :
    Safe h f := by
  rcases hf with hf | he | hw
  · exact Or.inl hf
  · exact Or.inr (Or.inl (he ▸ rfl))
  · exact Or.inr (Or.inr hw)

/-- Before the first productive squeeze, the actual tagged prover has only absorbed the salt
and some prover messages. If this completes a replay path to an old input, it certifies
a candidate for the entire salt. Otherwise the usual freshness proof governs all later calls. -/
private theorem tagged_fullSalt_candidate_or_final
    (auxImpl : QueryImpl (TaggedProver.Full ambient StmtIn U) (StateT σ ProbComp))
    (origin : CanonicalDuplexSponge U) (hOrigin : origin.absorbPos = 0)
    (h₀ : History) {δ : Nat} (salt : Vector U δ)
    (schedule : StaticProtocol) (codec : Codec schedule.toProtocol U)
    {ProverOut : Transcript plainRoles schedule.toProtocol → Type}
    (prover : Prover plainRoles (unifSpec + ambient) schedule.toProtocol ProverOut)
    (sp : CanonicalDuplexSponge U) (s : σ) (h : History) (f : Bool)
    (suffix : List U) (harmed : sp.squeezePos = Fin.last (SpongeSize.R U))
    (hstatus : Status h₀.original h f sp.state)
    (hword : (sp, s, h, f) ∈ support ((simulateQ (forwardMonitor auxImpl .normal)
      (origin.absorb (salt.toList ++ suffix))).run (s, h₀, false)))
    {z : Path schedule.toProtocol × σ × History × Bool}
    (hz : z ∈ support ((simulateQ (CapacityMonitor.monitor auxImpl capacity)
      (TaggedProver.runProverSpongeTagged (StmtIn := StmtIn) schedule codec prover sp)).run
        (s, h, f))) :
    PrefixCandidate h₀.original capacity rateList (capacity origin.state) salt ∨
      Safe z.2.2.1 z.2.2.2 := by
  induction schedule generalizing sp s h f suffix with
  | done =>
    rw [TaggedProver.runProverSpongeTagged] at hz
    obtain rfl := eq_of_mem_support_pure_run _ _ _ hz
    exact Or.inr (safe_of_status _ _ _ _ hstatus)
  | message X tail ih =>
    rw [TaggedProver.runProverSpongeTagged] at hz
    simp only [simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at hz
    obtain ⟨w, hw, hz⟩ := hz
    have hw2 := monitor_left_run auxImpl (allQueries_route_left (allQueries_liftAmbient _))
      s h f hw
    obtain ⟨⟨message, nextProver⟩, s', h', f'⟩ := w
    obtain ⟨rfl, rfl⟩ : h = h' ∧ f = f' := by simpa [eq_comm] using hw2
    split_ifs at hz with habsorb
    · simp only [simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at hz
      obtain ⟨v, hv, q, hq, hz⟩ := hz
      obtain rfl := eq_of_mem_support_pure_run _ _ _ hz
      rw [monitor_route_forward] at hv
      have hstatus' := absorb_status auxImpl h₀.original _ sp s' h f hstatus hv
      have harmed' := absorb_armed auxImpl _ sp s' h f harmed hv
      have hword' := absorb_run_append auxImpl origin (salt.toList ++ suffix) _ s s' h₀ false
        hword hv
      rw [List.append_assoc] at hword'
      exact ih _ _ _ _ _ _ _ harmed' hstatus' hword' hq
    · simp only [simulateQ_bind, StateT.run_bind, LawfulMonad.pure_bind,
        mem_support_bind_iff] at hz
      obtain ⟨q, hq, hz⟩ := hz
      obtain rfl := eq_of_mem_support_pure_run _ _ _ hz
      have hword' := (forward_run_retarget_auxState auxImpl .normal _ _ _ _ hword).2 s'
      exact ih _ _ _ _ _ _ _ harmed hstatus hword' hq
  | challenge C tail ih =>
    rw [TaggedProver.runProverSpongeTagged] at hz
    split at hz
    · obtain rfl := eq_of_mem_support_pure_run _ _ _ hz
      exact Or.inr (safe_of_status _ _ _ _ hstatus)
    · simp only [simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at hz
      obtain ⟨w, hw, hz⟩ := hz
      have hw2 := monitor_left_run auxImpl (allQueries_route_left (allQueries_liftAmbient _))
        s h f hw
      obtain ⟨continuations, s', h', f'⟩ := w
      obtain ⟨rfl, rfl⟩ : h = h' ∧ f = f' := by simpa [eq_comm] using hw2
      obtain ⟨v, hv, hz⟩ := hz
      rw [monitor_routeProgram_forward] at hv
      obtain ⟨⟨encoded, next⟩, s'', h'', f''⟩ := v
      obtain ⟨q, hq, hz⟩ := hz
      obtain rfl := eq_of_mem_support_pure_run _ _ _ hz
      rcases squeeze_warmup auxImpl h₀.original _ sp s' h f harmed hstatus hv with
        ⟨hSponge, hState⟩ | ⟨⟨edge, hedge, hinput⟩, hreplay, _⟩ | hready
      · dsimp only at hState hSponge
        injection hState with hs hh
        injection hh with hh hf
        subst s''
        subst h''
        subst f''
        subst next
        have hword' := (forward_run_retarget_auxState auxImpl .normal _ _ _ _ hword).2 s'
        exact ih _ _ _ _ _ _ _ harmed hstatus hword' hq
      · left
        refine ⟨suffix, edge.1, edge.2, hreplay hedge, ?_⟩
        have htrace := absorb_trace_of_replay auxImpl origin _ s h₀ false hword h₀.original
          hreplay
        rw [hinput]
        change AbsorbTrace h₀.original CanonicalSpongeState.capacitySegment rateList
          origin.state.capacitySegment (salt.toList ++ suffix) sp.state
        simpa only [absorbedPrefix, hOrigin, Fin.val_zero, List.take_zero,
          List.nil_append] using htrace
      · exact Or.inr (safe_of_final _ _ (tagged_from_ready auxImpl tail _ _ _ _ _ _ hready hq))


/-- The actual full-salt tagged start classifies every support outcome as a salt candidate,
a recorded capacity collision, an empty program, or a fresh program. The fixed hash capacity
may be chosen after the adversary but before drawing the honest salt. -/
theorem fromStart_fullSalt_candidate_or_safe
    (auxImpl : QueryImpl (TaggedProver.Full ambient StmtIn U) (StateT σ ProbComp))
    (schedule : StaticProtocol) (codec : Codec schedule.toProtocol U)
    {δ : Nat} (sampleSalt : OracleComp (unifSpec + ambient) (Vector U δ)) (stmt : StmtIn)
    {ProverOut : Transcript plainRoles schedule.toProtocol → Type}
    (prover : Prover plainRoles (unifSpec + ambient) schedule.toProtocol ProverOut)
    (s : σ) (h : History) (hProg : h.programmed = []) (root : Vector U (SpongeSize.C U))
    (hRoot : ∀ a ∈ support ((simulateQ (CapacityMonitor.monitor auxImpl capacity)
      (simulateQ TaggedProver.route
        (liftM (DuplexSponge.start (U := U) (C := State) stmt) :
          OracleComp (TaggedProver.Full ambient StmtIn U) _))).run (s, h, false)),
      capacity a.1.state = root)
    {z : Proof U δ schedule.toProtocol × σ × History × Bool}
    (hz : z ∈ support ((simulateQ (CapacityMonitor.monitor auxImpl capacity)
      (TaggedProver.runProverFromStartTagged schedule codec sampleSalt stmt prover)).run
        (s, h, false))) :
    PrefixCandidate h.original capacity rateList root z.1.1 ∨
      z.2.2.2 = true ∨ z.2.2.1.programmed = [] ∨
        ∃ current, HonestFreshness.Invariant z.2.2.1 capacity current := by
  simp only [TaggedProver.runProverFromStartTagged, simulateQ_bind, StateT.run_bind,
    mem_support_bind_iff] at hz
  obtain ⟨a, ha, b, hb, c, hc, d, hd, hz⟩ := hz
  have ha2 := monitor_left_run auxImpl (allQueries_route_left (allQueries_start stmt)) s h false ha
  have hroot := hRoot a ha
  have hcur := start_cursors auxImpl stmt _ ha
  obtain ⟨sp0, s0, h0, f0⟩ := a
  obtain ⟨rfl, rfl⟩ : h = h0 ∧ false = f0 := by simpa [eq_comm] using ha2
  have hb2 := monitor_left_run auxImpl (allQueries_route_left (allQueries_liftAmbient _)) s0 h
    false hb
  obtain ⟨salt, s1, h2, f2⟩ := b
  obtain ⟨rfl, rfl⟩ : h = h2 ∧ false = f2 := by simpa [eq_comm] using hb2
  obtain rfl := eq_of_mem_support_pure_run _ _ _ hz
  rw [monitor_route_forward] at hc
  have hword := (forward_run_retarget_auxState auxImpl .normal _ _ _ _ hc).2 c.2.1
  have hstatus := absorb_status auxImpl h.original _ sp0 s1 h false
    (Or.inr (Or.inl ⟨fun _ he => he, hProg⟩)) hc
  have harmed := absorb_armed auxImpl _ sp0 s1 h false hcur.2 hc
  have hh := tagged_fullSalt_candidate_or_final auxImpl sp0 hcur.1 h salt
    schedule codec prover c.1 c.2.1 c.2.2.1 c.2.2.2 [] harmed hstatus
    (by simpa only [List.append_nil] using hword) hd
  rw [← hroot]
  exact hh

end Interactive.DuplexSponge.FullSaltBound


namespace Interactive.DuplexSponge.FullSaltBound

open OracleSpec OracleComp Interaction PFunctor FreeM MeasureTheory
open HonestTraversal AbsorbTraceProof FirstHybridBound
open scoped ENNReal

local instance (α : Type) : MeasurableSpace α := ⊤

variable {U : Type} [SpongeUnit U] [SpongeSize U] [FinEnum U] [Nonempty U]
  [VCVCompatible U] [DecidableEq U]
  {ι StmtIn σ : Type} {ambient : OracleSpec ι}

local notation "State" => CanonicalSpongeState U
local notation "History" => CapacityMonitor.History State

omit [SpongeUnit U] [DecidableEq U] in
/-- The chooser forest can account for at most one fixed-length salt per old input. -/
theorem uniformSalt_candidate_le
    (trace : List (State × State)) (root : Vector U (SpongeSize.C U)) (δ Q : Nat)
    (hlen : trace.length ≤ Q) (forest : CapacityForest trace capacity rateList) :
    Pr{let salt ← uniformSalt (U := U) δ}[PrefixCandidate trace capacity rateList root salt] ≤
      (Q : ℝ≥0∞) / (Fintype.card U : ℝ≥0∞) ^ δ := by
  classical
  let candidates := Finset.univ.filter fun salt : Vector U δ =>
    PrefixCandidate trace capacity rateList root salt
  have hcard := (card_prefixCandidates_le trace capacity rateList root
    (Function.Embedding.refl (Vector U δ)) candidates forest
    (fun _ h => (Finset.mem_filter.mp h).2)).trans hlen
  rw [prEvent_eq_evalDist_of_discrete]
  change 𝒟[uniformSalt (U := U) δ] {salt | PrefixCandidate trace capacity rateList root salt} ≤ _
  rw [uniformSalt_evalDist, ProbabilityTheory.uniformOn_univ]
  have hset : {salt : Vector U δ | PrefixCandidate trace capacity rateList root salt} =
      (candidates : Set (Vector U δ)) := by
    ext salt
    simp [candidates]
  rw [hset, Measure.count_apply_finset]
  simp only [uniformSalt_card, Nat.cast_pow]
  apply ENNReal.div_le_div_right
  exact_mod_cast hcard

noncomputable local instance : SampleableType State := SampleableType.ofFintype _

/-- In the tagged honest computation the observed salt is exactly the fresh uniform draw.
Conditional on a chooser forest and fixed root, its candidate event costs at most `Q / |U|^δ`. -/
theorem tagged_fullSalt_candidate_le
    (auxImpl : QueryImpl (TaggedProver.Full ambient StmtIn U) (StateT σ ProbComp))
    {δ : Nat} (schedule : StaticProtocol) (codec : Codec schedule.toProtocol U) (stmt : StmtIn)
    {ProverOut : Transcript plainRoles schedule.toProtocol → Type}
    (prover : Prover plainRoles (unifSpec + ambient) schedule.toProtocol ProverOut) (s : σ)
    (h : History) (root : Vector U (SpongeSize.C U))
    (Q : Nat) (hlen : h.original.length ≤ Q) (forest : CapacityForest h.original capacity rateList)
    (hSalt : ∀ (st : σ × History × Bool),
      (simulateQ (CapacityMonitor.monitor auxImpl capacity)
        (simulateQ TaggedProver.route
          (liftAmbient (StmtIn := StmtIn) (U := U)
            (liftM (uniformSalt (U := U) δ) : OracleComp (unifSpec + ambient) _)))).run st =
        (fun salt => (salt, st)) <$> uniformSalt (U := U) δ) :
    Pr{let z ← (simulateQ (CapacityMonitor.monitor auxImpl capacity)
        (TaggedProver.runProverFromStartTagged schedule codec
          (liftM (uniformSalt (U := U) δ)) stmt prover)).run (s, h, false)}[
        PrefixCandidate h.original capacity rateList root z.1.1] ≤
      (Q : ℝ≥0∞) / (Fintype.card U : ℝ≥0∞) ^ δ := by
  simp only [TaggedProver.runProverFromStartTagged, simulateQ_bind, StateT.run_bind]
  refine prEvent_bind_le_of_forall_le_of_support _ _ _ fun a _ => ?_
  refine (prEvent_bind_le_of_outputs _ _
    (fun b => PrefixCandidate h.original capacity rateList root b.1) _ ?_).trans ?_
  · intro b _ y hy hq
    simp only [mem_support_bind_iff] at hy
    obtain ⟨c, -, d, -, hy⟩ := hy
    obtain rfl := HonestTraversal.eq_of_mem_support_pure_run _ _ _ hy
    exact hq
  · rw [hSalt, prEvent_map]
    exact uniformSalt_candidate_le h.original root δ Q hlen forest

end Interactive.DuplexSponge.FullSaltBound


namespace Interactive.DuplexSponge.FullSaltBound

open OracleSpec OracleComp Interaction PFunctor FreeM Oracle Interactive.NARG
open HonestTraversal AbsorbTraceProof FirstHybridBound
open scoped ENNReal

variable {ι StmtIn U Output : Type} {ambient : OracleSpec ι}
  [SpongeUnit U] [SpongeSize U] [FinEnum U] [Nonempty U]
  [VCVCompatible StmtIn] [VCVCompatible U] [DecidableEq U]

noncomputable local instance : SampleableType (CanonicalSpongeState U) :=
  SampleableType.ofFintype _

/-- **[CO25, Claims 7.6 and 7.7]** The first transition uses the entire salt. The chooser
contributes `Q² / |U|^C` for the forest, the monitored honest execution contributes
`H (2Q + H) / |U|^C`, and a replay of the initial programming input costs `Q / |U|^δ`. -/
theorem zkRealExp_tv_programmedHonestGame_le_fullSalt
    {δ : Nat} (schedule : StaticProtocol) (codec : Codec schedule.toProtocol U)
    {WitIn : StmtIn → Type} {StmtOut : PFunctor.FreeM.Path schedule.toProtocol → Type}
    {ProverOut : Transcript plainRoles schedule.toProtocol → Type}
    (R : Interactive.Reduction ambient schedule.toProtocol StmtIn WitIn StmtOut ProverOut)
    {inputRelation : PromiseRelation StmtIn}
    (witness : ∀ stmt, inputRelation.Witness stmt → WitIn stmt)
    (adv : ZKDistinguisher (ambient + duplexSpongeOracle StmtIn U) inputRelation
      (Proof U δ schedule.toProtocol) Output)
    (world : StatefulOracle unifSpec ambient) (Q H : Nat)
    (hQ : adv.choose.IsQueryBoundP
      (fun q => publicPermutationQuery (ambient := ambient) (StmtIn := StmtIn) (U := U) q = true) Q)
    (hH : ∀ stmt wit, (TaggedProver.runProverFromStartTagged schedule codec
      (liftM (uniformSalt (U := U) δ)) stmt (R.prover stmt wit)).IsQueryBoundP
        (fun q => q.isRight = true) H) :
    discreteTVDist
      (zkRealExp (Reduction.duplexSpongeFiatShamir schedule R codec δ (liftM (uniformSalt δ)))
        (idealWorldWith world).toStatefulOracle witness adv)
      (FirstHybrid.programmedHonestGame schedule codec (liftM (uniformSalt δ)) R witness adv
        world) ≤
      min 1 ((Q : ℝ) / (Fintype.card U : ℝ) ^ δ +
        ((Q + H : Nat) : ℝ) ^ 2 / (Fintype.card U : ℝ) ^ SpongeSize.C U) := by
  let sampleSalt := (liftM (uniformSalt (U := U) δ) : OracleComp (unifSpec + ambient) _)
  let bad := fun st : LazyTable.State (CanonicalSpongeState U) =>
    ¬ CapacityForest st.1.edges capacity rateList
  let d := Fintype.card U ^ SpongeSize.C U
  let ε := (Q : ℝ≥0∞) / (Fintype.card U : ℝ≥0∞) ^ δ
  have hd : d ≠ 0 := pow_ne_zero _ Fintype.card_ne_zero
  have hSalt : ε ≠ ⊤ := ENNReal.div_ne_top (ENNReal.natCast_ne_top _) (by simp)
  have hFinite := firstHopLoss_fin Q H d ε hd hSalt
  have hTv := zkRealExp_tv_programmedHonestGame_le_of_chooser schedule codec sampleSalt
    R witness adv world bad (by simpa only [d, Nat.cast_pow] using hFinite)
    (fun s hash => lazyChooser_forestFailure_le world hash adv.choose Q hQ s)
    (fun s hash c hc hGood => by
      obtain ⟨hprog, hlen⟩ := chooser_state world hash adv.choose Q hQ s hc
      have hforest : CapacityForest c.2.1.edges capacity rateList := Classical.not_not.mp hGood
      obtain ⟨⟨⟨⟨stmt, wit⟩, a⟩, s1⟩, st⟩ := c
      let h := CapacityMonitor.toHistory st.1 st.2
      let aux := FixedWorld.fixedWorldHandler world hash (Equiv.refl (CanonicalSpongeState U))
      let prover := R.prover stmt (witness stmt wit)
      have hMass := tagged_fullSalt_candidate_le (δ := δ) aux schedule codec stmt prover s1 h
        (hash stmt) Q hlen hforest (fun start => coins_run aux (fun _ _ => rfl)
          (uniformSalt (U := U) δ) start)
      exact lazyHonest_bad_le_of_candidate world hash schedule codec sampleSalt stmt prover Q H
        (hH _ _) s1 st hprog hlen
        (fun proof => PrefixCandidate h.original capacity rateList (hash stmt) proof.1) ε hMass
        (fun z hz => fromStart_fullSalt_candidate_or_safe aux schedule codec sampleSalt stmt
          prover s1 h hprog (hash stmt) (monitoredStart_rootCapacity world hash stmt s1 h) hz))
  rw [← show (d : ℝ≥0∞) = (Fintype.card U : ℝ≥0∞) ^ SpongeSize.C U by exact Nat.cast_pow _ _] at hTv
  rw [firstHopLoss_real Q H d ε hd hSalt] at hTv
  simpa only [ε, d, ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_pow,
    Nat.cast_pow] using hTv

end Interactive.DuplexSponge.FullSaltBound
