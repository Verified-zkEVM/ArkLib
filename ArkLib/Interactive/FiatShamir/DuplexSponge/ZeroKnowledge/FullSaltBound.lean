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

## References

* [Chiesa, A. and Orrù, M., *A Fiat–Shamir Transformation From Duplex Sponges*][CO25],
  Claims 7.6 and 7.7.
-/

@[expose] public section

namespace Interactive.DuplexSponge.FullSaltBound

open OracleSpec OracleComp Interaction PFunctor FreeM
open HonestTraversal ReplayWarmup AbsorbTraceProof

variable {U : Type} [SpongeUnit U] [SpongeSize U] [DecidableEq U]
  [Fintype (CanonicalSpongeState U)] [SampleableType (CanonicalSpongeState U)]
  {ι StmtIn σ : Type} {ambient : OracleSpec ι}

local notation "State" => CanonicalSpongeState U
local notation "History" => CapacityMonitor.History State

/-- The actual full-salt tagged start classifies every support outcome as a salt candidate,
a recorded capacity collision, an empty program, or a fresh program. The fixed hash capacity
may be chosen after the adversary but before drawing the honest salt. -/
theorem fromStart_fullSalt_candidate_or_safe
    (auxImpl : QueryImpl (TaggedProver.Full ambient StmtIn U) (StateT σ ProbComp))
    {protocol : ProtocolSpec} {Out : Type} (codec : Codec protocol U)
    {δ : Nat} (sampleSalt : OracleComp (unifSpec + ambient) (Vector U δ)) (stmt : StmtIn)
    (prover : ProverStrategy (unifSpec + ambient) protocol (fun _ => Out))
    (s : σ) (h : History) (hProg : h.programmed = []) (root : Vector U (SpongeSize.C U))
    (hRoot : ∀ a ∈ support ((simulateQ (CapacityMonitor.monitor auxImpl capacity)
      (simulateQ TaggedProver.route
        (liftM (DuplexSponge.start (U := U) (C := State) stmt) :
          OracleComp (TaggedProver.Full ambient StmtIn U) _))).run (s, h, false)),
      capacity a.1.state = root)
    {z : (Proof U δ protocol × Out) × σ × History × Bool}
    (hz : z ∈ support ((simulateQ (CapacityMonitor.monitor auxImpl capacity)
      (TaggedProver.runProverFromStartTagged codec sampleSalt stmt prover)).run
        (s, h, false))) :
    PrefixCandidate h.original capacity rateList root z.1.1.1 ∨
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
  obtain ⟨⟨path, out⟩, sf, hf, ff⟩ := d
  obtain rfl := eq_of_mem_support_pure_run _ _ _ hz
  rw [monitor_route_forward] at hc
  have hword := (forward_run_retarget_auxState auxImpl .normal _ _ _ _ hc).2 c.2.1
  have hstatus := absorb_status auxImpl h.original _ sp0 s1 h false
    (Or.inr (Or.inl ⟨fun _ he => he, hProg⟩)) hc
  have harmed := absorb_armed auxImpl _ sp0 s1 h false hcur.2 hc
  have hh := tagged_prefixCandidate_or_safe auxImpl sp0 hcur.1 h salt
    protocol codec prover c.1 c.2.1 c.2.2.1 c.2.2.2 [] harmed hstatus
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
    {δ : Nat} {protocol : ProtocolSpec} {Out : Type} (codec : Codec protocol U) (stmt : StmtIn)
    (prover : ProverStrategy (unifSpec + ambient) protocol (fun _ => Out)) (s : σ)
    (h : History) (root : Vector U (SpongeSize.C U))
    (Q : Nat) (hlen : h.original.length ≤ Q) (forest : CapacityForest h.original capacity rateList)
    (hSalt : ∀ (st : σ × History × Bool),
      (simulateQ (CapacityMonitor.monitor auxImpl capacity)
        (simulateQ TaggedProver.route
          (liftAmbient (StmtIn := StmtIn) (U := U)
            (liftM (uniformSalt (U := U) δ) : OracleComp (unifSpec + ambient) _)))).run st =
        (fun salt => (salt, st)) <$> uniformSalt (U := U) δ) :
    Pr{let z ← (simulateQ (CapacityMonitor.monitor auxImpl capacity)
        (TaggedProver.runProverFromStartTagged codec
          (liftM (uniformSalt (U := U) δ)) stmt prover)).run (s, h, false)}[
        PrefixCandidate h.original capacity rateList root z.1.1.1] ≤
      (Q : ℝ≥0∞) / (Fintype.card U : ℝ≥0∞) ^ δ := by
  simp only [TaggedProver.runProverFromStartTagged, simulateQ_bind, StateT.run_bind]
  refine prEvent_bind_le_of_forall_le_of_support _ _ _ fun a _ => ?_
  refine (prEvent_bind_le_of_outputs _ _
    (fun b => PrefixCandidate h.original capacity rateList root b.1) _ ?_).trans ?_
  · intro b _ y hy hq
    simp only [mem_support_bind_iff] at hy
    obtain ⟨c, -, d, -, hy⟩ := hy
    obtain ⟨⟨path, out⟩, sf, hf, ff⟩ := d
    obtain rfl := HonestTraversal.eq_of_mem_support_pure_run _ _ _ hy
    exact hq
  · rw [hSalt, prEvent_map]
    exact uniformSalt_candidate_le h.original root δ Q hlen forest

end Interactive.DuplexSponge.FullSaltBound


namespace Interactive.DuplexSponge.FullSaltBound

open OracleSpec OracleComp Interaction PFunctor FreeM Interactive.NARG
open HonestTraversal AbsorbTraceProof FirstHybridBound
open scoped ENNReal

variable {ι StmtIn U Output : Type} {ambient : OracleSpec ι}
  [SpongeUnit U] [SpongeSize U] [FinEnum U] [Nonempty U]
  [VCVCompatible StmtIn] [VCVCompatible U] [DecidableEq U]

noncomputable local instance : SampleableType (CanonicalSpongeState U) :=
  SampleableType.ofFintype _

/-- The first transition uses the entire salt. The chooser
contributes `Q² / |U|^C` for the forest, the monitored honest execution contributes
`H (2Q + H) / |U|^C`, and a replay of the initial programming input costs `Q / |U|^δ`. -/
theorem zkRealExp_tv_programmedHonestGame_le_fullSalt
    {δ : Nat} {protocol : ProtocolSpec} (codec : Codec protocol U)
    {WitIn StmtOut WitOut : Type}
    (R : Interactive.Reduction ambient protocol StmtIn WitIn StmtOut WitOut)
    {inputRelation : Set (StmtIn × WitIn)}
    (adv : ZKDistinguisher (ambient + duplexSpongeOracle StmtIn U) inputRelation
      (Proof U δ protocol) Output)
    (world : StatefulOracle unifSpec ambient) (Q H : Nat)
    (hQ : adv.choose.IsQueryBoundP
      (fun q => publicPermutationQuery (ambient := ambient) (StmtIn := StmtIn) (U := U) q = true) Q)
    (hH : ∀ stmt wit, (TaggedProver.runProverFromStartTagged codec
      (liftM (uniformSalt (U := U) δ)) stmt (R.prover stmt wit)).IsQueryBoundP
        (fun q => q.isRight = true) H) :
    discreteTVDist
      (zkRealExp (Reduction.duplexSpongeFiatShamir R codec δ (liftM (uniformSalt δ)))
        (idealWorldWith world).toStatefulOracle adv)
      (FirstHybrid.programmedHonestGame protocol codec (liftM (uniformSalt δ)) R adv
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
  have hTv := zkRealExp_tv_programmedHonestGame_le_of_chooser protocol codec sampleSalt
    R adv world bad (by simpa only [d, Nat.cast_pow] using hFinite)
    (fun s hash => lazyChooser_forestFailure_le world hash adv.choose Q hQ s)
    (fun s hash c hc hGood => by
      obtain ⟨hprog, hlen⟩ := chooser_state world hash adv.choose Q hQ s hc
      have hforest : CapacityForest c.2.1.edges capacity rateList := Classical.not_not.mp hGood
      obtain ⟨⟨⟨input, _⟩, s1⟩, st⟩ := c
      let stmt := input.val.1
      let h := CapacityMonitor.toHistory st.1 st.2
      let aux := FixedWorld.fixedWorldHandler world hash (Equiv.refl (CanonicalSpongeState U))
      let prover := R.prover stmt input.val.2
      have hMass := tagged_fullSalt_candidate_le (δ := δ) aux codec stmt prover s1 h
        (hash stmt) Q hlen hforest (fun start => coins_run aux (fun _ _ => rfl)
          (uniformSalt (U := U) δ) start)
      exact lazyHonest_bad_le_of_candidate world hash codec sampleSalt stmt prover Q H
        (hH _ _) s1 st hprog hlen
        (fun proof => PrefixCandidate h.original capacity rateList (hash stmt) proof.1) ε hMass
        (fun z hz => fromStart_fullSalt_candidate_or_safe aux codec sampleSalt stmt
          prover s1 h hprog (hash stmt) (monitoredStart_rootCapacity world hash stmt s1 h) hz))
  rw [← show (d : ℝ≥0∞) = (Fintype.card U : ℝ≥0∞) ^ SpongeSize.C U by exact Nat.cast_pow _ _] at hTv
  rw [firstHopLoss_real Q H d ε hd hSalt] at hTv
  simpa only [ε, d, ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_pow,
    Nat.cast_pow] using hTv

end Interactive.DuplexSponge.FullSaltBound
