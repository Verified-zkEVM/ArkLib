/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen, Yuxi Zheng, Michele Orrù
-/
module

public import ArkLib.Interactive.FiatShamir.DuplexSponge.ZeroKnowledge.Defs
public import ArkLib.Interactive.FiatShamir.DuplexSponge.ZeroKnowledge.FirstHybrid
public import ArkLib.Interactive.FiatShamir.DuplexSponge.ZeroKnowledge.HonestTraversal
public import ArkLib.Interactive.FiatShamir.DuplexSponge.ZeroKnowledge.MonitoredHonestPhase
public import ArkLib.Interactive.FiatShamir.DuplexSponge.ZeroKnowledge.LazyTable

/-!
# The bad-table bound of the first hybrid

First-block salt guessing and the bound on the bad-table probability of the first hybrid:
`Q / |U|^(min δ R) + H (2Q + H) / |U|^C`.

This bound addresses two gaps in [CO25, Claims 7.6–7.7]:
* The printed collision term `(t_p + t_p⁻¹) · L_V / |Σ|^{r+c}` in Claim 7.6 vanishes when the
  adversary makes `Q = 0` permutation queries, which is false: with `R = C = 1` over bits there
  are only two states with rate bit `0`, so three consecutive `0` rate bits force the permutation
  orbit into a cycle on those two states and the fourth rate bit cannot be `1` (probability `0` vs
  `1/16` under independent programmed blocks). The term `H (2Q + H) / |U|^C` remains positive for
  `H > 0`.
* In Claim 7.7, Case 2, the paper bounds multi-block salt guessing as if each chooser query had to
  match the entire salt and omits capacity collisions (under which one query can complete several
  salt chains). Bounding only the first rate block avoids that chooser collision term and yields
  the first-block salt term `Q / |U|^(min δ R)`.

## References

* [Chiesa, A. and Orrù, M., *A Fiat–Shamir Transformation From Duplex Sponges*][CO25]
-/

@[expose] public section

/-!
## First-block salt entropy

An adaptive public prefix makes at most one first-block salt guess per permutation call.
Bounding only the salt symbols absorbed into the first rate block yields the exponent
`min δ (SpongeSize.R U)`.
-/

namespace Interactive.DuplexSponge.FirstHybridBound

open OracleComp OracleSpec MeasureTheory Interaction
open scoped ENNReal

local instance (α : Type) : MeasurableSpace α := ⊤

variable {U : Type} [SpongeUnit U] [SpongeSize U] [FinEnum U] [Nonempty U]
  [VCVCompatible U] [DecidableEq U]

omit [SpongeUnit U] [SpongeSize U] [DecidableEq U] in
/-- A fixed list of at most `budget` prefixes catches a uniformly sampled salt with
probability at most `budget / |U|^k`. -/
private theorem uniformSalt_prefix_guess_le (δ k budget : Nat) (hk : k ≤ δ)
    (guesses : Finset (List U)) (hguesses : guesses.card ≤ budget) :
    Pr{let salt ← uniformSalt (U := U) δ}[salt.toList.take k ∈ guesses] ≤
      (budget : ℝ≥0∞) / (Fintype.card U : ℝ≥0∞) ^ k := by
  classical
  let E := {salt : Vector U δ // salt.toList.take k ∈ guesses}
  let f : E → (↑guesses × Vector U (δ - k)) :=
    fun salt => (⟨salt.1.toList.take k, salt.2⟩, salt.1.drop k)
  have hf : Function.Injective f := by
    intro a b hab
    have hp : a.1.toList.take k = b.1.toList.take k :=
      congrArg (fun z => z.1.val) hab
    have hd : a.1.toList.drop k = b.1.toList.drop k := by
      have hh := congrArg (fun z => z.2.toList) hab
      simpa only [f, Vector.toList_drop] using hh
    apply Subtype.ext
    apply Vector.toList_inj.mp
    rw [← List.take_append_drop k a.1.toList, ← List.take_append_drop k b.1.toList,
      hp, hd]
  have hcard : Fintype.card E ≤ budget * Fintype.card U ^ (δ - k) := by
    have hh := Fintype.card_le_of_injective f hf
    simp only [Fintype.card_prod, Fintype.card_coe, uniformSalt_card] at hh
    exact hh.trans (Nat.mul_le_mul_right _ hguesses)
  have hsplit : δ = k + (δ - k) := by omega
  have hn : (Fintype.card U : ℝ≥0∞) ^ (δ-k) ≠ 0 := by simp
  have ht : (Fintype.card U : ℝ≥0∞) ^ (δ-k) ≠ ⊤ := by simp
  rw [prEvent_eq_evalDist_of_discrete]
  change 𝒟[uniformSalt (U := U) δ]
    {salt : Vector U δ | salt.toList.take k ∈ guesses} ≤ _
  rw [uniformSalt_evalDist]
  rw [ProbabilityTheory.uniformOn_univ]
  have hset : {salt : Vector U δ | salt.toList.take k ∈ guesses} =
      (Finset.univ.filter fun salt : Vector U δ => salt.toList.take k ∈ guesses : Finset _) := by
    ext salt
    simp
  rw [hset, Measure.count_apply_finset]
  simp only [← Fintype.card_subtype, uniformSalt_card, Nat.cast_pow]
  calc
    _ ≤ ((budget * Fintype.card U ^ (δ-k) : Nat) : ℝ≥0∞) /
        (Fintype.card U : ℝ≥0∞) ^ δ := ENNReal.div_le_div_right (by exact_mod_cast hcard) _
    _ = (budget : ℝ≥0∞) / (Fintype.card U : ℝ≥0∞) ^ k := by
      have hp : (Fintype.card U : ℝ≥0∞) ^ δ =
          (Fintype.card U : ℝ≥0∞) ^ k * (Fintype.card U : ℝ≥0∞) ^ (δ-k) := by
        rw [← pow_add, ← hsplit]
      rw [Nat.cast_mul, Nat.cast_pow, hp]
      exact ENNReal.mul_div_mul_right _ _ hn ht

end Interactive.DuplexSponge.FirstHybridBound

/-!
## The bad-table bound of the first hybrid

The first hybrid charges the probability that its dual table is bad. With a uniform salt, a
chooser with at most `Q` public permutation calls, and an honest prover with at most `H`
permutation calls, that probability is at most
`Q / |U|^(min δ R) + H (2Q + H) / |U|^C`: the honest phase either repeats a chooser input in its
first salt block, or hits an exposed capacity, or leaves a good table.
-/

namespace Interactive.DuplexSponge.FirstHybridBound

open Interaction OracleComp OracleSpec Interactive.NARG PermutationProgramming
open scoped ENNReal

section Generic

/-- Erasing the query log of a stateful run recovers the unlogged run. -/
private theorem run_withQueryLog_erase {κ σ α : Type} {spec : OracleSpec κ}
    (impl : QueryImpl spec (StateT σ ProbComp)) (oa : OracleComp spec α) (st : σ) :
    (fun z => (z.1.1, z.2)) <$> (simulateQ impl oa.withQueryLog).run st =
      (simulateQ impl oa).run st := by
  induction oa using OracleComp.inductionOn generalizing st with
  | pure a => simp
  | query_bind q next ih =>
      simp only [withQueryLog_bind, withQueryLog_query, simulateQ_bind, simulateQ_map,
        simulateQ_spec_query, StateT.run_bind, StateT.run_map, _root_.map_bind, bind_assoc,
        LawfulMonad.pure_bind, Functor.map_map]
      exact bind_congr fun p => ih p.1 p.2

/-- An event of a continuation whose outputs certify an event of the draw is bounded by the
probability of that draw event. -/
private theorem prEvent_bind_le_of_outputs {α β : Type} (mx : ProbComp α) (g : α → ProbComp β)
    (p : α → Prop) (q : β → Prop) (h : ∀ x ∈ support mx, ∀ y ∈ support (g x), q y → p x) :
    Pr{let y ← mx >>= g}[q y] ≤ Pr{let x ← mx}[p x] := by
  calc
    _ ≤ Pr{let y ← mx >>= pure}[p y] := by
        refine prEvent_bind_mono_of_forall_le_of_support mx g pure q p fun x hx => ?_
        by_cases hp : p x
        · exact (prEvent_le_one _).trans (by simp [hp])
        · rw [prEvent_eq_zero_of_forall_mem_support _ _
            fun y hy hq => hp (h x hx y hy hq)]
          exact zero_le
    _ = _ := by rw [bind_pure]

/-- A mapped single call is within a counted budget whenever a counted call has budget left. -/
private theorem isQueryBoundP_map_query {κ β : Type} {spec : OracleSpec κ} {p : κ → Prop}
    [DecidablePred p] {t : κ} {n : ℕ} (f : spec.Range t → β) (h : p t → 0 < n) :
    (f <$> (liftM (spec.query t) : OracleComp spec _)).IsQueryBoundP p n :=
  (isQueryBound_map_iff _ _ _ _ _).mpr ((isQueryBoundP_query_iff p t n).mpr h)

/-- A mapped single call satisfies a call predicate that its call satisfies. -/
private theorem allQueriesSatisfy_map_query {κ β : Type} {spec : OracleSpec κ} {P : κ → Prop}
    {t : κ} (f : spec.Range t → β) (h : P t) :
    AllQueriesSatisfy (f <$> (liftM (spec.query t) : OracleComp spec _)) P :=
  (allQueriesSatisfy_map_iff _ _ _).mpr ((allQueriesSatisfy_query_iff _ _).mpr h)

/-- Calls to the lazy bidirectional permutation of the generic source. -/
def lazyCall {κ S : Type} : κ ⊕ ((S ⊕ S) ⊕ S) → Bool
  | .inr (.inl _) => true
  | _ => false

/-- Calls to the programming slot of the generic source. -/
def programCall {κ S : Type} : κ ⊕ ((S ⊕ S) ⊕ S) → Bool
  | .inr (.inr _) => true
  | _ => false

end Generic

section Bound

variable {ι StmtIn U Output : Type} {ambient : OracleSpec ι}
  [SpongeUnit U] [SpongeSize U] [FinEnum U] [Nonempty U]
  [VCVCompatible StmtIn] [VCVCompatible U] [DecidableEq U]

noncomputable local instance : SampleableType (CanonicalSpongeState U) :=
  SampleableType.ofFintype _

omit [SpongeUnit U] [FinEnum U] [VCVCompatible StmtIn] in
/-- Private coins of a lifted source computation pass through the monitor unchanged. -/
private theorem coins_run {σ α : Type}
    (auxImpl : QueryImpl (TaggedProver.Full ambient StmtIn U) (StateT σ ProbComp))
    (hcoin : ∀ n s, (auxImpl (.inl n)).run s =
      (fun r => (r, s)) <$> (query (spec := unifSpec) n : ProbComp _))
    (oa : ProbComp α) (st : σ × CapacityMonitor.History (CanonicalSpongeState U) × Bool) :
    (simulateQ (CapacityMonitor.monitor auxImpl HonestTraversal.capacity)
      (simulateQ TaggedProver.route
        (liftAmbient (StmtIn := StmtIn) (U := U)
          (liftM oa : OracleComp (unifSpec + ambient) α)))).run st =
      (fun a => (a, st)) <$> oa := by
  induction oa using OracleComp.inductionOn generalizing st with
  | pure a => simp [liftAmbient]
  | query_bind n k ih =>
      obtain ⟨s, h, f⟩ := st
      simp only [liftAmbient] at ih
      simp only [liftM_bind, liftAmbient, simulateQ_bind, StateT.run_bind, _root_.map_bind, ih]
      have hq : (liftM (liftM (OracleSpec.query (spec := unifSpec) n) : ProbComp _) :
          OracleComp (unifSpec + ambient) _) = liftM (OracleSpec.query
            (spec := unifSpec + ambient) (.inl n)) := rfl
      rw [hq]
      simp [TaggedProver.route, CapacityMonitor.monitor, hcoin]

/-- A history without programmed edges has a good dual table. -/
private theorem good_of_programmed_nil {S : Type} (h : CapacityMonitor.History S)
    (hp : h.programmed = []) : KilledMass.Good (EagerTable.tables h) := by
  refine ⟨?_, ⟨?_, ?_, ?_, ?_⟩⟩
  · obtain ⟨p⟩ := h.compatible
    exact ⟨⟨p.1, fun e he => p.2 e (by simpa [EagerTable.tables] using he)⟩⟩
  · simp [EagerTable.tables, hp]
  · simp [EagerTable.tables, hp]
  · intro edge he
    simp [EagerTable.tables, hp] at he
  · intro edge he
    simp [EagerTable.tables, hp] at he

omit [SpongeUnit U] [FinEnum U] [VCVCompatible StmtIn] in
/-- After a chooser with at most `Q` public permutation calls, the lazy history has no
programmed edges and at most `Q` original edges. -/
private theorem chooser_state (world : StatefulOracle unifSpec ambient)
    (hash : QueryImpl (StmtIn →ₒ Vector U (SpongeSize.C U)) Id) {α : Type}
    (choose : OracleComp (TaggedProver.Full ambient StmtIn U) α) (Q : Nat)
    (hQ : choose.IsQueryBoundP
      (fun q => publicPermutationQuery (ambient := ambient) (StmtIn := StmtIn) (U := U) q = true)
      Q)
    (s : world.State)
    {z : (α × world.State) × LazyTable.State (CanonicalSpongeState U)}
    (hz : z ∈ support
      ((simulateQ (LazyTable.logImpl (FixedWorld.auxImpl world))
        ((simulateQ (FixedWorld.route hash)
          (simulateQ ProgrammingRoute.routePublic choose)).run s)).run
            (PermutationTrace.emptyTrace, []))) :
    z.2.2 = [] ∧ z.2.1.edges.length ≤ Q := by
  have hroute : (simulateQ ProgrammingRoute.routePublic choose).IsQueryBoundP
      (fun t => lazyCall t = true) Q := by
    refine hQ.simulateQ_of_step (fun t ht => ?_) (fun t ht => ?_)
    · rcases t with q | q | q | q | q
      iterate 3 exact absurd ht Bool.false_ne_true
      all_goals exact (isQueryBoundP_query_iff _ _ _).mpr fun _ => Nat.one_pos
    · rcases t with q | q | q | q | q
      iterate 3 exact (isQueryBoundP_query_iff _ _ _).mpr fun h => absurd h Bool.false_ne_true
      all_goals exact absurd rfl ht
  have hstate : ((simulateQ (FixedWorld.route hash)
      (simulateQ ProgrammingRoute.routePublic choose)).run s).IsQueryBoundP
      (fun t => lazyCall t = true) Q := by
    refine hroute.simulateQ_run_of_step (fun t ht s => ?_) (fun t ht s => ?_) s
    · rcases t with (q | q | q) | (q | q) | q
      iterate 3 exact absurd ht Bool.false_ne_true
      iterate 2 exact isQueryBoundP_map_query _ fun _ => Nat.one_pos
      exact absurd ht Bool.false_ne_true
    · rcases t with (q | q | q) | (q | q) | q
      · exact isQueryBoundP_map_query _ fun h => absurd h Bool.false_ne_true
      · exact (isQueryBoundP_query_iff _ _ _).mpr fun h => absurd h Bool.false_ne_true
      · exact isQueryBoundP_pure _ _ _
      iterate 2 exact absurd rfl ht
      exact isQueryBoundP_map_query _ fun h => absurd h Bool.false_ne_true
  have hprog : AllQueriesSatisfy ((simulateQ (FixedWorld.route hash)
      (simulateQ ProgrammingRoute.routePublic choose)).run s)
      (fun t => programCall t = false) := by
    refine ((allQueriesSatisfy_of_forall (P := fun _ => True) (fun _ => trivial)
      choose).simulateQ (Q := fun t => programCall t = false) ?_).simulateQ_run ?_ s
    · intro t _
      rcases t with q | q | q | q | q <;> exact (allQueriesSatisfy_query_iff _ _).mpr rfl
    · intro t ht s
      rcases t with (q | q | q) | (q | q) | q
      · exact allQueriesSatisfy_map_query _ rfl
      · exact (allQueriesSatisfy_query_iff _ _).mpr rfl
      · exact allQueriesSatisfy_pure _ _
      iterate 2 exact allQueriesSatisfy_map_query _ rfl
      exact Bool.noConfusion ht
  constructor
  · refine hprog.holds_of_mem_support_run_simulateQ (fun st => st.2 = [])
      (fun t ht st hst w hw => ?_) rfl hz
    obtain ⟨tr, pg⟩ := st
    rcases t with q | q | q
    · simp only [LazyTable.logImpl, StateT.run_mk, support_map,
        Set.mem_image] at hw
      obtain ⟨_, _, rfl⟩ := hw
      exact hst
    · simp only [LazyTable.logImpl, StateT.run_mk, support_map,
        Set.mem_image] at hw
      obtain ⟨_, _, rfl⟩ := hw
      exact hst
    · simp [programCall] at ht
  · have hcost := hstate.cost_le_of_mem_support_run_simulateQ
      (impl := LazyTable.logImpl (FixedWorld.auxImpl world))
      (fun st => st.1.edges.length) (fun t ht st w hw => ?_) (fun t ht st w hw => ?_) _ z hz
    · simpa [PermutationTrace.emptyTrace] using hcost
    · obtain ⟨tr, pg⟩ := st
      rcases t with q | q | q
      · simp [lazyCall] at ht
      · simp only [LazyTable.logImpl, StateT.run_mk, support_map,
          Set.mem_image, PermutationTrace.lazyImpl] at hw
        obtain ⟨_, ⟨p, _, rfl⟩, rfl⟩ := hw
        simp [RandomPermutation.record]
      · simp [lazyCall] at ht
    · obtain ⟨tr, pg⟩ := st
      rcases t with q | q | q
      · simp only [LazyTable.logImpl, StateT.run_mk, support_map,
          Set.mem_image] at hw
        obtain ⟨_, _, rfl⟩ := hw
        exact le_rfl
      · simp [lazyCall] at ht
      · simp only [LazyTable.logImpl, StateT.run_mk, support_map,
          Set.mem_image] at hw
        obtain ⟨_, _, rfl⟩ := hw
        exact le_rfl

omit [VCVCompatible StmtIn] in
/-- From any monitor state, the uniform salt of the honest phase has its first block among at
most `budget` fixed guesses with probability at most `budget / |U|^(min δ R)`. -/
private theorem salt_hit_le {σ : Type}
    (auxImpl : QueryImpl (TaggedProver.Full ambient StmtIn U) (StateT σ ProbComp))
    (hcoin : ∀ n s, (auxImpl (.inl n)).run s =
      (fun r => (r, s)) <$> (query (spec := unifSpec) n : ProbComp _))
    {δ : Nat} (protocol : ProtocolSpec) (codec : Codec protocol U) (stmt : StmtIn)
    {Out : Type}
    (prover : ProverStrategy (unifSpec + ambient) protocol (fun _ => Out)) (s : σ)
    (h : CapacityMonitor.History (CanonicalSpongeState U)) (guesses : Finset (List U))
    (budget : Nat) (hcard : guesses.card ≤ budget) :
    Pr{let z ← (simulateQ (CapacityMonitor.monitor auxImpl HonestTraversal.capacity)
        (TaggedProver.runProverFromStartTagged codec
          (liftM (uniformSalt (U := U) δ)) stmt prover)).run (s, h, false)}[
        z.1.1.1.toList.take (min δ (SpongeSize.R U)) ∈ guesses] ≤
      (budget : ℝ≥0∞) / (Fintype.card U : ℝ≥0∞) ^ (min δ (SpongeSize.R U)) := by
  simp only [TaggedProver.runProverFromStartTagged, simulateQ_bind, StateT.run_bind]
  refine prEvent_bind_le_of_forall_le_of_support _ _ _ fun a _ => ?_
  refine (prEvent_bind_le_of_outputs _ _
    (fun b => b.1.toList.take (min δ (SpongeSize.R U)) ∈ guesses) _ ?_).trans ?_
  · intro b _ y hy hq
    simp only [mem_support_bind_iff] at hy
    obtain ⟨c, -, d, -, hy⟩ := hy
    obtain rfl := HonestTraversal.eq_of_mem_support_pure_run _ _ _ hy
    exact hq
  · rw [coins_run auxImpl hcoin, prEvent_map]
    exact uniformSalt_prefix_guess_le δ _ budget (Nat.min_le_left _ _) guesses hcard

/-- The honest phase after a chooser history with at most `Q` original and no programmed
edges leaves a bad table with probability at most the salt and capacity terms. -/
private theorem prover_bad_le (world : StatefulOracle unifSpec ambient)
    (hash : QueryImpl (StmtIn →ₒ Vector U (SpongeSize.C U)) Id) {δ : Nat}
    (protocol : ProtocolSpec) (codec : Codec protocol U) (stmt : StmtIn)
    {Out : Type}
    (prover : ProverStrategy (unifSpec + ambient) protocol (fun _ => Out))
    (Q H : Nat)
    (hH : (TaggedProver.runProverFromStartTagged codec
      (liftM (uniformSalt (U := U) δ)) stmt prover).IsQueryBoundP
        (fun q => q.isRight = true) H)
    (s : world.State) (st : LazyTable.State (CanonicalSpongeState U))
    (hprog : st.2 = []) (hlen : st.1.edges.length ≤ Q) :
    Pr{let z ← (simulateQ (LazyTable.logImpl (FixedWorld.auxImpl world))
        ((simulateQ (FixedWorld.route hash)
          (simulateQ ProgrammingRoute.route
            (TaggedProver.runProverFromStartTagged codec
              (liftM (uniformSalt (U := U) δ)) stmt prover))).run s)).run st}[
        ¬KilledMass.Good (EagerTable.tables
          (CapacityMonitor.toHistory z.2.1 z.2.2))] ≤
      (Q : ℝ≥0∞) / (Fintype.card U : ℝ≥0∞) ^ (min δ (SpongeSize.R U)) +
        ((H * (2 * Q + H) : ℕ) : ℝ≥0∞) / (Fintype.card U : ℝ≥0∞) ^ (SpongeSize.C U) := by
  let T := TaggedProver.runProverFromStartTagged codec
    (liftM (uniformSalt (U := U) δ)) stmt prover
  let auxH := FixedWorld.fixedWorldHandler world hash (Equiv.refl (CanonicalSpongeState U))
  let h1 := CapacityMonitor.toHistory st.1 st.2
  let k := min δ (SpongeSize.R U)
  let guesses : Finset (List U) := (h1.original.map fun e => e.1.toList.take k).toFinset
  have hcard : guesses.card ≤ Q :=
    (List.toFinset_card_le _).trans (by simpa [h1, CapacityMonitor.toHistory] using hlen)
  have hrel := MonitoredHonestPhase.lazy_eq_handler world hash T
    (MonitoredHonestPhase.fromStart_clean codec _ stmt prover) s st
  have hforget := CapacityMonitor.monitor_forget auxH HonestTraversal.capacity T s h1 false
  have hmap := prEvent_map ((simulateQ (LazyTable.logImpl
      (FixedWorld.auxImpl world)) ((simulateQ (FixedWorld.route hash)
        (simulateQ ProgrammingRoute.route T)).run s)).run st)
    (fun z => (z.1.1, z.1.2, CapacityMonitor.toHistory z.2.1 z.2.2))
    (fun y => ¬KilledMass.Good (EagerTable.tables y.2.2))
  rw [hrel, ← hforget, prEvent_map] at hmap
  refine hmap.symm.le.trans ?_
  refine (prEvent_mono_of_support _ _
    (fun z => z.2.2.2 = true ∨ z.1.1.1.toList.take k ∈ guesses) ?_).trans
      ((prEvent_or_le _ _ _).trans ?_)
  · intro z hz hbad
    rcases HonestTraversal.fromStart_final auxH h1 codec _ stmt prover s hprog hz
      with ⟨e, he, heq⟩ | hfin
    · refine Or.inr ?_
      simp only [guesses, List.mem_toFinset, List.mem_map]
      exact ⟨e, he, heq⟩
    · rcases hfin with hf | hh | ⟨current, hinv⟩
      · exact Or.inl hf
      · exact absurd (hh ▸ good_of_programmed_nil h1 hprog) hbad
      · exact absurd (EagerTable.good_of_invariant _ _ _ hinv) hbad
  · rw [add_comm]
    refine add_le_add ?_ ?_
    · exact salt_hit_le auxH (fun _ _ => rfl) protocol codec stmt prover s h1 guesses Q hcard
    · have hflag := CapacityMonitor.honestPhase_hit_le HonestTraversal.stateSplit auxH T s
        h1 Q H (by simpa [h1, CapacityMonitor.History.edges, CapacityMonitor.toHistory,
          hprog] using hlen) hH
      rw [uniformSalt_card] at hflag
      exact_mod_cast hflag

/-- **First-hybrid bad-table bound.** With a uniform salt, a chooser making at most `Q` public
permutation calls, and a tagged honest prover making at most `H` permutation calls, the first
hybrid endpoint leaves a bad dual table with probability at most
`Q / |U|^(min δ R) + H (2Q + H) / |U|^C`, for every ambient state and statement hash. -/
private theorem hybridEndpoint_bad_le {δ : Nat} (protocol : ProtocolSpec)
    (codec : Codec protocol U)
    {WitIn StmtOut WitOut : Type}
    (R : Interactive.Reduction ambient protocol StmtIn WitIn StmtOut WitOut)
    {inputRelation : Set (StmtIn × WitIn)}
    (adv : ZKDistinguisher (ambient + duplexSpongeOracle StmtIn U) inputRelation
      (Proof U δ protocol) Output)
    (world : StatefulOracle unifSpec ambient) (Q H : Nat)
    (hQ : adv.choose.IsQueryBoundP
      (fun q => publicPermutationQuery (ambient := ambient) (StmtIn := StmtIn) (U := U) q = true)
      Q)
    (hH : ∀ stmt wit, (TaggedProver.runProverFromStartTagged codec
      (liftM (uniformSalt (U := U) δ)) stmt (R.prover stmt wit)).IsQueryBoundP
        (fun q => q.isRight = true) H)
    (hash : QueryImpl (StmtIn →ₒ Vector U (SpongeSize.C U)) Id) (s : world.State) :
    Pr{let z ← FirstHybrid.hybridEndpoint protocol codec (liftM (uniformSalt (U := U) δ))
        R adv world hash s}[¬KilledMass.Good z.1.2] ≤
      (Q : ℝ≥0∞) / (Fintype.card U : ℝ≥0∞) ^ (min δ (SpongeSize.R U)) +
        ((H * (2 * Q + H) : ℕ) : ℝ≥0∞) / (Fintype.card U : ℝ≥0∞) ^ (SpongeSize.C U) := by
  unfold FirstHybrid.hybridEndpoint
  rw [LazyTable.hybrid_bad_eq_history_bad]
  unfold LazyTable.completed
  refine (prEvent_bind_le_of_outputs _ _ (fun z => ¬KilledMass.Good
    (EagerTable.tables (CapacityMonitor.toHistory z.2.1 z.2.2)))
    _ ?_).trans ?_
  · intro z _ w hw hbad
    simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hw
    obtain ⟨p, -, rfl⟩ := hw
    exact hbad
  have herase := prEvent_map ((simulateQ (LazyTable.logImpl
      (FixedWorld.auxImpl world)) (FirstHybrid.honestCore protocol codec
        (liftM (uniformSalt (U := U) δ)) R adv world hash s).withQueryLog).run
          (PermutationTrace.emptyTrace, []))
    (fun z => (z.1.1, z.2))
    (fun w => ¬KilledMass.Good (EagerTable.tables
      (CapacityMonitor.toHistory w.2.1 w.2.2)))
  rw [run_withQueryLog_erase] at herase
  refine herase.symm.le.trans ?_
  unfold FirstHybrid.honestCore ProgrammingRoute.routedProgram
  simp only [simulateQ_bind, StateT.run_bind]
  refine prEvent_bind_le_of_forall_le_of_support _ _ _ fun c hc => ?_
  obtain ⟨hprog, hlen⟩ := chooser_state world hash adv.choose Q hQ s hc
  obtain ⟨⟨⟨⟨⟨stmt, wit⟩, _⟩, aux⟩, s1⟩, st1⟩ := c
  simp only [simulateQ_pure, StateT.run_pure]
  refine (prEvent_bind_le_of_outputs _ _ (fun w => ¬KilledMass.Good
    (EagerTable.tables (CapacityMonitor.toHistory w.2.1 w.2.2)))
    _ ?_).trans ?_
  · intro w _ y hy hbad
    rw [support_pure, Set.mem_singleton_iff] at hy
    subst hy
    exact hbad
  exact prover_bad_le world hash protocol codec stmt _ Q H (hH _ _) s1 st1 hprog hlen

/-- The first-hybrid bad-table bound in the real-valued form charged by the first transition. -/
private theorem hybridEndpoint_bad_toReal_le {δ : Nat} (protocol : ProtocolSpec)
    (codec : Codec protocol U)
    {WitIn StmtOut WitOut : Type}
    (R : Interactive.Reduction ambient protocol StmtIn WitIn StmtOut WitOut)
    {inputRelation : Set (StmtIn × WitIn)}
    (adv : ZKDistinguisher (ambient + duplexSpongeOracle StmtIn U) inputRelation
      (Proof U δ protocol) Output)
    (world : StatefulOracle unifSpec ambient) (Q H : Nat)
    (hQ : adv.choose.IsQueryBoundP
      (fun q => publicPermutationQuery (ambient := ambient) (StmtIn := StmtIn) (U := U) q = true)
      Q)
    (hH : ∀ stmt wit, (TaggedProver.runProverFromStartTagged codec
      (liftM (uniformSalt (U := U) δ)) stmt (R.prover stmt wit)).IsQueryBoundP
        (fun q => q.isRight = true) H)
    (hash : QueryImpl (StmtIn →ₒ Vector U (SpongeSize.C U)) Id) (s : world.State) :
    (Pr{let z ← (FirstHybrid.hybridEndpoint protocol codec
        (liftM (uniformSalt (U := U) δ)) R adv world hash s)}[
        ¬KilledMass.Good z.1.2]).toReal ≤
      (Q : ℝ) / (Fintype.card U : ℝ) ^ (min δ (SpongeSize.R U)) +
        ((H * (2 * Q + H) : ℕ) : ℝ) / (Fintype.card U : ℝ) ^ (SpongeSize.C U) := by
  have hU : (Fintype.card U : ℝ≥0∞) ≠ 0 := by simp
  have hsalt : (Q : ℝ≥0∞) / (Fintype.card U : ℝ≥0∞) ^ (min δ (SpongeSize.R U)) ≠ ⊤ :=
    ENNReal.div_ne_top (ENNReal.natCast_ne_top _) (pow_ne_zero _ hU)
  have hcap : ((H * (2 * Q + H) : ℕ) : ℝ≥0∞) / (Fintype.card U : ℝ≥0∞) ^ (SpongeSize.C U) ≠ ⊤ :=
    ENNReal.div_ne_top (ENNReal.natCast_ne_top _) (pow_ne_zero _ hU)
  refine (ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hsalt, hcap⟩)
    (hybridEndpoint_bad_le protocol codec R adv world Q H hQ hH hash s)).trans_eq ?_
  rw [ENNReal.toReal_add hsalt hcap, ENNReal.toReal_div, ENNReal.toReal_div,
    ENNReal.toReal_pow, ENNReal.toReal_pow, ENNReal.toReal_natCast, ENNReal.toReal_natCast,
    ENNReal.toReal_natCast]

/-- **First hybrid transition.** Under the salt and capacity query budgets, the
real game and the programmed honest game are within
`Q / |U|^(min δ R) + H (2Q + H) / |U|^C` in total variation. -/
theorem zkRealExp_tv_programmedHonestGame_le_bound {δ : Nat} (protocol : ProtocolSpec)
    (codec : Codec protocol U)
    {WitIn StmtOut WitOut : Type}
    (R : Interactive.Reduction ambient protocol StmtIn WitIn StmtOut WitOut)
    {inputRelation : Set (StmtIn × WitIn)}
    (adv : ZKDistinguisher (ambient + duplexSpongeOracle StmtIn U) inputRelation
      (Proof U δ protocol) Output)
    (world : StatefulOracle unifSpec ambient) (Q H : Nat)
    (hQ : adv.choose.IsQueryBoundP
      (fun q => publicPermutationQuery (ambient := ambient) (StmtIn := StmtIn) (U := U) q = true)
      Q)
    (hH : ∀ stmt wit, (TaggedProver.runProverFromStartTagged codec
      (liftM (uniformSalt (U := U) δ)) stmt (R.prover stmt wit)).IsQueryBoundP
        (fun q => q.isRight = true) H) :
    discreteTVDist
      (zkRealExp (Reduction.duplexSpongeFiatShamir R codec δ
        (liftM (uniformSalt (U := U) δ))) (idealWorldWith world).toStatefulOracle adv)
      (FirstHybrid.programmedHonestGame protocol codec (liftM (uniformSalt (U := U) δ)) R
        adv world) ≤
      (Q : ℝ) / (Fintype.card U : ℝ) ^ (min δ (SpongeSize.R U)) +
        ((H * (2 * Q + H) : ℕ) : ℝ) / (Fintype.card U : ℝ) ^ (SpongeSize.C U) :=
  FirstHybrid.zkRealExp_tv_programmedHonestGame_le protocol codec _ R adv world
    (by positivity) fun s hash =>
      hybridEndpoint_bad_toReal_le protocol codec R adv world Q H hQ hH hash s

end Bound

end Interactive.DuplexSponge.FirstHybridBound
