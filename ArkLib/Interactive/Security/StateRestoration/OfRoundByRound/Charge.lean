/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao, Chung Thai Nguyen, Yuxi Zheng, Michele Orrù
-/
module

public import ArkLib.Interactive.Security.StateRestoration.OfRoundByRound.BadKey
public import ArkLib.Interactive.Security.StateRestoration.OfRoundByRound.Trace
public import ArkLib.ToVCVio.QueryBound
public import VCVio.OracleComp.QueryTracking.CostModel.Simulation
public import VCVio.OracleComp.StatefulOracle.CachedBound

/-!
# Step 3: the union bound over the charged keys

This is the third step of the proof of `Verifier.srSoundness_of_rbrSoundness`.

`StatefulOracle.prEvent_cached_le_of_bad_queries` bounds an event in a cached experiment by the
worst-case charge of its keyed queries. It applies when each run satisfying the event, against
any fixed answer table, puts a bad key in its final cache, and each key's charge bounds the
probability that it is bad under uniform resampling. Prover coins and world queries carry zero
charge. The lemma is generic over the keyed oracle. It and `StatefulOracle.fixedTable_agrees`
specialize VCVio's theorems of the same names in `VCVio.OracleComp.StatefulOracle.CachedBound`.

`srGame_worstCaseCostBound` charges each keyed query of the game by its node error. The game then
costs at most the prover's query budget times the supremum of the node errors, plus the supremum
over completion paths of the sum of the node errors on the path. `srGame_prEvent_le_of_bad_entries`
combines the two with step 1 (`OfRoundByRound/Trace`). An event has probability at most that
bound if it implies a bad challenge entry for every outcome and every answer table that satisfy
the two conclusions of step 1.
-/

@[expose] public section

/-! ### Bad answers from a cached oracle -/

namespace Interactive.StatefulOracle

open OracleComp OracleSpec MeasureTheory
open scoped ENNReal

variable {ι D α : Type} {ambient : OracleSpec ι} {keyed : OracleSpec D}

/-- A keyed oracle that starts with an empty cache and uses `g` to answer cache misses. -/
def fixedTable (keyed : OracleSpec D) [DecidableEq D] (g : ∀ t, keyed t) :
    StatefulOracle unifSpec keyed where
  State := keyed.QueryCache
  init := pure ∅
  impl := ((QueryImpl.ofFn g).liftTarget ProbComp).withCaching

/-- Interpret world queries with the world's handler and state. Forward the original
coin and keyed queries while preserving the world state. -/
def inlineWorldImpl (world : StatefulOracle unifSpec ambient) :
    QueryImpl (unifSpec + (ambient + keyed))
      (StateT world.State (OracleComp (unifSpec + keyed))) where
  toFun
    | .inl n => liftM (liftM ((unifSpec + keyed).query (.inl n)) :
        OracleComp (unifSpec + keyed) _)
    | .inr (.inl q) => fun st => liftComp ((world.impl q).run st) (unifSpec + keyed)
    | .inr (.inr q) => liftM (liftM ((unifSpec + keyed).query (.inr q)) :
        OracleComp (unifSpec + keyed) _)

/-- Run world queries as private draws and thread the world state through the program. -/
def inlineWorld (world : StatefulOracle unifSpec ambient)
    (program : OracleComp (unifSpec + (ambient + keyed)) α) (st : world.State) :
    OracleComp (unifSpec + keyed) (α × world.State) :=
  (simulateQ (inlineWorldImpl world) program).run st

/-- If the original program makes at most `Q` counted queries and the count includes every
keyed query, the inlined program makes at most `Q` keyed queries. -/
theorem isQueryBoundP_inlineWorld (world : StatefulOracle unifSpec ambient)
    (program : OracleComp (unifSpec + (ambient + keyed)) α) (st : world.State)
    {counts : ℕ ⊕ (ι ⊕ D) → Prop} [DecidablePred counts]
    (hcounts : ∀ key, counts (.inr (.inr key))) {Q : ℕ}
    (hQ : IsQueryBoundP program counts Q) :
    IsQueryBoundP (inlineWorld world program st) (fun t => t.isRight = true) Q := by
  apply hQ.simulateQ_run_StateT_of_step (impl := inlineWorldImpl world) _ st
  rintro (n | w | key) state
  · change IsQueryBoundP
      ((fun u : Fin (n + 1) => (u, state)) <$> liftM ((unifSpec + keyed).query (.inl n)))
      _ _
    simp
  · change IsQueryBoundP (liftComp ((world.impl w).run state) (unifSpec + keyed)) _ _
    rw [liftComp_eq_liftM]
    exact (isQueryBoundP_liftM_isRight ((world.impl w).run state)).mono (Nat.zero_le _)
  · change IsQueryBoundP
      ((fun u : keyed key => (u, state)) <$> liftM ((unifSpec + keyed).query (.inr key)))
      _ _
    simp [hcounts key]

private theorem inlineWorld_bind (world : StatefulOracle unifSpec ambient)
    {β : Type} (program : OracleComp (unifSpec + (ambient + keyed)) α)
    (next : α → OracleComp (unifSpec + (ambient + keyed)) β) (st : world.State) :
    inlineWorld world (program >>= next) st =
      inlineWorld world program st >>= fun p => inlineWorld world (next p.1) p.2 := by
  simp only [inlineWorld, simulateQ_bind, StateT.run_bind]

/-- Running the inlined program against the keyed oracle gives the same run as running the
original program against the product oracle. The equality includes the result and both final
states. -/
theorem run_inlineWorld (world : StatefulOracle unifSpec ambient)
    (oracle : StatefulOracle unifSpec keyed)
    (program : OracleComp (unifSpec + (ambient + keyed)) α)
    (st : world.State) (cache : oracle.State) :
    (fun z : (α × world.State) × oracle.State => (z.1.1, z.1.2, z.2)) <$>
      (simulateQ oracle.withImports.impl (inlineWorld world program st)).run cache =
      (simulateQ (world.prod oracle).withImports.impl program).run (st, cache) := by
  induction program using OracleComp.inductionOn generalizing st cache with
  | pure a =>
    rw [inlineWorld, simulateQ_pure, StateT.run_pure]
    exact LawfulApplicative.map_pure _ _
  | query_bind t k ih =>
    rw [inlineWorld_bind]
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, _root_.map_bind]
    have next := fun u st' cache' => ih u st' cache'
    simp_rw [next]
    have first (t : (unifSpec + (ambient + keyed)).Domain) :
        (fun z : ((unifSpec + (ambient + keyed)) t × world.State) × oracle.State =>
          (z.1.1, z.1.2, z.2)) <$>
          (simulateQ oracle.withImports.impl
            (inlineWorld world (liftM ((unifSpec + (ambient + keyed)).query t)) st)).run cache =
          ((world.prod oracle).withImports.impl t).run (st, cache) := by
      simp only [inlineWorld, simulateQ_spec_query]
      rcases t with n | w | q
      · change _ = (fun x : Fin (n + 1) => (x, st, cache)) <$>
          (liftM (unifSpec.query n) : ProbComp _)
        simp [inlineWorldImpl, StateT.run_map, Functor.map_map]
      · change _ = (fun z => (z.1, z.2, cache)) <$> (world.impl w).run st
        let imports := (QueryImpl.id' unifSpec).liftTarget (StateT oracle.State ProbComp)
        change _ <$> (simulateQ (imports + oracle.impl)
          (liftComp ((world.impl w).run st) (unifSpec + keyed))).run cache = _
        simp only [imports, QueryImpl.simulateQ_add_liftComp_left, simulateQ_liftTarget,
          simulateQ_id', liftM_run_StateT, ← map_eq_pure_bind, Functor.map_map]
      · change _ = (fun z : keyed q × oracle.State => (z.1, st, z.2)) <$>
          (oracle.impl q).run cache
        simp [inlineWorldImpl, StateT.run_map, Functor.map_map]
    rw [← first t, bind_map_left]

variable [DecidableEq D]

/-- Every entry produced by a fixed-table execution from the empty cache agrees with its table.
This is VCVio's `StatefulOracle.fixedTable_agrees` started from the empty cache. -/
theorem fixedTable_agrees (world : StatefulOracle unifSpec ambient) (g : ∀ t, keyed t)
    (program : OracleComp (unifSpec + (ambient + keyed)) α) (st : world.State)
    (z : α × (world.State × keyed.QueryCache))
    (hz : z ∈ support ((simulateQ (world.prod (fixedTable keyed g)).withImports.impl program).run
      (st, (∅ : keyed.QueryCache)))) :
    z.2.2.AgreesWithFn (QueryImpl.ofFn g) :=
  _root_.StatefulOracle.fixedTable_agrees world g program (st, ∅) (by intro t v hv; simp at hv) hz

variable [∀ t, SampleableType (keyed t)]

/-- An event in a cached experiment has probability at most the worst-case charge `B`.
In each fixed-table execution of the event, the final cache must contain a bad key.
The charge of a key bounds the probability that it is bad under uniform resampling with all
other answers fixed. Coin and world queries carry zero charge. This is VCVio's
`StatefulOracle.prEvent_cached_le_of_bad_queries` with the trace premise required at every
initial world state. -/
theorem prEvent_cached_le_of_bad_queries (world : StatefulOracle unifSpec ambient)
    (program : OracleComp (unifSpec + (ambient + keyed)) α) (error : D → ℝ≥0∞)
    (B : ℝ≥0∞)
    (hbound : WorstCaseCostBound program
      ⟨Sum.elim (fun _ => 0) (Sum.elim (fun _ => 0) error)⟩ B)
    (event : α → Prop) (bad : D → (∀ q, keyed q) → Prop)
    (hbad : ∀ t g, Pr{let u ← $ᵗ (keyed t)}[bad t (Function.update g t u)] ≤ error t)
    (htrace : ∀ st g (z : α × world.State × keyed.QueryCache),
      z ∈ support ((simulateQ (world.prod (fixedTable keyed g)).withImports.impl program).run
        (st, (∅ : keyed.QueryCache))) → event z.1 → ∃ t, z.2.2 t ≠ none ∧ bad t g) :
    Pr{let z ← (world.prod (.cached keyed)).experiment program}[event z] ≤ B :=
  _root_.StatefulOracle.prEvent_cached_le_of_bad_queries world program error B hbound event bad
    hbad fun st _ => htrace st

end Interactive.StatefulOracle

namespace Interactive

/-! ### Charging the game -/

section Cost

open PFunctor FreeM Interaction.TwoParty.Lens OracleComp OracleSpec
open scoped ENNReal

variable {ι StmtIn : Type} {ambient : OracleSpec ι} {protocol : ProtocolSpec} {StmtOut : Type}
  {Out : StmtIn → Path protocol → Type}

/-- Charge each keyed query by its node error. The prover's coins and the world are free. -/
def srQueryWeight (ε : ChallengeNode plainRoles protocol → ℝ≥0∞) :
    ℕ ⊕ (ι ⊕ (StmtIn × ChallengeNode plainRoles protocol)) → ℝ≥0∞ :=
  Sum.elim (fun _ => 0) (Sum.elim (fun _ => 0) (fun key => ε key.2))

private theorem completeWith_cost {κ : Type} {spec : OracleSpec κ}
    (cost : CostModel spec ℝ≥0∞) (protocol : ProtocolSpec) (path : Path protocol)
    (draw : (c : ChallengeNode plainRoles protocol) → OracleComp spec (challengeSpec plainRoles
      protocol c))
    (ε : ChallengeNode plainRoles protocol → ℝ≥0∞)
    (hdraw : ∀ c, WorstCaseCostBound (draw c) cost (ε c)) :
    WorstCaseCostBound (completeWith protocol path draw) cost
      (∑ c ∈ challengeNodesOn plainRoles protocol path, ε c) := by
  induction protocol using FreeM.rec with
  | pure _ =>
    cases path
    rw [completeWith, challengeNodesOn, Finset.sum_empty]
    exact (worstCaseCostBound_pure _ _ _).mpr le_rfl
  | liftBind a rest ih =>
    obtain ⟨branch, path⟩ := path
    cases a with
    | message X =>
      rw [completeWith, worstCaseCostBound_map_iff, sum_challengeNodesOn_sender rfl]
      exact ih branch path _ _ (fun c => hdraw (ChallengeNode.child branch c))
    | challenge C =>
      cases branch
      rw [completeWith, sum_challengeNodesOn_receiver rfl]
      refine (hdraw ⟨.inl ⟨⟩, rfl⟩).bind fun c => ?_
      rw [worstCaseCostBound_map_iff]
      exact ih () path _ _ (fun c => hdraw ⟨.inr ⟨(), c.val⟩, c.property⟩)

private theorem complete_cost
    (stmt : StmtIn) (path : Path protocol) (ε : ChallengeNode plainRoles protocol → ℝ≥0∞) :
    WorstCaseCostBound (complete stmt path) ⟨fun key => ε key.2⟩
      (∑ c ∈ challengeNodesOn plainRoles protocol path, ε c) :=
  completeWith_cost _ protocol path _ ε fun c =>
    worstCaseCostBound_query (spec := keyedChallengeSpec StmtIn protocol) (stmt, c) _

/-- The game's worst-case query cost is bounded by the prover's query budget times the
supremum of the node errors plus the supremum of their sums along completion paths.
Coin and world queries carry zero charge. -/
theorem srGame_worstCaseCostBound (V : Verifier ambient protocol StmtIn StmtOut) (adv : SRProver
    ambient StmtIn protocol Out)
    {counts : ℕ ⊕ (ι ⊕ (StmtIn × ChallengeNode plainRoles protocol)) → Prop}
    [DecidablePred counts]
    (hcounts : ∀ key, counts (.inr (.inr key))) {Q : ℕ} (hadv : IsQueryBoundP adv counts Q)
    (ε : ChallengeNode plainRoles protocol → ℝ≥0∞) :
    WorstCaseCostBound (srGame V adv) ⟨srQueryWeight ε⟩
      (Q * (⨆ c, ε c) +
        ⨆ path, ∑ c ∈ challengeNodesOn plainRoles protocol path, ε c) := by
  unfold srGame
  have hweight : ∀ q, srQueryWeight ε q ≤ if counts q then ⨆ c, ε c else 0 := by
    rintro (q | q | key)
    · exact zero_le
    · exact zero_le
    · simpa only [hcounts key, ite_true, srQueryWeight, Sum.elim_inr] using le_iSup ε key.2
  apply (((isQueryBoundP_withQueryLog_iff adv counts Q).mpr hadv).worstCaseCostBound hweight).bind
  rintro ⟨⟨stmt, path, out⟩, log⟩
  have hcomplete := (complete_cost stmt path ε).simulateQ
    (targetCost := ⟨srQueryWeight (ι := ι) ε⟩) QueryImpl.challengeWithCoins fun key =>
      worstCaseCostBound_query (spec := unifSpec + (ambient + keyedChallengeSpec StmtIn protocol))
        (.inr (.inr key)) _
  refine (hcomplete.bind (B := 0) fun view => ?_).mono (by
    rw [add_zero]
    exact le_iSup (fun path => ∑ c ∈ challengeNodesOn plainRoles protocol path, ε c) path)
  rw [← map_eq_pure_bind, worstCaseCostBound_map_iff]
  have hzero : ∀ {α : Type} (program : OracleComp ambient α),
      WorstCaseCostBound program ⟨fun _ => (0 : ℝ≥0∞)⟩ 0 := by
    intro α program path'
    exact (Path.charge_const_zero program path').le
  exact (hzero _).simulateQ QueryImpl.verifierWithCoins fun q =>
    worstCaseCostBound_query (spec := unifSpec + (ambient + keyedChallengeSpec StmtIn protocol))
      (.inr (.inl q)) _

end Cost

/-! ### The union bound for the game -/

section Game

open Interaction PFunctor FreeM Interaction.TwoParty.Lens OracleSpec OracleComp MeasureTheory
open scoped ENNReal

variable {ι StmtIn : Type} {ambient : OracleSpec ι} {protocol : ProtocolSpec} {StmtOut : Type}
  {V : Verifier ambient protocol StmtIn StmtOut} {world : StatefulOracle unifSpec ambient}
  {inputLanguage : Set StmtIn}
  {outputLanguage : Set StmtOut}
  {Out WitOut : StmtIn → Path protocol → Type}
  {ε : ChallengeNode plainRoles protocol → ℝ≥0∞} {Q k : ℕ} {e : ℝ≥0∞}
  [DecidableEq StmtIn] [DecidableEq (ChallengeNode plainRoles protocol)]
  [∀ q, SampleableType (challengeSpec plainRoles protocol q)]
  {counts : ℕ ⊕ (ι ⊕ (StmtIn × ChallengeNode plainRoles protocol)) → Prop} [DecidablePred counts]

local notation "RunOutcome" => SROutcome ambient StmtIn protocol Out StmtOut
local notation "bound" => Q * (⨆ c, ε c) + ⨆ path, ∑ c ∈ challengeNodesOn plainRoles protocol path,
    ε c

/-- An event in the state-restoration game has probability at most `Q` times the supremum
of the node errors plus the supremum of their sums along completion paths. The premise `htrace`
ranges over every outcome and every answer table that satisfy the two conclusions of
`srGame_cache_hits_and_verdict`: the table agrees with the completed transcript's challenges,
and each accepted output lies in the support of the verifier's decision from some world state.
For each such pair satisfying the event, the completed transcript must contain a bad challenge.
It asks for more than a bad challenge in each run reachable against a fixed table. The
corresponding node error bounds the bad-answer probability under uniform resampling. -/
theorem srGame_prEvent_le_of_bad_entries (adv : SRProver ambient StmtIn protocol Out)
    (hcounts : ∀ key, counts (.inr (.inr key))) (hq : IsQueryBoundP adv counts Q)
    (event : RunOutcome → Prop) (bad : StmtIn × ChallengeNode plainRoles protocol → AnswerTable
      StmtIn protocol → Prop)
    (hbad : ∀ key table,
      Pr{let u ← $ᵗ keyedChallengeSpec StmtIn protocol key}[bad key (Function.update table key u)]
        ≤ ε key.2)
    (htrace : ∀ (obs : RunOutcome) (table : AnswerTable StmtIn protocol),
      (∀ entry ∈ obs.view.val.challengeEntries, table (obs.stmt, entry.1) = entry.2) →
      (∀ t, obs.verdict = some t → V.validAcceptance world.impl obs.stmt obs.view.val
        {out | out = t}) →
      event obs → ∃ entry ∈ obs.view.val.challengeEntries, bad (obs.stmt, entry.1) table) :
    Pr{let obs ← (world.prod (.cached _)).experiment (srGame V adv)}[event obs] ≤ bound := by
  let p : OracleComp (unifSpec + (ambient + keyedChallengeSpec StmtIn protocol)) RunOutcome :=
    srGame V adv
  let error : StmtIn × ChallengeNode plainRoles protocol → ℝ≥0∞ := fun key => ε key.2
  let costModel : CostModel (unifSpec + (ambient + keyedChallengeSpec StmtIn protocol)) ℝ≥0∞ :=
    ⟨srQueryWeight ε⟩
  have hcost : WorstCaseCostBound p costModel bound := srGame_worstCaseCostBound V adv hcounts hq ε
  refine StatefulOracle.prEvent_cached_le_of_bad_queries
    (keyed := keyedChallengeSpec StmtIn protocol) world p error bound hcost event bad hbad ?_
  intro st table z hz he
  have agrees := StatefulOracle.fixedTable_agrees (keyed := keyedChallengeSpec StmtIn protocol)
    world table p st z hz
  let so : QueryImpl (keyedChallengeSpec StmtIn protocol) ProbComp := (QueryImpl.ofFn
    table).liftTarget ProbComp
  obtain ⟨hits, accepts⟩ := srGame_cache_hits_and_verdict V world so adv (st, ∅) z hz
  obtain ⟨entry, hm, hb⟩ := htrace z.1 table (fun a ha => agrees (hits a ha)) accepts he
  exact ⟨_, by rw [hits entry hm]; exact Option.some_ne_none _, hb⟩

end Game

end Interactive
