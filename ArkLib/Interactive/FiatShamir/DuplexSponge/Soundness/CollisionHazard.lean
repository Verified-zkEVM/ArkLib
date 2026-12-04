/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen, Yuxi Zheng, Michele Orrù
-/
module

public import ArkLib.Interactive.FiatShamir.DuplexSponge.Soundness.WordGames
public import VCVio.OracleComp.QueryTracking.QueryBound.Hazard

/-!
# The capacity-collision hazard of the simulator

Every sponge query adds at most one entry to the simulator's table, and the sampled capacity of
a new entry is uniform on `Vector U C`, whatever the block source answers: a fresh hash value and
the capacity of a programmed forward answer are uniform capacities, and an unprogrammed forward
or inverse answer is a uniform state, whose capacity segment is uniform. With `k` entries in the
table, the new capacity hits one of the at most `2k + 1` capacities it must avoid with
probability at most `(2k + 1) / |U|^C`. The hazard bound of VCVio sums these over the sponge
queries, for any handler whose state carries a table that only charged queries extend, one entry
at a time.

## Main statements

* `prEvent_playWordGame_not_collisionFree_le`: a program with at most `q` sponge queries leaves a
  capacity collision in the table of the challenge-word game with probability at most
  `q² / |U|^C`.
-/

@[expose] public section

namespace Interactive.DuplexSponge

open OracleComp OracleSpec Interaction PFunctor FreeM Interaction.TwoParty.Lens ENNReal

variable {ι StmtIn U : Type} {ambient : OracleSpec ι} [SpongeSize U] {δ : Nat}
  {protocol : Protocol}

/-! ## Tables and states -/

/-- A table has at most two capacities per entry. -/
private theorem length_capacities_le (table : SpongeTable StmtIn U) :
    table.capacities.length ≤ 2 * table.length := by
  induction table with
  | nil => simp [SpongeTable.capacities]
  | cons entry older ih =>
      have h : entry.capacities.length ≤ 2 := by
        cases entry <;> simp only [SpongeTableEntry.capacities,
          SpongeTableEntry.queriedCapacities, List.length_cons, List.length_nil] <;> omega
      simp only [SpongeTable.capacities, List.flatMap_cons, List.length_append,
        List.length_cons] at ih ⊢
      omega

/-- The capacity segment of a joined state is the joined capacity. -/
private theorem capacitySegment_joinSpongeState (rate : Vector U (SpongeSize.R U))
    (capacity : Vector U (SpongeSize.C U)) :
    (joinSpongeState rate capacity).capacitySegment = capacity := by
  change ((rate ++ capacity).cast (SpongeSize.R_plus_C_eq_N U)).drop (SpongeSize.R U) = capacity
  have := SpongeSize.R_plus_C_eq_N U
  ext k hk
  simp only [Vector.getElem_drop, Vector.getElem_cast]
  rw [Vector.getElem_append_right (by omega)]
  · simp only [Nat.add_sub_cancel_left]
    rfl
  · omega

/-- The rate segment of a joined state is the joined rate block. -/
private theorem rateSegment_joinSpongeState (rate : Vector U (SpongeSize.R U))
    (capacity : Vector U (SpongeSize.C U)) :
    (joinSpongeState rate capacity).rateSegment = rate := by
  change CanonicalSpongeState.takeExact ((rate ++ capacity).cast (SpongeSize.R_plus_C_eq_N U))
    (SpongeSize.R U) (SpongeSize.R_le_N U) = rate
  ext k hk
  simp only [CanonicalSpongeState.takeExact, Vector.getElem_cast, Vector.getElem_take]
  exact Vector.getElem_append_left hk

/-- Joining a rate block and a capacity is a bijection onto states. -/
private theorem bijective_joinSpongeState :
    Function.Bijective (Function.uncurry (joinSpongeState (U := U))) := by
  refine ⟨fun x y h => ?_, fun v => ⟨(v.rateSegment, v.capacitySegment), ?_⟩⟩
  · have hr := congrArg CanonicalSpongeState.rateSegment h
    have hc := congrArg CanonicalSpongeState.capacitySegment h
    simp only [Function.uncurry, rateSegment_joinSpongeState,
      capacitySegment_joinSpongeState] at hr hc
    exact Prod.ext hr hc
  · exact CanonicalSpongeState.rate_capacity_recompose v

/-- A source that forwards private coins runs a lifted coin computation unchanged, keeping its
state. -/
private theorem run_simulateQ_liftComp_coins {τ : Type}
    (source : QueryImpl (squeezeBlockSpec StmtIn U δ protocol + unifSpec) (StateT τ ProbComp))
    (hcoins : ∀ n, source (.inr n) = StateT.lift (query (spec := unifSpec) n))
    {α : Type} (oa : ProbComp α) (t : τ) :
    (simulateQ source (liftM oa : SimulatorSource StmtIn U δ protocol α)).run t =
      (·, t) <$> oa := by
  rw [← liftComp_eq_liftM]
  exact QueryImpl.Stateful.simulateQ_liftComp_run_of_query source (fun n s => by
    change (simulateQ source (liftM ((squeezeBlockSpec StmtIn U δ protocol + unifSpec).query
      (.inr n)) : OracleComp (squeezeBlockSpec StmtIn U δ protocol + unifSpec) _)).run s = _
    simp [hcoins]) oa t

/-! ## The per-step hazard -/

section Hazard

variable [Fintype U]

/-- A step that adds one entry with a fixed queried side to a collision-free table, and whose
sampled capacity lands in each list with at most its length over `|U|^C`, breaks collision
freedom with probability at most `(2k + 1) / |U|^C`, where `k` is the table length. -/
private theorem prEvent_not_collisionFree_le_of_cons {β : Type} (mx : ProbComp β)
    (newTable : β → SpongeTable StmtIn U) (capacity : β → Vector U (SpongeSize.C U))
    (table : SpongeTable StmtIn U) (hcf : table.CollisionFree)
    (queried : List (Vector U (SpongeSize.C U))) (hqueried : queried.length ≤ 1)
    (hnew : ∀ x ∈ support mx, ∃ entry : SpongeTableEntry StmtIn U,
      newTable x = entry :: table ∧ entry.sampledCapacity = capacity x ∧
        entry.queriedCapacities = queried)
    (hcap : Pr{let x ← mx}[capacity x ∈ table.capacities ++ queried] ≤
      ((table.capacities ++ queried).length : ℝ≥0∞) / (Fintype.card U : ℝ≥0∞) ^ SpongeSize.C U) :
    Pr{let x ← mx}[¬ (newTable x).CollisionFree] ≤
      ((2 * table.length + 1 : ℕ) : ℝ≥0∞) / (Fintype.card U : ℝ≥0∞) ^ SpongeSize.C U := by
  refine (prEvent_mono_of_support mx _ _ fun x hx hbad => ?_).trans (hcap.trans ?_)
  · obtain ⟨entry, htable, hsampled, hq⟩ := hnew x hx
    by_contra hfresh
    rw [← hsampled, ← hq, List.mem_append, not_or] at hfresh
    exact hbad (htable ▸ ⟨hfresh.1, hfresh.2, hcf⟩)
  · gcongr
    have := length_capacities_le table
    rw [List.length_append]
    omega

/-- **The collision hazard of a table.** Let `impl` be a handler whose state carries a table.
Uncharged queries keep the table, charged queries add at most one entry and, from a
collision-free table of length `k`, break collision freedom with probability at most
`(2k + 1) / |U|^C`. Then a run of a computation with at most `q` charged queries from an empty
table ends with a capacity collision with probability at most `q² / |U|^C`. -/
private theorem prEvent_simulateQ_not_collisionFree_le {κ σ : Type} {spec : OracleSpec κ}
    (impl : QueryImpl spec (StateT σ ProbComp)) (charged : κ → Prop) [DecidablePred charged]
    (table : σ → SpongeTable StmtIn U)
    (h_free : ∀ t s, ¬ charged t → ∀ z ∈ support ((impl t).run s), table z.2 = table s)
    (h_cnt : ∀ t s, charged t → ∀ z ∈ support ((impl t).run s),
      (table z.2).length ≤ (table s).length + 1)
    (h_charged : ∀ t s, charged t → (table s).CollisionFree →
      Pr{let z ← (impl t).run s}[¬ (table z.2).CollisionFree] ≤
        ((2 * (table s).length + 1 : ℕ) : ℝ≥0∞) / (Fintype.card U : ℝ≥0∞) ^ SpongeSize.C U)
    {α : Type} (oa : OracleComp spec α) {q : ℕ} (hq : oa.IsQueryBoundP charged q) (s : σ)
    (hs : table s = []) :
    Pr{let z ← (simulateQ impl oa).run s}[¬ (table z.2).CollisionFree] ≤
      (q : ℝ≥0∞) ^ 2 / (Fintype.card U : ℝ≥0∞) ^ SpongeSize.C U := by
  refine (prEvent_simulateQ_run_le_sum_of_isQueryBoundP impl charged (fun s => (table s).length)
    (fun _ => True) (fun s => ¬ (table s).CollisionFree)
    (fun k => ((2 * k + 1 : ℕ) : ℝ≥0∞) / (Fintype.card U : ℝ≥0∞) ^ SpongeSize.C U)
    (fun a b hab => ENNReal.div_le_div_right (Nat.cast_le.mpr (by omega)) _)
    (fun _ _ _ _ _ => trivial)
    (fun t s ht _ hb z hz => ?_) (fun t s ht _ _ z hz => h_cnt t s ht z hz)
    (fun t s ht _ hb => h_charged t s ht (not_not.mp hb)) oa hq s trivial
    (by simp [hs, SpongeTable.CollisionFree])).trans (le_of_eq ?_)
  · have h := h_free t s ht z hz
    exact ⟨congrArg List.length h, by simpa only [h] using hb⟩
  · rw [hs, List.length_nil, ← ENNReal.sum_div]
    congr 1
    have hsum : ∀ n : ℕ, ∑ i ∈ Finset.range n, (2 * (0 + i) + 1) = n ^ 2 := by
      intro n
      induction n with
      | zero => simp
      | succ n ih => rw [Finset.sum_range_succ, ih]; simp; ring
    rw [← Nat.cast_sum, hsum, Nat.cast_pow]

variable [∀ n, SampleableType (Vector U n)]

/-- A uniform capacity lies in a list with probability at most its length over `|U|^C`. -/
private theorem prEvent_uniform_capacity_mem_le (L : List (Vector U (SpongeSize.C U))) :
    Pr{let c ← $ᵗ (Vector U (SpongeSize.C U))}[c ∈ L] ≤
      (L.length : ℝ≥0∞) / (Fintype.card U : ℝ≥0∞) ^ SpongeSize.C U := by
  refine (SampleableType.prEvent_uniformSample_mem_le L).trans (le_of_eq ?_)
  rw [Fintype.card_arrayVector, Nat.cast_pow]

/-- The capacity segment of a uniform state lies in a list with probability at most its length
over `|U|^C`. -/
private theorem prEvent_uniform_capacitySegment_mem_le (L : List (Vector U (SpongeSize.C U))) :
    Pr{let v ← $ᵗ (Vector U (SpongeSize.N U))}[CanonicalSpongeState.capacitySegment v ∈ L] ≤
      (L.length : ℝ≥0∞) / (Fintype.card U : ℝ≥0∞) ^ SpongeSize.C U := by
  rw [← SampleableType.prEvent_uniformSample_pair_of_bijective (α := Vector U (SpongeSize.R U))
    (β := Vector U (SpongeSize.C U)) (γ := Vector U (SpongeSize.N U))
    bijective_joinSpongeState (fun v => CanonicalSpongeState.capacitySegment v ∈ L)]
  have h := prEvent_bind_le_of_forall_le ($ᵗ Vector U (SpongeSize.R U))
    (fun rate => do let capacity ← $ᵗ Vector U (SpongeSize.C U); return (rate, capacity))
    (fun z => CanonicalSpongeState.capacitySegment (joinSpongeState z.1 z.2) ∈ L)
    fun _ => by
      simpa only [prEvent_norm, capacitySegment_joinSpongeState] using
        prEvent_uniform_capacity_mem_le L
  simpa only [prEvent_norm] using h

end Hazard

/-! ## The simulator step -/

variable [∀ n, SampleableType (Vector U n)]

/-- The simulator's hash step under a source that forwards private coins. -/
theorem run_simulatorHash [DecidableEq StmtIn] {τ : Type}
    (source : QueryImpl (squeezeBlockSpec StmtIn U δ protocol + unifSpec) (StateT τ ProbComp))
    (hcoins : ∀ n, source (.inr n) = StateT.lift (query (spec := unifSpec) n))
    (stmt : StmtIn) (sim : SimulatorState StmtIn U δ protocol) (t : τ) :
    (simulateQ source ((simulatorHash (δ := δ) (protocol := protocol) stmt).run sim)).run t =
      (match sim.table.hashLookup stmt with
      | some value => pure ((value, sim), t)
      | none => (fun value => ((value, { sim with table := .hash stmt value :: sim.table }), t)) <$>
          ($ᵗ (Vector U (SpongeSize.C U)))) := by
  rcases h : sim.table.hashLookup stmt with _ | value
  · simp [simulatorHash, h, simulatorUniform, run_simulateQ_liftComp_coins source hcoins]
  · simp [simulatorHash, h]

/-- The simulator's inverse step under a source that forwards private coins. -/
theorem run_simulatorInverse [DecidableEq U] {τ : Type}
    (source : QueryImpl (squeezeBlockSpec StmtIn U δ protocol + unifSpec) (StateT τ ProbComp))
    (hcoins : ∀ n, source (.inr n) = StateT.lift (query (spec := unifSpec) n))
    (output : CanonicalSpongeState U) (sim : SimulatorState StmtIn U δ protocol) (t : τ) :
    (simulateQ source ((simulatorInverse (δ := δ) (protocol := protocol) output).run sim)).run t =
      (match sim.table.inverseLookup output with
      | some input => pure ((input, sim), t)
      | none => (fun input =>
          ((input, { sim with table := .inverse input output :: sim.table }), t)) <$>
          ($ᵗ (Vector U (SpongeSize.N U)))) := by
  rcases h : sim.table.inverseLookup output with _ | input
  · simp [simulatorInverse, h, simulatorUniform, run_simulateQ_liftComp_coins source hcoins]
  · simp [simulatorInverse, h]

variable [SpongeUnit U] [DecidableEq StmtIn] [DecidableEq U]

/-- The simulator's forward step under a source that forwards private coins. -/
theorem run_simulatorForward {τ : Type} (codec : Codec protocol U)
    (source : QueryImpl (squeezeBlockSpec StmtIn U δ protocol + unifSpec) (StateT τ ProbComp))
    (hcoins : ∀ n, source (.inr n) = StateT.lift (query (spec := unifSpec) n))
    (input : CanonicalSpongeState U) (sim : SimulatorState StmtIn U δ protocol) (t : τ) :
    (simulateQ source ((simulatorForward codec input).run sim)).run t =
      (match sim.table.forwardLookup input with
      | some output => pure ((output, sim), t)
      | none =>
        match freshSqueezeKey codec sim input with
        | some key => do
            let z ← (source (.inl key)).run t
            let capacity ← $ᵗ (Vector U (SpongeSize.C U))
            pure ((joinSpongeState z.1 capacity,
              { table := .forward input (joinSpongeState z.1 capacity) :: sim.table
                programmed := (key, joinSpongeState z.1 capacity) :: sim.programmed }), z.2)
        | none => (fun output =>
            ((output, { sim with table := .forward input output :: sim.table }), t)) <$>
            ($ᵗ (Vector U (SpongeSize.N U)))) := by
  rcases h : sim.table.forwardLookup input with _ | output
  · rcases hk : freshSqueezeKey codec sim input with _ | key
    · simp [simulatorForward, h, hk, simulatorUniform, run_simulateQ_liftComp_coins source hcoins]
    · simp [simulatorForward, h, hk, simulatorUniform, run_simulateQ_liftComp_coins source hcoins]
  · simp [simulatorForward, h]

/-- A simulator step adds at most one table entry. -/
private theorem length_table_simulatorImpl_le {τ : Type} (codec : Codec protocol U)
    (source : QueryImpl (squeezeBlockSpec StmtIn U δ protocol + unifSpec) (StateT τ ProbComp))
    (hcoins : ∀ n, source (.inr n) = StateT.lift (query (spec := unifSpec) n))
    (q : (duplexSpongeOracle StmtIn U).Domain) (sim : SimulatorState StmtIn U δ protocol) (t : τ) :
    ∀ z ∈ support ((simulateQ source ((simulatorImpl codec q).run sim)).run t),
      z.1.2.table.length ≤ sim.table.length + 1 := by
  rcases q with stmt | input | output
  · change ∀ z ∈ support ((simulateQ source ((simulatorHash stmt).run sim)).run t), _
    rw [run_simulatorHash source hcoins]
    rcases sim.table.hashLookup stmt with _ | value <;> intro z hz <;> dsimp only at hz
    · rw [_root_.support_map] at hz
      obtain ⟨value, -, rfl⟩ := hz
      simp
    · rw [support_pure, Set.mem_singleton_iff] at hz
      simp [hz]
  · change ∀ z ∈ support ((simulateQ source ((simulatorForward codec input).run sim)).run t), _
    rw [run_simulatorForward codec source hcoins]
    rcases sim.table.forwardLookup input with _ | output
    · rcases freshSqueezeKey codec sim input with _ | key <;> intro z hz <;> dsimp only at hz
      · rw [_root_.support_map] at hz
        obtain ⟨output, -, rfl⟩ := hz
        simp
      · rw [mem_support_bind_iff] at hz
        obtain ⟨y, -, hz⟩ := hz
        rw [mem_support_bind_iff] at hz
        obtain ⟨capacity, -, hz⟩ := hz
        rw [support_pure, Set.mem_singleton_iff] at hz
        simp [hz]
    · intro z hz
      dsimp only at hz
      rw [support_pure, Set.mem_singleton_iff] at hz
      simp [hz]
  · change ∀ z ∈ support ((simulateQ source ((simulatorInverse output).run sim)).run t), _
    rw [run_simulatorInverse source hcoins]
    rcases sim.table.inverseLookup output with _ | input <;> intro z hz <;> dsimp only at hz
    · rw [_root_.support_map] at hz
      obtain ⟨input, -, rfl⟩ := hz
      simp
    · rw [support_pure, Set.mem_singleton_iff] at hz
      simp [hz]

/-- `simulatorWith` runs the simulator step and the source on the paired state. -/
theorem run_simulatorWith {τ : Type} (codec : Codec protocol U)
    (source : QueryImpl (squeezeBlockSpec StmtIn U δ protocol + unifSpec) (StateT τ ProbComp))
    (q : (duplexSpongeOracle StmtIn U).Domain) (s : SimulatorState StmtIn U δ protocol × τ) :
    ((simulatorWith codec source) q).run s =
      (fun z => (z.1.1, (z.1.2, z.2))) <$>
        (simulateQ source ((simulatorImpl codec q).run s.1)).run s.2 := by
  simp [simulatorWith]

/-- A step of `simulatorWith` adds at most one table entry. -/
private theorem length_table_simulatorWith_le {τ : Type} (codec : Codec protocol U)
    (source : QueryImpl (squeezeBlockSpec StmtIn U δ protocol + unifSpec) (StateT τ ProbComp))
    (hcoins : ∀ n, source (.inr n) = StateT.lift (query (spec := unifSpec) n))
    (q : (duplexSpongeOracle StmtIn U).Domain) (s : SimulatorState StmtIn U δ protocol × τ) :
    ∀ z ∈ support (((simulatorWith codec source) q).run s),
      z.2.1.table.length ≤ s.1.table.length + 1 := by
  intro z hz
  rw [run_simulatorWith, _root_.support_map] at hz
  obtain ⟨z, hz, rfl⟩ := hz
  exact length_table_simulatorImpl_le codec source hcoins q s.1 s.2 z hz

variable [Fintype U]

/-- A simulator step from a collision-free table of length `k` creates a capacity collision with
probability at most `(2k + 1) / |U|^C`. -/
private theorem prEvent_simulatorImpl_not_collisionFree_le {τ : Type} (codec : Codec protocol U)
    (source : QueryImpl (squeezeBlockSpec StmtIn U δ protocol + unifSpec) (StateT τ ProbComp))
    (hcoins : ∀ n, source (.inr n) = StateT.lift (query (spec := unifSpec) n))
    (q : (duplexSpongeOracle StmtIn U).Domain) (sim : SimulatorState StmtIn U δ protocol) (t : τ)
    (hcf : sim.table.CollisionFree) :
    Pr{let z ← (simulateQ source ((simulatorImpl codec q).run sim)).run t}[
      ¬ z.1.2.table.CollisionFree] ≤
      ((2 * sim.table.length + 1 : ℕ) : ℝ≥0∞) / (Fintype.card U : ℝ≥0∞) ^ SpongeSize.C U := by
  rcases q with stmt | input | output
  · change Pr{let z ← (simulateQ source ((simulatorHash stmt).run sim)).run t}[_] ≤ _
    rw [run_simulatorHash source hcoins]
    rcases h : sim.table.hashLookup stmt with _ | value
    · refine prEvent_not_collisionFree_le_of_cons _ _ (fun z => z.1.1) _ hcf [] (by simp)
        (fun x hx => ?_) ?_
      · simp only [_root_.support_map, Set.mem_image] at hx
        obtain ⟨value, -, rfl⟩ := hx
        exact ⟨.hash stmt value, rfl, rfl, rfl⟩
      · rw [prEvent_map]
        exact prEvent_uniform_capacity_mem_le _
    · simp [hcf]
  · change Pr{let z ← (simulateQ source ((simulatorForward codec input).run sim)).run t}[_] ≤ _
    rw [run_simulatorForward codec source hcoins]
    rcases h : sim.table.forwardLookup input with _ | output
    · rcases hk : freshSqueezeKey codec sim input with _ | key
      · refine prEvent_not_collisionFree_le_of_cons _ _
          (fun z => CanonicalSpongeState.capacitySegment z.1.1) _ hcf
          [CanonicalSpongeState.capacitySegment input] le_rfl (fun x hx => ?_) ?_
        · simp only [_root_.support_map, Set.mem_image] at hx
          obtain ⟨output, -, rfl⟩ := hx
          exact ⟨.forward input output, rfl, rfl, rfl⟩
        · rw [prEvent_map]
          exact prEvent_uniform_capacitySegment_mem_le _
      · refine prEvent_not_collisionFree_le_of_cons _ _
          (fun z => CanonicalSpongeState.capacitySegment z.1.1) _ hcf
          [CanonicalSpongeState.capacitySegment input] le_rfl (fun x hx => ?_) ?_
        · simp only [mem_support_bind_iff, mem_support_pure_iff] at hx
          obtain ⟨z, -, capacity, -, rfl⟩ := hx
          exact ⟨.forward input (joinSpongeState z.1 capacity), rfl, rfl, rfl⟩
        · refine prEvent_bind_le_of_forall_le _ _ _ fun z => ?_
          have hz (capacity : Vector U (SpongeSize.C U)) :
              CanonicalSpongeState.capacitySegment (joinSpongeState z.1 capacity) = capacity :=
            capacitySegment_joinSpongeState z.1 capacity
          simpa only [prEvent_norm, hz] using prEvent_uniform_capacity_mem_le (U := U)
            (sim.table.capacities ++ [input.capacitySegment])
    · simp [hcf]
  · change Pr{let z ← (simulateQ source ((simulatorInverse output).run sim)).run t}[_] ≤ _
    rw [run_simulatorInverse source hcoins]
    rcases h : sim.table.inverseLookup output with _ | input
    · refine prEvent_not_collisionFree_le_of_cons _ _
        (fun z => CanonicalSpongeState.capacitySegment z.1.1) _ hcf
        [CanonicalSpongeState.capacitySegment output] le_rfl (fun x hx => ?_) ?_
      · simp only [_root_.support_map, Set.mem_image] at hx
        obtain ⟨input, -, rfl⟩ := hx
        exact ⟨.inverse input output, rfl, rfl, rfl⟩
      · rw [prEvent_map]
        exact prEvent_uniform_capacitySegment_mem_le _
    · simp [hcf]

/-- A step of `simulatorWith` from a collision-free table of length `k` creates a capacity
collision with probability at most `(2k + 1) / |U|^C`. -/
private theorem prEvent_simulatorWith_not_collisionFree_le {τ : Type} (codec : Codec protocol U)
    (source : QueryImpl (squeezeBlockSpec StmtIn U δ protocol + unifSpec) (StateT τ ProbComp))
    (hcoins : ∀ n, source (.inr n) = StateT.lift (query (spec := unifSpec) n))
    (q : (duplexSpongeOracle StmtIn U).Domain) (s : SimulatorState StmtIn U δ protocol × τ)
    (hcf : s.1.table.CollisionFree) :
    Pr{let z ← ((simulatorWith codec source) q).run s}[¬ z.2.1.table.CollisionFree] ≤
      ((2 * s.1.table.length + 1 : ℕ) : ℝ≥0∞) / (Fintype.card U : ℝ≥0∞) ^ SpongeSize.C U := by
  rw [run_simulatorWith, prEvent_map]
  exact prEvent_simulatorImpl_not_collisionFree_le codec source hcoins q s.1 s.2 hcf

/-- The sponge queries of the hybrid interface. -/
def hybridSpongeCounts (t : ℕ ⊕ (ι ⊕ ((StmtIn ⊕ CanonicalSpongeState U ⊕
    CanonicalSpongeState U) ⊕ (StmtIn × Vector U δ × ChallengeNode plainRoles protocol)))) :
    Prop :=
  match t with
  | .inr (.inr (.inl _)) => True
  | _ => False

instance : DecidablePred (hybridSpongeCounts (ι := ι) (StmtIn := StmtIn) (U := U) (δ := δ)
    (protocol := protocol)) :=
  fun t => match t with
  | .inl _ => isFalse id
  | .inr (.inl _) => isFalse id
  | .inr (.inr (.inl _)) => isTrue trivial
  | .inr (.inr (.inr _)) => isFalse id

/-- **Collision bound in the challenge-word games.** A hybrid program with at most `q` sponge
queries leaves a capacity collision in the simulator's table with probability at most `q² / |U|^C`.
-/
theorem prEvent_playWordGame_not_collisionFree_le
    [DecidableEq (ChallengeNode plainRoles protocol)] (codec : Codec protocol U)
    (world : StatefulOracle unifSpec ambient)
    (sampler : QueryImpl (challengeWordSpec StmtIn U δ codec) ProbComp) {α : Type}
    (program : OracleComp (hybridSpec ambient StmtIn U δ codec) α) (q : ℕ)
    (hq : program.IsQueryBoundP (hybridSpongeCounts (ι := ι) (StmtIn := StmtIn) (U := U)
      (δ := δ) (protocol := protocol)) q) :
    Pr{let z ← playWordGame codec world sampler program}[¬ z.2.1.table.CollisionFree] ≤
      (q : ℝ≥0∞) ^ 2 / (Fintype.card U : ℝ≥0∞) ^ SpongeSize.C U := by
  have hcoins : ∀ n, (challengeWordSource codec sampler.withCaching) (.inr n) =
      StateT.lift (query (spec := unifSpec) n) := fun _ => rfl
  rw [playWordGame]
  refine prEvent_bind_le_of_forall_le _ _ _ fun a => ?_
  have h := prEvent_simulateQ_not_collisionFree_le
    (wordGameImpl codec world.impl sampler)
    (hybridSpongeCounts (ι := ι) (StmtIn := StmtIn) (U := U) (δ := δ) (protocol := protocol))
    (fun s => s.2.1.table) (fun t s ht z hz => ?_) (fun t s ht z hz => ?_)
    (fun t s ht hcf => ?_) program hq (a, ({}, ∅)) rfl
  · simpa using h
  · rcases t with n | t | t | key
    · simp only [add_apply_inl, wordGameImpl, HasQuery.instOfMonadLift_query, add_apply_inr,
        LawfulMonad.bind_pure_comp, QueryImpl.mk_apply, StateT.run_lift, MonadAttach.support_map,
        support_liftM, OracleQuery.input_query, OracleQuery.cont_query, Set.range_id,
        Set.image_univ, Set.mem_range] at hz
      obtain ⟨y, rfl⟩ := hz
      rfl
    · simp only [add_apply_inr, add_apply_inl, wordGameImpl, HasQuery.instOfMonadLift_query,
        LawfulMonad.bind_pure_comp, QueryImpl.mk_apply, StateT.run_mk, MonadAttach.support_map,
        Set.mem_image, MonadAttach.mem_support, Prod.exists] at hz
      obtain ⟨y, b, -, rfl⟩ := hz
      rfl
    · exact absurd trivial ht
    · simp only [add_apply_inr, add_apply_inl, wordGameImpl, HasQuery.instOfMonadLift_query,
        LawfulMonad.bind_pure_comp, QueryImpl.mk_apply, StateT.run_mk, MonadAttach.support_map,
        Set.mem_image, MonadAttach.mem_support, Prod.exists] at hz
      obtain ⟨y, b, -, rfl⟩ := hz
      rfl
  · rcases t with n | t | t | key
    · exact absurd ht id
    · exact absurd ht id
    · simp only [add_apply_inr, add_apply_inl, wordGameImpl, HasQuery.instOfMonadLift_query,
        LawfulMonad.bind_pure_comp, QueryImpl.mk_apply, StateT.run_mk, MonadAttach.support_map,
        Set.mem_image, MonadAttach.mem_support, Prod.exists] at hz
      obtain ⟨y, sim, t', hz, rfl⟩ := hz
      exact length_table_simulatorWith_le codec _ hcoins t s.2 _ hz
    · exact absurd ht id
  · rcases t with n | t | t | key
    · exact absurd ht id
    · exact absurd ht id
    · simp only [add_apply_inr, wordGameImpl, add_apply_inl, HasQuery.instOfMonadLift_query,
        LawfulMonad.bind_pure_comp, QueryImpl.mk_apply, StateT.run_mk, prEvent_map]
      exact prEvent_simulatorWith_not_collisionFree_le codec _ hcoins t s.2 hcf
    · exact absurd ht id

end Interactive.DuplexSponge
