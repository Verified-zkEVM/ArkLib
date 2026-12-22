/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen, Yuxi Zheng, Michele Orrù, Quang Dao
-/
module

public import ArkLib.Interactive.FiatShamir.DuplexSponge.Soundness.HonestOps

/-!
# Fresh sponge tables and honest chains

A lazy sponge table records hash, forward, and inverse answers. Outside a capacity collision:

* Entries sampled at fresh queries (`SpongeTable.QueriesFresh`) preserve cached answers and
  honest squeeze evaluations (`honestSqueezeInput_append`).
* Every honest evaluation follows a hash-anchored chain (`HonestSpongeChain`) whose sampled
  capacities are pairwise distinct, so the final capacity determines the statement and all earlier
  permutation inputs (`HonestSpongeChain.unique`).
* `Codec.honestSqueezeInput_eq_some_iff` characterizes honest evaluation by `runSpongeOps` on
  `Codec.opsToKey`.
-/

@[expose] public section

namespace Interactive.DuplexSponge

open OracleComp OracleSpec Interaction PFunctor FreeM Interaction.TwoParty.Lens

variable {StmtIn U : Type} [SpongeSize U]

namespace SpongeTable

/-- The capacities of an entry are capacities of the table. -/
theorem mem_capacities {table : SpongeTable StmtIn U} {entry : SpongeTableEntry StmtIn U}
    (hentry : entry ∈ table) {capacity : Vector U (SpongeSize.C U)}
    (hcapacity : capacity ∈ entry.capacities) : capacity ∈ table.capacities :=
  List.mem_flatMap.mpr ⟨entry, hentry, hcapacity⟩

/-- In a collision-free table no two entries share a sampled capacity. -/
theorem CollisionFree.eq_of_sampledCapacity_eq {table : SpongeTable StmtIn U}
    (hcf : table.CollisionFree) {first second : SpongeTableEntry StmtIn U}
    (hfirst : first ∈ table) (hsecond : second ∈ table)
    (hcapacity : first.sampledCapacity = second.sampledCapacity) : first = second := by
  induction table with
  | nil => simp at hfirst
  | cons entry older ih =>
    obtain ⟨hnew, -, hold⟩ := hcf
    have sampled_mem : ∀ e ∈ older, e.sampledCapacity ∈ capacities older := fun e he =>
      mem_capacities he (List.mem_cons_self ..)
    rcases List.mem_cons.mp hfirst with rfl | hf <;>
      rcases List.mem_cons.mp hsecond with rfl | hs
    · rfl
    · exact absurd (hcapacity ▸ sampled_mem _ hs) hnew
    · exact absurd (hcapacity ▸ sampled_mem _ hf) hnew
    · exact ih hold hf hs

end SpongeTable

section ForwardLookup

variable [DecidableEq U]

/-- A cached forward answer is recorded by a forward or inverse entry. -/
theorem SpongeTable.mem_of_forwardLookup_eq_some {table : SpongeTable StmtIn U}
    {input output : CanonicalSpongeState U} (h : table.forwardLookup input = some output) :
    SpongeTableEntry.forward input output ∈ table ∨
      SpongeTableEntry.inverse input output ∈ table := by
  induction table with
  | nil => simp [forwardLookup] at h
  | cons entry older ih =>
    rw [forwardLookup, List.findSome?_cons] at h
    cases entry with
    | hash _ _ => exact (ih h).imp (List.mem_cons_of_mem _) (List.mem_cons_of_mem _)
    | forward input' output' =>
      by_cases hinput : input' = input
      · subst hinput
        simp only [SpongeTableEntry.edge?, ite_true, Option.some.injEq] at h
        simp [h]
      · simp only [SpongeTableEntry.edge?, hinput, ite_false] at h
        exact (ih h).imp (List.mem_cons_of_mem _) (List.mem_cons_of_mem _)
    | inverse input' output' =>
      by_cases hinput : input' = input
      · subst hinput
        simp only [SpongeTableEntry.edge?, ite_true, Option.some.injEq] at h
        simp [h]
      · simp only [SpongeTableEntry.edge?, hinput, ite_false] at h
        exact (ih h).imp (List.mem_cons_of_mem _) (List.mem_cons_of_mem _)

/-- The capacity of a looked-up forward input is a capacity of the table. -/
theorem SpongeTable.input_mem_capacities_of_forwardLookup {table : SpongeTable StmtIn U}
    {input output : CanonicalSpongeState U} (h : table.forwardLookup input = some output) :
    input.capacitySegment ∈ table.capacities := by
  rcases mem_of_forwardLookup_eq_some h with hentry | hentry
  · exact mem_capacities hentry (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  · exact mem_capacities hentry (List.mem_cons_self ..)

/-- One more iterated forward lookup is a lookup followed by the remaining iterations. -/
theorem iterateLookup_succ' (table : SpongeTable StmtIn U) :
    ∀ (count : Nat) (state : CanonicalSpongeState U),
      iterateLookup table (count + 1) state =
        (table.forwardLookup state).bind (iterateLookup table count)
  | 0, state => by simp [iterateLookup]
  | count + 1, state => by
      change (iterateLookup table (count + 1) state).bind table.forwardLookup =
        (table.forwardLookup state).bind fun next =>
          (iterateLookup table count next).bind table.forwardLookup
      rw [iterateLookup_succ' table count state, Option.bind_assoc]

variable [SpongeUnit U] in
/-- The raw permutation calls of a block are `iterateLookup`. -/
theorem runSpongeOps_permute (table : SpongeTable StmtIn U) :
    ∀ (count : Nat) (sponge : CanonicalDuplexSponge U),
      (runSpongeOps table.partialPermutation sponge (List.replicate count .permute)).map
        (fun result => result.2.state) = iterateLookup table count sponge.state
  | 0, _ => rfl
  | count + 1, sponge => by
      rw [iterateLookup_succ', List.replicate_succ, runSpongeOps, spongeOpStep]
      change (((table.forwardLookup sponge.state).map _).bind _).map _ = _
      cases table.forwardLookup sponge.state with
      | none => rfl
      | some _ =>
        simp only [Option.map_some, Option.bind_some, Option.map_map]
        exact runSpongeOps_permute table count _

end ForwardLookup

variable [DecidableEq StmtIn] [DecidableEq U]

namespace SpongeTableEntry

/-- The queried side of an entry is fresh with respect to the older entries: no older hash
answer for its statement, no older edge with its forward input, or no older edge with its
inverse output. -/
def QueryFreshIn : SpongeTableEntry StmtIn U → SpongeTable StmtIn U → Prop
  | .hash stmt _, older => older.hashLookup stmt = none
  | .forward input _, older => older.forwardLookup input = none
  | .inverse _ output, older => older.inverseLookup output = none

end SpongeTableEntry

namespace SpongeTable

/-- Every entry was sampled at a query that the older entries did not answer. -/
def QueriesFresh : SpongeTable StmtIn U → Prop
  | [] => True
  | entry :: older => entry.QueryFreshIn older ∧ QueriesFresh older

/-- The empty table has only fresh queries. -/
theorem queriesFresh_nil : QueriesFresh ([] : SpongeTable StmtIn U) := trivial

omit [DecidableEq U] in
/-- A cached hash answer is recorded in the table. -/
theorem mem_of_hashLookup_eq_some {table : SpongeTable StmtIn U} {stmt : StmtIn}
    {capacity : Vector U (SpongeSize.C U)} (h : table.hashLookup stmt = some capacity) :
    SpongeTableEntry.hash stmt capacity ∈ table := by
  induction table with
  | nil => simp [hashLookup] at h
  | cons entry older ih =>
    rw [hashLookup, List.findSome?_cons] at h
    cases entry with
    | hash stmt' value =>
      by_cases hstmt : stmt' = stmt
      · subst hstmt
        simp only [ite_true, Option.some.injEq] at h
        simp [h]
      · simp only [hstmt, ite_false] at h
        exact List.mem_cons_of_mem _ (ih h)
    | forward _ _ => exact List.mem_cons_of_mem _ (ih h)
    | inverse _ _ => exact List.mem_cons_of_mem _ (ih h)

/-- Newer entries at fresh queries keep every cached hash answer. -/
theorem hashLookup_append {newer table : SpongeTable StmtIn U}
    (hfresh : QueriesFresh (newer ++ table)) {stmt : StmtIn}
    {capacity : Vector U (SpongeSize.C U)} (h : table.hashLookup stmt = some capacity) :
    (newer ++ table).hashLookup stmt = some capacity := by
  induction newer with
  | nil => exact h
  | cons entry newer ih =>
    obtain ⟨hentry, hrest⟩ := hfresh
    have hold := ih hrest
    rw [List.cons_append, hashLookup, List.findSome?_cons]
    cases entry with
    | hash stmt' value =>
      by_cases hstmt : stmt' = stmt
      · subst hstmt
        change hashLookup (newer ++ table) stmt' = none at hentry
        rw [hentry] at hold
        cases hold
      · simp only [hstmt, ite_false]
        exact hold
    | forward _ _ => exact hold
    | inverse _ _ => exact hold

/-- Newer entries at fresh queries, without a capacity collision, keep every cached permutation
answer. An inverse entry whose sampled input is an older input is a capacity collision. -/
theorem forwardLookup_append {newer table : SpongeTable StmtIn U}
    (hfresh : QueriesFresh (newer ++ table)) (hcf : CollisionFree (newer ++ table))
    {input output : CanonicalSpongeState U} (h : table.forwardLookup input = some output) :
    (newer ++ table).forwardLookup input = some output := by
  induction newer with
  | nil => exact h
  | cons entry newer ih =>
    obtain ⟨hentry, hrest⟩ := hfresh
    obtain ⟨hsampled, -, hcfrest⟩ := hcf
    have hold := ih hrest hcfrest
    rw [List.cons_append, forwardLookup, List.findSome?_cons]
    cases entry with
    | hash _ _ => exact hold
    | forward input' output' =>
      by_cases hinput : input' = input
      · subst hinput
        change forwardLookup (newer ++ table) input' = none at hentry
        rw [hentry] at hold
        cases hold
      · simp only [SpongeTableEntry.edge?, hinput, ite_false]
        exact hold
    | inverse input' output' =>
      by_cases hinput : input' = input
      · subst hinput
        exact absurd (input_mem_capacities_of_forwardLookup hold) hsampled
      · simp only [SpongeTableEntry.edge?, hinput, ite_false]
        exact hold

private theorem iterateLookup_append {newer table : SpongeTable StmtIn U}
    (hfresh : QueriesFresh (newer ++ table)) (hcf : CollisionFree (newer ++ table)) :
    ∀ (count : Nat) {state result : CanonicalSpongeState U},
      iterateLookup table count state = some result →
        iterateLookup (newer ++ table) count state = some result
  | 0, _, _, h => h
  | count + 1, _, _, h => by
      obtain ⟨mid, hmid, hstep⟩ := Option.bind_eq_some_iff.mp h
      exact Option.bind_eq_some_iff.mpr ⟨mid, iterateLookup_append hfresh hcf count hmid,
        forwardLookup_append hfresh hcf hstep⟩

end SpongeTable

variable [SpongeUnit U]

/-- Honest evaluations are stable under table growth at fresh queries, outside a capacity
collision. -/
theorem honestSqueezeInput_append {δ : Nat} {protocol : ProtocolSpec} (codec : Codec protocol U)
    {newer table : SpongeTable StmtIn U} (hfresh : SpongeTable.QueriesFresh (newer ++ table))
    (hcf : SpongeTable.CollisionFree (newer ++ table)) {key : SqueezeKey StmtIn U δ protocol}
    {input : CanonicalSpongeState U} (h : honestSqueezeInput codec table key = some input) :
    honestSqueezeInput codec (newer ++ table) key = some input := by
  have hext : ∀ state next, table.partialPermutation state = some next →
      (newer ++ table).partialPermutation state = some next := fun _ _ =>
    SpongeTable.forwardLookup_append hfresh hcf
  simp only [honestSqueezeInput, Option.bind_eq_bind, Option.bind_eq_some_iff] at h ⊢
  obtain ⟨u, hguard, capacity, hcapacity, start, hstart, sponge, hsponge, hblocks⟩ := h
  exact ⟨u, hguard, capacity, SpongeTable.hashLookup_append hfresh hcapacity, start,
    simulateQ_eq_some_of_extends hext _ hstart, sponge, simulateQ_eq_some_of_extends hext _ hsponge,
    SpongeTable.iterateLookup_append hfresh hcf _ hblocks⟩

/-! ## Honest chains -/

/-- The permutation inputs of an honest evaluation, newest first, ending at a state with the
given capacity. The first input carries the statement's hash answer, and every later input
carries the capacity of the previous forward answer. -/
inductive HonestSpongeChain (table : SpongeTable StmtIn U) :
    StmtIn → List (CanonicalSpongeState U) → Vector U (SpongeSize.C U) → Prop
  | start {stmt : StmtIn} {capacity : Vector U (SpongeSize.C U)} :
      table.hashLookup stmt = some capacity → HonestSpongeChain table stmt [] capacity
  | step {stmt : StmtIn} {calls : List (CanonicalSpongeState U)}
      {input output : CanonicalSpongeState U} :
      HonestSpongeChain table stmt calls input.capacitySegment →
        table.forwardLookup input = some output →
          HonestSpongeChain table stmt (input :: calls) output.capacitySegment

/-- A sponge operation evaluated against the table extends an honest chain by its call
inputs. -/
theorem HonestSpongeChain.spongeOpStep {table : SpongeTable StmtIn U} {stmt : StmtIn}
    {calls : List (CanonicalSpongeState U)} {sponge : CanonicalDuplexSponge U}
    (hchain : HonestSpongeChain table stmt calls sponge.state.capacitySegment) (op : SpongeOp U)
    {made : List (CanonicalSpongeState U)} {next : CanonicalDuplexSponge U}
    (hstep : spongeOpStep table.partialPermutation sponge op = some (made, next)) :
    HonestSpongeChain table stmt (made ++ calls) next.state.capacitySegment := by
  cases op with
  | write _ =>
    simp only [DuplexSponge.spongeOpStep] at hstep
    split_ifs at hstep
    · obtain ⟨_, houtput, hmade⟩ := Option.map_eq_some_iff.mp hstep
      cases hmade
      simp only [List.singleton_append]
      rw [capacitySegment_set _ (SpongeSize.R_pos U)]
      exact hchain.step houtput
    · cases hstep
      simp only [List.nil_append]
      have hlt := sponge.absorbPos.isLt
      rw [capacitySegment_set sponge.state (show (sponge.absorbPos : ℕ) < SpongeSize.R U by omega)]
      exact hchain
  | read =>
    simp only [DuplexSponge.spongeOpStep] at hstep
    split_ifs at hstep
    · obtain ⟨_, houtput, hmade⟩ := Option.map_eq_some_iff.mp hstep
      cases hmade
      exact hchain.step houtput
    · cases hstep
      exact hchain
  | permute =>
    obtain ⟨_, houtput, hmade⟩ := Option.map_eq_some_iff.mp hstep
    cases hmade
    exact hchain.step houtput

/-- Running operations against the table extends an honest chain. -/
theorem HonestSpongeChain.runSpongeOps {table : SpongeTable StmtIn U} {stmt : StmtIn} :
    ∀ (ops : List (SpongeOp U)) {calls made : List (CanonicalSpongeState U)}
      {sponge final : CanonicalDuplexSponge U},
      HonestSpongeChain table stmt calls sponge.state.capacitySegment →
        runSpongeOps table.partialPermutation sponge ops = some (made, final) →
          HonestSpongeChain table stmt (made ++ calls) final.state.capacitySegment
  | [], _, _, _, _, hchain, hrun => by
      cases hrun
      exact hchain
  | op :: ops, _, _, _, _, hchain, hrun => by
      obtain ⟨step, hstep, hrest⟩ := Option.bind_eq_some_iff.mp hrun
      obtain ⟨rest, hrun', hmade⟩ := Option.map_eq_some_iff.mp hrest
      cases hmade
      rw [List.append_assoc]
      exact HonestSpongeChain.runSpongeOps ops (hchain.spongeOpStep op hstep) hrun'

omit [SpongeUnit U] in
/-- Outside a capacity collision, the last capacity of an honest chain is sampled by its hash
answer or by a forward entry at its newest input. -/
theorem HonestSpongeChain.exists_anchor {table : SpongeTable StmtIn U} (hcf : table.CollisionFree)
    {stmt : StmtIn} {calls : List (CanonicalSpongeState U)}
    {capacity : Vector U (SpongeSize.C U)} (hchain : HonestSpongeChain table stmt calls capacity) :
    ∃ entry ∈ table, entry.sampledCapacity = capacity ∧
      match calls with
      | [] => entry = .hash stmt capacity
      | input :: _ => ∃ output, entry = .forward input output := by
  induction hchain with
  | start hlookup => exact ⟨_, SpongeTable.mem_of_hashLookup_eq_some hlookup, rfl, rfl⟩
  | @step calls input output _ hlookup ih =>
    obtain ⟨anchor, hanchor, hcapacity, hshape⟩ := ih
    rcases SpongeTable.mem_of_forwardLookup_eq_some hlookup with hentry | hentry
    · exact ⟨_, hentry, rfl, output, rfl⟩
    · have heq := hcf.eq_of_sampledCapacity_eq hentry hanchor hcapacity.symm
      cases calls with
      | nil => cases hshape.symm.trans heq.symm
      | cons _ _ =>
        obtain ⟨_, hforward⟩ := hshape
        cases hforward.symm.trans heq.symm

omit [SpongeUnit U] in
private theorem HonestSpongeChain.tail {table : SpongeTable StmtIn U} {stmt : StmtIn}
    {input : CanonicalSpongeState U} {calls : List (CanonicalSpongeState U)}
    {capacity : Vector U (SpongeSize.C U)}
    (hchain : HonestSpongeChain table stmt (input :: calls) capacity) :
    HonestSpongeChain table stmt calls input.capacitySegment := by
  cases hchain with
  | step hprev _ => exact hprev

omit [SpongeUnit U] in
/-- Outside a capacity collision, a capacity determines the honest chain ending at it and its
statement. -/
theorem HonestSpongeChain.unique {table : SpongeTable StmtIn U} (hcf : table.CollisionFree) :
    ∀ {calls₁ calls₂ : List (CanonicalSpongeState U)} {stmt₁ stmt₂ : StmtIn}
      {capacity : Vector U (SpongeSize.C U)},
      HonestSpongeChain table stmt₁ calls₁ capacity →
        HonestSpongeChain table stmt₂ calls₂ capacity →
        stmt₁ = stmt₂ ∧ calls₁ = calls₂
  | calls₁, calls₂, stmt₁, stmt₂, capacity, hchain₁, hchain₂ => by
    obtain ⟨anchor₁, hmem₁, hcap₁, hshape₁⟩ := hchain₁.exists_anchor hcf
    obtain ⟨anchor₂, hmem₂, hcap₂, hshape₂⟩ := hchain₂.exists_anchor hcf
    have heq := hcf.eq_of_sampledCapacity_eq hmem₁ hmem₂ (hcap₁.trans hcap₂.symm)
    cases calls₁ with
    | nil =>
      cases calls₂ with
      | nil =>
        rw [hshape₁, hshape₂] at heq
        cases heq
        exact ⟨rfl, rfl⟩
      | cons _ _ =>
        obtain ⟨_, hforward⟩ := hshape₂
        rw [hshape₁, hforward] at heq
        cases heq
    | cons input₁ rest₁ =>
      obtain ⟨_, hforward₁⟩ := hshape₁
      cases calls₂ with
      | nil =>
        rw [hforward₁, hshape₂] at heq
        cases heq
      | cons input₂ rest₂ =>
        obtain ⟨_, hforward₂⟩ := hshape₂
        rw [hforward₁, hforward₂] at heq
        cases heq
        obtain ⟨hstmt, hrest⟩ := HonestSpongeChain.unique hcf hchain₁.tail hchain₂.tail
        exact ⟨hstmt, by rw [hrest]⟩

/-- An honest squeeze input is the final state of the key's operations from the statement's
start sponge. -/
theorem Codec.honestSqueezeInput_eq_some_iff {δ : Nat} {protocol : ProtocolSpec}
    (codec : Codec protocol U) (table : SpongeTable StmtIn U)
    (key : SqueezeKey StmtIn U δ protocol) (input : CanonicalSpongeState U) :
    honestSqueezeInput codec table key = some input ↔
      key.block * SpongeSize.R U < codec.challengeSize key.node ∧
      ∃ capacity calls final, table.hashLookup key.stmt = some capacity ∧
        runSpongeOps table.partialPermutation (startSponge capacity)
          (Codec.opsToKey codec key) = some (calls, final) ∧ final.state = input := by
  simp only [honestSqueezeInput, saltedStart_eq, simulateQ_absorb,
    Codec.simulateQ_spongeToChallenge, Codec.opsToKey, runSpongeOps_append, ← runSpongeOps_permute]
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.map_eq_some_iff, Prod.exists]
  constructor
  · rintro ⟨_, hguard, capacity, hcapacity, _, ⟨saltCalls, _, hsalt, rfl⟩, _,
      ⟨nodeCalls, _, hnode, rfl⟩, blockCalls, final, hblocks, rfl⟩
    refine ⟨?_, capacity, _, final, hcapacity,
      ⟨_, _, ⟨_, _, hsalt, _, _, hnode, rfl⟩, _, _, hblocks, rfl⟩, rfl⟩
    by_contra hblock
    simp [hblock] at hguard
  · rintro ⟨hblock, capacity, calls, final, hcapacity,
      ⟨_, _, ⟨saltCalls, _, hsalt, nodeCalls, _, hnode, hmid⟩, blockCalls, _, hblocks, hend⟩, rfl⟩
    cases hmid
    cases hend
    exact ⟨(), by simp [hblock], capacity, hcapacity, _, ⟨_, _, hsalt, rfl⟩, _, ⟨_, _, hnode, rfl⟩,
      _, _, hblocks, rfl⟩

end Interactive.DuplexSponge
