/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen, Yuxi Zheng, Michele Orrù, Quang Dao
-/
module

public import ArkLib.Interactive.FiatShamir.DuplexSponge.Soundness.HonestParse

/-!
# Recovering honest permutation chains

The finite trace index used by BackTrack represents the recorded hash and permutation queries.
This module relates that index to the collision-free tables of the soundness games.

## Main results

* `HonestSpongeChain.backtrackChain` proves that the finite backward scan recovers every honest
  chain, with its recorded inputs and outputs, from a collision-free table.
* `SpongeTable.Records.scanRepresents` relates the backward-scan index of a full occurrence log
  to the sampled-answer table, retaining repeated and inverse queries.
* `Codec.honestSqueezeInput_of_append` shows that later collision-free samples cannot
  create a new squeeze key at an already recorded input.
* `SpongeTable.Records.backtrackSqueezeKey_ne_err` excludes backward-scan forks and cycles
  outside a capacity collision.
-/

@[expose] public section

namespace Interactive.DuplexSponge

open OracleComp OracleSpec Interaction PFunctor FreeM Interaction.TwoParty.Lens
open DuplexSpongeFS DSTraceStorage

variable {StmtIn U : Type} [SpongeSize U]

namespace SpongeTable

/-- Converting a table to a chronological log preserves hash membership. -/
@[simp] theorem hash_mem_toQueryLog (table : SpongeTable StmtIn U) (stmt : StmtIn)
    (capacity : Vector U (SpongeSize.C U)) :
    (⟨.inl stmt, capacity⟩ : Sigma (duplexSpongeOracle StmtIn U)) ∈ table.toQueryLog ↔
      .hash stmt capacity ∈ table := by
  induction table with
  | nil => simp [toQueryLog]
  | cons entry table ih =>
    cases entry <;> simp_all [toQueryLog, List.reverse_cons, or_comm]

/-- Converting a table to a chronological log preserves forward-query membership. -/
@[simp] theorem forward_mem_toQueryLog (table : SpongeTable StmtIn U)
    (input output : CanonicalSpongeState U) :
    (⟨.inr (.inl input), output⟩ : Sigma (duplexSpongeOracle StmtIn U)) ∈ table.toQueryLog ↔
      .forward input output ∈ table := by
  induction table with
  | nil => simp [toQueryLog]
  | cons entry table ih =>
    cases entry <;> simp_all [toQueryLog, List.reverse_cons, or_comm]

/-- Converting a table to a chronological log preserves inverse-query membership. -/
@[simp] theorem inverse_mem_toQueryLog (table : SpongeTable StmtIn U)
    (input output : CanonicalSpongeState U) :
    (⟨.inr (.inr output), input⟩ : Sigma (duplexSpongeOracle StmtIn U)) ∈ table.toQueryLog ↔
      .inverse input output ∈ table := by
  induction table with
  | nil => simp [toQueryLog]
  | cons entry table ih =>
    cases entry <;> simp_all [toQueryLog, List.reverse_cons, or_comm, and_comm]

/-- A collision-free table cannot record the same edge in both query directions. The sampled
side of the later entry would repeat a capacity already recorded by the earlier entry. -/
theorem CollisionFree.not_inverse_of_forward {table : SpongeTable StmtIn U}
    (hcf : table.CollisionFree) {input output : CanonicalSpongeState U}
    (hfwd : .forward input output ∈ table) : .inverse input output ∉ table := by
  intro hinv
  induction table with
  | nil => simp at hfwd
  | cons entry older ih =>
    obtain ⟨hnew, -, hold⟩ := hcf
    rcases List.mem_cons.mp hfwd with rfl | hforwardOlder
    · rcases List.mem_cons.mp hinv with hinv | hinv
      · cases hinv
      · exact hnew (mem_capacities (capacity := output.capacitySegment) hinv
          (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
    · rcases List.mem_cons.mp hinv with rfl | hinv
      · exact hnew (mem_capacities (capacity := input.capacitySegment) hforwardOlder
          (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
      · exact ih hold hforwardOlder hinv

/-- A forward answer in a collision-free table changes the capacity segment. -/
theorem CollisionFree.forward_cap_ne {table : SpongeTable StmtIn U}
    (hcf : table.CollisionFree) {input output : CanonicalSpongeState U}
    (hfwd : .forward input output ∈ table) : input.capacitySegment ≠ output.capacitySegment := by
  intro heq
  induction table with
  | nil => simp at hfwd
  | cons entry older ih =>
    rcases List.mem_cons.mp hfwd with rfl | hforwardOlder
    · exact hcf.2.1 (List.mem_singleton.mpr heq.symm)
    · exact ih hcf.2.2 hforwardOlder

variable [SpongeUnit U]

/-- Every forward edge in a collision-free table is forward-first in its chronological log. -/
theorem CollisionFree.forwardFirst {table : SpongeTable StmtIn U}
    (hcf : table.CollisionFree) {input output : CanonicalSpongeState U}
    (hfwd : .forward input output ∈ table) :
    PermutationForwardFirst table.toQueryLog input output := by
  exact PermutationForwardFirst.of_mem_of_not_inverse
    ((forward_mem_toQueryLog _ _ _).mpr hfwd)
    (fun h => hcf.not_inverse_of_forward hfwd ((inverse_mem_toQueryLog _ _ _).mp h))

variable [DecidableEq StmtIn] [DecidableEq U]

/-- The finite hash index and forward-first permutation index used by BackTrack. -/
abbrev scanIndex (table : SpongeTable StmtIn U) :
    ListBacked.DefaultTraceDelta StmtIn U :=
  let index := ListBacked.DefaultTraceDelta.ofQueryLog table.toQueryLog
  { index with p := buildForwardPermutationIndex table.toQueryLog index.p }

private theorem hash_mem_scanIndex (table : SpongeTable StmtIn U) (stmt : StmtIn)
    (capacity : Vector U (SpongeSize.C U)) :
    (stmt, capacity) ∈ TraceTableOps.entries (scanIndex table).h ↔
      .hash stmt capacity ∈ table := by
  have h := (TraceNabla.mem_entries_ofQueryLog
    (T_H := ListBacked.ListTraceTable StmtIn (Vector U (SpongeSize.C U)))
    (T_P := ListBacked.ListTraceTable (CanonicalSpongeState U) (CanonicalSpongeState U))
    table.toQueryLog).1 stmt capacity
  exact h.trans (by simp [dsHashQuery])

/-- The scan index contains exactly the permutation edges whose first query was forward.
This holds for arbitrary occurrence logs, including repeated and inverse queries. -/
theorem forward_mem_scanIndex_iff_first (table : SpongeTable StmtIn U)
    (input output : CanonicalSpongeState U) :
    (input, output) ∈ TraceTableOps.entries (scanIndex table).p ↔
      PermutationForwardFirst table.toQueryLog input output := by
  change (input, output) ∈ TraceTableOps.entries
    (buildForwardPermutationIndex table.toQueryLog
      (ListBacked.DefaultTraceDelta.ofQueryLog table.toQueryLog).p) ↔ _
  rw [mem_entries_buildForwardPermutationIndex]
  constructor
  · exact And.right
  · intro hfirst
    refine ⟨?_, hfirst⟩
    apply (TraceNabla.mem_entries_ofQueryLog
      (T_H := ListBacked.ListTraceTable StmtIn (Vector U (SpongeSize.C U)))
      (T_P := ListBacked.ListTraceTable (CanonicalSpongeState U) (CanonicalSpongeState U))
      table.toQueryLog).2 input output |>.mpr
    rcases hfirst with ⟨pre, suffix, htrace, _⟩
    exact Or.inl (by rw [htrace]; exact List.mem_append_right _ (List.mem_cons_self ..))

private theorem forward_mem_scanIndex {table : SpongeTable StmtIn U}
    (hcf : table.CollisionFree) (input output : CanonicalSpongeState U) :
    (input, output) ∈ TraceTableOps.entries (scanIndex table).p ↔
      .forward input output ∈ table := by
  change (input, output) ∈ TraceTableOps.entries
    (buildForwardPermutationIndex table.toQueryLog
      (ListBacked.DefaultTraceDelta.ofQueryLog table.toQueryLog).p) ↔ _
  rw [mem_entries_buildForwardPermutationIndex]
  constructor
  · rintro ⟨_, pre, suffix, htrace, _⟩
    apply (forward_mem_toQueryLog table input output).mp
    rw [htrace]
    exact List.mem_append_right _ (List.mem_cons_self ..)
  · intro hfwd
    refine ⟨?_, hcf.forwardFirst hfwd⟩
    apply (TraceNabla.mem_entries_ofQueryLog
      (T_H := ListBacked.ListTraceTable StmtIn (Vector U (SpongeSize.C U)))
      (T_P := ListBacked.ListTraceTable (CanonicalSpongeState U) (CanonicalSpongeState U))
      table.toQueryLog).2 input output |>.mpr
    exact Or.inl ((forward_mem_toQueryLog table input output).mpr hfwd)

/-- A finite scan index represents the hash anchors and forward-created edges of a sampled
answer table. The index may come from a longer log containing repeated query occurrences. -/
structure ScanRepresents (table : SpongeTable StmtIn U)
    (index : ListBacked.DefaultTraceDelta StmtIn U) : Prop where
  /-- Hash entries agree, independently of repeated occurrences. -/
  hash : ∀ stmt capacity, (stmt, capacity) ∈ TraceTableOps.entries index.h ↔
    .hash stmt capacity ∈ table
  /-- Only edges first created by a forward query are eligible for the backward scan. -/
  forward : ∀ input output, (input, output) ∈ TraceTableOps.entries index.p ↔
    .forward input output ∈ table

/-- Hash membership and forward-first membership suffice to identify the index of a full log
with the sampled table used by the soundness hybrids. -/
theorem ScanRepresents.of_occurrences (table occurrences : SpongeTable StmtIn U)
    (hhash : ∀ stmt capacity, .hash stmt capacity ∈ occurrences ↔
      .hash stmt capacity ∈ table)
    (hforward : ∀ input output,
      PermutationForwardFirst occurrences.toQueryLog input output ↔
        .forward input output ∈ table) : ScanRepresents table (scanIndex occurrences) := by
  constructor
  · intro stmt capacity
    exact (hash_mem_scanIndex occurrences stmt capacity).trans (hhash stmt capacity)
  · intro input output
    exact (forward_mem_scanIndex_iff_first occurrences input output).trans (hforward input output)

/-- A collision-free sampled table represents its own backward-scan index. -/
theorem scanIndex_represents {table : SpongeTable StmtIn U}
    (hcf : table.CollisionFree) : ScanRepresents table (scanIndex table) :=
  ⟨hash_mem_scanIndex table, forward_mem_scanIndex hcf⟩

private theorem predecessorCandidates_hash {table : SpongeTable StmtIn U}
    (hcf : table.CollisionFree) {index : ListBacked.DefaultTraceDelta StmtIn U}
    (hindex : ScanRepresents table index) {stmt : StmtIn} {capacity : Vector U (SpongeSize.C U)}
    (hhash : .hash stmt capacity ∈ table) :
    Backtrack.predecessorCandidates index capacity = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro pair hpair
  obtain ⟨hmem, hcap⟩ := (Backtrack.mem_predecessorCandidates_iff _ _ _).mp hpair
  have hfwd := (hindex.forward pair.1 pair.2).mp hmem
  have heq := hcf.eq_of_sampledCapacity_eq hfwd hhash hcap
  cases heq

private theorem hashAnchorCandidates_hash {table : SpongeTable StmtIn U}
    (hcf : table.CollisionFree) {index : ListBacked.DefaultTraceDelta StmtIn U}
    (hindex : ScanRepresents table index) {stmt : StmtIn} {capacity : Vector U (SpongeSize.C U)}
    (hhash : .hash stmt capacity ∈ table) :
    Backtrack.hashAnchorCandidates index capacity = [stmt] := by
  apply List.Perm.eq_singleton
  apply (List.perm_ext_iff_of_nodup (List.nodup_dedup _) (by simp)).mpr
  intro other
  change other ∈ Backtrack.hashAnchorCandidates index capacity ↔ other ∈ [stmt]
  rw [Backtrack.mem_hashAnchorCandidates_iff, hindex.hash, List.mem_singleton]
  constructor
  · intro hother
    exact SpongeTableEntry.hash.inj (hcf.eq_of_sampledCapacity_eq hother hhash rfl) |>.1
  · rintro rfl
    exact hhash

private theorem predecessorCandidates_forward {table : SpongeTable StmtIn U}
    (hcf : table.CollisionFree) {index : ListBacked.DefaultTraceDelta StmtIn U}
    (hindex : ScanRepresents table index) {input output : CanonicalSpongeState U}
    (hfwd : .forward input output ∈ table) :
    Backtrack.predecessorCandidates index output.capacitySegment =
      [(input, output)] := by
  apply List.Perm.eq_singleton
  apply (List.perm_ext_iff_of_nodup (List.nodup_dedup _) (by simp)).mpr
  intro pair
  change pair ∈ Backtrack.predecessorCandidates index output.capacitySegment ↔
    pair ∈ [(input, output)]
  rw [Backtrack.mem_predecessorCandidates_iff, hindex.forward, List.mem_singleton]
  constructor
  · rintro ⟨hpair, hcap⟩
    have heq := hcf.eq_of_sampledCapacity_eq hpair hfwd hcap
    obtain ⟨hin, hout⟩ := SpongeTableEntry.forward.inj heq
    exact Prod.ext hin hout
  · rintro rfl
    exact ⟨hfwd, rfl⟩

end SpongeTable

variable [SpongeUnit U] [DecidableEq StmtIn] [DecidableEq U]

omit [SpongeUnit U] in
/-- A forward lookup reached from a hash-anchored chain cannot use an inverse-created edge
outside a capacity collision. -/
theorem HonestSpongeChain.forward_mem {table : SpongeTable StmtIn U}
    (hcf : table.CollisionFree) {stmt : StmtIn} {calls : List (CanonicalSpongeState U)}
    {input output : CanonicalSpongeState U}
    (hchain : HonestSpongeChain table stmt calls input.capacitySegment)
    (hlookup : table.forwardLookup input = some output) : .forward input output ∈ table := by
  rcases SpongeTable.mem_of_forwardLookup_eq_some hlookup with hfwd | hinv
  · exact hfwd
  · obtain ⟨anchor, hanchor, hcapacity, hshape⟩ := hchain.exists_anchor hcf
    have heq := hcf.eq_of_sampledCapacity_eq hinv hanchor hcapacity.symm
    cases calls with
    | nil => cases hshape.symm.trans heq.symm
    | cons _ _ =>
      obtain ⟨_, hforward⟩ := hshape
      cases hforward.symm.trans heq.symm

private theorem HonestSpongeChain.scanPrefixWithIndex {table : SpongeTable StmtIn U}
    (hcf : table.CollisionFree) {index : ListBacked.DefaultTraceDelta StmtIn U}
    (hindex : SpongeTable.ScanRepresents table index) {stmt : StmtIn}
    {calls : List (CanonicalSpongeState U)}
    {capacity : Vector U (SpongeSize.C U)}
    (hchain : HonestSpongeChain table stmt calls capacity) :
    ∃ pairs : List (CanonicalSpongeState U × CanonicalSpongeState U),
      pairs.map Prod.fst = calls ∧
      (∀ pair ∈ pairs, table.forwardLookup pair.1 = some pair.2) ∧
      ∀ current : CanonicalSpongeState U, current.capacitySegment = capacity →
        Backtrack.HonestScanPrefix index stmt pairs current := by
  induction hchain with
  | start hlookup =>
    have hhash := SpongeTable.mem_of_hashLookup_eq_some hlookup
    refine ⟨[], rfl, by simp, fun current hcap => .anchor ?_ ?_⟩
    · rw [hcap]
      exact SpongeTable.predecessorCandidates_hash hcf hindex hhash
    · rw [hcap]
      exact SpongeTable.hashAnchorCandidates_hash hcf hindex hhash
  | @step calls input output hprev hlookup ih =>
    obtain ⟨pairs, hpairs, hlookups, hprefix⟩ := ih
    have hfwd := hprev.forward_mem hcf hlookup
    refine ⟨(input, output) :: pairs, by simp [hpairs], ?_, fun current hcap =>
      .step ?_ (hcf.forward_cap_ne hfwd) (hprefix input rfl)⟩
    · intro pair hpair
      rcases List.mem_cons.mp hpair with rfl | hpair
      · exact hlookup
      · exact hlookups pair hpair
    · rw [hcap]
      exact SpongeTable.predecessorCandidates_forward hcf hindex hfwd

omit [SpongeUnit U] in
/-- Each queried input is reached by a strictly shorter prefix of the honest chain. -/
theorem HonestSpongeChain.prefix_of_mem {table : SpongeTable StmtIn U} {stmt : StmtIn}
    {calls : List (CanonicalSpongeState U)} {capacity : Vector U (SpongeSize.C U)}
    (hchain : HonestSpongeChain table stmt calls capacity)
    {input : CanonicalSpongeState U} (hmem : input ∈ calls) :
    ∃ previous, previous.length < calls.length ∧
      HonestSpongeChain table stmt previous input.capacitySegment := by
  induction hchain with
  | start _ => simp at hmem
  | @step calls current output hprev _ ih =>
    rcases List.mem_cons.mp hmem with rfl | hmem
    · exact ⟨calls, by simp, hprev⟩
    · obtain ⟨previous, hlen, hprefix⟩ := ih hmem
      exact ⟨previous, by simp only [List.length_cons]; omega, hprefix⟩

omit [SpongeUnit U] in
/-- The final capacity of a collision-free honest chain has not appeared at an earlier input. -/
theorem HonestSpongeChain.capacity_not_mem {table : SpongeTable StmtIn U}
    (hcf : table.CollisionFree) {stmt : StmtIn} {calls : List (CanonicalSpongeState U)}
    {capacity : Vector U (SpongeSize.C U)}
    (hchain : HonestSpongeChain table stmt calls capacity) :
    capacity ∉ calls.map CanonicalSpongeState.capacitySegment := by
  rintro hmem
  obtain ⟨input, hinput, hcapacity⟩ := List.mem_map.mp hmem
  obtain ⟨previous, hlen, hprefix⟩ := hchain.prefix_of_mem hinput
  rw [hcapacity] at hprefix
  have heq := (hchain.unique hcf hprefix).2
  rw [heq] at hlen
  exact Nat.lt_irrefl _ hlen

omit [SpongeUnit U] in
/-- Collision-free honest chains visit each capacity at most once. -/
theorem HonestSpongeChain.capacities_nodup {table : SpongeTable StmtIn U}
    (hcf : table.CollisionFree) {stmt : StmtIn} {calls : List (CanonicalSpongeState U)}
    {capacity : Vector U (SpongeSize.C U)}
    (hchain : HonestSpongeChain table stmt calls capacity) :
    (calls.map CanonicalSpongeState.capacitySegment).Nodup := by
  induction hchain with
  | start _ => simp
  | step hprev _ ih =>
    exact List.nodup_cons.mpr ⟨hprev.capacity_not_mem hcf, ih⟩

omit [SpongeUnit U] in
/-- Every honest permutation step consumes a distinct recorded sampled capacity. Thus the
finite trace length supplies sufficient fuel for the backwards scan. -/
theorem HonestSpongeChain.length_lt {table : SpongeTable StmtIn U}
    (hcf : table.CollisionFree) {stmt : StmtIn} {calls : List (CanonicalSpongeState U)}
    {capacity : Vector U (SpongeSize.C U)}
    (hchain : HonestSpongeChain table stmt calls capacity) : calls.length < table.length := by
  have hnodup : (capacity :: calls.map CanonicalSpongeState.capacitySegment).Nodup :=
    List.nodup_cons.mpr ⟨hchain.capacity_not_mem hcf, hchain.capacities_nodup hcf⟩
  have hsubset : capacity :: calls.map CanonicalSpongeState.capacitySegment ⊆
      table.map SpongeTableEntry.sampledCapacity := by
    intro cap hcap
    rcases List.mem_cons.mp hcap with rfl | hcap
    · obtain ⟨entry, hentry, heq, _⟩ := hchain.exists_anchor hcf
      exact List.mem_map.mpr ⟨entry, hentry, heq⟩
    · obtain ⟨input, hinput, rfl⟩ := List.mem_map.mp hcap
      obtain ⟨previous, _, hprefix⟩ := hchain.prefix_of_mem hinput
      obtain ⟨entry, hentry, heq, _⟩ := hprefix.exists_anchor hcf
      exact List.mem_map.mpr ⟨entry, hentry, heq⟩
  have hlen := hnodup.length_le_of_subset hsubset
  simp only [List.length_cons, List.length_map] at hlen
  omega

/-- BackTrack recovers an honest chain from any trace index representing its sampled table.
Repeated queries may enlarge the trace; the scan budget still covers the whole honest chain. -/
theorem HonestSpongeChain.backtrackChain_of_index {table : SpongeTable StmtIn U}
    (hcf : table.CollisionFree)
    (trace : QueryLog (duplexSpongeOracle StmtIn U))
    (index : ListBacked.DefaultTraceDelta StmtIn U)
    (hsub : index.IsSubsetOfQueryLog trace)
    (hindex : SpongeTable.ScanRepresents table
      { index with p := buildForwardPermutationIndex trace index.p })
    (hlen : table.length ≤ trace.length) {stmt : StmtIn} {calls : List (CanonicalSpongeState U)}
    {input : CanonicalSpongeState U}
    (hchain : HonestSpongeChain table stmt calls input.capacitySegment) :
    ∃ seq : Backtrack.BacktrackSequence trace input,
      Backtrack.backtrackChain trace index hsub input = .some seq ∧
      seq.stmt = stmt ∧ seq.inputState = calls.reverse ++ [input] ∧
      List.Forall₂ (fun state output => table.forwardLookup state = some output)
        calls.reverse seq.outputState := by
  obtain ⟨pairs, hpairs, hlookups, hprefix⟩ := hchain.scanPrefixWithIndex hcf hindex
  have hfuel : pairs.length < trace.length + 1 := by
    have hchainLength := hchain.length_lt hcf
    have hcount := congrArg List.length hpairs
    simp only [List.length_map] at hcount
    omega
  have hfresh : ∀ pair ∈ pairs, pair.1.capacitySegment ≠ input.capacitySegment := by
    intro pair hpair heq
    apply hchain.capacity_not_mem hcf
    rw [← hpairs, List.map_map]
    exact List.mem_map.mpr ⟨pair, hpair, heq⟩
  have hnodup : (pairs.map fun pair => pair.1.capacitySegment).Nodup := by
    simpa only [← hpairs, List.map_map, Function.comp_def] using hchain.capacities_nodup hcf
  obtain ⟨seq, hscan, hstmt, hinputs, houtputs⟩ :=
    Backtrack.linearScanBackwards_top_of_honestScanPrefix
      hsub.forwardIndex
      (hprefix input rfl) hfuel hfresh hnodup
  refine ⟨seq, ?_, hstmt, ?_, ?_⟩
  · unfold Backtrack.backtrackChain
    rw [hscan]
  · simpa only [Backtrack.HonestScanPrefix.inputStates, hpairs] using hinputs
  · rw [houtputs, ← hpairs]
    change List.Forall₂ _ (pairs.map Prod.fst).reverse (pairs.map Prod.snd).reverse
    apply List.rel_reverse
    clear hscan hprefix hfuel hfresh hnodup hpairs hinputs houtputs
    induction pairs with
    | nil => exact .nil
    | cons pair pairs ih =>
      exact .cons (hlookups pair (List.mem_cons_self ..))
        (ih (fun item hitem => hlookups item (List.mem_cons_of_mem _ hitem)))


/-- BackTrack recovers the recorded chain of an honest sponge input. Collision freedom supplies
unique predecessors, excludes cycles, and bounds the number of scan steps by the trace length. -/
theorem HonestSpongeChain.backtrackChain {table : SpongeTable StmtIn U}
    (hcf : table.CollisionFree) {stmt : StmtIn} {calls : List (CanonicalSpongeState U)}
    {input : CanonicalSpongeState U}
    (hchain : HonestSpongeChain table stmt calls input.capacitySegment) :
    ∃ seq : Backtrack.BacktrackSequence table.toQueryLog input,
      Backtrack.backtrackChain table.toQueryLog
        (ListBacked.DefaultTraceDelta.ofQueryLog table.toQueryLog)
        (TraceNabla.ofQueryLog_isSubset table.toQueryLog) input = .some seq ∧
      seq.stmt = stmt ∧ seq.inputState = calls.reverse ++ [input] ∧
      List.Forall₂ (fun state output => table.forwardLookup state = some output)
        calls.reverse seq.outputState := by
  exact hchain.backtrackChain_of_index hcf table.toQueryLog
    (ListBacked.DefaultTraceDelta.ofQueryLog table.toQueryLog)
    (TraceNabla.ofQueryLog_isSubset table.toQueryLog)
    (SpongeTable.scanIndex_represents hcf)
    (by simp [SpongeTable.toQueryLog])

end Interactive.DuplexSponge

/-! ## Repeated query occurrences and sampled tables -/

namespace Interactive.DuplexSponge.SpongeTable
open OracleComp OracleSpec DuplexSpongeFS DSTraceStorage
variable {StmtIn U : Type} [SpongeSize U]
  [DecidableEq StmtIn] [DecidableEq U]

/-- One public query occurrence and its update to the sampled-answer table. Cache hits
append an occurrence but leave the sampled table unchanged. -/
inductive Recorded : SpongeTable StmtIn U → SpongeTableEntry StmtIn U →
    SpongeTable StmtIn U → Prop where
  /-- Reuse a cached hash answer. -/
  | hash_cached {table stmt capacity} (h : table.hashLookup stmt = some capacity) :
      Recorded table (.hash stmt capacity) table
  /-- Sample the first answer at this hash key. -/
  | hash_fresh {table stmt capacity} (h : table.hashLookup stmt = none) :
      Recorded table (.hash stmt capacity) (.hash stmt capacity :: table)
  /-- Reuse a recorded permutation edge. -/
  | forward_cached {table input output} (h : table.forwardLookup input = some output) :
      Recorded table (.forward input output) table
  /-- Sample the first answer at this forward input. -/
  | forward_fresh {table input output} (h : table.forwardLookup input = none) :
      Recorded table (.forward input output) (.forward input output :: table)
  /-- Reuse a recorded inverse edge. -/
  | inverse_cached {table input output} (h : table.inverseLookup output = some input) :
      Recorded table (.inverse input output) table
  /-- Sample the first answer at this inverse output. -/
  | inverse_fresh {table input output} (h : table.inverseLookup output = none) :
      Recorded table (.inverse input output) (.inverse input output :: table)

/-- The full occurrence log and sampled table arise from the same sequence of queries.
Both lists store the newest entry first. -/
inductive Records : SpongeTable StmtIn U → SpongeTable StmtIn U → Prop where
  /-- No queries have been made. -/
  | nil : Records [] []
  /-- Record the next public query and its table update. -/
  | cons {occurrences table next entry}
      (tail : Records occurrences table) (step : Recorded table entry next) :
      Records (entry :: occurrences) next

/-- A recorded occurrence determines its sampled-table update uniquely. -/
theorem Recorded.functional {table a b : SpongeTable StmtIn U}
    {entry : SpongeTableEntry StmtIn U} (ha : Recorded table entry a)
    (hb : Recorded table entry b) : a = b := by
  cases ha <;> cases hb <;> simp_all

/-- A recorded occurrence only prepends a fresh answer or preserves the sampled table. -/
theorem Recorded.extends {table next : SpongeTable StmtIn U}
    {entry : SpongeTableEntry StmtIn U} (h : Recorded table entry next) :
    ∃ newer, next = newer ++ table := by
  cases h <;> first | exact ⟨[], rfl⟩ | exact ⟨[_], rfl⟩

/-- One occurrence log determines one sampled-answer table. -/
theorem Records.functional {occurrences a b : SpongeTable StmtIn U}
    (ha : Records occurrences a) (hb : Records occurrences b) : a = b := by
  induction ha generalizing b with
  | nil => cases hb; rfl
  | cons h step ih =>
    cases hb with
    | cons h' step' =>
      have heq := ih h'
      subst heq
      exact step.functional step'

/-- The sampled table is a subsequence of the full occurrence log. Cache hits add no samples. -/
theorem Records.sampled_sublist {occurrences table : SpongeTable StmtIn U}
    (h : Records occurrences table) : table.Sublist occurrences := by
  induction h with
  | nil => exact .refl []
  | cons h step ih =>
    cases step with
    | hash_cached | forward_cached | inverse_cached => exact .cons _ ih
    | hash_fresh | forward_fresh | inverse_fresh => exact .cons_cons _ ih

/-- A suffix of the occurrence log records a suffix of the final sampled table. -/
theorem Records.split_append {newer occurrences table : SpongeTable StmtIn U}
    (h : Records (newer ++ occurrences) table) :
    ∃ before added, Records occurrences before ∧ table = added ++ before := by
  induction newer generalizing table with
  | nil => exact ⟨table, [], h, rfl⟩
  | cons entry newer ih =>
    cases h with
    | cons h step =>
      obtain ⟨before, added, hbefore, heq⟩ := ih h
      obtain ⟨head, rfl⟩ := step.extends
      exact ⟨before, head ++ added, hbefore, by rw [heq, List.append_assoc]⟩


omit [DecidableEq StmtIn] in
private theorem pair_mem_of_forwardLookup {table : SpongeTable StmtIn U}
    {input output : CanonicalSpongeState U} (h : table.forwardLookup input = some output) :
    (input, output) ∈ table.filterMap SpongeTableEntry.edge? := by
  obtain ⟨entry, hmem, hanswer⟩ := List.exists_of_findSome?_eq_some h
  apply List.mem_filterMap.mpr
  refine ⟨entry, hmem, ?_⟩
  cases entry with
  | hash _ _ => simp [SpongeTableEntry.edge?] at hanswer
  | forward a b | inverse a b =>
    simp only [SpongeTableEntry.edge?] at hanswer ⊢
    split_ifs at hanswer with ha
    · cases ha; cases hanswer; rfl

omit [DecidableEq StmtIn] in
private theorem pair_mem_of_inverseLookup {table : SpongeTable StmtIn U}
    {input output : CanonicalSpongeState U} (h : table.inverseLookup output = some input) :
    (input, output) ∈ table.filterMap SpongeTableEntry.edge? := by
  obtain ⟨entry, hmem, hanswer⟩ := List.exists_of_findSome?_eq_some h
  apply List.mem_filterMap.mpr
  refine ⟨entry, hmem, ?_⟩
  cases entry with
  | hash _ _ => simp [SpongeTableEntry.edge?] at hanswer
  | forward a b | inverse a b =>
    simp only [SpongeTableEntry.edge?] at hanswer ⊢
    split_ifs at hanswer with hb
    · cases hb; cases hanswer; rfl

omit [DecidableEq StmtIn] in
private theorem pair_not_mem_of_forwardLookup_none {table : SpongeTable StmtIn U}
    {input output : CanonicalSpongeState U} (h : table.forwardLookup input = none) :
    (input, output) ∉ table.filterMap SpongeTableEntry.edge? := by
  rintro hmem
  obtain ⟨entry, hentry, hedge⟩ := List.mem_filterMap.mp hmem
  have hnone := (List.findSome?_eq_none_iff.mp h) entry hentry
  simp [hedge] at hnone

omit [DecidableEq StmtIn] in
private theorem pair_not_mem_of_inverseLookup_none {table : SpongeTable StmtIn U}
    {input output : CanonicalSpongeState U} (h : table.inverseLookup output = none) :
    (input, output) ∉ table.filterMap SpongeTableEntry.edge? := by
  rintro hmem
  obtain ⟨entry, hentry, hedge⟩ := List.mem_filterMap.mp hmem
  have hnone := (List.findSome?_eq_none_iff.mp h) entry hentry
  simp [hedge] at hnone

/-- A single query adds at most one sampled entry. -/
theorem Recorded.length_le {table next : SpongeTable StmtIn U}
    {entry : SpongeTableEntry StmtIn U} (h : Recorded table entry next) :
    next.length ≤ table.length + 1 := by
  cases h <;> simp

/-- Every sampled answer has a public query occurrence. -/
theorem Records.length_le {occurrences table : SpongeTable StmtIn U}
    (h : Records occurrences table) : table.length ≤ occurrences.length := by
  induction h with
  | nil => simp
  | cons _ step ih => have hstep := step.length_le; simp only [List.length_cons]; omega

/-- Repeated hash occurrences do not change the recorded hash anchors. -/
theorem Records.hash_mem {occurrences table : SpongeTable StmtIn U}
    (h : Records occurrences table) (stmt : StmtIn) (capacity : Vector U (SpongeSize.C U)) :
    .hash stmt capacity ∈ occurrences ↔ .hash stmt capacity ∈ table := by
  induction h with
  | nil => rfl
  | @cons occurrences table next entry htail step ih =>
    cases step with
    | hash_cached hc =>
      have hmem := mem_of_hashLookup_eq_some hc
      simp only [List.mem_cons, ih]
      constructor
      · rintro (h | h)
        · exact h ▸ hmem
        · exact h
      · exact Or.inr
    | hash_fresh => simp only [List.mem_cons, ih]
    | forward_cached => simp [ih]
    | forward_fresh => simp [ih]
    | inverse_cached => simp [ih]
    | inverse_fresh => simp [ih]

/-- Hash lookup agrees between the full log and sampled table. -/
theorem Records.hashLookup_eq {occurrences table : SpongeTable StmtIn U}
    (h : Records occurrences table) (stmt : StmtIn) :
    occurrences.hashLookup stmt = table.hashLookup stmt := by
  induction h with
  | nil => rfl
  | @cons occurrences table next entry htail step ih =>
    cases step with
    | @hash_cached stmt' capacity hc =>
      by_cases hstmt : stmt' = stmt
      · subst stmt'
        simpa [hashLookup] using hc.symm
      · simpa [hashLookup, hstmt] using ih
    | @hash_fresh stmt' capacity hc =>
      by_cases hstmt : stmt' = stmt
      · subst stmt'; simp [hashLookup]
      · simpa [hashLookup, hstmt] using ih
    | forward_cached => simpa only [hashLookup, List.findSome?_cons] using ih
    | forward_fresh => simpa only [hashLookup, List.findSome?_cons] using ih
    | inverse_cached => simpa only [hashLookup, List.findSome?_cons] using ih
    | inverse_fresh => simpa only [hashLookup, List.findSome?_cons] using ih

/-- Both tables contain the same normalized permutation edges. -/
theorem Records.pair_mem {occurrences table : SpongeTable StmtIn U}
    (h : Records occurrences table) (input output : CanonicalSpongeState U) :
    (input, output) ∈ occurrences.filterMap SpongeTableEntry.edge? ↔
      (input, output) ∈ table.filterMap SpongeTableEntry.edge? := by
  induction h with
  | nil => rfl
  | @cons occurrences table next entry htail step ih =>
    cases step with
    | hash_cached => simpa [SpongeTableEntry.edge?] using ih
    | hash_fresh => simpa [SpongeTableEntry.edge?] using ih
    | forward_cached hc =>
      have hmem := pair_mem_of_forwardLookup hc
      simp only [List.filterMap_cons, SpongeTableEntry.edge?, List.mem_cons, ih]
      constructor
      · rintro (heq | h)
        · exact heq ▸ hmem
        · exact h
      · exact Or.inr
    | inverse_cached hc =>
      have hmem := pair_mem_of_inverseLookup hc
      simp only [List.filterMap_cons, SpongeTableEntry.edge?, List.mem_cons, ih]
      constructor
      · rintro (heq | h)
        · exact heq ▸ hmem
        · exact h
      · exact Or.inr
    | forward_fresh => simp only [List.filterMap_cons, SpongeTableEntry.edge?, List.mem_cons, ih]
    | inverse_fresh => simp only [List.filterMap_cons, SpongeTableEntry.edge?, List.mem_cons, ih]

/-- Every sampled entry was fresh when it was recorded. -/
theorem Records.queriesFresh {occurrences table : SpongeTable StmtIn U}
    (h : Records occurrences table) : table.QueriesFresh := by
  induction h with
  | nil => trivial
  | cons _ step ih =>
    cases step with
    | hash_cached | forward_cached | inverse_cached => exact ih
    | hash_fresh hf | forward_fresh hf | inverse_fresh hf => exact ⟨hf, ih⟩

variable [SpongeUnit U]

omit [DecidableEq StmtIn] [DecidableEq U] in
private theorem normalizedPairs_toQueryLog (table : SpongeTable StmtIn U) :
    normalizedPermutationPairs table.toQueryLog =
      (table.filterMap SpongeTableEntry.edge?).reverse := by
  unfold normalizedPermutationPairs toQueryLog
  rw [List.filterMap_map, List.filterMap_reverse]
  congr 1
  apply List.filterMap_congr
  intro entry _
  cases entry <;> rfl

private theorem first_false_of_absent (log : DuplexSpongeTrace StmtIn U)
    (input output : CanonicalSpongeState U)
    (h : (input, output) ∉ normalizedPermutationPairs log) :
    isPermutationForwardFirst log input output = false := by
  induction log with
  | nil => rfl
  | cons entry rest ih =>
    simp only [normalizedPermutationPairs_cons, List.mem_append, Option.mem_toList,
      not_or] at h
    simp [isPermutationForwardFirst, h.1, ih h.2]

private theorem first_hash (table : SpongeTable StmtIn U) (stmt : StmtIn)
    (capacity : Vector U (SpongeSize.C U)) (input output : CanonicalSpongeState U) :
    isPermutationForwardFirst (toQueryLog (.hash stmt capacity :: table)) input output =
      isPermutationForwardFirst table.toQueryLog input output := by
  simp only [toQueryLog, List.reverse_cons, List.map_append, List.map_cons, List.map_nil]
  change isPermutationForwardFirst (table.toQueryLog ++ [⟨.inl stmt, capacity⟩]) _ _ =
    isPermutationForwardFirst table.toQueryLog input output
  rw [isPermutationForwardFirst_append]
  split_ifs with h
  · rfl
  · rw [first_false_of_absent _ _ _ h]
    rfl

private theorem first_inverse (table : SpongeTable StmtIn U)
    (a b input output : CanonicalSpongeState U) :
    isPermutationForwardFirst (toQueryLog (.inverse a b :: table)) input output =
      isPermutationForwardFirst table.toQueryLog input output := by
  simp only [toQueryLog, List.reverse_cons, List.map_append, List.map_cons, List.map_nil]
  change isPermutationForwardFirst (table.toQueryLog ++ [⟨.inr (.inr b), a⟩]) _ _ =
    isPermutationForwardFirst table.toQueryLog input output
  rw [isPermutationForwardFirst_append]
  split_ifs with h
  · rfl
  · rw [first_false_of_absent _ _ _ h]
    simp [isPermutationForwardFirst, normalizedPermutationPair?]

private theorem first_forward (table : SpongeTable StmtIn U)
    (a b input output : CanonicalSpongeState U) :
    isPermutationForwardFirst (toQueryLog (.forward a b :: table)) input output =
      if (input, output) ∈ table.filterMap SpongeTableEntry.edge? then
        isPermutationForwardFirst table.toQueryLog input output
      else decide (a = input ∧ b = output) := by
  simp only [toQueryLog, List.reverse_cons, List.map_append, List.map_cons, List.map_nil]
  change isPermutationForwardFirst (table.toQueryLog ++ [⟨.inr (.inl a), b⟩]) _ _ = _
  rw [isPermutationForwardFirst_append, normalizedPairs_toQueryLog]
  simp [isPermutationForwardFirst, normalizedPermutationPair?, toQueryLog]

/-- An edge was first queried forward exactly when the sampled table records it as forward. -/
theorem Records.forwardFirst {occurrences table : SpongeTable StmtIn U}
    (h : Records occurrences table) (input output : CanonicalSpongeState U) :
    PermutationForwardFirst occurrences.toQueryLog input output ↔
      .forward input output ∈ table := by
  rw [← isPermutationForwardFirst_eq_true_iff]
  induction h with
  | nil => simp [toQueryLog, isPermutationForwardFirst]
  | @cons occurrences table next entry htail step ih =>
    cases step with
    | hash_cached => simpa only [first_hash] using ih
    | hash_fresh => simpa only [first_hash, List.mem_cons, reduceCtorEq, false_or] using ih
    | inverse_cached => simpa only [first_inverse] using ih
    | inverse_fresh => simpa only [first_inverse, List.mem_cons, reduceCtorEq, false_or] using ih
    | @forward_cached a b hc =>
      have hmem := (htail.pair_mem a b).mpr (pair_mem_of_forwardLookup hc)
      rw [first_forward]
      by_cases htarget : (input, output) ∈ occurrences.filterMap SpongeTableEntry.edge?
      · simpa only [ite_eq_left htarget] using ih
      · have hne : ¬ (a = input ∧ b = output) := by
          rintro ⟨rfl, rfl⟩
          exact htarget hmem
        have hfalse := first_false_of_absent occurrences.toQueryLog input output
          (by simpa only [normalizedPairs_toQueryLog, List.mem_reverse] using htarget)
        simpa [htarget, hne, hfalse] using ih
    | @forward_fresh a b hf =>
      rw [first_forward]
      by_cases heq : a = input ∧ b = output
      · obtain ⟨rfl, rfl⟩ := heq
        have habsent := (htail.pair_mem a b).not.mpr
          (pair_not_mem_of_forwardLookup_none hf)
        simp [habsent]
      · have hentry : SpongeTableEntry.forward (StmtIn := StmtIn) input output ≠ .forward a b := by
          intro hentry
          have hpair := SpongeTableEntry.forward.inj hentry
          exact heq ⟨hpair.1.symm, hpair.2.symm⟩
        simp only [List.mem_cons, hentry, false_or]
        by_cases htarget : (input, output) ∈ occurrences.filterMap SpongeTableEntry.edge?
        · simpa only [ite_eq_left htarget] using ih
        · have hfalse := first_false_of_absent occurrences.toQueryLog input output
            (by simpa only [normalizedPairs_toQueryLog, List.mem_reverse] using htarget)
          simpa [htarget, heq, hfalse] using ih

/-- The backward-scan index of the full occurrence log represents the sampled table. -/
theorem Records.scanRepresents {occurrences table : SpongeTable StmtIn U}
    (h : Records occurrences table) : ScanRepresents table (scanIndex occurrences) :=
  ScanRepresents.of_occurrences table occurrences h.hash_mem h.forwardFirst

end Interactive.DuplexSponge.SpongeTable

/-! ## Stability under later queries -/

namespace Interactive.DuplexSponge

variable {StmtIn U : Type} [SpongeSize U] [DecidableEq StmtIn] [DecidableEq U]

namespace SpongeTable
omit [DecidableEq StmtIn] [DecidableEq U] in
/-- Removing newer samples preserves collision freedom. -/
theorem CollisionFree.of_append {newer table : SpongeTable StmtIn U}
    (h : CollisionFree (newer ++ table)) : table.CollisionFree := by
  induction newer with
  | nil => exact h
  | cons entry newer ih => exact ih h.2.2

/-- Removing newer samples preserves query freshness. -/
theorem QueriesFresh.of_append {newer table : SpongeTable StmtIn U}
    (h : QueriesFresh (newer ++ table)) : table.QueriesFresh := by
  induction newer with
  | nil => exact h
  | cons entry newer ih => exact ih h.2

omit [DecidableEq StmtIn] [DecidableEq U] in
/-- A later sampled capacity cannot equal any capacity recorded earlier. -/
theorem CollisionFree.sampledCapacity_not_mem_older {newer table : SpongeTable StmtIn U}
    (h : CollisionFree (newer ++ table)) {entry : SpongeTableEntry StmtIn U}
    (hentry : entry ∈ newer) : entry.sampledCapacity ∉ table.capacities := by
  induction newer with
  | nil => simp at hentry
  | cons first newer ih =>
    rcases List.mem_cons.mp hentry with rfl | hentry
    · intro hcap
      apply h.1
      obtain ⟨old, hold, hcapacity⟩ := List.mem_flatMap.mp hcap
      exact List.mem_flatMap.mpr ⟨old, List.mem_append_right newer hold, hcapacity⟩
    · exact ih h.2.2 hentry

omit [DecidableEq StmtIn] [DecidableEq U] in
/-- An entry whose sampled capacity was already present must belong to the earlier table. -/
theorem CollisionFree.mem_older_of_sampledCapacity_mem {newer table : SpongeTable StmtIn U}
    (h : CollisionFree (newer ++ table)) {entry : SpongeTableEntry StmtIn U}
    (hentry : entry ∈ newer ++ table) (hcap : entry.sampledCapacity ∈ table.capacities) :
    entry ∈ table := by
  rcases List.mem_append.mp hentry with hnew | hold
  · exact False.elim (h.sampledCapacity_not_mem_older hnew hcap)
  · exact hold

/-- A hash entry in a fresh-query table is returned by lookup. -/
theorem hashLookup_of_mem {table : SpongeTable StmtIn U} (hfresh : table.QueriesFresh)
    {stmt : StmtIn} {capacity : Vector U (SpongeSize.C U)}
    (hmem : .hash stmt capacity ∈ table) : table.hashLookup stmt = some capacity := by
  induction table with
  | nil => simp at hmem
  | cons entry table ih =>
    rcases List.mem_cons.mp hmem with rfl | hmem
    · simp [hashLookup]
    · exact hashLookup_append (newer := [entry]) hfresh (ih hfresh.2 hmem)

/-- A forward entry is returned by lookup in a fresh, collision-free table. -/
theorem forwardLookup_of_mem {table : SpongeTable StmtIn U} (hfresh : table.QueriesFresh)
    (hcf : table.CollisionFree) {input output : CanonicalSpongeState U}
    (hmem : .forward input output ∈ table) : table.forwardLookup input = some output := by
  induction table with
  | nil => simp at hmem
  | cons entry table ih =>
    rcases List.mem_cons.mp hmem with rfl | hmem
    · simp [forwardLookup, SpongeTableEntry.edge?]
    · exact forwardLookup_append (newer := [entry]) hfresh hcf (ih hfresh.2 hcf.2.2 hmem)
end SpongeTable

/-- Every recorded permutation edge is returned by forward lookup in a fresh,
collision-free table. -/
theorem SpongeTable.forwardLookup_of_edge_mem {table : SpongeTable StmtIn U}
    (hfresh : table.QueriesFresh) (hcf : table.CollisionFree)
    {input output : CanonicalSpongeState U}
    (hmem : (input, output) ∈ table.filterMap SpongeTableEntry.edge?) :
    table.forwardLookup input = some output := by
  induction table with
  | nil => simp at hmem
  | cons entry table ih =>
    rcases List.mem_filterMap.mp hmem with ⟨candidate, hcandidate, hedge⟩
    rcases List.mem_cons.mp hcandidate with rfl | hcandidate
    · cases candidate with
      | hash _ _ => cases hedge
      | forward a b | inverse a b =>
        cases hedge
        simp [forwardLookup, SpongeTableEntry.edge?]
    · exact forwardLookup_append (newer := [entry]) hfresh hcf
        (ih hfresh.2 hcf.2.2 (List.mem_filterMap.mpr ⟨candidate, hcandidate, hedge⟩))

/-- A chain ending at an earlier capacity already existed in the earlier table.
Later collision-free samples cannot attach a new hash anchor or predecessor to that capacity. -/
theorem HonestSpongeChain.of_append {newer table : SpongeTable StmtIn U}
    (hfresh : SpongeTable.QueriesFresh (newer ++ table))
    (hcf : SpongeTable.CollisionFree (newer ++ table))
    {stmt : StmtIn} {calls : List (CanonicalSpongeState U)}
    {capacity : Vector U (SpongeSize.C U)}
    (hchain : HonestSpongeChain (newer ++ table) stmt calls capacity)
    (hcap : capacity ∈ table.capacities) : HonestSpongeChain table stmt calls capacity := by
  induction hchain with
  | start hlookup =>
    have hmem := hcf.mem_older_of_sampledCapacity_mem
      (SpongeTable.mem_of_hashLookup_eq_some hlookup) hcap
    exact .start (SpongeTable.hashLookup_of_mem hfresh.of_append hmem)
  | @step calls input output hprev hlookup ih =>
    have hmem := hcf.mem_older_of_sampledCapacity_mem (hprev.forward_mem hcf hlookup) hcap
    have hin : input.capacitySegment ∈ table.capacities :=
      SpongeTable.mem_capacities hmem (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    exact .step (ih hin) (SpongeTable.forwardLookup_of_mem hfresh.of_append hcf.of_append hmem)

/-- Every permutation input recorded by an honest chain has an answer in its table. -/
theorem HonestSpongeChain.lookup_defined {table : SpongeTable StmtIn U}
    {stmt : StmtIn} {calls : List (CanonicalSpongeState U)}
    {capacity : Vector U (SpongeSize.C U)}
    (hchain : HonestSpongeChain table stmt calls capacity)
    {input : CanonicalSpongeState U} (hin : input ∈ calls) :
    ∃ output, table.forwardLookup input = some output := by
  induction hchain with
  | start _ => simp at hin
  | step _ hlookup ih =>
    rcases List.mem_cons.mp hin with rfl | hin
    · exact ⟨_, hlookup⟩
    · exact ih hin

/-- An honest chain has a recorded hash anchor for its statement. -/
theorem HonestSpongeChain.hash_defined {table : SpongeTable StmtIn U}
    {stmt : StmtIn} {calls : List (CanonicalSpongeState U)}
    {capacity : Vector U (SpongeSize.C U)}
    (hchain : HonestSpongeChain table stmt calls capacity) :
    ∃ initial, table.hashLookup stmt = some initial := by
  induction hchain with
  | start hlookup => exact ⟨_, hlookup⟩
  | step _ _ ih => exact ih

variable [SpongeUnit U]

omit [DecidableEq U] in
private theorem spongeOpStep_eq_of_lookups {first second : PartialSpongePermutation U}
    {sponge final : CanonicalDuplexSponge U} {op : SpongeOp U}
    {made : List (CanonicalSpongeState U)}
    (hrun : spongeOpStep first sponge op = some (made, final))
    (hlookups : ∀ input ∈ made, second input = first input) :
    spongeOpStep second sponge op = some (made, final) := by
  cases op with
  | write unit =>
    simp only [spongeOpStep] at hrun ⊢
    split_ifs at hrun ⊢ with h
    · obtain ⟨output, houtput, heq⟩ := Option.map_eq_some_iff.mp hrun
      cases heq
      rw [hlookups _ (List.mem_cons_self ..), houtput]
      rfl
    · exact hrun
  | read =>
    simp only [spongeOpStep] at hrun ⊢
    split_ifs at hrun ⊢ with h
    · obtain ⟨output, houtput, heq⟩ := Option.map_eq_some_iff.mp hrun
      cases heq
      rw [hlookups _ (List.mem_cons_self ..), houtput]
      rfl
    · exact hrun
  | permute =>
    obtain ⟨output, houtput, heq⟩ := Option.map_eq_some_iff.mp hrun
    cases heq
    simp only [spongeOpStep, hlookups _ (List.mem_cons_self ..), houtput, Option.map_some]

omit [DecidableEq U] in
/-- Sponge execution is unchanged when the handlers agree on its recorded permutation inputs. -/
theorem runSpongeOps_eq_of_lookups {first second : PartialSpongePermutation U}
    (ops : List (SpongeOp U)) {sponge final : CanonicalDuplexSponge U}
    {made : List (CanonicalSpongeState U)}
    (hrun : runSpongeOps first sponge ops = some (made, final))
    (hlookups : ∀ input ∈ made, second input = first input) :
    runSpongeOps second sponge ops = some (made, final) := by
  induction ops generalizing sponge made with
  | nil => exact hrun
  | cons op ops ih =>
    obtain ⟨stepMade, next, restMade, hstep, hrest, rfl⟩ := runSpongeOps_cons_eq_some hrun
    have hstep' := spongeOpStep_eq_of_lookups hstep
      (fun input hin => hlookups input (List.mem_append_right _ hin))
    have hrest' := ih hrest (fun input hin => hlookups input (List.mem_append_left _ hin))
    simp only [runSpongeOps, hstep', Option.bind_some, hrest', Option.map_some]

/-- A later table cannot make an already recorded input into a new honest squeeze input.
The collision condition rules out new anchors and predecessors at earlier capacities. -/
theorem Codec.honestSqueezeInput_of_append {δ : Nat} {protocol : ProtocolSpec}
    (codec : Codec protocol U) {newer table : SpongeTable StmtIn U}
    (hfresh : SpongeTable.QueriesFresh (newer ++ table))
    (hcf : SpongeTable.CollisionFree (newer ++ table))
    {key : SqueezeKey StmtIn U δ protocol} {input : CanonicalSpongeState U}
    (h : honestSqueezeInput codec (newer ++ table) key = some input)
    (hcap : input.capacitySegment ∈ table.capacities) :
    honestSqueezeInput codec table key = some input := by
  obtain ⟨hblock, capacity, calls, final, hhash, hrun, rfl⟩ :=
    (Codec.honestSqueezeInput_eq_some_iff codec _ key input).mp h
  have hstart : (startSponge capacity).state.capacitySegment = capacity :=
    CanonicalSpongeState.capacitySegment_startState capacity (SpongeSize.R_plus_C_eq_N U)
  have hchain : HonestSpongeChain (newer ++ table) key.stmt calls final.state.capacitySegment := by
    have hx : HonestSpongeChain (newer ++ table) key.stmt (calls ++ [])
        final.state.capacitySegment :=
      HonestSpongeChain.runSpongeOps _ (by rw [hstart]; exact .start hhash) hrun
    rw [List.append_nil] at hx
    exact hx
  have hold := hchain.of_append hfresh hcf hcap
  obtain ⟨initial, hinitial⟩ := hold.hash_defined
  have heq := SpongeTable.hashLookup_append hfresh hinitial
  rw [hhash, Option.some.injEq] at heq
  subst initial
  refine (Codec.honestSqueezeInput_eq_some_iff codec _ key _).mpr
    ⟨hblock, capacity, calls, final, hinitial, ?_, rfl⟩
  apply runSpongeOps_eq_of_lookups _ hrun
  intro current hcurrent
  obtain ⟨output, houtput⟩ := hold.lookup_defined hcurrent
  exact houtput.trans (SpongeTable.forwardLookup_append hfresh hcf houtput).symm

/-- Static wrapper forwarding to `Codec.honestSqueezeInput_of_append`. -/
theorem StaticCodec.honestSqueezeInput_of_append {δ : Nat} (schedule : StaticProtocol)
    (sc : StaticCodec U schedule) {newer table : SpongeTable StmtIn U}
    (hfresh : SpongeTable.QueriesFresh (newer ++ table))
    (hcf : SpongeTable.CollisionFree (newer ++ table))
    {key : SqueezeKey StmtIn U δ schedule.toProtocol} {input : CanonicalSpongeState U}
    (h : honestSqueezeInput (StaticCodec.toCodec schedule sc) (newer ++ table) key = some input)
    (hcap : input.capacitySegment ∈ table.capacities) :
    honestSqueezeInput (StaticCodec.toCodec schedule sc) table key = some input :=
  Codec.honestSqueezeInput_of_append (StaticCodec.toCodec schedule sc) hfresh hcf h hcap

end Interactive.DuplexSponge

/-! ## Excluding backward-scan forks and cycles -/

namespace Interactive.DuplexSponge.SpongeTable

open OracleComp OracleSpec Interaction PFunctor FreeM Interaction.TwoParty.Lens
open DuplexSpongeFS DSTraceStorage

variable {StmtIn U : Type} [SpongeSize U] [DecidableEq U]

private def sampledCapacityRank : SpongeTable StmtIn U → Vector U (SpongeSize.C U) → Nat
  | [], _ => 0
  | entry :: older, cap =>
    if entry.sampledCapacity = cap then 0 else sampledCapacityRank older cap + 1

private theorem sampledCapacityRank_forward_lt {table : SpongeTable StmtIn U}
    (hcf : table.CollisionFree) {input output : CanonicalSpongeState U}
    (hfwd : .forward input output ∈ table) :
    sampledCapacityRank table output.capacitySegment <
      sampledCapacityRank table input.capacitySegment := by
  induction table with
  | nil => simp at hfwd
  | cons entry older ih =>
    rcases List.mem_cons.mp hfwd with rfl | hmem
    · have hne := hcf.forward_cap_ne (List.mem_cons_self ..)
      change (if output.capacitySegment = output.capacitySegment then 0
        else sampledCapacityRank older output.capacitySegment + 1) <
        (if output.capacitySegment = input.capacitySegment then 0
        else sampledCapacityRank older input.capacitySegment + 1)
      rw [ite_eq_left rfl, ite_eq_right hne.symm]
      exact Nat.zero_lt_succ _
    · have hin : input.capacitySegment ∈ capacities older :=
        mem_capacities hmem (List.mem_cons_of_mem _ (List.mem_cons_self ..))
      have hout : output.capacitySegment ∈ capacities older :=
        mem_capacities hmem (List.mem_cons_self ..)
      have hnein : entry.sampledCapacity ≠ input.capacitySegment := by
        rintro heq; exact hcf.1 (heq.symm ▸ hin)
      have hneout : entry.sampledCapacity ≠ output.capacitySegment := by
        rintro heq; exact hcf.1 (heq.symm ▸ hout)
      simpa only [sampledCapacityRank, ite_eq_right hnein, ite_eq_right hneout] using
        Nat.succ_lt_succ (ih hcf.2.2 hmem)

variable [SpongeUnit U] [DecidableEq StmtIn]

private theorem classifyLookup_ne_conflict {α : Type} (xs : List α) (hnodup : xs.Nodup)
    (hunique : ∀ a ∈ xs, ∀ b ∈ xs, a = b) :
    Backtrack.classifyLookup xs ≠ .conflict := by
  cases xs with
  | nil => simp [Backtrack.classifyLookup]
  | cons a xs =>
    cases xs with
    | nil => simp [Backtrack.classifyLookup]
    | cons b rest =>
      have heq := hunique a (List.mem_cons_self ..) b
        (List.mem_cons_of_mem _ (List.mem_cons_self ..))
      apply False.elim
      apply (List.nodup_cons.mp hnodup).1
      rw [heq]
      exact List.mem_cons_self ..

private theorem predecessorCandidates_ne_conflict {table : SpongeTable StmtIn U}
    (hcf : table.CollisionFree) {index : ListBacked.DefaultTraceDelta StmtIn U}
    (hindex : ScanRepresents table index) (capacity : Vector U (SpongeSize.C U)) :
    Backtrack.classifyLookup (Backtrack.predecessorCandidates index capacity) ≠ .conflict := by
  apply classifyLookup_ne_conflict _ (List.nodup_dedup _)
  intro a ha b hb
  obtain ⟨ha, hca⟩ := (Backtrack.mem_predecessorCandidates_iff _ _ _).mp ha
  obtain ⟨hb, hcb⟩ := (Backtrack.mem_predecessorCandidates_iff _ _ _).mp hb
  have heq := hcf.eq_of_sampledCapacity_eq
    ((hindex.forward _ _).mp ha) ((hindex.forward _ _).mp hb) (hca.trans hcb.symm)
  obtain ⟨hfirst, hsecond⟩ := SpongeTableEntry.forward.inj heq
  exact Prod.ext hfirst hsecond

private theorem hashAnchorCandidates_ne_conflict {table : SpongeTable StmtIn U}
    (hcf : table.CollisionFree) {index : ListBacked.DefaultTraceDelta StmtIn U}
    (hindex : ScanRepresents table index) (capacity : Vector U (SpongeSize.C U)) :
    Backtrack.classifyLookup (Backtrack.hashAnchorCandidates index capacity) ≠ .conflict := by
  apply classifyLookup_ne_conflict _ (List.nodup_dedup _)
  intro a ha b hb
  have ha := (hindex.hash _ _).mp ((Backtrack.mem_hashAnchorCandidates_iff _ _ _).mp ha)
  have hb := (hindex.hash _ _).mp ((Backtrack.mem_hashAnchorCandidates_iff _ _ _).mp hb)
  exact SpongeTableEntry.hash.inj (hcf.eq_of_sampledCapacity_eq ha hb rfl) |>.1

private theorem linearScanBackwards_ne_forkErr {table : SpongeTable StmtIn U}
    (hcf : table.CollisionFree) {index : ListBacked.DefaultTraceDelta StmtIn U}
    (hindex : ScanRepresents table index)
    (trace : QueryLog (duplexSpongeOracle StmtIn U)) (hsub : index.IsSubsetOfQueryLog trace)
    (fuel : Nat) (current target : CanonicalSpongeState U)
    (visited : List (Vector U (SpongeSize.C U)))
    (acc : Backtrack.PartialBacktrackSequence trace current target)
    (hvisited : ∀ cap ∈ visited,
      sampledCapacityRank table cap ≤ sampledCapacityRank table current.capacitySegment) :
    Backtrack.linearScanBackwards trace index hsub fuel current target visited acc ≠ .forkErr := by
  induction fuel generalizing current visited with
  | zero => simp [Backtrack.linearScanBackwards]
  | succ fuel ih =>
    unfold Backtrack.linearScanBackwards
    dsimp only
    split
    · split
      · intro h; cases h
      · intro h; cases h
      · rename_i hhash
        exact False.elim (hashAnchorCandidates_ne_conflict hcf hindex _ hhash)
    · rename_i pred hpred
      obtain ⟨hmem, hcap⟩ := Backtrack.pred_unique_mem_and_cap index _ pred.1 pred.2 hpred
      have hfwd := (hindex.forward _ _).mp hmem
      have hne := hcf.forward_cap_ne hfwd
      have hrank := sampledCapacityRank_forward_lt hcf hfwd
      rw [hcap] at hrank
      have hnot : pred.1.capacitySegment ∉ visited := by
        intro hmem
        exact Nat.not_lt_of_ge (hvisited _ hmem) hrank
      rw [dite_eq_right hne, ite_eq_right hnot]
      apply ih
      intro cap hmem
      rcases List.mem_cons.mp hmem with rfl | hmem
      · exact le_rfl
      · exact le_trans (hvisited _ hmem) hrank.le
    · rename_i hpred
      exact False.elim (predecessorCandidates_ne_conflict hcf hindex _ hpred)

/-- A recorded collision-free execution cannot make BackTrack report a fork or capacity cycle.
The scan moves strictly toward earlier sampled entries, so it never revisits a capacity. -/
theorem Records.backtrackChain_ne_err {occurrences table : SpongeTable StmtIn U}
    (hrecord : Records occurrences table) (hcf : table.CollisionFree)
    (input : CanonicalSpongeState U) :
    Backtrack.backtrackChain occurrences.toQueryLog
      (ListBacked.DefaultTraceDelta.ofQueryLog occurrences.toQueryLog)
      (TraceNabla.ofQueryLog_isSubset occurrences.toQueryLog) input ≠ .err := by
  have hscan := linearScanBackwards_ne_forkErr hcf hrecord.scanRepresents
    occurrences.toQueryLog (TraceNabla.ofQueryLog_isSubset occurrences.toQueryLog).forwardIndex
    (occurrences.toQueryLog.length + 1) input input [input.capacitySegment]
    (Backtrack.emptyPartialSequence occurrences.toQueryLog input) (by
      intro cap hmem
      have heq := List.mem_singleton.mp hmem
      subst cap
      exact le_rfl)
  unfold Backtrack.backtrackChain
  split
  · rename_i h; exact False.elim (hscan h)
  · intro h; cases h
  · intro h; cases h

/-- Key recovery cannot report a BackTrack error on a recorded collision-free execution.
Malformed message encodings may still give `noResult`. -/
theorem Records.backtrackSqueezeKey_ne_err {δ : Nat} {protocol : ProtocolSpec}
    (codec : Codec protocol U)
    {occurrences table : SpongeTable StmtIn U}
    (hrecord : Records occurrences table) (hcf : table.CollisionFree)
    (input : CanonicalSpongeState U) :
    backtrackSqueezeKey (δ := δ) codec occurrences input ≠ .err := by
  have hback := hrecord.backtrackChain_ne_err hcf input
  unfold backtrackSqueezeKey
  dsimp only
  split
  · rename_i h; exact False.elim (hback h)
  · intro h; cases h
  · split <;> intro h <;> cases h

end Interactive.DuplexSponge.SpongeTable

/-! ## Lookup agreement for repeated occurrences -/

namespace Interactive.DuplexSponge.SpongeTable

open OracleComp OracleSpec DuplexSpongeFS DSTraceStorage

variable {StmtIn U : Type} [SpongeSize U] [DecidableEq StmtIn] [DecidableEq U]

omit [DecidableEq StmtIn] in
/-- The output capacity of a cached inverse answer occurs in the table. -/
theorem output_mem_capacities_of_inverseLookup {table : SpongeTable StmtIn U}
    {input output : CanonicalSpongeState U} (h : table.inverseLookup output = some input) :
    output.capacitySegment ∈ table.capacities := by
  obtain ⟨entry, hentry, hedge⟩ := List.exists_of_findSome?_eq_some h
  apply mem_capacities hentry
  cases entry with
  | hash _ _ => simp [SpongeTableEntry.edge?] at hedge
  | forward a b =>
    simp only [SpongeTableEntry.edge?] at hedge
    split_ifs at hedge with hb
    · subst b; exact List.mem_cons_self ..
  | inverse a b =>
    simp only [SpongeTableEntry.edge?] at hedge
    split_ifs at hedge with hb
    · subst b; exact List.mem_cons_of_mem _ (List.mem_cons_self ..)

/-- Later fresh queries preserve inverse answers outside a capacity collision. -/
theorem inverseLookup_append {newer table : SpongeTable StmtIn U}
    (hfresh : QueriesFresh (newer ++ table)) (hcf : CollisionFree (newer ++ table))
    {input output : CanonicalSpongeState U} (h : table.inverseLookup output = some input) :
    (newer ++ table).inverseLookup output = some input := by
  induction newer with
  | nil => exact h
  | cons entry newer ih =>
    obtain ⟨hentry, hrest⟩ := hfresh
    obtain ⟨hsampled, -, hcfrest⟩ := hcf
    have hold := ih hrest hcfrest
    rw [List.cons_append, inverseLookup, List.findSome?_cons]
    cases entry with
    | hash _ _ => exact hold
    | inverse input' output' =>
      by_cases houtput : output' = output
      · subst houtput
        change inverseLookup (newer ++ table) output' = none at hentry
        rw [hentry] at hold
        cases hold
      · simp only [SpongeTableEntry.edge?, houtput, ite_false]
        exact hold
    | forward input' output' =>
      by_cases houtput : output' = output
      · subst houtput
        exact absurd (output_mem_capacities_of_inverseLookup hold) hsampled
      · simp only [SpongeTableEntry.edge?, houtput, ite_false]
        exact hold

/-- Inverse lookup returns each recorded edge in a fresh, collision-free table. -/
theorem inverseLookup_of_edge_mem {table : SpongeTable StmtIn U}
    (hfresh : table.QueriesFresh) (hcf : table.CollisionFree)
    {input output : CanonicalSpongeState U}
    (hmem : (input, output) ∈ table.filterMap SpongeTableEntry.edge?) :
    table.inverseLookup output = some input := by
  induction table with
  | nil => simp at hmem
  | cons entry table ih =>
    rcases List.mem_filterMap.mp hmem with ⟨candidate, hcandidate, hedge⟩
    rcases List.mem_cons.mp hcandidate with rfl | hcandidate
    · cases candidate with
      | hash _ _ => cases hedge
      | forward a b | inverse a b =>
        cases hedge
        simp [inverseLookup, SpongeTableEntry.edge?]
    · exact inverseLookup_append (newer := [entry]) hfresh hcf
        (ih hfresh.2 hcf.2.2 (List.mem_filterMap.mpr ⟨candidate, hcandidate, hedge⟩))

variable [SpongeUnit U]

private theorem permutationIndex_entries (occurrences : SpongeTable StmtIn U)
    (input output : CanonicalSpongeState U) :
    (input, output) ∈ TraceTableOps.entries
      (ListBacked.DefaultTraceDelta.ofQueryLog occurrences.toQueryLog).p ↔
      (input, output) ∈ occurrences.filterMap SpongeTableEntry.edge? := by
  have h := (TraceNabla.mem_entries_ofQueryLog
    (T_H := ListBacked.ListTraceTable StmtIn (Vector U (SpongeSize.C U)))
    (T_P := ListBacked.ListTraceTable (CanonicalSpongeState U) (CanonicalSpongeState U))
    occurrences.toQueryLog).2 input output
  refine h.trans ?_
  rw [forward_mem_toQueryLog, inverse_mem_toQueryLog]
  constructor
  · rintro (hfwd | hinv)
    · exact List.mem_filterMap.mpr ⟨.forward input output, hfwd, rfl⟩
    · exact List.mem_filterMap.mpr ⟨.inverse input output, hinv, rfl⟩
  · rintro h
    obtain ⟨entry, hentry, hedge⟩ := List.mem_filterMap.mp h
    cases entry with
    | hash _ _ => cases hedge
    | forward a b => cases hedge; exact Or.inl hentry
    | inverse a b => cases hedge; exact Or.inr hentry

/-- Forward lookup in the full occurrence index agrees with the sampled-answer table. -/
theorem Records.permutationIndex_inlu_eq {occurrences table : SpongeTable StmtIn U}
    (hrecord : Records occurrences table) (hcf : table.CollisionFree)
    (input : CanonicalSpongeState U) :
    TraceTableOps.inlu
      (ListBacked.DefaultTraceDelta.ofQueryLog occurrences.toQueryLog).p input =
      table.forwardLookup input := by
  apply Option.ext
  intro output
  rw [LawfulTraceTable.inlu_eq_some]
  simp only [← TraceTableOps.mem_entries_iff_mem_toMultiSet, permutationIndex_entries,
    hrecord.pair_mem]
  constructor
  · rintro ⟨hmem, _⟩
    exact forwardLookup_of_edge_mem hrecord.queriesFresh hcf hmem
  · intro hlookup
    have hmem : (input, output) ∈ table.filterMap SpongeTableEntry.edge? := by
      obtain ⟨entry, hentry, hedge⟩ := List.exists_of_findSome?_eq_some hlookup
      apply List.mem_filterMap.mpr
      refine ⟨entry, hentry, ?_⟩
      cases entry with
      | hash _ _ => cases hedge
      | forward a b | inverse a b =>
        simp only [SpongeTableEntry.edge?] at hedge ⊢
        split_ifs at hedge with ha
        · cases ha; cases hedge; rfl
    refine ⟨hmem, ?_⟩
    intro other hother
    exact Option.some.inj
      ((forwardLookup_of_edge_mem hrecord.queriesFresh hcf hother).symm.trans hlookup)

/-- Inverse lookup in the full occurrence index agrees with the sampled-answer table. -/
theorem Records.permutationIndex_outlu_eq {occurrences table : SpongeTable StmtIn U}
    (hrecord : Records occurrences table) (hcf : table.CollisionFree)
    (output : CanonicalSpongeState U) :
    TraceTableOps.outlu
      (ListBacked.DefaultTraceDelta.ofQueryLog occurrences.toQueryLog).p output =
      table.inverseLookup output := by
  apply Option.ext
  intro input
  rw [LawfulTraceTable.outlu_eq_some]
  simp only [← TraceTableOps.mem_entries_iff_mem_toMultiSet, permutationIndex_entries,
    hrecord.pair_mem]
  constructor
  · rintro ⟨hmem, _⟩
    exact inverseLookup_of_edge_mem hrecord.queriesFresh hcf hmem
  · intro hlookup
    have hmem : (input, output) ∈ table.filterMap SpongeTableEntry.edge? := by
      obtain ⟨entry, hentry, hedge⟩ := List.exists_of_findSome?_eq_some hlookup
      apply List.mem_filterMap.mpr
      refine ⟨entry, hentry, ?_⟩
      cases entry with
      | hash _ _ => cases hedge
      | forward a b | inverse a b =>
        simp only [SpongeTableEntry.edge?] at hedge ⊢
        split_ifs at hedge with hb
        · cases hb; cases hedge; rfl
    refine ⟨hmem, ?_⟩
    intro other hother
    exact Option.some.inj
      ((inverseLookup_of_edge_mem hrecord.queriesFresh hcf hother).symm.trans hlookup)

/-- Hash lookup in the full occurrence index agrees with the sampled-answer table. -/
theorem Records.hashIndex_inlu_eq {occurrences table : SpongeTable StmtIn U}
    (hrecord : Records occurrences table) (stmt : StmtIn) :
    TraceTableOps.inlu
      (ListBacked.DefaultTraceDelta.ofQueryLog occurrences.toQueryLog).h stmt =
      table.hashLookup stmt := by
  have hentries : ∀ statement capacity, (statement, capacity) ∈ TraceTableOps.entries
      (ListBacked.DefaultTraceDelta.ofQueryLog occurrences.toQueryLog).h ↔
      .hash statement capacity ∈ table := by
    intro statement capacity
    have h := (TraceNabla.mem_entries_ofQueryLog
      (T_H := ListBacked.ListTraceTable StmtIn (Vector U (SpongeSize.C U)))
      (T_P := ListBacked.ListTraceTable (CanonicalSpongeState U) (CanonicalSpongeState U))
      occurrences.toQueryLog).1 statement capacity
    exact h.trans ((hash_mem_toQueryLog occurrences statement capacity).trans
      (hrecord.hash_mem statement capacity))
  apply Option.ext
  intro capacity
  rw [LawfulTraceTable.inlu_eq_some]
  simp only [← TraceTableOps.mem_entries_iff_mem_toMultiSet, hentries]
  constructor
  · rintro ⟨hmem, _⟩
    exact hashLookup_of_mem hrecord.queriesFresh hmem
  · intro hlookup
    refine ⟨mem_of_hashLookup_eq_some hlookup, ?_⟩
    intro other hother
    exact Option.some.inj ((hashLookup_of_mem hrecord.queriesFresh hother).symm.trans hlookup)

end Interactive.DuplexSponge.SpongeTable
