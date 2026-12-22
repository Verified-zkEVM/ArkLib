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

private abbrev scanIndex (table : SpongeTable StmtIn U) :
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

private theorem predecessorCandidates_hash {table : SpongeTable StmtIn U}
    (hcf : table.CollisionFree) {stmt : StmtIn} {capacity : Vector U (SpongeSize.C U)}
    (hhash : .hash stmt capacity ∈ table) :
    Backtrack.predecessorCandidates (scanIndex table) capacity = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro pair hpair
  obtain ⟨hmem, hcap⟩ := (Backtrack.mem_predecessorCandidates_iff _ _ _).mp hpair
  have hfwd := (forward_mem_scanIndex hcf pair.1 pair.2).mp hmem
  have heq := hcf.eq_of_sampledCapacity_eq hfwd hhash hcap
  cases heq

private theorem hashAnchorCandidates_hash {table : SpongeTable StmtIn U}
    (hcf : table.CollisionFree) {stmt : StmtIn} {capacity : Vector U (SpongeSize.C U)}
    (hhash : .hash stmt capacity ∈ table) :
    Backtrack.hashAnchorCandidates (scanIndex table) capacity = [stmt] := by
  apply List.Perm.eq_singleton
  apply (List.perm_ext_iff_of_nodup (List.nodup_dedup _) (by simp)).mpr
  intro other
  change other ∈ Backtrack.hashAnchorCandidates (scanIndex table) capacity ↔ other ∈ [stmt]
  rw [Backtrack.mem_hashAnchorCandidates_iff, hash_mem_scanIndex, List.mem_singleton]
  constructor
  · intro hother
    exact SpongeTableEntry.hash.inj (hcf.eq_of_sampledCapacity_eq hother hhash rfl) |>.1
  · rintro rfl
    exact hhash

private theorem predecessorCandidates_forward {table : SpongeTable StmtIn U}
    (hcf : table.CollisionFree) {input output : CanonicalSpongeState U}
    (hfwd : .forward input output ∈ table) :
    Backtrack.predecessorCandidates (scanIndex table) output.capacitySegment =
      [(input, output)] := by
  apply List.Perm.eq_singleton
  apply (List.perm_ext_iff_of_nodup (List.nodup_dedup _) (by simp)).mpr
  intro pair
  change pair ∈ Backtrack.predecessorCandidates (scanIndex table) output.capacitySegment ↔
    pair ∈ [(input, output)]
  rw [Backtrack.mem_predecessorCandidates_iff, forward_mem_scanIndex hcf, List.mem_singleton]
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

private theorem HonestSpongeChain.scanPrefix {table : SpongeTable StmtIn U}
    (hcf : table.CollisionFree) {stmt : StmtIn} {calls : List (CanonicalSpongeState U)}
    {capacity : Vector U (SpongeSize.C U)}
    (hchain : HonestSpongeChain table stmt calls capacity) :
    ∃ pairs : List (CanonicalSpongeState U × CanonicalSpongeState U),
      pairs.map Prod.fst = calls ∧
      (∀ pair ∈ pairs, table.forwardLookup pair.1 = some pair.2) ∧
      ∀ current : CanonicalSpongeState U, current.capacitySegment = capacity →
        Backtrack.HonestScanPrefix (SpongeTable.scanIndex table) stmt pairs current := by
  induction hchain with
  | start hlookup =>
    have hhash := SpongeTable.mem_of_hashLookup_eq_some hlookup
    refine ⟨[], rfl, by simp, fun current hcap => .anchor ?_ ?_⟩
    · rw [hcap]
      exact SpongeTable.predecessorCandidates_hash hcf hhash
    · rw [hcap]
      exact SpongeTable.hashAnchorCandidates_hash hcf hhash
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
      exact SpongeTable.predecessorCandidates_forward hcf hfwd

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
  obtain ⟨pairs, hpairs, hlookups, hprefix⟩ := hchain.scanPrefix hcf
  have hfuel : pairs.length < table.toQueryLog.length + 1 := by
    have hlen := hchain.length_lt hcf
    have hcount := congrArg List.length hpairs
    simp only [List.length_map] at hcount
    simp only [SpongeTable.toQueryLog, List.length_map, List.length_reverse]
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
      (TraceNabla.ofQueryLog_isSubset table.toQueryLog).forwardIndex
      (hprefix input rfl) hfuel hfresh hnodup
  refine ⟨seq, ?_, hstmt, ?_, ?_⟩
  · unfold Backtrack.backtrackChain ListBacked.DefaultTraceDelta.ofQueryLog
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

end Interactive.DuplexSponge
