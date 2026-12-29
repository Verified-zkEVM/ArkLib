/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen, Yuxi Zheng, Michele Orrù
-/
module
public import ArkLib.Interactive.FiatShamir.DuplexSponge.Soundness.D2SQuery
public import ArkLib.Interactive.FiatShamir.DuplexSponge.Soundness.BacktrackReplay
/-!
# Pending rate blocks in the D2S query wrapper

A pending rate tail is keyed by a visible permutation output whose own forward query has not
been answered. Outside a capacity collision, later inverse samples cannot claim that input.
Consuming the tail samples one capacity and rekeys its remaining blocks at the new output.

## Main definitions

* `D2SQuery.PendingFresh` records visibility, freshness and uniqueness of pending input keys.
* `D2SQuery.PendingKeys` associates each pending tail with its verifier message and next block.
* `D2SQuery.WordCacheInputs` records the answered first squeeze input of each cached source word.

## Main results

* `D2SQuery.programForward_uniform_fresh` couples a new uniform source word with its rate blocks,
  retaining the same word in the source state.

* `D2SQuery.PendingFresh.install` preserves the invariant when a source word is programmed.
* `D2SQuery.PendingFresh.consume` preserves it when a pending rate block is materialized.
* `D2SQuery.impl_records` proves that each concrete query records its occurrence and preserves
  pending-input freshness outside a capacity collision.
* `D2SQuery.impl_ne_none` excludes wrapper aborts before a capacity collision.
* `D2SQuery.impl_pendingKeys` preserves the pending tails’ verifier-message keys.
* `D2SQuery.run_queryKeys_from_final_log` identifies the complete source-key log with the boundaries
  recovered from the final occurrence log, preserving order and repeats.
* `D2SQuery.impl_queryKeys_from_final_log` identifies each source-query key with the boundary
  recovered from the final occurrence log, preserving repeated queries.
* `D2SQuery.PendingKeys.backtrack_positive` shows that pending hits never emit a new
  verifier-message query in D2STrace.
-/

@[expose] public section
namespace Interactive.DuplexSponge.D2SQuery
open OracleComp OracleSpec Interaction PFunctor FreeM
open DuplexSpongeFS ProverTransform DSTraceStorage
section PendingInputs

variable {StmtIn U : Type} [SpongeSize U] [DecidableEq U]

/-- Every pending input is already visible, has no recorded forward answer, and occurs once. -/
structure PendingFresh (pending : List (RateOnlyCacheEntry (U := U)))
    (table : SpongeTable StmtIn U) : Prop where
  nodup : RateOnlyCacheKeysNodup pending
  visible : ∀ entry ∈ pending, entry.stateIn.capacitySegment ∈ table.capacities
  fresh : ∀ entry ∈ pending, table.forwardLookup entry.stateIn = none

/-- The empty pending cache has no unmet forward queries. -/
theorem PendingFresh.nil (table : SpongeTable StmtIn U) : PendingFresh [] table := by
  constructor <;> simp [RateOnlyCacheKeysNodup]

/-- A newly sampled capacity cannot have an already recorded forward answer. -/
private theorem lookup_none_of_capacity_fresh {table : SpongeTable StmtIn U}
    {input : CanonicalSpongeState U} (h : input.capacitySegment ∉ table.capacities) :
    table.forwardLookup input = none := by
  cases heq : table.forwardLookup input with
  | none => rfl
  | some output => exact False.elim (h (SpongeTable.input_mem_capacities_of_forwardLookup heq))

/-- Immediately after a fresh forward edge, its output is still an unused forward input. -/
theorem forward_output_fresh {table : SpongeTable StmtIn U}
    {input output : CanonicalSpongeState U}
    (hcf : SpongeTable.CollisionFree (.forward input output :: table)) :
    SpongeTable.forwardLookup (.forward input output :: table) output = none := by
  have hne : input ≠ output := by
    intro h
    subst output
    exact hcf.2.1 (List.mem_singleton.mpr rfl)
  rw [SpongeTable.forwardLookup]
  simp only [List.findSome?_cons, SpongeTableEntry.edge?, hne, ite_false]
  exact lookup_none_of_capacity_fresh hcf.1

/-- Adding a hash answer leaves every pending forward input fresh. -/
theorem PendingFresh.hash {pending : List (RateOnlyCacheEntry (U := U))}
    {table : SpongeTable StmtIn U} (h : PendingFresh pending table)
    (stmt : StmtIn) (capacity : Vector U (SpongeSize.C U)) :
    PendingFresh pending (.hash stmt capacity :: table) := by
  refine ⟨h.nodup, ?_, ?_⟩
  · intro entry he
    exact List.mem_append_right _ (h.visible entry he)
  · intro entry he
    simpa [SpongeTable.forwardLookup, SpongeTableEntry.edge?] using h.fresh entry he

/-- A collision-free inverse sample cannot claim any pending forward input. -/
theorem PendingFresh.inverse {pending : List (RateOnlyCacheEntry (U := U))}
    {table : SpongeTable StmtIn U} (h : PendingFresh pending table)
    (input output : CanonicalSpongeState U)
    (hcf : SpongeTable.CollisionFree (.inverse input output :: table)) :
    PendingFresh pending (.inverse input output :: table) := by
  refine ⟨h.nodup, ?_, ?_⟩
  · intro entry he
    exact List.mem_append_right _ (h.visible entry he)
  · intro entry he
    have hne : input ≠ entry.stateIn := by
      intro heq
      exact hcf.1 (heq ▸ h.visible entry he)
    simpa [SpongeTable.forwardLookup, SpongeTableEntry.edge?, hne] using h.fresh entry he

/-- A forward query at another input leaves pending inputs fresh. -/
theorem PendingFresh.forward {pending : List (RateOnlyCacheEntry (U := U))}
    {table : SpongeTable StmtIn U} (h : PendingFresh pending table)
    (input output : CanonicalSpongeState U)
    (hne : ∀ entry ∈ pending, entry.stateIn ≠ input) :
    PendingFresh pending (.forward input output :: table) := by
  refine ⟨h.nodup, ?_, ?_⟩
  · intro entry he
    exact List.mem_append_right _ (h.visible entry he)
  · intro entry he
    simpa [SpongeTable.forwardLookup, SpongeTableEntry.edge?, Ne.symm (hne entry he)]
      using h.fresh entry he

/-- Popping a pending entry removes its key and preserves the properties of the other entries. -/
theorem PendingFresh.pop {pending : List (RateOnlyCacheEntry (U := U))}
    {table : SpongeTable StmtIn U} (h : PendingFresh pending table)
    (input : CanonicalSpongeState U) (tail : RateOnlyTail (U := U))
    (rest : List (RateOnlyCacheEntry (U := U)))
    (hpop : popRateOnlyTailByInput pending input = some (tail, rest)) :
    PendingFresh rest table ∧ (∀ entry ∈ rest, entry.stateIn ≠ input) ∧
      table.forwardLookup input = none := by
  have hsub := popRateOnlyTailByInput_rest_subset pending input tail rest hpop
  refine ⟨⟨popRateOnlyTailByInput_rest_keys_nodup pending input tail rest h.nodup hpop,
    fun entry he => h.visible entry (hsub entry he),
    fun entry he => h.fresh entry (hsub entry he)⟩,
    popRateOnlyTailByInput_rest_key_ne pending input tail rest h.nodup hpop, ?_⟩
  obtain ⟨entry, he, hinput, _⟩ := popRateOnlyTailByInput_some_mem pending input tail rest hpop
  simpa only [hinput] using h.fresh entry he

/-- A fresh forward output can key one residual tail without aliasing an old pending key. -/
private theorem PendingFresh.add_output {pending : List (RateOnlyCacheEntry (U := U))}
    {table : SpongeTable StmtIn U} (h : PendingFresh pending table)
    (input output : CanonicalSpongeState U)
    (hne : ∀ entry ∈ pending, entry.stateIn ≠ input)
    (hcf : SpongeTable.CollisionFree (.forward input output :: table))
    (tail : RateOnlyTail (U := U)) :
    PendingFresh (pending ++ [⟨output, tail⟩]) (.forward input output :: table) := by
  have hnew : ∀ entry ∈ pending, entry.stateIn ≠ output := by
    intro entry he heq
    exact hcf.1 (heq ▸ h.visible entry he)
  have hold := h.forward input output hne
  refine ⟨RateOnlyCacheKeysNodup_append_singleton pending ⟨output, tail⟩ h.nodup hnew, ?_, ?_⟩
  · intro entry he
    rcases List.mem_append.mp he with he | he
    · exact hold.visible entry he
    · have heq : entry = ⟨output, tail⟩ := List.mem_singleton.mp he
      subst entry
      exact List.mem_append_left _ (List.mem_cons_self ..)
  · intro entry he
    rcases List.mem_append.mp he with he | he
    · exact hold.fresh entry he
    · have heq : entry = ⟨output, tail⟩ := List.mem_singleton.mp he
      subst entry
      exact forward_output_fresh hcf

/-- Installing the remaining blocks of a new word preserves pending-input freshness. -/
theorem PendingFresh.install {pending : List (RateOnlyCacheEntry (U := U))}
    {table : SpongeTable StmtIn U} (h : PendingFresh pending table)
    (input output : CanonicalSpongeState U)
    (hpop : popRateOnlyTailByInput pending input = none)
    (hcf : SpongeTable.CollisionFree (.forward input output :: table))
    (blocks : List (Vector U (SpongeSize.R U))) :
    PendingFresh (match RateOnlyTail.ofBlocks? blocks with
      | none => pending
      | some tail => pending ++ [⟨output, tail⟩]) (.forward input output :: table) := by
  have hne := (popRateOnlyTailByInput_eq_none_iff pending input).mp hpop
  cases RateOnlyTail.ofBlocks? blocks with
  | none => exact h.forward input output hne
  | some tail => exact h.add_output input output hne hcf tail

/-- Materializing one pending block preserves freshness of the rekeyed residual tail. -/
theorem PendingFresh.consume {pending : List (RateOnlyCacheEntry (U := U))}
    {table : SpongeTable StmtIn U} (h : PendingFresh pending table)
    (input : CanonicalSpongeState U) (tail : RateOnlyTail (U := U))
    (rest : List (RateOnlyCacheEntry (U := U))) (capacity : Vector U (SpongeSize.C U))
    (hpop : popRateOnlyTailByInput pending input = some (tail, rest))
    (hcf : SpongeTable.CollisionFree (.forward input
      (materializePoppedRateOnlyTail input tail rest capacity).1 :: table)) :
    PendingFresh (materializePoppedRateOnlyTail input tail rest capacity).2
      (.forward input (materializePoppedRateOnlyTail input tail rest capacity).1 :: table) := by
  obtain ⟨hr, hne, _⟩ := h.pop input tail rest hpop
  have hforward := hr.forward input (d2sSynthesisState tail.nextRate capacity) hne
  have hcf' : SpongeTable.CollisionFree (.forward input
      (d2sSynthesisState tail.nextRate capacity) :: table) := hcf
  cases hadvance : tail.advance? with
  | none =>
    simpa [materializePoppedRateOnlyTail, materializeRateOnlyCacheEntry,
      materializeRateOnlyTail, hadvance] using hforward
  | some successor =>
    have ha := hr.add_output input (d2sSynthesisState tail.nextRate capacity) hne hcf' successor
    have hperm : List.Perm (rest ++ [⟨d2sSynthesisState tail.nextRate capacity, successor⟩])
        (⟨d2sSynthesisState tail.nextRate capacity, successor⟩ :: rest) := List.perm_append_comm
    have hn := (hperm.map RateOnlyCacheEntry.stateIn).nodup_iff.mp ha.nodup
    refine ⟨?_, ?_, ?_⟩
    · simpa [materializePoppedRateOnlyTail, materializeRateOnlyCacheEntry,
        materializeRateOnlyTail, hadvance, RateOnlyCacheKeysNodup] using hn
    · intro entry he
      apply ha.visible entry
      apply hperm.mem_iff.mpr
      simpa [materializePoppedRateOnlyTail, materializeRateOnlyCacheEntry,
        materializeRateOnlyTail, hadvance] using he
    · intro entry he
      apply ha.fresh entry
      apply hperm.mem_iff.mpr
      simpa [materializePoppedRateOnlyTail, materializeRateOnlyCacheEntry,
        materializeRateOnlyTail, hadvance] using he

end PendingInputs

/-! ## Verifier-message keys of pending tails -/

section PendingSqueezeKeys

variable {StmtIn U : Type} [SpongeSize U] [SpongeUnit U]
  [DecidableEq StmtIn] [DecidableEq U] {δ : Nat} {protocol : ProtocolSpec}

omit [SpongeUnit U] [DecidableEq StmtIn] [DecidableEq U] in
private theorem block_lt_numBlocks_iff (length block : Nat) :
    block < Lookahead.numBlocks (U := U) length ↔ block * SpongeSize.R U < length := by
  have hR := SpongeSize.R_pos U
  rw [Lookahead.numBlocks, Nat.lt_iff_add_one_le, Nat.le_div_iff_mul_le hR, Nat.add_mul,
    Nat.one_mul]
  omega

/-- Completing the next recorded permutation call advances the squeeze-block key by one. -/
private theorem honestSqueezeInput_succ (codec : Codec protocol U)
    (table : SpongeTable StmtIn U) (key : SqueezeKey StmtIn U δ protocol)
    (input output : CanonicalSpongeState U)
    (hkey : honestSqueezeInput codec table key = some input)
    (hlookup : table.forwardLookup input = some output)
    (hbound : (key.block + 1) * SpongeSize.R U < codec.challengeSize key.node) :
    honestSqueezeInput codec table { key with block := key.block + 1 } = some output := by
  simp only [honestSqueezeInput, Option.bind_eq_bind, Option.bind_eq_some_iff] at hkey ⊢
  obtain ⟨u, _, capacity, hcapacity, start, hstart, sponge, hsponge, hblocks⟩ := hkey
  refine ⟨(), by simp [hbound], capacity, hcapacity, start, hstart, sponge, hsponge, ?_⟩
  simp [iterateLookup, hblocks, hlookup]

/-- Each pending tail continues a verifier-message squeeze at a positive block index.
Its block count includes precisely the still-unmaterialized part of that word. -/
def PendingKeys (codec : Codec protocol U) (pending : List (RateOnlyCacheEntry (U := U)))
    (table : SpongeTable StmtIn U) : Prop :=
  ∀ entry ∈ pending, ∃ key : SqueezeKey StmtIn U δ protocol,
    0 < key.block ∧ honestSqueezeInput codec table key = some entry.stateIn ∧
      key.block + entry.tail.blocks.length =
        Lookahead.numBlocks (U := U) (codec.challengeSize key.node)

/-- Newly recorded answers preserve the verifier-message key of every untouched pending tail. -/
theorem PendingKeys.append (codec : Codec protocol U)
    {pending : List (RateOnlyCacheEntry (U := U))} {newer table : SpongeTable StmtIn U}
    (h : PendingKeys (δ := δ) codec pending table)
    (hfresh : SpongeTable.QueriesFresh (newer ++ table))
    (hcf : SpongeTable.CollisionFree (newer ++ table)) :
    PendingKeys (δ := δ) codec pending (newer ++ table) := by
  intro entry he
  obtain ⟨key, hpos, hkey, hlen⟩ := h entry he
  exact ⟨key, hpos, honestSqueezeInput_append codec hfresh hcf hkey, hlen⟩

/-- After materializing one block, any residual tail belongs to the next squeeze key. -/
private theorem pending_successor (codec : Codec protocol U) (table : SpongeTable StmtIn U)
    (key : SqueezeKey StmtIn U δ protocol) (input output : CanonicalSpongeState U)
    (tail successor : RateOnlyTail (U := U))
    (hkey : honestSqueezeInput codec table key = some input)
    (hlookup : table.forwardLookup input = some output)
    (hlen : key.block + tail.blocks.length =
      Lookahead.numBlocks (U := U) (codec.challengeSize key.node))
    (hnext : tail.advance? = some successor) :
    honestSqueezeInput codec table { key with block := key.block + 1 } = some output ∧
      key.block + 1 + successor.blocks.length =
        Lookahead.numBlocks (U := U) (codec.challengeSize key.node) := by
  have hs := RateOnlyTail.blocks_advance? tail successor hnext
  have hn : 0 < successor.blocks.length := by simp [RateOnlyTail.blocks]
  have htail : tail.blocks.length = 1 + successor.blocks.length := by
    have h := congrArg List.length hs
    simp only [RateOnlyTail.blocks, List.tail_cons, List.length_cons] at h ⊢
    omega
  have hb : key.block + 1 < Lookahead.numBlocks (U := U) (codec.challengeSize key.node) := by omega
  refine ⟨honestSqueezeInput_succ codec table key input output hkey hlookup
    ((block_lt_numBlocks_iff _ _).mp hb), ?_⟩
  omega

/-- Installing a word after its first block associates every residual block with that word. -/
theorem PendingKeys.install (codec : Codec protocol U)
    {pending : List (RateOnlyCacheEntry (U := U))} {table : SpongeTable StmtIn U}
    (h : PendingKeys (δ := δ) codec pending table)
    (key : SqueezeKey StmtIn U δ protocol) (input output : CanonicalSpongeState U)
    (hzero : key.block = 0) (hkey : honestSqueezeInput codec table key = some input)
    (hlookup : table.forwardLookup input = some output)
    (blocks : List (Vector U (SpongeSize.R U)))
    (hlen : 1 + blocks.length = Lookahead.numBlocks (U := U) (codec.challengeSize key.node)) :
    PendingKeys (δ := δ) codec (match RateOnlyTail.ofBlocks? blocks with
      | none => pending
      | some tail => pending ++ [⟨output, tail⟩]) table := by
  cases htail : RateOnlyTail.ofBlocks? blocks with
  | none => exact h
  | some tail =>
    have hblocks := RateOnlyTail.blocks_eq_of_ofBlocks?_eq_some blocks tail htail
    have hpos : 0 < blocks.length := by rw [← hblocks]; simp [RateOnlyTail.blocks]
    have hb : (key.block + 1) < Lookahead.numBlocks (U := U) (codec.challengeSize key.node) := by
      omega
    have hs := honestSqueezeInput_succ codec table key input output hkey hlookup
      ((block_lt_numBlocks_iff _ _).mp hb)
    intro entry he
    rcases List.mem_append.mp he with he | he
    · exact h entry he
    · have heq : entry = ⟨output, tail⟩ := List.mem_singleton.mp he
      subst entry
      refine ⟨{ key with block := key.block + 1 }, Nat.zero_lt_succ key.block, hs, ?_⟩
      simpa only [hzero, Nat.zero_add, hblocks] using hlen

/-- Advancing a pending tail also advances its verifier-message block key. -/
theorem PendingKeys.consume (codec : Codec protocol U)
    {pending : List (RateOnlyCacheEntry (U := U))} {table : SpongeTable StmtIn U}
    (h : PendingKeys (δ := δ) codec pending table)
    (input : CanonicalSpongeState U) (tail : RateOnlyTail (U := U))
    (rest : List (RateOnlyCacheEntry (U := U))) (capacity : Vector U (SpongeSize.C U))
    (hpop : popRateOnlyTailByInput pending input = some (tail, rest))
    (hlookup : table.forwardLookup input =
      some (materializePoppedRateOnlyTail input tail rest capacity).1) :
    PendingKeys (δ := δ) codec
      (materializePoppedRateOnlyTail input tail rest capacity).2 table := by
  obtain ⟨popped, hpopped, hinput, htail⟩ :=
    popRateOnlyTailByInput_some_mem pending input tail rest hpop
  obtain ⟨key, _, hkey, hlen⟩ := h popped hpopped
  rw [hinput] at hkey
  rw [htail] at hlen
  intro entry he
  rcases materializePoppedRateOnlyTail_mem_cases input tail rest capacity entry he with he | he
  · exact h entry (popRateOnlyTailByInput_rest_subset pending input tail rest hpop entry he)
  · obtain ⟨successor, hnext, rfl⟩ := he
    obtain ⟨hs, hlen⟩ := pending_successor codec table key input
      (materializePoppedRateOnlyTail input tail rest capacity).1 tail successor
      hkey hlookup hlen hnext
    exact ⟨{ key with block := key.block + 1 }, Nat.zero_lt_succ key.block, hs, hlen⟩

end PendingSqueezeKeys

/-! ## Concrete query steps -/

section QuerySteps

variable {StmtIn U : Type} [SpongeSize U] [SpongeUnit U]
  [DecidableEq StmtIn] [DecidableEq U]
  {δ : Nat} {protocol : ProtocolSpec} (codec : Codec protocol U)
  [∀ n, SampleableType (Vector U n)]

private def CacheStep (state : State StmtIn U) (table : SpongeTable StmtIn U)
    (entry : SpongeTableEntry StmtIn U)
    (next : State StmtIn U) : Prop :=
  next.table = entry :: state.table ∧
  ∃ nextTable, SpongeTable.Recorded table entry nextTable ∧
    SpongeTable.Records next.table nextTable ∧
    (nextTable.CollisionFree → PendingFresh next.pending nextTable)

private theorem hash_cacheStep (stmt : StmtIn) (state : State StmtIn U)
    (table : SpongeTable StmtIn U) (hr : SpongeTable.Records state.table table)
    (hp : PendingFresh state.pending table)
    {capacity : Vector U (SpongeSize.C U)} {next : State StmtIn U}
    (h : some (capacity, next) ∈ support (((hash (δ := δ) codec stmt).run state).run)) :
    CacheStep state table (.hash stmt capacity) next := by
  obtain ⟨capacity, heq, hlookup⟩ := hash_support codec stmt state h
  simp only [Option.some.injEq, Prod.mk.injEq] at heq
  rcases heq with ⟨rfl, rfl⟩
  simp only [State.index, hr.hashIndex_inlu_eq stmt] at hlookup
  rcases hlookup with hnone | hsome
  · have hs := SpongeTable.Recorded.hash_fresh hnone (capacity := capacity)
    exact ⟨rfl, _, hs, hr.cons hs, fun _ => hp.hash stmt capacity⟩
  · have hs := SpongeTable.Recorded.hash_cached hsome
    exact ⟨rfl, _, hs, hr.cons hs, fun _ => hp⟩

private theorem inverse_cacheStep (output : CanonicalSpongeState U) (state : State StmtIn U)
    (table : SpongeTable StmtIn U) (hr : SpongeTable.Records state.table table)
    (hcf : table.CollisionFree) (hp : PendingFresh state.pending table)
    {input : CanonicalSpongeState U} {next : State StmtIn U}
    (h : some (input, next) ∈ support (((inverse (δ := δ) codec output).run state).run)) :
    CacheStep state table (.inverse input output) next := by
  obtain ⟨input, heq, hlookup⟩ := inverse_support codec output state h
  simp only [Option.some.injEq, Prod.mk.injEq] at heq
  rcases heq with ⟨rfl, rfl⟩
  simp only [State.index, hr.permutationIndex_outlu_eq hcf output] at hlookup
  rcases hlookup with hnone | hsome
  · have hs := SpongeTable.Recorded.inverse_fresh hnone (input := input)
    exact ⟨rfl, _, hs, hr.cons hs, hp.inverse input output⟩
  · have hs := SpongeTable.Recorded.inverse_cached hsome
    exact ⟨rfl, _, hs, hr.cons hs, fun _ => hp⟩

private theorem ordinaryForward_cacheStep (input : CanonicalSpongeState U) (state : State StmtIn U)
    (table : SpongeTable StmtIn U) (hr : SpongeTable.Records state.table table)
    (hcf : table.CollisionFree) (hp : PendingFresh state.pending table)
    (hpop : popRateOnlyTailByInput state.pending input = none)
    {output : CanonicalSpongeState U} {next : State StmtIn U}
    (h : some (output, next) ∈ support (((ordinaryForward (δ := δ) codec input).run state).run)) :
    CacheStep state table (.forward input output) next := by
  obtain ⟨output, heq, hlookup⟩ := ordinaryForward_support codec input state h
  simp only [Option.some.injEq, Prod.mk.injEq] at heq
  rcases heq with ⟨rfl, rfl⟩
  simp only [State.index, hr.permutationIndex_inlu_eq hcf input] at hlookup
  rcases hlookup with hnone | hsome
  · have hs := SpongeTable.Recorded.forward_fresh hnone (output := output)
    exact ⟨rfl, _, hs, hr.cons hs, fun _ => hp.forward input output
      ((popRateOnlyTailByInput_eq_none_iff _ _).mp hpop)⟩
  · have hs := SpongeTable.Recorded.forward_cached hsome
    exact ⟨rfl, _, hs, hr.cons hs, fun _ => hp⟩

private theorem consumeTail_cacheStep (input : CanonicalSpongeState U) (state : State StmtIn U)
    (table : SpongeTable StmtIn U) (hr : SpongeTable.Records state.table table)
    (hp : PendingFresh state.pending table)
    (tail : RateOnlyTail (U := U)) (rest : List (RateOnlyCacheEntry (U := U)))
    (hpop : popRateOnlyTailByInput state.pending input = some (tail, rest))
    {output : CanonicalSpongeState U} {next : State StmtIn U}
    (h : some (output, next) ∈
      support (((consumeTail (δ := δ) codec input tail rest).run state).run)) :
    CacheStep state table (.forward input output) next := by
  obtain ⟨capacity, heq⟩ := consumeTail_support codec input tail rest state h
  simp only [Option.some.injEq, Prod.mk.injEq] at heq
  rcases heq with ⟨rfl, rfl⟩
  have hs := SpongeTable.Recorded.forward_fresh (hp.pop input tail rest hpop).2.2
    (output := (materializePoppedRateOnlyTail input tail rest capacity).1)
  exact ⟨rfl, _, hs, hr.cons hs, hp.consume input tail rest capacity hpop⟩

private theorem programForward_cacheStep (input : CanonicalSpongeState U)
    (key : SqueezeKey StmtIn U δ protocol) (state : State StmtIn U)
    (table : SpongeTable StmtIn U) (hr : SpongeTable.Records state.table table)
    (hcf : table.CollisionFree) (hp : PendingFresh state.pending table)
    (hpop : popRateOnlyTailByInput state.pending input = none)
    {output : CanonicalSpongeState U} {next : State StmtIn U}
    (h : some (output, next) ∈ support (((programForward codec input key).run state).run)) :
    CacheStep state table (.forward input output) next := by
  rcases programForward_support codec input key state h with
    ⟨hlookup, rfl⟩ | ⟨hlookup, word, rate, blocks, capacity, _, _, rfl, rfl⟩
  · have hs := SpongeTable.Recorded.forward_cached
      ((hr.permutationIndex_inlu_eq hcf input).symm.trans hlookup)
    exact ⟨rfl, _, hs, hr.cons hs, fun _ => hp⟩
  · have hs := SpongeTable.Recorded.forward_fresh
      ((hr.permutationIndex_inlu_eq hcf input).symm.trans hlookup)
      (output := d2sSynthesisState rate capacity)
    exact ⟨rfl, _, hs, hr.cons hs, fun hcf => hp.install input
      (d2sSynthesisState rate capacity) hpop hcf blocks⟩

private theorem forward_cacheStep
    (input : CanonicalSpongeState U) (state : State StmtIn U)
    (table : SpongeTable StmtIn U) (hr : SpongeTable.Records state.table table)
    (hcf : table.CollisionFree) (hp : PendingFresh state.pending table)
    {output : CanonicalSpongeState U} {next : State StmtIn U}
    (h : some (output, next) ∈ support (((forward (δ := δ) codec input).run state).run)) :
    CacheStep state table (.forward input output) next := by
  simp only [forward, StateT.run_bind, StateT.run_get, LawfulMonad.pure_bind] at h
  cases hpop : popRateOnlyTailByInput state.pending input with
  | some pair =>
    rcases pair with ⟨tail, rest⟩
    simp only [hpop] at h
    exact consumeTail_cacheStep codec input state table hr hp tail rest hpop h
  | none =>
    simp only [hpop] at h
    cases hkey : backtrackSqueezeKey (δ := δ) codec state.table input with
    | err => simp [hkey, abort] at h
    | noResult =>
      simp only [hkey] at h
      exact ordinaryForward_cacheStep codec input state table hr hcf hp hpop h
    | some key =>
      by_cases hb : key.block = 0
      · simp only [hkey, hb, ite_true] at h
        exact programForward_cacheStep codec input key state table hr hcf hp hpop h
      · simp only [hkey, hb, ite_false] at h
        exact ordinaryForward_cacheStep codec input state table hr hcf hp hpop h

/-- Every successful D2S query extends the full occurrence log by exactly that query.
The sampled table records only fresh answers; outside a capacity collision its pending tails
remain uniquely keyed, visible and unanswered. -/
theorem impl_records
    (q : (duplexSpongeOracle StmtIn U).Domain) (state : State StmtIn U)
    (table : SpongeTable StmtIn U) (hr : SpongeTable.Records state.table table)
    (hcf : table.CollisionFree) (hp : PendingFresh state.pending table)
    {answer : (duplexSpongeOracle StmtIn U).Range q} {next : State StmtIn U}
    (h : some (answer, next) ∈ support (((impl (δ := δ) codec q).run state).run)) :
    next.table = SpongeTableEntry.ofQuery q answer :: state.table ∧
    ∃ nextTable, SpongeTable.Recorded table (SpongeTableEntry.ofQuery q answer) nextTable ∧
      SpongeTable.Records next.table nextTable ∧
      (nextTable.CollisionFree → PendingFresh next.pending nextTable) := by
  rcases q with stmt | input | output
  · exact hash_cacheStep codec stmt state table hr hp h
  · exact forward_cacheStep codec input state table hr hcf hp h
  · exact inverse_cacheStep codec output state table hr hcf hp h

/-- Outside a capacity collision, a well-aligned codec makes no native D2S query abort.
The backward scan has no fork or cycle, and every parsed verifier boundary needs a positive
number of rate blocks. -/
theorem impl_ne_none (schedule : StaticProtocol) (sc : StaticCodec U schedule)
    (haligned : sc.ChallengesAligned)
    (q : (duplexSpongeOracle StmtIn U).Domain) (state : State StmtIn U)
    (table : SpongeTable StmtIn U) (hr : SpongeTable.Records state.table table)
    (hcf : table.CollisionFree) :
    none ∉ support (((impl (δ := δ) (StaticCodec.toCodec schedule sc) q).run state).run) := by
  let codec := StaticCodec.toCodec schedule sc
  intro h
  rcases q with stmt | input | output
  · obtain ⟨_, heq, _⟩ := hash_support codec stmt state h
    cases heq
  · change none ∈ support (((forward (δ := δ) codec input).run state).run) at h
    simp only [forward, StateT.run_bind, StateT.run_get, LawfulMonad.pure_bind] at h
    cases hpop : popRateOnlyTailByInput state.pending input with
    | some pair =>
      rcases pair with ⟨tail, rest⟩
      simp only [hpop] at h
      obtain ⟨_, heq⟩ := consumeTail_support codec input tail rest state h
      cases heq
    | none =>
      simp only [hpop] at h
      cases hkey : backtrackSqueezeKey (δ := δ) codec state.table input with
      | err => exact hr.backtrackSqueezeKey_ne_err codec hcf input hkey
      | noResult =>
        simp only [hkey] at h
        obtain ⟨_, heq, _⟩ := ordinaryForward_support codec input state h
        cases heq
      | some key =>
        by_cases hb : key.block = 0
        · simp only [hkey, hb, ite_true] at h
          have hh := StaticCodec.honestSqueezeInput_of_backtrackSqueezeKey
            schedule sc haligned hr hcf input key hkey
          have hbound := ((StaticCodec.honestSqueezeInput_eq_some_iff
            schedule sc table key input).mp hh).1
          exact programForward_ne_none codec input key state (by simpa [hb] using hbound) h
        · simp only [hkey, hb, ite_false] at h
          obtain ⟨_, heq, _⟩ := ordinaryForward_support codec input state h
          cases heq
  · obtain ⟨_, heq, _⟩ := inverse_support codec output state h
    cases heq

end QuerySteps

/-! ## Pending keys along a concrete execution -/

section PendingKeySteps

variable {StmtIn U : Type} [SpongeSize U] [SpongeUnit U]
  [DecidableEq StmtIn] [DecidableEq U] {δ : Nat} {protocol : ProtocolSpec}

/-- A sampled-table update preserves the keys attached to untouched pending tails. -/
private theorem PendingKeys.recorded (codec : Codec protocol U)
    {pending : List (RateOnlyCacheEntry (U := U))} {table next : SpongeTable StmtIn U}
    {entry : SpongeTableEntry StmtIn U} (h : PendingKeys (δ := δ) codec pending table)
    (hstep : SpongeTable.Recorded table entry next)
    (hfresh : next.QueriesFresh) (hcf : next.CollisionFree) :
    PendingKeys (δ := δ) codec pending next := by
  obtain ⟨newer, rfl⟩ := hstep.extends
  exact h.append codec hfresh hcf

private theorem honestSqueezeInput_recorded (codec : Codec protocol U)
    {table next : SpongeTable StmtIn U} {entry : SpongeTableEntry StmtIn U}
    (hstep : SpongeTable.Recorded table entry next)
    (hfresh : next.QueriesFresh) (hcf : next.CollisionFree)
    {key : SqueezeKey StmtIn U δ protocol} {input : CanonicalSpongeState U}
    (hkey : honestSqueezeInput codec table key = some input) :
    honestSqueezeInput codec next key = some input := by
  obtain ⟨newer, rfl⟩ := hstep.extends
  exact honestSqueezeInput_append codec hfresh hcf hkey

omit [SpongeUnit U] in
private theorem forwardLookup_recorded {table next : SpongeTable StmtIn U}
    {input output : CanonicalSpongeState U}
    (hstep : SpongeTable.Recorded table (.forward input output) next) :
    next.forwardLookup input = some output := by
  cases hstep with
  | forward_cached h => exact h
  | forward_fresh => simp [SpongeTable.forwardLookup, SpongeTableEntry.edge?]

variable [∀ n, SampleableType (Vector U n)]

/-- Every successful native query preserves the verifier-message keys of pending rate tails.
This uses the same alignment and collision conditions as the block hybrids. -/
theorem impl_pendingKeys (schedule : StaticProtocol) (sc : StaticCodec U schedule)
    (haligned : sc.ChallengesAligned)
    (q : (duplexSpongeOracle StmtIn U).Domain) (state : State StmtIn U)
    {table nextTable : SpongeTable StmtIn U} (hr : SpongeTable.Records state.table table)
    (hcf : table.CollisionFree) (hcfNext : nextTable.CollisionFree)
    (hp : PendingKeys (δ := δ) (StaticCodec.toCodec schedule sc) state.pending table)
    {answer : (duplexSpongeOracle StmtIn U).Range q} {next : State StmtIn U}
    (hstep : SpongeTable.Recorded table (SpongeTableEntry.ofQuery q answer) nextTable)
    (h : some (answer, next) ∈ support (((impl (δ := δ)
      (StaticCodec.toCodec schedule sc) q).run state).run)) :
    PendingKeys (δ := δ) (StaticCodec.toCodec schedule sc) next.pending nextTable := by
  let codec := StaticCodec.toCodec schedule sc
  have hfresh := (hr.cons hstep).queriesFresh
  have hkeep := hp.recorded codec hstep hfresh hcfNext
  rcases q with stmt | input | output
  · obtain ⟨capacity, heq, _⟩ := hash_support codec stmt state h
    simp only [Option.some.injEq, Prod.mk.injEq] at heq
    rcases heq with ⟨rfl, rfl⟩
    exact hkeep
  · change some (answer, next) ∈ support (((forward (δ := δ) codec input).run state).run) at h
    have hlookup := forwardLookup_recorded hstep
    simp only [forward, StateT.run_bind, StateT.run_get, LawfulMonad.pure_bind] at h
    cases hpop : popRateOnlyTailByInput state.pending input with
    | some pair =>
      rcases pair with ⟨tail, rest⟩
      simp only [hpop] at h
      obtain ⟨capacity, heq⟩ := consumeTail_support codec input tail rest state h
      simp only [Option.some.injEq, Prod.mk.injEq] at heq
      rcases heq with ⟨rfl, rfl⟩
      exact hkeep.consume codec input tail rest capacity hpop hlookup
    | none =>
      simp only [hpop] at h
      cases hkey : backtrackSqueezeKey (δ := δ) codec state.table input with
      | err => simp [hkey, abort] at h
      | noResult =>
        simp only [hkey] at h
        obtain ⟨output, heq, _⟩ := ordinaryForward_support codec input state h
        simp only [Option.some.injEq, Prod.mk.injEq] at heq
        rcases heq with ⟨rfl, rfl⟩
        exact hkeep
      | some key =>
        by_cases hb : key.block = 0
        · simp only [hkey, hb, ite_true] at h
          rcases programForward_support codec input key state h with
            ⟨_, rfl⟩ | ⟨_, word, rate, blocks, capacity, hlen, _, rfl, rfl⟩
          · exact hkeep
          · have hh := StaticCodec.honestSqueezeInput_of_backtrackSqueezeKey
              schedule sc haligned hr hcf input key hkey
            have hhNext := honestSqueezeInput_recorded codec hstep hfresh hcfNext hh
            exact hkeep.install codec key input (d2sSynthesisState rate capacity) hb hhNext
              hlookup blocks (by simpa [Nat.add_comm] using hlen)
        · simp only [hkey, hb, ite_false] at h
          obtain ⟨output, heq, _⟩ := ordinaryForward_support codec input state h
          simp only [Option.some.injEq, Prod.mk.injEq] at heq
          rcases heq with ⟨rfl, rfl⟩
          exact hkeep
  · obtain ⟨input, heq, _⟩ := inverse_support codec output state h
    simp only [Option.some.injEq, Prod.mk.injEq] at heq
    rcases heq with ⟨rfl, rfl⟩
    exact hkeep

omit [∀ n, SampleableType (Vector U n)] in
/-- A pending-tail hit belongs to a positive squeeze-block index, so it cannot be a new
verifier-message query in D2STrace. -/
theorem PendingKeys.backtrack_positive (schedule : StaticProtocol) (sc : StaticCodec U schedule)
    (haligned : sc.ChallengesAligned)
    {state : State StmtIn U} {table : SpongeTable StmtIn U}
    (hr : SpongeTable.Records state.table table) (hcf : table.CollisionFree)
    (hp : PendingKeys (δ := δ) (StaticCodec.toCodec schedule sc) state.pending table)
    {input : CanonicalSpongeState U} {tail : RateOnlyTail (U := U)}
    {rest : List (RateOnlyCacheEntry (U := U))}
    (hpop : popRateOnlyTailByInput state.pending input = some (tail, rest)) :
    ∃ key : SqueezeKey StmtIn U δ schedule.toProtocol, 0 < key.block ∧
      backtrackSqueezeKey (StaticCodec.toCodec schedule sc) state.table input = .some key := by
  obtain ⟨entry, he, hinput, _⟩ := popRateOnlyTailByInput_some_mem _ _ _ _ hpop
  obtain ⟨key, hpos, hkey, _⟩ := hp entry he
  refine ⟨key, hpos, StaticCodec.backtrackSqueezeKey_eq_of_records schedule sc haligned hcf hr
    key input ?_⟩
  simpa only [hinput] using hkey

end PendingKeySteps

/-! ## Source queries and the final occurrence log -/

section SourceLogs

variable {StmtIn U : Type} [SpongeSize U] [SpongeUnit U]
  [DecidableEq StmtIn] [DecidableEq U] {δ : Nat}
  [∀ n, SampleableType (Vector U n)]

/-- Off collisions, pending-cache priority does not suppress any source verifier-message query.
The query log agrees exactly with the first-block boundaries recovered by BackTrack. -/
theorem impl_queryKeys_of_records (schedule : StaticProtocol) (sc : StaticCodec U schedule)
    (haligned : sc.ChallengesAligned)
    (q : (duplexSpongeOracle StmtIn U).Domain) (state : State StmtIn U)
    {table : SpongeTable StmtIn U} (hr : SpongeTable.Records state.table table)
    (hcf : table.CollisionFree)
    (hp : PendingKeys (δ := δ) (StaticCodec.toCodec schedule sc) state.pending table)
    (answer : (duplexSpongeOracle StmtIn U).Range q) (next : State StmtIn U)
    (log : (challengeWordSpec StmtIn U δ (StaticCodec.toCodec schedule sc) + unifSpec).QueryLog)
    (h : (some (answer, next), log) ∈ support
      (((impl (StaticCodec.toCodec schedule sc) q).run state).run).withQueryLog) :
    log.fst.map Sigma.fst = match (generalizing := false) q with
      | .inr (.inl input) =>
        match backtrackSqueezeKey (δ := δ) (StaticCodec.toCodec schedule sc) state.table input with
        | .some key => if key.block = 0 then [(key.stmt, key.salt, key.node)] else []
        | _ => []
      | _ => [] := by
  have hlog := impl_queryKeys q state answer next log h
  rcases q with stmt | input | output
  · exact hlog
  · dsimp only at hlog ⊢
    cases hpop : popRateOnlyTailByInput state.pending input with
    | none =>
      cases hkey : backtrackSqueezeKey (δ := δ) (StaticCodec.toCodec schedule sc) state.table input
      <;> simp_all only
    | some pair =>
      rcases pair with ⟨tail, rest⟩
      obtain ⟨key, hpos, hkey⟩ := hp.backtrack_positive schedule sc haligned hr hcf hpop
      simpa only [hpop, hkey, show key.block ≠ 0 by omega, ite_false] using hlog
  · exact hlog

/-- Every native source query is the same first-block query that BackTrack recovers from the
final public occurrence log. Cached forward answers retain their source-query occurrence. -/
theorem impl_queryKeys_from_final_log (schedule : StaticProtocol) (sc : StaticCodec U schedule)
    (haligned : sc.ChallengesAligned)
    (q : (duplexSpongeOracle StmtIn U).Domain) (state : State StmtIn U)
    {table after newer all : SpongeTable StmtIn U}
    (hr : SpongeTable.Records state.table table) (hcf : table.CollisionFree)
    (hp : PendingKeys (δ := δ) (StaticCodec.toCodec schedule sc) state.pending table)
    (answer : (duplexSpongeOracle StmtIn U).Range q) (next : State StmtIn U)
    (hstep : SpongeTable.Recorded table (SpongeTableEntry.ofQuery q answer) after)
    (hall : SpongeTable.Records all (newer ++ after))
    (hcfAll : SpongeTable.CollisionFree (newer ++ after))
    (log : (challengeWordSpec StmtIn U δ (StaticCodec.toCodec schedule sc) + unifSpec).QueryLog)
    (h : (some (answer, next), log) ∈ support
      (((impl (StaticCodec.toCodec schedule sc) q).run state).run).withQueryLog) :
    log.fst.map Sigma.fst = match (generalizing := false) q with
      | .inr (.inl input) =>
        match backtrackSqueezeKey (δ := δ) (StaticCodec.toCodec schedule sc) all input with
        | .some key => if key.block = 0 then [(key.stmt, key.salt, key.node)] else []
        | _ => []
      | _ => [] := by
  have hlog := impl_queryKeys_of_records schedule sc haligned q state hr hcf hp answer next log h
  rcases q with stmt | input | output
  · exact hlog
  · dsimp only at hlog ⊢
    rw [StaticCodec.backtrackSqueezeKey_recorded_forward schedule sc haligned hr hstep hall hcfAll]
    exact hlog
  · exact hlog

end SourceLogs

/-! ## The distribution of a consumed rate tail -/

/-! ## Source words and their answered inputs -/

section WordCache

variable {StmtIn U : Type} [SpongeSize U] [SpongeUnit U]
  [DecidableEq StmtIn] [DecidableEq U] {δ : Nat} {protocol : ProtocolSpec}
  (codec : Codec protocol U)

/-- Each cached source word was requested at an answered first squeeze input. -/
def WordCacheInputs (cache : (challengeWordSpec StmtIn U δ codec).QueryCache)
    (table : SpongeTable StmtIn U) : Prop :=
  ∀ key reply, cache key = some reply → ∃ input output,
    honestSqueezeInput codec table ⟨key.1, key.2.1, key.2.2, 0⟩ = some input ∧
    table.forwardLookup input = some output

/-- An empty source cache has no programmed words. -/
theorem WordCacheInputs.empty (table : SpongeTable StmtIn U) :
    WordCacheInputs (δ := δ) codec ∅ table := by
  intro key reply h
  simp at h

/-- Later fresh, collision-free samples preserve the input of every cached source word. -/
theorem WordCacheInputs.append {cache : (challengeWordSpec StmtIn U δ codec).QueryCache}
    {table newer : SpongeTable StmtIn U} (h : WordCacheInputs codec cache table)
    (hfresh : (newer ++ table).QueriesFresh) (hcf : (newer ++ table).CollisionFree) :
    WordCacheInputs codec cache (newer ++ table) := by
  intro key reply hreply
  obtain ⟨input, output, hinput, houtput⟩ := h key reply hreply
  exact ⟨input, output, honestSqueezeInput_append codec hfresh hcf hinput,
    SpongeTable.forwardLookup_append hfresh hcf houtput⟩

/-- An unanswered first squeeze input cannot have a cached source word. -/
theorem WordCacheInputs.fresh {cache : (challengeWordSpec StmtIn U δ codec).QueryCache}
    {table : SpongeTable StmtIn U} (h : WordCacheInputs codec cache table)
    (key : (challengeWordSpec StmtIn U δ codec).Domain)
    (input : CanonicalSpongeState U)
    (hinput : honestSqueezeInput codec table ⟨key.1, key.2.1, key.2.2, 0⟩ = some input)
    (hfresh : table.forwardLookup input = none) : cache key = none := by
  cases hreply : cache key with
  | none => rfl
  | some reply =>
    obtain ⟨other, output, hother, houtput⟩ := h key reply hreply
    have heq : other = input := Option.some.inj (hother.symm.trans hinput)
    subst other
    rw [hfresh] at houtput
    cases houtput

variable [DecidableEq (ChallengeNode plainRoles protocol)]

/-- Installing a source word records the forward input that requested it. -/
theorem WordCacheInputs.cacheQuery
    {cache : (challengeWordSpec StmtIn U δ codec).QueryCache}
    {table : SpongeTable StmtIn U} (h : WordCacheInputs codec cache table)
    (key : (challengeWordSpec StmtIn U δ codec).Domain)
    (reply : (challengeWordSpec StmtIn U δ codec).Range key)
    (input output : CanonicalSpongeState U)
    (hinput : honestSqueezeInput codec table ⟨key.1, key.2.1, key.2.2, 0⟩ = some input)
    (houtput : table.forwardLookup input = some output) :
    WordCacheInputs codec (cache.cacheQuery key reply) table := by
  intro other answer hanswer
  by_cases heq : other = key
  · subst other
    exact ⟨input, output, hinput, houtput⟩
  · rw [QueryCache.cacheQuery_of_ne _ _ heq] at hanswer
    exact h other answer hanswer

end WordCache

section Sampling

variable {StmtIn U : Type} [SpongeSize U] [SpongeUnit U]
  {δ : Nat} {protocol : ProtocolSpec} (codec : Codec protocol U)
  [∀ n, SampleableType (Vector U n)]

/-- A native pending-tail step samples a capacity without modifying the source state. -/
theorem consumeTail_simulateQ {σ : Type}
    (source : QueryImpl (challengeWordSpec StmtIn U δ codec + unifSpec) (StateT σ ProbComp))
    (hcoins : ∀ n, source (.inr n) = StateT.lift (query (spec := unifSpec) n))
    (input : CanonicalSpongeState U) (tail : RateOnlyTail (U := U))
    (rest : List (RateOnlyCacheEntry (U := U))) (state : State StmtIn U) (s : σ) :
    (simulateQ source (((consumeTail codec input tail rest).run state).run)).run s =
      (fun capacity =>
        let next := materializePoppedRateOnlyTail input tail rest capacity
        (some (next.1, { state with
          table := .forward input next.1 :: state.table, pending := next.2 }), s)) <$>
        ($ᵗ (Vector U (SpongeSize.C U))) := by
  have hsample {α : Type} (program : ProbComp α) :
      (simulateQ source (liftComp program (challengeWordSpec StmtIn U δ codec + unifSpec))).run s =
        (fun x => (x, s)) <$> program :=
    QueryImpl.Stateful.simulateQ_liftComp_run_of_query source
      (fun n s => by
        change (simulateQ source (query
          (spec := challengeWordSpec StmtIn U δ codec + unifSpec) (.inr n))).run s = _
        rw [simulateQ_HasQuery_query, hcoins]
        rfl) program s
  rw [consumeTail_run, simulateQ_map, StateT.run_map, hsample, Functor.map_map]

/-- Exposing a uniformly sampled pending tail gives a fresh uniform rate and capacity.
The remaining tails retain their independent law at the updated inputs, jointly with the
wrapper and source states. -/
theorem consumeTail_sampled_evalDistEq {σ : Type}
    (source : QueryImpl (challengeWordSpec StmtIn U δ codec + unifSpec) (StateT σ ProbComp))
    (hcoins : ∀ n, source (.inr n) = StateT.lift (query (spec := unifSpec) n))
    (input : CanonicalSpongeState U) (count : Nat)
    (rest : List (CanonicalSpongeState U × Nat)) (state : State StmtIn U) (s : σ) :
    (do
      let tail ← RateOnlyTail.sample (U := U) count
      let pending ← RateOnlyCache.sample rest
      (simulateQ source (((consumeTail codec input tail pending).run state).run)).run s) =ᵈ
    (do
      let rate ← $ᵗ (Vector U (SpongeSize.R U))
      let capacity ← $ᵗ (Vector U (SpongeSize.C U))
      let output := d2sSynthesisState rate capacity
      let pending ← RateOnlyCache.sample (match count with
        | 0 => rest
        | count + 1 => (output, count) :: rest)
      pure (some (output, { state with
        table := .forward input output :: state.table, pending }), s)) := by
  simp_rw [consumeTail_simulateQ codec source hcoins]
  let finish := fun (next : CanonicalSpongeState U × List (RateOnlyCacheEntry (U := U))) =>
    (some (next.1, { state with
      table := .forward input next.1 :: state.table, pending := next.2 }), s)
  have hswap := EvalDistEq.bind_bind_swap
    (do let tail ← RateOnlyTail.sample (U := U) count
        let pending ← RateOnlyCache.sample rest
        pure (tail, pending))
    ($ᵗ (Vector U (SpongeSize.C U)))
    (fun pair capacity => pure (finish
      (materializePoppedRateOnlyTail input pair.1 pair.2 capacity)))
  simp only [bind_assoc, LawfulMonad.pure_bind] at hswap
  refine EvalDistEq.trans (by simpa only [map_eq_pure_bind] using hswap) ?_
  have hmaterialize := fun capacity =>
    (RateOnlyCache.sample_materialize input capacity count rest).map finish
  refine EvalDistEq.trans (EvalDistEq.bind_right _ fun capacity => ?_)
    (EvalDistEq.bind_bind_swap ($ᵗ (Vector U (SpongeSize.C U)))
      ($ᵗ (Vector U (SpongeSize.R U))) (fun capacity rate => do
        let output := d2sSynthesisState rate capacity
        let pending ← RateOnlyCache.sample (match count with
          | 0 => rest
          | count + 1 => (output, count) :: rest)
        pure (finish (output, pending))))
  cases count <;>
    simpa only [map_eq_pure_bind, bind_assoc, LawfulMonad.pure_bind] using hmaterialize capacity

variable [DecidableEq StmtIn] [DecidableEq U]

/-- A fresh uniform word can be sampled as independent rate blocks, while retaining
exactly that word in the source state. Only the first capacity is materialized. -/
theorem programForward_uniform_fresh {σ : Type}
    (source : QueryImpl (challengeWordSpec StmtIn U δ codec + unifSpec) (StateT σ ProbComp))
    (hcoins : ∀ n, source (.inr n) = StateT.lift (query (spec := unifSpec) n))
    (input : CanonicalSpongeState U) (key : SqueezeKey StmtIn U δ protocol)
    (state : State StmtIn U) (s : σ)
    (sourceState : Vector U (codec.challengeSize key.node) → σ)
    (hfresh : TraceTableOps.inlu state.index.p input = none)
    (hword : (source (.inl (key.stmt, key.salt, key.node))).run s =
      (fun word => ((codec.decode key.node word, word), sourceState word)) <$>
        ($ᵗ (Vector U (codec.challengeSize key.node)))) :
    (simulateQ source (((programForward codec input key).run state).run)).run s =ᵈ
    (do
      let blocks ← $ᵗ (List.Vector (Vector U (SpongeSize.R U))
        (Lookahead.numBlocks (U := U) (codec.challengeSize key.node)))
      let word := Vector.ofFn (fun i : Fin (codec.challengeSize key.node) =>
        (blocks.toList.flatMap Vector.toList).getD i.val 0)
      match blocks.toList with
      | [] => pure (none, sourceState word)
      | rate :: rest =>
        let capacity ← $ᵗ (Vector U (SpongeSize.C U))
        let output := d2sSynthesisState rate capacity
        let pending : List (RateOnlyCacheEntry (U := U)) := match RateOnlyTail.ofBlocks? rest with
          | none => state.pending
          | some tail => state.pending ++ [(⟨output, tail⟩ : RateOnlyCacheEntry (U := U))]
        pure (some (output, { state with
          table := .forward input output :: state.table, pending }), sourceState word)) := by
  have hsample {α : Type} (program : ProbComp α) (s : σ) :
      (simulateQ source (liftComp program (challengeWordSpec StmtIn U δ codec + unifSpec))).run s =
        (fun x => (x, s)) <$> program :=
    QueryImpl.Stateful.simulateQ_liftComp_run_of_query source
      (fun n s => by
        change (simulateQ source (query
          (spec := challengeWordSpec StmtIn U δ codec + unifSpec) (.inr n))).run s = _
        rw [simulateQ_HasQuery_query, hcoins]
        rfl) program s
  let finish : (Option (List (Vector U (SpongeSize.R U)) × State StmtIn U) × σ) →
      ProbComp (Option (CanonicalSpongeState U × State StmtIn U) × σ) := fun result =>
    match result.1 with
    | none => pure (none, result.2)
    | some ([], _) => pure (none, result.2)
    | some (rate :: rest, _) => do
      let capacity ← $ᵗ (Vector U (SpongeSize.C U))
      let output := d2sSynthesisState rate capacity
      let pending : List (RateOnlyCacheEntry (U := U)) := match RateOnlyTail.ofBlocks? rest with
        | none => state.pending
        | some tail => state.pending ++ [(⟨output, tail⟩ : RateOnlyCacheEntry (U := U))]
      pure (some (output, { state with
        table := .forward input output :: state.table, pending }), result.2)
  have h := (rateBlocks_uniform_joint codec source hcoins (codec.challengeSize key.node)
    state sourceState).bind_left (fun pair => finish pair.2)
  simp only [bind_assoc, LawfulMonad.pure_bind, bind_map_left] at h
  have heq : (do
      let word ← $ᵗ (Vector U (codec.challengeSize key.node))
      let result ← (simulateQ source
        (((rateBlocks (δ := δ) codec (Lookahead.numBlocks (U := U)
          (codec.challengeSize key.node)) word.toList).run state).run)).run
          (sourceState word)
      finish result) =
        (simulateQ source (((programForward codec input key).run state).run)).run s := by
    symm
    rw [programForward_run_of_fresh codec input key state hfresh]
    simp only [simulateQ_bind, simulateQ_HasQuery_query, StateT.run_bind]
    change (do
      let pair : (TwoParty.Lens.Move plainRoles (key.node.val.position protocol) ×
          Vector U (codec.challengeSize key.node)) × σ ←
        (source (.inl (key.stmt, key.salt, key.node))).run s
      let result ← (simulateQ source (((rateBlocks (δ := δ) codec
        (Lookahead.numBlocks (U := U) (codec.challengeSize key.node)) pair.1.2.toList).run
          state).run)).run pair.2
      (simulateQ source (match result.1 with
        | none => pure none
        | some ([], _) => pure none
        | some (rate :: rest, _) => do
          let capacity ← liftComp ($ᵗ (Vector U (SpongeSize.C U)))
            (challengeWordSpec StmtIn U δ codec + unifSpec)
          let output := d2sSynthesisState rate capacity
          let pending : List (RateOnlyCacheEntry (U := U)) := match RateOnlyTail.ofBlocks? rest with
            | none => state.pending
            | some tail => state.pending ++ [(⟨output, tail⟩ : RateOnlyCacheEntry (U := U))]
          pure (some (output, { state with
            table := .forward input output :: state.table, pending })))).run result.2) = _
    rw [hword, bind_map_left]
    congr 1
    funext word
    congr 1
    funext result
    rcases result with ⟨result, sourceState⟩
    rcases result with _ | ⟨blocks, next⟩
    · rfl
    · cases blocks with
      | nil => rfl
      | cons rate rest =>
        simp only [simulateQ_bind, StateT.run_bind, hsample, bind_map_left,
          simulateQ_pure, StateT.run_pure]
        rfl
  rw [heq] at h
  refine h.trans (EvalDistEq.bind_right _ fun blocks => ?_)
  cases blocks.toList <;> simp only [finish] <;> exact EvalDistEq.rfl

end Sampling

/-! ## Whole-program source logs -/

section LoggedRuns

variable {StmtIn U : Type} [SpongeSize U] [SpongeUnit U]
  [DecidableEq StmtIn] [DecidableEq U] {δ : Nat} {protocol : ProtocolSpec}
  (codec : Codec protocol U)
  [∀ n, SampleableType (Vector U n)]

private theorem withQueryLog_map {ι α β : Type} {spec : OracleSpec ι}
    (f : α → β) (program : OracleComp spec α) :
    (f <$> program).withQueryLog = Prod.map f id <$> program.withQueryLog := by
  simp only [withQueryLog, simulateQ_map, WriterT.run_map]
  rfl

private theorem support_of_logged {ι α : Type} {spec : OracleSpec ι}
    (program : OracleComp spec α) (answer : α) (log : spec.QueryLog)
    (h : (answer, log) ∈ support program.withQueryLog) : answer ∈ support program := by
  have hh : answer ∈ support (Prod.fst <$> program.withQueryLog) :=
    by rw [_root_.support_map]; exact ⟨(answer, log), h, rfl⟩
  simpa [withQueryLog, QueryImpl.fst_map_run_withLogging] using hh

private theorem run_logged_query_bind {α : Type}
    (q : (duplexSpongeOracle StmtIn U).Domain)
    (cont : (duplexSpongeOracle StmtIn U).Range q →
      OracleComp (duplexSpongeOracle StmtIn U) α) (state : State StmtIn U) :
    (((simulateQ (impl (δ := δ) codec)
      ((liftM (OracleSpec.query q) : OracleComp (duplexSpongeOracle StmtIn U) _) >>=
        cont).withQueryLog).run state).run) =
    (do
      let first ← ((impl (δ := δ) codec q).run state).run
      match first with
      | none => pure none
      | some (value, middle) =>
        (fun result => result.map fun ((out, log), last) =>
          ((out, ⟨q, value⟩ :: log), last)) <$>
          (((simulateQ (impl (δ := δ) codec) (cont value).withQueryLog).run middle).run)) := by
  simp only [withQueryLog_bind, withQueryLog_query, bind_assoc, LawfulMonad.pure_bind,
    simulateQ_bind, simulateQ_map, simulateQ_spec_query, StateT.run_bind, StateT.run_map,
    OptionT.run_bind, OptionT.run_map, Option.elimM]
  congr 1
  funext first
  rcases first with _ | ⟨value, middle⟩ <;> rfl

/-- A successful native run retains every sponge occurrence in reverse execution order. -/
theorem run_occurrences {α : Type}
    (program : OracleComp (duplexSpongeOracle StmtIn U) α)
    (state next : State StmtIn U) (answer : α) (log : (duplexSpongeOracle StmtIn U).QueryLog)
    (h : some ((answer, log), next) ∈ support
      (((simulateQ (impl (δ := δ) codec) program.withQueryLog).run state).run)) :
    next.table = (log.map fun entry => SpongeTableEntry.ofQuery entry.1 entry.2).reverse ++
      state.table := by
  induction program using OracleComp.inductionOn generalizing state next answer log with
  | pure a =>
    simp only [withQueryLog_pure, simulateQ_pure, StateT.run_pure, OptionT.run_pure,
      mem_support_pure_iff, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨⟨rfl, rfl⟩, rfl⟩
    rfl
  | query_bind q cont ih =>
    simp only [withQueryLog_bind, withQueryLog_query, bind_assoc,
      LawfulMonad.pure_bind,
      simulateQ_bind, simulateQ_map, simulateQ_spec_query,
      StateT.run_bind, StateT.run_map, OptionT.run_bind, OptionT.run_map,
      Option.elimM, mem_support_bind_iff] at h
    obtain ⟨result, hresult, h⟩ := h
    cases result with
    | none => simp at h
    | some pair =>
      rcases pair with ⟨value, middle⟩
      simp only [Option.elim_some, _root_.support_map] at h
      obtain ⟨result, hrest, heq⟩ := h
      cases result with
      | none => cases heq
      | some pair =>
        rcases pair with ⟨⟨out, tail⟩, last⟩
        simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at heq
        rcases heq with ⟨⟨rfl, rfl⟩, rfl⟩
        rw [ih value middle last out tail hrest, impl_occurrence codec q state value middle hresult]
        simp [List.reverse_cons, List.append_assoc]
end LoggedRuns

section FinalLog

variable {StmtIn U : Type} [SpongeSize U] [SpongeUnit U]
  [DecidableEq StmtIn] [DecidableEq U] {δ : Nat}
  [∀ n, SampleableType (Vector U n)]

/-- On a collision-free recorded execution, the source query log is precisely the
first-block boundaries recovered from the final occurrence log. Repeats keep their place. -/
theorem run_queryKeys_from_final_log {α : Type}
    (schedule : StaticProtocol) (sc : StaticCodec U schedule)
    (haligned : sc.ChallengesAligned)
    (program : OracleComp (duplexSpongeOracle StmtIn U) α)
    (state next : State StmtIn U) (answer : α) (log : (duplexSpongeOracle StmtIn U).QueryLog)
    (sourceLog : (challengeWordSpec StmtIn U δ (StaticCodec.toCodec schedule sc) +
      unifSpec).QueryLog)
    {table final : SpongeTable StmtIn U}
    (hr : SpongeTable.Records state.table table)
    (hall : SpongeTable.Records next.table final) (hcf : final.CollisionFree)
    (hp : PendingKeys (δ := δ) (StaticCodec.toCodec schedule sc) state.pending table)
    (h : (some ((answer, log), next), sourceLog) ∈ support
      ((((simulateQ (impl (δ := δ) (StaticCodec.toCodec schedule sc))
        program.withQueryLog).run state).run).withQueryLog)) :
    sourceLog.fst.map Sigma.fst = log.flatMap (fun entry => match entry.1 with
      | .inr (.inl input) =>
        match backtrackSqueezeKey (δ := δ) (StaticCodec.toCodec schedule sc) next.table input with
        | .some key => if key.block = 0 then [(key.stmt, key.salt, key.node)] else []
        | _ => []
      | _ => []) := by
  let codec := StaticCodec.toCodec schedule sc
  induction program using OracleComp.inductionOn
      generalizing state next answer log sourceLog table with
  | pure a =>
    simp only [withQueryLog_pure, simulateQ_pure, StateT.run_pure, OptionT.run_pure,
      mem_support_pure_iff, Prod.mk.injEq, Option.some.injEq] at h
    rcases h with ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩
    rfl
  | query_bind q cont ih =>
    rw [run_logged_query_bind] at h
    rw [withQueryLog_bind, mem_support_bind_iff] at h
    obtain ⟨⟨first, headLog⟩, hfirst, h⟩ := h
    cases first with
    | none => simp at h
    | some pair =>
      rcases pair with ⟨value, middle⟩
      simp only [withQueryLog_map, Functor.map_map, _root_.support_map, Set.mem_image] at h
      obtain ⟨⟨second, tailLog⟩, hsecond, heq⟩ := h
      cases second with
      | none => cases heq
      | some pair =>
        rcases pair with ⟨⟨out, tail⟩, last⟩
        simp only [Prod.map_apply, id_eq,
          Option.map_some, Prod.mk.injEq, Option.some.injEq] at heq
        rcases heq with ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩
        have hquery := support_of_logged _ _ _ hfirst
        have htail := support_of_logged _ _ _ hsecond
        have hocc := impl_occurrence codec q state value middle hquery
        have hlast := run_occurrences codec (cont value) middle last out tail htail
        have hall' := hall
        rw [hlast] at hall'
        obtain ⟨midTable, newer, hmid, hfinal⟩ := hall'.split_append
        have hmidCf : midTable.CollisionFree := by
          rw [hfinal] at hcf
          exact hcf.of_append
        have hmid' := hmid
        rw [hocc] at hmid'
        cases hmid' with
        | cons hbefore hstep =>
          have heq := hr.functional hbefore
          subst heq
          obtain ⟨added, hmidExt⟩ := hstep.extends
          have hbeforeCf : table.CollisionFree := by
            rw [hmidExt] at hmidCf
            exact hmidCf.of_append
          have hpMid := impl_pendingKeys schedule sc haligned q state hr hbeforeCf hmidCf
            hp hstep hquery
          have hhead := impl_queryKeys_from_final_log schedule sc haligned q state hr
            hbeforeCf hp value middle hstep (hfinal ▸ hall) (hfinal ▸ hcf) headLog hfirst
          rw [QueryLog.fst_append, List.map_append]
          rw [hhead]
          rw [ih value middle last out tail tailLog hmid hall hpMid hsecond, List.flatMap_cons]

end FinalLog

end Interactive.DuplexSponge.D2SQuery
