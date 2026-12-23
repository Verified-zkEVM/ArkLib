/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen, Yuxi Zheng, Michele Orrù
-/
module

public import ArkLib.Interactive.FiatShamir.DuplexSponge.Soundness.RateCache
public import ArkLib.Interactive.FiatShamir.DuplexSponge.Soundness.BlockPool

/-!
# Joint completion of source words and pending rate tails

The coupling records the outputs already returned for each verifier word.
For a recorded rate prefix `b₀, …, bⱼ₋₁`, it samples the remaining `L − j` blocks once.
The source word and the pending rate tail share that suffix. The wrapper samples each
permutation capacity when it receives the corresponding forward query.

These histories are proof data. `SqueezeHistory.Valid` ties each history to actual forward
edges and an honest verifier-message boundary. It does not replace BackTrack or LookAhead in
the executable wrapper or extractor.

## Main definitions

* `SqueezeHistory` records one source word's first input and delivered permutation outputs.
* `SqueezeHistory.Valid` requires its pending frontier to have no recorded forward answer.
* `fillHistories` jointly samples the source cache and the remaining rate tails.

## Main results

* `programForward_fillHistories` retains the source cache when a new word is programmed.
* `forward_uniform_history` applies the joint completion law to the native forward handler.
* `SqueezeHistory.fill_advance` exposes one rate block while preserving the joint word law.
* `fillHistories_wordCacheInputs` ties every reconstructed cache entry to an answered input.
* `fillHistories_pending` locates each pending tail at its recorded frontier.

## References

* [Chiesa, A. and Orrù, M., *A Fiat–Shamir Transformation From Duplex Sponges*][CO25],
  Sections 5.4–5.5.
-/

@[expose] public section
namespace Interactive.DuplexSponge.D2SQuery
open OracleComp OracleSpec Interaction PFunctor FreeM
open DuplexSpongeFS ProverTransform DSTraceStorage
variable {StmtIn U : Type} [SpongeSize U] [SpongeUnit U]
  {δ : Nat} {protocol : ProtocolSpec}

/-- Proof history of one source word: the first input, the outputs already returned and the
number of rate blocks still hidden. It records no unsampled permutation capacities. -/
structure SqueezeHistory (StmtIn U : Type) [SpongeSize U] (δ : Nat) (protocol : ProtocolSpec) where
  key : StmtIn × Vector U δ × ChallengeNode plainRoles protocol
  start : CanonicalSpongeState U
  outputs : List (CanonicalSpongeState U)
  remaining : Nat

/-- The next permutation input of a partially delivered word. -/
def SqueezeHistory.frontier (history : SqueezeHistory StmtIn U δ protocol) :
    CanonicalSpongeState U := history.outputs.getLastD history.start

/-- Record one returned block and defer every later capacity. -/
def SqueezeHistory.advance (history : SqueezeHistory StmtIn U δ protocol)
    (output : CanonicalSpongeState U) : SqueezeHistory StmtIn U δ protocol :=
  { history with outputs := history.outputs ++ [output], remaining := history.remaining - 1 }

omit [SpongeUnit U] in
/-- A delivered block becomes the next input, whether or not more blocks remain. -/
theorem SqueezeHistory.frontier_advance (history : SqueezeHistory StmtIn U δ protocol)
    (output : CanonicalSpongeState U) : (history.advance output).frontier = output := by
  simp [SqueezeHistory.frontier, SqueezeHistory.advance]

section RecordedHistories

variable [DecidableEq StmtIn] [DecidableEq U] (codec : Codec protocol U)

/-- A word history follows actual forward edges, begins at its parsed verifier-message
boundary, and stops at an unanswered input whenever some blocks remain. -/
structure SqueezeHistory.Valid (history : SqueezeHistory StmtIn U δ protocol)
    (table : SpongeTable StmtIn U) : Prop where
  nonempty : history.outputs ≠ []
  length : history.outputs.length + history.remaining =
    Lookahead.numBlocks (U := U) (codec.challengeSize history.key.2.2)
  first : honestSqueezeInput codec table
    ⟨history.key.1, history.key.2.1, history.key.2.2, 0⟩ = some history.start
  chain : (history.start :: history.outputs).IsChain (fun a b => .forward a b ∈ table)
  fresh : 0 < history.remaining → table.forwardLookup history.frontier = none

/-- Later fresh samples preserve a delivered history if its pending frontier is still
unanswered. No new assumption is needed when the word is fully delivered. -/
theorem SqueezeHistory.Valid.append {history : SqueezeHistory StmtIn U δ protocol}
    {table newer : SpongeTable StmtIn U} (h : history.Valid codec table)
    (hfresh : (newer ++ table).QueriesFresh) (hcf : (newer ++ table).CollisionFree)
    (hstop : 0 < history.remaining →
      (newer ++ table).forwardLookup history.frontier = none) :
    history.Valid codec (newer ++ table) :=
  ⟨h.nonempty, h.length, honestSqueezeInput_append codec hfresh hcf h.first,
    h.chain.imp (fun _ _ he => List.mem_append_right _ he), hstop⟩

/-- Materializing the next block extends the recorded chain and advances its frontier. -/
theorem SqueezeHistory.Valid.advance {history : SqueezeHistory StmtIn U δ protocol}
    {table : SpongeTable StmtIn U} (h : history.Valid codec table)
    (output : CanonicalSpongeState U) (hremaining : 0 < history.remaining)
    (hfresh : SpongeTable.QueriesFresh (.forward history.frontier output :: table))
    (hcf : SpongeTable.CollisionFree (.forward history.frontier output :: table)) :
    (history.advance output).Valid codec (.forward history.frontier output :: table) := by
  refine ⟨by simp [SqueezeHistory.advance], ?_, ?_, ?_, ?_⟩
  · have hlen := h.length
    simp only [SqueezeHistory.advance, List.length_append, List.length_singleton]
    omega
  · exact honestSqueezeInput_append codec
      (newer := [.forward history.frontier output]) hfresh hcf h.first
  · change ((history.start :: history.outputs) ++ [output]).IsChain _
    refine (h.chain.imp (fun _ _ he => List.mem_cons_of_mem _ he)).append (by simp) ?_
    intro x hx y hy
    have hx' : x = history.frontier := by
      simpa [List.getLast?_cons, SqueezeHistory.frontier, List.getLastD_eq_getLast?] using hx.symm
    have hy' : y = output := by simpa using hy.symm
    subst x
    subst y
    exact List.mem_cons_self
  · intro _
    simpa only [SqueezeHistory.frontier_advance] using forward_output_fresh hcf

/-- Programming a fresh first block creates a valid history of that verifier word. -/
theorem SqueezeHistory.Valid.initial {table : SpongeTable StmtIn U}
    (key : StmtIn × Vector U δ × ChallengeNode plainRoles protocol)
    (input output : CanonicalSpongeState U) (count : Nat)
    (hfirst : honestSqueezeInput codec table ⟨key.1, key.2.1, key.2.2, 0⟩ = some input)
    (hcount : Lookahead.numBlocks (U := U) (codec.challengeSize key.2.2) = count + 1)
    (hfresh : SpongeTable.QueriesFresh (.forward input output :: table))
    (hcf : SpongeTable.CollisionFree (.forward input output :: table)) :
    (⟨key, input, [output], count⟩ : SqueezeHistory StmtIn U δ protocol).Valid codec
      (.forward input output :: table) := by
  refine ⟨by simp, ?_, ?_, ?_, ?_⟩
  · simpa [Nat.add_comm] using hcount.symm
  · exact honestSqueezeInput_append codec (newer := [.forward input output]) hfresh hcf hfirst
  · simp
  · intro _
    simpa [SqueezeHistory.frontier] using forward_output_fresh hcf

end RecordedHistories

variable (codec : Codec protocol U) [∀ n, SampleableType (Vector U n)]

/-- Complete the source word and its pending tail with the same random suffix. The word is
truncated to the codec length; the final padding remains in the pending rate tail. -/
def SqueezeHistory.fill (history : SqueezeHistory StmtIn U δ protocol) :
    ProbComp (Vector U (codec.challengeSize history.key.2.2) ×
      Option (RateOnlyCacheEntry (U := U))) := do
  let completed ← RateOnlyTail.complete
    (history.outputs.map CanonicalSpongeState.rateSegment) history.remaining
  let word := Vector.ofFn (fun i : Fin (codec.challengeSize history.key.2.2) =>
    (completed.1.flatMap Vector.toList).getD i.val 0)
  pure (word, completed.2.map (fun tail => ⟨history.frontier, tail⟩))


section PoolCompletion

variable [DecidableEq StmtIn] [DecidableEq U]
  [DecidableEq (ChallengeNode plainRoles protocol)]

/-- Read the full word and its undelivered suffix from a completed block pool. The pool keeps
rate blocks, not unsampled permutation capacities. -/
def SqueezeHistory.poolReadout (history : SqueezeHistory StmtIn U δ protocol)
    (blocks : List (Vector U (SpongeSize.R U))) :
    Vector U (codec.challengeSize history.key.2.2) × Option (RateOnlyCacheEntry (U := U)) :=
  (Vector.ofFn (fun i => (blocks.flatMap Vector.toList).getD i.val 0),
    (RateOnlyTail.ofBlocks? (blocks.drop history.outputs.length)).map
      (fun tail => ⟨history.frontier, tail⟩))

/-- The joint word/tail completion is the readout of the original block-pool extension.
Only the representation of a verifier-message key has changed to `ChallengeNode`; the
prefix-completion argument is independent of the Interactive framework. -/
theorem SqueezeHistory.fill_evalDistEq_pool (history : SqueezeHistory StmtIn U δ protocol)
    (pool : BlockPool (StmtIn × Vector U δ × ChallengeNode plainRoles protocol)
      (Vector U (SpongeSize.R U)))
    (hpool : pool history.key = history.outputs.map CanonicalSpongeState.rateSegment) :
    history.fill codec =ᵈ (do
      let completed ← (BlockPool.extend history.key
        (history.outputs.length + history.remaining)).run pool
      pure (history.poolReadout codec completed.1)) := by
  have h := (BlockPool.extend_run_evalDistEq_vector history.key
    (history.outputs.length + history.remaining) pool).bind_left
      (fun completed => (pure (history.poolReadout codec completed.1) : ProbComp _))
  symm
  refine h.trans ?_
  have hcount : history.outputs.length + history.remaining - (pool history.key).length =
      history.remaining := by rw [hpool, List.length_map]; omega
  rw [hcount]
  simp only [hpool, bind_assoc, LawfulMonad.pure_bind,
    SqueezeHistory.fill, RateOnlyTail.complete, SqueezeHistory.poolReadout]
  refine EvalDistEq.bind_right _ fun suffix => ?_
  have hdrop : ((history.outputs.map CanonicalSpongeState.rateSegment) ++ suffix.toList).drop
      history.outputs.length = suffix.toList := by
    simp
  rw [hdrop]

end PoolCompletion

/-- A history has a pending tail exactly when at least one block remains. -/
theorem SqueezeHistory.fill_pending_some (history : SqueezeHistory StmtIn U δ protocol)
    {word : Vector U (codec.challengeSize history.key.2.2)}
    {pending : Option (RateOnlyCacheEntry (U := U))}
    (h : (word, pending) ∈ support (history.fill codec))
    (hpositive : 0 < history.remaining) :
    ∃ tail, pending = some ⟨history.frontier, tail⟩ := by
  simp only [SqueezeHistory.fill, mem_support_bind_iff, mem_support_pure_iff] at h
  obtain ⟨⟨blocks, tail⟩, hcompleted, heq⟩ := h
  cases heq
  obtain ⟨suffix, _, hlen, htail⟩ := RateOnlyTail.complete_support _ _ hcompleted
  rw [htail]
  cases suffix with
  | nil => simp at hlen; omega
  | cons rate rates => exact ⟨⟨rate, rates⟩, rfl⟩

/-- Revealing one rate from a completed history is equivalent to drawing that rate now and
completing the advanced history afterwards, jointly with the full source word. -/
theorem SqueezeHistory.fill_advance (history : SqueezeHistory StmtIn U δ protocol)
    (count : Nat) (hcount : history.remaining = count + 1)
    (capacity : Vector U (SpongeSize.C U)) :
    (fun result => result.2.map fun entry =>
      let step := materializePoppedRateOnlyTail entry.stateIn entry.tail [] capacity
      (result.1, step.1, step.2)) <$> history.fill codec =ᵈ
      (do
        let rate ← $ᵗ (Vector U (SpongeSize.R U))
        let output := d2sSynthesisState rate capacity
        let result ← (history.advance output).fill codec
        pure (some (result.1, output, result.2.toList))) := by
  let observe : Option (List (Vector U (SpongeSize.R U)) ×
      Vector U (SpongeSize.R U) × Option (RateOnlyTail (U := U))) →
      Option (Vector U (codec.challengeSize history.key.2.2) × CanonicalSpongeState U ×
        List (RateOnlyCacheEntry (U := U))) := fun result => result.map fun triple =>
    let word := Vector.ofFn (fun i : Fin (codec.challengeSize history.key.2.2) =>
      (triple.1.flatMap Vector.toList).getD i.val 0)
    let output := d2sSynthesisState triple.2.1 capacity
    (word, output, (triple.2.2.map (fun tail =>
      (⟨output, tail⟩ : RateOnlyCacheEntry (U := U)))).toList)
  have h := (RateOnlyTail.complete_succ
    (history.outputs.map CanonicalSpongeState.rateSegment) count).map observe
  simp only [SqueezeHistory.fill, hcount, map_eq_pure_bind, bind_assoc,
    LawfulMonad.pure_bind] at h ⊢
  convert h using 1
  · congr 1
    funext completed
    cases completed.2 with
    | none => rfl
    | some tail =>
      cases ht : tail.advance? <;> simp [observe, materializePoppedRateOnlyTail,
        materializeRateOnlyCacheEntry, materializeRateOnlyTail, ht]
  · congr 1
    funext rate
    simp only [SqueezeHistory.advance, List.map_append, List.map_cons, List.map_nil,
      d2sSynthesisState_rateSegment, hcount, Nat.add_sub_cancel_right]
    congr 1
    funext completed
    simp [observe, SqueezeHistory.frontier]


/-! ## Creating a word history -/

section FirstWord

variable [DecidableEq StmtIn] [DecidableEq U]

/-- A first programming step creates a one-block history. Its source word and residual
rate tail are obtained from the same completion after the first output has been sampled. -/
theorem programForward_uniform_history {σ : Type}
    (source : QueryImpl (challengeWordSpec StmtIn U δ codec + unifSpec) (StateT σ ProbComp))
    (hcoins : ∀ n, source (.inr n) = StateT.lift (query (spec := unifSpec) n))
    (input : CanonicalSpongeState U) (key : SqueezeKey StmtIn U δ protocol)
    (state : State StmtIn U) (s : σ)
    (sourceState : Vector U (codec.challengeSize key.node) → σ)
    (hfresh : TraceTableOps.inlu state.index.p input = none)
    (hword : (source (.inl (key.stmt, key.salt, key.node))).run s =
      (fun word => ((codec.decode key.node word, word), sourceState word)) <$>
        ($ᵗ (Vector U (codec.challengeSize key.node))))
    (count : Nat)
    (hcount : Lookahead.numBlocks (U := U) (codec.challengeSize key.node) = count + 1) :
    (simulateQ source (((programForward codec input key).run state).run)).run s =ᵈ
      (do
        let rate ← $ᵗ (Vector U (SpongeSize.R U))
        let capacity ← $ᵗ (Vector U (SpongeSize.C U))
        let output := d2sSynthesisState rate capacity
        let history : SqueezeHistory StmtIn U δ protocol :=
          ⟨(key.stmt, key.salt, key.node), input, [output], count⟩
        let result ← history.fill codec
        pure (some (output, { state with
          table := .forward input output :: state.table,
          pending := state.pending ++ result.2.toList }), sourceState result.1)) := by
  refine (programForward_uniform_fresh codec source hcoins input key state s sourceState
    hfresh hword).trans ?_
  rw [hcount]
  refine ((SampleableType.evalDistEq_uniformSample_vector_succ
    (α := Vector U (SpongeSize.R U)) count).bind_left _).trans ?_
  simp only [bind_assoc, LawfulMonad.pure_bind, List.Vector.toList_cons]
  refine EvalDistEq.bind_right _ fun rate => ?_
  have hswap := EvalDistEq.bind_bind_swap
    ($ᵗ (List.Vector (Vector U (SpongeSize.R U)) count))
    ($ᵗ (Vector U (SpongeSize.C U)))
    (fun blocks capacity =>
      let output := d2sSynthesisState rate capacity
      let pending : List (RateOnlyCacheEntry (U := U)) :=
        (RateOnlyTail.ofBlocks? blocks.toList).map (fun tail => ⟨output, tail⟩) |>.toList
      pure (some (output, { state with
        table := .forward input output :: state.table, pending := state.pending ++ pending }),
        sourceState (Vector.ofFn fun i : Fin (codec.challengeSize key.node) =>
          ((rate :: blocks.toList).flatMap Vector.toList).getD i.val 0)))
  refine EvalDistEq.trans ?_ (by
    simpa only [SqueezeHistory.fill, RateOnlyTail.complete, SqueezeHistory.frontier,
      d2sSynthesisState_rateSegment, bind_assoc, LawfulMonad.pure_bind,
      List.getLastD_cons, List.getLastD_nil, List.map_cons, List.map_nil,
      List.singleton_append] using hswap)
  refine EvalDistEq.bind_right _ fun blocks => ?_
  refine EvalDistEq.bind_right _ fun capacity => ?_
  cases RateOnlyTail.ofBlocks? blocks.toList <;> simp only [Option.map_none,
    Option.map_some, Option.toList_none, Option.toList_some, List.append_nil]
  all_goals exact EvalDistEq.rfl
end FirstWord

/-! ## Independent word histories -/

variable [DecidableEq StmtIn] [DecidableEq U]
  [DecidableEq (ChallengeNode plainRoles protocol)]

/-- Complete each recorded word independently, sharing its sampled suffix between the source
cache and its pending tail. Histories remain in pending-cache order. -/
def fillHistories : List (SqueezeHistory StmtIn U δ protocol) →
    ProbComp ((challengeWordSpec StmtIn U δ codec).QueryCache ×
      List (RateOnlyCacheEntry (U := U)))
  | [] => pure (∅, [])
  | history :: histories => do
    let (word, tail) ← history.fill codec
    let (cache, pending) ← fillHistories histories
    pure (cache.cacheQuery (spec := challengeWordSpec StmtIn U δ codec) history.key
      (codec.decode history.key.2.2 word, word),
      tail.toList ++ pending)

private theorem union_empty_left {κ : Type} {spec : OracleSpec κ}
    (cache : spec.QueryCache) : (∅ : spec.QueryCache).union cache = cache := by
  ext q
  rfl

private theorem union_cacheQuery {κ : Type} {spec : OracleSpec κ} [DecidableEq κ]
    (first second : spec.QueryCache) (key : κ) (reply : spec.Range key) :
    (first.cacheQuery key reply).union second =
      (first.union second).cacheQuery key reply := by
  ext q
  by_cases h : q = key
  · subst q
    simp
  · simp [QueryCache.cacheQuery_of_ne _ _ h]

private theorem union_cacheQuery_right {κ : Type} {spec : OracleSpec κ} [DecidableEq κ]
    (first second : spec.QueryCache) (key : κ) (reply : spec.Range key)
    (hkey : first key = none) :
    first.union (second.cacheQuery key reply) =
      (first.union second).cacheQuery key reply := by
  ext q
  by_cases h : q = key
  · subst q
    simp [hkey]
  · simp [QueryCache.cacheQuery_of_ne _ _ h]

/-- Completing two lists separately gives the same joint cache and pending tails as completing
their concatenation. Left-biased cache union matches the recursive insertion order. -/
theorem fillHistories_append (first second : List (SqueezeHistory StmtIn U δ protocol)) :
    fillHistories codec (first ++ second) = (do
      let left ← fillHistories codec first
      let right ← fillHistories codec second
      pure (left.1.union right.1, left.2 ++ right.2)) := by
  induction first with
  | nil => simp [fillHistories, union_empty_left]
  | cons history histories ih =>
    simp only [List.cons_append, fillHistories, ih, bind_assoc, LawfulMonad.pure_bind,
      List.append_assoc]
    congr 1
    funext ⟨word, tail⟩
    congr 1
    funext ⟨cache, pending⟩
    congr 1
    funext right
    exact congrArg (fun c => pure (c, tail.toList ++ (pending ++ right.2)))
      (union_cacheQuery cache right.1 history.key
        (codec.decode history.key.2.2 word, word)).symm

/-- Completing histories cannot create a source cache entry outside their recorded keys. -/
theorem fillHistories_key {histories : List (SqueezeHistory StmtIn U δ protocol)}
    {result : (challengeWordSpec StmtIn U δ codec).QueryCache ×
      List (RateOnlyCacheEntry (U := U))}
    (h : result ∈ support (fillHistories codec histories))
    (key : (challengeWordSpec StmtIn U δ codec).Domain) :
    (result.1 key).isSome ↔ key ∈ histories.map SqueezeHistory.key := by
  induction histories generalizing result with
  | nil =>
    simp only [fillHistories, mem_support_pure_iff] at h
    subst result
    simp
  | cons history histories ih =>
    simp only [fillHistories, mem_support_bind_iff, mem_support_pure_iff] at h
    obtain ⟨⟨word, tail⟩, _, ⟨cache, pending⟩, hcache, rfl⟩ := h
    exact (QueryCache.isSome_cacheQuery_apply_iff cache
      (t' := key) (codec.decode history.key.2.2 word, word)).trans
        (by rw [ih hcache]; simp only [List.map_cons, List.mem_cons])


/-- Expose one word completion first, without changing the source cache or pending order.
The selected key is absent from the preceding histories, so its cache insertion commutes. -/
theorem fillHistories_middle (pre post : List (SqueezeHistory StmtIn U δ protocol))
    (history : SqueezeHistory StmtIn U δ protocol)
    (hkey : history.key ∉ pre.map SqueezeHistory.key) :
    fillHistories codec (pre ++ history :: post) =ᵈ
      (do
        let selected ← history.fill codec
        let left ← fillHistories codec pre
        let right ← fillHistories codec post
        pure ((left.1.union right.1).cacheQuery history.key
          (codec.decode history.key.2.2 selected.1, selected.1),
          left.2 ++ selected.2.toList ++ right.2)) := by
  rw [fillHistories_append]
  simp only [fillHistories, bind_assoc, LawfulMonad.pure_bind]
  have hswap := EvalDistEq.bind_bind_swap (fillHistories codec pre) (history.fill codec)
    (fun left selected => do
      let right ← fillHistories codec post
      pure (left.1.union (right.1.cacheQuery history.key
        (codec.decode history.key.2.2 selected.1, selected.1)),
        left.2 ++ (selected.2.toList ++ right.2)))
  refine hswap.trans ?_
  refine EvalDistEq.bind_right _ fun selected => ?_
  refine EvalDistEq.bind_congr_of_support _ fun left hleft => ?_
  have hfresh : left.1 history.key = none := by
    have h := (fillHistories_key codec hleft history.key).not.mpr hkey
    simpa using h
  refine EvalDistEq.bind_right _ fun right => ?_
  have hcache := union_cacheQuery_right left.1 right.1 history.key
    (show (challengeWordSpec StmtIn U δ codec).Range history.key from
      (codec.decode history.key.2.2 selected.1, selected.1)) hfresh
  rw [hcache, List.append_assoc]

/-- A source word can be sampled when its key is first read, retaining the joint cache law
of every other history. Pending-tail order is irrelevant to this cache projection. -/
theorem fillHistories_cache_select (pre post : List (SqueezeHistory StmtIn U δ protocol))
    (history : SqueezeHistory StmtIn U δ protocol)
    (hkey : history.key ∉ pre.map SqueezeHistory.key) :
    Prod.fst <$> fillHistories codec (pre ++ history :: post) =ᵈ
      (do
        let selected ← history.fill codec
        let rest ← fillHistories codec (pre ++ post)
        pure (rest.1.cacheQuery history.key
          (codec.decode history.key.2.2 selected.1, selected.1))) := by
  have h := (fillHistories_middle codec pre post history hkey).map Prod.fst
  rw [fillHistories_append codec pre post]
  simpa only [map_eq_pure_bind, bind_assoc, LawfulMonad.pure_bind] using h


/-- The reconstructed cache contains only words with an answered first squeeze input. -/
theorem fillHistories_wordCacheInputs
    {histories : List (SqueezeHistory StmtIn U δ protocol)} {table : SpongeTable StmtIn U}
    (hvalid : ∀ history ∈ histories, history.Valid codec table)
    (hfresh : table.QueriesFresh) (hcf : table.CollisionFree)
    {result : (challengeWordSpec StmtIn U δ codec).QueryCache ×
      List (RateOnlyCacheEntry (U := U))}
    (h : result ∈ support (fillHistories codec histories)) :
    WordCacheInputs codec result.1 table := by
  intro key reply hreply
  have hkey := (fillHistories_key codec h key).mp (by simp [hreply])
  obtain ⟨history, hm, hkey⟩ := List.mem_map.mp hkey
  obtain hv := hvalid history hm
  have hn := hv.nonempty
  cases hout : history.outputs with
  | nil => exact False.elim (hn hout)
  | cons output outputs =>
    have hedge : SpongeTableEntry.forward history.start output ∈ table := by
      have hh := hv.chain.rel_head?
      simpa [hout] using hh
    refine ⟨history.start, output, ?_, SpongeTable.forwardLookup_of_mem hfresh hcf hedge⟩
    simpa only [hkey] using hv.first

omit [DecidableEq StmtIn] [DecidableEq U]
  [DecidableEq (ChallengeNode plainRoles protocol)] in
/-- A sampled pending entry has the history's actual frontier and exactly its remaining blocks. -/
theorem SqueezeHistory.fill_pending (history : SqueezeHistory StmtIn U δ protocol)
    {word : Vector U (codec.challengeSize history.key.2.2)}
    {pending : Option (RateOnlyCacheEntry (U := U))}
    (h : (word, pending) ∈ support (history.fill codec))
    {entry : RateOnlyCacheEntry (U := U)} (he : entry ∈ pending.toList) :
    entry.stateIn = history.frontier ∧ entry.tail.blocks.length = history.remaining := by
  simp only [SqueezeHistory.fill, mem_support_bind_iff, mem_support_pure_iff] at h
  obtain ⟨⟨blocks, tail⟩, hcompleted, heq⟩ := h
  cases heq
  obtain ⟨suffix, _, hlen, htail⟩ := RateOnlyTail.complete_support _ _ hcompleted
  cases tail with
  | none => simp at he
  | some tail =>
    have heq : entry = ⟨history.frontier, tail⟩ := by simpa using he
    subst entry
    exact ⟨rfl, (congrArg List.length
      (RateOnlyTail.blocks_eq_of_ofBlocks?_eq_some suffix tail htail.symm)).trans hlen⟩

/-- Every pending entry comes from one of the recorded word histories. -/
theorem fillHistories_pending {histories : List (SqueezeHistory StmtIn U δ protocol)}
    {result : (challengeWordSpec StmtIn U δ codec).QueryCache ×
      List (RateOnlyCacheEntry (U := U))}
    (h : result ∈ support (fillHistories codec histories))
    {entry : RateOnlyCacheEntry (U := U)} (he : entry ∈ result.2) :
    ∃ history ∈ histories,
      entry.stateIn = history.frontier ∧ entry.tail.blocks.length = history.remaining := by
  induction histories generalizing result with
  | nil =>
    simp only [fillHistories, mem_support_pure_iff] at h
    subst result
    simp at he
  | cons history histories ih =>
    simp only [fillHistories, mem_support_bind_iff, mem_support_pure_iff] at h
    obtain ⟨⟨word, tail⟩, hword, ⟨cache, pending⟩, hcache, rfl⟩ := h
    rcases List.mem_append.mp he with he | he
    · exact ⟨history, List.mem_cons_self, history.fill_pending codec hword he⟩
    · obtain ⟨other, ho, hinput, hlen⟩ := ih hcache he
      exact ⟨other, List.mem_cons_of_mem _ ho, hinput, hlen⟩

/-- Selecting a pending history preserves the completed source cache and the order of all
other pending entries. -/
theorem fillHistories_pop (pre post : List (SqueezeHistory StmtIn U δ protocol))
    (history : SqueezeHistory StmtIn U δ protocol)
    (hkey : history.key ∉ pre.map SqueezeHistory.key)
    (hfrontier : ∀ other ∈ pre, other.frontier ≠ history.frontier)
    (hpositive : 0 < history.remaining) :
    (fun result => (popRateOnlyTailByInput result.2 history.frontier).map fun pair =>
      (result.1, pair.1, pair.2)) <$> fillHistories codec (pre ++ history :: post) =ᵈ
    (do
      let selected ← history.fill codec
      let rest ← fillHistories codec (pre ++ post)
      pure (selected.2.map fun (entry : RateOnlyCacheEntry (U := U)) =>
        (rest.1.cacheQuery history.key
          (codec.decode history.key.2.2 selected.1, selected.1), entry.tail, rest.2))) := by
  refine ((fillHistories_middle codec pre post history hkey).map _).trans ?_
  rw [fillHistories_append]
  simp only [map_eq_pure_bind, bind_assoc, LawfulMonad.pure_bind]
  refine EvalDistEq.bind_congr_of_support _ fun selected hselected => ?_
  obtain ⟨tail, htail⟩ := history.fill_pending_some codec hselected hpositive
  refine EvalDistEq.bind_congr_of_support _ fun left hleft => ?_
  refine EvalDistEq.bind_right _ fun right => ?_
  have hn : ∀ entry ∈ left.2, entry.stateIn ≠ history.frontier := by
    intro entry he
    obtain ⟨other, ho, hs, _⟩ := fillHistories_pending codec hleft he
    rw [hs]
    exact hfrontier other ho
  simp only [htail, Option.toList_some, List.append_assoc, List.singleton_append,
    popRateOnlyTailByInput_middle left.2 right.2 history.frontier tail hn,
    Option.map_some]
  exact EvalDistEq.rfl

/-- Advancing a completed history keeps its source word while exposing one uniform rate.
All other completed words and pending entries are retained. -/
theorem SqueezeHistory.fill_materialize (history : SqueezeHistory StmtIn U δ protocol)
    (count : Nat) (hcount : history.remaining = count + 1)
    (capacity : Vector U (SpongeSize.C U))
    (rest : (challengeWordSpec StmtIn U δ codec).QueryCache ×
      List (RateOnlyCacheEntry (U := U))) :
    (fun selected => selected.2.map fun (entry : RateOnlyCacheEntry (U := U)) =>
      let step := materializePoppedRateOnlyTail entry.stateIn entry.tail rest.2 capacity
      (step.1, rest.1.cacheQuery history.key
        (codec.decode history.key.2.2 selected.1, selected.1), step.2)) <$>
      history.fill codec =ᵈ
    (do
      let rate ← $ᵗ (Vector U (SpongeSize.R U))
      let output := d2sSynthesisState rate capacity
      let selected ← (history.advance output).fill codec
      pure (some (output, rest.1.cacheQuery history.key
        (codec.decode history.key.2.2 selected.1, selected.1),
        selected.2.toList ++ rest.2))) := by
  let observe := fun (result : Option (Vector U (codec.challengeSize history.key.2.2) ×
      CanonicalSpongeState U × List (RateOnlyCacheEntry (U := U)))) =>
    result.map fun triple =>
      (triple.2.1, rest.1.cacheQuery history.key
        (codec.decode history.key.2.2 triple.1, triple.1), triple.2.2 ++ rest.2)
  have h := (history.fill_advance codec count hcount capacity).map observe
  simp only [Functor.map_map, _root_.map_bind, LawfulApplicative.map_pure] at h
  convert h using 1
  · congr 1
    funext selected
    cases selected.2 with
    | none => rfl
    | some entry =>
      simp only [Option.map_some, observe]
      rw [materializePoppedRateOnlyTail_rest entry.stateIn entry.tail rest.2 capacity]
  · rfl


/-- Consuming a pending history exposes one uniform rate and advances only that history.
The law retains the complete source cache, including every other word. -/
theorem fillHistories_materialize (pre post : List (SqueezeHistory StmtIn U δ protocol))
    (history : SqueezeHistory StmtIn U δ protocol)
    (hkey : history.key ∉ pre.map SqueezeHistory.key)
    (hfrontier : ∀ other ∈ pre, other.frontier ≠ history.frontier)
    (count : Nat) (hcount : history.remaining = count + 1)
    (capacity : Vector U (SpongeSize.C U)) :
    (fun result => (popRateOnlyTailByInput result.2 history.frontier).map fun pair =>
      let step := materializePoppedRateOnlyTail history.frontier pair.1 pair.2 capacity
      (step.1, result.1, step.2)) <$> fillHistories codec (pre ++ history :: post) =ᵈ
    (do
      let rate ← $ᵗ (Vector U (SpongeSize.R U))
      let output := d2sSynthesisState rate capacity
      let result ← fillHistories codec (history.advance output :: (pre ++ post))
      pure (some (output, result.1, result.2))) := by
  let finish := fun (result : Option ((challengeWordSpec StmtIn U δ codec).QueryCache ×
      RateOnlyTail (U := U) × List (RateOnlyCacheEntry (U := U)))) =>
    result.map fun triple =>
      let step := materializePoppedRateOnlyTail history.frontier triple.2.1 triple.2.2 capacity
      (step.1, triple.1, step.2)
  have hpop := (fillHistories_pop codec pre post history hkey hfrontier
    (by omega)).map finish
  have hmap : (fun result => (popRateOnlyTailByInput result.2 history.frontier).map fun pair =>
      let step := materializePoppedRateOnlyTail history.frontier pair.1 pair.2 capacity
      (step.1, result.1, step.2)) <$> fillHistories codec (pre ++ history :: post) =ᵈ
      (do
        let selected ← history.fill codec
        let rest ← fillHistories codec (pre ++ post)
        pure (selected.2.map fun (entry : RateOnlyCacheEntry (U := U)) =>
          let step := materializePoppedRateOnlyTail entry.stateIn entry.tail rest.2 capacity
          (step.1, rest.1.cacheQuery history.key
            (codec.decode history.key.2.2 selected.1, selected.1), step.2))) := by
    simpa only [Functor.map_map, _root_.map_bind, LawfulApplicative.map_pure,
      finish, Function.comp_def, Option.map_map, materializePoppedRateOnlyTail,
      materializeRateOnlyCacheEntry] using hpop
  refine hmap.trans ?_
  refine (EvalDistEq.bind_bind_swap (history.fill codec) (fillHistories codec (pre ++ post))
    (fun selected rest => pure (selected.2.map fun (entry : RateOnlyCacheEntry (U := U)) =>
      let step := materializePoppedRateOnlyTail entry.stateIn entry.tail rest.2 capacity
      (step.1, rest.1.cacheQuery history.key
        (codec.decode history.key.2.2 selected.1, selected.1), step.2)))).trans ?_
  have hstep := EvalDistEq.bind_right (m := ProbComp) (fillHistories codec (pre ++ post))
    (fun rest => history.fill_materialize codec count hcount capacity rest)
  simp only [map_eq_pure_bind] at hstep
  refine hstep.trans ?_
  refine (EvalDistEq.bind_bind_swap (fillHistories codec (pre ++ post))
    ($ᵗ (Vector U (SpongeSize.R U))) (fun rest rate => do
      let output := d2sSynthesisState rate capacity
      let selected ← (history.advance output).fill codec
      pure (some (output, rest.1.cacheQuery history.key
        (codec.decode history.key.2.2 selected.1, selected.1),
        selected.2.toList ++ rest.2)))).trans ?_
  refine EvalDistEq.bind_right _ fun rate => ?_
  simpa only [fillHistories, SqueezeHistory.advance, bind_assoc, LawfulMonad.pure_bind] using
    EvalDistEq.bind_bind_swap (fillHistories codec (pre ++ post))
      ((history.advance (d2sSynthesisState rate capacity)).fill codec)
      (fun rest selected => pure (some (d2sSynthesisState rate capacity,
        rest.1.cacheQuery history.key
          (codec.decode history.key.2.2 selected.1, selected.1),
          selected.2.toList ++ rest.2)))

/-- A positive recorded history always contributes its pending entry, independent of the
sampled word values. -/
theorem fillHistories_pop_some (pre post : List (SqueezeHistory StmtIn U δ protocol))
    (history : SqueezeHistory StmtIn U δ protocol)
    (hfrontier : ∀ other ∈ pre, other.frontier ≠ history.frontier)
    (hpositive : 0 < history.remaining)
    {result : (challengeWordSpec StmtIn U δ codec).QueryCache ×
      List (RateOnlyCacheEntry (U := U))}
    (h : result ∈ support (fillHistories codec (pre ++ history :: post))) :
    ∃ tail rest, popRateOnlyTailByInput result.2 history.frontier = some (tail, rest) := by
  rw [fillHistories_append] at h
  simp only [fillHistories, mem_support_bind_iff, mem_support_pure_iff] at h
  obtain ⟨left, hleft, middle, hmiddle, rfl⟩ := h
  obtain ⟨⟨word, pending⟩, hselected, right, _, rfl⟩ := hmiddle
  obtain ⟨tail, htail⟩ := history.fill_pending_some codec hselected hpositive
  have hn : ∀ entry ∈ left.2, entry.stateIn ≠ history.frontier := by
    intro entry he
    obtain ⟨other, ho, hs, _⟩ := fillHistories_pending codec hleft he
    rw [hs]
    exact hfrontier other ho
  refine ⟨tail, left.2 ++ right.2, ?_⟩
  simpa only [htail, Option.toList_some, List.singleton_append] using
    popRateOnlyTailByInput_middle left.2 right.2 history.frontier tail hn

/-- The native forward handler advances a pending word with a fresh rate and capacity,
retaining its completed source word and all other cached words. -/
theorem forward_uniform_history
    (source : QueryImpl (challengeWordSpec StmtIn U δ codec + unifSpec)
      (StateT (challengeWordSpec StmtIn U δ codec).QueryCache ProbComp))
    (hcoins : ∀ n, source (.inr n) = StateT.lift (query (spec := unifSpec) n))
    (pre post : List (SqueezeHistory StmtIn U δ protocol))
    (history : SqueezeHistory StmtIn U δ protocol)
    (hkey : history.key ∉ pre.map SqueezeHistory.key)
    (hfrontier : ∀ other ∈ pre, other.frontier ≠ history.frontier)
    (count : Nat) (hcount : history.remaining = count + 1)
    (table : SpongeTable StmtIn U) :
    (do
      let filled ← fillHistories codec (pre ++ history :: post)
      let result ← (simulateQ source
        (((forward codec history.frontier).run ⟨table, filled.2⟩).run)).run filled.1
      pure (result.1.map fun (pair : CanonicalSpongeState U × State StmtIn U) =>
        (pair.1, pair.2, result.2))) =ᵈ
    (do
      let rate ← $ᵗ (Vector U (SpongeSize.R U))
      let capacity ← $ᵗ (Vector U (SpongeSize.C U))
      let output := d2sSynthesisState rate capacity
      let filled ← fillHistories codec (history.advance output :: (pre ++ post))
      pure (some (output, (⟨.forward history.frontier output :: table, filled.2⟩ :
        State StmtIn U), filled.1))) := by
  let observe := fun (result : Option (CanonicalSpongeState U ×
      (challengeWordSpec StmtIn U δ codec).QueryCache ×
      List (RateOnlyCacheEntry (U := U)))) =>
    result.map fun triple => (triple.1,
      (⟨.forward history.frontier triple.1 :: table, triple.2.2⟩ : State StmtIn U), triple.2.1)
  have hstep : (do
      let filled ← fillHistories codec (pre ++ history :: post)
      let result ← (simulateQ source
        (((forward codec history.frontier).run ⟨table, filled.2⟩).run)).run filled.1
      pure (result.1.map fun (pair : CanonicalSpongeState U × State StmtIn U) =>
        (pair.1, pair.2, result.2))) =ᵈ
    (do
      let filled ← fillHistories codec (pre ++ history :: post)
      let capacity ← $ᵗ (Vector U (SpongeSize.C U))
      pure (observe ((popRateOnlyTailByInput filled.2 history.frontier).map fun
          (pair : RateOnlyTail (U := U) × List (RateOnlyCacheEntry (U := U))) =>
        let step := materializePoppedRateOnlyTail history.frontier pair.1 pair.2 capacity
        (step.1, filled.1, step.2)))) := by
    refine EvalDistEq.bind_congr_of_support _ fun filled hfilled => ?_
    obtain ⟨tail, rest, hpop⟩ := fillHistories_pop_some codec pre post history hfrontier
      (by omega) hfilled
    rw [forward_of_pending codec history.frontier ⟨table, filled.2⟩ tail rest hpop,
      consumeTail_simulateQ codec source hcoins, bind_map_left]
    simp only [hpop, Option.map_some, observe]
    exact EvalDistEq.rfl
  refine hstep.trans ?_
  refine (EvalDistEq.bind_bind_swap (fillHistories codec (pre ++ history :: post))
    ($ᵗ (Vector U (SpongeSize.C U))) (fun filled capacity =>
      pure (observe ((popRateOnlyTailByInput filled.2 history.frontier).map fun
          (pair : RateOnlyTail (U := U) × List (RateOnlyCacheEntry (U := U))) =>
        let step := materializePoppedRateOnlyTail history.frontier pair.1 pair.2 capacity
        (step.1, filled.1, step.2))))).trans ?_
  have hcomplete := fun capacity =>
    (fillHistories_materialize codec pre post history hkey hfrontier count hcount capacity).map
      observe
  have hlaw := EvalDistEq.bind_right (m := ProbComp)
    ($ᵗ (Vector U (SpongeSize.C U))) hcomplete
  simp only [map_eq_pure_bind, bind_assoc, LawfulMonad.pure_bind] at hlaw
  refine hlaw.trans ?_
  simpa only [observe, Option.map_some] using
    EvalDistEq.bind_bind_swap ($ᵗ (Vector U (SpongeSize.C U)))
      ($ᵗ (Vector U (SpongeSize.R U))) (fun capacity rate => do
        let output := d2sSynthesisState rate capacity
        let filled ← fillHistories codec (history.advance output :: (pre ++ post))
        pure (some (output, (⟨.forward history.frontier output :: table, filled.2⟩ :
          State StmtIn U), filled.1)))

/-- A new history inserts its completed word without overwriting an earlier source key. -/
theorem fillHistories_append_fresh (histories : List (SqueezeHistory StmtIn U δ protocol))
    (history : SqueezeHistory StmtIn U δ protocol)
    (hkey : history.key ∉ histories.map SqueezeHistory.key) :
    fillHistories codec (histories ++ [history]) =ᵈ
      (do
        let old ← fillHistories codec histories
        let selected ← history.fill codec
        pure (old.1.cacheQuery history.key
          (codec.decode history.key.2.2 selected.1, selected.1), old.2 ++ selected.2.toList)) := by
  rw [fillHistories_append]
  simp only [fillHistories, bind_assoc, LawfulMonad.pure_bind, List.append_nil]
  refine EvalDistEq.bind_congr_of_support _ fun old hold => ?_
  have hfresh : old.1 history.key = none := by
    have h := (fillHistories_key codec hold history.key).not.mpr hkey
    simpa using h
  refine EvalDistEq.bind_right _ fun selected => ?_
  have hcache := union_cacheQuery_right old.1 ∅ history.key
    (show (challengeWordSpec StmtIn U δ codec).Range history.key from
      (codec.decode history.key.2.2 selected.1, selected.1)) hfresh
  have he : old.1.union ∅ = old.1 := by
    apply QueryCache.ext
    intro q
    cases hq : old.1 q <;> simp [QueryCache.union_apply, hq]
  rw [he] at hcache
  rw [hcache]

/-- Native first-block programming appends one independent word history. Its completed word
is retained in the source cache, and its remaining rates share the same sampled suffix. -/
theorem programForward_fillHistories
    (source : QueryImpl (challengeWordSpec StmtIn U δ codec + unifSpec)
      (StateT (challengeWordSpec StmtIn U δ codec).QueryCache ProbComp))
    (hcoins : ∀ n, source (.inr n) = StateT.lift (query (spec := unifSpec) n))
    (key : SqueezeKey StmtIn U δ protocol)
    (hword : ∀ cache : (challengeWordSpec StmtIn U δ codec).QueryCache,
      cache (key.stmt, key.salt, key.node) = none →
      (source (.inl (key.stmt, key.salt, key.node))).run cache =
        (fun word => ((codec.decode key.node word, word),
          cache.cacheQuery (key.stmt, key.salt, key.node) (codec.decode key.node word, word))) <$>
          ($ᵗ (Vector U (codec.challengeSize key.node))))
    (histories : List (SqueezeHistory StmtIn U δ protocol))
    (hkey : (key.stmt, key.salt, key.node) ∉ histories.map SqueezeHistory.key)
    (input : CanonicalSpongeState U) (table : SpongeTable StmtIn U)
    (hfresh : TraceTableOps.inlu (State.index (⟨table, []⟩ : State StmtIn U)).p input = none)
    (count : Nat)
    (hcount : Lookahead.numBlocks (U := U) (codec.challengeSize key.node) = count + 1) :
    (do
      let filled ← fillHistories codec histories
      (simulateQ source (((programForward codec input key).run ⟨table, filled.2⟩).run)).run
        filled.1) =ᵈ
    (do
      let rate ← $ᵗ (Vector U (SpongeSize.R U))
      let capacity ← $ᵗ (Vector U (SpongeSize.C U))
      let output := d2sSynthesisState rate capacity
      let history : SqueezeHistory StmtIn U δ protocol :=
        ⟨(key.stmt, key.salt, key.node), input, [output], count⟩
      let filled ← fillHistories codec (histories ++ [history])
      pure (some (output, (⟨.forward input output :: table, filled.2⟩ : State StmtIn U)),
        filled.1)) := by
  have hf := fun (filled : (challengeWordSpec StmtIn U δ codec).QueryCache ×
      List (RateOnlyCacheEntry (U := U)))
      (hfilled : filled ∈ support (fillHistories codec histories)) =>
    programForward_uniform_history codec source hcoins input key ⟨table, filled.2⟩ filled.1
      (fun word => filled.1.cacheQuery (key.stmt, key.salt, key.node)
        (codec.decode key.node word, word)) hfresh
      (hword filled.1 (by
        have h := (fillHistories_key codec hfilled (key.stmt, key.salt, key.node)).not.mpr hkey
        simpa using h)) count hcount
  have hfirst := EvalDistEq.bind_congr_of_support (fillHistories codec histories) hf
  refine hfirst.trans ?_
  refine (EvalDistEq.bind_bind_swap (fillHistories codec histories)
    ($ᵗ (Vector U (SpongeSize.R U))) (fun filled rate => do
      let capacity ← $ᵗ (Vector U (SpongeSize.C U))
      let output := d2sSynthesisState rate capacity
      let history : SqueezeHistory StmtIn U δ protocol :=
        ⟨(key.stmt, key.salt, key.node), input, [output], count⟩
      let selected ← history.fill codec
      pure (some (output, (⟨.forward input output :: table,
        filled.2 ++ selected.2.toList⟩ : State StmtIn U)),
        filled.1.cacheQuery (key.stmt, key.salt, key.node)
          (codec.decode key.node selected.1, selected.1)))).trans ?_
  refine EvalDistEq.bind_right _ fun rate => ?_
  refine (EvalDistEq.bind_bind_swap (fillHistories codec histories)
    ($ᵗ (Vector U (SpongeSize.C U))) (fun filled capacity => do
      let output := d2sSynthesisState rate capacity
      let history : SqueezeHistory StmtIn U δ protocol :=
        ⟨(key.stmt, key.salt, key.node), input, [output], count⟩
      let selected ← history.fill codec
      pure (some (output, (⟨.forward input output :: table,
        filled.2 ++ selected.2.toList⟩ : State StmtIn U)),
        filled.1.cacheQuery (key.stmt, key.salt, key.node)
          (codec.decode key.node selected.1, selected.1)))).trans ?_
  refine EvalDistEq.bind_right _ fun capacity => ?_
  let output := d2sSynthesisState rate capacity
  let history : SqueezeHistory StmtIn U δ protocol :=
    ⟨(key.stmt, key.salt, key.node), input, [output], count⟩
  have h := (fillHistories_append_fresh codec histories history hkey).map
    (fun filled => (some (output,
      (⟨.forward input output :: table, filled.2⟩ : State StmtIn U)), filled.1))
  simpa only [map_eq_pure_bind, bind_assoc, LawfulMonad.pure_bind] using h.symm

/-- A repeated source query reads its already completed word and keeps the same joint cache
and pending-tail distribution. -/
theorem programForward_cached_fillHistories
    (source : QueryImpl (challengeWordSpec StmtIn U δ codec + unifSpec)
      (StateT (challengeWordSpec StmtIn U δ codec).QueryCache ProbComp))
    (key : SqueezeKey StmtIn U δ protocol)
    (hsource : ∀ (cache : (challengeWordSpec StmtIn U δ codec).QueryCache) reply,
      cache (key.stmt, key.salt, key.node) = some reply →
      (source (.inl (key.stmt, key.salt, key.node))).run cache = pure (reply, cache))
    (histories : List (SqueezeHistory StmtIn U δ protocol))
    (hkey : (key.stmt, key.salt, key.node) ∈ histories.map SqueezeHistory.key)
    (input output : CanonicalSpongeState U) (table : SpongeTable StmtIn U)
    (hcached : TraceTableOps.inlu (State.index (⟨table, []⟩ : State StmtIn U)).p input =
      some output) :
    (do
      let filled ← fillHistories codec histories
      (simulateQ source (((programForward codec input key).run ⟨table, filled.2⟩).run)).run
        filled.1) =ᵈ
    (do
      let filled ← fillHistories codec histories
      pure (some (output, (⟨.forward input output :: table, filled.2⟩ : State StmtIn U)),
        filled.1)) := by
  refine EvalDistEq.bind_congr_of_support _ fun filled hfilled => ?_
  have hp := (fillHistories_key codec hfilled (key.stmt, key.salt, key.node)).mpr hkey
  obtain ⟨reply, hreply⟩ := Option.isSome_iff_exists.mp hp
  rw [programForward_run_of_cached codec input output key ⟨table, filled.2⟩ hcached]
  simp only [simulateQ_bind, simulateQ_HasQuery_query, StateT.run_bind,
    hsource filled.1 reply hreply, LawfulMonad.pure_bind, simulateQ_pure, StateT.run_pure]
  exact EvalDistEq.rfl

/-! ## Source words already queried -/

omit [∀ n, SampleableType (Vector U n)]
  [DecidableEq (ChallengeNode plainRoles protocol)] in
section

/-- Each first-block source query recovered from the occurrence log has a word history.
Repeated occurrences reuse the same key; they need no additional history. -/
def HistoryKeysCover (codec : Codec protocol U)
    (histories : List (SqueezeHistory StmtIn U δ protocol))
    (occurrences : SpongeTable StmtIn U) : Prop :=
  ∀ input output, SpongeTableEntry.forward input output ∈ occurrences →
    ∀ key, backtrackSqueezeKey codec occurrences input = .some key → key.block = 0 →
      (key.stmt, key.salt, key.node) ∈ histories.map SqueezeHistory.key

/-- A cached first-block query already has a history. Inverse-first edges do not manufacture
an unrecorded source word outside the existing capacity-collision event. -/
theorem HistoryKeysCover.cached (schedule : StaticProtocol) (sc : StaticCodec U schedule)
    (haligned : sc.ChallengesAligned)
    {histories : List (SqueezeHistory StmtIn U δ schedule.toProtocol)}
    {occurrences table : SpongeTable StmtIn U}
    (hcover : HistoryKeysCover (StaticCodec.toCodec schedule sc) histories occurrences)
    (hrecord : SpongeTable.Records occurrences table) (hcf : table.CollisionFree)
    (input output : CanonicalSpongeState U) (key : SqueezeKey StmtIn U δ schedule.toProtocol)
    (hlookup : table.forwardLookup input = some output)
    (hkey : backtrackSqueezeKey (StaticCodec.toCodec schedule sc) occurrences input = .some key)
    (hblock : key.block = 0) :
    (key.stmt, key.salt, key.node) ∈ histories.map SqueezeHistory.key := by
  have hinput := StaticCodec.honestSqueezeInput_of_backtrackSqueezeKey schedule sc haligned
    hrecord hcf input key hkey
  have hedge := StaticCodec.honestSqueezeInput_forward_mem schedule sc hcf hinput hlookup
  exact hcover input output (hrecord.sampled_sublist.subset hedge) key hkey hblock

/-- No source queries need covering before the first occurrence. -/
theorem HistoryKeysCover.nil (codec : Codec protocol U) :
    HistoryKeysCover (StmtIn := StmtIn) (δ := δ) codec [] [] := by
  intro input output hmem
  simp at hmem

/-- Extending the occurrence log only requires a history for the new first-block query.
Older forward queries retain their classification outside a capacity collision. -/
theorem HistoryKeysCover.recorded_step
    (schedule : StaticProtocol) (sc : StaticCodec U schedule)
    (haligned : sc.ChallengesAligned)
    {histories nextHistories : List (SqueezeHistory StmtIn U δ schedule.toProtocol)}
    {occurrences table next : SpongeTable StmtIn U} {entry : SpongeTableEntry StmtIn U}
    (hcover : HistoryKeysCover (StaticCodec.toCodec schedule sc) histories occurrences)
    (hrecord : SpongeTable.Records occurrences table)
    (hstep : SpongeTable.Recorded table entry next) (hcf : next.CollisionFree)
    (hkeys : histories.map SqueezeHistory.key ⊆ nextHistories.map SqueezeHistory.key)
    (hnew : ∀ input output, entry = .forward input output →
      ∀ key, backtrackSqueezeKey (StaticCodec.toCodec schedule sc) occurrences input = .some key →
        key.block = 0 → (key.stmt, key.salt, key.node) ∈ nextHistories.map SqueezeHistory.key) :
    HistoryKeysCover (StaticCodec.toCodec schedule sc) nextHistories (entry :: occurrences) := by
  intro input output hmem key hkey hblock
  rcases List.mem_cons.mp hmem with heq | hold
  · have hstep' : SpongeTable.Recorded table (.forward input output) next := heq ▸ hstep
    have he := StaticCodec.backtrackSqueezeKey_recorded_forward (δ := δ) schedule sc
      haligned hrecord hstep' (newer := []) (hrecord.cons hstep) hcf
    rw [he] at hkey
    exact hnew input output heq.symm key hkey hblock
  · obtain ⟨newer, rfl⟩ := hstep.extends
    have hcfBefore := hcf.of_append
    have hp : (input, output) ∈ table.filterMap SpongeTableEntry.edge? :=
      (hrecord.pair_mem input output).mp (List.mem_filterMap.mpr
        ⟨.forward input output, hold, rfl⟩)
    have hc := SpongeTable.input_mem_capacities_of_forwardLookup
      (SpongeTable.forwardLookup_of_edge_mem hrecord.queriesFresh hcfBefore hp)
    have hparsed := (StaticCodec.backtrackSqueezeKey_eq_some_iff_of_records schedule sc
      haligned (hrecord.cons hstep) hcf input key).mp hkey
    rw [StaticCodec.parseSqueezeKey_append schedule sc haligned
      (hrecord.cons hstep).queriesFresh hcf input hc] at hparsed
    have hpast := (StaticCodec.backtrackSqueezeKey_eq_some_iff_of_records schedule sc
      haligned hrecord hcfBefore input key).mpr hparsed
    exact hkeys (hcover input output hold key hpast hblock)
end

end Interactive.DuplexSponge.D2SQuery
