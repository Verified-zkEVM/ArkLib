/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen, Yuxi Zheng, Michele Orrù
-/
module

public import ArkLib.Security.DuplexSponge.Trace
public import VCVio.OracleComp.Constructions.SampleableType.Measure

/-!
# Rate-only lazy cache for revised D2SQuery

The Section 5.4 oracle wrapper `D2SQuery` never stores a latent full permutation output in
`Cache_p`; this refines the paper's `Cache_p` by sampling capacities lazily. A cache entry stores
only the next rate block and the remaining rate blocks of a programmed verifier squeeze. When a
forward query consumes the entry, the oracle wrapper samples exactly one fresh capacity, installs
the resulting full mapping, and moves any residual rate tail to that new output state.

The proof kernel `RateOnlyCache.sample` fills a list of pending inputs and residual lengths with
independent rate tails. `RateOnlyCache.sample_pop` and `RateOnlyCache.sample_materialize` show
that exposing one head preserves the sampling law of the other tails; the kernel samples no
permutation capacity.
-/

@[expose] public section

/-!
## D2S cache and synthesis layout

The small, trace-facing operations used by the `D2SQuery` oracle wrapper's cache and by the
Item 4(e)iiiC state synthesis branch. Keeping them outside `ProverTransform` makes their
capacity provenance reusable in the Lemma 5.8 `E_func` proof without exposing the oracle
wrapper's internal control flow.
-/

namespace DuplexSpongeFS.ProverTransform

variable {U : Type} [SpongeUnit U] [SpongeSize U]

/-- **[CO25, §5.4]** Item 4(e)iiiC — the observable permutation state assembled from one
verifier-rate block and its freshly sampled capacity block. -/
def d2sSynthesisState
    (rateSeg : Vector U (SpongeSize.R U))
    (capSeg : Vector U (SpongeSize.C U)) :
    CanonicalSpongeState U :=
  (Vector.append rateSeg capSeg).cast (by
    simp [SpongeSize.R_plus_C_eq_N])

omit [SpongeUnit U] in
/-- The rate of a synthesized state is the programmed rate block itself.  Together with the
capacity identity below, this is the exact state-layout fact used when a lazy `rateCacheP` tail
is consumed by the verifier squeeze. -/
lemma d2sSynthesisState_rateSegment
    (rateSeg : Vector U (SpongeSize.R U))
    (capSeg : Vector U (SpongeSize.C U)) :
    CanonicalSpongeState.rateSegment
      (d2sSynthesisState (U := U) rateSeg capSeg) = rateSeg := by
  rw [← Vector.toList_inj]
  change ((d2sSynthesisState (U := U) rateSeg capSeg).take (SpongeSize.R U)).toList
    = rateSeg.toList
  rw [Vector.toList_take, d2sSynthesisState, Vector.toList_cast]
  have happend : (rateSeg.append capSeg).toList = rateSeg.toList ++ capSeg.toList :=
    Vector.toList_append
  rw [happend]
  exact List.take_left' (by simp)

omit [SpongeUnit U] in
/-- The capacity of a synthesized state is exactly its corresponding sampled capacity block. -/
lemma d2sSynthesisState_capacitySegment
    (rateSeg : Vector U (SpongeSize.R U))
    (capSeg : Vector U (SpongeSize.C U)) :
    CanonicalSpongeState.capacitySegment
      (d2sSynthesisState (U := U) rateSeg capSeg) = capSeg := by
  change Vector.drop ((Vector.append rateSeg capSeg).cast (by
    rw [SpongeSize.R_plus_C_eq_N])) (SpongeSize.R U) = capSeg
  ext i
  simp only [Vector.drop_eq_cast_extract, Vector.getElem_cast, Vector.getElem_extract]
  have hi : (SpongeSize.R U) + i < (SpongeSize.R U) + (SpongeSize.C U) := by
    rw [SpongeSize.R_plus_C_eq_N]
    omega
  change (rateSeg ++ capSeg)[(SpongeSize.R U) + i]'hi = capSeg[i]
  rw [Vector.getElem_append_right]
  · simp only [Nat.add_sub_cancel_left]
    exact Eq.refl _
  · omega

end DuplexSpongeFS.ProverTransform


open OracleComp OracleSpec

namespace DuplexSpongeFS.ProverTransform

variable {U : Type} [SpongeUnit U] [SpongeSize U] [DecidableEq U]

/-- The as-yet unmaterialized rate blocks of one verifier-squeeze continuation. -/
structure RateOnlyTail where
  nextRate : Vector U (SpongeSize.R U)
  remaining : List (Vector U (SpongeSize.R U))

/-- The complete sequence of pending rate blocks in source order. -/
def RateOnlyTail.blocks (tail : RateOnlyTail (U := U)) : List (Vector U (SpongeSize.R U)) :=
  tail.nextRate :: tail.remaining

/-- Turn a nonempty parsed verifier-rate sequence into a pending tail. -/
def RateOnlyTail.ofBlocks? : List (Vector U (SpongeSize.R U)) → Option (RateOnlyTail (U := U))
  | [] => none
  | nextRate :: remaining => some ⟨nextRate, remaining⟩

omit [SpongeUnit U] [DecidableEq U] in
/-- Recover the full pending block sequence from a successful tail installation. This bridges
the successful-squeeze head's remainingRates list to the tail induction. -/
lemma RateOnlyTail.blocks_eq_of_ofBlocks?_eq_some
    (blocks : List (Vector U (SpongeSize.R U)))
    (tail : RateOnlyTail (U := U))
    (hblocks : RateOnlyTail.ofBlocks? (U := U) blocks = some tail) :
    tail.blocks = blocks := by
  cases blocks with
  | nil => simp [RateOnlyTail.ofBlocks?] at hblocks
  | cons next remaining =>
      have htail : tail = ⟨next, remaining⟩ :=
        (Option.some.inj hblocks).symm
      subst tail
      rfl

/-- Advance a tail after materializing its next block. -/
def RateOnlyTail.advance? : RateOnlyTail (U := U) → Option (RateOnlyTail (U := U))
  | ⟨_, []⟩ => none
  | ⟨_, next :: remaining⟩ => some ⟨next, remaining⟩

omit [SpongeUnit U] [DecidableEq U] in
@[simp] lemma RateOnlyTail.advance?_none_iff (tail : RateOnlyTail (U := U)) :
    tail.advance? = none ↔ tail.remaining = [] := by
  cases tail with
  | mk next remaining =>
      cases remaining <;> simp [RateOnlyTail.advance?]

omit [SpongeUnit U] [DecidableEq U] in
/-- Advancing a pending tail discards exactly its already-materialized rate block.  This is the
list-level invariant that aligns a rekeyed lazy cache entry with the next permutation boundary
of the verifier's sponge squeeze. -/
lemma RateOnlyTail.blocks_advance?
    (tail successor : RateOnlyTail (U := U))
    (hadvance : tail.advance? = some successor) :
    successor.blocks = tail.blocks.tail := by
  cases tail with
  | mk next remaining =>
      cases remaining with
      | nil => simp [RateOnlyTail.advance?] at hadvance
      | cons next' remaining' =>
          simp only [RateOnlyTail.advance?, Option.some.injEq] at hadvance
          subst successor
          rfl

/-- A rate-only tail is keyed by the already materialized input of its next forward query. -/
structure RateOnlyCacheEntry where
  stateIn : CanonicalSpongeState U
  tail : RateOnlyTail (U := U)

/-- Pending tails are keyed uniquely by their next full input state. -/
def RateOnlyCacheKeysNodup (cache : List (RateOnlyCacheEntry (U := U))) : Prop :=
  (cache.map RateOnlyCacheEntry.stateIn).Nodup

/-- Remove the first tail record keyed by `stateIn`. -/
def popRateOnlyTailByInput :
    List (RateOnlyCacheEntry (U := U)) → CanonicalSpongeState U →
      Option (RateOnlyTail (U := U) × List (RateOnlyCacheEntry (U := U)))
  | [], _ => none
  | entry :: rest, stateIn =>
      if entry.stateIn = stateIn then
        some (entry.tail, rest)
      else
        match popRateOnlyTailByInput rest stateIn with
        | none => none
        | some (tail, rest') => some (tail, entry :: rest')

omit [SpongeUnit U] in
/-- Removing a known pending entry keeps the other entries in their original order. -/
theorem popRateOnlyTailByInput_middle
    (pre post : List (RateOnlyCacheEntry (U := U)))
    (input : CanonicalSpongeState U) (tail : RateOnlyTail (U := U))
    (hne : ∀ entry ∈ pre, entry.stateIn ≠ input) :
    popRateOnlyTailByInput (pre ++ ⟨input, tail⟩ :: post) input =
      some (tail, pre ++ post) := by
  induction pre with
  | nil => simp [popRateOnlyTailByInput]
  | cons entry pre ih =>
    have hn := hne entry List.mem_cons_self
    have hr := ih (fun e he => hne e (List.mem_cons_of_mem _ he))
    simp [popRateOnlyTailByInput, hn, hr]

omit [SpongeUnit U] in
lemma popRateOnlyTailByInput_eq_none_iff
    (cache : List (RateOnlyCacheEntry (U := U))) (stateIn : CanonicalSpongeState U) :
    popRateOnlyTailByInput cache stateIn = none ↔
      ∀ entry ∈ cache, entry.stateIn ≠ stateIn := by
  induction cache with
  | nil => simp [popRateOnlyTailByInput]
  | cons head cache ih =>
    by_cases hEq : head.stateIn = stateIn
    · simp [popRateOnlyTailByInput, hEq]
    · simp only [popRateOnlyTailByInput, hEq, ite_false, List.mem_cons, forall_eq_or_imp]
      cases hPop : popRateOnlyTailByInput cache stateIn <;> simp_all

omit [SpongeUnit U] in
lemma popRateOnlyTailByInput_some_mem
    (cache : List (RateOnlyCacheEntry (U := U))) (stateIn : CanonicalSpongeState U)
    (tail : RateOnlyTail (U := U)) (rest : List (RateOnlyCacheEntry (U := U)))
    (hpop : popRateOnlyTailByInput cache stateIn = some (tail, rest)) :
    ∃ entry ∈ cache, entry.stateIn = stateIn ∧ entry.tail = tail := by
  induction cache generalizing tail rest with
  | nil => simp [popRateOnlyTailByInput] at hpop
  | cons entry cache ih =>
    simp only [popRateOnlyTailByInput] at hpop
    split at hpop
    · simp_all
    · cases hTail : popRateOnlyTailByInput cache stateIn with
      | none => simp [hTail] at hpop
      | some result => grind

omit [SpongeUnit U] in
lemma popRateOnlyTailByInput_rest_subset
    (cache : List (RateOnlyCacheEntry (U := U))) (stateIn : CanonicalSpongeState U)
    (tail : RateOnlyTail (U := U)) (rest : List (RateOnlyCacheEntry (U := U)))
    (hpop : popRateOnlyTailByInput cache stateIn = some (tail, rest)) :
    ∀ entry, entry ∈ rest → entry ∈ cache := by
  induction cache generalizing tail rest with
  | nil => simp [popRateOnlyTailByInput] at hpop
  | cons head cache ih =>
    simp only [popRateOnlyTailByInput] at hpop
    split at hpop
    · simp_all
    · cases hTail : popRateOnlyTailByInput cache stateIn with
      | none => simp [hTail] at hpop
      | some result => grind

omit [SpongeUnit U] in
lemma popRateOnlyTailByInput_rest_keys_nodup
    (cache : List (RateOnlyCacheEntry (U := U))) (stateIn : CanonicalSpongeState U)
    (tail : RateOnlyTail (U := U)) (rest : List (RateOnlyCacheEntry (U := U)))
    (hNodup : RateOnlyCacheKeysNodup cache)
    (hpop : popRateOnlyTailByInput cache stateIn = some (tail, rest)) :
    RateOnlyCacheKeysNodup rest := by
  induction cache generalizing tail rest with
  | nil => simp [popRateOnlyTailByInput] at hpop
  | cons head cache ih =>
    simp only [RateOnlyCacheKeysNodup, List.map_cons, List.nodup_cons] at hNodup
    simp only [popRateOnlyTailByInput] at hpop
    split at hpop
    · simp_all [RateOnlyCacheKeysNodup]
    · cases hTail : popRateOnlyTailByInput cache stateIn with
      | none => simp [hTail] at hpop
      | some result =>
        have hSub := popRateOnlyTailByInput_rest_subset cache stateIn result.1 result.2 hTail
        have hRec := ih result.1 result.2 hNodup.2 hTail
        grind [RateOnlyCacheKeysNodup]

omit [SpongeUnit U] in
lemma popRateOnlyTailByInput_rest_key_ne
    (cache : List (RateOnlyCacheEntry (U := U))) (stateIn : CanonicalSpongeState U)
    (tail : RateOnlyTail (U := U)) (rest : List (RateOnlyCacheEntry (U := U)))
    (hNodup : RateOnlyCacheKeysNodup cache)
    (hpop : popRateOnlyTailByInput cache stateIn = some (tail, rest)) :
    ∀ entry ∈ rest, entry.stateIn ≠ stateIn := by
  induction cache generalizing tail rest with
  | nil => simp [popRateOnlyTailByInput] at hpop
  | cons head cache ih =>
    simp only [RateOnlyCacheKeysNodup, List.map_cons, List.nodup_cons] at hNodup
    have hCache : RateOnlyCacheKeysNodup cache := hNodup.2
    simp only [popRateOnlyTailByInput] at hpop
    split at hpop
    · simp_all
    · cases hTail : popRateOnlyTailByInput cache stateIn with
      | none => simp [hTail] at hpop
      | some result => grind

omit [DecidableEq U] [SpongeUnit U] in
/-- Appending one newly-programmed tail preserves unique outstanding keys when its materialized
input is distinct from every old key.  This is the tail-creation counterpart of
`materializePoppedRateOnlyTail_keys_nodup`: a successful `BackTrack` squeeze creates one
continuation, whereas a cache hit removes and possibly rekeys one. -/
lemma RateOnlyCacheKeysNodup_append_singleton
    (cache : List (RateOnlyCacheEntry (U := U)))
    (entry : RateOnlyCacheEntry (U := U))
    (hNodup : RateOnlyCacheKeysNodup cache)
    (hnew : ∀ old ∈ cache, old.stateIn ≠ entry.stateIn) :
    RateOnlyCacheKeysNodup (cache ++ [entry]) := by
  unfold RateOnlyCacheKeysNodup at hNodup ⊢
  rw [List.map_append, List.nodup_append]
  refine ⟨hNodup, List.nodup_singleton _, ?_⟩
  intro a ha b hb
  have hb' : b = entry.stateIn := by simpa using hb
  subst b
  rcases List.mem_map.mp ha with ⟨old, hold, rfl⟩
  exact hnew old hold

/-- Materialize exactly the next pending rate block with one newly sampled capacity block. -/
def materializeRateOnlyTail
    (tail : RateOnlyTail (U := U))
    (capacity : Vector U (SpongeSize.C U)) :
    CanonicalSpongeState U × Option (RateOnlyTail (U := U)) :=
  (d2sSynthesisState (U := U) tail.nextRate capacity, tail.advance?)

/-- Materialize one cache record, rekeying a residual continuation at the output. -/
def materializeRateOnlyCacheEntry
    (entry : RateOnlyCacheEntry (U := U))
    (capacity : Vector U (SpongeSize.C U)) :
    CanonicalSpongeState U × Option (RateOnlyCacheEntry (U := U)) :=
  let result := materializeRateOnlyTail (U := U) entry.tail capacity
  (result.1, result.2.map fun tail => ⟨result.1, tail⟩)

/-- Realize a tail that has already been removed from the cache lookup.  The result is the
fresh full output together with the residual cache, rekeyed at that output when a tail remains. -/
def materializePoppedRateOnlyTail
    (stateIn : CanonicalSpongeState U)
    (tail : RateOnlyTail (U := U))
    (cacheTail : List (RateOnlyCacheEntry (U := U)))
    (capacity : Vector U (SpongeSize.C U)) :
    CanonicalSpongeState U × List (RateOnlyCacheEntry (U := U)) :=
  let materialized := materializeRateOnlyCacheEntry (U := U) ⟨stateIn, tail⟩ capacity
  let cache' := match materialized.2 with
    | none => cacheTail
    | some successor => successor :: cacheTail
  (materialized.1, cache')

omit [SpongeUnit U] [DecidableEq U] in
/-- Unrelated pending entries are retained after materializing a selected tail. -/
theorem materializePoppedRateOnlyTail_rest (input : CanonicalSpongeState U)
    (tail : RateOnlyTail (U := U)) (rest : List (RateOnlyCacheEntry (U := U)))
    (capacity : Vector U (SpongeSize.C U)) :
    materializePoppedRateOnlyTail input tail rest capacity =
      let step := materializePoppedRateOnlyTail input tail [] capacity
      (step.1, step.2 ++ rest) := by
  simp only [materializePoppedRateOnlyTail]
  cases (materializeRateOnlyCacheEntry ⟨input, tail⟩ capacity).2 <;> rfl

omit [SpongeUnit U] in
/-- Popping a unique pending tail preserves unique cache keys once the newly materialized
output is known not to be an outstanding key.  This is the only list-level fact the stopped
rate-only executor needs after a successful cache consumption; the semantic proof supplies the
fresh-key premise by stopping on the corresponding first bad occurrence. -/
lemma materializePoppedRateOnlyTail_keys_nodup
    (cache : List (RateOnlyCacheEntry (U := U)))
    (stateIn : CanonicalSpongeState U)
    (tail : RateOnlyTail (U := U))
    (cacheTail : List (RateOnlyCacheEntry (U := U)))
    (capacity : Vector U (SpongeSize.C U))
    (hNodup : RateOnlyCacheKeysNodup cache)
    (hpop : popRateOnlyTailByInput cache stateIn = some (tail, cacheTail))
    (hnew : ∀ entry ∈ cacheTail,
      entry.stateIn ≠
        (materializePoppedRateOnlyTail (U := U) stateIn tail cacheTail capacity).1) :
    RateOnlyCacheKeysNodup
      (materializePoppedRateOnlyTail (U := U) stateIn tail cacheTail capacity).2 := by
  have htailNodup : RateOnlyCacheKeysNodup cacheTail :=
    popRateOnlyTailByInput_rest_keys_nodup cache stateIn tail cacheTail hNodup hpop
  unfold materializePoppedRateOnlyTail
  dsimp only
  cases hadvance : tail.advance? with
  | none =>
      simpa [materializeRateOnlyCacheEntry, materializeRateOnlyTail, hadvance] using htailNodup
  | some successorTail =>
      have hnew' : ∀ entry ∈ cacheTail,
          entry.stateIn ≠ d2sSynthesisState (U := U) tail.nextRate capacity := by
        intro entry hentry hEq
        apply hnew entry hentry
        simpa [materializePoppedRateOnlyTail, materializeRateOnlyCacheEntry,
          materializeRateOnlyTail, hadvance] using hEq
      have hresult : RateOnlyCacheKeysNodup
          (⟨d2sSynthesisState (U := U) tail.nextRate capacity, successorTail⟩ :: cacheTail) := by
        unfold RateOnlyCacheKeysNodup
        simp only [List.map_cons, List.nodup_cons]
        refine ⟨?_, htailNodup⟩
        intro hmem
        rcases List.mem_map.mp hmem with ⟨entry, hentry, hstate⟩
        exact hnew' entry hentry hstate
      simpa [materializeRateOnlyCacheEntry, materializeRateOnlyTail, hadvance] using hresult

omit [DecidableEq U] [SpongeUnit U] in
/-- Every tail remaining after a materialized cache pop is either one of the untouched cache
records or the unique residual tail re-keyed at the materialized output. -/
lemma materializePoppedRateOnlyTail_mem_cases
    (stateIn : CanonicalSpongeState U)
    (tail : RateOnlyTail (U := U))
    (cacheTail : List (RateOnlyCacheEntry (U := U)))
    (capacity : Vector U (SpongeSize.C U))
    (entry : RateOnlyCacheEntry (U := U))
    (hmem : entry ∈
      (materializePoppedRateOnlyTail (U := U) stateIn tail cacheTail capacity).2) :
    entry ∈ cacheTail ∨
      ∃ successorTail : RateOnlyTail (U := U), tail.advance? = some successorTail ∧
        entry = ⟨(materializePoppedRateOnlyTail (U := U)
          stateIn tail cacheTail capacity).1, successorTail⟩ := by
  unfold materializePoppedRateOnlyTail at hmem
  dsimp only at hmem
  cases hadvance : tail.advance? with
  | none =>
      exact Or.inl (by
        simpa [materializeRateOnlyCacheEntry, materializeRateOnlyTail, hadvance] using hmem)
  | some successorTail =>
      rcases (List.mem_cons.mp (by
        simpa [materializeRateOnlyCacheEntry, materializeRateOnlyTail, hadvance] using hmem)) with
        hsuccessor | hcache
      · right
        refine ⟨successorTail, rfl, ?_⟩
        simpa [materializePoppedRateOnlyTail, materializeRateOnlyCacheEntry,
          materializeRateOnlyTail, hadvance] using hsuccessor
      · exact Or.inl hcache

omit [DecidableEq U] [SpongeUnit U] in
lemma materializeRateOnlyCacheEntry_capacitySegment
    (entry : RateOnlyCacheEntry (U := U))
    (capacity : Vector U (SpongeSize.C U)) :
    (materializeRateOnlyCacheEntry (U := U) entry capacity).1.capacitySegment = capacity := by
  change (d2sSynthesisState (U := U) entry.tail.nextRate capacity).capacitySegment = capacity
  exact d2sSynthesisState_capacitySegment _ _

omit [DecidableEq U] [SpongeUnit U] in
/-- Materializing a pending cache tail makes its next programmed rate block visible to the
sponge.  The capacity is fresh entropy, but the rate is fixed by the decoded verifier message. -/
lemma materializePoppedRateOnlyTail_fst_rateSegment
    (stateIn : CanonicalSpongeState U)
    (tail : RateOnlyTail (U := U))
    (cacheTail : List (RateOnlyCacheEntry (U := U)))
    (capacity : Vector U (SpongeSize.C U)) :
    (materializePoppedRateOnlyTail (U := U) stateIn tail cacheTail capacity).1.rateSegment
      = tail.nextRate := by
  change (d2sSynthesisState (U := U) tail.nextRate capacity).rateSegment = tail.nextRate
  exact d2sSynthesisState_rateSegment _ _

omit [DecidableEq U] [SpongeUnit U] in
@[simp] lemma materializePoppedRateOnlyTail_fst_capacitySegment
    (stateIn : CanonicalSpongeState U)
    (tail : RateOnlyTail (U := U))
    (cacheTail : List (RateOnlyCacheEntry (U := U)))
    (capacity : Vector U (SpongeSize.C U)) :
    (materializePoppedRateOnlyTail (U := U) stateIn tail cacheTail capacity).1.capacitySegment
      = capacity := by
  change (materializeRateOnlyCacheEntry (U := U) ⟨stateIn, tail⟩ capacity).1.capacitySegment
    = capacity
  exact materializeRateOnlyCacheEntry_capacitySegment _ _

end DuplexSpongeFS.ProverTransform

/-! ## Independent sampling of hidden rate tails -/

namespace DuplexSpongeFS.ProverTransform
variable {U : Type} [SpongeSize U] [SpongeUnit U] [DecidableEq U]
  [SampleableType (Vector U (SpongeSize.R U))]

/-- A pending tail with one next block and `count` further independent uniform blocks. -/
def RateOnlyTail.sample (count : Nat) : ProbComp (RateOnlyTail (U := U)) := do
  let rate ← $ᵗ (Vector U (SpongeSize.R U))
  let rest ← $ᵗ (List.Vector (Vector U (SpongeSize.R U)) count)
  pure ⟨rate, rest.toList⟩

omit [SpongeUnit U] [DecidableEq U] in
/-- A last-block tail contains just one uniform rate block. -/
theorem RateOnlyTail.sample_zero : RateOnlyTail.sample (U := U) 0 =ᵈ
    ((fun rate => (⟨rate, []⟩ : RateOnlyTail (U := U))) <$>
      ($ᵗ (Vector U (SpongeSize.R U)))) := by
  unfold RateOnlyTail.sample
  rw [map_eq_pure_bind]
  refine EvalDistEq.bind_right _ fun rate => ?_
  have hnil : ∀ rest : List.Vector (Vector U (SpongeSize.R U)) 0, rest.toList = [] := by
    intro rest
    exact List.eq_nil_of_length_eq_zero rest.property
  simp only [hnil]
  exact EvalDistEq.bind_const _ _

omit [SpongeUnit U] [DecidableEq U] in
/-- Exposing a pending head leaves an independent tail of the prescribed length. -/
theorem RateOnlyTail.sample_succ (count : Nat) : RateOnlyTail.sample (U := U) (count + 1) =ᵈ
    (do
      let rate ← $ᵗ (Vector U (SpongeSize.R U))
      let rest ← RateOnlyTail.sample (U := U) count
      pure (⟨rate, rest.blocks⟩ : RateOnlyTail (U := U))) := by
  unfold RateOnlyTail.sample
  simp only [bind_assoc, LawfulMonad.pure_bind]
  refine EvalDistEq.bind_right _ fun rate => ?_
  have h := (SampleableType.evalDistEq_uniformSample_vector_succ
    (α := Vector U (SpongeSize.R U)) count).map
    (fun rest => (⟨rate, rest.toList⟩ : RateOnlyTail (U := U)))
  simpa only [map_eq_pure_bind, bind_assoc, LawfulMonad.pure_bind,
    List.Vector.toList_cons, RateOnlyTail.blocks] using h

/-- Fill a list of pending inputs and residual block counts with independent rate tails.
No permutation capacity is sampled by this kernel. -/
def RateOnlyCache.sample : List (CanonicalSpongeState U × Nat) →
    ProbComp (List (RateOnlyCacheEntry (U := U)))
  | [] => pure []
  | (input, count) :: entries => do
    let tail ← RateOnlyTail.sample count
    let rest ← RateOnlyCache.sample entries
    pure (⟨input, tail⟩ :: rest)

omit [SpongeUnit U] [DecidableEq U] in
/-- Sampling hidden tails preserves the prescribed inputs and residual block counts. -/
theorem RateOnlyCache.sample_shape
    (shape : List (CanonicalSpongeState U × Nat))
    {cache : List (RateOnlyCacheEntry (U := U))}
    (h : cache ∈ support (RateOnlyCache.sample shape)) :
    cache.map (fun entry => (entry.stateIn, entry.tail.remaining.length)) = shape := by
  induction shape generalizing cache with
  | nil =>
    simp only [RateOnlyCache.sample, mem_support_pure_iff] at h
    subst cache
    rfl
  | cons entry entries ih =>
    rcases entry with ⟨input, count⟩
    simp only [RateOnlyCache.sample, RateOnlyTail.sample, bind_assoc, LawfulMonad.pure_bind,
      mem_support_bind_iff, mem_support_pure_iff] at h
    obtain ⟨rate, _, tail, _, rest, hr, rfl⟩ := h
    simp only [List.map_cons, List.Vector.toList_length, ih hr]

omit [SpongeUnit U] in
/-- Popping a prescribed input exposes one independent tail and leaves the other tails
independent. Their order is unchanged, even when the selected input is in the middle. -/
theorem RateOnlyCache.sample_pop (input : CanonicalSpongeState U) (count : Nat)
    (pre post : List (CanonicalSpongeState U × Nat))
    (hfresh : ∀ entry ∈ pre, entry.1 ≠ input) :
    (fun cache => popRateOnlyTailByInput cache input) <$>
      RateOnlyCache.sample (pre ++ (input, count) :: post) =ᵈ
      (do
        let tail ← RateOnlyTail.sample (U := U) count
        let rest ← RateOnlyCache.sample (pre ++ post)
        pure (some (tail, rest))) := by
  induction pre with
  | nil =>
    simp only [List.nil_append, RateOnlyCache.sample, _root_.map_bind, LawfulApplicative.map_pure,
      popRateOnlyTailByInput, ite_true]
    exact EvalDistEq.rfl
  | cons entry pre ih =>
    rcases entry with ⟨head, length⟩
    have hne : head ≠ input := hfresh _ (List.mem_cons_self ..)
    have hrest : ∀ entry ∈ pre, entry.1 ≠ input :=
      fun entry he => hfresh entry (List.mem_cons_of_mem _ he)
    simp only [List.cons_append, RateOnlyCache.sample, _root_.map_bind, LawfulApplicative.map_pure,
      popRateOnlyTailByInput, hne, ite_false, bind_assoc, LawfulMonad.pure_bind]
    refine EvalDistEq.trans ?_ (EvalDistEq.bind_bind_swap
      (RateOnlyTail.sample length) (RateOnlyTail.sample count) (fun first tail => do
        let rest ← RateOnlyCache.sample (pre ++ post)
        pure (some (tail, (⟨head, first⟩ : RateOnlyCacheEntry (U := U)) :: rest))))
    refine EvalDistEq.bind_right _ fun first => ?_
    have h := (ih hrest).map (fun result => result.map fun pair =>
      (pair.1, (⟨head, first⟩ : RateOnlyCacheEntry (U := U)) :: pair.2))
    simp only [bind_assoc, Option.map_some, map_eq_pure_bind, LawfulMonad.pure_bind] at h
    convert h using 1
    congr 1
    funext cache
    rcases popRateOnlyTailByInput cache input with _ | ⟨tail, rest⟩ <;> rfl


omit [SpongeUnit U] [DecidableEq U] in
/-- After one capacity is supplied, an independent pending head becomes the output rate;
all remaining hidden rates still have their independent sampling law at the updated inputs. -/
theorem RateOnlyCache.sample_materialize (input : CanonicalSpongeState U)
    (capacity : Vector U (SpongeSize.C U)) (count : Nat)
    (rest : List (CanonicalSpongeState U × Nat)) :
    (do
      let tail ← RateOnlyTail.sample (U := U) count
      let cache ← RateOnlyCache.sample rest
      pure (materializePoppedRateOnlyTail input tail cache capacity)) =ᵈ
    (do
      let rate ← $ᵗ (Vector U (SpongeSize.R U))
      let output := d2sSynthesisState rate capacity
      let cache ← RateOnlyCache.sample (match count with
        | 0 => rest
        | count + 1 => (output, count) :: rest)
      pure (output, cache)) := by
  cases count with
  | zero =>
    refine (RateOnlyTail.sample_zero.bind_left _).trans ?_
    simp only [bind_map_left, materializePoppedRateOnlyTail, materializeRateOnlyCacheEntry,
      materializeRateOnlyTail, RateOnlyTail.advance?, Option.map_none]
    exact EvalDistEq.rfl
  | succ count =>
    refine ((RateOnlyTail.sample_succ count).bind_left _).trans ?_
    simp only [bind_assoc, LawfulMonad.pure_bind, RateOnlyCache.sample,
      materializePoppedRateOnlyTail, materializeRateOnlyCacheEntry, materializeRateOnlyTail,
      RateOnlyTail.blocks, RateOnlyTail.advance?, Option.map_some]
    exact EvalDistEq.rfl

omit [SpongeUnit U] [DecidableEq U] in
/-- Complete a delivered rate prefix with `count` independent blocks. The returned full
block list and pending tail share the same sampled suffix. No capacity is sampled. -/
def RateOnlyTail.complete (delivered : List (Vector U (SpongeSize.R U))) (count : Nat) :
    ProbComp (List (Vector U (SpongeSize.R U)) × Option (RateOnlyTail (U := U))) := do
  let suffix ← $ᵗ (List.Vector (Vector U (SpongeSize.R U)) count)
  pure (delivered ++ suffix.toList, RateOnlyTail.ofBlocks? suffix.toList)

omit [SpongeUnit U] [DecidableEq U] in
/-- A fully delivered word has no pending rate tail. -/
theorem RateOnlyTail.complete_zero (delivered : List (Vector U (SpongeSize.R U))) :
    RateOnlyTail.complete delivered 0 =ᵈ (pure (delivered, none) : ProbComp _) := by
  have h : ∀ v : List.Vector (Vector U (SpongeSize.R U)) 0, v.toList = [] := by
    intro v
    rw [v.eq_nil]
    rfl
  simp only [RateOnlyTail.complete, h, List.append_nil, RateOnlyTail.ofBlocks?]
  exact EvalDistEq.bind_const _ _

omit [SpongeUnit U] [DecidableEq U] in
/-- Expose one uniformly sampled rate block while retaining the same complete word and
leaving only its suffix pending. This is a joint law, not just equality of the next replies. -/
theorem RateOnlyTail.complete_succ (delivered : List (Vector U (SpongeSize.R U))) (count : Nat) :
    (fun result => result.2.map fun tail => (result.1, tail.nextRate, tail.advance?)) <$>
        RateOnlyTail.complete delivered (count + 1) =ᵈ
      (do
        let rate ← $ᵗ (Vector U (SpongeSize.R U))
        let result ← RateOnlyTail.complete (delivered ++ [rate]) count
        pure (some (result.1, rate, result.2))) := by
  unfold RateOnlyTail.complete
  simp only [_root_.map_bind, LawfulApplicative.map_pure]
  refine ((SampleableType.evalDistEq_uniformSample_vector_succ
    (α := Vector U (SpongeSize.R U)) count).bind_left _).trans ?_
  simp only [bind_assoc, LawfulMonad.pure_bind, List.Vector.toList_cons,
    RateOnlyTail.ofBlocks?, Option.map_some, RateOnlyTail.advance?]
  refine EvalDistEq.bind_right _ fun rate => ?_
  refine EvalDistEq.bind_right _ fun suffix => ?_
  cases suffix.toList <;> simp only [List.append_assoc,
    List.singleton_append]
  all_goals exact EvalDistEq.rfl

omit [SpongeUnit U] [DecidableEq U] in
/-- Every completion keeps the delivered prefix, has the prescribed total block count,
and uses exactly the undelivered suffix as its pending tail. -/
theorem RateOnlyTail.complete_support (delivered : List (Vector U (SpongeSize.R U)))
    (count : Nat) {result : List (Vector U (SpongeSize.R U)) × Option (RateOnlyTail (U := U))}
    (h : result ∈ support (RateOnlyTail.complete delivered count)) :
    ∃ suffix, result.1 = delivered ++ suffix ∧ suffix.length = count ∧
      result.2 = RateOnlyTail.ofBlocks? suffix := by
  simp only [RateOnlyTail.complete, mem_support_bind_iff, mem_support_pure_iff] at h
  obtain ⟨suffix, _, rfl⟩ := h
  exact ⟨suffix.toList, rfl, suffix.toList_length, rfl⟩

end DuplexSpongeFS.ProverTransform
