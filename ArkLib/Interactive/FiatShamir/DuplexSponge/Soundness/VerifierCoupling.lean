/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen, Yuxi Zheng, Michele Orrù
-/
module

public import ArkLib.Interactive.FiatShamir.DuplexSponge.Soundness.DirectVerifier
public import ArkLib.Interactive.FiatShamir.DuplexSponge.Soundness.BacktrackReplay
public import ArkLib.Interactive.FiatShamir.DuplexSponge.Soundness.CollisionHazard
public import ArkLib.Interactive.FiatShamir.DuplexSponge.Soundness.WordIntertwining

/-!
# The sponge verifier reads the cached challenge words

In the word game (`playWordGame`), the duplex-sponge simulator programs the forward answers at
honest squeeze inputs from the cached challenge-word oracle. This file proves that, for a static
codec with aligned challenges (`Codec.ChallengesAligned`), the DSFS verifier's sponge view
then equals the direct verifier's word view whenever the final sponge table is collision free.

* `WordInvariant`: the invariant of the word-game state. Table entries are fresh, cached words
  decode to their cached challenges, and, outside a collision, the programmed forward answers are
  exactly the answers at honest squeeze inputs and their rate units are the cached word's units.
* The sponge and word steps of the word game keep the invariant.
* `spongeView_eq_wordView`: the deterministic coupling of the two views.
* `prEvent_wordGame_le_direct_of_aligned`: the resulting instance of
  `prEvent_wordGame_le_direct` for samplers that return preimages of their challenges, such as
  `wordSampler` (`wordSampler_decodes`).
-/

@[expose] public section

namespace Interactive.DuplexSponge

open OracleComp OracleSpec Interaction PFunctor FreeM Interaction.TwoParty.Lens

variable {StmtIn U : Type} [SpongeSize U] [SpongeUnit U] [DecidableEq StmtIn] [DecidableEq U]

/-! ## One new table entry -/

section NewEntry

namespace SpongeTable

omit [SpongeUnit U] [DecidableEq StmtIn] in
/-- A forward answer of a table with one new entry is the new edge or an older answer. -/
private theorem forwardLookup_cons_eq_some {entry : SpongeTableEntry StmtIn U}
    {table : SpongeTable StmtIn U} {input output : CanonicalSpongeState U}
    (h : forwardLookup (entry :: table) input = some output) :
    entry.edge? = some (input, output) ∨ table.forwardLookup input = some output := by
  rw [forwardLookup, List.findSome?_cons] at h
  rcases hedge : entry.edge? with _ | ⟨x, y⟩ <;> rw [hedge] at h
  · exact Or.inr h
  · by_cases hx : x = input
    · subst hx
      simp only [ite_true, Option.some.injEq] at h
      exact Or.inl (by rw [h])
    · simp only [hx, ite_false] at h
      exact Or.inr h

omit [SpongeUnit U] [DecidableEq U] in
/-- A hash answer of a table with one new entry is the new hash entry or an older answer. -/
private theorem hashLookup_cons_eq_some {entry : SpongeTableEntry StmtIn U}
    {table : SpongeTable StmtIn U} {stmt : StmtIn} {value : Vector U (SpongeSize.C U)}
    (h : hashLookup (entry :: table) stmt = some value) :
    entry = .hash stmt value ∨ table.hashLookup stmt = some value := by
  rw [hashLookup, List.findSome?_cons] at h
  cases entry with
  | hash stmt' value' =>
    by_cases hs : stmt' = stmt
    · subst hs
      simp only [ite_true, Option.some.injEq] at h
      exact Or.inl (by rw [h])
    · simp only [hs, ite_false] at h
      exact Or.inr h
  | forward _ _ => exact Or.inr h
  | inverse _ _ => exact Or.inr h

end SpongeTable

omit [SpongeUnit U] [DecidableEq StmtIn] [DecidableEq U] in
/-- The last capacity of an honest chain is a capacity of the table. -/
private theorem HonestSpongeChain.mem_capacities [DecidableEq StmtIn] [DecidableEq U]
    {table : SpongeTable StmtIn U} (hcf : table.CollisionFree) {stmt : StmtIn}
    {calls : List (CanonicalSpongeState U)} {capacity : Vector U (SpongeSize.C U)}
    (hchain : HonestSpongeChain table stmt calls capacity) : capacity ∈ table.capacities := by
  obtain ⟨entry, hmem, hcap, -⟩ := hchain.exists_anchor hcf
  exact SpongeTable.mem_capacities hmem (hcap ▸ List.mem_cons_self ..)

omit [DecidableEq StmtIn] [DecidableEq U] in
/-- One sponge operation either makes no permutation call and keeps the capacity, or makes one
call on the current state and takes the capacity of its answer. -/
private theorem spongeOpStep_cases {impl : PartialSpongePermutation U}
    {sponge next : CanonicalDuplexSponge U} {op : SpongeOp U}
    {made : List (CanonicalSpongeState U)}
    (h : spongeOpStep impl sponge op = some (made, next)) :
    (made = [] ∧ next.state.capacitySegment = sponge.state.capacitySegment ∧
        ∀ impl' : PartialSpongePermutation U, spongeOpStep impl' sponge op = some (made, next)) ∨
      ∃ output, made = [sponge.state] ∧ impl sponge.state = some output ∧
        next.state.capacitySegment = output.capacitySegment ∧
        ∀ impl' : PartialSpongePermutation U, impl' sponge.state = some output →
          spongeOpStep impl' sponge op = some (made, next) := by
  cases op with
  | write unit =>
    simp only [DuplexSponge.spongeOpStep] at h ⊢
    split_ifs at h ⊢ with habsorb
    · obtain ⟨output, houtput, he⟩ := Option.map_eq_some_iff.mp h
      cases he
      refine Or.inr ⟨output, rfl, houtput,
        capacitySegment_set _ (SpongeSize.R_pos U) _ (SpongeSize.N_pos U),
        fun impl' h' => by rw [h']; rfl⟩
    · cases h
      have hlt := sponge.absorbPos.isLt
      refine Or.inl ⟨rfl, capacitySegment_set _ (by omega) _ sponge.absorbPos_lt_N,
        fun _ => rfl⟩
  | read =>
    simp only [DuplexSponge.spongeOpStep] at h ⊢
    split_ifs at h ⊢ with hsqueeze
    · obtain ⟨output, houtput, he⟩ := Option.map_eq_some_iff.mp h
      cases he
      exact Or.inr ⟨output, rfl, houtput, rfl, fun impl' h' => by rw [h']; rfl⟩
    · cases h
      exact Or.inl ⟨rfl, rfl, fun _ => rfl⟩
  | permute =>
    simp only [DuplexSponge.spongeOpStep] at h ⊢
    obtain ⟨output, houtput, he⟩ := Option.map_eq_some_iff.mp h
    cases he
    exact Or.inr ⟨output, rfl, houtput, rfl, fun impl' h' => by rw [h']; rfl⟩

omit [SpongeUnit U] [DecidableEq StmtIn] in
/-- Outside a collision, a state whose capacity is the sampled capacity of the newest entry has
no forward answer, unless the newest entry is an inverse entry. -/
private theorem forwardLookup_cons_ne_of_capacity {entry : SpongeTableEntry StmtIn U}
    {table : SpongeTable StmtIn U} (hcf : SpongeTable.CollisionFree (entry :: table))
    (hinv : ∀ input output, entry ≠ .inverse input output) {state output : CanonicalSpongeState U}
    (hstate : state.capacitySegment = entry.sampledCapacity)
    (h : SpongeTable.forwardLookup (entry :: table) state = some output) : False := by
  obtain ⟨hnew, hown, -⟩ := hcf
  rcases SpongeTable.forwardLookup_cons_eq_some h with hedge | hold
  · cases entry with
    | hash _ _ => simp [SpongeTableEntry.edge?] at hedge
    | forward input' output' =>
      simp only [SpongeTableEntry.edge?, Option.some.injEq, Prod.mk.injEq] at hedge
      obtain ⟨rfl, rfl⟩ := hedge
      exact hown (by
        change _ ∈ [input'.capacitySegment]
        rw [← hstate]
        exact List.mem_singleton_self _)
    | inverse input' output' => exact hinv _ _ rfl
  · exact hnew (hstate ▸ SpongeTable.input_mem_capacities_of_forwardLookup hold)

omit [DecidableEq StmtIn] in
/-- From a state carrying the sampled capacity of the newest entry, the honest operations make no
further call and keep that capacity. -/
private theorem runSpongeOps_cons_capacity {entry : SpongeTableEntry StmtIn U}
    {table : SpongeTable StmtIn U} (hcf : SpongeTable.CollisionFree (entry :: table))
    (hinv : ∀ input output, entry ≠ .inverse input output) :
    ∀ (ops : List (SpongeOp U)) {sponge final : CanonicalDuplexSponge U}
      {made : List (CanonicalSpongeState U)},
      sponge.state.capacitySegment = entry.sampledCapacity →
        runSpongeOps (SpongeTable.partialPermutation (entry :: table)) sponge ops =
          some (made, final) → final.state.capacitySegment = entry.sampledCapacity
  | [], _, _, _, hcap, h => by cases h; exact hcap
  | op :: ops, _, _, _, hcap, h => by
    obtain ⟨_, next, _, hstep, hrun, -⟩ := runSpongeOps_cons_eq_some h
    rcases spongeOpStep_cases hstep with ⟨-, hnext, -⟩ | ⟨output, -, hlookup, -, -⟩
    · exact runSpongeOps_cons_capacity hcf hinv ops (hnext.trans hcap) hrun
    · exact (forwardLookup_cons_ne_of_capacity hcf hinv hcap hlookup).elim

/-- Honest operations against a table with one new entry, from a state on an honest chain of the
older table: either they run against the older table, or they end on the sampled capacity of
the new entry, which is a hash or forward entry. -/
private theorem runSpongeOps_cons_cases {entry : SpongeTableEntry StmtIn U}
    {table : SpongeTable StmtIn U} (hcf : SpongeTable.CollisionFree (entry :: table))
    {stmt : StmtIn} :
    ∀ (ops : List (SpongeOp U)) {sponge final : CanonicalDuplexSponge U}
      {calls made : List (CanonicalSpongeState U)},
      HonestSpongeChain table stmt calls sponge.state.capacitySegment →
        runSpongeOps (SpongeTable.partialPermutation (entry :: table)) sponge ops =
          some (made, final) →
        runSpongeOps table.partialPermutation sponge ops = some (made, final) ∨
          (final.state.capacitySegment = entry.sampledCapacity ∧
            ∀ input output, entry ≠ .inverse input output)
  | [], _, _, _, _, _, h => by cases h; exact Or.inl rfl
  | op :: ops, sponge, _, calls, _, hchain, h => by
    obtain ⟨stepMade, next, restMade, hstep, hrun, rfl⟩ := runSpongeOps_cons_eq_some h
    have hcons : ∀ {restMade : List (CanonicalSpongeState U)} {final : CanonicalDuplexSponge U},
        spongeOpStep table.partialPermutation sponge op = some (stepMade, next) →
        runSpongeOps table.partialPermutation next ops = some (restMade, final) →
        runSpongeOps table.partialPermutation sponge (op :: ops) =
          some (restMade ++ stepMade, final) := by
      intro restMade final h₁ h₂
      simp [runSpongeOps, h₁, h₂]
    rcases spongeOpStep_cases hstep with ⟨rfl, hnext, hsame⟩ |
      ⟨output, rfl, hlookup, hnext, hsame⟩
    · have hstep' := hsame table.partialPermutation
      have hchain' : HonestSpongeChain table stmt calls next.state.capacitySegment :=
        hnext ▸ hchain
      exact (runSpongeOps_cons_cases hcf ops hchain' hrun).imp_left (hcons hstep')
    · rcases SpongeTable.forwardLookup_cons_eq_some hlookup with hedge | hold
      · cases entry with
        | hash _ _ => simp [SpongeTableEntry.edge?] at hedge
        | forward input' output' =>
          simp only [SpongeTableEntry.edge?, Option.some.injEq, Prod.mk.injEq] at hedge
          have hinv : ∀ i o, SpongeTableEntry.forward input' output' ≠
              (.inverse i o : SpongeTableEntry StmtIn U) := fun _ _ h => by cases h
          have hcap : next.state.capacitySegment = (SpongeTableEntry.forward input' output' :
              SpongeTableEntry StmtIn U).sampledCapacity := by rw [hnext, hedge.2]; rfl
          exact Or.inr ⟨runSpongeOps_cons_capacity hcf hinv ops hcap hrun, hinv⟩
        | inverse input' output' =>
          simp only [SpongeTableEntry.edge?, Option.some.injEq, Prod.mk.injEq] at hedge
          obtain ⟨rfl, rfl⟩ := hedge
          exact (hcf.1 (hchain.mem_capacities hcf.2.2)).elim
      · have hstep' := hsame table.partialPermutation hold
        have hchain' := hchain.spongeOpStep op hstep'
        exact (runSpongeOps_cons_cases hcf ops hchain' hrun).imp_left (hcons hstep')

end NewEntry

/-! ## Honest inputs after one new entry -/

section HonestCons

variable {δ : Nat} {protocol : ProtocolSpec} (codec : Codec protocol U)

omit [DecidableEq StmtIn] [DecidableEq U] in
/-- The sponge after the hash answer carries the answer as its capacity. -/
private theorem startSponge_capacitySegment (capacity : Vector U (SpongeSize.C U)) :
    (startSponge capacity).state.capacitySegment = capacity :=
  CanonicalSpongeState.capacitySegment_startState capacity (SpongeSize.R_plus_C_eq_N U)

/-- Outside a collision, an honest squeeze input of a table with one new entry is an honest input
of the older table, or carries the sampled capacity of the new hash or forward entry. -/
private theorem Codec.honestSqueezeInput_cons {entry : SpongeTableEntry StmtIn U}
    {table : SpongeTable StmtIn U} (hcf : SpongeTable.CollisionFree (entry :: table))
    {key : SqueezeKey StmtIn U δ protocol} {input : CanonicalSpongeState U}
    (h : honestSqueezeInput codec (entry :: table) key = some input) :
    honestSqueezeInput codec table key = some input ∨
      (input.capacitySegment = entry.sampledCapacity ∧
        ∀ input' output', entry ≠ .inverse input' output') := by
  obtain ⟨hblock, capacity, calls, final, hhash, hrun, rfl⟩ :=
    (Codec.honestSqueezeInput_eq_some_iff codec _ key input).mp h
  rcases SpongeTable.hashLookup_cons_eq_some hhash with rfl | hold
  · have hinv : ∀ i o, (SpongeTableEntry.hash key.stmt capacity : SpongeTableEntry StmtIn U) ≠
        .inverse i o := fun _ _ h => by cases h
    exact Or.inr ⟨runSpongeOps_cons_capacity hcf hinv _ (startSponge_capacitySegment _) hrun,
      hinv⟩
  · have hchain : HonestSpongeChain table key.stmt []
        (startSponge capacity).state.capacitySegment := by
      rw [startSponge_capacitySegment]; exact .start hold
    rcases runSpongeOps_cons_cases hcf _ hchain hrun with hrun' | hnew
    · exact Or.inl ((Codec.honestSqueezeInput_eq_some_iff codec _ key _).mpr
        ⟨hblock, capacity, calls, final, hold, hrun', rfl⟩)
    · exact Or.inr hnew

/-- Outside a collision, the capacity of an honest squeeze input is a capacity of the table. -/
private theorem Codec.honestSqueezeInput_capacity_mem {table : SpongeTable StmtIn U}
    (hcf : table.CollisionFree) {key : SqueezeKey StmtIn U δ protocol}
    {input : CanonicalSpongeState U}
    (h : honestSqueezeInput codec table key = some input) :
    input.capacitySegment ∈ table.capacities := by
  obtain ⟨-, capacity, calls, final, hhash, hrun, rfl⟩ :=
    (Codec.honestSqueezeInput_eq_some_iff codec _ key input).mp h
  have hchain : HonestSpongeChain table key.stmt []
      (startSponge capacity).state.capacitySegment := by
    rw [startSponge_capacitySegment]; exact .start hhash
  exact (HonestSpongeChain.runSpongeOps _ hchain hrun).mem_capacities hcf

end HonestCons

/-! ## The invariant of the word game -/

section Invariant

variable {δ : Nat} {protocol : ProtocolSpec}

/-- Every cached challenge word decodes to its cached challenge. -/
def CacheDecodes (codec : Codec protocol U)
    (cache : (challengeWordSpec StmtIn U δ codec).QueryCache) : Prop :=
  ∀ key c, cache key = some c → codec.decode key.2.2 c.2 = c.1

/-- A programmed forward answer is the table's answer at the honest input of its key, and its
rate units are the units of the cached word at the key's block. -/
def ProgrammedAgrees (codec : Codec protocol U) (w : WordState StmtIn U δ codec)
    (entry : SqueezeKey StmtIn U δ protocol × CanonicalSpongeState U) : Prop :=
  (∃ input, honestSqueezeInput codec w.1.table entry.1 = some input ∧
    w.1.table.forwardLookup input = some entry.2) ∧
  ∃ c, w.2 (entry.1.stmt, entry.1.salt, entry.1.node) = some c ∧
    ∀ (i : Nat) (hi : i < SpongeSize.R U)
      (hs : entry.1.block * SpongeSize.R U + i < codec.challengeSize entry.1.node),
      entry.2[i]'(Nat.lt_trans hi (SpongeSize.R_lt_N (U := U))) =
        (answerWord c)[entry.1.block * SpongeSize.R U + i]

/-- The invariant of the word game: fresh table entries, decoded cached words, and, outside a
collision, programmed answers that agree with the cached words at exactly the forward answers
at honest squeeze inputs. -/
structure WordInvariant (codec : Codec protocol U) (w : WordState StmtIn U δ codec) : Prop where
  queriesFresh : w.1.table.QueriesFresh
  decodes : CacheDecodes codec w.2
  programmed : w.1.table.CollisionFree → ∀ entry ∈ w.1.programmed, ProgrammedAgrees codec w entry
  covered : w.1.table.CollisionFree → ∀ key input output,
    honestSqueezeInput codec w.1.table key = some input →
      w.1.table.forwardLookup input = some output → (key, output) ∈ w.1.programmed

/-- The empty simulator state and the empty word cache satisfy the invariant. -/
theorem wordInvariant_init (codec : Codec protocol U) :
    WordInvariant (δ := δ) codec (StmtIn := StmtIn) ({}, ∅) where
  queriesFresh := SpongeTable.queriesFresh_nil
  decodes := fun _ _ h => by simp at h
  programmed := fun _ _ h => by simp at h
  covered := fun _ key _ _ h => by
    simp [honestSqueezeInput, SpongeTable.hashLookup] at h

/-- Growing the cache with decoded words keeps the invariant. -/
private theorem WordInvariant.of_cache_le {codec : Codec protocol U}
    {w : WordState StmtIn U δ codec}
    (hw : WordInvariant codec w) {cache : (challengeWordSpec StmtIn U δ codec).QueryCache}
    (hle : w.2 ≤ cache) (hdec : CacheDecodes codec cache) : WordInvariant codec (w.1, cache) where
  queriesFresh := hw.queriesFresh
  decodes := hdec
  programmed hcf entry hentry := by
    obtain ⟨hinput, c, hc, hblock⟩ := hw.programmed hcf entry hentry
    exact ⟨hinput, c, hle hc, hblock⟩
  covered := hw.covered

variable [DecidableEq (ChallengeNode plainRoles protocol)] {codec : Codec protocol U}
  {sampler : QueryImpl (challengeWordSpec StmtIn U δ codec) ProbComp}

omit [SpongeSize U] [SpongeUnit U] in
/-- A cached sampler step with decoded samples keeps the cache decoded and caches its answer. -/
theorem cacheDecodes_withCaching
    (hsampler : ∀ key, ∀ v ∈ support (sampler key), codec.decode key.2.2 v.2 = v.1)
    {cache : (challengeWordSpec StmtIn U δ codec).QueryCache} (hdec : CacheDecodes codec cache)
    {key : StmtIn × Vector U δ × ChallengeNode plainRoles protocol}
    {z : (challengeWordSpec StmtIn U δ codec).Range key ×
      (challengeWordSpec StmtIn U δ codec).QueryCache}
    (hz : z ∈ support ((sampler.withCaching key).run cache)) :
    CacheDecodes codec z.2 ∧ z.2 key = some z.1 := by
  cases hc : cache key with
  | some v =>
    rw [QueryImpl.withCaching_run_some _ hc, support_pure, Set.mem_singleton_iff] at hz
    subst hz
    exact ⟨hdec, hc⟩
  | none =>
    rw [QueryImpl.withCaching_run_none _ hc, _root_.support_map] at hz
    obtain ⟨u, hu, rfl⟩ := hz
    refine ⟨fun k c hk => ?_, QueryCache.cacheQuery_self _ _ _⟩
    by_cases hkk : k = key
    · subst hkk
      rw [QueryCache.cacheQuery_self] at hk
      cases hk
      exact hsampler _ _ hu
    · rw [QueryCache.cacheQuery_of_ne _ _ hkk] at hk
      exact hdec _ _ hk

/-- **The word step.** A direct query to the cached word oracle keeps the invariant. -/
private theorem wordInvariant_word
    (hsampler : ∀ key, ∀ v ∈ support (sampler key), codec.decode key.2.2 v.2 = v.1)
    (key : StmtIn × Vector U δ × ChallengeNode plainRoles protocol)
    (w : WordState StmtIn U δ codec) (hw : WordInvariant codec w) :
    ∀ z ∈ support ((sampler.withCaching key).run w.2), WordInvariant codec (w.1, z.2) :=
  fun z hz => hw.of_cache_le (QueryImpl.withCaching_cache_le sampler key w.2 z hz)
    (cacheDecodes_withCaching hsampler hw.decodes hz).1

end Invariant

/-! ## Simulator steps -/

section Steps

variable {δ : Nat} {protocol : ProtocolSpec} [∀ n, SampleableType (Vector U n)]

/-- A block of the cached word source: the cached or freshly sampled word at the key, read at the
key's block with a fresh pad. -/
theorem challengeWordSource_block_run [DecidableEq (ChallengeNode plainRoles protocol)]
    (codec : Codec protocol U) (sampler : QueryImpl (challengeWordSpec StmtIn U δ codec) ProbComp)
    (key : SqueezeKey StmtIn U δ protocol)
    (cache : (challengeWordSpec StmtIn U δ codec).QueryCache) {γ : Type}
    (g : squeezeBlockSpec StmtIn U δ protocol key ×
      (challengeWordSpec StmtIn U δ codec).QueryCache → ProbComp γ) :
    (challengeWordSource codec sampler.withCaching (.inl key)).run cache >>= g =
      (sampler.withCaching key.wordKey).run cache >>= fun z =>
        $ᵗ (Vector U (SpongeSize.R U)) >>= fun pad =>
          g (readBlock key.block (answerWord z.1) pad, z.2) := by
  have h₂ := run_simulateQ_liftComp
    (spec' := challengeWordSpec StmtIn U δ codec) (β := Vector U (SpongeSize.R U))
    (sampler.withCaching +
      ({ toFun := fun n => StateT.lift (query (spec := unifSpec) n) } :
        QueryImpl unifSpec (StateT (challengeWordSpec StmtIn U δ codec).QueryCache ProbComp)))
    (fun _ => by rw [QueryImpl.add_apply_inr])
  simp only [challengeWordSource, challengeWordBlock, simulateQ_bind, StateT.run_bind, h₂,
    bind_assoc, bind_map_left]
  simp only [HasQuery.instOfMonadLift_query, simulateQ_query, OracleQuery.input_query,
    OracleQuery.cont_query, QueryImpl.add_apply_inl]
  simp only [StateT.run_map, bind_map_left]
  rfl

/-- A block of the cached word source grows the cache with decoded words, and its units inside
the word are the units of the cached word at the key's block. -/
private theorem challengeWordSource_block_support [DecidableEq (ChallengeNode plainRoles protocol)]
    {codec : Codec protocol U} {sampler : QueryImpl (challengeWordSpec StmtIn U δ codec) ProbComp}
    (hsampler : ∀ key, ∀ v ∈ support (sampler key), codec.decode key.2.2 v.2 = v.1)
    (key : SqueezeKey StmtIn U δ protocol)
    {cache : (challengeWordSpec StmtIn U δ codec).QueryCache} (hdec : CacheDecodes codec cache)
    {z : Vector U (SpongeSize.R U) × (challengeWordSpec StmtIn U δ codec).QueryCache}
    (hz : z ∈ support ((challengeWordSource codec sampler.withCaching (.inl key)).run cache)) :
    cache ≤ z.2 ∧ CacheDecodes codec z.2 ∧ ∃ c, z.2 (key.stmt, key.salt, key.node) = some c ∧
      ∀ (i : Nat) (hi : i < SpongeSize.R U)
        (hs : key.block * SpongeSize.R U + i < codec.challengeSize key.node),
        z.1[i] = (answerWord c)[key.block * SpongeSize.R U + i] := by
  rw [← _root_.bind_pure ((challengeWordSource codec sampler.withCaching (.inl key)).run cache),
    challengeWordSource_block_run] at hz
  obtain ⟨y, hy, hz⟩ := (mem_support_bind_iff _ _ _).mp hz
  obtain ⟨pad, -, hz⟩ := (mem_support_bind_iff _ _ _).mp hz
  have hz' : z = (readBlock key.block (answerWord y.1) pad, y.2) := by
    exact (mem_support_pure_iff (m := ProbComp) _ _).mp hz
  subst hz'
  obtain ⟨hdec', hkey⟩ := cacheDecodes_withCaching hsampler hdec hy
  refine ⟨QueryImpl.withCaching_cache_le sampler _ cache y hy, hdec', y.1, hkey,
    fun i hi hs => ?_⟩
  rw [getElem_readBlock _ _ _ _ hi]
  split_ifs with h
  · rfl
  · exact absurd hs h

/-- The support of a simulator hash step. -/
theorem simulatorWith_hash_support {τ : Type} (codec : Codec protocol U)
    (source : QueryImpl (squeezeBlockSpec StmtIn U δ protocol + unifSpec) (StateT τ ProbComp))
    (hcoins : ∀ n, source (.inr n) = StateT.lift (query (spec := unifSpec) n))
    (stmt : StmtIn) (w : SimulatorState StmtIn U δ protocol × τ)
    {z : Vector U (SpongeSize.C U) × (SimulatorState StmtIn U δ protocol × τ)}
    (hz : z ∈ support ((simulatorWith codec source (.inl stmt)).run w)) :
    (w.1.table.hashLookup stmt = some z.1 ∧ z.2 = w) ∨
      (w.1.table.hashLookup stmt = none ∧
        z.2 = ({ w.1 with table := .hash stmt z.1 :: w.1.table }, w.2)) := by
  rw [run_simulatorWith, _root_.support_map] at hz
  obtain ⟨y, hy, rfl⟩ := hz
  change y ∈ support ((simulateQ source ((simulatorHash stmt).run w.1)).run w.2) at hy
  rw [run_simulatorHash source hcoins] at hy
  rcases h : w.1.table.hashLookup stmt with _ | value <;> rw [h] at hy
  · rw [_root_.support_map] at hy
    obtain ⟨value, -, rfl⟩ := hy
    exact Or.inr ⟨rfl, rfl⟩
  · rw [support_pure, Set.mem_singleton_iff] at hy
    subst hy
    exact Or.inl ⟨rfl, rfl⟩

/-- The support of a simulator inverse step. -/
theorem simulatorWith_inverse_support {τ : Type} (codec : Codec protocol U)
    (source : QueryImpl (squeezeBlockSpec StmtIn U δ protocol + unifSpec) (StateT τ ProbComp))
    (hcoins : ∀ n, source (.inr n) = StateT.lift (query (spec := unifSpec) n))
    (output : CanonicalSpongeState U) (w : SimulatorState StmtIn U δ protocol × τ)
    {z : CanonicalSpongeState U × (SimulatorState StmtIn U δ protocol × τ)}
    (hz : z ∈ support ((simulatorWith codec source (.inr (.inr output))).run w)) :
    (w.1.table.inverseLookup output = some z.1 ∧ z.2 = w) ∨
      (w.1.table.inverseLookup output = none ∧
        z.2 = ({ w.1 with table := .inverse z.1 output :: w.1.table }, w.2)) := by
  rw [run_simulatorWith, _root_.support_map] at hz
  obtain ⟨y, hy, rfl⟩ := hz
  change y ∈ support ((simulateQ source ((simulatorInverse output).run w.1)).run w.2) at hy
  rw [run_simulatorInverse source hcoins] at hy
  rcases h : w.1.table.inverseLookup output with _ | input <;> rw [h] at hy
  · rw [_root_.support_map] at hy
    obtain ⟨input, -, rfl⟩ := hy
    exact Or.inr ⟨rfl, rfl⟩
  · rw [support_pure, Set.mem_singleton_iff] at hy
    subst hy
    exact Or.inl ⟨rfl, rfl⟩

/-- The support of a simulator forward step. -/
theorem simulatorWith_forward_support {τ : Type} (codec : Codec protocol U)
    (source : QueryImpl (squeezeBlockSpec StmtIn U δ protocol + unifSpec) (StateT τ ProbComp))
    (hcoins : ∀ n, source (.inr n) = StateT.lift (query (spec := unifSpec) n))
    (input : CanonicalSpongeState U) (w : SimulatorState StmtIn U δ protocol × τ)
    {z : CanonicalSpongeState U × (SimulatorState StmtIn U δ protocol × τ)}
    (hz : z ∈ support ((simulatorWith codec source (.inr (.inl input))).run w)) :
    (w.1.table.forwardLookup input = some z.1 ∧ z.2 = w) ∨
      (w.1.table.forwardLookup input = none ∧ freshSqueezeKey codec w.1 input = none ∧
        z.2 = ({ w.1 with table := .forward input z.1 :: w.1.table }, w.2)) ∨
      (w.1.table.forwardLookup input = none ∧ ∃ key, freshSqueezeKey codec w.1 input = some key ∧
        ∃ rate capacity, (rate, z.2.2) ∈ support ((source (.inl key)).run w.2) ∧
          z.1 = joinSpongeState rate capacity ∧
          z.2.1 = { table := .forward input z.1 :: w.1.table
                    programmed := (key, z.1) :: w.1.programmed }) := by
  rw [run_simulatorWith, _root_.support_map] at hz
  obtain ⟨y, hy, rfl⟩ := hz
  change y ∈ support ((simulateQ source ((simulatorForward codec input).run w.1)).run w.2) at hy
  rw [run_simulatorForward codec source hcoins] at hy
  rcases h : w.1.table.forwardLookup input with _ | output <;> rw [h] at hy
  · rcases hk : freshSqueezeKey codec w.1 input with _ | key <;> rw [hk] at hy
    · rw [_root_.support_map] at hy
      obtain ⟨output, -, rfl⟩ := hy
      exact Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)
    · simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hy
      obtain ⟨r, hr, capacity, -, rfl⟩ := hy
      exact Or.inr (Or.inr ⟨rfl, key, rfl, r.1, capacity, hr, rfl, rfl⟩)
  · rw [support_pure, Set.mem_singleton_iff] at hy
    subst hy
    exact Or.inl ⟨rfl, rfl⟩

end Steps

/-! ## The sponge step keeps the invariant -/

section Preservation

variable {δ : Nat} {protocol : ProtocolSpec}

omit [SpongeUnit U] [DecidableEq StmtIn] [DecidableEq U] in
/-- The rate units of a joined state are the units of its rate part. -/
private theorem getElem_joinSpongeState (rate : Vector U (SpongeSize.R U))
    (capacity : Vector U (SpongeSize.C U)) (i : Nat) (hi : i < SpongeSize.R U) :
    (joinSpongeState rate capacity)[i]'(Nat.lt_trans hi (SpongeSize.R_lt_N (U := U))) =
      rate[i] := by
  simp [joinSpongeState, Vector.getElem_append_left hi]

/-- A fresh squeeze key is the parsed key of its input. -/
theorem parseSqueezeKey_of_freshSqueezeKey {codec : Codec protocol U}
    {state : SimulatorState StmtIn U δ protocol} {input : CanonicalSpongeState U}
    {key : SqueezeKey StmtIn U δ protocol} (h : freshSqueezeKey codec state input = some key) :
    parseSqueezeKey codec state.table input = some key := by
  unfold freshSqueezeKey at h
  exact (Option.filter_eq_some_iff.mp h).1

/-- A parsed key that is not fresh has already been programmed. -/
private theorem exists_programmed_of_freshSqueezeKey_eq_none {codec : Codec protocol U}
    {state : SimulatorState StmtIn U δ protocol} {input : CanonicalSpongeState U}
    {key : SqueezeKey StmtIn U δ protocol} (h : freshSqueezeKey codec state input = none)
    (hparse : parseSqueezeKey codec state.table input = some key) :
    ∃ entry ∈ state.programmed, entry.1 = key := by
  unfold freshSqueezeKey at h
  rw [hparse] at h
  by_contra hne
  push Not at hne
  rw [Option.filter_some] at h
  split_ifs at h with hp
  simp only [Bool.not_eq_true', List.any_eq_false, decide_eq_true_eq] at hp
  exact hp (fun entry hentry => hne entry hentry)

variable {protocol : ProtocolSpec} (codec : Codec protocol U)

/-- A step that adds one entry at a fresh query keeps the invariant, given what the step adds to
the programmed list: agreement of the new programmed entries, and programming of every forward
answer added at an honest input. -/
private theorem WordInvariant.cons
    {w w' : WordState StmtIn U δ codec}
    (hw : WordInvariant codec w) {entry : SpongeTableEntry StmtIn U}
    (htable : w'.1.table = entry :: w.1.table) (hfresh : entry.QueryFreshIn w.1.table)
    (hprog : ∀ e ∈ w.1.programmed, e ∈ w'.1.programmed) (hle : w.2 ≤ w'.2)
    (hdec : CacheDecodes codec w'.2)
    (hnew : SpongeTable.CollisionFree (entry :: w.1.table) → ∀ e ∈ w'.1.programmed,
      e ∉ w.1.programmed → ProgrammedAgrees codec w' e)
    (hcov : SpongeTable.CollisionFree (entry :: w.1.table) → ∀ key input output,
      honestSqueezeInput codec w.1.table key = some input →
        entry = .forward input output → (key, output) ∈ w'.1.programmed) :
    WordInvariant codec w' where
  queriesFresh := htable ▸ ⟨hfresh, hw.queriesFresh⟩
  decodes := hdec
  programmed hcf e he := by
    rw [htable] at hcf
    by_cases hold : e ∈ w.1.programmed
    · obtain ⟨⟨input, hinput, hlookup⟩, c, hc, hblock⟩ := hw.programmed hcf.2.2 e hold
      have hfresh' : SpongeTable.QueriesFresh ([entry] ++ w.1.table) := ⟨hfresh, hw.queriesFresh⟩
      refine ⟨⟨input, ?_, ?_⟩, c, hle hc, hblock⟩
      · rw [htable]
        exact honestSqueezeInput_append _ hfresh' hcf hinput
      · rw [htable]
        exact SpongeTable.forwardLookup_append hfresh' hcf hlookup
    · exact hnew hcf e he hold
  covered hcf key input output hinput hlookup := by
    rw [htable] at hcf hinput hlookup
    rcases Codec.honestSqueezeInput_cons codec hcf hinput with hold | ⟨hcap, hinv⟩
    · rcases SpongeTable.forwardLookup_cons_eq_some hlookup with hedge | hT
      · cases entry with
        | hash _ _ => simp [SpongeTableEntry.edge?] at hedge
        | forward input' output' =>
          simp only [SpongeTableEntry.edge?, Option.some.injEq, Prod.mk.injEq] at hedge
          obtain ⟨rfl, rfl⟩ := hedge
          exact hcov hcf key _ _ hold rfl
        | inverse input' output' =>
          simp only [SpongeTableEntry.edge?, Option.some.injEq, Prod.mk.injEq] at hedge
          obtain ⟨rfl, rfl⟩ := hedge
          exact (hcf.1 (Codec.honestSqueezeInput_capacity_mem codec hcf.2.2 hold)).elim
      · exact hprog _ (hw.covered hcf.2.2 key input output hold hT)
    · exact (forwardLookup_cons_ne_of_capacity hcf hinv hcap hlookup).elim

variable [∀ n, SampleableType (Vector U n)]
  [DecidableEq (ChallengeNode plainRoles protocol)]
  {sampler : QueryImpl (challengeWordSpec StmtIn U δ codec) ProbComp}

/-- **The sponge step.** A simulator step programmed from the cached word oracle keeps the
invariant, for an aligned codec and a sampler whose words decode to its challenges. -/
theorem Codec.wordInvariant_simulatorStep
    (haligned : codec.ChallengesAligned)
    (hsampler : ∀ key, ∀ v ∈ support (sampler key), codec.decode key.2.2 v.2 = v.1)
    (q : (duplexSpongeOracle StmtIn U).Domain)
    (w : WordState StmtIn U δ codec) (hw : WordInvariant codec w) :
    ∀ z ∈ support ((simulatorWith codec
      (challengeWordSource codec sampler.withCaching) q).run w),
      WordInvariant codec z.2 := by
  intro z hz
  have hcoins : ∀ n, (challengeWordSource codec sampler.withCaching) (.inr n) =
      StateT.lift (query (spec := unifSpec) n) := fun _ => rfl
  rcases q with stmt | input | output
  · rcases simulatorWith_hash_support _ _ hcoins stmt w hz with ⟨-, h⟩ | ⟨hfresh, h⟩
    · rw [h]; exact hw
    · rw [h]
      exact hw.cons codec rfl hfresh (fun _ he => he) le_rfl hw.decodes
        (fun _ _ he hn => absurd he hn) (fun _ _ _ _ _ h => by cases h)
  · rcases simulatorWith_forward_support _ _ hcoins input w hz with ⟨-, h⟩ |
      ⟨hfresh, hkey, h⟩ | ⟨hfresh, key, hkey, rate, capacity, hrate, hout, h⟩
    · rw [h]; exact hw
    · rw [h]
      refine hw.cons codec rfl hfresh (fun _ he => he) le_rfl hw.decodes
        (fun _ _ he hn => absurd he hn) ?_
      intro hcf key x y hx he
      cases he
      have hparse := (Codec.parseSqueezeKey_eq_some_iff codec haligned hcf.2.2 input key).mpr hx
      obtain ⟨e, he, rfl⟩ := exists_programmed_of_freshSqueezeKey_eq_none hkey hparse
      obtain ⟨⟨x', hx', hlookup⟩, -⟩ := hw.programmed hcf.2.2 e he
      rw [hx, Option.some.injEq] at hx'
      subst hx'
      rw [hfresh] at hlookup
      cases hlookup
    · obtain ⟨hle, hdec, c, hc, hblock⟩ := challengeWordSource_block_support hsampler key
        hw.decodes hrate
      have hparse := parseSqueezeKey_of_freshSqueezeKey hkey
      refine hw.cons codec (entry := .forward input z.1) (by rw [h]) hfresh
        (fun e he => by rw [h]; exact .tail _ he)
        hle hdec ?_ ?_
      · intro hcf e he hn
        rw [h] at he
        rcases List.mem_cons.mp he with rfl | hold
        · have hinput := (Codec.parseSqueezeKey_eq_some_iff codec haligned hcf.2.2
            input key).mp hparse
          refine ⟨⟨input, ?_, ?_⟩, c, hc, fun i hi hs => ?_⟩
          · rw [h]
            exact honestSqueezeInput_append (newer := [.forward input z.1]) _
              ⟨hfresh, hw.queriesFresh⟩ hcf hinput
          · rw [h]
            simp [SpongeTable.forwardLookup, SpongeTableEntry.edge?]
          · rw [hout]
            exact (getElem_joinSpongeState rate capacity i hi).trans (hblock i hi hs)
        · exact absurd hold hn
      · intro hcf key' x y hx he
        cases he
        have hparse' := (Codec.parseSqueezeKey_eq_some_iff codec haligned hcf.2.2
          input key').mpr hx
        rw [hparse, Option.some.injEq] at hparse'
        subst hparse'
        rw [h]
        exact List.mem_cons_self ..
  · rcases simulatorWith_inverse_support _ _ hcoins output w hz with ⟨-, h⟩ | ⟨hfresh, h⟩
    · rw [h]; exact hw
    · rw [h]
      exact hw.cons codec rfl hfresh (fun _ he => he) le_rfl hw.decodes
        (fun _ _ he hn => absurd he hn) (fun _ _ _ _ _ h => by cases h)

end Preservation

/-! ## Replaying the sponge view against the final table -/

section Replay

variable {δ : Nat} {protocol : ProtocolSpec}

/-- A sponge table as a partial hash and forward-permutation oracle. -/
def spongeTableImpl (table : SpongeTable StmtIn U) :
    QueryImpl (duplexSpongeForwardOracle StmtIn U) Option where
  toFun
  | .inl stmt => table.hashLookup stmt
  | .inr input => table.forwardLookup input

/-- A forward-oracle program run through the simulator only adds table entries, and, when the
final table is fresh and collision free, it replays against the final table with the same
output. -/
theorem simulatorRun_replay [∀ n, SampleableType (Vector U n)] {τ : Type} (codec : Codec protocol U)
    (source : QueryImpl (squeezeBlockSpec StmtIn U δ protocol + unifSpec) (StateT τ ProbComp))
    (hcoins : ∀ n, source (.inr n) = StateT.lift (query (spec := unifSpec) n)) {α : Type}
    (oa : OracleComp (duplexSpongeForwardOracle StmtIn U) α) :
    ∀ (w : SimulatorState StmtIn U δ protocol × τ)
      (z : α × (SimulatorState StmtIn U δ protocol × τ)),
      z ∈ support ((simulateQ (simulatorWith codec source)
        (simulateQ forwardSpongeToFull oa)).run w) →
      (∃ newer, z.2.1.table = newer ++ w.1.table) ∧
        (z.2.1.table.QueriesFresh → z.2.1.table.CollisionFree →
          simulateQ (spongeTableImpl z.2.1.table) oa = some z.1) := by
  induction oa using OracleComp.inductionOn with
  | pure a =>
    intro w z hz
    simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
    subst hz
    exact ⟨⟨[], rfl⟩, fun _ _ => rfl⟩
  | query_bind q next ih =>
    intro w z hz
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.cont_query, LawfulFunctor.id_map,
      OracleQuery.input_query, StateT.run_bind] at hz
    obtain ⟨p, hp, hz⟩ := (mem_support_bind_iff _ _ _).mp hz
    obtain ⟨⟨newer, hnewer⟩, hreplay⟩ := ih p.1 p.2 z hz
    -- the step records its answer in its table, which the final table extends
    have hstep : (∃ newer', p.2.1.table = newer' ++ w.1.table) ∧
        (z.2.1.table.QueriesFresh → z.2.1.table.CollisionFree →
          spongeTableImpl z.2.1.table q = some p.1) := by
      rcases q with stmt | input
      · rw [show forwardSpongeToFull (.inl stmt) =
          query (spec := duplexSpongeOracle StmtIn U) (.inl stmt) from rfl] at hp
        simp only [HasQuery.instOfMonadLift_query, simulateQ_query, OracleQuery.input_query,
          OracleQuery.cont_query, LawfulFunctor.id_map] at hp
        have hrecord : p.2.1.table.hashLookup stmt = some p.1 ∧
            ∃ newer', p.2.1.table = newer' ++ w.1.table := by
          rcases simulatorWith_hash_support codec source hcoins stmt w hp with
            ⟨h, he⟩ | ⟨-, he⟩
          · rw [he]; exact ⟨h, [], rfl⟩
          · rw [he]
            exact ⟨by simp [SpongeTable.hashLookup], [_], rfl⟩
        refine ⟨hrecord.2, fun hfresh hcf => ?_⟩
        rw [hnewer] at hfresh hcf ⊢
        exact SpongeTable.hashLookup_append hfresh hrecord.1
      · rw [show forwardSpongeToFull (.inr input) =
          query (spec := duplexSpongeOracle StmtIn U) (.inr (.inl input)) from rfl] at hp
        simp only [HasQuery.instOfMonadLift_query, simulateQ_query, OracleQuery.input_query,
          OracleQuery.cont_query, LawfulFunctor.id_map] at hp
        have hrecord : p.2.1.table.forwardLookup input = some p.1 ∧
            ∃ newer', p.2.1.table = newer' ++ w.1.table := by
          rcases simulatorWith_forward_support codec source hcoins input w hp with
            ⟨h, he⟩ | ⟨-, -, he⟩ | ⟨-, key, -, rate, capacity, -, -, he⟩
          · rw [he]; exact ⟨h, [], rfl⟩
          · rw [he]
            exact ⟨by simp [SpongeTable.forwardLookup, SpongeTableEntry.edge?], [_], rfl⟩
          · rw [he]
            exact ⟨by simp [SpongeTable.forwardLookup, SpongeTableEntry.edge?], [_], rfl⟩
        refine ⟨hrecord.2, fun hfresh hcf => ?_⟩
        rw [hnewer] at hfresh hcf ⊢
        exact SpongeTable.forwardLookup_append hfresh hcf hrecord.1
    obtain ⟨⟨newer', hnewer'⟩, hanswer⟩ := hstep
    refine ⟨⟨newer ++ newer', by rw [hnewer, hnewer', List.append_assoc]⟩, fun hfresh hcf => ?_⟩
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.cont_query, LawfulFunctor.id_map,
      OracleQuery.input_query, hanswer hfresh hcf, Option.bind_eq_bind, Option.bind_some]
    exact hreplay hfresh hcf

omit [DecidableEq StmtIn] in
/-- A unit squeezed `i` positions after the squeeze cursor is read from the state after
`(cursor + i) / R` further table calls, at position `(cursor + i) % R`. -/
private theorem simulateQ_squeeze_getElem (table : SpongeTable StmtIn U) :
    ∀ (len : Nat) (sponge : CanonicalDuplexSponge U) {encoded : Vector U len}
      {next : CanonicalDuplexSponge U},
      simulateQ table.partialPermutation (sponge.squeeze len) = some (encoded, next) →
        ∀ (i : Nat) (hi : i < len),
          (iterateLookup table ((sponge.squeezePos + i) / SpongeSize.R U) sponge.state).map
            (fun state : CanonicalSpongeState U =>
              state[(sponge.squeezePos + i) % SpongeSize.R U]'(Nat.lt_trans
              (Nat.mod_lt _ (SpongeSize.R_pos U)) (SpongeSize.R_lt_N (U := U)))) =
            some encoded[i]
  | 0, _, _, _, _, i, hi => absurd hi (Nat.not_lt_zero i)
  | len + 1, sponge, encoded, next, h, i, hi => by
    rw [DuplexSponge.squeeze.eq_2] at h
    simp only [DuplexSponge.squeezeOne, LawfulMonad.pure_bind] at h
    have hR := SpongeSize.R_pos U
    split_ifs at h with hpos
    · simp only [bind_assoc, LawfulMonad.pure_bind, simulateQ_bind, simulateQ_HasQuery_query,
        simulateQ_pure, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
      obtain ⟨y, hy, ⟨restVec, final⟩, hrec, hfin⟩ := h
      cases hfin
      change table.forwardLookup sponge.state = some y at hy
      have hone : ((0 + 1 : Fin (SpongeSize.R U + 1)) : ℕ) = 1 := by
        rw [Fin.val_add_one_of_lt (by simp [Fin.lt_def])]; rfl
      have ih := simulateQ_squeeze_getElem table len _ hrec
      simp only [hone] at ih
      rw [hpos]
      cases i with
      | zero =>
        simp [Nat.div_self hR, iterateLookup, hy]
        rfl
      | succ i =>
        have hdiv : (SpongeSize.R U + (i + 1)) / SpongeSize.R U = (1 + i) / SpongeSize.R U + 1 := by
          rw [Nat.add_comm (SpongeSize.R U), Nat.add_div_right _ hR, Nat.add_comm i 1]
        have hmod : (SpongeSize.R U + (i + 1)) % SpongeSize.R U = (1 + i) % SpongeSize.R U := by
          rw [Nat.add_mod_left, Nat.add_comm i 1]
        simp only [hdiv, hmod, iterateLookup_succ', hy, Option.bind_some]
        rw [ih i (by omega), Vector.getElem_insertIdx_of_gt (by omega) (by omega)]
        rfl
    · simp only [LawfulMonad.pure_bind, simulateQ_bind, simulateQ_pure,
        Option.bind_eq_bind, Option.bind_eq_some_iff] at h
      obtain ⟨⟨restVec, final⟩, hrec, hfin⟩ := h
      cases hfin
      have hlt : sponge.squeezePos < Fin.last _ := by
        rw [Fin.lt_def]; have := sponge.squeezePos.is_le; simp; omega
      have ih := simulateQ_squeeze_getElem table len _ hrec
      simp only [Fin.val_add_one_of_lt hlt] at ih
      have hp : (sponge.squeezePos : ℕ) < SpongeSize.R U := by
        have := sponge.squeezePos.is_le; omega
      cases i with
      | zero =>
        simp [Nat.div_eq_of_lt hp, Nat.mod_eq_of_lt hp, iterateLookup]
        rfl
      | succ i =>
        rw [show (sponge.squeezePos : ℕ) + (i + 1) = sponge.squeezePos + 1 + i by omega,
          ih i (by omega), Vector.getElem_insertIdx_of_gt (by omega) (by omega)]
        rfl

omit [DecidableEq StmtIn] [DecidableEq U] in
/-- Two successive successful runs compose into a run of the concatenated operations. -/
theorem runSpongeOps_append_of_eq_some {impl : PartialSpongePermutation U}
    {sponge mid final : CanonicalDuplexSponge U} {first second : List (SpongeOp U)}
    {made₁ made₂ : List (CanonicalSpongeState U)}
    (h₁ : runSpongeOps impl sponge first = some (made₁, mid))
    (h₂ : runSpongeOps impl mid second = some (made₂, final)) :
    runSpongeOps impl sponge (first ++ second) = some (made₂ ++ made₁, final) := by
  simp [runSpongeOps_append, h₁, h₂]

omit [DecidableEq StmtIn] [DecidableEq U] in
/-- The sponge runner completes a path with the challenges of `draw` when, at every challenge
node, `draw` returns the decoding of the units squeezed after the node's operations. -/
private theorem completeSponge_completeWith (impl : PartialSpongePermutation U) :
    ∀ {protocol : ProtocolSpec} (codec : Codec protocol U)
      (path : Path protocol) (sponge : CanonicalDuplexSponge U)
      {view : TranscriptAt plainRoles protocol path} {final : CanonicalDuplexSponge U}
      (draw : (q : ChallengeNode plainRoles protocol) →
        Option (challengeSpec plainRoles protocol q)),
      (∀ node made reached, runSpongeOps impl sponge (Codec.opsToChallenge codec node) =
          some (made, reached) → ∀ encoded next,
          simulateQ impl (reached.squeeze (codec.challengeSize node)) = some (encoded, next) →
          draw node = some (codec.decode node encoded)) →
      simulateQ impl (completeSponge protocol codec path sponge) = some (view, final) →
      completeWith protocol path draw = some view
  | .pure _, _, ⟨⟩, _, ⟨⟨⟩, _⟩, _, _, _, _ => rfl
  | .liftBind (.message X) rest, codec, ⟨message, path⟩, sponge, _, _, draw, hdraw, h => by
    change simulateQ impl (sponge.absorb (codec.encode ⟨.inl (), rfl⟩ message).toList >>= fun mid =>
      completeSponge (rest message) (codec.child message) path mid >>= fun r =>
        pure (TranscriptAt.prepend (a := .message X) (rest := rest) message r.1, r.2)) = _ at h
    rw [simulateQ_bind] at h
    obtain ⟨mid, hmid, h⟩ := Option.bind_eq_some_iff.mp h
    rw [simulateQ_bind] at h
    obtain ⟨⟨view', final'⟩, hrec, hfin⟩ := Option.bind_eq_some_iff.mp h
    rw [simulateQ_pure] at hfin
    cases hfin
    rw [simulateQ_absorb] at hmid
    obtain ⟨⟨written, mid'⟩, hwrite, hmid'⟩ := Option.map_eq_some_iff.mp hmid
    cases hmid'
    have hview := completeSponge_completeWith impl (codec.child message) path mid'
      (childDraw plainRoles (.message X) rest draw message)
      (fun node made reached hrun encoded nxt hsq =>
        hdraw (ChallengeNode.child message node) _ reached
          (runSpongeOps_append_of_eq_some hwrite hrun) encoded nxt hsq) hrec
    exact congrArg (fun o => TranscriptAt.prepend (a := .message X) (rest := rest) message <$> o)
      hview
  | .liftBind (.challenge C) rest, codec, ⟨⟨⟩, path⟩, sponge, _, _, draw, hdraw, h => by
    change simulateQ impl (sponge.squeeze (codec.challengeSize ⟨.inl (), rfl⟩) >>= fun r =>
      completeSponge (rest ()) (codec.child ()) path r.2 >>= fun t =>
        pure (f := OracleComp _)
          (α := TranscriptAt plainRoles (.liftBind (.challenge C) rest) ⟨⟨⟩, path⟩ ×
            CanonicalDuplexSponge U)
          (TranscriptAt.prepend (a := .challenge C) (rest := rest)
            (codec.decode ⟨.inl (), rfl⟩ r.1) t.1, t.2)) = _ at h
    rw [simulateQ_bind] at h
    obtain ⟨⟨encoded, mid⟩, hsq, h⟩ := Option.bind_eq_some_iff.mp h
    rw [simulateQ_bind] at h
    obtain ⟨⟨view', final'⟩, hrec, hfin⟩ := Option.bind_eq_some_iff.mp h
    rw [simulateQ_pure] at hfin
    cases hfin
    have hroot := hdraw ⟨.inl (), rfl⟩ [] sponge rfl encoded mid hsq
    have hreads := simulateQ_squeeze impl sponge (codec.challengeSize ⟨.inl (), rfl⟩)
    rw [hsq] at hreads
    obtain ⟨⟨readMade, mid'⟩, hreadRun, hmid⟩ := Option.map_eq_some_iff.mp hreads.symm
    cases hmid
    have hview := completeSponge_completeWith impl (codec.child ()) path mid
      (childDraw plainRoles (.challenge C) rest draw ())
      (fun node made reached hrun encoded' nxt hsq' =>
        hdraw (ChallengeNode.child (roles := plainRoles) (a := PlainPos.challenge C)
          (next := rest) (b := ()) node) _ reached
          (runSpongeOps_append_of_eq_some hreadRun hrun) encoded' nxt hsq') hrec
    change rootDraw plainRoles (.challenge C) rest draw rfl >>= _ = _
    rw [show rootDraw plainRoles (.challenge C) rest draw rfl =
      some (codec.decode ⟨.inl (), rfl⟩ encoded) from hroot]
    exact congrArg (fun o => TranscriptAt.prepend (a := .challenge C) (rest := rest)
      (codec.decode ⟨.inl (), rfl⟩ encoded) <$> o) hview

/-- A replay of the verifier's sponge run against a table starts from the statement's hash answer,
absorbs the salt, then completes the path through the table's forward answers. -/
theorem simulateQ_completeFromStart_eq_some {δ : Nat} (table : SpongeTable StmtIn U)
    (protocol : ProtocolSpec) (codec : Codec protocol U) (stmt : StmtIn) (salt : Vector U δ)
    (path : Path protocol) {view : TranscriptAt plainRoles protocol path}
    {final : CanonicalDuplexSponge U}
    (h : simulateQ (spongeTableImpl table) (completeFromStart protocol codec stmt salt path) =
      some (view, final)) :
    ∃ capacity made sponge, table.hashLookup stmt = some capacity ∧
      runSpongeOps table.partialPermutation (startSponge capacity) (salt.toList.map .write) =
        some (made, sponge) ∧
      simulateQ table.partialPermutation (completeSponge protocol codec path sponge) =
        some (view, final) := by
  rw [completeFromStart, simulateQ_bind] at h
  obtain ⟨start, hstart, h⟩ := Option.bind_eq_some_iff.mp h
  rw [simulateQ_bind] at h
  obtain ⟨sponge, hsponge, h⟩ := Option.bind_eq_some_iff.mp h
  rw [← liftComp_eq_liftM, QueryImpl.simulateQ_liftComp_left_eq_of_apply _
    ⟨fun stmt => table.hashLookup stmt⟩ (fun _ => rfl)] at hstart
  rw [← liftComp_eq_liftM, QueryImpl.simulateQ_liftComp_right_eq_of_apply _
    table.partialPermutation (fun _ => rfl)] at hsponge h
  simp only [DuplexSponge.start, simulateQ_bind, simulateQ_pure] at hstart
  obtain ⟨capacity, hcap, hstart⟩ := Option.bind_eq_some_iff.mp hstart
  cases hstart
  rw [simulateQ_absorb] at hsponge
  obtain ⟨⟨made, sponge'⟩, hrun, rfl⟩ := Option.map_eq_some_iff.mp hsponge
  exact ⟨capacity, made, _, by simpa using hcap, hrun, h⟩

/-- At an honest squeeze input, the in-range rate units of its answer agree with the cached
word of the verifier message. -/
def CacheRatesAgree {δ : Nat} {protocol : ProtocolSpec} (codec : Codec protocol U)
    (table : SpongeTable StmtIn U)
    (cache : (challengeWordSpec StmtIn U δ codec).QueryCache) : Prop :=
  ∀ (key : SqueezeKey StmtIn U δ protocol) input output,
    honestSqueezeInput codec table key = some input →
    table.forwardLookup input = some output →
    ∃ reply, cache key.wordKey = some reply ∧
      ∀ (i : Nat) (hi : i < SpongeSize.R U)
        (hs : key.block * SpongeSize.R U + i < codec.challengeSize key.node),
        output[i]'(Nat.lt_trans hi (SpongeSize.R_lt_N (U := U))) =
          (answerWord reply)[key.block * SpongeSize.R U + i]

/-- Under rate agreement, a replayed nonempty squeeze gives exactly the cached word. -/
theorem Codec.cached_word_of_squeeze_of_rates {δ : Nat} {protocol : ProtocolSpec}
    (codec : Codec protocol U) (haligned : codec.ChallengesAligned)
    {table : SpongeTable StmtIn U} {cache : (challengeWordSpec StmtIn U δ codec).QueryCache}
    (hrates : CacheRatesAgree codec table cache)
    {stmt : StmtIn} {salt : Vector U δ} {capacity : Vector U (SpongeSize.C U)}
    {made₀ : List (CanonicalSpongeState U)} {sponge : CanonicalDuplexSponge U}
    (hcap : table.hashLookup stmt = some capacity)
    (hsalt : runSpongeOps table.partialPermutation (startSponge capacity)
      (salt.toList.map .write) = some (made₀, sponge))
    (node : ChallengeNode plainRoles protocol) {made : List (CanonicalSpongeState U)}
    {reached : CanonicalDuplexSponge U}
    (hops : runSpongeOps table.partialPermutation sponge
      (Codec.opsToChallenge codec node) = some (made, reached))
    {encoded : Vector U (codec.challengeSize node)} {next : CanonicalDuplexSponge U}
    (hsq : simulateQ table.partialPermutation (reached.squeeze (codec.challengeSize node)) =
      some (encoded, next))
    (hpos : 0 < codec.challengeSize node) :
    ∃ c, cache (stmt, salt, node) = some c ∧ answerWord c = encoded := by
  have hlast : reached.squeezePos = Fin.last _ :=
    Codec.runSpongeOps_opsToChallenge_squeezePos table.partialPermutation codec true node
      haligned (fun _ => runSpongeOps_write_squeezePos _ _ hsalt (Or.inr rfl)) hops
  have hunit : ∀ i (hi : i < codec.challengeSize node),
      ∃ c, cache (stmt, salt, node) = some c ∧ encoded[i] = (answerWord c)[i] := by
    intro i hi
    have hget := simulateQ_squeeze_getElem table _ reached hsq i hi
    obtain ⟨out, hout, hval⟩ := Option.map_eq_some_iff.mp hget
    simp only [hlast, Fin.val_last, Nat.add_mod_left] at hout hval
    rw [show (SpongeSize.R U + i) / SpongeSize.R U = i / SpongeSize.R U + 1 by
      rw [Nat.add_comm, Nat.add_div_right _ (SpongeSize.R_pos U)]] at hout
    change (iterateLookup table (i / SpongeSize.R U) reached.state).bind table.forwardLookup =
      some out at hout
    obtain ⟨input, hin, hfwd⟩ := Option.bind_eq_some_iff.mp hout
    obtain ⟨⟨calls, final⟩, hperm, hstate⟩ := Option.map_eq_some_iff.mp
      ((runSpongeOps_permute table (i / SpongeSize.R U) reached).trans hin)
    let key : SqueezeKey StmtIn U δ protocol := ⟨stmt, salt, node, i / SpongeSize.R U⟩
    have hblock : i / SpongeSize.R U * SpongeSize.R U < codec.challengeSize node :=
      lt_of_le_of_lt (Nat.div_mul_le_self i _) hi
    have hhonest : honestSqueezeInput codec table key = some input :=
      (Codec.honestSqueezeInput_eq_some_iff codec table key input).mpr
        ⟨hblock, capacity, _, final, hcap,
          runSpongeOps_append_of_eq_some (runSpongeOps_append_of_eq_some hsalt hops) hperm,
          hstate⟩
    obtain ⟨c, hc, hagree⟩ := hrates key input out hhonest hfwd
    have hidx : i / SpongeSize.R U * SpongeSize.R U + i % SpongeSize.R U = i := by
      rw [Nat.mul_comm]; exact Nat.div_add_mod i _
    refine ⟨c, hc, ?_⟩
    rw [← hval, hagree (i % SpongeSize.R U) (Nat.mod_lt _ (SpongeSize.R_pos U))
      (by rw [hidx]; exact hi)]
    simp only [key, SqueezeKey.wordKey, hidx]
  obtain ⟨c, hc, -⟩ := hunit 0 hpos
  refine ⟨c, hc, Vector.ext fun i hi => ?_⟩
  obtain ⟨c', hc', heq⟩ := hunit i hi
  rw [hc] at hc'
  cases hc'
  exact heq.symm

/-- Static wrapper forwarding to `Codec.cached_word_of_squeeze_of_rates`. -/
theorem cached_word_of_squeeze_of_rates {δ : Nat} (schedule : StaticProtocol)
    (sc : StaticCodec U schedule) (haligned : sc.ChallengesAligned)
    {table : SpongeTable StmtIn U}
    {cache : (challengeWordSpec StmtIn U δ (StaticCodec.toCodec schedule sc)).QueryCache}
    (hrates : CacheRatesAgree (StaticCodec.toCodec schedule sc) table cache)
    {stmt : StmtIn} {salt : Vector U δ} {capacity : Vector U (SpongeSize.C U)}
    {made₀ : List (CanonicalSpongeState U)} {sponge : CanonicalDuplexSponge U}
    (hcap : table.hashLookup stmt = some capacity)
    (hsalt : runSpongeOps table.partialPermutation (startSponge capacity)
      (salt.toList.map .write) = some (made₀, sponge))
    (node : ChallengeNode plainRoles schedule.toProtocol) {made : List (CanonicalSpongeState U)}
    {reached : CanonicalDuplexSponge U}
    (hops : runSpongeOps table.partialPermutation sponge
      (StaticCodec.opsToChallenge schedule sc node) = some (made, reached))
    {encoded : Vector U ((StaticCodec.toCodec schedule sc).challengeSize node)}
    {next : CanonicalDuplexSponge U}
    (hsq : simulateQ table.partialPermutation
      (reached.squeeze ((StaticCodec.toCodec schedule sc).challengeSize node)) =
        some (encoded, next))
    (hpos : 0 < (StaticCodec.toCodec schedule sc).challengeSize node) :
    ∃ c, cache (stmt, salt, node) = some c ∧ answerWord c = encoded := by
  have hops' : runSpongeOps table.partialPermutation sponge
      (Codec.opsToChallenge (StaticCodec.toCodec schedule sc) node) = some (made, reached) := by
    have hopsEq : ∀ (s : StaticProtocol) (c : StaticCodec U s)
        (n : ChallengeNode plainRoles s.toProtocol),
        StaticCodec.opsToChallenge s c n = Codec.opsToChallenge (StaticCodec.toCodec s c) n := by
      intro s c n
      induction s with
      | done => exact n.val.elim
      | message _ tail ih =>
        cases c with
        | message _ _ _ _ _ next =>
          rcases n with ⟨⟨⟩ | ⟨m, n'⟩, h⟩
          · exact nomatch h
          · exact congrArg (_ ++ ·) (ih next ⟨n', h⟩)
      | challenge _ tail ih =>
        cases c with
        | challenge _ _ _ next =>
          rcases n with ⟨⟨⟩ | ⟨⟨⟩, n'⟩, h⟩
          · rfl
          · exact congrArg (_ ++ ·) (ih next ⟨n', h⟩)
    rwa [← hopsEq schedule sc node]
  exact Codec.cached_word_of_squeeze_of_rates (StaticCodec.toCodec schedule sc)
    (StaticCodec.toCodec_challengesAligned haligned) hrates hcap hsalt node hops' hsq hpos

/-- An aligned, nonempty verifier-message path replayed against the sponge table has the same
view as completing the path from the cached verifier messages, when their words satisfy the
rate-agreement invariant. -/
theorem Codec.completeWith_of_cacheRatesAgree {δ : Nat} {protocol : ProtocolSpec}
    (codec : Codec protocol U) (haligned : codec.ChallengesAligned)
    (hpos : ∀ node, 0 < codec.challengeSize node) (table : SpongeTable StmtIn U)
    (cache : (challengeWordSpec StmtIn U δ codec).QueryCache)
    (hrates : CacheRatesAgree codec table cache) (hdecode : CacheDecodes codec cache)
    (stmt : StmtIn) (salt : Vector U δ) (path : Path protocol)
    {view : TranscriptAt plainRoles protocol path} {final : CanonicalDuplexSponge U}
    (h : simulateQ (spongeTableImpl table) (completeFromStart protocol codec stmt salt path) =
      some (view, final)) :
    completeWith protocol path (fun node => (cache (stmt, salt, node)).map Prod.fst) =
      some view := by
  obtain ⟨capacity, _, sponge, hcap, hsalt, hcomplete⟩ :=
    simulateQ_completeFromStart_eq_some table _ _ stmt salt path h
  apply completeSponge_completeWith table.partialPermutation codec path sponge _ ?_ hcomplete
  intro node made reached hops encoded next hsq
  obtain ⟨reply, hreply, hword⟩ := Codec.cached_word_of_squeeze_of_rates codec haligned
    hrates hcap hsalt node hops hsq (hpos node)
  rw [hreply]
  change some reply.1 = some (codec.decode node encoded)
  exact congrArg some ((hdecode _ reply hreply).symm.trans (congrArg (codec.decode node) hword))

/-- Static wrapper forwarding to `Codec.completeWith_of_cacheRatesAgree`. -/
theorem completeWith_of_cacheRatesAgree {δ : Nat} (schedule : StaticProtocol)
    (sc : StaticCodec U schedule) (haligned : sc.ChallengesAligned)
    (hpos : ∀ node, 0 < (StaticCodec.toCodec schedule sc).challengeSize node)
    (table : SpongeTable StmtIn U)
    (cache : (challengeWordSpec StmtIn U δ (StaticCodec.toCodec schedule sc)).QueryCache)
    (hrates : CacheRatesAgree (StaticCodec.toCodec schedule sc) table cache)
    (hdecode : CacheDecodes (StaticCodec.toCodec schedule sc) cache)
    (stmt : StmtIn) (salt : Vector U δ) (path : Path schedule.toProtocol)
    {view : TranscriptAt plainRoles schedule.toProtocol path} {final : CanonicalDuplexSponge U}
    (h : simulateQ (spongeTableImpl table)
      (completeFromStart schedule.toProtocol (StaticCodec.toCodec schedule sc) stmt salt path) =
        some (view, final)) :
    completeWith schedule.toProtocol path (fun node => (cache (stmt, salt, node)).map Prod.fst) =
      some view :=
  Codec.completeWith_of_cacheRatesAgree (StaticCodec.toCodec schedule sc)
    (StaticCodec.toCodec_challengesAligned haligned) hpos table cache hrates hdecode stmt salt
    path h

omit [SpongeSize U] [SpongeUnit U] [DecidableEq StmtIn] [DecidableEq U] in
/-- A word view replayed from a cache completes the path with the cached challenges of the
proof's salt. -/
theorem completeWith_of_wordViewProgram {δ : Nat} {protocol : ProtocolSpec}
    (codec : Codec protocol U)
    (stmt : StmtIn) (proof : Proof U δ protocol)
    {cache : (challengeWordSpec StmtIn U δ codec).QueryCache}
    {view : TranscriptAt plainRoles protocol proof.2}
    (h : simulateQ cache.toPartialImpl (wordViewProgram codec stmt proof) = some view) :
    completeWith protocol proof.2 (fun q => (cache (stmt, proof.1, q)).map Prod.fst) =
      some view := by
  rw [wordViewProgram, simulateQ_map, ← QueryImpl.simulateQ_compose, complete,
    simulateQ_completeWith] at h
  obtain ⟨salted, hsalted, rfl⟩ := Option.map_eq_some_iff.mp h
  change TranscriptAt.prepend (a := .message (Vector U δ)) (rest := fun _ => protocol) proof.1 <$>
    completeWith protocol proof.2 _ = some salted at hsalted
  obtain ⟨tail, htail, rfl⟩ := Option.map_eq_some_iff.mp hsalted
  refine Eq.trans ?_ htail
  congr 1
  funext q
  simp only [childDraw, keyByStatement, QueryImpl.compose_apply, ChallengeNode.child,
    Function.Embedding.coeFn_mk, saltedKeyRoute, HasQuery.instOfMonadLift_query, simulateQ_query,
    OracleQuery.input_query, OracleQuery.cont_query, LawfulFunctor.id_map]
  refine Eq.trans ?_ (simulateQ_map cache.toPartialImpl _ _).symm
  exact congrArg (Option.map Prod.fst) (simulateQ_spec_query cache.toPartialImpl _).symm

/-- Replaying an aligned verifier path gives the same view as reading its completed word cache.
Rate agreement fixes each nonempty word. Empty words have a unique encoding, and the completed
cache supplies their decoding. -/
theorem Codec.verifierView_eq_of_cacheRatesAgree {δ : Nat} {protocol : ProtocolSpec}
    (codec : Codec protocol U) (haligned : codec.ChallengesAligned)
    {table : SpongeTable StmtIn U}
    {cache completed : (challengeWordSpec StmtIn U δ codec).QueryCache}
    (hrates : CacheRatesAgree codec table cache)
    (hle : cache ≤ completed) (hdec : CacheDecodes codec completed)
    (stmt : StmtIn) (proof : Proof U δ protocol)
    {vD vW : TranscriptAt plainRoles protocol proof.2} {final : CanonicalDuplexSponge U}
    (hD : simulateQ (spongeTableImpl table)
      (completeFromStart protocol codec stmt proof.1 proof.2) = some (vD, final))
    (hW : simulateQ completed.toPartialImpl (wordViewProgram codec stmt proof) = some vW) :
    vD = vW := by
  obtain ⟨capacity, _, sponge, hcap, hsalt, hcomplete⟩ :=
    simulateQ_completeFromStart_eq_some table _ _ stmt proof.1 proof.2 hD
  have hwordRun := completeWith_of_wordViewProgram _ stmt proof hW
  let draw : (q : ChallengeNode plainRoles protocol) →
      Option (challengeSpec plainRoles protocol q) := fun q =>
    some (match completed (stmt, proof.1, q) with
      | some c => c.1
      | none => codec.decode q (Vector.replicate _ 0))
  have hsponge := completeSponge_completeWith table.partialPermutation codec proof.2
    sponge draw (fun node made reached hops encoded next hsq => by
      by_cases hpos : 0 < codec.challengeSize node
      · obtain ⟨c, hc, hword⟩ :=
          Codec.cached_word_of_squeeze_of_rates codec haligned hrates hcap hsalt node hops hsq hpos
        have hc' := hle hc
        simp only [draw, hc']
        rw [← hdec _ c hc', ← hword]
        rfl
      · have hzero : ∀ other : Vector U (codec.challengeSize node), other = encoded :=
          fun other => Vector.ext fun i hi => absurd hi (by omega)
        simp only [draw]
        cases hc : completed (stmt, proof.1, node) with
        | some c =>
          exact congrArg some ((hdec _ c hc).symm.trans
            (congrArg (codec.decode node) (hzero (answerWord c))))
        | none => rw [hzero (Vector.replicate _ 0)]; rfl) hcomplete
  have hword : completeWith protocol proof.2 draw = some vW :=
    (completeWith_eq_some_iff _ _ _ _).mpr fun e he => by
      obtain ⟨c, hc, he'⟩ := Option.map_eq_some_iff.mp
        ((completeWith_eq_some_iff _ _ _ _).mp hwordRun e he)
      simp only [draw, hc, he']
  exact Option.some.inj (hsponge.symm.trans hword)

/-- Static wrapper forwarding to `Codec.verifierView_eq_of_cacheRatesAgree`. -/
theorem verifierView_eq_of_cacheRatesAgree {δ : Nat} (schedule : StaticProtocol)
    (sc : StaticCodec U schedule) (haligned : sc.ChallengesAligned)
    {table : SpongeTable StmtIn U}
    {cache completed : (challengeWordSpec StmtIn U δ (StaticCodec.toCodec schedule sc)).QueryCache}
    (hrates : CacheRatesAgree (StaticCodec.toCodec schedule sc) table cache)
    (hle : cache ≤ completed) (hdec : CacheDecodes (StaticCodec.toCodec schedule sc) completed)
    (stmt : StmtIn) (proof : Proof U δ schedule.toProtocol)
    {vD vW : TranscriptAt plainRoles schedule.toProtocol proof.2} {final : CanonicalDuplexSponge U}
    (hD : simulateQ (spongeTableImpl table)
      (completeFromStart schedule.toProtocol (StaticCodec.toCodec schedule sc)
        stmt proof.1 proof.2) = some (vD, final))
    (hW : simulateQ completed.toPartialImpl
      (wordViewProgram (StaticCodec.toCodec schedule sc) stmt proof) = some vW) :
    vD = vW :=
  Codec.verifierView_eq_of_cacheRatesAgree (StaticCodec.toCodec schedule sc)
    (StaticCodec.toCodec_challengesAligned haligned) hrates hle hdec stmt proof hD hW

end Replay

/-! ## The coupling and the replacement bound -/

section Coupling

/-- **The deterministic coupling.** From a state satisfying the word invariant, the sponge view
and the word view agree whenever the final table is collision free, for an aligned codec and a
sampler whose words decode to its challenges. -/
theorem Codec.spongeView_eq_wordView {ι : Type} {ambient : OracleSpec ι} {δ : Nat}
    [∀ n, SampleableType (Vector U n)] {protocol : ProtocolSpec} (codec : Codec protocol U)
    [DecidableEq (ChallengeNode plainRoles protocol)] (haligned : codec.ChallengesAligned)
    (world : StatefulOracle unifSpec ambient)
    (sampler : QueryImpl (challengeWordSpec StmtIn U δ codec) ProbComp)
    (hsampler : ∀ key, ∀ v ∈ support (sampler key), codec.decode key.2.2 v.2 = v.1)
    (s : world.State × WordState StmtIn U δ codec) (stmt : StmtIn) (proof : Proof U δ protocol)
    (hs : WordInvariant codec s.2) :
    ∀ z ∈ support ((simulateQ (wordGameImpl codec world.impl sampler)
        (do
          let vD ← spongeView codec stmt proof
          let vW ← wordView codec stmt proof
          pure (vD, vW))).run s),
      z.2.2.1.table.CollisionFree → z.1.1 = z.1.2 := by
  intro z hz hcf
  simp only [simulateQ_bind, simulateQ_pure, StateT.run_bind, StateT.run_pure,
    mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hz
  obtain ⟨y, hy, y', hy', rfl⟩ := hz
  rw [spongeView, run_liftSponge, _root_.support_map] at hy
  obtain ⟨r, hr, rfl⟩ := hy
  rw [wordView, run_liftWord, _root_.support_map] at hy'
  obtain ⟨r', hr', rfl⟩ := hy'
  rw [simulateQ_map, StateT.run_map, _root_.support_map] at hr
  obtain ⟨⟨⟨vD, final⟩, w⟩, hp, rfl⟩ := hr
  dsimp only at hcf hr' ⊢
  have hinv : WordInvariant codec w :=
    simulateQ_run_preservesInv _ _
      (fun q w hw z hz => Codec.wordInvariant_simulatorStep codec haligned hsampler q w hw z hz)
      _ s.2 hs _ hp
  have hreplay := (simulatorRun_replay codec _ (fun _ => rfl) _ s.2 _ hp).2 hinv.queriesFresh hcf
  have hle : w.2 ≤ r'.2 := cacheGrows_simulateQ (get := id) sampler.withCaching
    (fun key => cacheGrows_withCaching key) _ w.2 r' hr'
  have hdec : CacheDecodes codec r'.2 :=
    simulateQ_run_preservesInv sampler.withCaching (CacheDecodes codec)
      (fun _ _ hc _ hz => (cacheDecodes_withCaching hsampler hc hz).1) _ w.2 hinv.decodes r' hr'
  refine Codec.verifierView_eq_of_cacheRatesAgree codec haligned ?_ hle hdec stmt proof hreplay
    (QueryImpl.simulateQ_toPartialImpl_snd_of_mem_support_run_simulateQ_withCaching sampler _ hr')
  intro key input output hinput hout
  exact (hinv.programmed hcf _ (hinv.covered hcf key input output hinput hout)).2

/-- Static wrapper forwarding to `Codec.spongeView_eq_wordView`. -/
theorem spongeView_eq_wordView {ι : Type} {ambient : OracleSpec ι} {δ : Nat}
    [∀ n, SampleableType (Vector U n)] (schedule : StaticProtocol) (sc : StaticCodec U schedule)
    [DecidableEq (ChallengeNode plainRoles schedule.toProtocol)]
    (haligned : sc.ChallengesAligned) (world : StatefulOracle unifSpec ambient)
    (sampler : QueryImpl (challengeWordSpec StmtIn U δ (StaticCodec.toCodec schedule sc)) ProbComp)
    (hsampler : ∀ key, ∀ v ∈ support (sampler key),
      (StaticCodec.toCodec schedule sc).decode key.2.2 v.2 = v.1)
    (s : world.State × WordState StmtIn U δ (StaticCodec.toCodec schedule sc)) (stmt : StmtIn)
    (proof : Proof U δ schedule.toProtocol)
    (hs : WordInvariant (StaticCodec.toCodec schedule sc) s.2) :
    ∀ z ∈ support ((simulateQ (wordGameImpl (StaticCodec.toCodec schedule sc) world.impl sampler)
        (do
          let vD ← spongeView (StaticCodec.toCodec schedule sc) stmt proof
          let vW ← wordView (StaticCodec.toCodec schedule sc) stmt proof
          pure (vD, vW))).run s),
      z.2.2.1.table.CollisionFree → z.1.1 = z.1.2 :=
  Codec.spongeView_eq_wordView (StaticCodec.toCodec schedule sc)
    (StaticCodec.toCodec_challengesAligned haligned) world sampler hsampler s stmt proof hs

omit [SpongeSize U] [SpongeUnit U] [DecidableEq StmtIn] [DecidableEq U] in
/-- The uniform word sampler returns the decoding of its word. -/
theorem wordSampler_decodes {δ : Nat} {protocol : ProtocolSpec}
    [∀ n, SampleableType (Vector U n)] (codec : Codec protocol U) :
    ∀ key, ∀ v ∈ support ((wordSampler (StmtIn := StmtIn) (δ := δ) codec) key),
      codec.decode key.2.2 v.2 = v.1 := by
  intro key v hv
  obtain ⟨word, -, hv⟩ := (mem_support_bind_iff _ _ _).mp hv
  obtain rfl : v = (codec.decode key.2.2 word, word) :=
    (mem_support_pure_iff (m := ProbComp) _ _).mp hv
  rfl

/-- **Direct-verifier hop for aligned codecs.** In the word game, the DSFS verifier may be
replaced by the direct verifier at the cost of a sponge-table collision, for any sampler whose words
decode to its challenges. -/
theorem Codec.prEvent_wordGame_le_direct_of_aligned {ι : Type} {ambient : OracleSpec ι} {δ : Nat}
    [∀ n, SampleableType (Vector U n)] {StmtOut : Type} {protocol : ProtocolSpec}
    (codec : Codec protocol U) [DecidableEq (ChallengeNode plainRoles protocol)]
    {ProverOut : Transcript (ProtocolSpec.narg (Proof U δ protocol)) → Type}
    (haligned : codec.ChallengesAligned) (world : StatefulOracle unifSpec ambient)
    (sampler : QueryImpl (challengeWordSpec StmtIn U δ codec) ProbComp)
    (hsampler : ∀ key, ∀ v ∈ support (sampler key), codec.decode key.2.2 v.2 = v.1)
    (V : Interactive.Verifier ambient protocol StmtIn StmtOut)
    (adv : AdaptiveProver (ambient + duplexSpongeOracle StmtIn U) StmtIn
      (ProtocolSpec.narg (Proof U δ protocol)) ProverOut)
    (event : Option (StmtIn × StmtOut) → Prop) :
    Pr{let z ← playWordGame codec world sampler (liftPublic (dsfsSoundnessCore V codec adv))}[
        event z.1 ∨ ¬ z.2.1.table.CollisionFree] ≤
      Pr{let z ← playWordGame codec world sampler (liftPublic (dsfsSoundnessCore V codec adv))}[
        ¬ z.2.1.table.CollisionFree] +
      Pr{let z ← playWordGame codec world sampler (wordDirectProgram V codec adv)}[event z.1] :=
  prEvent_wordGame_le_direct _ world sampler V adv event
    (WordInvariant codec) (wordInvariant_init _)
    (Codec.wordInvariant_simulatorStep codec haligned hsampler)
    (wordInvariant_word hsampler)
    (fun s stmt proof hs => Codec.spongeView_eq_wordView codec haligned world sampler hsampler s
      stmt proof hs)

/-- Static wrapper forwarding to `Codec.prEvent_wordGame_le_direct_of_aligned`. -/
theorem prEvent_wordGame_le_direct_of_aligned {ι : Type} {ambient : OracleSpec ι} {δ : Nat}
    [∀ n, SampleableType (Vector U n)] {StmtOut : Type} (schedule : StaticProtocol)
    (sc : StaticCodec U schedule)
    [DecidableEq (ChallengeNode plainRoles schedule.toProtocol)]
    {ProverOut : Transcript (ProtocolSpec.narg (Proof U δ schedule.toProtocol)) → Type}
    (haligned : sc.ChallengesAligned) (world : StatefulOracle unifSpec ambient)
    (sampler : QueryImpl (challengeWordSpec StmtIn U δ (StaticCodec.toCodec schedule sc)) ProbComp)
    (hsampler : ∀ key, ∀ v ∈ support (sampler key),
      (StaticCodec.toCodec schedule sc).decode key.2.2 v.2 = v.1)
    (V : Interactive.Verifier ambient schedule.toProtocol StmtIn StmtOut)
    (adv : AdaptiveProver (ambient + duplexSpongeOracle StmtIn U) StmtIn
      (ProtocolSpec.narg (Proof U δ schedule.toProtocol)) ProverOut)
    (event : Option (StmtIn × StmtOut) → Prop) :
    Pr{let z ← playWordGame (StaticCodec.toCodec schedule sc) world sampler
            (liftPublic (dsfsSoundnessCore V (StaticCodec.toCodec schedule sc) adv))}[
        event z.1 ∨ ¬ z.2.1.table.CollisionFree] ≤
      Pr{let z ← playWordGame (StaticCodec.toCodec schedule sc) world sampler
            (liftPublic (dsfsSoundnessCore V (StaticCodec.toCodec schedule sc) adv))}[
        ¬ z.2.1.table.CollisionFree] +
      Pr{let z ← playWordGame (StaticCodec.toCodec schedule sc) world sampler
            (wordDirectProgram V (StaticCodec.toCodec schedule sc) adv)}[event z.1] :=
  Codec.prEvent_wordGame_le_direct_of_aligned (StaticCodec.toCodec schedule sc)
    (StaticCodec.toCodec_challengesAligned haligned) world sampler hsampler V adv event

end Coupling

end Interactive.DuplexSponge
