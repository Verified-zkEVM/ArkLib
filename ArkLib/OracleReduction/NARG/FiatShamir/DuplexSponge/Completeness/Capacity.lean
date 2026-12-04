/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen, Yuxi Zheng, Michele Orrù
-/
module

public import ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Completeness.TaggedExecution
public import ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Permutation.CapacityBounds
public import ArkLib.Security.PermutationProgramming.Comparison
public import ArkLib.Security.PermutationProgramming.KilledProgramming
import ArkLib.Data.Equiv.VectorAppend

/-!
# Capacity loss in honest duplex-sponge execution

The monitored execution preserves the capacity invariant in runs with a false collision flag.
The rate-block budget bounds the probability of raising that flag.

## Main definitions

* `DuplexSpongeFS.CompletenessError.TaggedFreshness.taggedMonitor` runs the honest tagged queries
  with a cumulative collision flag.
* `DuplexSpongeFS.CompletenessError.source` expresses the salted honest prover as an input to the
  permutation comparison.
* `DuplexSpongeFS.CompletenessError.blockBudget` counts the rounded rate blocks for the salt and the
  encoded protocol messages.
* `DuplexSpongeFS.CompletenessError.spongeLoss` is `min 1 (L² / |U|^C)` for block budget `L` over
  alphabet `U` with capacity `C` measured in units.

## Main results

* `DuplexSpongeFS.CompletenessError.TaggedFreshness.monitored_round_preserves` establishes
  compatibility and input-capacity freshness after a supported honest round with a false collision
  flag.
* `DuplexSpongeFS.CompletenessError.source_bad_le` bounds the eager hybrid's bad-table probability
  by `DuplexSpongeFS.CompletenessError.spongeLoss` for a fixed hash function.
* `DuplexSpongeFS.CompletenessError.source_distance_le` gives the same bound on the joint total
  variation distance between the eager real and hybrid experiments, including their tables and
  completed permutation.
The monitor and source game inherit ideal finite samplers; the real-valued capacity-loss
expression also uses noncomputable division. The block budget remains computable.

-/

@[expose] public section

/-! ## Capacity invariants of the monitored execution -/

section

open OracleComp OracleSpec

namespace DuplexSpongeFS.CompletenessError.TaggedFreshness

open OracleComp.PermutationProgramming PermutationConditioning KilledProgramming
open CapacityBounds CanonicalSpongeState

variable {S C : Type} [Fintype S] [DecidableEq S] [SampleableType S] [DecidableEq C]

/-- Restrict the actual mixed monitor to one honest forward tag. -/
noncomputable def forwardMonitor (capacity : S → C) (special : Bool) :
    QueryImpl (forwardPermutationOracle S) (StateT (Tables S × Bool) (OptionT ProbComp)) where
  toFun input := if special then monitoredImpl capacity (.inr input)
    else monitoredImpl capacity (.inl (.inl input))

omit [DecidableEq C] in
/-- A false final flag implies a false incoming flag, for every adaptive forward computation.
No assumption about forest structure or fresh programming is needed. -/
theorem forwardMonitor_false_of_final {A : Type} (capacity : S → C) (special : Bool)
    (oa : OracleComp (forwardPermutationOracle S) A) (t : Tables S) (b : Bool)
    (z : A × Tables S × Bool)
    (hRun : z ∈ support ((simulateQ (forwardMonitor capacity special) oa).run (t, b)))
    (hFalse : z.2.2 = false) : b = false := by
  refine simulateQ_run_preservesInv (forwardMonitor capacity special)
    (fun s => s.2 = false → b = false) ?_ oa (t, b) id _ hRun hFalse
  intro q s hs y hy hfalse
  apply hs
  cases special
  · exact (monitoredImpl_support_not_bad capacity s.1 s.2 (.inl (.inl q))
      y hy hfalse).1
  · exact (monitoredImpl_support_not_bad capacity s.1 s.2 (.inr q) y hy hfalse).1

omit [DecidableEq C] in
/-- A supported no-hit forward answer retains the exact chronological update and original
compatibility. Its capacity is fresh unless the normal tag replayed an original edge. -/
theorem monitored_forward_step (capacity : S → C) (special : Bool) (t : Tables S)
    (ht : Nonempty (Extensions t.original)) (input : S) (b : Bool)
    (z : S × Tables S × Bool)
    (hRun : z ∈ support ((forwardMonitor capacity special input).run (t, b)))
    (hFalse : z.2.2 = false) :
    Nonempty (Extensions z.2.1.original) ∧
      z.2.1 = (if special then t.recordProgram input z.1 else t.recordNormal (.inl input) z.1) ∧
      ((special = false ∧ (input, z.1) ∈ t.original) ∨
        (capacity input ≠ capacity z.1 ∧ CapacityFresh t.combined capacity (capacity z.1))) := by
  classical
  cases special with
  | false =>
    obtain ⟨_, hNotBad, hBase⟩ :=
      monitoredImpl_support_not_bad capacity t b (.inl (.inl input)) z hRun hFalse
    refine ⟨(hybridImpl_support_invariants t ht (.inl (.inl input)) _ hBase).1,
      hybridNormal_support_state t ht (.inl input) _ hBase, ?_⟩
    by_cases hKnown : (input, z.1) ∈ t.original
    · exact Or.inl ⟨rfl, hKnown⟩
    · exact Or.inr (not_not.mp (fun hHit => hNotBad ⟨hKnown, hHit⟩))
  | true =>
    obtain ⟨_, hNotBad, hBase⟩ :=
      monitoredImpl_support_not_bad capacity t b (.inr input) z hRun hFalse
    exact ⟨(hybridImpl_support_invariants t ht (.inr input) _ hBase).1,
      hybridProgram_support_state t input _ hBase, Or.inr (not_not.mp hNotBad)⟩

omit [DecidableEq C] in
/-- The actual monitored normal forward call preserves the sponge/program invariant.
Its replay exemption cannot apply at an input whose capacity is fresh. -/
theorem monitored_normal_preserves (capacity : S → C) (t : Tables S)
    (ht : Nonempty (Extensions t.original)) (input : S)
    (hInv : Invariant t.original t.programmed capacity input)
    (b : Bool) (z : S × Tables S × Bool)
    (hRun : z ∈ support ((forwardMonitor capacity false input).run (t, b)))
    (hFalse : z.2.2 = false) :
    KilledMass.Good z.2.1 ∧ Invariant z.2.1.original z.2.1.programmed capacity z.1 := by
  classical
  obtain ⟨hCompat, hState, hCapacity⟩ :=
    monitored_forward_step capacity false t ht input b z hRun hFalse
  have hFresh := hCapacity.resolve_left (by
    rintro ⟨_, hKnown⟩
    exact hInv.inputFresh (input, z.1) (List.mem_append_left _ hKnown) rfl)
  have hFinal : Invariant z.2.1.original z.2.1.programmed capacity z.1 := by
    rw [hState]
    exact (hInv.record_normal (notMem_forbiddenCapacities_iff.mpr hFresh)).2
  exact ⟨⟨hCompat, hFinal.freshProgram⟩, hFinal⟩

omit [DecidableEq C] in
/-- The actual monitored special call preserves the invariant and hence `Good` tables. -/
theorem monitored_special_preserves (capacity : S → C) (t : Tables S)
    (ht : Nonempty (Extensions t.original)) (input : S)
    (hInv : Invariant t.original t.programmed capacity input)
    (b : Bool) (z : S × Tables S × Bool)
    (hRun : z ∈ support ((forwardMonitor capacity true input).run (t, b)))
    (hFalse : z.2.2 = false) :
    KilledMass.Good z.2.1 ∧ Invariant z.2.1.original z.2.1.programmed capacity z.1 := by
  classical
  obtain ⟨hCompat, hState, hCapacity⟩ :=
    monitored_forward_step capacity true t ht input b z hRun hFalse
  have hFresh := hCapacity.resolve_left (by simp)
  have hFinal : Invariant z.2.1.original z.2.1.programmed capacity z.1 := by
    rw [hState]
    exact (hInv.record_special (notMem_forbiddenCapacities_iff.mpr hFresh)).2
  exact ⟨⟨hCompat, hFinal.freshProgram⟩, hFinal⟩

section Sponge

variable {U : Type} [SpongeUnit U] [SpongeSize U] [VCVCompatible U]

/-- Use the canonical uniform sampler associated with the sponge alphabet. -/
noncomputable local instance : SampleableType U := SampleableType.ofFintype _

omit [VCVCompatible U] in
/-- Updating a rate coordinate of the canonical state preserves the entire capacity. -/
private theorem capacitySegment_modify_set (state : CanonicalSpongeState U) (i : Nat)
    (hi : i < (SpongeSize.R U)) (x : U) :
    capacitySegment (SpongeState.modify state
      (fun v => v.set i x (hi.trans SpongeSize.R_lt_N))) = capacitySegment state := by
  apply Vector.toList_inj.mp
  change (Vector.drop (state.set i x (hi.trans SpongeSize.R_lt_N))
    (SpongeSize.R U)).toList = (Vector.drop state (SpongeSize.R U)).toList
  rw [Vector.toList_drop, Vector.toList_drop, Vector.toList_set, List.drop_set, ite_eq_left hi]

/-- Any table/state predicate stable under rate overwrites and supported no-hit normal calls
is preserved by actual absorption. The induction retains the same complete monitored run. -/
theorem monitored_absorb_invariant
    (invariant : Tables (CanonicalSpongeState U) → CanonicalSpongeState U → Prop)
    (hCapacity : ∀ t current next, capacitySegment next = capacitySegment current →
      invariant t current → invariant t next)
    (hStep : ∀ t input b z, invariant t input →
      z ∈ support ((forwardMonitor capacitySegment false input).run (t, b)) →
      z.2.2 = false → invariant z.2.1 z.1)
    (sponge : CanonicalDuplexSponge U) (units : List U)
    (t : Tables (CanonicalSpongeState U)) (hInv : invariant t sponge.state) (b : Bool)
    (z : CanonicalDuplexSponge U × Tables (CanonicalSpongeState U) × Bool)
    (hRun : z ∈ support ((simulateQ (forwardMonitor capacitySegment false)
      (sponge.absorb units)).run (t, b))) (hFalse : z.2.2 = false) :
    invariant z.2.1 z.1.state := by
  induction units generalizing sponge t b with
  | nil =>
    simp only [DuplexSponge.absorb, simulateQ_pure, StateT.run_pure,
      mem_support_pure_iff] at hRun
    cases hRun
    exact hInv
  | cons x xs ih =>
    simp only [DuplexSponge.absorb] at hRun
    split at hRun
    · simp only [simulateQ_bind, HasQuery.instOfMonadLift_query, simulateQ_spec_query,
        StateT.run_bind, mem_support_bind_iff] at hRun
      obtain ⟨mid, hMid, hRest⟩ := hRun
      have hMidFalse := forwardMonitor_false_of_final capacitySegment false _
        mid.2.1 mid.2.2 z hRest hFalse
      apply ih _ _ _ _ hRest
      exact hCapacity _ _ _ (capacitySegment_modify_set mid.1 0
        (SpongeSize.R_pos U) x) (hStep t sponge.state b mid hInv hMid hMidFalse)
    · rename_i hNotFull
      have hlt : sponge.absorbPos.val < (SpongeSize.R U) := by
        have := sponge.absorbPos.isLt
        omega
      apply ih _ t _ b hRun
      exact hCapacity _ _ _
        (capacitySegment_modify_set sponge.state _ hlt x) hInv

/-- Actual unit-by-unit absorption preserves the post-programming invariant under the passive
monitor, including empty messages and arbitrary partial initial absorption positions. -/
theorem monitored_absorb_preserves (sponge : CanonicalDuplexSponge U) (units : List U)
    (t : Tables (CanonicalSpongeState U)) (ht : Nonempty (Extensions t.original))
    (hInv : Invariant t.original t.programmed capacitySegment sponge.state)
    (b : Bool) (z : CanonicalDuplexSponge U × Tables (CanonicalSpongeState U) × Bool)
    (hRun : z ∈ support ((simulateQ (forwardMonitor capacitySegment false)
      (sponge.absorb units)).run (t, b))) (hFalse : z.2.2 = false) :
    KilledMass.Good z.2.1 ∧
      Invariant z.2.1.original z.2.1.programmed capacitySegment z.1.state := by
  exact monitored_absorb_invariant
    (fun t current => KilledMass.Good t ∧ Invariant t.original t.programmed capacitySegment current)
    (fun _ _ _ hCapacity h => ⟨h.1, h.2.of_capacity_eq hCapacity⟩)
    (fun t input b z h hRun hFalse =>
      monitored_normal_preserves capacitySegment t h.1.1 input h.2 b z hRun hFalse)
    sponge units t ⟨⟨ht, hInv.freshProgram⟩, hInv⟩ b z hRun hFalse

/-- Actual squeezing preserves the invariant under the passive monitor, including partial
blocks reused by consecutive verifier rounds and zero-length verifier messages. -/
theorem monitored_squeeze_preserves (sponge : CanonicalDuplexSponge U) (len : Nat)
    (t : Tables (CanonicalSpongeState U)) (ht : Nonempty (Extensions t.original))
    (hInv : Invariant t.original t.programmed capacitySegment sponge.state)
    (b : Bool)
    (z : (Vector U len × CanonicalDuplexSponge U) × Tables (CanonicalSpongeState U) × Bool)
    (hRun : z ∈ support ((simulateQ (forwardMonitor capacitySegment true)
      (sponge.squeeze len)).run (t, b))) (hFalse : z.2.2 = false) :
    KilledMass.Good z.2.1 ∧
      Invariant z.2.1.original z.2.1.programmed capacitySegment z.1.2.state := by
  induction len generalizing sponge t b with
  | zero =>
    simp only [DuplexSponge.squeeze, simulateQ_pure, StateT.run_pure,
      mem_support_pure_iff] at hRun
    cases hRun
    exact ⟨⟨ht, hInv.freshProgram⟩, hInv⟩
  | succ len ih =>
    simp only [DuplexSponge.squeeze] at hRun
    split at hRun
    · simp only [pure_bind, simulateQ_bind, simulateQ_pure, StateT.run_bind,
        StateT.run_pure, mem_support_bind_iff, mem_support_pure_iff] at hRun
      obtain ⟨mid, hMid, rest, hRest, hResult⟩ := hRun
      cases hResult
      have hMidFalse := forwardMonitor_false_of_final capacitySegment true _
        mid.2.1 mid.2.2 rest hRest hFalse
      simp only [HasQuery.instOfMonadLift_query, simulateQ_spec_query] at hMid
      obtain ⟨hGood, hAnswer⟩ := monitored_special_preserves capacitySegment t ht
        sponge.state hInv b mid hMid hMidFalse
      exact ih _ _ hGood.1 hAnswer _ rest hRest hFalse
    · simp only [pure_bind, simulateQ_bind, simulateQ_pure, StateT.run_bind,
        StateT.run_pure, mem_support_bind_iff, mem_support_pure_iff] at hRun
      obtain ⟨rest, hRest, hResult⟩ := hRun
      cases hResult
      exact ih { sponge with absorbPos := 0, squeezePos := sponge.squeezePos + 1 }
        t ht hInv b rest hRest hFalse

end Sponge

section Tagged

open ProtocolSpec

variable {n : Nat} {pSpec : ProtocolSpec n} {StmtIn WitIn StmtOut WitOut U : Type}
  [SpongeUnit U] [SpongeSize U] [Codec pSpec U] [VCVCompatible U]

noncomputable local instance : SampleableType U := SampleableType.ofFintype _

/-- The very same passive monitor, in the actual honest argument prover's oracle layout. -/
noncomputable def taggedMonitor
    (aux : QueryImpl (TaggedGame.auxiliary StmtIn U) (OptionT ProbComp)) :
    QueryImpl (TaggedExecution.spec StmtIn U)
      (StateT (Tables (CanonicalSpongeState U) × Bool) (OptionT ProbComp)) where
  toFun
  | .inl q => StateT.mk fun t => (fun a => (a, t)) <$> aux (.inl q)
  | .inr (.inl (.inl q)) => StateT.mk fun t => (fun a => (a, t)) <$> aux (.inr q)
  | .inr (.inl (.inr q)) => monitoredImpl capacitySegment (.inl q)
  | .inr (.inr q) => monitoredImpl capacitySegment (.inr q)

/-- Exact reindexing to the monitored source used by the honest source. -/
theorem simulateQ_reindex_monitor {A : Type}
    (aux : QueryImpl (TaggedGame.auxiliary StmtIn U) (OptionT ProbComp))
    (oa : OracleComp (TaggedExecution.spec StmtIn U) A) :
    simulateQ (monitoredWithAux capacitySegment aux) (simulateQ TaggedGame.reindex oa) =
      simulateQ (taggedMonitor aux) oa := by
  rw [← QueryImpl.simulateQ_compose]
  congr 1
  apply QueryImpl.ext; intro q
  rcases q with q | ((q | q) | q)
  all_goals simp [QueryImpl.compose, TaggedGame.reindex, taggedMonitor, monitoredWithAux]

/-- Honest coin computations leave both tables and the passive flag unchanged. -/
theorem simulateQ_tagged_coins {A : Type}
    (aux : QueryImpl (TaggedGame.auxiliary StmtIn U) (OptionT ProbComp)) (oa : ProbComp A) :
    simulateQ (taggedMonitor aux) (TaggedExecution.coins oa) =
      (StateT.mk fun t => (fun a => (a, t)) <$>
        simulateQ (spec := unifSpec) (r := OptionT ProbComp)
          (⟨fun q => aux (.inl q)⟩ : QueryImpl unifSpec (OptionT ProbComp)) oa) := by
  induction oa using OracleComp.inductionOn with
  | pure value => simp [TaggedExecution.coins]
  | query_bind q next ih =>
    simp only [TaggedExecution.coins, simulateQ_bind, simulateQ_spec_query] at ih ⊢
    simp_rw [ih]
    funext t
    simp only [HasQuery.instOfMonadLift_query, add_apply_inl, simulateQ_query,
      OracleQuery.input_query, OracleQuery.cont_query, taggedMonitor, id_map, map_bind]
    change (do
      let a ← ((fun a => (a, t)) <$> aux (.inl q))
      (fun b => (b, a.2)) <$>
        simulateQ (spec := unifSpec) (r := OptionT ProbComp)
          (⟨fun q => aux (.inl q)⟩ : QueryImpl unifSpec (OptionT ProbComp)) (next a.1)) = _
    simp only [bind_map_left]
    rfl

omit [VCVCompatible U] [SpongeUnit U] in
/-- A supported auxiliary draw retains the complete incoming tables and monitor flag. -/
theorem auxiliary_state_of_mem_support {A : Type} (oa : OptionT ProbComp A)
    {state : Tables (CanonicalSpongeState U) × Bool}
    {z : A × Tables (CanonicalSpongeState U) × Bool}
    (hz : z ∈ support ((fun a => (a, state)) <$> oa)) : z.2 = state := by
  rw [support_map] at hz
  obtain ⟨a, _, rfl⟩ := hz
  rfl

/-- Honest absorption uses the original-permutation arm of the passive monitor. -/
theorem simulateQ_tagged_normal {A : Type}
    (aux : QueryImpl (TaggedGame.auxiliary StmtIn U) (OptionT ProbComp))
    (oa : OracleComp (forwardPermutationOracle (CanonicalSpongeState U)) A) :
    simulateQ (taggedMonitor aux) (TaggedExecution.normal oa) =
      simulateQ (forwardMonitor capacitySegment false) oa := by
  simp only [TaggedExecution.normal, ← QueryImpl.simulateQ_compose]
  congr 1
  apply QueryImpl.ext; intro q
  simp [QueryImpl.compose, taggedMonitor, forwardMonitor]

/-- Honest squeezing uses the iid-special arm of the same passive monitor. -/
theorem simulateQ_tagged_special {A : Type}
    (aux : QueryImpl (TaggedGame.auxiliary StmtIn U) (OptionT ProbComp))
    (oa : OracleComp (forwardPermutationOracle (CanonicalSpongeState U)) A) :
    simulateQ (taggedMonitor aux) (TaggedExecution.special oa) =
      simulateQ (forwardMonitor capacitySegment true) oa := by
  simp only [TaggedExecution.special, ← QueryImpl.simulateQ_compose]
  congr 1
  apply QueryImpl.ext; intro q
  simp [QueryImpl.compose, taggedMonitor, forwardMonitor]

/-- A false flag at the end of any tagged computation implies a false flag at its start.
This uses only the monitor's cumulative flag, not an honest-execution invariant. -/
theorem taggedMonitor_false_of_final {A : Type}
    (aux : QueryImpl (TaggedGame.auxiliary StmtIn U) (OptionT ProbComp))
    (oa : OracleComp (TaggedExecution.spec StmtIn U) A)
    (t : Tables (CanonicalSpongeState U)) (b : Bool)
    (z : A × Tables (CanonicalSpongeState U) × Bool)
    (hRun : z ∈ support ((simulateQ (taggedMonitor aux) oa).run (t, b)))
    (hFalse : z.2.2 = false) : b = false := by
  refine simulateQ_run_preservesInv (taggedMonitor aux)
    (fun s => s.2 = false → b = false) ?_ oa (t, b) id _ hRun hFalse
  intro q s hs y hy hfalse
  apply hs
  rcases q with q | ((q | q) | q)
  · simp only [taggedMonitor, StateT.run_mk, support_map] at hy
    obtain ⟨a, _, rfl⟩ := hy
    exact hfalse
  · simp only [taggedMonitor, StateT.run_mk, support_map] at hy
    obtain ⟨a, _, rfl⟩ := hy
    exact hfalse
  · exact (monitoredImpl_support_not_bad capacitySegment s.1 s.2 (.inl q)
      y hy hfalse).1
  · exact (monitoredImpl_support_not_bad capacitySegment s.1 s.2 (.inr q)
      y hy hfalse).1

/-- Every actual honest round preserves the input-capacity invariant on no-hit supported
runs. Messages and receive functions may depend arbitrarily on prior honest state and coins. -/
theorem monitored_round_preserves
    (aux : QueryImpl (TaggedGame.auxiliary StmtIn U) (OptionT ProbComp))
    (P : Prover unifSpec StmtIn WitIn StmtOut WitOut pSpec)
    (i : Fin n) (state : TaggedExecution.RunState (U := U) P i.castSucc)
    (t : Tables (CanonicalSpongeState U)) (ht : Nonempty (Extensions t.original))
    (hInv : Invariant t.original t.programmed capacitySegment state.2.1.state)
    (b : Bool) (z : TaggedExecution.RunState (U := U) P i.succ ×
      Tables (CanonicalSpongeState U) × Bool)
    (hRun : z ∈ support ((simulateQ (taggedMonitor aux)
      (TaggedExecution.round P i state)).run (t, b))) (hFalse : z.2.2 = false) :
    KilledMass.Good z.2.1 ∧
      Invariant z.2.1.original z.2.1.programmed capacitySegment z.1.2.1.state := by
  unfold TaggedExecution.round at hRun
  split at hRun
  · simp only [simulateQ_bind, simulateQ_pure, simulateQ_tagged_coins,
      simulateQ_tagged_normal, StateT.run_bind, StateT.run_pure,
      mem_support_bind_iff, mem_support_pure_iff] at hRun
    obtain ⟨message, hMessage, final, hAbsorb, hResult⟩ := hRun
    cases hResult
    have hSame : message.2 = (t, b) := auxiliary_state_of_mem_support _ hMessage
    rw [hSame] at hAbsorb
    exact monitored_absorb_preserves state.2.1 _ t ht hInv b final hAbsorb hFalse
  · simp only [simulateQ_bind, simulateQ_pure, simulateQ_tagged_coins,
      simulateQ_tagged_special, StateT.run_bind, StateT.run_pure,
      mem_support_bind_iff, mem_support_pure_iff] at hRun
    obtain ⟨receive, hReceive, final, hSqueeze, hResult⟩ := hRun
    cases hResult
    have hSame : receive.2 = (t, b) := auxiliary_state_of_mem_support _ hReceive
    rw [hSame] at hSqueeze
    exact monitored_squeeze_preserves state.2.1 _ t ht hInv b final hSqueeze hFalse

end Tagged

end DuplexSpongeFS.CompletenessError.TaggedFreshness

end

/-! ## The capacity collision bound -/

section

open OracleComp OracleSpec ProtocolSpec
open scoped NNReal ENNReal

namespace DuplexSpongeFS.CompletenessError

open OracleComp.PermutationProgramming PermutationConditioning KilledProgramming Endpoints
open CapacityBounds CanonicalSpongeState TaggedFreshness

variable {n : ℕ} {pSpec : ProtocolSpec n} {StmtIn WitIn StmtOut WitOut U : Type}
  [SpongeUnit U] [SpongeSize U] [Codec pSpec U] [VCVCompatible U]

noncomputable local instance capacityUnitSampler :
    SampleableType U := SampleableType.ofFintype _
noncomputable local instance capacityPermutationSampler :
    SampleableType (Equiv.Perm (CanonicalSpongeState U)) :=
  SampleableType.ofFintype _


/-- Salted honest execution retaining the final message prefix, sponge, and private prover state. -/
noncomputable def source (δ : ℕ) [SampleableType (Vector U δ)]
    (P : Prover unifSpec StmtIn WitIn StmtOut WitOut pSpec) (stmt : StmtIn) (wit : WitIn) :
    OracleComp (TaggedGame.source StmtIn U)
      (Vector U δ × TaggedExecution.RunState (U := U) P (Fin.last n)) :=
  simulateQ TaggedGame.reindex (TaggedExecution.saltedRun δ P stmt wit)

/-- Count rate blocks in the salt and the protocol rounds. -/
def blockBudget (δ : ℕ) : ℕ :=
  TaggedBounds.blockCost (U := U) δ +
    TaggedBounds.blockPrefixCost (pSpec := pSpec) (U := U) (Fin.last n)

/-- The finite-capacity loss for the honest salted run. -/
noncomputable def spongeLoss (δ : ℕ) : ℝ≥0 :=
  min 1 (((blockBudget (pSpec := pSpec) (U := U) δ : ℕ) : ℝ≥0) ^ 2 /
    (Fintype.card U : ℝ≥0) ^ (SpongeSize.C U))

/-- A length equality transports vectors bijectively. -/
private def vectorCastEquiv {α : Type} {a b : ℕ} (h : a = b) : Vector α a ≃ Vector α b where
  toFun := Vector.cast h
  invFun := Vector.cast h.symm
  left_inv := by intro v; simp
  right_inv := by intro v; simp

/-- A rate segment and a capacity segment together are exactly one full state. -/
private def stateEquiv :
    Vector U (SpongeSize.R U) × Vector U (SpongeSize.C U) ≃ CanonicalSpongeState U :=
  (Vector.appendEquiv (SpongeSize.R U) (SpongeSize.C U)).trans
    (vectorCastEquiv (SpongeSize.R_plus_C_eq_N U))

omit [VCVCompatible U] [SpongeUnit U] in
private theorem stateEquiv_capacity (state : CanonicalSpongeState U) :
    (stateEquiv.symm state).2 = capacitySegment state := by
  apply Vector.toArray_inj.mp
  solve_by_elim

/-- The exact state returned by `DuplexSponge.start` when the hash answer is `root`. -/
private def canonicalStart (root : Vector U (SpongeSize.C U)) : CanonicalDuplexSponge U where
  state := ((Vector.replicate (SpongeSize.R U) (0 : U)) ++ root).cast (by simp)
  absorbPos := 0
  squeezePos := Fin.last (SpongeSize.R U)

omit [VCVCompatible U] in
/-- An initial oracle computation can be pulled in front of the entire actual tagged loop. -/
private theorem run_bind_initial {A : Type}
    (P : Prover unifSpec StmtIn WitIn StmtOut WitOut pSpec)
    (oa : OracleComp (TaggedExecution.spec StmtIn U) A)
    (next : A → OracleComp (TaggedExecution.spec StmtIn U) (CanonicalDuplexSponge U))
    (prv : P.PrvState 0) (i : Fin (n + 1)) :
    TaggedExecution.run P (oa >>= next) prv i = (do
      let a ← oa
      TaggedExecution.run P (next a) prv i) := by
  induction i using Fin.induction with
  | zero => simp [TaggedExecution.run]
  | succ i ih =>
    simp only [TaggedExecution.run, Fin.induction_succ] at ih ⊢
    rw [ih]
    simp only [bind_assoc]

/-- A fixed hash answer returns the canonical start without altering either monitor component. -/
private theorem simulateQ_hash_start
    (hashTable : QueryImpl (StmtIn →ₒ Vector U (SpongeSize.C U)) Id)
    (stmt : StmtIn) :
    simulateQ (taggedMonitor ((TaggedGame.auxiliaryImpl hashTable).liftTarget (OptionT ProbComp)))
      (TaggedExecution.hash (DuplexSponge.start stmt)) =
      pure (canonicalStart (hashTable stmt)) := by
  have hUpdate (state : CanonicalSpongeState U) :
      SpongeState.update (0 : CanonicalSpongeState U) state = state := rfl
  simp [TaggedExecution.hash, DuplexSponge.start, taggedMonitor,
    TaggedGame.auxiliaryImpl, canonicalStart, hUpdate]

/-- Pulling the fixed initial hash out of the loop preserves its complete monitored law. -/
private theorem simulateQ_run_initializeSalt {δ : ℕ}
    (P : Prover unifSpec StmtIn WitIn StmtOut WitOut pSpec)
    (hashTable : QueryImpl (StmtIn →ₒ Vector U (SpongeSize.C U)) Id)
    (stmt : StmtIn) (salt : Vector U δ) (prv : P.PrvState 0) (i : Fin (n + 1)) :
    simulateQ (taggedMonitor ((TaggedGame.auxiliaryImpl hashTable).liftTarget (OptionT ProbComp)))
      (TaggedExecution.run P (TaggedExecution.initializeSalt stmt salt) prv i) =
    simulateQ (taggedMonitor ((TaggedGame.auxiliaryImpl hashTable).liftTarget (OptionT ProbComp)))
      (TaggedExecution.run P
        (TaggedExecution.normal ((canonicalStart (hashTable stmt)).absorb salt.toList))
        prv i) := by
  rw [TaggedExecution.initializeSalt, run_bind_initial, simulateQ_bind,
    simulateQ_hash_start, pure_bind]

omit [VCVCompatible U] [SpongeUnit U] in
private theorem empty_original_compatible :
    Nonempty (Extensions (emptyTables (α := CanonicalSpongeState U)).original) :=
  ⟨⟨Equiv.refl _, by simp [emptyTables]⟩⟩

omit [VCVCompatible U] [SpongeUnit U] in
private theorem empty_invariant (state : CanonicalSpongeState U) :
    Invariant (emptyTables (α := CanonicalSpongeState U)).original
      emptyTables.programmed capacitySegment state := by
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
  all_goals simp [emptyTables, InputCapacityFresh]

private theorem monitored_run_preserves
    (aux : QueryImpl (TaggedGame.auxiliary StmtIn U) (OptionT ProbComp))
    (P : Prover unifSpec StmtIn WitIn StmtOut WitOut pSpec)
    (initial : OracleComp (TaggedExecution.spec StmtIn U) (CanonicalDuplexSponge U))
    (prv : P.PrvState 0) (i : Fin (n + 1))
    (hInit : ∀ z : CanonicalDuplexSponge U × Tables (CanonicalSpongeState U) × Bool,
      z ∈ support ((simulateQ (taggedMonitor aux) initial).run (emptyTables, false)) →
      z.2.2 = false →
      KilledMass.Good z.2.1 ∧ Invariant z.2.1.original z.2.1.programmed capacitySegment z.1.state)
    (z : TaggedExecution.RunState (U := U) P i × Tables (CanonicalSpongeState U) × Bool)
    (hRun : z ∈ support ((simulateQ (taggedMonitor aux)
      (TaggedExecution.run P initial prv i)).run (emptyTables, false)))
    (hFalse : z.2.2 = false) :
    KilledMass.Good z.2.1 ∧ Invariant z.2.1.original z.2.1.programmed capacitySegment
      z.1.2.1.state := by
  induction i using Fin.induction with
  | zero =>
    simp only [TaggedExecution.run, Fin.induction_zero, simulateQ_bind, simulateQ_pure,
      StateT.run_bind, StateT.run_pure, mem_support_bind_iff, mem_support_pure_iff] at hRun
    obtain ⟨initialState, hinitial, heq⟩ := hRun
    cases heq
    exact hInit _ hinitial hFalse
  | succ i ih =>
    simp only [TaggedExecution.run, Fin.induction_succ, simulateQ_bind,
      StateT.run_bind, mem_support_bind_iff] at hRun
    obtain ⟨previous, hprevious, hstep⟩ := hRun
    have hprevFalse := taggedMonitor_false_of_final aux _ _ _ z hstep hFalse
    obtain ⟨hgood, hinv⟩ := ih previous hprevious hprevFalse
    exact monitored_round_preserves aux P i previous.1 previous.2.1 hgood.1 hinv
      previous.2.2 z hstep hFalse

private theorem source_good (δ : ℕ) [SampleableType (Vector U δ)]
    (P : Prover unifSpec StmtIn WitIn StmtOut WitOut pSpec) (stmt : StmtIn) (wit : WitIn)
    (hashTable : QueryImpl (StmtIn →ₒ Vector U (SpongeSize.C U)) Id)
    (z : (Vector U δ × TaggedExecution.RunState (U := U) P (Fin.last n)) ×
      Tables (CanonicalSpongeState U) × Bool)
    (hz : z ∈ support ((simulateQ (monitoredWithAux capacitySegment
      ((TaggedGame.auxiliaryImpl hashTable).liftTarget (OptionT ProbComp)))
      (CompletenessError.source (U := U) δ P stmt wit)).run (emptyTables, false)))
    (hFalse : z.2.2 = false) : KilledMass.Good z.2.1 := by
  rw [source, simulateQ_reindex_monitor, TaggedExecution.saltedRun] at hz
  simp only [simulateQ_bind, simulateQ_pure, simulateQ_tagged_coins, StateT.run_bind,
    StateT.run_pure, mem_support_bind_iff, mem_support_pure_iff] at hz
  obtain ⟨salt, hSalt, final, hRun, heq⟩ := hz
  cases heq
  have hSame : salt.2 = (emptyTables, false) := auxiliary_state_of_mem_support _ hSalt
  rw [hSame, simulateQ_run_initializeSalt] at hRun
  refine (monitored_run_preserves (U := U) _ P _ _ _ ?_ final hRun hFalse).1
  intro after habs hfalse
  rw [simulateQ_tagged_normal] at habs
  exact monitored_absorb_preserves (canonicalStart (hashTable stmt)) salt.1.toList
    emptyTables empty_original_compatible (empty_invariant _) false after habs hfalse

private theorem source_blocks_bound (δ : ℕ) [SampleableType (Vector U δ)]
    (P : Prover unifSpec StmtIn WitIn StmtOut WitOut pSpec) (stmt : StmtIn) (wit : WitIn) :
    IsQueryBoundP (source (U := U) δ P stmt wit)
      (fun q => isSampleQuery q = true) (blockBudget (pSpec := pSpec) (U := U) δ) := by
  have hsource := TaggedGame.reindex_bound _
    (TaggedBounds.saltedRun_blocks_bound (U := U) δ P stmt wit)
  exact (isQueryBoundP_congr_pred (fun q => by cases q <;> exact Iff.rfl)).mp hsource

/-- The honest bad-table event needs only the capacity collision bound. -/
theorem source_bad_le (δ : ℕ) [SampleableType (Vector U δ)]
    (P : Prover unifSpec StmtIn WitIn StmtOut WitOut pSpec) (stmt : StmtIn) (wit : WitIn)
    (hashTable : QueryImpl (StmtIn →ₒ Vector U (SpongeSize.C U)) Id) :
    Pr{let z ← eagerHybridWithAux (TaggedGame.auxiliaryImpl hashTable)
        (CompletenessError.source (U := U) δ P stmt wit)}[¬KilledMass.Good z.1.2] ≤
      (CompletenessError.spongeLoss (pSpec := pSpec) (U := U) δ : ℝ≥0∞) := by
  rw [Comparison.probEvent_eagerHybridWithAux
    (TaggedGame.auxiliaryImpl hashTable) (CompletenessError.source (U := U) δ P stmt wit)
    (fun z => ¬KilledMass.Good z.2)]
  rw [← map_forget_monitoredWithAux capacitySegment
    ((TaggedGame.auxiliaryImpl hashTable).liftTarget (OptionT ProbComp))
    (CompletenessError.source (U := U) δ P stmt wit) emptyTables false, prEvent_map]
  have hBound := probEvent_monitoredWithAux_le
    ((TaggedGame.auxiliaryImpl hashTable).liftTarget (OptionT ProbComp)) stateEquiv.symm
    (CompletenessError.source (U := U) δ P stmt wit) emptyTables empty_original_compatible
    (blockBudget (pSpec := pSpec) (U := U) δ)
    (blockBudget (pSpec := pSpec) (U := U) δ)
    (source_blocks_bound δ P stmt wit) (by simp [Tables.combined, emptyTables])
  have hcap : (fun state : CanonicalSpongeState U =>
      (stateEquiv.symm state).2) = capacitySegment :=
    funext stateEquiv_capacity
  rw [hcap] at hBound
  have hcard : Fintype.card (Vector U (SpongeSize.C U)) = Fintype.card U ^ (SpongeSize.C U) := by
    rw [Fintype.card_congr Equiv.rootVectorEquivFin, Fintype.card_fun, Fintype.card_fin]
  have hCardPos : 0 < Fintype.card U := Fintype.card_pos_iff.mpr ⟨(0 : U)⟩
  have hCardNe : (Fintype.card U : ℝ≥0) ≠ 0 := by exact_mod_cast hCardPos.ne'
  rw [CompletenessError.spongeLoss, ENNReal.coe_min, ENNReal.coe_div (pow_ne_zero _ hCardNe),
    ENNReal.coe_pow, ENNReal.coe_natCast]
  apply le_min (prEvent_le_one _)
  refine (prEvent_mono_of_support _ _ (fun z => z.2.2 = true) ?_).trans ?_
  · intro z hz hbad
    by_contra h
    exact hbad (source_good δ P stmt wit hashTable z hz (by simpa only [Bool.not_eq_true] using h))
  · simpa only [hcard, Nat.cast_pow, Nat.cast_mul, two_mul, Nat.add_sub_cancel, pow_two,
      ENNReal.coe_pow, ENNReal.coe_natCast]
      using hBound

/-- Real and IID-squeeze honest runs remain close when retaining the final private state. -/
theorem source_distance_le (δ : ℕ) [SampleableType (Vector U δ)]
    (P : Prover unifSpec StmtIn WitIn StmtOut WitOut pSpec) (stmt : StmtIn) (wit : WitIn)
    (hashTable : QueryImpl (StmtIn →ₒ Vector U (SpongeSize.C U)) Id) :
    discreteTVDist
      (eagerHybridWithAux (TaggedGame.auxiliaryImpl hashTable)
        (CompletenessError.source (U := U) δ P stmt wit))
      (eagerRealWithAux (TaggedGame.auxiliaryImpl hashTable)
        (CompletenessError.source (U := U) δ P stmt wit)) ≤
      (CompletenessError.spongeLoss (pSpec := pSpec) (U := U) δ : ℝ) := by
  refine (Comparison.tvDist_eagerWithAux_le_bad _ _).trans ?_
  exact_mod_cast ENNReal.toReal_mono (by simp) (source_bad_le δ P stmt wit hashTable)

end DuplexSpongeFS.CompletenessError

end
