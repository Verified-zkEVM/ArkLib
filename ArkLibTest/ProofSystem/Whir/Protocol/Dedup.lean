/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
import ArkLibTest.ProofSystem.Whir.Protocol

/-!
# Count-indexed batching after deduplication

Tests of `ArkLib.ProofSystem.Whir.Protocol` over `ZMod 17`. The two draws `[0, 0]` and `[0, 1]`
leave one and two distinct reads. The schedule shifts the seed by the actual number of claims,
including the input claim. We compare the batched value against the unpadded `batchSeedFor`
and recover the message through the scalar closing fold.

## References

* `ArkLib.ProofSystem.Whir.Protocol`: the protocol under test.
-/

namespace WhirProtocolTest.Dedup

open Whir Interactive Interactive.Choreo Interaction OracleComp

private instance : Fact (Nat.Prime 17) := ⟨by decide⟩

/-- Two positions distinguish repeated draws from distinct draws. -/
abbrev D : FinDomain := ⟨Fin 2⟩

/-- The old word evaluates the linear polynomial at zero and one. -/
def dom : Fin 2 ↪ F17 := ⟨fun i => (i.val : F17), by decide⟩

/-- The old word has a single row of length two. -/
def E : ProductEncoding F17 1 D.carrier := ProductEncoding.monomial dom 1

/-- Translate the common seed by the number of pending claims before taking its powers. -/
def schedule (t : ℕ) : BatchSchedule F17 F17 t :=
  (BatchSchedule.power F17 t).reseed (Equiv.addRight (t : F17))

/-- Read each drawn position once, preserving the order of the last occurrences. -/
def order : PositionOrder (PositionSampler.dedup (Fin 2) 2) :=
  ⟨fun c => (List.ofFn c).dedup, fun _ => rfl⟩

/-- Commit two constant rows and batch at the count determined by the position draw. -/
abbrev level : LevelSpec F17 0 1 E.toEvaluableCode OnePoint.code where
  R := FoldingRound.scalar F17 (Fin 2) 1
  dom := dom
  OodChal := F17
  OodIdx := Unit
  ood := OutOfDomainSample.monomial dom 1
  oodIdx := []
  oodMode := .none
  PosChal := Fin 2 → Fin 2
  sampler := PositionSampler.dedup (Fin 2) 2
  order := order
  replyMode := .none
  BatchChal := F17
  arity := 3
  batch := BatchSchedule.power F17 3
  batchMode := .count schedule

/-- Close the two constant rows by one scalar fold and a full read. -/
abbrev close : CloseSpec F17 1 OnePoint.code where
  work := OnePoint.code
  R := OnePoint.level.R
  dom := OnePoint.dom
  PosChal := Unit
  sampler := PositionSampler.full Unit
  order := OnePoint.order
  checkMode := .direct
  CheckChal := F17
  checkArity := 1
  checkBatch := BatchSchedule.power F17 1
  terminalMode := .direct

/-- The complete protocol includes the variable-count level and the scalar closing fold. -/
abbrev config : WhirSpec F17 D 0 E.toEvaluableCode where
  Df := OnePoint.D
  kf := 1
  nf := 0
  Cf := OnePoint.code
  levels := .cons level (.nil OnePoint.code)
  close := close

/-- The sample is nonempty and agreement at the new word determines both constant rows. -/
def levelBounds : LevelBounds level 1 1 where
  E := E
  estimates := ⟨fun _ => 1, 1⟩

/-- The closing fold has the same bounds as the scalar round on one point. -/
def closeBounds : CloseBounds close 1 where
  E := OnePoint.E
  estimates := ⟨0, fun _ => 1⟩

/-- Both words use threshold one. -/
def bounds : WhirBounds config 1 where
  levels := ⟨1, levelBounds, ()⟩
  close := closeBounds

/-- The shifted schedule is zero evading for either number of reads. -/
theorem level_secure : LevelSecurity level levelBounds (zeroErrors.levels 0) where
  threshold _ h := nomatch h
  encoding := rfl
  dom := rfl
  card := by change 2 ≤ Fintype.card (Fin 2); simp
  claimSoundness _ h := nomatch h
  mca _ h := nomatch h
  witnessLift _ h := nomatch h
  rowLift _ h := nomatch h
  foldList _ h := nomatch h
  newList := OnePoint.unique 1
  unique _ := le_rfl
  coversIdx h := nomatch h
  collision h := nomatch h
  miss good h := by
    change good.card < 1 at h
    have hm : level.sampler.missCount ∅ = 0 := by decide
    rw [Finset.card_eq_zero.mp (Nat.lt_one_iff.mp h), hm]
    simp [zeroErrors]
  zeroEvading := fun p =>
    (BatchSchedule.power_isZeroEvading p.batchInput.1.claims.length).reseed
      (Equiv.addRight (p.batchInput.1.claims.length : F17))
  reachable _ _ _ := trivial

/-- The closing fold is secure with no exceptional challenge. -/
theorem close_secure : CloseSecurity close closeBounds zeroErrors.close where
  threshold := OnePoint.level_secure.threshold
  encoding := rfl
  dom := rfl
  claimSoundness := OnePoint.level_secure.claimSoundness
  mca := OnePoint.level_secure.mca
  lift j hj := FoldingRound.SupportedLift.full close.R OnePoint.E j 0 1 rfl
    OnePoint.level_secure.card (OnePoint.level_secure.rowLift j hj)
    (OnePoint.level_secure.witnessLift j hj)
  foldList := OnePoint.level_secure.foldList
  miss := OnePoint.level_secure.miss
  zeroEvading h := by cases h
  reachable h := by cases h

/-- The variable-count level and closing fold satisfy the composed security hypotheses. -/
theorem secure : WhirSecurity config bounds zeroErrors :=
  ⟨⟨level_secure, trivial⟩, close_secure⟩

/-- Every draw fits the selected schedule, including the draw with a repeated position. -/
theorem complete : WhirComplete config 2 := by
  refine ⟨1, ⟨1, ?_, rfl⟩, ⟨⟨OnePoint.E, rfl, rfl, FoldingRound.scalar_complete OnePoint.E⟩,
    le_rfl, by intro h; cases h⟩⟩
  exact ⟨⟨E, rfl, rfl, FoldingRound.scalar_complete E⟩, le_rfl,
    fun _ _ _ w h => (Nat.not_le.mpr w.isLt h).elim, fun _ => trivial⟩

open scoped ENNReal

/-- At most two distinct reads contribute at most two bad seeds to the batch. -/
theorem batch_bound : levelBatchError level 1 ≤ batchError (BatchSchedule.power F17 3) 1 := by
  change (⨆ ch, batchError (schedule (level.claimCount ch)) 1) ≤ _
  refine iSup_le fun ch => ?_
  have h : level.claimCount ch - 1 ≤ 2 := by
    change 1 + (order.order ch).length - 1 ≤ 2
    rw [Nat.add_sub_cancel_left]
    exact (PositionSampler.dedup_missBound (ι := Fin 2) 2).card_sample_le ch
  simp only [batchError, evasionError, Nat.cast_one, one_mul]
  apply ENNReal.ofReal_le_ofReal
  apply Rat.cast_le.mpr
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply Nat.cast_le.mpr
  change (level.claimCount ch - 1) * 1 ≤ 2
  rwa [Nat.mul_one]

/-- Both batch sizes give a nontrivial composed error bound. -/
theorem error_lt_one : whirErrorSum config bounds zeroErrors < 1 := by
  change levelErrorSum level levelBounds (zeroErrors.levels 0) + 0 +
    closeErrorSum close closeBounds zeroErrors.close < 1
  simp only [levelErrorSum, closeErrorSum, Finset.sum_fin_eq_sum_range, Finset.sum_range_one,
    Finset.sum_range_zero, splitRoundSum, foldChalError]
  change (0 + 0 + 0 + levelBatchError level 1) + 0 +
    (0 + (0 + (1 : ℕ) * (2 : ℕ) / Fintype.card F17) + 0 + 0 + 0) < (1 : ℝ≥0∞)
  refine lt_of_le_of_lt (add_le_add (add_le_add (add_le_add le_rfl batch_bound) le_rfl)
    le_rfl) ?_
  norm_num [batchError, evasionError, BatchSchedule.power_evasionProbBound, F17, ZMod.card,
    ENNReal.ofReal_div_of_pos]
  rw [← ENNReal.add_div, ENNReal.div_lt_iff (by norm_num) (by norm_num)]
  norm_num

/-- Keep the common batching seed fixed at one and vary only the position draw. -/
def levelDraw (ch : Fin 2 → Fin 2) (c : ChallengeNode oracleRoles (whirLevelsSpec config.levels)) :
    Id (challengeSpec oracleRoles (whirLevelsSpec config.levels) c) :=
  match c with
  | ⟨.inl _, h⟩ => nomatch h
  | ⟨.inr ⟨_, .inl _⟩, _⟩ => pure ch
  | ⟨.inr ⟨_, .inr ⟨_, .inl _⟩⟩, _⟩ => pure (1 : F17)
  | ⟨.inr ⟨_, .inr ⟨_, .inr ⟨_, n⟩⟩⟩, _⟩ => nomatch n

/-- The closing challenge is one, so extraction must recover the other coefficient. -/
def challenges (ch : Fin 2 → Fin 2) :
    QueryImpl (challengeSpec oracleRoles (whirSpec config)) Id where
  toFun := combineDraw oracleRoles (whirLevelsSpec config.levels) (fun _ => closeSpec close)
    (levelDraw ch) fun _ c => simulateQ verifierCoins17 (uniformDraw (closeSpec close) c)

/-- The input polynomial has coefficients four and nine. -/
def word : (wordSlot F17 D.carrier 0).bundle.Data :=
  E.toEvaluableCode.interleavedWord 0 OnePoint.message

/-- The unpadded schedule on the exact read claims, using the shifted seed. -/
def reference (ch : Fin 2 → Fin 2) : F17 :=
  let cls := OnePoint.claim :: (order.order ch).map fun i =>
    (⟨E.toEvaluableCode.colWeight i, word i 0⟩ : LinearClaim F17 1)
  let stage := batchSeedFor (O := OracleBundle.empty) (W := Unit) (C := fun _ => F17)
    (BatchSchedule.power F17) cls
  ((stage ()).eval () ⟨1 + (cls.length : F17), ⟨⟩⟩).2.1.value

/-- Check acceptance, agreement with the unpadded stage, and extraction on the honest run. -/
def run (ch : Fin 2 → Fin 2) : ℕ × F17 × Bool × Bool × Bool :=
  let result := simulateQ (coins17 + challenges ch)
    ((Choreo.oracleReduction (whir config)).runOutcome OnePoint.claim word OnePoint.message)
  let tr := result.1
  let sp := Generic.Transcript.split (whirLevelsSpec config.levels) (fun _ => closeSpec close) tr
  let v := ((whirLevels config.levels OnePoint.claim).eval word sp.1).2.1.value
  let state := whirKnowledgeStateFunction config bounds zeroErrors.mark secure.terminal
  (level.claimCount tr.2.1, v, result.2.2.isSome, decide (v = reference ch),
    decide (state.extractAlong (OnePoint.claim, word) tr () = some OnePoint.message))

-- One read uses seed three, while two reads use seed four.
/-- info: [(2, 14, true, true, true), (3, 5, true, true, true)] -/
#guard_msgs in
#eval [run ![0, 0], run ![0, 1]]

/--
info: 'WhirProtocolTest.Dedup.complete' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms complete

/--
info: 'WhirProtocolTest.Dedup.secure' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms secure

/--
info: 'WhirProtocolTest.Dedup.batch_bound' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms batch_bound

/--
info: 'WhirProtocolTest.Dedup.error_lt_one' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms error_lt_one

/--
info: 'Whir.oodStage_oracles' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Whir.oodStage_oracles

/--
info: 'Whir.replyStageKnowledgeStateFunction_extractAlong' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Whir.replyStageKnowledgeStateFunction_extractAlong

/--
info: 'Whir.seedClaims_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Whir.seedClaims_eq

/--
info: 'Whir.batchStageKnowledgeStateFunction_extractAlong' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Whir.batchStageKnowledgeStateFunction_extractAlong

/--
info: 'Whir.batchStageKnowledgeStateFunction_boundedAt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Whir.batchStageKnowledgeStateFunction_boundedAt

end WhirProtocolTest.Dedup

/-! ## Count-dependent sampling and batching guarantees -/

/--
info: 'Whir.oodStage_perfectlyComplete' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Whir.oodStage_perfectlyComplete

/--
info: 'Whir.replyStage_perfectlyComplete' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Whir.replyStage_perfectlyComplete

/--
info: 'Whir.oodStageKnowledgeStateFunction_extractAlong' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Whir.oodStageKnowledgeStateFunction_extractAlong

/--
info: 'Whir.oodStageKnowledgeStateFunction_locallyBounded' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Whir.oodStageKnowledgeStateFunction_locallyBounded

/--
info: 'Whir.oodStageError_sum_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Whir.oodStageError_sum_le

/--
info: 'Whir.readPhaseError_sum_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Whir.readPhaseError_sum_le

/--
info: 'Whir.readPhaseKnowledgeStateFunction_boundedAt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Whir.readPhaseKnowledgeStateFunction_boundedAt

/--
info: 'Whir.LevelPrefix.claims_length' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Whir.LevelPrefix.claims_length

/--
info: 'Whir.BatchSchedule.IsZeroEvading.project' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Whir.BatchSchedule.IsZeroEvading.project

/--
info: 'Whir.BatchSchedule.uniformProjection_equiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Whir.BatchSchedule.uniformProjection_equiv

/--
info: 'Whir.BatchSchedule.IsZeroEvading.reseed' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Whir.BatchSchedule.IsZeroEvading.reseed

/--
info: 'Whir.BatchSchedule.UniformProjection.evasionProbBound_project' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Whir.BatchSchedule.UniformProjection.evasionProbBound_project

/--
info: 'Whir.batchStage_count_project' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Whir.batchStage_count_project
