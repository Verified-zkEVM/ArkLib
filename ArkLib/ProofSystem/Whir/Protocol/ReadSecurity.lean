/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import ArkLib.ProofSystem.Whir.Protocol.BatchSecurity
public import ArkLib.ProofSystem.Whir.Protocol.SampleSecurity

/-!
# The read phase of ordinary and overflow levels

Both transitions use the same sample, position, reply and batch proofs. Their column reads
differ because the verifier subtracts the high coefficients in an overflow level. The read
state function relates those columns to the virtual word at the sampled positions.

## Main definitions

* `Whir.replyStageKnowledgeStateFunction` keeps the pending claims when adding positions.
* `Whir.readPhaseSpec` describes the moves of the five stages.
* `Whir.readPhase` and `Whir.readPhaseKnowledgeStateFunction` compose the five stages.
* `Whir.readPhaseError` assigns the sampling, miss and seed errors to their challenges.

## Main statements

* `Whir.replyStageKnowledgeStateFunction_extractAlong` and
  `Whir.readPhaseKnowledgeStateFunction_extractAlong` preserve the message.
* `Whir.readPhaseKnowledgeStateFunction_boundedAt` needs a seed bound only after a prefix
  that the verifier can reach.

## References

* [Arnon, G., Chiesa, A., Fenzi, G., and Yogev, E., *WHIR: Reed–Solomon Proximity Testing
  with Super-Fast Verification*][ACFY24]
-/

@[expose] public section

namespace Whir

open Interactive Interactive.Choreo OracleComp PFunctor
open scoped Interactive.Choreo.ProtocolNotation ENNReal

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {ι ι' : Type}
  [Fintype ι] [Fintype ι'] {k' c' : ℕ} (k : ℕ) (R : FoldingRound F ι (k' + c'))
  (C : EvaluableCode F (k' + c') ι) (D : EvaluableCode F c' ι') (A A' : ℕ)
  (V : List (R.PreChal × R.Chal) → (readOracles F ι ι' k k').Data → ι → F)
  (replyMode : ReplyMode)

/-- A reply extends the statement with the sampled positions and optionally the expected
symbols. The positions relation depends only on the pending claims and history. -/
def replyStageKnowledgeStateFunction :
    (oracleVerifier (replyStage (R := R) (B := readOracles F ι ι' k k') C replyMode)
      ).KnowledgeStateFunction (W := fun _ _ => (Fin (2 ^ (k' + c')) → F))
      (positionsOutRel (X := ReadStmt R) D k' A' (fun y => y.2.2) (fun y => y.1.claims) C
        (fun y => V y.1.history y.2))
      (fun _ _ => readInRel (B := readOracles F ι ι' k k') R D A' (fun y => y.2.2) C
        (fun y => V y.1.history y.2)) := by
  cases replyMode with
  | none =>
    exact badEventsKnowledgeStateFunction (replyStage (R := R) C .none) _ _
      (fun _ => .done) (fun _ _ w => w) (fun _ _ _ _ h => .inl h)
  | announce =>
    let K := fun st : ReadStmt R => replyKnowledgeStateFunction (B := readOracles F ι ι' k k') C
      (fun x w => positionsOutRel (X := ReadStmt R) (B := readOracles F ι ι' k k')
        D k' A' (fun y => y.2.2) (fun y => y.1.claims) C (fun y => V y.1.history y.2)
        ((st, x.1), x.2) w)
    refine (KnowledgeStateFunction.comapFamily K
      (fun x : (ReadStmt R × List ι) × (readOracles F ι ι' k k').Data => x.1.1)
      (fun x => (x.1.2, x.2))).restrictOutput ?_
    rintro x ⟨syms, ⟨⟩⟩ w h
    exact (oracleVerifier_validAcceptance_iff _ _ _ _ _).mpr
      ⟨fun _ hmem => (nomatch hmem), ((oracleVerifier_validAcceptance_iff _ _ _ _ _).mp h).2⟩

omit [Fintype ι] in
/-- Neither reply mode changes the extracted message. -/
theorem replyStageKnowledgeStateFunction_extractAlong
    (x : (ReadStmt R × List ι) × (readOracles F ι ι' k k').Data)
    (tr : OracleTranscript (replyStageSpec F replyMode))
    (w : (Fin (2 ^ (k' + c')) → F)) :
    (replyStageKnowledgeStateFunction k R C D A' V replyMode).extractAlong x tr w = some w := by
  cases replyMode with
  | none =>
    unfold replyStageKnowledgeStateFunction
    erw [badEventsKnowledgeStateFunction_extractAlong]
  | announce =>
    obtain ⟨syms, ⟨⟩⟩ := tr
    exact replyKnowledgeStateFunction_extractAlong (B := readOracles F ι ι' k k') C
      (fun z w => positionsOutRel (X := ReadStmt R) (B := readOracles F ι ι' k k')
        D k' A' (fun y => y.2.2) (fun y => y.1.claims) C (fun y => V y.1.history y.2)
        ((x.1.1, z.1), z.2) w) (x.1.2, x.2) ⟨syms, ⟨⟩⟩ w

omit [Fintype ι] in
private theorem replyBound (x : (ReadStmt R × List ι) × (readOracles F ι ι' k k').Data)
    (v : UniformChallenges (replyStageSpec F replyMode)) :
    (replyStageKnowledgeStateFunction k R C D A' V replyMode).BoundedAt ⟨v.draw⟩
      (fun _ => 0) x := by
  cases replyMode with
  | none =>
    unfold replyStageKnowledgeStateFunction
    refine boundedAt_badEventsKnowledgeStateFunction _ _ _ _ _ _ _ ?_
    trivial
  | announce =>
    unfold replyStageKnowledgeStateFunction
    refine KnowledgeStateFunction.BoundedAtPrefixDraw.restrictOutput ?_
    exact KnowledgeStateFunction.boundedAt_of_prEvent_eq _
      (draw := ⟨uniformDraw (replySpec F)⟩) (draw' := ⟨v.draw⟩)
      (fun c event => UniformChallenges.prEvent_draw_eq HasUniformChallenges.uniform v c event)
      (replyKnowledgeStateFunction_locallyBounded (B := readOracles F ι ι' k k') C
        (fun z w => positionsOutRel (X := ReadStmt R) (B := readOracles F ι ι' k k')
          D k' A' (fun y => y.2.2) (fun y => y.1.claims) C (fun y => V y.1.history y.2)
          ((x.1.1, z.1), z.2) w) (x.1.2, x.2))

variable {Ch Idx Pos Seed : Type} {t : ℕ} {sampler : PositionSampler ι Pos}
  (S : OutOfDomainSample F (k' + c') Ch Idx) (idx : List Idx) (mode : OodMode)
  (order : PositionOrder sampler)
  (read : OracleScript (ReadStmt R) (readOracles F ι ι' k k') (ReadStmt R)
    (readOracles F ι ι' k k') readSpec
      (Fin (2 ^ (k' + c')) → F) (Fin (2 ^ (k' + c')) → F))
  (B : BatchSchedule F Seed t) (batchMode : BatchMode F Seed)

/-- Transcript of the five stages from a folded claim to a batched claim. -/
abbrev readPhaseSpec (F Ch Pos Seed : Type) (len : ℕ) (mode : OodMode) (rm : ReplyMode) :=
  FreeM.append (oodStageSpec F Ch len mode) fun _ =>
  FreeM.append (positionsSpec Pos) fun _ =>
  FreeM.append (replyStageSpec F rm) fun _ =>
  FreeM.append readSpec fun _ => batchStageSpec Seed

/-- The common read phase, parameterized by the script that computes the column claims. -/
def readPhase :
    OracleScript (FoldStmt R (k' + c')) (readOracles F ι ι' k k')
      (LinearClaim F (k' + c')) (wordSlot F ι' k').bundle
      (readPhaseSpec F Ch Pos Seed idx.length mode replyMode)
      (Fin (2 ^ (k' + c')) → F) (Fin (2 ^ (k' + c')) → F) :=
  protocol
    input fs
    run st ← oodStage S idx mode
    run sp ← positions order
    run rs ← replyStage C replyMode
    run ss ← read
    run batchStage B batchMode

variable (hi : 0 < mode.samples → CoversIdx idx)
  (hu : mode.samples = 0 → ∀ g, (candidates D k' A' g).card ≤ 1)
  (K : (oracleVerifier read).KnowledgeStateFunction (W := fun _ _ => (Fin (2 ^ (k' + c')) → F))
    (readInRel (B := readOracles F ι ι' k k') R D A' (fun y => y.2.2) C
        (fun y => V y.1.history y.2))
    (fun _ _ => readOutRel (B := readOracles F ι ι' k k') R D A' (fun y => y.2.2)))

/-- The sample stage establishes the position relation. The reply adapter retains the claims,
and the column proof establishes the input relation of the selected batch schedule. -/
def readPhaseKnowledgeStateFunction :
    (oracleVerifier (readPhase k R C replyMode S idx mode order read B batchMode)
      ).KnowledgeStateFunction (W := fun _ _ => (Fin (2 ^ (k' + c')) → F))
      (sampleInput R C A V)
      (fun _ _ => batchOutRel (O := (wordSlot F ι' k').bundle) D k' A' (fun y => y.2)) :=
  bindKnowledgeStateFunction (oodStage S idx mode) _
    (oodStageKnowledgeStateFunction R C A V S idx D A' (fun y => y.2) mode hi
      (fun h o => hu h o.2)) <|
  bindKnowledgeStateFunction (positions order) _
    (positionsKnowledgeStateFunction (X := ReadStmt R) (B := readOracles F ι ι' k k')
      order D k' A' (fun y => y.2.2) (fun y => y.1.claims) C A (fun y => V y.1.history y.2)) <|
  bindKnowledgeStateFunction (replyStage C replyMode) _
    (replyStageKnowledgeStateFunction k R C D A' V replyMode) <|
  bindKnowledgeStateFunction read (batchStage B batchMode) K
    (batchStageKnowledgeStateFunction k R D A' B batchMode)

/-- A column proof that preserves the message gives the same extractor for the read phase. -/
theorem readPhaseKnowledgeStateFunction_extractAlong
    (hk : ∀ x tr w, K.extractAlong x tr w = some w)
    (x : FoldStmt R (k' + c') × (readOracles F ι ι' k k').Data)
    (tr : OracleTranscript (readPhaseSpec F Ch Pos Seed idx.length mode replyMode))
    (w : (Fin (2 ^ (k' + c')) → F)) :
    (readPhaseKnowledgeStateFunction k R C D A A' V replyMode S idx mode order read B batchMode
      hi hu K).extractAlong x tr w = some w := by
  unfold readPhaseKnowledgeStateFunction
  erw [bindKnowledgeStateFunction_extractAlong_split, bindKnowledgeStateFunction_extractAlong_split,
    bindKnowledgeStateFunction_extractAlong_split, bindKnowledgeStateFunction_extractAlong_split,
    batchStageKnowledgeStateFunction_extractAlong]
  simp only [Option.bind_some, hk]
  erw [replyStageKnowledgeStateFunction_extractAlong]
  simp only [Option.bind_some]
  erw [positionsKnowledgeStateFunction_extractAlong]
  simp only [Option.bind_some]
  exact oodStageKnowledgeStateFunction_extractAlong R C A V S idx D A' (fun y => y.2)
    mode hi _ x _ w

variable [Fintype Ch] [Fintype Idx] [Fintype Pos] [Fintype Seed]

/-- The three charges of the read phase occur at the samples, the positions and the seed. -/
noncomputable def readPhaseError (Pos Seed : Type) (size : ℕ) (miss b : ℝ≥0∞) :
    ChallengeNode oracleRoles (readPhaseSpec F Ch Pos Seed idx.length mode replyMode) → ℝ≥0∞ :=
  combineDraw (m := fun _ => ℝ≥0∞) oracleRoles (oodStageSpec F Ch idx.length mode) _
    (oodStageError S idx.length size mode) fun _ =>
  combineDraw (m := fun _ => ℝ≥0∞) oracleRoles (positionsSpec Pos) _ (fun _ => miss) fun _ =>
  combineDraw (m := fun _ => ℝ≥0∞) oracleRoles (replyStageSpec F replyMode) _ (fun _ => 0) fun _ =>
  combineDraw (m := fun _ => ℝ≥0∞) oracleRoles readSpec _ (fun _ => 0) fun _ =>
  combineDraw (m := fun _ => ℝ≥0∞) oracleRoles (batchSeedSpec Seed) _ (fun _ => b) fun _ _ => 0

omit [Fintype Seed] in
/-- The sample and position estimates hold at every input. Only reachable lists of pending
claims need a seed estimate. -/
theorem readPhaseKnowledgeStateFunction_boundedAt [DecidableEq ι]
    (size : ℕ) (miss b : ℝ≥0∞)
    (hc : 0 < mode.samples → S.CollisionBound)
    (hl : ∀ g, (candidates D k' A' g).card ≤ size)
    (hm : ∀ good : Finset ι, good.card < A →
      (sampler.missCount good : ℝ≥0∞) / Fintype.card Pos ≤ miss)
    (hk : ∀ v : UniformChallenges readSpec, K.LocallyBounded ⟨v.draw⟩ (fun _ => 0))
    (x : FoldStmt R (k' + c') × (readOracles F ι ι' k k').Data)
    (hb : ∀ ts ch tr (v : UniformChallenges (batchStageSpec Seed)),
      let st := ((oodStage (B := readOracles F ι ι' k k') S idx mode x.1).eval x.2 ts).2.1
      let rs := ((replyStage (B := readOracles F ι ι' k k') C replyMode
        (st, order.order ch)).eval x.2 tr).2.1
      (batchStageKnowledgeStateFunction k R D A' B batchMode).BoundedAt ⟨v.draw⟩
        (combineDraw (m := fun _ => ℝ≥0∞) oracleRoles (batchSeedSpec Seed)
          (fun _ => OracleProtocolSpec.done) (fun _ => b) fun _ _ => 0)
        ((read rs).eval x.2 ⟨⟩).2)
    (u : UniformChallenges (readPhaseSpec F Ch Pos Seed idx.length mode replyMode)) :
    (readPhaseKnowledgeStateFunction k R C D A A' V replyMode S idx mode order read B batchMode
      hi hu K).BoundedAt ⟨u.draw⟩ (readPhaseError replyMode S idx mode Pos Seed size miss b) x := by
  unfold readPhaseKnowledgeStateFunction readPhaseError
  refine boundedAt_bindKnowledgeStateFunction_uniform _ _ x
    (fun v => oodStageKnowledgeStateFunction_locallyBounded R C A V S idx D A' (fun y => y.2)
      mode hi (fun h o => hu h o.2) size hc (fun o => hl o.2) v.uniform x) (fun ts v => ?_) u
  rw [oracleAccepts_claim, oodStage_oracles]
  refine boundedAt_bindKnowledgeStateFunction_uniform _ _ _ ?_ (fun tp z => ?_) v.uniform
  · intro a
    obtain ⟨v'⟩ := a
    obtain ⟨inst, _, _⟩ := uniform_next v'
    refine KnowledgeStateFunction.boundedAt_of_prEvent_eq _
      (draw := ⟨uniformDraw (positionsSpec Pos)⟩) (draw' := ⟨v'.draw⟩)
      (fun c event => UniformChallenges.prEvent_draw_eq HasUniformChallenges.uniform v' c event) ?_
    exact positionsKnowledgeStateFunction_locallyBounded (X := ReadStmt R)
      (B := readOracles F ι ι' k k') order D k' A' (fun y => y.2.2) (fun y => y.1.claims)
      C A (fun y => V y.1.history y.2) hm _
  obtain ⟨ch, ⟨⟩⟩ := tp
  rw [oracleAccepts_claim, eval_positions]
  refine boundedAt_bindKnowledgeStateFunction_uniform _ _ _ (fun a => replyBound _ _ _ _ _ _ _
    _ a.uniform) (fun tr y => ?_) z.uniform
  rw [oracleAccepts_claim]
  have hr (m : ReplyMode) (st : ReadStmt R × List ι) (t : OracleTranscript (replyStageSpec F m)) :
      ((replyStage (B := readOracles F ι ι' k k') C m st).eval x.2 t).2.2 = x.2 := by
    cases m <;> rfl
  erw [hr]
  refine boundedAt_bindKnowledgeStateFunction_uniform _ _ _ (fun a => hk a.uniform _)
    (fun td a => ?_) y.uniform
  obtain ⟨⟩ := td
  rw [oracleAccepts_claim]
  exact hb ts ch tr a.uniform

end Whir
