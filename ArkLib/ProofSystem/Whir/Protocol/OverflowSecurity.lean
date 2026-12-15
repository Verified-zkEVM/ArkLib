/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import ArkLib.ProofSystem.Whir.Protocol.Overflow
public import ArkLib.ProofSystem.Whir.Protocol.SupportedFold

/-!
# Knowledge soundness of split WHIR transitions

The extractor restores the clear high coefficients before lifting through the folds.
Direct transitions restrict the search to supported rows. Randomized transitions use the
padding challenge to rule out spurious coefficients.

No instance uses overflow levels yet (see `ArkLib.ProofSystem.Whir.Protocol.Overflow`).

## Main definitions

* `Whir.OverflowSecurity` gives the hypotheses for each mode.
* `Whir.overflowExtract` reconstructs the committed message.

## Main statements

* `Whir.overflowStepKnowledgeStateFunction_extractAlong` identifies the extractor.
* `Whir.overflowStep_rbrKnowledgeSoundness` gives the local security guarantee.
* `Whir.overflowRbrError_sum_le` bounds the error on every path.

## References

* [Arnon, G., Chiesa, A., Fenzi, G., and Yogev, E., *WHIR: Reed–Solomon Proximity Testing
    with Super-Fast Verification*][ACFY24]
-/

@[expose] public section

namespace Whir

open Interactive Interactive.Choreo OracleComp PFunctor
open scoped ENNReal

section Overflow

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]
  {ι ι' : Type} [Fintype ι] [DecidableEq ι] [Fintype ι']
  {n k k' c' ℓ Ain Aout : ℕ} {C₀ : EvaluableCode F n ι} {C' : EvaluableCode F c' ι'}
  (L : OverflowSpec F k k' ℓ C₀ C')

/-- Thresholds and list sizes for the working code, low commitment and sampled columns. -/
structure OverflowBounds (L : OverflowSpec F k k' ℓ C₀ C') (Ain Aout : ℕ) where
  /-- Maximum working row degree. -/
  d : ℕ
  /-- Maximum candidate count before checking padding. -/
  padList : ℕ
  /-- Per-round input list sizes. -/
  foldList : ℕ → ℕ
  /-- Maximum candidate count for the low commitment. -/
  listSize : ℕ

/-- The threshold at each fold of the working buffer. -/
def OverflowBounds.thr {L : OverflowSpec F k k' ℓ C₀ C'} (_P : OverflowBounds L Ain Aout)
    (j : ℕ) : ℕ := foldThr Ain k L.R.loss j

/-- Direct folds grow the support from the committed width to the transmitted width.
Randomized folds search the full working buffer and check padding at the end. -/
def OverflowSpec.support : PaddingMode → ℕ → ℕ
  | .direct, 0 => 2 ^ (k' + c') + ℓ
  | .direct, j + 1 => 2 ^ n + (k - (j + 1)) * L.R.growth
  | .randomized, _ => 2 ^ L.p

/-- The low claim list before batching, including all the sampled and corrected columns. -/
def overflowPending (fs : FoldStmt L.R L.p) (high : Fin ℓ → F) (st : ReadStmt L.lowR)
    (f : (wordSlot F ι k).bundle.Data) (ch : L.PosChal) : ReadStmt L.lowR :=
  let pos := L.order.order ch
  ⟨[], pos, none, st.claims ++ L.claims fs high pos (f ∘ pos.get)⟩

/-- Working candidates lift through the folds. Zero evasion holds on the low claims at every
prefix, and the samples isolate the low candidate and check agreement with the old word.

In the `direct` padding mode, `lift` asks for `SupportedLift` at partial width, which the affine
folds can fail (see `PaddingMode.direct`). The `randomized` mode asks for it at full width. -/
structure OverflowSecurity (P : OverflowBounds L Ain Aout) (e : StageErrors) : Prop where
  /-- Enough positions agree after each fold to decode despite the possible losses. -/
  threshold : ∀ j < k, 2 ^ L.p + L.R.loss ≤ P.thr j
  /-- A zero-extended input row has its committed encoding. -/
  encoding : ∀ u, L.E.toEvaluableCode.enc (extendZero (pow_le_of_width L.width) u) = C₀.enc u
  /-- Each old word has at most the declared number of working candidates. -/
  padList : L.padding = .randomized →
    ∀ f, (candidates L.E.toEvaluableCode k Ain f).card ≤ P.padList
  /-- A direct lift reaches the original row support, even for a zero-round transition. -/
  initialSupport : L.padding = .direct → L.support .direct k ≤ 2 ^ n
  /-- Each fold preserves false claims except on its bad challenges. -/
  claimSoundness : ∀ j < k, L.R.ClaimSoundness j
  /-- Each round satisfies its agreement bound. -/
  mca : ∀ j < k, L.R.McaEstimate L.E.dom j P.d (P.thr j) e
  /-- Outside the exceptional set a folded witness lifts. -/
  lift : ∀ j < k, L.R.SupportedLift L.E j P.d (P.thr j)
    (L.support L.padding (j + 1)) (L.support L.padding j)
  /-- Each input candidate list respects its bound. -/
  foldList : ∀ j < k, ∀ y : FoldStmt L.R (j + 1 + L.p) × (wordSlot F ι k).bundle.Data,
    (candidates L.E.toEvaluableCode (j + 1) (P.thr (j + 1))
      (foldWord L.R L.E.dom (j + 1) y)).card ≤ P.foldList j
  /-- Every new word has at most the declared number of candidates. -/
  newList : ∀ g, (candidates C' k' Aout g).card ≤ P.listSize
  /-- With no sample the low list is already unique. -/
  unique : L.oodMode.samples = 0 → P.listSize ≤ 1
  /-- Every answer index is checked when sampling. -/
  coversIdx : 0 < L.oodMode.samples → CoversIdx L.oodIdx
  /-- Collision bound of the enabled sampler. -/
  collision : 0 < L.oodMode.samples → L.ood.CollisionBound
  /-- Below threshold, every sample lies in `good`, equivalently the sampler misses its
  complement, with probability at most `missErr`. -/
  miss : ∀ good : Finset ι, good.card < P.thr 0 →
    (L.sampler.missCount good : ℝ≥0∞) / Fintype.card L.PosChal ≤ e.missErr
  /-- A nonzero reachable vector evades the schedule only with its declared error. -/
  zeroEvading : L.batch.IsZeroEvading
  /-- Reachability concerns only candidates of the committed word on the actual prefix. -/
  reachable : ∀ (cl : LinearClaim F (k + n)) r tf high (o : (readOracles F ι ι' k k').Data)
      ts ch, ∀ m ∈ candidates C' k' Aout o.2,
    let fs := foldLoopEval L.R k ⟨L.initial cl L.padding r, []⟩ tf
    let st := ((oodStage (B := readOracles F ι ι' k k') L.ood L.oodIdx L.oodMode
      (L.start fs high)).eval o ts).2.1
    L.batch.Reachable fun i =>
      (LinearClaim.nth ((overflowPending L fs high st o.1 ch).claims.take L.arity) i).error m

variable (P : OverflowBounds L Ain Aout)

/-- The virtual old word, folded and corrected for the high coefficients. -/
def overflowVirtual (fs : FoldStmt L.R L.p) (high : Fin ℓ → F)
    (x : ReadStmt L.lowR × (readOracles F ι ι' k k').Data) (y : ι) : F :=
  L.value fs high y (x.2.1 y)

/-- Direct preparation has no bad event. Randomized preparation can hide a padding error. -/
def paddingEvents (A : ℕ) (x : LinearClaim F (k + n) × (wordSlot F ι k).bundle.Data) :
    (m : PaddingMode) → BadEventTree oracleRoles (paddingSpec F m)
  | .direct => .done
  | .randomized => batchSeedBadEvents (O := (wordSlot F ι k).bundle) L.padBatch
      L.E.toEvaluableCode k A (fun y => y.2) (L.padClaims x.1, x.2)

/-- Events for optional padding, folds, low samples, old reads and the final batch. -/
def overflowBadEvents (mark : ℕ → ℝ≥0∞ → Prop)
    (x : LinearClaim F (k + n) × (wordSlot F ι k).bundle.Data) :
    BadEventTree oracleRoles (overflowSpec L) :=
  (BadEventTree.none OracleProtocolSpec.done).append fun _ =>
  (paddingEvents L Ain x L.padding).append fun t =>
  let cb := L.initial x.1 L.padding t
  (foldLoopBadEvents L.R L.E P.d P.thr L.E.dom mark k (⟨cb, []⟩, x.2)).append fun tf =>
  let fs := foldLoopEval L.R k ⟨cb, []⟩ tf
  (BadEventTree.none OracleProtocolSpec.done).append fun _ =>
  (BadEventTree.none (commitOverflowSpec F ι' k' ℓ)).append fun tc =>
  let high := tc.2.1
  let o : (readOracles F ι ι' k k').Data := (x.2, tc.1)
  (oodStageBadEvents L.ood L.oodIdx C' Aout (fun y : (readOracles F ι ι' k k').Data => y.2)
    L.oodMode ([(L.start fs high).claim], o)).append fun ts =>
  let st := ((oodStage (B := readOracles F ι ι' k k') L.ood L.oodIdx L.oodMode
    (L.start fs high)).eval o ts).2.1
  (positionsBadEvents L.order C' k' Aout
    (fun y : ReadStmt L.lowR × (readOracles F ι ι' k k').Data => y.2.2) (fun y => y.1.claims)
    L.lowCode (P.thr 0) (overflowVirtual L fs high) (st, o)).append fun tp =>
  (BadEventTree.none (replyStageSpec F L.replyMode)).append fun _ =>
  (BadEventTree.none readSpec).append fun _ =>
  batchStageBadEvents L.batch C' Aout (fun y : (readOracles F ι ι' k k').Data => y.2)
    .ofList (overflowPending L fs high st x.2 tp.1, o)

/-- Restore the high coefficients and implicit zeros, undo all folds and drop the padding. -/
def overflowExtract [LinearOrder ι]
    (x : LinearClaim F (k + n) × (wordSlot F ι k).bundle.Data)
    (tr : OracleTranscript (overflowSpec L)) (w : Fin (2 ^ (k' + c')) → F) :
    Fin (2 ^ (k + n)) → F :=
  let s := Generic.Transcript.split OracleProtocolSpec.done _ tr
  let t := Generic.Transcript.split (paddingSpec F L.padding) _ s.2
  let sp := Generic.Transcript.split (foldLoopSpec L.R k) _ t.2
  L.trim (supportedLoopExtract L.R L.E P.thr L.E.dom (L.support L.padding) k
    (⟨L.initial x.1 L.padding t.1, []⟩, x.2) sp.1 (L.rejoin w sp.2.2.1))

omit [Fintype F] [DecidableEq ι] [Fintype ι'] in
/-- The split commitment extractor supplies the supported prefix of the working buffer. -/
theorem overflowExtract_commit [LinearOrder ι]
    (x : LinearClaim F (k + n) × (wordSlot F ι k).bundle.Data)
    (tr : OracleTranscript (overflowSpec L)) (w : Fin (2 ^ (k' + c')) → F)
    (rel : FoldStmt L.R L.p × (wordSlot F ι k).bundle.Data →
      (Fin (2 ^ (k' + c') + ℓ) → F) → Prop) :
    let t := Generic.Transcript.split (paddingSpec F L.padding) _ tr
    let sp := Generic.Transcript.split (foldLoopSpec L.R k) _ t.2
    let tc : OracleTranscript (commitOverflowSpec F ι' k' ℓ) := ⟨sp.2.1, sp.2.2.1, ⟨⟩⟩
    let fs := foldLoopEval L.R k ⟨L.initial x.1 L.padding t.1, []⟩ sp.1
    ((commitOverflowKnowledgeStateFunction (B := (wordSlot F ι k).bundle) C' k' ℓ rel).extractAlong
      (fs, x.2) tc w).map (fun buf =>
        L.trim (supportedLoopExtract L.R L.E P.thr L.E.dom (L.support L.padding) k
          (⟨L.initial x.1 L.padding t.1, []⟩, x.2) sp.1 (extendZero L.size buf))) =
      some (overflowExtract L P x tr w) := by
  dsimp only
  rw [commitOverflowKnowledgeStateFunction_extractAlong]
  rfl

omit [DecidableEq ι] [Fintype ι'] in
/-- A direct lift has zero padding by construction. A randomized lift has zero padding
outside the batch event. In either case the original claim holds on the restricted vector. -/
private theorem padding_valid (mode : PaddingMode) (cl : LinearClaim F (k + n))
    (t : OracleTranscript (paddingSpec F mode)) (f : (wordSlot F ι k).bundle.Data)
    (v : Fin (2 ^ (k + L.p)) → F)
    (hw : mode = .direct → L.support .direct k ≤ 2 ^ n)
    (hv : wordRel L.E.toEvaluableCode k Ain (L.initial cl mode t, f) v)
    (hs : RowsSupportLT k (L.support mode k) v)
    (hb : ¬ (paddingEvents L Ain (cl, f) mode).Occurs t) :
    cl.Holds (L.trim v) ∧ L.pad (L.trim v) = v := by
  cases mode with
  | direct =>
    refine ⟨?_, extendZero_rows_restrict L.width k v (fun i j hj => hs i j ((hw rfl).trans hj))⟩
    have hc : (L.padClaims cl 0).Holds v := hv.2 _ (List.mem_singleton_self _)
    simp only [OverflowSpec.padClaims, Fin.cons_zero, LinearClaim.Holds, EvaluableWeight.inner,
      EvaluableWeight.dense, OverflowSpec.pad, OverflowSpec.trim, Function.comp_apply] at hc ⊢
    simp_rw [mul_comm _ (v _)] at hc ⊢
    rwa [extendZero_sum] at hc
  | randomized =>
    obtain ⟨r, ⟨⟩⟩ := t
    have hall := (allHold_or_combinedBad (pending := List.ofFn (L.padClaims cl)) hv.1
      (hv.2 _ (List.mem_singleton_self _))).resolve_right (fun h => hb (.inl h))
    exact (L.padClaims_iff cl v).mp (fun i => hall _ (List.mem_ofFn.mpr ⟨i, rfl⟩))

/-- A supported working witness restricts to an input witness for the same oracle. -/
theorem overflow_trim_word {e : StageErrors} (hs : OverflowSecurity L P e)
    (cl : LinearClaim F (k + n)) (t : OracleTranscript (paddingSpec F L.padding))
    (f : (wordSlot F ι k).bundle.Data) (v : Fin (2 ^ (k + L.p)) → F)
    (hv : wordRel L.E.toEvaluableCode k Ain (L.initial cl L.padding t, f) v)
    (hw : RowsSupportLT k (L.support L.padding k) v)
    (hb : ¬ (paddingEvents L Ain (cl, f) L.padding).Occurs t) :
    wordRel C₀ k Ain (cl, f) (L.trim v) := by
  obtain ⟨hc, he⟩ := padding_valid L L.padding cl t f v hs.initialSupport hv hw hb
  refine ⟨?_, by simpa [AllHold] using hc⟩
  have hm := hv.1
  rw [mem_candidates] at hm ⊢
  rw [← extendZero_interleavedWord L.width _ _ hs.encoding]
  change Ain ≤ (Finset.univ.filter fun i =>
    L.E.toEvaluableCode.interleavedWord k (L.pad (L.trim v)) i = f i).card
  rw [he]
  exact hm

/-- Direct preparation incurs no challenge error. -/
noncomputable def paddingCharge (size : ℕ) : PaddingMode → ℝ≥0∞
  | .direct => 0
  | .randomized => batchError L.padBatch size

omit [DecidableEq F] [Fintype ι] [DecidableEq ι] [Fintype ι'] in
/-- The padding charge occurs exactly once in randomized mode. -/
private theorem padding_sum (size : ℕ) (m : PaddingMode) (p : FreeM.Path (paddingSpec F m)) :
    ∑ _ ∈ challengeNodesOn oracleRoles (paddingSpec F m) p, paddingCharge L size m =
      paddingCharge L size m := by
  cases m with
  | direct => simp [paddingCharge]
  | randomized =>
    dsimp only [paddingSpec] at p ⊢
    obtain ⟨_, ⟨⟩⟩ := p
    rw [sum_challengeNodesOn_receiver (h := rfl), challengeNodesOn_pure, Finset.sum_empty,
      add_zero]

/-- The optional padding challenge, folds, low samples, old reads and final batch each
contribute their own node errors. -/
noncomputable def overflowRbrError (e : StageErrors) :
    ChallengeNode oracleRoles (overflowSpec L) → ℝ≥0∞ :=
  combineDraw (m := fun _ => ℝ≥0∞) oracleRoles OracleProtocolSpec.done _ (fun _ => 0) fun _ =>
  combineDraw (m := fun _ => ℝ≥0∞) oracleRoles (paddingSpec F L.padding) _
    (fun _ => paddingCharge L P.padList L.padding) fun _ =>
  combineDraw (m := fun _ => ℝ≥0∞) oracleRoles (foldLoopSpec L.R k) _
    (splitLoopError L.R k e P.foldList) fun _ =>
  combineDraw (m := fun _ => ℝ≥0∞) oracleRoles OracleProtocolSpec.done _ (fun _ => 0) fun _ =>
  combineDraw (m := fun _ => ℝ≥0∞) oracleRoles (commitOverflowSpec F ι' k' ℓ) _
    (fun _ => 0) fun _ =>
  combineDraw (m := fun _ => ℝ≥0∞) oracleRoles
    (oodStageSpec F L.OodChal L.oodIdx.length L.oodMode) _
    (oodStageError L.ood L.oodIdx.length P.listSize L.oodMode) fun _ =>
  combineDraw (m := fun _ => ℝ≥0∞) oracleRoles (positionsSpec L.PosChal) _
    (fun _ => e.missErr) fun _ =>
  combineDraw (m := fun _ => ℝ≥0∞) oracleRoles (replyStageSpec F L.replyMode) _
    (fun _ => 0) fun _ =>
  combineDraw (m := fun _ => ℝ≥0∞) oracleRoles readSpec _ (fun _ => 0) fun _ =>
  combineDraw (m := fun _ => ℝ≥0∞) oracleRoles (batchSeedSpec L.BatchChal) _
    (fun _ => batchError L.batch P.listSize) fun _ _ => 0

/-- The total error budget includes both sampling errors even when the low part is smaller
than the working message. -/
noncomputable def overflowErrorSum (e : StageErrors) : ℝ≥0∞ :=
  paddingCharge L P.padList L.padding +
    ∑ j : Fin k, splitRoundSum L.R e P.foldList j +
    oodStageErrorSum L.ood P.listSize L.oodMode + e.missErr + batchError L.batch P.listSize

omit [DecidableEq F] [Fintype ι] [DecidableEq ι] [Fintype ι'] in
/-- The sum of the errors on any path of a split commitment is at most its budget. -/
theorem overflowRbrError_sum_le (e : StageErrors) (path : FreeM.Path (overflowSpec L)) :
    ∑ c ∈ challengeNodesOn oracleRoles (overflowSpec L) path, overflowRbrError L P e c ≤
      overflowErrorSum L P e := by
  simp only [overflowRbrError, sum_challengeNodesOn_combineDraw, Finset.sum_const_zero, zero_add,
    add_zero, overflowErrorSum, add_assoc]
  have single {C : Type} (e : ℝ≥0∞) (p : FreeM.Path (positionsSpec C)) :
      ∑ _ ∈ challengeNodesOn oracleRoles (positionsSpec C) p, e ≤ e := by
    obtain ⟨_, ⟨⟩⟩ := p
    exact le_of_eq (by
      rw [sum_challengeNodesOn_receiver (h := rfl), challengeNodesOn_pure, Finset.sum_empty,
        add_zero])
  exact add_le_add (padding_sum L _ _ _).le (add_le_add (foldLoopError_sum_le _ _ _ _ _)
    (add_le_add (oodStageError_sum_le _ _ _ _ _) (add_le_add (single _ _) (single _ _))))

/-- The local bounds hold for every prefix, under any uniform implementation of the draws. -/
theorem overflowBadEvents_bounded (e : StageErrors) (hs : OverflowSecurity L P e)
    (x : LinearClaim F (k + n) × (wordSlot F ι k).bundle.Data)
    (u : UniformChallenges (overflowSpec L)) :
    (overflowBadEvents L P e.mark x).Bounded ⟨u.draw⟩ (overflowRbrError L P e) := by
  unfold overflowBadEvents overflowRbrError
  refine boundedUniform_append (fun _ => BadEventTree.bounded_none _) (fun _ => ?_) u
  refine boundedUniform_append ?_ (fun t => ?_)
  · generalize hm : L.padding = mode
    cases mode with
    | direct => exact fun _ => trivial
    | randomized =>
      intro v
      obtain ⟨inst, _, rfl⟩ := uniform_next v
      exact ⟨prob_batchSeedBad_le (O := (wordSlot F ι k).bundle) L.padBatch L.E.toEvaluableCode
        k Ain (fun y => y.2) (BatchSchedule.power_isZeroEvading _) (L.padClaims x.1, x.2)
        (fun _ _ => trivial) (hs.padList hm _), fun _ _ => trivial⟩
  refine boundedUniform_append
    (foldLoopBadEvents_bounded L.R L.E P.d Ain L.E.dom e P.foldList hs.mca
      hs.claimSoundness hs.foldList k le_rfl _) (fun tf => ?_)
  refine boundedUniform_append (fun _ => BadEventTree.bounded_none _) (fun _ => ?_)
  refine boundedUniform_append (fun _ => BadEventTree.bounded_none _) (fun tc => ?_)
  refine boundedUniform_append (oodStage_bounded (O := readOracles F ι ι' k k')
    L.ood L.oodIdx C' Aout (fun y => y.2) L.oodMode P.listSize hs.collision
    (fun y => hs.newList y.2) _) (fun ts => ?_)
  let fs := foldLoopEval L.R k ⟨L.initial x.1 L.padding t, []⟩ tf
  let o : (readOracles F ι ι' k k').Data := (x.2, tc.1)
  let st := ((oodStage (B := readOracles F ι ι' k k') L.ood L.oodIdx L.oodMode
    (L.start fs tc.2.1)).eval o ts).2.1
  refine boundedUniform_append ?_ (fun tp => ?_)
  · intro v
    obtain ⟨inst, _, rfl⟩ := uniform_next v
    exact ⟨prob_positionsBad_le (B := readOracles F ι ι' k k') (X := ReadStmt L.lowR)
      L.order C' k' Aout (fun y => y.2.2) (fun y => y.1.claims)
      L.lowCode _ (overflowVirtual L fs tc.2.1) hs.miss (st, o), fun _ _ => trivial⟩
  refine boundedUniform_append (fun _ => BadEventTree.bounded_none _) (fun _ => ?_)
  refine boundedUniform_append (fun _ => BadEventTree.bounded_none _) (fun _ v => ?_)
  rw [batchStageBadEvents]
  refine boundedUniform_append (c := fun _ => .done) ?_ (fun _ _ => trivial) v
  intro v
  obtain ⟨inst, _, rfl⟩ := uniform_next v
  let rs := overflowPending L fs tc.2.1 st x.2 tp.1
  exact ⟨prob_batchSeedOfListBad_le (O := readOracles F ι ι' k k') L.batch C' k' Aout
    (fun y => y.2.2) hs.zeroEvading (⟨rs.claims.take L.arity, List.length_take_le _ _⟩, o)
    (hs.reachable x.1 t tf tc.2.1 o ts tp.1) (hs.newList _), fun _ _ => trivial⟩

omit [Fintype F] [DecidableEq F] [Fintype ι] [DecidableEq ι] [Fintype ι'] in
/-- Optional replies leave the sampled positions and pending claims unchanged. -/
private theorem overflow_reply (mode : ReplyMode) (st : ReadStmt L.lowR)
    (o : (readOracles F ι ι' k k').Data) (pos : List ι)
    (tr : OracleTranscript (replyStageSpec F mode)) :
    let y := (replyStage (B := readOracles F ι ι' k k') L.lowCode mode (st, pos)).eval o tr
    y.2.2 = o ∧ y.2.1.claims = st.claims ∧ y.2.1.positions = pos := by
  cases mode <;> exact ⟨rfl, rfl, rfl⟩

omit [DecidableEq ι] in
/-- With a good position challenge, a unique low candidate satisfying the read claims
gives agreement at the working width. -/
private theorem overflow_close (fs : FoldStmt L.R L.p) (high : Fin ℓ → F)
    (st : ReadStmt L.lowR) (o : (readOracles F ι ι' k k').Data) (ch : L.PosChal)
    (w : Fin (2 ^ (k' + c')) → F)
    (hu : ¬ MultiCandidate C' k' Aout
      (fun y : ReadStmt L.lowR × (readOracles F ι ι' k k').Data => y.2.2)
      (fun y => y.1.claims) (st, o))
    (hp : ¬ (positionsBadEvents L.order C' k' Aout
      (fun y : ReadStmt L.lowR × (readOracles F ι ι' k k').Data => y.2.2)
      (fun y => y.1.claims) L.lowCode (P.thr 0) (overflowVirtual L fs high)
      (st, o)).Occurs ⟨ch, ⟨⟩⟩)
    (hc : w ∈ candidates C' k' Aout o.2)
    (ha : AllHold (overflowPending L fs high st o.1 ch).claims w) :
    AllHold st.claims w ∧ CloseTo L.E.toEvaluableCode (P.thr 0)
      (fun y => L.R.foldList (L.E.dom y) fs.history (o.1 y)) (L.rejoin w high) := by
  obtain ⟨hs, hr⟩ := (allHold_append _ _ _).mp ha
  have h := (positions_knowledgeTerminal L.order C' k' Aout
    (fun y : ReadStmt L.lowR × (readOracles F ι ι' k k').Data => y.2.2)
    (fun y => y.1.claims) L.lowCode (P.thr 0) (overflowVirtual L fs high) (st, o)
    ⟨ch, ⟨⟩⟩ w (.inl ⟨⟨hc, hs⟩, (L.claims_iff _ _ _ _ _).mp hr⟩)).resolve_right hp
  refine ⟨hs, (h.resolve_right hu).2.trans (Finset.card_le_card ?_)⟩
  intro y hy
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    (L.value_iff _ _ _ _ _).mp (Finset.mem_filter.mp hy).2⟩

/-- An accepted low witness lifts to a committed-width input witness unless a challenge
fails the padding, folding, sampling or final batching guarantee. -/
theorem overflowStep_knowledgeTerminal [LinearOrder ι] (mark : ℕ → ℝ≥0∞ → Prop)
    (hsec : ∃ e, OverflowSecurity L P e) (x : LinearClaim F (k + n) × (wordSlot F ι k).bundle.Data)
    (tr : OracleTranscript (overflowSpec L)) (w : Fin (2 ^ (k' + c')) → F)
    (hchk : ∀ chk ∈ ((overflowStep L x.1).eval x.2 tr).1, chk.holds = true)
    (hout : wordRel C' k' Aout ((overflowStep L x.1).eval x.2 tr).2 w) :
    wordRel C₀ k Ain x (overflowExtract L P x tr w) ∨
      (overflowBadEvents L P mark x).Occurs tr := by
  obtain ⟨e, hs⟩ := hsec
  obtain ⟨⟨⟩, a, ha⟩ := split_stages tr
  subst tr
  obtain ⟨r, b, rfl⟩ := split_stages a
  obtain ⟨tf, c, rfl⟩ := split_stages b
  obtain ⟨⟨⟩, d, hd⟩ := split_stages c
  subst c
  obtain ⟨⟨g, high, ⟨⟩⟩, u, rfl⟩ := split_stages d
  obtain ⟨ts, z, rfl⟩ := split_stages u
  obtain ⟨⟨ch, ⟨⟩⟩, y, rfl⟩ := split_stages z
  obtain ⟨tp, a, rfl⟩ := split_stages y
  obtain ⟨⟨⟩, ⟨seed, ⟨⟩⟩, rfl⟩ := split_stages a
  refine or_iff_not_imp_right.mpr fun hb => ?_
  simp only [overflowBadEvents, good_stages, Generic.Transcript.split_append] at hb
  obtain ⟨-, hpad, hf, -, -, ho, hp, -, -, hb⟩ := hb
  let fs := foldLoopEval L.R k ⟨L.initial x.1 L.padding r, []⟩ tf
  let o : (readOracles F ι ι' k k').Data := (x.2, g)
  let st := ((oodStage (B := readOracles F ι ι' k k') L.ood L.oodIdx L.oodMode
    (L.start fs high)).eval o ts).2.1
  obtain ⟨hor, -, hm, hu⟩ := oodStage_spec (C' := C') (Aout := Aout) L.ood L.oodIdx
    (fun y : (readOracles F ι ι' k k').Data => y.2) L.oodMode hs.coversIdx
    (L.start fs high) o ts (fun h => (hs.newList g).trans (hs.unique h)) ho
  obtain ⟨hr, hcs, hps⟩ := overflow_reply L L.replyMode st o (L.order.order ch) tp
  let rs := overflowPending L fs high st x.2 ch
  have ep : (overflowPad L x.1).eval x.2 ⟨⟩ = ([], x) := rfl
  have eb : (overflowBuffer L fs).eval x.2 ⟨⟩ = ([], fs, x.2) := rfl
  simp only [overflowStep, eval_stages, Generic.Transcript.split_append, ep,
    eval_prepareFold, eval_foldLoop] at hchk hout
  erw [eb, eval_commitOverflow, hor, eval_positions, hr, eval_overflowRead, hcs, hps] at hchk hout
  have hout' : wordRel C' k' Aout (LinearClaim.combine (L.batch.coeffs seed)
      (fun i => LinearClaim.nth (rs.claims.take L.arity) i), g) w := hout
  have hlen : rs.claims.length ≤ L.arity := by
    apply of_decide_eq_true
    exact hchk ⟨"batch arity", decide (rs.claims.length ≤ L.arity)⟩ (by
      simp only [List.mem_append]
      exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr List.mem_cons_self)))))))))
  have ha : AllHold rs.claims w := by
    rw [← List.take_of_length_le hlen]
    by_contra hn
    exact hb (.inl ⟨w, hout'.1, hn, hout'.2 _ (List.mem_singleton_self _)⟩)
  obtain ⟨hcl, hc⟩ := overflow_close L P fs high st o ch w hu hp hout'.1 ha
  simp only [overflowExtract, Generic.Transcript.split_append]
  have hsup : RowsSupportLT 0 (L.support L.padding 0)
      (castMsg (Nat.zero_add _).symm (L.rejoin w high)) := by
    cases L.padding with
    | direct => exact extendZero_last L.size _
    | randomized => exact fun _ i hi => (Nat.not_le_of_lt i.isLt hi).elim
  have hv := supportedLoop_word L.R L.E rfl L.E.dom rfl P.thr rfl (L.support L.padding)
    hs.lift hs.threshold (L.initial x.1 L.padding r, x.2) tf (L.rejoin w high)
    ((L.correct_iff _ _ _).mp (hcl _ hm)) hc hsup hf
  exact overflow_trim_word L P hs x.1 r x.2 _ hv.1 hv.2 hpad

/-- The state function lifts corrected claims using the prescribed row support in direct
mode. In randomized mode it lifts through the full buffer and checks the padding constraints. -/
def overflowStepKnowledgeStateFunction [LinearOrder ι] (mark : ℕ → ℝ≥0∞ → Prop)
    (hsec : ∃ e, OverflowSecurity L P e) :
    (oracleVerifier (overflowStep L)).KnowledgeStateFunction
      (W := fun _ _ => Fin (2 ^ (k' + c')) → F) (wordRel C₀ k Ain)
      (fun _ _ => wordRel C' k' Aout) :=
  badEventsKnowledgeStateFunction (overflowStep L) (wordRel C₀ k Ain) (wordRel C' k' Aout)
    (overflowBadEvents L P mark) (overflowExtract L P)
    (overflowStep_knowledgeTerminal L P mark hsec)

/-- The overflow state function reads back the high coefficients and undoes the folds. -/
theorem overflowStepKnowledgeStateFunction_extractAlong [LinearOrder ι] (mark : ℕ → ℝ≥0∞ → Prop)
    (hsec : ∃ e, OverflowSecurity L P e)
    (x : LinearClaim F (k + n) × (wordSlot F ι k).bundle.Data)
    (tr : OracleTranscript (overflowSpec L)) (w : Fin (2 ^ (k' + c')) → F) :
    (overflowStepKnowledgeStateFunction L P mark hsec).extractAlong x tr w =
      some (overflowExtract L P x tr w) :=
  badEventsKnowledgeStateFunction_extractAlong (overflowStep L) _ _ _ _ _ x tr w

/-- All challenge nodes obey their local error bounds. -/
theorem overflowStepKnowledgeStateFunction_locallyBounded [LinearOrder ι]
    [HasUniformChallenges (overflowSpec L)] (e : StageErrors) (hsec : OverflowSecurity L P e) :
    KnowledgeStateFunction.LocallyBounded
      (overflowStepKnowledgeStateFunction L P e.mark ⟨e, hsec⟩)
      ⟨uniformDraw (overflowSpec L)⟩ (overflowRbrError L P e) := by
  unfold overflowStepKnowledgeStateFunction
  refine locallyBounded_badEventsKnowledgeStateFunction _ _ _ _ _ (fun x => ?_) _
  exact overflowBadEvents_bounded L P e hsec x HasUniformChallenges.uniform

/-- Round-by-round knowledge soundness for the split commitment and corrected reads. -/
theorem overflowStep_rbrKnowledgeSoundness [LinearOrder ι] [HasUniformChallenges (overflowSpec L)]
    (e : StageErrors) (hsec : OverflowSecurity L P e) :
    (oracleVerifier (overflowStep L)).rbrKnowledgeSoundness (wordRel C₀ k Ain)
      (fun _ _ => wordRel C' k' Aout) (overflowRbrError L P e) := by
  exact (OracleVerifier.rbrKnowledgeSoundnessUsing_iff_exists_locallyBounded ..).mpr
    ⟨overflowStepKnowledgeStateFunction L P e.mark ⟨e, hsec⟩,
      overflowStepKnowledgeStateFunction_locallyBounded L P e hsec⟩

end Overflow

end Whir
