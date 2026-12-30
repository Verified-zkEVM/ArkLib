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
padding challenge to exclude spurious coefficients.

No instance uses overflow levels yet (see `ArkLib.ProofSystem.Whir.Protocol.Overflow`).

## Main definitions

* `Whir.OverflowBounds` groups the search parameters with proof-only `Whir.OverflowEstimates`.
* `Whir.OverflowSpec.claimCount` and `Whir.overflowBatchError` describe the selected batch.
* `Whir.OverflowSecurity` gives the hypotheses for each mode.
* `Whir.workingRel` and `Whir.bufferRel` describe the working message and its supported prefix.
* `Whir.overflowReadKnowledgeStateFunction` relates corrected columns to the low message.
* `Whir.overflowSuffixKnowledgeStateFunction` applies the shared read phase with this relation.
* `Whir.overflowExtract` reconstructs the committed message.

## Main statements

* `Whir.overflowSuffixKnowledgeStateFunction_extractAlong` preserves the low witness.
* `Whir.overflowSuffixKnowledgeStateFunction_boundedAt` charges the reachable batch.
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

/-- Numerical estimates used only in the overflow security argument. -/
structure OverflowEstimates where
  /-- Maximum working row degree. -/
  d : ℕ
  /-- Maximum candidate count before checking padding. -/
  padList : ℕ
  /-- Per-round input list sizes. -/
  foldList : ℕ → ℕ
  /-- Maximum candidate count for the low commitment. -/
  listSize : ℕ

/-- The overflow extractor uses the input threshold and the encoding in `L`.
The output threshold indexes the next word. Only the security proof uses the estimates. -/
structure OverflowBounds (L : OverflowSpec F k k' ℓ C₀ C') (Ain Aout : ℕ) where
  /-- The numerical hypotheses for the security proof. -/
  estimates : OverflowEstimates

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
def overflowPending (fs : FoldStmt L.R L.p) (high : Fin ℓ → F)
    (st : ReadStmt (readOnlyRound F ι (k' + c')))
    (f : (wordSlot F ι k).bundle.Data) (ch : L.PosChal) : ReadStmt (readOnlyRound F ι (k' + c')) :=
  let pos := L.order.order ch
  ⟨[], pos, none, st.claims ++ L.claims fs high pos (f ∘ pos.get)⟩

/-- The corrected folded claim, the sample answers and one claim per position. -/
def OverflowSpec.claimCount (ch : L.PosChal) : ℕ :=
  1 + L.oodMode.samples * L.oodIdx.length + (L.order.order ch).length

/-- Count mode charges the largest error over the possible position draws. -/
noncomputable def overflowBatchError (size : ℕ) : ℝ≥0∞ :=
  match L.batchMode with
  | .ofList B | .exact B => batchError B size
  | .count B => ⨆ ch, batchError (B (L.claimCount ch)) size

/-- Working candidates lift through the folds. Zero evasion holds on the low claims at every
prefix, and the samples isolate the low candidate and check agreement with the old word.

In the `direct` padding mode, `lift` asks for `SupportedLift` at partial width, which the affine
folds can fail (see `PaddingMode.direct`). The `randomized` mode asks for it at full width. -/
structure OverflowSecurity (P : OverflowBounds L Ain Aout) (e : StageErrors) : Prop where
  /-- Enough positions agree after each fold to decode despite the possible losses. -/
  threshold : ∀ j < k, 2 ^ L.p + L.R.loss ≤ P.thr j
  /-- A zero-extended input row has its committed encoding. -/
  encoding : ∀ u, L.E.toEvaluableCode.enc (extendZero u) = C₀.enc u
  /-- Each old word has at most the declared number of working candidates. -/
  padList : L.padding = .randomized →
    ∀ f, (candidates L.E.toEvaluableCode k Ain f).card ≤ P.estimates.padList
  /-- A direct lift reaches the original row support, even for a zero-round transition. -/
  initialSupport : L.padding = .direct → L.support .direct k ≤ 2 ^ n
  /-- Each fold preserves false claims except on its bad challenges. -/
  claimSoundness : ∀ j < k, L.R.ClaimSoundness j
  /-- Each round satisfies its agreement bound. -/
  mca : ∀ j < k, L.R.McaEstimate L.E.dom j P.estimates.d (P.thr j) e
  /-- Outside the exceptional set a folded witness lifts. -/
  lift : ∀ j < k, L.R.SupportedLift L.E j P.estimates.d (P.thr j)
    (L.support L.padding (j + 1)) (L.support L.padding j)
  /-- Each input candidate list respects its bound. -/
  foldList : ∀ j < k, ∀ y : FoldStmt L.R (j + 1 + L.p) × (wordSlot F ι k).bundle.Data,
    (candidates L.E.toEvaluableCode (j + 1) (P.thr (j + 1))
      (foldWord L.R L.E.dom (j + 1) y)).card ≤ P.estimates.foldList j
  /-- Every new word has at most the declared number of candidates. -/
  newList : ∀ g, (candidates C' k' Aout g).card ≤ P.estimates.listSize
  /-- With no sample the low list is already unique. -/
  unique : L.oodMode.samples = 0 → P.estimates.listSize ≤ 1
  /-- Every answer index is checked when sampling. -/
  coversIdx : 0 < L.oodMode.samples → CoversIdx L.oodIdx
  /-- Collision bound of the enabled sampler. -/
  collision : 0 < L.oodMode.samples → L.ood.CollisionBound
  /-- Below threshold, every sample lies in `good`, equivalently the sampler misses its
  complement, with probability at most `missErr`. -/
  miss : ∀ good : Finset ι, good.card < P.thr 0 →
    (L.sampler.missCount good : ℝ≥0∞) / Fintype.card L.PosChal ≤ e.missErr
  /-- A nonzero reachable vector evades the schedule only with its declared error. -/
  zeroEvading : ∀ ch, L.batchMode.ZeroEvadingAt (L.claimCount ch)
  /-- Reachability concerns only candidates of the committed word on the actual prefix. -/
  reachable : ∀ (cl : LinearClaim F (k + n)) r tf high (o : (readOracles F ι ι' k k').Data)
      ts ch, ∀ m ∈ candidates C' k' Aout o.2,
    let fs := foldLoopEval L.R k ⟨L.initial cl L.padding r, []⟩ tf
    let st := ((oodStage (B := readOracles F ι ι' k k') L.ood L.oodIdx L.oodMode
      (L.start fs high)).eval o ts).2.1
    L.batchMode.ReachableAt (overflowPending L fs high st o.1 ch).claims m

variable (P : OverflowBounds L Ain Aout)

/-- The virtual old word, folded and corrected for the high coefficients. -/
def overflowVirtual (fs : FoldStmt L.R L.p) (high : Fin ℓ → F)
    (x : ReadStmt (readOnlyRound F ι (k' + c')) × (readOracles F ι ι' k k').Data) (y : ι) : F :=
  L.value fs high y (x.2.1 y)

/-- Direct preparation has no bad event. Randomized preparation can hide a padding error. -/
def paddingEvents (A : ℕ) (x : LinearClaim F (k + n) × (wordSlot F ι k).bundle.Data) :
    (m : PaddingMode) → BadEventTree oracleRoles (paddingSpec F m)
  | .direct => .done
  | .randomized => batchSeedBadEvents (O := (wordSlot F ι k).bundle) L.padBatch
      L.E.toEvaluableCode k A (fun y => y.2) (L.padClaims x.1, x.2)

/-- Restore the high coefficients and implicit zeros, undo all folds and drop the padding. -/
def overflowExtract [LinearOrder ι] (A : ℕ)
    (x : LinearClaim F (k + n) × (wordSlot F ι k).bundle.Data)
    (tr : OracleTranscript (overflowSpec L)) (w : Fin (2 ^ (k' + c')) → F) :
    Fin (2 ^ (k + n)) → F :=
  let s := Generic.Transcript.split OracleProtocolSpec.done _ tr
  let t := Generic.Transcript.split (paddingSpec F L.padding) _ s.2
  let sp := Generic.Transcript.split (foldLoopSpec L.R k) _ t.2
  L.trim (supportedLoopExtract L.R L.E (foldThr A k L.R.loss) L.E.dom (L.support L.padding) k
    (⟨L.initial x.1 L.padding t.1, []⟩, x.2) sp.1 (L.rejoin w sp.2.2.1))

omit [Fintype F] [DecidableEq ι] [Fintype ι'] in
/-- The split commitment extractor supplies the supported prefix of the working buffer. -/
theorem overflowExtract_commit [LinearOrder ι]
    (x : LinearClaim F (k + n) × (wordSlot F ι k).bundle.Data)
    (tr : OracleTranscript (overflowSpec L)) (w : Fin (2 ^ (k' + c')) → F)
    (rel : Set ((FoldStmt L.R L.p × (wordSlot F ι k).bundle.Data) ×
      (Fin (2 ^ (k' + c') + ℓ) → F))) :
    let t := Generic.Transcript.split (paddingSpec F L.padding) _ tr
    let sp := Generic.Transcript.split (foldLoopSpec L.R k) _ t.2
    let tc : OracleTranscript (commitOverflowSpec F ι' k' ℓ) := ⟨sp.2.1, sp.2.2.1, ⟨⟩⟩
    let fs := foldLoopEval L.R k ⟨L.initial x.1 L.padding t.1, []⟩ sp.1
    ((commitOverflowKnowledgeStateFunction (B := (wordSlot F ι k).bundle) C' k' ℓ rel).extractAlong
      (fs, x.2) tc w).map (fun buf =>
        L.trim (supportedLoopExtract L.R L.E P.thr L.E.dom (L.support L.padding) k
          (⟨L.initial x.1 L.padding t.1, []⟩, x.2) sp.1 (extendZero buf))) =
      some (overflowExtract L Ain x tr w) := by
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
    (hv : ((L.initial cl mode t, f), v) ∈ wordRel L.E.toEvaluableCode k Ain)
    (hs : RowsSupportLT k (L.support mode k) v)
    (hb : ¬ (paddingEvents L Ain (cl, f) mode).Occurs t) :
    cl.Holds (L.trim v) ∧ L.pad (L.trim v) = v := by
  cases mode with
  | direct =>
    refine ⟨?_, extendZero_rows_restrict L.width k v (fun i j hj => hs i j ((hw rfl).trans hj))⟩
    have hc : (L.padClaims cl 0).Holds v := hv.2 _ (List.mem_singleton_self _)
    simp only [OverflowSpec.padClaims, Fin.cons_zero, LinearClaim.Holds, EvaluableWeight.inner,
      EvaluableWeight.zeroExtend, OverflowSpec.trim, Function.comp_apply] at hc ⊢
    simp_rw [mul_comm _ (v _)] at hc ⊢
    rwa [extendZero_sum (width_le_of_le k L.width)] at hc
  | randomized =>
    obtain ⟨r, ⟨⟩⟩ := t
    have hall := (allHold_or_combinedBad (pending := List.ofFn (L.padClaims cl)) hv.1
      (hv.2 _ (List.mem_singleton_self _))).resolve_right (fun h => hb (.inl h))
    exact (L.padClaims_iff cl v).mp (fun i => hall _ (List.mem_ofFn.mpr ⟨i, rfl⟩))

/-- A supported working witness restricts to an input witness for the same oracle. -/
theorem overflow_trim_word {e : StageErrors} (hs : OverflowSecurity L P e)
    (cl : LinearClaim F (k + n)) (t : OracleTranscript (paddingSpec F L.padding))
    (f : (wordSlot F ι k).bundle.Data) (v : Fin (2 ^ (k + L.p)) → F)
    (hv : ((L.initial cl L.padding t, f), v) ∈ wordRel L.E.toEvaluableCode k Ain)
    (hw : RowsSupportLT k (L.support L.padding k) v)
    (hb : ¬ (paddingEvents L Ain (cl, f) L.padding).Occurs t) :
    ((cl, f), L.trim v) ∈ wordRel C₀ k Ain := by
  obtain ⟨hc, he⟩ := padding_valid L L.padding cl t f v hs.initialSupport hv hw hb
  refine ⟨?_, by simpa [AllHold] using hc⟩
  have hm := hv.1
  rw [mem_candidates] at hm ⊢
  rw [← extendZero_interleavedWord _ _ hs.encoding]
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
    (fun _ => paddingCharge L P.estimates.padList L.padding) fun _ =>
  combineDraw (m := fun _ => ℝ≥0∞) oracleRoles (foldLoopSpec L.R k) _
    (splitLoopError L.R k e P.estimates.foldList) fun _ =>
  combineDraw (m := fun _ => ℝ≥0∞) oracleRoles OracleProtocolSpec.done _ (fun _ => 0) fun _ =>
  combineDraw (m := fun _ => ℝ≥0∞) oracleRoles (commitOverflowSpec F ι' k' ℓ) _
    (fun _ => 0) fun _ =>
  readPhaseError L.replyMode L.ood L.oodIdx L.oodMode L.PosChal L.BatchChal P.estimates.listSize
    e.missErr (overflowBatchError L P.estimates.listSize)

/-- The total error budget includes both sampling errors even when the low part is smaller
than the working message. -/
noncomputable def overflowErrorSum (e : StageErrors) : ℝ≥0∞ :=
  paddingCharge L P.estimates.padList L.padding +
    ∑ j : Fin k, splitRoundSum L.R e P.estimates.foldList j +
    oodStageErrorSum L.ood P.estimates.listSize L.oodMode + e.missErr +
    overflowBatchError L P.estimates.listSize

omit [DecidableEq F] [Fintype ι] [DecidableEq ι] [Fintype ι'] in
/-- The sum of the errors on any path of a split commitment is at most its budget. -/
theorem overflowRbrError_sum_le (e : StageErrors) (path : FreeM.Path (overflowSpec L)) :
    ∑ c ∈ challengeNodesOn oracleRoles (overflowSpec L) path, overflowRbrError L P e c ≤
      overflowErrorSum L P e := by
  simp only [overflowRbrError, sum_challengeNodesOn_combineDraw, Finset.sum_const_zero, zero_add,
    overflowErrorSum, add_assoc]
  exact add_le_add (padding_sum L _ _ _).le (add_le_add (foldLoopError_sum_le _ _ _ _ _)
    (readPhaseError_sum_le L.replyMode L.ood L.oodIdx L.oodMode _ _ _ _ _ _))

omit [Fintype F] [DecidableEq F] [Fintype ι] [DecidableEq ι] [Fintype ι'] in
/-- Optional replies leave the sampled positions and pending claims unchanged. -/
private theorem overflow_reply (mode : ReplyMode)
    (st : ReadStmt (readOnlyRound F ι (k' + c')))
    (o : (readOracles F ι ι' k k').Data) (pos : List ι)
    (tr : OracleTranscript (replyStageSpec F mode)) :
    let y := (replyStage (B := readOracles F ι ι' k k') L.lowCode mode (st, pos)).eval o tr
    y.2.2 = o ∧ y.2.1.claims = st.claims ∧ y.2.1.positions = pos := by
  cases mode <;> exact ⟨rfl, rfl, rfl⟩

/-! ## The shared read phase with corrected columns -/

/-- A corrected read adds the sampled column claims. Agreement of the low encoding with those
values is exactly the position relation for the virtual word. -/
def overflowReadKnowledgeStateFunction (fs : FoldStmt L.R L.p) (high : Fin ℓ → F) (A' : ℕ) :=
  badEventsKnowledgeStateFunction (overflowRead L fs high)
    (readInRel (B := readOracles F ι ι' k k') (readOnlyRound F ι (k' + c')) C' A'
      (fun y => y.2.2) L.lowCode (overflowVirtual L fs high))
    (readOutRel (B := readOracles F ι ι' k k') (readOnlyRound F ι (k' + c')) C' A'
      (fun y => y.2.2))
    (fun _ => .done) (fun _ _ w => w)
    fun x tr w _ hout => by
      obtain ⟨⟩ := tr
      rw [eval_overflowRead] at hout
      left
      obtain ⟨hc, ha⟩ := hout
      obtain ⟨h, h'⟩ := (allHold_append _ _ _).mp ha
      exact ⟨⟨hc, h⟩, (L.claims_iff fs high _ _ _).mp h'⟩

/-- The set of pairs whose folded message satisfies its claim, agreement and support bounds. -/
def workingRel :
    Set ((FoldStmt L.R L.p × (wordSlot F ι k).bundle.Data) × (Fin (2 ^ L.p) → F)) :=
  {q | q.1.1.claim.Holds q.2 ∧ CloseTo L.E.toEvaluableCode (P.thr 0)
      (fun y => L.R.foldList (L.E.dom y) q.1.1.history (q.1.2 y)) q.2 ∧
    RowsSupportLT 0 (L.support L.padding 0) (castMsg (Nat.zero_add L.p).symm q.2)}

omit [Fintype F] [DecidableEq ι] [Fintype ι'] in
@[simp]
theorem mem_workingRel_iff (x : FoldStmt L.R L.p × (wordSlot F ι k).bundle.Data)
    (m : Fin (2 ^ L.p) → F) :
    (x, m) ∈ workingRel L P ↔
      x.1.claim.Holds m ∧ CloseTo L.E.toEvaluableCode (P.thr 0)
        (fun y => L.R.foldList (L.E.dom y) x.1.history (x.2 y)) m ∧
        RowsSupportLT 0 (L.support L.padding 0) (castMsg (Nat.zero_add L.p).symm m) :=
  Iff.rfl

/-- The set of pairs that keep the folded statement and oracle data and restore the
implicit zeros after the transmitted prefix before testing the working claim. -/
def bufferRel :
    Set ((FoldStmt L.R L.p × (wordSlot F ι k).bundle.Data) × (Fin (2 ^ (k' + c') + ℓ) → F)) :=
  (fun q => (q.1, extendZero q.2)) ⁻¹' workingRel L P

omit [Fintype F] [DecidableEq ι] [Fintype ι'] in
@[simp]
theorem mem_bufferRel_iff (x : FoldStmt L.R L.p × (wordSlot F ι k).bundle.Data)
    (m : Fin (2 ^ (k' + c') + ℓ) → F) :
    (x, m) ∈ bufferRel L P ↔ (x, extendZero m) ∈ workingRel L P :=
  Iff.rfl

private def afterSplit (hs : ∃ e, OverflowSecurity L P e)
    (r : FoldStmt L.R L.p × (Fin ℓ → F)) :=
  readPhaseKnowledgeStateFunction k (readOnlyRound F ι (k' + c')) L.lowCode C' (P.thr 0) Aout
    (fun _ o y => L.value r.1 r.2 y (o.1 y)) L.replyMode L.ood L.oodIdx L.oodMode L.order
    (overflowRead L r.1 r.2) L.batchMode (by obtain ⟨_, h⟩ := hs; exact h.coversIdx)
    (by obtain ⟨_, h⟩ := hs; exact fun hz g => (h.newList g).trans (h.unique hz))
    (overflowReadKnowledgeStateFunction L r.1 r.2 Aout)

/-- The split commitment supplies both the high coefficients and the folding history to
the read phase. The low witness satisfies the corrected claim exactly when its extension
satisfies the original folded claim. -/
@[no_expose] def overflowSuffixKnowledgeStateFunction (hs : ∃ e, OverflowSecurity L P e) :
    (oracleVerifier fun r : FoldStmt L.R L.p × (Fin ℓ → F) =>
      readPhase k (readOnlyRound F ι (k' + c')) L.lowCode L.replyMode
        L.ood L.oodIdx L.oodMode L.order
        (overflowRead L r.1 r.2) L.batchMode (L.start r.1 r.2)).KnowledgeStateFunction
      (commitOverflowOutRel (B := (wordSlot F ι k).bundle) (ι' := ι') k' c' ℓ (bufferRel L P))
      (wordRel C' k' Aout) := by
  refine (KnowledgeStateFunction.comapFamily (afterSplit L P hs)
    (fun x : (FoldStmt L.R L.p × (Fin ℓ → F)) × (readOracles F ι ι' k k').Data => x.1)
    (fun x => (L.start x.1.1 x.1.2, x.2))).weakenInput ?_
  rintro ⟨⟨fs, high⟩, o⟩ w ⟨hc, hcl⟩
  refine ⟨(L.correct_iff high fs.claim w).mp hcl, hc.trans (Finset.card_le_card ?_), ?_⟩
  · intro y hy
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (L.value_iff fs high w y _).mp (Finset.mem_filter.mp hy).2⟩
  · cases L.padding with
    | direct => exact extendZero_last _
    | randomized => exact fun _ i hi => (Nat.not_le_of_lt i.isLt hi).elim

/-- Extraction through the corrected read phase returns the low message unchanged. -/
theorem overflowSuffixKnowledgeStateFunction_extractAlong (hs : ∃ e, OverflowSecurity L P e)
    (x : (FoldStmt L.R L.p × (Fin ℓ → F)) × (readOracles F ι ι' k k').Data)
    (tr : OracleTranscript (readPhaseSpec F L.OodChal L.PosChal L.BatchChal L.oodIdx.length
      L.oodMode L.replyMode)) (w : Fin (2 ^ (k' + c')) → F) :
    (overflowSuffixKnowledgeStateFunction L P hs).extractAlong x tr w = some w := by
  unfold overflowSuffixKnowledgeStateFunction
  erw [KnowledgeStateFunction.extractAlong_weakenInput,
    KnowledgeStateFunction.extractAlong_comapFamily]
  unfold afterSplit
  refine readPhaseKnowledgeStateFunction_extractAlong k (readOnlyRound F ι (k' + c'))
    L.lowCode C' (P.thr 0) Aout _
    L.replyMode L.ood L.oodIdx L.oodMode L.order _ L.batchMode _ _ _
    ?_ _ tr w
  intro y t m
  unfold overflowReadKnowledgeStateFunction
  erw [badEventsKnowledgeStateFunction_extractAlong]

/-- The list of corrected column claims at a reachable prefix satisfies the seed bound. -/
theorem overflowSuffixKnowledgeStateFunction_boundedAt (e : StageErrors)
    (hs : OverflowSecurity L P e) (cl : LinearClaim F (k + n))
    (r : OracleTranscript (paddingSpec F L.padding)) (tf : OracleTranscript (foldLoopSpec L.R k))
    (high : Fin ℓ → F) (o : (readOracles F ι ι' k k').Data)
    (u : UniformChallenges (readPhaseSpec F L.OodChal L.PosChal L.BatchChal L.oodIdx.length
      L.oodMode L.replyMode)) :
    (overflowSuffixKnowledgeStateFunction L P ⟨e, hs⟩).BoundedAt ⟨u.draw⟩
      (readPhaseError L.replyMode L.ood L.oodIdx L.oodMode L.PosChal L.BatchChal
        P.estimates.listSize e.missErr (overflowBatchError L P.estimates.listSize))
      ((foldLoopEval L.R k ⟨L.initial cl L.padding r, []⟩ tf, high), o) := by
  let fs := foldLoopEval L.R k ⟨L.initial cl L.padding r, []⟩ tf
  change (afterSplit L P ⟨e, hs⟩ (fs, high)).BoundedAt _ _ (L.start fs high, o)
  unfold afterSplit
  refine readPhaseKnowledgeStateFunction_boundedAt k (readOnlyRound F ι (k' + c'))
    L.lowCode C' (P.thr 0) Aout _
    L.replyMode L.ood L.oodIdx L.oodMode L.order _ L.batchMode _ _ _
    P.estimates.listSize e.missErr (overflowBatchError L P.estimates.listSize)
    hs.collision hs.newList hs.miss
    (fun _ _ _ _ p => by cases p) _ ?_ u
  intro ts ch tr v
  dsimp only
  rw [eval_overflowRead]
  let st := ((oodStage (B := readOracles F ι ι' k k') L.ood L.oodIdx L.oodMode
    (L.start fs high)).eval o ts).2.1
  obtain ⟨_, hcs, hps⟩ := overflow_reply L L.replyMode st o (L.order.order ch) tr
  refine batchStageKnowledgeStateFunction_boundedAt k _ C' Aout L.batchMode _
    P.estimates.listSize _ ?_ ?_ (hs.newList _) ?_ v
  · dsimp only
    erw [hcs, hps]
    simp only [List.length_append, OverflowSpec.claims, List.length_ofFn, st, oodStage_length]
    exact hs.zeroEvading ch
  · dsimp only
    erw [hcs, hps]
    exact hs.reachable cl r tf high o ts ch
  · dsimp only
    erw [hcs, hps]
    simp only [List.length_append, OverflowSpec.claims, List.length_ofFn, st, oodStage_length]
    unfold overflowBatchError
    cases L.batchMode with
    | count B => exact le_iSup (fun c => batchError (B (L.claimCount c)) P.estimates.listSize) ch
    | _ => exact le_rfl

/-! ## Preparing and folding the working message -/

/-- The set of padded pairs satisfying the input word and row support conditions. -/
private def padInput (Ain : ℕ) :
    Set ((LinearClaim F (k + L.p) × (wordSlot F ι k).bundle.Data) × (Fin (2 ^ (k + L.p)) → F)) :=
  {q | q ∈ wordRel L.E.toEvaluableCode k Ain ∧ RowsSupportLT k (L.support L.padding k) q.2}

omit [DecidableEq ι] [Fintype ι'] in
@[simp]
private theorem mem_padInput_iff (Ain : ℕ)
    (x : LinearClaim F (k + L.p) × (wordSlot F ι k).bundle.Data) (m : Fin (2 ^ (k + L.p)) → F) :
    (x, m) ∈ padInput L Ain ↔
      (x, m) ∈ wordRel L.E.toEvaluableCode k Ain ∧ RowsSupportLT k (L.support L.padding k) m :=
  Iff.rfl

private def padIdentity (A : ℕ) :=
  badEventsKnowledgeStateFunction (overflowPad L)
    (wordRel C₀ k A)
    (wordRel C₀ k A)
    (fun _ => .done) (fun _ _ w => w) (fun _ _ _ _ h => Or.inl h)

private def prepareState (hs : ∃ e, OverflowSecurity L P e) :=
  badEventsKnowledgeStateFunction (prepareFold L L.padding)
    (wordRel C₀ k Ain)
    (padInput (Ain := Ain) L)
    (fun x => paddingEvents L Ain x L.padding) (fun _ _ => L.trim)
    fun x tr v _ hout => by
      obtain ⟨_, h⟩ := hs
      rw [eval_prepareFold] at hout
      exact or_iff_not_imp_right.mpr (overflow_trim_word L P h x.1 tr x.2 v hout.1 hout.2)

private def supportedState [LinearOrder ι] (mark : ℕ → ℝ≥0∞ → Prop)
    (hs : ∃ e, OverflowSecurity L P e) :=
  badEventsKnowledgeStateFunction
    (fun cl => foldLoop (B := (wordSlot F ι k).bundle) L.R k ⟨cl, []⟩)
    (padInput (Ain := Ain) L) (workingRel L P)
    (fun x => foldLoopBadEvents L.R L.E P.estimates.d P.thr L.E.dom mark k (⟨x.1, []⟩, x.2))
    (fun x => supportedLoopExtract L.R L.E P.thr L.E.dom (L.support L.padding) k (⟨x.1, []⟩, x.2))
    fun x tr w _ hout => by
      obtain ⟨_, h⟩ := hs
      rw [eval_foldLoop] at hout
      exact or_iff_not_imp_right.mpr fun hb =>
        supportedLoop_word L.R L.E rfl L.E.dom rfl P.thr rfl (L.support L.padding)
          h.lift h.threshold x tr w hout.1 hout.2.1 hout.2.2 hb

private def bufferState :=
  badEventsKnowledgeStateFunction (overflowBuffer L)
    (workingRel L P)
    (bufferRel L P)
    (fun _ => .done) (fun _ _ w => extendZero w) (fun _ _ _ _ h => Or.inl h)

/-- The state function composes preparation, supported folding, the split commitment
and the shared read phase with high coefficients removed from every column claim. -/
@[no_expose] def overflowStepKnowledgeStateFunction [LinearOrder ι] (mark : ℕ → ℝ≥0∞ → Prop)
    (hsec : ∃ e, OverflowSecurity L P e) :
    (oracleVerifier (overflowStep L)).KnowledgeStateFunction
      (wordRel C₀ k Ain)
      (wordRel C' k' Aout) :=
  bindKnowledgeStateFunction (overflowPad L) _ (padIdentity L Ain) <|
  bindKnowledgeStateFunction (prepareFold L L.padding) _ (prepareState L P hsec) <|
  bindKnowledgeStateFunction (fun cl => foldLoop L.R k ⟨cl, []⟩) _
    (supportedState L P mark hsec) <|
  bindKnowledgeStateFunction (overflowBuffer L) _ (bufferState L P) <|
  bindKnowledgeStateFunction (commitOverflow C' k' ℓ) _
    (commitOverflowKnowledgeStateFunction C' k' ℓ (bufferRel L P))
    (overflowSuffixKnowledgeStateFunction L P hsec)

/-- The overflow state function reads back the high coefficients and undoes the folds. -/
theorem overflowStepKnowledgeStateFunction_extractAlong [LinearOrder ι] (mark : ℕ → ℝ≥0∞ → Prop)
    (hsec : ∃ e, OverflowSecurity L P e)
    (x : LinearClaim F (k + n) × (wordSlot F ι k).bundle.Data)
    (tr : OracleTranscript (overflowSpec L)) (w : Fin (2 ^ (k' + c')) → F) :
    (overflowStepKnowledgeStateFunction L P mark hsec).extractAlong x tr w =
      some (overflowExtract L Ain x tr w) := by
  unfold overflowStepKnowledgeStateFunction
  erw [bindKnowledgeStateFunction_extractAlong_split,
    bindKnowledgeStateFunction_extractAlong_split, bindKnowledgeStateFunction_extractAlong_split,
    bindKnowledgeStateFunction_extractAlong_split, bindKnowledgeStateFunction_extractAlong_split,
    overflowSuffixKnowledgeStateFunction_extractAlong]
  simp only [Option.bind_some]
  erw [commitOverflowKnowledgeStateFunction_extractAlong]
  unfold bufferState supportedState prepareState padIdentity
  simp only [Option.bind_some]
  erw [badEventsKnowledgeStateFunction_extractAlong]
  simp only [Option.bind_some]
  erw [badEventsKnowledgeStateFunction_extractAlong]
  simp only [Option.bind_some]
  erw [badEventsKnowledgeStateFunction_extractAlong]
  simp only [Option.bind_some]
  erw [badEventsKnowledgeStateFunction_extractAlong]
  simp only [oracleAccepts_claim, eval_prepareFold]
  rfl
/-- All challenge nodes obey their local error bounds. -/
theorem overflowStepKnowledgeStateFunction_locallyBounded [LinearOrder ι]
    [HasUniformChallenges (overflowSpec L)] (e : StageErrors) (hsec : OverflowSecurity L P e) :
    KnowledgeStateFunction.LocallyBounded
      (overflowStepKnowledgeStateFunction L P e.mark ⟨e, hsec⟩)
      ⟨uniformDraw (overflowSpec L)⟩ (overflowRbrError L P e) := by
  intro x
  unfold overflowStepKnowledgeStateFunction overflowRbrError
  refine boundedAt_bindKnowledgeStateFunction_uniform _ _ x
    (fun _ _ _ p => by cases p) (fun _ v => ?_) HasUniformChallenges.uniform
  refine boundedAt_bindKnowledgeStateFunction_uniform _ _ _ ?_ (fun t a => ?_) v.uniform
  · intro r
    unfold prepareState
    refine boundedAt_badEventsKnowledgeStateFunction _ _ _ _ _ _ _ ?_
    generalize hm : L.padding = mode at r ⊢
    cases mode with
    | direct => trivial
    | randomized =>
      obtain ⟨u⟩ := r
      obtain ⟨inst, _, rfl⟩ := uniform_next u
      exact ⟨prob_batchSeedBad_le (O := (wordSlot F ι k).bundle) L.padBatch L.E.toEvaluableCode
        k Ain (fun y => y.2) (BatchSchedule.power_isZeroEvading _) (L.padClaims x.1, x.2)
        (fun _ _ => trivial) (hsec.padList hm _), fun _ _ => trivial⟩
  rw [oracleAccepts_claim, oracleAccepts_claim, eval_prepareFold]
  refine boundedAt_bindKnowledgeStateFunction_uniform _ _ _ ?_ (fun tf z => ?_) a.uniform
  · intro r
    unfold supportedState
    refine boundedAt_badEventsKnowledgeStateFunction _ _ _ _ _ _ _ ?_
    exact foldLoopBadEvents_bounded L.R L.E P.estimates.d Ain L.E.dom e P.estimates.foldList
      hsec.mca hsec.claimSoundness hsec.foldList k le_rfl _ r.uniform
  refine boundedAt_bindKnowledgeStateFunction_uniform _ _ _
    (fun _ _ _ p => by cases p) (fun _ b => ?_) z.uniform
  refine boundedAt_bindKnowledgeStateFunction_uniform _ _ _ ?_ (fun tc u => ?_) b.uniform
  · intro r
    unfold commitOverflowKnowledgeStateFunction
    refine boundedAt_badEventsKnowledgeStateFunction _ _ _ _ _ _ _ ?_
    exact fun _ _ => trivial
  rw [oracleAccepts_claim, oracleAccepts_claim, oracleAccepts_claim, eval_foldLoop]
  obtain ⟨g, high, ⟨⟩⟩ := tc
  exact overflowSuffixKnowledgeStateFunction_boundedAt L P e hsec x.1 t tf high (x.2, g) u.uniform

/-- Round-by-round knowledge soundness for the split commitment and corrected reads. -/
theorem overflowStep_rbrKnowledgeSoundness [LinearOrder ι] [HasUniformChallenges (overflowSpec L)]
    (e : StageErrors) (hsec : OverflowSecurity L P e) :
    (oracleVerifier (overflowStep L)).rbrKnowledgeSoundness (wordRel C₀ k Ain)
      (wordRel C' k' Aout) (overflowRbrError L P e) := by
  exact (OracleVerifier.rbrKnowledgeSoundnessUsing_iff_exists_locallyBounded ..).mpr
    ⟨overflowStepKnowledgeStateFunction L P e.mark ⟨e, hsec⟩,
      overflowStepKnowledgeStateFunction_locallyBounded L P e hsec⟩

end Overflow

end Whir
