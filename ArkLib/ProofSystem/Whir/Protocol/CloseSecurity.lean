/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import ArkLib.Interactive.Choreo.KnowledgeToPlain
public import ArkLib.ProofSystem.Whir.Protocol.Chain
public import ArkLib.ProofSystem.Whir.Protocol.SupportedFold

/-!
# Knowledge soundness of the closing stage of WHIR

The extractor recovers the final polynomial from the transcript and works backwards through
the folding rounds. The batched final check uses the full list of read claims and rejects
lists that exceed the schedule's arity. The optional Sum-check operates on the low coefficients.

## Main definitions

* `Whir.CloseBounds` groups the search parameters with proof-only `Whir.CloseEstimates`.
* `Whir.CloseBounds` and `Whir.CloseSecurity` describe the search and its security hypotheses.
* `Whir.CheckMode.IsZeroEvading` and `Whir.CheckMode.Reachable` apply to batched checks.
* `Whir.closeEndKnowledgeStateFunction` composes the optional Sum-check with the terminal check.
* `Whir.ClosePair`, `Whir.closeSentRel`: the public message, its folded claim and closeness.
* `Whir.closeSuffixWith`, `Whir.closeSuffix`, `Whir.closeSuffixSpec`: the verifier checks after
  publication of the message.
* `Whir.closeSuffixKnowledgeStateFunction` checks the sent message against the columns.
* `Whir.closeStageKnowledgeStateFunction` composes these checks with the supported fold loop.

## Main statements

* `Whir.closeEndKnowledgeStateFunction_extractAlong` and
  `Whir.closeSuffixKnowledgeStateFunction_extractAlong` return unit after the message.
* `Whir.closeEndKnowledgeStateFunction_locallyBounded` bounds the optional tail.
* `Whir.closeStageKnowledgeStateFunction_extractAlong` identifies the extracted message.
* `Whir.closeStageKnowledgeStateFunction_locallyBounded` bounds each challenge error.

## References

* [Arnon, G., Chiesa, A., Fenzi, G., and Yogev, E., *WHIR: Reed–Solomon Proximity Testing
    with Super-Fast Verification*][ACFY24]
-/

@[expose] public section

namespace Whir

open Interactive Interactive.Choreo OracleComp PFunctor Finset
open scoped ENNReal NNReal Interactive.Choreo.ProtocolNotation

/-! ## Relations -/

section Relations

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {ι : Type} [Fintype ι] {k n : ℕ}

/-- The set of WHIR input pairs. The claim holds on the message, and the
message is a candidate at threshold `A` for the word under `C` with `k` row bits. It is
`wordRel C k A`. -/
abbrev whirInRel (C : EvaluableCode F n ι) (k A : ℕ) :
    Set ((LinearClaim F (k + n) × (wordSlot F ι k).bundle.Data) × (Fin (2 ^ (k + n)) → F)) :=
  wordRel C k A

@[simp]
theorem mem_whirInRel_iff (C : EvaluableCode F n ι) (k A : ℕ)
    (x : LinearClaim F (k + n) × (wordSlot F ι k).bundle.Data) (m : Fin (2 ^ (k + n)) → F) :
    (x, m) ∈ whirInRel C k A ↔ (x, m) ∈ wordRel C k A :=
  Iff.rfl

/-- **The input relation unfolds** to the claim and the agreement: the claim holds on the message,
and the interleaved encoding of the message agrees with the committed word on at least `A`
positions. -/
theorem whirInRel_iff (C : EvaluableCode F n ι) (k A : ℕ)
    (x : LinearClaim F (k + n) × (wordSlot F ι k).bundle.Data) (m : Fin (2 ^ (k + n)) → F) :
    (x, m) ∈ whirInRel C k A ↔
      x.1.Holds m ∧ A ≤ #(univ.filter fun y => C.interleavedWord k m y = x.2 y) := by
  exact (mem_wordRel_iff C k A x m).trans (by simp [AllHold, and_comm])

omit [Fintype F] in
/-- The set of WHIR output pairs in mode `mode`. It uses `terminalOutRel` with the output
witness `Unit` and no further condition. In the deferred mode the final claim holds on the sent
message, and in the direct mode, where the verifier has checked the claim, the relation asks
nothing. The output witness is `Unit` because the extractor reads the message from the
transcript. -/
def whirOutRel {B : OracleBundle} (mode : TerminalMode) :
    Set (((LinearClaim F n × (Fin (2 ^ n) → F)) × B.Data) × Unit) :=
  terminalOutRel mode Set.univ

omit [Fintype F] [DecidableEq F] in
@[simp]
theorem mem_whirOutRel_iff {B : OracleBundle} (mode : TerminalMode)
    (x : (LinearClaim F n × (Fin (2 ^ n) → F)) × B.Data) (w : Unit) :
    (x, w) ∈ whirOutRel mode ↔ (x, w) ∈ terminalOutRel mode Set.univ :=
  Iff.rfl

end Relations

section Tail

variable {F : Type} [Field F] [DecidableEq F] {n : ℕ} {O : OracleBundle}

/-- The error at a tail challenge is the degree divided by the size of the field. -/
noncomputable def tailError [Fintype F] : (t : TailMode F n) →
    ChallengeNode oracleRoles (tailSpec t) → ℝ≥0∞
  | .none => fun _ => 0
  | @TailMode.sumcheck _ _ _ _ _ T =>
    combineDraw (m := fun _ => ℝ≥0∞) oracleRoles (T.codec.sumcheckProtocolSpec T.rounds)
      (fun _ => finalCheckSpec) (T.codec.sumcheckRbrError T.rounds) fun _ _ => 0

/-- The optional tail contributes one degree bound per round. -/
noncomputable def tailErrorSum [Fintype F] : TailMode F n → ℝ≥0∞
  | .none => 0
  | @TailMode.sumcheck _ _ _ _ _ T =>
    T.rounds * (((T.degree : ℝ≥0) / Fintype.card F : ℝ≥0) : ℝ≥0∞)

/-- The error along every path is bounded by the sum of the per-round bounds. -/
theorem tailError_sum_le [Fintype F] (t : TailMode F n) (path : FreeM.Path (tailSpec t)) :
    ∑ c ∈ challengeNodesOn oracleRoles (tailSpec t) path, tailError t c ≤ tailErrorSum t := by
  cases t with
  | none => simp [tailError, tailErrorSum]
  | @sumcheck _ T =>
    erw [tailError, sum_challengeNodesOn_combineDraw, Finset.sum_const_zero, add_zero]
    exact T.codec.sum_challengeNodesOn_sumcheckRbrError_le T.rounds _

/-- The language of terminal statements whose claim holds on the public message. -/
def terminalLanguage (F : Type) [Field F] (n : ℕ) (O : OracleBundle) :
    Set ((LinearClaim F n × (Fin (2 ^ n) → F)) × O.Data) :=
  {x | x.1.1.Holds x.1.2}

/-- The terminal verifier ignores the private prover state. Its knowledge witness is unit. -/
private def closeTerminal (mode : TerminalMode) :
    (oracleVerifier
      (terminal (c := n) (F := F) (B := O) (W := Fin (2 ^ n) → F) mode)).KnowledgeStateFunction
      (terminalLanguage F n O).unitRelation
      (whirOutRel mode) :=
  ((terminalKnowledgeStateFunction (B := O) (F := F) (c := n) mode
    (W := Unit) Set.univ).weakenInput
      (relIn' := fun x _ => x.1.1.Holds x.1.2) (fun _ _ h => h.2)).restrictOutput
        fun _ _ _ h => by cases mode <;> exact h

section Sumcheck

variable (T : TailBridge F n)

/-- The Sum-check verifier is independent of the private message. -/
private def closeTail :
    (oracleVerifier
      (tail (T.publicSummand O) T.grid T.codec T.rounds (Fin (2 ^ n) → F))).KnowledgeStateFunction
      ((T.publicSummand O).language T.grid T.rounds).unitRelation
      ((T.publicSummand O).language T.grid 0).unitRelation :=
  (tailKnowledgeStateFunction (T.publicSummand O) T.grid T.codec T.rounds).restrictOutput
    fun x tr w h => by
      unfold tail at h
      rw [Sumcheck.Summand.oracleVerifier_sumcheckWith] at h
      exact h

/-- The last Sum-check target holds when the terminal claim on the low message holds. -/
private def closeFinish (mode : TerminalMode) (m : Fin (2 ^ n) → F) :
    (oracleVerifier fun y : F × (T.publicSummand O).Stmt 0 =>
      terminal (B := O) (W := Fin (2 ^ n) → F) mode
        (T.finish m ((y.1, y.2.1), y.2.2), m)).KnowledgeStateFunction
      ((T.publicSummand O).language T.grid 0).unitRelation
      (whirOutRel mode) :=
  (KnowledgeStateFunction.comapFamily (fun _ : Unit =>
    closeTerminal (O := O) (F := F) (n := n) mode) (fun _ => ())
    (fun x : (F × (T.publicSummand O).Stmt 0) × O.Data =>
      ((T.finish m ((x.1.1, x.1.2.1), x.1.2.2), m), x.2))).weakenInput
        fun _ _ h => (T.finish_iff m _).mp h

end Sumcheck

/-- The optional Sum-check reduces the corrected claim to the terminal claim. -/
@[no_expose] def closeEndKnowledgeStateFunction (mode : TerminalMode) : (t : TailMode F n) →
    (oracleVerifier (closeEnd (O := O) mode t)).KnowledgeStateFunction
      (terminalLanguage F n O).unitRelation
      (whirOutRel mode)
  | .none => closeTerminal mode
  | @TailMode.sumcheck _ _ _ _ _ T =>
    (KnowledgeStateFunction.comapFamily (fun m : Fin (2 ^ n) → F =>
      bindKnowledgeStateFunction
        (tail (T.publicSummand O) T.grid T.codec T.rounds (Fin (2 ^ n) → F))
        (fun y => terminal mode (T.finish m ((y.1, y.2.1), y.2.2), m))
        (closeTail T) (closeFinish T mode m))
      (fun x : (LinearClaim F n × (Fin (2 ^ n) → F)) × O.Data => x.1.2)
      (fun x : (LinearClaim F n × (Fin (2 ^ n) → F)) × O.Data =>
        (T.input O x.1.1 x.1.2, x.2))).weakenInput fun x _ h => (T.start_iff x.1.1 x.1.2).mp h

/-- The extractor returns unit with or without the Sum-check tail. -/
theorem closeEndKnowledgeStateFunction_extractAlong (mode : TerminalMode) (t : TailMode F n)
    (x : (LinearClaim F n × (Fin (2 ^ n) → F)) × O.Data)
    (tr : OracleTranscript (tailSpec t)) (w : Unit) :
    (closeEndKnowledgeStateFunction (O := O) mode t).extractAlong x tr w = some () := by
  cases t with
  | none => rfl
  | @sumcheck _ T =>
    erw [closeEndKnowledgeStateFunction, KnowledgeStateFunction.extractAlong_weakenInput,
      KnowledgeStateFunction.extractAlong_comapFamily,
      bindKnowledgeStateFunction_extractAlong_split]
    have hf (y : (F × (T.publicSummand O).Stmt 0) × O.Data)
        (t : OracleTranscript finalCheckSpec) :
        (closeFinish (O := O) T mode x.1.2).extractAlong y t w = some () := rfl
    erw [hf, Option.bind_some]
    exact tailKnowledgeStateFunction_extractAlong (T.publicSummand O) T.grid T.codec T.rounds
      _ _ ()

/-- Only the Sum-check rounds contribute to the error after correcting the low claim. -/
theorem closeEndKnowledgeStateFunction_locallyBounded [Fintype F] (mode : TerminalMode)
    (t : TailMode F n) (u : UniformChallenges (tailSpec t)) :
    (closeEndKnowledgeStateFunction (O := O) mode t).LocallyBounded ⟨u.draw⟩ (tailError t) := by
  intro x
  cases t with
  | none => intro _ _ p; cases p
  | @sumcheck sample T =>
    let := sample
    erw [closeEndKnowledgeStateFunction, tailError]
    refine boundedAt_bindKnowledgeStateFunction_uniform
      (tail (T.publicSummand O) T.grid T.codec T.rounds (Fin (2 ^ n) → F))
      (fun y => terminal mode (T.finish x.1.2 ((y.1, y.2.1), y.2.2), x.1.2))
      (F₁ := closeTail T) (F₂ := closeFinish T mode x.1.2)
      (T.input O x.1.1 x.1.2, x.2) ?_ ?_ u
    · have h := tailKnowledgeStateFunction_locallyBounded (T.publicSummand O) T.grid
        T.codec T.rounds (T.input O x.1.1 x.1.2, x.2)
      rintro ⟨v⟩
      exact KnowledgeStateFunction.boundedAt_of_prEvent_eq
        (tailKnowledgeStateFunction (T.publicSummand O) T.grid T.codec T.rounds)
        (draw := ⟨uniformDraw (T.codec.sumcheckProtocolSpec T.rounds)⟩)
        (fun c event => UniformChallenges.prEvent_draw_eq HasUniformChallenges.uniform v c event) h
    · intro _ _ _ _ p; cases p

end Tail

/-! ## The closing stage -/

section Close

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {ι : Type} [Fintype ι] [DecidableEq ι]
  {k n : ℕ} {C : EvaluableCode F n ι} {A : ℕ}

/-- Numerical estimates used only in the close security argument. -/
structure CloseEstimates where
  /-- The degree bound of the folding round. -/
  d : ℕ
  /-- The list size of the input of fold round `j`. -/
  foldList : ℕ → ℕ

/-- The closing extractor uses the working encoding and the input threshold.
Only the proof of supported lifting and its error bound use the estimates. -/
structure CloseBounds (S : CloseSpec F k C) (A : ℕ) : Type where
  /-- The product encoding on working rows. -/
  E : ProductEncoding F S.p ι
  /-- The numerical hypotheses for the security proof. -/
  estimates : CloseEstimates

/-- **The threshold of fold level `j`** of the closing stage: `foldThr A k loss j`. At the folded
word (`j = 0`) it is the read threshold. -/
def CloseBounds.thr {S : CloseSpec F k C} (_P : CloseBounds S A) (j : ℕ) : ℕ :=
  foldThr A k S.R.loss j

/-- The read claims selected by the batched check at a closing prefix. -/
def closePrefixClaims (S : CloseSpec F k C)
    (x : LinearClaim F (k + n) × (wordSlot F ι k).bundle.Data)
    (tf : OracleTranscript (foldLoopSpec S.R k)) (ch : S.PosChal)
    (tr : OracleTranscript readSpec) : List (LinearClaim F S.p) :=
  let fs := ((foldLoop (B := (wordSlot F ι k).bundle) S.R k
    ⟨S.initial x.1, []⟩).eval x.2 tf).2.1
  let rs := ((readColumnsWord (W := Fin (2 ^ S.p) → F) S.R S.dom S.work k
    ⟨fs.history, S.order.order ch, none, []⟩).eval x.2 tr).2.1
  rs.claims

/-- Only a batched check needs a zero-evading schedule. -/
def CheckMode.IsZeroEvading : CheckMode F → Prop
  | .direct => True
  | @CheckMode.batched _ _ _ _ inst B =>
    letI := inst
    B.IsZeroEvading

/-- The padded vector of claim errors lies in the domain of the schedule's evasion bound. -/
def CheckMode.Reachable (mode : CheckMode F) (cls : List (LinearClaim F n))
    (m : Fin (2 ^ n) → F) : Prop :=
  match mode with
  | .direct => True
  | @CheckMode.batched _ _ _ _ _ B => B.Reachable fun i => (LinearClaim.nth cls i).error m

/-- **The hypotheses of round-by-round knowledge soundness of the closing stage.** The encoding is
the code with the field values of the stage. The folding round has claim soundness, the mutual
correlated agreement bound and a supported witness lift at every round. Each fold has a
bounded candidate list. The sampler misses with probability at most `missErr`. In
the batched mode the schedule is zero evading and accepts the padded error vectors of the read
claims on the sent message.

With `S.ℓ > 0`, the field `lift` asks for `SupportedLift` at partial width, which the affine folds
can fail (see `CloseSpec.ℓ`). For such a stage with an affine fold this structure may have no
inhabitant, and the security theorems then say nothing. -/
structure CloseSecurity (S : CloseSpec F k C) (P : CloseBounds S A) (e : StageErrors) : Prop where
  /-- Enough positions agree after each fold to decode despite the possible losses. -/
  threshold : ∀ j < k, 2 ^ S.p + S.R.loss ≤ P.thr j
  /-- The encoding is the code. -/
  encoding : P.E.toEvaluableCode = S.work
  /-- The domain of the encoding has the field values of the stage. -/
  dom : ⇑P.E.dom = S.dom
  /-- Claim soundness at every round. -/
  claimSoundness : ∀ j < k, S.R.ClaimSoundness j
  /-- Mutual correlated agreement at every round. -/
  mca : ∀ j < k, S.R.McaEstimate P.E.dom j P.estimates.d (P.thr j) e
  /-- Each round lifts a supported output to a supported preimage. -/
  lift : ∀ j < k, S.R.SupportedLift P.E j P.estimates.d (P.thr j) (S.support (j + 1)) (S.support j)
  /-- The candidate lists of the fold rounds are bounded. -/
  foldList : ∀ j < k, ∀ y : FoldStmt S.R (j + 1 + S.p) × (wordSlot F ι k).bundle.Data,
    (candidates P.E.toEvaluableCode (j + 1) (P.thr (j + 1))
      (foldWord S.R S.dom (j + 1) y)).card ≤ P.estimates.foldList j
  /-- When `good` is below threshold, the probability that every sample lies in `good`,
  equivalently that the sampler misses its complement, is at most `missErr`. -/
  miss : ∀ good : Finset ι, good.card < P.thr 0 →
    (S.sampler.missCount good : ℝ≥0∞) / Fintype.card S.PosChal ≤ e.missErr
  /-- In the batched mode, the schedule is zero evading. -/
  zeroEvading : S.checkMode.IsZeroEvading
  /-- The padded error vector on the sent message is reachable at every closing prefix. -/
  reachable : ∀ x tf (msg : Fin (2 ^ n + S.ℓ) → F) ch tr,
    S.checkMode.Reachable (closePrefixClaims S x tf ch tr) (S.rejoin msg)

/-- **The virtual folded word** of the closing stage: the last word with every column folded by
the history `hist` to one value. -/
def closeVirtualWord (S : CloseSpec F k C) (hist : List (S.R.PreChal × S.R.Chal))
    (o : (wordSlot F ι k).bundle.Data) : ι → F :=
  fun y => S.R.foldList (S.dom y) hist (o y)

/-- **The bad event of the positions of the closing stage.** The sent message `msg` is not close
to the virtual folded word `vword` at threshold `A`, and its encoding agrees with `vword` at every
sampled position. -/
def closePositionsBadEvents {Ch : Type} {Sm : PositionSampler ι Ch} (O : PositionOrder Sm)
    (C : EvaluableCode F n ι) (A : ℕ) (vword : ι → F) (msg : Fin (2 ^ n) → F) :
    BadEventTree oracleRoles (positionsSpec Ch) :=
  .oracleChallenge (fun ch => ¬ CloseTo C A vword msg ∧ ∀ p ∈ O.order ch, C.enc msg p = vword p)
    fun _ => .done

/-- The extractor rejoins the low and high coefficients and searches backwards for supported
preimages. The input witness consists of just the committed coefficients. -/
def closeExtract [LinearOrder ι] (S : CloseSpec F k C) (A : ℕ) (E : ProductEncoding F S.p ι)
    (x : LinearClaim F (k + n) × (wordSlot F ι k).bundle.Data)
    (tr : OracleTranscript (closeSpec S)) (_w : Unit) : Fin (2 ^ (k + n)) → F :=
  let rest := (Generic.Transcript.split OracleProtocolSpec.done _ tr).2
  let sp := Generic.Transcript.split (foldLoopSpec S.R k) _ rest
  let msg := (Generic.Transcript.split (closeMessageSpec S) _ sp.2).1.1
  S.trim (supportedLoopExtract S.R E (foldThr A k S.R.loss) S.dom S.support k
    (⟨S.initial x.1, []⟩, x.2) sp.1 (S.rejoin msg))

omit [Fintype F] [Fintype ι] [DecidableEq ι] in
/-- Passing the read claims gives agreement with the folded word at each sampled position. -/
private theorem close_agree (S : CloseSpec F k C) (hist : List (S.R.PreChal × S.R.Chal))
    (o : (wordSlot F ι k).bundle.Data) (pos : List ι) (m : Fin (2 ^ S.p) → F)
    (h : AllHold ((readColumnsWord (W := Fin (2 ^ S.p) → F) S.R S.dom S.work k
      ⟨hist, pos, none, []⟩).eval o ⟨⟩).2.1.claims m) :
    ∀ p ∈ pos, S.work.enc m p = closeVirtualWord S hist o p := by
  rw [readColumnsWord, eval_readColumns] at h
  change AllHold ([] ++ readClaims S.work (R := S.R) ⟨hist, pos, none, []⟩
    (List.ofFn fun i : Fin pos.length => closeVirtualWord S hist o pos[i.val])) m at h
  rw [List.nil_append, List.ofFn_getElem_eq_map, readClaims] at h
  dsimp only at h
  rw [← List.map_prod_left_eq_zip, List.map_map] at h
  exact fun _ hp => h _ (List.mem_map_of_mem hp)

omit [DecidableEq ι] in
/-- A supported working witness restricts to a committed witness at the same threshold. -/
theorem close_trim_word (S : CloseSpec F k C) (cl : LinearClaim F (k + n))
    (o : (wordSlot F ι k).bundle.Data) (v : Fin (2 ^ (k + S.p)) → F)
    (h : ((S.initial cl, o), v) ∈ wordRel S.work k A) (hs : RowsSupportLT k (S.support k) v) :
    ((cl, o), S.trim v) ∈ wordRel C k A := by
  have hc := (S.initial_iff _ _).mp (h.2 _ (List.mem_singleton_self _))
  refine ⟨?_, by simpa [AllHold] using hc⟩
  have hm := h.1
  rw [mem_candidates] at hm ⊢
  rw [← extendZero_interleavedWord _ _ S.compatible]
  simp only [CloseSpec.support, Nat.sub_eq_zero_of_le S.excess, Nat.add_zero] at hs
  rw [CloseSpec.trim, extendZero_rows_restrict S.width k _ hs]
  exact hm

/-- **The errors of the closing check** in the mode `mode`: none in the direct mode, and the
evasion error of the schedule at the seed in the batched mode. -/
noncomputable def closeCheckError :
    (mode : CheckMode F) → ChallengeNode oracleRoles (closeCheckSpec mode) → ℝ≥0∞
  | .direct => fun _ => 0
  | @CheckMode.batched _ _ _ _ inst B =>
    letI := inst
    fun _ => evasionError B

/-- The batched check contributes one evasion bound and a direct check contributes zero. -/
noncomputable def closeCheckErrorSum : CheckMode F → ℝ≥0∞
  | .direct => 0
  | @CheckMode.batched _ _ _ _ inst B =>
    letI := inst
    evasionError B

/-- **The round-by-round error of the closing stage**, node by node: the fold error at the
challenge of each fold round, the miss error at the positions, the error of the closing check
and the Sum-check error at each tail challenge. -/
noncomputable def closeRbrError (S : CloseSpec F k C) (P : CloseBounds S A) (e : StageErrors) :
    ChallengeNode oracleRoles (closeSpec S) → ℝ≥0∞ :=
  combineDraw (m := fun _ => ℝ≥0∞) oracleRoles OracleProtocolSpec.done _ (fun _ => 0) fun _ =>
  combineDraw (m := fun _ => ℝ≥0∞) oracleRoles (foldLoopSpec S.R k) _
    (splitLoopError S.R k e P.estimates.foldList) fun _ =>
  combineDraw (m := fun _ => ℝ≥0∞) oracleRoles (closeMessageSpec S) _ (fun _ => 0) fun _ =>
  combineDraw (m := fun _ => ℝ≥0∞) oracleRoles (positionsSpec S.PosChal) _
    (fun _ => e.missErr) fun _ =>
  combineDraw (m := fun _ => ℝ≥0∞) oracleRoles readSpec _ (fun _ => 0) fun _ =>
  combineDraw (m := fun _ => ℝ≥0∞) oracleRoles (closeCheckSpec S.checkMode)
    _ (closeCheckError S.checkMode) fun _ =>
  combineDraw (m := fun _ => ℝ≥0∞) oracleRoles OracleProtocolSpec.done
    (fun _ => tailSpec S.tailMode) (fun _ => 0) fun _ =>
    tailError S.tailMode

/-- **The sum of the errors of the closing stage**: the fold errors of the `k` rounds, the miss
error, the error of the closing check and the errors of the optional tail. -/
noncomputable def closeErrorSum (S : CloseSpec F k C) (P : CloseBounds S A)
    (e : StageErrors) : ℝ≥0∞ :=
  ∑ j : Fin k, splitRoundSum S.R e P.estimates.foldList j + e.missErr +
    closeCheckErrorSum S.checkMode + tailErrorSum S.tailMode

omit [Fintype ι] [DecidableEq ι] in
/-- **The errors along a path of the closing stage** sum to at most `closeErrorSum`. -/
theorem closeRbrError_sum_le (S : CloseSpec F k C) (P : CloseBounds S A) (e : StageErrors)
    (path : FreeM.Path (closeSpec S)) :
    ∑ c ∈ challengeNodesOn oracleRoles (closeSpec S) path, closeRbrError S P e c ≤
      closeErrorSum S P e := by
  simp only [closeRbrError, sum_challengeNodesOn_combineDraw, Finset.sum_const_zero, zero_add,
    closeErrorSum, add_assoc]
  have single {C : Type} (e : ℝ≥0∞) (p : FreeM.Path (positionsSpec C)) :
      ∑ _ ∈ challengeNodesOn oracleRoles (positionsSpec C) p, e ≤ e := by
    obtain ⟨_, ⟨⟩⟩ := p
    exact le_of_eq (by
      rw [sum_challengeNodesOn_receiver (h := rfl), challengeNodesOn_pure, Finset.sum_empty,
        add_zero])
  refine add_le_add (foldLoopError_sum_le _ _ _ _ _) (add_le_add (single _ _) ?_)
  refine add_le_add ?_ (tailError_sum_le S.tailMode _)
  suffices ∀ (mode : CheckMode F) (p : FreeM.Path (closeCheckSpec mode)),
      ∑ c ∈ challengeNodesOn oracleRoles (closeCheckSpec mode) p,
        closeCheckError mode c ≤ closeCheckErrorSum mode from this _ _
  intro mode
  cases mode <;> intro p
  · simp [closeCheckError, closeCheckErrorSum]
  · exact single _ p

end Close

/-! ## The final checks -/

section Checks

variable {F : Type} [Field F] [DecidableEq F] {n : ℕ} {O : OracleBundle}
  (holds : Prop)

/-- The set of pairs for which the fixed claim holds, independently of the checked
message, oracle data and witness. -/
private def checkRel :
    Set (((Fin (2 ^ n) → F) × O.Data) × (Fin (2 ^ n) → F)) :=
  {_q | holds}

/-- Both closing checks use the original list of pending claims in the input relation. -/
private def checkState : (mode : CheckMode F) →
    (oracleVerifier (closeCheck (O := O) (c := n) mode)).KnowledgeStateFunction
      (finalCheckInRel (checkRel (O := O) (n := n) holds))
      (finalCheckOutRel (checkRel (O := O) (n := n) holds))
  | .direct => finalCheckKnowledgeStateFunction (checkRel (O := O) (n := n) holds)
  | @CheckMode.batched _ _ _ _ _ B =>
    finalCheckBatchedOfListKnowledgeStateFunction B (checkRel (O := O) (n := n) holds)

private theorem checkState_extractAlong (mode : CheckMode F)
    (x : (List (LinearClaim F n) × (Fin (2 ^ n) → F)) × O.Data)
    (tr : OracleTranscript (closeCheckSpec mode)) (w : Fin (2 ^ n) → F) :
    (checkState (O := O) (n := n) holds mode).extractAlong x tr w = some w := by
  cases mode with
  | direct => exact finalCheckKnowledgeStateFunction_extractAlong _ x tr w
  | batched B =>
    exact finalCheckBatchedOfListKnowledgeStateFunction_extractAlong (O := O) B
      (checkRel (O := O) (n := n) holds) x tr w

private theorem checkState_bounded (mode : CheckMode F)
    (x : (List (LinearClaim F n) × (Fin (2 ^ n) → F)) × O.Data)
    (hz : mode.IsZeroEvading)
    (hr : mode.Reachable x.1.1 x.1.2)
    (u : UniformChallenges (closeCheckSpec mode)) :
    (checkState (O := O) (n := n) holds mode).BoundedAt ⟨u.draw⟩ (closeCheckError mode) x := by
  cases mode with
  | direct => intro _ _ p; cases p
  | @batched Ch t inst B =>
    obtain ⟨sample, _, rfl⟩ := uniform_next u
    rw [checkState, closeCheckError]
    let Q := checkRel (F := F) (O := O) (n := n) holds
    exact boundedAt_badEventsKnowledgeStateFunction
      (finalCheckBatchedOfList (O := O) (W := Fin (2 ^ n) → F) B)
      (finalCheckBatchedOfListInRel Q) (finalCheckOutRel Q)
      (finalCheckBatchedOfListBadEvents B) (fun _ _ w => w)
      (finalCheckBatchedOfList_knowledgeTerminal B Q) x
      ⟨prob_finalCheckBatchedOfListBad_le (O := O) B hz _ hr, fun _ _ => trivial⟩

end Checks

section Close

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {ι : Type} [Fintype ι] [DecidableEq ι]
  {k n : ℕ} {C : EvaluableCode F n ι} {A : ℕ}

/-! ## Composing the closing stages -/

section Composition

variable (S : CloseSpec F k C) (P : CloseBounds S A)

/-- The claim with its fold history and the transmitted coefficients. -/
abbrev ClosePair := FoldStmt S.R S.p × (Fin (2 ^ n + S.ℓ) → F)

/-- The set of padded pairs satisfying the working claim and row support bound. -/
private def paddedRel :
    Set ((LinearClaim F (k + S.p) × (wordSlot F ι k).bundle.Data) × (Fin (2 ^ (k + S.p)) → F)) :=
  {q | q ∈ wordRel S.work k A ∧ RowsSupportLT k (S.support k) q.2}

omit [DecidableEq ι] in
@[simp]
private theorem mem_paddedRel_iff
    (x : LinearClaim F (k + S.p) × (wordSlot F ι k).bundle.Data) (m : Fin (2 ^ (k + S.p)) → F) :
    (x, m) ∈ paddedRel (A := A) S ↔
      (x, m) ∈ wordRel S.work k A ∧ RowsSupportLT k (S.support k) m :=
  Iff.rfl

/-- The set of folded pairs whose message satisfies the claim, is close to the virtual
word and fits in the sent prefix. -/
private def foldedRel :
    Set ((FoldStmt S.R S.p × (wordSlot F ι k).bundle.Data) × (Fin (2 ^ S.p) → F)) :=
  {q | q.1.1.claim.Holds q.2 ∧
    CloseTo S.work (P.thr 0) (closeVirtualWord S q.1.1.history q.1.2) q.2 ∧
    RowsSupportLT 0 (S.support 0) (castMsg (Nat.zero_add _).symm q.2)}

omit [Fintype F] [DecidableEq ι] in
@[simp]
private theorem mem_foldedRel_iff
    (x : FoldStmt S.R S.p × (wordSlot F ι k).bundle.Data) (m : Fin (2 ^ S.p) → F) :
    (x, m) ∈ foldedRel S P ↔
      x.1.claim.Holds m ∧ CloseTo S.work (P.thr 0) (closeVirtualWord S x.1.history x.2) m ∧
        RowsSupportLT 0 (S.support 0) (castMsg (Nat.zero_add S.p).symm m) :=
  Iff.rfl

/-- Trimming a supported working witness recovers the committed rows. -/
private def padState :=
  badEventsKnowledgeStateFunction (closePad S)
    (wordRel C k A)
    (paddedRel (A := A) S)
    (fun _ => .done) (fun _ _ v => S.trim v)
    fun x _ v _ h => Or.inl (close_trim_word S x.1 x.2 v h.1 h.2)

/-- Supported folding searches only rows with the prescribed width at each round. -/
private def foldState [LinearOrder ι] (mark : ℕ → ℝ≥0∞ → Prop)
    (hsec : ∃ e, CloseSecurity S P e) :=
  badEventsKnowledgeStateFunction
    (fun cl => foldLoop (B := (wordSlot F ι k).bundle) S.R k ⟨cl, []⟩)
    (paddedRel (A := A) S) (foldedRel S P)
    (fun x => foldLoopBadEvents S.R P.E P.estimates.d P.thr S.dom mark k (⟨x.1, []⟩, x.2))
    (fun x => supportedLoopExtract S.R P.E P.thr S.dom S.support k (⟨x.1, []⟩, x.2))
    fun x tr w _ hout => by
      obtain ⟨_, hs⟩ := hsec
      rw [eval_foldLoop] at hout
      exact or_iff_not_imp_right.mpr fun h =>
        supportedLoop_word S.R P.E hs.encoding S.dom hs.dom P.thr rfl S.support
          hs.lift hs.threshold x tr w hout.1 hout.2.1 hout.2.2 h

/-- The suffix tests the fixed claim and message against the input history and word. -/
def closeSuffixLanguage (fm : ClosePair S) : Set (ClosePair S × (wordSlot F ι k).bundle.Data) :=
  {x | fm.1.claim.Holds (S.rejoin fm.2) ∧
    CloseTo S.work (P.thr 0) (closeVirtualWord S x.1.1.history x.2) (S.rejoin fm.2)}

/-- The set of pairs with a unit witness whose published message satisfies the claim
and closeness test. -/
def closeSentRel : Set ((ClosePair S × (wordSlot F ι k).bundle.Data) × Unit) :=
  {x : ClosePair S × (wordSlot F ι k).bundle.Data | x ∈ closeSuffixLanguage S P x.1}.unitRelation

omit [Fintype F] [DecidableEq ι] in
@[simp]
theorem mem_closeSentRel_iff (x : ClosePair S × (wordSlot F ι k).bundle.Data) (w : Unit) :
    (x, w) ∈ closeSentRel S P ↔ x ∈ closeSuffixLanguage S P x.1 :=
  Iff.rfl

/-- The prover sends the supported coefficients. The extractor restores the trailing zeros. -/
private def messageState :=
  badEventsKnowledgeStateFunction (closeMessage S)
    (foldedRel S P)
    (closeSentRel S P)
    (fun _ => .message fun _ => .done) (fun _ tr _ => S.rejoin tr.1) fun _ tr _ _ h => by
      refine Or.inl ⟨h.1, h.2, ?_⟩
      simp only [CloseSpec.support, zero_mul, Nat.sub_zero]
      exact extendZero_last tr.1

variable (fm : ClosePair S)

/-- The set of sampled pairs whose public message satisfies the claim and agrees
with the virtual word on the sampled positions. The witness is ignored. -/
private def sampledRel :
    Set (((ClosePair S × List ι) × (wordSlot F ι k).bundle.Data) × (Fin (2 ^ S.p) → F)) :=
  {q | fm.1.claim.Holds (S.rejoin fm.2) ∧
    ∀ p ∈ q.1.1.2, S.work.enc (S.rejoin fm.2) p = closeVirtualWord S q.1.1.1.1.history q.1.2 p}

omit [Fintype F] [Fintype ι] [DecidableEq ι] in
@[simp]
private theorem mem_sampledRel_iff
    (x : (ClosePair S × List ι) × (wordSlot F ι k).bundle.Data) (m : Fin (2 ^ S.p) → F) :
    (x, m) ∈ sampledRel S fm ↔
      fm.1.claim.Holds (S.rejoin fm.2) ∧
        ∀ p ∈ x.1.2, S.work.enc (S.rejoin fm.2) p = closeVirtualWord S x.1.1.1.history x.2 p :=
  Iff.rfl

/-- The set of read pairs that keep the pending claims, oracle data and witness and
supply the published message to the final check. -/
private def closeReadRel :
    Set ((ReadStmt S.R × (wordSlot F ι k).bundle.Data) × (Fin (2 ^ S.p) → F)) :=
  (fun q => (((q.1.1.claims, S.rejoin fm.2), q.1.2), q.2)) ⁻¹'
    finalCheckInRel (B := (wordSlot F ι k).bundle)
      (checkRel (n := S.p) (O := (wordSlot F ι k).bundle) (fm.1.claim.Holds (S.rejoin fm.2)))

private def positionState :=
  badEventsKnowledgeStateFunction
    (positions (X := ClosePair S) (B := (wordSlot F ι k).bundle) (W := Fin (2 ^ S.p) → F)
      S.order)
    (closeSuffixLanguage S P fm).unitRelation
    (sampledRel S fm)
    (fun x => closePositionsBadEvents S.order S.work (P.thr 0)
      (closeVirtualWord S x.1.1.history x.2) (S.rejoin fm.2))
    (fun _ _ _ => ()) fun _ tr _ _ h => by
      obtain ⟨ch, ⟨⟩⟩ := tr
      rw [eval_positions] at h
      exact or_iff_not_imp_right.mpr fun hb =>
        ⟨h.1, Classical.byContradiction fun hn => hb (.inl ⟨hn, h.2⟩)⟩

/-- Passing the read claims gives agreement at the sampled positions. -/
private def readState :=
  badEventsKnowledgeStateFunction
    (fun sp : ClosePair S × List ι => readColumnsWord (W := Fin (2 ^ S.p) → F)
      S.R S.dom S.work k ⟨sp.1.1.history, sp.2, none, []⟩)
    (sampledRel S fm)
    (closeReadRel S fm)
    (fun _ => .done) (fun _ _ w => w) fun x tr _ _ h => by
      cases tr
      exact Or.inl ⟨h.2, close_agree S x.1.1.1.history x.2 x.1.2 (S.rejoin fm.2) h.1⟩

private def readCheckState :
    (oracleVerifier fun rs : ReadStmt S.R =>
      closeCheck (O := (wordSlot F ι k).bundle) S.checkMode
        (rs.claims, S.rejoin fm.2)).KnowledgeStateFunction (WitOut := Fin (2 ^ S.p) → F)
      (closeReadRel S fm)
      (checkRel (O := (wordSlot F ι k).bundle) (n := S.p) (fm.1.claim.Holds (S.rejoin fm.2))) :=
  KnowledgeStateFunction.comapFamily
    (fun _ : Unit => checkState (O := (wordSlot F ι k).bundle) (n := S.p)
      (fm.1.claim.Holds (S.rejoin fm.2)) S.checkMode) (fun _ => ())
    (fun x : ReadStmt S.R × (wordSlot F ι k).bundle.Data => ((x.1.claims, S.rejoin fm.2), x.2))

/-- The corrected low claim recovers the full claim before the final check. -/
private def lowState :=
  badEventsKnowledgeStateFunction (fun _ : Fin (2 ^ S.p) → F => closeLow S (fm.1.claim, fm.2))
    (checkRel (O := (wordSlot F ι k).bundle) (n := S.p) (fm.1.claim.Holds (S.rejoin fm.2)))
    (terminalLanguage F n (wordSlot F ι k).bundle).unitRelation
    (fun _ => .done) (fun _ _ _ => S.rejoin fm.2) fun _ _ _ _ h => by
      apply Or.inl
      apply (S.correct_iff _ _).mp
      rw [S.correct_rejoin]
      exact h

/-- The position draw, column reads, final check and optional Sum-check. -/
abbrev closeSuffixSpec : OracleProtocolSpec :=
  FreeM.append (positionsSpec S.PosChal) fun _ =>
  FreeM.append readSpec fun _ =>
  FreeM.append (closeCheckSpec S.checkMode) fun _ =>
  FreeM.append OracleProtocolSpec.done fun _ => tailSpec S.tailMode

/-- The input history determines the reads. The parameter `fm` supplies the message and
claim for the two final checks. -/
def closeSuffixWith (fm : ClosePair S) :
    OracleScript (ClosePair S) (wordSlot F ι k).bundle
      (LinearClaim F n × (Fin (2 ^ n) → F)) (wordSlot F ι k).bundle (closeSuffixSpec S)
      (Fin (2 ^ S.p) → F) (Fin (2 ^ n) → F) :=
  protocol
    input _x
    run sp ← positions S.order
    run rs ← fun sp => readColumnsWord S.R S.dom S.work k ⟨sp.1.1.history, sp.2, none, []⟩
    run _checked ← fun rs => closeCheck S.checkMode (rs.claims, S.rejoin fm.2)
    run low ← fun _ => closeLow S (fm.1.claim, fm.2)
    run closeEnd S.terminalMode S.tailMode

private def fixedSuffixState :
    (oracleVerifier (closeSuffixWith S fm)).KnowledgeStateFunction
      (closeSuffixLanguage S P fm).unitRelation
      (whirOutRel S.terminalMode) :=
    bindKnowledgeStateFunction (positions S.order) _ (positionState S P fm) <|
    bindKnowledgeStateFunction
      (fun sp : ClosePair S × List ι => readColumnsWord S.R S.dom S.work k
        ⟨sp.1.1.history, sp.2, none, []⟩) _ (readState S fm) <|
    bindKnowledgeStateFunction
      (fun rs : ReadStmt S.R => closeCheck S.checkMode (rs.claims, S.rejoin fm.2)) _
      (readCheckState S fm) <|
    bindKnowledgeStateFunction (fun _ => closeLow S (fm.1.claim, fm.2))
      (closeEnd S.terminalMode S.tailMode) (lowState S fm)
      (closeEndKnowledgeStateFunction S.terminalMode S.tailMode)

/-- The suffix uses the preceding message for the read checks and the final claim. -/
def closeSuffix :
    OracleScript (ClosePair S) (wordSlot F ι k).bundle
      (LinearClaim F n × (Fin (2 ^ n) → F)) (wordSlot F ι k).bundle (closeSuffixSpec S)
      (Fin (2 ^ S.p) → F) (Fin (2 ^ n) → F) :=
  protocol
    input fm
    run closeSuffixWith S fm

/-- The final checks establish the claim and closeness of the message sent after folding. -/
@[no_expose] def closeSuffixKnowledgeStateFunction :
    (oracleVerifier (closeSuffix S)).KnowledgeStateFunction (closeSentRel S P)
      (whirOutRel S.terminalMode) :=
  KnowledgeStateFunction.comapFamily (fixedSuffixState S P)
    (fun x : ClosePair S × (wordSlot F ι k).bundle.Data => x.1) id

omit [Fintype F] [DecidableEq ι] in
/-- After the message the final checks need no further witness. -/
theorem closeSuffixKnowledgeStateFunction_extractAlong
    (x : ClosePair S × (wordSlot F ι k).bundle.Data) (tr : OracleTranscript (closeSuffixSpec S))
    (w : Unit) :
    (closeSuffixKnowledgeStateFunction S P).extractAlong x tr w = some () := by
  unfold closeSuffixKnowledgeStateFunction
  erw [KnowledgeStateFunction.extractAlong_comapFamily]
  unfold fixedSuffixState
  erw [bindKnowledgeStateFunction_extractAlong_split,
    bindKnowledgeStateFunction_extractAlong_split,
    bindKnowledgeStateFunction_extractAlong_split, bindKnowledgeStateFunction_extractAlong_split,
    closeEndKnowledgeStateFunction_extractAlong]
  unfold lowState readCheckState readState positionState
  simp only [Option.bind_some]
  erw [badEventsKnowledgeStateFunction_extractAlong]
  simp only [Option.bind_some]
  erw [KnowledgeStateFunction.extractAlong_comapFamily, checkState_extractAlong]
  simp only [Option.bind_some]
  erw [badEventsKnowledgeStateFunction_extractAlong]
  simp only [Option.bind_some]
  erw [badEventsKnowledgeStateFunction_extractAlong]

end Composition

/-- The closing stage composes padding, supported folding, publication of the message
and verification of its columns and final claim. -/
@[no_expose] def closeStageKnowledgeStateFunction [LinearOrder ι] (S : CloseSpec F k C)
    (P : CloseBounds S A) (mark : ℕ → ℝ≥0∞ → Prop) (hsec : ∃ e, CloseSecurity S P e) :
    (oracleVerifier (closeStage S)).KnowledgeStateFunction
      (wordRel C k A)
      (whirOutRel S.terminalMode) :=
  bindKnowledgeStateFunction (closePad S) _ (padState (A := A) S) <|
  bindKnowledgeStateFunction (fun cl => foldLoop S.R k ⟨cl, []⟩) _
    (foldState S P mark hsec) <|
  bindKnowledgeStateFunction (closeMessage S) (closeSuffix S)
    (messageState S P) (closeSuffixKnowledgeStateFunction S P)

/-- The closing extractor reads the supported coefficients, undoes the folds and trims the
working rows. -/
theorem closeStageKnowledgeStateFunction_extractAlong [LinearOrder ι]
    (S : CloseSpec F k C) (P : CloseBounds S A)
    (mark : ℕ → ℝ≥0∞ → Prop) (hsec : ∃ e, CloseSecurity S P e)
    (x : LinearClaim F (k + n) × (wordSlot F ι k).bundle.Data)
    (tr : OracleTranscript (closeSpec S)) (w : Unit) :
    (closeStageKnowledgeStateFunction S P mark hsec).extractAlong x tr w =
      some (closeExtract S A P.E x tr w) := by
  unfold closeStageKnowledgeStateFunction
  erw [bindKnowledgeStateFunction_extractAlong_split, bindKnowledgeStateFunction_extractAlong_split,
    bindKnowledgeStateFunction_extractAlong_split, closeSuffixKnowledgeStateFunction_extractAlong]
  unfold messageState foldState padState
  simp only [Option.bind_some]
  erw [badEventsKnowledgeStateFunction_extractAlong]
  simp only [Option.bind_some]
  erw [badEventsKnowledgeStateFunction_extractAlong]
  simp only [Option.bind_some]
  erw [badEventsKnowledgeStateFunction_extractAlong, oracleAccepts_claim]
  rfl

omit [Fintype F] in
private theorem positionState_bounded (S : CloseSpec F k C) (P : CloseBounds S A)
    (fm : ClosePair S) (o : (wordSlot F ι k).bundle.Data) (e : StageErrors)
    (hm : ∀ good : Finset ι, good.card < P.thr 0 →
      (S.sampler.missCount good : ℝ≥0∞) / Fintype.card S.PosChal ≤ e.missErr)
    (u : UniformChallenges (positionsSpec S.PosChal)) :
    (positionState S P fm).BoundedAt ⟨u.draw⟩ (fun _ => e.missErr) (fm, o) := by
  unfold positionState
  refine boundedAt_badEventsKnowledgeStateFunction _ _ _ _ _ _ _ ?_
  obtain ⟨inst, _, rfl⟩ := uniform_next u
  refine ⟨?_, fun _ _ => trivial⟩
  let v := closeVirtualWord S fm.1.history o
  let good := univ.filter fun p => S.work.enc (S.rejoin fm.2) p = v p
  by_cases h : CloseTo S.work (P.thr 0) v (S.rejoin fm.2)
  · exact (prEvent_mono _ _ (fun _ => False) fun _ hb => hb.1 h).trans
      ((prEvent_false _).le.trans zero_le)
  refine le_trans ?_ (hm good (lt_of_not_ge h))
  refine (prEvent_mono _ _ (fun ch => ∀ p ∈ S.sampler.sample ch, p ∈ good) ?_).trans ?_
  · intro ch hb p hp
    rw [← S.order.sample_eq] at hp
    exact mem_filter.mpr ⟨mem_univ _, hb.2 p hp⟩
  · change Pr{let ch ← $ᵗ S.PosChal}[∀ p ∈ S.sampler.sample ch, p ∈ good] ≤ _
    rw [SampleableType.prEvent_uniformSample]
    apply le_of_eq
    unfold PositionSampler.missCount
    congr! 4

private theorem suffix_bounded (S : CloseSpec F k C) (P : CloseBounds S A)
    (e : StageErrors) (hs : CloseSecurity S P e)
    (x : LinearClaim F (k + n) × (wordSlot F ι k).bundle.Data)
    (tf : OracleTranscript (foldLoopSpec S.R k)) (msg : Fin (2 ^ n + S.ℓ) → F)
    (u : UniformChallenges (closeSuffixSpec S)) :
    (closeSuffixKnowledgeStateFunction S P).BoundedAt ⟨u.draw⟩
      (combineDraw (m := fun _ => ℝ≥0∞) oracleRoles (positionsSpec S.PosChal) _
        (fun _ => e.missErr) fun _ =>
      combineDraw (m := fun _ => ℝ≥0∞) oracleRoles readSpec _ (fun _ => 0) fun _ =>
      combineDraw (m := fun _ => ℝ≥0∞) oracleRoles (closeCheckSpec S.checkMode)
        _ (closeCheckError S.checkMode) fun _ =>
      combineDraw (m := fun _ => ℝ≥0∞) oracleRoles OracleProtocolSpec.done
        (fun _ => tailSpec S.tailMode) (fun _ => 0) fun _ => tailError S.tailMode)
      ((foldLoopEval S.R k ⟨S.initial x.1, []⟩ tf, msg), x.2) := by
  let fm : ClosePair S := (foldLoopEval S.R k ⟨S.initial x.1, []⟩ tf, msg)
  change (fixedSuffixState S P fm).BoundedAt _ _ (fm, x.2)
  unfold fixedSuffixState
  refine boundedAt_bindKnowledgeStateFunction_uniform _ _ _
    (fun v => positionState_bounded S P fm x.2 e hs.miss v.uniform) (fun tp v => ?_) u
  refine boundedAt_bindKnowledgeStateFunction_uniform _ _ _
    (fun _ _ _ p => by cases p) (fun tr r => ?_) v.uniform
  refine boundedAt_bindKnowledgeStateFunction_uniform _ _ _ ?_ (fun _ q => ?_) r.uniform
  · intro z
    rw [oracleAccepts_claim, oracleAccepts_claim]
    obtain ⟨ch, ⟨⟩⟩ := tp
    dsimp only
    erw [eval_positions]
    unfold readCheckState
    refine checkState_bounded (O := (wordSlot F ι k).bundle) (n := S.p)
      (fm.1.claim.Holds (S.rejoin fm.2)) S.checkMode _ hs.zeroEvading ?_ z.uniform
    simpa only [fm, closePrefixClaims, eval_foldLoop] using hs.reachable x tf msg ch tr
  · exact boundedAt_bindKnowledgeStateFunction_uniform _ _ _ (fun _ _ _ p => by cases p)
      (fun _ t => closeEndKnowledgeStateFunction_locallyBounded
        S.terminalMode S.tailMode t.uniform _) q.uniform

/-- Each challenge of the composed closing stage satisfies its bound in `closeRbrError`. -/
theorem closeStageKnowledgeStateFunction_locallyBounded [LinearOrder ι] (S : CloseSpec F k C)
    [HasUniformChallenges (closeSpec S)] (P : CloseBounds S A) (e : StageErrors)
    (hsec : CloseSecurity S P e) :
    KnowledgeStateFunction.LocallyBounded
      (closeStageKnowledgeStateFunction S P e.mark ⟨e, hsec⟩)
      ⟨uniformDraw (closeSpec S)⟩ (closeRbrError S P e) := by
  intro x
  unfold closeStageKnowledgeStateFunction closeRbrError
  refine boundedAt_bindKnowledgeStateFunction_uniform _ _ x
    (fun _ _ _ p => by cases p) (fun _ u => ?_) HasUniformChallenges.uniform
  refine boundedAt_bindKnowledgeStateFunction_uniform _ _ _ ?_ (fun tf v => ?_) u.uniform
  · intro r
    unfold foldState
    refine boundedAt_badEventsKnowledgeStateFunction _ _ _ _ _ _ _ ?_
    exact foldLoopBadEvents_bounded S.R P.E P.estimates.d A S.dom e P.estimates.foldList hsec.mca
      hsec.claimSoundness hsec.foldList k le_rfl _ r.uniform
  refine boundedAt_bindKnowledgeStateFunction_uniform _ _ _ ?_ (fun tm z => ?_) v.uniform
  · intro _ _ _ path h _
    cases path with
    | root => cases h
    | down _ tail => cases tail
  · rw [oracleAccepts_claim, oracleAccepts_claim, oracleAccepts_claim, eval_foldLoop]
    exact suffix_bounded S P e hsec x tf tm.1 z.uniform

end Close

end Whir
