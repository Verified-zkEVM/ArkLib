/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import ArkLib.ProofSystem.Whir.Protocol.Chain

/-!
# Round-by-round knowledge soundness of the generic WHIR protocol

This module proves round-by-round knowledge soundness of the generic WHIR protocol
(`ArkLib.ProofSystem.Whir.Protocol.Chain`) from named, computable knowledge state functions.

The input relation `whirInRel` asks that the claim holds on the message and that the message is a
candidate for the committed word: its interleaved encoding agrees with the word on at least `A`
positions. This is the constrained Reed–Solomon relation of [ACFY24] in its list-decoding form. The
output relation `whirOutRel` is the output relation of the terminal stage: in the deferred mode it
asks that the folded claim holds on the sent message, and in the direct mode it asks nothing.

The closing stage has a bad-event state function. Its extractor reads the message that the prover
sent in the clear and undoes the folding loop with `foldLoopExtract`. The state function of the
levels composes the state functions of the levels with `bindKnowledgeStateFunction`, by recursion
on the telescope, and the state function of WHIR composes the levels with the closing stage. Each
state function comes with a read-back theorem `*_extractAlong` that computes its extractor.

## Main definitions

* `Whir.whirInRel`, `Whir.whirOutRel`: the input and output relations.
* `Whir.CloseBounds`, `Whir.CloseSecurity`: the bounds and hypotheses of the closing stage.
* `Whir.closeBadEvents`, `Whir.closeExtract`, `Whir.closeStageKnowledgeStateFunction`: the state
  function of the closing stage.
* `Whir.Levels.Bounds`, `Whir.Levels.outThr`, `Whir.Levels.Secure`: the bounds and hypotheses of a
  telescope.
* `Whir.whirLevelsKnowledgeStateFunction`, `Whir.whirKnowledgeStateFunction`: the composed state
  functions.
* `Whir.closeRbrError`, `Whir.whirLevelsRbrError`, `Whir.whirRbrError`: the errors, node by node.
* `Whir.closeErrorSum`, `Whir.whirLevelsErrorSum`, `Whir.whirErrorSum`: their sums along a path.

## Main statements

* `Whir.whirInRel_iff`: the input relation unfolds to the claim and the agreement.
* `Whir.closeStageKnowledgeStateFunction_extractAlong`,
  `Whir.whirLevelsKnowledgeStateFunction_extractAlong`,
  `Whir.whirKnowledgeStateFunction_extractAlong`: the extractors, computed.
* `Whir.closeStageKnowledgeStateFunction_locallyBounded`,
  `Whir.whirLevelsKnowledgeStateFunction_locallyBounded`,
  `Whir.whirKnowledgeStateFunction_locallyBounded`: the local bounds.
* `Whir.whir_rbrKnowledgeSoundness`: round-by-round knowledge soundness of WHIR.
* `Whir.whirRbrError_sum_le`: the errors along a path sum to at most the sum of the level errors
  and the closing error.

## References

* [ACFY24] Gal Arnon, Alessandro Chiesa, Giacomo Fenzi, and Eylon Yogev. *WHIR: Reed–Solomon
  Proximity Testing with Super-Fast Verification*.
-/

@[expose] public section

namespace Whir

open Interactive Interactive.Choreo OracleComp PFunctor Finset
open scoped ENNReal

/-! ## Relations -/

section Relations

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {ι : Type} [Fintype ι] {k n : ℕ}

/-- **The input relation of WHIR** with threshold `A`: the claim holds on the message, and the
message is a candidate for the committed word under the code `C` with `k` row bits. It is
`wordRel C k A`. -/
abbrev whirInRel (C : EvaluableCode F n ι) (k A : ℕ) :
    LinearClaim F (k + n) × (wordSlot F ι k).bundle.Data → (Fin (2 ^ (k + n)) → F) → Prop :=
  wordRel C k A

/-- **The input relation unfolds** to the claim and the agreement: the claim holds on the message,
and the interleaved encoding of the message agrees with the committed word on at least `A`
positions. -/
theorem whirInRel_iff (C : EvaluableCode F n ι) (k A : ℕ)
    (x : LinearClaim F (k + n) × (wordSlot F ι k).bundle.Data) (m : Fin (2 ^ (k + n)) → F) :
    whirInRel C k A x m ↔
      x.1.Holds m ∧ A ≤ #(univ.filter fun y => C.interleavedWord k m y = x.2 y) := by
  simp [wordRel, CandidateRel, AllHold, and_comm]

omit [Fintype F] in
/-- **The output relation of WHIR** in the terminal mode `mode`: `terminalOutRel` with the output
witness `Unit` and no further condition. In the deferred mode the folded claim holds on the sent
message, and in the direct mode, where the verifier has checked the claim, the relation asks
nothing. The output witness is `Unit` because the extractor reads the message from the
transcript. -/
def whirOutRel {B : OracleBundle} (mode : TerminalMode) :
    (LinearClaim F n × (Fin (2 ^ n) → F)) × B.Data → Unit → Prop :=
  terminalOutRel mode fun _ _ _ _ => True

end Relations

/-! ## The closing stage -/

section Close

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {ι : Type} [Fintype ι] [DecidableEq ι]
  {k n : ℕ} {C : EvaluableCode F n ι} {A : ℕ}

/-- **The bounds of the closing stage**, for a last word with threshold `A`: the product encoding
`E` of the code, the degree `d` of the folding round, the error and the list size of each fold
round, and the miss error of the positions. -/
structure CloseBounds (S : CloseSpec F k C) (A : ℕ) : Type where
  /-- The product encoding of the code. -/
  E : ProductEncoding F n ι
  /-- The degree bound of the folding round. -/
  d : ℕ
  /-- The mutual correlated agreement error of fold round `j`. -/
  foldErr : ℕ → ℝ≥0∞
  /-- The list size of the input of fold round `j`. -/
  foldList : ℕ → ℕ
  /-- The miss error of the positions. -/
  missErr : ℝ≥0∞

/-- **The threshold of fold level `j`** of the closing stage: `foldThr A k loss j`. At the folded
word (`j = 0`) it is the read threshold. -/
def CloseBounds.thr {S : CloseSpec F k C} (_P : CloseBounds S A) (j : ℕ) : ℕ :=
  foldThr A k S.R.loss j

/-- **The hypotheses of round-by-round knowledge soundness of the closing stage.** The encoding is
the code with the field values of the stage. The folding round has claim soundness, the mutual
correlated agreement bound, the witness lift and the row lift at every round, and the candidate
lists of the fold rounds are bounded. The sampler misses with probability at most `missErr`. In
the batched mode the schedule is zero evading and every error vector is reachable. -/
structure CloseSecurity (S : CloseSpec F k C) (P : CloseBounds S A) : Prop where
  /-- The encoding is the code. -/
  encoding : P.E.toEvaluableCode = C
  /-- The domain of the encoding has the field values of the stage. -/
  dom : ⇑P.E.dom = S.dom
  /-- The degree bound is one less than the message length. -/
  degree : P.d + 1 = 2 ^ n
  /-- The domain has room for the folded message. -/
  card : 2 ^ n ≤ Fintype.card ι
  /-- Claim soundness at every round. -/
  claimSoundness : ∀ j < k, S.R.ClaimSoundness j
  /-- Mutual correlated agreement at every round. -/
  mca : ∀ j < k, S.R.McaBoundAt P.E.dom j P.d (P.thr j) (P.foldErr j)
  /-- The witness lift at every round. -/
  witnessLift : ∀ j < k, S.R.NonExceptionalWitnessLift P.E.dom j P.d (P.thr j)
  /-- The row lift at every round. -/
  rowLift : ∀ j < k, S.R.RowLiftCompat P.E j P.d
  /-- The candidate lists of the fold rounds are bounded. -/
  foldList : ∀ j < k, ∀ y : FoldStmt S.R (j + 1 + n) × (wordSlot F ι k).bundle.Data,
    (candidates P.E.toEvaluableCode (j + 1) (P.thr (j + 1))
      (foldWord S.R S.dom (j + 1) y)).card ≤ P.foldList j
  /-- The sampler misses a set of fewer than the read threshold positions with probability at
  most `missErr`. -/
  miss : ∀ good : Finset ι, good.card < P.thr 0 →
    (S.sampler.missCount good : ℝ≥0∞) / Fintype.card S.PosChal ≤ P.missErr
  /-- In the batched mode, the schedule is zero evading. -/
  zeroEvading : S.checkMode = .batched → S.checkBatch.IsZeroEvading
  /-- In the batched mode, every error vector of a list of claims is reachable. -/
  reachable : S.checkMode = .batched → ∀ (cls : List (LinearClaim F n)) (m : Fin (2 ^ n) → F),
    S.checkBatch.Reachable fun i => (LinearClaim.nth cls i).error m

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

/-- **The bad events of the closing check** in the mode `mode`: none in the direct mode, and a seed
under which a failing message satisfies the combined claim in the batched mode. -/
def closeCheckBadEvents {O : OracleBundle} {Ch : Type} {t : ℕ} (B : BatchSchedule F Ch t) :
    (mode : CheckMode) → (List (LinearClaim F n) × (Fin (2 ^ n) → F)) × O.Data →
      BadEventTree oracleRoles (closeCheckSpec Ch mode)
  | .direct, _ => .done
  | .batched, x =>
    finalCheckBatchedOfListBadEvents B ((⟨x.1.1.take t, List.length_take_le _ _⟩, x.1.2), x.2)

/-- **The bad events of the closing stage.** The bad events of the folding loop, then the miss of
the positions for the sent message, and the bad seed of a batched check, each at the statement that
the earlier stages of the transcript output. The final message, the read and the terminal stage
have no bad event. -/
def closeBadEvents (S : CloseSpec F k C) (P : CloseBounds S A)
    (x : LinearClaim F (k + n) × (wordSlot F ι k).bundle.Data) :
    BadEventTree oracleRoles (closeSpec S) :=
  (foldLoopBadEvents S.R P.E P.d P.thr S.dom k (⟨x.1, []⟩, x.2)).append fun tr₁ =>
  let fs := ((foldLoop (B := (wordSlot F ι k).bundle) S.R k ⟨x.1, []⟩).eval x.2 tr₁).2.1
  (BadEventTree.none (finalMessageSpec F n)).append fun tr₂ =>
  (closePositionsBadEvents S.order C (P.thr 0) (closeVirtualWord S fs.history x.2)
    tr₂.1).append fun tr₃ =>
  (BadEventTree.none readSpec).append fun tr₄ =>
  let rs := ((readColumnsWord (W := Fin (2 ^ n) → F) S.R S.dom C k
    ⟨fs.history, S.order.order tr₃.1, none, []⟩).eval x.2 tr₄).2.1
  BadEventTree.append (p₂ := fun _ => finalCheckSpec)
    (closeCheckBadEvents S.checkBatch S.checkMode ((rs.claims, tr₂.1), x.2)) fun _ => .done

/-- **The extractor of the closing stage.** It reads the message that the prover sent in the clear
and undoes the folding loop with `foldLoopExtract`. The output witness is `Unit`. -/
def closeExtract (S : CloseSpec F k C) (P : CloseBounds S A) (elems : List F)
    (x : LinearClaim F (k + n) × (wordSlot F ι k).bundle.Data)
    (tr : OracleTranscript (closeSpec S)) (_w : Unit) : Fin (2 ^ (k + n)) → F :=
  let sp := Generic.Transcript.split (foldLoopSpec S.R k) _ tr
  let msg : Fin (2 ^ n) → F := (Generic.Transcript.split (finalMessageSpec F n) _ sp.2).1.1
  foldLoopExtract S.R P.E P.thr S.dom elems k (⟨x.1, []⟩, x.2) sp.1 msg

omit [Fintype F] [Fintype ι] [DecidableEq ι] in
/-- With no bad seed, both closing checks certify every claim on the sent message. -/
private theorem closeCheck_spec {O : OracleBundle} {Ch : Type} {t : ℕ}
    (B : BatchSchedule F Ch t) (mode : CheckMode) (cls : List (LinearClaim F n))
    (m : Fin (2 ^ n) → F) (o : O.Data) (tr : OracleTranscript (closeCheckSpec Ch mode))
    (h : ∀ chk ∈ ((closeCheck (O := O) B mode (cls, m)).eval o tr).1, chk.holds = true)
    (hb : ¬ (closeCheckBadEvents (O := O) B mode ((cls, m), o)).Occurs tr) :
    ((closeCheck (O := O) B mode (cls, m)).eval o tr).2 = (m, o) ∧ AllHold cls m := by
  cases mode with
  | direct => exact ⟨rfl, of_decide_eq_true (h _ List.mem_cons_self)⟩
  | batched =>
    obtain ⟨seed, ⟨⟩⟩ := tr
    have hlen : cls.length ≤ t := of_decide_eq_true (h _ List.mem_cons_self)
    refine ⟨rfl, ?_⟩
    have hc : AllHold (cls.take t) m := by
      by_contra hn
      exact hb (.inl ⟨hn, of_decide_eq_true (h _ (List.mem_cons_of_mem _ List.mem_cons_self))⟩)
    rwa [List.take_of_length_le hlen] at hc

omit [Fintype F] [Fintype ι] [DecidableEq ι] in
/-- Passing the read claims gives agreement with the folded word at each sampled position. -/
private theorem close_agree (S : CloseSpec F k C) (hist : List (S.R.PreChal × S.R.Chal))
    (o : (wordSlot F ι k).bundle.Data) (pos : List ι) (m : Fin (2 ^ n) → F)
    (h : AllHold ((readColumnsWord (W := Fin (2 ^ n) → F) S.R S.dom C k
      ⟨hist, pos, none, []⟩).eval o ⟨⟩).2.1.claims m) :
    ∀ p ∈ pos, C.enc m p = closeVirtualWord S hist o p := by
  rw [readColumnsWord, eval_readColumns] at h
  change AllHold ([] ++ readClaims C (R := S.R) ⟨hist, pos, none, []⟩
    (List.ofFn fun i : Fin pos.length => closeVirtualWord S hist o pos[i.val])) m at h
  rw [List.nil_append, List.ofFn_getElem_eq_map, readClaims] at h
  dsimp only at h
  rw [← List.map_prod_left_eq_zip, List.map_map] at h
  exact fun _ hp => h _ (List.mem_map_of_mem hp)

/-- **The terminal condition of the closing stage.** If every check of the stage holds and the
output satisfies `whirOutRel`, then the extracted message is a candidate for the last word that
satisfies the input claim, or a bad event of the stage occurs. -/
theorem closeStage_knowledgeTerminal (S : CloseSpec F k C) (P : CloseBounds S A)
    (hsec : CloseSecurity S P) (elems : List F) (helems : ∀ a, a ∈ elems)
    (x : LinearClaim F (k + n) × (wordSlot F ι k).bundle.Data)
    (tr : OracleTranscript (closeSpec S)) (w : Unit)
    (hchk : ∀ chk ∈ ((closeStage S x.1).eval x.2 tr).1, chk.holds = true)
    (hout : whirOutRel S.terminalMode
      (((closeStage S x.1).eval x.2 tr).2.1, ((closeStage S x.1).eval x.2 tr).2.2) w) :
    wordRel C k A x (closeExtract S P elems x tr w) ∨ (closeBadEvents S P x).Occurs tr := by
  obtain ⟨tf, u, rfl⟩ := split_stages tr
  obtain ⟨⟨msg, ⟨⟩⟩, v, rfl⟩ := split_stages u
  obtain ⟨⟨ch, ⟨⟩⟩, y, rfl⟩ := split_stages v
  obtain ⟨⟨⟩, z, hy⟩ := split_stages y
  subst y
  obtain ⟨tc, ⟨⟩, rfl⟩ := split_stages z
  refine or_iff_not_imp_right.mpr fun hb => ?_
  simp only [closeBadEvents, good_stages, Generic.Transcript.split_append, eval_foldLoop] at hb
  obtain ⟨hf, -, hp, -, hb, -⟩ := hb
  simp only [closeStage, eval_stages, Generic.Transcript.split_append, eval_foldLoop] at hchk hout
  erw [eval_finalMessage, eval_positions] at hchk hout
  let fs := foldLoopEval S.R k ⟨x.1, []⟩ tf
  let rs := ((readColumnsWord (W := Fin (2 ^ n) → F) S.R S.dom C k
    ⟨fs.history, S.order.order ch, none, []⟩).eval x.2 ⟨⟩).2.1
  have hor : ((readColumnsWord (W := Fin (2 ^ n) → F) S.R S.dom C k
      ⟨fs.history, S.order.order ch, none, []⟩).eval x.2 ⟨⟩).2.2 = x.2 := by
    rw [readColumnsWord, eval_readColumns]
  erw [hor] at hchk hout
  obtain ⟨heq, hall⟩ := closeCheck_spec (O := (wordSlot F ι k).bundle) S.checkBatch
    S.checkMode rs.claims msg x.2 tc (fun c h => hchk c (by
      simp only [List.mem_append]
      exact .inr (.inr (.inr (.inr (.inl h)))))) hb
  erw [heq] at hchk hout
  erw [eval_terminal] at hchk hout
  have hcl : fs.claim.Holds msg := by
    have hc : S.terminalMode = .deferred ∨ fs.claim.Holds msg :=
      of_decide_eq_true (hchk _ (by
        simp only [List.mem_append]
        exact .inr (.inr (.inr (.inr (.inr List.mem_cons_self))))))
    rcases hc with hd | hc
    · unfold whirOutRel terminalOutRel at hout
      rw [ite_eq_left hd] at hout
      exact hout.2
    · exact hc
  simp only [closeExtract, Generic.Transcript.split_append]
  refine foldLoop_word S.R P.E hsec.encoding S.dom hsec.dom hsec.degree hsec.card P.thr rfl
    hsec.rowLift hsec.witnessLift elems helems x tf msg hcl ?_ hf
  by_contra hn
  exact hp (.inl ⟨hn, close_agree S fs.history x.2 (S.order.order ch) msg hall⟩)

/-- **The state function of the closing stage**, from `wordRel C k A` to `whirOutRel`: the
bad-event state function of `closeStage S` with the bad events `closeBadEvents` and the extractor
`closeExtract`. -/
def closeStageKnowledgeStateFunction (S : CloseSpec F k C) (P : CloseBounds S A)
    (hsec : CloseSecurity S P) (elems : List F) (helems : ∀ a, a ∈ elems) :
    (oracleVerifier (closeStage S)).KnowledgeStateFunction
      (W := fun _ _ => Unit) (wordRel C k A)
      (fun _ _ => whirOutRel S.terminalMode) :=
  badEventsKnowledgeStateFunction (closeStage S) (wordRel C k A) (whirOutRel S.terminalMode)
    (closeBadEvents S P) (closeExtract S P elems)
    fun x tr w hchk hout => closeStage_knowledgeTerminal S P hsec elems helems x tr w hchk hout

/-- **The extractor of the state function of the closing stage is `closeExtract`**, along every
transcript. -/
theorem closeStageKnowledgeStateFunction_extractAlong (S : CloseSpec F k C) (P : CloseBounds S A)
    (hsec : CloseSecurity S P) (elems : List F) (helems : ∀ a, a ∈ elems)
    (x : LinearClaim F (k + n) × (wordSlot F ι k).bundle.Data)
    (tr : OracleTranscript (closeSpec S)) (w : Unit) :
    (closeStageKnowledgeStateFunction S P hsec elems helems).extractAlong x tr w =
      some (closeExtract S P elems x tr w) :=
  badEventsKnowledgeStateFunction_extractAlong (closeStage S) _ _ _ _ _ x tr w

/-- **The errors of the closing check** in the mode `mode`: none in the direct mode, and the
evasion error of the schedule at the seed in the batched mode. -/
noncomputable def closeCheckError {Ch : Type} [Fintype Ch] {t : ℕ} (B : BatchSchedule F Ch t) :
    (mode : CheckMode) → ChallengeNode oracleRoles (closeCheckSpec Ch mode) → ℝ≥0∞
  | .direct => fun _ => 0
  | .batched => fun _ => evasionError B

/-- The sum of the errors of the closing check along every path, in the mode `mode`. -/
noncomputable def closeCheckErrorSum {Ch : Type} [Fintype Ch] {t : ℕ}
    (B : BatchSchedule F Ch t) : CheckMode → ℝ≥0∞
  | .direct => 0
  | .batched => evasionError B

/-- **The round-by-round error of the closing stage**, node by node: the fold error at the
challenge of each fold round, the miss error at the positions, and the error of the closing
check. -/
noncomputable def closeRbrError (S : CloseSpec F k C) (P : CloseBounds S A) :
    ChallengeNode oracleRoles (closeSpec S) → ℝ≥0∞ :=
  combineDraw (m := fun _ => ℝ≥0∞) oracleRoles (foldLoopSpec S.R k) _
    (foldLoopError S.R k fun j => foldChalError S.R (P.foldErr j) (P.foldList j)) fun _ =>
  combineDraw (m := fun _ => ℝ≥0∞) oracleRoles (finalMessageSpec F n) _ (fun _ => 0) fun _ =>
  combineDraw (m := fun _ => ℝ≥0∞) oracleRoles (positionsSpec S.PosChal) _
    (fun _ => P.missErr) fun _ =>
  combineDraw (m := fun _ => ℝ≥0∞) oracleRoles readSpec _ (fun _ => 0) fun _ =>
  combineDraw (m := fun _ => ℝ≥0∞) oracleRoles (closeCheckSpec S.CheckChal S.checkMode)
    (fun _ => finalCheckSpec) (closeCheckError S.checkBatch S.checkMode) fun _ _ => 0

/-- **The sum of the errors of the closing stage**: the fold errors of the `k` rounds, the miss
error and the error of the closing check. -/
noncomputable def closeErrorSum (S : CloseSpec F k C) (P : CloseBounds S A) : ℝ≥0∞ :=
  ∑ j : Fin k, foldChalError S.R (P.foldErr j) (P.foldList j) + P.missErr +
    closeCheckErrorSum S.checkBatch S.checkMode

omit [DecidableEq F] [Fintype ι] [DecidableEq ι] in
/-- **The errors along a path of the closing stage** sum to at most `closeErrorSum`. -/
theorem closeRbrError_sum_le (S : CloseSpec F k C) (P : CloseBounds S A)
    (path : FreeM.Path (closeSpec S)) :
    ∑ c ∈ challengeNodesOn oracleRoles (closeSpec S) path, closeRbrError S P c ≤
      closeErrorSum S P := by
  simp only [closeRbrError, sum_challengeNodesOn_combineDraw, Finset.sum_const_zero, zero_add,
    add_zero, closeErrorSum, add_assoc]
  refine add_le_add (foldLoopError_sum_le _ _ _ _) (add_le_add (sum_singleChallenge _ _).le ?_)
  suffices ∀ (mode : CheckMode) (p : FreeM.Path (closeCheckSpec S.CheckChal mode)),
      ∑ c ∈ challengeNodesOn oracleRoles (closeCheckSpec S.CheckChal mode) p,
        closeCheckError S.checkBatch mode c ≤ closeCheckErrorSum S.checkBatch mode from this _ _
  rintro (_ | _) p
  · simp [closeCheckError, closeCheckErrorSum]
  · exact (sum_singleChallenge _ _).le

/-- **The state function of the closing stage is locally bounded**, with the uniform sampler and
the errors `closeRbrError`. -/
theorem closeStageKnowledgeStateFunction_locallyBounded (S : CloseSpec F k C)
    [HasUniformChallenges (closeSpec S)] (P : CloseBounds S A) (hsec : CloseSecurity S P)
    (elems : List F) (helems : ∀ a, a ∈ elems) :
    KnowledgeStateFunction.LocallyBoundedOfNodes
      (closeStageKnowledgeStateFunction S P hsec elems helems)
      ⟨uniformDraw (closeSpec S)⟩ (closeRbrError S P) := by
  unfold closeStageKnowledgeStateFunction
  refine locallyBoundedOfNodes_badEventsKnowledgeStateFunction _ _ _ _ _ (fun x => ?_) _
  unfold closeBadEvents closeRbrError
  refine boundedUniform_append
    (foldLoopBadEvents_bounded S.R P.E P.d A S.dom P.foldErr P.foldList hsec.mca
      hsec.claimSoundness hsec.foldList k le_rfl _) (fun tr₁ => ?_) _
  refine boundedUniform_append (fun _ => BadEventTree.bounded_none _) (fun tr₂ => ?_)
  refine boundedUniform_append ?_ (fun tr₃ => ?_)
  · intro u
    obtain ⟨inst, _, rfl⟩ := uniformNext u
    refine ⟨?_, fun _ _ => trivial⟩
    let fs := ((foldLoop (B := (wordSlot F ι k).bundle) S.R k ⟨x.1, []⟩).eval x.2 tr₁).2.1
    let v := closeVirtualWord S fs.history x.2
    let good := univ.filter fun p => C.enc tr₂.1 p = v p
    by_cases h : CloseTo C (P.thr 0) v tr₂.1
    · exact (prEvent_mono _ _ (fun _ => False) fun _ hb => hb.1 h).trans
        ((prEvent_false _).le.trans zero_le)
    refine le_trans ?_ (hsec.miss good (lt_of_not_ge h))
    refine (prEvent_mono _ _ (fun ch => ∀ p ∈ S.sampler.sample ch, p ∈ good) ?_).trans ?_
    · intro ch hb p hp
      rw [← S.order.sample_eq] at hp
      exact mem_filter.mpr ⟨mem_univ _, hb.2 p hp⟩
    · change Pr{let ch ← $ᵗ S.PosChal}[∀ p ∈ S.sampler.sample ch, p ∈ good] ≤ _
      rw [SampleableType.prEvent_uniformSample]
      apply le_of_eq
      unfold PositionSampler.missCount
      congr! 4
  refine boundedUniform_append (fun _ => BadEventTree.bounded_none _) (fun tr₄ => ?_)
  refine boundedUniform_append ?_ (fun _ _ => trivial)
  generalize hm : S.checkMode = mode
  cases mode with
  | direct => exact fun _ => trivial
  | batched =>
    intro u
    obtain ⟨inst, _, rfl⟩ := uniformNext u
    exact ⟨prob_finalCheckBatchedOfListBad_le (O := (wordSlot F ι k).bundle)
      S.checkBatch (hsec.zeroEvading hm) _ (hsec.reachable hm _ _), fun _ _ => trivial⟩

end Close

/-! ## The levels -/

section Levels

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

/-- Uniform local bounds compose when the suffix sampler can vary with the prefix path. -/
private theorem boundedUniform_bind {In Mid Out : OracleBundle} {X Y Z P Q R A B C : Type}
    {p q : OracleProtocolSpec} (s : Choreo.OracleScript X In Y Mid p P Q)
    (t : Choreo.OracleScript Y Mid Z Out q Q R) {r : X × In.Data → A → Prop}
    {m : Y × Mid.Data → B → Prop} {z : Z × Out.Data → C → Prop}
    {G : (oracleVerifier s).KnowledgeStateFunction (W := fun _ _ => B) r (fun _ _ => m)}
    {H : (oracleVerifier t).KnowledgeStateFunction (W := fun _ _ => C) m (fun _ _ => z)}
    {e : ChallengeNode oracleRoles p → ℝ≥0∞} {f : ChallengeNode oracleRoles q → ℝ≥0∞}
    (hg : ∀ u : HasUniformChallenges p, KnowledgeStateFunction.LocallyBoundedOfNodes G
      ⟨u.uniform.draw⟩ e)
    (hh : ∀ u : HasUniformChallenges q, KnowledgeStateFunction.LocallyBoundedOfNodes H
      ⟨u.uniform.draw⟩ f)
    (u : UniformChallenges (p.append fun _ => q)) :
    KnowledgeStateFunction.LocallyBoundedOfNodes (bindKnowledgeStateFunction s t G H)
      ⟨u.draw⟩ (combineDraw (m := fun _ => ℝ≥0∞) oracleRoles p (fun _ => q) e fun _ => f) := by
  obtain ⟨v, w, rfl⟩ := splitUniform p q u
  rw [UniformChallenges.draw_append]
  exact locallyBoundedOfNodes_bindPathKnowledgeStateFunction (p₂ := fun _ => q)
    s (fun _ => t) _ _ G (fun _ => H) _ _ (hg ⟨v⟩) fun path => hh ⟨w path⟩

/-- **The bounds of a telescope** from the threshold `Ain` of the first word: for each level, the
threshold of its new word and its bounds. -/
def Levels.Bounds {D Df : FinDomain} {k kf n nf : ℕ} {C : EvaluableCode F n D.carrier}
    {Cf : EvaluableCode F nf Df.carrier} : Levels F D k C Df kf Cf → ℕ → Type
  | .nil _, _ => Unit
  | .cons L rest, Ain => (Amid : ℕ) × LevelBounds L Ain Amid × rest.Bounds Amid

/-- **The threshold of the last word** of a telescope with the bounds `Ps`: the first threshold
with no level, and the threshold of the last level otherwise. -/
def Levels.outThr {D Df : FinDomain} {k kf n nf : ℕ} {C : EvaluableCode F n D.carrier}
    {Cf : EvaluableCode F nf Df.carrier} :
    (Ls : Levels F D k C Df kf Cf) → (Ain : ℕ) → Ls.Bounds Ain → ℕ
  | .nil _, Ain, _ => Ain
  | .cons _ rest, _, Ps => rest.outThr Ps.1 Ps.2.2

/-- **The hypotheses of round-by-round knowledge soundness of a telescope**: every level satisfies
`LevelSecurity` with its bounds. -/
def Levels.Secure {D Df : FinDomain} {k kf n nf : ℕ} {C : EvaluableCode F n D.carrier}
    {Cf : EvaluableCode F nf Df.carrier} :
    (Ls : Levels F D k C Df kf Cf) → (Ain : ℕ) → Ls.Bounds Ain → Prop
  | .nil _, _, _ => True
  | .cons L rest, _, Ps => LevelSecurity L Ps.2.1 ∧ rest.Secure Ps.1 Ps.2.2

/-- **The extractor of a telescope.** With no level it is the identity. With a level it extracts
the message of the next word from the rest of the transcript and then applies `levelExtract`. -/
def whirLevelsExtract (elems : List F) {D Df : FinDomain} {k kf n nf : ℕ}
    {C : EvaluableCode F n D.carrier} {Cf : EvaluableCode F nf Df.carrier} :
    (Ls : Levels F D k C Df kf Cf) → (Ain : ℕ) → Ls.Bounds Ain →
      LinearClaim F (k + n) × (wordSlot F D.carrier k).bundle.Data →
      OracleTranscript (whirLevelsSpec Ls) → (Fin (2 ^ (kf + nf)) → F) → Fin (2 ^ (k + n)) → F
  | .nil _, _, _, _, _, w => w
  | .cons L rest, _, Ps, x, tr, w =>
    let sp := Generic.Transcript.split (levelSpec L) (fun _ => whirLevelsSpec rest) tr
    let y := (((oracleAccepts (levelStep L)).claim x sp.1).1,
      ((oracleAccepts (levelStep L)).claim x sp.1).2)
    levelExtract L Ps.2.1 elems x sp.1 (whirLevelsExtract elems rest Ps.1 Ps.2.2 y sp.2 w)

/-- **The state function of a telescope**, from `wordRel C k Ain` to `wordRel Cf kf (outThr ..)`.
With no level it is the bad-event state function with no event and the identity extractor. With a
level it is `bindKnowledgeStateFunction` of the state function of the level and that of the
rest. -/
def whirLevelsKnowledgeStateFunction (elems : List F) (helems : ∀ a, a ∈ elems)
    {D Df : FinDomain} {k kf n nf : ℕ} {C : EvaluableCode F n D.carrier}
    {Cf : EvaluableCode F nf Df.carrier} :
    (Ls : Levels F D k C Df kf Cf) → (Ain : ℕ) → (Ps : Ls.Bounds Ain) → Ls.Secure Ain Ps →
      (oracleVerifier (whirLevels Ls)).KnowledgeStateFunction
        (W := fun _ _ => Fin (2 ^ (kf + nf)) → F) (wordRel C k Ain)
        (fun _ _ => wordRel Cf kf (Ls.outThr Ain Ps))
  | .nil C, Ain, _, _ =>
    badEventsKnowledgeStateFunction (whirLevels (.nil C)) (wordRel C k Ain) (wordRel C k Ain)
      (fun _ => .done) (fun _ _ w => w) fun _ _ _ _ hout => Or.inl hout
  | .cons L rest, _, Ps, hs =>
    bindKnowledgeStateFunction (levelStep L) (whirLevels rest)
      (levelStepKnowledgeStateFunction L Ps.2.1 hs.1 elems helems)
      (whirLevelsKnowledgeStateFunction elems helems rest Ps.1 Ps.2.2 hs.2)

/-- **The extractor of the state function of a telescope is `whirLevelsExtract`**, along every
transcript. -/
theorem whirLevelsKnowledgeStateFunction_extractAlong (elems : List F) (helems : ∀ a, a ∈ elems)
    {D Df : FinDomain} {k kf n nf : ℕ} {C : EvaluableCode F n D.carrier}
    {Cf : EvaluableCode F nf Df.carrier} :
    (Ls : Levels F D k C Df kf Cf) → (Ain : ℕ) → (Ps : Ls.Bounds Ain) → (hs : Ls.Secure Ain Ps) →
    (x : LinearClaim F (k + n) × (wordSlot F D.carrier k).bundle.Data) →
    (tr : OracleTranscript (whirLevelsSpec Ls)) → (w : Fin (2 ^ (kf + nf)) → F) →
    (whirLevelsKnowledgeStateFunction elems helems Ls Ain Ps hs).extractAlong x tr w =
      some (whirLevelsExtract elems Ls Ain Ps x tr w)
  | .nil _, _, _, _, x, tr, w => badEventsKnowledgeStateFunction_extractAlong _ _ _ _ _ _ x tr w
  | .cons L rest, _, Ps, hs, x, tr, w => by
    obtain ⟨tr₁, tr₂, rfl⟩ : ∃ tr₁ tr₂,
        tr = Generic.Transcript.append (levelSpec L) (fun _ => whirLevelsSpec rest) tr₁ tr₂ :=
      ⟨_, _, (Generic.Transcript.append_split _ _ tr).symm⟩
    have h := bindKnowledgeStateFunction_extractAlong (levelStep L) (whirLevels rest)
      (levelStepKnowledgeStateFunction L Ps.2.1 hs.1 elems helems)
      (whirLevelsKnowledgeStateFunction elems helems rest Ps.1 Ps.2.2 hs.2) x tr₁ tr₂ w
    rw [whirLevelsKnowledgeStateFunction_extractAlong, Option.bind_some,
      levelStepKnowledgeStateFunction_extractAlong] at h
    refine h.trans ?_
    simp only [whirLevelsExtract, Generic.Transcript.split_append]

/-- **The round-by-round error of a telescope**, node by node: the error `levelRbrError` of each
level on its challenges. -/
noncomputable def whirLevelsRbrError {D Df : FinDomain} {k kf n nf : ℕ}
    {C : EvaluableCode F n D.carrier} {Cf : EvaluableCode F nf Df.carrier} :
    (Ls : Levels F D k C Df kf Cf) → (Ain : ℕ) → Ls.Bounds Ain →
      ChallengeNode oracleRoles (whirLevelsSpec Ls) → ℝ≥0∞
  | .nil _, _, _ => fun _ => 0
  | .cons L rest, _, Ps =>
    combineDraw (m := fun _ => ℝ≥0∞) oracleRoles (levelSpec L) (fun _ => whirLevelsSpec rest)
      (levelRbrError L Ps.2.1) fun _ => whirLevelsRbrError rest Ps.1 Ps.2.2

/-- **The sum of the errors of a telescope**: the sum of `levelErrorSum` over its levels. -/
noncomputable def whirLevelsErrorSum {D Df : FinDomain} {k kf n nf : ℕ}
    {C : EvaluableCode F n D.carrier} {Cf : EvaluableCode F nf Df.carrier} :
    (Ls : Levels F D k C Df kf Cf) → (Ain : ℕ) → Ls.Bounds Ain → ℝ≥0∞
  | .nil _, _, _ => 0
  | .cons L rest, _, Ps => levelErrorSum L Ps.2.1 + whirLevelsErrorSum rest Ps.1 Ps.2.2

omit [DecidableEq F] in
/-- **The errors along a path of a telescope** sum to at most `whirLevelsErrorSum`. -/
theorem whirLevelsRbrError_sum_le {D Df : FinDomain} {k kf n nf : ℕ}
    {C : EvaluableCode F n D.carrier} {Cf : EvaluableCode F nf Df.carrier} :
    (Ls : Levels F D k C Df kf Cf) → (Ain : ℕ) → (Ps : Ls.Bounds Ain) →
      (path : FreeM.Path (whirLevelsSpec Ls)) →
      ∑ c ∈ challengeNodesOn oracleRoles (whirLevelsSpec Ls) path,
        whirLevelsRbrError Ls Ain Ps c ≤ whirLevelsErrorSum Ls Ain Ps
  | .nil _, _, _, _ => by simp [whirLevelsRbrError, whirLevelsErrorSum]
  | .cons L rest, _, Ps, path =>
    (sum_challengeNodesOn_combineDraw (levelSpec L) (fun _ => whirLevelsSpec rest) _ _
      path).le.trans (add_le_add (levelRbrError_sum_le L Ps.2.1 _)
        (whirLevelsRbrError_sum_le rest Ps.1 Ps.2.2 _))

/-- **The state function of a telescope is locally bounded**, with the uniform sampler and the
errors `whirLevelsRbrError`. -/
theorem whirLevelsKnowledgeStateFunction_locallyBounded (elems : List F)
    (helems : ∀ a, a ∈ elems) {D Df : FinDomain} {k kf n nf : ℕ}
    {C : EvaluableCode F n D.carrier} {Cf : EvaluableCode F nf Df.carrier}
    (Ls : Levels F D k C Df kf Cf) [HasUniformChallenges (whirLevelsSpec Ls)] (Ain : ℕ)
    (Ps : Ls.Bounds Ain) (hs : Ls.Secure Ain Ps) :
    KnowledgeStateFunction.LocallyBoundedOfNodes
      (whirLevelsKnowledgeStateFunction elems helems Ls Ain Ps hs)
      ⟨uniformDraw (whirLevelsSpec Ls)⟩ (whirLevelsRbrError Ls Ain Ps) := by
  rename_i u
  revert u Ain
  induction Ls with
  | nil C =>
    intro _ _ _ _ _ _ _ spine
    cases spine
  | cons L rest ih =>
    intro u Ain Ps hs
    exact boundedUniform_bind (levelStep L) (whirLevels rest)
      (fun _ => levelStepKnowledgeStateFunction_locallyBounded L Ps.2.1 hs.1 elems helems)
      (fun v => @ih v _ Ps.2.2 hs.2) u.uniform

end Levels

/-! ## The protocol -/

section Whir

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {D : FinDomain} {k n : ℕ}
  {C : EvaluableCode F n D.carrier}

/-- **The bounds of WHIR** from the threshold `A` of the first word: the bounds of the levels and
the bounds of the closing stage at the threshold of the last word. -/
structure WhirBounds (W : WhirSpec F D k C) (A : ℕ) : Type where
  /-- The bounds of the levels. -/
  levels : W.levels.Bounds A
  /-- The bounds of the closing stage. -/
  close : CloseBounds W.close (W.levels.outThr A levels)

/-- **The hypotheses of round-by-round knowledge soundness of WHIR**: the levels are secure and
the closing stage is secure. -/
structure WhirSecurity (W : WhirSpec F D k C) {A : ℕ} (P : WhirBounds W A) : Prop where
  /-- The levels are secure. -/
  levels : W.levels.Secure A P.levels
  /-- The closing stage is secure. -/
  close : CloseSecurity W.close P.close

variable {A : ℕ}

/-- **The extractor of WHIR.** It extracts the message of the last word with `closeExtract` from
the transcript of the closing stage, and then the first message with `whirLevelsExtract`. -/
def whirExtract (W : WhirSpec F D k C) (P : WhirBounds W A) (elems : List F)
    (x : LinearClaim F (k + n) × (wordSlot F D.carrier k).bundle.Data)
    (tr : OracleTranscript (whirSpec W)) (w : Unit) : Fin (2 ^ (k + n)) → F :=
  let sp := Generic.Transcript.split (whirLevelsSpec W.levels) (fun _ => closeSpec W.close) tr
  let y := (((oracleAccepts (whirLevels W.levels)).claim x sp.1).1,
    ((oracleAccepts (whirLevels W.levels)).claim x sp.1).2)
  whirLevelsExtract elems W.levels A P.levels x sp.1 (closeExtract W.close P.close elems y sp.2 w)

/-- **The state function of WHIR**, from `whirInRel C k A` to `whirOutRel`:
`bindKnowledgeStateFunction` of the state function of the levels and that of the closing
stage. -/
def whirKnowledgeStateFunction (W : WhirSpec F D k C) (P : WhirBounds W A)
    (hsec : WhirSecurity W P) (elems : List F) (helems : ∀ a, a ∈ elems) :
    (oracleVerifier (whir W)).KnowledgeStateFunction (W := fun _ _ => Unit)
      (whirInRel C k A) (fun _ _ => whirOutRel W.close.terminalMode) :=
  bindKnowledgeStateFunction (whirLevels W.levels) (closeStage W.close)
    (whirLevelsKnowledgeStateFunction elems helems W.levels A P.levels hsec.levels)
    (closeStageKnowledgeStateFunction W.close P.close hsec.close elems helems)

/-- **The extractor of the state function of WHIR is `whirExtract`**, along every transcript. -/
theorem whirKnowledgeStateFunction_extractAlong (W : WhirSpec F D k C) (P : WhirBounds W A)
    (hsec : WhirSecurity W P) (elems : List F) (helems : ∀ a, a ∈ elems)
    (x : LinearClaim F (k + n) × (wordSlot F D.carrier k).bundle.Data)
    (tr : OracleTranscript (whirSpec W)) (w : Unit) :
    (whirKnowledgeStateFunction W P hsec elems helems).extractAlong x tr w =
      some (whirExtract W P elems x tr w) := by
  obtain ⟨tr₁, tr₂, rfl⟩ : ∃ tr₁ tr₂, tr = Generic.Transcript.append (whirLevelsSpec W.levels)
      (fun _ => closeSpec W.close) tr₁ tr₂ :=
    ⟨_, _, (Generic.Transcript.append_split _ _ tr).symm⟩
  have h := bindKnowledgeStateFunction_extractAlong (whirLevels W.levels) (closeStage W.close)
    (whirLevelsKnowledgeStateFunction elems helems W.levels A P.levels hsec.levels)
    (closeStageKnowledgeStateFunction W.close P.close hsec.close elems helems) x tr₁ tr₂ w
  rw [closeStageKnowledgeStateFunction_extractAlong, Option.bind_some,
    whirLevelsKnowledgeStateFunction_extractAlong] at h
  refine h.trans ?_
  simp only [whirExtract, Generic.Transcript.split_append]

/-- **The round-by-round error of WHIR**, node by node: `whirLevelsRbrError` on the levels and
`closeRbrError` on the closing stage. -/
noncomputable def whirRbrError (W : WhirSpec F D k C) (P : WhirBounds W A) :
    ChallengeNode oracleRoles (whirSpec W) → ℝ≥0∞ :=
  combineDraw (m := fun _ => ℝ≥0∞) oracleRoles (whirLevelsSpec W.levels)
    (fun _ => closeSpec W.close) (whirLevelsRbrError W.levels A P.levels)
    fun _ => closeRbrError W.close P.close

/-- **The sum of the errors of WHIR**: the errors of the levels and of the closing stage. -/
noncomputable def whirErrorSum (W : WhirSpec F D k C) (P : WhirBounds W A) : ℝ≥0∞ :=
  whirLevelsErrorSum W.levels A P.levels + closeErrorSum W.close P.close

omit [DecidableEq F] in
/-- **The errors along a path of WHIR** sum to at most the sum of `levelErrorSum` over the levels
and `closeErrorSum`. -/
theorem whirRbrError_sum_le (W : WhirSpec F D k C) (P : WhirBounds W A)
    (path : FreeM.Path (whirSpec W)) :
    ∑ c ∈ challengeNodesOn oracleRoles (whirSpec W) path, whirRbrError W P c ≤
      whirErrorSum W P := by
  rw [whirRbrError, sum_challengeNodesOn_combineDraw]
  exact add_le_add (whirLevelsRbrError_sum_le _ _ _ _) (closeRbrError_sum_le _ _ _)

/-- **The state function of WHIR is locally bounded**, with the uniform sampler and the errors
`whirRbrError`. -/
theorem whirKnowledgeStateFunction_locallyBounded (W : WhirSpec F D k C)
    [HasUniformChallenges (whirSpec W)] (P : WhirBounds W A) (hsec : WhirSecurity W P)
    (elems : List F) (helems : ∀ a, a ∈ elems) :
    KnowledgeStateFunction.LocallyBoundedOfNodes (whirKnowledgeStateFunction W P hsec elems helems)
      ⟨uniformDraw (whirSpec W)⟩ (whirRbrError W P) := by
  exact boundedUniform_bind (whirLevels W.levels) (closeStage W.close)
    (fun _ => whirLevelsKnowledgeStateFunction_locallyBounded elems helems W.levels A
      P.levels hsec.levels)
    (fun _ => closeStageKnowledgeStateFunction_locallyBounded W.close P.close hsec.close
      elems helems) _

/-- **Round-by-round knowledge soundness of WHIR** ([ACFY24], Theorem 5.2), from
`whirInRel C k A` to `whirOutRel`, with the uniform sampler and the errors `whirRbrError`. It is
derived from the named state function `whirKnowledgeStateFunction` and its local bound. Along every
path the errors sum to at most `whirErrorSum` (`whirRbrError_sum_le`). -/
theorem whir_rbrKnowledgeSoundness (W : WhirSpec F D k C) [HasUniformChallenges (whirSpec W)]
    (P : WhirBounds W A) (hsec : WhirSecurity W P) :
    (oracleVerifier (whir W)).rbrKnowledgeSoundnessOfNodes (whirInRel C k A)
      (fun _ _ => whirOutRel W.close.terminalMode) ⟨uniformDraw (whirSpec W)⟩
      (whirRbrError W P) := by
  have helems : ∀ a : F, a ∈ (Finset.univ : Finset F).toList := fun a => by simp
  exact (OracleVerifier.rbrKnowledgeSoundnessOfNodes_iff_exists_locallyBounded ..).mpr
    ⟨whirKnowledgeStateFunction W P hsec _ helems,
      whirKnowledgeStateFunction_locallyBounded W P hsec _ helems⟩

end Whir

end Whir
