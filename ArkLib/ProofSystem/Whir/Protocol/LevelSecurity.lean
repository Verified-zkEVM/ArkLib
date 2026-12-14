/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import ArkLib.ProofSystem.Whir.Protocol.FoldJoint

/-!
# Knowledge soundness of one WHIR transition

The one-level argument in [ACFY24], Theorem 5.2, motivates the generic composition here.
The ordinary transition maps `wordRel C₀ k Ain` to `wordRel C' k' Aout`. Only the messages
and challenges before batching determine the claim vectors that need to be reachable. In
count mode the error bound takes the supremum over the possible position draws.

## Main definitions

* `Whir.LevelSecurity`, `Whir.LevelPrefix`: hypotheses and prefixes of the ordinary level.
* `Whir.levelStepKnowledgeStateFunction`, `Whir.levelExtract`: the state function and extractor.
* `Whir.levelBatchError`: the batching bound for the selected mode.

## Main statements

* `Whir.levelStepKnowledgeStateFunction_extractAlong`, `Whir.levelRbrError_sum_le`:
  read-back and the sum of node errors.
* `Whir.levelStep_rbrKnowledgeSoundness`: round-by-round knowledge soundness of the level.
* `Whir.LevelPrefix.claims_length`: the draw fixes the count even for dishonest replies.

## References

* [Arnon, G., Chiesa, A., Fenzi, G., and Yogev, E., *WHIR: Reed–Solomon Proximity Testing
    with Super-Fast Verification*][ACFY24]
-/

@[expose] public section

namespace Whir

open Interactive Interactive.Choreo OracleComp PFunctor
open scoped Interactive.Choreo.ProtocolNotation ENNReal

/-! ## Relations, bad events and the extractor -/

section Security

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {ι ι' : Type} [Fintype ι]
  [DecidableEq ι] [Fintype ι'] {k k' c' : ℕ}
  {C₀ : EvaluableCode F (k' + c') ι} {C' : EvaluableCode F c' ι'}

/-- **A column folded part of the way.** The column `col` of `2 ^ n` row values at the position
with field value `z`, folded by the challenges of `hist`, oldest first, to `2 ^ j` row values. An
honest history has `n - j` challenges. On a longer or shorter history the result is junk. -/
def FoldingRound.foldTo {c : ℕ} (R : FoldingRound F ι c) (z : F) (j : ℕ) :
    List (R.PreChal × R.Chal) → {n : ℕ} → (Fin (2 ^ n) → F) → Fin (2 ^ j) → F
  | [], n, col => fun u => if h : u.val < 2 ^ n then col ⟨u.val, h⟩ else 0
  | _ :: _, 0, col => fun _ => col ⟨0, Nat.two_pow_pos 0⟩
  | p :: hs, _ + 1, col => R.foldTo z j hs (R.foldColumn p.1 p.2 z col)

/-- **The candidate relation of a committed word.** The message is a candidate with threshold `A`
for the word of the oracle under the code `C` with `k` row bits, and the claim of the statement
holds on it. -/
def wordRel {n : ℕ} (C : EvaluableCode F n ι) (k A : ℕ) :
    LinearClaim F (k + n) × (wordSlot F ι k).bundle.Data → (Fin (2 ^ (k + n)) → F) → Prop :=
  CandidateRel C k A (B := (wordSlot F ι k).bundle) (fun x => x.2) (fun x => [x.1])

/-- **The bounds of a level.** The thresholds `Ain` of the old word and `Aout` of the new word are
indices, so the bounds of consecutive levels agree on the threshold between them. The fields are
the product encoding `E` of the old code, the degree `d` of the folding round and bounds on
the candidate list sizes. The probability estimates live in `StageErrors`. -/
structure LevelBounds (L : LevelSpec F k k' C₀ C') (Ain Aout : ℕ) : Type where
  /-- The product encoding of the old code. -/
  E : ProductEncoding F (k' + c') ι
  /-- The degree bound of the folding round. -/
  d : ℕ
  /-- The list size of the input of fold round `j`. -/
  foldList : ℕ → ℕ
  /-- The list size of the new word. -/
  listSize : ℕ

variable {Ain Aout : ℕ}

/-- **The threshold of fold level `j`** of a loop of `k` rounds from the threshold `A` of the
unfolded word: `A + (k - j) * loss`. It is `A` at the unfolded word (`j = k`), and it grows by the
loss `loss` of the folding round at each fold. -/
def foldThr (A k loss j : ℕ) : ℕ :=
  A + (k - j) * loss

/-- **The threshold of fold level `j`** of a level: `foldThr Ain k loss j`. At the folded word
(`j = 0`) it is the read threshold `Ain + k * loss`. -/
def LevelBounds.thr {L : LevelSpec F k k' C₀ C'} (_P : LevelBounds L Ain Aout) (j : ℕ) : ℕ :=
  foldThr Ain k L.R.loss j

/-- **The word of fold level `j`**: the word of the oracle with every column folded by the
history of the statement down to `2 ^ j` rows, with the field values `dom`. -/
def foldWord {c k : ℕ} (R : FoldingRound F ι c) (dom : ι → F) (j : ℕ) :
    FoldStmt R (j + c) × (wordSlot F ι k).bundle.Data → ι → Fin (2 ^ j) → F :=
  fun x y => R.foldTo (dom y) j x.1.history (x.2 y)

/-- **The word of fold level `j` of a level**: `foldWord` of its folding round. -/
abbrev levelWord (L : LevelSpec F k k' C₀ C') (j : ℕ) :
    FoldStmt L.R (j + (k' + c')) × (wordSlot F ι k).bundle.Data → ι → Fin (2 ^ j) → F :=
  foldWord L.R L.dom j

/-- **The virtual folded word** of the read phase: the old word with every column folded by the
history to one value. -/
def levelVirtualWord (L : LevelSpec F k k' C₀ C') :
    ReadStmt L.R × (readOracles F ι ι' k k').Data → ι → F :=
  fun x y => L.R.foldList (L.dom y) x.1.history (x.2.1 y)

/-- The input and all moves before the batch challenge, including dishonest messages. -/
structure LevelPrefix (L : LevelSpec F k k' C₀ C') where
  /-- The initial claim and word. -/
  input : LinearClaim F (k + (k' + c')) × (wordSlot F ι k).bundle.Data
  /-- The folding rounds. -/
  folds : OracleTranscript (foldLoopSpec L.R k)
  /-- The committed oracle. -/
  commitment : OracleTranscript (commitSpec F ι' k')
  /-- The out-of-domain challenges and answers. -/
  samples : OracleTranscript (oodStageSpec F L.OodChal L.oodIdx.length L.oodMode)
  /-- The position challenge. -/
  draw : OracleTranscript (positionsSpec L.PosChal)
  /-- The optional reply. -/
  reply : OracleTranscript (replyStageSpec F L.replyMode)
  /-- The read stage has no messages. -/
  read : OracleTranscript readSpec

/-- Compute the claims and oracles supplied to the batch stage on this prefix. -/
def LevelPrefix.batchInput {L : LevelSpec F k k' C₀ C'} (p : LevelPrefix L) :
    ReadStmt L.R × (readOracles F ι ι' k k').Data :=
  let x := p.input
  let fs := ((foldLoop (B := (wordSlot F ι k).bundle) L.R k ⟨x.1, []⟩).eval x.2 p.folds).2.1
  let o := ((commit (X := FoldStmt L.R (k' + c')) (B := (wordSlot F ι k).bundle) C' k'
    fs).eval x.2 p.commitment).2.2
  let st := ((oodStage (B := readOracles F ι ι' k k') L.ood L.oodIdx L.oodMode fs).eval o
    p.samples).2.1
  let pos := ((positions (X := ReadStmt L.R)
    (B := readOracles F ι ι' k k') (W := Fin (2 ^ (k' + c')) → F) L.order st).eval o p.draw).2.1
  let st := ((replyStage (B := readOracles F ι ι' k k') C₀ L.replyMode pos).eval o p.reply).2.1
  let st := ((readColumns (W := Fin (2 ^ (k' + c')) → F) L.R L.dom C₀ k (OracleMap.fst _ _)
    st).eval o p.read).2.1
  (st, o)

/-- The list used by the batch stage before the implicit zero padding. -/
def LevelPrefix.pending {L : LevelSpec F k k' C₀ C'} (p : LevelPrefix L) :
    List (LinearClaim F (k' + c')) :=
  match L.batchMode with
  | .ofList => p.batchInput.1.claims.take L.arity
  | .exact | .count _ => p.batchInput.1.claims

/-- **The hypotheses of round-by-round knowledge soundness of a level.** The encoding `E` is the old
code with the field values of the level. The folding round has claim soundness, the mutual
correlated agreement bound, the witness lift and the row lift at every round, and the candidate
lists of the fold rounds and of the new word are bounded. With a positive sample count the
indices cover every answer and the sample satisfies the collision bound. At count zero the new
word has at most one candidate. The sampler misses with probability at most `missErr`, and the
schedule is zero evading on reachable error vectors. -/
structure LevelSecurity (L : LevelSpec F k k' C₀ C') (P : LevelBounds L Ain Aout)
    (e : StageErrors) : Prop where
  /-- The encoding is the old code. -/
  encoding : P.E.toEvaluableCode = C₀
  /-- The domain of the encoding has the field values of the level. -/
  dom : ⇑P.E.dom = L.dom
  /-- The degree bound is one less than the message length. -/
  degree : P.d + 1 = 2 ^ (k' + c')
  /-- The old domain has room for the folded message. -/
  card : 2 ^ (k' + c') ≤ Fintype.card ι
  /-- Claim soundness at every round. -/
  claimSoundness : ∀ j < k, L.R.ClaimSoundness j
  /-- Mutual correlated agreement at every round. -/
  mca : ∀ j < k, L.R.McaEstimate P.E.dom j P.d (P.thr j) e
  /-- The witness lift at every round. -/
  witnessLift : ∀ j < k, L.R.NonExceptionalWitnessLift P.E.dom j P.d (P.thr j)
  /-- The row lift at every round. -/
  rowLift : ∀ j < k, L.R.RowLiftCompat P.E j P.d
  /-- The candidate lists of the fold rounds are bounded. -/
  foldList : ∀ j < k, ∀ y, (candidates P.E.toEvaluableCode (j + 1) (P.thr (j + 1))
    (levelWord L (j + 1) y)).card ≤ P.foldList j
  /-- The candidate lists of the new word are bounded. -/
  newList : ∀ g : ι' → Fin (2 ^ k') → F, (candidates C' k' Aout g).card ≤ P.listSize
  /-- With no out-of-domain challenge, the new word has at most one candidate. -/
  unique : L.oodMode.samples = 0 → P.listSize ≤ 1
  /-- When sampling, the answer indices cover the answers. -/
  coversIdx : 0 < L.oodMode.samples → CoversIdx L.oodIdx
  /-- The collision bound is needed only for positive sample counts. -/
  collision : 0 < L.oodMode.samples → L.ood.CollisionBound
  /-- For a set `good` smaller than the read threshold, the probability that every sample
  lies in `good`, equivalently that the sampler misses its complement, is at most `missErr`. -/
  miss : ∀ good : Finset ι, good.card < P.thr 0 →
    (L.sampler.missCount good : ℝ≥0∞) / Fintype.card L.PosChal ≤ e.missErr
  /-- The schedule is zero evading at every count used by the script. -/
  zeroEvading : match L.batchMode with
    | .count B => ∀ p : LevelPrefix L, (B p.batchInput.1.claims.length).IsZeroEvading
    | _ => L.batch.IsZeroEvading
  /-- Every candidate of the new word has a reachable error vector on the prefix claims. -/
  reachable : ∀ p : LevelPrefix L, ∀ m ∈ candidates C' k' Aout p.batchInput.2.2,
    match L.batchMode with
    | .count B => (B p.batchInput.1.claims.length).Reachable
        fun i => (p.batchInput.1.claims.get i).error m
    | _ => L.batch.Reachable fun i => (LinearClaim.nth p.pending i).error m

/-- **The bad events of a loop with one event tree per round.** Every round of the loop has the
events `b i`, and the tail has `bq`. -/
def repeatBadEvents {p : ℕ → OracleProtocolSpec} (b : ∀ i, BadEventTree oracleRoles (p i)) :
    (n : ℕ) → {q : OracleProtocolSpec} → BadEventTree oracleRoles q →
      BadEventTree oracleRoles (Choreo.repeatProtocolSpec p n q)
  | 0, _, bq => bq
  | n + 1, _, bq => repeatBadEvents b n ((b n).append fun _ => bq)

/-- **The bad events of the out-of-domain stage** in the mode `mode`: a collision of two candidates
of the new word at each challenge. -/
def oodStageBadEvents {O : OracleBundle} {Chal Idx : Type}
    (P : OutOfDomainSample F (k' + c') Chal Idx) (idx : List Idx) (C' : EvaluableCode F c' ι')
    (A' : ℕ) (word : O.Data → ι' → Fin (2 ^ k') → F) :
    (mode : OodMode) → List (LinearClaim F (k' + c')) × O.Data →
      BadEventTree oracleRoles (oodStageSpec F Chal idx.length mode)
  | .none, _ => .done
  | .block s, x =>
    BadEventTree.append (p₂ := fun _ => OracleProtocolSpec.done)
      (oodBlockBadEvents P s idx C' A' word x) fun _ => .done
  | .seq s, x =>
    BadEventTree.append (p₂ := fun _ => OracleProtocolSpec.done)
      (repeatBadEvents (p := fun _ => oodStepSpec F Chal idx.length)
        (fun _ => oodStepBadEvents P idx C' A' word x) s .done) fun _ => .done

/-- **The bad events of the batching stage** in the mode `mode`: a candidate of the new word that
fails a pending claim and satisfies the combined claim. -/
def batchStageBadEvents {O : OracleBundle} {R : FoldingRound F ι (k' + c')} {Ch : Type}
    {t : ℕ} (B : BatchSchedule F Ch t) (C' : EvaluableCode F c' ι') (A' : ℕ)
    (gword : O.Data → ι' → Fin (2 ^ k') → F) :
    BatchMode F Ch → ReadStmt R × O.Data → BadEventTree oracleRoles (batchStageSpec Ch)
  | .ofList, x =>
    (batchSeedOfListBadEvents B C' k' A' (fun y => gword y.2)
      (⟨x.1.claims.take t, List.length_take_le _ _⟩, x.2)).append fun _ => .done
  | .exact, x =>
    (batchSeedBadEvents B C' k' A' (fun y => gword y.2)
      (fun i => LinearClaim.nth x.1.claims i, x.2)).append fun _ => .done
  | .count schedules, x =>
    (batchSeedForBadEvents (C := fun _ => Ch) schedules C' k' A' x.1.claims
      (fun y => gword y.2) ((), x.2)).append fun _ => .done

/-- **The bad events of a folding loop**, from fold level `j`, for a word in the oracle: the bad
events `splitRoundBadEvents` of each round at the threshold `thr` of its level, at the statement
that the earlier rounds output. -/
def foldLoopBadEvents {c k : ℕ} (R : FoldingRound F ι c) (E : ProductEncoding F c ι) (d : ℕ)
    (thr : ℕ → ℕ) (dom : ι → F) (mark : ℕ → ℝ≥0∞ → Prop) :
    (j : ℕ) → FoldStmt R (j + c) × (wordSlot F ι k).bundle.Data →
      BadEventTree oracleRoles (foldLoopSpec R j)
  | 0, _ => .done
  | j + 1, x =>
    (splitRoundBadEvents R E j d (thr j) (foldWord R dom (j + 1)) mark x).append fun tr =>
      foldLoopBadEvents R E d thr dom mark j
        (((foldRoundAt (B := (wordSlot F ι k).bundle) R j x.1).eval x.2 tr).2.1, x.2)

/-- **The extractor of a folding loop**, from fold level `j`, for a word in the oracle. With no
round it casts the folded message. With `j + 1` rounds it extracts the message of level `j` from
the rest of the loop and then applies `foldRoundExtract` of round `j`. The search goes through the
messages built from the list `elems`, so the extractor is computable. -/
def foldLoopExtract {c k : ℕ} (R : FoldingRound F ι c) (E : ProductEncoding F c ι)
    (thr : ℕ → ℕ) (dom : ι → F) (elems : List F) :
    (j : ℕ) → FoldStmt R (j + c) × (wordSlot F ι k).bundle.Data →
      OracleTranscript (foldLoopSpec R j) → (Fin (2 ^ c) → F) → Fin (2 ^ (j + c)) → F
  | 0, _, _, w => castMsg (Nat.zero_add _).symm w
  | j + 1, x, tr, w =>
    let sp := Generic.Transcript.split (foldRoundSpec R) (fun _ => foldLoopSpec R j) tr
    let x' := (((foldRoundAt (B := (wordSlot F ι k).bundle) R j x.1).eval x.2 sp.1).2.1, x.2)
    foldRoundExtract R E j (thr j) (foldWord R dom (j + 1)) elems x sp.1
      (foldLoopExtract R E thr dom elems j x' sp.2 w)

/-- **The bad events of a level.** The bad events of the folding loop, then the collisions of the
out-of-domain stage, the miss of the positions and the bad seed of the batching stage, each at the
statement and the oracle data that the earlier stages of the transcript output. The commitment,
the reply and the read have no bad event. -/
def levelBadEvents (L : LevelSpec F k k' C₀ C') (P : LevelBounds L Ain Aout)
    (mark : ℕ → ℝ≥0∞ → Prop)
    (x : LinearClaim F (k + (k' + c')) × (wordSlot F ι k).bundle.Data) :
    BadEventTree oracleRoles (levelSpec L) :=
  (foldLoopBadEvents L.R P.E P.d P.thr L.dom mark k (⟨x.1, []⟩, x.2)).append fun tr₁ =>
  let fs := ((foldLoop (B := (wordSlot F ι k).bundle) L.R k ⟨x.1, []⟩).eval x.2 tr₁).2.1
  (BadEventTree.none (commitSpec F ι' k')).append fun tr₂ =>
  let o := ((commit (X := FoldStmt L.R (k' + c')) (B := (wordSlot F ι k).bundle) C' k'
    fs).eval x.2 tr₂).2.2
  (oodStageBadEvents L.ood L.oodIdx C' Aout (fun o : (readOracles F ι ι' k k').Data => o.2)
    L.oodMode ([fs.claim], o)).append
    fun tr₃ =>
  let st := ((oodStage (B := readOracles F ι ι' k k') L.ood L.oodIdx L.oodMode fs).eval o tr₃).2.1
  (positionsBadEvents L.order C' k' Aout
    (fun y : ReadStmt L.R × (readOracles F ι ι' k k').Data => y.2.2) (fun y => y.1.claims) C₀
    (P.thr 0)
    (levelVirtualWord L) (st, o)).append fun tr₄ =>
  let pos := ((positions (X := ReadStmt L.R)
    (B := readOracles F ι ι' k k') (W := Fin (2 ^ (k' + c')) → F) L.order st).eval o tr₄).2.1
  (BadEventTree.none (replyStageSpec F L.replyMode)).append fun tr₅ =>
  let st := ((replyStage (B := readOracles F ι ι' k k') C₀ L.replyMode pos).eval o tr₅).2.1
  (BadEventTree.none readSpec).append fun tr₆ =>
  let st := ((readColumns (W := Fin (2 ^ (k' + c')) → F) L.R L.dom C₀ k (OracleMap.fst _ _)
    st).eval o tr₆).2.1
  batchStageBadEvents L.batch C' Aout (fun o : (readOracles F ι ι' k k').Data => o.2)
    L.batchMode (st, o)

/-- **The extractor of a level.** It splits off the transcript of the folding loop and undoes the
loop with `foldLoopExtract`. The other stages keep the message, so the folded message is the
output witness. -/
def levelExtract (L : LevelSpec F k k' C₀ C') (P : LevelBounds L Ain Aout) (elems : List F)
    (x : LinearClaim F (k + (k' + c')) × (wordSlot F ι k).bundle.Data)
    (tr : OracleTranscript (levelSpec L)) (w : Fin (2 ^ (k' + c')) → F) :
    Fin (2 ^ (k + (k' + c'))) → F :=
  foldLoopExtract L.R P.E P.thr L.dom elems k (⟨x.1, []⟩, x.2)
    (Generic.Transcript.split (foldLoopSpec L.R k) _ tr).1 w

/-- A fold raises the agreement threshold by the loss of the round. -/
theorem foldThr_succ {j k : ℕ} (A loss : ℕ) (hj : j < k) :
    foldThr A k loss (j + 1) = foldThr A k loss j - loss := by
  rw [foldThr, foldThr, show k - j = k - (j + 1) + 1 by omega, Nat.add_mul]
  simp [← Nat.add_assoc]

omit [Fintype F] [DecidableEq F] [Fintype ι] [DecidableEq ι] in
/-- Appending a challenge pair folds the remaining column once more. -/
theorem foldTo_snoc {n j : ℕ} (R : FoldingRound F ι n) (z : F)
    (hs : List (R.PreChal × R.Chal)) (h : hs.length + (j + 1) = k)
    (p : R.PreChal × R.Chal) (col : Fin (2 ^ k) → F) :
    R.foldTo z j (hs ++ [p]) col = R.foldColumn p.1 p.2 z (R.foldTo z (j + 1) hs col) := by
  induction hs generalizing k with
  | nil =>
    simp only [List.length_nil, Nat.zero_add] at h
    subst k
    simp [FoldingRound.foldTo]
  | cons q hs ih =>
    cases k with
    | zero => omega
    | succ k => exact ih (by simp at h; omega) _

omit [Fintype F] [DecidableEq F] [Fintype ι] [DecidableEq ι] in
/-- With one row left, partial folding gives the value used by the read stage. -/
theorem foldTo_zero {n : ℕ} (R : FoldingRound F ι n) (z : F)
    (hs : List (R.PreChal × R.Chal)) (col : Fin (2 ^ k) → F) (i : Fin (2 ^ 0)) :
    R.foldTo z 0 hs col i = R.foldList z hs col := by
  have hi : i = 0 := Fin.ext (by omega)
  subst i
  induction hs generalizing k with
  | nil => simp [FoldingRound.foldTo, FoldingRound.foldList]
  | cons p hs ih => cases k with
    | zero => rfl
    | succ k => exact ih _

omit [DecidableEq ι] in
/-- Outside the bad events, a close message satisfying the folded claim lifts through the loop. -/
theorem foldLoop_lift {n A d : ℕ} {mark : ℕ → ℝ≥0∞ → Prop}
    (R : FoldingRound F ι n) (E : ProductEncoding F n ι)
    (dom : ι → F) (hdom : ⇑E.dom = dom) (hd : d + 1 = 2 ^ n) (hc : 2 ^ n ≤ Fintype.card ι)
    (thr : ℕ → ℕ) (ht : thr = foldThr A k R.loss)
    (hr : ∀ j < k, R.RowLiftCompat E j d)
    (hl : ∀ j < k, R.NonExceptionalWitnessLift E.dom j d (thr j))
    (elems : List F) (he : ∀ a, a ∈ elems) (o : (wordSlot F ι k).bundle.Data)
    (j : ℕ) (s : FoldStmt R (j + n)) (hlen : s.history.length + j = k)
    (tr : OracleTranscript (foldLoopSpec R j)) (w : Fin (2 ^ n) → F)
    (hcl : (foldLoopEval R j s tr).claim.Holds w)
    (hw : CloseTo E.toEvaluableCode (thr 0)
      (fun y => R.foldList (dom y) (foldLoopEval R j s tr).history (o y)) w)
    (hb : ¬ (foldLoopBadEvents R E d thr dom mark j (s, o)).Occurs tr) :
    foldRel R E j (thr j) (foldWord R dom j) (s, o)
      (foldLoopExtract R E thr dom elems j (s, o) tr w) := by
  induction j with
  | zero =>
    apply (foldLoopTail_knowledgeTerminal R E (thr 0) (foldWord R dom 0) (s, o) tr w
      ?_).resolve_right hb
    refine ⟨?_, ?_⟩
    · change castMsg _ w ∈ candidates _ _ _ (fun y => R.foldTo (dom y) 0 s.history (o y))
      simp_rw [show ∀ y, R.foldTo (dom y) 0 s.history (o y) =
        fun _ => R.foldList (dom y) s.history (o y) from fun y => funext (foldTo_zero R _ _ _)]
      exact (closeTo_iff_mem_candidates ..).mp hw
    · simp only [AllHold, List.mem_singleton, forall_eq]
      exact (LinearClaim.holds_cast (Nat.zero_add n).symm _ _).mpr hcl
  | succ j ih =>
    obtain ⟨pre, msg, ch, tail⟩ := tr
    let p : R.PreChal × R.Chal := (pre, ch)
    let s' : FoldStmt R (j + n) :=
      ⟨R.updateClaim pre ch msg (s.claim.cast (Nat.add_right_comm j 1 n)), s.history ++ [p]⟩
    have hj : j < k := by omega
    have ht' : thr (j + 1) = thr j - R.loss := by
      rw [ht, foldThr_succ A R.loss hj]
    rw [foldLoopBadEvents] at hb
    have hb' := mt (BadEventTree.occurs_append (roles := oracleRoles)
      (p₁ := foldRoundSpec R) (p₂ := fun _ => foldLoopSpec R j)
      (splitRoundBadEvents R E j d (thr j) (foldWord R dom (j + 1)) mark (s, o))
      (fun t => foldLoopBadEvents R E d thr dom mark j
        (((foldRoundAt (B := (wordSlot F ι k).bundle) R j s).eval o t).2.1, o))
      ⟨pre, msg, ch, ⟨⟩⟩ tail).mpr hb
    have h := ih s' (by simp [s']; omega) tail hcl hw (fun h => hb' (.inr h))
    let f := foldWord R dom (j + 1) (s, o)
    let g := fun x : FoldStmt R (j + n) × (wordSlot F ι k).bundle.Data =>
      let q := x.1.history.getLast?.getD p
      fun y => R.foldColumn q.1 q.2 (E.dom y) (f y)
    have hg : FoldWordCompat R E j (fun _ => f) g := by
      intro t a b m c y
      simp [g]
    have heq : g (s', o) = foldWord R dom j (s', o) := by
      funext y
      simp only [g, s', List.getLast?_append_cons, List.getLast?_singleton, Option.getD_some,
        f, foldWord, hdom]
      exact (foldTo_snoc R _ _ hlen p _).symm
    rw [ht']
    apply Or.resolve_right (foldRound_knowledgeTerminal R E j d (thr j) _ g elems hd hc
      (hr j hj) (hl j hj) hg he (s, o) ⟨pre, msg, ch, ⟨⟩⟩ _ ?_)
      (fun h => hb' (.inl (splitRoundBadEvents_occurs _ _ _ _ _ _ _ _ _ h)))
    exact ⟨heq.symm ▸ h.1, h.2⟩

omit [DecidableEq ι] in
/-- Starting with an empty history recovers the original word and threshold. -/
theorem foldLoop_word {n A d : ℕ} {mark : ℕ → ℝ≥0∞ → Prop} {C : EvaluableCode F n ι}
    (R : FoldingRound F ι n) (E : ProductEncoding F n ι) (hE : E.toEvaluableCode = C)
    (dom : ι → F) (hdom : ⇑E.dom = dom) (hd : d + 1 = 2 ^ n) (hc : 2 ^ n ≤ Fintype.card ι)
    (thr : ℕ → ℕ) (ht : thr = foldThr A k R.loss)
    (hr : ∀ j < k, R.RowLiftCompat E j d)
    (hl : ∀ j < k, R.NonExceptionalWitnessLift E.dom j d (thr j))
    (elems : List F) (he : ∀ a, a ∈ elems)
    (x : LinearClaim F (k + n) × (wordSlot F ι k).bundle.Data)
    (tr : OracleTranscript (foldLoopSpec R k)) (w : Fin (2 ^ n) → F)
    (hcl : (foldLoopEval R k ⟨x.1, []⟩ tr).claim.Holds w)
    (hw : CloseTo C (thr 0)
      (fun y => R.foldList (dom y) (foldLoopEval R k ⟨x.1, []⟩ tr).history (x.2 y)) w)
    (hb : ¬ (foldLoopBadEvents R E d thr dom mark k (⟨x.1, []⟩, x.2)).Occurs tr) :
    wordRel C k A x (foldLoopExtract R E thr dom elems k (⟨x.1, []⟩, x.2) tr w) := by
  subst C
  have h := foldLoop_lift R E dom hdom hd hc thr ht hr hl elems he x.2 k ⟨x.1, []⟩
    (Nat.zero_add k) tr w hcl hw hb
  have heq : foldWord R dom k (⟨x.1, []⟩, x.2) = x.2 := by
    funext y i
    simp [foldWord, FoldingRound.foldTo]
  unfold foldRel CandidateRel at h
  rw [heq, show thr k = A by simp [ht, foldThr]] at h
  exact h

/-- A transcript splits into the runs of the two successive stages. -/
theorem split_stages {p q : OracleProtocolSpec}
    (tr : OracleTranscript (FreeM.append p fun _ => q)) :
    ∃ a b, tr = Generic.Transcript.append p (fun _ => q) a b :=
  ⟨_, _, (Generic.Transcript.append_split _ _ tr).symm⟩

/-- Evaluating successive stages splits the transcript at the stage boundary. -/
theorem eval_stages {I M O : OracleBundle} {P Q R X Y : Type} {p q : OracleProtocolSpec}
    (a : Choreo .oracle (.base I) M P Q X p) (b : Choreo.OracleScript X M Y O q Q R)
    (o : I.Data) (tr : OracleTranscript (FreeM.append p fun _ => q)) :
    (a.bind b).eval o tr =
      let t := Generic.Transcript.split p (fun _ => q) tr
      let r := a.eval o t.1
      let s := (b r.2.1).eval r.2.2 t.2
      (r.1 ++ s.1, s.2) := by
  obtain ⟨t, u, rfl⟩ := split_stages tr
  rw [Choreo.eval_bind, Generic.Transcript.split_append]

/-- A run avoids the bad events exactly when each successive stage avoids its events. -/
theorem good_stages {p q : OracleProtocolSpec} (a : BadEventTree oracleRoles p)
    (b : OracleTranscript p → BadEventTree oracleRoles q)
    (tr : OracleTranscript (FreeM.append p fun _ => q)) :
    (¬ (a.append (p₂ := fun _ => q) b).Occurs tr) ↔
      let t := Generic.Transcript.split p (fun _ => q) tr
      ¬ a.Occurs t.1 ∧ ¬ (b t.1).Occurs t.2 := by
  obtain ⟨t, u, rfl⟩ := split_stages tr
  rw [BadEventTree.occurs_append, Generic.Transcript.split_append]
  exact not_or

omit [Fintype ι] [DecidableEq ι] in
/-- A collision at the last sample is a bad event of the sequence. -/
private theorem oodSeq_tail {Ch Id : Type} {O : OracleBundle}
    (P : OutOfDomainSample F (k' + c') Ch Id) (idx : List Id)
    (word : O.Data → ι' → Fin (2 ^ k') → F) (x : List (LinearClaim F (k' + c')) × O.Data)
    (s : ℕ) {q : OracleProtocolSpec} (b : BadEventTree oracleRoles q)
    (tr : OracleTranscript
      (repeatProtocolSpec (fun _ => oodStepSpec F Ch idx.length) s q))
    (hb : ¬ (repeatBadEvents (p := fun _ => oodStepSpec F Ch idx.length)
      (fun _ => oodStepBadEvents P idx C' Aout word x) s b).Occurs tr) :
    ¬ b.Occurs (oodSeqRun P idx s q tr).2 := by
  induction s generalizing q with
  | zero => exact hb
  | succ s ih =>
    have h := ih _ tr hb
    simp only [oodSeqRun]
    generalize oodSeqRun P idx s _ tr = r at h ⊢
    obtain ⟨_, z, ans, rest⟩ := r
    exact fun h' => h (.inr h')

omit [Fintype ι] [DecidableEq ι] in
/-- Sampling keeps the folded claim and rules out two candidates unless a collision occurs. -/
theorem oodStage_spec {Ch Id : Type}
    {R : FoldingRound F ι (k' + c')} {O : OracleBundle}
    (P : OutOfDomainSample F (k' + c') Ch Id) (idx : List Id)
    (word : O.Data → ι' → Fin (2 ^ k') → F) (mode : OodMode)
    (hi : 0 < mode.samples → CoversIdx idx)
    (fs : FoldStmt R (k' + c')) (o : O.Data)
    (tr : OracleTranscript (oodStageSpec F Ch idx.length mode))
    (hu : mode.samples = 0 → (candidates C' k' Aout (word o)).card ≤ 1)
    (hb : ¬ (oodStageBadEvents P idx C' Aout word mode ([fs.claim], o)).Occurs tr) :
    let r := (oodStage (B := O) P idx mode fs).eval o tr
    r.2.2 = o ∧ r.2.1.history = fs.history ∧ fs.claim ∈ r.2.1.claims ∧
      ¬ MultiCandidate C' k' Aout (fun y : ReadStmt R × O.Data => word y.2)
        (fun y => y.1.claims) (r.2.1, o) := by
  have unique (h : mode.samples = 0) (st : ReadStmt R) :
      ¬ MultiCandidate C' k' Aout (fun y : ReadStmt R × O.Data => word y.2)
        (fun y => y.1.claims) (st, o) := by
    rintro ⟨m, m', hne, hm, hm'⟩
    exact hne (Finset.card_le_one.mp (hu h) m hm.1 m' hm'.1)
  cases mode with
  | none => exact ⟨rfl, rfl, List.mem_singleton_self _, unique rfl _⟩
  | block s =>
    obtain ⟨z, ans, ⟨⟩⟩ := tr
    refine ⟨rfl, rfl, List.mem_append_left _ (List.mem_singleton_self _), ?_⟩
    by_cases hs : 0 < s
    · exact fun h => hb (.inl (oodBlockCollision_of_multiCandidate P s idx (hi hs) C' Aout
        word [fs.claim] o z ans h))
    · exact unique (Nat.eq_zero_of_not_pos hs) _
  | seq s =>
    obtain ⟨t, u, rfl⟩ := split_stages (p := oodSeqSpec F Ch s idx.length)
      (q := OracleProtocolSpec.done) tr
    simp only [oodStageSpec, oodStage]
    rw [Choreo.eval_bind, eval_oodSeq]
    refine ⟨rfl, rfl, List.mem_append_left _ (List.mem_singleton_self _), ?_⟩
    cases s with
    | zero => exact unique rfl _
    | succ s =>
      simp only [oodStageSpec, oodStageBadEvents, BadEventTree.occurs_append] at hb
      have hn := oodSeq_tail (C' := C') (Aout := Aout) P idx word ([fs.claim], o) s
        ((oodStepBadEvents P idx C' Aout word ([fs.claim], o)).append
          (p₂ := fun _ => OracleProtocolSpec.done) fun _ => .done) t (fun h => hb (.inl h))
      intro h
      let r := oodSeqRun P idx s
        (FreeM.append (oodStepSpec F Ch idx.length) fun _ => OracleProtocolSpec.done) t
      apply hn
      left
      apply oodCollision_of_multiCandidate P idx (hi (Nat.succ_pos _)) C' Aout word
        ([fs.claim] ++ r.1) o
        r.2.1 r.2.2.1
      rw [List.append_assoc]
      exact h

omit [Fintype ι] [DecidableEq ι] in
/-- A passing batch with a good seed gives all the read claims and the new candidate. -/
private theorem batchStage_spec {Ch : Type} {t : ℕ} {R : FoldingRound F ι (k' + c')}
    (B : BatchSchedule F Ch t) (mode : BatchMode F Ch)
    (rs : ReadStmt R) (o : (readOracles F ι ι' k k').Data)
    (tr : OracleTranscript (batchStageSpec Ch)) (w : Fin (2 ^ (k' + c')) → F)
    (hchk : ∀ chk ∈ ((batchStage (Bo := (wordSlot F ι k).bundle)
      (Bn := (wordSlot F ι' k').bundle) B mode rs).eval o tr).1, chk.holds = true)
    (hout : wordRel C' k' Aout ((batchStage (Bo := (wordSlot F ι k).bundle)
      (Bn := (wordSlot F ι' k').bundle) B mode rs).eval o tr).2 w)
    (hb : ¬ (batchStageBadEvents B C' Aout (fun y : (readOracles F ι ι' k k').Data => y.2)
      mode (rs, o)).Occurs tr) :
    readOutRel (B := readOracles F ι ι' k k') R C' Aout (fun y => y.2.2) (rs, o) w := by
  obtain ⟨seed, ⟨⟩⟩ := tr
  have hh := hout.2 _ (List.mem_singleton_self _)
  cases mode with
  | ofList =>
    have h : rs.claims.length ≤ t := of_decide_eq_true (hchk _ List.mem_cons_self)
    refine .inl ⟨hout.1, ?_⟩
    have ha : AllHold (rs.claims.take t) w := by
      by_contra hn
      exact hb (.inl ⟨w, hout.1, hn, hh⟩)
    rwa [List.take_of_length_le h] at ha
  | exact =>
    have h : rs.claims.length = t := of_decide_eq_true (hchk _ List.mem_cons_self)
    refine .inl ⟨hout.1, ?_⟩
    have ha : AllHold (List.ofFn fun i : Fin t => LinearClaim.nth rs.claims i) w := by
      by_contra hn
      exact hb (.inl ⟨w, hout.1, hn, hh⟩)
    intro cl hcl
    exact ha cl (List.mem_ofFn.mpr (LinearClaim.exists_nth_eq_of_mem h.le cl hcl))
  | count schedules =>
    refine .inl ⟨hout.1, ?_⟩
    by_contra hn
    exact hb (.inl ⟨w, hout.1, hn, hh⟩)

omit [Fintype ι] [DecidableEq ι] in
/-- The reply preserves the oracle data and adds only the optional expected symbols. -/
private theorem replyStage_spec (L : LevelSpec F k k' C₀ C') (mode : ReplyMode)
    (st : ReadStmt L.R) (o : (readOracles F ι ι' k k').Data) (pos : List ι)
    (tr : OracleTranscript (replyStageSpec F mode)) (w : Fin (2 ^ (k' + c')) → F) (A : ℕ) :
    let r := (replyStage (B := readOracles F ι ι' k k') C₀ mode (st, pos)).eval o tr
    r.2.2 = o ∧
      (readInRel L.R C' A (fun y : ReadStmt L.R × (readOracles F ι ι' k k').Data => y.2.2)
        C₀ (levelVirtualWord L) (r.2.1, o) w →
      positionsOutRel C' k' A (fun y : ReadStmt L.R × (readOracles F ι ι' k k').Data => y.2.2)
        (fun y => y.1.claims) C₀ (levelVirtualWord L)
        ((st, pos), o) w) := by
  cases mode <;> exact ⟨rfl, id⟩

/-- **The terminal condition of a level.** If every check of the level holds and the output
witness is a candidate for the new word that satisfies the batched claim, then the extracted
message is a candidate for the old word that satisfies the input claim, or a bad event of the level
occurs. -/
theorem levelStep_knowledgeTerminal (L : LevelSpec F k k' C₀ C') (P : LevelBounds L Ain Aout)
    (mark : ℕ → ℝ≥0∞ → Prop) (hsec : ∃ e, LevelSecurity L P e)
    (elems : List F) (helems : ∀ a, a ∈ elems)
    (x : LinearClaim F (k + (k' + c')) × (wordSlot F ι k).bundle.Data)
    (tr : OracleTranscript (levelSpec L)) (w : Fin (2 ^ (k' + c')) → F)
    (hchk : ∀ chk ∈ ((levelStep L x.1).eval x.2 tr).1, chk.holds = true)
    (hout : wordRel C' k' Aout (((levelStep L x.1).eval x.2 tr).2.1,
      ((levelStep L x.1).eval x.2 tr).2.2) w) :
    wordRel C₀ k Ain x (levelExtract L P elems x tr w) ∨
      (levelBadEvents L P mark x).Occurs tr := by
  obtain ⟨_, hsec⟩ := hsec
  obtain ⟨tf, u, rfl⟩ := split_stages tr
  obtain ⟨⟨g, ⟨⟩⟩, v, rfl⟩ := split_stages u
  obtain ⟨ts, z, rfl⟩ := split_stages v
  obtain ⟨⟨ch, ⟨⟩⟩, y, rfl⟩ := split_stages z
  obtain ⟨tp, a, rfl⟩ := split_stages y
  obtain ⟨⟨⟩, tb, ha⟩ := split_stages a
  subst a
  refine or_iff_not_imp_right.mpr fun hb => ?_
  simp only [levelBadEvents, good_stages, Generic.Transcript.split_append, eval_foldLoop] at hb
  obtain ⟨hf, -, hs, hp, -, -, hb⟩ := hb
  let fs := foldLoopEval L.R k ⟨x.1, []⟩ tf
  let o : (readOracles F ι ι' k k').Data := (x.2, g)
  let st := ((oodStage (B := readOracles F ι ι' k k') L.ood L.oodIdx L.oodMode fs).eval o ts).2.1
  obtain ⟨ho, hh, hm, hu⟩ := oodStage_spec (C' := C') (Aout := Aout) L.ood L.oodIdx
    (fun y : (readOracles F ι ι' k k').Data => y.2) L.oodMode hsec.coversIdx fs o ts
    (fun h => (hsec.newList g).trans (hsec.unique h)) hs
  obtain ⟨hr, hpos⟩ := replyStage_spec L L.replyMode st o (L.order.order ch) tp w Aout
  simp only [levelStep, eval_stages, Generic.Transcript.split_append, eval_foldLoop] at hchk hout
  let rp := ((replyStage (B := readOracles F ι ι' k k') C₀ L.replyMode
    (st, L.order.order ch)).eval o tp).2.1
  have hor : ((readColumns (W := Fin (2 ^ (k' + c')) → F) L.R L.dom C₀ k
      (OracleMap.fst _ _) rp).eval o ⟨⟩).2.2 = o := by rw [eval_readColumns]
  erw [eval_commit, ho, eval_positions, hr, hor] at hchk hout
  let rs := ((readColumns (W := Fin (2 ^ (k' + c')) → F) L.R L.dom C₀ k
    (OracleMap.fst _ _) rp).eval o ⟨⟩).2.1
  have hread := batchStage_spec (C' := C') (Aout := Aout) L.batch L.batchMode rs o tb w
    (fun c h => hchk c (by
      simp only [List.mem_append]
      exact .inr (.inr (.inr (.inr (.inr (.inr h))))))) hout hb
  have hr' := readColumns_knowledgeTerminal L.R L.dom C' Aout
    (fun y : ReadStmt L.R × (readOracles F ι ι' k k').Data => y.2.2) C₀ k
    (OracleMap.fst _ _) (levelVirtualWord L) (fun _ _ => rfl) (fun _ _ _ => rfl)
    (rp, o) ⟨⟩ w (by
      rw [eval_readColumns]
      unfold rs at hread
      rw [eval_readColumns] at hread
      exact hread)
  have h := (positions_knowledgeTerminal L.order C' k' Aout
    (fun y : ReadStmt L.R × (readOracles F ι ι' k k').Data => y.2.2)
    (fun y => y.1.claims) C₀ (P.thr 0) (levelVirtualWord L) (st, o) ⟨ch, ⟨⟩⟩ w
    (hpos (hr'.resolve_right id))).resolve_right hp
  obtain ⟨hw, hc⟩ := h.resolve_right hu
  simp only [levelExtract, Generic.Transcript.split_append]
  apply foldLoop_word L.R P.E hsec.encoding L.dom hsec.dom hsec.degree hsec.card P.thr rfl
    hsec.rowLift hsec.witnessLift elems helems x tf w (hw.2 _ hm) _ hf
  unfold levelVirtualWord at hc
  erw [hh] at hc
  exact hc

/-- **The state function of a level**, from `wordRel C₀ k Ain` to `wordRel C' k' Aout`: the
bad-event state function of `levelStep L` with the bad events `levelBadEvents` and the extractor
`levelExtract`. -/
def levelStepKnowledgeStateFunction (L : LevelSpec F k k' C₀ C') (P : LevelBounds L Ain Aout)
    (mark : ℕ → ℝ≥0∞ → Prop) (hsec : ∃ e, LevelSecurity L P e)
    (elems : List F) (helems : ∀ a, a ∈ elems) :
    (oracleVerifier (levelStep L)).KnowledgeStateFunction
      (W := fun _ _ => Fin (2 ^ (k' + c')) → F) (wordRel C₀ k Ain)
      (fun _ _ => wordRel C' k' Aout) :=
  badEventsKnowledgeStateFunction (levelStep L) (wordRel C₀ k Ain) (wordRel C' k' Aout)
    (levelBadEvents L P mark) (levelExtract L P elems)
    fun x tr w hchk hout => levelStep_knowledgeTerminal L P mark hsec elems helems x tr w hchk hout

/-- **The extractor of the state function of a level is `levelExtract`**, along every
transcript. -/
theorem levelStepKnowledgeStateFunction_extractAlong (L : LevelSpec F k k' C₀ C')
    (P : LevelBounds L Ain Aout) (mark : ℕ → ℝ≥0∞ → Prop) (hsec : ∃ e, LevelSecurity L P e)
    (elems : List F)
    (helems : ∀ a, a ∈ elems) (x : LinearClaim F (k + (k' + c')) × (wordSlot F ι k).bundle.Data)
    (tr : OracleTranscript (levelSpec L)) (w : Fin (2 ^ (k' + c')) → F) :
    (levelStepKnowledgeStateFunction L P mark hsec elems helems).extractAlong x tr w =
      some (levelExtract L P elems x tr w) :=
  badEventsKnowledgeStateFunction_extractAlong (levelStep L) _ _ _ _ _ x tr w

/-! ## Errors -/

/-- **The errors of the out-of-domain stage** in the mode `mode`, for `Ls` candidates of the new
word: the collision error of the block, or of each step of the sequence. -/
noncomputable def oodStageError {n : ℕ} {Chal Idx : Type} [Fintype Chal]
    (P : OutOfDomainSample F n Chal Idx) (len Ls : ℕ) :
    (mode : OodMode) → ChallengeNode oracleRoles (oodStageSpec F Chal len mode) → ℝ≥0∞
  | .none => fun _ => 0
  | .block s =>
    combineDraw (m := fun _ => ℝ≥0∞) oracleRoles (oodBlockSpec F Chal s len)
      (fun _ => OracleProtocolSpec.done)
      (fun _ => ENNReal.ofReal ((P.block s).collisionProbBound Ls)) fun _ _ => 0
  | .seq s =>
    combineDraw (m := fun _ => ℝ≥0∞) oracleRoles (oodSeqSpec F Chal s len)
      (fun _ => OracleProtocolSpec.done)
      (repeatNodes (M := fun _ => ℝ≥0∞) (p := fun _ => oodStepSpec F Chal len) s
        OracleProtocolSpec.done (fun _ _ => ENNReal.ofReal (P.collisionProbBound Ls))
        fun _ => 0) fun _ _ => 0

/-- The sum of the out-of-domain errors along every path, in the mode `mode`. -/
noncomputable def oodStageErrorSum {n : ℕ} {Chal Idx : Type} [Fintype Chal]
    (P : OutOfDomainSample F n Chal Idx) (Ls : ℕ) : OodMode → ℝ≥0∞
  | .none => 0
  | .block s => ENNReal.ofReal ((P.block s).collisionProbBound Ls)
  | .seq s => s * ENNReal.ofReal (P.collisionProbBound Ls)

omit [Fintype F] [DecidableEq F] [Fintype ι] [DecidableEq ι] in
/-- Each OOD step adds one claim per answer index, regardless of the answers. -/
private theorem oodStage_length {Ch Id : Type} {O : OracleBundle} {n : ℕ}
    {R : FoldingRound F ι n} (P : OutOfDomainSample F n Ch Id) (idx : List Id)
    (mode : OodMode) (fs : FoldStmt R n) (o : O.Data)
    (tr : OracleTranscript (oodStageSpec F Ch idx.length mode)) :
    (((oodStage (B := O) P idx mode fs).eval o tr).2.1.claims.length) =
      1 + mode.samples * idx.length := by
  cases mode with
  | none => simp [oodStage, OodMode.samples, withInputOracles, Choreo.eval]
  | block s =>
    obtain ⟨z, ans, ⟨⟩⟩ := tr
    change ([fs.claim] ++ oodBlockClaims P s idx z ans).length = _
    simp [oodBlockClaims, oodClaims, OodMode.samples, List.map_const', Nat.add_comm]
  | seq s =>
    have aux (j : ℕ) (q : OracleProtocolSpec)
        (t : OracleTranscript (repeatProtocolSpec (fun _ => oodStepSpec F Ch idx.length) j q)) :
        (oodSeqRun P idx j q t).1.length = j * idx.length := by
      induction j generalizing q with
      | zero => simp [oodSeqRun]
      | succ j ih =>
        simp only [oodSeqRun, List.length_append, oodClaims, List.length_ofFn, Nat.succ_mul]
        rw [ih (FreeM.append (oodStepSpec F Ch idx.length) fun _ => q) t]
    obtain ⟨t, u, rfl⟩ := split_stages (p := oodSeqSpec F Ch s idx.length)
      (q := OracleProtocolSpec.done) tr
    simp only [oodStageSpec, oodStage]
    rw [Choreo.eval_bind, eval_oodSeq]
    change ([fs.claim] ++ oodSeqClaims P idx s t).length = _
    rw [List.length_append, oodSeqClaims, aux]
    rfl

omit [Fintype F] [Fintype ι] [DecidableEq ι] [Fintype ι'] in
/-- The position draw fixes the claim count on every prefix, including dishonest replies. -/
theorem LevelPrefix.claims_length {L : LevelSpec F k k' C₀ C'} (p : LevelPrefix L) :
    p.batchInput.1.claims.length = L.claimCount p.draw.1 := by
  have reply_len (mode : ReplyMode) (st : ReadStmt L.R) (pos : List ι)
      (o : (readOracles F ι ι' k k').Data) (tr : OracleTranscript (replyStageSpec F mode)) :
      let y := ((replyStage (B := readOracles F ι ι' k k') C₀ mode (st, pos)).eval o tr).2.1
      y.claims = st.claims ∧ y.positions = pos := by
    cases mode <;> exact ⟨rfl, rfl⟩
  obtain ⟨x, tf, tc, ts, ⟨ch, ⟨⟩⟩, tr, ⟨⟩⟩ := p
  simp only [batchInput, eval_readColumns, readClaims, readValues,
    List.length_append, List.length_map, List.length_zip, List.length_ofFn, min_self]
  rw [(reply_len _ _ _ _ _).1, (reply_len _ _ _ _ _).2]
  erw [eval_positions (B := readOracles F ι ι' k k') (W := Fin (2 ^ (k' + c')) → F) L.order]
  rw [oodStage_length]
  rfl

/-- The fixed schedule's error, or the largest error over the actual counts of position draws.
The verifier records a common seed at the same node in every case. -/
noncomputable def levelBatchError (L : LevelSpec F k k' C₀ C') (size : ℕ) : ℝ≥0∞ :=
  match L.batchMode with
  | .count B => ⨆ ch : L.PosChal, batchError (B (L.claimCount ch)) size
  | _ => batchError L.batch size

/-- **The round-by-round error of a level.** Each fold contributes its pre-challenge and
challenge errors. The remaining charges are zero at the
commitment, the collision errors of the out-of-domain stage, the miss error at the positions,
nothing at the reply and the read, and `levelBatchError` at the seed. -/
noncomputable def levelRbrError (L : LevelSpec F k k' C₀ C') (P : LevelBounds L Ain Aout)
    (e : StageErrors) :
    ChallengeNode oracleRoles (levelSpec L) → ℝ≥0∞ :=
  combineDraw (m := fun _ => ℝ≥0∞) oracleRoles (foldLoopSpec L.R k) _
    (splitLoopError L.R k e P.foldList) fun _ =>
  combineDraw (m := fun _ => ℝ≥0∞) oracleRoles (commitSpec F ι' k') _ (fun _ => 0) fun _ =>
  combineDraw (m := fun _ => ℝ≥0∞) oracleRoles
    (oodStageSpec F L.OodChal L.oodIdx.length L.oodMode) _
    (oodStageError L.ood L.oodIdx.length P.listSize L.oodMode) fun _ =>
  combineDraw (m := fun _ => ℝ≥0∞) oracleRoles (positionsSpec L.PosChal) _
    (fun _ => e.missErr) fun _ =>
  combineDraw (m := fun _ => ℝ≥0∞) oracleRoles (replyStageSpec F L.replyMode) _
    (fun _ => 0) fun _ =>
  combineDraw (m := fun _ => ℝ≥0∞) oracleRoles readSpec _ (fun _ => 0) fun _ =>
  combineDraw (m := fun _ => ℝ≥0∞) oracleRoles (batchSeedSpec L.BatchChal) _
    (fun _ => levelBatchError L P.listSize) fun _ _ => 0

/-- **The sum of the errors of a level**: the fold errors of the `k` rounds, the out-of-domain
errors, the miss error and the batching error. -/
noncomputable def levelErrorSum (L : LevelSpec F k k' C₀ C') (P : LevelBounds L Ain Aout)
    (e : StageErrors) :
    ℝ≥0∞ :=
  ∑ j : Fin k, splitRoundSum L.R e P.foldList j +
    oodStageErrorSum L.ood P.listSize L.oodMode + e.missErr + levelBatchError L P.listSize

/-- A position or batch challenge contributes its error once. -/
theorem sum_singleChallenge {C : Type} (e : ℝ≥0∞) (path : FreeM.Path (positionsSpec C)) :
    ∑ _ ∈ challengeNodesOn oracleRoles (positionsSpec C) path, e = e := by
  obtain ⟨_, ⟨⟩⟩ := path
  rw [sum_challengeNodesOn_receiver (h := rfl), challengeNodesOn_pure, Finset.sum_empty, add_zero]

omit [DecidableEq F] [Fintype ι] [DecidableEq ι] in
/-- Every round contributes its pre-challenge and challenge errors to the path sum. -/
theorem foldLoopError_sum_le {n : ℕ} (R : FoldingRound F ι n) (k : ℕ) (e : StageErrors)
    (L : ℕ → ℕ)
    (path : FreeM.Path (foldLoopSpec R k)) :
    ∑ c ∈ challengeNodesOn oracleRoles (foldLoopSpec R k) path, splitLoopError R k e L c ≤
      ∑ j : Fin k, splitRoundSum R e L j := by
  unfold splitLoopError
  refine (sum_challengeNodesOn_repeatDownNodes_le k _ _ _ (fun i => splitRoundSum R e L i) 0 ?_
    (fun _ => by simp) path).trans_eq (add_zero _)
  rintro i ⟨_, _, _, ⟨⟩⟩
  rw [sum_challengeNodesOn_receiver (h := rfl), sum_challengeNodesOn_sender (h := rfl),
    sum_challengeNodesOn_receiver (h := rfl), challengeNodesOn_pure, Finset.sum_empty, add_zero]
  exact le_rfl

omit [Fintype F] [DecidableEq F] in
/-- Each out-of-domain challenge contributes one collision bound to the path sum. -/
theorem oodStageError_sum_le {n : ℕ} {Ch Idx : Type} [Fintype Ch]
    (P : OutOfDomainSample F n Ch Idx) (len L : ℕ) (m : OodMode)
    (path : FreeM.Path (oodStageSpec F Ch len m)) :
    ∑ c ∈ challengeNodesOn oracleRoles (oodStageSpec F Ch len m) path,
      oodStageError P len L m c ≤ oodStageErrorSum P L m := by
  have single {X Y : Type} (e : ℝ≥0∞) (p : FreeM.Path (OracleProtocolSpec.challenge X
      (OracleProtocolSpec.message Y fun _ => .done))) :
      ∑ _ ∈ challengeNodesOn oracleRoles (OracleProtocolSpec.challenge X
        (OracleProtocolSpec.message Y fun _ => .done)) p, e ≤ e := by
    obtain ⟨_, _, ⟨⟩⟩ := p
    rw [sum_challengeNodesOn_receiver (h := rfl), sum_challengeNodesOn_sender (h := rfl),
      challengeNodesOn_pure, Finset.sum_empty, add_zero]
  cases m with
  | none => simp [oodStageError, oodStageErrorSum]
  | block s =>
    erw [oodStageError, sum_challengeNodesOn_combineDraw, Finset.sum_const_zero, add_zero]
    exact single _ _
  | seq s =>
    erw [oodStageError, sum_challengeNodesOn_combineDraw, Finset.sum_const_zero, add_zero]
    refine (sum_challengeNodesOn_repeatNodes_le s _ _ _
      (fun _ => ENNReal.ofReal (P.collisionProbBound L)) 0 (fun _ => single _)
      (fun _ => by simp) _).trans_eq ?_
    simp [oodStageErrorSum, nsmul_eq_mul]

omit [DecidableEq F] [Fintype ι] [DecidableEq ι] [Fintype ι'] in
/-- **The errors along a path of a level** sum to at most `levelErrorSum`: every path meets each
challenge of the level once. -/
theorem levelRbrError_sum_le (L : LevelSpec F k k' C₀ C') (P : LevelBounds L Ain Aout)
    (e : StageErrors) (path : FreeM.Path (levelSpec L)) :
    ∑ c ∈ challengeNodesOn oracleRoles (levelSpec L) path, levelRbrError L P e c ≤
      levelErrorSum L P e := by
  simp only [levelRbrError, sum_challengeNodesOn_combineDraw, Finset.sum_const_zero, zero_add,
    add_zero, levelErrorSum, add_assoc]
  exact add_le_add (foldLoopError_sum_le _ _ _ _ _) (add_le_add (oodStageError_sum_le _ _ _ _ _)
    (add_le_add (sum_singleChallenge _ _).le (sum_singleChallenge _ _).le))

/-! ## Round-by-round knowledge soundness -/

/-- Uniform evidence at a challenge or oracle move determines the continuation. -/
theorem uniform_next : ∀ {p : OracleProtocolSpec} (u : UniformChallenges p),
    match p, u with
    | .liftBind (.challenge C) next, h =>
      ∃ (inst : SampleableType C) (k : UniformChallenges (next ⟨⟩)),
        h = @UniformChallenges.challenge C inst _ k
    | .liftBind (.oracle X I) next, h =>
      ∃ k : UniformChallenges (next ⟨⟩), h = .oracle X I k
    | _, _ => True := by
  intro p u
  cases u with
  | challenge C k => exact ⟨_, k, rfl⟩
  | oracle X I k => exact ⟨k, rfl⟩
  | _ => trivial

/-- Uniform sampling on a concatenation gives uniform sampling on each prefix and suffix. -/
theorem split_uniform (p q : OracleProtocolSpec)
    (u : UniformChallenges (p.append fun _ => q)) :
    ∃ (v : UniformChallenges p) (w : FreeM.Path p → UniformChallenges q),
      u = v.append (p₂ := fun _ => q) w := by
  induction p with
  | pure x => exact ⟨.done, fun _ => u, rfl⟩
  | liftBind a next ih =>
    cases a with
    | message X =>
      cases u with
      | message _ k =>
        choose v w hw using fun x => ih x (k x)
        exact ⟨.message _ v, fun y => w y.1 y.2, congrArg (UniformChallenges.message X)
          (funext hw)⟩
    | oracle X I =>
      obtain ⟨k, rfl⟩ := uniform_next u
      obtain ⟨v, w, rfl⟩ := ih ⟨⟩ k
      exact ⟨.oracle _ _ v, fun y => w y.2, rfl⟩
    | challenge C =>
      obtain ⟨inst, k, rfl⟩ := uniform_next u
      obtain ⟨v, w, rfl⟩ := ih ⟨⟩ k
      exact ⟨@UniformChallenges.challenge C inst _ v, fun y => w y.2, rfl⟩

/-- Bounds for any uniform draws compose, even when the suffix draw depends on the path. -/
theorem boundedUniform_append {p q : OracleProtocolSpec}
    {b : BadEventTree oracleRoles p} {c : OracleTranscript p → BadEventTree oracleRoles q}
    {e : ChallengeNode oracleRoles p → ℝ≥0∞} {f : ChallengeNode oracleRoles q → ℝ≥0∞}
    (hb : ∀ u : UniformChallenges p, b.Bounded ⟨u.draw⟩ e)
    (hc : ∀ tr (u : UniformChallenges q), (c tr).Bounded ⟨u.draw⟩ f)
    (u : UniformChallenges (p.append fun _ => q)) :
    (b.append (p₂ := fun _ => q) c).Bounded ⟨u.draw⟩
      (combineDraw (m := fun _ => ℝ≥0∞) oracleRoles p (fun _ => q) e fun _ => f) := by
  obtain ⟨v, w, rfl⟩ := split_uniform p q u
  rw [UniformChallenges.draw_append]
  exact BadEventTree.bounded_append b c ⟨v.draw⟩ (fun t => ⟨(w t).draw⟩) e (fun _ => f)
    (hb v) fun t _ => hc t _

/-- Each iteration satisfies the same local bound for every uniform sampler. -/
theorem boundedUniform_repeat {p : OracleProtocolSpec}
    (b : BadEventTree oracleRoles p) (e : ℝ≥0∞)
    (hb : ∀ u : UniformChallenges p, b.Bounded ⟨u.draw⟩ (fun _ => e)) (s : ℕ)
    {q : OracleProtocolSpec} (c : BadEventTree oracleRoles q)
    (f : ChallengeNode oracleRoles q → ℝ≥0∞)
    (hc : ∀ u : UniformChallenges q, c.Bounded ⟨u.draw⟩ f)
    (u : UniformChallenges (repeatProtocolSpec (fun _ => p) s q)) :
    (repeatBadEvents (p := fun _ => p) (fun _ => b) s c).Bounded ⟨u.draw⟩
      (repeatNodes (M := fun _ => ℝ≥0∞) s q (fun _ _ => e) f) := by
  induction s generalizing q with
  | zero => exact hc u
  | succ s ih => exact ih _ _ (boundedUniform_append hb (fun _ => hc)) u

omit [DecidableEq ι] in
/-- The local error at every fold challenge bounds its bad event on every transcript prefix. -/
theorem foldLoopBadEvents_bounded {n : ℕ} (R : FoldingRound F ι n)
    (E : ProductEncoding F n ι) (d A : ℕ) (dom : ι → F) (e : StageErrors) (L : ℕ → ℕ)
    (hmca : ∀ j < k, R.McaEstimate E.dom j d (foldThr A k R.loss j) e)
    (hclaim : ∀ j < k, R.ClaimSoundness j)
    (hL : ∀ j < k, ∀ y : FoldStmt R (j + 1 + n) × (wordSlot F ι k).bundle.Data,
      (candidates E.toEvaluableCode (j + 1) (foldThr A k R.loss (j + 1))
        (foldWord R dom (j + 1) y)).card ≤ L j)
    (i : ℕ) (hi : i ≤ k) (x : FoldStmt R (i + n) × (wordSlot F ι k).bundle.Data)
    (u : UniformChallenges (foldLoopSpec R i)) :
    (foldLoopBadEvents R E d (foldThr A k R.loss) dom e.mark i x).Bounded ⟨u.draw⟩
      (splitLoopError R i e L) := by
  induction i with
  | zero => trivial
  | succ i ih =>
    rw [foldLoopBadEvents, splitLoopError, repeatDownNodes]
    refine boundedUniform_append ?_ (fun _ => ih (Nat.le_of_succ_le hi) _) u
    intro v
    obtain ⟨instPre, r, rfl⟩ := uniform_next v
    cases r with
    | message _ next =>
      refine ⟨prob_marked_le R (hmca i hi) (fun v y => foldWord R dom (i + 1) x y v),
        fun pre _ msg => ?_⟩
      have hl := hL i hi x
      rw [foldThr_succ A R.loss hi] at hl
      obtain ⟨inst, _, hv⟩ := uniform_next (next msg)
      refine ⟨?_, fun _ _ => trivial⟩
      change Pr{let ch ← (next msg).draw ⟨.inl ⟨⟩, rfl⟩}[
        ¬ e.mark i (foldRate R E i d _ (foldWord R dom (i + 1)) x pre) ∧
        foldChalBad R E i d _ _ x pre msg ch] ≤ foldChalError R (e.main i) (L i)
      rw [hv]
      exact prob_unmarked_le R E i d _ _ (hmca i hi) (hclaim i hi) x hl pre msg

omit [Fintype ι] [DecidableEq ι] in
/-- At a positive sample count every draw charges one collision bound. A block of length
zero draws the unique empty challenge and needs no bound on the base sampler. -/
theorem oodStage_bounded {O : OracleBundle} {Ch Id : Type} [Fintype Ch] [Fintype Id]
    (S : OutOfDomainSample F (k' + c') Ch Id) (idx : List Id) (C' : EvaluableCode F c' ι')
    (Aout : ℕ) (word : O.Data → ι' → Fin (2 ^ k') → F) (mode : OodMode) (size : ℕ)
    (hcol : 0 < mode.samples → S.CollisionBound)
    (hL : ∀ o, (candidates C' k' Aout (word o)).card ≤ size)
    (x : List (LinearClaim F (k' + c')) × O.Data)
    (u : UniformChallenges (oodStageSpec F Ch idx.length mode)) :
    (oodStageBadEvents S idx C' Aout word mode x).Bounded ⟨u.draw⟩
      (oodStageError S idx.length size mode) := by
  cases mode with
  | none => trivial
  | block s =>
    rw [oodStageBadEvents, oodStageError]
    refine boundedUniform_append (c := fun _ => .done) ?_ (fun _ _ => trivial) u
    intro v
    obtain ⟨inst, _, rfl⟩ := uniform_next v
    have hb : (S.block s).CollisionBound := by
      cases s with
      | zero =>
        constructor
        intro m m' _
        refine (Finset.card_le_univ _).trans ?_
        simp [OutOfDomainSample.block]
      | succ s => exact OutOfDomainSample.block_collisionBound (hcol (Nat.succ_pos s)) _
    exact ⟨prob_oodStepBad_le (B := O) (S.block s) C' Aout word hb size x.2 (hL _),
      fun _ _ _ => trivial⟩
  | seq s =>
    rw [oodStageBadEvents, oodStageError]
    refine boundedUniform_append (c := fun _ => .done) ?_ (fun _ _ => trivial) u
    cases s with
    | zero => exact fun _ => trivial
    | succ s =>
      refine boundedUniform_repeat _ _ ?_ _ _ _ (fun _ => trivial)
      intro v
      obtain ⟨inst, _, rfl⟩ := uniform_next v
      exact ⟨prob_oodStepBad_le (B := O) S C' Aout word (hcol (Nat.succ_pos s)) size x.2
        (hL _), fun _ _ _ => trivial⟩

/-- Each batching mode charges the evasion error for each candidate. -/
private theorem batchStage_bounded (L : LevelSpec F k k' C₀ C') (P : LevelBounds L Ain Aout)
    {e : StageErrors} (hs : LevelSecurity L P e) (p : LevelPrefix L)
    (u : UniformChallenges (batchStageSpec L.BatchChal)) :
    (batchStageBadEvents L.batch C' Aout (fun o : (readOracles F ι ι' k k').Data => o.2)
      L.batchMode p.batchInput).Bounded ⟨u.draw⟩
      (combineDraw (m := fun _ => ℝ≥0∞) oracleRoles (batchSeedSpec L.BatchChal)
        (fun _ => OracleProtocolSpec.done) (fun _ => levelBatchError L P.listSize)
        fun _ _ => 0) := by
  let x := p.batchInput
  have hr := hs.reachable p
  have hz := hs.zeroEvading
  unfold LevelPrefix.pending at hr
  unfold levelBatchError
  generalize L.batchMode = mode at hz hr ⊢
  cases mode with
  | ofList =>
    rw [batchStageBadEvents]
    refine boundedUniform_append (c := fun _ => .done) ?_ (fun _ _ => trivial) u
    intro v
    obtain ⟨inst, _, rfl⟩ := uniform_next v
    exact ⟨prob_batchSeedOfListBad_le (O := readOracles F ι ι' k k') L.batch C' k' Aout
      (fun y => y.2.2) hz (⟨x.1.claims.take L.arity, List.length_take_le _ _⟩, x.2)
      hr (hs.newList _), fun _ _ => trivial⟩
  | exact =>
    rw [batchStageBadEvents]
    refine boundedUniform_append (c := fun _ => .done) ?_ (fun _ _ => trivial) u
    intro v
    obtain ⟨inst, _, rfl⟩ := uniform_next v
    exact ⟨prob_batchSeedBad_le (O := readOracles F ι ι' k k') L.batch C' k' Aout
      (fun y => y.2.2) hz (fun i => LinearClaim.nth x.1.claims i, x.2)
      hr (hs.newList _), fun _ _ => trivial⟩
  | count B =>
    rw [batchStageBadEvents]
    refine boundedUniform_append (c := fun _ => .done) ?_ (fun _ _ => trivial) u
    intro v
    obtain ⟨inst, _, rfl⟩ := uniform_next v
    have he : batchError (B x.1.claims.length) P.listSize ≤
        ⨆ ch : L.PosChal, batchError (B (L.claimCount ch)) P.listSize := by
      dsimp only [x]
      rw [p.claims_length]
      exact le_iSup (fun ch => batchError (B (L.claimCount ch)) P.listSize) p.draw.1
    exact ⟨(prob_batchSeedForBad_le (O := readOracles F ι ι' k k') (C := fun _ => L.BatchChal)
      B C' k' Aout x.1.claims (fun y => y.2.2) (hz p) ((), x.2)
      hr (hs.newList _)).trans he, fun _ _ => trivial⟩

/-- **The state function of a level is locally bounded**, with the uniform sampler and the errors
`levelRbrError`. -/
theorem levelStepKnowledgeStateFunction_locallyBounded (L : LevelSpec F k k' C₀ C')
    [HasUniformChallenges (levelSpec L)] (P : LevelBounds L Ain Aout)
    (e : StageErrors) (hsec : LevelSecurity L P e)
    (elems : List F) (helems : ∀ a, a ∈ elems) :
    KnowledgeStateFunction.LocallyBoundedOfNodes
      (levelStepKnowledgeStateFunction L P e.mark ⟨e, hsec⟩ elems helems)
      ⟨uniformDraw (levelSpec L)⟩ (levelRbrError L P e) := by
  unfold levelStepKnowledgeStateFunction
  refine locallyBoundedOfNodes_badEventsKnowledgeStateFunction _ _ _ _ _ (fun x => ?_) _
  unfold levelBadEvents levelRbrError
  refine boundedUniform_append
    (foldLoopBadEvents_bounded L.R P.E P.d Ain L.dom e P.foldList hsec.mca
      hsec.claimSoundness hsec.foldList k le_rfl _) (fun tr₁ => ?_) _
  refine boundedUniform_append (fun _ => BadEventTree.bounded_none _) (fun tr₂ => ?_)
  refine boundedUniform_append (oodStage_bounded (O := readOracles F ι ι' k k') L.ood L.oodIdx
    C' Aout (fun y => y.2) L.oodMode P.listSize hsec.collision (fun y => hsec.newList y.2) _)
    (fun tr₃ => ?_)
  refine boundedUniform_append ?_ (fun tr₄ => ?_)
  · intro u
    obtain ⟨inst, _, rfl⟩ := uniform_next u
    exact ⟨prob_positionsBad_le (B := readOracles F ι ι' k k') (X := ReadStmt L.R)
      L.order C' k' Aout (fun y => y.2.2) (fun y => y.1.claims)
      C₀ _ (levelVirtualWord L) hsec.miss _, fun _ _ => trivial⟩
  refine boundedUniform_append (fun _ => BadEventTree.bounded_none _) (fun tr₅ => ?_)
  exact boundedUniform_append (fun _ => BadEventTree.bounded_none _)
    (fun tr₆ => batchStage_bounded L P hsec ⟨x, tr₁, tr₂, tr₃, tr₄, tr₅, tr₆⟩)

/-- **Round-by-round knowledge soundness of a level**, from
`wordRel C₀ k Ain` to `wordRel C' k' Aout`, with the uniform sampler and the errors
`levelRbrError`. It is derived from the named state function `levelStepKnowledgeStateFunction` and
its local bound. -/
theorem levelStep_rbrKnowledgeSoundness (L : LevelSpec F k k' C₀ C')
    [HasUniformChallenges (levelSpec L)] (P : LevelBounds L Ain Aout)
    (e : StageErrors) (hsec : LevelSecurity L P e) :
    (oracleVerifier (levelStep L)).rbrKnowledgeSoundnessOfNodes (wordRel C₀ k Ain)
      (fun _ _ => wordRel C' k' Aout) ⟨uniformDraw (levelSpec L)⟩ (levelRbrError L P e) := by
  have helems : ∀ a : F, a ∈ (Finset.univ : Finset F).toList := fun a => by simp
  exact (OracleVerifier.rbrKnowledgeSoundnessOfNodes_iff_exists_locallyBounded ..).mpr
    ⟨levelStepKnowledgeStateFunction L P e.mark ⟨e, hsec⟩ _ helems,
      levelStepKnowledgeStateFunction_locallyBounded L P e hsec _ helems⟩

end Security

end Whir
