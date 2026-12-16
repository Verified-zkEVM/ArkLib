/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import ArkLib.ProofSystem.Whir.Protocol.ReadSecurity

/-!
# Knowledge soundness of one WHIR transition

The one-level argument in [ACFY24], Theorem 5.2, motivates the generic composition here.
The ordinary transition maps `wordRel C₀ k Ain` to `wordRel C' k' Aout`. Only the messages
and challenges before batching determine the claim vectors that need to be reachable. In
count mode the error bound takes the supremum over the possible position draws.

## Main definitions

* `Whir.LevelBounds` groups the search parameters with proof-only `Whir.LevelEstimates`.
* `Whir.LevelSecurity`, `Whir.LevelPrefix`: hypotheses and prefixes of the ordinary level.
* `Whir.FoldingRound.foldToRev`, `Whir.FoldingRound.foldTo` fold columns from a partial history.
* `Whir.foldedColumn` and `Whir.levelFoldKnowledgeStateFunction` connect the loop to sampling.
* `Whir.levelStepKnowledgeStateFunction`, `Whir.levelExtract`: the state function and extractor.
* `Whir.levelBatchError`: the batching bound for the selected mode.

## Main statements

* `Whir.levelStepKnowledgeStateFunction_extractAlong`, `Whir.levelRbrError_sum_le`:
  read-back and the sum of node errors.
* `Whir.foldTo_snoc`, `Whir.foldTo_cons`, `Whir.foldTo_zero` relate the partial and full folds.
* `Whir.readPhaseError_sum_le` bounds the shared suffix of ordinary and overflow levels.
* `Whir.foldLoop_extractAlong` identifies the stage extractor with the executable loop.
* `Whir.levelFoldKnowledgeStateFunction_extractAlong` initializes the loop with an empty history.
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

/-- **A column folded part of the way, newest challenge first.** The column `col` of `2 ^ n` row
values at the position with field value `z`, folded by the challenges of `rs`, newest first, to
`2 ^ j` row values. The newest pair folds the column that the older pairs fold to `2 ^ (j + 1)` row
values. With no challenge left, the result is the first `2 ^ j` row values of `col`, padded with
zero. -/
def FoldingRound.foldToRev {c : ℕ} (R : FoldingRound F ι c) (z : F) :
    (j : ℕ) → List (R.PreChal × R.Chal) → {n : ℕ} → (Fin (2 ^ n) → F) → Fin (2 ^ j) → F
  | _, [], n, col => fun u => if h : u.val < 2 ^ n then col ⟨u.val, h⟩ else 0
  | j, p :: rs, _, col => R.foldColumn p.1 p.2 z (R.foldToRev z (j + 1) rs col)

/-- **A column folded part of the way.** The column `col` of `2 ^ n` row values at the position
with field value `z`, folded by the challenges of `hist`, oldest first, to `2 ^ j` row values. It is
`foldToRev` of the reversed history. An honest history has `n - j` challenges. On a longer or
shorter history the result is junk. -/
def FoldingRound.foldTo {c : ℕ} (R : FoldingRound F ι c) (z : F) (j : ℕ)
    (hist : List (R.PreChal × R.Chal)) {n : ℕ} (col : Fin (2 ^ n) → F) : Fin (2 ^ j) → F :=
  R.foldToRev z j hist.reverse col

/-- **The candidate relation of a committed word.** The message is a candidate with threshold `A`
for the word of the oracle under the code `C` with `k` row bits, and the claim of the statement
holds on it. -/
def wordRel {n : ℕ} (C : EvaluableCode F n ι) (k A : ℕ) :
    LinearClaim F (k + n) × (wordSlot F ι k).bundle.Data → (Fin (2 ^ (k + n)) → F) → Prop :=
  CandidateRel C k A (B := (wordSlot F ι k).bundle) (fun x => x.2) (fun x => [x.1])

/-- Numerical estimates used only in the level security argument. -/
structure LevelEstimates where
  /-- The list size of the input of fold round `j`. -/
  foldList : ℕ → ℕ
  /-- The list size of the new word. -/
  listSize : ℕ

/-- The extractor uses the encoding and the input threshold. The output threshold
is the next input threshold. The row width fixes the degree at `2 ^ (k' + c') - 1`. -/
structure LevelBounds (L : LevelSpec F k k' C₀ C') (Ain Aout : ℕ) : Type where
  /-- The product encoding of the old code. -/
  E : ProductEncoding F (k' + c') ι
  /-- The numerical hypotheses for the security proof. -/
  estimates : LevelEstimates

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
  /-- Enough positions agree after each fold to decode despite the possible losses. -/
  threshold : ∀ j < k, 2 ^ (k' + c') + L.R.loss ≤ P.thr j
  /-- The encoding is the old code. -/
  encoding : P.E.toEvaluableCode = C₀
  /-- The domain of the encoding has the field values of the level. -/
  dom : ⇑P.E.dom = L.dom
  /-- The old domain has room for the folded message. -/
  card : 2 ^ (k' + c') ≤ Fintype.card ι
  /-- Claim soundness at every round. -/
  claimSoundness : ∀ j < k, L.R.ClaimSoundness j
  /-- Mutual correlated agreement at every round. -/
  mca : ∀ j < k, L.R.McaEstimate P.E.dom j (2 ^ (k' + c') - 1) (P.thr j) e
  /-- The witness lift at every round. -/
  witnessLift : ∀ j < k, L.R.NonExceptionalWitnessLift P.E.dom j (2 ^ (k' + c') - 1) (P.thr j)
  /-- The row lift at every round. -/
  rowLift : ∀ j < k, L.R.RowLiftCompat P.E j (2 ^ (k' + c') - 1)
  /-- The candidate lists of the fold rounds are bounded. -/
  foldList : ∀ j < k, ∀ y, (candidates P.E.toEvaluableCode (j + 1) (P.thr (j + 1))
    (levelWord L (j + 1) y)).card ≤ P.estimates.foldList j
  /-- The candidate lists of the new word are bounded. -/
  newList : ∀ g : ι' → Fin (2 ^ k') → F, (candidates C' k' Aout g).card ≤ P.estimates.listSize
  /-- With no out-of-domain challenge, the new word has at most one candidate. -/
  unique : L.oodMode.samples = 0 → P.estimates.listSize ≤ 1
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
the rest of the loop and then applies `foldRoundExtract` of round `j`. It decodes rows
from the positions where the folded columns agree. -/
def foldLoopExtract [LinearOrder ι] {c k : ℕ} (R : FoldingRound F ι c) (E : ProductEncoding F c ι)
    (thr : ℕ → ℕ) (dom : ι → F) :
    (j : ℕ) → FoldStmt R (j + c) × (wordSlot F ι k).bundle.Data →
      OracleTranscript (foldLoopSpec R j) → (Fin (2 ^ c) → F) → Fin (2 ^ (j + c)) → F
  | 0, _, _, w => castMsg (Nat.zero_add _).symm w
  | j + 1, x, tr, w =>
    let sp := Generic.Transcript.split (foldRoundSpec R) (fun _ => foldLoopSpec R j) tr
    let x' := (((foldRoundAt (B := (wordSlot F ι k).bundle) R j x.1).eval x.2 sp.1).2.1, x.2)
    foldRoundExtract R E j (thr j) (foldWord R dom (j + 1)) x sp.1
      (foldLoopExtract R E thr dom j x' sp.2 w)

/-- **The extractor of a level.** It splits off the transcript of the folding loop and undoes the
loop with `foldLoopExtract`. The other stages preserve the output witness. -/
def levelExtract [LinearOrder ι] (L : LevelSpec F k k' C₀ C') (A : ℕ)
    (E : ProductEncoding F (k' + c') ι)
    (x : LinearClaim F (k + (k' + c')) × (wordSlot F ι k).bundle.Data)
    (tr : OracleTranscript (levelSpec L)) (w : Fin (2 ^ (k' + c')) → F) :
    Fin (2 ^ (k + (k' + c'))) → F :=
  foldLoopExtract L.R E (foldThr A k L.R.loss) L.dom k (⟨x.1, []⟩, x.2)
    (Generic.Transcript.split (foldLoopSpec L.R k) _ tr).1 w

/-- A fold raises the agreement threshold by the loss of the round. -/
theorem foldThr_succ {j k : ℕ} (A loss : ℕ) (hj : j < k) :
    foldThr A k loss (j + 1) = foldThr A k loss j - loss := by
  rw [foldThr, foldThr, show k - j = k - (j + 1) + 1 by omega, Nat.add_mul]
  simp [← Nat.add_assoc]

omit [Fintype F] [DecidableEq F] [Fintype ι] [DecidableEq ι] in
/-- Appending a challenge pair folds the remaining column once more. -/
theorem foldTo_snoc {c n j : ℕ} (R : FoldingRound F ι c) (z : F)
    (hs : List (R.PreChal × R.Chal)) (p : R.PreChal × R.Chal) (col : Fin (2 ^ n) → F) :
    R.foldTo z j (hs ++ [p]) col = R.foldColumn p.1 p.2 z (R.foldTo z (j + 1) hs col) := by
  simp [FoldingRound.foldTo, FoldingRound.foldToRev]

omit [Fintype F] [DecidableEq F] [Fintype ι] [DecidableEq ι] in
/-- On a history of the honest length, the oldest challenge pair folds the column first. -/
theorem foldTo_cons {c n j : ℕ} (R : FoldingRound F ι c) (z : F) (p : R.PreChal × R.Chal)
    (hs : List (R.PreChal × R.Chal)) (col : Fin (2 ^ (n + 1)) → F) (h : hs.length + j = n) :
    R.foldTo z j (p :: hs) col = R.foldTo z j hs (R.foldColumn p.1 p.2 z col) := by
  induction hs using List.reverseRecOn generalizing j with
  | nil =>
    simp only [List.length_nil, Nat.zero_add] at h
    subst h
    funext u
    simp [FoldingRound.foldTo, FoldingRound.foldToRev]
  | append_singleton hs q ih =>
    rw [← List.cons_append, foldTo_snoc, foldTo_snoc, ih (by simp at h; omega)]

omit [Fintype F] [DecidableEq F] [Fintype ι] [DecidableEq ι] in
/-- With one row left, partial folding by a history of the honest length gives the value used by
the read stage. -/
theorem foldTo_zero {c n : ℕ} (R : FoldingRound F ι c) (z : F)
    (hs : List (R.PreChal × R.Chal)) (col : Fin (2 ^ n) → F) (h : hs.length = n)
    (i : Fin (2 ^ 0)) :
    R.foldTo z 0 hs col i = R.foldList z hs col := by
  have hi : i = 0 := Fin.ext (by omega)
  subst i
  induction hs generalizing n with
  | nil =>
    subst h
    simp [FoldingRound.foldTo, FoldingRound.foldToRev, FoldingRound.foldList]
  | cons p hs ih =>
    cases n with
    | zero => simp at h
    | succ n =>
      rw [foldTo_cons R z p hs col (by simp at h; omega)]
      exact ih _ (by simpa using h)

/-- A transcript splits into the runs of the two successive stages. -/
theorem split_stages {p q : OracleProtocolSpec}
    (tr : OracleTranscript (FreeM.append p fun _ => q)) :
    ∃ a b, tr = Generic.Transcript.append p (fun _ => q) a b :=
  ⟨_, _, (Generic.Transcript.append_split _ _ tr).symm⟩

/-! ## Errors -/

/-- An upper bound on the sampling error along any path. For a sequence this allows one
collision bound per sample, although only the first challenge has a nonzero charge. -/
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

/-- Each fold contributes its pre-challenge and challenge errors. After the commitment
the read phase charges for collisions, missed positions and evasion at the batching seed. -/
noncomputable def levelRbrError (L : LevelSpec F k k' C₀ C') (P : LevelBounds L Ain Aout)
    (e : StageErrors) :
    ChallengeNode oracleRoles (levelSpec L) → ℝ≥0∞ :=
  combineDraw (m := fun _ => ℝ≥0∞) oracleRoles (foldLoopSpec L.R k) _
    (splitLoopError L.R k e P.estimates.foldList) fun _ =>
  combineDraw (m := fun _ => ℝ≥0∞) oracleRoles (commitSpec F ι' k') _ (fun _ => 0) fun _ =>
  readPhaseError L.replyMode L.ood L.oodIdx L.oodMode L.PosChal L.BatchChal P.estimates.listSize
    e.missErr (levelBatchError L P.estimates.listSize)

/-- **An upper bound on the error of a level**: the fold errors of the `k` rounds, the out-of-domain
errors, the miss error and the batching error. -/
noncomputable def levelErrorSum (L : LevelSpec F k k' C₀ C') (P : LevelBounds L Ain Aout)
    (e : StageErrors) :
    ℝ≥0∞ :=
  ∑ j : Fin k, splitRoundSum L.R e P.estimates.foldList j +
    oodStageErrorSum L.ood P.estimates.listSize L.oodMode + e.missErr +
    levelBatchError L P.estimates.listSize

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
/-- The path sum is at most one collision bound per out-of-domain challenge. -/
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
      (fun _ => ENNReal.ofReal (P.collisionProbBound L)) 0 ?_
      (fun _ => by simp) _).trans_eq ?_
    · intro i p
      split
      · exact single _ _
      · simp
    simp [oodStageErrorSum, nsmul_eq_mul]

omit [Fintype F] [DecidableEq F] in
/-- A path through the shared read phase incurs at most the sample, miss and seed errors. -/
theorem readPhaseError_sum_le {Ch Idx : Type} [Fintype Ch] (rm : ReplyMode)
    (S : OutOfDomainSample F (k' + c') Ch Idx) (idx : List Idx) (mode : OodMode) (Pos Seed : Type)
    (size : ℕ) (miss b : ℝ≥0∞)
    (path : FreeM.Path (readPhaseSpec F Ch Pos Seed idx.length mode rm)) :
    ∑ c ∈ challengeNodesOn oracleRoles (readPhaseSpec F Ch Pos Seed idx.length mode rm) path,
      readPhaseError rm S idx mode Pos Seed size miss b c ≤
        oodStageErrorSum S size mode + (miss + b) := by
  simp only [readPhaseError, sum_challengeNodesOn_combineDraw, Finset.sum_const_zero, zero_add,
    add_zero]
  have single {C : Type} (e : ℝ≥0∞) (p : FreeM.Path (positionsSpec C)) :
      ∑ _ ∈ challengeNodesOn oracleRoles (positionsSpec C) p, e ≤ e := by
    obtain ⟨_, ⟨⟩⟩ := p
    exact le_of_eq (by
      rw [sum_challengeNodesOn_receiver (h := rfl), challengeNodesOn_pure, Finset.sum_empty,
        add_zero])
  exact add_le_add (oodStageError_sum_le _ _ _ _ _) (add_le_add (single _ _) (single _ _))

omit [DecidableEq F] [Fintype ι] [DecidableEq ι] [Fintype ι'] in
/-- **The errors along a path of a level** sum to at most `levelErrorSum`: every path meets each
challenge of the level once. -/
theorem levelRbrError_sum_le (L : LevelSpec F k k' C₀ C') (P : LevelBounds L Ain Aout)
    (e : StageErrors) (path : FreeM.Path (levelSpec L)) :
    ∑ c ∈ challengeNodesOn oracleRoles (levelSpec L) path, levelRbrError L P e c ≤
      levelErrorSum L P e := by
  simp only [levelRbrError, sum_challengeNodesOn_combineDraw, Finset.sum_const_zero, zero_add,
    levelErrorSum, add_assoc]
  exact add_le_add (foldLoopError_sum_le _ _ _ _ _)
    (readPhaseError_sum_le L.replyMode L.ood L.oodIdx L.oodMode _ _ _ _ _ _)

/-! ## Round-by-round knowledge soundness -/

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

/-! ## The ordinary fold and its relation to the read phase -/

omit [DecidableEq ι] in
/-- The fold state function runs exactly the reverse searches of `foldLoopExtract`. -/
theorem foldLoop_extractAlong [LinearOrder ι] {n : ℕ} (R : FoldingRound F ι n)
    (E : ProductEncoding F n ι) (dom : ι → F) (d : ℕ) (hd : d + 1 = 2 ^ n)
    (hc : 2 ^ n ≤ Fintype.card ι) (j : ℕ) (thr : ℕ → ℕ)
    (ht : ∀ i : Fin j, thr (i.val + 1) = thr i - R.loss)
    (mark : ℕ → ℝ≥0∞ → Prop) (hr : ∀ i : Fin j, R.RowLiftCompat E i d)
    (hn : ∀ i : Fin j, R.NonExceptionalWitnessLift E.dom i d (thr i))
    (hw : ∀ i : Fin j, FoldWordCompat (B := (wordSlot F ι k).bundle) R E i
      (foldWord R dom (i.val + 1)) (foldWord R dom i))
    (ha : ∀ i : Fin j, 2 ^ n + R.loss ≤ thr i)
    (x : FoldStmt R (j + n) × (wordSlot F ι k).bundle.Data)
    (tr : OracleTranscript (foldLoopSpec R j)) (w : Fin (2 ^ n) → F) :
    (foldLoopKnowledgeStateFunction R E d hd hc j thr ht (foldWord R dom) mark hr hn hw ha
      ).extractAlong x tr w = some (foldLoopExtract R E thr dom j x tr w) := by
  induction j with
  | zero =>
    exact foldLoopKnowledgeStateFunction_extractAlong_zero R E d hd hc thr ht
      (foldWord R dom) mark hr hn hw ha x tr w
  | succ j ih =>
    obtain ⟨t, u, rfl⟩ := split_stages (p := foldRoundSpec R) (q := foldLoopSpec R j) tr
    rw [foldLoopKnowledgeStateFunction_extractAlong_succ, ih, oracleAccepts_claim]
    obtain ⟨_, _, _, ⟨⟩⟩ := t
    rfl

omit [Fintype F] [DecidableEq F] [Fintype ι] [DecidableEq ι] in
private theorem foldHistory {n : ℕ} (R : FoldingRound F ι n) (j : ℕ) (s : FoldStmt R (j + n))
    (tr : OracleTranscript (foldLoopSpec R j)) :
    (foldLoopEval R j s tr).history.length = s.history.length + j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    obtain ⟨pre, msg, ch, rest⟩ := tr
    rw [foldLoopEval_succ, ih]
    simp [Nat.add_assoc, Nat.add_comm 1]

section Ordinary

variable (L : LevelSpec F k k' C₀ C') (P : LevelBounds L Ain Aout)

/-- The virtual old word depends on the history and the old oracle only. -/
def foldedColumn (hist : List (L.R.PreChal × L.R.Chal)) (o : (wordSlot F ι k).bundle.Data)
    (p : ι) := L.R.foldList (L.dom p) hist (o p)

private theorem levelCompat {e : StageErrors} (h : LevelSecurity L P e) (i : Fin k) :
    FoldWordCompat L.R P.E i (levelWord L (i.val + 1)) (levelWord L i) := by
  intro s o pre msg ch y
  change L.R.foldTo (L.dom y) i (s.history ++ [(pre, ch)]) (o y) = _
  rw [foldTo_snoc, h.dom]
  rfl

private theorem levelOutput {e : StageErrors} (h : LevelSecurity L P e)
    (fs : FoldStmt L.R (k' + c')) (o : (wordSlot F ι k).bundle.Data)
    (w : Fin (2 ^ (k' + c')) → F) (len : fs.history.length = k)
    (hout : sampleInput L.R C₀ (P.thr 0) (foldedColumn L) (fs, o) w) :
    foldLoopOutRel L.R P.E (P.thr 0) (levelWord L 0) (fs, o) w := by
  refine ⟨?_, ?_⟩
  · change castMsg _ w ∈ candidates _ _ _ (fun y => L.R.foldTo (L.dom y) 0 fs.history (o y))
    simp_rw [show ∀ y, L.R.foldTo (L.dom y) 0 fs.history (o y) =
        fun _ => L.R.foldList (L.dom y) fs.history (o y) from
      fun y => funext (foldTo_zero L.R _ _ _ len)]
    rw [h.encoding]
    exact (closeTo_iff_mem_candidates ..).mp hout.1
  · simp only [AllHold, List.mem_singleton, forall_eq]
    exact (LinearClaim.holds_cast (Nat.zero_add _).symm _ _).mpr hout.2

variable [LinearOrder ι] (mark : ℕ → ℝ≥0∞ → Prop) (hs : ∃ e, LevelSecurity L P e)

private def ordinaryLoop :=
  foldLoopKnowledgeStateFunction L.R P.E (2 ^ (k' + c') - 1)
    (Nat.sub_add_cancel (Nat.two_pow_pos _))
    (by obtain ⟨_, h⟩ := hs; exact h.card) k P.thr
    (fun i => foldThr_succ Ain L.R.loss i.isLt) (levelWord L) mark
    (fun i => by obtain ⟨_, h⟩ := hs; exact h.rowLift _ i.isLt)
    (fun i => by obtain ⟨_, h⟩ := hs; exact h.witnessLift _ i.isLt)
    (by obtain ⟨_, h⟩ := hs; exact levelCompat L P h)
    (fun i => by obtain ⟨_, h⟩ := hs; exact h.threshold _ i.isLt)

/-- Start the certified loop at the empty history. Every output history has length `k`,
which identifies the last partial fold with the column used by the read stage. -/
@[no_expose] def levelFoldKnowledgeStateFunction :
    (oracleVerifier fun cl => foldLoop (B := (wordSlot F ι k).bundle) L.R k ⟨cl, []⟩
      ).KnowledgeStateFunction (W := fun _ _ => Fin (2 ^ (k' + c')) → F) (wordRel C₀ k Ain)
        (fun _ _ => sampleInput L.R C₀ (P.thr 0) (foldedColumn L)) := by
  refine ((KnowledgeStateFunction.comapFamily (fun _ : Unit => ordinaryLoop L P mark hs)
    (fun _ : LinearClaim F (k + (k' + c')) × (wordSlot F ι k).bundle.Data => ())
    (fun x => (⟨x.1, []⟩, x.2))).weakenInput ?_).restrictOutput ?_
  · intro x w hw
    obtain ⟨_, h⟩ := hs
    have heq : levelWord L k (⟨x.1, []⟩, x.2) = x.2 := by
      funext y i
      simp [levelWord, foldWord, FoldingRound.foldTo, FoldingRound.foldToRev]
    change foldRel L.R P.E k (P.thr k) (levelWord L k) (⟨x.1, []⟩, x.2) w at hw
    unfold foldRel CandidateRel at hw
    rw [heq, show P.thr k = Ain by simp [LevelBounds.thr, foldThr], h.encoding] at hw
    exact hw
  · intro x tr w hout
    obtain ⟨_, h⟩ := hs
    rw [oracleVerifier_validAcceptance_iff, eval_foldLoop] at hout ⊢
    exact ⟨hout.1, levelOutput L P h _ _ w (by simp [foldHistory]) hout.2⟩

/-- The fold adapter starts the reverse search with the input claim and no challenges. -/
theorem levelFoldKnowledgeStateFunction_extractAlong
    (x : LinearClaim F (k + (k' + c')) × (wordSlot F ι k).bundle.Data)
    (tr : OracleTranscript (foldLoopSpec L.R k)) (w : Fin (2 ^ (k' + c')) → F) :
    (levelFoldKnowledgeStateFunction L P mark hs).extractAlong x tr w =
      some (foldLoopExtract L.R P.E P.thr L.dom k (⟨x.1, []⟩, x.2) tr w) := by
  have h := KnowledgeStateFunction.extractAlong_comapFamily
    (fun _ : Unit => ordinaryLoop L P mark hs)
    (fun _ : LinearClaim F (k + (k' + c')) × (wordSlot F ι k).bundle.Data => ())
    (fun x => (⟨x.1, []⟩, x.2)) x tr w
  refine h.trans ?_
  unfold ordinaryLoop
  exact foldLoop_extractAlong L.R P.E L.dom (2 ^ (k' + c') - 1) _ _ k P.thr _ mark _ _ _ _ _ tr w

private def levelRead :=
  readPhaseKnowledgeStateFunction k L.R C₀ C' (P.thr 0) Aout (fun hist o => foldedColumn L hist o.1)
    L.replyMode L.ood L.oodIdx L.oodMode L.order
    (readColumns L.R L.dom C₀ k (OracleMap.fst _ _)) L.batch L.batchMode
    (by obtain ⟨_, h⟩ := hs; exact h.coversIdx)
    (by obtain ⟨_, h⟩ := hs; exact fun hz g => (h.newList g).trans (h.unique hz))
    (readColumnsKnowledgeStateFunction (B := readOracles F ι ι' k k') L.R L.dom C' Aout
      (fun y => y.2.2) C₀ k
      (OracleMap.fst _ _) (levelVirtualWord L) (fun _ _ => rfl) (fun _ _ _ => rfl))

omit [LinearOrder ι] in
private theorem levelRead_extract
    (x : FoldStmt L.R (k' + c') × (readOracles F ι ι' k k').Data)
    (tr : OracleTranscript (readPhaseSpec F L.OodChal L.PosChal L.BatchChal L.oodIdx.length
      L.oodMode L.replyMode)) (w : Fin (2 ^ (k' + c')) → F) :
    (levelRead L P hs).extractAlong x tr w = some w := by
  unfold levelRead
  refine readPhaseKnowledgeStateFunction_extractAlong k L.R C₀ C' (P.thr 0) Aout _
    L.replyMode L.ood L.oodIdx L.oodMode L.order _ L.batch L.batchMode _ _ _
    ?_ x tr w
  exact readColumnsKnowledgeStateFunction_extractAlong L.R L.dom C' Aout _ C₀ k _
    (levelVirtualWord L) _ _

end Ordinary

/-- The folding loop, commitment and read phase compose from the original candidate relation
to the new one. The commitment retains the folded claim and the old oracle. -/
@[no_expose] def levelStepKnowledgeStateFunction [LinearOrder ι]
    (L : LevelSpec F k k' C₀ C') (P : LevelBounds L Ain Aout)
    (mark : ℕ → ℝ≥0∞ → Prop) (hsec : ∃ e, LevelSecurity L P e) :
    (oracleVerifier (levelStep L)).KnowledgeStateFunction
      (W := fun _ _ => Fin (2 ^ (k' + c')) → F) (wordRel C₀ k Ain)
      (fun _ _ => wordRel C' k' Aout) :=
  bindKnowledgeStateFunction (fun cl => foldLoop L.R k ⟨cl, []⟩) _
    (levelFoldKnowledgeStateFunction L P mark hsec) <|
  bindKnowledgeStateFunction (commit C' k') _
    (commitKnowledgeStateFunction C' k' (sampleInput L.R C₀ (P.thr 0) (foldedColumn L)))
    (levelRead L P hsec)

/-- **The extractor of the state function of a level is `levelExtract`**, along every
transcript. -/
theorem levelStepKnowledgeStateFunction_extractAlong [LinearOrder ι] (L : LevelSpec F k k' C₀ C')
    (P : LevelBounds L Ain Aout) (mark : ℕ → ℝ≥0∞ → Prop) (hsec : ∃ e, LevelSecurity L P e)
    (x : LinearClaim F (k + (k' + c')) × (wordSlot F ι k).bundle.Data)
    (tr : OracleTranscript (levelSpec L)) (w : Fin (2 ^ (k' + c')) → F) :
    (levelStepKnowledgeStateFunction L P mark hsec).extractAlong x tr w =
      some (levelExtract L Ain P.E x tr w) := by
  unfold levelStepKnowledgeStateFunction
  erw [bindKnowledgeStateFunction_extractAlong_split, bindKnowledgeStateFunction_extractAlong_split,
    levelRead_extract]
  simp only [Option.bind_some]
  erw [commitKnowledgeStateFunction_extractAlong]
  simp only [Option.bind_some]
  exact levelFoldKnowledgeStateFunction_extractAlong _ _ _ _ _ _ _

private theorem levelSeed_bound (L : LevelSpec F k k' C₀ C') (P : LevelBounds L Ain Aout)
    {e : StageErrors} (hs : LevelSecurity L P e) (p : LevelPrefix L)
    (u : UniformChallenges (batchStageSpec L.BatchChal)) :
    (batchStageKnowledgeStateFunction k L.R C' Aout L.batch L.batchMode).BoundedAt ⟨u.draw⟩
      (combineDraw (m := fun _ => ℝ≥0∞) oracleRoles (batchSeedSpec L.BatchChal)
        (fun _ => OracleProtocolSpec.done) (fun _ => levelBatchError L P.estimates.listSize)
        fun _ _ => 0) p.batchInput := by
  have hr := hs.reachable p
  have hz := hs.zeroEvading
  unfold LevelPrefix.pending at hr
  unfold levelBatchError
  generalize L.batchMode = mode at hz hr ⊢
  cases mode with
  | ofList | exact =>
    exact batchStageKnowledgeStateFunction_boundedAt k L.R C' Aout L.batch _ _
      P.estimates.listSize _ hz hr (hs.newList _) le_rfl u
  | count B =>
    refine batchStageKnowledgeStateFunction_boundedAt k L.R C' Aout L.batch (.count B) _
      P.estimates.listSize _ (hz p) hr (hs.newList _) ?_ u
    dsimp only
    rw [p.claims_length]
    exact le_iSup (fun ch => batchError (B (L.claimCount ch)) P.estimates.listSize) p.draw.1

/-- **The state function of a level is locally bounded**, with the uniform sampler and the errors
`levelRbrError`. -/
theorem levelStepKnowledgeStateFunction_locallyBounded [LinearOrder ι] (L : LevelSpec F k k' C₀ C')
    [HasUniformChallenges (levelSpec L)] (P : LevelBounds L Ain Aout)
    (e : StageErrors) (hsec : LevelSecurity L P e) :
    KnowledgeStateFunction.LocallyBounded
      (levelStepKnowledgeStateFunction L P e.mark ⟨e, hsec⟩)
      ⟨uniformDraw (levelSpec L)⟩ (levelRbrError L P e) := by
  intro x
  unfold levelStepKnowledgeStateFunction levelRbrError
  refine boundedAt_bindKnowledgeStateFunction_uniform _ _ x ?_ (fun tf v => ?_)
    HasUniformChallenges.uniform
  · intro a
    exact foldLoopKnowledgeStateFunction_locallyBounded_anyUniform L.R P.E (2 ^ (k' + c') - 1)
      (Nat.sub_add_cancel (Nat.two_pow_pos _))
      hsec.card k P.thr (fun i => foldThr_succ Ain L.R.loss i.isLt) (levelWord L)
      (fun i => hsec.rowLift _ i.isLt) (fun i => hsec.witnessLift _ i.isLt)
      (levelCompat L P hsec) (fun i => hsec.threshold _ i.isLt) e P.estimates.foldList
      (fun i => hsec.mca _ i.isLt) (fun i => hsec.claimSoundness _ i.isLt)
      (fun i => hsec.foldList _ i.isLt) a.uniform (⟨x.1, []⟩, x.2)
  refine boundedAt_bindKnowledgeStateFunction_uniform _ _ _ ?_ (fun tc a => ?_) v.uniform
  · intro _ _ _ path h _
    cases path with
    | root => cases h
    | down _ tail => cases tail
  rw [oracleAccepts_claim, oracleAccepts_claim, eval_foldLoop]
  obtain ⟨g, ⟨⟩⟩ := tc
  erw [eval_commit]
  unfold levelRead
  refine readPhaseKnowledgeStateFunction_boundedAt k L.R C₀ C' (P.thr 0) Aout _
    L.replyMode L.ood L.oodIdx L.oodMode L.order _ L.batch L.batchMode _ _ _
    P.estimates.listSize e.missErr (levelBatchError L P.estimates.listSize)
    hsec.collision hsec.newList hsec.miss
    (fun _ _ _ _ p => by cases p) _ ?_ a.uniform
  intro ts ch tr b
  have h := levelSeed_bound L P hsec ⟨x, tf, ⟨g, ⟨⟩⟩, ts, ⟨ch, ⟨⟩⟩, tr, ⟨⟩⟩ b
  simp only [LevelPrefix.batchInput, eval_foldLoop, eval_readColumns] at h ⊢
  exact h

/-- **Round-by-round knowledge soundness of a level**, from
`wordRel C₀ k Ain` to `wordRel C' k' Aout`, with the uniform sampler and the errors
`levelRbrError`. It is derived from the named state function `levelStepKnowledgeStateFunction` and
its local bound. -/
theorem levelStep_rbrKnowledgeSoundness [LinearOrder ι] (L : LevelSpec F k k' C₀ C')
    [HasUniformChallenges (levelSpec L)] (P : LevelBounds L Ain Aout)
    (e : StageErrors) (hsec : LevelSecurity L P e) :
    (oracleVerifier (levelStep L)).rbrKnowledgeSoundness (wordRel C₀ k Ain)
      (fun _ _ => wordRel C' k' Aout) (levelRbrError L P e) := by
  exact (OracleVerifier.rbrKnowledgeSoundnessUsing_iff_exists_locallyBounded ..).mpr
    ⟨levelStepKnowledgeStateFunction L P e.mark ⟨e, hsec⟩,
      levelStepKnowledgeStateFunction_locallyBounded L P e hsec⟩

end Security

end Whir
