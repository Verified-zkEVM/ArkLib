/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import ArkLib.ProofSystem.Whir.Stage
public import ArkLib.ProofSystem.Whir.Security

/-!
# One level of WHIR

This module composes the stages of `ArkLib.ProofSystem.Whir.Stage` into one level of the generic
WHIR protocol. A level starts from a linear claim on the message of the old word and ends with a
linear claim on the folded message, committed as the new word. It runs, in order:

1. the folding loop `foldLoop R k`, which folds the `k` row bits of the old word;
2. `commit C' k'`, which commits the folded message as the new word with `k'` row bits;
3. the out-of-domain stage, in the mode `OodMode` (none, one block, or a sequence of steps);
4. `positions`, which draws the positions of the old word to read;
5. the reply stage, in the mode `ReplyMode` (the prover announces the folded values or not);
6. `readColumns`, which reads and folds the columns of the old word into claims;
7. the batching stage, in the mode `BatchMode`, which combines the pending claims into one.

The level is the script `levelStep L`, in the `protocol` notation. Its statement is the claim,
its oracle is the word, and the prover's state is the message.

The security part follows the pattern of the stage library. The state function
`levelStepKnowledgeStateFunction` is the bad-event state function of the whole level. Its bad
events append the bad events of the stages (`levelBadEvents`), and its extractor
`levelExtract` is computable: it undoes the folding loop round by round with
`foldRoundExtract` and keeps the witness through the other stages.

## Main definitions

* `Whir.OodMode`, `Whir.ReplyMode`, `Whir.BatchMode`: the modes of the configurable stages.
* `Whir.LevelSpec`: the parameters of one level.
* `Whir.oodStage`, `Whir.replyStage`, `Whir.batchStage`: the stages that dispatch on a mode.
* `Whir.levelSpec`, `Whir.levelStep`: the protocol spec and the script of one level.
* `Whir.LevelComplete`: the hypotheses of perfect completeness of a level.
* `Whir.levelInRel`, `Whir.levelOutRel`: the relations of the security statement.
* `Whir.LevelSecurity`: the hypotheses of round-by-round knowledge soundness.
* `Whir.levelBadEvents`, `Whir.levelExtract`: the bad events and the extractor of a level.
* `Whir.levelStepKnowledgeStateFunction`: the state function of a level.
* `Whir.levelRbrError`, `Whir.levelErrorSum`: the error at each challenge and their sum.

## Main statements

* `Whir.levelStep_perfectlyComplete`: perfect completeness of a level.
* `Whir.levelStepKnowledgeStateFunction_extractAlong`: the extractor of the state function is
  `levelExtract`.
* `Whir.levelStepKnowledgeStateFunction_locallyBounded`,
  `Whir.levelStep_rbrKnowledgeSoundness`: round-by-round knowledge soundness of a level.
* `Whir.levelRbrError_sum_le`: the errors along a path sum to at most `levelErrorSum`.

## References

* [ACFY24] Gal Arnon, Alessandro Chiesa, Giacomo Fenzi, and Eylon Yogev. *WHIR: Reed–Solomon
  Proximity Testing with Super-Fast Verification*.
-/

@[expose] public section

namespace Whir

open Interactive Interactive.Choreo OracleComp PFunctor
open scoped Interactive.Choreo.ProtocolNotation ENNReal

/-! ## Modes -/

/-- How a level runs the out-of-domain stage. -/
inductive OodMode : Type
  /-- No out-of-domain sample: the folded claim is the only pending claim. -/
  | none
  /-- One block `oodBlock` of `s` challenges drawn together. -/
  | block (s : ℕ)
  /-- A sequence `oodSeq` of `s` steps, each with its own challenge. -/
  | seq (s : ℕ)
  deriving DecidableEq

/-- Whether the prover announces the folded values at the positions before the verifier reads the
columns of the old word. -/
inductive ReplyMode : Type
  /-- The prover announces nothing. -/
  | none
  /-- The prover announces the values of the folded message at the positions (`reply`). -/
  | announce
  deriving DecidableEq

/-- How a level combines its pending claims into one claim. -/
inductive BatchMode : Type
  /-- The claims are padded with zero claims to the arity of the schedule (`batchSeedOfList`).
  The verifier checks that there are at most as many claims as the arity. -/
  | ofList
  /-- The claims are exactly as many as the arity of the schedule (`batchSeed`). The verifier
  checks the count. -/
  | exact
  deriving DecidableEq

/-! ## The parameters of a level -/

/-- **The parameters of one level.** The old word has `k` row bits and the old code `C₀` on
`k' + c'` bits, over the domain `ι`. The old message has `k + (k' + c')` bits. The level folds the
`k` row bits with the folding round `R`, commits the folded message under the new code `C'` on
`c'` bits with `k'` row bits, over the domain `ι'`, and reduces all claims to one claim on the
folded message. The challenge types of the configurable stages are fields. -/
structure LevelSpec (F : Type) [Field F] {ι : Type} (k k' : ℕ) {ι' : Type} {c' : ℕ}
    (C₀ : EvaluableCode F (k' + c') ι) (C' : EvaluableCode F c' ι') : Type 1 where
  /-- The folding round of the level. -/
  R : FoldingRound F ι (k' + c')
  /-- The field value of each position of the old domain, used to fold columns. -/
  dom : ι → F
  /-- The challenge type of the out-of-domain sample. -/
  OodChal : Type
  /-- The index type of the answers of the out-of-domain sample. -/
  OodIdx : Type
  /-- The out-of-domain sample on the folded message. -/
  ood : OutOfDomainSample F (k' + c') OodChal OodIdx
  /-- The answer indices that the prover answers. -/
  oodIdx : List OodIdx
  /-- The mode of the out-of-domain stage. -/
  oodMode : OodMode
  /-- The challenge type of the position sampler. -/
  PosChal : Type
  /-- The position sampler on the old domain. -/
  sampler : PositionSampler ι PosChal
  /-- The order in which the verifier reads the positions. -/
  order : PositionOrder sampler
  /-- The mode of the reply stage. -/
  replyMode : ReplyMode
  /-- The seed type of the batching schedule. -/
  BatchChal : Type
  /-- The arity of the batching schedule. -/
  arity : ℕ
  /-- The batching schedule. -/
  batch : BatchSchedule F BatchChal arity
  /-- The mode of the batching stage. -/
  batchMode : BatchMode
  /-- The out-of-domain challenges form a finite type. -/
  [fintypeOodChal : Fintype OodChal]
  /-- The answer indices form a finite type. -/
  [fintypeOodIdx : Fintype OodIdx]
  /-- The position challenges form a finite type. -/
  [fintypePosChal : Fintype PosChal]
  /-- The batching seeds form a finite type. -/
  [fintypeBatchChal : Fintype BatchChal]

attribute [instance] LevelSpec.fintypeOodChal LevelSpec.fintypeOodIdx LevelSpec.fintypePosChal
  LevelSpec.fintypeBatchChal

/-! ## The stages that dispatch on a mode -/

section Stages

variable {F : Type} [Field F] {ι : Type} {c : ℕ}

/-- **The protocol spec of the out-of-domain stage** in the mode `mode`, with challenges of type
`Chal` and `len` answers per challenge. -/
def oodStageSpec (F Chal : Type) (len : ℕ) : OodMode → OracleProtocolSpec
  | .none => OracleProtocolSpec.done
  | .block s => FreeM.append (oodBlockSpec F Chal s len) fun _ => OracleProtocolSpec.done
  | .seq s => FreeM.append (oodSeqSpec F Chal s len) fun _ => OracleProtocolSpec.done

/-- **The out-of-domain stage.** It starts the read phase from the statement of the folding loop:
the pending claims are the folded claim and the claims of the out-of-domain answers, if any. The
positions and the announced symbols are empty. -/
def oodStage {B : OracleBundle} {R : FoldingRound F ι c} {Chal Idx : Type}
    (P : OutOfDomainSample F c Chal Idx) (idx : List Idx) :
    (mode : OodMode) → Choreo.OracleScript (FoldStmt R c) B (ReadStmt R) B
      (oodStageSpec F Chal idx.length mode) (Fin (2 ^ c) → F) (Fin (2 ^ c) → F)
  | .none =>
    protocol
      input fs, oracles o
      output ⟨fs.history, [], none, [fs.claim]⟩, oracles o
  | .block s =>
    protocol
      input fs
      run cls, oracles o ← fun fs => oodBlock P s idx [fs.claim]
      output ⟨fs.history, [], none, cls⟩, oracles o
  | .seq s =>
    protocol
      input fs
      run cls, oracles o ← fun fs => oodSeq P s idx [fs.claim]
      output ⟨fs.history, [], none, cls⟩, oracles o

/-- **The protocol spec of the reply stage** in the mode `mode`. -/
def replyStageSpec (F : Type) : ReplyMode → OracleProtocolSpec
  | .none => OracleProtocolSpec.done
  | .announce => FreeM.append (replySpec F) fun _ => OracleProtocolSpec.done

/-- The out-of-domain stage has uniform challenges in every mode, if its challenges are
sampleable. -/
instance oodStageSpec.hasUniformChallenges (F Chal : Type) [SampleableType Chal] (len : ℕ) :
    (mode : OodMode) → HasUniformChallenges (oodStageSpec F Chal len mode)
  | .none => HasUniformChallenges.done
  | .block _ => inferInstanceAs (HasUniformChallenges (FreeM.append _ _))
  | .seq _ => inferInstanceAs (HasUniformChallenges (FreeM.append _ _))

/-- The reply stage has no challenges, so they are uniform in every mode. -/
instance replyStageSpec.hasUniformChallenges (F : Type) :
    (mode : ReplyMode) → HasUniformChallenges (replyStageSpec F mode)
  | .none => HasUniformChallenges.done
  | .announce => inferInstanceAs (HasUniformChallenges (FreeM.append _ _))

/-- **The reply stage.** The input is the statement of the read phase with the positions that the
verifier drew. In the mode `none` the positions join the statement. In the mode `announce` the
prover also announces the values of its message at the positions under the code `C`, and they
become the expected symbols. -/
def replyStage {B : OracleBundle} {R : FoldingRound F ι c} (C : EvaluableCode F c ι) :
    (mode : ReplyMode) → Choreo.OracleScript (ReadStmt R × List ι) B (ReadStmt R) B
      (replyStageSpec F mode) (Fin (2 ^ c) → F) (Fin (2 ^ c) → F)
  | .none =>
    protocol
      input (st, pos), oracles o
      output ⟨st.history, pos, none, st.claims⟩, oracles o
  | .announce =>
    protocol
      input (st, _)
      run r, oracles o ← fun y => reply C y.2
      output ⟨st.history, r.1, some r.2, st.claims⟩, oracles o

/-- **The protocol spec of the batching stage**: one seed of the schedule. -/
abbrev batchStageSpec (C : Type) : OracleProtocolSpec :=
  FreeM.append (batchSeedSpec C) fun _ => OracleProtocolSpec.done

/-- **The batching stage.** The input is the statement of the read phase, with the old word and
the new word as oracles. The verifier checks the number of pending claims against the arity of the
schedule `B` and combines them into one claim with a seed. The output keeps only the new word. -/
def batchStage {Bo Bn : OracleBundle} {R : FoldingRound F ι c} {C : Type} {t : ℕ}
    (B : BatchSchedule F C t) :
    BatchMode → Choreo.OracleScript (ReadStmt R) (Bo.sum Bn) (LinearClaim F c) Bn
      (batchStageSpec C) (Fin (2 ^ c) → F) (Fin (2 ^ c) → F)
  | .ofList =>
    protocol
      input rs
      verifier checks "batch arity" : rs.claims.length ≤ t
      run cl, oracles o ← fun rs => batchSeedOfList B ⟨rs.claims.take t, List.length_take_le _ _⟩
      output cl, oracles (OracleMap.snd Bo Bn).comp o
  | .exact =>
    protocol
      input rs
      verifier checks "batch arity" : rs.claims.length = t
      run cl, oracles o ← fun rs => batchSeed B fun i => LinearClaim.nth rs.claims i
      output cl, oracles (OracleMap.snd Bo Bn).comp o

end Stages

/-! ## The level -/

section Level

variable {F : Type} [Field F] [DecidableEq F] {ι ι' : Type} {k k' c' : ℕ}
  {C₀ : EvaluableCode F (k' + c') ι} {C' : EvaluableCode F c' ι'}

/-- **The protocol spec of a level**: the folding loop, the commitment, the out-of-domain stage,
the positions, the reply stage, the read stage (no move) and the batching seed. -/
abbrev levelSpec (L : LevelSpec F k k' C₀ C') : OracleProtocolSpec :=
  FreeM.append (foldLoopSpec L.R k) fun _ =>
  FreeM.append (commitSpec F ι' k') fun _ =>
  FreeM.append (oodStageSpec F L.OodChal L.oodIdx.length L.oodMode) fun _ =>
  FreeM.append (positionsSpec L.PosChal) fun _ =>
  FreeM.append (replyStageSpec F L.replyMode) fun _ =>
  FreeM.append readSpec fun _ =>
  batchStageSpec L.BatchChal

/-- **A level has uniform challenges** if the challenges of its folding round, its out-of-domain
samples, its positions and its batching seed are sampleable. The instance appends the stages one
at a time, so that each search stays small. -/
instance levelSpec.hasUniformChallenges (L : LevelSpec F k k' C₀ C')
    [SampleableType L.R.PreChal] [SampleableType L.R.Chal] [SampleableType L.OodChal]
    [SampleableType L.PosChal] [SampleableType L.BatchChal] :
    HasUniformChallenges (levelSpec L) :=
  @HasUniformChallenges.append _ _ inferInstance fun _ =>
  @HasUniformChallenges.append _ _ inferInstance fun _ =>
  @HasUniformChallenges.append _ _ inferInstance fun _ =>
  @HasUniformChallenges.append _ _ inferInstance fun _ =>
  @HasUniformChallenges.append _ _ inferInstance fun _ =>
  @HasUniformChallenges.append _ _ inferInstance fun _ => inferInstance

/-- **One level of WHIR** ([ACFY24], Construction 5.1, one iteration). The input is a claim on the
old message of `k + (k' + c')` bits, with the old word (row bits `k`, code `C₀`) as the oracle and
the old message as the prover's state. The level folds the `k` row bits, commits the folded
message under `C'` with `k'` row bits, adds the out-of-domain claims, draws positions, reads and
folds the columns of the old word at them, and batches all pending claims into one. The output is
the batched claim on the folded message, with the new word as the only oracle. -/
def levelStep (L : LevelSpec F k k' C₀ C') :
    Choreo.OracleScript (LinearClaim F (k + (k' + c'))) (wordSlot F ι k).bundle
      (LinearClaim F (k' + c')) (wordSlot F ι' k').bundle (levelSpec L)
      (Fin (2 ^ (k + (k' + c'))) → F) (Fin (2 ^ (k' + c')) → F) :=
  protocol
    input cl
    run fs ← fun cl => foldLoop L.R k ⟨cl, []⟩
    run fs ← commit C' k'
    run st ← oodStage L.ood L.oodIdx L.oodMode
    run sp ← positions L.order
    run st ← replyStage C₀ L.replyMode
    run st ← readColumns L.R L.dom C₀ k (OracleMap.fst _ _)
    run batchStage L.batch L.batchMode

end Level

/-! ## Perfect completeness -/

section Completeness

variable {F : Type} [Field F] [DecidableEq F] {ι ι' : Type} {k k' c' : ℕ}
  {C₀ : EvaluableCode F (k' + c') ι} {C' : EvaluableCode F c' ι'}

/-- **The honest relation of a committed word.** The claim holds on the message, the rows of the
message are supported below `D`, and the oracle is the interleaved word of the message under the
code `C` with `k` row bits. Every level maps this relation to the same relation one level down. -/
def honestRel {n : ℕ} (C : EvaluableCode F n ι) (k D : ℕ) :
    Set ((LinearClaim F (k + n) × (wordSlot F ι k).bundle.Data) × (Fin (2 ^ (k + n)) → F)) :=
  {x | x.1.1.Holds x.2 ∧ RowsSupportLT k D x.2 ∧ x.1.2 = C.interleavedWord k x.2}

/-- The number of challenges that the out-of-domain stage draws in the mode. -/
def OodMode.samples : OodMode → ℕ
  | .none => 0
  | .block s => s
  | .seq s => s

/-- The number of claims that the batching stage of `L` receives at the position challenge `ch`:
the folded claim, one claim per out-of-domain answer, and one claim per position read. -/
def LevelSpec.claimCount (L : LevelSpec F k k' C₀ C') (ch : L.PosChal) : ℕ :=
  1 + L.oodMode.samples * L.oodIdx.length + (L.order.order ch).length

/-- **The arity of the schedule fits the claims.** At every position challenge, the claims are at
most the arity in the mode `ofList` and exactly the arity in the mode `exact`. -/
def LevelSpec.ArityFits (L : LevelSpec F k k' C₀ C') : Prop :=
  ∀ ch, match L.batchMode with
    | .ofList => L.claimCount ch ≤ L.arity
    | .exact => L.claimCount ch = L.arity

/-- **The hypotheses of perfect completeness of a level**, for messages whose rows are supported
below `D` on input and below `D'` on output. The old code is a product encoding whose domain is
the field value map of the level, and the folding round is complete for it. The rows leave room
for `k` rounds of growth, a folded message with support below `D + k * growth` has rows below `D'`
for the next level, and the arity of the schedule fits the claims. -/
structure LevelComplete (L : LevelSpec F k k' C₀ C') (D D' : ℕ) : Prop where
  /-- The old code is a product encoding with the field values of the level, and every round of
  the folding round is complete for it. -/
  encoding : ∃ E : ProductEncoding F (k' + c') ι,
    E.toEvaluableCode = C₀ ∧ ⇑E.dom = L.dom ∧ ∀ j, L.R.Complete E j
  /-- The rows leave room for `k` rounds of growth. -/
  headroom : D + k * L.R.growth ≤ 2 ^ (k' + c')
  /-- The folded message has rows below `D'` under the `k'` row bits of the next level. -/
  rows : ∀ m : Fin (2 ^ (k' + c')) → F,
    RowsSupportLT 0 (D + k * L.R.growth) (castMsg (Nat.zero_add _).symm m) → RowsSupportLT k' D' m
  /-- The arity of the schedule fits the claims. -/
  arity : L.ArityFits

/-- **Perfect completeness of a level.** Under `LevelComplete`, an honest prover whose message
satisfies the claim and is committed under the old code ends with a message that satisfies the
batched claim and is committed under the new code. -/
theorem levelStep_perfectlyComplete (L : LevelSpec F k k' C₀ C') {D D' : ℕ}
    (h : LevelComplete L D D') :
    Choreo.PerfectlyComplete (levelStep L) (honestRel C₀ k D) (honestRel C' k' D') := by
  sorry

end Completeness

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
the product encoding `E` of the old code, the degree `d` of the folding round, the error and the
list size of each fold round, the list size of the new word and the miss error of the
positions. -/
structure LevelBounds (L : LevelSpec F k k' C₀ C') (Ain Aout : ℕ) : Type where
  /-- The product encoding of the old code. -/
  E : ProductEncoding F (k' + c') ι
  /-- The degree bound of the folding round. -/
  d : ℕ
  /-- The mutual correlated agreement error of fold round `j`. -/
  foldErr : ℕ → ℝ≥0∞
  /-- The list size of the input of fold round `j`. -/
  foldList : ℕ → ℕ
  /-- The list size of the new word. -/
  listSize : ℕ
  /-- The miss error of the positions. -/
  missErr : ℝ≥0∞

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

/-- **The oracles of the read phase of a level**: the old word and the new word. -/
abbrev readOracles (F ι ι' : Type) (k k' : ℕ) : OracleBundle :=
  (wordSlot F ι k).bundle.sum (wordSlot F ι' k').bundle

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

/-- **The hypotheses of round-by-round knowledge soundness of a level.** The encoding `E` is the old
code with the field values of the level. The folding round has claim soundness, the mutual
correlated agreement bound, the witness lift and the row lift at every round, and the candidate
lists of the fold rounds and of the new word are bounded. The out-of-domain indices cover the
answers and the sample has the collision bound. With no out-of-domain challenge, the new word has
at most one candidate. The sampler misses with probability at most `missErr`, and the schedule is
zero evading on every error vector. -/
structure LevelSecurity (L : LevelSpec F k k' C₀ C') (P : LevelBounds L Ain Aout) : Prop where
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
  mca : ∀ j < k, L.R.McaBoundAt P.E.dom j P.d (P.thr j) (P.foldErr j)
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
  /-- The answer indices cover the answers. -/
  coversIdx : CoversIdx L.oodIdx
  /-- The out-of-domain sample has the collision bound. -/
  collision : L.ood.CollisionBound
  /-- The sampler misses a set of fewer than the read threshold positions with probability at
  most `missErr`. -/
  miss : ∀ good : Finset ι, good.card < P.thr 0 →
    (L.sampler.missCount good : ℝ≥0∞) / Fintype.card L.PosChal ≤ P.missErr
  /-- The schedule is zero evading. -/
  zeroEvading : L.batch.IsZeroEvading
  /-- Every error vector of a list of claims is reachable. -/
  reachable : ∀ (cls : List (LinearClaim F (k' + c'))) (m : Fin (2 ^ (k' + c')) → F),
    L.batch.Reachable fun i => (LinearClaim.nth cls i).error m

/-- **The bad events of a loop with one event tree per round.** Every round of the loop has the
events `b i`, and the tail has `bq`. -/
def repeatBadEvents {p : ℕ → OracleProtocolSpec} (b : ∀ i, BadEventTree oracleRoles (p i)) :
    (n : ℕ) → {q : OracleProtocolSpec} → BadEventTree oracleRoles q →
      BadEventTree oracleRoles (Choreo.repeatProtocolSpec p n q)
  | 0, _, bq => bq
  | n + 1, _, bq => repeatBadEvents b n ((b n).append fun _ => bq)

/-- **The bad events of the out-of-domain stage** in the mode `mode`: a collision of two candidates
of the new word at each challenge. -/
def oodStageBadEvents {O : OracleBundle} {Chal Idx : Type} [Fintype Chal] [Fintype Idx]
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
    BatchMode → ReadStmt R × O.Data → BadEventTree oracleRoles (batchStageSpec Ch)
  | .ofList, x =>
    (batchSeedOfListBadEvents B C' k' A' (fun y => gword y.2)
      (⟨x.1.claims.take t, List.length_take_le _ _⟩, x.2)).append fun _ => .done
  | .exact, x =>
    (batchSeedBadEvents B C' k' A' (fun y => gword y.2)
      (fun i => LinearClaim.nth x.1.claims i, x.2)).append fun _ => .done

/-- **The bad events of a folding loop**, from fold level `j`, for a word in the oracle: the bad
events `foldRoundBadEvents` of each round at the threshold `thr` of its level, at the statement
that the earlier rounds output. -/
def foldLoopBadEvents {c k : ℕ} (R : FoldingRound F ι c) (E : ProductEncoding F c ι) (d : ℕ)
    (thr : ℕ → ℕ) (dom : ι → F) :
    (j : ℕ) → FoldStmt R (j + c) × (wordSlot F ι k).bundle.Data →
      BadEventTree oracleRoles (foldLoopSpec R j)
  | 0, _ => .done
  | j + 1, x =>
    (foldRoundBadEvents R E j d (thr j) (foldWord R dom (j + 1)) x).append fun tr =>
      foldLoopBadEvents R E d thr dom j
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
    (x : LinearClaim F (k + (k' + c')) × (wordSlot F ι k).bundle.Data) :
    BadEventTree oracleRoles (levelSpec L) :=
  (foldLoopBadEvents L.R P.E P.d P.thr L.dom k (⟨x.1, []⟩, x.2)).append fun tr₁ =>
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

/-- **The terminal condition of a level.** If every check of the level holds and the output
witness is a candidate for the new word that satisfies the batched claim, then the extracted
message is a candidate for the old word that satisfies the input claim, or a bad event of the level
occurs. -/
theorem levelStep_knowledgeTerminal (L : LevelSpec F k k' C₀ C') (P : LevelBounds L Ain Aout)
    (hsec : LevelSecurity L P) (elems : List F) (helems : ∀ a, a ∈ elems)
    (x : LinearClaim F (k + (k' + c')) × (wordSlot F ι k).bundle.Data)
    (tr : OracleTranscript (levelSpec L)) (w : Fin (2 ^ (k' + c')) → F)
    (hchk : ∀ chk ∈ ((levelStep L x.1).eval x.2 tr).1, chk.holds = true)
    (hout : wordRel C' k' Aout (((levelStep L x.1).eval x.2 tr).2.1,
      ((levelStep L x.1).eval x.2 tr).2.2) w) :
    wordRel C₀ k Ain x (levelExtract L P elems x tr w) ∨ (levelBadEvents L P x).Occurs tr := by
  sorry

/-- **The state function of a level**, from `wordRel C₀ k Ain` to `wordRel C' k' Aout`: the
bad-event state function of `levelStep L` with the bad events `levelBadEvents` and the extractor
`levelExtract`. -/
def levelStepKnowledgeStateFunction (L : LevelSpec F k k' C₀ C') (P : LevelBounds L Ain Aout)
    (hsec : LevelSecurity L P) (elems : List F) (helems : ∀ a, a ∈ elems) :
    (oracleVerifier (levelStep L)).KnowledgeStateFunction
      (W := fun _ _ => Fin (2 ^ (k' + c')) → F) (wordRel C₀ k Ain)
      (fun _ _ => wordRel C' k' Aout) :=
  badEventsKnowledgeStateFunction (levelStep L) (wordRel C₀ k Ain) (wordRel C' k' Aout)
    (levelBadEvents L P) (levelExtract L P elems)
    fun x tr w hchk hout => levelStep_knowledgeTerminal L P hsec elems helems x tr w hchk hout

/-- **The extractor of the state function of a level is `levelExtract`**, along every
transcript. -/
theorem levelStepKnowledgeStateFunction_extractAlong (L : LevelSpec F k k' C₀ C')
    (P : LevelBounds L Ain Aout) (hsec : LevelSecurity L P) (elems : List F)
    (helems : ∀ a, a ∈ elems) (x : LinearClaim F (k + (k' + c')) × (wordSlot F ι k).bundle.Data)
    (tr : OracleTranscript (levelSpec L)) (w : Fin (2 ^ (k' + c')) → F) :
    (levelStepKnowledgeStateFunction L P hsec elems helems).extractAlong x tr w =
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

/-- **The round-by-round error of a level**, node by node: the fold error
`foldChalError (foldErr j) (foldList j)` at the challenge of fold round `j`, nothing at the
commitment, the collision errors of the out-of-domain stage, the miss error at the positions,
nothing at the reply and the read, and `batchError` of the schedule at the seed. -/
noncomputable def levelRbrError (L : LevelSpec F k k' C₀ C') (P : LevelBounds L Ain Aout) :
    ChallengeNode oracleRoles (levelSpec L) → ℝ≥0∞ :=
  combineDraw (m := fun _ => ℝ≥0∞) oracleRoles (foldLoopSpec L.R k) _
    (foldLoopError L.R k fun j => foldChalError L.R (P.foldErr j) (P.foldList j)) fun _ =>
  combineDraw (m := fun _ => ℝ≥0∞) oracleRoles (commitSpec F ι' k') _ (fun _ => 0) fun _ =>
  combineDraw (m := fun _ => ℝ≥0∞) oracleRoles
    (oodStageSpec F L.OodChal L.oodIdx.length L.oodMode) _
    (oodStageError L.ood L.oodIdx.length P.listSize L.oodMode) fun _ =>
  combineDraw (m := fun _ => ℝ≥0∞) oracleRoles (positionsSpec L.PosChal) _
    (fun _ => P.missErr) fun _ =>
  combineDraw (m := fun _ => ℝ≥0∞) oracleRoles (replyStageSpec F L.replyMode) _
    (fun _ => 0) fun _ =>
  combineDraw (m := fun _ => ℝ≥0∞) oracleRoles readSpec _ (fun _ => 0) fun _ =>
  combineDraw (m := fun _ => ℝ≥0∞) oracleRoles (batchSeedSpec L.BatchChal) _
    (fun _ => batchError L.batch P.listSize) fun _ _ => 0

/-- **The sum of the errors of a level**: the fold errors of the `k` rounds, the out-of-domain
errors, the miss error and the batching error. -/
noncomputable def levelErrorSum (L : LevelSpec F k k' C₀ C') (P : LevelBounds L Ain Aout) :
    ℝ≥0∞ :=
  ∑ j : Fin k, foldChalError L.R (P.foldErr j) (P.foldList j) +
    oodStageErrorSum L.ood P.listSize L.oodMode + P.missErr + batchError L.batch P.listSize

omit [DecidableEq F] [Fintype ι] [DecidableEq ι] [Fintype ι'] in
/-- **The errors along a path of a level** sum to at most `levelErrorSum`: every path meets each
challenge of the level once. -/
theorem levelRbrError_sum_le (L : LevelSpec F k k' C₀ C') (P : LevelBounds L Ain Aout)
    (path : FreeM.Path (levelSpec L)) :
    ∑ c ∈ challengeNodesOn oracleRoles (levelSpec L) path, levelRbrError L P c ≤
      levelErrorSum L P := by
  sorry

/-! ## Round-by-round knowledge soundness -/

/-- **The state function of a level is locally bounded**, with the uniform sampler and the errors
`levelRbrError`. -/
theorem levelStepKnowledgeStateFunction_locallyBounded (L : LevelSpec F k k' C₀ C')
    [HasUniformChallenges (levelSpec L)] (P : LevelBounds L Ain Aout) (hsec : LevelSecurity L P)
    (elems : List F) (helems : ∀ a, a ∈ elems) :
    KnowledgeStateFunction.LocallyBoundedOfNodes
      (levelStepKnowledgeStateFunction L P hsec elems helems)
      ⟨uniformDraw (levelSpec L)⟩ (levelRbrError L P) := by
  sorry

/-- **Round-by-round knowledge soundness of a level** ([ACFY24], Theorem 5.2, one iteration), from
`wordRel C₀ k Ain` to `wordRel C' k' Aout`, with the uniform sampler and the errors
`levelRbrError`. It is derived from the named state function `levelStepKnowledgeStateFunction` and
its local bound. -/
theorem levelStep_rbrKnowledgeSoundness (L : LevelSpec F k k' C₀ C')
    [HasUniformChallenges (levelSpec L)] (P : LevelBounds L Ain Aout)
    (hsec : LevelSecurity L P) :
    (oracleVerifier (levelStep L)).rbrKnowledgeSoundnessOfNodes (wordRel C₀ k Ain)
      (fun _ _ => wordRel C' k' Aout) ⟨uniformDraw (levelSpec L)⟩ (levelRbrError L P) := by
  have helems : ∀ a : F, a ∈ (Finset.univ : Finset F).toList := fun a => by simp
  exact (OracleVerifier.rbrKnowledgeSoundnessOfNodes_iff_exists_locallyBounded ..).mpr
    ⟨levelStepKnowledgeStateFunction L P hsec _ helems,
      levelStepKnowledgeStateFunction_locallyBounded L P hsec _ helems⟩

end Security

end Whir
