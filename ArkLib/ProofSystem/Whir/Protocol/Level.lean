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

/-- When a stage accepts and satisfies its output relation, it suffices to prove completeness
of the remaining stages on each such output. -/
theorem completeAfter {In Mid Out : OracleBundle} {X Y Z U V W : Type}
    {p q : OracleProtocolSpec} {s : OracleScript X In Y Mid p U V}
    {r : Set ((X × In.Data) × U)} {t : Set ((Y × Mid.Data) × V)}
    (hs : PerfectlyComplete s r t) {x : X} {o : In.Data} {u : U} (hx : ((x, o), u) ∈ r)
    {k : OracleScript Y Mid Z Out q V W} {out : Set ((Z × Out.Data) × W)}
    (hk : ∀ y d v, ((y, d), v) ∈ t → ∀ a ∈ support (jointRun k y d v),
      a.2.2 = some a.2.1.1 ∧ a.2.1 ∈ out) :
    ∀ a ∈ support (((s x).bind k).jointRunAux u o true),
      a.2.2 = some a.2.1.1 ∧ a.2.1 ∈ out :=
  PerfectlyComplete.bind hs (fun z => hk z.1 z.2) (x, o) u hx

/-- A read adds exactly one true claim per position and preserves the oracle and witness. -/
theorem readColumns_counted {B : OracleBundle} {n : ℕ} (R : FoldingRound F ι n)
    (dom : ι → F) (C : EvaluableCode F n ι) (k : ℕ) (M : OracleMap B (wordSlot F ι k).bundle)
    (st : ReadStmt R) (o : B.Data) (m : Fin (2 ^ n) → F) :
    PerfectlyComplete (readColumns (W := Fin (2 ^ n) → F) R dom C k M)
      {x | x = ((st, o), m) ∧ ReadOk R dom C st (M.f o) m}
      {x | AllHold x.1.1.claims m ∧ x.1.1.claims.length = st.claims.length + st.positions.length ∧
        x.1.2 = o ∧ x.2 = m} := by
  rintro ⟨st', o'⟩ m' ⟨he, hin⟩ obs hobs
  cases he
  obtain ⟨hok, hcls, -⟩ := readColumns_perfectlyComplete R dom C k M (fun _ _ => True)
    (st, o) m ⟨hin, trivial⟩ obs hobs
  have heval := eval_readColumns (W := Fin (2 ^ n) → F) R dom C k M st o
  simp only [readColumns, withInputOracles, Choreo.eval, Prod.mk.injEq] at heval
  simp only [jointRun, readColumns, withInputOracles, jointRunAux_finish,
    mem_support_pure_iff] at hobs
  subst obs
  refine ⟨hok, hcls, ?_, rfl, rfl⟩
  rw [heval.2.1]
  simp [readClaims, readValues]

omit [DecidableEq F] in
/-- The sequence keeps the oracle and witness and adds one claim per answer index per step. -/
private theorem oodSeq_counted {B : OracleBundle} {n : ℕ} {Ch Idx : Type}
    (P : OutOfDomainSample F n Ch Idx) (s : ℕ) (idx : List Idx)
    (o : B.Data) (m : Fin (2 ^ n) → F) :
    PerfectlyComplete (oodSeq (B := B) P s idx)
      {x | AllHold x.1.1 m ∧ x.1.1.length = 1 ∧ x.1.2 = o ∧ x.2 = m}
      {x | AllHold x.1.1 m ∧ x.1.1.length = 1 + s * idx.length ∧ x.1.2 = o ∧ x.2 = m} := by
  unfold oodSeq
  refine PerfectlyComplete.repeatUp (m := .oracle) (T := fun _ => List (LinearClaim F n))
    (B := fun _ => B) (W := fun _ => Fin (2 ^ n) → F)
    (p := fun _ => oodStepSpec F Ch idx.length) s
    (fun i => {x | AllHold x.1.1 m ∧ x.1.1.length = 1 + idx.length * i ∧
      x.1.2 = o ∧ x.2 = m}) ?_ ?_
  · rintro i ⟨cls, d⟩ w ⟨hcls, hlen, hd, hw⟩ a ha
    dsimp only at hd hw hlen
    subst d w
    obtain ⟨hok, hhold, -⟩ := oodStep_perfectlyComplete (B := B) P idx (fun _ _ => True)
      (cls, o) m ⟨hcls, trivial⟩ a ha
    simp only [jointRun, oodStep, withInputOracles, jointRunAux_challenge, jointRunAux_send,
      liftUnif_pure, pure_bind, jointRunAux_finish, simulateQ_pure, mem_support_bind_iff,
      mem_support_pure_iff] at ha
    obtain ⟨z, -, rfl⟩ := ha
    refine ⟨hok, hhold, ?_, rfl, rfl⟩
    change (cls ++ oodClaims P idx z (oodAnswer P idx z m)).length = _
    simp [oodClaims, hlen, Nat.mul_succ, Nat.add_assoc]
  · intro stmt w hin a ha
    simp only [jointRun, withInputOracles, jointRunAux_finish, mem_support_pure_iff] at ha
    subst a
    rw [Nat.mul_comm idx.length s] at hin
    exact ⟨rfl, hin⟩

omit [DecidableEq F] in
/-- The initial read statement contains the folded claim and all the true sample claims. -/
private theorem oodStage_counted {B : OracleBundle} {n : ℕ} {R : FoldingRound F ι n}
    {Ch Idx : Type} (P : OutOfDomainSample F n Ch Idx) (idx : List Idx) (mode : OodMode)
    (fs : FoldStmt R n) (o : B.Data) (m : Fin (2 ^ n) → F) :
    PerfectlyComplete (oodStage (B := B) (R := R) P idx mode)
      {x | x = ((fs, o), m) ∧ fs.claim.Holds m}
      {x | AllHold x.1.1.claims m ∧ x.1.1.claims.length = 1 + mode.samples * idx.length ∧
        x.1.1.history = fs.history ∧ x.1.2 = o ∧ x.2 = m} := by
  cases mode <;> simp only [oodStageSpec, oodStage] <;>
    rintro ⟨fs', d⟩ w ⟨he, hc⟩ <;> cases he <;>
    have hcls : AllHold [fs.claim] m := by simpa [AllHold]
  case none =>
    intro a ha
    simp only [jointRun, withInputOracles, jointRunAux_finish] at ha
    obtain rfl := (mem_support_pure_iff _ _).mp ha
    exact ⟨rfl, hcls, by simp [OodMode.samples], rfl, rfl, rfl⟩
  case block s =>
    intro a ha
    simp only [jointRun, oodBlock, Choreo.bind, bindPath, withInputOracles,
      jointRunAux_challenge, jointRunAux_send, jointRunAux_verifierRun, jointRunAux_mapBundle,
      liftUnif_pure, pure_bind, jointRunAux_finish, simulateQ_pure] at ha
    obtain ⟨z, -, hz⟩ := (mem_support_bind_iff _ _ _).mp ha
    obtain rfl := (mem_support_pure_iff _ _).mp hz
    refine ⟨rfl, (allHold_append _ _ _).mpr ⟨hcls, ?_⟩, ?_, rfl, rfl, rfl⟩
    · intro cl hcl
      obtain ⟨i, -, hm⟩ := List.mem_flatMap.mp hcl
      obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hm
      rfl
    · simp [oodBlockClaims, oodClaims, OodMode.samples, List.map_const', Nat.add_comm]
  case seq s =>
    refine completeAfter (oodSeq_counted (B := B) P s idx o m) (x := [fs.claim])
      ⟨hcls, rfl, rfl, rfl⟩ ?_
    rintro cls d w ⟨hhold, hlen, hd, hw⟩ a ha
    simp only [jointRun, withInputOracles, jointRunAux_finish, mem_support_pure_iff] at ha
    subst a
    exact ⟨rfl, hhold, hlen, rfl, hd, hw⟩

omit [DecidableEq F] in
/-- Replies preserve the pending claims and describe the encoded symbols at the positions. -/
private theorem replyStage_honest {B : OracleBundle} {n : ℕ} {R : FoldingRound F ι n}
    (C : EvaluableCode F n ι) (mode : ReplyMode) (st : ReadStmt R) (pos : List ι)
    (o : B.Data) (m : Fin (2 ^ n) → F) :
    PerfectlyComplete (replyStage (B := B) (R := R) C mode) {x | x = (((st, pos), o), m)}
      {x | x.1.1.claims = st.claims ∧ x.1.1.positions = pos ∧ x.1.1.history = st.history ∧
        (∀ syms, x.1.1.expected = some syms → syms = x.1.1.positions.map (C.enc m)) ∧
        x.1.2 = o ∧ x.2 = m} := by
  cases mode <;> simp only [replyStageSpec, replyStage] <;>
    rintro ⟨⟨st', p⟩, d⟩ w he a ha <;> cases he <;>
    simp only [jointRun, reply, Choreo.bind, bindPath, withInputOracles,
      jointRunAux_send, jointRunAux_verifierRun, jointRunAux_mapBundle, liftUnif_pure, pure_bind,
      jointRunAux_finish, simulateQ_pure] at ha <;>
    obtain rfl := (mem_support_pure_iff _ _).mp ha <;>
    exact ⟨rfl, rfl, rfl, rfl, by simp [VerifierComp.eval_monadPure], rfl, rfl⟩

/-- **Perfect completeness of a level.** Under `LevelComplete`, an honest prover whose message
satisfies the claim and is committed under the old code ends with a message that satisfies the
batched claim and is committed under the new code. -/
theorem levelStep_perfectlyComplete (L : LevelSpec F k k' C₀ C') {D D' : ℕ}
    (h : LevelComplete L D D') :
    Choreo.PerfectlyComplete (levelStep L) (honestRel C₀ k D) (honestRel C' k' D') := by
  obtain ⟨E, hE, hdom, hcomp⟩ := h.encoding
  rintro ⟨cl, o⟩ m ⟨hc, hr, ho⟩
  refine completeAfter (foldLoop_consistent_perfectlyComplete (B := (wordSlot F ι k).bundle)
    L.R E hcomp k D h.headroom id (fun _ => True)) (x := ⟨cl, []⟩)
    ⟨hc, hr, rfl, by rw [hE]; exact ho, trivial⟩ ?_
  rintro fs f w ⟨hcl, hw, -, hf, -⟩
  rw [hE, hdom] at hf
  refine completeAfter (commit_perfectlyComplete (B := (wordSlot F ι k).bundle) C' k'
    (fun x d v => x = fs ∧ d = f ∧ v = w)) ⟨rfl, rfl, rfl⟩ ?_
  rintro fs' ⟨f', g⟩ w' ⟨⟨rfl, rfl, rfl⟩, hg⟩
  refine completeAfter (oodStage_counted (B := (wordSlot F ι k).bundle.sum
    (wordSlot F ι' k').bundle) L.ood L.oodIdx L.oodMode fs' (f', g) w') ⟨rfl, hcl⟩ ?_
  rintro st d v ⟨hhold, hlen, hhist, hd, hv⟩
  dsimp only at hd hv hhold hlen hhist hg
  subst d v
  refine completeAfter (positions_perfectlyComplete (B := (wordSlot F ι k).bundle.sum
    (wordSlot F ι' k').bundle) L.order (fun x d v => x = st ∧ d = (f', g) ∧ v = w'))
    ⟨rfl, rfl, rfl⟩ ?_
  rintro ⟨st', pos⟩ d v ⟨⟨hst, hd, hv⟩, ch, hpos, -⟩
  dsimp only at hst hd hv hpos
  subst st' d v pos
  refine completeAfter (replyStage_honest (B := (wordSlot F ι k).bundle.sum
    (wordSlot F ι' k').bundle) C₀ L.replyMode st (L.order.order ch) (f', g) w') rfl ?_
  rintro rs d v ⟨heq, hpos, hh, hann, hd, hv⟩
  dsimp only at hd hv heq hpos hh hann
  subst d v
  refine completeAfter (readColumns_counted L.R L.dom C₀ k (OracleMap.fst _ _)
    rs (f', g) w') ⟨rfl, by rw [hh, hhist]; exact hf, by rw [heq]; exact hhold, hann⟩ ?_
  rintro ss d v ⟨hcls, hcount, hd, hv⟩
  dsimp only at hcount hcls hd hv
  subst d v
  rw [heq, hpos, hlen] at hcount
  have ha := h.arity ch
  change ss.claims.length = L.claimCount ch at hcount
  rw [← hcount] at ha
  intro a ha'
  cases hb : L.batchMode <;> rw [hb] at ha ha' <;>
    simp only [jointRun, batchStage, jointRunAux_check, decide_eq_true ha, batchSeedOfList,
      batchSeed, Choreo.bind, bindPath, jointRunAux_challenge, jointRunAux_verifierRun,
      jointRunAux_mapBundle, jointRunAux_finish, withInputOracles, pure_bind, simulateQ_pure,
      mem_support_bind_iff, mem_support_pure_iff] at ha' <;>
    obtain ⟨ρ, -, rfl⟩ := ha' <;> refine ⟨rfl, ?_, h.rows _ hw, hg⟩
  · exact AllHold.combine_nth (cls := ss.claims.take L.arity)
      (by rw [List.take_of_length_le ha]; exact hcls) (L.batch.coeffs ρ)
  · exact hcls.combine_nth (L.batch.coeffs ρ)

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

/-- A fold raises the agreement threshold by the loss of the round. -/
theorem foldThr_succ {j k : ℕ} (A loss : ℕ) (hj : j < k) :
    foldThr A k loss (j + 1) = foldThr A k loss j - loss := by
  rw [foldThr, foldThr, show k - j = k - (j + 1) + 1 by omega, Nat.add_mul]
  simp [← Nat.add_assoc]

omit [Fintype F] [DecidableEq F] [Fintype ι] [DecidableEq ι] in
/-- Appending a challenge pair folds the remaining column once more. -/
private theorem foldTo_snoc {n j : ℕ} (R : FoldingRound F ι n) (z : F)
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
private theorem foldTo_zero {n : ℕ} (R : FoldingRound F ι n) (z : F)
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
theorem foldLoop_lift {n A d : ℕ} (R : FoldingRound F ι n) (E : ProductEncoding F n ι)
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
    (hb : ¬ (foldLoopBadEvents R E d thr dom j (s, o)).Occurs tr) :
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
      (foldRoundBadEvents R E j d (thr j) (foldWord R dom (j + 1)) (s, o))
      (fun t => foldLoopBadEvents R E d thr dom j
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
      (hr j hj) (hl j hj) hg he (s, o) ⟨pre, msg, ch, ⟨⟩⟩ _ ?_) (fun h => hb' (.inl h))
    exact ⟨heq.symm ▸ h.1, h.2⟩

omit [DecidableEq ι] in
/-- Starting with an empty history recovers the original word and threshold. -/
theorem foldLoop_word {n A d : ℕ} {C : EvaluableCode F n ι}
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
    (hb : ¬ (foldLoopBadEvents R E d thr dom k (⟨x.1, []⟩, x.2)).Occurs tr) :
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
private theorem oodStage_spec {Ch Id : Type} [Fintype Ch] [Fintype Id]
    {R : FoldingRound F ι (k' + c')} {O : OracleBundle}
    (P : OutOfDomainSample F (k' + c') Ch Id) (idx : List Id) (hi : CoversIdx idx)
    (word : O.Data → ι' → Fin (2 ^ k') → F) (mode : OodMode)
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
    refine ⟨rfl, rfl, List.mem_append_left _ (List.mem_singleton_self _), fun h => hb (.inl ?_)⟩
    exact oodBlockCollision_of_multiCandidate P s idx hi C' Aout word [fs.claim] o z ans h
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
      apply oodCollision_of_multiCandidate P idx hi C' Aout word ([fs.claim] ++ r.1) o
        r.2.1 r.2.2.1
      rw [List.append_assoc]
      exact h

omit [Fintype ι] [DecidableEq ι] in
/-- A passing batch with a good seed gives all the read claims and the new candidate. -/
private theorem batchStage_spec {Ch : Type} {t : ℕ} {R : FoldingRound F ι (k' + c')}
    (B : BatchSchedule F Ch t) (mode : BatchMode)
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
    (hsec : LevelSecurity L P) (elems : List F) (helems : ∀ a, a ∈ elems)
    (x : LinearClaim F (k + (k' + c')) × (wordSlot F ι k).bundle.Data)
    (tr : OracleTranscript (levelSpec L)) (w : Fin (2 ^ (k' + c')) → F)
    (hchk : ∀ chk ∈ ((levelStep L x.1).eval x.2 tr).1, chk.holds = true)
    (hout : wordRel C' k' Aout (((levelStep L x.1).eval x.2 tr).2.1,
      ((levelStep L x.1).eval x.2 tr).2.2) w) :
    wordRel C₀ k Ain x (levelExtract L P elems x tr w) ∨ (levelBadEvents L P x).Occurs tr := by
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
    hsec.coversIdx (fun y : (readOracles F ι ι' k k').Data => y.2) L.oodMode fs o ts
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

/-- A position or batch challenge contributes its error once. -/
theorem sum_singleChallenge {C : Type} (e : ℝ≥0∞) (path : FreeM.Path (positionsSpec C)) :
    ∑ _ ∈ challengeNodesOn oracleRoles (positionsSpec C) path, e = e := by
  obtain ⟨_, ⟨⟩⟩ := path
  rw [sum_challengeNodesOn_receiver (h := rfl), challengeNodesOn_pure, Finset.sum_empty, add_zero]

omit [Fintype F] [DecidableEq F] [Fintype ι] [DecidableEq ι] in
/-- Only the second challenge of each folding round contributes to the path sum. -/
theorem foldLoopError_sum_le {n : ℕ} (R : FoldingRound F ι n) (k : ℕ) (e : ℕ → ℝ≥0∞)
    (path : FreeM.Path (foldLoopSpec R k)) :
    ∑ c ∈ challengeNodesOn oracleRoles (foldLoopSpec R k) path, foldLoopError R k e c ≤
      ∑ j : Fin k, e j := by
  unfold foldLoopError
  refine (sum_challengeNodesOn_repeatDownNodes_le k _ _ _ (fun j => e j) 0 ?_
    (fun _ => by simp) path).trans_eq (add_zero _)
  rintro i ⟨_, _, _, ⟨⟩⟩
  rw [sum_challengeNodesOn_receiver (h := rfl), sum_challengeNodesOn_sender (h := rfl),
    sum_challengeNodesOn_receiver (h := rfl), challengeNodesOn_pure, Finset.sum_empty, add_zero]
  exact (zero_add _).le

omit [Fintype F] [DecidableEq F] in
/-- Each out-of-domain challenge contributes one collision bound to the path sum. -/
private theorem oodStageError_sum_le {n : ℕ} {Ch Idx : Type} [Fintype Ch]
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
    (path : FreeM.Path (levelSpec L)) :
    ∑ c ∈ challengeNodesOn oracleRoles (levelSpec L) path, levelRbrError L P c ≤
      levelErrorSum L P := by
  simp only [levelRbrError, sum_challengeNodesOn_combineDraw, Finset.sum_const_zero, zero_add,
    add_zero, levelErrorSum, add_assoc]
  exact add_le_add (foldLoopError_sum_le _ _ _ _) (add_le_add (oodStageError_sum_le _ _ _ _ _)
    (add_le_add (sum_singleChallenge _ _).le (sum_singleChallenge _ _).le))

/-! ## Round-by-round knowledge soundness -/

/-- Uniform evidence at a challenge or oracle move determines the continuation. -/
theorem uniformNext : ∀ {p : OracleProtocolSpec} (u : UniformChallenges p),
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
theorem splitUniform (p q : OracleProtocolSpec)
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
      obtain ⟨k, rfl⟩ := uniformNext u
      obtain ⟨v, w, rfl⟩ := ih ⟨⟩ k
      exact ⟨.oracle _ _ v, fun y => w y.2, rfl⟩
    | challenge C =>
      obtain ⟨inst, k, rfl⟩ := uniformNext u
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
  obtain ⟨v, w, rfl⟩ := splitUniform p q u
  rw [UniformChallenges.draw_append]
  exact BadEventTree.bounded_append b c ⟨v.draw⟩ (fun t => ⟨(w t).draw⟩) e (fun _ => f)
    (hb v) fun t _ => hc t _

/-- Each iteration satisfies the same local bound for every uniform sampler. -/
private theorem boundedUniform_repeat {p : OracleProtocolSpec}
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
    (E : ProductEncoding F n ι) (d A : ℕ) (dom : ι → F) (e : ℕ → ℝ≥0∞) (L : ℕ → ℕ)
    (hmca : ∀ j < k, R.McaBoundAt E.dom j d (foldThr A k R.loss j) (e j))
    (hclaim : ∀ j < k, R.ClaimSoundness j)
    (hL : ∀ j < k, ∀ y : FoldStmt R (j + 1 + n) × (wordSlot F ι k).bundle.Data,
      (candidates E.toEvaluableCode (j + 1) (foldThr A k R.loss (j + 1))
        (foldWord R dom (j + 1) y)).card ≤ L j)
    (i : ℕ) (hi : i ≤ k) (x : FoldStmt R (i + n) × (wordSlot F ι k).bundle.Data)
    (u : UniformChallenges (foldLoopSpec R i)) :
    (foldLoopBadEvents R E d (foldThr A k R.loss) dom i x).Bounded ⟨u.draw⟩
      (foldLoopError R i fun j => foldChalError R (e j) (L j)) := by
  induction i with
  | zero => trivial
  | succ i ih =>
    rw [foldLoopBadEvents, foldLoopError, repeatDownNodes]
    refine boundedUniform_append ?_ (fun _ => ih (Nat.le_of_succ_le hi) _) u
    intro v
    obtain ⟨_, r, rfl⟩ := uniformNext v
    cases r with
    | message _ next =>
      refine ⟨(prEvent_false _).le, fun pre _ msg => ?_⟩
      have hl := hL i hi x
      rw [foldThr_succ A R.loss hi] at hl
      obtain ⟨inst, _, hv⟩ := uniformNext (next msg)
      refine ⟨?_, fun _ _ => trivial⟩
      change Pr{let ch ← (next msg).draw ⟨.inl ⟨⟩, rfl⟩}[
        foldChalBad R E i d _ _ x pre msg ch] ≤ foldChalError R (e i) (L i)
      rw [hv]
      exact prob_foldRoundBad_le R E i d _ _ (hmca i hi) (hclaim i hi) x hl pre msg

/-- The out-of-domain stage charges one collision bound per draw. -/
private theorem oodStage_bounded (L : LevelSpec F k k' C₀ C') (P : LevelBounds L Ain Aout)
    (hs : LevelSecurity L P) (mode : OodMode)
    (x : List (LinearClaim F (k' + c')) × (readOracles F ι ι' k k').Data)
    (u : UniformChallenges (oodStageSpec F L.OodChal L.oodIdx.length mode)) :
    (oodStageBadEvents L.ood L.oodIdx C' Aout (fun o : (readOracles F ι ι' k k').Data => o.2)
      mode x).Bounded ⟨u.draw⟩ (oodStageError L.ood L.oodIdx.length P.listSize mode) := by
  let g := fun y : (readOracles F ι ι' k k').Data => y.2
  cases mode with
  | none => trivial
  | block s =>
    rw [oodStageBadEvents, oodStageError]
    refine boundedUniform_append (c := fun _ => .done) ?_ (fun _ _ => trivial) u
    intro v
    obtain ⟨inst, _, rfl⟩ := uniformNext v
    exact ⟨prob_oodStepBad_le (B := readOracles F ι ι' k k') (L.ood.block s) C' Aout g
      (OutOfDomainSample.block_collisionBound hs.collision s) P.listSize x.2 (hs.newList _),
      fun _ _ _ => trivial⟩
  | seq s =>
    rw [oodStageBadEvents, oodStageError]
    refine boundedUniform_append (c := fun _ => .done) ?_ (fun _ _ => trivial) u
    refine boundedUniform_repeat _ _ ?_ s _ _ (fun _ => trivial)
    intro v
    obtain ⟨inst, _, rfl⟩ := uniformNext v
    exact ⟨prob_oodStepBad_le (B := readOracles F ι ι' k k') L.ood C' Aout g
      hs.collision P.listSize x.2 (hs.newList _), fun _ _ _ => trivial⟩

/-- Either batching mode charges the evasion error for each candidate. -/
private theorem batchStage_bounded (L : LevelSpec F k k' C₀ C') (P : LevelBounds L Ain Aout)
    (hs : LevelSecurity L P) (mode : BatchMode)
    (x : ReadStmt L.R × (readOracles F ι ι' k k').Data)
    (u : UniformChallenges (batchStageSpec L.BatchChal)) :
    (batchStageBadEvents L.batch C' Aout (fun o : (readOracles F ι ι' k k').Data => o.2)
      mode x).Bounded ⟨u.draw⟩
      (combineDraw (m := fun _ => ℝ≥0∞) oracleRoles (batchSeedSpec L.BatchChal)
        (fun _ => OracleProtocolSpec.done) (fun _ => batchError L.batch P.listSize)
        fun _ _ => 0) := by
  cases mode <;> rw [batchStageBadEvents] <;>
    refine boundedUniform_append (c := fun _ => .done) ?_ (fun _ _ => trivial) u <;>
    intro v <;>
    obtain ⟨inst, _, rfl⟩ := uniformNext v
  · exact ⟨prob_batchSeedOfListBad_le (O := readOracles F ι ι' k k') L.batch C' k' Aout
      (fun y => y.2.2) hs.zeroEvading
      (⟨x.1.claims.take L.arity, List.length_take_le _ _⟩, x.2)
      (fun m _ => hs.reachable _ m) (hs.newList _), fun _ _ => trivial⟩
  · exact ⟨prob_batchSeedBad_le (O := readOracles F ι ι' k k') L.batch C' k' Aout
      (fun y => y.2.2) hs.zeroEvading (fun i => LinearClaim.nth x.1.claims i, x.2)
      (fun m _ => hs.reachable _ m) (hs.newList _), fun _ _ => trivial⟩

/-- **The state function of a level is locally bounded**, with the uniform sampler and the errors
`levelRbrError`. -/
theorem levelStepKnowledgeStateFunction_locallyBounded (L : LevelSpec F k k' C₀ C')
    [HasUniformChallenges (levelSpec L)] (P : LevelBounds L Ain Aout) (hsec : LevelSecurity L P)
    (elems : List F) (helems : ∀ a, a ∈ elems) :
    KnowledgeStateFunction.LocallyBoundedOfNodes
      (levelStepKnowledgeStateFunction L P hsec elems helems)
      ⟨uniformDraw (levelSpec L)⟩ (levelRbrError L P) := by
  unfold levelStepKnowledgeStateFunction
  refine locallyBoundedOfNodes_badEventsKnowledgeStateFunction _ _ _ _ _ (fun x => ?_) _
  unfold levelBadEvents levelRbrError
  refine boundedUniform_append
    (foldLoopBadEvents_bounded L.R P.E P.d Ain L.dom P.foldErr P.foldList hsec.mca
      hsec.claimSoundness hsec.foldList k le_rfl _) (fun tr₁ => ?_) _
  refine boundedUniform_append (fun _ => BadEventTree.bounded_none _) (fun tr₂ => ?_)
  refine boundedUniform_append (oodStage_bounded L P hsec _ _) (fun tr₃ => ?_)
  refine boundedUniform_append ?_ (fun tr₄ => ?_)
  · intro u
    obtain ⟨inst, _, rfl⟩ := uniformNext u
    exact ⟨prob_positionsBad_le (B := readOracles F ι ι' k k') (X := ReadStmt L.R)
      L.order C' k' Aout (fun y => y.2.2) (fun y => y.1.claims)
      C₀ _ (levelVirtualWord L) hsec.miss _, fun _ _ => trivial⟩
  refine boundedUniform_append (fun _ => BadEventTree.bounded_none _) (fun tr₅ => ?_)
  exact boundedUniform_append (fun _ => BadEventTree.bounded_none _)
    (fun _ => batchStage_bounded L P hsec _ _)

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
