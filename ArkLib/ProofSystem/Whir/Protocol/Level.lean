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

The ordinary transition follows the level in [ACFY24], Construction 5.1. The overflow
transition sends the high coefficients separately and corrects every claim on the low part.

## Main definitions

* `Whir.OodMode`, `Whir.ReplyMode`, `Whir.BatchMode`: the modes of the configurable stages.
* `Whir.LevelSpec`: the parameters of one level.
* `Whir.oodStage`, `Whir.replyStage`, `Whir.batchStage`: the stages that dispatch on a mode.
* `Whir.levelSpec`, `Whir.levelStep`: the protocol spec and the script of one level.
* `Whir.LevelComplete`: the hypotheses of perfect completeness of a level.
* `Whir.LevelSpec.withFamily`, `Whir.familyBatch`: schedules indexed by the claim count.
* `Whir.OverflowSpec`, `Whir.overflowStep`: a transition with a clear high part.

## Main statements

* `Whir.levelStep_perfectlyComplete`: perfect completeness of a level.
* `Whir.batchStage_exact_family`: agreement with the unpadded family.
* `Whir.familyBatch_perfectlyComplete`: completeness at the actual claim count.
* `Whir.overflowStep_perfectlyComplete`: completeness for a split buffer.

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

/-- **One level of WHIR**. The input is a claim on the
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

/-! ## Schedule families -/

section Family

variable {F : Type} [Field F] {ι ι' : Type} {k k' c' : ℕ}
  {C₀ : EvaluableCode F (k' + c') ι} {C' : EvaluableCode F c' ι'} {Ch : ℕ → Type}

/-- Specialize a schedule family at the certified count, without padding the challenge. -/
def LevelSpec.withFamily (L : LevelSpec F k k' C₀ C') (B : ∀ t, BatchSchedule F (Ch t) t)
    (t : ℕ) [Fintype (Ch t)] (h : ∀ ch, L.claimCount ch = t) :
    { L' : LevelSpec F k k' C₀ C' // L'.ArityFits } :=
  ⟨{ L with
      BatchChal := Ch t, arity := t, batch := B t, batchMode := .exact,
      fintypeBatchChal := inferInstance }, h⟩

/-- With the certified count, exact batching checks the arity and returns the same claim as
`batchSeedFor` on the same seed. The verifier keeps just the new oracle. -/
theorem batchStage_exact_family {Bo Bn : OracleBundle} {n : ℕ} {R : FoldingRound F ι n}
    (B : ∀ t, BatchSchedule F (Ch t) t) (st : ReadStmt R) (o : (Bo.sum Bn).Data)
    (t : ℕ) (h : st.claims.length = t) (seed : Ch st.claims.length) :
    ((batchStage (Bo := Bo) (Bn := Bn) (B t) .exact st).eval o
      ⟨h ▸ seed, ⟨⟩⟩) = ([⟨"batch arity", true⟩],
        ((batchSeedFor (O := Bn) (W := Unit) B st.claims ()).eval o.2 ⟨seed, ⟨⟩⟩).2) := by
  subst t
  have hn : (fun i : Fin st.claims.length => LinearClaim.nth st.claims i) = st.claims.get :=
    funext fun i => List.getD_eq_getElem _ _ i.isLt
  change ([VerifierCheck.mk "batch arity" (decide (st.claims.length = st.claims.length))],
    LinearClaim.combine ((B _).coeffs seed) (fun i => LinearClaim.nth st.claims i), o.2) = _
  rw [decide_eq_true rfl, hn]
  rfl

/-- For a count known only at the end of a prefix, select a script indexed by the actual list.
Its seed type is `Ch cls.length`, including for the empty list. -/
def familyBatch {O : OracleBundle} {n : ℕ} (B : ∀ t, BatchSchedule F (Ch t) t)
    (cls : List (LinearClaim F n)) :
    OracleScript Unit O (LinearClaim F n) O (batchSeedSpec (Ch cls.length))
      (Fin (2 ^ n) → F) (Fin (2 ^ n) → F) :=
  protocol
    input u
    run batchSeedFor B cls

/-- At every prefix, the unpadded family script accepts true claims and preserves the witness. -/
theorem familyBatch_perfectlyComplete {O : OracleBundle} {n : ℕ}
    (B : ∀ t, BatchSchedule F (Ch t) t) (cls : List (LinearClaim F n))
    (inv : O.Data → (Fin (2 ^ n) → F) → Prop) :
    PerfectlyComplete (familyBatch (O := O) B cls)
      {x | AllHold cls x.2 ∧ inv x.1.2 x.2} {x | x.1.1.Holds x.2 ∧ inv x.1.2 x.2} :=
  batchSeedFor_perfectlyComplete B cls inv

end Family

/-! ## Overflow commitments -/

section Overflow

variable {F : Type} [Field F] {ι ι' : Type} {n k k' c' ℓ : ℕ}
  {C₀ : EvaluableCode F n ι} {C' : EvaluableCode F c' ι'}

/-- A transition whose folded buffer consists of a low message and `ℓ` clear coefficients.
The verifier reads a fixed set of columns large enough to certify agreement and batches those
claims together with the folded claim. -/
structure OverflowSpec (F : Type) [Field F] {ι ι' : Type} (k k' ℓ : ℕ) {n c' : ℕ}
    (C₀ : EvaluableCode F n ι) (C' : EvaluableCode F c' ι') : Type 1 where
  /-- The length of the folded buffer. -/
  width : 2 ^ n = 2 ^ (k' + c') + ℓ
  /-- The folding round on the old word. -/
  R : FoldingRound F ι n
  /-- Field values used to fold the old columns. -/
  dom : ι → F
  /-- Number of columns to open. -/
  reads : ℕ
  /-- The positions, in query order. -/
  pos : Fin reads → ι
  /-- The batching seed type. -/
  BatchChal : Type
  /-- A schedule for the folded claim followed by one claim per column. -/
  batch : BatchSchedule F BatchChal (reads + 1)
  /-- The batching seed space is finite. -/
  [finiteBatch : Fintype BatchChal]

attribute [instance] OverflowSpec.finiteBatch

variable (L : OverflowSpec F k k' ℓ C₀ C')

/-- Reindex the folded message as a low part followed by the high coefficients. -/
def OverflowSpec.buffer (m : Fin (2 ^ n) → F) : Fin (2 ^ (k' + c') + ℓ) → F :=
  fun i => m (Fin.cast L.width.symm i)

/-- Restore the folded message from the low witness and the high coefficients. -/
def OverflowSpec.rejoin (w : Fin (2 ^ (k' + c')) → F) (high : Fin ℓ → F) : Fin (2 ^ n) → F :=
  fun i => Fin.append w high (Fin.cast L.width i)

/-- Splitting the honest buffer and reattaching its high coefficients recovers the message. -/
theorem OverflowSpec.rejoin_buffer (m : Fin (2 ^ n) → F) :
    L.rejoin (lowPart (L.buffer m)) (highPart (L.buffer m)) = m := by
  unfold rejoin
  rw [append_lowPart_highPart]
  rfl

/-- Subtract the high coefficients' contribution and restrict the weight to the low indices. -/
def OverflowSpec.correct (high : Fin ℓ → F) (cl : LinearClaim F n) : LinearClaim F (k' + c') :=
  ⟨.dense (lowPart (L.buffer cl.weight.table)),
    cl.value - ∑ i, highPart (L.buffer cl.weight.table) i * high i⟩

/-- A corrected claim holds on the low witness exactly when the original holds on the buffer. -/
theorem OverflowSpec.correct_iff (high : Fin ℓ → F) (cl : LinearClaim F n)
    (w : Fin (2 ^ (k' + c')) → F) :
    (L.correct high cl).Holds w ↔ cl.Holds (L.rejoin w high) := by
  unfold LinearClaim.Holds EvaluableWeight.inner
  rw [← Equiv.sum_comp (finCongr L.width).symm
    (fun i => cl.weight.table i * L.rejoin w high i), Fin.sum_univ_add]
  simp only [correct, EvaluableWeight.dense, buffer, lowPart, highPart, rejoin,
    finCongr_symm, finCongr_apply, Fin.cast_cast, Fin.cast_refl, id_eq,
    Fin.append_left,
    Fin.append_right, eq_sub_iff_add_eq]

/-- The corrected folded claim and the corrected claims from the queried columns. -/
def OverflowSpec.claims (fs : FoldStmt L.R n) (high : Fin ℓ → F)
    (cols : Fin L.reads → Fin (2 ^ k) → F) : Fin (L.reads + 1) → LinearClaim F (k' + c') :=
  Fin.cons (L.correct high fs.claim) fun i =>
    L.correct high ⟨C₀.colWeight (L.pos i), L.R.foldList (L.dom (L.pos i)) fs.history (cols i)⟩

/-- All corrected claims certify the folded claim and each column of the full buffer. -/
theorem OverflowSpec.claims_iff (fs : FoldStmt L.R n) (high : Fin ℓ → F)
    (cols : Fin L.reads → Fin (2 ^ k) → F) (w : Fin (2 ^ (k' + c')) → F) :
    (∀ i, (L.claims fs high cols i).Holds w) ↔
      fs.claim.Holds (L.rejoin w high) ∧ ∀ i, C₀.enc (L.rejoin w high) (L.pos i) =
        L.R.foldList (L.dom (L.pos i)) fs.history (cols i) := by
  simp only [Fin.forall_fin_succ, claims, Fin.cons_zero, Fin.cons_succ, correct_iff]
  rfl

/-- The change of indices before the split commitment sends no message. -/
def overflowBuffer : OracleScript (FoldStmt L.R n) (wordSlot F ι k).bundle (FoldStmt L.R n)
    (wordSlot F ι k).bundle OracleProtocolSpec.done
    (Fin (2 ^ n) → F) (Fin (2 ^ (k' + c') + ℓ) → F) :=
  protocol
    input fs, oracles o, witness w
    output fs, oracles o, witness L.buffer w

/-- Query the old word and apply the clear high part to the claim and the read columns. -/
def overflowRead : OracleScript (FoldStmt L.R n × (Fin ℓ → F))
    ((wordSlot F ι k).bundle.sum (wordSlot F ι' k').bundle)
    (Fin (L.reads + 1) → LinearClaim F (k' + c')) (wordSlot F ι' k').bundle readSpec
    (Fin (2 ^ (k' + c')) → F) (Fin (2 ^ (k' + c')) → F) :=
  protocol
    input (fs, high), oracles o
    verifier runs cols := VerifierComp.ofFn L.reads fun i =>
      VerifierComp.query ((OracleMap.fst (wordSlot F ι k).bundle _).comp o) (L.pos i)
    output L.claims fs high cols, oracles (OracleMap.snd _ _).comp o

/-- The read stage returns exactly the corrected claims and keeps the low commitment. -/
theorem eval_overflowRead (fs : FoldStmt L.R n) (high : Fin ℓ → F)
    (f : (wordSlot F ι k).bundle.Data) (g : (wordSlot F ι' k').bundle.Data) :
    (overflowRead L (fs, high)).eval (f, g) ⟨⟩ = ([], L.claims fs high (f ∘ L.pos), g) := by
  simp only [overflowRead, withInputOracles, Choreo.eval, VerifierComp.eval_monadBind]
  rw [VerifierComp.eval_ofFn_of_checks_eq_nil _ _ _ fun _ => rfl]
  simp only [VerifierComp.eval_query, VerifierComp.eval_monadPure, List.nil_append]
  rfl

/-- The overflow level sends the high coefficients immediately after the low commitment. -/
abbrev overflowSpec : OracleProtocolSpec :=
  FreeM.append (foldLoopSpec L.R k) fun _ =>
  FreeM.append OracleProtocolSpec.done fun _ =>
  FreeM.append (commitOverflowSpec F ι' k' ℓ) fun _ =>
  FreeM.append readSpec fun _ => batchSeedSpec L.BatchChal

/-- The overflow level has uniform draws when its folding and batching challenges do. -/
instance overflowSpec.hasUniformChallenges [SampleableType L.R.PreChal]
    [SampleableType L.R.Chal] [SampleableType L.BatchChal] :
    HasUniformChallenges (overflowSpec L) :=
  @HasUniformChallenges.append _ _ inferInstance fun _ =>
  @HasUniformChallenges.append _ _ inferInstance fun _ =>
  @HasUniformChallenges.append _ _ inferInstance fun _ =>
  @HasUniformChallenges.append _ _ inferInstance fun _ => inferInstance

/-- Fold, commit the low part, reveal the high part and batch the corrected claims. -/
def overflowStep : OracleScript (LinearClaim F (k + n)) (wordSlot F ι k).bundle
    (LinearClaim F (k' + c')) (wordSlot F ι' k').bundle (overflowSpec L)
    (Fin (2 ^ (k + n)) → F) (Fin (2 ^ (k' + c')) → F) :=
  protocol
    input cl
    run fs ← fun cl => foldLoop L.R k ⟨cl, []⟩
    run fs ← overflowBuffer L
    run pair ← commitOverflow C' k' ℓ
    run cls ← overflowRead L
    run batchSeed L.batch

/-- Completeness requires headroom for the folds and support for the low message. -/
structure OverflowComplete (D D' : ℕ) : Prop where
  /-- The old code and field values agree with a complete product encoding. -/
  encoding : ∃ E : ProductEncoding F n ι,
    E.toEvaluableCode = C₀ ∧ ⇑E.dom = L.dom ∧ ∀ j, L.R.Complete E j
  /-- Each fold fits in the old buffer. -/
  headroom : D + k * L.R.growth ≤ 2 ^ n
  /-- The low rows meet the next stage's bound. -/
  rows : ∀ m : Fin (2 ^ n) → F,
    RowsSupportLT 0 (D + k * L.R.growth) (castMsg (Nat.zero_add _).symm m) →
      RowsSupportLT k' D' (lowPart (L.buffer m))

/-- Reindexing the prover's buffer preserves the statement and the oracle. -/
private theorem overflowBuffer_honest (fs : FoldStmt L.R n) (f : (wordSlot F ι k).bundle.Data)
    (m : Fin (2 ^ n) → F) :
    PerfectlyComplete (overflowBuffer L) {x | x = ((fs, f), m)}
      {x | x = ((fs, f), L.buffer m)} := by
  rintro ⟨s, o⟩ w h a ha
  cases h
  simp only [jointRun, overflowBuffer, withInputOracles, jointRunAux_proverUpdate,
    liftUnif_pure, pure_bind, jointRunAux_finish, mem_support_pure_iff] at ha
  subst a
  exact ⟨rfl, rfl⟩

/-- The honest read produces the corrected claims and preserves the low witness. -/
private theorem overflowRead_honest (fs : FoldStmt L.R n) (high : Fin ℓ → F)
    (f : (wordSlot F ι k).bundle.Data) (g : (wordSlot F ι' k').bundle.Data)
    (w : Fin (2 ^ (k' + c')) → F) :
    PerfectlyComplete (overflowRead L) {x | x = (((fs, high), (f, g)), w)}
      {x | x = ((L.claims fs high (f ∘ L.pos), g), w)} := by
  rintro ⟨⟨s, h⟩, ⟨a, b⟩⟩ v hx obs ha
  cases hx
  have he := eval_overflowRead L fs high f g
  simp only [overflowRead, withInputOracles, Choreo.eval, Prod.mk.injEq] at he
  simp only [jointRun, overflowRead, withInputOracles, jointRunAux_finish,
    mem_support_pure_iff] at ha
  subst obs
  rw [he.1, he.2.1]
  exact ⟨rfl, rfl⟩

/-- The honest low commitment satisfies the batch of all corrected claims. -/
theorem overflowStep_perfectlyComplete {D D' : ℕ} (h : OverflowComplete L D D') :
    PerfectlyComplete (overflowStep L) (honestRel C₀ k D) (honestRel C' k' D') := by
  obtain ⟨E, hE, hdom, hcomp⟩ := h.encoding
  rintro ⟨cl, o⟩ m ⟨hc, hr, ho⟩
  refine completeAfter (foldLoop_consistent_perfectlyComplete (B := (wordSlot F ι k).bundle)
    L.R E hcomp k D h.headroom id (fun _ => True)) (x := ⟨cl, []⟩)
    ⟨hc, hr, rfl, by rw [hE]; exact ho, trivial⟩ ?_
  rintro fs f w ⟨hcl, hw, -, hf, -⟩
  rw [hE, hdom] at hf
  refine completeAfter (overflowBuffer_honest L fs f w) rfl ?_
  rintro s a v he
  cases he
  refine completeAfter (commitOverflow_perfectlyComplete (B := (wordSlot F ι k).bundle)
    C' k' ℓ (fun x d v => x = fs ∧ d = f ∧ v = L.buffer w)) ⟨rfl, rfl, rfl⟩ ?_
  rintro ⟨s, high⟩ ⟨a, g⟩ v ⟨buf, ⟨hs, ha, hb⟩, hg, hh, hv⟩
  dsimp only at hs ha hb hg hh hv
  subst s a buf high v
  refine completeAfter (overflowRead_honest L fs (highPart (L.buffer w)) f g
    (lowPart (L.buffer w))) rfl ?_
  rintro cls d v he
  cases he
  refine batchSeed_perfectlyComplete (n := k' + c') (O := (wordSlot F ι' k').bundle) L.batch
    (fun o m => RowsSupportLT k' D' m ∧ o = C'.interleavedWord k' m)
    (L.claims fs (highPart (L.buffer w)) (f ∘ L.pos), g) (lowPart (L.buffer w))
    ⟨?_, h.rows _ hw, hg⟩
  rw [OverflowSpec.claims_iff, OverflowSpec.rejoin_buffer]
  exact ⟨hcl, fun i => (hf (L.pos i)).symm⟩

end Overflow

end Whir
