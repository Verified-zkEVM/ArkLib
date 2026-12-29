/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import ArkLib.ProofSystem.Whir.Stage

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

The ordinary transition reschedules [ACFY24], Construction 5.1, in three ways. Construction 5.1
draws the positions and the batching seed in one challenge, and the level draws them as two
challenges. Construction 5.1 reads the old word in the decision phase, after all public moves,
and the level reads it between the two draws. With `ReplyMode.announce`, the prover's reply also
comes between the two draws. For the ACFY24 parameters, `ACFY24.deferredWhir_decision`
(`Instances/ACFY24Reschedule.lean`) proves that the two orders make the same decision and give
the same outputs. For every ordinary level, `levelStepDeferredRead_eval` and
`levelStepDeferredRead_decision` (`Protocol/Reschedule.lean`) prove the same for the level with
the batching seed drawn before the reads. No lemma covers `overflowStep` or `closeStage` yet.

In list mode the level passes the full list to `batchSeedOfList`, which checks its length before
drawing the seed. In count mode the position draw determines the arity. The transcript contains
one common seed.
For a family of different seed spaces, the verifier projects that seed into the space at the
actual count. The standalone `batchSeedFor` maps the list to `batchSeed` at that count.
Its transcript contains only the projected seed.
No instance uses count mode yet: the ACFY24 and binary-affine instances batch with `ofList` or
`exact`.

## Main definitions

* `Whir.OodMode`, `Whir.ReplyMode`, `Whir.BatchMode`: the modes of the configurable stages.
* `Whir.LevelSpec`: the parameters of one level.
* `Whir.BatchMode.Fits` states the arity check for the selected schedule.
* `Whir.oodStage`, `Whir.replyStage`, `Whir.batchStage`: the stages that dispatch on a mode.
* `Whir.levelSpec`, `Whir.levelStep`: the protocol spec and the script of one level.
* `Whir.LevelComplete`: the hypotheses of perfect completeness of a level.
* `Whir.LevelSpec.withFamily`, `Whir.BatchMode.count`: fixed and runtime claim counts.
* `Whir.BatchSchedule.project`: schedules driven by projections of a common seed.

## Main statements

* `Whir.oodStage_perfectlyComplete` and `Whir.replyStage_perfectlyComplete` transport the
  sample and reply guarantees to the read statement.
* `Whir.batchStage_perfectlyComplete`: batching preserves the honest relation on the new word.
* `Whir.levelStep_perfectlyComplete`: perfect completeness of a level.
* `Whir.batchStage_exact_family`: agreement with the unpadded family.
* `Whir.batchStage_count_project`: agreement with `batchSeedFor` on the projected seed.
* `Whir.BatchSchedule.IsZeroEvading.project`: transfer under a uniform projection.

## References

* [Arnon, G., Chiesa, A., Fenzi, G., and Yogev, E., *WHIR: Reed–Solomon Proximity Testing
    with Super-Fast Verification*][ACFY24]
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
inductive BatchMode (F : Type) [Field F] (C : Type) : Type
  /-- Reject lists longer than `t` and pad shorter lists with zero claims. -/
  | ofList {t : ℕ} (B : BatchSchedule F C t)
  /-- Require exactly `t` claims. -/
  | exact {t : ℕ} (B : BatchSchedule F C t)
  /-- Use the schedule at the actual count, with a common challenge type across counts. -/
  | count (schedules : ∀ t, BatchSchedule F C t)

/-- The schedule accepts `count` claims, with padding only in list mode. -/
def BatchMode.Fits {F C : Type} [Field F] (mode : BatchMode F C) (count : ℕ) : Prop :=
  match mode with
  | .ofList (t := t) _ => count ≤ t
  | .exact (t := t) _ => count = t
  | .count _ => True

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
  /-- A fixed schedule with its arity check, or a family indexed by the claim count. -/
  batchMode : BatchMode F BatchChal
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
the new word as oracles. List mode passes all claims to `batchSeedOfList` for the arity check
and zero padding. Exact mode checks equality with the schedule's arity. Count mode selects a
schedule at the actual count. In all three modes `batchSeed` combines the resulting family and
the output keeps only the new word. -/
def batchStage {Bo Bn : OracleBundle} {R : FoldingRound F ι c} {C : Type} :
    BatchMode F C → Choreo.OracleScript (ReadStmt R) (Bo.sum Bn) (LinearClaim F c) Bn
      (batchStageSpec C) (Fin (2 ^ c) → F) (Fin (2 ^ c) → F)
  | .ofList B =>
    protocol
      input rs
      run cl, oracles o ← fun rs => batchSeedOfList B rs.claims
      output cl, oracles (OracleMap.snd Bo Bn).comp o
  | .exact (t := t) B =>
    protocol
      input rs
      verifier checks "batch arity" : rs.claims.length = t
      run cl, oracles o ← fun rs => batchSeed B fun i => LinearClaim.nth rs.claims i
      output cl, oracles (OracleMap.snd Bo Bn).comp o
  | .count schedules =>
    protocol
      input rs
      run cl, oracles o ← fun rs => batchSeed (schedules rs.claims.length) rs.claims.get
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
    run batchStage L.batchMode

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
most the arity in mode `ofList` and exactly the arity in mode `exact`. Mode `count` adapts to
any number of claims. -/
def LevelSpec.ArityFits (L : LevelSpec F k k' C₀ C') : Prop :=
  ∀ ch, L.batchMode.Fits (L.claimCount ch)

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

omit [DecidableEq F] in
/-- The initial read statement contains the folded claim and all the true sample claims. -/
theorem oodStage_perfectlyComplete {B : OracleBundle} {n : ℕ} {R : FoldingRound F ι n}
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
  case' block s =>
    refine PerfectlyComplete.bind_at (oodBlock_perfectlyComplete (B := B) P s idx
      (fun cls d v => cls = [fs.claim] ∧ d = o ∧ v = m)) (x := [fs.claim])
      ⟨hcls, rfl, rfl, rfl⟩ ?_
  case' seq s =>
    refine PerfectlyComplete.bind_at (oodSeq_perfectlyComplete (B := B) P s idx
      (fun cls d v => cls = [fs.claim] ∧ d = o ∧ v = m)) (x := [fs.claim])
      ⟨hcls, rfl, rfl, rfl⟩ ?_
  all_goals
    rintro cls d v ⟨hhold, _, ⟨rfl, rfl, rfl⟩, -, hlen⟩ a ha
    simp only [jointRun, withInputOracles, jointRunAux_finish, mem_support_pure_iff] at ha
    subst a
    exact ⟨rfl, hhold, hlen, rfl, rfl, rfl⟩

omit [DecidableEq F] in
/-- Replies preserve the pending claims and describe the encoded symbols at the positions. -/
theorem replyStage_perfectlyComplete {B : OracleBundle} {n : ℕ} {R : FoldingRound F ι n}
    (C : EvaluableCode F n ι) (mode : ReplyMode) (st : ReadStmt R) (pos : List ι)
    (o : B.Data) (m : Fin (2 ^ n) → F) :
    PerfectlyComplete (replyStage (B := B) (R := R) C mode) {x | x = (((st, pos), o), m)}
      {x | x.1.1.claims = st.claims ∧ x.1.1.positions = pos ∧ x.1.1.history = st.history ∧
        (∀ syms, x.1.1.expected = some syms → syms = x.1.1.positions.map (C.enc m)) ∧
        x.1.2 = o ∧ x.2 = m} := by
  cases mode <;> simp only [replyStageSpec, replyStage] <;>
    rintro ⟨⟨st', p⟩, d⟩ w he <;> cases he
  case none =>
    intro a ha
    simp only [jointRun, withInputOracles, jointRunAux_finish, mem_support_pure_iff] at ha
    subst a
    exact ⟨rfl, rfl, rfl, rfl, by simp, rfl, rfl⟩
  case announce =>
    refine PerfectlyComplete.bind_at (reply_perfectlyComplete (B := B) C
      (fun ps d v => ps = pos ∧ d = o ∧ v = m)) (x := pos) ⟨rfl, rfl, rfl⟩ ?_
    rintro ⟨ps, syms⟩ d v ⟨⟨rfl, rfl, rfl⟩, hsyms⟩ a ha
    simp only [jointRun, withInputOracles, jointRunAux_finish, mem_support_pure_iff] at ha
    subst a
    exact ⟨rfl, rfl, rfl, rfl, fun _ h => (Option.some.inj h).symm.trans hsyms, rfl, rfl⟩

omit [DecidableEq F] in
/-- If the count fits the schedule and every claim holds, batching preserves the honest
relation for the new word. The honest relation does not refer to the old oracle. -/
theorem batchStage_perfectlyComplete {Bo : OracleBundle} {Ch : Type}
    {R : FoldingRound F ι (k' + c')} (C' : EvaluableCode F c' ι') (D' : ℕ)
    (mode : BatchMode F Ch) :
    PerfectlyComplete (batchStage (Bo := Bo) (Bn := (wordSlot F ι' k').bundle) (R := R) mode)
      {x | AllHold x.1.1.claims x.2 ∧ mode.Fits x.1.1.claims.length ∧
        RowsSupportLT k' D' x.2 ∧ x.1.2.2 = C'.interleavedWord k' x.2}
      (honestRel C' k' D') := by
  rintro ⟨ss, o⟩ w ⟨hcls, ha, hw, hg⟩
  cases mode with
  | count schedules =>
    intro a ha'
    simp only [jointRun, batchStage, batchSeed, Choreo.bind, bindPath, jointRunAux_challenge,
      jointRunAux_verifierRun, jointRunAux_mapBundle, jointRunAux_finish, withInputOracles,
      pure_bind, simulateQ_pure, mem_support_bind_iff, mem_support_pure_iff] at ha'
    obtain ⟨ρ, -, rfl⟩ := ha'
    exact ⟨rfl, LinearClaim.holds_combine _ _ _ (fun i => hcls _ (List.get_mem _ i)), hw, hg⟩
  | ofList B =>
    simp only [batchStage, jointRun]
    refine PerfectlyComplete.bind_at (p₂ := OracleProtocolSpec.done) (relOut := honestRel C' k' D')
      (batchSeedOfList_perfectlyComplete (n := k' + c')
        (O := Bo.sum (wordSlot F ι' k').bundle) B
        (fun _ d v => RowsSupportLT k' D' v ∧ d.2 = C'.interleavedWord k' v))
      (x := ss.claims) ⟨ha, hcls, hw, hg⟩ ?_
    rintro cl d v ⟨hc, _, hs, he⟩ obs hobs
    simp only [jointRun, withInputOracles, jointRunAux_finish, mem_support_pure_iff] at hobs
    subst obs
    exact ⟨rfl, hc, hs, he⟩
  | exact B =>
    intro a ha'
    simp only [BatchMode.Fits] at ha
    simp only [jointRun, batchStage, jointRunAux_check, decide_eq_true ha, batchSeed,
      Choreo.bind, bindPath, jointRunAux_challenge, jointRunAux_verifierRun,
      jointRunAux_mapBundle, jointRunAux_finish, withInputOracles, pure_bind, simulateQ_pure,
      mem_support_bind_iff, mem_support_pure_iff] at ha'
    obtain ⟨ρ, -, rfl⟩ := ha'
    exact ⟨rfl, AllHold.combine_nth hcls (B.coeffs ρ), hw, hg⟩

/-- **Perfect completeness of a level.** Under `LevelComplete`, an honest prover whose message
satisfies the claim and is committed under the old code ends with a message that satisfies the
batched claim and is committed under the new code. -/
theorem levelStep_perfectlyComplete (L : LevelSpec F k k' C₀ C') {D D' : ℕ}
    (h : LevelComplete L D D') :
    Choreo.PerfectlyComplete (levelStep L) (honestRel C₀ k D) (honestRel C' k' D') := by
  obtain ⟨E, hE, hdom, hcomp⟩ := h.encoding
  rintro ⟨cl, o⟩ m ⟨hc, hr, ho⟩
  refine PerfectlyComplete.bind_at
      (foldLoop_consistent_perfectlyComplete (B := (wordSlot F ι k).bundle)
    L.R E hcomp k D h.headroom id (fun _ _ _ => True)) (x := ⟨cl, []⟩)
    ⟨hc, hr, rfl, by rw [hE]; exact ho, trivial⟩ ?_
  rintro fs f w ⟨hcl, hw, hlen₀, hf, -⟩
  rw [hE, hdom] at hf
  refine PerfectlyComplete.bind_at (commit_perfectlyComplete (B := (wordSlot F ι k).bundle) C' k'
    (fun x d v => x = fs ∧ d = f ∧ v = w)) ⟨rfl, rfl, rfl⟩ ?_
  rintro fs' ⟨f', g⟩ w' ⟨⟨rfl, rfl, rfl⟩, hg⟩
  refine PerfectlyComplete.bind_at (oodStage_perfectlyComplete (B := (wordSlot F ι k).bundle.sum
    (wordSlot F ι' k').bundle) L.ood L.oodIdx L.oodMode fs' (f', g) w') ⟨rfl, hcl⟩ ?_
  rintro st d v ⟨hhold, hlen, hhist, hd, hv⟩
  dsimp only at hd hv hhold hlen hhist hg
  subst d v
  refine PerfectlyComplete.bind_at (positions_perfectlyComplete (B := (wordSlot F ι k).bundle.sum
    (wordSlot F ι' k').bundle) L.order (fun x d v => x = st ∧ d = (f', g) ∧ v = w'))
    ⟨rfl, rfl, rfl⟩ ?_
  rintro ⟨st', pos⟩ d v ⟨⟨hst, hd, hv⟩, ch, hpos⟩
  dsimp only at hst hd hv hpos
  subst st' d v pos
  refine PerfectlyComplete.bind_at (replyStage_perfectlyComplete (B := (wordSlot F ι k).bundle.sum
    (wordSlot F ι' k').bundle) C₀ L.replyMode st (L.order.order ch) (f', g) w') rfl ?_
  rintro rs d v ⟨heq, hpos, hh, hann, hd, hv⟩
  dsimp only at hd hv heq hpos hh hann
  subst d v
  refine PerfectlyComplete.bind_at (readColumns_perfectlyComplete L.R L.dom C₀ k
    (OracleMap.fst _ _) (fun st d v => st = rs ∧ d = (f', g) ∧ v = w'))
    ⟨⟨by rw [hh, hhist]; exact hlen₀, by rw [hh, hhist]; exact hf, by rw [heq]; exact hhold,
      hann⟩, rfl, rfl, rfl⟩ ?_
  rintro ss d v ⟨hcls, _, ⟨rfl, hd, hv⟩, hcount, -⟩
  dsimp only at hcount hcls hd hv
  subst d v
  rw [heq, hpos, hlen] at hcount
  have ha := h.arity ch
  change ss.claims.length = L.claimCount ch at hcount
  rw [← hcount] at ha
  exact batchStage_perfectlyComplete (Bo := (wordSlot F ι k).bundle) (R := L.R)
    C' D' L.batchMode (ss, (f', g)) w' ⟨hcls, ha, h.rows _ hw, hg⟩

end Completeness

/-! ## Schedule families -/

section Family

variable {F : Type} [Field F] {ι ι' : Type} {k k' c' : ℕ}
  {C₀ : EvaluableCode F (k' + c') ι} {C' : EvaluableCode F c' ι'} {Ch : ℕ → Type}

/-- Specialize a schedule family at the certified count, without padding the challenge. -/
abbrev LevelSpec.withFamily (L : LevelSpec F k k' C₀ C') (B : ∀ t, BatchSchedule F (Ch t) t)
    (t : ℕ) [Fintype (Ch t)] (h : ∀ ch, L.claimCount ch = t) :
    { L' : LevelSpec F k k' C₀ C' // L'.ArityFits } :=
  ⟨{ L with
      BatchChal := Ch t, batchMode := .exact (B t),
      fintypeBatchChal := inferInstance }, h⟩

/-- With the certified count, exact batching checks the arity and returns the same claim as
`batchSeedFor` on the same seed. The verifier keeps just the new oracle. -/
theorem batchStage_exact_family {Bo Bn : OracleBundle} {n : ℕ} {R : FoldingRound F ι n}
    (B : ∀ t, BatchSchedule F (Ch t) t) (st : ReadStmt R) (o : (Bo.sum Bn).Data)
    (t : ℕ) (h : st.claims.length = t) (seed : Ch st.claims.length) :
    ((batchStage (Bo := Bo) (Bn := Bn) (.exact (B t)) st).eval o
      ⟨h ▸ seed, ⟨⟩⟩) = ([⟨"batch arity", true⟩],
        ((batchSeedFor (O := Bn) (W := Unit) B st.claims ()).eval o.2 ⟨seed, ⟨⟩⟩).2) := by
  subst t
  rw [eval_batchSeedFor]
  have hn : (fun i : Fin st.claims.length => LinearClaim.nth st.claims i) = st.claims.get :=
    funext fun i => List.getD_eq_getElem _ _ i.isLt
  change ([VerifierCheck.mk "batch arity" (decide (st.claims.length = st.claims.length))],
    LinearClaim.combine ((B _).coeffs seed) (fun i => LinearClaim.nth st.claims i), o.2) = _
  rw [decide_eq_true rfl, hn]

namespace BatchSchedule

variable {C D : Type} {t : ℕ}

/-- Project a common seed to the schedule's seed space. Each target seed has `d` preimages
under a uniform projection, so the evasion count bound scales by `d`. -/
def project (B : BatchSchedule F C t) (π : D → C) (d : ℕ) : BatchSchedule F D t where
  coeffs x := B.coeffs (π x)
  Reachable := B.Reachable
  evasionBound := B.evasionBound * d

/-- Every event in the target seed space has exactly `d` times as many seeds upstairs. -/
def UniformProjection [Fintype C] [Fintype D] (π : D → C) (d : ℕ) : Prop :=
  ∀ p : C → Prop, ∀ [DecidablePred p],
    (Finset.univ.filter fun x => p (π x)).card = (Finset.univ.filter p).card * d

/-- A uniform projection preserves zero evasion, counting all lifts of every bad seed. -/
theorem IsZeroEvading.project [DecidableEq F] [Fintype C] [Fintype D]
    {B : BatchSchedule F C t} (h : B.IsZeroEvading) {π : D → C} {d : ℕ}
    (hp : UniformProjection π d) : (B.project π d).IsZeroEvading where
  zero_evasion v hv hn :=
    (hp (fun x => B.combine x v = 0)).le.trans (Nat.mul_le_mul_right d (h.zero_evasion v hv hn))

/-- The projected schedule has the same evasion probability bound as the original. -/
theorem UniformProjection.evasionProbBound_project [Fintype C] [Fintype D]
    {π : D → C} {d : ℕ} (hp : UniformProjection π d) (hd : 0 < d)
    (B : BatchSchedule F C t) :
    (B.project π d).evasionProbBound = B.evasionProbBound := by
  have hcard : Fintype.card D = Fintype.card C * d := by
    simpa using hp (fun _ => True)
  simp only [evasionProbBound, project, hcard, Nat.cast_mul]
  exact mul_div_mul_right _ _ (by positivity : (d : ℚ) ≠ 0)

/-- A bijection of seed spaces reindexes the schedule without changing its seed count. -/
def reseed (B : BatchSchedule F C t) (e : D ≃ C) : BatchSchedule F D t :=
  B.project e 1

/-- Each seed has one preimage under a bijection. -/
theorem uniformProjection_equiv [Fintype C] [Fintype D] (e : D ≃ C) :
    UniformProjection e 1 := by
  intro p inst
  rw [Nat.mul_one]
  exact Finset.card_equiv e fun x => by simp

/-- Reindexing by a bijection preserves zero evasion. -/
theorem IsZeroEvading.reseed [DecidableEq F] [Fintype C] [Fintype D]
    {B : BatchSchedule F C t} (h : B.IsZeroEvading) (e : D ≃ C) :
    (B.reseed e).IsZeroEvading :=
  h.project (uniformProjection_equiv e)

end BatchSchedule

/-- The level records the common seed `ρ`. At a prefix with `m` claims the standalone script
records `π m ρ`. Both verifiers return the same checks, claim and new oracle. -/
theorem batchStage_count_project {Bo Bn : OracleBundle} {n : ℕ} {R : FoldingRound F ι n}
    {C : Type} (B : ∀ t, BatchSchedule F (Ch t) t)
    (π : ∀ t, C → Ch t) (d : ℕ → ℕ) (st : ReadStmt R) (o : (Bo.sum Bn).Data) (ρ : C) :
    ((batchStage (Bo := Bo) (Bn := Bn)
      (.count fun t => (B t).project (π t) (d t)) st).eval o ⟨ρ, ⟨⟩⟩) =
      ((batchSeedFor (O := Bn) (W := Unit) B st.claims ()).eval o.2
        ⟨π st.claims.length ρ, ⟨⟩⟩) := by
  rw [eval_batchSeedFor]
  rfl

end Family

/-- The bundle contains both words. The verifier queries only the old word through
`OracleMap.fst` and retains the new word for the next stage. -/
abbrev readOracles (F ι ι' : Type) (k k' : ℕ) : OracleBundle :=
  (wordSlot F ι k).bundle.sum (wordSlot F ι' k').bundle

end Whir
