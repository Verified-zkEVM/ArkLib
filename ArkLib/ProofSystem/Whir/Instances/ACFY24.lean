/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao, Julian Sutherland, František Silváši, Dom Henderson
-/
module

public import ArkLib.Data.CodingTheory.ReedSolomon.ListDecodability.InterleavedJohnson
public import ArkLib.ProofSystem.Whir.Instances.FiberChart
public import ArkLib.ProofSystem.Whir.Protocol
public import ArkLib.ProofSystem.Whir.FoldingRound.Scalar

/-!
# The WHIR protocol of [ACFY24]

This file instantiates the generic WHIR protocol (`Whir.whir`) with the parameters of [ACFY24],
Construction 5.1. The generic verifier queries interleaved columns. The implementation
`smoothVerify` answers these queries from the smooth input and subsequent smooth commitments
through the fiber chart. On a smooth domain `D` of size `2 ^ (k + n)`,
the chart sends a Reed–Solomon codeword with `k` row bits and `c` code bits to the interleaved
word of the `powMultilinear` code on the folded domain `D ^ (2 ^ k)`.

Each level of the protocol

* folds the `k` row bits with the scalar folding round (`FoldingRound.scalar`),
* commits to the folded message on the next smooth domain `D'`, which is separate from `D`,
* draws `s` out-of-domain points together and asks for the values of the folded message there
  (`OutOfDomainSample.powMultilinear` on `D'`),
* draws `t` independent positions of the folded domain and reads the columns of the old word there,
* and batches the `1 + s + t` claims with the powers of one field element
  (`BatchSchedule.power`), with exactly that many claims.

The closing stage folds the last `k` row bits, receives the final message, reads `t` positions
and checks every read claim directly.

## Rescheduling

In [ACFY24], Construction 5.1, interaction step 2(d), the verifier draws the positions and
batching seed together. It reads the old word in decision step 2(b), after the final randomness.
The generic `levelStep` reads the old word between the position draw and the seed draw.
`ArkLib.ProofSystem.Whir.Instances.ACFY24Reschedule` relates the two schedules.

## Main definitions

* `Whir.ACFY24.acfy24LevelSpec` and `Whir.ACFY24.acfy24CloseSpec`: one level and the closing stage.
* `Whir.ACFY24.ACFY24Params`: the telescope of smooth domains with the out-of-domain samples, the
  positions, the thresholds and the list bounds of every word.
* `Whir.ACFY24.acfy24WhirSpec` and `Whir.ACFY24.acfy24Whir`: the parameters of the generic
  protocol and the protocol itself.
* `Whir.ACFY24.acfy24LevelBounds`, `Whir.ACFY24.acfy24CloseBounds` and
  `Whir.ACFY24.acfy24WhirBounds` give the computable parameters of the extractor.
* `Whir.ACFY24.acfy24WhirErrors` gives the scalar agreement and sampling errors for each stage.
* `Whir.ACFY24.acfy24KnowledgeStateFunction` decodes the rows from agreeing columns.
* `Whir.ACFY24.acfy24ErrorSum`: the closed form of the sum of the round-by-round errors.
* `Whir.ACFY24.ListBoundCert` certifies a list bound by Johnson or unique decoding.
* `Whir.ACFY24.ACFY24Params.Secure` requires a certificate for each word and a list bound of at
  most one after each level without out-of-domain samples.
* `Whir.ACFY24.smoothPathMap` routes queries to the smooth word for each commitment.
* `Whir.ACFY24.smoothVerify` runs the verifier over these smooth words.

## Main statements

* `Whir.ACFY24.simulate_smoothVerify` identifies its decision with the interleaved decision.
* `Whir.ACFY24.acfy24_perfectlyComplete`: perfect completeness.
* `Whir.ACFY24.acfy24_perfectlyComplete_constrained`: perfect completeness on the chart of a word
  of the constrained Reed–Solomon code ([ACFY24], Definition 4.5).
* `Whir.ACFY24.candidates_le_one` bounds the number of candidates in the unique decoding range.
* `Whir.ACFY24.acfy24WhirSecurity`: the hypotheses of the generic security theorem hold under
  `ACFY24Params.Secure`.
* `Whir.ACFY24.acfy24_rbrKnowledgeSoundness`: round-by-round knowledge soundness
  ([ACFY24], Theorem 5.2). The errors sum to at most `acfy24ErrorSum` along every path
  (`Whir.ACFY24.acfy24_rbrError_sum_le`).
* `Whir.ACFY24.acfy24_rbrKnowledgeSoundness_smooth`: the same statement with the input relation
  read through the chart as membership in the constrained Reed–Solomon code.
* `Whir.ACFY24.acfy24_whirExtract_eq` identifies the state function's output with `whirExtract`.
* `Whir.ACFY24.acfy24_fiatShamir_knowledgeSoundness` bounds the error after Fiat–Shamir.
* `Whir.ACFY24.acfy24_nonAdaptiveKnowledgeSoundnessWithResources`,
  `Whir.ACFY24.acfy24_srKnowledgeSoundnessWithResources` and
  `Whir.ACFY24.acfy24_fiatShamir_knowledgeSoundnessWithResources` give polynomial bounds on
  the arithmetic cost of extraction in the classical, state-restoration and Fiat–Shamir games.

## References

* [Arnon, G., Chiesa, A., Fenzi, G., and Yogev, E., *WHIR: Reed–Solomon Proximity Testing
    with Super-Fast Verification*][ACFY24]
-/

@[expose] public section

namespace Whir

namespace ACFY24

open Domain FiberChart Interactive Interactive.Choreo Interaction OracleComp PFunctor CompPoly
open scoped ENNReal

/-! ## Challenge types of the scalar folding round -/

section Sampleable

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

/-- At the scalar pre-challenge node the verifier always draws the unique element of `PUnit`. -/
instance scalar_sampleablePreChal (ι : Type) [Fintype ι] (c : ℕ) :
    SampleableType (FoldingRound.scalar F ι c).PreChal :=
  inferInstanceAs (SampleableType PUnit.{1})

/-- The scalar folding round draws a uniform field element. -/
instance scalar_sampleableChal [SampleableType F] (ι : Type) [Fintype ι] (c : ℕ) :
    SampleableType (FoldingRound.scalar F ι c).Chal :=
  inferInstanceAs (SampleableType F)

end Sampleable

/-! ## One level and the closing stage -/

section Specs

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

/-- **The positions of `t` independent draws**, read in the order of the draws. -/
def iidOrder (ι : Type) [Fintype ι] (t : ℕ) : PositionOrder (PositionSampler.iid ι t) :=
  ⟨fun ch => List.ofFn ch, fun _ => rfl⟩

/-- **One level.** The old word lives on the smooth domain `D` of size `2 ^ (k + n)`,
with `k` row bits and the code of `k' + c'` bits on the folded domain. The level folds the `k` row
bits with the scalar round, commits to the folded message on the smooth domain `D'`, draws `s`
out-of-domain points of the `powMultilinear` code on `D'` together, draws `t` independent
positions, and batches the `1 + s + t` claims with the powers of one field element. -/
abbrev acfy24LevelSpec {k k' c' n n' : ℕ} (D : SmoothCosetFftDomain (k + n) F)
    (D' : SmoothCosetFftDomain (k' + n') F) (s t : ℕ) :
    LevelSpec F k k' (foldedCode D (k' + c')) (foldedCode D' c') where
  R := FoldingRound.scalar F (Fin (2 ^ n)) (k' + c')
  dom y := foldedDomain D y
  OodChal := F
  OodIdx := Unit
  ood := OutOfDomainSample.powMultilinear (D' : Fin (2 ^ (k' + n')) ↪ F) (k' + c')
  oodIdx := [()]
  oodMode := .block s
  PosChal := Fin t → Fin (2 ^ n)
  sampler := PositionSampler.iid (Fin (2 ^ n)) t
  order := iidOrder (Fin (2 ^ n)) t
  replyMode := .none
  BatchChal := F
  arity := 1 + s + t
  batch := BatchSchedule.power F (1 + s + t)
  batchMode := .exact

/-- **The closing stage.** The last word lives on the smooth domain `D` of size
`2 ^ (k + n)`, with `k` row bits and the code of `c` bits on the folded domain. The stage folds the
`k` row bits with the scalar round, receives the final message, reads `t` independent positions,
checks every read claim directly, and checks the folded claim on the final message. -/
abbrev acfy24CloseSpec {k c n : ℕ} (D : SmoothCosetFftDomain (k + n) F) (t : ℕ) :
    CloseSpec F k (foldedCode D c) where
  p := c
  R := FoldingRound.scalar F (Fin (2 ^ n)) c
  work := foldedCode D c
  dom y := foldedDomain D y
  PosChal := Fin t → Fin (2 ^ n)
  sampler := PositionSampler.iid (Fin (2 ^ n)) t
  order := iidOrder (Fin (2 ^ n)) t
  checkMode := .direct
  CheckChal := F
  checkArity := t
  checkBatch := BatchSchedule.power F t
  tailMode := .none
  terminalMode := .direct

end Specs

/-! ## The parameters -/

section Params

variable {F : Type} [Field F]

/-- The parameters of a level besides its domains. -/
structure ACFY24LevelParams : Type where
  /-- The number `s` of out-of-domain points. -/
  ood : ℕ
  /-- The number `t` of positions read. -/
  queries : ℕ
  /-- The agreement threshold `A` of the old word, in positions of the folded domain. -/
  thr : ℕ
  /-- The bound `L` on the candidate lists of the old word at the threshold `A`. -/
  list : ℕ

/-- WHIR starts from a word with `k` row bits and `c` code bits on a smooth domain of size
`2 ^ (k + n)`. The constructor `close D t A L` ends with the closing stage on the
domain `D`, with `t` positions, the threshold `A` and the list bound `L`. The constructor
`level D p rest` runs one level from the domain `D` with the parameters `p`, and then `rest` from
the next smooth domain. -/
inductive ACFY24Params (F : Type) [Field F] : (k c n : ℕ) → Type
  /-- The closing stage on the smooth domain `D`. -/
  | close {k c n : ℕ} (D : SmoothCosetFftDomain (k + n) F) (queries thr list : ℕ) :
      ACFY24Params F k c n
  /-- One level from the smooth domain `D`, then the parameters `rest` of the next word. -/
  | level {k k' c' n n' : ℕ} (D : SmoothCosetFftDomain (k + n) F) (p : ACFY24LevelParams)
      (rest : ACFY24Params F k' c' n') : ACFY24Params F k (k' + c') n

namespace ACFY24Params

/-- The smooth domain of the first word. -/
def domain : {k c n : ℕ} → ACFY24Params F k c n → SmoothCosetFftDomain (k + n) F
  | _, _, _, .close D _ _ _ => D
  | _, _, _, .level D _ _ => D

/-- The agreement threshold of the first word. -/
def thr : {k c n : ℕ} → ACFY24Params F k c n → ℕ
  | _, _, _, .close _ _ A _ => A
  | _, _, _, .level _ p _ => p.thr

/-- The list bound of the first word. -/
def list : {k c n : ℕ} → ACFY24Params F k c n → ℕ
  | _, _, _, .close _ _ _ L => L
  | _, _, _, .level _ p _ => p.list

end ACFY24Params

/-- **The Johnson certificate of a word** with `c` code bits on a folded domain of size `2 ^ n`:
`c` is positive, and some `η > 0` puts the threshold `A` at least `(√ρ + η) 2 ^ n` and the list
bound `L` at least `1 / (2 η √ρ)`, where `ρ = (2 ^ c - 1) / 2 ^ n`. The Johnson bound then bounds
every candidate list at the threshold `A` by `L`
(`ReedSolomon.card_interleavedAgreementList_code_le_johnson`). -/
def JohnsonFits (n c A L : ℕ) : Prop :=
  0 < c ∧ ∃ η : ℝ, 0 < η ∧
    (√(((2 ^ c - 1 : ℕ) : ℝ) / 2 ^ n) + η) * 2 ^ n ≤ A ∧
    1 / (2 * η * √(((2 ^ c - 1 : ℕ) : ℝ) / 2 ^ n)) ≤ L

/-- A certificate that every word has at most `L` candidates at agreement threshold `A` when
the code has `c` bits and the folded domain has `2 ^ n` points, with `c ≤ n`. -/
inductive ListBoundCert (n c A L : ℕ) : Prop where
  /-- The threshold and list bound meet the Johnson bound. -/
  | johnson (h : JohnsonFits n c A L)
  /-- Any two candidates agree on more points than the degree bound. -/
  | unique (h : 2 ^ n + (2 ^ c - 1) < 2 * A) (hL : 1 ≤ L)

/-- When the code fits the folded domain, either certificate sets the agreement threshold
at or above the number of columns needed to recover every row in a scalar fold. -/
theorem ListBoundCert.threshold {n c A L : ℕ} (h : ListBoundCert n c A L) (hc : c ≤ n) :
    2 ^ c ≤ A := by
  have hsize : 2 ^ c ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) hc
  rcases h with hJ | ⟨hA, _⟩
  · obtain ⟨_, η, hη, hA, _⟩ := hJ
    have hN : (0 : ℝ) < 2 ^ n := by positivity
    have hρ : ((2 ^ c - 1 : ℕ) : ℝ) / 2 ^ n ≤ 1 := by
      rw [div_le_iff₀ hN, one_mul]
      exact_mod_cast (Nat.sub_le (2 ^ c) 1).trans hsize
    have hd : 2 ^ c - 1 < A := by
      apply Nat.cast_lt (α := ℝ) |>.mp
      apply lt_of_lt_of_le _ hA
      rw [← div_lt_iff₀ hN]
      exact (Real.le_sqrt_self_iff.mpr hρ).trans_lt (lt_add_of_pos_right _ hη)
    omega
  · omega

/-- Each code fits its folded domain and has a certified list bound. A level with no
out-of-domain points requires a list bound of at most one for the next word. -/
def ACFY24Params.Secure : {k c n : ℕ} → ACFY24Params F k c n → Prop
  | _, c, n, .close _ _ A L => c ≤ n ∧ ListBoundCert n c A L
  | _, _, _, @ACFY24Params.level _ _ _ k' c' n _ _ p rest =>
    k' + c' ≤ n ∧ ListBoundCert n (k' + c') p.thr p.list ∧ (p.ood = 0 → rest.list ≤ 1) ∧
      rest.Secure

/-- Under the hypotheses of soundness, the first word has at most as many code bits as the folded
domain has bits. -/
theorem ACFY24Params.Secure.le {k c n : ℕ} {P : ACFY24Params F k c n} (h : P.Secure) :
    c ≤ n := by
  cases P with
  | close => exact h.1
  | level => exact h.1

end Params

/-! ## The protocol -/

section Protocol

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

/-- The generic protocol specification has one level per transition between smooth domains
and a closing stage on the last domain. -/
def acfy24WhirSpec : {k c n : ℕ} → (P : ACFY24Params F k c n) →
    WhirSpec F ⟨Fin (2 ^ n)⟩ k (foldedCode P.domain c)
  | k, c, n, .close D t _ _ =>
    { Df := ⟨Fin (2 ^ n)⟩
      kf := k
      nf := c
      Cf := foldedCode D c
      levels := .nil _
      close := acfy24CloseSpec D t }
  | _, _, _, @ACFY24Params.level _ _ _ _ c' _ n' D p rest =>
    { Df := (acfy24WhirSpec rest).Df
      kf := (acfy24WhirSpec rest).kf
      nf := (acfy24WhirSpec rest).nf
      Cf := (acfy24WhirSpec rest).Cf
      levels := .cons (D' := ⟨Fin (2 ^ n')⟩)
        (acfy24LevelSpec (c' := c') D rest.domain p.ood p.queries)
        (acfy24WhirSpec rest).levels
      close := (acfy24WhirSpec rest).close }

/-- The WHIR protocol takes a claim on a message and oracle access to the fiber chart of a
word on the first smooth domain. -/
abbrev acfy24Whir {k c n : ℕ} (P : ACFY24Params F k c n) :=
  whir (acfy24WhirSpec P)

/-- The uniform challenges of the levels and of the closing stage of `acfy24WhirSpec P`, by
recursion on the parameters. -/
def acfy24Uniform [SampleableType F] : {k c n : ℕ} → (P : ACFY24Params F k c n) →
    HasUniformChallenges (whirLevelsSpec (acfy24WhirSpec P).levels) ×
      HasUniformChallenges (closeSpec (acfy24WhirSpec P).close)
  | _, c, _, .close D t _ _ =>
    (HasUniformChallenges.done, closeSpec.hasUniformChallenges (acfy24CloseSpec (c := c) D t))
  | _, _, _, .level D p rest =>
    (@HasUniformChallenges.append _ _
        (levelSpec.hasUniformChallenges (acfy24LevelSpec D rest.domain p.ood p.queries))
        fun _ => (acfy24Uniform rest).1,
      (acfy24Uniform rest).2)

/-- **The challenges are uniform** when the field is sampleable. -/
instance acfy24WhirSpec.hasUniformChallenges [SampleableType F] {k c n : ℕ}
    (P : ACFY24Params F k c n) : HasUniformChallenges (whirSpec (acfy24WhirSpec P)) :=
  @HasUniformChallenges.append _ _ (acfy24Uniform P).1 fun _ => (acfy24Uniform P).2

/-! ## Verification through the smooth words -/

/-- A routing rule supplies all oracle messages on a path from the smooth words in `B`. -/
abbrev MessageRoute (B : OracleBundle) (p : OracleProtocolSpec) :=
  ∀ path : FreeM.Path p, OracleMap B (oracleMessageBundle p path)

/-- Compose two routing rules at the path boundary between two stages. -/
def appendRoute {B : OracleBundle} (a b : OracleProtocolSpec)
    (left : MessageRoute B a) (right : MessageRoute B b) :
    MessageRoute B (FreeM.append a fun _ => b) :=
  fun path =>
    let sp := FreeM.Path.split a (fun _ => b) path
    (FreeM.Path.append_split a (fun _ => b) path) ▸
      (oracleMessageBundle_append a (fun _ => b) sp.1 sp.2).comp
        ((left sp.1).pair (right sp.2))

/-- The scalar folding loop has no oracle messages. Only the subsequent stages need routing. -/
def afterFolds {B : OracleBundle} {ι : Type} {c : ℕ} (R : FoldingRound F ι c)
    (b : OracleProtocolSpec) (r : MessageRoute B b) :
    (k : ℕ) → MessageRoute B (FreeM.append (foldLoopSpec R k) fun _ => b)
  | 0, path => r path
  | k + 1, ⟨_, _, _, path⟩ => afterFolds R b r k path

/-- The smooth words sent after the input, in commitment order. -/
def smoothCommitments : {k c n : ℕ} → ACFY24Params F k c n → OracleBundle
  | _, _, _, .close _ _ _ _ => .empty
  | _, _, _, @ACFY24Params.level _ _ _ k' _ _ n' _ _ rest =>
    (smoothBundle F (k' + n')).sum (smoothCommitments rest)

/-- Each level commits one word on the next domain. Its column queries use that domain's
fiber chart, independently of all earlier or later commitments. -/
def smoothLevelMaps : {k c n : ℕ} → (P : ACFY24Params F k c n) →
    MessageRoute (smoothCommitments P) (whirLevelsSpec (acfy24WhirSpec P).levels)
  | _, _, _, .close _ _ _ _ => fun _ => OracleMap.toEmpty _
  | k, _, n, @ACFY24Params.level _ _ _ k' c' _ n' D p rest =>
    let L := acfy24LevelSpec (c' := c') D rest.domain p.ood p.queries
    let tail := FreeM.append (commitSpec F (Fin (2 ^ n')) k') fun _ =>
      FreeM.append (oodBlockSpec F F p.ood 1) fun _ =>
      OracleProtocolSpec.challenge (Fin p.queries → Fin (2 ^ n)) (batchStageSpec F)
    let head := (fiberOracleMap rest.domain).comp
      (OracleMap.fst (smoothBundle F (k' + n')) (smoothCommitments rest))
    appendRoute (levelSpec L) (whirLevelsSpec (acfy24WhirSpec rest).levels)
      (afterFolds L.R tail (fun _ => head.pair (OracleMap.toEmpty _)) k)
      (fun path => (smoothLevelMaps rest path).comp
        (OracleMap.snd (smoothBundle F (k' + n')) (smoothCommitments rest)))

/-- The closing stage sends a plain message and introduces no new oracle. -/
def smoothCloseMap {B : OracleBundle} : {k c n : ℕ} → (P : ACFY24Params F k c n) →
    MessageRoute B (closeSpec (acfy24WhirSpec P).close)
  | k, c, n, .close D t _ _ =>
    let S := acfy24CloseSpec (c := c) D t
    afterFolds S.R (OracleProtocolSpec.message (Fin (2 ^ c) → F) fun _ =>
      positionsSpec (Fin t → Fin (2 ^ n))) (fun _ => OracleMap.toEmpty B) k
  | _, _, _, .level _ _ rest => smoothCloseMap rest

/-- The smooth input followed by the words sent during the interaction. -/
abbrev smoothWords {k c n : ℕ} (P : ACFY24Params F k c n) :=
  (smoothBundle F (k + n)).sum (smoothCommitments P)

/-- The input and all later words answer the verifier's column queries via their fiber maps. -/
def smoothPathMap {k c n : ℕ} (P : ACFY24Params F k c n)
    (path : FreeM.Path (whirSpec (acfy24WhirSpec P))) :
    OracleMap (smoothWords P)
      (pathBundle (wordSlot F (Fin (2 ^ n)) k).bundle (whirSpec (acfy24WhirSpec P)) path) :=
  (fiberOracleMap P.domain).par
    (appendRoute (whirLevelsSpec (acfy24WhirSpec P).levels) (closeSpec (acfy24WhirSpec P).close)
      (smoothLevelMaps P) (smoothCloseMap P) path)

/-- The verifier's decision as a query program on the smooth input and smooth commitments. -/
def smoothVerify {k c n : ℕ} (P : ACFY24Params F k c n) (cl : LinearClaim F (k + c))
    (v : ViewTranscript (whirSpec (acfy24WhirSpec P))) :=
  simulateQ (smoothPathMap P v.path).impl ((oracleVerifier (acfy24Whir P)).verify cl v).run

/-- On any view and arbitrary smooth words, the smooth query program returns the same
decision as the interleaved verifier on the corresponding charts. -/
theorem simulate_smoothVerify {k c n : ℕ} (P : ACFY24Params F k c n)
    (cl : LinearClaim F (k + c)) (v : ViewTranscript (whirSpec (acfy24WhirSpec P)))
    (words : (smoothWords P).Data) :
    simulateQ ((smoothWords P).answer words) (smoothVerify P cl v) =
      (oracleVerifier (acfy24Whir P)).verifyWith cl v ((smoothPathMap P v.path).f words) :=
  (smoothPathMap P v.path).simulate_eq words _

end Protocol

/-! ## Perfect completeness -/

section Completeness

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

/-- **One level is complete** for messages of `k + (k' + c')` bits: the rows have degree below
`2 ^ (k' + c')` on input and below `2 ^ c'` on output, and the `1 + s + t` claims fill the
schedule. -/
theorem acfy24LevelComplete {k k' c' n n' : ℕ} (D : SmoothCosetFftDomain (k + n) F)
    (D' : SmoothCosetFftDomain (k' + n') F) (s t : ℕ) :
    LevelComplete (acfy24LevelSpec (c' := c') D D' s t) (2 ^ (k' + c')) (2 ^ c') := by
  refine ⟨⟨foldedEncoding D (k' + c'), rfl, rfl, FoldingRound.scalar_complete _⟩,
    le_rfl, fun m _ => rowsSupportLT_two_pow k' m, ?_⟩
  intro ch
  change 1 + s * [()].length + (List.ofFn (α := Fin (2 ^ n)) ch).length = 1 + s + t
  simp

/-- **The closing stage is complete** for messages of `k + c` bits whose rows have degree below
`2 ^ c`. -/
theorem acfy24CloseComplete {k c n : ℕ} (D : SmoothCosetFftDomain (k + n) F) (t : ℕ) :
    CloseComplete (acfy24CloseSpec (c := c) D t) (2 ^ c) := by
  exact ⟨⟨foldedEncoding D c, rfl, rfl, FoldingRound.scalar_complete _⟩, le_rfl,
    fun h => nomatch h⟩

/-- **The hypotheses of completeness** hold for every choice of parameters. -/
theorem acfy24_whirComplete : {k c n : ℕ} → (P : ACFY24Params F k c n) →
    WhirComplete (acfy24WhirSpec P) (2 ^ c)
  | _, c, _, .close D t _ _ => ⟨2 ^ c, rfl, acfy24CloseComplete (c := c) D t⟩
  | _, _, _, .level D p rest =>
    have ⟨Dout, hl, hc⟩ := acfy24_whirComplete rest
    ⟨Dout, ⟨_, acfy24LevelComplete D rest.domain p.ood p.queries, hl⟩, hc⟩

/-- **Perfect completeness.** An honest prover whose message satisfies the claim and
whose oracle is the chart of the smooth codeword of the message ends with the folded claim
satisfied by the final message. -/
theorem acfy24_perfectlyComplete {k c n : ℕ} (P : ACFY24Params F k c n) :
    Choreo.PerfectlyComplete (acfy24Whir P) (honestRel (foldedCode P.domain c) k (2 ^ c))
      closeHonestOut :=
  whir_perfectlyComplete _ (acfy24_whirComplete P)

/-- On an honest input, the message encodes to a word of the constrained Reed–Solomon code
of the claim, and the oracle is the chart of that word. -/
def ConstrainedIn {k n : ℕ} (D : SmoothCosetFftDomain (k + n) F) (c : ℕ) :
    Set ((LinearClaim F (k + c) × (wordSlot F (Fin (2 ^ n)) k).bundle.Data) ×
      (Fin (2 ^ (k + c)) → F)) :=
  {x | (smoothCode D (k + c)).enc x.2 ∈
      ReedSolomon.constrainedCode D (k + c) (linearWeightPoly x.1.1.weight) x.1.1.value ∧
    x.1.2 = fiberWord D ((smoothCode D (k + c)).enc x.2)}

/-- **Perfect completeness on the constrained Reed–Solomon code.** For `c ≤ n`, an honest prover
whose oracle is the chart of a word of the constrained Reed–Solomon code of the claim ends with
the folded claim satisfied by the final message. -/
theorem acfy24_perfectlyComplete_constrained {k c n : ℕ} (P : ACFY24Params F k c n)
    (hc : c ≤ n) :
    Choreo.PerfectlyComplete (acfy24Whir P) (ConstrainedIn P.domain c) closeHonestOut := by
  intro ⟨cl, o⟩ w h
  obtain ⟨hf, ho⟩ : _ ∧ _ := h
  obtain ⟨m, hm, hrel⟩ := mem_honestRel_fiberWord P.domain hc cl hf
  obtain rfl : w = m := ProductEncoding.enc_injective _
    (by rw [Fintype.card_fin]; exact Nat.pow_le_pow_right (by decide) (by omega)) hm
  change o = fiberWord P.domain ((smoothCode P.domain (k + c)).enc w) at ho
  subst ho
  exact acfy24_perfectlyComplete P _ w hrel

end Completeness

/-! ## Bounds and security -/

section Security

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

/-- The extractor decodes rows of degree at most `2 ^ (k' + c') - 1`. The level records `L` for
the fold lists and `L'` for the new word. Under the domain and list certificate hypotheses,
`acfy24LevelSecurity` proves these bounds. -/
def acfy24LevelBounds {k k' c' n n' : ℕ} (D : SmoothCosetFftDomain (k + n) F)
    (D' : SmoothCosetFftDomain (k' + n') F) (s t A L A' L' : ℕ) :
    LevelBounds (acfy24LevelSpec (c' := c') D D' s t) A A' where
  E := foldedEncoding D (k' + c')
  d := 2 ^ (k' + c') - 1
  foldList _ := L
  listSize := L'

/-- The closing extractor uses the full row width and a list bound of `L` at each fold. -/
def acfy24CloseBounds {k c n : ℕ} (D : SmoothCosetFftDomain (k + n) F) (t A L : ℕ) :
    CloseBounds (acfy24CloseSpec (c := c) D t) A where
  E := foldedEncoding D c
  d := 2 ^ c - 1
  foldList _ := L

/-- The computable encodings, degrees and list bounds for all WHIR decoding trials. -/
def acfy24WhirBounds : {k c n : ℕ} → (P : ACFY24Params F k c n) →
    WhirBounds (acfy24WhirSpec P) P.thr
  | _, c, _, .close D t A L =>
    { levels := ()
      close := acfy24CloseBounds (c := c) D t A L }
  | _, _, _, @ACFY24Params.level _ _ _ _ c' _ _ D p rest =>
    { levels := ⟨rest.thr, acfy24LevelBounds (c' := c') D rest.domain p.ood p.queries p.thr
        p.list rest.thr rest.list, (acfy24WhirBounds rest).levels⟩
      close := (acfy24WhirBounds rest).close }

/-- **The fold error of round `j`** of a word with `c` code bits on the folded domain of `D` and
the threshold `A` before `k` folds: the scalar mutual correlated agreement error of the affine
combiner (`ReedSolomon.scalarMcaError`) at degree `2 ^ c - 1` and the threshold of round `j`. -/
noncomputable def acfy24FoldErr {k n : ℕ} (D : SmoothCosetFftDomain (k + n) F) (c A j : ℕ) :
    ℝ≥0∞ :=
  ReedSolomon.scalarMcaError (foldedDomain D : Fin (2 ^ n) ↪ F) (2 ^ c - 1) (foldThr A k 0 j) 0

/-- **The miss error of `t` positions** below the threshold `A` on a folded domain of size
`2 ^ n`: `(A / 2 ^ n) ^ t`. -/
noncomputable def acfy24MissErr (n t A : ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal (((A : ℝ) / 2 ^ n) ^ t)

/-- The scalar round has a single pre-challenge. Its entire agreement error is charged at
the main challenge. The independent position draws contribute the miss error. -/
noncomputable def acfy24StageErrors {k n : ℕ} (D : SmoothCosetFftDomain (k + n) F)
    (c t A : ℕ) : StageErrors where
  foldErr := acfy24FoldErr D c A
  missErr := acfy24MissErr n t A

/-- Stage zero is the closing stage. The levels occupy indices one and up in protocol order. -/
noncomputable def acfy24WhirErrors : {k c n : ℕ} → ACFY24Params F k c n → WhirErrors
  | _, c, _, .close D t A _ => fun _ => acfy24StageErrors D c t A
  | _, _, _, @ACFY24Params.level _ _ _ k' c' _ _ D p rest => fun
    | 0 => acfy24WhirErrors rest 0
    | 1 => acfy24StageErrors D (k' + c') p.queries p.thr
    | i + 2 => acfy24WhirErrors rest (i + 1)

/-- In the unique decoding range, two candidates agree on at least `2 ^ c` common columns.
These columns determine every row and hence the entire message. -/
theorem candidates_le_one {k n c A : ℕ} (D : SmoothCosetFftDomain (k + n) F) (hc : c ≤ n)
    (hA : 2 ^ n + (2 ^ c - 1) < 2 * A) (j : ℕ) (g : Fin (2 ^ n) → Fin (2 ^ j) → F) :
    (candidates (foldedCode D c) j A g).card ≤ 1 := by
  have hcard : 2 ^ c ≤ Fintype.card (Fin (2 ^ n)) := by
    rw [Fintype.card_fin]
    exact Nat.pow_le_pow_right (by decide) hc
  rw [card_candidates_eq _ ((foldedEncoding D c).enc_injective hcard)]
  change (Code.interleavedAgreementList
    (LinearMap.range (foldedEncoding D c).toEvaluableCode.enc : Set _) A (Matrix.of g)).card ≤ 1
  rw [ProductEncoding.range_enc]
  apply Finset.card_le_one.mpr
  intro U hU V hV
  obtain ⟨hu, S, hS, hs⟩ := (Code.mem_interleavedAgreementList_iff_exists ..).mp hU
  obtain ⟨hv, T, hT, ht⟩ := (Code.mem_interleavedAgreementList_iff_exists ..).mp hV
  refine ReedSolomon.eq_of_mem_interleavedCodeSet_of_agree _ hu hv (S ∩ T) ?_ ?_
  · have hsum := Finset.card_union_add_card_inter S T
    have hunion := Finset.card_le_univ (S ∪ T)
    rw [Fintype.card_fin] at hunion
    omega
  · intro i hi r
    obtain ⟨hiS, hiT⟩ := Finset.mem_inter.mp hi
    exact (hs i hiS r).trans (ht i hiT r).symm

/-- Either certificate bounds the candidate list for every number of rows. -/
private theorem candidates_le {k n c A L : ℕ} (D : SmoothCosetFftDomain (k + n) F)
    (hc : c ≤ n) (hcert : ListBoundCert n c A L) (j : ℕ) (g : Fin (2 ^ n) → Fin (2 ^ j) → F) :
    (candidates (foldedCode D c) j A g).card ≤ L := by
  rcases hcert with hJ | ⟨hA, hL⟩
  · obtain ⟨hpos, η, hη, hA, hL⟩ := hJ
    have hD : 0 < 2 ^ c - 1 := Nat.sub_pos_of_lt (one_lt_pow₀ (by decide) hpos.ne')
    have hcard : 2 ^ c ≤ Fintype.card (Fin (2 ^ n)) := by
      rw [Fintype.card_fin]
      exact Nat.pow_le_pow_right (by decide) hc
    rw [card_candidates_eq _ ((foldedEncoding D c).enc_injective hcard)]
    have h := ReedSolomon.card_interleavedAgreementList_code_le_johnson
      (foldedEncoding D c).dom hD Fintype.card_pos hη (a := A)
      (by simpa using hA) (Matrix.of g)
    rw [Nat.sub_add_cancel (Nat.two_pow_pos c), ← ProductEncoding.range_enc] at h
    simp only [Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat] at h
    exact Nat.cast_le (α := ℝ) |>.mp (h.trans hL)
  · exact (candidates_le_one D hc hA j g).trans hL

/-- When the code fits the folded domain and has a certified list bound, the scalar folds
and independent position queries meet the closing stage's error and list bounds. -/
theorem acfy24CloseSecurity {k c n : ℕ} (D : SmoothCosetFftDomain (k + n) F) (t A L : ℕ)
    (hc : c ≤ n) (hcert : ListBoundCert n c A L) :
    CloseSecurity (acfy24CloseSpec (c := c) D t) (acfy24CloseBounds (c := c) D t A L)
      (acfy24StageErrors D c t A) := by
  have hR := FoldingRound.scalar_securityProperties (foldedEncoding D c)
  let : Subsingleton (FoldingRound.scalar F (Fin (2 ^ n)) c).PreChal :=
    inferInstanceAs (Subsingleton PUnit.{1})
  have hcard : 2 ^ c ≤ Fintype.card (Fin (2 ^ n)) := by
    rw [Fintype.card_fin]
    exact Nat.pow_le_pow_right (by decide) hc
  refine {
    threshold := fun _ _ => hcert.threshold hc
    encoding := rfl
    dom := rfl
    claimSoundness := fun j _ => hR.claimSoundness j
    mca := fun j _ => FoldingRound.McaBoundAt.of_subsingleton
      (FoldingRound.scalar F (Fin (2 ^ n)) c) (FoldingRound.scalar_mcaBound_scalarMcaError _ j _ _)
    lift := fun j _ => FoldingRound.SupportedLift.full _ (foldedEncoding D c) j _ _
      (Nat.sub_add_cancel (Nat.two_pow_pos c)) hcard
      (FoldingRound.RowLiftCompat.of_growth_zero (hR.complete j) rfl)
      (hR.nonExceptionalWitnessLift j _ _)
    foldList := fun j _ _ => candidates_le D hc hcert (j + 1) _
    miss := ?_
    zeroEvading := fun h => nomatch h
    reachable := fun h => nomatch h }
  · have h := PositionSampler.MissBound.miss_div_le_ofReal
      (PositionSampler.iid (Fin (2 ^ n)) t) (PositionSampler.iid_missBound t) A
      (q := PositionSampler.densityPow (Fin (2 ^ n)) t A) (by
        intro g hg
        change ((g : ℚ) / _) ^ t ≤ ((A : ℚ) / _) ^ t
        exact pow_le_pow_left₀ (by positivity)
          (div_le_div_of_nonneg_right (Nat.cast_le.mpr hg.le) (by positivity)) _)
    simp only [PositionSampler.densityPow, Rat.cast_pow, Rat.cast_div, Rat.cast_natCast,
      Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat] at h
    exact h

/-- Each level satisfies the fold, sampling and batching bounds when both codes fit their
folded domains and have certified list bounds. If the level samples no out-of-domain points,
the next word must have list bound at most one. -/
theorem acfy24LevelSecurity {k k' c' n n' : ℕ} (D : SmoothCosetFftDomain (k + n) F)
    (D' : SmoothCosetFftDomain (k' + n') F) (s t A L A' L' : ℕ) (hc : k' + c' ≤ n)
    (hc' : c' ≤ n') (hcert : ListBoundCert n (k' + c') A L) (hcert' : ListBoundCert n' c' A' L')
    (hs : s = 0 → L' ≤ 1) :
    LevelSecurity (acfy24LevelSpec (c' := c') D D' s t)
      (acfy24LevelBounds (c' := c') D D' s t A L A' L')
      (acfy24StageErrors D (k' + c') t A) := by
  have h := acfy24CloseSecurity D t A L hc hcert
  have hR := FoldingRound.scalar_securityProperties (foldedEncoding D (k' + c'))
  exact {
    threshold := h.threshold
    encoding := h.encoding
    dom := h.dom
    degree := Nat.sub_add_cancel (Nat.two_pow_pos _)
    card := by rw [Fintype.card_fin]; exact Nat.pow_le_pow_right (by decide) hc
    claimSoundness := h.claimSoundness
    mca := h.mca
    witnessLift := fun j _ => hR.nonExceptionalWitnessLift j _ _
    rowLift := fun j _ => FoldingRound.RowLiftCompat.of_growth_zero (hR.complete j) rfl
    foldList := h.foldList
    newList := candidates_le D' hc' hcert' k'
    unique := hs
    coversIdx := fun _ _ => List.mem_singleton.mpr rfl
    collision := fun _ => OutOfDomainSample.powMultilinear_collisionBound _ _
    miss := h.miss
    zeroEvading := BatchSchedule.power_isZeroEvading _
    reachable := fun _ _ _ => trivial }

/-- **The hypotheses of the generic security theorem hold** for parameters that satisfy
`ACFY24Params.Secure`. -/
theorem acfy24WhirSecurity {k c n : ℕ} (P : ACFY24Params F k c n) (h : P.Secure) :
    WhirSecurity (acfy24WhirSpec P) (acfy24WhirBounds P) (acfy24WhirErrors P) := by
  induction P with
  | close D t A L => exact ⟨trivial, acfy24CloseSecurity D t A L h.1 h.2⟩
  | @level _ _ c' _ n' D p rest ih =>
    have hr := h.2.2.2
    have hcert : ListBoundCert n' c' rest.thr rest.list := by
      cases rest with
      | close => exact hr.2
      | level => exact hr.2.1
    exact ⟨⟨acfy24LevelSecurity D rest.domain p.ood p.queries p.thr p.list rest.thr rest.list
      h.1 hr.le h.2.1 hcert h.2.2.1, (ih hr).levels⟩, (ih hr).close⟩

/-! ## The errors -/

/-- **The fold errors of a word** with `k` row bits and `c` code bits on the folded domain of `D`,
with the threshold `A` and the list bound `L`: `k` rounds, each with the scalar mutual correlated
agreement error and the claim error `2 L / |F|` of the scalar round. The mutual correlated
agreement term is the worst-case error `ReedSolomon.scalarMcaError` itself. No lemma in this file
bounds it below `1` yet. -/
noncomputable def acfy24FoldErrorSum {k n : ℕ} (D : SmoothCosetFftDomain (k + n) F)
    (c A L : ℕ) : ℝ≥0∞ :=
  k * (ReedSolomon.scalarMcaError (foldedDomain D : Fin (2 ^ n) ↪ F) (2 ^ c - 1) A 0 +
    L * 2 / Fintype.card F)

/-- All scalar rounds have the same threshold and claim degree. -/
private theorem sum_fold_errors {k n : ℕ} (D : SmoothCosetFftDomain (k + n) F) (c t A L : ℕ) :
    ∑ j : Fin k, splitRoundSum (FoldingRound.scalar F (Fin (2 ^ n)) c)
      (acfy24StageErrors D c t A) (fun _ => L) j = acfy24FoldErrorSum D c A L := by
  simp [splitRoundSum, StageErrors.pre, StageErrors.main, acfy24StageErrors, acfy24FoldErr,
    foldThr, foldChalError, FoldingRound.scalar, acfy24FoldErrorSum, nsmul_eq_mul, mul_add]

/-- **The sum of the errors, word by word.** Every word contributes its fold
errors (`acfy24FoldErrorSum`) and the miss error `(A / 2 ^ n) ^ t` of its positions. Every level
adds the collision error `C(L', 2) (2 ^ c - 1) ^ s / |F| ^ s` of its `s` out-of-domain points and
the batching error `L' (s + t) / |F|`, where `L'` is the list bound of the next word. -/
noncomputable def acfy24ErrorSum : {k c n : ℕ} → ACFY24Params F k c n → ℝ≥0∞
  | _, c, n, .close D t A L => acfy24FoldErrorSum D c A L + acfy24MissErr n t A
  | _, _, _, @ACFY24Params.level _ _ _ k' c' n _ D p rest =>
    acfy24FoldErrorSum D (k' + c') p.thr p.list +
      ENNReal.ofReal (((rest.list.choose 2 * (2 ^ (k' + c') - 1) ^ p.ood : ℕ) : ℝ) /
        (Fintype.card F : ℝ) ^ p.ood) +
      acfy24MissErr n p.queries p.thr +
      rest.list * ENNReal.ofReal (((p.ood + p.queries : ℕ) : ℝ) / Fintype.card F) +
      acfy24ErrorSum rest

/-- **The sum of the errors of the generic protocol** is the closed form `acfy24ErrorSum`. -/
theorem acfy24_whirErrorSum {k c n : ℕ} (P : ACFY24Params F k c n) :
    whirErrorSum (acfy24WhirSpec P) (acfy24WhirBounds P) (acfy24WhirErrors P) =
      acfy24ErrorSum P := by
  induction P with
  | @close k c n D t A L =>
    change 0 + (_ + acfy24MissErr n t A + 0 + 0) = acfy24FoldErrorSum D c A L + _
    rw [zero_add, add_zero, add_zero]
    exact congrArg (· + acfy24MissErr n t A) (sum_fold_errors D c t A L)
  | @level k k' c' n n' D p rest ih =>
    change (levelErrorSum _ (acfy24LevelBounds (c' := c') D rest.domain p.ood p.queries
      p.thr p.list rest.thr rest.list) (acfy24StageErrors D (k' + c') p.queries p.thr) + _) + _ = _
    rw [add_assoc, acfy24ErrorSum, ← ih]
    refine congrArg (· + whirErrorSum (acfy24WhirSpec rest) (acfy24WhirBounds rest)
      (acfy24WhirErrors rest)) ?_
    simp only [levelErrorSum, acfy24LevelBounds, levelBatchError, acfy24LevelSpec,
      sum_fold_errors, oodStageErrorSum, OutOfDomainSample.collisionProbBound,
      OutOfDomainSample.block_maxCollisions, OutOfDomainSample.powMultilinear,
      OutOfDomainSample.ofProductEncoding_maxCollisions, Fintype.card_fun, Fintype.card_fin,
      batchError, evasionError, BatchSchedule.power_evasionProbBound,
      Rat.cast_div, Rat.cast_natCast, Rat.cast_pow, Nat.cast_pow, add_assoc,
      Nat.add_sub_cancel_left]
    rfl

/-- **The errors along a path** sum to at most `acfy24ErrorSum`. -/
theorem acfy24_rbrError_sum_le {k c n : ℕ} (P : ACFY24Params F k c n)
    (path : FreeM.Path (whirSpec (acfy24WhirSpec P))) :
    ∑ c ∈ challengeNodesOn oracleRoles (whirSpec (acfy24WhirSpec P)) path,
        whirRbrError (acfy24WhirSpec P) (acfy24WhirBounds P) (acfy24WhirErrors P) c ≤
      acfy24ErrorSum P :=
  (whirRbrError_sum_le _ _ _ path).trans_eq (acfy24_whirErrorSum P)

/-! ## Knowledge soundness -/

/-- At each scalar fold, the state function decodes all rows from the first `2 ^ c` agreeing
columns, where `c` is the number of code bits at that stage. -/
def acfy24KnowledgeStateFunction {k c n : ℕ} (P : ACFY24Params F k c n) (h : P.Secure) :
    (oracleVerifier (acfy24Whir P)).KnowledgeStateFunction (W := fun _ _ => Unit)
      (whirInRel (foldedCode P.domain c) k P.thr)
      (fun _ _ => whirOutRel (acfy24WhirSpec P).close.terminalMode) :=
  whirKnowledgeStateFunction (acfy24WhirSpec P) (acfy24WhirBounds P)
    (acfy24WhirErrors P).mark (acfy24WhirSecurity P h).terminal

/-- On every transcript, the state function returns the result of the computable WHIR decoder. -/
theorem acfy24_whirExtract_eq {k c n : ℕ} (P : ACFY24Params F k c n) (h : P.Secure)
    (x : ExtractInput F ⟨Fin (2 ^ n)⟩ k c) (tr : OracleTranscript (whirSpec (acfy24WhirSpec P)))
    (w : Unit) :
    (acfy24KnowledgeStateFunction P h).extractAlong x tr w =
      some (whirExtract (acfy24WhirSpec P) (acfy24WhirBounds P) x tr w) :=
  whirKnowledgeStateFunction_extractAlong _ _ (acfy24WhirErrors P).mark
    (acfy24WhirSecurity P h).terminal x tr w

variable [SampleableType F]

/-- The state function meets the error bound at each challenge. -/
theorem acfy24KnowledgeStateFunction_locallyBounded {k c n : ℕ} (P : ACFY24Params F k c n)
    (h : P.Secure) :
    KnowledgeStateFunction.LocallyBounded
      (acfy24KnowledgeStateFunction P h)
      ⟨uniformDraw (whirSpec (acfy24WhirSpec P))⟩
      (whirRbrError (acfy24WhirSpec P) (acfy24WhirBounds P) (acfy24WhirErrors P)) :=
  whirKnowledgeStateFunction_locallyBounded _ _ _ (acfy24WhirSecurity P h)

/-- With uniform challenges, the protocol is round-by-round knowledge sound from `whirInRel`
at the first word's threshold to `whirOutRel`. The node errors use the proved scalar agreement
bound for the affine combiner and sum to at most `acfy24ErrorSum` along every path. -/
theorem acfy24_rbrKnowledgeSoundness {k c n : ℕ} (P : ACFY24Params F k c n) (h : P.Secure) :
    (oracleVerifier (acfy24Whir P)).rbrKnowledgeSoundness
      (whirInRel (foldedCode P.domain c) k P.thr)
      (fun _ _ => whirOutRel (acfy24WhirSpec P).close.terminalMode)
      (whirRbrError (acfy24WhirSpec P) (acfy24WhirBounds P) (acfy24WhirErrors P)) :=
  (OracleVerifier.rbrKnowledgeSoundnessUsing_iff_exists_locallyBounded ..).mpr
    ⟨_, acfy24KnowledgeStateFunction_locallyBounded P h⟩

/-- **Round-by-round knowledge soundness on the smooth domain.** The statement of
`acfy24_rbrKnowledgeSoundness` holds with the input relation read through the chart: the smooth
codeword of the extracted message lies in the constrained Reed–Solomon code of the claim and
agrees with the smooth word of the oracle on at least `P.thr` fibers. -/
theorem acfy24_rbrKnowledgeSoundness_smooth {k c n : ℕ} (P : ACFY24Params F k c n)
    (h : P.Secure) :
    (oracleVerifier (acfy24Whir P)).rbrKnowledgeSoundness
      (fun x m => SmoothRel P.domain c P.thr (x.1, smoothWord P.domain x.2) m)
      (fun _ _ => whirOutRel (acfy24WhirSpec P).close.terminalMode)
      (whirRbrError (acfy24WhirSpec P) (acfy24WhirBounds P) (acfy24WhirErrors P)) := by
  have he : whirInRel (foldedCode P.domain c) k P.thr =
      fun x m => SmoothRel P.domain c P.thr (x.1, smoothWord P.domain x.2) m :=
    funext fun x => funext fun m => propext (whirInRel_iff_smoothRel P.domain h.le P.thr x m)
  exact he ▸ acfy24_rbrKnowledgeSoundness P h

/-- With uniform challenges, the straight-line extractor achieves classical knowledge
soundness with error at most `acfy24ErrorSum` for every output relation that implies `whirOutRel`.
On transcript `tr`, each execution costs at most
`whirExtractCostBound (acfy24WhirSpec P) tr` in the WHIR arithmetic cost model. -/
theorem acfy24_nonAdaptiveKnowledgeSoundnessWithResources {k c n : ℕ} (P : ACFY24Params F k c n)
    (h : P.Secure)
    {ProverOut WitOut : OracleTranscript (whirSpec (acfy24WhirSpec P)) → Type}
    {DecodedWit : Type}
    (outputRelation : Set (ExtractOutput (acfy24WhirSpec P) × DecodedWit))
    (houtRel : ∀ z ∈ outputRelation, whirOutRel (acfy24WhirSpec P).close.terminalMode z.1 ())
    (dec : Extractor.OutputDecoder (roles := oracleRoles) (ProverOut := ProverOut)
      (WitOut := WitOut) (ExtractOutput (acfy24WhirSpec P)) DecodedWit) :
    (oracleVerifier (acfy24Whir P)).nonAdaptiveKnowledgeSoundnessWithResources
      (.ofStateless ⟨uniformDraw (whirSpec (acfy24WhirSpec P))⟩)
      {z | whirInRel (foldedCode P.domain c) k P.thr z.1 z.2} outputRelation dec
      (whirStraightLineExtractor (acfy24WhirSpec P) (acfy24WhirBounds P)
        (acfy24WhirErrors P).mark (acfy24WhirSecurity P h).terminal)
      (acfy24ErrorSum P)
      (whirStraightLineProgram (acfy24WhirSpec P) (acfy24WhirBounds P)
        (acfy24WhirErrors P).mark (acfy24WhirSecurity P h).terminal)
      (fun _ tr => whirExtractCostBound (acfy24WhirSpec P) tr) := by
  rw [← acfy24_whirErrorSum]
  exact whir_nonAdaptiveKnowledgeSoundnessWithResources_le _ _ _
    (acfy24WhirSecurity P h) outputRelation houtRel dec

/-- In the state-restoration game, the extractor has error at most `(Q + m) * e` for every
query budget `Q` when each node error is at most `e` and each path has at most `m` challenges.
Its program costs at most `whirMoveBudget (acfy24WhirSpec P) moves` on each completed view. -/
theorem acfy24_srKnowledgeSoundnessWithResources {k c n : ℕ} (P : ACFY24Params F k c n)
    (h : P.Secure)
    [∀ ch, SampleableType (challengeSpec plainRoles (whirSpec (acfy24WhirSpec P)).toPlain ch)]
    [DecidableEq (ChallengeNode plainRoles (whirSpec (acfy24WhirSpec P)).toPlain)]
    [DecidableEq (ExtractInput F ⟨Fin (2 ^ n)⟩ k c)]
    {DecodedWit : Type} {outputRelation : Set (ExtractOutput (acfy24WhirSpec P) × DecodedWit)}
    (houtRel : ∀ z ∈ outputRelation, whirOutRel (acfy24WhirSpec P).close.terminalMode z.1 ())
    {counts : ℕ ⊕ (PEmpty.{1} ⊕ (ExtractInput F ⟨Fin (2 ^ n)⟩ k c ×
      ChallengeNode plainRoles (whirSpec (acfy24WhirSpec P)).toPlain)) → Prop}
    [DecidablePred counts]
    {Payload : ExtractInput F ⟨Fin (2 ^ n)⟩ k c → FreeM.Path (whirSpec (acfy24WhirSpec P)).toPlain →
      Type}
    {statement : SROutcome whirAmbient (ExtractInput F ⟨Fin (2 ^ n)⟩ k c)
      (whirSpec (acfy24WhirSpec P)).toPlain Payload (ExtractOutput (acfy24WhirSpec P)) →
      Option (ExtractOutput (acfy24WhirSpec P))}
    {witness : ∀ stmt path, TranscriptAt plainRoles (whirSpec (acfy24WhirSpec P)).toPlain path →
      ExtractOutput (acfy24WhirSpec P) → Payload stmt path → Option DecodedWit}
    {WitOut : ExtractInput F ⟨Fin (2 ^ n)⟩ k c → FreeM.Path (whirSpec (acfy24WhirSpec P)).toPlain →
      Type}
    {readWitness : ∀ stmt path, ExtractOutput (acfy24WhirSpec P) → DecodedWit → WitOut stmt path}
    (world : StatefulOracle unifSpec whirAmbient) [Nonempty world.State]
    {e : ℝ≥0∞} {m : ℕ} (hcounts : ∀ key, counts (.inr (.inr key)))
    (hε : ∀ ch, whirRbrError (acfy24WhirSpec P) (acfy24WhirBounds P) (acfy24WhirErrors P) ch ≤ e)
    (hcount : ∀ path,
      (challengeNodesOn oracleRoles (whirSpec (acfy24WhirSpec P)) path).card ≤ m)
    {moves : ℕ} (hmoves : ∀ tr : OracleTranscript (whirSpec (acfy24WhirSpec P)),
      (completeSpine oracleRoles tr).length ≤ moves) :
    (oracleVerifier (acfy24Whir P)).toPlain.srKnowledgeSoundnessWithResources
      (Out := Payload) world counts {z | whirInRel (foldedCode P.domain c) k P.thr z.1 z.2}
      outputRelation statement witness readWitness
      (whirSRExtractor (acfy24WhirSpec P) (acfy24WhirBounds P)
        (acfy24WhirErrors P).mark (acfy24WhirSecurity P h).terminal world)
      (fun q => (q + m : ℕ) * e)
      (whirSRProgram (acfy24WhirSpec P) (acfy24WhirBounds P)
        (acfy24WhirErrors P).mark (acfy24WhirSecurity P h).terminal)
      (fun _ _ => whirMoveBudget (acfy24WhirSpec P) moves) :=
  whir_srKnowledgeSoundnessWithResources _ _ _ (acfy24WhirSecurity P h)
    houtRel world hcounts hε hcount hmoves

/-- **Fiat–Shamir knowledge soundness.** If every node error `whirRbrError` is at
most `e` and every path meets at most `m` challenges, then the Fiat–Shamir transform of the plain
verifier of `acfy24Whir` has one extractor with error `(Q + m) * e` at every budget `Q`, for every
output relation that implies `whirOutRel`. -/
theorem acfy24_fiatShamir_knowledgeSoundness {k c n : ℕ} (P : ACFY24Params F k c n)
    (h : P.Secure)
    [∀ ch, SampleableType (challengeSpec plainRoles (whirSpec (acfy24WhirSpec P)).toPlain ch)]
    [DecidableEq (ChallengeNode plainRoles (whirSpec (acfy24WhirSpec P)).toPlain)]
    [DecidableEq (ExtractInput F ⟨Fin (2 ^ n)⟩ k c)]
    {DecodedWit : Type} {outputRelation : Set (ExtractOutput (acfy24WhirSpec P) × DecodedWit)}
    (houtRel : ∀ z ∈ outputRelation, whirOutRel (acfy24WhirSpec P).close.terminalMode z.1 ())
    {counts : ℕ ⊕ (PEmpty.{1} ⊕ (ExtractInput F ⟨Fin (2 ^ n)⟩ k c ×
      ChallengeNode plainRoles (whirSpec (acfy24WhirSpec P)).toPlain)) → Prop}
    [DecidablePred counts]
    {ProverOut WitOut :
      Transcript (ProtocolSpec.narg (FreeM.Path (whirSpec (acfy24WhirSpec P)).toPlain)) → Type}
    (world : StatefulOracle unifSpec whirAmbient) [Nonempty world.State]
    (dec : ExtractInput F ⟨Fin (2 ^ n)⟩ k c →
      Extractor.OutputDecoder
        (protocol := ProtocolSpec.narg (FreeM.Path (whirSpec (acfy24WhirSpec P)).toPlain))
        (roles := plainRoles) (ProverOut := ProverOut) (WitOut := WitOut)
        (ExtractOutput (acfy24WhirSpec P)) DecodedWit)
    {e : ℝ≥0∞} {m : ℕ} (hcounts : ∀ key, counts (.inr (.inr key)))
    (hε : ∀ ch, whirRbrError (acfy24WhirSpec P) (acfy24WhirBounds P) (acfy24WhirErrors P) ch ≤ e)
    (hcount : ∀ path,
      (challengeNodesOn oracleRoles (whirSpec (acfy24WhirSpec P)) path).card ≤ m) :
    NARG.Verifier.knowledgeSoundness (oracleVerifier (acfy24Whir P)).toPlain.fiatShamir
      (world.prod (.cached _)) counts {z | whirInRel (foldedCode P.domain c) k P.thr z.1 z.2}
      outputRelation dec (fun q => (q + m : ℕ) * e) :=
  whir_fiatShamir_knowledgeSoundness _ _ _ (acfy24WhirSecurity P h) houtRel world dec
    hcounts hε hcount

/-- If each node error is at most `e` and each path has at most `m` challenges, the Fiat–Shamir
extractor has error at most `(Q + m) * e` for every query budget `Q`. Given a bound `moves` on
transcript length, its program charges at most `m` log reads in addition to the WHIR decoding
budget for `moves` moves. -/
theorem acfy24_fiatShamir_knowledgeSoundnessWithResources
    {k c n : ℕ} (P : ACFY24Params F k c n)
    (h : P.Secure)
    [∀ ch, SampleableType (challengeSpec plainRoles (whirSpec (acfy24WhirSpec P)).toPlain ch)]
    [DecidableEq (ChallengeNode plainRoles (whirSpec (acfy24WhirSpec P)).toPlain)]
    [DecidableEq (ExtractInput F ⟨Fin (2 ^ n)⟩ k c)]
    {DecodedWit : Type} {outputRelation : Set (ExtractOutput (acfy24WhirSpec P) × DecodedWit)}
    (houtRel : ∀ z ∈ outputRelation, whirOutRel (acfy24WhirSpec P).close.terminalMode z.1 ())
    {counts : ℕ ⊕ (PEmpty.{1} ⊕ (ExtractInput F ⟨Fin (2 ^ n)⟩ k c ×
      ChallengeNode plainRoles (whirSpec (acfy24WhirSpec P)).toPlain)) → Prop}
    [DecidablePred counts]
    {ProverOut WitOut :
      Transcript (ProtocolSpec.narg (FreeM.Path (whirSpec (acfy24WhirSpec P)).toPlain)) → Type}
    (world : StatefulOracle unifSpec whirAmbient) [Nonempty world.State]
    (dec : ExtractInput F ⟨Fin (2 ^ n)⟩ k c →
      Extractor.OutputDecoder
        (protocol := ProtocolSpec.narg (FreeM.Path (whirSpec (acfy24WhirSpec P)).toPlain))
        (roles := plainRoles) (ProverOut := ProverOut) (WitOut := WitOut)
        (ExtractOutput (acfy24WhirSpec P)) DecodedWit)
    {e : ℝ≥0∞} {m : ℕ} (hcounts : ∀ key, counts (.inr (.inr key)))
    (hε : ∀ ch, whirRbrError (acfy24WhirSpec P) (acfy24WhirBounds P) (acfy24WhirErrors P) ch ≤ e)
    (hcount : ∀ path,
      (challengeNodesOn oracleRoles (whirSpec (acfy24WhirSpec P)) path).card ≤ m)
    {moves : ℕ} (hmoves : ∀ tr : OracleTranscript (whirSpec (acfy24WhirSpec P)),
      (completeSpine oracleRoles tr).length ≤ moves) (readCost : ArithmeticCost) :
    NARG.Verifier.knowledgeSoundnessWithResources (oracleVerifier (acfy24Whir P)).toPlain.fiatShamir
      (world.prod (.cached _)) counts {z | whirInRel (foldedCode P.domain c) k P.thr z.1 z.2}
      outputRelation dec
      (whirFiatShamirExtractor (acfy24WhirSpec P) (acfy24WhirBounds P)
        (acfy24WhirErrors P).mark (acfy24WhirSecurity P h).terminal world)
      (fun q => (q + m : ℕ) * e)
      (FiatShamir.extractorProgram readCost
        (whirSRProgram (acfy24WhirSpec P) (acfy24WhirBounds P)
          (acfy24WhirErrors P).mark (acfy24WhirSecurity P h).terminal))
      (fun _ _ => m • readCost + whirMoveBudget (acfy24WhirSpec P) moves) :=
  whir_fiatShamir_knowledgeSoundnessWithResources _ _ _ (acfy24WhirSecurity P h)
    houtRel world dec hcounts hε hcount hmoves readCost

end Security

end ACFY24

end Whir
