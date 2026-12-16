/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao, Julian Sutherland, František Silváši, Dom Henderson
-/
module

public import ArkLib.Data.CodingTheory.ProximityGap.BCIKS20.EpsCa
public import ArkLib.Data.CodingTheory.ReedSolomon.ListDecodability.InterleavedJohnson
public import ArkLib.Data.CodingTheory.ReedSolomon.MutualCorrelatedAgreement.Johnson.Probability
public import ArkLib.ProofSystem.Whir.Instances.FiberChart
public import ArkLib.ProofSystem.Whir.Protocol
public import ArkLib.ProofSystem.Whir.FoldingRound.Scalar

/-!
# The WHIR protocol of [ACFY24]

This file instantiates the generic WHIR protocol (`Whir.whir`) with the parameters of [ACFY24],
Construction 5.1. We prove knowledge soundness for the eager interleaved verifier. The query
program `smoothVerify` answers its column queries from the smooth input and subsequent smooth
commitments through the fiber chart. For every view, `simulate_smoothVerify` identifies the
program's decision with the verifier's decision on the corresponding interleaved words.

On a smooth domain `D` of size `2 ^ (k + n)`, the chart sends a Reed–Solomon codeword with `k`
row bits and `c` code bits to the interleaved word of the `powMultilinear` code on the folded
domain `D ^ (2 ^ k)`.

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

## Linear weights

The instance covers the weights of [ACFY24] that are linear in the claimed value,
`ŵ(Z, X) = Z · Ŵ(X)` (D22, design decision 3). Every claim is a `LinearClaim`: a weight `Ŵ` on
the hypercube and a value `σ`, which holds on a message `m` when `⟨Ŵ, m⟩ = σ`. The instance does
not cover weights of higher degree in `Z`. The soundness theorem is therefore round-by-round
knowledge soundness for the linear-weight specialization of Construction 5.1. Its fold error
relies on linearity. For a linear weight the round polynomial of each scalar round is quadratic,
and its claim error is `2 L / |F|` for the list bound `L`. [ACFY24], Theorem 5.2, charges
`d⋆ ℓ / |F|`, which is `3 ℓ / |F|` for these weights.

## Rescheduling

In [ACFY24], Construction 5.1, interaction step 2(d), the verifier draws the positions and
batching seed together. It reads the old word in decision step 2(b), after the final randomness.
The generic `levelStep` reads the old word between the position draw and the seed draw.
`ArkLib.ProofSystem.Whir.Instances.ACFY24Reschedule` relates the two schedules.

The eager script therefore splits the paper's single node of error `ε_shift` into two nodes.
The position draw has the miss error `(A / 2 ^ n) ^ t` of its `t` positions. The seed draw has
the batching error `L' (s + t) / |F|` of the `1 + s + t` claims under the list bound `L'` of the
next word. The two errors sum to `ε_shift`: Theorem 5.2 has one out-of-domain point (`s = 1`)
and `ε_shift = (1 - δ) ^ t + ℓ (t + 1) / |F|`, with `1 - δ = A / 2 ^ n`.

## Encoding differences

The transcript differs from [ACFY24] in three places of encoding. None of them changes a
decision of the verifier.

* **Sum-check messages.** For the round polynomial `c₀ + c₁ X + c₂ X²` of a scalar round with
  claimed sum `σ`, the prover sends `(c₀, c₁ + 2 c₀)` (`FoldingRound.scalar`). The verifier
  recovers `c₂ = σ - (c₁ + 2 c₀)` (`scalarFoldValue`), which builds the Σ-check
  `h(0) + h(1) = σ` into the encoding. Production verifiers send `(c₀, c₂)` with the codec
  `Sumcheck.Codec.omitCoeff 1`, and `scalarFoldValue_eq_omitCoeff_one` in
  `ArkLib/ProofSystem/Whir/FoldingRound/Scalar.lean` relates the two encodings.
* **Pre-challenge nodes.** Every scalar round starts with a pre-challenge node of type `PUnit`
  (`scalar_sampleablePreChal`), which [ACFY24] does not have. The node has error zero.
* **Logged checks.** The "batch arity" check always passes because every level batches
  exactly `1 + s + t` claims.

## Main definitions

* `Whir.ACFY24.acfy24WhirSpec.levelSamplers` and `Whir.ACFY24.acfy24WhirSpec.closeSampler`
  give the local draws.
* `Whir.ACFY24.acfy24LevelSpec` and `Whir.ACFY24.acfy24CloseSpec`: one level and the closing stage.
* `Whir.ACFY24.ACFY24Params` specifies the domains, sample counts and query counts.
* `Whir.ACFY24.ACFY24Cert` specifies a threshold and a list bound for each word of the protocol.
  The protocol and its completeness theorems take only `ACFY24Params`.
* `Whir.ACFY24.acfy24WhirSpec` and `Whir.ACFY24.acfy24Whir`: the parameters of the generic
  protocol and the protocol itself.
* `Whir.ACFY24.acfy24LevelBounds`, `Whir.ACFY24.acfy24CloseBounds` and
  `Whir.ACFY24.acfy24WhirBounds` group the search data and the proof estimates.
* `Whir.ACFY24.acfy24WhirErrors` gives the scalar agreement and sampling errors for each stage.
* `Whir.ACFY24.acfy24KnowledgeStateFunction` decodes the rows from agreeing columns.
* `Whir.ACFY24.acfy24ErrorSum`: the sum of the round-by-round errors, word by word. Its fold
  terms are the worst-case scalar errors `ReedSolomon.scalarMcaError`.
* `Whir.ACFY24.acfy24FoldBound` and `Whir.ACFY24.acfy24ErrorBound`: the proved bound on one fold
  error, and `acfy24ErrorSum` with every fold error replaced by it.
* `Whir.ACFY24.ACFY24Cert.Secure` requires a list-size certificate (`Whir.ListBoundCert`) for
  each word and a list bound of at most one after each level without out-of-domain samples.
* `Whir.ACFY24.smoothPathMap` routes queries to the smooth word for each commitment.
* `Whir.ACFY24.smoothVerify` is the query program on these smooth words.

## Main statements

* `Whir.ACFY24.simulate_smoothVerify` identifies its decision with the interleaved decision.
* `Whir.ACFY24.acfy24_perfectlyComplete`: perfect completeness.
* `Whir.ACFY24.acfy24_perfectlyComplete_constrained`: perfect completeness on the chart of a word
  of the constrained Reed–Solomon code ([ACFY24], Definition 4.5).
* `Whir.ACFY24.acfy24WhirSecurity`: the hypotheses of the generic security theorem hold under
  `ACFY24Cert.Secure`.
* `Whir.ACFY24.acfy24FoldErr_le_johnson` and `Whir.ACFY24.acfy24FoldErr_le_unique` bound the fold
  error under a Johnson and a unique-decoding certificate. `Whir.ACFY24.acfy24ErrorSum_le` bounds
  `acfy24ErrorSum` by the closed form `acfy24ErrorBound`.
* `Whir.ACFY24.acfy24_rbrKnowledgeSoundness`: round-by-round knowledge soundness for the
  linear-weight specialization of Construction 5.1 (compare [ACFY24], Theorem 5.2). It covers
  weights linear in the claimed value and not weights of higher degree in `Z`. The errors sum to
  at most `acfy24ErrorSum` along every path (`Whir.ACFY24.acfy24_rbrError_sum_le`).
* `Whir.ACFY24.acfy24_rbrKnowledgeSoundness_smooth`: the same statement with the input relation
  read through the chart as membership in the constrained Reed–Solomon code.
* `Whir.ACFY24.acfy24_whirExtract_eq` identifies the state function's output with `whirExtract`.
* `Whir.ACFY24.acfy24_fiatShamir_knowledgeSoundness` bounds the error after Fiat–Shamir by the
  state-restoration error `whirSRError`, which `Whir.ACFY24.acfy24_whirSRError_le` bounds by `Q`
  times the largest node error plus `acfy24ErrorSum`.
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
open ReedSolomon.HiddenDerivative (johnsonAgreement johnsonExceptionCount johnsonRhoMinus)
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
bits with the scalar round and commits to the folded message on the smooth domain `D'`. It then
draws `s` out-of-domain points of the `powMultilinear` code on `D'` together, draws `t`
independent positions, and batches the `1 + s + t` claims with the powers of one field
element. -/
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
  batchMode := .exact (BatchSchedule.power F (1 + s + t))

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

/-- WHIR starts from a word with `k` row bits and `c` code bits on a smooth domain of size
`2 ^ (k + n)`. The constructor `close D t` ends with the closing stage on the
domain `D` with `t` positions. The constructor
`level D p rest` runs one level from the domain `D` with the parameters `p`, and then `rest` from
the next smooth domain. -/
inductive ACFY24Params (F : Type) [Field F] : (k c n : ℕ) → Type
  /-- The closing stage on the smooth domain `D`. -/
  | close {k c n : ℕ} (D : SmoothCosetFftDomain (k + n) F) (queries : ℕ) :
      ACFY24Params F k c n
  /-- One level from the smooth domain `D`, then the parameters `rest` of the next word. -/
  | level {k k' c' n n' : ℕ} (D : SmoothCosetFftDomain (k + n) F) (p : ACFY24LevelParams)
      (rest : ACFY24Params F k' c' n') : ACFY24Params F k (k' + c') n

namespace ACFY24Params

/-- The smooth domain of the first word. -/
def domain : {k c n : ℕ} → ACFY24Params F k c n → SmoothCosetFftDomain (k + n) F
  | _, _, _, .close D _ => D
  | _, _, _, .level D _ _ => D

end ACFY24Params

/-- A threshold and candidate bound for every word, in the order of the protocol `P`.
The extractor uses the thresholds. The soundness proof also uses the list bounds. -/
inductive ACFY24Cert : {k c n : ℕ} → ACFY24Params F k c n → Type
  /-- The threshold and list bound for the last word. -/
  | close {k c n : ℕ} {D : SmoothCosetFftDomain (k + n) F} {t : ℕ} (A L : ℕ) :
      ACFY24Cert (.close (k := k) (c := c) (n := n) D t)
  /-- The threshold and list bound for the current word, followed by the remaining bounds. -/
  | level {k k' c' n n' : ℕ} {D : SmoothCosetFftDomain (k + n) F} {p : ACFY24LevelParams}
      {rest : ACFY24Params F k' c' n'} (A L : ℕ) (cs : ACFY24Cert rest) :
      ACFY24Cert (.level (k := k) (n := n) D p rest)

namespace ACFY24Cert

variable {k c n : ℕ} {P : ACFY24Params F k c n}

/-- The agreement threshold of the first word, in positions of the folded domain. -/
def thr : ACFY24Cert P → ℕ
  | .close A _ | .level A _ _ => A

/-- The list bound of the first word at its agreement threshold. -/
def list : ACFY24Cert P → ℕ
  | .close _ L | .level _ L _ => L

/-- Each code fits its folded domain and has a list-size certificate at degree `2 ^ c - 1`.
After a level without out-of-domain samples the next word has list bound at most one. -/
def Secure : {k c n : ℕ} → {P : ACFY24Params F k c n} → ACFY24Cert P → Prop
  | _, c, n, _, .close A L => c ≤ n ∧ ListBoundCert (2 ^ n) (2 ^ c - 1) A L
  | _, _, _, _, @ACFY24Cert.level _ _ _ k' c' n _ _ p _ A L cs =>
    k' + c' ≤ n ∧ ListBoundCert (2 ^ n) (2 ^ (k' + c') - 1) A L ∧
      (p.ood = 0 → cs.list ≤ 1) ∧ cs.Secure

/-- The first word has at most as many code bits as the folded domain has bits. -/
theorem Secure.le {cs : ACFY24Cert P} (h : cs.Secure) : c ≤ n := by
  cases cs with
  | close => exact h.1
  | level => exact h.1

end ACFY24Cert

end Params

/-! ## The protocol -/

section Protocol

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

/-- The generic protocol specification has one level per transition between smooth domains
and a closing stage on the last domain. -/
def acfy24WhirSpec : {k c n : ℕ} → (P : ACFY24Params F k c n) →
    WhirSpec F ⟨Fin (2 ^ n)⟩ k (foldedCode P.domain c)
  | k, c, n, .close D t =>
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

/-- Each smooth domain determines the local draws of the corresponding level. -/
instance acfy24WhirSpec.levelSamplers [SampleableType F] :
    {k c n : ℕ} → (P : ACFY24Params F k c n) → Levels.Sampleable (acfy24WhirSpec P).levels.Samplers
  | _, _, _, .close .. => ⟨PUnit.unit⟩
  | _, _, _, .level D p rest =>
    ⟨levelSpec.hasUniformChallenges (acfy24LevelSpec D rest.domain p.ood p.queries),
      (acfy24WhirSpec.levelSamplers rest).draws⟩

/-- The closing draws depend only on the last smooth domain and its query count. -/
instance acfy24WhirSpec.closeSampler [SampleableType F] :
    {k c n : ℕ} → (P : ACFY24Params F k c n) →
      HasUniformChallenges (closeSpec (acfy24WhirSpec P).close)
  | _, c, _, .close D t => closeSpec.hasUniformChallenges (acfy24CloseSpec (c := c) D t)
  | _, _, _, .level _ _ rest => acfy24WhirSpec.closeSampler rest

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
  | _, _, _, .close _ _ => .empty
  | _, _, _, @ACFY24Params.level _ _ _ k' _ _ n' _ _ rest =>
    (smoothBundle F (k' + n')).sum (smoothCommitments rest)

/-- Each level commits one word on the next domain. Its column queries use that domain's
fiber chart, independently of all earlier or later commitments. -/
def smoothLevelMaps : {k c n : ℕ} → (P : ACFY24Params F k c n) →
    MessageRoute (smoothCommitments P) (whirLevelsSpec (acfy24WhirSpec P).levels)
  | _, _, _, .close _ _ => fun _ => OracleMap.toEmpty _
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
  | k, c, n, .close D t =>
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

/-- The query program that answers the eager interleaved verifier's column queries from the
smooth input and smooth commitments. `simulate_smoothVerify` identifies the two decisions. -/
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
    fun _ => trivial⟩

/-- **The hypotheses of completeness** hold for every choice of parameters. -/
theorem acfy24_whirComplete : {k c n : ℕ} → (P : ACFY24Params F k c n) →
    WhirComplete (acfy24WhirSpec P) (2 ^ c)
  | _, c, _, .close D t => ⟨2 ^ c, rfl, acfy24CloseComplete (c := c) D t⟩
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
  estimates := ⟨fun _ => L, L'⟩

/-- The closing extractor uses the full row width. Each fold has list bound `L`. -/
def acfy24CloseBounds {k c n : ℕ} (D : SmoothCosetFftDomain (k + n) F) (t A L : ℕ) :
    CloseBounds (acfy24CloseSpec (c := c) D t) A where
  E := foldedEncoding D c
  estimates := ⟨2 ^ c - 1, fun _ => L⟩

/-- The encodings and thresholds for extraction, with the estimates for the security proof. -/
def acfy24WhirBounds : {k c n : ℕ} → (P : ACFY24Params F k c n) →
    (cs : ACFY24Cert P) → WhirBounds (acfy24WhirSpec P) cs.thr
  | _, _, _, _, @ACFY24Cert.close _ _ _ c _ D t A L =>
    { levels := ()
      close := acfy24CloseBounds (c := c) D t A L }
  | _, _, _, _, @ACFY24Cert.level _ _ _ _ c' _ _ D p rest A L tail =>
    { levels := ⟨tail.thr, acfy24LevelBounds (c' := c') D rest.domain p.ood p.queries A
        L tail.thr tail.list, (acfy24WhirBounds rest tail).levels⟩
      close := (acfy24WhirBounds rest tail).close }

/-- **The fold error of round `j`** of a word with `c` code bits on the folded domain of `D`,
with the threshold `A` before `k` folds. It is the scalar mutual correlated agreement error of
the affine combiner (`ReedSolomon.scalarMcaError`) at degree `2 ^ c - 1` and the threshold of
round `j`. -/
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

/-- The closing stage has its own errors. The levels start at index zero in protocol order. -/
noncomputable def acfy24WhirErrors : {k c n : ℕ} → (P : ACFY24Params F k c n) →
    ACFY24Cert P → WhirErrors
  | _, _, _, _, @ACFY24Cert.close _ _ _ c _ D t A _ =>
    { close := acfy24StageErrors D c t A
      levels := fun _ => { foldErr := fun _ => 0, missErr := 0 } }
  | _, _, _, _, @ACFY24Cert.level _ _ _ k' c' _ _ D p rest A _ tail =>
    { close := (acfy24WhirErrors rest tail).close
      levels := fun
        | 0 => acfy24StageErrors D (k' + c') p.queries A
        | i + 1 => (acfy24WhirErrors rest tail).levels i }

/-- When the code fits the folded domain and has a certified list bound, the scalar folds
and independent position queries meet the closing stage's error and list bounds. -/
theorem acfy24CloseSecurity {k c n : ℕ} (D : SmoothCosetFftDomain (k + n) F) (t A L : ℕ)
    (hc : c ≤ n) (hcert : ListBoundCert (2 ^ n) (2 ^ c - 1) A L) :
    CloseSecurity (acfy24CloseSpec (c := c) D t) (acfy24CloseBounds (c := c) D t A L)
      (acfy24StageErrors D c t A) := by
  have hR := FoldingRound.scalar_securityProperties (foldedEncoding D c)
  let : Subsingleton (FoldingRound.scalar F (Fin (2 ^ n)) c).PreChal :=
    inferInstanceAs (Subsingleton PUnit.{1})
  have hcard : 2 ^ c ≤ Fintype.card (Fin (2 ^ n)) := by
    rw [Fintype.card_fin]
    exact Nat.pow_le_pow_right (by decide) hc
  have hthr : 2 ^ c ≤ A := by
    have := hcert.lt (Nat.two_pow_pos n)
    have := Nat.two_pow_pos c
    omega
  refine {
    threshold := fun _ _ => hthr
    encoding := rfl
    dom := rfl
    claimSoundness := fun j _ => hR.claimSoundness j
    mca := fun j _ => FoldingRound.McaBoundAt.of_subsingleton
      (FoldingRound.scalar F (Fin (2 ^ n)) c) (FoldingRound.scalar_mcaBound_scalarMcaError _ j _ _)
    lift := fun j _ => FoldingRound.SupportedLift.full _ (foldedEncoding D c) j _ _
      (Nat.sub_add_cancel (Nat.two_pow_pos c)) hcard
      (FoldingRound.RowLiftCompat.of_growth_zero (hR.complete j) rfl)
      (hR.nonExceptionalWitnessLift j _ _)
    foldList := fun j _ _ => ListBoundCert.card_candidates_le (foldedEncoding D c) hcard
      (by rwa [Fintype.card_fin]) (j + 1) _
    miss := ?_
    zeroEvading := trivial
    reachable := fun _ _ _ _ _ => trivial }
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
    (hc' : c' ≤ n') (hcert : ListBoundCert (2 ^ n) (2 ^ (k' + c') - 1) A L)
    (hcert' : ListBoundCert (2 ^ n') (2 ^ c' - 1) A' L') (hs : s = 0 → L' ≤ 1) :
    LevelSecurity (acfy24LevelSpec (c' := c') D D' s t)
      (acfy24LevelBounds (c' := c') D D' s t A L A' L')
      (acfy24StageErrors D (k' + c') t A) := by
  have h := acfy24CloseSecurity D t A L hc hcert
  have hR := FoldingRound.scalar_securityProperties (foldedEncoding D (k' + c'))
  exact {
    threshold := h.threshold
    encoding := h.encoding
    dom := h.dom
    card := by rw [Fintype.card_fin]; exact Nat.pow_le_pow_right (by decide) hc
    claimSoundness := h.claimSoundness
    mca := h.mca
    witnessLift := fun j _ => hR.nonExceptionalWitnessLift j _ _
    rowLift := fun j _ => FoldingRound.RowLiftCompat.of_growth_zero (hR.complete j) rfl
    foldList := h.foldList
    newList := ListBoundCert.card_candidates_le (foldedEncoding D' c')
      (by rw [Fintype.card_fin]; exact Nat.pow_le_pow_right (by decide) hc')
      (by rwa [Fintype.card_fin]) k'
    unique := hs
    coversIdx := fun _ _ => List.mem_singleton.mpr rfl
    collision := fun _ => OutOfDomainSample.powMultilinear_collisionBound _ _
    miss := h.miss
    zeroEvading := BatchSchedule.power_isZeroEvading _
    reachable := fun _ _ _ => trivial }

/-- A secure certificate establishes the hypotheses of the generic security theorem. -/
theorem acfy24WhirSecurity {k c n : ℕ} (P : ACFY24Params F k c n)
    (cs : ACFY24Cert P) (h : cs.Secure) :
    WhirSecurity (acfy24WhirSpec P) (acfy24WhirBounds P cs) (acfy24WhirErrors P cs) := by
  induction cs with
  | @close _ _ _ D t A L => exact ⟨trivial, acfy24CloseSecurity D t A L h.1 h.2⟩
  | @level _ _ c' _ n' D p rest A L tail ih =>
    have hr := h.2.2.2
    have hcert : ListBoundCert (2 ^ n') (2 ^ c' - 1) tail.thr tail.list := by
      cases tail with
      | close => exact hr.2
      | level => exact hr.2.1
    exact ⟨⟨acfy24LevelSecurity D rest.domain p.ood p.queries A L tail.thr tail.list
      h.1 hr.le h.2.1 hcert h.2.2.1, (ih hr).levels⟩, (ih hr).close⟩

/-! ## The errors -/

/-- **The fold errors of a word** with `k` row bits and `c` code bits on the folded domain of `D`,
with the threshold `A` and the list bound `L`: `k` rounds, each with the scalar mutual correlated
agreement error and the claim error `2 L / |F|` of the scalar round. The mutual correlated
agreement term is the worst-case error `ReedSolomon.scalarMcaError` itself.
`acfy24FoldErrorSum_le` bounds the sum by the closed form `acfy24FoldBoundSum`. -/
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
noncomputable def acfy24ErrorSum : {k c n : ℕ} → (P : ACFY24Params F k c n) →
    ACFY24Cert P → ℝ≥0∞
  | _, _, _, _, @ACFY24Cert.close _ _ _ c n D t A L =>
    acfy24FoldErrorSum D c A L + acfy24MissErr n t A
  | _, _, _, _, @ACFY24Cert.level _ _ _ k' c' n _ D p rest A L tail =>
    acfy24FoldErrorSum D (k' + c') A L +
      ENNReal.ofReal (((tail.list.choose 2 * (2 ^ (k' + c') - 1) ^ p.ood : ℕ) : ℝ) /
        (Fintype.card F : ℝ) ^ p.ood) +
      acfy24MissErr n p.queries A +
      tail.list * ENNReal.ofReal (((p.ood + p.queries : ℕ) : ℝ) / Fintype.card F) +
      acfy24ErrorSum rest tail

/-- **The sum of the errors of the generic protocol** is `acfy24ErrorSum`, the sum word by word.
Its fold terms are worst-case scalar errors. `acfy24ErrorSum_le` bounds them in closed form. -/
theorem acfy24_whirErrorSum {k c n : ℕ} (P : ACFY24Params F k c n) (cs : ACFY24Cert P) :
    whirErrorSum (acfy24WhirSpec P) (acfy24WhirBounds P cs) (acfy24WhirErrors P cs) =
      acfy24ErrorSum P cs := by
  induction cs with
  | @close k c n D t A L =>
    change 0 + (_ + acfy24MissErr n t A + 0 + 0) = acfy24FoldErrorSum D c A L + _
    rw [zero_add, add_zero, add_zero]
    exact congrArg (· + acfy24MissErr n t A) (sum_fold_errors D c t A L)
  | @level k k' c' n n' D p rest A L tail ih =>
    change (levelErrorSum _ (acfy24LevelBounds (c' := c') D rest.domain p.ood p.queries
      A L tail.thr tail.list) (acfy24StageErrors D (k' + c') p.queries A) + _) + _ = _
    rw [add_assoc, acfy24ErrorSum, ← ih]
    refine congrArg (· + whirErrorSum (acfy24WhirSpec rest) (acfy24WhirBounds rest tail)
      (acfy24WhirErrors rest tail)) ?_
    simp only [levelErrorSum, acfy24LevelBounds, levelBatchError, acfy24LevelSpec,
      sum_fold_errors, oodStageErrorSum, OutOfDomainSample.collisionProbBound,
      OutOfDomainSample.block_maxCollisions, OutOfDomainSample.powMultilinear,
      OutOfDomainSample.ofProductEncoding_maxCollisions, Fintype.card_fun, Fintype.card_fin,
      batchError, evasionError, BatchSchedule.power_evasionProbBound,
      Rat.cast_div, Rat.cast_natCast, Rat.cast_pow, Nat.cast_pow, add_assoc,
      Nat.add_sub_cancel_left]
    rfl

/-- **The errors along a path** sum to at most `acfy24ErrorSum`. -/
theorem acfy24_rbrError_sum_le {k c n : ℕ} (P : ACFY24Params F k c n) (cs : ACFY24Cert P)
    (path : FreeM.Path (whirSpec (acfy24WhirSpec P))) :
    ∑ c ∈ challengeNodesOn oracleRoles (whirSpec (acfy24WhirSpec P)) path,
        whirRbrError (acfy24WhirSpec P) (acfy24WhirBounds P cs) (acfy24WhirErrors P cs) c ≤
      acfy24ErrorSum P cs :=
  (whirRbrError_sum_le _ _ _ path).trans_eq (acfy24_whirErrorSum P cs)

/-! ## Bounds on the errors -/

/-- **The proved bound on one fold error** of a word of degree `d` on a folded domain of `N`
points at the threshold `A`, over a field of `q` elements. In the unique-decoding range
`N + d < 2 A` with `d + 2 ≤ N`, it is `N / q` (`acfy24FoldErr_le_unique`). Otherwise, if
`1 ≤ d`, `d + 2 ≤ N` and `d N < A ^ 2`, it is the Johnson bound `min 1 (E / q)` with the largest
slack `η = A / N - √ρ₋` that the threshold admits (`acfy24FoldErr_le_johnson`). In all other cases
it is `1`. -/
noncomputable def acfy24FoldBound (q N d A : ℕ) : ℝ≥0∞ :=
  if N + d < 2 * A ∧ d + 2 ≤ N then ENNReal.ofReal ((N : ℝ) / q)
  else if 1 ≤ d ∧ d + 2 ≤ N ∧ d * N < A ^ 2 then
    min 1 (ENNReal.ofReal (johnsonExceptionCount N d A
      ((A : ℝ) / N - √(johnsonRhoMinus N d)) / q))
  else 1

/-- **The bound on the fold errors of a word** with `k` row bits and `c` code bits on a folded
domain of `2 ^ n` points, with the threshold `A` and the list bound `L`: `acfy24FoldErrorSum` with
the scalar mutual correlated agreement error replaced by `acfy24FoldBound`. -/
noncomputable def acfy24FoldBoundSum (q k c n A L : ℕ) : ℝ≥0∞ :=
  k * (acfy24FoldBound q (2 ^ n) (2 ^ c - 1) A + L * 2 / q)

/-- **A closed-form bound on the sum of the errors**: `acfy24ErrorSum` with the fold errors of
each word replaced by `acfy24FoldBoundSum`. Each term depends on the protocol, the certificate
and the field size (`acfy24ErrorSum_le`). -/
noncomputable def acfy24ErrorBound : {k c n : ℕ} → (P : ACFY24Params F k c n) →
    ACFY24Cert P → ℝ≥0∞
  | _, _, _, _, @ACFY24Cert.close _ _ k c n _ t A L =>
    acfy24FoldBoundSum (Fintype.card F) k c n A L + acfy24MissErr n t A
  | _, _, _, _, @ACFY24Cert.level _ _ k k' c' n _ _ p rest A L tail =>
    acfy24FoldBoundSum (Fintype.card F) k (k' + c') n A L +
      ENNReal.ofReal (((tail.list.choose 2 * (2 ^ (k' + c') - 1) ^ p.ood : ℕ) : ℝ) /
        (Fintype.card F : ℝ) ^ p.ood) +
      acfy24MissErr n p.queries A +
      tail.list * ENNReal.ofReal (((p.ood + p.queries : ℕ) : ℝ) / Fintype.card F) +
      acfy24ErrorBound rest tail

/-- The fold error of round `j` is the scalar error at the threshold `A`, since the scalar round
loses no agreement. -/
private theorem acfy24FoldErr_eq {k n : ℕ} (D : SmoothCosetFftDomain (k + n) F) (c A j : ℕ) :
    acfy24FoldErr D c A j =
      ReedSolomon.scalarMcaError (foldedDomain D : Fin (2 ^ n) ↪ F) (2 ^ c - 1) A 0 := by
  simp [acfy24FoldErr, foldThr]

section ErrorBounds

variable [SampleableType F]

/-- The scalar error at threshold `A` is the affine-line MCA error at radius `1 - A / N`. -/
private theorem scalarMcaError_eq_mcaError {N : ℕ} (domain : Fin N ↪ F) (hN : 0 < N)
    (d A : ℕ) :
    ReedSolomon.scalarMcaError domain d A 0 =
      CoreDefinitions.mcaError (CoreDefinitions.AffineLineGenerator F)
        (ReedSolomon.code domain (d + 1))
        (1 - (A : ℝ) / N) := by
  have hNR : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  refine ReedSolomon.scalarMcaError_zero_eq_mcaError domain d A _ ?_
  rw [Fintype.card_fin, sub_sub_cancel, mul_div_cancel₀ _ hNR, Nat.ceil_natCast]

/-- **The scalar error under a Johnson certificate.** If the threshold `A` is at least
`(√ρ₋ + η) N` for some `η > 0`, the scalar error is at most the Johnson bound
(`ReedSolomon.mcaError_affineLine_johnson_le`). -/
private theorem scalarMcaError_le_johnson {N : ℕ} (domain : Fin N ↪ F) {d A : ℕ} {η : ℝ}
    (hη : 0 < η) (hd : 1 ≤ d) (hdN : d ≤ N - 2) (hA : johnsonAgreement N d η * N ≤ A) :
    ReedSolomon.scalarMcaError domain d A 0 ≤
      min 1 (ENNReal.ofReal (johnsonExceptionCount N d ⌈johnsonAgreement N d η * N⌉₊ η /
        (Fintype.card F : ℝ))) := by
  have hN : 0 < N := by omega
  have hNR : (0 : ℝ) < N := by exact_mod_cast hN
  rw [scalarMcaError_eq_mcaError domain hN]
  refine (CoreDefinitions.mcaError_mono _ _ ?_).trans
    (ReedSolomon.mcaError_affineLine_johnson_le domain hd hdN hη)
  have : johnsonAgreement N d η ≤ (A : ℝ) / N := (le_div_iff₀ hNR).mpr hA
  linarith

/-- **The scalar error in the unique-decoding range.** If `N + d < 2 A` and `d + 2 ≤ N`, the
radius `1 - A / N` is at most the relative unique-decoding radius `(N - d - 1) / (2 N)`, and the
scalar error is at most `N / q` (`ProximityGap.rs_mcaError_le_of_le_relUDR`). -/
private theorem scalarMcaError_le_unique {N : ℕ} (domain : Fin N ↪ F) {d A : ℕ}
    (hA : N + d < 2 * A) (hdN : d + 2 ≤ N) :
    ReedSolomon.scalarMcaError domain d A 0 ≤ ENNReal.ofReal ((N : ℝ) / Fintype.card F) := by
  have hN : 0 < N := by omega
  have hNR : (0 : ℝ) < N := by exact_mod_cast hN
  rw [scalarMcaError_eq_mcaError domain hN]
  have hrel := ReedSolomon.relativeUniqueDecodingRadius_RS_eq (α := domain) (n := d + 1)
    (by rw [Fintype.card_fin]; omega)
  obtain ⟨δ, hδdef⟩ : ∃ δ, Code.relativeUniqueDecodingRadius (ι := Fin N) (F := F)
      (C := ReedSolomon.code domain (d + 1)) = δ := ⟨_, rfl⟩
  rw [hδdef] at hrel
  have hfrac : ((d + 1 : ℕ) : NNReal) / (Fintype.card (Fin N) : NNReal) ≤ 1 := by
    rw [Fintype.card_fin]
    exact div_le_one_of_le₀ (by exact_mod_cast (by omega : d + 1 ≤ N)) (Nat.cast_nonneg _)
  have hδ : (δ : ℝ) = (1 - ((d : ℝ) + 1) / N) / 2 := by
    rw [hrel, NNReal.coe_div, NNReal.coe_sub hfrac]
    simp [Fintype.card_fin]
  have hlt : ((d : ℝ) + 1) / N < 1 :=
    (div_lt_one hNR).mpr (by exact_mod_cast (by omega : d + 1 < N))
  have hpos : 0 < δ := by
    rw [← NNReal.coe_pos, hδ]
    exact div_pos (by linarith) two_pos
  have hAR : (N : ℝ) + d + 1 ≤ 2 * A := by exact_mod_cast (by omega : N + d + 1 ≤ 2 * A)
  have hle : 1 - (A : ℝ) / N ≤ δ := by
    rw [hδ]
    have key : (1 - ((d : ℝ) + 1) / N) / 2 - (1 - (A : ℝ) / N) =
        (2 * A - N - d - 1) / (2 * N) := by
      field_simp
      ring
    have : 0 ≤ (2 * (A : ℝ) - N - d - 1) / (2 * N) :=
      div_nonneg (by linarith) (by positivity)
    linarith
  refine (CoreDefinitions.mcaError_mono _ _ hle).trans
    ((ProximityGap.rs_mcaError_le_of_le_relUDR hpos hδdef.ge).trans_eq ?_)
  rw [Fintype.card_fin, ENNReal.ofReal, Real.toNNReal_div (Nat.cast_nonneg _),
    Real.toNNReal_natCast, Real.toNNReal_natCast]

/-- **The scalar error at the largest Johnson slack.** If `1 ≤ d`, `d + 2 ≤ N` and `d N < A ^ 2`,
the slack `η = A / N - √ρ₋` is positive and puts the Johnson threshold `⌈(√ρ₋ + η) N⌉` at exactly
`A`, so `scalarMcaError_le_johnson` applies. -/
private theorem scalarMcaError_le_johnson_slack {N : ℕ} (domain : Fin N ↪ F) {d A : ℕ}
    (hd : 1 ≤ d) (hdN : d + 2 ≤ N) (hsq : d * N < A ^ 2) :
    ReedSolomon.scalarMcaError domain d A 0 ≤
      min 1 (ENNReal.ofReal (johnsonExceptionCount N d A
        ((A : ℝ) / N - √(johnsonRhoMinus N d)) / Fintype.card F)) := by
  have hN : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hApos : 0 < A := by
    rcases Nat.eq_zero_or_pos A with h | h
    · simp [h] at hsq
    · exact h
  have hAN : (0 : ℝ) < (A : ℝ) / N := div_pos (by exact_mod_cast hApos) hN
  have hη : 0 < (A : ℝ) / N - √(johnsonRhoMinus N d) := by
    rw [sub_pos, Real.sqrt_lt' hAN, johnsonRhoMinus, div_pow,
      div_lt_div_iff₀ hN (by positivity)]
    have h' : ((d * N : ℕ) : ℝ) < ((A ^ 2 : ℕ) : ℝ) := by exact_mod_cast hsq
    push_cast at h'
    nlinarith
  have hja : johnsonAgreement N d ((A : ℝ) / N - √(johnsonRhoMinus N d)) * N = A := by
    rw [johnsonAgreement, add_sub_cancel, div_mul_cancel₀ _ hN.ne']
  have h := scalarMcaError_le_johnson domain hη hd (by omega) hja.le
  rwa [hja, Nat.ceil_natCast] at h

/-- **The fold error under a Johnson certificate.** If the threshold `A` is at least
`(√ρ₋ + η) 2 ^ n` for some `η > 0`, where `ρ₋ = (2 ^ c - 1) / 2 ^ n`, and
`1 ≤ 2 ^ c - 1 ≤ 2 ^ n - 2`, then the fold error of every round is at most
`min 1 (E / |F|)`, where `E` is `johnsonExceptionCount` at the threshold `⌈(√ρ₋ + η) 2 ^ n⌉`. -/
theorem acfy24FoldErr_le_johnson {k n c : ℕ} (D : SmoothCosetFftDomain (k + n) F) {A : ℕ}
    (j : ℕ) {η : ℝ} (hη : 0 < η) (hc : 1 ≤ 2 ^ c - 1) (hcn : 2 ^ c - 1 ≤ 2 ^ n - 2)
    (hA : johnsonAgreement (2 ^ n) (2 ^ c - 1) η * (2 ^ n : ℕ) ≤ A) :
    acfy24FoldErr D c A j ≤
      min 1 (ENNReal.ofReal
        (johnsonExceptionCount (2 ^ n) (2 ^ c - 1)
          ⌈johnsonAgreement (2 ^ n) (2 ^ c - 1) η * (2 ^ n : ℕ)⌉₊ η /
            (Fintype.card F : ℝ))) := by
  rw [acfy24FoldErr_eq]
  exact scalarMcaError_le_johnson _ hη hc hcn hA

/-- **The fold error under a unique-decoding certificate.** If `2 ^ n + (2 ^ c - 1) < 2 A` and
`c < n`, the fold error of every round is at most `2 ^ n / |F|`. -/
theorem acfy24FoldErr_le_unique {k n c : ℕ} (D : SmoothCosetFftDomain (k + n) F) {A : ℕ}
    (j : ℕ) (hA : 2 ^ n + (2 ^ c - 1) < 2 * A) (hc : c < n) :
    acfy24FoldErr D c A j ≤ ENNReal.ofReal (((2 ^ n : ℕ) : ℝ) / Fintype.card F) := by
  rw [acfy24FoldErr_eq]
  have := Nat.pow_lt_pow_right (by decide : 1 < 2) hc
  have := Nat.two_pow_pos c
  exact scalarMcaError_le_unique _ hA (by omega)

/-- **Every fold error is at most `acfy24FoldBound`.** The unique-decoding case is
`acfy24FoldErr_le_unique`. The Johnson case is `acfy24FoldErr_le_johnson` with
`η = A / 2 ^ n - √ρ₋`, which is positive when `(2 ^ c - 1) 2 ^ n < A ^ 2` and puts the threshold
`⌈(√ρ₋ + η) 2 ^ n⌉` at exactly `A`. -/
theorem acfy24FoldErr_le_foldBound {k n : ℕ} (D : SmoothCosetFftDomain (k + n) F) (c A j : ℕ) :
    acfy24FoldErr D c A j ≤ acfy24FoldBound (Fintype.card F) (2 ^ n) (2 ^ c - 1) A := by
  rw [acfy24FoldErr_eq]
  unfold acfy24FoldBound
  split_ifs with hU hJ
  · exact scalarMcaError_le_unique _ hU.1 hU.2
  · exact scalarMcaError_le_johnson_slack _ hJ.1 hJ.2.1 hJ.2.2
  · exact ReedSolomon.scalarMcaError_le_one _ _ _ _

/-- **The fold errors of a word are at most `acfy24FoldBoundSum`.** -/
theorem acfy24FoldErrorSum_le {k n : ℕ} (D : SmoothCosetFftDomain (k + n) F) (c A L : ℕ) :
    acfy24FoldErrorSum D c A L ≤ acfy24FoldBoundSum (Fintype.card F) k c n A L := by
  unfold acfy24FoldErrorSum acfy24FoldBoundSum
  gcongr
  simpa [acfy24FoldErr_eq] using acfy24FoldErr_le_foldBound D c A 0

/-- **The closed-form bound on the sum of the errors.** `acfy24ErrorSum` is at most
`acfy24ErrorBound`, whose fold terms are the proved bounds `acfy24FoldBound`. -/
theorem acfy24ErrorSum_le {k c n : ℕ} (P : ACFY24Params F k c n) (cs : ACFY24Cert P) :
    acfy24ErrorSum P cs ≤ acfy24ErrorBound P cs := by
  induction cs with
  | @close _ _ _ D t A L =>
    simp only [acfy24ErrorSum, acfy24ErrorBound]
    gcongr
    exact acfy24FoldErrorSum_le D _ _ _
  | @level _ _ _ _ _ D p rest A L tail ih =>
    simp only [acfy24ErrorSum, acfy24ErrorBound]
    gcongr
    exact acfy24FoldErrorSum_le D _ _ _

end ErrorBounds

/-! ## Knowledge soundness -/

/-- At each scalar fold, the state function decodes all rows from the first `2 ^ c` agreeing
columns, where `c` is the number of code bits at that stage. -/
def acfy24KnowledgeStateFunction {k c n : ℕ} (P : ACFY24Params F k c n)
    (cs : ACFY24Cert P) (h : cs.Secure) :
    (oracleVerifier (acfy24Whir P)).KnowledgeStateFunction (W := fun _ _ => Unit)
      (whirInRel (foldedCode P.domain c) k cs.thr)
      (fun _ _ => whirOutRel (acfy24WhirSpec P).close.terminalMode) :=
  whirKnowledgeStateFunction (acfy24WhirSpec P) (acfy24WhirBounds P cs)
    (acfy24WhirErrors P cs).mark (acfy24WhirSecurity P cs h).terminal

/-- On every transcript, the state function returns the result of the computable WHIR decoder. -/
theorem acfy24_whirExtract_eq {k c n : ℕ} (P : ACFY24Params F k c n)
    (cs : ACFY24Cert P) (h : cs.Secure)
    (x : ExtractInput F ⟨Fin (2 ^ n)⟩ k c) (tr : OracleTranscript (whirSpec (acfy24WhirSpec P)))
    (w : Unit) :
    (acfy24KnowledgeStateFunction P cs h).extractAlong x tr w =
      some (whirExtract (acfy24WhirSpec P) (acfy24WhirBounds P cs) x tr w) :=
  whirKnowledgeStateFunction_extractAlong _ _ (acfy24WhirErrors P cs).mark
    (acfy24WhirSecurity P cs h).terminal x tr w

variable [SampleableType F]

/-- The state function meets the error bound at each challenge. -/
theorem acfy24KnowledgeStateFunction_locallyBounded {k c n : ℕ} (P : ACFY24Params F k c n)
    (cs : ACFY24Cert P) (h : cs.Secure) :
    KnowledgeStateFunction.LocallyBounded
      (acfy24KnowledgeStateFunction P cs h)
      ⟨uniformDraw (whirSpec (acfy24WhirSpec P))⟩
      (whirRbrError (acfy24WhirSpec P) (acfy24WhirBounds P cs) (acfy24WhirErrors P cs)) :=
  whirKnowledgeStateFunction_locallyBounded _ _ _ (acfy24WhirSecurity P cs h)

/-- **Round-by-round knowledge soundness for the linear-weight specialization of
Construction 5.1** (compare [ACFY24], Theorem 5.2).
With uniform challenges, the eager interleaved verifier
is round-by-round knowledge sound from `whirInRel` at the first word's threshold to `whirOutRel`.
The claims have weights linear in the claimed value (`ŵ = Z · Ŵ`). Weights of higher degree in
`Z` are not covered, and the claim error `2 L / |F|` of each fold relies on linearity. The node
errors use the proved scalar agreement bound for the affine combiner and sum to at most
`acfy24ErrorSum` along every path. The paper's node `ε_shift` appears as two nodes, the
position draw and the seed draw, whose errors sum to `ε_shift`. -/
theorem acfy24_rbrKnowledgeSoundness {k c n : ℕ} (P : ACFY24Params F k c n)
    (cs : ACFY24Cert P) (h : cs.Secure) :
    (oracleVerifier (acfy24Whir P)).rbrKnowledgeSoundness
      (whirInRel (foldedCode P.domain c) k cs.thr)
      (fun _ _ => whirOutRel (acfy24WhirSpec P).close.terminalMode)
      (whirRbrError (acfy24WhirSpec P) (acfy24WhirBounds P cs) (acfy24WhirErrors P cs)) :=
  (OracleVerifier.rbrKnowledgeSoundnessUsing_iff_exists_locallyBounded ..).mpr
    ⟨_, acfy24KnowledgeStateFunction_locallyBounded P cs h⟩

/-- **Round-by-round knowledge soundness with the smooth input relation.** This theorem uses
the same eager interleaved verifier as `acfy24_rbrKnowledgeSoundness`, with the input relation
transported through the chart (`SmoothRel`). The smooth codeword of the extracted message lies
in the constrained Reed–Solomon code of the claim. Its block distance from the smooth word of
the oracle is at most `2 ^ n - cs.thr`. -/
theorem acfy24_rbrKnowledgeSoundness_smooth {k c n : ℕ} (P : ACFY24Params F k c n)
    (cs : ACFY24Cert P) (h : cs.Secure) :
    (oracleVerifier (acfy24Whir P)).rbrKnowledgeSoundness
      (fun x m => SmoothRel P.domain c cs.thr (x.1, smoothWord P.domain x.2) m)
      (fun _ _ => whirOutRel (acfy24WhirSpec P).close.terminalMode)
      (whirRbrError (acfy24WhirSpec P) (acfy24WhirBounds P cs) (acfy24WhirErrors P cs)) := by
  have he : whirInRel (foldedCode P.domain c) k cs.thr =
      fun x m => SmoothRel P.domain c cs.thr (x.1, smoothWord P.domain x.2) m :=
    funext fun x => funext fun m => propext (whirInRel_iff_smoothRel P.domain h.le cs.thr x m)
  exact he ▸ acfy24_rbrKnowledgeSoundness P cs h

/-- With uniform challenges, the straight-line extractor achieves classical knowledge
soundness with error at most `acfy24ErrorSum` for every output relation that implies `whirOutRel`.
On transcript `tr`, each execution costs at most
`whirExtractCostBound (acfy24WhirSpec P) tr` in the WHIR arithmetic cost model. -/
theorem acfy24_nonAdaptiveKnowledgeSoundnessWithResources {k c n : ℕ} (P : ACFY24Params F k c n)
    (cs : ACFY24Cert P) (h : cs.Secure)
    {ProverOut WitOut : OracleTranscript (whirSpec (acfy24WhirSpec P)) → Type}
    {DecodedWit : Type}
    (outputRelation : Set (ExtractOutput (acfy24WhirSpec P) × DecodedWit))
    (houtRel : ∀ z ∈ outputRelation, whirOutRel (acfy24WhirSpec P).close.terminalMode z.1 ())
    (dec : Extractor.OutputDecoder (roles := oracleRoles) (ProverOut := ProverOut)
      (WitOut := WitOut) (ExtractOutput (acfy24WhirSpec P)) DecodedWit) :
    (oracleVerifier (acfy24Whir P)).nonAdaptiveKnowledgeSoundnessWithResources
      (.ofStateless ⟨uniformDraw (whirSpec (acfy24WhirSpec P))⟩)
      {z | whirInRel (foldedCode P.domain c) k cs.thr z.1 z.2} outputRelation dec
      (whirStraightLineExtractor (acfy24WhirSpec P) (acfy24WhirBounds P cs)
        (acfy24WhirErrors P cs).mark (acfy24WhirSecurity P cs h).terminal)
      (acfy24ErrorSum P cs)
      (whirStraightLineProgram (acfy24WhirSpec P) (acfy24WhirBounds P cs)
        (acfy24WhirErrors P cs).mark (acfy24WhirSecurity P cs h).terminal)
      (fun _ tr => whirExtractCostBound (acfy24WhirSpec P) tr) := by
  rw [← acfy24_whirErrorSum]
  exact whir_nonAdaptiveKnowledgeSoundnessWithResources_le _ _ _
    (acfy24WhirSecurity P cs h) outputRelation houtRel dec

omit [SampleableType F] in
/-- **The state-restoration error of ACFY24.** At query budget `Q`, the error `whirSRError` of the
instance is at most `Q` times the largest node error plus `acfy24ErrorSum P cs`, which
`acfy24ErrorSum_le` bounds by the closed form `acfy24ErrorBound P cs`. -/
theorem acfy24_whirSRError_le {k c n : ℕ} (P : ACFY24Params F k c n) (cs : ACFY24Cert P)
    (Q : ℕ) :
    whirSRError (acfy24WhirSpec P) (acfy24WhirBounds P cs) (acfy24WhirErrors P cs) Q ≤
      Q * (⨆ ch, whirRbrError (acfy24WhirSpec P) (acfy24WhirBounds P cs)
        (acfy24WhirErrors P cs) ch) +
        acfy24ErrorSum P cs :=
  (whirSRError_le_errorSum _ _ _ Q).trans_eq (by rw [acfy24_whirErrorSum])

/-- **Measured state-restoration knowledge soundness.** In the state-restoration game, the
extractor has error `whirSRError` at every query budget `Q`: `Q` times the largest node error plus
the largest sum of node errors along a path, which `acfy24_whirSRError_le` bounds. Its program
costs at most `whirMoveBudget (acfy24WhirSpec P) (whirMoves (acfy24WhirSpec P))` on each completed
view. -/
theorem acfy24_srKnowledgeSoundnessWithResources {k c n : ℕ} (P : ACFY24Params F k c n)
    (cs : ACFY24Cert P) (h : cs.Secure)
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
    (hcounts : ∀ key, counts (.inr (.inr key))) :
    (oracleVerifier (acfy24Whir P)).toPlain.srKnowledgeSoundnessWithResources
      (Out := Payload) world counts {z | whirInRel (foldedCode P.domain c) k cs.thr z.1 z.2}
      outputRelation statement witness readWitness
      (whirSRExtractor (acfy24WhirSpec P) (acfy24WhirBounds P cs)
        (acfy24WhirErrors P cs).mark (acfy24WhirSecurity P cs h).terminal)
      (whirSRError (acfy24WhirSpec P) (acfy24WhirBounds P cs) (acfy24WhirErrors P cs))
      (whirSRProgram (acfy24WhirSpec P) (acfy24WhirBounds P cs)
        (acfy24WhirErrors P cs).mark (acfy24WhirSecurity P cs h).terminal)
      (fun _ _ => whirMoveBudget (acfy24WhirSpec P) (whirMoves (acfy24WhirSpec P))) :=
  whir_srKnowledgeSoundnessWithResources _ _ _ (acfy24WhirSecurity P cs h) houtRel world hcounts

/-- **Fiat–Shamir knowledge soundness.** The Fiat–Shamir transform of the plain verifier of
`acfy24Whir` has one extractor with error `whirSRError` at every query budget `Q`, for every
output relation that implies `whirOutRel`. `acfy24_whirSRError_le` bounds the error. -/
theorem acfy24_fiatShamir_knowledgeSoundness {k c n : ℕ} (P : ACFY24Params F k c n)
    (cs : ACFY24Cert P) (h : cs.Secure)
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
    (hcounts : ∀ key, counts (.inr (.inr key))) :
    NARG.Verifier.knowledgeSoundness (oracleVerifier (acfy24Whir P)).toPlain.fiatShamir
      (world.prod (.cached _)) counts {z | whirInRel (foldedCode P.domain c) k cs.thr z.1 z.2}
      outputRelation dec
      (whirSRError (acfy24WhirSpec P) (acfy24WhirBounds P cs) (acfy24WhirErrors P cs)) :=
  whir_fiatShamir_knowledgeSoundness _ _ _ (acfy24WhirSecurity P cs h) houtRel world dec hcounts

/-- **Measured Fiat–Shamir knowledge soundness.** The Fiat–Shamir extractor has error
`whirSRError` at every query budget `Q`. Its program charges at most
`whirChallenges (acfy24WhirSpec P)` log reads in addition to the WHIR decoding budget for
`whirMoves (acfy24WhirSpec P)` moves. -/
theorem acfy24_fiatShamir_knowledgeSoundnessWithResources
    {k c n : ℕ} (P : ACFY24Params F k c n)
    (cs : ACFY24Cert P) (h : cs.Secure)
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
    (hcounts : ∀ key, counts (.inr (.inr key))) (readCost : ArithmeticCost) :
    NARG.Verifier.knowledgeSoundnessWithResources (oracleVerifier (acfy24Whir P)).toPlain.fiatShamir
      (world.prod (.cached _)) counts {z | whirInRel (foldedCode P.domain c) k cs.thr z.1 z.2}
      outputRelation dec
      (whirFiatShamirExtractor (acfy24WhirSpec P) (acfy24WhirBounds P cs)
        (acfy24WhirErrors P cs).mark (acfy24WhirSecurity P cs h).terminal)
      (whirSRError (acfy24WhirSpec P) (acfy24WhirBounds P cs) (acfy24WhirErrors P cs))
      (FiatShamir.extractorProgram readCost
        (whirSRProgram (acfy24WhirSpec P) (acfy24WhirBounds P cs)
          (acfy24WhirErrors P cs).mark (acfy24WhirSecurity P cs h).terminal))
      (fun _ _ => whirChallenges (acfy24WhirSpec P) • readCost +
        whirMoveBudget (acfy24WhirSpec P) (whirMoves (acfy24WhirSpec P))) :=
  whir_fiatShamir_knowledgeSoundnessWithResources _ _ _ (acfy24WhirSecurity P cs h)
    houtRel world dec hcounts readCost

end Security

end ACFY24

end Whir
