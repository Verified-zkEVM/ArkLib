/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import ArkLib.Data.CodingTheory.ReedSolomon.ListDecodability.InterleavedJohnson
public import ArkLib.ProofSystem.Whir.Instances.FiberChart
public import ArkLib.ProofSystem.Whir.Protocol
public import ArkLib.ProofSystem.Whir.FoldingRound.Scalar

/-!
# The WHIR protocol of [ACFY24]

This file instantiates the generic WHIR protocol (`Whir.whir`) with the parameters of [ACFY24],
Construction 5.1. Every word is a Reed–Solomon codeword on a smooth domain, read through the fiber
chart (`ArkLib.ProofSystem.Whir.Instances.FiberChart`) as an interleaved word on the folded
domain. A word on a smooth domain `D` of size `2 ^ (k + n)` with `k` row bits and `c` code bits is
the interleaved word of the `powMultilinear` code on the folded domain `D ^ (2 ^ k)`.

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

[ACFY24] reads the old word at the positions before it batches the claims, and the generic level
`levelStep` does the same: the folding loop, the commitment, the out-of-domain block, the
positions, the read and the batching seed come in this order within each level. The instance
therefore needs no rescheduling, and this file exposes no deferred view.

## Main definitions

* `Whir.ACFY24.acfy24LevelSpec` and `Whir.ACFY24.acfy24CloseSpec`: one level and the closing stage.
* `Whir.ACFY24.ACFY24Params`: the telescope of smooth domains with the out-of-domain samples, the
  positions, the thresholds and the list bounds of every word.
* `Whir.ACFY24.acfy24WhirSpec` and `Whir.ACFY24.acfy24Whir`: the parameters of the generic
  protocol and the protocol itself.
* `Whir.ACFY24.acfy24LevelBounds`, `Whir.ACFY24.acfy24CloseBounds` and
  `Whir.ACFY24.acfy24WhirBounds`: the bounds of the generic security theorem, with the scalar
  mutual correlated agreement error of the affine combiner.
* `Whir.ACFY24.acfy24ErrorSum`: the closed form of the sum of the round-by-round errors.
* `Whir.ACFY24.ACFY24Params.Secure`: the hypotheses of soundness, a Johnson bound certificate for
  every word.

## Main statements

* `Whir.ACFY24.acfy24_perfectlyComplete`: perfect completeness.
* `Whir.ACFY24.acfy24_perfectlyComplete_constrained`: perfect completeness on the chart of a word
  of the constrained Reed–Solomon code.
* `Whir.ACFY24.acfy24WhirSecurity`: the hypotheses of the generic security theorem hold under
  `ACFY24Params.Secure`.
* `Whir.ACFY24.acfy24_rbrKnowledgeSoundness`: round-by-round knowledge soundness, with errors that
  sum to `acfy24ErrorSum` along every path (`Whir.ACFY24.acfy24_rbrError_sum_le`).
* `Whir.ACFY24.acfy24_rbrKnowledgeSoundness_smooth`: the same statement with the input relation
  read through the chart as membership in the constrained Reed–Solomon code.
* `Whir.ACFY24.acfy24_classicalKnowledgeSoundnessWithResources` and
  `Whir.ACFY24.acfy24_fiatShamir_knowledgeSoundness`: knowledge soundness with the measured
  straight-line extractor, and after the Fiat–Shamir transform.

## References

* [Arnon, G., Chiesa, A., Fenzi, G., and Yogev, E., *WHIR: Reed–Solomon Proximity Testing
    with Super-Fast Verification*][ACFY24]
-/

@[expose] public section

namespace Whir

namespace ACFY24

open Domain FiberChart Interactive Interactive.Choreo OracleComp PFunctor
open scoped ENNReal

/-! ## Challenge types of the scalar folding round -/

section Sampleable

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

/-- The scalar folding round draws no pre-challenge. -/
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

/-- **One level of [ACFY24].** The old word lives on the smooth domain `D` of size `2 ^ (k + n)`,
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

/-- **The closing stage of [ACFY24].** The last word lives on the smooth domain `D` of size
`2 ^ (k + n)`, with `k` row bits and the code of `c` bits on the folded domain. The stage folds the
`k` row bits with the scalar round, receives the final message, reads `t` independent positions,
checks every read claim directly, and checks the folded claim on the final message. -/
abbrev acfy24CloseSpec {k c n : ℕ} (D : SmoothCosetFftDomain (k + n) F) (t : ℕ) :
    CloseSpec F k (foldedCode D c) where
  R := FoldingRound.scalar F (Fin (2 ^ n)) c
  dom y := foldedDomain D y
  PosChal := Fin t → Fin (2 ^ n)
  sampler := PositionSampler.iid (Fin (2 ^ n)) t
  order := iidOrder (Fin (2 ^ n)) t
  checkMode := .direct
  CheckChal := F
  checkArity := t
  checkBatch := BatchSchedule.power F t
  terminalMode := .direct

end Specs

/-! ## The parameters -/

section Params

variable {F : Type} [Field F]

/-- **The parameters of a level** of [ACFY24] besides its domains. -/
structure ACFY24LevelParams : Type where
  /-- The number `s` of out-of-domain points. -/
  ood : ℕ
  /-- The number `t` of positions read. -/
  queries : ℕ
  /-- The agreement threshold `A` of the old word, in positions of the folded domain. -/
  thr : ℕ
  /-- The bound `L` on the candidate lists of the old word at the threshold `A`. -/
  list : ℕ

/-- **The parameters of [ACFY24]** from a word with `k` row bits and `c` code bits on a smooth
domain of size `2 ^ (k + n)`. The constructor `close D t A L` ends with the closing stage on the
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

/-- **The hypotheses of soundness of [ACFY24].** Every word has at most as many code bits as the
folded domain has bits and a Johnson certificate for its threshold and list bound. A level with no
out-of-domain point leaves the next word with at most one candidate. -/
def ACFY24Params.Secure : {k c n : ℕ} → ACFY24Params F k c n → Prop
  | _, c, n, .close _ _ A L => c ≤ n ∧ JohnsonFits n c A L
  | _, _, _, @ACFY24Params.level _ _ _ k' c' n _ _ p rest =>
    k' + c' ≤ n ∧ JohnsonFits n (k' + c') p.thr p.list ∧ (p.ood = 0 → rest.list ≤ 1) ∧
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

/-- **The parameters of the generic protocol for [ACFY24]**, by recursion on the parameters: the
closing stage alone, or one level in front of the protocol of the next word. -/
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

/-- **The WHIR protocol of [ACFY24]** ([ACFY24], Construction 5.1). The input is a claim on the
message with the chart of its smooth codeword as the oracle. -/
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

/-- **The challenges of [ACFY24] are uniform** when the field is sampleable. -/
instance acfy24WhirSpec.hasUniformChallenges [SampleableType F] {k c n : ℕ}
    (P : ACFY24Params F k c n) : HasUniformChallenges (whirSpec (acfy24WhirSpec P)) :=
  @HasUniformChallenges.append _ _ (acfy24Uniform P).1 fun _ => (acfy24Uniform P).2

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

/-- **The hypotheses of completeness of [ACFY24]** hold for every choice of parameters. -/
theorem acfy24_whirComplete : {k c n : ℕ} → (P : ACFY24Params F k c n) →
    WhirComplete (acfy24WhirSpec P) (2 ^ c)
  | _, c, _, .close D t _ _ => ⟨2 ^ c, rfl, acfy24CloseComplete (c := c) D t⟩
  | _, _, _, .level D p rest =>
    have ⟨Dout, hl, hc⟩ := acfy24_whirComplete rest
    ⟨Dout, ⟨_, acfy24LevelComplete D rest.domain p.ood p.queries, hl⟩, hc⟩

/-- **Perfect completeness of [ACFY24].** An honest prover whose message satisfies the claim and
whose oracle is the chart of the smooth codeword of the message ends with the folded claim
satisfied by the final message. -/
theorem acfy24_perfectlyComplete {k c n : ℕ} (P : ACFY24Params F k c n) :
    Choreo.PerfectlyComplete (acfy24Whir P) (honestRel (foldedCode P.domain c) k (2 ^ c))
      closeHonestOut :=
  whir_perfectlyComplete _ (acfy24_whirComplete P)

/-- **The honest inputs of [ACFY24] on the smooth domain**: the oracle is the chart of a word of
the constrained Reed–Solomon code of the claim ([ACFY24], Definition 4.5), and the message is
the message of that word. -/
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

/-- **The bounds of one level** with the fold errors `foldErr` and the miss error `missErr`. The
encoding is the `powMultilinear` encoding of the folded domain, the degree is
`2 ^ (k' + c') - 1`, the fold lists are bounded by `L` and the list of the new word by `L'`. -/
def acfy24LevelBoundsOf {k k' c' n n' : ℕ} (D : SmoothCosetFftDomain (k + n) F)
    (D' : SmoothCosetFftDomain (k' + n') F) (s t A L A' L' : ℕ) (foldErr : ℕ → ℝ≥0∞)
    (missErr : ℝ≥0∞) : LevelBounds (acfy24LevelSpec (c' := c') D D' s t) A A' where
  E := foldedEncoding D (k' + c')
  d := 2 ^ (k' + c') - 1
  foldErr := foldErr
  foldList _ := L
  listSize := L'
  missErr := missErr

/-- **The bounds of the closing stage** with the fold errors `foldErr` and the miss error
`missErr`. -/
def acfy24CloseBoundsOf {k c n : ℕ} (D : SmoothCosetFftDomain (k + n) F) (t A L : ℕ)
    (foldErr : ℕ → ℝ≥0∞) (missErr : ℝ≥0∞) : CloseBounds (acfy24CloseSpec (c := c) D t) A where
  E := foldedEncoding D c
  d := 2 ^ c - 1
  foldErr := foldErr
  foldList _ := L
  missErr := missErr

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

/-- **The bounds of one level of [ACFY24]**: `acfy24LevelBoundsOf` with the fold errors
`acfy24FoldErr` and the miss error `acfy24MissErr`. -/
noncomputable def acfy24LevelBounds {k k' c' n n' : ℕ} (D : SmoothCosetFftDomain (k + n) F)
    (D' : SmoothCosetFftDomain (k' + n') F) (s t A L A' L' : ℕ) :
    LevelBounds (acfy24LevelSpec (c' := c') D D' s t) A A' :=
  acfy24LevelBoundsOf D D' s t A L A' L' (acfy24FoldErr D (k' + c') A) (acfy24MissErr n t A)

/-- **The bounds of the closing stage of [ACFY24]**: `acfy24CloseBoundsOf` with the fold errors
`acfy24FoldErr` and the miss error `acfy24MissErr`. -/
noncomputable def acfy24CloseBounds {k c n : ℕ} (D : SmoothCosetFftDomain (k + n) F)
    (t A L : ℕ) : CloseBounds (acfy24CloseSpec (c := c) D t) A :=
  acfy24CloseBoundsOf D t A L (acfy24FoldErr D c A) (acfy24MissErr n t A)

/-- **The bounds of [ACFY24]**, by recursion on the parameters, with the errors `acfy24FoldErr`
and `acfy24MissErr`. -/
noncomputable def acfy24WhirBounds : {k c n : ℕ} → (P : ACFY24Params F k c n) →
    WhirBounds (acfy24WhirSpec P) P.thr
  | _, c, _, .close D t A L =>
    { levels := ()
      close := acfy24CloseBounds (c := c) D t A L }
  | _, _, _, @ACFY24Params.level _ _ _ _ c' _ _ D p rest =>
    { levels := ⟨rest.thr, acfy24LevelBounds (c' := c') D rest.domain p.ood p.queries p.thr
        p.list rest.thr rest.list, (acfy24WhirBounds rest).levels⟩
      close := (acfy24WhirBounds rest).close }

/-- **The bounds that the extractor reads.** They are `acfy24WhirBounds` with every error set to
`0`. The extractor reads only the encodings, the degrees and the list bounds
(`acfy24_whirExtract_eq`), so these bounds give an executable extractor. -/
def acfy24ExtractBounds : {k c n : ℕ} → (P : ACFY24Params F k c n) →
    WhirBounds (acfy24WhirSpec P) P.thr
  | _, _, _, .close D t A L =>
    { levels := ()
      close := acfy24CloseBoundsOf D t A L (fun _ => 0) 0 }
  | _, _, _, .level D p rest =>
    { levels := ⟨rest.thr, acfy24LevelBoundsOf D rest.domain p.ood p.queries p.thr p.list
        rest.thr rest.list (fun _ => 0) 0, (acfy24ExtractBounds rest).levels⟩
      close := (acfy24ExtractBounds rest).close }

/-- The level and closing extractors each ignore the error bounds. -/
private theorem extractors_eq {k c n : ℕ} (P : ACFY24Params F k c n) (elems : List F) :
    whirLevelsExtract elems (acfy24WhirSpec P).levels P.thr (acfy24WhirBounds P).levels =
      whirLevelsExtract elems (acfy24WhirSpec P).levels P.thr (acfy24ExtractBounds P).levels ∧
    closeExtract (acfy24WhirSpec P).close (acfy24WhirBounds P).close elems =
      closeExtract (acfy24WhirSpec P).close (acfy24ExtractBounds P).close elems := by
  induction P with
  | close => exact ⟨rfl, rfl⟩
  | level D p rest ih =>
    refine ⟨?_, ih.2⟩
    funext x tr w
    simp only [acfy24WhirSpec, acfy24WhirBounds, acfy24ExtractBounds, whirLevelsExtract, ih.1]
    rfl

/-- **The extractor ignores the errors**: the extractor of `acfy24WhirBounds` is the extractor of
`acfy24ExtractBounds`. -/
theorem acfy24_whirExtract_eq {k c n : ℕ} (P : ACFY24Params F k c n) (elems : List F) :
    whirExtract (acfy24WhirSpec P) (acfy24WhirBounds P) elems =
      whirExtract (acfy24WhirSpec P) (acfy24ExtractBounds P) elems := by
  obtain ⟨hl, hc⟩ := extractors_eq P elems
  funext x tr w
  unfold whirExtract
  rw [hl, hc]

/-- The Johnson certificate bounds the candidate list for every number of rows. -/
private theorem candidates_le {k n c A L : ℕ} (D : SmoothCosetFftDomain (k + n) F)
    (hc : c ≤ n) (hJ : JohnsonFits n c A L) (j : ℕ) (g : Fin (2 ^ n) → Fin (2 ^ j) → F) :
    (candidates (foldedCode D c) j A g).card ≤ L := by
  obtain ⟨hpos, η, hη, hA, hL⟩ := hJ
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

/-- Scalar folds and independent position queries meet the bounds for each word. -/
private theorem word_security {k c n : ℕ} (D : SmoothCosetFftDomain (k + n) F) (t A L : ℕ)
    (hc : c ≤ n) (hJ : JohnsonFits n c A L) :
    CloseSecurity (acfy24CloseSpec (c := c) D t) (acfy24CloseBounds (c := c) D t A L) := by
  have hR := FoldingRound.scalar_securityProperties (foldedEncoding D c)
  let : Subsingleton (FoldingRound.scalar F (Fin (2 ^ n)) c).PreChal :=
    inferInstanceAs (Subsingleton PUnit.{1})
  refine {
    encoding := rfl
    dom := rfl
    degree := Nat.sub_add_cancel (Nat.two_pow_pos c)
    card := ?_
    claimSoundness := fun j _ => hR.claimSoundness j
    mca := fun j _ => FoldingRound.McaBoundAt.of_subsingleton
      (FoldingRound.scalar F (Fin (2 ^ n)) c) (FoldingRound.scalar_mcaBound_scalarMcaError _ j _ _)
    witnessLift := fun j _ => hR.nonExceptionalWitnessLift j _ _
    rowLift := fun j _ => FoldingRound.RowLiftCompat.of_growth_zero (hR.complete j) rfl
    foldList := fun j _ _ => candidates_le D hc hJ (j + 1) _
    miss := ?_
    zeroEvading := fun h => nomatch h
    reachable := fun h => nomatch h }
  · rw [Fintype.card_fin]
    exact Nat.pow_le_pow_right (by decide) hc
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

/-- **The hypotheses of security of one level.** If the old word has at most `n` code bits and
the Johnson certificates of the old word and of the new word hold, and a level without
out-of-domain points has a new list of at most one candidate, the bounds of the level satisfy
`LevelSecurity`. The fold errors come from `FoldingRound.scalar_mcaBound_scalarMcaError`, the
lists from the Johnson bound, the collision bound from
`OutOfDomainSample.powMultilinear_collisionBound`, the miss error from
`PositionSampler.iid_miss_le` and the batching from `BatchSchedule.power_isZeroEvading`. -/
theorem acfy24LevelSecurity {k k' c' n n' : ℕ} (D : SmoothCosetFftDomain (k + n) F)
    (D' : SmoothCosetFftDomain (k' + n') F) (s t A L A' L' : ℕ) (hc : k' + c' ≤ n)
    (hc' : c' ≤ n') (hJ : JohnsonFits n (k' + c') A L) (hJ' : JohnsonFits n' c' A' L')
    (hs : s = 0 → L' ≤ 1) :
    LevelSecurity (acfy24LevelSpec (c' := c') D D' s t)
      (acfy24LevelBounds (c' := c') D D' s t A L A' L') := by
  have h := word_security D t A L hc hJ
  exact ⟨h.encoding, h.dom, h.degree, h.card, h.claimSoundness, h.mca, h.witnessLift,
    h.rowLift, h.foldList, candidates_le D' hc' hJ' k', hs, fun _ => List.mem_singleton.mpr rfl,
    OutOfDomainSample.powMultilinear_collisionBound _ _, h.miss,
    BatchSchedule.power_isZeroEvading _, fun _ _ => trivial⟩

/-- **The hypotheses of security of the closing stage.** If the last word has at most `n` code
bits and its Johnson certificate holds, the bounds of the closing stage satisfy
`CloseSecurity`. -/
theorem acfy24CloseSecurity {k c n : ℕ} (D : SmoothCosetFftDomain (k + n) F) (t A L : ℕ)
    (hc : c ≤ n) (hJ : JohnsonFits n c A L) :
    CloseSecurity (acfy24CloseSpec (c := c) D t)
      (acfy24CloseBounds (c := c) D t A L) := by
  exact word_security D t A L hc hJ

/-- **The hypotheses of the generic security theorem hold** for parameters that satisfy
`ACFY24Params.Secure`. -/
theorem acfy24WhirSecurity {k c n : ℕ} (P : ACFY24Params F k c n) (h : P.Secure) :
    WhirSecurity (acfy24WhirSpec P) (acfy24WhirBounds P) := by
  induction P with
  | close D t A L => exact ⟨trivial, acfy24CloseSecurity D t A L h.1 h.2⟩
  | @level _ _ c' _ n' D p rest ih =>
    have hr := h.2.2.2
    have hJ : JohnsonFits n' c' rest.thr rest.list := by
      cases rest with
      | close => exact hr.2
      | level => exact hr.2.1
    exact ⟨⟨acfy24LevelSecurity D rest.domain p.ood p.queries p.thr p.list rest.thr rest.list
      h.1 hr.le h.2.1 hJ h.2.2.1, (ih hr).levels⟩, (ih hr).close⟩

/-! ## The errors -/

/-- **The fold errors of a word** with `k` row bits and `c` code bits on the folded domain of `D`,
with the threshold `A` and the list bound `L`: `k` rounds, each with the scalar mutual correlated
agreement error and the claim error `2 L / |F|` of the scalar round. -/
noncomputable def acfy24FoldErrorSum {k n : ℕ} (D : SmoothCosetFftDomain (k + n) F)
    (c A L : ℕ) : ℝ≥0∞ :=
  k * (ReedSolomon.scalarMcaError (foldedDomain D : Fin (2 ^ n) ↪ F) (2 ^ c - 1) A 0 +
    L * 2 / Fintype.card F)

/-- All scalar rounds have the same threshold and claim degree. -/
private theorem sum_fold_errors {k n : ℕ} (D : SmoothCosetFftDomain (k + n) F) (c A L : ℕ) :
    ∑ j : Fin k, foldChalError (FoldingRound.scalar F (Fin (2 ^ n)) c) (acfy24FoldErr D c A j)
      L = acfy24FoldErrorSum D c A L := by
  simp [acfy24FoldErr, foldThr, foldChalError, FoldingRound.scalar, acfy24FoldErrorSum,
    nsmul_eq_mul, mul_add]

/-- **The closed form of the sum of the errors of [ACFY24].** Every word contributes its fold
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
    whirErrorSum (acfy24WhirSpec P) (acfy24WhirBounds P) = acfy24ErrorSum P := by
  induction P with
  | @close k c n D t A L =>
    change 0 + (_ + acfy24MissErr n t A + 0) = acfy24FoldErrorSum D c A L + _
    rw [zero_add, add_zero]
    exact congrArg (· + acfy24MissErr n t A) (sum_fold_errors D c A L)
  | @level k k' c' n n' D p rest ih =>
    change (levelErrorSum _ (acfy24LevelBounds (c' := c') D rest.domain p.ood p.queries
      p.thr p.list rest.thr rest.list) + _) + _ = _
    rw [add_assoc, acfy24ErrorSum, ← ih]
    refine congrArg (· + whirErrorSum (acfy24WhirSpec rest) (acfy24WhirBounds rest)) ?_
    simp only [levelErrorSum, acfy24LevelBounds, acfy24LevelBoundsOf, acfy24LevelSpec,
      sum_fold_errors, oodStageErrorSum, OutOfDomainSample.collisionProbBound,
      OutOfDomainSample.block_maxCollisions, OutOfDomainSample.powMultilinear,
      OutOfDomainSample.ofProductEncoding_maxCollisions, Fintype.card_fun, Fintype.card_fin,
      batchError, evasionError, BatchSchedule.power_evasionProbBound,
      Rat.cast_div, Rat.cast_natCast, Rat.cast_pow, Nat.cast_pow, add_assoc,
      Nat.add_sub_cancel_left]

/-- **The errors along a path of [ACFY24]** sum to at most `acfy24ErrorSum`. -/
theorem acfy24_rbrError_sum_le {k c n : ℕ} (P : ACFY24Params F k c n)
    (path : FreeM.Path (whirSpec (acfy24WhirSpec P))) :
    ∑ c ∈ challengeNodesOn oracleRoles (whirSpec (acfy24WhirSpec P)) path,
        whirRbrError (acfy24WhirSpec P) (acfy24WhirBounds P) c ≤ acfy24ErrorSum P :=
  (whirRbrError_sum_le _ _ path).trans_eq (acfy24_whirErrorSum P)

/-! ## Knowledge soundness -/

variable [SampleableType F]

/-- **Round-by-round knowledge soundness of [ACFY24]** ([ACFY24], Theorem 5.2), from the input
relation `whirInRel` at the threshold of the first word to `whirOutRel`, with the uniform sampler
and the errors `whirRbrError`. Along every path the errors sum to at most `acfy24ErrorSum`
(`acfy24_rbrError_sum_le`). The fold errors are the proved scalar errors of the affine combiner,
not a conjectured bound. -/
theorem acfy24_rbrKnowledgeSoundness {k c n : ℕ} (P : ACFY24Params F k c n) (h : P.Secure) :
    (oracleVerifier (acfy24Whir P)).rbrKnowledgeSoundnessOfNodes
      (whirInRel (foldedCode P.domain c) k P.thr)
      (fun _ _ => whirOutRel (acfy24WhirSpec P).close.terminalMode)
      ⟨uniformDraw (whirSpec (acfy24WhirSpec P))⟩
      (whirRbrError (acfy24WhirSpec P) (acfy24WhirBounds P)) :=
  whir_rbrKnowledgeSoundness _ _ (acfy24WhirSecurity P h)

/-- **Round-by-round knowledge soundness on the smooth domain.** The statement of
`acfy24_rbrKnowledgeSoundness` holds with the input relation read through the chart: the smooth
codeword of the extracted message lies in the constrained Reed–Solomon code of the claim and
agrees with the smooth word of the oracle on at least `P.thr` fibers. -/
theorem acfy24_rbrKnowledgeSoundness_smooth {k c n : ℕ} (P : ACFY24Params F k c n)
    (h : P.Secure) :
    (oracleVerifier (acfy24Whir P)).rbrKnowledgeSoundnessOfNodes
      (fun x m => SmoothRel P.domain c P.thr (x.1, smoothWord P.domain x.2) m)
      (fun _ _ => whirOutRel (acfy24WhirSpec P).close.terminalMode)
      ⟨uniformDraw (whirSpec (acfy24WhirSpec P))⟩
      (whirRbrError (acfy24WhirSpec P) (acfy24WhirBounds P)) := by
  have he : whirInRel (foldedCode P.domain c) k P.thr =
      fun x m => SmoothRel P.domain c P.thr (x.1, smoothWord P.domain x.2) m :=
    funext fun x => funext fun m => propext (whirInRel_iff_smoothRel P.domain h.le P.thr x m)
  exact he ▸ acfy24_rbrKnowledgeSoundness P h

/-- **Knowledge soundness of [ACFY24] with a measured extractor.** The verifier of `acfy24Whir`,
with every challenge drawn uniformly, is classically knowledge sound from `whirInRel` to every
output relation that implies `whirOutRel`, with the straight-line extractor of the generic
protocol and the error `acfy24ErrorSum`. Every execution path of the program of the extractor
costs at most `whirExtractCostBound`. -/
theorem acfy24_classicalKnowledgeSoundnessWithResources {k c n : ℕ} (P : ACFY24Params F k c n)
    (h : P.Secure) {ProverOut WitOut : OracleTranscript (whirSpec (acfy24WhirSpec P)) → Type}
    {DecodedWit : Type}
    (outputRelation : Set (OracleVerifier.Output
      (LinearClaim F (acfy24WhirSpec P).nf × (Fin (2 ^ (acfy24WhirSpec P).nf) → F))
      (wordSlot F (acfy24WhirSpec P).Df.carrier (acfy24WhirSpec P).kf).bundle × DecodedWit))
    (houtRel : ∀ z ∈ outputRelation, whirOutRel (acfy24WhirSpec P).close.terminalMode z.1 ())
    (dec : Extractor.OutputDecoder (roles := oracleRoles) (ProverOut := ProverOut)
      (WitOut := WitOut) (OracleVerifier.Output
        (LinearClaim F (acfy24WhirSpec P).nf × (Fin (2 ^ (acfy24WhirSpec P).nf) → F))
        (wordSlot F (acfy24WhirSpec P).Df.carrier (acfy24WhirSpec P).kf).bundle) DecodedWit) :
    (oracleVerifier (acfy24Whir P)).classicalKnowledgeSoundnessWithResources
      (.ofStateless ⟨uniformDraw (whirSpec (acfy24WhirSpec P))⟩)
      {z | whirInRel (foldedCode P.domain c) k P.thr z.1 z.2} outputRelation dec
      (whirStraightLineExtractor (acfy24WhirSpec P) (acfy24WhirBounds P) (acfy24WhirSecurity P h)
        Finset.univ.toList fun a => by simp)
      (acfy24ErrorSum P)
      (whirStraightLineProgram (acfy24WhirSpec P) (acfy24WhirBounds P) (acfy24WhirSecurity P h)
        Finset.univ.toList fun a => by simp)
      (fun _ _ => whirExtractCostBound) :=
  acfy24_whirErrorSum P ▸ whir_classicalKnowledgeSoundnessWithResources_le _ _
    (acfy24WhirSecurity P h) outputRelation houtRel dec

/-- **Fiat–Shamir knowledge soundness of [ACFY24].** If every node error `whirRbrError` is at
most `e` and every path meets at most `m` challenges, then the Fiat–Shamir transform of the plain
verifier of `acfy24Whir` has one extractor with error `(Q + m) * e` at every budget `Q`, for every
output relation that implies `whirOutRel`. -/
theorem acfy24_fiatShamir_knowledgeSoundness {k c n : ℕ} (P : ACFY24Params F k c n)
    (h : P.Secure)
    [∀ ch, SampleableType (challengeSpec plainRoles (whirSpec (acfy24WhirSpec P)).toPlain ch)]
    [DecidableEq (ChallengeNode plainRoles (whirSpec (acfy24WhirSpec P)).toPlain)]
    [DecidableEq (LinearClaim F (k + c) × (wordSlot F (Fin (2 ^ n)) k).bundle.Data)]
    {DecodedWit : Type}
    {outputRelation : Set (OracleVerifier.Output
      (LinearClaim F (acfy24WhirSpec P).nf × (Fin (2 ^ (acfy24WhirSpec P).nf) → F))
      (wordSlot F (acfy24WhirSpec P).Df.carrier (acfy24WhirSpec P).kf).bundle × DecodedWit)}
    (houtRel : ∀ z ∈ outputRelation, whirOutRel (acfy24WhirSpec P).close.terminalMode z.1 ())
    {counts : ℕ ⊕ (PEmpty.{1} ⊕ ((LinearClaim F (k + c) ×
      (wordSlot F (Fin (2 ^ n)) k).bundle.Data) ×
      ChallengeNode plainRoles (whirSpec (acfy24WhirSpec P)).toPlain)) → Prop}
    [DecidablePred counts]
    {ProverOut WitOut :
      Transcript (ProtocolSpec.narg (FreeM.Path (whirSpec (acfy24WhirSpec P)).toPlain)) → Type}
    (world : StatefulOracle unifSpec ([]ₒ : OracleSpec PEmpty.{1})) [Nonempty world.State]
    (dec : LinearClaim F (k + c) × (wordSlot F (Fin (2 ^ n)) k).bundle.Data →
      Extractor.OutputDecoder
        (protocol := ProtocolSpec.narg (FreeM.Path (whirSpec (acfy24WhirSpec P)).toPlain))
        (roles := plainRoles) (ProverOut := ProverOut) (WitOut := WitOut)
        (OracleVerifier.Output
          (LinearClaim F (acfy24WhirSpec P).nf × (Fin (2 ^ (acfy24WhirSpec P).nf) → F))
          (wordSlot F (acfy24WhirSpec P).Df.carrier (acfy24WhirSpec P).kf).bundle) DecodedWit)
    {e : ℝ≥0∞} {m : ℕ} (hcounts : ∀ key, counts (.inr (.inr key)))
    (hε : ∀ ch, whirRbrError (acfy24WhirSpec P) (acfy24WhirBounds P) ch ≤ e)
    (hcount : ∀ path,
      (challengeNodesOn oracleRoles (whirSpec (acfy24WhirSpec P)) path).card ≤ m) :
    NARG.Verifier.knowledgeSoundness (oracleVerifier (acfy24Whir P)).toPlain.fiatShamir
      (world.prod (.cached _)) counts {z | whirInRel (foldedCode P.domain c) k P.thr z.1 z.2}
      outputRelation dec (fun q => (q + m : ℕ) * e) :=
  whir_fiatShamir_knowledgeSoundness _ _ (acfy24WhirSecurity P h) houtRel world dec hcounts hε
    hcount

end Security

end ACFY24

end Whir
