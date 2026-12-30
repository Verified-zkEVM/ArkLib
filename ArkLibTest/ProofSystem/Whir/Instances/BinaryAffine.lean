/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
import ArkLib.ProofSystem.Whir.Instances.BinaryAffine
import CompPoly.Fields.Binary.Tower.Concrete.Field
import VCVio.OracleComp.Constructions.SampleableType.Basic

/-!
# Tests of binary-field affine WHIR

These tests run `ArkLib.ProofSystem.Whir.Instances.BinaryAffine` over GF(16) and prove
error bounds over GF(256) with and without a level. The main protocol over each field has one
level and a closing stage.

## Main examples

Over GF(16), the level folds one row bit of a message of `2 ^ 3` entries committed over the
whole field. It commits the folded message over a subspace of eight points with a different
basis and rate.
It draws one out-of-domain sample and three positions with replacement, then batches the claims
with the power schedule. The closing stage draws two positions, removes duplicates, then checks
the resulting claims in a batch.

* The bases `1, 2, 4, 8` and `1, 4, 2, 8` are independent. They give different polynomials
  at index two.
* `MulX.novelBasis` multiplies by `X` in the novel basis on messages with room for the shift, and
  drops the top term otherwise.
* For both affine modes, the honest prover runs against the verifier and the verifier accepts. A
  false input claim is rejected, and so is a transcript whose final message is changed.
* The levels need headroom: on a message with a row of the full degree `3`, the verifier rejects
  the honest prover in both modes for some coins, and the completeness hypotheses fail.
* With the multilinear out-of-domain sample at the level, the honest run is accepted and a false
  claim is rejected.
* With distinct queries, changing either entry of a sampled column or the out-of-domain
  answer makes the affine verifier reject.
* The rescheduled level `levelStepDeferredRead` makes the same checks and outputs the same claim as
  `levelStep` on the honest transcript of the level. `levelStepDeferredRead_decision` proves that
  it makes the same decision on every transcript.
* Both `binaryAffineExtract` and `whirExtract` recover the message from an honest transcript.
  The affine decoder tolerates one corrupted column among the first five folded agreements.
* `whirExtractCostBound` counts the arithmetic operations and reads for the level.
* A smaller protocol folds once at closing and tests extraction through the state function.
* The numerical hypotheses of completeness hold. The fold certificate passes its check and
  gives a fractional error estimate.
* The two-round check distinguishes certificate order from execution order.

## Main statements

* `secure16` proves `BinaryAffineSecure` for the GF(16) protocol in both affine modes. The fold
  input has a Johnson certificate, and the new word is in the unique-decoding range.
* `secureNoOod` proves `BinaryAffineSecure` for the same protocol with no out-of-domain sample:
  the unique-decoding certificate gives the new word a list size of one.
* `shortSecure` certifies the closing fold used in the state function test.
* `params_not_complete`: the completeness hypotheses fail for rows of full degree.
* `secure256` is a non-vacuity check with no levels. It proves `BinaryAffineSecure` and
  `binaryAffineErrorSum < 1` for the same equal-degree closing fold over GF(256) with three
  draws and a batched check.
* `srError256_zero`: for the same parameters, the state-restoration and Fiat–Shamir error
  `whirSRError` at query budget zero is at most `4291 / 4608`.
* `secureLevel256` certifies a GF(256) code of rate `1/4` with one affine fold at an ordinary
  level. The level draws eight positions and the closing stage draws four. The error bound
  `binaryAffineErrorSum` is `6897 / 32768`. `rbrLevel256` gives round-by-round knowledge
  soundness for this protocol.
* `srErrorLevel256` bounds the state-restoration error below one at query budget three.
* The main theorems depend only on standard axioms.

## References

* `ArkLib.ProofSystem.Whir.Instances.BinaryAffine`: the protocol under test.
-/

namespace WhirBinaryAffineTest

open Whir Interactive Interactive.Choreo Interaction OracleComp ConcreteBinaryTower ReedSolomon
open ReedSolomon.HiddenDerivative (johnsonAgreement johnsonRhoMinus)
open scoped Interactive.Choreo.ProtocolNotation

/-! ## The field and the domains -/

/-- The test field: the binary tower field with `16` elements. -/
abbrev G16 := ConcreteBTField 2

/-- The elements of the field by their bits. -/
def g16Equiv : Fin 16 ≃ G16 :=
  ⟨fun i => ConcreteBTField.ofBitVec (BitVec.ofFin i), fun x => x.toBitVec.toFin,
    fun _ => rfl, fun _ => rfl⟩

/-- A computable enumeration of the field. The library instance is noncomputable. -/
instance (priority := high) g16Fintype : Fintype G16 := Fintype.ofEquiv (Fin 16) g16Equiv

/-- The uniform sampler of the field, through its bits. -/
instance g16Sampleable : SampleableType G16 := SampleableType.ofEquiv g16Equiv

/-- The field element with the bits of `i`. -/
def g (i : ℕ) : G16 := ConcreteBTField.ofBitVec (BitVec.ofNat 4 i)

/-- The bit basis `1, 2, 4, 8`. -/
def β16 (i : ℕ) : G16 := g (2 ^ i)

/-- The bit basis with the middle vectors exchanged, `1, 4, 2, 8`. -/
def βalt (i : ℕ) : G16 := β16 (if i = 1 then 2 else if i = 2 then 1 else i)

/-- The bit basis is independent. -/
theorem β16_indep : AdditiveNTT.Coset.Independent β16 4 := by
  unfold AdditiveNTT.Coset.Independent
  decide +kernel

/-- The other basis is independent. -/
theorem βalt_indep : AdditiveNTT.Coset.Independent βalt 4 := by
  unfold AdditiveNTT.Coset.Independent
  decide +kernel

/-- The whole field as a domain. -/
def dom16 : Fin 16 ↪ G16 := ⟨g16Equiv, g16Equiv.injective⟩

/-- The subspace of the elements below `8`. -/
def dom8 : Fin 8 ↪ G16 :=
  ⟨fun i => dom16 (Fin.castLE (by omega) i),
    fun _ _ h => Fin.castLE_injective _ (dom16.injective h)⟩

/-- The domain of the first word: the whole field with the bit basis, for messages of `2 ^ 2`
coefficients. -/
def N16 : NovelDomain G16 (0 + 2) where
  D := ⟨Fin 16⟩
  sampleable := inferInstanceAs (SampleableType (Fin 16))
  dom := dom16
  β := β16
  hβ := fun i hi => β16_indep i (by omega)

/-- The domain of the second word: the subspace of `8` points with the other basis, for messages
of `2 ^ 2` coefficients. -/
def N8 : NovelDomain G16 2 where
  D := ⟨Fin 8⟩
  sampleable := inferInstanceAs (SampleableType (Fin 8))
  dom := dom8
  β := βalt
  hβ := fun i hi => βalt_indep i (by omega)

-- At the common point `g 2`, the two encodings disagree on basis polynomial number two.
/-- info: true -/
#guard_msgs in
#eval
  let e₂ : Fin (2 ^ 2) → G16 := ![0, 0, 1, 0]
  N16.code.enc e₂ (2 : Fin 16) != N8.code.enc e₂ (2 : Fin 8)

/-! ## Multiplication by `X` -/

/-- The novel-basis encoding of messages of `2 ^ 3` coefficients on the whole field. -/
def E3 : ProductEncoding G16 3 (Fin 16) :=
  ProductEncoding.novelBasis dom16 3 β16 fun i hi => β16_indep i (by omega)

/-- A message of `2 ^ 3` coefficients whose top coefficient is zero. -/
def msg (s : ℕ) : Fin (2 ^ 3) → G16 := fun i =>
  if i.val < 7 then g ((i.val * s + 3) % 16) else 0

-- On messages with room for the shift, `MulX.novelBasis` multiplies the encoding by `X` at
-- every point of the domain.
/-- info: true -/
#guard_msgs in
#eval (List.finRange 16).all fun x => (List.range 5).all fun s =>
  dom16 x * E3.toEvaluableCode.enc (msg s) x ==
    E3.toEvaluableCode.enc ((MulX.novelBasis 3 β16).mulX (msg s)) x

-- On the top basis element, the shift drops the term that has no room, so the identity fails.
/-- info: false -/
#guard_msgs in
#eval (List.finRange 16).all fun x =>
  let top : Fin (2 ^ 3) → G16 := fun i => if i.val = 7 then 1 else 0
  dom16 x * E3.toEvaluableCode.enc top x ==
    E3.toEvaluableCode.enc ((MulX.novelBasis 3 β16).mulX top) x

/-! ## The protocol -/

/-- The level: one out-of-domain sample, three positions with repeats, no reply, and the power
schedule of arity `5` on the list of claims. -/
def cfgLevel : BinaryAffineLevelConfig where
  oodMode := .block 1
  queries := 3
  sampler := .iid
  replyMode := .none
  arity := 5
  batchMode := .ofList

/-- The closing stage deduplicates two draws, batches the checks with arity `2`, and uses
the direct terminal mode. -/
def cfgClose : BinaryAffineCloseConfig where
  queries := 2
  sampler := .dedup
  checkMode := .batched 2
  terminalMode := .direct

/-- The protocol with one level that folds with the round of `mode`. -/
def params (mode : AffineMode) : BinaryAffineParams G16 1 N16 where
  kf := 0
  nf := 2
  Nf := N8
  levels := .cons (N₀ := N16) (N₁ := N8) mode cfgLevel (.nil N8)
  closeMode := .affine
  close := cfgClose

/-- The message: `2 ^ 3` bits, whose rows have support below `3`. -/
def m8 : Fin (2 ^ (1 + (0 + 2))) → G16 := ![1, 0, 1, 1, 0, 1, 0, 0]

/-- The committed word of `m8`. -/
def word8 : (wordSlot G16 N16.D.carrier 1).bundle.Data := N16.code.interleavedWord 1 m8

/-- A claim that holds on `m8`. -/
def cl8 : LinearClaim G16 (1 + (0 + 2)) :=
  ⟨EvaluableWeight.eq ![g 2, g 3, g 5], (EvaluableWeight.eq ![g 2, g 3, g 5]).inner m8⟩

/-- A claim that fails on `m8`. -/
def bad8 : LinearClaim G16 (1 + (0 + 2)) := ⟨cl8.weight, cl8.value + 1⟩

/-- The public coins, which the honest provers of the stages never read. -/
def coins : QueryImpl unifSpec Id where
  toFun n := pure ⟨0, Nat.zero_lt_succ n⟩

/-- The coins of the verifier: index `1` of every range with two or more values. -/
def verifierCoins : QueryImpl unifSpec Id where
  toFun n := pure ⟨min 1 n, Nat.lt_succ_of_le (Nat.min_le_right 1 n)⟩

/-- The challenges: the uniform sampler of the protocol, run on the coins `verifierCoins`. -/
def chal (mode : AffineMode) :
    QueryImpl (challengeSpec oracleRoles (whirSpec (binaryAffineWhirSpec (params mode)))) Id where
  toFun c :=
    simulateQ verifierCoins (uniformDraw (whirSpec (binaryAffineWhirSpec (params mode))) c)

/-- The honest run of the protocol against its verifier, on the claim `cl`, the word `word8` and
the message `m8`. -/
def run (mode : AffineMode) (cl : LinearClaim G16 (1 + (0 + 2))) :=
  simulateQ (coins + chal mode)
    ((Choreo.oracleReduction (binaryAffineWhir (params mode))).runOutcome cl word8 m8)

/-- The decidable test that a claim holds. -/
def holds {n : ℕ} (cl : LinearClaim G16 n) (m : Fin (2 ^ n) → G16) : Bool := decide (cl.Holds m)

/-! ## The honest run -/

-- For both modes, the verifier accepts the honest run and the folded claim holds on the final
-- message.
/-- info: [true, true] -/
#guard_msgs in
#eval [AffineMode.affine, .equalDegree].map fun mode =>
  match (run mode cl8).2.2 with
  | some ((cl, m), _) => holds cl m
  | none => false

-- Every check of the script holds on the honest transcript.
/-- info: [true, true] -/
#guard_msgs in
#eval [AffineMode.affine, .equalDegree].map fun mode =>
  ((binaryAffineWhir (params mode) cl8).eval word8 (run mode cl8).1).1.all (·.holds)

/-! ## Rejection -/

-- The verifier rejects the honest run on a false claim.
/-- info: [true, true] -/
#guard_msgs in
#eval [AffineMode.affine, .equalDegree].map fun mode => (run mode bad8).2.2.isNone

/-- The closing stage of the protocol. -/
abbrev closeA : CloseSpec G16 0 N8.code := binaryAffineCloseSpec .affine 0 N8 cfgClose

/-- The honest transcript of the affine mode with the final message replaced by `m`. -/
def withFinalMessage (m : Fin (2 ^ 2) → G16) :
    OracleTranscript (whirSpec (binaryAffineWhirSpec (params .affine))) :=
  let sp := Generic.Transcript.split (whirLevelsSpec (params .affine).levels.toLevels)
    (fun _ => closeSpec closeA) (run .affine cl8).1
  let pad := Generic.Transcript.split OracleProtocolSpec.done _ sp.2
  let sc := Generic.Transcript.split (foldLoopSpec closeA.R 0) _ pad.2
  let sm := Generic.Transcript.split (closeMessageSpec closeA) _ sc.2
  Generic.Transcript.append _ (fun _ => closeSpec closeA) sp.1
    (Generic.Transcript.append OracleProtocolSpec.done _ pad.1
      (Generic.Transcript.append _ _ sc.1
        (Generic.Transcript.append (closeMessageSpec closeA) _ ⟨m, ⟨⟩⟩ sm.2)))

/-- The honest final message of the affine mode. -/
def honestFinal : Fin (2 ^ 2) → G16 :=
  let sp := Generic.Transcript.split (whirLevelsSpec (params .affine).levels.toLevels)
    (fun _ => closeSpec closeA) (run .affine cl8).1
  let pad := Generic.Transcript.split OracleProtocolSpec.done _ sp.2
  let sc := Generic.Transcript.split (foldLoopSpec closeA.R 0) _ pad.2
  (Generic.Transcript.split (closeMessageSpec closeA) _ sc.2).1.1

-- Rebuilding the transcript with the honest final message passes every check, and a changed
-- final message fails a check.
/-- info: (true, false) -/
#guard_msgs in
#eval
  let chk (m : Fin (2 ^ 2) → G16) :=
    ((binaryAffineWhir (params .affine) cl8).eval word8 (withFinalMessage m)).1.all (·.holds)
  (chk honestFinal, chk (honestFinal + fun _ => 1))

/-! ## The multilinear out-of-domain sample -/

/-- The protocol of `params mode` with the multilinear out-of-domain sample at its level. -/
def paramsEq (mode : AffineMode) : BinaryAffineParams G16 1 N16 where
  kf := 0
  nf := 2
  Nf := N8
  levels := .cons (N₀ := N16) (N₁ := N8) mode { cfgLevel with oodKind := .multilinear } (.nil N8)
  closeMode := .affine
  close := cfgClose

/-- The challenges of `paramsEq mode`, drawn from the coins `verifierCoins` as in `chal`. -/
def chalEq (mode : AffineMode) :
    QueryImpl (challengeSpec oracleRoles (whirSpec (binaryAffineWhirSpec (paramsEq mode)))) Id
    where
  toFun c :=
    simulateQ verifierCoins (uniformDraw (whirSpec (binaryAffineWhirSpec (paramsEq mode))) c)

/-- The honest run of `paramsEq mode` on the claim `cl`, the word `word8` and the message `m8`. -/
def runEq (mode : AffineMode) (cl : LinearClaim G16 (1 + (0 + 2))) :=
  simulateQ (coins + chalEq mode)
    ((Choreo.oracleReduction (binaryAffineWhir (paramsEq mode))).runOutcome cl word8 m8)

-- With the multilinear sample, the verifier accepts the honest run and the folded claim holds,
-- and the verifier rejects the honest run on a false claim.
/-- info: [(true, true), (true, true)] -/
#guard_msgs in
#eval [AffineMode.affine, .equalDegree].map fun mode =>
  (match (runEq mode cl8).2.2 with
    | some ((cl, m), _) => holds cl m
    | none => false,
    (runEq mode bad8).2.2.isNone)

/-- The completeness hypotheses hold with the multilinear sample, as with the univariate one. -/
theorem paramsEq_complete (mode : AffineMode) : BinaryAffineComplete (paramsEq mode) 3 := by
  cases mode <;>
    exact ⟨4, ⟨4, by decide, by decide, by decide, rfl⟩, by decide, Nat.le_refl 2⟩

/-- Perfect completeness with the multilinear sample. -/
example (mode : AffineMode) :
    Choreo.PerfectlyComplete (binaryAffineWhir (paramsEq mode)) (honestRel N16.code 1 3)
      closeHonestOut :=
  binaryAffine_perfectlyComplete (paramsEq mode) (paramsEq_complete mode)

/-- Over GF(16) with `c = 2`, two distinct messages agree at no more than `3` of the `16`
univariate challenges, and at no more than `32` of the `256` multilinear challenges. -/
example : OodSampleKind.univariate.maxCollisions 16 2 = 3 ∧
    OodSampleKind.univariate.chalCount 16 2 = 16 ∧
    OodSampleKind.multilinear.maxCollisions 16 2 = 32 ∧
    OodSampleKind.multilinear.chalCount 16 2 = 256 :=
  ⟨rfl, rfl, rfl, rfl⟩

/-! ## The rescheduled level -/

/-- The level of the affine mode. -/
abbrev levelA : LevelSpec G16 1 0 N16.code N8.code :=
  binaryAffineLevelSpec .affine 1 N16 N8 cfgLevel

/-- The level part of a transcript of the affine mode. -/
def levelPart (tr : OracleTranscript (whirSpec (binaryAffineWhirSpec (params .affine)))) :
    OracleTranscript (levelSpec levelA) :=
  (Generic.Transcript.split (levelSpec levelA) (fun _ => OracleProtocolSpec.done)
    (Generic.Transcript.split (whirLevelsSpec (params .affine).levels.toLevels)
      (fun _ => closeSpec closeA) tr).1).1

/-- The transcript `tr` of the affine mode with its level part replaced by `lv`. -/
def withLevel (tr : OracleTranscript (whirSpec (binaryAffineWhirSpec (params .affine))))
    (lv : OracleTranscript (levelSpec levelA)) :
    OracleTranscript (whirSpec (binaryAffineWhirSpec (params .affine))) :=
  let sp := Generic.Transcript.split (whirLevelsSpec (params .affine).levels.toLevels)
    (fun _ => closeSpec closeA) tr
  let sl := Generic.Transcript.split (levelSpec levelA) (fun _ => OracleProtocolSpec.done) sp.1
  Generic.Transcript.append _ (fun _ => closeSpec closeA)
    (Generic.Transcript.append (levelSpec levelA) (fun _ => OracleProtocolSpec.done) lv sl.2) sp.2

/-- The honest transcript of the level of the affine mode. -/
def levelTranscript : OracleTranscript (levelSpec levelA) :=
  levelPart (run .affine cl8).1

-- On the honest transcript, the level with the seed before the reads makes the same checks and
-- outputs a claim with the same value as `levelStep`.
/-- info: true -/
#guard_msgs in
#eval
  let a := (levelStepDeferredRead levelA cl8).eval word8 levelTranscript
  let b := (levelStep levelA cl8).eval word8 levelTranscript
  a.1.map (fun c => (c.name, c.holds)) == b.1.map (fun c => (c.name, c.holds)) &&
    a.2.1.value == b.2.1.value

/-! ## Distinct queries and tampered data -/

/-- Run the prover and verifier of `params mode` on the claim `cl`, the word `word` and the
message `m`, with successive coin indices starting at one. -/
def distinctRunOn (mode : AffineMode) (cl : LinearClaim G16 (1 + (0 + 2)))
    (word : (wordSlot G16 N16.D.carrier 1).bundle.Data) (m : Fin (2 ^ (1 + (0 + 2))) → G16) :=
  let W := binaryAffineWhirSpec (params mode)
  let next : QueryImpl unifSpec (StateM ℕ) :=
    ⟨fun n => modifyGet fun i => (⟨i % (n + 1), Nat.mod_lt _ (Nat.succ_pos n)⟩, i + 1)⟩
  let draw : QueryImpl (challengeSpec oracleRoles (whirSpec W)) (StateM ℕ) :=
    ⟨fun c => simulateQ next (uniformDraw (whirSpec W) c)⟩
  (simulateQ (next + draw)
    ((Choreo.oracleReduction (binaryAffineWhir (params mode))).runOutcome cl word m)).run' 1

/-- Run the affine prover and verifier on `cl8` with successive coin indices starting at one. -/
def distinctRun := distinctRunOn .affine cl8 word8 m8

/-- Check every step on a fixed transcript and a supplied input word. -/
def verify (word : (wordSlot G16 N16.D.carrier 1).bundle.Data)
    (tr : OracleTranscript (whirSpec (binaryAffineWhirSpec (params .affine)))) : Bool :=
  ((binaryAffineWhir (params .affine) cl8).eval word tr).1.all (·.holds)

-- The three queries differ from each other and the out-of-domain point. The even row
-- contributes at every query, and the four added claims change the folded value. The
-- components come from the level part `levelPart`, whose type elaborates much faster than the
-- full transcript.
/-- info: (true, true, true) -/
#guard_msgs in
#eval
  let ⟨pre, msg, (α, β), _, z, _, pos, ρ, _⟩ := levelPart distinctRun.1
  let points : List (Fin 16) := List.ofFn pos
  let draws := g 4 == z 0 && points == [5, 6, 7] && g 8 == ρ
  let multipliers := points.all fun p => (α : G16) + β * dom16 p != 0
  let fold := levelA.R.updateClaim pre (α, β) msg cl8
  let accepted := match distinctRun.2.2 with
    | some ((cl, m), _) => holds cl m && cl.value != fold.value
    | none => false
  (draws, multipliers, accepted)

-- Perturb just the even or odd entry of the first sampled column, or just the single
-- out-of-domain answer. Keep all other messages and challenges fixed.
/-- info: (true, false, false, false) -/
#guard_msgs in
#eval
  let tr := distinctRun.1
  let ⟨pre, msg, r, newWord, z, ans, pos, ρ, rest⟩ := levelPart tr
  let tamper (row : Fin 2) := verify
    (fun p i => if p = pos (0 : Fin 3) ∧ i = row then word8 p i + 1 else word8 p i) tr
  let changed := verify word8
    (withLevel tr ⟨pre, msg, r, newWord, z, (fun i j => ans i j + 1), pos, ρ, rest⟩)
  (verify word8 tr, tamper 0, tamper 1, changed)

/-! ## Headroom -/

/-- A message whose row `f₀ = [1, 0, 0, 1]` has the full degree `3` of the code of the level, and
whose row `f₁` is zero. Both affine rounds multiply `f₀ + θ f₁ = f₀` by `X`. -/
def mFull : Fin (2 ^ (1 + (0 + 2))) → G16 := ![1, 0, 0, 0, 0, 0, 1, 0]

/-- The committed word of `mFull`. -/
def wordFull : (wordSlot G16 N16.D.carrier 1).bundle.Data := N16.code.interleavedWord 1 mFull

/-- A claim that holds on `mFull`. -/
def clFull : LinearClaim G16 (1 + (0 + 2)) := ⟨cl8.weight, cl8.weight.inner mFull⟩

-- The level has no room for rows of full degree. With the coins of `distinctRun`, the verifier
-- rejects the honest run on `mFull` in both modes, although the input claim holds, and it
-- accepts the honest run on `m8`, whose rows have headroom.
/-- info: [(true, true), (true, true)] -/
#guard_msgs in
#eval [AffineMode.affine, .equalDegree].map fun mode =>
  ((distinctRunOn mode clFull wordFull mFull).2.2.isNone,
    (distinctRunOn mode cl8 word8 m8).2.2.isSome)

-- The rejection depends on the coins. With the coins of `run`, the out-of-domain point and every
-- position are `1`, and the verifier accepts the honest run on `mFull` in both modes.
/-- info: [true, true] -/
#guard_msgs in
#eval [AffineMode.affine, .equalDegree].map fun mode =>
  (simulateQ (coins + chal mode)
    ((Choreo.oracleReduction (binaryAffineWhir (params mode))).runOutcome clFull wordFull
      mFull)).2.2.isSome

/-- The completeness hypotheses fail for rows below `4`: the round of the level needs
`4 + 1 ≤ 2 ^ 2`. -/
theorem params_not_complete (mode : AffineMode) : ¬ BinaryAffineComplete (params mode) 4 := by
  rintro ⟨_, ⟨_, hroom, -⟩, -⟩
  exact absurd hroom (by decide)

/-! ## Extraction -/

/-- The single fold raises the agreement threshold from `15` to `16` on the first domain. -/
def levelCert : BinaryAffineLevelCert := ⟨8, [⟨9, 1, 1, 1⟩], [4], 4⟩

/-- The fold certificate passes the free-threshold check at the actual round threshold. -/
example : FreeThresholdParams 16 3 (foldThr 15 1 1 0) 9 1 1 1 :=
  BinaryAffineLevelCert.freeThresholdParams_of_checkRounds (cert := levelCert)
    (by decide +kernel) 0 (by decide)

-- The rational error estimate is fractional. On this small field it exceeds one.
/-- info: true -/
#guard_msgs in
#eval
  let r := levelCert.round 0
  freeAffineCount 16 16 3 16 r.D r.M r.B / 16 ^ 2 == (32785 / 12544 : ℚ)

/-- The level commits the second word at threshold `8`. The closing stage has no fold rounds. -/
def certs (mode : AffineMode) : BinaryAffineCerts (params mode) where
  levels := (levelCert, ())
  close := ⟨[], []⟩

-- `binaryAffineExtract` recovers the message from the honest transcript, for both modes.
/-- info: [true, true] -/
#guard_msgs in
#eval [AffineMode.affine, .equalDegree].map fun mode =>
  decide (binaryAffineExtract (params mode) 15 (certs mode) (cl8, word8) (run mode cl8).1 () = m8)

-- The generic extractor runs with the same bounds as the soundness theorem.
/-- info: [true, true] -/
#guard_msgs in
#eval [AffineMode.affine, .equalDegree].map fun mode =>
  let bounds := binaryAffineBounds (params mode) 15 (certs mode)
  decide (whirExtract (binaryAffineWhirSpec (params mode)) bounds (cl8, word8)
    (run mode cl8).1 () = m8)

-- Both modes also recover coefficients outside the prime subfield.
/-- info: [(true, true), (true, true)] -/
#guard_msgs in
#eval [AffineMode.affine, .equalDegree].map fun mode =>
  let m : Fin (2 ^ (1 + (0 + 2))) → G16 := ![g 15, g 7, g 3, g 11, g 8, g 6, 0, 0]
  let word := N16.code.interleavedWord 1 m
  let cl : LinearClaim G16 (1 + (0 + 2)) := ⟨cl8.weight, cl8.weight.inner m⟩
  let out := simulateQ (coins + chal mode)
    ((Choreo.oracleReduction (binaryAffineWhir (params mode))).runOutcome cl word m)
  let recovered := binaryAffineExtract (params mode) 15 (certs mode) (cl, word) out.1 ()
  (out.2.2.isSome, decide (recovered = m))

-- Alter the even and odd entries together so that the folded column stays unchanged.
-- The decoder can discard one of the first five positions. Two errors put the input
-- below the required fifteen agreements.
/-- info: (true, true) -/
#guard_msgs in
#eval
  let tr := distinctRun.1
  let ⟨_, _, (α, β), _⟩ := tr
  let recover (errors : List (Fin 16)) :=
    let word (p : Fin 16) (i : Fin 2) :=
      if errors.contains p then word8 p i + (if i = 0 then 1 else α + β * dom16 p)
      else word8 p i
    binaryAffineExtract (params .affine) 15 (certs .affine) (cl8, word) tr ()
  (decide (recover [2] = m8), decide (recover [2, 3] = 0))

-- The bound charges the root and eleven moves. Each allows five trials with a
-- four-by-four matrix and two right-hand sides.
/-- info: (15744, 3312, 240, 9216, 10944, 2304, 432) -/
#guard_msgs in
#eval
  let cost := whirExtractCostBound (binaryAffineWhirSpec (params .affine)) (run .affine cl8).1
  (cost .mul, cost .eq, cost .inv, cost .add, cost .metadata, cost .valueRead, cost .nodeRead)

/-- At threshold fifteen on the sixteen points of the first domain, at the reduced rate
`ρ₋ = 3 / 16`, the Johnson bound with `η = 1 / 2` allows a list of four candidates. -/
private theorem foldList16 : ListBoundCert 16 3 15 4 := by
  have hρ : johnsonRhoMinus 16 3 = 3 / 16 := by norm_num [johnsonRhoMinus]
  have hu : √((3 : ℝ) / 16) ≤ 7 / 16 := Real.sqrt_le_iff.mpr (by norm_num)
  have hl : 1 / 4 ≤ √((3 : ℝ) / 16) :=
    (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
  refine .johnson (by decide) (by decide) (1 / 2) (by norm_num) ?_ ?_
  · rw [johnsonAgreement, hρ]
    push_cast
    linarith
  · rw [hρ, div_le_iff₀ (by positivity)]
    push_cast
    linarith

/-- **The GF(16) certificates meet the numerical hypotheses of knowledge soundness.** The fold
round passes its check, the fold input has the Johnson certificate `foldList16`, and the new word
on eight points at threshold `8` and degree `3` is in the unique-decoding range. -/
theorem secure16 (mode : AffineMode) : BinaryAffineSecure (params mode) 15 (certs mode) := by
  have hc16 : Fintype.card N16.D.carrier = 16 := Fintype.card_fin 16
  have hc8 : Fintype.card N8.D.carrier = 8 := Fintype.card_fin 8
  refine ⟨⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, trivial⟩, ⟨?_, ?_, ?_⟩⟩
  · rw [hc16]
    decide
  · rw [hc8]
    decide
  · intro j hj
    rw [hc16]
    exact BinaryAffineLevelCert.freeThresholdParams_of_checkRounds (cert := levelCert)
      (by decide +kernel) j hj
  · intro j hj
    rw [hc16, Nat.lt_one_iff.mp hj]
    exact foldList16
  · change ListBoundCert (Fintype.card N8.D.carrier) (2 ^ 2 - 1) 8 4
    rw [hc8]
    exact .unique (by decide) (by decide) (by decide)
  · intro h
    exact absurd h (by decide)
  · change 2 ^ 2 ≤ Fintype.card N8.D.carrier
    rw [hc8]
    decide
  · intro j hj
    exact absurd hj (Nat.not_lt_zero j)
  · intro j hj
    exact absurd hj (Nat.not_lt_zero j)

/-- The extractor of the state function is `binaryAffineExtract`. -/
example (mode : AffineMode)
    (x : LinearClaim G16 (1 + (0 + 2)) × (wordSlot G16 N16.D.carrier 1).bundle.Data)
    (tr : OracleTranscript (whirSpec (binaryAffineWhirSpec (params mode)))) :
    (binaryAffineKnowledgeStateFunction (params mode) 15 (certs mode) (secure16 mode)).extractAlong
      x tr () = some (binaryAffineExtract (params mode) 15 (certs mode) x tr ()) :=
  binaryAffineKnowledgeStateFunction_extractAlong _ _ _ (secure16 mode) x tr ()

/-! ## A level with no out-of-domain sample -/

/-- The level of `cfgLevel` with no out-of-domain sample, so the power schedule has arity `4`. -/
def cfgNoOod : BinaryAffineLevelConfig := { cfgLevel with oodMode := .none, arity := 4 }

/-- The protocol of `params` with the level of `cfgNoOod`. -/
def paramsNoOod (mode : AffineMode) : BinaryAffineParams G16 1 N16 where
  kf := 0
  nf := 2
  Nf := N8
  levels := .cons (N₀ := N16) (N₁ := N8) mode cfgNoOod (.nil N8)
  closeMode := .affine
  close := cfgClose

/-- The certificates of `certs` with the threshold `6` and the list size one for the new word. -/
def certsNoOod (mode : AffineMode) : BinaryAffineCerts (paramsNoOod mode) where
  levels := ({ levelCert with Aout := 6, listSize := 1 }, ())
  close := ⟨[], []⟩

/-- **With no out-of-domain sample, the certificates are satisfiable.** The new word on eight points
at threshold `6` and degree `3` is in the unique-decoding range, since `8 + 3 < 2 * 6`, so the list
size one has a certificate. -/
theorem secureNoOod (mode : AffineMode) :
    BinaryAffineSecure (paramsNoOod mode) 15 (certsNoOod mode) := by
  have hc16 : Fintype.card N16.D.carrier = 16 := Fintype.card_fin 16
  have hc8 : Fintype.card N8.D.carrier = 8 := Fintype.card_fin 8
  refine ⟨⟨⟨?_, ?_, ?_, ?_, ?_, fun _ => le_rfl⟩, trivial⟩, ⟨?_, ?_, ?_⟩⟩
  · rw [hc16]
    decide
  · rw [hc8]
    decide
  · intro j hj
    rw [hc16]
    exact BinaryAffineLevelCert.freeThresholdParams_of_checkRounds (cert := levelCert)
      (by decide +kernel) j hj
  · intro j hj
    rw [hc16, Nat.lt_one_iff.mp hj]
    exact foldList16
  · change ListBoundCert (Fintype.card N8.D.carrier) (2 ^ 2 - 1) 6 1
    rw [hc8]
    exact .unique (by decide) (by decide) le_rfl
  · change 2 ^ 2 ≤ Fintype.card N8.D.carrier
    rw [hc8]
    decide
  · intro j hj
    exact absurd hj (Nat.not_lt_zero j)
  · intro j hj
    exact absurd hj (Nat.not_lt_zero j)

/-! ## Extraction through a certified closing fold -/

/-- Eight evaluation points for linear polynomials in the novel basis. -/
def shortDomain : NovelDomain G16 1 where
  D := N8.D
  sampleable := N8.sampleable
  dom := N8.dom
  β := N8.β
  hβ := fun i hi => N8.hβ i (by omega)

/-- This protocol has only the closing stage, with one equal-degree fold. -/
def shortParams : BinaryAffineParams G16 1 shortDomain where
  kf := 1
  nf := 1
  Nf := shortDomain
  levels := .nil shortDomain
  closeMode := .equalDegree
  close := cfgClose

/-- The closing examples use persistence threshold five and list size four. -/
def closingCert : BinaryAffineCloseCert := ⟨[⟨5, 1, 1, 1⟩], [4]⟩

/-- The fold takes the agreement threshold from `7` to `8`. -/
def shortCerts : BinaryAffineCerts shortParams where
  levels := ()
  close := closingCert

/-- At threshold seven, the Johnson bound allows a list of four candidates. -/
private theorem shortList : ListBoundCert 8 1 7 4 := by
  have hρ : johnsonRhoMinus 8 1 = 1 / 8 := by norm_num [johnsonRhoMinus]
  have hu : √((1 : ℝ) / 8) ≤ 3 / 8 := Real.sqrt_le_iff.mpr (by norm_num)
  have hl : 1 / 4 ≤ √((1 : ℝ) / 8) :=
    (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
  refine .johnson (by decide) (by decide) (1 / 2) (by norm_num) ?_ ?_
  · rw [johnsonAgreement, hρ]
    push_cast
    linarith
  · rw [hρ, div_le_iff₀ (by positivity)]
    push_cast
    linarith

/-- Both fields use the same closing certificate on eight evaluation points. -/
private theorem closingSecure {F : Type} [Field F] (N : NovelDomain F 1)
    (hc : Fintype.card N.D.carrier = 8) : closingCert.Secure 1 N 7 := by
  refine ⟨by rw [hc]; decide, ?_, ?_⟩
  · intro j hj
    rw [hc]
    exact BinaryAffineCloseCert.freeThresholdParams_of_checkRounds
      (cert := closingCert) (by decide +kernel) j hj
  · intro j hj
    rw [hc, Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hj)]
    exact shortList

/-- The closing fold meets the free-threshold and list-size conditions. -/
theorem shortSecure : BinaryAffineSecure shortParams 7 shortCerts :=
  ⟨True.intro, closingSecure shortDomain (Fintype.card_fin 8)⟩

-- The affine term of the joint estimate lies strictly between zero and one.
/-- info: true -/
#guard_msgs in
#eval
  let r := shortCerts.close.round 0
  freeAffineCount 16 8 1 8 r.D r.M r.B / 16 ^ 2 == (769 / 2304 : ℚ)

-- The generic extractor and the state function recover the same closing witness.
/-- info: (true, true, true) -/
#guard_msgs in
#eval
  let m : Fin (2 ^ (1 + 1)) → G16 := ![0, 1, 0, 0]
  let word := shortDomain.code.interleavedWord 1 m
  let w := EvaluableWeight.eq ![g 2, g 3]
  let cl : LinearClaim G16 (1 + 1) := ⟨w, w.inner m⟩
  let W := binaryAffineWhirSpec shortParams
  let draw : QueryImpl (challengeSpec oracleRoles (whirSpec W)) Id :=
    ⟨fun c => simulateQ verifierCoins (uniformDraw (whirSpec W) c)⟩
  let out := simulateQ (coins + draw)
    ((Choreo.oracleReduction (binaryAffineWhir shortParams)).runOutcome cl word m)
  let state := binaryAffineKnowledgeStateFunction shortParams 7 shortCerts shortSecure
  (out.2.2.isSome, decide (whirExtract W (binaryAffineBounds shortParams 7 shortCerts)
    (cl, word) out.1 () = m), decide (state.extractAlong (cl, word) out.1 () = some m))

/-! ## A total error bound below one -/

/-- Eight distinct field elements for evaluating linear polynomials over GF(256). -/
def domain256 : NovelDomain (ConcreteBTField 3) 1 where
  D := ⟨Fin 8⟩
  sampleable := inferInstanceAs (SampleableType (Fin 8))
  dom := ⟨fun i => ConcreteBTField.ofBitVec (BitVec.ofFin (i.castLE (by decide))),
    fun _ _ h => Fin.castLE_injective (by decide) (congrArg (fun x => x.toBitVec.toFin) h)⟩
  β := fun _ => 1
  hβ := by
    unfold AdditiveNTT.Coset.Independent
    decide +kernel

/-- One equal-degree fold followed by three draws and a batched check of arity three. -/
def params256 : BinaryAffineParams (ConcreteBTField 3) 1 domain256 where
  kf := 1
  nf := 1
  Nf := domain256
  levels := .nil domain256
  closeMode := .equalDegree
  close := { cfgClose with queries := 3, checkMode := .batched 3 }

/-- The same numerical certificate as the small closing example. -/
def certs256 : BinaryAffineCerts params256 where
  levels := ()
  close := closingCert

open scoped ENNReal

/-- The two challenge charges for the equal-degree fold are each at most `1/9`. -/
private theorem split256 :
    let e := AffineMode.equalDegree.stageErrors 256 8 1 7 1 3 certs256.close.round
    e.pre 0 ≤ ENNReal.ofReal (1 / 9) ∧ e.main 0 ≤ ENNReal.ofReal (1 / 9) := by
  let ε := AffineMode.equalDegree.foldErr 256 8 1 8 ⟨5, 1, 1, 1⟩
  let r := ε ^ (1 / 2 : ℝ)
  let δ := max (1 / 256 : ℝ≥0∞) r
  change ε / δ ≤ ENNReal.ofReal (1 / 9) ∧ δ ≤ ENNReal.ofReal (1 / 9)
  have count : freeAffineCount 256 8 1 8 1 1 5 = 4873 / 9 := by decide +kernel
  have floor : johnsonFloor 8 1 8 = 1 := by norm_num [johnsonFloor]
  have joint : ε ≤ ENNReal.ofReal (1 / 9) ^ 2 := by
    rw [← ENNReal.ofReal_pow (by norm_num)]
    apply ENNReal.ofReal_le_ofReal
    norm_num [count, floor]
  have hr : r ≤ ENNReal.ofReal (1 / 9) := by
    have h := ENNReal.rpow_le_rpow joint (show 0 ≤ ((2 : ℕ) : ℝ)⁻¹ by norm_num)
    rw [ENNReal.pow_rpow_inv_natCast (by decide)] at h
    simpa [r] using h
  constructor
  · apply ENNReal.div_le_of_le_mul
    calc
      ε = r * r := by
        simpa [r, sq] using (ENNReal.rpow_inv_natCast_pow (n := 2) (by decide) ε).symm
      _ ≤ _ := mul_le_mul' hr (le_max_right _ _)
  · refine max_le ?_ hr
    rw [ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_one, ENNReal.ofReal_ofNat]
    exact ENNReal.div_le_div_left (by norm_num) _

/-- The total includes the split charges, the claim error, missed positions and batching. -/
private theorem total256 :
    binaryAffineErrorSum params256 7 certs256 ≤ ENNReal.ofReal (4291 / 4608) := by
  have hq : Fintype.card (ConcreteBTField 3) = 256 := (getBTFResult 3).fieldFintypeCard
  have hn : Fintype.card domain256.D.carrier = 8 := Fintype.card_fin 8
  change (0 : ℝ≥0∞) + binaryAffineCloseErrorSum .equalDegree 1 domain256 params256.close 7
    certs256.close ≤ _
  simp only [_root_.zero_add, binaryAffineCloseErrorSum, hn, hq, Fin.sum_univ_one,
    Nat.cast_ofNat, show certs256.close.foldListAt 0 = 4 from rfl, Fin.val_zero]
  let e := AffineMode.equalDegree.stageErrors 256 8 1 7 1 3 certs256.close.round
  change e.pre 0 + (e.main 0 + (4 : ℝ≥0∞) * 2 / 256) +
    binaryAffineMissErr 8 3 7 + binaryAffineBatchErr 256 3 1 ≤ _
  have hpre : e.pre 0 ≤ ENNReal.ofReal (1 / 9) := split256.1
  have hmain : e.main 0 ≤ ENNReal.ofReal (1 / 9) := split256.2
  grw [hpre, hmain]
  have claim : (4 : ℝ≥0∞) * 2 / 256 = ENNReal.ofReal (8 / 256) := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num)]
    norm_num
  rw [claim]
  norm_num [binaryAffineMissErr, binaryAffineBatchErr, ← ENNReal.ofReal_add,
    ENNReal.ofReal_le_ofReal_iff]

/-- **A non-vacuity check over GF(256).** The parameters meet the security hypotheses and give
total error below one. They have no levels: the protocol is the closing stage with one fold. -/
theorem secure256 :
    BinaryAffineSecure params256 7 certs256 ∧ binaryAffineErrorSum params256 7 certs256 < 1 :=
  ⟨⟨True.intro, closingSecure domain256 (Fintype.card_fin 8)⟩,
    total256.trans_lt (ENNReal.ofReal_lt_one.mpr (by norm_num))⟩

/-- info: 'WhirBinaryAffineTest.secure256'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms secure256

/-- **The state-restoration error over GF(256) with no queries.** At query budget zero, the error
`whirSRError` of the state-restoration and Fiat–Shamir theorems
(`binaryAffine_fiatShamir_knowledgeSoundness`) for these parameters is at most `4291 / 4608`.
The position node contributes `(7 / 8) ^ 3 = 343 / 512` to both the maximum node error and a
path sum. Thus `whirSRError` exceeds one for every query budget `Q ≥ 1`. -/
theorem srError256_zero :
    whirSRError (binaryAffineWhirSpec params256) (binaryAffineBounds params256 7 certs256)
      (binaryAffineErrors params256 7 certs256) 0 ≤ ENNReal.ofReal (4291 / 4608) :=
  (binaryAffine_whirSRError_zero_le params256 7 certs256).trans total256

/-- info: 'WhirBinaryAffineTest.srError256_zero'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms srError256_zero

/-! ## A level with error below one over GF(256) -/

/-- One affine fold followed by eight independent draws. The level batches the folded claim
and the eight position claims. At closing, the verifier draws four positions, removes
duplicates and checks the remaining positions directly. -/
def levelParams256 : BinaryAffineParams (ConcreteBTField 3) 1 domain256 where
  kf := 0
  nf := 1
  Nf := domain256
  levels := .cons (N₀ := domain256) (N₁ := domain256) .affine
    { cfgNoOod with queries := 8, arity := 9 } (.nil domain256)
  closeMode := .affine
  close := { cfgClose with queries := 4, checkMode := .direct }

/-- The input word needs six agreements and the folded word needs seven. The new commitment
needs five. The input and the new commitment each have at most one candidate. -/
def levelCert256 : BinaryAffineLevelCert := ⟨5, [⟨5, 1, 1, 1⟩], [1], 1⟩

/-- The ordinary level performs the only fold. -/
def levelCerts256 : BinaryAffineCerts levelParams256 where
  levels := (levelCert256, ())
  close := ⟨[], []⟩

-- Constant rows leave room for the affine shift to degree one.
example : BinaryAffineComplete levelParams256 1 :=
  ⟨2, ⟨2, by decide, by decide, by decide, rfl⟩, by decide, trivial⟩

private theorem levelSecure256 : BinaryAffineSecure levelParams256 6 levelCerts256 := by
  have hn : Fintype.card domain256.D.carrier = 8 := Fintype.card_fin 8
  refine ⟨⟨⟨?_, ?_, ?_, ?_, ?_, fun _ => le_rfl⟩, trivial⟩, ⟨?_, ?_, ?_⟩⟩
  · rw [hn]
    decide
  · rw [hn]
    decide
  · intro j hj
    rw [hn]
    exact BinaryAffineLevelCert.freeThresholdParams_of_checkRounds (cert := levelCert256)
      (by decide +kernel) j hj
  · intro j hj
    rw [hn, Nat.lt_one_iff.mp hj]
    exact ListBoundCert.unique (by decide) (by decide) (by decide)
  · rw [hn]
    exact ListBoundCert.unique (by decide) (by decide) (by decide)
  · change 2 ^ 1 ≤ Fintype.card domain256.D.carrier
    rw [hn]
    decide
  · intro j hj
    exact absurd hj (Nat.not_lt_zero j)
  · intro j hj
    exact absurd hj (Nat.not_lt_zero j)

/-- The fold costs `577 / 256²` and the claim and batch cost `2 / 256` and `8 / 256`.
The two miss bounds are `(6 / 8) ^ 8` and `(4 / 8) ^ 4`. -/
private theorem levelTotal256 :
    binaryAffineErrorSum levelParams256 6 levelCerts256 = ENNReal.ofReal (6897 / 32768) := by
  have hq : Fintype.card (ConcreteBTField 3) = 256 := (getBTFResult 3).fieldFintypeCard
  have hn : Fintype.card domain256.D.carrier = 8 := Fintype.card_fin 8
  change binaryAffineLevelErrorSum (k' := 0) (c' := 1) .affine 1 domain256
    { cfgNoOod with queries := 8, arity := 9 } 6 levelCert256 + 0 +
    binaryAffineCloseErrorSum .affine 0 domain256 levelParams256.close 5 levelCerts256.close = _
  simp only [binaryAffineLevelErrorSum, binaryAffineCloseErrorSum, hn, hq, Fin.sum_univ_one,
    Finset.univ_eq_empty, Finset.sum_empty, Fin.val_zero, Nat.cast_ofNat, _root_.add_zero,
    _root_.zero_add]
  change 0 + (affineCountError 256 8 1 7 ⟨5, 1, 1, 1⟩ + (1 : ℝ≥0∞) * 2 / 256) + 0 +
    binaryAffineMissErr 8 8 6 + binaryAffineBatchErr 256 9 1 + (binaryAffineMissErr 8 4 4 + 0) = _
  have count : freeAffineCount 256 8 1 7 1 1 5 = 577 := by decide +kernel
  have claim : (1 : ℝ≥0∞) * 2 / 256 = ENNReal.ofReal (2 / 256) := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num)]
    norm_num
  rw [claim]
  norm_num [affineCountError, count, binaryAffineMissErr, binaryAffineBatchErr,
    ← ENNReal.ofReal_add]

/-- The ordinary level and closing stage meet the security hypotheses with total error
below one. Unique decoding at five agreements lets the level omit out-of-domain sampling. -/
theorem secureLevel256 :
    BinaryAffineSecure levelParams256 6 levelCerts256 ∧
      binaryAffineErrorSum levelParams256 6 levelCerts256 < 1 :=
  ⟨levelSecure256, levelTotal256.trans_lt (ENNReal.ofReal_lt_one.mpr (by norm_num))⟩

/-- info: 'WhirBinaryAffineTest.secureLevel256'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms secureLevel256

/-- Uniformly sample GF(256) by drawing its eight bits. -/
local instance g256Sampleable : SampleableType (ConcreteBTField 3) :=
  SampleableType.ofEquiv (α := Fin 256)
    ⟨fun i => ConcreteBTField.ofBitVec (BitVec.ofFin i), fun x => x.toBitVec.toFin,
      fun _ => rfl, fun _ => rfl⟩

/-- Round-by-round knowledge soundness for the ordinary level and its closing stage.
The node errors sum to less than one on every path. -/
theorem rbrLevel256 :
    (oracleVerifier (binaryAffineWhir levelParams256)).rbrKnowledgeSoundness
      {q | whirInRel domain256.code 1 6 q.1 q.2}
      {q | whirOutRel .direct q.1 q.2}
      (whirRbrError (binaryAffineWhirSpec levelParams256)
        (binaryAffineBounds levelParams256 6 levelCerts256)
        (binaryAffineErrors levelParams256 6 levelCerts256)) ∧
    ∀ p, ∑ c ∈ challengeNodesOn oracleRoles (whirSpec (binaryAffineWhirSpec levelParams256)) p,
      whirRbrError (binaryAffineWhirSpec levelParams256)
        (binaryAffineBounds levelParams256 6 levelCerts256)
        (binaryAffineErrors levelParams256 6 levelCerts256) c < 1 :=
  ⟨binaryAffine_rbrKnowledgeSoundness _ _ _ secureLevel256.1,
    fun path => (binaryAffineRbrError_sum_le _ _ _ path).trans_lt secureLevel256.2⟩

/-- info: 'WhirBinaryAffineTest.rbrLevel256'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rbrLevel256

/-! ## State restoration with a positive query budget -/

open PFunctor Interaction.TwoParty.Lens

/-- At every node there is at least one branch, even after an arbitrary public message. -/
private def HasBranches : OracleProtocolSpec → Prop
  | .pure _ => True
  | .liftBind a next => Nonempty (OraclePoly.B a) ∧ ∀ b, HasBranches (next b)

/-- When every prefix extends to a path, some path sum bounds each challenge charge. -/
private theorem node_le_pathSum (p : OracleProtocolSpec) (h : HasBranches p)
    (ε : ChallengeNode oracleRoles p → ℝ≥0∞) :
    Nonempty (FreeM.Path p) ∧ ∀ c, ∃ path : FreeM.Path p,
      ε c ≤ ∑ d ∈ challengeNodesOn oracleRoles p path, ε d := by
  induction p using FreeM.rec with
  | pure _ => exact ⟨⟨⟨⟩⟩, fun c => c.val.elim⟩
  | liftBind a next ih =>
    rw [HasBranches] at h
    have sub := fun b => ih b (h.2 b) (fun c => ε ⟨.inr ⟨b, c.val⟩, c.property⟩)
    obtain ⟨b⟩ := h.1
    obtain ⟨t⟩ := (sub b).1
    refine ⟨⟨⟨b, t⟩⟩, ?_⟩
    rintro ⟨(_ | ⟨x, n⟩), hc⟩
    · change owner oracleRoles a = .receiver at hc
      refine ⟨⟨b, t⟩, ?_⟩
      rw [sum_challengeNodesOn_receiver hc]
      exact le_add_of_nonneg_right (by positivity)
    · obtain ⟨u, hu⟩ := (sub x).2 ⟨n, hc⟩
      refine ⟨⟨x, u⟩, ?_⟩
      cases ha : owner oracleRoles a with
      | sender => rw [sum_challengeNodesOn_sender ha]; exact hu
      | receiver =>
        rw [sum_challengeNodesOn_receiver ha]
        exact hu.trans (le_add_of_nonneg_left (by positivity))

/-- The only public messages that select a branch are the four fold scalars and the
closing coefficients. The prover can send zeros at either node. -/
private theorem levelBranches256 :
    HasBranches (whirSpec (binaryAffineWhirSpec levelParams256)) := by
  refine ⟨⟨()⟩, fun _ => ⟨⟨⟨0, 0, 0, 0⟩⟩, fun _ => ⟨⟨()⟩, fun _ => ?_⟩⟩⟩
  refine ⟨⟨()⟩, fun _ => ⟨⟨()⟩, fun _ => ⟨⟨()⟩, fun _ => ?_⟩⟩⟩
  exact ⟨⟨fun _ => 0⟩, fun _ => ⟨⟨()⟩, fun _ => trivial⟩⟩

/-- With three state-restoration queries, the largest node error counts three times
and the largest path sum once. Each is at most `6897 / 32768`. -/
theorem srErrorLevel256 :
    whirSRError (binaryAffineWhirSpec levelParams256)
      (binaryAffineBounds levelParams256 6 levelCerts256)
      (binaryAffineErrors levelParams256 6 levelCerts256) 3 < 1 := by
  have nodes := node_le_pathSum _ levelBranches256
    (whirRbrError (binaryAffineWhirSpec levelParams256)
      (binaryAffineBounds levelParams256 6 levelCerts256)
      (binaryAffineErrors levelParams256 6 levelCerts256))
  have bound := binaryAffine_whirSRError_le levelParams256 6 levelCerts256 3
  refine bound.trans_lt (lt_of_le_of_lt (b := (3 : ℝ≥0∞) *
    binaryAffineErrorSum levelParams256 6 levelCerts256 +
    binaryAffineErrorSum levelParams256 6 levelCerts256) ?_ ?_)
  · refine add_le_add (mul_le_mul' le_rfl (iSup_le fun c => ?_)) le_rfl
    obtain ⟨p, hp⟩ := nodes.2 c
    exact hp.trans (binaryAffineRbrError_sum_le levelParams256 6 levelCerts256 p)
  · rw [levelTotal256, show (3 : ℝ≥0∞) = 2 + 1 by norm_num, add_mul, two_mul, one_mul]
    norm_num [← ENNReal.ofReal_add, ENNReal.ofReal_lt_one]

/-- info: 'WhirBinaryAffineTest.srErrorLevel256'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms srErrorLevel256

/-- info: 'WhirBinaryAffineTest.levelParams256'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms levelParams256

/-- info: 'WhirBinaryAffineTest.levelCert256' does not depend on any axioms -/
#guard_msgs in
#print axioms levelCert256

/-- info: 'WhirBinaryAffineTest.levelCerts256'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms levelCerts256

/-- info: 'WhirBinaryAffineTest.g256Sampleable'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms g256Sampleable

/-! ## Hypotheses and certificates -/

/-- The numerical hypotheses of completeness hold for rows below `3`: the level has room for one
round, the folded rows are below `4`, five claims fit the arity, and two positions fit the
arity of the closing check. -/
theorem params_complete (mode : AffineMode) : BinaryAffineComplete (params mode) 3 := by
  cases mode <;>
    exact ⟨4, ⟨4, by decide, by decide, by decide, rfl⟩, by decide, Nat.le_refl 2⟩

/-- Perfect completeness of the test protocol. -/
example (mode : AffineMode) :
    Choreo.PerfectlyComplete (binaryAffineWhir (params mode)) (honestRel N16.code 1 3)
      closeHonestOut :=
  binaryAffine_perfectlyComplete (params mode) (params_complete mode)

-- A round certificate passes the closed-form check, and a weaker one fails it.
/-- info: (true, false) -/
#guard_msgs in
#eval (RoundCert.check 8 1 7 ⟨5, 1, 1, integerRootBudget 1 7 1 1⟩,
  RoundCert.check 8 1 7 ⟨4, 1, 1, integerRootBudget 1 7 1 1⟩)

/-- A passing round certificate gives free-threshold parameters, by `decide`. -/
example : FreeThresholdParams 8 1 7 5 1 1 (integerRootBudget 1 7 1 1) :=
  RoundCert.freeThresholdParams_of_check (r := ⟨5, 1, 1, integerRootBudget 1 7 1 1⟩)
    (by decide +kernel)

/-- A level certificate of one round from the threshold `6` passes the check of its rounds at
the threshold `7` of its round. -/
example : FreeThresholdParams 8 1 (foldThr 6 1 1 0) 5 1 1 (integerRootBudget 1 7 1 1) :=
  BinaryAffineLevelCert.freeThresholdParams_of_checkRounds
    (cert := ⟨0, [⟨5, 1, 1, integerRootBudget 1 7 1 1⟩], [], 0⟩) (by decide +kernel) 0
    (by decide)

-- The first fold uses threshold seven and executes at index one. Only the last fold,
-- at threshold eight, permits a persistence threshold of seven.
/-- info: (false, true) -/
#guard_msgs in
#eval
  let check (b₀ b₁ : ℕ) := BinaryAffineCloseCert.checkRounds 8 1 6 2
    ⟨[⟨b₀, 1, 1, 1⟩, ⟨b₁, 1, 1, 1⟩], []⟩
  (check 5 7, check 7 5)

/-! ## The main theorems -/

#check @MulX.novelBasis_spec
#check @binaryAffine_perfectlyComplete
#check @binaryAffineSecure_whirSecurity
#check @binaryAffineWhirErrorSum_le
#check @binaryAffineRbrError_sum_le
#check @binaryAffine_rbrKnowledgeSoundness
#check @binaryAffine_nonAdaptiveKnowledgeSoundnessWithResources
#check @binaryAffine_fiatShamir_knowledgeSoundness
#check @binaryAffineKnowledgeStateFunction_extractAlong
#check @levelStepDeferredRead_eval
#check @levelStepDeferredRead_decision

/-! ## Axioms of the main theorems and extractors -/

/-- info: 'WhirBinaryAffineTest.shortSecure'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms shortSecure

/-- info: 'Whir.MulX.novelBasis' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MulX.novelBasis

/-- info: 'Whir.RoundCert.freeThresholdParams_of_check'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms RoundCert.freeThresholdParams_of_check

/-- info: 'Whir.binaryAffineExtract' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms binaryAffineExtract

/-- info: 'Whir.MulX.novelBasis_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MulX.novelBasis_spec

/-- info: 'Whir.levelStepDeferredRead_eval'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms levelStepDeferredRead_eval

/-- info: 'Whir.levelStepDeferredRead_decision'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms levelStepDeferredRead_decision

/-- info: 'Whir.OodSampleKind.sample_collisionBound'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OodSampleKind.sample_collisionBound

/-- info: 'Whir.OodSampleKind.card_chal'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OodSampleKind.card_chal

/-- info: 'Whir.OodSampleKind.maxCollisions_sample'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OodSampleKind.maxCollisions_sample

/-- info: 'Whir.binaryAffineComplete_whirComplete'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms binaryAffineComplete_whirComplete

/-- info: 'Whir.AffineMode.round_rowLiftCompat'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AffineMode.round_rowLiftCompat

/-- info: 'WhirBinaryAffineTest.secure16'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms secure16

/-- info: 'WhirBinaryAffineTest.secureNoOod'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms secureNoOod

/-- info: 'Whir.SamplerMode.missCount_le'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SamplerMode.missCount_le

/-- info: 'Whir.binaryAffineCloseSecurity'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms binaryAffineCloseSecurity

/-- info: 'Whir.binaryAffineSecure_whirSecurity'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms binaryAffineSecure_whirSecurity

/-- info: 'Whir.binaryAffineWhirErrorSum_eq'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms binaryAffineWhirErrorSum_eq

/-- info: 'Whir.binaryAffineWhirErrorSum_le'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms binaryAffineWhirErrorSum_le

/-- info: 'Whir.binaryAffineExtract_eq_whirExtract'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms binaryAffineExtract_eq_whirExtract

/-- info: 'Whir.RoundCert.freeThresholdParams_of_checkAffineFoldRound'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms RoundCert.freeThresholdParams_of_checkAffineFoldRound

/-- info: 'Whir.BinaryAffineLevelCert.freeThresholdParams_of_checkRounds'
depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BinaryAffineLevelCert.freeThresholdParams_of_checkRounds

/-- info: 'Whir.BinaryAffineCloseCert.freeThresholdParams_of_checkRounds'
depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BinaryAffineCloseCert.freeThresholdParams_of_checkRounds

/-- info: 'Whir.AffineMode.round_complete'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AffineMode.round_complete

/-- info: 'Whir.AffineMode.round_securityProperties'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AffineMode.round_securityProperties

/-- info: 'Whir.AffineMode.round_mcaEstimate'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AffineMode.round_mcaEstimate

/-- info: 'Whir.binaryAffine_perfectlyComplete'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms binaryAffine_perfectlyComplete

/-- info: 'Whir.binaryAffineLevelSecurity'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms binaryAffineLevelSecurity

/-- info: 'Whir.BinaryAffineLevels.secure_toBounds'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms BinaryAffineLevels.secure_toBounds

/-- info: 'Whir.binaryAffineKnowledgeStateFunction_extractAlong'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms binaryAffineKnowledgeStateFunction_extractAlong

/-- info: 'Whir.binaryAffineKnowledgeStateFunction_locallyBounded'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms binaryAffineKnowledgeStateFunction_locallyBounded

/-- info: 'Whir.binaryAffineRbrError_sum_le'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms binaryAffineRbrError_sum_le

/-- info: 'Whir.binaryAffine_rbrKnowledgeSoundness'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms binaryAffine_rbrKnowledgeSoundness

/-- info: 'Whir.binaryAffine_nonAdaptiveKnowledgeSoundnessWithResources'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms binaryAffine_nonAdaptiveKnowledgeSoundnessWithResources

/-- info: 'Whir.binaryAffine_srKnowledgeSoundnessWithResources'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms binaryAffine_srKnowledgeSoundnessWithResources

/-- info: 'Whir.binaryAffine_fiatShamir_knowledgeSoundness'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms binaryAffine_fiatShamir_knowledgeSoundness

/-- info: 'Whir.binaryAffine_whirSRError_le'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms binaryAffine_whirSRError_le

/-- info: 'Whir.binaryAffine_whirSRError_zero_le'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms binaryAffine_whirSRError_zero_le

/-- info: 'Whir.binaryAffine_fiatShamir_knowledgeSoundnessWithResources'
depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms binaryAffine_fiatShamir_knowledgeSoundnessWithResources

/-- info: 'Whir.AffineMode.round_growth'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AffineMode.round_growth

/-- info: 'Whir.AffineMode.round_loss'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AffineMode.round_loss

/-- info: 'Whir.AffineMode.round_claimDegree'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AffineMode.round_claimDegree

/-- info: 'Whir.MulX.novelBasis_mulX_apply'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MulX.novelBasis_mulX_apply

/-- info: 'Whir.binaryAffineLevelBounds_thr'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms binaryAffineLevelBounds_thr

/-- info: 'Whir.BinaryAffineLevels.outThr_toBounds'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms BinaryAffineLevels.outThr_toBounds

/-- info: 'Whir.SamplerMode.missBound'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SamplerMode.missBound

/-- info: 'Whir.binaryAffineKnowledgeStateFunction'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms binaryAffineKnowledgeStateFunction

/-- info: 'Whir.binaryAffineBounds'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms binaryAffineBounds

end WhirBinaryAffineTest
