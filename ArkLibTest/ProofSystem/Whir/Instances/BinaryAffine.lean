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

Checks of `ArkLib.ProofSystem.Whir.Instances.BinaryAffine` over the binary tower field with
`16` elements. The protocol has one level and the closing stage. The level folds one row bit of a
message of `2 ^ 3` entries, committed under the novel-basis code of the whole field, and commits
the folded message under the novel-basis code of a subspace of `8` points with another basis. So
the domain, the rate and the basis change at the level. It draws one out-of-domain sample, three
positions with repeats, and batches the claims with the power schedule. The closing stage reads
two positions without repeats and checks the claims batched.

* The basis `1, 2, 4, 8` and the basis `1, 3, 5, 9` are independent, by `decide`.
* `MulX.novelBasis` multiplies by `X` in the novel basis on messages with room for the shift, and
  drops the top term otherwise.
* For both affine modes, the honest prover runs against the verifier and the verifier accepts. A
  false input claim is rejected, and so is a transcript whose final message is changed.
* The rescheduled level `levelStepDeferredRead` makes the same checks and outputs the same claim as
  `levelStep` on the honest transcript of the level.
* The extractor `binaryAffineExtract` recovers the message from an honest transcript.
* The numerical hypotheses of completeness hold, and a round certificate passes its check.
* The main theorems elaborate.

## References

* `ArkLib.ProofSystem.Whir.Instances.BinaryAffine`: the protocol under test.
-/

namespace WhirBinaryAffineTest

open Whir Interactive Interactive.Choreo Interaction OracleComp ConcreteBinaryTower ReedSolomon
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

/-- Another basis, `1, 3, 5, 9`. -/
def βalt (i : ℕ) : G16 := g (2 ^ i ||| 1)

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

/-- The closing stage: two positions without repeats, the batched check with arity `2`, and the
direct terminal mode. -/
def cfgClose : BinaryAffineCloseConfig where
  queries := 2
  sampler := .dedup
  checkMode := .batched
  checkArity := 2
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
  toFun c := simulateQ verifierCoins (uniformDraw (whirSpec (binaryAffineWhirSpec (params mode))) c)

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
  let sc := Generic.Transcript.split (foldLoopSpec closeA.R 0) _ sp.2
  let sm := Generic.Transcript.split (finalMessageSpec G16 2) _ sc.2
  Generic.Transcript.append _ (fun _ => closeSpec closeA) sp.1
    (Generic.Transcript.append _ _ sc.1
      (Generic.Transcript.append (finalMessageSpec G16 2) _ ⟨m, ⟨⟩⟩ sm.2))

/-- The honest final message of the affine mode. -/
def honestFinal : Fin (2 ^ 2) → G16 :=
  let sp := Generic.Transcript.split (whirLevelsSpec (params .affine).levels.toLevels)
    (fun _ => closeSpec closeA) (run .affine cl8).1
  let sc := Generic.Transcript.split (foldLoopSpec closeA.R 0) _ sp.2
  (Generic.Transcript.split (finalMessageSpec G16 2) _ sc.2).1.1

-- Rebuilding the transcript with the honest final message passes every check, and a changed
-- final message fails a check.
/-- info: (true, false) -/
#guard_msgs in
#eval
  let chk (m : Fin (2 ^ 2) → G16) :=
    ((binaryAffineWhir (params .affine) cl8).eval word8 (withFinalMessage m)).1.all (·.holds)
  (chk honestFinal, chk (honestFinal + fun _ => 1))

/-! ## The rescheduled level -/

/-- The level of the affine mode. -/
abbrev levelA : LevelSpec G16 1 0 N16.code N8.code :=
  binaryAffineLevelSpec .affine 1 N16 N8 cfgLevel

/-- The honest transcript of the level of the affine mode. -/
def levelTranscript : OracleTranscript (levelSpec levelA) :=
  (Generic.Transcript.split (levelSpec levelA) (fun _ => OracleProtocolSpec.done)
    (Generic.Transcript.split (whirLevelsSpec (params .affine).levels.toLevels)
      (fun _ => closeSpec closeA) (run .affine cl8).1).1).1

-- On the honest transcript, the level with the seed before the reads makes the same checks and
-- outputs a claim with the same value as `levelStep`.
/-- info: true -/
#guard_msgs in
#eval
  let a := (levelStepDeferredRead levelA cl8).eval word8 levelTranscript
  let b := (levelStep levelA cl8).eval word8 levelTranscript
  a.1.map (fun c => (c.name, c.holds)) == b.1.map (fun c => (c.name, c.holds)) &&
    a.2.1.value == b.2.1.value

/-! ## Extraction -/

/-- The certificates: threshold `15` on the first word and `8` on the second. The extractor
reads only the thresholds, so the round certificates and the list sizes are placeholders. -/
def certs (mode : AffineMode) : BinaryAffineCerts (params mode) where
  levels := (⟨8, [], [], 1⟩, ())
  close := ⟨[], []⟩

/-- The bits `0` and `1`. The extractor searches only the messages with entries in this list,
since a search over the whole field enumerates `16 ^ 8` messages. The entries of `m8` are
bits. -/
def bits : List G16 := [0, 1]

-- `binaryAffineExtract` recovers the message from the honest transcript, for both modes.
/-- info: [true, true] -/
#guard_msgs in
#eval [AffineMode.affine, .equalDegree].map fun mode =>
  decide (binaryAffineExtract (params mode) 15 (certs mode) bits (cl8, word8) (run mode cl8).1 () =
    m8)

/-- The extractor of the state function is `binaryAffineExtract`. -/
example (mode : AffineMode) (h : BinaryAffineSecure (params mode) 15 (certs mode))
    (elems : List G16) (helems : ∀ a, a ∈ elems)
    (x : LinearClaim G16 (1 + (0 + 2)) × (wordSlot G16 N16.D.carrier 1).bundle.Data)
    (tr : OracleTranscript (whirSpec (binaryAffineWhirSpec (params mode)))) :
    (binaryAffineKnowledgeStateFunction (params mode) 15 (certs mode) h elems helems).extractAlong
      x tr () = some (binaryAffineExtract (params mode) 15 (certs mode) elems x tr ()) :=
  binaryAffineKnowledgeStateFunction_extractAlong _ _ _ h elems helems x tr ()

/-! ## Hypotheses and certificates -/

/-- The numerical hypotheses of completeness hold for rows below `3`: the level has room for one
round, the folded rows are below `4`, five claims fit the arity, and two positions fit the
arity of the closing check. -/
theorem params_complete (mode : AffineMode) : BinaryAffineComplete (params mode) 3 := by
  cases mode <;> exact ⟨4, ⟨4, by decide, by decide, by decide, rfl⟩, by decide, fun _ => by decide⟩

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

/-! ## The main theorems -/

#check @MulX.novelBasis_spec
#check @binaryAffine_perfectlyComplete
#check @binaryAffineSecure_whirSecurity
#check @binaryAffineWhirErrorSum_le
#check @binaryAffineRbrError_sum_le
#check @binaryAffine_rbrKnowledgeSoundness
#check @binaryAffine_classicalKnowledgeSoundnessWithResources
#check @binaryAffine_fiatShamir_knowledgeSoundness
#check @binaryAffineKnowledgeStateFunction_extractAlong
#check @levelStepDeferredRead_eval

/-! ## Axioms of the fully proved parts -/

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

/-- info: 'Whir.binaryAffineComplete_whirComplete'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms binaryAffineComplete_whirComplete

/-- info: 'Whir.mcaBoundAt_of_mcaBound'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms mcaBoundAt_of_mcaBound

/-- info: 'Whir.AffineMode.round_rowLiftCompat'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AffineMode.round_rowLiftCompat

/-- info: 'Whir.NovelDomain.card_candidates_le_of_johnson'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NovelDomain.card_candidates_le_of_johnson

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

/-- info: 'Whir.binaryAffineWhirErrorSum_le'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms binaryAffineWhirErrorSum_le

/-- info: 'Whir.binaryAffineExtract_eq_whirExtract'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms binaryAffineExtract_eq_whirExtract

end WhirBinaryAffineTest
