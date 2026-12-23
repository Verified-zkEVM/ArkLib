/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen
-/
module

public import ArkLib.Interactive.Security.Completeness
public import ArkLib.ProofSystem.Binius.Binius64.Opening.Protocol
import ArkLib.ProofSystem.Binius.Binius64.Encoding.Trace
import ArkLib.ProofSystem.Binius.Binius64.Opening.Proofs.HonestTranscript
import ArkLib.ProofSystem.Binius.Binius64.Opening.SpecCorrectness
import ArkLib.ProofSystem.Binius.Binius64.Opening.Proofs.VerifierCorrectness

/-!
# Perfect completeness of the Binius64 opening

An exact encoded witness and true product-sum claim give an accepting outcome
for every field-challenge sequence and query tuple drawn by the uniform sampler.

## Main statements

* `oracleProof_perfectCompleteness`

## References

* [Diamond, B. E., and Posen, J., *Polylogarithmic Proofs for Multilinears over
  Binary Towers*][DP24]

Parts of this file were produced with Codex, Antigravity, and Claude.
-/

@[expose] public section

namespace Binius.Binius64.Opening

open Interactive Interaction OracleComp OracleSpec
open Interaction.TwoParty.Lens
open Encoding (PackedWitness encodeWitness encodeWitness_getD)
open scoped BigOperators

private theorem encode_exact_array (config : AdditiveFri.Config)
    (witness : PackedWitness config) (input : Word Ghash config.logInputLength)
    (hEncoding : encodeWitness config witness = some input) :
    Encoding.encodeInterleaved config.logDimension config.logInvRate config.logBatchSize
      (Array.ofFn (witness ∘ finFunctionFinEquiv.symm)) = some (Array.ofFn input) := by
  obtain ⟨word, hWord, hSymbols⟩ := encodeWitness_getD config witness hEncoding
  have hSize : word.size = 2 ^ config.logInputLength := Encoding.size_of_encodeInterleaved hWord
  have hArray : word = Array.ofFn input := by
    apply Array.ext
    · simpa using hSize
    · intro i hi hi'
      have h := hSymbols ⟨i, hSize ▸ hi⟩
      simpa [Array.getD_eq_getD_getElem?, getElem?_pos word i hi] using h.symm
  simpa only [hArray] using hWord

/-- The oracle verifier accepts an exact input when the transcript contains the honest
sumcheck messages and FRI words for its recorded challenges. -/
private theorem verifyWith_honest_words (config : AdditiveFri.Config)
    (stmt : Opening.Statement Ghash config.challengeCount)
    (input : Word Ghash config.logInputLength)
    (witness : PackedWitness config)
    (tr : OracleTranscript (protocolSpec Ghash config)) (hConfig : config.isValid = true)
    (hDomain : config.logLength < 128)
    (hEncoding : encodeWitness config witness = some input)
    (hTarget : stmt.target = ∑ y, stmt.multiplier y * witness y)
    (hChallenges : (viewData (schedule config)
      (toView (protocolSpec Ghash config) tr)).challenges.length = config.challengeCount)
    (hQueryCount :
      (viewData (schedule config) (toView (protocolSpec Ghash config) tr)).queries.length =
        config.queryCount)
    (hQueries : ∀ q ∈ (viewData (schedule config) (toView (protocolSpec Ghash config) tr)).queries,
      q < 2 ^ config.logLength)
    (hWords : committedWords (schedule config) tr = AdditiveFri.honestTrace config gaoMateerTwiddle
      (Array.ofFn input)
      (viewData (schedule config) (toView (protocolSpec Ghash config) tr)).challenges.toArray)
    (hRounds :
      let data := viewData (schedule config) (toView (protocolSpec Ghash config) tr)
      data.rounds.toArray =
        CompressedSumcheck.honestRounds stmt.multiplier witness data.challenges.toArray) :
    (verifier config gaoMateerTwiddle).verifyWith stmt (toView (protocolSpec Ghash config) tr)
      (input, viewMessages (protocolSpec Ghash config) tr) = some () := by
  refine (verifyWith_eq_verify_of_honest_words config gaoMateerTwiddle stmt input tr
    hConfig hChallenges hWords).trans ?_
  let data := viewData (schedule config) (toView (protocolSpec Ghash config) tr)
  let words := committedWords (schedule config) tr
  let evaluate := fun challenges : Array Ghash =>
    stmt.evaluateMultiplier fun i => challenges[i.val]?.getD 0
  let packed := Array.ofFn (witness ∘ finFunctionFinEquiv.symm)
  let point : Fin config.challengeCount → Ghash := fun i =>
    data.challenges.toArray[i.val]?.getD 0
  have hCount : data.challenges.toArray.size = config.challengeCount := by
    simpa [data] using hChallenges
  have hQueryCount' : data.queries.toArray.size = config.queryCount := by
    simpa [data] using hQueryCount
  have hQueries' : ∀ q ∈ data.queries.toArray, q < 2 ^ config.logLength := by
    simpa [data] using hQueries
  have hInputSize : (Array.ofFn input).size = 2 ^ config.logInputLength := Array.size_ofFn
  have hProve : AdditiveFri.prove config gaoMateerTwiddle (Array.ofFn input)
      data.challenges.toArray = some words.toArray := by
    rw [AdditiveFri.prove_eq_honestTrace _ _ _ _ hConfig hInputSize hCount]
    exact congrArg (fun x : List (Array Ghash) => some x.toArray) hWords.symm
  obtain ⟨folds, terminal, hFolds, hLast, _⟩ :=
    AdditiveFri.verifyQueries_eq_checkRepetitionWord_of_prove config gaoMateerTwiddle (Array.ofFn
      input)
      data.challenges.toArray data.queries.toArray hConfig hInputSize hCount hQueryCount' hQueries'
  have hFoldsEq : folds = words.toArray := Option.some.inj (hFolds.symm.trans hProve)
  have hTerminal' : words.toArray.back? = some terminal := hFoldsEq ▸ hLast
  have hTerminal : words.getLast? = some terminal := by
    simpa only [List.back?_toArray] using hTerminal'
  have hTraceLast : (AdditiveFri.honestTrace config gaoMateerTwiddle (Array.ofFn input)
      data.challenges.toArray).getLast? = some terminal := hWords ▸ hTerminal
  have hEval := Encoding.checkRepetitionWord_of_encoded_trace config hDomain hConfig hCount
    (encode_exact_array config witness input hEncoding) hTraceLast
  have hEval' :
      RingSwitching.Packing.ProductSumcheck.Computable.evalTable witness point =
        CompPoly.CMlPolynomialEval.evalMle (Vector.ofFn fun i => packed.getD i.val 0)
          (⟨data.challenges.toArray, hCount⟩ : Vector Ghash config.challengeCount) := by
    have hPoint :
        Vector.ofFn point =
          (⟨data.challenges.toArray, hCount⟩ : Vector Ghash config.challengeCount) := by
      apply Vector.ext
      intro i hi
      have hLi : i < data.challenges.length := by
        rw [List.size_toArray] at hCount
        omega
      simp [point, getElem?_pos data.challenges i hLi]
    rw [← hPoint, RingSwitching.Packing.ProductSumcheck.Computable.evalTable_eq_evalMle]
    congr 1
    apply Vector.ext
    intro i hi
    simp [packed, Array.getD_eq_getD_getElem?]
  rw [← hEval'] at hEval
  have hFri := AdditiveFri.verify_eq_checkRepetitionWord_of_prove config gaoMateerTwiddle
    (Array.ofFn input) data.challenges.toArray data.queries.toArray words.toArray hConfig hInputSize
    hCount hQueryCount' hQueries' hProve
  rw [hTerminal'] at hFri
  have hFriEval : AdditiveFri.verify config gaoMateerTwiddle (Array.ofFn input)
    data.challenges.toArray words.toArray data.queries.toArray =
      some (RingSwitching.Packing.ProductSumcheck.Computable.evalTable witness point) :=
    hFri.trans hEval
  have hOpening := Opening.verify_honestRounds config gaoMateerTwiddle
    stmt.multiplier witness (Array.ofFn input) data.challenges.toArray words.toArray
    data.queries.toArray hCount evaluate (stmt.evaluateMultiplier_eq point) hFriEval
  rw [← hRounds, ← hTarget] at hOpening
  exact congrArg (Option.map (fun _ => ())) hOpening

variable {F : Type} [CommRing F] [BEq F] [LawfulBEq F]

private theorem mem_support_transcript {ι : Type} {spec : OracleSpec ι}
    (config : AdditiveFri.Config) (twiddle : ℕ → ℕ → F) (input : Array F)
    (multiplier witness : (Fin config.challengeCount → Fin 2) → F) :
    ∀ (moves : List Move) (state : ProverState F) (draw : Draw (OracleComp spec) F moves)
      (tr : OracleTranscript (protocolSpecOf F moves)),
      tr ∈ support (transcript config twiddle input multiplier witness moves state draw) →
        IsHonest config twiddle input multiplier witness moves state tr :=
  mem_support_transcriptWith _ _

private def openingDraw (F : Type) (config : AdditiveFri.Config) :
    Draw (OracleComp (unifSpec + challengeSpec oracleRoles (protocolSpec F config))) F
      (schedule config) :=
  fun node => (unifSpec + challengeSpec oracleRoles (protocolSpec F config)).query (.inr node)

variable [DecidableEq F]

private theorem opening_runOutcome_eq (config : AdditiveFri.Config) (twiddle : ℕ → ℕ → F)
    (stmt : Opening.Statement F config.challengeCount) (input : Word F config.logInputLength)
    (witness : (Fin config.challengeCount → Fin 2) → F) :
    (oracleProof config twiddle).runOutcome stmt input witness = (do
      let tr ← transcript config twiddle (Array.ofFn input) stmt.multiplier witness
        (schedule config) ⟨#[], none⟩ (openingDraw F config)
      let view := toView (protocolSpec F config) tr
      let verdict := (verifier config twiddle).verifyWith stmt view
        (input, viewMessages (protocolSpec F config) tr)
      pure ⟨tr, (((), ()), ()), verdict.map (fun t => (t, ()))⟩) := by
  rw [OracleReduction.runOutcome, OracleVerifier.run_eq]
  change (run (protocolSpecOf F (schedule config))
    ((honestStrategy config twiddle (Array.ofFn input) stmt.multiplier witness (schedule config)
      ⟨#[], none⟩).simulate _) (sampler oracleRoles _ (openingDraw F config)) >>= _) = _
  erw [run_honestStrategy_eq, bind_assoc]
  refine bind_congr fun tr => ?_
  erw [LawfulMonad.pure_bind]
  rfl

private abbrev OpeningOutcome (F : Type) (config : AdditiveFri.Config) :=
  Outcome oracleRoles (protocolSpec F config)
    (fun _ => OracleVerifier.Output Unit OracleBundle.empty × Unit)
    (OracleVerifier.Output Unit OracleBundle.empty)

private theorem verifyWith_of_isHonest (config : AdditiveFri.Config)
    (stmt : Opening.Statement Ghash config.challengeCount)
    (input : Word Ghash config.logInputLength) (witness : PackedWitness config)
    (tr : OracleTranscript (protocolSpec Ghash config))
    (hRel : ((stmt, input), witness) ∈ productClaimRelation config)
    (hHonest : IsHonest config gaoMateerTwiddle (Array.ofFn input) stmt.multiplier witness
      (schedule config) ⟨#[], none⟩ tr) :
    (verifier config gaoMateerTwiddle).verifyWith stmt (toView (protocolSpec Ghash config) tr)
      (input, viewMessages (protocolSpec Ghash config) tr) = some () := by
  obtain ⟨hConfig, _, hDomain, hTarget, hEncoding⟩ := hRel
  have lengths := schedule_view_lengths config (toView (protocolSpec Ghash config) tr)
  have hWords := schedule_honest_words config gaoMateerTwiddle (Array.ofFn input)
    stmt.multiplier witness tr hHonest hConfig
  have hRounds := schedule_honestRounds config gaoMateerTwiddle (Array.ofFn input)
    stmt.multiplier witness tr hHonest
  exact verifyWith_honest_words config stmt input witness tr hConfig hDomain hEncoding
    (by simpa only [mul_comm] using hTarget) lengths.2.1 lengths.2.2
    (schedule_view_query_bounds config (toView (protocolSpec Ghash config) tr))
    hWords hRounds

/-- The Binius64 opening has perfect completeness for a true product-sum claim and its exact
encoded witness, for any implementation of the verifier challenges. -/
theorem oracleProof_perfectCompleteness (config : AdditiveFri.Config)
    (oracle : StatefulOracle unifSpec (challengeSpec oracleRoles (protocolSpec Ghash config))) :
    (oracleProof config gaoMateerTwiddle).completeness oracle (productClaimRelation config)
      Set.univ 0 := by
  let : MeasurableSpace (OpeningOutcome Ghash config) := ⊤
  rintro ⟨stmt, input⟩ witness hRel
  change 1 - 0 ≤ 𝒟[oracle.experiment
    ((oracleProof config gaoMateerTwiddle).runOutcome stmt input witness)] _
  rw [opening_runOutcome_eq, ← prEvent_eq_evalDist_of_discrete,
    prEvent_eq_one_of_forall_mem_support]
  · simp
  · intro obs hObs
    have hSupport := StatefulOracle.support_experiment_subset _ _ hObs
    simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hSupport
    obtain ⟨tr, hTr, rfl⟩ := hSupport
    have hHonest := mem_support_transcript config gaoMateerTwiddle (Array.ofFn input)
      stmt.multiplier witness (schedule config) ⟨#[], none⟩ (openingDraw Ghash config) tr hTr
    refine OutputJudgement.ofPair_honest_iff.mpr ⟨((), ()), ?_, rfl, Set.mem_univ _⟩
    change ((verifier config gaoMateerTwiddle).verifyWith stmt
      (toView (protocolSpec Ghash config) tr)
      (input, viewMessages (protocolSpec Ghash config) tr)).map (fun t => (t, ())) =
        some ((), ())
    rw [verifyWith_of_isHonest config stmt input witness tr hRel hHonest]
    rfl

end Binius.Binius64.Opening
