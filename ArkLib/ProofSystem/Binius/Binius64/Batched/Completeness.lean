/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen
-/
module

public import ArkLib.Interactive.Security.Completeness
public import ArkLib.ProofSystem.Binius.Binius64.Batched.Protocol
public import ArkLib.ProofSystem.Binius.Binius64.Batched.Proofs.VerifierCorrectness
import ArkLib.ProofSystem.Binius.Binius64.Batched.Proofs.FoldTrace
import ArkLib.ProofSystem.Binius.Binius64.Batched.Proofs.EndToEnd
import ArkLib.ProofSystem.Binius.Binius64.Batched.BatchEncoding

/-!
# Honest acceptance of the Binius64 batched opening

The executable correctness theorem proves acceptance when the oracle transcript carries the
encoded witness and the messages computed on its verifier challenges. The scheduled protocol
supplies the required number of challenges and makes each query index valid.

## Main statements

* `verifyOn_append_of_executable_messages`
* `oracleProof_perfectCompleteness`

## References

* [Diamond, B. E., and Posen, J., *Polylogarithmic Proofs for Multilinears over
  Binary Towers*][DP24]

Parts of this file were produced with Codex, Antigravity, and Claude.
-/

@[expose] public section

namespace Binius.Binius64.Batched

open AdditiveFri.Batch (Config)
open Batched Interactive Interaction OracleComp OracleSpec
open Interaction.TwoParty.Lens
open scoped ENNReal

private theorem prefix_mask_isSome {F : Type} :
    (masked : Bool) → (view : ViewTranscript (headProtocolSpec F masked)) →
      ((prefixData masked view).2.map Prod.snd).isSome = masked
  | false, ⟨_, _⟩ => rfl
  | true, ⟨_, _, _, _⟩ => rfl

/-- If the input words encode the joint witness and the transcript contains the executable
prover's messages, the oracle verifier accepts all true input claims. -/
theorem verifyOn_append_of_executable_messages (config : Config)
    (relations : List (LiteralRelation Ghash config)) (input : InputWords Ghash config)
    (witness : RoundWitness Ghash config) (hClaims : ∀ r ∈ relations, r.holds witness)
    (hDomain : config.toFri.logLength < 128)
    (pre : OracleTranscript (headProtocolSpec Ghash (isMasked config)))
    (post : OracleTranscript (Opening.protocolSpecOf Ghash (suffixSchedule config)))
    (hTrace :
      let stmt := prefixStatement config relations (toView _ pre)
      let prepared := prepareRoundOracles witness stmt.relation
      let inputs := Array.ofFn fun i : Fin config.oracles.size => Array.ofFn (input i)
      let data := Opening.viewData (suffixSchedule config) (toView _ post)
      let folds := (Opening.committedWords (suffixSchedule config) post).toArray
      encode config prepared = some inputs ∧
        prove config gaoMateerTwiddle prepared inputs (stmt.mask.map Prod.snd)
          data.challenges.toArray = some ⟨stmt.mask.map Prod.fst, ⟨data.rounds.toArray, folds⟩⟩) :
    (verifier config gaoMateerTwiddle).verifyOn relations input
      (Generic.Transcript.append _
        (fun _ => Opening.protocolSpecOf Ghash (suffixSchedule config)) pre post) =
      some () := by
  let stmt := prefixStatement config relations (toView _ pre)
  let prepared := prepareRoundOracles witness stmt.relation
  let inputs := Array.ofFn fun i : Fin config.oracles.size => Array.ofFn (input i)
  let view := toView (Opening.protocolSpecOf Ghash (suffixSchedule config)) post
  let data := Opening.viewData (suffixSchedule config) view
  let folds := (Opening.committedWords (suffixSchedule config) post).toArray
  let expected : Batched.Proof Ghash :=
    ⟨stmt.mask.map Prod.fst, ⟨data.rounds.toArray, folds⟩⟩
  obtain ⟨hEncode, hProve⟩ : encode config prepared = some inputs ∧
      prove config gaoMateerTwiddle prepared inputs (stmt.mask.map Prod.snd)
        data.challenges.toArray = some expected := hTrace
  obtain ⟨hProfile, _⟩ := encode_conditions config prepared hEncode
  have hConfig : config.toFri.isValid = true := by
    simp only [hasOpeningProfile, AdditiveFri.Batch.Config.isValid, Bool.and_eq_true] at hProfile
    exact hProfile.1.1.1.2
  obtain ⟨_, hCount, hQueries⟩ := suffix_view_lengths config hProfile view
  have hMask : (stmt.mask.map Prod.snd).isSome = isMasked config :=
    prefix_mask_isSome (isMasked config) (toView _ pre)
  have hChallenges : challengesMatch config (stmt.mask.map Prod.snd) data.challenges.toArray =
      true := by
    simp [challengesMatch, hMask, data, hCount, isMasked]
  have hQueryBounds : ∀ q ∈ data.queries.toArray, q < 2 ^ config.toFri.logLength := by
    intro q hq
    exact suffix_view_query_bounds config view q (List.mem_toArray.mp hq)
  obtain ⟨proof, hp, hv⟩ := verify_prove_eq_evalTable config prepared inputs
    (stmt.mask.map Prod.snd) data.challenges.toArray data.queries.toArray hDomain hEncode
    hChallenges (by simpa [data] using hQueries) hQueryBounds
  have hp' : proof = expected := Option.some.inj (hp.symm.trans hProve)
  have hClaim : stmt.relation.claim = honestClaim prepared :=
    combineRelations_claim_eq_honestClaim witness relations hClaims _
  erw [verifier_verifyOn_append, OracleVerifier.verifyOn,
    suffix_verifyWith_eq_verify config gaoMateerTwiddle stmt input post
      (suffix_foldedWordsMatch config hConfig post)]
  change (verify config gaoMateerTwiddle stmt.relation.claim _ inputs
    (stmt.mask.map Prod.snd) data.challenges.toArray expected data.queries.toArray).map _ = _
  rw [hClaim, ← prepareRoundOracles_transparents, ← hp', hv]
  rfl

private abbrev HeadOut (F : Type) (config : Config) :=
  (SuffixStatement F config × InputWords F config) × RoundWitness F config

private abbrev Draw (m : Type → Type) (F : Type) (masked : Bool) :=
  (c : ChallengeNode oracleRoles (headProtocolSpec F masked)) →
    m (challengeSpec oracleRoles (headProtocolSpec F masked) c)

private def maskNode (F : Type) (maskClaim : F) :
    ChallengeNode oracleRoles (headProtocolSpec F true) :=
  ⟨.inr ⟨(), .inr ⟨maskClaim, .inl ⟨⟩⟩⟩, rfl⟩

private def replayHead {m : Type → Type} [Monad m] {F : Type} [CommRing F] (config : Config) :
    (masked : Bool) → List (LiteralRelation F config) → InputWords F config →
    RoundWitness F config → Draw m F masked →
    m ((_ : OracleTranscript (headProtocolSpec F masked)) × HeadOut F config × Unit)
  | false, relations, input, witness, draw => do
    let μ ← draw ⟨.inl ⟨⟩, rfl⟩
    let stmt := (⟨combineRelations relations μ, none⟩ : SuffixStatement F config)
    pure ⟨⟨μ, ⟨⟩⟩, ((stmt, input), witness), ()⟩
  | true, relations, input, witness, draw => do
    let μ ← draw ⟨.inl ⟨⟩, rfl⟩
    let r := combineRelations relations μ
    let s := honestMaskClaim (prepareRoundOracles witness r)
    let γ ← draw (maskNode F s)
    let stmt := (⟨r, some (s, γ)⟩ : SuffixStatement F config)
    pure ⟨⟨μ, s, γ, ⟨⟩⟩, ((stmt, input), witness), ()⟩

private theorem simulate_headStrategy {m : Type → Type} [Monad m] [LawfulMonad m]
    {F : Type} [CommRing F] (impl : QueryImpl unifSpec m) (config : Config)
    (masked : Bool) (relations : List (LiteralRelation F config))
    (input : InputWords F config) (witness : RoundWitness F config) :
    Generic.ProverStrategy.simulate impl (headStrategy config masked relations input witness) =
      headStrategy config masked relations input witness := by
  cases masked
  · simp only [headStrategy, headProtocolSpec, Generic.ProverStrategy.simulate,
      OracleProtocolSpec.challenge, OracleProtocolSpec.done, owner, oracleRoles, Choice.map,
      simulateQ_pure, LawfulApplicative.map_pure]
    rfl
  · simp only [headStrategy, headProtocolSpec, Generic.ProverStrategy.simulate,
      OracleProtocolSpec.challenge, OracleProtocolSpec.message, OracleProtocolSpec.done, owner,
      oracleRoles, Choice.map]
    erw [simulateQ_pure, LawfulApplicative.map_pure]
    congr 1
    funext μ
    erw [simulateQ_pure, LawfulApplicative.map_pure]
    congr 2
    erw [simulateQ_pure, LawfulApplicative.map_pure]
    congr 1

private theorem run_headStrategy_eq_replayHead {m : Type → Type} [Monad m] [LawfulMonad m]
    {F β : Type} [CommRing F] (impl : QueryImpl unifSpec m) (config : Config)
    (masked : Bool) (relations : List (LiteralRelation F config))
    (input : InputWords F config) (witness : RoundWitness F config) (draw : Draw m F masked)
    (k : ((_ : OracleTranscript (headProtocolSpec F masked)) × HeadOut F config × Unit) → m β) :
    (run (headProtocolSpec F masked)
      (Generic.ProverStrategy.simulate impl (headStrategy config masked relations input witness))
      (sampler oracleRoles (headProtocolSpec F masked) draw) >>= k) =
      replayHead config masked relations input witness draw >>= k := by
  rw [simulate_headStrategy]
  cases masked
  · unfold headStrategy replayHead
    erw [run_sampler_receiver (roles := oracleRoles) rfl]
    erw [LawfulMonad.pure_bind, bind_assoc]
    refine bind_congr fun μ => ?_
    erw [run_pure]
    erw [LawfulMonad.pure_bind, LawfulMonad.pure_bind, LawfulMonad.pure_bind]
    erw [LawfulMonad.pure_bind]
    rfl
  · unfold headStrategy replayHead
    erw [run_sampler_receiver (roles := oracleRoles) rfl]
    erw [LawfulMonad.pure_bind, bind_assoc]
    refine bind_congr fun μ => ?_
    erw [run_sampler_sender (roles := oracleRoles) rfl]
    erw [LawfulMonad.pure_bind]
    erw [run_sampler_receiver (roles := oracleRoles) rfl]
    erw [LawfulMonad.pure_bind, bind_assoc]
    refine bind_congr fun γ => ?_
    erw [run_pure]
    erw [LawfulMonad.pure_bind, LawfulMonad.pure_bind, LawfulMonad.pure_bind]
    erw [LawfulMonad.pure_bind]
    rfl
/-! ### Head replay and full completeness -/

private theorem replayHead_agrees {F ι : Type} [CommRing F] {spec : OracleSpec ι}
    (config : Config) (masked : Bool) (relations : List (LiteralRelation F config))
    (input : InputWords F config) (witness : RoundWitness F config)
    (draw : Draw (OracleComp spec) F masked)
    (o : (_ : OracleTranscript (headProtocolSpec F masked)) × HeadOut F config × Unit)
    (h : o ∈ support (replayHead config masked relations input witness draw)) :
    let pair := prefixData masked (toView (headProtocolSpec F masked) o.1)
    let stmt := (⟨combineRelations relations pair.1, pair.2⟩ : SuffixStatement F config)
    o.2.1 = ((stmt, input), witness) ∧
      stmt.mask.map Prod.fst = (stmt.mask.map Prod.snd).map
        (fun _ => honestMaskClaim (prepareRoundOracles witness stmt.relation)) := by
  cases masked
  · simp only [replayHead, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at h
    obtain ⟨μ, _, rfl⟩ := h
    exact ⟨rfl, rfl⟩
  · simp only [replayHead, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at h
    obtain ⟨μ, _, γ, _, rfl⟩ := h
    exact ⟨rfl, rfl⟩

private theorem verifyOn_append_honest (config : Config) (claim : Claim config)
    (witness : RoundWitness Ghash config) (hInput : (claim, witness) ∈ exactEncodingRelation config)
    (hDomain : config.toFri.logLength < 128)
    (pre : OracleTranscript (headProtocolSpec Ghash (isMasked config)))
    (post : OracleTranscript (Opening.protocolSpecOf Ghash (suffixSchedule config)))
    (hHonest : SuffixIsHonest config gaoMateerTwiddle
      (prefixStatement config claim.1 (toView _ pre)) claim.2 witness post)
    (hMask :
      let stmt := prefixStatement config claim.1 (toView _ pre)
      stmt.mask.map Prod.fst = (stmt.mask.map Prod.snd).map
        (fun _ => honestMaskClaim (prepareRoundOracles witness stmt.relation))) :
    (verifier config gaoMateerTwiddle).verifyOn claim.1 claim.2
      (Generic.Transcript.append _
        (fun _ => Opening.protocolSpecOf Ghash (suffixSchedule config)) pre post) =
      some () := by
  apply verifyOn_append_of_executable_messages config claim.1 claim.2 witness hInput.1 hDomain
  let stmt := prefixStatement config claim.1 (toView _ pre)
  let prepared := prepareRoundOracles witness stmt.relation
  let inputs := Array.ofFn fun i : Fin config.oracles.size => Array.ofFn (claim.2 i)
  let view := toView (Opening.protocolSpecOf Ghash (suffixSchedule config)) post
  let data := Opening.viewData (suffixSchedule config) view
  let gamma := stmt.mask.map Prod.snd
  let folds := (Opening.committedWords (suffixSchedule config) post).toArray
  let expected : Batched.Proof Ghash :=
    ⟨stmt.mask.map Prod.fst, ⟨data.rounds.toArray, folds⟩⟩
  have hEncode : encode config prepared = some inputs :=
    encode_of_exactEncodingRelation hInput stmt.relation
  refine ⟨hEncode, ?_⟩
  change prove config gaoMateerTwiddle prepared inputs gamma data.challenges.toArray = some expected
  obtain ⟨hProfile, _⟩ := encode_conditions config prepared hEncode
  obtain ⟨_, hCount, hQueries⟩ := suffix_view_lengths config hProfile view
  have hGamma : gamma.isSome = isMasked config := prefix_mask_isSome _ (toView _ pre)
  have hChallenges : challengesMatch config gamma data.challenges.toArray = true := by
    simp [challengesMatch, hGamma, data, hCount, isMasked]
  have hQueryBounds : ∀ q ∈ data.queries.toArray, q < 2 ^ config.toFri.logLength := by
    intro q hq
    exact suffix_view_query_bounds config view q (List.mem_toArray.mp hq)
  obtain ⟨proof, hp, _⟩ := verify_prove_eq_evalTable config prepared inputs gamma
    data.challenges.toArray data.queries.toArray hDomain hEncode hChallenges
    (by simpa [data] using hQueries) hQueryBounds
  have hParts :
      AdditiveFri.Batch.prove config gaoMateerTwiddle inputs (gamma.toArray ++
        data.challenges.toArray) =
        some proof.messages.folds ∧
      proof.maskClaim = gamma.map (fun _ => honestMaskClaim prepared) := by
    unfold Batched.prove at hp
    split at hp
    · contradiction
    · cases hFri : AdditiveFri.Batch.prove config gaoMateerTwiddle inputs
          (gamma.toArray ++ data.challenges.toArray) with
      | none => simp [hFri] at hp
      | some folded =>
        simp only [hFri] at hp
        rw [← Option.some.inj hp]
        exact ⟨rfl, rfl⟩
  have hRounds := suffix_rounds_eq_prove_rounds config gaoMateerTwiddle stmt claim.2 witness
    post hProfile hHonest proof hp
  have hFold := suffix_committedWords_eq_of_batch_prove config gaoMateerTwiddle stmt claim.2
    witness post proof.messages.folds (by simpa [gamma] using hGamma) hHonest hParts.1
  have hMaskClaim : proof.maskClaim = stmt.mask.map Prod.fst := hParts.2.trans hMask.symm
  rw [hp]
  congr 1
  cases proof with
  | mk actualMask messages =>
    cases messages with
    | mk actualRounds actualFolds =>
      change actualMask = stmt.mask.map Prod.fst at hMaskClaim
      change data.rounds.toArray = actualRounds at hRounds
      change folds = actualFolds at hFold
      rw [hMaskClaim, ← hRounds, ← hFold]

private abbrev ProofOutcome (config : Config) :=
  Outcome oracleRoles (protocolSpec Ghash config) (fun _ => (Unit × Unit) × Unit) (Unit × Unit)

private theorem runOutcome_accepts_of_mem_support (config : Config) (claim : Claim config)
    (witness : RoundWitness Ghash config) (hInput : (claim, witness) ∈ exactEncodingRelation config)
    (hDomain : config.toFri.logLength < 128) (obs : ProofOutcome config)
    (hObs : obs ∈ support ((oracleProof config gaoMateerTwiddle).runOutcome claim.1 claim.2
      witness)) :
    obs.2.1 = (((), ()), ()) ∧ obs.2.2 = some ((), ()) := by
  unfold oracleProof at hObs
  erw [OracleReduction.append_runOutcome] at hObs
  dsimp only at hObs
  unfold head at hObs
  erw [run_headStrategy_eq_replayHead] at hObs
  let full := unifSpec + challengeSpec oracleRoles (protocolSpec Ghash config)
  obtain ⟨o, ho, hNext⟩ := (mem_support_bind_iff (m := OracleComp full) _ _ obs).mp hObs
  have hAgree := replayHead_agrees config (isMasked config) claim.1 claim.2 witness _ o ho
  let pre := o.1
  let stmt := prefixStatement config claim.1 (toView _ pre)
  have hMid : o.2.1 = ((stmt, claim.2), witness) := hAgree.1
  erw [hMid] at hNext
  erw [run_suffixProver_eq_replaySuffix] at hNext
  simp only [bind_assoc, LawfulMonad.pure_bind] at hNext
  obtain ⟨post, hPost, hDone⟩ := (mem_support_bind_iff (m := OracleComp full) _ _ obs).mp hNext
  change obs ∈ support (pure _ : OracleComp full (ProofOutcome config)) at hDone
  erw [support_pure, Set.mem_singleton_iff] at hDone
  subst obs
  have hHonest := replaySuffix_isHonest config gaoMateerTwiddle stmt claim.2 witness _ post hPost
  have hAccept := verifyOn_append_honest config claim witness hInput hDomain pre post
    hHonest hAgree.2
  have hAppend :
      OracleVerifier.appendVerifyOn (headVerifier config)
        (fun _ => suffixVerifier config gaoMateerTwiddle) claim.1 claim.2 pre post = some () := by
    unfold verifier protocolSpec at hAccept
    erw [OracleVerifier.append_verifyOn_append] at hAccept
    exact hAccept
  refine ⟨rfl, ?_⟩
  erw [hAppend]
  rfl

/-- The batched opening accepts exact encodings and true claims for any implementation
of the scheduled verifier challenges. -/
theorem oracleProof_perfectCompleteness (config : Config)
    (hDomain : config.toFri.logLength < 128)
    (oracle : StatefulOracle unifSpec (challengeSpec oracleRoles (protocolSpec Ghash config))) :
    (oracleProof config gaoMateerTwiddle).completeness oracle (exactEncodingRelation config)
      Set.univ 0 := by
  let : MeasurableSpace (ProofOutcome config) := ⊤
  rintro ⟨relations, input⟩ witness hInput
  change 1 - 0 ≤ 𝒟[oracle.experiment
    ((oracleProof config gaoMateerTwiddle).runOutcome relations input witness)] _
  rw [← prEvent_eq_evalDist_of_discrete, prEvent_eq_one_of_forall_mem_support]
  · simp
  · intro obs hObs
    have hSupport := StatefulOracle.support_experiment_subset _ _ hObs
    obtain ⟨hOut, hAccepted⟩ := runOutcome_accepts_of_mem_support config (relations, input)
      witness hInput hDomain obs hSupport
    exact OutputJudgement.ofPair_honest_iff.mpr
      ⟨((), ()), hAccepted, congrArg Prod.fst hOut, Set.mem_univ _⟩

end Binius.Binius64.Batched
