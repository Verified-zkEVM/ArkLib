/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen
-/

module

public import ArkLib.ProofSystem.Binius.Binius64.LiftedMultiOpening.ArrayBatchBridge
public import ArkLib.ProofSystem.Binius.Binius64.Opening.ArrayEquiv

/-!
# Verifier-Level Equivalence for the Binius64 Lifted Multi-Opening

This module proves the headline verifier-level equivalence between:

1. the **main specification** (`Binius.Binius64.LiftedMultiOpening.liftedMultiOpeningVerifier`,
   instantiating `Binius.BinaryBasefold.LiftedMultiOpening.liftedMultiOpeningProtocol` at GHASH
   with the Gao–Mateer basis), and
2. the **second view** (`Binius.Binius64.LiftedMultiOpening.verify`, the Rust-matching array
   verifier in `LiftedMultiOpening.Spec`).

Rather than duplicating any FRI query-reduction proofs, `ArrayBatchBridge` reduces
`AdditiveFri.Batch.verify` on the committed multi-oracle codewords to
`AdditiveFri.verify (suffixFriConfig config)` on `virtualInterleavedArray`, and this module
applies `Choreo.eval_bind` together with
`Binius.Binius64.Opening.openingVerifier_verifyWith_eq_some_iff_verify` directly.

## Main definitions

* `Binius.Binius64.LiftedMultiOpening.headArrayTranscript`,
  `Binius.Binius64.LiftedMultiOpening.liftedArrayTranscript`: lifts a Rust-layout
  `LiftedMultiOpening.Proof`, Horner challenge `μ`, optional mask challenge `γ`, sumcheck
  challenges, terminal value `c`, and query indices into `liftedMultiOpeningProtocolSpec`.

## Main statements

* `Binius.Binius64.LiftedMultiOpening.liftedMultiOpeningVerifier_verifyWith_eq_some_iff_verify`:
  exact verifier-level equivalence between `liftedMultiOpeningVerifier` and
  `LiftedMultiOpening.verify`.

## References

* [Diamond, B. E., and Posen, J., *Polylogarithmic Proofs for Multilinears over Binary
  Towers*][DP24], Section 4.
* [Binius64 opening verifier][binius64-opening]

[binius64-opening]: https://github.com/binius-zk/binius64/blob/487127b4af96f5d0c0bf2c960fcd0c706ef13b11/crates/iop/src/basefold/opening.rs

Parts of this file were produced with Antigravity, Claude, and Codex.
-/

@[expose] public section

open Interactive Interactive.Choreo PFunctor FreeM
open Binius.BinaryBasefold Binius.BinaryBasefold.Scheduled
open Binius.BinaryBasefold.LiftedMultiOpening
open Binius.Binius64
open Binius.Binius64.Opening (gaoMateerBasisFn toFoldSchedule bitsToNat bitsToNat_lt)
open scoped Binius.Binius64

namespace Binius.Binius64.LiftedMultiOpening

/-! ### Head transcript lift and `Choreo.eval_bind` reduction -/

/-- Auxiliary head transcript indexed explicitly by `masked : Bool`. -/
def headArrayTranscriptAux (μ : Ghash) (maskClaim γ : Option Ghash) :
    (masked : Bool) → OracleTranscript (headProtocolSpec Ghash masked)
  | false => ⟨μ, ⟨⟩⟩
  | true => ⟨μ, ⟨maskClaim.getD 0, ⟨γ.getD 0, ⟨⟩⟩⟩⟩

/-- Head transcript of `liftedMultiOpeningProtocolSpec config`: Horner challenge `μ`, plus
`(maskClaim, γ)` when `(toLiftedSchedule config).isMasked = true`. -/
def headArrayTranscript (config : AdditiveFri.Batch.Config) (μ : Ghash)
    (maskClaim γ : Option Ghash) :
    OracleTranscript (headProtocolSpec Ghash (toLiftedSchedule config).isMasked) :=
  headArrayTranscriptAux μ maskClaim γ (toLiftedSchedule config).isMasked

/-- Transport a transcript across equal `FoldSchedule`s. -/
def castScheduledTranscript {s₁ s₂ : FoldSchedule} (h : s₁ = s₂)
    (tr : OracleTranscript (scheduledProtocolSpec Ghash s₁)) :
    OracleTranscript (scheduledProtocolSpec Ghash s₂) :=
  h ▸ tr

private theorem castScheduledBasefold_eval {s₁ s₂ : FoldSchedule} (h : s₁ = s₂)
    (stmt : Ghash × (ℕ → Ghash))
    (d₁ : Ghash → Fin (2 ^ s₁.logBatchSize) → Ghash)
    (tr₁ : OracleTranscript (scheduledProtocolSpec Ghash s₁)) :
    let d₂ : Ghash → Fin (2 ^ s₂.logBatchSize) → Ghash :=
      fun x lane => d₁ x (lane.cast (congrArg (fun s => 2 ^ s.logBatchSize) h.symm))
    ((scheduledBasefold gaoMateerBasisFn s₂ stmt).eval d₂ (castScheduledTranscript h tr₁)).1.all
        VerifierCheck.holds =
      ((scheduledBasefold gaoMateerBasisFn s₁ stmt).eval d₁ tr₁).1.all VerifierCheck.holds := by
  subst h; rfl

/-- Full transcript of `liftedMultiOpeningProtocolSpec config` built from Rust-layout proof arrays,
Horner challenge `μ`, optional mask challenge `γ`, sumcheck challenges `challenges`, terminal
value `c`, and query indices `queries`. -/
def liftedArrayTranscript (config : AdditiveFri.Batch.Config)
    (relations : List (LiftedRelation Ghash (toLiftedSchedule config)))
    (μ : Ghash) (gamma : Option Ghash) (proof : Proof Ghash)
    (challenges : Fin (toFoldSchedule (suffixFriConfig config)).totalRounds → Ghash)
    (w : Fin (config.foldArities.length + 1) → Ghash → Ghash) (c : Ghash)
    (queries : Fin config.queryCount →
      Fin (toFoldSchedule (suffixFriConfig config)).logDomain → Fin 2) :
    OracleTranscript (liftedMultiOpeningProtocolSpec config) :=
  let claim := (combineRelations relations μ).claim
  let target := (openingTarget claim gamma proof.maskClaim).getD claim
  let trHead := headArrayTranscript config μ proof.maskClaim gamma
  let trTail := castScheduledTranscript (toLiftedSchedule_suffixSchedule_eq config).symm
    (Opening.arrayTranscript (suffixFriConfig config) target proof.messages.rounds challenges w c
      queries)
  Generic.Transcript.append (headProtocolSpec Ghash (toLiftedSchedule config).isMasked)
    (fun _ => scheduledProtocolSpec Ghash (toLiftedSchedule config).suffixSchedule)
    trHead trTail

/-! ### Headline verifier-level equivalence -/

/-- **Verifier-level equivalence between the main lifted multi-opening protocol and the Rust array
verifier**: for any Binius64 opening-profile configuration `config` fitting in the GHASH domain,
well-sized committed `codewords` and folded `proof.messages.folds` whose oracle view `(data, w)`
agrees with `(codewords, proof.messages.folds)` on the Gao–Mateer domains, and any multiplier
evaluator `evalMult` agreeing with `foldCoeffs _ _ (combinedMultiplierSeq ...)` on the Horner
combination at `μ`, the main `protocol`-notation verifier (`liftedMultiOpeningVerifier config`)
accepts `liftedArrayTranscript` if and only if `LiftedMultiOpening.verify` accepts and returns
`some c`. -/
theorem liftedMultiOpeningVerifier_verifyWith_eq_some_iff_verify
    (config : AdditiveFri.Batch.Config) [NeZero config.logInvRate]
    (hProfile : hasOpeningProfile config = true) (hDom : FitsGhash config.toFri.logLength)
    (relations : List (LiftedRelation Ghash (toLiftedSchedule config))) (μ : Ghash)
    (evalMult : Array Ghash → Array Ghash → Ghash)
    (hEvalMult : ∀ r : Fin (toFoldSchedule (suffixFriConfig config)).totalRounds → Ghash,
      let arr := Array.ofFn r
      evalMult (arr.extract config.logOracleCount arr.size)
          (arr.extract 0 config.logOracleCount) =
        foldCoeffs (toFoldSchedule (suffixFriConfig config)).totalRounds r
          (combinedMultiplierSeq (toLiftedSchedule config) (combineRelations relations μ)) 0)
    (codewords : Array (Array Ghash))
    (hSizes : AdditiveFri.Batch.inputSizesMatch config codewords = true)
    (gamma : Option Ghash) (hGamma : gamma.isSome = (config.maxEarly == 1))
    (proof : Proof Ghash)
    (hMaskMatch : proof.maskClaim.isSome = (config.maxEarly == 1))
    (hRoundsSize : proof.messages.rounds.size = sumcheckChallengeCount config)
    (hFoldsMatch : config.toFri.foldedWordsMatch proof.messages.folds = true)
    (data : (multiOracleBundle Ghash (toLiftedSchedule config)).Data)
    (w : Fin (config.foldArities.length + 1) → Ghash → Ghash)
    (hAgree : MultiOracleAgreesWithArrays config codewords proof.messages.folds data w)
    (challenges : Fin (toFoldSchedule (suffixFriConfig config)).totalRounds → Ghash) (c : Ghash)
    (queries : Fin config.queryCount →
      Fin (toFoldSchedule (suffixFriConfig config)).logDomain → Fin 2) :
    let claim := (combineRelations relations μ).claim
    let tr := liftedArrayTranscript config relations μ gamma proof challenges w c queries
    (liftedMultiOpeningVerifier config).verifyWith relations
        (toView (liftedMultiOpeningProtocolSpec config) tr)
        (data, viewMessages (liftedMultiOpeningProtocolSpec config) tr) = some () ↔
      LiftedMultiOpening.verify config gaoMateerTwiddle claim evalMult codewords gamma
        (Array.ofFn challenges) proof (Array.ofFn fun m => bitsToNat (queries m)) = some c := by
  intro claim tr
  have hValid : config.isValid = true := by
    simp only [hasOpeningProfile, Bool.and_eq_true] at hProfile; exact hProfile.1.1
  have hValidSuf : (suffixFriConfig config).IsValid := suffixFriConfig_isValid hValid
  have hDomSuf : FitsGhash (suffixFriConfig config).logLength := hDom
  have _ : NeZero (suffixFriConfig config).logInvRate := ‹NeZero config.logInvRate›
  have hTotEq : (toFoldSchedule (suffixFriConfig config)).totalRounds =
      sumcheckChallengeCount config := by
    rw [Opening.toFoldSchedule_totalRounds hValidSuf]
    dsimp only [AdditiveFri.Config.challengeCount, suffixFriConfig, sumcheckChallengeCount,
      xVariableCount]
    omega
  have hTargetSome : openingTarget claim gamma proof.maskClaim =
      some ((openingTarget claim gamma proof.maskClaim).getD claim) := by
    cases gamma with
    | none =>
      cases hm : proof.maskClaim with
      | none => rfl
      | some _ => simp [hm] at hMaskMatch; simp [hMaskMatch] at hGamma
    | some g =>
      cases hm : proof.maskClaim with
      | none => simp [hm] at hMaskMatch; simp [hMaskMatch] at hGamma
      | some mc => rfl
  let target := (openingTarget claim gamma proof.maskClaim).getD claim
  let multSeq := combinedMultiplierSeq (toLiftedSchedule config) (combineRelations relations μ)
  have hve := (Choreo.oracleVerifier_verifyWith_eq (liftedMultiOpeningProtocol config) relations
    data tr).1
  rw [liftedMultiOpeningVerifier, hve]
  have hcond :
      ((if ((liftedMultiOpeningProtocol config relations).eval data tr).1.all
          VerifierCheck.holds then
          some ((liftedMultiOpeningProtocol config relations).eval data tr).2.1 else none) =
          some ()) ↔
      ((liftedMultiOpeningProtocol config relations).eval data tr).1.all
        VerifierCheck.holds = true := by
    cases ((liftedMultiOpeningProtocol config relations).eval data tr).1.all
      VerifierCheck.holds <;> simp
  rw [hcond]
  -- Evaluate the head + tail via `Choreo.eval_bind`
  have hBindEval :
      ((liftedMultiOpeningProtocol config relations).eval data tr).1.all VerifierCheck.holds =
      ((scheduledBasefold gaoMateerBasisFn (toFoldSchedule (suffixFriConfig config))
          (target, multSeq)).eval (virtualOracleFn config gamma data)
          (Opening.arrayTranscript (suffixFriConfig config) target proof.messages.rounds
            challenges w c queries)).1.all VerifierCheck.holds := by
    change (((liftedHeadScript gaoMateerBasisFn (toLiftedSchedule config) relations).bind
        (scheduledBasefold gaoMateerBasisFn (toLiftedSchedule config).suffixSchedule)).eval
        data (Generic.Transcript.append _ _ _ _)).1.all VerifierCheck.holds = _
    rw [Choreo.eval_bind]
    have hHead : ∀ (masked : Bool) (hm : (toLiftedSchedule config).isMasked = masked),
        let trH : OracleTranscript (headProtocolSpec Ghash masked) :=
          headArrayTranscriptAux μ proof.maskClaim gamma masked
        ((liftedHeadScriptAux gaoMateerBasisFn (toLiftedSchedule config) masked relations).eval
            data trH).1 = [] ∧
        ((liftedHeadScriptAux gaoMateerBasisFn (toLiftedSchedule config) masked relations).eval
            data trH).2.1 = (target, multSeq) ∧
        ((liftedHeadScriptAux gaoMateerBasisFn (toLiftedSchedule config) masked relations).eval
            data trH).2.2 =
          virtualInterleavedWord (iteratedQuotient gaoMateerBasisFn) (toLiftedSchedule config)
            gamma data := by
      intro masked hm
      cases masked with
      | false =>
        have hMaxNe : (config.maxEarly == 1) = false := by
          rw [← toLiftedSchedule_isMasked]; exact hm
        have hGNone : gamma = none := by
          cases gamma with
          | none => rfl
          | some _ => simp [hMaxNe] at hGamma
        have hMNone : proof.maskClaim = none := by
          cases hmc : proof.maskClaim with
          | none => rfl
          | some _ => simp [hmc, hMaxNe] at hMaskMatch
        have hTgt : target = claim := by simp [target, hGNone, hMNone, openingTarget]
        rw [hTgt, hGNone]
        refine ⟨rfl, rfl, rfl⟩
      | true =>
        have hMaxEq : (config.maxEarly == 1) = true := by
          rw [← toLiftedSchedule_isMasked]; exact hm
        obtain ⟨g, hg⟩ := Option.isSome_iff_exists.mp (hGamma.trans hMaxEq)
        obtain ⟨mc, hmc⟩ := Option.isSome_iff_exists.mp (hMaskMatch.trans hMaxEq)
        have hTgt : target = (1 - g) * claim + g * mc := by
          simp only [target, hg, hmc, openingTarget, Option.getD_some, AdditiveFri.evalBooleanPair]
          ring
        rw [hTgt, hg, hmc]
        refine ⟨rfl, rfl, rfl⟩
    obtain ⟨hChecks, hStmt, hData⟩ := hHead (toLiftedSchedule config).isMasked rfl
    change (((liftedHeadScriptAux gaoMateerBasisFn (toLiftedSchedule config)
        (toLiftedSchedule config).isMasked relations).eval data
        (headArrayTranscriptAux μ proof.maskClaim gamma
          (toLiftedSchedule config).isMasked)).1 ++
      ((scheduledBasefold gaoMateerBasisFn (toLiftedSchedule config).suffixSchedule
        ((liftedHeadScriptAux gaoMateerBasisFn (toLiftedSchedule config)
          (toLiftedSchedule config).isMasked relations).eval data
          (headArrayTranscriptAux μ proof.maskClaim gamma
            (toLiftedSchedule config).isMasked)).2.1).eval
        ((liftedHeadScriptAux gaoMateerBasisFn (toLiftedSchedule config)
          (toLiftedSchedule config).isMasked relations).eval data
          (headArrayTranscriptAux μ proof.maskClaim gamma
            (toLiftedSchedule config).isMasked)).2.2 _).1).all VerifierCheck.holds = _
    rw [hChecks, List.nil_append, hStmt, hData]
    exact (castScheduledBasefold_eval (toLiftedSchedule_suffixSchedule_eq config).symm
      (target, multSeq) (virtualOracleFn config gamma data)
      (Opening.arrayTranscript (suffixFriConfig config) target proof.messages.rounds
        challenges w c queries))
  rw [hBindEval]
  -- Apply `Opening.openingVerifier_verifyWith_eq_some_iff_verify` on `virtualInterleavedArray`
  let eval1 : Array Ghash → Ghash := fun point =>
    evalMult (point.extract config.logOracleCount point.size)
      (point.extract 0 config.logOracleCount)
  let trSuf := Opening.arrayTranscript (suffixFriConfig config) target proof.messages.rounds
    challenges w c queries
  have hOp : (Opening.openingVerifier (suffixFriConfig config)).verifyWith (target, multSeq)
      (toView (Opening.openingProtocolSpec (suffixFriConfig config)) trSuf)
      (virtualOracleFn config gamma data,
        viewMessages (Opening.openingProtocolSpec (suffixFriConfig config)) trSuf) = some () ↔
      Opening.verify (suffixFriConfig config) gaoMateerTwiddle target eval1
        (virtualInterleavedArray config gamma data) (Array.ofFn challenges) proof.messages
        (Array.ofFn fun m => bitsToNat (queries m)) = some c :=
    Opening.openingVerifier_verifyWith_eq_some_iff_verify (suffixFriConfig config)
      hValidSuf hDomSuf target multSeq eval1 hEvalMult
      (virtualInterleavedArray config gamma data) proof.messages
      (size_virtualInterleavedArray config gamma data)
      (by rw [hRoundsSize, ← hTotEq, Opening.toFoldSchedule_totalRounds hValidSuf])
      hFoldsMatch (virtualOracleFn config gamma data) w
      (oracleAgrees_virtualInterleavedArray config codewords proof.messages.folds gamma data w
        hAgree)
      challenges c queries
  have hOpLhs :
      ((Opening.openingVerifier (suffixFriConfig config)).verifyWith (target, multSeq)
        (toView (Opening.openingProtocolSpec (suffixFriConfig config)) trSuf)
        (virtualOracleFn config gamma data,
          viewMessages (Opening.openingProtocolSpec (suffixFriConfig config)) trSuf) = some ()) ↔
      ((scheduledBasefold gaoMateerBasisFn (toFoldSchedule (suffixFriConfig config))
          (target, multSeq)).eval (virtualOracleFn config gamma data) trSuf).1.all
          VerifierCheck.holds = true := by
    rw [Opening.openingVerifier, (Choreo.oracleVerifier_verifyWith_eq
      (Opening.openingProtocol (suffixFriConfig config)) (target, multSeq)
      (virtualOracleFn config gamma data) trSuf).1]
    change (if ((scheduledBasefold gaoMateerBasisFn (toFoldSchedule (suffixFriConfig config))
        (target, multSeq)).eval (virtualOracleFn config gamma data) trSuf).1.all
        VerifierCheck.holds = true then some () else none) = some () ↔ _
    cases ((scheduledBasefold gaoMateerBasisFn (toFoldSchedule (suffixFriConfig config))
        (target, multSeq)).eval (virtualOracleFn config gamma data) trSuf).1.all
        VerifierCheck.holds <;> simp
  rw [← hOpLhs, hOp]
  -- Rewrite `LiftedMultiOpening.verify` to `Opening.verify` via `batchVerify_eq_additiveFri_verify`
  have hChMatch : challengesMatch config gamma (Array.ofFn challenges) = true := by
    simp [challengesMatch, hGamma, hTotEq]
  have hQAll : ∀ k ∈ (Array.ofFn fun m => bitsToNat (queries m)),
      k < 2 ^ config.toFri.logLength := by
    intro k hk
    rw [Array.mem_iff_getElem] at hk
    obtain ⟨m, hm, rfl⟩ := hk
    simp only [Array.getElem_ofFn]
    have hlt := bitsToNat_lt (queries ⟨m, by simpa using hm⟩)
    have hdomEq : (toFoldSchedule (suffixFriConfig config)).logDomain = config.toFri.logLength :=
      Opening.toFoldSchedule_logDomain hValidSuf
    exact lt_of_lt_of_eq hlt (congrArg (2 ^ ·) hdomEq)
  have hBatchEq := batchVerify_eq_additiveFri_verify config hProfile hDom codewords
    proof.messages.folds hSizes hFoldsMatch data w hAgree gamma hGamma (Array.ofFn challenges)
    (by simp [hTotEq]) (Array.ofFn fun m => bitsToNat (queries m)) (by simp) hQAll
  unfold LiftedMultiOpening.verify LiftedMultiOpening.verifyWithFri Opening.verify
  simp only [hProfile, hChMatch, Bool.not_true, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
  rw [optionT_id_bind_run]
  change _ ↔ Option.bind (openingTarget claim gamma proof.maskClaim) _ = some c
  rw [hTargetSome, Option.bind_some]
  simp only [hBatchEq, target, eval1]

end Binius.Binius64.LiftedMultiOpening
