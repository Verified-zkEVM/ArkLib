/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen
-/

import ArkLib.ProofSystem.Binius.Binius64

/-!
# Statement-signature and axiom pins for the Binius64 formalization

Pins the exact Lean types of every headline completeness, soundness, and verifier-equivalence
theorem across `Binius64` (`CompressedSumcheck`, `Opening`, `RingSwitch`,
`LiftedMultiOpening`, and `PublicEvaluation`) with `#guard_msgs` so any silent statement drift
fails `lake test`, and asserts that every pinned declaration depends only on Lean's standard
axioms `[propext, Classical.choice, Quot.sound]`.

Parts of this file were produced with Antigravity, Claude, and Codex.
-/

namespace ArkLibTest.Binius64.StatementsCheck

/--
info: @Binius.Binius64.CompressedSumcheck.RoundMessage.evaluate_eq_omitCoeff : ∀ {F : Type}
[inst : CommRing F]
  [inst_1 : DecidableEq F] (msg : Binius.Binius64.CompressedSumcheck.RoundMessage F) (claim
challenge : F),
  msg.evaluate claim challenge =
    Sumcheck.Impl.Representation.evaluate F 2
      ((Sumcheck.Codec.omitCoeff 2).decode (Sumcheck.Rule.grid ![0, 1]) claim msg.toCodec)
challenge
-/
#guard_msgs (whitespace := lax) in
#check @Binius.Binius64.CompressedSumcheck.RoundMessage.evaluate_eq_omitCoeff

/--
info: Binius.Binius64.Opening.opening_completeness : ∀ (config :
Binius.Binius64.AdditiveFri.Config),
  config.IsValid →
    Binius.Binius64.FitsGhash config.logLength →
      ∀
        (oracle :
          StatefulOracle unifSpec
            (Interactive.challengeSpec Interactive.oracleRoles
(Binius.Binius64.Opening.openingProtocolSpec config))),
        (Interactive.Choreo.oracleReduction (Binius.Binius64.Opening.openingProtocol
config)).completenessWithOracle
          oracle (Binius.Binius64.Opening.openingInputRel config) Set.univ 0
-/
#guard_msgs (whitespace := lax) in
#check @Binius.Binius64.Opening.opening_completeness

/--
info: Binius.Binius64.Opening.opening_rbrKnowledgeSoundness : ∀ (config :
Binius.Binius64.AdditiveFri.Config)
  [NeZero config.logDimension] [inst : NeZero config.logInvRate] (hValid : config.IsValid)
  (hDom : Binius.Binius64.FitsGhash config.logLength),
  (Binius.Binius64.Opening.openingVerifier config).rbrKnowledgeSoundness
    (Binius.Binius64.Opening.openingKnowledgeRel config hValid hDom) Set.univ.unitRelation
    (Binius.Binius64.Opening.openingKnowledgeError config)
-/
#guard_msgs (whitespace := lax) in
#check @Binius.Binius64.Opening.opening_rbrKnowledgeSoundness

/--
info: Binius.Binius64.Opening.opening_rbrSoundness : ∀ (config :
Binius.Binius64.AdditiveFri.Config)
  [NeZero config.logDimension] [inst : NeZero config.logInvRate] (hValid : config.IsValid)
  (hDom : Binius.Binius64.FitsGhash config.logLength),
  (Binius.Binius64.Opening.openingVerifier config).rbrSoundness
    (Binius.Binius64.Opening.openingLanguage config hValid hDom) Set.univ
    (Binius.Binius64.Opening.openingKnowledgeError config)
-/
#guard_msgs (whitespace := lax) in
#check @Binius.Binius64.Opening.opening_rbrSoundness

/--
info: Binius.Binius64.Opening.opening_nonAdaptiveKnowledgeSoundness : ∀ (config :
Binius.Binius64.AdditiveFri.Config)
  [NeZero config.logDimension] [inst : NeZero config.logInvRate] (hValid : config.IsValid)
  (hDom : Binius.Binius64.FitsGhash config.logLength)
  (ProverOut : Interactive.OracleTranscript (Binius.Binius64.Opening.openingProtocolSpec config)
→ Type),
  (Binius.Binius64.Opening.openingVerifier config).nonAdaptiveKnowledgeSoundness
    (Binius.Binius64.Opening.openingKnowledgeRel config hValid hDom) Set.univ.unitRelation
    Interactive.Extractor.OutputDecoder.unit (Binius.Binius64.Opening.openingTotalError config)
-/
#guard_msgs (whitespace := lax) in
#check @Binius.Binius64.Opening.opening_nonAdaptiveKnowledgeSoundness

/--
info: Binius.Binius64.Opening.openingVerifier_verifyWith_eq_some_iff_verify : ∀ (config :
Binius.Binius64.AdditiveFri.Config)
  [NeZero config.logInvRate],
  config.IsValid →
    Binius.Binius64.FitsGhash config.logLength →
      ∀ (target : Binius.Binius64.Ghash) (A : ℕ → Binius.Binius64.Ghash)
        (evalMult : Array Binius.Binius64.Ghash → Binius.Binius64.Ghash),
        (∀ (r : Fin (Binius.Binius64.Opening.toFoldSchedule config).totalRounds →
Binius.Binius64.Ghash),
            evalMult (Array.ofFn r) =
              Binius.BinaryBasefold.foldCoeffs (Binius.Binius64.Opening.toFoldSchedule
config).totalRounds r A 0) →
          ∀ (input : Array Binius.Binius64.Ghash) (messages : Binius.Binius64.Opening.Messages
Binius.Binius64.Ghash),
            input.size = 2 ^ config.logInputLength →
              messages.rounds.size = config.challengeCount →
                config.foldedWordsMatch messages.folds = true →
                  ∀ (w₀ : Binius.Binius64.Ghash → Fin (2 ^ config.logBatchSize) →
Binius.Binius64.Ghash)
                    (w : Fin (config.foldArities.length + 1) → Binius.Binius64.Ghash →
Binius.Binius64.Ghash),
                    Binius.Binius64.Opening.OracleAgreesWithArrays config input messages.folds
w₀ w →
                      ∀
                        (challenges :
                          Fin (Binius.Binius64.Opening.toFoldSchedule config).totalRounds →
Binius.Binius64.Ghash)
                        (c : Binius.Binius64.Ghash)
                        (queries :
                          Fin config.queryCount →
                            Fin (Binius.Binius64.Opening.toFoldSchedule config).logDomain → Fin
2),
                        have tr :=
                          Binius.Binius64.Opening.arrayTranscript config target messages.rounds
challenges w c queries;
                        (Binius.Binius64.Opening.openingVerifier config).verifyWith (target, A)
                              (Interactive.toView (Binius.Binius64.Opening.openingProtocolSpec
config) tr)
                              (w₀, Interactive.viewMessages
(Binius.Binius64.Opening.openingProtocolSpec config) tr) =
                            some () ↔
                          Binius.Binius64.Opening.verify config Binius.Binius64.gaoMateerTwiddle
target evalMult input
                              (Array.ofFn challenges) messages
                              (Array.ofFn fun m ↦ Binius.Binius64.Opening.bitsToNat (queries
m)) =
                            some c
-/
#guard_msgs (whitespace := lax) in
#check @Binius.Binius64.Opening.openingVerifier_verifyWith_eq_some_iff_verify

/--
info: Binius.Binius64.RingSwitch.ringSwitch_completeness : ∀ (config :
Binius.Binius64.AdditiveFri.Config) (s : ℕ),
  config.IsValid →
    Binius.Binius64.FitsGhash config.logLength →
      ∀
        (oracle :
          StatefulOracle unifSpec
            (Interactive.challengeSpec Interactive.oracleRoles
              (Binius.Binius64.RingSwitch.ringSwitchProtocolSpec config))),
        (Interactive.Choreo.oracleReduction
              (Binius.Binius64.RingSwitch.ringSwitchProtocol config s)).completenessWithOracle
          oracle (Binius.Binius64.RingSwitch.ringSwitchInputRel config s) Set.univ 0
-/
#guard_msgs (whitespace := lax) in
#check @Binius.Binius64.RingSwitch.ringSwitch_completeness

/--
info: Binius.Binius64.RingSwitch.ringSwitch_rbrKnowledgeSoundness : ∀ (config :
Binius.Binius64.AdditiveFri.Config) (s : ℕ)
  [NeZero config.logDimension] [inst : NeZero config.logInvRate] (hValid : config.IsValid)
  (hDom : Binius.Binius64.FitsGhash config.logLength),
  (Binius.Binius64.RingSwitch.ringSwitchVerifier config s).rbrKnowledgeSoundness
    (Binius.Binius64.RingSwitch.ringSwitchKnowledgeRel config s hValid hDom)
Set.univ.unitRelation
    (Binius.Binius64.RingSwitch.ringSwitchKnowledgeError config)
-/
#guard_msgs (whitespace := lax) in
#check @Binius.Binius64.RingSwitch.ringSwitch_rbrKnowledgeSoundness

/--
info: Binius.Binius64.RingSwitch.ringSwitch_rbrSoundness : ∀ (config :
Binius.Binius64.AdditiveFri.Config) (s : ℕ)
  [NeZero config.logDimension] [inst : NeZero config.logInvRate] (hValid : config.IsValid)
  (hDom : Binius.Binius64.FitsGhash config.logLength),
  (Binius.Binius64.RingSwitch.ringSwitchVerifier config s).rbrSoundness
    (Binius.Binius64.RingSwitch.ringSwitchLanguage config s hValid hDom) Set.univ
    (Binius.Binius64.RingSwitch.ringSwitchKnowledgeError config)
-/
#guard_msgs (whitespace := lax) in
#check @Binius.Binius64.RingSwitch.ringSwitch_rbrSoundness

/--
info: Binius.Binius64.RingSwitch.ringSwitch_nonAdaptiveKnowledgeSoundness : ∀ (config :
Binius.Binius64.AdditiveFri.Config)
  (s : ℕ) [NeZero config.logDimension] [inst : NeZero config.logInvRate] (hValid :
config.IsValid)
  (hDom : Binius.Binius64.FitsGhash config.logLength)
  (ProverOut : Interactive.OracleTranscript (Binius.Binius64.RingSwitch.ringSwitchProtocolSpec
config) → Type),
  (Binius.Binius64.RingSwitch.ringSwitchVerifier config s).nonAdaptiveKnowledgeSoundness
    (Binius.Binius64.RingSwitch.ringSwitchKnowledgeRel config s hValid hDom)
Set.univ.unitRelation
    Interactive.Extractor.OutputDecoder.unit (Binius.Binius64.RingSwitch.ringSwitchTotalError
config)
-/
#guard_msgs (whitespace := lax) in
#check @Binius.Binius64.RingSwitch.ringSwitch_nonAdaptiveKnowledgeSoundness

/--
info: Binius.Binius64.RingSwitch.ringSwitch_nonAdaptiveSoundness : ∀ (config :
Binius.Binius64.AdditiveFri.Config) (s : ℕ)
  [NeZero config.logDimension] [inst : NeZero config.logInvRate] (hValid : config.IsValid)
  (hDom : Binius.Binius64.FitsGhash config.logLength),
  (Binius.Binius64.RingSwitch.ringSwitchVerifier config s).nonAdaptiveSoundness
    (Binius.Binius64.RingSwitch.ringSwitchLanguage config s hValid hDom) Set.univ
    (Binius.Binius64.RingSwitch.ringSwitchTotalError config)
-/
#guard_msgs (whitespace := lax) in
#check @Binius.Binius64.RingSwitch.ringSwitch_nonAdaptiveSoundness

/--
info: Binius.Binius64.RingSwitch.ringSwitchVerifier_verifyWith_eq_some_iff_verify : ∀
  (config : Binius.Binius64.AdditiveFri.Config) {s : ℕ} [NeZero config.logInvRate]
  (stmt : Binius.Binius64.RingSwitch.Statement (Binius.Binius64.Opening.toFoldSchedule
config).totalRounds s),
  Binius.Binius64.RingSwitch.compatible stmt config = true →
    ∀ (input : Array Binius.Binius64.Ghash) (messages : Binius.Binius64.RingSwitch.Messages),
      input.size = 2 ^ config.logInputLength →
        messages.opening.rounds.size = config.challengeCount →
          config.foldedWordsMatch messages.opening.folds = true →
            ∀ (w₀ : Binius.Binius64.Ghash → Fin (2 ^ config.logBatchSize) →
Binius.Binius64.Ghash)
              (w : Fin (config.foldArities.length + 1) → Binius.Binius64.Ghash →
Binius.Binius64.Ghash),
              Binius.Binius64.Opening.OracleAgreesWithArrays config input messages.opening.folds
w₀ w →
                ∀ (row : Fin 7 → Binius.Binius64.Ghash)
                  (challenges : Fin (Binius.Binius64.Opening.toFoldSchedule config).totalRounds
→ Binius.Binius64.Ghash)
                  (c : Binius.Binius64.Ghash)
                  (queries :
                    Fin config.queryCount → Fin (Binius.Binius64.Opening.toFoldSchedule
config).logDomain → Fin 2),
                  have tr :=
                    Binius.Binius64.RingSwitch.ringSwitchArrayTranscript config messages row
challenges w c queries;
                  (Binius.Binius64.RingSwitch.ringSwitchVerifier config s).verifyWith
stmt.toPrefixHead
                        (Interactive.toView (Binius.Binius64.RingSwitch.ringSwitchProtocolSpec
config) tr)
                        (w₀, Interactive.viewMessages
(Binius.Binius64.RingSwitch.ringSwitchProtocolSpec config) tr) =
                      some () ↔
                    Binius.Binius64.RingSwitch.verify stmt config input row (Array.ofFn
challenges) messages
                        (Array.ofFn fun m ↦ Binius.Binius64.Opening.bitsToNat (queries m)) =
                      some c
-/
#guard_msgs (whitespace := lax) in
#check @Binius.Binius64.RingSwitch.ringSwitchVerifier_verifyWith_eq_some_iff_verify

/--
info: Binius.Binius64.LiftedMultiOpening.liftedMultiOpening_completeness : ∀
  (config : Binius.Binius64.AdditiveFri.Batch.Config) (cap : ℕ),
  Binius.Binius64.LiftedMultiOpening.hasOpeningProfile config = true →
    Binius.Binius64.FitsGhash config.toFri.logLength →
      ∀
        (oracle :
          StatefulOracle unifSpec
            (Interactive.challengeSpec Interactive.oracleRoles
              (Binius.Binius64.LiftedMultiOpening.liftedMultiOpeningProtocolSpec config))),
        (Interactive.Choreo.oracleReduction
              (Binius.Binius64.LiftedMultiOpening.liftedMultiOpeningProtocol
config)).completenessWithOracle
          oracle (Binius.Binius64.LiftedMultiOpening.liftedMultiOpeningInputRel config cap)
Set.univ 0
-/
#guard_msgs (whitespace := lax) in
#check @Binius.Binius64.LiftedMultiOpening.liftedMultiOpening_completeness

/--
info: Binius.Binius64.LiftedMultiOpening.liftedMultiOpening_rbrKnowledgeSoundness : ∀
  (config : Binius.Binius64.AdditiveFri.Batch.Config) [inst : NeZero config.logDimension]
  [inst_1 : NeZero config.logInvRate] (hProfile :
Binius.Binius64.LiftedMultiOpening.hasOpeningProfile config = true)
  (hDom : Binius.Binius64.FitsGhash config.toFri.logLength) (cap : ℕ),
  (Binius.Binius64.LiftedMultiOpening.liftedMultiOpeningVerifier config).rbrKnowledgeSoundness
    (Binius.Binius64.LiftedMultiOpening.liftedKnowledgeRel config hProfile hDom cap)
Set.univ.unitRelation
    (Binius.Binius64.LiftedMultiOpening.liftedMultiOpeningKnowledgeError config cap)
-/
#guard_msgs (whitespace := lax) in
#check @Binius.Binius64.LiftedMultiOpening.liftedMultiOpening_rbrKnowledgeSoundness

/--
info: Binius.Binius64.LiftedMultiOpening.liftedMultiOpening_rbrSoundness : ∀
  (config : Binius.Binius64.AdditiveFri.Batch.Config) [inst : NeZero config.logDimension]
  [inst_1 : NeZero config.logInvRate] (hProfile :
Binius.Binius64.LiftedMultiOpening.hasOpeningProfile config = true)
  (hDom : Binius.Binius64.FitsGhash config.toFri.logLength) (cap : ℕ),
  (Binius.Binius64.LiftedMultiOpening.liftedMultiOpeningVerifier config).rbrSoundness
    (Binius.Binius64.LiftedMultiOpening.liftedLanguage config hProfile hDom cap) Set.univ
    (Binius.Binius64.LiftedMultiOpening.liftedMultiOpeningKnowledgeError config cap)
-/
#guard_msgs (whitespace := lax) in
#check @Binius.Binius64.LiftedMultiOpening.liftedMultiOpening_rbrSoundness

/--
info: Binius.Binius64.LiftedMultiOpening.liftedMultiOpening_nonAdaptiveKnowledgeSoundness : ∀
  (config : Binius.Binius64.AdditiveFri.Batch.Config) [inst : NeZero config.logDimension]
  [inst_1 : NeZero config.logInvRate] (hProfile :
Binius.Binius64.LiftedMultiOpening.hasOpeningProfile config = true)
  (hDom : Binius.Binius64.FitsGhash config.toFri.logLength) (cap : ℕ)
  (ProverOut :
    Interactive.OracleTranscript
(Binius.Binius64.LiftedMultiOpening.liftedMultiOpeningProtocolSpec config) → Type),
  (Binius.Binius64.LiftedMultiOpening.liftedMultiOpeningVerifier
config).nonAdaptiveKnowledgeSoundness
    (Binius.Binius64.LiftedMultiOpening.liftedKnowledgeRel config hProfile hDom cap)
Set.univ.unitRelation
    Interactive.Extractor.OutputDecoder.unit
    (Binius.Binius64.LiftedMultiOpening.liftedMultiOpeningTotalError config cap)
-/
#guard_msgs (whitespace := lax) in
#check @Binius.Binius64.LiftedMultiOpening.liftedMultiOpening_nonAdaptiveKnowledgeSoundness

/--
info: Binius.Binius64.LiftedMultiOpening.liftedMultiOpening_nonAdaptiveSoundness : ∀
  (config : Binius.Binius64.AdditiveFri.Batch.Config) [inst : NeZero config.logDimension]
  [inst_1 : NeZero config.logInvRate] (hProfile :
Binius.Binius64.LiftedMultiOpening.hasOpeningProfile config = true)
  (hDom : Binius.Binius64.FitsGhash config.toFri.logLength) (cap : ℕ),
  (Binius.Binius64.LiftedMultiOpening.liftedMultiOpeningVerifier config).nonAdaptiveSoundness
    (Binius.Binius64.LiftedMultiOpening.liftedLanguage config hProfile hDom cap) Set.univ
    (Binius.Binius64.LiftedMultiOpening.liftedMultiOpeningTotalError config cap)
-/
#guard_msgs (whitespace := lax) in
#check @Binius.Binius64.LiftedMultiOpening.liftedMultiOpening_nonAdaptiveSoundness

/--
info: Binius.Binius64.LiftedMultiOpening.closeToLocalOracle_of_closeToMultiOracle : ∀
  (config : Binius.Binius64.AdditiveFri.Batch.Config) [NeZero config.logDimension] [NeZero
config.logInvRate]
  (hProfile : Binius.Binius64.LiftedMultiOpening.hasOpeningProfile config = true)
  (hDom : Binius.Binius64.FitsGhash config.toFri.logLength)
  (data :
    (Binius.BinaryBasefold.LiftedMultiOpening.multiOracleBundle Binius.Binius64.Ghash
        (Binius.Binius64.LiftedMultiOpening.toLiftedSchedule config)).Data)
  (w :
    Binius.BinaryBasefold.LiftedMultiOpening.LiftedWitness Binius.Binius64.Ghash
      (Binius.Binius64.LiftedMultiOpening.toLiftedSchedule config))
  (i : Fin (Binius.Binius64.LiftedMultiOpening.toLiftedSchedule config).oracles.length),
  Binius.BinaryBasefold.LiftedMultiOpening.CloseToMultiOracle (ZMod 2)
Binius.Binius64.gaoMateerBasis
      (Binius.Binius64.LiftedMultiOpening.toLiftedSchedule config) ⋯
Binius.Binius64.Opening.gaoMateerBasisFn data w →
    Binius.BinaryBasefold.LiftedMultiOpening.CloseToLocalOracle (ZMod 2)
Binius.Binius64.gaoMateerBasis
      (Binius.Binius64.LiftedMultiOpening.toLiftedSchedule config) ⋯
Binius.Binius64.Opening.gaoMateerBasisFn data w i ⋯
-/
#guard_msgs (whitespace := lax) in
#check @Binius.Binius64.LiftedMultiOpening.closeToLocalOracle_of_closeToMultiOracle

/--
info: Binius.Binius64.LiftedMultiOpening.liftedMultiOpeningVerifier_verifyWith_eq_some_iff_verify
: ∀
  (config : Binius.Binius64.AdditiveFri.Batch.Config) [NeZero config.logInvRate],
  Binius.Binius64.LiftedMultiOpening.hasOpeningProfile config = true →
    Binius.Binius64.FitsGhash config.toFri.logLength →
      ∀
        (relations :
          List
            (Binius.BinaryBasefold.LiftedMultiOpening.LiftedRelation Binius.Binius64.Ghash
              (Binius.Binius64.LiftedMultiOpening.toLiftedSchedule config)))
        (μ : Binius.Binius64.Ghash)
        (evalMult : Array Binius.Binius64.Ghash → Array Binius.Binius64.Ghash →
Binius.Binius64.Ghash),
        (∀
            (r :
              Fin
                  (Binius.Binius64.Opening.toFoldSchedule
                      (Binius.Binius64.LiftedMultiOpening.suffixFriConfig config)).totalRounds →
                Binius.Binius64.Ghash),
            have arr := Array.ofFn r;
            evalMult (arr.extract config.logOracleCount) (arr.extract 0 config.logOracleCount) =
              Binius.BinaryBasefold.foldCoeffs
                (Binius.Binius64.Opening.toFoldSchedule
                    (Binius.Binius64.LiftedMultiOpening.suffixFriConfig config)).totalRounds
                r
                (Binius.BinaryBasefold.LiftedMultiOpening.combinedMultiplierSeq
                  (Binius.Binius64.LiftedMultiOpening.toLiftedSchedule config)
                  (Binius.BinaryBasefold.LiftedMultiOpening.combineRelations relations μ))
                0) →
          ∀ (codewords : Array (Array Binius.Binius64.Ghash)),
            Binius.Binius64.AdditiveFri.Batch.inputSizesMatch config codewords = true →
              ∀ (gamma : Option Binius.Binius64.Ghash),
                gamma.isSome = (config.maxEarly == 1) →
                  ∀ (proof : Binius.Binius64.LiftedMultiOpening.Proof Binius.Binius64.Ghash),
                    proof.maskClaim.isSome = (config.maxEarly == 1) →
                      proof.messages.rounds.size =
Binius.Binius64.LiftedMultiOpening.sumcheckChallengeCount config →
                        config.toFri.foldedWordsMatch proof.messages.folds = true →
                          ∀
                            (data :
                              (Binius.BinaryBasefold.LiftedMultiOpening.multiOracleBundle
Binius.Binius64.Ghash
                                  (Binius.Binius64.LiftedMultiOpening.toLiftedSchedule
config)).Data)
                            (w : Fin (config.foldArities.length + 1) → Binius.Binius64.Ghash →
Binius.Binius64.Ghash),
                            Binius.Binius64.LiftedMultiOpening.MultiOracleAgreesWithArrays config
codewords
                                proof.messages.folds data w →
                              ∀
                                (challenges :
                                  Fin
                                      (Binius.Binius64.Opening.toFoldSchedule
                                          (Binius.Binius64.LiftedMultiOpening.suffixFriConfig
config)).totalRounds →
                                    Binius.Binius64.Ghash)
                                (c : Binius.Binius64.Ghash)
                                (queries :
                                  Fin config.queryCount →
                                    Fin
                                        (Binius.Binius64.Opening.toFoldSchedule
                                            (Binius.Binius64.LiftedMultiOpening.suffixFriConfig
config)).logDomain →
                                      Fin 2),
                                have claim :=
                                  (Binius.BinaryBasefold.LiftedMultiOpening.combineRelations
relations μ).claim;
                                have tr :=
                                  Binius.Binius64.LiftedMultiOpening.liftedArrayTranscript config
relations μ gamma
                                    proof challenges w c queries;
                                (Binius.Binius64.LiftedMultiOpening.liftedMultiOpeningVerifier
config).verifyWith
                                      relations
                                      (Interactive.toView
(Binius.Binius64.LiftedMultiOpening.liftedMultiOpeningProtocolSpec config) tr)
                                      (data,
                                        Interactive.viewMessages
(Binius.Binius64.LiftedMultiOpening.liftedMultiOpeningProtocolSpec config)
                                          tr) =
                                    some () ↔
                                  Binius.Binius64.LiftedMultiOpening.verify config
Binius.Binius64.gaoMateerTwiddle
                                      claim evalMult codewords gamma (Array.ofFn challenges) proof
                                      (Array.ofFn fun m ↦ Binius.Binius64.Opening.bitsToNat
(queries m)) =
                                    some c
-/
#guard_msgs (whitespace := lax) in
#check @Binius.Binius64.LiftedMultiOpening.liftedMultiOpeningVerifier_verifyWith_eq_some_iff_verify

/--
info: @Binius.Binius64.PublicEvaluation.verifier_verifyWith_eq_verify : ∀ {n : ℕ}
  (stmt : Binius.Binius64.PublicEvaluation.Statement n) (claim : Binius.Binius64.Ghash)
  (columns : Binius.Binius64.RingSwitch.BasisIndex → Binius.Binius64.Ghash) (row : Fin 7 →
Binius.Binius64.Ghash)
  (rest : Interactive.ViewTranscript (Binius.Binius64.PublicEvaluation.roundsProtocolSpec n))
  (input : Interactive.OracleBundle.empty.Data)
  (msgs :
    (Interactive.oracleMessageBundle (Binius.Binius64.PublicEvaluation.protocolSpec n)
        (Interactive.Generic.Transcript.path ⟨claim, ⟨columns, ⟨row, rest⟩⟩⟩)).Data),
  match Binius.Binius64.PublicEvaluation.roundsViewData rest with
  | (roundMsgs, cs) =>
    (Binius.Binius64.PublicEvaluation.verifier n).verifyWith stmt ⟨claim, ⟨columns, ⟨row,
rest⟩⟩⟩ (input, msgs) =
      if
          Binius.Binius64.PublicEvaluation.packedLog stmt.words.size = n ∧
            stmt.claimed = Binius.Binius64.PublicEvaluation.extensionFactor n stmt.point * claim
then
        Option.map (fun x ↦ ())
          (Binius.Binius64.PublicEvaluation.verify stmt.words stmt.point row cs.toArray
            { claim := claim, columns := columns, rounds := roundMsgs.toArray })
      else none
-/
#guard_msgs (whitespace := lax) in
#check @Binius.Binius64.PublicEvaluation.verifier_verifyWith_eq_verify

/--
info: Binius.Binius64.PublicEvaluation.oracleProof_perfectCompleteness : ∀ (n : ℕ)
  (oracle :
    StatefulOracle unifSpec
      (Interactive.challengeSpec Interactive.oracleRoles
(Binius.Binius64.PublicEvaluation.protocolSpec n))),
  Interactive.OracleReduction.completenessWithOracle
(Binius.Binius64.PublicEvaluation.oracleProof n) oracle
    {z | z.1 ∈ Binius.Binius64.PublicEvaluation.validStatement n} Set.univ 0
-/
#guard_msgs (whitespace := lax) in
#check @Binius.Binius64.PublicEvaluation.oracleProof_perfectCompleteness

/--
info: Binius.Binius64.PublicEvaluation.rbrSoundness : ∀ (n : ℕ),
  (Binius.Binius64.PublicEvaluation.verifier n).rbrSoundness
(Binius.Binius64.PublicEvaluation.validStatement n)
    Set.univ (Binius.Binius64.PublicEvaluation.rbrError n)
-/
#guard_msgs (whitespace := lax) in
#check @Binius.Binius64.PublicEvaluation.rbrSoundness

/--
info: Binius.Binius64.PublicEvaluation.nonAdaptiveSoundness : ∀ (n : ℕ),
  (Binius.Binius64.PublicEvaluation.verifier n).nonAdaptiveSoundness
(Binius.Binius64.PublicEvaluation.validStatement n)
    Set.univ (Binius.Binius64.PublicEvaluation.totalError n)
-/
#guard_msgs (whitespace := lax) in
#check @Binius.Binius64.PublicEvaluation.nonAdaptiveSoundness

run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for name in #[
    ``Binius.Binius64.CompressedSumcheck.RoundMessage.evaluate_eq_omitCoeff,
    ``Binius.Binius64.Opening.opening_completeness,
    ``Binius.Binius64.Opening.opening_rbrKnowledgeSoundness,
    ``Binius.Binius64.Opening.opening_rbrSoundness,
    ``Binius.Binius64.Opening.opening_nonAdaptiveKnowledgeSoundness,
    ``Binius.Binius64.Opening.openingVerifier_verifyWith_eq_some_iff_verify,
    ``Binius.Binius64.RingSwitch.ringSwitch_completeness,
    ``Binius.Binius64.RingSwitch.ringSwitch_rbrKnowledgeSoundness,
    ``Binius.Binius64.RingSwitch.ringSwitch_rbrSoundness,
    ``Binius.Binius64.RingSwitch.ringSwitch_nonAdaptiveKnowledgeSoundness,
    ``Binius.Binius64.RingSwitch.ringSwitch_nonAdaptiveSoundness,
    ``Binius.Binius64.RingSwitch.ringSwitchVerifier_verifyWith_eq_some_iff_verify,
    ``Binius.Binius64.LiftedMultiOpening.liftedMultiOpening_completeness,
    ``Binius.Binius64.LiftedMultiOpening.liftedMultiOpening_rbrKnowledgeSoundness,
    ``Binius.Binius64.LiftedMultiOpening.liftedMultiOpening_rbrSoundness,
    ``Binius.Binius64.LiftedMultiOpening.liftedMultiOpening_nonAdaptiveKnowledgeSoundness,
    ``Binius.Binius64.LiftedMultiOpening.liftedMultiOpening_nonAdaptiveSoundness,
    ``Binius.Binius64.LiftedMultiOpening.closeToLocalOracle_of_closeToMultiOracle,
    ``Binius.Binius64.LiftedMultiOpening.liftedMultiOpeningVerifier_verifyWith_eq_some_iff_verify,
    ``Binius.Binius64.PublicEvaluation.verifier_verifyWith_eq_verify,
    ``Binius.Binius64.PublicEvaluation.oracleProof_perfectCompleteness,
    ``Binius.Binius64.PublicEvaluation.rbrSoundness,
    ``Binius.Binius64.PublicEvaluation.nonAdaptiveSoundness
  ] do
    let axioms ← Lean.collectAxioms name
    unless axioms.all allowed.contains do
      throwError "{name} depends on unexpected axioms: {axioms}"

end ArkLibTest.Binius64.StatementsCheck
