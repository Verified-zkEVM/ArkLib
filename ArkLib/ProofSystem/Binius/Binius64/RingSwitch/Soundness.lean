/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen
-/
module

public import ArkLib.Interactive.Security.Implications.KnowledgeSoundness
public import ArkLib.Interactive.Security.Implications.RoundByRound
public import ArkLib.Interactive.Security.RoundByRound.SoundnessOfKnowledge
public import ArkLib.ProofSystem.Binius.Binius64.Opening.Soundness
public import ArkLib.ProofSystem.Binius.Binius64.RingSwitch.Protocol
public import ArkLib.ProofSystem.RingSwitching.PrefixHead.Soundness

/-!
# Soundness of the Binius64 single-oracle ring-switched opening protocol

Composes round-by-round knowledge soundness of the ring-switching head (`7 / 2^128`) with
round-by-round knowledge soundness of `Binius64.Opening.openingProtocol`
(`openingTotalError config`), yielding:

* **Round-by-round knowledge soundness** (`ringSwitch_rbrKnowledgeSoundness`) and
  **round-by-round soundness** (`ringSwitch_rbrSoundness`),
* **Concrete GHASH error sum** (`sum_challengeNodesOn_ringSwitchKnowledgeError_le`) with
  bound `7 / 2^128 + openingTotalError config`,
* **Non-adaptive knowledge soundness** (`ringSwitch_nonAdaptiveKnowledgeSoundness`) and
  **non-adaptive soundness** (`ringSwitch_nonAdaptiveSoundness`).

## Main definitions

* `Binius.Binius64.RingSwitch.ringSwitchKnowledgeRel`, `ringSwitchLanguage`: input knowledge
  relation and language of `ringSwitchProtocol`.
* `Binius.Binius64.RingSwitch.ringSwitchKnowledgeError`, `ringSwitchTotalError`:
  per-challenge-node RBR knowledge error and its explicit GHASH path-sum upper bound.

## Main statements

* `Binius.Binius64.RingSwitch.sum_challengeNodesOn_ringSwitchKnowledgeError_le`: path-sum
  error bound `7 / 2^128 + openingTotalError config`.
* `Binius.Binius64.RingSwitch.ringSwitchHead_rbrKnowledgeSoundness`: RBR knowledge soundness
  of the ring-switching head.
* `Binius.Binius64.RingSwitch.ringSwitch_rbrKnowledgeSoundness`: headline
  `OracleVerifier.rbrKnowledgeSoundness`.
* `Binius.Binius64.RingSwitch.ringSwitch_rbrSoundness`: headline
  `OracleVerifier.rbrSoundness`.
* `Binius.Binius64.RingSwitch.ringSwitch_nonAdaptiveKnowledgeSoundness`: headline
  `OracleVerifier.nonAdaptiveKnowledgeSoundness`.
* `Binius.Binius64.RingSwitch.ringSwitch_nonAdaptiveSoundness`: headline
  `OracleVerifier.nonAdaptiveSoundness`.

## References

* [Diamond, B. E., and Posen, J., *Polylogarithmic Proofs for Multilinears over
  Binary Towers*][DP24], Constructions 3.1 and 5.1.

Parts of this file were produced with Antigravity, Claude, and Codex.
-/

@[expose] public section

namespace Binius.Binius64.RingSwitch

open Interactive Interactive.Choreo Interaction OracleComp PFunctor
open Binius.BinaryBasefold Binius.BinaryBasefold.Scheduled
open Binius.Binius64.Opening
open Binius.FRIBinius.Protocol
  (packedOfInput multiplierSeq tableInnerProduct_multiplierSeq
   sum_challengeNodesOn_headError_le instHasUniformChallengesHeadProtocolSpec)
open RingSwitching.PrefixHead
open Sumcheck (Input)
open scoped BigOperators ENNReal NNReal Binius.Binius64

/-- Uniform challenge sampler synthesis for `ringSwitchProtocolSpec`. -/
instance instHasUniformChallengesRingSwitchProtocolSpec (config : AdditiveFri.Config) :
    HasUniformChallenges (ringSwitchProtocolSpec config) :=
  HasUniformChallenges.append (headProtocolSpec 7 Ghash) fun _ => openingProtocolSpec config

noncomputable section

/-! ### Per-challenge errors and path-sum bound -/

/-- Per-challenge-node RBR knowledge error of `ringSwitchProtocol`: `7 / 2^128` at the
ring-switching row challenge, followed by `openingKnowledgeError config`. -/
def ringSwitchKnowledgeError (config : AdditiveFri.Config) :
    ChallengeNode oracleRoles (ringSwitchProtocolSpec config) → ℝ≥0∞ :=
  combineDraw (m := fun _ => ℝ≥0∞) oracleRoles (headProtocolSpec 7 Ghash)
    (fun _ => openingProtocolSpec config)
    (headError 7 Ghash) (fun _ => openingKnowledgeError config)

/-- Explicit GHASH total-error upper bound across all challenge nodes of
`ringSwitchProtocol`: `7 / 2^128 + openingTotalError config`. -/
def ringSwitchTotalError (config : AdditiveFri.Config) : ℝ≥0∞ :=
  (7 : ℝ≥0∞) / (2 ^ 128 : ℝ≥0∞) + openingTotalError config

/-- **GHASH path-sum error bound**: along every transcript path of `ringSwitchProtocolSpec`,
the per-node RBR knowledge errors sum to at most `ringSwitchTotalError config`. -/
theorem sum_challengeNodesOn_ringSwitchKnowledgeError_le (config : AdditiveFri.Config)
    (path : FreeM.Path (ringSwitchProtocolSpec config)) :
    ∑ c ∈ challengeNodesOn oracleRoles (ringSwitchProtocolSpec config) path,
        ringSwitchKnowledgeError config c ≤
      ringSwitchTotalError config := by
  rw [ringSwitchKnowledgeError, sum_challengeNodesOn_combineDraw, ringSwitchTotalError]
  refine add_le_add ?_ (sum_challengeNodesOn_openingKnowledgeError_le config _)
  have hHead := sum_challengeNodesOn_headError_le 7 Ghash
    (FreeM.Path.split (headProtocolSpec 7 Ghash) (fun _ => openingProtocolSpec config) path).fst
  have hEq : (((7 : ℝ≥0) / (Fintype.card Ghash : ℝ≥0) : ℝ≥0) : ℝ≥0∞) =
      (7 : ℝ≥0∞) / (2 ^ 128 : ℝ≥0∞) := by
    rw [card_ghash, Nat.cast_pow, Nat.cast_ofNat, ENNReal.coe_div (pow_ne_zero _ (by norm_num))]
    simp
  exact hHead.trans_eq hEq

/-! ### Knowledge relations and head/tail soundness -/

/-- Input knowledge relation of `ringSwitchProtocol`: the initial interleaved oracle `w₀` is
within unique-decoding radius of `encodeInterleaved` of `t`, and the claimed source
evaluation holds for `packedOfInput t`. -/
def ringSwitchKnowledgeRel (config : AdditiveFri.Config) (s : ℕ) [NeZero config.logInvRate]
    (hValid : config.IsValid) (hDom : FitsGhash config.logLength) :
    Set ((RingSwitching.PrefixHead.Statement Ghash 7 (toFoldSchedule config).totalRounds s ×
        (Ghash → Fin (2 ^ config.logBatchSize) → Ghash)) ×
      Input Ghash 1 (toFoldSchedule config).totalRounds) :=
  haveI : Fact (Fintype.card (ZMod 2) = 2) := ⟨ZMod.card 2⟩
  haveI : Fact (LinearIndependent (ZMod 2) gaoMateerBasis) :=
    ⟨linearIndependent_gaoMateerBasis⟩
  haveI : Fact (gaoMateerBasis 0 = 1) := ⟨gaoMateerBasis_zero⟩
  haveI : NeZero (toFoldSchedule config).logInvRate := ‹NeZero config.logInvRate›
  {((stmt, w₀), t) |
    CloseToInterleaved (ZMod 2) gaoMateerBasis (toFoldSchedule config)
      (schedule_rate_lt_ghash hValid hDom) gaoMateerBasisFn w₀ t ∧
    stmt.value = sourceEvaluation stmt.nPack stmt.zLow stmt.z stmt.surplus (packedOfInput t)}

/-- Input language of `ringSwitchProtocol`: existence of a witness `t` satisfying
`ringSwitchKnowledgeRel`. -/
abbrev ringSwitchLanguage (config : AdditiveFri.Config) (s : ℕ) [NeZero config.logInvRate]
    (hValid : config.IsValid) (hDom : FitsGhash config.logLength) :
    Set (RingSwitching.PrefixHead.Statement Ghash 7 (toFoldSchedule config).totalRounds s ×
      (Ghash → Fin (2 ^ config.logBatchSize) → Ghash)) :=
  (ringSwitchKnowledgeRel config s hValid hDom).language

/-- Intermediate knowledge relation between the ring-switching head and the opening tail. -/
def ringSwitchMidKnowledgeRel (config : AdditiveFri.Config) (s : ℕ) [NeZero config.logInvRate]
    (hValid : config.IsValid) (hDom : FitsGhash config.logLength) :
    Set ((OutputStatement Ghash 7 (toFoldSchedule config).totalRounds s ×
        (Ghash → Fin (2 ^ config.logBatchSize) → Ghash)) ×
      Input Ghash 1 (toFoldSchedule config).totalRounds) :=
  haveI : Fact (Fintype.card (ZMod 2) = 2) := ⟨ZMod.card 2⟩
  haveI : Fact (LinearIndependent (ZMod 2) gaoMateerBasis) :=
    ⟨linearIndependent_gaoMateerBasis⟩
  haveI : Fact (gaoMateerBasis 0 = 1) := ⟨gaoMateerBasis_zero⟩
  haveI : NeZero (toFoldSchedule config).logInvRate := ‹NeZero config.logInvRate›
  {((out, w₀), t) |
    CloseToInterleaved (ZMod 2) gaoMateerBasis (toFoldSchedule config)
      (schedule_rate_lt_ghash hValid hDom) gaoMateerBasisFn w₀ t ∧
    out.target = tableInnerProduct (toFoldSchedule config).totalRounds
      (multiplierSeq ghashBasis out) t}

/-- Round-by-round knowledge soundness of the Binius64 ring-switching head. -/
theorem ringSwitchHead_rbrKnowledgeSoundness (config : AdditiveFri.Config) (s : ℕ)
    [NeZero config.logDimension] [NeZero config.logInvRate]
    (hValid : config.IsValid) (hDom : FitsGhash config.logLength) :
    (oracleVerifier (ringSwitchHeadScript config s)).rbrKnowledgeSoundness
      (ringSwitchKnowledgeRel config s hValid hDom)
      (ringSwitchMidKnowledgeRel config s hValid hDom)
      (headError 7 Ghash) := by
  have : Fact (Fintype.card (ZMod 2) = 2) := ⟨ZMod.card 2⟩
  have : Fact (LinearIndependent (ZMod 2) gaoMateerBasis) :=
    ⟨linearIndependent_gaoMateerBasis⟩
  have : Fact (gaoMateerBasis 0 = 1) := ⟨gaoMateerBasis_zero⟩
  have : NeZero (toFoldSchedule config).logDimension := by
    rw [toFoldSchedule_logDimension hValid]; infer_instance
  have : NeZero (toFoldSchedule config).logInvRate := ‹NeZero config.logInvRate›
  refine RBRKnowledgeCert.oracleVerifier_rbrKnowledgeSoundnessUsing _ _ _ _ _ fun claim => ?_
  obtain ⟨stmt, w₀⟩ := claim
  refine .ofTree ?_
  change RBRKnowledgeTree oracleRoles
    (OracleProtocolSpec.message (Fin 128 → Ghash) fun _ =>
      OracleProtocolSpec.challenge (Fin 7 → Ghash) .done)
    _ _ _ _ _ _
  refine .messageKeep fun columns => ?_
  refine .oracleChallenge (fun _ => Input Ghash 1 (toFoldSchedule config).totalRounds)
    (fun row t => CloseToInterleaved (ZMod 2) gaoMateerBasis (toFoldSchedule config)
        (schedule_rate_lt_ghash hValid hDom) gaoMateerBasisFn w₀ t ∧
      headVerify stmt.zLow stmt.value columns row =
        some (∑ y, packedOfInput t y *
          multiplierTable stmt.nPack stmt.z stmt.surplus row y))
    (fun _ => id) ?_ fun row => .done id ?_
  · change Pr{let row ← $ᵗ (Fin 7 → Ghash)}[∃ t,
      ¬ (CloseToInterleaved (ZMod 2) gaoMateerBasis (toFoldSchedule config)
            (schedule_rate_lt_ghash hValid hDom) gaoMateerBasisFn w₀ t ∧
          stmt.value = sourceEvaluation stmt.nPack stmt.zLow stmt.z stmt.surplus
            (packedOfInput t)) ∧
        (CloseToInterleaved (ZMod 2) gaoMateerBasis (toFoldSchedule config)
            (schedule_rate_lt_ghash hValid hDom) gaoMateerBasisFn w₀ t ∧
          headVerify stmt.zLow stmt.value columns row =
            some (∑ y, packedOfInput t y *
              multiplierTable stmt.nPack stmt.z stmt.surplus row y))] ≤
      ((7 : ℝ≥0) / (Fintype.card Ghash : ℝ≥0) : ℝ≥0)
    by_cases hExists : ∃ t, CloseToInterleaved (ZMod 2) gaoMateerBasis (toFoldSchedule config)
        (schedule_rate_lt_ghash hValid hDom) gaoMateerBasisFn w₀ t
    · obtain ⟨t₀, ht₀⟩ := hExists
      by_cases hVal : stmt.value =
          sourceEvaluation stmt.nPack stmt.zLow stmt.z stmt.surplus (packedOfInput t₀)
      · rw [prEvent_eq_zero_of_forall_not]
        · exact zero_le
        · rintro row ⟨t, hBad, hClose, -⟩
          have ht := closeToInterleaved_unique (ZMod 2) gaoMateerBasis (toFoldSchedule config)
            (schedule_rate_lt_ghash hValid hDom) gaoMateerBasisFn gaoMateerBasisFn_eq hClose ht₀
          exact hBad ⟨hClose, ht ▸ hVal⟩
      · refine (prEvent_mono _ _ _ ?_).trans
          (prob_headVerify_target_collision_le ghashBasis stmt.nPack stmt.zLow stmt.z stmt.surplus
            stmt.value (packedOfInput t₀) columns hVal)
        rintro row ⟨t, -, hClose, hVerify⟩
        obtain rfl := closeToInterleaved_unique (ZMod 2) gaoMateerBasis (toFoldSchedule config)
          (schedule_rate_lt_ghash hValid hDom) gaoMateerBasisFn gaoMateerBasisFn_eq hClose ht₀
        exact hVerify
    · rw [prEvent_eq_zero_of_forall_not]
      · exact zero_le
      · rintro row ⟨t, -, hClose, -⟩
        exact hExists ⟨t, hClose⟩
  · intro t ht
    obtain ⟨out, hVerify, hOut⟩ := (OracleVerifier.validAcceptance_iff_verifyWith _ _ _ _).mp ht
    change (headVerifier ghashBasis (interleavedSlot Ghash config.logBatchSize).bundle).verifyWith
      stmt ⟨columns, row, ⟨⟩⟩ (w₀, ()) = some out at hVerify
    change CloseToInterleaved (ZMod 2) gaoMateerBasis (toFoldSchedule config)
        (schedule_rate_lt_ghash hValid hDom) gaoMateerBasisFn
        (((headVerifier ghashBasis (interleavedSlot Ghash config.logBatchSize).bundle).outputMap
          stmt ⟨columns, row, ⟨⟩⟩).f (w₀, ())) t ∧
      out.target = tableInnerProduct (toFoldSchedule config).totalRounds
        (multiplierSeq ghashBasis out) t at hOut
    rw [headVerifier_output_input] at hOut
    rw [headVerifier_verifyWith] at hVerify
    simp only [Option.map_eq_some_iff] at hVerify
    obtain ⟨target, hTarget, rfl⟩ := hVerify
    refine ⟨hOut.1, hTarget.trans (congrArg some ?_)⟩
    dsimp only at hOut ⊢
    rw [hOut.2, tableInnerProduct_multiplierSeq]
    rfl

/-- Round-by-round knowledge soundness of the BaseFold opening tail from
`ringSwitchMidKnowledgeRel`. -/
theorem ringSwitchTail_rbrKnowledgeSoundness (config : AdditiveFri.Config) (s : ℕ)
    [NeZero config.logDimension] [NeZero config.logInvRate]
    (hValid : config.IsValid) (hDom : FitsGhash config.logLength) :
    (oracleVerifier (ringSwitchTailScript config s)).rbrKnowledgeSoundness
      (ringSwitchMidKnowledgeRel config s hValid hDom) Set.univ.unitRelation
      (openingKnowledgeError config) := by
  have : Fact (Fintype.card (ZMod 2) = 2) := ⟨ZMod.card 2⟩
  have : Fact (LinearIndependent (ZMod 2) gaoMateerBasis) :=
    ⟨linearIndependent_gaoMateerBasis⟩
  have : Fact (gaoMateerBasis 0 = 1) := ⟨gaoMateerBasis_zero⟩
  have : NeZero (toFoldSchedule config).logInvRate := ‹NeZero config.logInvRate›
  have h := Choreo.rbrKnowledgeSoundnessUsing_comap
    (s := openingProtocol config)
    (fun out : OutputStatement Ghash 7 (toFoldSchedule config).totalRounds s =>
      (out.target, multiplierSeq ghashBasis out))
    (opening_rbrKnowledgeSoundness config hValid hDom)
  have hrel :
      (fun p : (OutputStatement Ghash 7 (toFoldSchedule config).totalRounds s ×
          (Ghash → Fin (2 ^ config.logBatchSize) → Ghash)) ×
          Input Ghash 1 (toFoldSchedule config).totalRounds =>
        (((p.1.1.target, multiplierSeq ghashBasis p.1.1), p.1.2), p.2)) ⁻¹'
        openingKnowledgeRel config hValid hDom =
      ringSwitchMidKnowledgeRel config s hValid hDom := by
    apply Set.ext
    rintro ⟨⟨out, w₀⟩, t⟩
    change (out.target = tableInnerProduct (toFoldSchedule config).totalRounds
        (multiplierSeq ghashBasis out) t ∧
      CloseToInterleaved (ZMod 2) gaoMateerBasis (toFoldSchedule config)
        (schedule_rate_lt_ghash hValid hDom) gaoMateerBasisFn w₀ t) ↔
      (CloseToInterleaved (ZMod 2) gaoMateerBasis (toFoldSchedule config)
        (schedule_rate_lt_ghash hValid hDom) gaoMateerBasisFn w₀ t ∧
      out.target = tableInnerProduct (toFoldSchedule config).totalRounds
        (multiplierSeq ghashBasis out) t)
    exact and_comm
  rw [hrel] at h
  exact h

/-! ### Headline soundness theorems -/

/-- **Round-by-round knowledge soundness of Binius64 single-oracle ring-switched opening**. -/
theorem ringSwitch_rbrKnowledgeSoundness (config : AdditiveFri.Config) (s : ℕ)
    [NeZero config.logDimension] [NeZero config.logInvRate]
    (hValid : config.IsValid) (hDom : FitsGhash config.logLength) :
    (ringSwitchVerifier config s).rbrKnowledgeSoundness
      (ringSwitchKnowledgeRel config s hValid hDom) Set.univ.unitRelation
      (ringSwitchKnowledgeError config) := by
  rw [ringSwitchVerifier, ringSwitchProtocol_eq_bind, Choreo.rbrKnowledgeSoundness_iff_uniformDraw,
    uniformDraw_append]
  have hhead : (oracleVerifier (ringSwitchHeadScript config s)).rbrKnowledgeSoundnessUsing
      ⟨uniformDraw (headProtocolSpec 7 Ghash)⟩
      (ringSwitchKnowledgeRel config s hValid hDom)
      (ringSwitchMidKnowledgeRel config s hValid hDom)
      (headError 7 Ghash) := by
    have hdraw : (⟨uniformDraw (headProtocolSpec 7 Ghash)⟩ :
        QueryImpl (challengeSpec oracleRoles (headProtocolSpec 7 Ghash)) ProbComp) =
        challengeQueryImpl oracleRoles (headProtocolSpec 7 Ghash) := by
      ext c
      rcases c with ⟨node, hnode⟩
      rcases node with ⟨⟩ | ⟨cols, node⟩
      · exact nomatch hnode
      · rcases node with ⟨⟩ | ⟨_, impossible⟩
        · rfl
        · exact impossible.elim
    rw [hdraw]
    exact ringSwitchHead_rbrKnowledgeSoundness config s hValid hDom
  exact rbrKnowledgeSoundnessUsing_bind
    (ringSwitchHeadScript config s)
    (ringSwitchTailScript config s)
    hhead
    (ringSwitchTail_rbrKnowledgeSoundness config s hValid hDom)

/-- **Round-by-round soundness of Binius64 single-oracle ring-switched opening** (derived
directly from `ringSwitch_rbrKnowledgeSoundness` via
`OracleVerifier.rbrSoundnessUsing_of_rbrKnowledgeSoundnessUsing_unitOutput`). -/
theorem ringSwitch_rbrSoundness (config : AdditiveFri.Config) (s : ℕ)
    [NeZero config.logDimension] [NeZero config.logInvRate]
    (hValid : config.IsValid) (hDom : FitsGhash config.logLength) :
    (ringSwitchVerifier config s).rbrSoundness
      (ringSwitchLanguage config s hValid hDom) Set.univ
      (ringSwitchKnowledgeError config) :=
  OracleVerifier.rbrSoundnessUsing_of_rbrKnowledgeSoundnessUsing_unitOutput
    (V := ringSwitchVerifier config s)
    (draw := challengeQueryImpl oracleRoles (ringSwitchProtocolSpec config))
    (inputRelation := ringSwitchKnowledgeRel config s hValid hDom)
    (outputLanguage := Set.univ)
    (ε := ringSwitchKnowledgeError config)
    (ringSwitch_rbrKnowledgeSoundness config s hValid hDom)

/-- **Non-adaptive knowledge soundness of Binius64 single-oracle ring-switched opening** with
explicit GHASH error `ringSwitchTotalError config`. -/
theorem ringSwitch_nonAdaptiveKnowledgeSoundness (config : AdditiveFri.Config) (s : ℕ)
    [NeZero config.logDimension] [NeZero config.logInvRate]
    (hValid : config.IsValid) (hDom : FitsGhash config.logLength)
    (ProverOut : OracleTranscript (ringSwitchProtocolSpec config) → Type) :
    (ringSwitchVerifier config s).nonAdaptiveKnowledgeSoundness (ProverOut := ProverOut)
      (ringSwitchKnowledgeRel config s hValid hDom) Set.univ.unitRelation
      Extractor.OutputDecoder.unit
      (ringSwitchTotalError config) :=
  OracleVerifier.nonAdaptiveKnowledgeSoundness_of_rbrKnowledgeSoundness_le
    (ringSwitch_rbrKnowledgeSoundness config s hValid hDom)
    Extractor.OutputDecoder.unit
    (sum_challengeNodesOn_ringSwitchKnowledgeError_le config)

/-- **Non-adaptive soundness of Binius64 single-oracle ring-switched opening** with explicit
GHASH error `ringSwitchTotalError config`. -/
theorem ringSwitch_nonAdaptiveSoundness (config : AdditiveFri.Config) (s : ℕ)
    [NeZero config.logDimension] [NeZero config.logInvRate]
    (hValid : config.IsValid) (hDom : FitsGhash config.logLength) :
    (ringSwitchVerifier config s).nonAdaptiveSoundness
      (ringSwitchLanguage config s hValid hDom) Set.univ
      (ringSwitchTotalError config) := by
  intro ProverOut p
  exact (OracleVerifier.nonAdaptiveSoundness_of_rbrSoundnessUsing
    (ringSwitch_rbrSoundness config s hValid hDom) ProverOut p).trans
    (iSup_le fun path => sum_challengeNodesOn_ringSwitchKnowledgeError_le config path)

end

end Binius.Binius64.RingSwitch
