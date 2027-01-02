/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen
-/
module

public import ArkLib.Interactive.Security.Implications.KnowledgeSoundness
public import ArkLib.Interactive.Security.RoundByRound.SoundnessOfKnowledge
public import ArkLib.ProofSystem.Binius.BinaryBasefold.LiftedMultiOpening.Completeness
public import ArkLib.ProofSystem.Binius.BinaryBasefold.LiftedMultiOpening.Extraction

/-!
# Round-by-round knowledge soundness of generic lifted multi-opening

This module proves round-by-round knowledge soundness, round-by-round soundness, non-adaptive
knowledge soundness, and non-adaptive soundness for
`Binius.BinaryBasefold.LiftedMultiOpening.liftedMultiOpeningProtocol` by composing:

1. **Lifted multi-opening head (`liftedHead_rbrKnowledgeSoundness`):**
   * Horner relation-batching challenge `μ` has error `(cap - 1) / |L|` via
     `CoreDefinitions.prob_dotProduct_powerBatchGenerator_eq_zero_le`.
   * Optional 1-bit linear blinding mask challenge `γ` (when `cfg.isMasked = true`) has error
     `1 / |L| + 2 ^ cfg.logDomain / |L|` via degree-1 root counting plus
     `prob_maskStepBadEvent_le` (specializing `BinaryBasefold.Scheduled.prob_laneStepBadEvent_le`).
2. **Generalized Binary Basefold suffix (`scheduledBasefold_rbrKnowledgeSoundness`):** composed
   directly via `rbrKnowledgeSoundnessUsing_bind` with zero duplicated FRI or suffix proofs.

## Main definitions

* `Binius.BinaryBasefold.LiftedMultiOpening.liftedKnowledgeRel`, `liftedLanguage`: input
  knowledge relation (all `≤ cap` relations hold on `w` and `CloseToMultiOracle`) and language.
* `Binius.BinaryBasefold.LiftedMultiOpening.liftedMultiOpeningKnowledgeError`,
  `liftedMultiOpeningTotalError`: per-challenge-node RBR knowledge error and path-sum upper bound.

## Main statements

* `sum_challengeNodesOn_liftedMultiOpeningKnowledgeError_le`: explicit sum of RBR errors along
  every transcript path.
* `Binius.BinaryBasefold.LiftedMultiOpening.liftedHead_rbrKnowledgeSoundness`: head RBR knowledge
  soundness into `scheduledKnowledgeRel`.
* `Binius.BinaryBasefold.LiftedMultiOpening.liftedMultiOpening_rbrKnowledgeSoundness`: headline
  `OracleVerifier.rbrKnowledgeSoundness`.
* `Binius.BinaryBasefold.LiftedMultiOpening.liftedMultiOpening_rbrSoundness`: headline
  `OracleVerifier.rbrSoundness`.
* `Binius.BinaryBasefold.LiftedMultiOpening.liftedMultiOpening_nonAdaptiveKnowledgeSoundness`,
  `Binius.BinaryBasefold.LiftedMultiOpening.liftedMultiOpening_nonAdaptiveSoundness`: non-adaptive
  knowledge soundness and soundness with total error `liftedMultiOpeningTotalError`.

## References

* [Diamond, B. E., and Posen, J., *Polylogarithmic Proofs for Multilinears over Binary
  Towers*][DP24], Section 4.

Parts of this file were produced with Antigravity, Claude, and Codex.
-/

@[expose] public section

namespace Binius.BinaryBasefold.LiftedMultiOpening

open AdditiveNTT Code CoreDefinitions Finset Interactive Interactive.Choreo OracleComp PFunctor
  FreeM TensorMCA
open Binius.BinaryBasefold Binius.BinaryBasefold.Scheduled
open Sumcheck (Input)
open scoped ENNReal NNReal

noncomputable section

/-! ### Per-challenge-node errors and path sums -/

section Errors

variable (L : Type) [Field L] [Fintype L]

/-- Per-challenge-node RBR knowledge error of `liftedHeadScriptAux`. -/
def headKnowledgeError (cfg : LiftedSchedule) (cap : ℕ) :
    (masked : Bool) → ChallengeNode oracleRoles (headProtocolSpec L masked) → ℝ≥0∞
  | false, _ => ((cap - 1 : ℕ) : ℝ≥0∞) / Fintype.card L
  | true, ⟨.inl _, _⟩ => ((cap - 1 : ℕ) : ℝ≥0∞) / Fintype.card L
  | true, ⟨.inr _, _⟩ => 1 / Fintype.card L + 2 ^ cfg.logDomain / Fintype.card L

/-- **Per-challenge-node RBR knowledge error of `liftedMultiOpeningProtocol`**. -/
def liftedMultiOpeningKnowledgeError (cfg : LiftedSchedule) (cap : ℕ) :
    ChallengeNode oracleRoles (liftedMultiOpeningProtocolSpec L cfg) → ℝ≥0∞ :=
  combineDraw (m := fun _ => ℝ≥0∞) oracleRoles (headProtocolSpec L cfg.isMasked)
    (fun _ => scheduledProtocolSpec L cfg.suffixSchedule)
    (headKnowledgeError L cfg cap cfg.isMasked)
    fun _ => scheduledKnowledgeError L cfg.suffixSchedule

/-- **Total error upper bound of `liftedMultiOpeningProtocol`**: Horner batching error plus
optional 1-bit mask error plus the full `BinaryBasefold.Scheduled` suffix error. -/
def liftedMultiOpeningTotalError (cfg : LiftedSchedule) (cap : ℕ) : ℝ≥0∞ :=
  let s := cfg.suffixSchedule
  ((cap - 1 : ℕ) : ℝ≥0∞) / Fintype.card L +
  (if cfg.isMasked then (1 : ℝ≥0∞) / Fintype.card L + 2 ^ cfg.logDomain / Fintype.card L else 0) +
  (s.totalRounds : ℝ≥0∞) * (2 / Fintype.card L) +
  (s.logBatchSize : ℝ≥0∞) * (2 ^ s.logDomain / Fintype.card L) +
  (∑ b : Fin s.numBlocks,
    (s.blockWidth b : ℝ≥0∞) *
      (2 ^ (s.logDomain - s.prefixWidth (b + 1)) / Fintype.card L)) +
  (s.logTerm : ℝ≥0∞) * (2 ^ s.logInvRate / Fintype.card L) +
  ((1 / 2 : ℝ≥0∞) + 1 / (2 * 2 ^ s.logInvRate)) ^ s.queryCount

variable {L}

omit [Field L] in
private theorem sum_challengeNodesOn_headKnowledgeError_le (cfg : LiftedSchedule) (cap : ℕ) :
    ∀ (masked : Bool) (path : Path (headProtocolSpec L masked)),
      ∑ c ∈ challengeNodesOn oracleRoles (headProtocolSpec L masked) path,
          headKnowledgeError L cfg cap masked c ≤
        ((cap - 1 : ℕ) : ℝ≥0∞) / Fintype.card L +
          if masked then (1 : ℝ≥0∞) / Fintype.card L + 2 ^ cfg.logDomain / Fintype.card L else 0
  | false, ⟨μ, ⟨⟩⟩ => by
    rw [sum_challengeNodesOn_receiver (h := rfl), challengeNodesOn_pure, Finset.sum_empty,
      add_zero]
    simp [headKnowledgeError]
  | true, ⟨μ, ⟨maskClaim, ⟨γ, ⟨⟩⟩⟩⟩ => by
    rw [sum_challengeNodesOn_receiver (h := rfl),
      sum_challengeNodesOn_sender (h := rfl),
      sum_challengeNodesOn_receiver (h := rfl), challengeNodesOn_pure, Finset.sum_empty, add_zero]
    simp only [headKnowledgeError, ↓reduceIte, le_refl]

/-- **Path sum of `liftedMultiOpeningKnowledgeError`**: along every transcript path of
`liftedMultiOpeningProtocolSpec L cfg`, the per-node RBR knowledge errors sum to at most
`liftedMultiOpeningTotalError L cfg cap`. -/
theorem sum_challengeNodesOn_liftedMultiOpeningKnowledgeError_le (cfg : LiftedSchedule) (cap : ℕ)
    (path : Path (liftedMultiOpeningProtocolSpec L cfg)) :
    ∑ c ∈ challengeNodesOn oracleRoles (liftedMultiOpeningProtocolSpec L cfg) path,
        liftedMultiOpeningKnowledgeError L cfg cap c ≤
      liftedMultiOpeningTotalError L cfg cap := by
  rw [liftedMultiOpeningKnowledgeError, sum_challengeNodesOn_combineDraw]
  refine (add_le_add (sum_challengeNodesOn_headKnowledgeError_le cfg cap cfg.isMasked _)
    (sum_challengeNodesOn_scheduledKnowledgeError_le cfg.suffixSchedule _)).trans_eq ?_
  unfold liftedMultiOpeningTotalError
  ring

end Errors

/-! ### Knowledge relation, witness decoder, and head RBR knowledge soundness -/

section Soundness

variable {L : Type} [Field L] [Fintype L] [DecidableEq L] [SampleableType L]
variable (𝔽q : Type) [Field 𝔽q] [Fintype 𝔽q] [hF₂ : Fact (Fintype.card 𝔽q = 2)] [Algebra 𝔽q L]
variable {d : ℕ} [NeZero d] (β' : Fin d → L) [Fact (LinearIndependent 𝔽q β')]
variable [Fact (β' 0 = 1)]

omit [Fintype 𝔽q] hF₂ in
local instance instFactPrimeRingCharLmoSound [Finite 𝔽q] : Fact (Nat.Prime (ringChar 𝔽q)) :=
  ⟨CharP.prime_ringChar 𝔽q⟩

variable (cfg : LiftedSchedule) [NeZero cfg.logDimension] [NeZero cfg.logInvRate]
variable (hrate : cfg.logDimension + cfg.logInvRate < d) (β : ℕ → L)

/-- **Input knowledge relation of `liftedMultiOpeningProtocol`**: whenever `relations.length ≤ cap`,
every relation in `relations` holds on `w` and the committed multi-oracle data `data` satisfies
`CloseToMultiOracle ... data w`. -/
def liftedKnowledgeRel (cap : ℕ) :
    Set ((List (LiftedRelation L cfg) × (multiOracleBundle L cfg).Data) × LiftedWitness L cfg) :=
  { p | p.1.1.length ≤ cap →
      (∀ r ∈ p.1.1, r.holds p.2) ∧ CloseToMultiOracle 𝔽q β' cfg hrate β p.1.2 p.2 }

/-- Input language of `liftedMultiOpeningProtocol`. -/
abbrev liftedLanguage (cap : ℕ) :
    Set (List (LiftedRelation L cfg) × (multiOracleBundle L cfg).Data) :=
  (liftedKnowledgeRel 𝔽q β' cfg hrate β cap).language

/-- Noncomputable witness decoder for a committed multi-oracle bundle `data`: returns the unique
`LiftedWitness` satisfying `CloseToMultiOracle ... data w` when one exists, and the zero witness
otherwise. -/
def decodeMultiOracle (data : (multiOracleBundle L cfg).Data) : LiftedWitness L cfg := by
  classical
  exact if h : ∃ w, CloseToMultiOracle 𝔽q β' cfg hrate β data w then h.choose
    else ⟨fun _ _ => 0, fun _ => none⟩

omit [SampleableType L] in
private theorem decodeMultiOracle_eq_of_close (hbasis : ∀ j : Fin d, β j = β' j)
    (hProfile : cfg.hasOpeningProfile = true)
    {data : (multiOracleBundle L cfg).Data} {w : LiftedWitness L cfg}
    (hw : CloseToMultiOracle 𝔽q β' cfg hrate β data w) :
    decodeMultiOracle 𝔽q β' cfg hrate β data = w := by
  classical
  have hex : ∃ w', CloseToMultiOracle 𝔽q β' cfg hrate β data w' := ⟨w, hw⟩
  simp only [decodeMultiOracle, hex, ↓reduceDIte]
  exact closeToMultiOracle_unique 𝔽q β' cfg hrate β hbasis hProfile hex.choose_spec hw

omit [DecidableEq L] [NeZero cfg.logDimension] [NeZero cfg.logInvRate] in
/-- Horner batching collision bound: if `relations.length ≤ cap` and some relation fails on `w`,
then the Horner-batched claim matches `relationSum w.message (combineRelations relations μ)` with
probability at most `(cap - 1) / |L|`. -/
private theorem prob_hornerCollision_le {cap : ℕ} (relations : List (LiftedRelation L cfg))
    (hlen : relations.length ≤ cap) (w : LiftedWitness L cfg)
    (hfail : ¬ ∀ r ∈ relations, r.holds w) :
    Pr{let μ ← $ᵗ L}[(combineRelations relations μ).claim =
        relationSum w.message (combineRelations relations μ)] ≤
      ((cap - 1 : ℕ) : ℝ≥0∞) / Fintype.card L := by
  let v : Fin relations.length → L :=
    fun j => (relations.get j).claim - relationSum w.message (relations.get j)
  have hv : v ≠ 0 := by
    intro h0
    apply hfail
    intro r hr
    obtain ⟨j, rfl⟩ := List.mem_iff_get.mp hr
    have hj := congrFun h0 j
    exact sub_eq_zero.mp hj
  have heq : ∀ μ : L,
      (combineRelations relations μ).claim = relationSum w.message (combineRelations relations μ) ↔
        powerBatchGenerator L relations.length μ ⬝ᵥ v = 0 := fun μ => by
    rw [combineRelations_claim_eq_powerBatchGenerator, dotProduct]
    have hsum : relationSum w.message (combineRelations relations μ) =
        ∑ j : Fin relations.length,
          powerBatchGenerator L relations.length μ j * relationSum w.message (relations.get j) := by
      rw [relationSum_combineRelations]
      rfl
    rw [hsum, ← sub_eq_zero, ← Finset.sum_sub_distrib, dotProduct]
    simp_rw [v, ← mul_sub]
  refine (prEvent_mono ($ᵗ L) _ _ fun μ h => (heq μ).mp h).trans ?_
  refine (prob_dotProduct_powerBatchGenerator_eq_zero_le v hv).trans ?_
  gcongr

omit [DecidableEq L] in
/-- Degree-1 root bound for the 1-bit linear mask interpolation `(1 - γ) * a + γ * b = 0`:
when `a ≠ 0 ∨ b ≠ 0`, a uniform challenge `γ ← $ᵗ L` makes the linear form vanish with
probability at most `1 / |L|`. -/
private theorem prob_affineZero_le (a b : L) (hne : a ≠ 0 ∨ b ≠ 0) :
    Pr{let γ ← $ᵗ L}[(1 - γ) * a + γ * b = 0] ≤ (1 : ℝ≥0∞) / Fintype.card L := by
  classical
  by_cases hba : b - a = 0
  · have ha : a ≠ 0 := by
      rcases hne with ha | hb
      · exact ha
      · intro h0; rw [h0, sub_zero] at hba; exact hb hba
    have hnever : ∀ γ : L, ¬ ((1 - γ) * a + γ * b = 0) := fun γ h => by
      have hlin : (1 - γ) * a + γ * b = a + γ * (b - a) := by ring
      rw [hlin, hba, mul_zero, add_zero] at h
      exact ha h
    exact (prEvent_eq_zero_of_forall_not ($ᵗ L) _ hnever).trans_le bot_le
  · let r0 : L := -a / (b - a)
    have hsub : ∀ γ : L, (1 - γ) * a + γ * b = 0 → γ = r0 := fun γ h => by
      have hlin : (1 - γ) * a + γ * b = a + γ * (b - a) := by ring
      rw [hlin] at h
      have hmul : γ * (b - a) = -a := eq_neg_of_add_eq_zero_right h
      exact eq_div_of_mul_eq hba hmul
    refine (prEvent_mono ($ᵗ L) _ (fun γ => γ = r0) hsub).trans ?_
    rw [SampleableType.prEvent_uniformSample]
    have hcard : (Finset.univ.filter fun γ : L => γ = r0).card = 1 := by
      rw [Finset.filter_eq' Finset.univ r0]
      simp
    rw [hcard]
    simp

/-- Round-by-round knowledge soundness of `unmaskedHeadScript` into `scheduledKnowledgeRel`. -/
theorem unmaskedHead_rbrKnowledgeSoundness (hbasis : ∀ j : Fin d, β j = β' j)
    (hProfile : cfg.hasOpeningProfile = true) (hUnmasked : cfg.isMasked = false) (cap : ℕ) :
    (oracleVerifier (unmaskedHeadScript β cfg)).rbrKnowledgeSoundness
      (liftedKnowledgeRel 𝔽q β' cfg hrate β cap)
      (scheduledKnowledgeRel 𝔽q β' cfg.suffixSchedule hrate β)
      (headKnowledgeError L cfg cap false) := by
  refine RBRKnowledgeCert.oracleVerifier_rbrKnowledgeSoundnessUsing _ _ _ _ _ fun x => ?_
  obtain ⟨relations, data⟩ := x
  let stateCh (μ : L) (t : Input L 1 cfg.totalSuffixRounds) : Prop :=
    ((((combineRelations relations μ).claim,
        combinedMultiplierSeq cfg (combineRelations relations μ)),
      virtualInterleavedWord (iteratedQuotient β) cfg none data), t) ∈
      scheduledKnowledgeRel 𝔽q β' cfg.suffixSchedule hrate β
  refine .ofTree <| .oracleChallenge (fun _ => Input L 1 cfg.totalSuffixRounds) stateCh
    (fun _ _ => decodeMultiOracle 𝔽q β' cfg hrate β data) ?_ fun μ => .done id ?_
  · change Pr{let μ ← $ᵗ L}[∃ t,
      ((relations, data), decodeMultiOracle 𝔽q β' cfg hrate β data) ∉
          liftedKnowledgeRel 𝔽q β' cfg hrate β cap ∧
        stateCh μ t] ≤ ((cap - 1 : ℕ) : ℝ≥0∞) / Fintype.card L
    by_cases hlen : relations.length ≤ cap
    · by_cases hex : ∃ w, CloseToMultiOracle 𝔽q β' cfg hrate β data w
      · obtain ⟨w, hw⟩ := hex
        have hdec : decodeMultiOracle 𝔽q β' cfg hrate β data = w :=
          decodeMultiOracle_eq_of_close 𝔽q β' cfg hrate β hbasis hProfile hw
        by_cases hall : ∀ r ∈ relations, r.holds w
        · refine (prEvent_eq_zero_of_forall_not ($ᵗ L) _ fun μ ⟨_, hnot, _⟩ => ?_).trans_le bot_le
          apply hnot; intro _; rw [hdec]; exact ⟨hall, hw⟩
        · refine (prEvent_mono ($ᵗ L) _
            (fun μ => (combineRelations relations μ).claim =
              relationSum w.message (combineRelations relations μ)) fun μ ⟨t, _, hst⟩ => ?_).trans
            (prob_hornerCollision_le cfg relations hlen w hall)
          obtain ⟨hclaim, hclose⟩ := hst
          obtain ⟨w', hw', ht_eq⟩ := exists_witness_of_closeToInterleaved_unmasked 𝔽q β' cfg hrate β
            hbasis hProfile hUnmasked hclose
          have hweq : w' = w := closeToMultiOracle_unique 𝔽q β' cfg hrate β hbasis hProfile hw' hw
          subst hweq
          rw [ht_eq, tableInnerProduct_combinedMultiplier_eq_relationSum cfg hProfile w' none]
            at hclaim
          exact hclaim
      · refine (prEvent_eq_zero_of_forall_not ($ᵗ L) _ fun μ ⟨t, _, hst⟩ => ?_).trans_le bot_le
        obtain ⟨w, hw, _⟩ := exists_witness_of_closeToInterleaved_unmasked 𝔽q β' cfg hrate β
          hbasis hProfile hUnmasked hst.2
        exact hex ⟨w, hw⟩
    · refine (prEvent_eq_zero_of_forall_not ($ᵗ L) _ fun μ ⟨_, hnot, _⟩ => ?_).trans_le bot_le
      apply hnot; intro hle; exact absurd hle hlen
  · intro t ht
    exact ((oracleVerifier_validAcceptance_iff _ _ _ _ _).mp ht).2

/-- Round-by-round knowledge soundness of `maskedHeadScript` into `scheduledKnowledgeRel`. -/
theorem maskedHead_rbrKnowledgeSoundness (hbasis : ∀ j : Fin d, β j = β' j)
    (hProfile : cfg.hasOpeningProfile = true) (hMasked : cfg.isMasked = true) (cap : ℕ) :
    (oracleVerifier (maskedHeadScript β cfg)).rbrKnowledgeSoundness
      (liftedKnowledgeRel 𝔽q β' cfg hrate β cap)
      (scheduledKnowledgeRel 𝔽q β' cfg.suffixSchedule hrate β)
      (headKnowledgeError L cfg cap true) := by
  refine RBRKnowledgeCert.oracleVerifier_rbrKnowledgeSoundnessUsing _ _ _ _ _ fun x => ?_
  obtain ⟨relations, data⟩ := x
  let stateMu (μ : L) (w : LiftedWitness L cfg) : Prop :=
    relations.length ≤ cap →
      (combineRelations relations μ).claim =
        relationSum w.message (combineRelations relations μ) ∧
      CloseToMultiOracle 𝔽q β' cfg hrate β data w
  let stateMsg (μ maskClaim : L) (w : LiftedWitness L cfg) : Prop :=
    relations.length ≤ cap →
      (combineRelations relations μ).claim =
        relationSum w.message (combineRelations relations μ) ∧
      maskClaim = relationSum w.maskOrMessage (combineRelations relations μ) ∧
      CloseToMultiOracle 𝔽q β' cfg hrate β data w
  let stateGamma (μ maskClaim γ : L) (t : Input L 1 cfg.totalSuffixRounds) : Prop :=
    ((((1 - γ) * (combineRelations relations μ).claim + γ * maskClaim,
        combinedMultiplierSeq cfg (combineRelations relations μ)),
      virtualInterleavedWord (iteratedQuotient β) cfg (some γ) data), t) ∈
      scheduledKnowledgeRel 𝔽q β' cfg.suffixSchedule hrate β
  refine .ofTree <| .oracleChallenge (fun _ => LiftedWitness L cfg) stateMu (fun _ w => w) ?_
    fun μ => .message (fun _ => LiftedWitness L cfg) (stateMsg μ) (fun _ w => w) ?_
      fun maskClaim => .oracleChallenge (fun _ => Input L 1 cfg.totalSuffixRounds)
        (stateGamma μ maskClaim) (fun _ _ => decodeMultiOracle 𝔽q β' cfg hrate β data) ?_
        fun γ => .done id ?_
  · change Pr{let μ ← $ᵗ L}[∃ w,
      ((relations, data), w) ∉ liftedKnowledgeRel 𝔽q β' cfg hrate β cap ∧ stateMu μ w] ≤
      ((cap - 1 : ℕ) : ℝ≥0∞) / Fintype.card L
    by_cases hlen : relations.length ≤ cap
    · refine (prEvent_mono ($ᵗ L) _ (fun μ => ∃ w, CloseToMultiOracle 𝔽q β' cfg hrate β data w ∧
          (((relations, data), w) ∉ liftedKnowledgeRel 𝔽q β' cfg hrate β cap ∧ stateMu μ w))
        fun μ ⟨w, hnot, hst⟩ => ⟨w, (hst hlen).2, hnot, hst⟩).trans
        (prEvent_exists_and_le_of_subsingleton ($ᵗ L)
          (CloseToMultiOracle 𝔽q β' cfg hrate β data) _
          (ε := ((cap - 1 : ℕ) : ℝ≥0∞) / Fintype.card L) (fun w hw => ?_)
          fun _ h₁ _ h₂ => closeToMultiOracle_unique 𝔽q β' cfg hrate β hbasis hProfile h₁ h₂)
      by_cases hall : ∀ r ∈ relations, r.holds w
      · refine (prEvent_eq_zero_of_forall_not ($ᵗ L) _ fun μ ⟨hnot, _⟩ => ?_).trans_le bot_le
        exact hnot fun _ => ⟨hall, hw⟩
      · exact (prEvent_mono ($ᵗ L) _ _ fun μ ⟨_, hst⟩ => (hst hlen).1).trans
          (prob_hornerCollision_le cfg relations hlen w hall)
    · refine (prEvent_eq_zero_of_forall_not ($ᵗ L) _ fun μ ⟨w, hnot, _⟩ => ?_).trans_le bot_le
      exact hnot fun hle => absurd hle hlen
  · intro maskClaim w hst hle
    exact ⟨(hst hle).1, (hst hle).2.2⟩
  · change Pr{let γ ← $ᵗ L}[∃ t,
      ¬ stateMsg μ maskClaim (decodeMultiOracle 𝔽q β' cfg hrate β data) ∧
        stateGamma μ maskClaim γ t] ≤
      1 / Fintype.card L + 2 ^ cfg.logDomain / Fintype.card L
    by_cases hlen : relations.length ≤ cap
    · refine (prEvent_le_prEvent_add_prEvent_of_imp ($ᵗ L)
        (q := MaskStepBadEvent 𝔽q β' cfg hrate β data)
        (r := fun γ => ¬ MaskStepBadEvent 𝔽q β' cfg hrate β data γ ∧
          ∃ t, ¬ stateMsg μ maskClaim (decodeMultiOracle 𝔽q β' cfg hrate β data) ∧
            stateGamma μ maskClaim γ t)
        fun γ h hr => by_contra fun hq => hr ⟨hq, h⟩).trans ?_
      have hnonbad : Pr{let γ ← $ᵗ L}[¬ MaskStepBadEvent 𝔽q β' cfg hrate β data γ ∧
          ∃ t, ¬ stateMsg μ maskClaim (decodeMultiOracle 𝔽q β' cfg hrate β data) ∧
            stateGamma μ maskClaim γ t] ≤ 1 / Fintype.card L := by
        by_cases hpair : HasCloseInterleavedCodeword 𝔽q β' (pairedSchedule cfg)
            (pairedSchedule_rate cfg hrate) 0 (Nat.zero_le _) ![]
            (virtualMaskedPairWord (iteratedQuotient β) cfg data)
        · obtain ⟨w, hw⟩ := exists_witness_of_hasClose_masked 𝔽q β' cfg hrate β hbasis hProfile
            hMasked hpair
          have hdec : decodeMultiOracle 𝔽q β' cfg hrate β data = w :=
            decodeMultiOracle_eq_of_close 𝔽q β' cfg hrate β hbasis hProfile hw
          let rel := combineRelations relations μ
          let a := rel.claim - relationSum w.message rel
          let b := maskClaim - relationSum w.maskOrMessage rel
          by_cases hab : a = 0 ∧ b = 0
          · refine (prEvent_eq_zero_of_forall_not ($ᵗ L) _ fun γ ⟨_, _, hnot, _⟩ => ?_).trans_le
              bot_le
            apply hnot; intro _; rw [hdec]
            exact ⟨sub_eq_zero.mp hab.1, sub_eq_zero.mp hab.2, hw⟩
          · have hne : a ≠ 0 ∨ b ≠ 0 := by tauto
            refine (prEvent_mono ($ᵗ L) _ (fun γ => (1 - γ) * a + γ * b = 0) fun γ ⟨_, t, _, hst⟩ =>
              ?_).trans (prob_affineZero_le a b hne)
            obtain ⟨hclaim, hclose_t⟩ := hst
            have hclose_w := closeToInterleaved_of_closeToMultiOracle_masked 𝔽q β' cfg hrate β
              hProfile hMasked hw γ
            have ht_eq := closeToInterleaved_unique 𝔽q β' cfg.suffixSchedule hrate β hbasis
              hclose_t hclose_w
            rw [ht_eq, tableInnerProduct_combinedMultiplier_eq_relationSum cfg hProfile w (some γ)]
              at hclaim
            dsimp only [a, b, rel]
            linear_combination hclaim
        · refine (prEvent_eq_zero_of_forall_not ($ᵗ L) _ fun γ ⟨hnm, t, _, hst⟩ => ?_).trans_le
            bot_le
          apply hnm
          refine ⟨hpair, ?_⟩
          refine ⟨fun u y => encode β (laneSlice cfg.suffixSchedule t (u.cast (by simp))) y.val,
            fun u => by
              dsimp only
              rw [encode_eq_polyToOracleFunc 𝔽q hbasis hrate]
              exact (polynomialCodeword 𝔽q β' (h_ℓ_add_R_rate := hrate) 0 _).property, ?_⟩
          have hcard := (udrAgreementThreshold_le_card_iff 𝔽q β' cfg.suffixSchedule hrate
            (fun y : sDomain 𝔽q β' hrate 0 =>
              virtualInterleavedWord (iteratedQuotient β) cfg (some γ) data y.val)
            (fun y : sDomain 𝔽q β' hrate 0 =>
              encodeInterleaved β cfg.suffixSchedule t y.val)).mpr hst.2
          refine hcard.trans (Finset.card_le_card fun y hy => ?_)
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
          rw [mem_familyAgreementSet]
          intro u
          have hu := congrFun hy (u.cast (by simp))
          rw [encodeInterleaved_eq_encode_laneSlice] at hu
          exact hu.symm
      exact (add_comm _ _).trans_le (add_le_add hnonbad (prob_maskStepBadEvent_le 𝔽q β' cfg hrate β
        data))
    · refine (prEvent_eq_zero_of_forall_not ($ᵗ L) _ fun γ ⟨_, hnot, _⟩ => ?_).trans_le bot_le
      exact hnot fun hle => absurd hle hlen
  · intro t ht
    exact ((oracleVerifier_validAcceptance_iff _ _ _ _ _).mp ht).2

/-- Round-by-round knowledge soundness of `liftedHeadScript` into `scheduledKnowledgeRel`. -/
theorem liftedHead_rbrKnowledgeSoundness (hbasis : ∀ j : Fin d, β j = β' j)
    (hProfile : cfg.hasOpeningProfile = true) (cap : ℕ) :
    (oracleVerifier (liftedHeadScript β cfg)).rbrKnowledgeSoundness
      (liftedKnowledgeRel 𝔽q β' cfg hrate β cap)
      (scheduledKnowledgeRel 𝔽q β' cfg.suffixSchedule hrate β)
      (headKnowledgeError L cfg cap cfg.isMasked) := by
  have haux : ∀ (masked : Bool), cfg.isMasked = masked →
      (oracleVerifier (liftedHeadScriptAux β cfg masked)).rbrKnowledgeSoundness
        (liftedKnowledgeRel 𝔽q β' cfg hrate β cap)
        (scheduledKnowledgeRel 𝔽q β' cfg.suffixSchedule hrate β)
        (headKnowledgeError L cfg cap masked)
    | false, hm => unmaskedHead_rbrKnowledgeSoundness 𝔽q β' cfg hrate β hbasis hProfile hm cap
    | true, hm => maskedHead_rbrKnowledgeSoundness 𝔽q β' cfg hrate β hbasis hProfile hm cap
  exact haux cfg.isMasked rfl

/-! ### Headline soundness theorems of `liftedMultiOpeningProtocol` -/

/-- **Round-by-round knowledge soundness of generic lifted multi-opening**, composed directly from
`liftedHead_rbrKnowledgeSoundness` and `scheduledBasefold_rbrKnowledgeSoundness` via
`rbrKnowledgeSoundnessUsing_bind`. -/
theorem liftedMultiOpening_rbrKnowledgeSoundness (hbasis : ∀ j : Fin d, β j = β' j)
    (hProfile : cfg.hasOpeningProfile = true)
    (hwidths : ∀ b < cfg.suffixSchedule.numBlocks, 0 < cfg.suffixSchedule.blockWidth b) (cap : ℕ) :
    (liftedMultiOpeningVerifier β cfg).rbrKnowledgeSoundness
      (liftedKnowledgeRel 𝔽q β' cfg hrate β cap) Set.univ.unitRelation
      (liftedMultiOpeningKnowledgeError L cfg cap) := by
  rw [liftedMultiOpeningVerifier, liftedMultiOpeningProtocol_eq_bind,
    Choreo.rbrKnowledgeSoundness_iff_uniformDraw, uniformDraw_append]
  exact rbrKnowledgeSoundnessUsing_bind (liftedHeadScript β cfg)
    (scheduledBasefold β cfg.suffixSchedule)
    (liftedHead_rbrKnowledgeSoundness 𝔽q β' cfg hrate β hbasis hProfile cap)
    (scheduledBasefold_rbrKnowledgeSoundness 𝔽q β' cfg.suffixSchedule hrate β hbasis hwidths)

/-- **Round-by-round soundness of generic lifted multi-opening**, derived directly from
`liftedMultiOpening_rbrKnowledgeSoundness`. -/
theorem liftedMultiOpening_rbrSoundness (hbasis : ∀ j : Fin d, β j = β' j)
    (hProfile : cfg.hasOpeningProfile = true)
    (hwidths : ∀ b < cfg.suffixSchedule.numBlocks, 0 < cfg.suffixSchedule.blockWidth b) (cap : ℕ) :
    (liftedMultiOpeningVerifier β cfg).rbrSoundness
      (liftedLanguage 𝔽q β' cfg hrate β cap) Set.univ
      (liftedMultiOpeningKnowledgeError L cfg cap) :=
  OracleVerifier.rbrSoundnessUsing_of_rbrKnowledgeSoundnessUsing_unitOutput
    (V := liftedMultiOpeningVerifier β cfg)
    (draw := challengeQueryImpl oracleRoles (liftedMultiOpeningProtocolSpec L cfg))
    (inputRelation := liftedKnowledgeRel 𝔽q β' cfg hrate β cap)
    (outputLanguage := Set.univ)
    (ε := liftedMultiOpeningKnowledgeError L cfg cap)
    (liftedMultiOpening_rbrKnowledgeSoundness 𝔽q β' cfg hrate β hbasis hProfile hwidths cap)

/-- **Non-adaptive knowledge soundness of generic lifted multi-opening** with explicit total error
`liftedMultiOpeningTotalError L cfg cap`. -/
theorem liftedMultiOpening_nonAdaptiveKnowledgeSoundness (hbasis : ∀ j : Fin d, β j = β' j)
    (hProfile : cfg.hasOpeningProfile = true)
    (hwidths : ∀ b < cfg.suffixSchedule.numBlocks, 0 < cfg.suffixSchedule.blockWidth b) (cap : ℕ)
    (ProverOut : OracleTranscript (liftedMultiOpeningProtocolSpec L cfg) → Type) :
    (liftedMultiOpeningVerifier β cfg).nonAdaptiveKnowledgeSoundness (ProverOut := ProverOut)
      (liftedKnowledgeRel 𝔽q β' cfg hrate β cap) Set.univ.unitRelation
      Extractor.OutputDecoder.unit
      (liftedMultiOpeningTotalError L cfg cap) :=
  OracleVerifier.nonAdaptiveKnowledgeSoundness_of_rbrKnowledgeSoundness_le
    (liftedMultiOpening_rbrKnowledgeSoundness 𝔽q β' cfg hrate β hbasis hProfile hwidths cap)
    Extractor.OutputDecoder.unit
    (sum_challengeNodesOn_liftedMultiOpeningKnowledgeError_le cfg cap)

/-- **Non-adaptive soundness of generic lifted multi-opening** with explicit total error
`liftedMultiOpeningTotalError L cfg cap`. -/
theorem liftedMultiOpening_nonAdaptiveSoundness (hbasis : ∀ j : Fin d, β j = β' j)
    (hProfile : cfg.hasOpeningProfile = true)
    (hwidths : ∀ b < cfg.suffixSchedule.numBlocks, 0 < cfg.suffixSchedule.blockWidth b) (cap : ℕ) :
    (liftedMultiOpeningVerifier β cfg).nonAdaptiveSoundness
      (liftedLanguage 𝔽q β' cfg hrate β cap) Set.univ
      (liftedMultiOpeningTotalError L cfg cap) :=
  OracleVerifier.nonAdaptiveSoundnessWithOracle_mono
    (OracleVerifier.nonAdaptiveSoundness_of_rbrSoundnessUsing
      (liftedMultiOpening_rbrSoundness 𝔽q β' cfg hrate β hbasis hProfile hwidths cap))
    (iSup_le (sum_challengeNodesOn_liftedMultiOpeningKnowledgeError_le cfg cap))

end Soundness

end

end Binius.BinaryBasefold.LiftedMultiOpening
