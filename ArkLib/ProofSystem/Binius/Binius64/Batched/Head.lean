/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen
-/
module

public import ArkLib.ProofSystem.Binius.Binius64.Batched.Proofs.Schedule
public import ArkLib.ProofSystem.Binius.Binius64.Opening.Proofs.KnowledgeTree
public import ArkLib.ProofSystem.Binius.Binius64.Batched.Proofs.ProximityRelation
public import ArkLib.ProofSystem.Binius.Binius64.Batched.Proofs.MaskSoundness
public import ArkLib.ProofSystem.Binius.Binius64.Batched.Proofs.RelationBatchingSoundness
import ArkLib.ProofSystem.Binius.Binius64.Batched.BatchEncoding

/-!
# Batched prefix in the shared folding schedule

The batched suffix starts after the optional mask challenge. For FRI, prepend that challenge
to its observed field challenges. A dummy round message tracks the shared schedule only; it
is not part of the batched transcript and does not enter the sumcheck state.

## Main definitions

* `foldingPrefix`
* `combinedClaimGood`
* `suffixClaimHolds`
* `suffixClaimGood`

## Main statements

* `preQuerySchedule_masked`
* `foldingPrefix_push`
* `reachable_foldingPrefix`
* `suffixClaimGood_unmasked_iff`
* `prob_combinedClaimGood_of_invalid`

## References

* [Diamond, B. E., and Posen, J., *Polylogarithmic Proofs for Multilinears over
  Binary Towers*][DP24]

Parts of this file were produced with Codex, Antigravity, and Claude.
-/

@[expose] public section

section

namespace Binius.Binius64.Batched

open Binius.Binius64.Opening (Move Payload SuffixPrefix)
open AdditiveFri.Batch (Config)

/-- The shared schedule's first two moves are absent from the masked suffix. -/
theorem preQuerySchedule_masked (config : Config) (hm : isMasked config = true) :
    Opening.preQuerySchedule config.toFri =
      .polynomial :: .fieldChallenge :: preQuerySuffixSchedule config := by
  have h := masked_schedule config hm
  rw [Opening.schedule_eq_preQuerySchedule, suffixSchedule_eq_preQuerySuffixSchedule] at h
  exact List.append_cancel_right h

/-- Restore the mask challenge for FRI's schedule, without changing the committed words. -/
def foldingPrefix {F : Type} [Zero F] (gamma : Option F) (p : SuffixPrefix F) : SuffixPrefix F :=
  ⟨gamma.toArray.map (fun _ => ⟨0, 0⟩) ++ p.rounds, gamma.toArray ++ p.challenges, p.words⟩

/-- The FRI schedule embedding commutes with every actual suffix move. -/
theorem foldingPrefix_push {F : Type} [Zero F] (gamma : Option F) (p : SuffixPrefix F)
    (move : Move) (x : Payload F move) :
    foldingPrefix gamma (p.push move x) = (foldingPrefix gamma p).push move x := by
  cases move <;> simp only [foldingPrefix, SuffixPrefix.push] <;> congr 1 <;>
    apply Array.append_push

/-- A reachable batched prefix gives a reachable shared FRI prefix. -/
theorem reachable_foldingPrefix {F : Type} [Zero F] (config : Config) (gamma : Option F)
    (hMask : gamma.isSome = isMasked config) {rest : List Move} {p : SuffixPrefix F}
    (h : SuffixPrefix.ReachableFrom F (preQuerySuffixSchedule config) rest p) :
    SuffixPrefix.Reachable F config.toFri rest (foldingPrefix gamma p) := by
  induction h with
  | root =>
    cases gamma with
    | none =>
      have hm : isMasked config = false := hMask.symm
      simpa [foldingPrefix, preQuerySuffixSchedule, hm] using
        (SuffixPrefix.Reachable.root (F := F) (config := config.toFri))
    | some gamma =>
      have hm : isMasked config = true := hMask.symm
      have hroot : SuffixPrefix.Reachable F config.toFri
          (.polynomial :: .fieldChallenge :: preQuerySuffixSchedule config) (.empty F) := by
        rw [← preQuerySchedule_masked config hm]
        exact .root
      have h1 := SuffixPrefix.ReachableFrom.step hroot (show Payload F .polynomial from ⟨0, 0⟩)
      have h2 := SuffixPrefix.ReachableFrom.step h1 (show Payload F .fieldChallenge from gamma)
      simpa [foldingPrefix, SuffixPrefix.empty, SuffixPrefix.push] using h2
  | @step p move rest hp value ih =>
    rw [foldingPrefix_push]
    exact .step ih value

end Binius.Binius64.Batched

end

/-! ### Soundness of the Binius64 batching and mask challenges

Each transition uses the same compatible witness determined by the original input oracles.
Relation batching acts on the fixed original claims. The mask check acts on the combined
claim and a mask claim that has already been sent before the mask challenge.
-/

section

namespace Binius.Binius64.Batched

open AdditiveFri.Batch (Config)
open Batched OracleComp OracleSpec
open scoped BigOperators ENNReal

/-- The combined claim holds for a compatible witness of the original input words. -/
def combinedClaimGood (config : Config) [NeZero config.toFri.logInvRate]
    (hDomain : config.toFri.logLength < 128)
    (input : InputWords Ghash config) (relation : LiteralRelation Ghash config) : Prop :=
  ∃ witness, oracleCompatible config hDomain input witness ∧ relation.holds witness

/-- The effective verifier target is the product sum for the witness after the optional
mask fold, and the multiplier is the one in the actual verifier statement. -/
def suffixClaimHolds {config : Config} (stmt : SuffixStatement Ghash config)
    (witness : RoundWitness Ghash config) : Prop :=
  let prepared := prepareRoundOracles witness stmt.relation
  let gamma := stmt.mask.map Prod.snd
  openingTarget stmt.relation.claim gamma (stmt.mask.map Prod.fst) =
    some (∑ b, witnessTable config prepared gamma b *
      multiplierTable config (combinedTransparents stmt.relation) b)

/-- The public suffix statement has the right initial target for a compatible witness. -/
def suffixClaimGood (config : Config) [NeZero config.toFri.logInvRate]
    (hDomain : config.toFri.logLength < 128)
    (input : InputWords Ghash config) (stmt : SuffixStatement Ghash config) : Prop :=
  ∃ witness, oracleCompatible config hDomain input witness ∧ suffixClaimHolds stmt witness

/-- With no mask challenge, the suffix starts with the exact combined claim. -/
theorem suffixClaimGood_unmasked_iff (config : Config) [NeZero config.toFri.logInvRate]
    (hDomain : config.toFri.logLength < 128) (hProfile : hasOpeningProfile config = true)
    (input : InputWords Ghash config) (relation : LiteralRelation Ghash config) :
    suffixClaimGood config hDomain input ⟨relation, none⟩ ↔
      combinedClaimGood config hDomain input relation := by
  apply exists_congr
  intro witness
  apply and_congr_right
  intro hCompatible
  obtain ⟨_, hEncode, _⟩ :=
    (oracleCompatible_iff_encode config hDomain input witness relation).mp hCompatible
  let prepared := prepareRoundOracles witness relation
  have hShape : inputsMatch config prepared = true := (encode_conditions config _ hEncode).2
  unfold suffixClaimHolds
  change openingTarget relation.claim none none =
    some (∑ b, witnessTable config prepared none b *
      multiplierTable config (combinedTransparents relation) b) ↔ relation.holds witness
  rw [← prepareRoundOracles_transparents witness relation,
    openingTarget_none_eq_witnessSum_iff config prepared relation.claim hProfile hShape,
    honestClaim_prepareRoundOracles]
  rfl

/-- An invalid input cannot become a true combined claim except at a root of the
batching discrepancy. The witness is selected from the input before the draw. -/
theorem prob_combinedClaimGood_of_invalid (sample : SampleableType Ghash) (config : Config)
    [NeZero config.toFri.logInvRate] (hDomain : config.toFri.logLength < 128)
    (claim : Claim config)
    (hInvalid : ¬ ∃ witness, (claim, witness) ∈ proximityRelation config hDomain) :
    Pr{let μ ← @uniformSample Ghash sample}[
      combinedClaimGood config hDomain claim.2 (combineRelations claim.1 μ)] ≤
      ((claim.1.length - 1 : ℕ) : ℝ≥0∞) / Fintype.card Ghash := by
  let : SampleableType Ghash := sample
  refine prob_relation_batch_exists_collision_le id
    (oracleCompatible config hDomain claim.2) claim.1
    (fun _ _ => oracleCompatible_witness_unique config hDomain) ?_
  intro witness hCompatible
  by_contra hFalse
  push Not at hFalse
  exact hInvalid ⟨witness, hFalse, hCompatible⟩

/-- A false combined claim can give the right suffix target at at most one mask challenge.
The arbitrary mask claim is fixed before that draw. -/
theorem prob_suffixClaimGood_of_invalid (sample : SampleableType Ghash) (config : Config)
    [NeZero config.toFri.logInvRate] (hDomain : config.toFri.logLength < 128)
    (hProfile : hasOpeningProfile config = true) (input : InputWords Ghash config)
    (relation : LiteralRelation Ghash config) (maskClaim : Ghash)
    (hInvalid : ¬ combinedClaimGood config hDomain input relation) :
    Pr{let gamma ← @uniformSample Ghash sample}[
      suffixClaimGood config hDomain input ⟨relation, some (maskClaim, gamma)⟩] ≤
      1 / (Fintype.card Ghash : ℝ≥0∞) := by
  let : SampleableType Ghash := sample
  cases hSelected : compatibleWitness config hDomain input with
  | none =>
    have hNone := (compatibleWitness_eq_none_iff config hDomain input).mp hSelected
    rw [prEvent_eq_zero_of_forall_not]
    · exact zero_le
    · rintro gamma ⟨witness, hCompatible, _⟩
      exact hNone ⟨witness, hCompatible⟩
  | some witness =>
    have hCompatible := (compatibleWitness_eq_some_iff config hDomain input witness).mp hSelected
    refine (prEvent_mono _ _
      (fun gamma => suffixClaimHolds ⟨relation, some (maskClaim, gamma)⟩ witness) ?_).trans ?_
    · rintro gamma ⟨other, hOther, hClaim⟩
      simpa only [oracleCompatible_witness_unique config hDomain hOther hCompatible] using hClaim
    · obtain ⟨_, hEncode, _⟩ :=
        (oracleCompatible_iff_encode config hDomain input witness relation).mp hCompatible
      let prepared := prepareRoundOracles witness relation
      have hShape : inputsMatch config prepared = true := (encode_conditions config _ hEncode).2
      have hFalse : relation.claim ≠ honestClaim prepared := by
        intro hClaim
        exact hInvalid ⟨witness, hCompatible,
          hClaim.trans (honestClaim_prepareRoundOracles witness relation)⟩
      simpa only [suffixClaimHolds, Option.map_some, ← prepareRoundOracles_transparents
        witness relation] using
        prob_openingTarget_eq_witnessSum_le config prepared relation.claim maskClaim
          hProfile hShape hFalse

end Binius.Binius64.Batched

end
