/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen
-/
module

public import ArkLib.ProofSystem.Binius.Binius64.Opening.Proofs.FinalQuery
public import ArkLib.ProofSystem.Binius.Binius64.Opening.Proofs.FoldingTrace
public import ArkLib.ProofSystem.Binius.Binius64.Opening.Protocol
public import ArkLib.ProofSystem.Binius.Binius64.Domain
public import ArkLib.Interactive.Security.Implications.UnitWitness

/-!
# Round-by-round knowledge soundness of the Binius64 opening

Before each field challenge, knowledge means there has been a folding bad event or
there is an input-compatible witness that satisfies the current sumcheck state.
The final query challenge checks the actual committed oracle trace. The witness used
in that last backwards step is selected from the input oracle before the query draw.

## Main definitions

* `Binius.Binius64.Opening.openingRbrError`: per-challenge-node error function for the
  opening proof.

## Main statements

* `Binius.Binius64.Opening.rbrKnowledgeSoundness`: headline
  `OracleVerifier.rbrKnowledgeSoundness` for product-sum claims within the unique-decoding
  radius.
* `Binius.Binius64.Opening.nonAdaptiveKnowledgeSoundness`: non-adaptive straight-line
  knowledge soundness derived from `rbrKnowledgeSoundness`.

## References

* [Diamond, B. E., and Posen, J., *Polylogarithmic Proofs for Multilinears over
  Binary Towers*][DP24]

Parts of this file were produced with Codex, Antigravity, and Claude.
-/

@[expose] public section

section

namespace Binius.Binius64.Opening

open Interactive Interaction OracleComp OracleSpec Probability
open Encoding (oracleCompatible oracleCompatible_witness_unique)
open scoped Binius.Binius64 ENNReal NNReal BigOperators


private def prefixGood {config : AdditiveFri.Config} [NeZero config.logInvRate]
    (hValid : config.isValid = true) (hDomain : config.logLength < 128)
    (stmt : Opening.Statement Ghash config.challengeCount)
    (input : Word Ghash config.logInputLength)
    (p : SuffixPrefix Ghash) (w : SuffixWitness Ghash config) : Prop :=
  p.foldingBad hValid hDomain input ∨ oracleCompatible config input w ∧ p.sumcheckState stmt w

private theorem root_of_prefixGood {config : AdditiveFri.Config} [NeZero config.logInvRate]
    (hValid : config.isValid = true) (hDomain : config.logLength < 128)
    (stmt : Opening.Statement Ghash config.challengeCount)
    (input : Word Ghash config.logInputLength) (w : SuffixWitness Ghash config)
    (hGood : prefixGood hValid hDomain stmt input (.empty Ghash) w) :
    productClaimProximity config (stmt, input) w := by
  obtain hBad | ⟨hCompat, hScalar⟩ := hGood
  · exact (foldingBad_empty hValid hDomain input hBad).elim
  · exact ⟨by simpa [mul_comm] using (sumcheckState_empty_iff stmt w).mp hScalar, hCompat⟩

private theorem prob_prefixGood_field_le {config : AdditiveFri.Config} [NeZero config.logInvRate]
    (hValid : config.isValid = true) (hDomain : config.logLength < 128)
    (stmt : Opening.Statement Ghash config.challengeCount)
    (input : Word Ghash config.logInputLength)
    {rest : List Move} {p : SuffixPrefix Ghash}
    (hp : SuffixPrefix.Reachable Ghash config (.fieldChallenge :: rest) p) :
    Pr{let c ← $ᵗ Ghash}[∃ w, ¬ prefixGood hValid hDomain stmt input p w ∧
      prefixGood hValid hDomain stmt input (p.push .fieldChallenge c) w] ≤
      openingFieldError config := by
  apply hp.prob_opening_field_transition_le sampleableGhash hValid hDomain stmt input
    (oracleCompatible config input)
  intro a b ha hb
  exact oracleCompatible_witness_unique config ha hb

private theorem polynomial_back_of_prefixGood {config : AdditiveFri.Config} [NeZero
  config.logInvRate]
    (hValid : config.isValid = true) (hDomain : config.logLength < 128)
    (stmt : Opening.Statement Ghash config.challengeCount)
    (input : Word Ghash config.logInputLength)
    {rest : List Move} {p : SuffixPrefix Ghash}
    (hp : SuffixPrefix.Reachable Ghash config (.polynomial :: rest) p)
    (msg : CompressedSumcheck.RoundMessage Ghash) (w : SuffixWitness Ghash config) :
    prefixGood hValid hDomain stmt input (p.push .polynomial msg) w →
      prefixGood hValid hDomain stmt input p w := by
  rintro (hBad | ⟨hCompatible, hScalar⟩)
  · exact Or.inl hBad
  · exact Or.inr ⟨hCompatible, hp.sumcheckState_polynomial_back stmt w msg hScalar⟩

private theorem word_back_of_prefixGood {config : AdditiveFri.Config} [NeZero config.logInvRate]
    (hValid : config.isValid = true) (hDomain : config.logLength < 128)
    (stmt : Opening.Statement Ghash config.challengeCount)
    (input : Word Ghash config.logInputLength)
    {rest : List Move} {p : SuffixPrefix Ghash} {n : ℕ}
    (hp : SuffixPrefix.Reachable Ghash config (.word n :: rest) p)
    (word : Word Ghash n) (w : SuffixWitness Ghash config) :
    prefixGood hValid hDomain stmt input (p.push (.word n) word) w →
      prefixGood hValid hDomain stmt input p w := by
  rintro (hBad | ⟨hCompatible, hScalar⟩)
  · exact Or.inl (hp.foldingBad_word_back hValid hDomain input word hBad)
  · exact Or.inr ⟨hCompatible, hScalar⟩

private theorem prob_finalQuery_of_prefixGood_le {config : AdditiveFri.Config} [NeZero
  config.logInvRate]
    (hValid : config.isValid = true) (hDomain : config.logLength < 128)
    (stmt : Opening.Statement Ghash config.challengeCount)
    (input : Word Ghash config.logInputLength)
    {p : SuffixPrefix Ghash} (hp : SuffixPrefix.Reachable Ghash config [] p) :
    Pr{let qs ← $ᵗ (QueryTuple config)}[
      ¬ prefixGood hValid hDomain stmt input p (queryWitness config input) ∧
        (p.verify gaoMateerTwiddle stmt input qs).isSome] ≤ config.queryError := by
  by_cases hGood : prefixGood hValid hDomain stmt input p (queryWitness config input)
  · exact (prEvent_eq_zero_of_forall_not _ _ (fun _ h => h.1 hGood)).le.trans zero_le
  · have hNoFold : ¬ p.foldingBad hValid hDomain input := fun h => hGood (Or.inl h)
    have hNoLane : ¬ laneBad hDomain input p.challenges := fun h => hNoFold (Or.inl h)
    refine (prEvent_mono _ _ _ fun _ h => h.2).trans ?_
    exact hp.prob_verify_le_of_no_foldingBad stmt input hValid hDomain hNoLane
      (hp.not_blockBadEvent_of_not_foldingBad hValid hDomain input hNoFold)
      (hp.terminalNoBad_of_not_foldingBad hValid hDomain input hNoFold)
      (fun h => hGood (Or.inr h))

/-- Opening errors indexed by the challenge nodes of the opening schedule. -/
noncomputable def openingRbrError (config : AdditiveFri.Config) :
    ChallengeNode oracleRoles (protocolSpec Ghash config) → ℝ≥0∞ :=
  suffixErrors Ghash (fun _ => openingFieldError config) config.queryError (schedule config)

/-- The Binius64 opening is round-by-round knowledge sound for product-sum claims
with an input oracle within the unique-decoding radius of the witness encoding. -/
theorem rbrKnowledgeSoundness (config : AdditiveFri.Config) [NeZero config.logInvRate]
    (hValid : config.IsValid) (hDomain : FitsGhash config.logLength) :
    (verifier config gaoMateerTwiddle).rbrKnowledgeSoundness
      (productClaimProximity config) (W := fun _ _ => Unit) (fun _ _ _ _ => True)
      (openingRbrError config) := by
  rw [OracleVerifier.rbrKnowledgeSoundness_iff_using, ← uniformDraw_eq_challengeQueryImpl]
  let rules (claim : Opening.Statement Ghash config.challengeCount ×
      Word Ghash config.logInputLength) : SuffixRules Ghash config
      (fun _ => openingFieldError config) config.queryError :=
    { good := fun _ => prefixGood hValid hDomain claim.1 claim.2
      accepts := fun p qs => (p.verify gaoMateerTwiddle claim.1 claim.2 qs).isSome
      extract := fun _ => queryWitness config claim.2
      polynomialBack := fun _ _ hp => polynomial_back_of_prefixGood hValid hDomain _ _ hp
      wordBack := fun _ _ _ hp => word_back_of_prefixGood hValid hDomain _ _ hp
      fieldBound := fun _ _ hp => prob_prefixGood_field_le hValid hDomain _ _ hp
      queryBound := fun _ hp => prob_finalQuery_of_prefixGood_le hValid hDomain _ _ hp }
  exact rbrKnowledgeSoundness_of_executableRules config gaoMateerTwiddle _ rules
    (fun claim w => root_of_prefixGood hValid hDomain claim.1 claim.2 w) (fun _ _ _ h => h)

end Binius.Binius64.Opening

end

/-! ### Straight-line knowledge soundness of the Binius64 product-sum opening
-/

section

namespace Binius.Binius64.Opening

open Interactive Interaction OracleSpec PFunctor FreeM Interaction.TwoParty.Lens
open scoped Binius.Binius64 ENNReal


/-- With fresh uniform challenges, the product-sum opening admits a non-adaptive straight-line
extractor for the proximity input relation. The bound is the sum of errors along a worst-case
protocol path. -/
theorem nonAdaptiveKnowledgeSoundness (config : AdditiveFri.Config) [NeZero config.logInvRate]
    (hValid : config.IsValid) (hDomain : FitsGhash config.logLength)
    {ProverOut : OracleTranscript (protocolSpec Ghash config) → Type} :
    (verifier config gaoMateerTwiddle).nonAdaptiveKnowledgeSoundness
      (.ofStateless (challengeQueryImpl oracleRoles (protocolSpec Ghash config)))
      {z | productClaimProximity config z.1 z.2}
      Set.univ (OracleVerifier.acceptanceDecoder (ProverOut := ProverOut))
      (⨆ path : Path (protocolSpec Ghash config), ∑ node ∈
        challengeNodesOn oracleRoles (protocolSpec Ghash config) path,
          openingRbrError config node) :=
  OracleVerifier.nonAdaptiveKnowledgeSoundness_of_rbrKnowledgeSoundness_trueUnit
    (rbrKnowledgeSoundness config hValid hDomain)

end Binius.Binius64.Opening

end
