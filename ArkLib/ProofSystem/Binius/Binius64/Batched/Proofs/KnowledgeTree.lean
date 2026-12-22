/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen
-/
module

public import ArkLib.ProofSystem.Binius.Binius64.Batched.Proofs.HeadCertificate
public import ArkLib.ProofSystem.Binius.Binius64.Batched.Proofs.QueryReachability
public import ArkLib.ProofSystem.Binius.Binius64.Domain

/-!
# Knowledge tree for the batched suffix

The shared certificate uses the actual schedule and carries the original round witness,
including the mask tables. Its last challenge samples the query tuple on the shared
Reed–Solomon domain. The terminal implication uses the original input-oracle readers.

## Main definitions

* `SuffixClaim`
* `SuffixRules`

## Main statements

* `suffix_rbrKnowledgeSoundness_of_executableRules`

## References

* [Diamond, B. E., and Posen, J., *Polylogarithmic Proofs for Multilinears over
  Binary Towers*][DP24]

Parts of this file were produced with Codex, Antigravity, and Claude.
-/

@[expose] public section

namespace Binius.Binius64.Batched

open AdditiveFri.Batch (Config)
open Batched Interactive Interaction
open OracleComp OracleSpec
open scoped ENNReal


/-- The claim handed to the suffix consists of the batched statement and the unchanged input
oracles. -/
abbrev SuffixClaim (config : Config) :=
  OracleVerifier.Output (SuffixStatement Ghash config) (inputOracle Ghash config)

/-- Local rules on the protocol suffix, with the original round witness as the state witness. -/
abbrev SuffixRules (config : Config) (fieldError : ℕ → ℝ≥0∞) (queryError : ℝ≥0∞) :=
  Opening.ScheduledSuffixRules Ghash config.toFri (preQuerySuffixSchedule config)
    (RoundWitness Ghash config) fieldError queryError

/-- Compile local rules into knowledge soundness of the actual batched suffix verifier. The
caller proves the root relation and that the local query predicate includes actual acceptance. -/
theorem suffix_rbrKnowledgeSoundness_of_executableRules (config : Config)
    [NeZero config.toFri.logInvRate] (hValid : config.toFri.isValid = true)
    (hDomain : config.toFri.logLength < 128)
    {fieldError : ℕ → ℝ≥0∞} {queryError : ℝ≥0∞}
    (rules : SuffixClaim config → SuffixRules config fieldError queryError)
    (hRoot : ∀ claim w,
      (rules claim).good (preQuerySuffixSchedule config) (.empty Ghash) w →
        suffixClaimProximity config hDomain claim w)
    (hAccept : ∀ claim p qs,
      (verifyPrefix config gaoMateerTwiddle claim.1 claim.2 p qs).isSome →
      (rules claim).accepts p qs) :
    (suffixVerifier config gaoMateerTwiddle).rbrKnowledgeSoundnessUsing
      (suffixClaimProximity config hDomain) (W := fun _ _ => Unit) (fun _ _ _ _ => True)
      (Opening.suffixDraw Ghash (suffixSchedule config))
      (Opening.suffixErrors Ghash fieldError queryError (suffixSchedule config)) := by
  apply Opening.rbrKnowledgeSoundness_of_equalSchedule
    (suffixSchedule_eq_preQuerySuffixSchedule config) (suffixVerifier config gaoMateerTwiddle)
    (not_query_in_preQuerySuffixSchedule config) (suffixClaimProximity config hDomain)
    rules hRoot
  intro claim tr hAccepts
  obtain ⟨_, hVerify, _⟩ := (OracleVerifier.validAcceptance_iff_verifyWith ..).mp hAccepts
  rw [suffix_verifyWith_eq_collected_queries config gaoMateerTwiddle claim.1 claim.2 tr hValid]
    at hVerify
  have hSuccess := congrArg Option.isSome hVerify
  rw [Option.isSome_map] at hSuccess
  exact hAccept claim _ _ hSuccess

end Binius.Binius64.Batched
