/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao, Chung Thai Nguyen, Yuxi Zheng, Michele Orrù
-/
module

public import ArkLib.OracleReduction.NARG.FiatShamir.Canonical.Completeness.SingleSalt
public import ArkLib.Security.PrivateCoins

/-!
# Completeness of canonical Fiat–Shamir

The unsalted and single-salt constructions support a stateful ambient oracle.
A fixed verifier-message function preserves perfect completeness. A shared lazy random oracle
preserves the interactive completeness bound. The single-salt construction samples its salt
privately and uniformly without changing the ambient state. Its private-coin oracle is the
last oracle slot of the compiled argument.

## Main results

* `fiatShamir_perfectCompleteness` and `fiatShamir_completeness_randomOracle` give the
  fixed-oracle and random-oracle results for unsalted reductions.
* `canonicalFiatShamir_perfectCompleteness` and `canonicalFiatShamir_completeness_randomOracle`
  give the corresponding results for single-salt reductions.
* `InteractiveProtocol.compileFiatShamir_perfectCompleteness` and
  `InteractiveProtocol.compileFiatShamir_completeness` cover typed single-salt arguments.
* `InteractiveProtocol.compileFiatShamirBytes_perfectCompleteness` and
  `InteractiveProtocol.compileFiatShamirBytes_completeness` cover serialized proofs.
-/

@[expose] public section

open OracleComp OracleSpec ProtocolSpec
open scoped NNReal ProbabilityTheory

/-- Statement-keyed Fiat–Shamir preserves perfect completeness for each fixed challenge table. -/
theorem fiatShamir_perfectCompleteness
    {n : ℕ} {pSpec : ProtocolSpec n} {ι : Type} {oSpec : OracleSpec ι}
    {StmtIn WitIn StmtOut WitOut : Type}
    [samples : ∀ i, SampleableType (pSpec.Challenge i)]
    {σ : Type} (init : ProbComp σ) (impl : QueryImpl oSpec (StateT σ ProbComp))
    (relIn : Set (StmtIn × WitIn)) (relOut : Set (StmtOut × WitOut))
    (R : Reduction oSpec StmtIn WitIn StmtOut WitOut pSpec)
    (hR : R.perfectCompleteness init impl relIn relOut)
    (f : QueryImpl (srVerifierMessageOracle StmtIn pSpec) Id) :
    R.fiatShamir.perfectCompleteness (do return (← init, f))
      (impl.addLift fsChallengeQueryImpl') relIn relOut :=
  fiatShamirWithContext_perfectCompleteness init impl relIn relOut R id hR f

/-- Completeness error is preserved by a lazy random challenge oracle shared by the
transformed prover and verifier. The cache starts empty; distinct round indices make every
honest prover query fresh, and reconstruction replays the cached answers. Decidable equality
of query keys suffices, with no finite statement, message, or base-state assumption. -/
theorem fiatShamir_completeness_randomOracle
    {n : ℕ} {pSpec : ProtocolSpec n} {ι : Type} {oSpec : OracleSpec ι}
    {StmtIn WitIn StmtOut WitOut : Type}
    [samples : ∀ i, SampleableType (pSpec.Challenge i)]
    {σ : Type} (init : ProbComp σ) (impl : QueryImpl oSpec (StateT σ ProbComp))
    [DecidableEq (srVerifierMessageOracle StmtIn pSpec).Domain]
    (relIn : Set (StmtIn × WitIn)) (relOut : Set (StmtOut × WitOut))
    (R : Reduction oSpec StmtIn WitIn StmtOut WitOut pSpec) (ε : ℝ≥0)
    (hR : R.completeness init impl relIn relOut ε) :
    R.fiatShamir.completeness
      (do return (← init, ∅))
      (FiatShamir.fsRandomOracleImpl impl) relIn relOut ε :=
  fiatShamirWithContext_completeness_randomOracle init impl relIn relOut R id ε hR

section Salted

open FiatShamir

variable {n : ℕ} {pSpec : ProtocolSpec n} {ι : Type} {oSpec : OracleSpec ι}
  {StmtIn WitIn StmtOut WitOut Salt U σ : Type}

/-- Sample uniformly from the finite salt type. -/
noncomputable local instance [VCVCompatible Salt] : SampleableType Salt :=
  SampleableType.ofFintype _

/-- Sample a salt vector uniformly at the specified length. -/
noncomputable local instance vectorSaltSampler [VCVCompatible U] (saltLength : ℕ) :
    SampleableType (Vector U saltLength) :=
  SampleableType.ofFintype _

private theorem run_sampleUniformRight (impl : QueryImpl oSpec (StateT σ ProbComp))
    (Salt : Type) [SampleableType Salt] (s : σ) :
    (simulateQ impl.withUniformCoins
      (sampleUniformRight (publicSpec := oSpec) Salt)).run s =
        (fun salt => (salt, s)) <$> ($ᵗ Salt) := by
  rw [simulateQ_sampleUniformRight, StateT.run_monadLift]
  simp only [bind_pure_comp, monadLift_self]

variable [∀ i, SampleableType (pSpec.Challenge i)]

/-- The ambient state paired with a fixed verifier-message function. -/
abbrev FiatShamir.fsFixedOracleImpl (impl : QueryImpl oSpec (StateT σ ProbComp)) :
    QueryImpl (oSpec + fsVerifierMessageOracle (StmtIn × Salt) pSpec)
      (StateT (σ × QueryImpl (fsVerifierMessageOracle (StmtIn × Salt) pSpec) Id) ProbComp) :=
  impl.addLift fsChallengeQueryImpl'

/-- Sample the verifier message for the queried round. -/
local instance verifierMessageSampler (q : (fsVerifierMessageOracle (StmtIn × Salt) pSpec).Domain) :
    SampleableType ((fsVerifierMessageOracle (StmtIn × Salt) pSpec).Range q) :=
  inferInstanceAs (SampleableType (pSpec.Challenge q.1))

section Reduction

variable (R : Reduction (oSpec + unifSpec) StmtIn WitIn StmtOut WitOut pSpec)
  (init : ProbComp σ) (impl : QueryImpl oSpec (StateT σ ProbComp))
  {relIn : Set (StmtIn × WitIn)} {relOut : Set (StmtOut × WitOut)} {ε : ℝ≥0}

/-- **[CO25, Construction 3.17]** Single-salt Fiat–Shamir with uniform private sampling
preserves perfect completeness for each fixed verifier-message function. -/
theorem canonicalFiatShamir_perfectCompleteness [VCVCompatible Salt]
    (f : QueryImpl (fsVerifierMessageOracle (StmtIn × Salt) pSpec) Id)
    (hComplete : R.perfectCompleteness init impl.withUniformCoins relIn relOut) :
    (R.compileFiatShamirUniform (Salt := Salt)).perfectCompleteness
      (do return (← init, f)) (fsFixedOracleImpl impl).withUniformCoins relIn relOut := by
  unfold Reduction.perfectCompleteness
  apply (CanonicalFS.compileFiatShamirUniform_completeness_iff R
    (do return (← init, f)) impl
    (fsChallengeQueryImpl' (Statement := StmtIn × Salt) (pSpec := pSpec)) relIn relOut 0).mpr
  have h := CanonicalFS.perfectCompleteness init impl.withUniformCoins (pure f) R
    (sampleUniformRight Salt) ($ᵗ Salt) (run_sampleUniformRight impl Salt) relIn relOut
    hComplete
  simpa only [Reduction.perfectCompleteness, pure_bind] using h

/-- Perfect completeness of canonical Fiat–Shamir for every salt length. -/
theorem fiatShamirSalted_perfectCompleteness [VCVCompatible U] (saltLength : ℕ)
    (f : QueryImpl (canonicalFSOracle StmtIn pSpec U saltLength) Id)
    (hComplete : R.perfectCompleteness init impl.withUniformCoins relIn relOut) :
    (R.fiatShamirSaltedUniform (U := U) saltLength).perfectCompleteness
      (do return (← init, f)) (fsFixedOracleImpl impl).withUniformCoins relIn relOut :=
  canonicalFiatShamir_perfectCompleteness (Salt := Vector U saltLength) R init impl f hComplete

/-- A uniformly sampled salt and a shared lazy challenge oracle preserve the interactive
completeness bound while threading the ambient oracle's state. -/
theorem canonicalFiatShamir_completeness_randomOracle [VCVCompatible Salt]
    [DecidableEq (fsVerifierMessageOracle (StmtIn × Salt) pSpec).Domain]
    (hComplete : R.completeness init impl.withUniformCoins relIn relOut ε) :
    (R.compileFiatShamirUniform (Salt := Salt)).completeness
      (do return (← init, ∅))
      (fsRandomOracleImpl impl).withUniformCoins relIn relOut ε := by
  apply (CanonicalFS.compileFiatShamirUniform_completeness_iff R
    _ impl (fsVerifierMessageOracle (StmtIn × Salt) pSpec).randomOracle relIn relOut ε).mpr
  exact CanonicalFS.completeness_randomOracle init impl.withUniformCoins R
    (sampleUniformRight Salt) ($ᵗ Salt) (run_sampleUniformRight impl Salt) relIn relOut ε
    hComplete

/-- Canonical Fiat–Shamir preserves the completeness bound at every salt length. -/
theorem fiatShamirSalted_completeness [VCVCompatible U] (saltLength : ℕ)
    [DecidableEq (canonicalFSOracle StmtIn pSpec U saltLength).Domain]
    (hComplete : R.completeness init impl.withUniformCoins relIn relOut ε) :
    (R.fiatShamirSaltedUniform (U := U) saltLength).completeness
      (do return (← init, ∅))
      (fsRandomOracleImpl impl).withUniformCoins relIn relOut ε :=
  canonicalFiatShamir_completeness_randomOracle (Salt := Vector U saltLength) R init impl hComplete

end Reduction

section Application

variable (IP : InteractiveProtocol oSpec StmtIn WitIn pSpec)
  (init : ProbComp σ) (impl : QueryImpl oSpec (StateT σ ProbComp))
  {relation : Set (StmtIn × WitIn)} {ε : ℝ≥0}

/-- The typed canonical Fiat–Shamir argument preserves perfect interactive completeness for
a fixed verifier-message function. -/
theorem InteractiveProtocol.compileFiatShamir_perfectCompleteness [VCVCompatible Salt]
    (f : QueryImpl (fsVerifierMessageOracle (StmtIn × Salt) pSpec) Id)
    (hComplete : IP.completeness init impl relation 0) :
    (IP.compileFiatShamirUniform (Salt := Salt)).completeness
      (do return (← init, f)) (fsFixedOracleImpl impl) relation 0 := by
  unfold InteractiveProtocol.compileFiatShamirUniform
  apply (CanonicalFS.completeness_swapRight_uniform
    (IP.compileFiatShamir (sampleUniformRight Salt))
    impl (fsChallengeQueryImpl' (Statement := StmtIn × Salt) (pSpec := pSpec))
    (do return (← init, f)) relation 0).mpr
  apply (IP.compileFiatShamir_completeness_iff _ _ _ relation 0).mp
  have h := CanonicalFS.perfectCompleteness init impl.withUniformCoins (pure f)
    IP.toReduction (sampleUniformRight Salt) ($ᵗ Salt)
    (run_sampleUniformRight impl Salt) relation acceptRejectRel
    ((IP.toReduction_completeness_iff _ _ _ _).mpr hComplete)
  simpa only [Reduction.perfectCompleteness, pure_bind] using h

/-- Serializing the canonical Fiat–Shamir proof preserves fixed-oracle perfect completeness. -/
theorem InteractiveProtocol.compileFiatShamirBytes_perfectCompleteness
    {saltLength : ℕ} [VCVCompatible U]
    (serializer : Serializer (FiatShamirNARGString pSpec U saltLength))
    (f : QueryImpl (canonicalFSOracle StmtIn pSpec U saltLength) Id)
    (hComplete : IP.completeness init impl relation 0) :
    (IP.compileFiatShamirBytesUniform saltLength serializer).completeness
      (do return (← init, f)) (fsFixedOracleImpl impl) relation 0 := by
  unfold NonInteractiveArgument.Randomized.completeness
  rw [InteractiveProtocol.compileFiatShamirBytesUniform,
    NonInteractiveArgument.serialize_completeness_iff]
  exact IP.compileFiatShamir_perfectCompleteness (Salt := Vector U saltLength) init impl f hComplete

/-- The typed canonical Fiat–Shamir argument preserves the interactive completeness bound. -/
theorem InteractiveProtocol.compileFiatShamir_completeness [VCVCompatible Salt]
    [DecidableEq (fsVerifierMessageOracle (StmtIn × Salt) pSpec).Domain]
    (hComplete : IP.completeness init impl relation ε) :
    (IP.compileFiatShamirUniform (Salt := Salt)).completeness
      (do return (← init, ∅))
      (fsRandomOracleImpl impl) relation ε := by
  unfold InteractiveProtocol.compileFiatShamirUniform
  apply (CanonicalFS.completeness_swapRight_uniform
    (IP.compileFiatShamir (sampleUniformRight Salt))
    impl (fsVerifierMessageOracle (StmtIn × Salt) pSpec).randomOracle _ relation ε).mpr
  apply (IP.compileFiatShamir_completeness_iff _ _ _ relation ε).mp
  exact CanonicalFS.completeness_randomOracle init impl.withUniformCoins
    IP.toReduction (sampleUniformRight Salt) ($ᵗ Salt)
    (run_sampleUniformRight impl Salt) relation acceptRejectRel ε
    ((IP.toReduction_completeness_iff _ _ _ _).mpr hComplete)

/-- Canonical byte serialization adds no completeness error to single-salt Fiat–Shamir. -/
theorem InteractiveProtocol.compileFiatShamirBytes_completeness {saltLength : ℕ} [VCVCompatible U]
    [DecidableEq (canonicalFSOracle StmtIn pSpec U saltLength).Domain]
    (serializer : Serializer (FiatShamirNARGString pSpec U saltLength))
    (hComplete : IP.completeness init impl relation ε) :
    (IP.compileFiatShamirBytesUniform saltLength serializer).completeness
      (do return (← init, ∅))
      (fsRandomOracleImpl impl) relation ε := by
  unfold NonInteractiveArgument.Randomized.completeness
  rw [InteractiveProtocol.compileFiatShamirBytesUniform,
    NonInteractiveArgument.serialize_completeness_iff]
  exact IP.compileFiatShamir_completeness (Salt := Vector U saltLength) init impl hComplete

end Application

end Salted
