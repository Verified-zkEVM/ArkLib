/-
Copyright (c) 2024-2025 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen, Michele Orrù, Quang Dao, Yuxi Zheng
-/
module

public import ArkLib.OracleReduction.NARG.FiatShamir.Canonical.Security.Proofs.Soundness

/-!
# Soundness and knowledge soundness of canonical Fiat–Shamir

These theorems transfer state-restoration security to the construction in
`Canonical/Construction.lean`. The public-coin versions cover families indexed by the
security parameter and by a bound on the statement size.

The proofs are in `Canonical/Security/Proofs/Soundness.lean`.

## Main results

* `canonicalFiatShamir_soundness` gives adaptive soundness with uniform private coins.
  `canonicalFiatShamir_soundness_withSampler` allows a supplied private sampler.
* `Reduction.compileFiatShamirUniform_soundness` and
  `InteractiveProtocol.compileFiatShamirUniform_soundness` cover the uniform compilers when
  the verifier queries public oracles.
* `CanonicalFS.canonicalFiatShamir_knowledgeSoundness_of_fixedExtractor` constructs an
  argument extractor from a supplied state-restoration extractor.
* `CanonicalFS.publicCoin_soundness` and `CanonicalFS.publicCoin_knowledge_soundness_withExtractor`
  specialize the results to size-restricted public-coin families.
* `CanonicalFS.publicCoin_bytes_soundness` and
  `InteractiveProtocol.Core.compileFiatShamirBytes_soundnessQueryBounded` preserve the
  canonical bound for byte proofs.

## References

* [Chiesa, A. and Orrù, M., *A Fiat–Shamir Transformation From Duplex Sponges*][CO25]
* [Chiesa, A. and Yogev, E., *Building Cryptographic Proofs from Hash Functions*][ChiesaYogev2024]
-/

@[expose] public section

section StateRestorationTransfer

open ProtocolSpec OracleComp OracleSpec OracleReduction

variable {n : ℕ} {pSpec : ProtocolSpec n} {ι : Type} {oSpec : OracleSpec ι}
  {StmtIn WitIn StmtOut WitOut : Type}
  [VCVCompatible StmtIn] [∀ i, VCVCompatible (pSpec.Challenge i)]

namespace CanonicalFS

variable [DecidableEq StmtIn]
  [∀ i, DecidableEq (pSpec.Message i)]

omit [VCVCompatible StmtIn] in
/-- Transport a supplied SR extractor, without choosing it after the query budget.
The constructed NARG extractor reconstructs the transcript from the verifier log.
Repackaging preserves all queries, and the selector implication transfers the same
`IsQueryBoundP` budget.
Adapted from the straightline case of **[ChiesaYogev2024, Theorem 14.4.1]**. -/
theorem canonicalFiatShamir_knowledgeSoundness_of_fixedExtractor
    {Salt : Type} [VCVCompatible Salt]
    {κ : Type} (privateSpec : OracleSpec κ) (privateImpl : QueryImpl privateSpec ProbComp)
    (V : Verifier oSpec StmtIn StmtOut pSpec)
    (relIn : Set (StmtIn × WitIn)) (langOut : Set StmtOut)
    (fsInit : ProbComp (QueryImpl (srVerifierMessageOracle (StmtIn × Salt) pSpec) Id))
    (fsImpl : QueryImpl oSpec
      (StateT (QueryImpl (srVerifierMessageOracle (StmtIn × Salt) pSpec) Id) ProbComp))
    (E : Extractor.StateRestoration oSpec StmtIn WitIn Unit pSpec (Salt := Salt))
    (queryBoundSelector srQueryBoundSelector :
      (privateSpec + (oSpec + fsVerifierMessageOracle (StmtIn × Salt) pSpec)).Domain → Prop)
    [DecidablePred queryBoundSelector] [DecidablePred srQueryBoundSelector]
    (hCount : ∀ q, srQueryBoundSelector q → queryBoundSelector q)
    (t : ℕ) (ε : ENNReal)
    (h_sr_ks : ∀ P : OracleComp
        (privateSpec + (oSpec + srVerifierMessageOracle (StmtIn × Salt) pSpec))
        ((StmtIn × Salt) × pSpec.Messages × Unit),
      P.IsQueryBoundP srQueryBoundSelector t →
      Verifier.StateRestoration.knowledgeSoundnessFailureProb (Salt := Salt)
        fsInit fsImpl E
        relIn {yu : StmtOut × Unit | yu.1 ∈ langOut}
        V (normalizePrivateCoins privateImpl P) ≤ ε) :
    ∀ P : OracleComp (privateSpec + (oSpec + fsVerifierMessageOracle (StmtIn × Salt) pSpec))
      (StmtIn × FSSaltedNARGString pSpec Salt), P.IsQueryBoundP queryBoundSelector t →
      Pr{let out ← adaptiveNARGKnowledgeSoundnessExp fsInit
          (fsImpl.addLift srChallengeQueryImpl')
          (Verifier.compileFiatShamir (Salt := Salt) V).toNARG
          (fsSRDelegatingNARGExtractor E) (normalizePrivateCoins privateImpl P)}[
            nargKSFailEvent relIn langOut out] ≤ ε :=
  CanonicalFS.SoundnessProofs.transferFixedExtractor
    privateSpec privateImpl V relIn langOut fsInit fsImpl E
    queryBoundSelector srQueryBoundSelector hCount t ε h_sr_ks

end CanonicalFS

section CanonicalSecurity

open CanonicalFS

omit [VCVCompatible StmtIn] [∀ i, VCVCompatible (pSpec.Challenge i)] in
/-- **[CO25, Theorem 3.18]** Single-salt FS soundness from IP SR-soundness.

If `V` has state-restoration soundness for `langIn` in the game with salt space `Salt`, with error
`ε`, then `Verifier.compileFiatShamir V` has adaptive NARG soundness in the ROM with error `ε`.

The premise and conclusion use `IsQueryBoundP` with the same natural-number budget `t`.
The selectors satisfy `srQueryBoundSelector q → queryBoundSelector q`: every query counted in the
SR premise is also counted in the FS conclusion. For the paper-facing formulation, choose
`srQueryBoundSelector = publicQuerySelector Verifier.StateRestoration.isSrChallengeMove` and count
every public query with `publicQuerySelector (fun _ => True)`.
To count only queries for verifier messages, choose the move selector on both sides. Repackaging
preserves queries exactly, so neither choice increases the budget or the soundness error.
Adapted from **[ChiesaYogev2024, Theorem 14.3.1]** to the single-salt construction. -/
theorem canonicalFiatShamir_soundness_withSampler
    {Salt : Type}
    {κ : Type} (privateSpec : OracleSpec κ) (privateImpl : QueryImpl privateSpec ProbComp)
    (V : Verifier oSpec StmtIn StmtOut pSpec)
    (langIn : Set StmtIn) (langOut : Set StmtOut)
    (fsInit : ProbComp (QueryImpl (srVerifierMessageOracle (StmtIn × Salt) pSpec) Id))
    (fsImpl : QueryImpl oSpec
      (StateT (QueryImpl (srVerifierMessageOracle (StmtIn × Salt) pSpec) Id) ProbComp))
    (queryBoundSelector srQueryBoundSelector :
      (privateSpec + (oSpec + fsVerifierMessageOracle (StmtIn × Salt) pSpec)).Domain → Prop)
    [DecidablePred queryBoundSelector] [DecidablePred srQueryBoundSelector]
    (hCount : ∀ q, srQueryBoundSelector q → queryBoundSelector q)
    (t : ℕ) (ε : ENNReal)
    -- SR soundness of the original IP in the game with the same salt context.
    (h_sr : ∀ P : OracleComp (privateSpec + (oSpec + srVerifierMessageOracle (StmtIn × Salt) pSpec))
        ((StmtIn × Salt) × pSpec.Messages),
      P.IsQueryBoundP srQueryBoundSelector t →
      Verifier.StateRestoration.soundnessFailureProb (Salt := Salt) fsInit fsImpl
        langIn langOut V (normalizePrivateCoins privateImpl P) ≤ ε) :
    ∀ P : OracleComp (privateSpec + (oSpec + fsVerifierMessageOracle (StmtIn × Salt) pSpec))
      (StmtIn × FSSaltedNARGString pSpec Salt), P.IsQueryBoundP queryBoundSelector t →
      Pr{let out ← adaptiveNARGSoundnessExp fsInit (fsImpl.addLift srChallengeQueryImpl')
          (Verifier.compileFiatShamir (Salt := Salt) V).toNARG
          (normalizePrivateCoins privateImpl P)}[
            nargSoundFailEvent langIn langOut out] ≤ ε :=
  CanonicalFS.SoundnessProofs.transferSoundnessWithSampler
    privateSpec privateImpl V langIn langOut fsInit fsImpl
    queryBoundSelector srQueryBoundSelector hCount t ε h_sr

omit [VCVCompatible StmtIn] [∀ i, VCVCompatible (pSpec.Challenge i)] in
/-- Single-salt FS soundness with standard private randomness.

For a uniform ROM on a finite verifier-message query domain, initialize with a uniformly
sampled table. See `CanonicalFS.publicCoin_soundness` for size-bounded domains. -/
theorem canonicalFiatShamir_soundness
    {Salt : Type}
    (V : Verifier oSpec StmtIn StmtOut pSpec)
    (langIn : Set StmtIn) (langOut : Set StmtOut)
    (fsInit : ProbComp (QueryImpl (srVerifierMessageOracle (StmtIn × Salt) pSpec) Id))
    (fsImpl : QueryImpl oSpec
      (StateT (QueryImpl (srVerifierMessageOracle (StmtIn × Salt) pSpec) Id) ProbComp))
    (queryBoundSelector :
      (oSpec + fsVerifierMessageOracle (StmtIn × Salt) pSpec).Domain → Prop)
    (srQueryBoundSelector : (oSpec + srVerifierMessageOracle (StmtIn × Salt) pSpec).Domain → Prop)
    [DecidablePred queryBoundSelector] [DecidablePred srQueryBoundSelector]
    (hCount : ∀ q, srQueryBoundSelector q → queryBoundSelector q)
    (t : ℕ) (ε : ENNReal)
    -- SR soundness of the original IP in the game with the same salt context.
    (h_sr : Verifier.StateRestoration.soundnessQueryBounded (Salt := Salt)
      fsInit fsImpl langIn langOut V
      srQueryBoundSelector t ε) :
    (Verifier.compileFiatShamir (Salt := Salt) V).toNARG.adaptiveNARGSoundnessQueryBounded
      fsInit (fsImpl.addLift srChallengeQueryImpl') langIn langOut queryBoundSelector t ε :=
  CanonicalFS.SoundnessProofs.transferSoundness V langIn langOut fsInit fsImpl queryBoundSelector
    srQueryBoundSelector hCount t ε h_sr

omit [VCVCompatible StmtIn] [∀ i, VCVCompatible (pSpec.Challenge i)] in
/-- Soundness of canonical Fiat-Shamir for every salt length, including zero.
The SR game carries salt separately from the original statement and input relation. -/
theorem fiatShamir_soundness
    {U : Type} (saltLength : ℕ)
    (V : Verifier oSpec StmtIn StmtOut pSpec)
    (langIn : Set StmtIn) (langOut : Set StmtOut)
    (fsInit : ProbComp
      (QueryImpl (srVerifierMessageOracle (StmtIn × Vector U saltLength) pSpec) Id))
    (fsImpl : QueryImpl oSpec
      (StateT (QueryImpl (srVerifierMessageOracle (StmtIn × Vector U saltLength) pSpec) Id)
        ProbComp))
    (queryBoundSelector :
      (oSpec + fsVerifierMessageOracle (StmtIn × Vector U saltLength) pSpec).Domain → Prop)
    (srQueryBoundSelector :
      (oSpec + srVerifierMessageOracle (StmtIn × Vector U saltLength) pSpec).Domain → Prop)
    [DecidablePred queryBoundSelector] [DecidablePred srQueryBoundSelector]
    (hCount : ∀ q, srQueryBoundSelector q → queryBoundSelector q)
    (t : ℕ) (ε : ENNReal)
    -- SR soundness of the original IP in the game with the same salt context.
    (h_sr : Verifier.StateRestoration.soundnessQueryBounded (Salt := Vector U saltLength)
      fsInit fsImpl langIn langOut V
      srQueryBoundSelector t ε) :
    (V.fiatShamirSalted (U := U) saltLength).toNARG.adaptiveNARGSoundnessQueryBounded
      fsInit (fsImpl.addLift srChallengeQueryImpl') langIn langOut queryBoundSelector t ε :=
  CanonicalFS.SoundnessProofs.saltLengthSoundness
    saltLength V langIn langOut fsInit fsImpl queryBoundSelector
    srQueryBoundSelector hCount t ε h_sr

omit [VCVCompatible StmtIn] [∀ i, VCVCompatible (pSpec.Challenge i)] in
/-- Uniform canonical Fiat–Shamir inherits adaptive soundness when the reduction's
verifier only queries the public oracles. The returned verifier is the public decision
algorithm lifted into the compiled oracle interface. -/
theorem Reduction.compileFiatShamirUniform_soundness
    {Salt : Type} [SampleableType Salt]
    (R : Reduction (unifSpec + oSpec) StmtIn WitIn StmtOut WitOut pSpec)
    (V : Verifier oSpec StmtIn StmtOut pSpec) (hV : R.verifier = V.liftOracles)
    (langIn : Set StmtIn) (langOut : Set StmtOut)
    (fsInit : ProbComp (QueryImpl (srVerifierMessageOracle (StmtIn × Salt) pSpec) Id))
    (fsImpl : QueryImpl oSpec
      (StateT (QueryImpl (srVerifierMessageOracle (StmtIn × Salt) pSpec) Id) ProbComp))
    (counts : (oSpec + fsVerifierMessageOracle (StmtIn × Salt) pSpec).Domain → Prop)
    [DecidablePred counts] (t : ℕ) (ε : ENNReal)
    (hSR : Verifier.StateRestoration.soundnessQueryBounded (Salt := Salt)
      fsInit fsImpl langIn langOut V counts t ε) :
    (R.compileFiatShamirUniform (Salt := Salt)).verifier =
      (V.compileFiatShamir (Salt := Salt)).liftOracles ∧
    (V.compileFiatShamir (Salt := Salt)).toNARG.adaptiveNARGSoundnessQueryBounded
      fsInit (fsImpl.addLift srChallengeQueryImpl') langIn langOut counts t ε := by
  exact ⟨SoundnessProofs.uniformReductionVerifier R V hV,
    canonicalFiatShamir_soundness V langIn langOut fsInit fsImpl counts counts
      (fun _ h => h) t ε hSR⟩

omit [VCVCompatible StmtIn] [∀ i, VCVCompatible (pSpec.Challenge i)] in
/-- Uniform canonical Fiat–Shamir inherits adaptive soundness for an interactive protocol
whose verifier uses public oracles. The public verifier in the security game is the one
executed by the compiled argument. -/
theorem InteractiveProtocol.compileFiatShamirUniform_soundness
    {Salt : Type} [SampleableType Salt]
    (IP : InteractiveProtocol oSpec StmtIn WitIn pSpec)
    (V : InteractiveVerifier oSpec StmtIn pSpec)
    (hV : ∀ stmt tr, IP.verifier.verify stmt tr = liftCompRight (V.verify stmt tr))
    (language : Set StmtIn)
    (fsInit : ProbComp (QueryImpl (srVerifierMessageOracle (StmtIn × Salt) pSpec) Id))
    (fsImpl : QueryImpl oSpec
      (StateT (QueryImpl (srVerifierMessageOracle (StmtIn × Salt) pSpec) Id) ProbComp))
    (counts : (oSpec + fsVerifierMessageOracle (StmtIn × Salt) pSpec).Domain → Prop)
    [DecidablePred counts] (t : ℕ) (ε : ENNReal)
    (hSR : Verifier.StateRestoration.soundnessQueryBounded (Salt := Salt)
      fsInit fsImpl language {true} V.toReductionVerifier counts t ε) :
    (∀ stmt proof, (IP.compileFiatShamirUniform (Salt := Salt)).verifier stmt proof =
      liftCompRight (V.compileFiatShamir stmt proof)) ∧
    NARG.Verifier.adaptiveNARGSoundnessQueryBounded
      (V.toReductionVerifier.compileFiatShamir (Salt := Salt)).toNARG
      fsInit (fsImpl.addLift srChallengeQueryImpl') language {true} counts t ε := by
  exact ⟨SoundnessProofs.uniformProtocolVerifier IP V hV,
    canonicalFiatShamir_soundness V.toReductionVerifier language {true} fsInit fsImpl counts counts
      (fun _ h => h) t ε hSR⟩

end CanonicalSecurity

end StateRestorationTransfer

/-! ## Public-coin protocols without ambient oracles -/

section PublicCoin

open OracleComp OracleSpec ProtocolSpec
open scoped ProbabilityTheory

namespace CanonicalFS

section Families

variable {Statement Witness : Type}
  {rounds : ℕ → ℕ → ℕ} {pSpec : ∀ sec n, ProtocolSpec (rounds sec n)}
  {Salt : ℕ → ℕ → ℕ → Type} [∀ sec s n, VCVCompatible (Salt sec s n)]
  [∀ sec n i, VCVCompatible ((pSpec sec n).Challenge i)]
  (init : ∀ sec s n, ProbComp
    (QueryImpl (srVerifierMessageOracle (Statement × Salt sec s n) (pSpec sec n)) Id))
  (V : ∀ sec n, IP.Verifier Statement (pSpec sec n))
  (size : Statement → ℕ) (saltSize : ℕ → ℕ → ℕ)

omit [∀ sec s n, VCVCompatible (Salt sec s n)]
  [∀ sec n i, VCVCompatible ((pSpec sec n).Challenge i)] in
/-- Canonical Fiat--Shamir soundness with the full public parameters and size-restricted
state-restoration premise. The reduction preserves the error and public-query budget.

For an infinite statement type, one table law samples independent uniform answers on a finite
set of keys and fixes answers elsewhere. Both games use this same law. To identify it with a
uniform random oracle, every reachable query, including the adversary’s own queries, must lie
in that set. The size check on the final statement alone does not enforce this. -/
theorem publicCoin_soundness (language : Set Statement)
    (error : ℕ → ℕ → ℕ → ℕ → ENNReal)
    (hSR : ∀ sec, IP.srSoundness (init sec) (fun _ n => V sec n)
      language size (error sec)) :
    ∀ sec n t,
      ((_root_.Verifier.compileFiatShamir (Salt := Salt sec (saltSize sec n) n)
        (V sec n)).restrictSize size n).toNARG.adaptiveNARGSoundnessQueryBounded
          (init sec (saltSize sec n) n) publicCoinOracleImpl language {true} (fun _ => True)
          t (error sec (saltSize sec n) n t) :=
  CanonicalFS.SoundnessProofs.publicCoinSoundness init V size saltSize language error hSR

omit [∀ sec s n, VCVCompatible (Salt sec s n)]
  [∀ sec n i, VCVCompatible ((pSpec sec n).Challenge i)] in
/-- Serialization preserves the public-coin soundness bound with the same size restriction
and query budget. A byte string that fails to parse is rejected. -/
theorem publicCoin_bytes_soundness (language : Set Statement)
    (error : ℕ → ℕ → ℕ → ℕ → ENNReal)
    (serializer : ∀ sec n,
      Serializer (FSSaltedNARGString (pSpec sec n) (Salt sec (saltSize sec n) n)))
    [∀ sec n, Nonempty (FSSaltedNARGString (pSpec sec n) (Salt sec (saltSize sec n) n))]
    (hSR : ∀ sec, IP.srSoundness (init sec) (fun _ n => V sec n)
      language size (error sec)) :
    ∀ sec n t,
      let Vfs := ((_root_.Verifier.compileFiatShamir (Salt := Salt sec (saltSize sec n) n)
        (V sec n)).restrictSize size n)
      (NARGSerialization.verifier (serializer sec n) Vfs (some false)).toNARG
        |>.adaptiveNARGSoundnessQueryBounded
          (init sec (saltSize sec n) n) publicCoinOracleImpl language {true} (fun _ => True)
          t (error sec (saltSize sec n) n t) := by
  intro sec n t
  dsimp only
  apply NARGSerialization.soundnessQueryBounded (serializer sec n)
    (Classical.choice (inferInstance :
      Nonempty (FSSaltedNARGString (pSpec sec n) (Salt sec (saltSize sec n) n))))
  · simp
  · exact publicCoin_soundness init V size saltSize language error hSR sec n t

/-- Adapted from the straightline case of **[CO25, Theorem 3.19]**.

The canonical FS extractor constructed from a supplied state-restoration extractor family
satisfies the adaptive knowledge-soundness bound for every parameter and query budget.
The ArkLib extractor interface permits private randomness and access to the verifier log. -/
theorem publicCoin_knowledge_soundness_withExtractor
    [DecidableEq Statement] [∀ sec n i, DecidableEq ((pSpec sec n).Message i)]
    (relation : Set (Statement × Witness))
    (error : ℕ → ℕ → ℕ → ℕ → ENNReal)
    (E : ∀ sec s n, IP.SRExtractor Statement Witness (pSpec sec n)
      (Salt := Salt sec s n))
    (hE : ∀ sec, IP.srKnowledgeSoundnessWithExtractor
      (init sec) (fun _ n => V sec n) relation size (E sec) (error sec)) :
    ∀ sec n t,
      ((_root_.Verifier.compileFiatShamir (Salt := Salt sec (saltSize sec n) n)
        (V sec n)).restrictSize size n).toNARG
          |>.adaptiveNARGKnowledgeSoundnessQueryBoundedWithExtractor
          (init sec (saltSize sec n) n) publicCoinOracleImpl relation {true}
          (publicCoinExtractor (E sec (saltSize sec n) n)) (fun _ => True)
          t (error sec (saltSize sec n) n t) :=
  CanonicalFS.SoundnessProofs.publicCoinKnowledgeSoundnessWithExtractor
    init V size saltSize relation error E hE

end Families

end CanonicalFS

end PublicCoin

section ByteSoundness

open OracleComp OracleSpec ProtocolSpec

/-- Byte serialization preserves the compiled verifier's adaptive soundness and query budget. -/
theorem InteractiveProtocol.Core.compileFiatShamirBytes_soundnessQueryBounded
    {n : ℕ} {pSpec : ProtocolSpec n} {ι : Type} {oSpec : OracleSpec ι}
    {Stmt Wit U σ : Type} {saltLength : ℕ}
    [Nonempty (FiatShamirNARGString pSpec U saltLength)]
    (IP : InteractiveProtocol.Core oSpec Stmt Wit pSpec)
    (serializer : Serializer (FiatShamirNARGString pSpec U saltLength))
    (sampleSalt : OracleComp oSpec (Vector U saltLength))
    (init : ProbComp σ)
    (impl : QueryImpl (oSpec + canonicalFSOracle Stmt pSpec U saltLength) (StateT σ ProbComp))
    (language : Set Stmt)
    (counts : (oSpec + canonicalFSOracle Stmt pSpec U saltLength).Domain → Prop)
    [DecidablePred counts] (t : ℕ) (error : ENNReal)
    (h : (IP.verifier.toReductionVerifier.compileFiatShamir (Salt := Vector U saltLength)).toNARG
      |>.adaptiveNARGSoundnessQueryBounded init impl language {true} counts t error) :
    (IP.compileFiatShamirBytes saltLength serializer sampleSalt).toVerifier.toNARG
      |>.adaptiveNARGSoundnessQueryBounded init impl language {true} counts t error := by
  apply NonInteractiveArgument.serialize_soundnessQueryBounded
  rw [IP.compileFiatShamir_toVerifier sampleSalt]
  exact h

end ByteSoundness
