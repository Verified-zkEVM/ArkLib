/-
Copyright (c) 2024-2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao, Chung Thai Nguyen, Michele Orrù, Yuxi Zheng
-/
module

public import ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Construction
public import ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Completeness.ErrorBound
public import ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Completeness.ReferenceExecution
public import ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Nondegeneracy
public import ArkLib.OracleReduction.NARG.FiatShamir.DecoderBias
import ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Completeness.FullWalk

/-!
# Completeness of duplex-sponge Fiat–Shamir

The structured and serialized arguments share the stateful ambient oracle handler of the interactive
protocol. The leading slot supplies private uniform draws to both parties, including the prover’s
salt. The ambient and public sponge oracles follow it in the compiled interface.
`DuplexSpongeOracleFamily.sampleWithState` samples the public sponge realization independently
of the ambient initialization.
The default prover runs every round, including trailing verifier message handlers, so the theorems
require no terminal-state preservation condition. The optimized variant and its conditional
results are available in `Optimized.lean`.
The quantitative completeness bound is an ArkLib result for its default DSFS construction,
which adapts [CO25] by running every protocol round.

## Main results

* `DuplexSpongeFS.duplex_sponge_fiat_shamir_perfect_completeness` preserves perfect completeness
  for the proof payload.
* `DuplexSpongeFS.payload_perfectCompleteness_fixed` handles a supplied salt and oracle
  realization directly.
* `DuplexSpongeFS.duplex_sponge_fiat_shamir_bytes_perfect_completeness` gives the same guarantee
  for serialized payloads.
* `DuplexSpongeFS.duplex_sponge_fiat_shamir_payload_completeness` and
  `DuplexSpongeFS.duplex_sponge_fiat_shamir_completeness` bound the completeness error of the
  payload and serialized arguments by the protocol's completeness error, a finite-capacity
  loss, and the decoder biases.

## References

* [Chiesa, A. and Orrù, M., *A Fiat–Shamir Transformation From Duplex Sponges*][CO25]
-/

@[expose] public section

open OracleComp OracleSpec ProtocolSpec
open scoped NNReal

namespace DuplexSpongeFS

open CompletenessError

/-- At a fixed salt and fixed sponge answers, full-walk DSFS preserves perfect completeness
with any stateful ambient handler. -/
theorem payload_perfectCompleteness_fixed {n : ℕ} {pSpec : ProtocolSpec n}
    {ι σ StmtIn WitIn U : Type} {oSpec : OracleSpec ι}
    [SpongeUnit U] [SpongeSize U] [Codec pSpec U]
    [∀ i, SampleableType (pSpec.Challenge i)] {δ : ℕ}
    (IP : InteractiveProtocol.Core oSpec StmtIn WitIn pSpec)
    (init : ProbComp σ) (impl : QueryImpl oSpec (StateT σ ProbComp))
    (f : QueryImpl (duplexSpongeOracle StmtIn U) Id) (salt : Vector U δ)
    (relation : Set (StmtIn × WitIn)) (h : IP.completeness init impl relation 0) :
    (IP.duplexSpongeFiatShamir δ (pure salt)).completeness init
      (ScheduledExecution.interp impl f) relation 0 :=
  FullWalk.perfectCompleteness_fixed IP init impl f salt relation h

variable {n : ℕ} {pSpec : ProtocolSpec n} {ι σ StmtIn WitIn U : Type} {oSpec : OracleSpec ι}
  [SpongeUnit U] [SpongeSize U] [Codec pSpec U]
  [VCVCompatible U] [VCVCompatible StmtIn]

variable (IP : InteractiveProtocol oSpec StmtIn WitIn pSpec)
  (init : ProbComp σ) (impl : QueryImpl oSpec (StateT σ ProbComp))
  {relation : Set (StmtIn × WitIn)}

section Perfect

variable [∀ i, SampleableType (pSpec.Challenge i)]

/-- **[CO25, Construction 4.3]** — Perfect completeness for ArkLib's default salted DSFS.
The prover adapts the paper's construction by running every protocol round.
The ideal oracle samples a uniform hash function on the finite statement type. -/
theorem duplex_sponge_fiat_shamir_perfect_completeness
    (saltLength : ℕ) [SampleableType (Vector U saltLength)]
    (hComplete : IP.completeness init impl relation 0) :
    (IP.duplexSpongeFiatShamirUniform (U := U) saltLength).completeness
      (DuplexSpongeOracleFamily.sampleWithState init)
      (DuplexSpongeOracleFamily.withStatefulOracle impl) relation 0 :=
  FullWalk.uniform_perfectCompleteness saltLength IP init impl relation hComplete

/-- Serializing the DSFS payload preserves perfect completeness. -/
theorem duplex_sponge_fiat_shamir_bytes_perfect_completeness
    {saltLength : ℕ} [SampleableType (Vector U saltLength)]
    (serializer : Serializer (DSFSTypedNARGString pSpec U saltLength))
    (hComplete : IP.completeness init impl relation 0) :
    (IP.duplexSpongeFiatShamirBytesUniform saltLength serializer).completeness
      (DuplexSpongeOracleFamily.sampleWithState init)
      (DuplexSpongeOracleFamily.withStatefulOracle impl) relation 0 := by
  rw [InteractiveProtocol.duplexSpongeFiatShamirBytesUniform,
    NonInteractiveArgument.Randomized.completeness,
    NonInteractiveArgument.serialize_completeness_iff]
  exact duplex_sponge_fiat_shamir_perfect_completeness IP init impl saltLength hComplete

end Perfect

section Quantitative

variable (bias : Codec.DecoderBias (inferInstance : Codec pSpec U))

variable [∀ i, VCVCompatible (pSpec.Challenge i)]
  [∀ i, SampleableType (pSpec.Challenge i)] {ε : ℝ≥0}

/-- For an interactive protocol with completeness error `ε`, the salted duplex-sponge
Fiat–Shamir payload has completeness error at most `ε + min 1 (L² / |U|^C) + ∑ᵢ εᵢ`.

* `L = ⌈δ / R⌉ + ∑ⱼ ⌈ℓⱼ / R⌉` is `CompletenessError.blockBudget saltLength`, with
  salt length `δ = saltLength` and encoded message lengths `ℓⱼ`. The sum includes all
  prover messages, including those with no later verifier message, whose absorption the compiler
  skips.
* `R = SpongeSize.R U` and `C = SpongeSize.C U` are the rate and capacity in units of `U`.
* `εᵢ = bias.bound i` bounds the total-variation distance from uniform at verifier round `i`.

The compiler samples a uniform private salt and derives verifier messages from the sponge.
The proof compares those messages with uniform samples from the interactive protocol's verifier
message spaces. All verifier message handlers run, including those after the last prover message.
`NondegenerateRounds` requires strictly alternating rounds with nonempty encoded messages.
`Nondegeneracy.lean` explains the resulting sponge schedule. This proof uses only positive
prover-message lengths and the absence of adjacent verifier messages.

For `ε = 0` and `εᵢ = 0` at every verifier round, the bound reduces to `min 1 (L² / |U|^C)`.
The exact zero-error guarantee is stated by `duplex_sponge_fiat_shamir_perfect_completeness`
under its own hypotheses. -/
theorem duplex_sponge_fiat_shamir_payload_completeness
    (saltLength : ℕ) [SampleableType (Vector U saltLength)]
    (hNondegenerate : NondegenerateRounds pSpec)
    (hComplete : IP.completeness init impl relation ε) :
    (IP.duplexSpongeFiatShamirUniform (U := U) saltLength).completeness
      (DuplexSpongeOracleFamily.sampleWithState init)
      (DuplexSpongeOracleFamily.withStatefulOracle impl) relation
      (ε + (spongeLoss (pSpec := pSpec) (U := U) saltLength +
        ∑ i, bias.bound i)) :=
  FullWalk.uniform_completeness saltLength bias IP init impl relation ε hNondegenerate hComplete

/-- The serialized salted DSFS argument has the same completeness error bound
`ε + min 1 (L² / |U|^C) + ∑ᵢ εᵢ` as `duplex_sponge_fiat_shamir_payload_completeness`. -/
theorem duplex_sponge_fiat_shamir_completeness
    {saltLength : ℕ} [SampleableType (Vector U saltLength)]
    (serializer : Serializer (DSFSTypedNARGString pSpec U saltLength))
    (hNondegenerate : NondegenerateRounds pSpec)
    (hComplete : IP.completeness init impl relation ε) :
    (IP.duplexSpongeFiatShamirBytesUniform saltLength serializer).completeness
      (DuplexSpongeOracleFamily.sampleWithState init)
      (DuplexSpongeOracleFamily.withStatefulOracle impl) relation
      (ε + (spongeLoss (pSpec := pSpec) (U := U) saltLength +
        ∑ i, bias.bound i)) := by
  rw [InteractiveProtocol.duplexSpongeFiatShamirBytesUniform,
    NonInteractiveArgument.Randomized.completeness,
    NonInteractiveArgument.serialize_completeness_iff]
  exact duplex_sponge_fiat_shamir_payload_completeness IP init impl bias saltLength
    hNondegenerate hComplete

end Quantitative

end DuplexSpongeFS
