/-
Copyright (c) 2024-2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao, Chung Thai Nguyen, Michele Orrù, Yuxi Zheng
-/
module

public import ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Optimized.Construction
public import ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Completeness.ErrorBound
public import ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Optimized.Completeness
public import ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Nondegeneracy
public import ArkLib.OracleReduction.NARG.FiatShamir.DecoderBias
import ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Completeness.FullWalk

/-!
# Optimized duplex-sponge Fiat–Shamir and conditional completeness

The structured and serialized arguments share the stateful ambient oracle handler of the interactive
protocol. The leading slot supplies private uniform draws to both parties, including the prover’s
salt. The ambient and public sponge oracles follow it in the compiled interface.
In the uniform-salt theorems, `DuplexSpongeOracleFamily.sampleWithState` samples the public sponge
realization independently of the ambient initialization. `payload_perfectCompleteness_fixed`
instead takes the salt and the sponge answers as arguments.
The optimized prover omits the terminal sponge work. The omitted verifier message
handlers must preserve the ambient state, as stated by
`InteractiveProtocol.PreservesTerminalState`.
The quantitative completeness bound is an ArkLib result for the construction in [CO25].

## Main results

* `DuplexSpongeFS.Optimized.duplex_sponge_fiat_shamir_perfect_completeness` preserves
  perfect completeness for the proof payload.
* `DuplexSpongeFS.Optimized.payload_perfectCompleteness_fixed` handles a supplied salt and oracle
  realization directly.
* `DuplexSpongeFS.Optimized.duplex_sponge_fiat_shamir_bytes_perfect_completeness` gives the same
  guarantee for serialized payloads.
* `DuplexSpongeFS.Optimized.duplex_sponge_fiat_shamir_payload_completeness` and
  `DuplexSpongeFS.Optimized.duplex_sponge_fiat_shamir_completeness` bound the completeness
  error of the payload and serialized arguments by the protocol's completeness error,
  a finite-capacity loss, and the decoder biases.

## References

* [Chiesa, A. and Orrù, M., *A Fiat–Shamir Transformation From Duplex Sponges*][CO25]
-/

@[expose] public section

open OracleComp OracleSpec ProtocolSpec
open scoped NNReal

namespace DuplexSpongeFS.Optimized

open CompletenessError

export Completeness (payload_perfectCompleteness_fixed)

variable {n : ℕ} {pSpec : ProtocolSpec n} {ι σ StmtIn WitIn U : Type} {oSpec : OracleSpec ι}
  [SpongeUnit U] [SpongeSize U] [Codec pSpec U]
  [VCVCompatible U] [VCVCompatible StmtIn]

variable (IP : InteractiveProtocol oSpec StmtIn WitIn pSpec)
  (init : ProbComp σ) (impl : QueryImpl oSpec (StateT σ ProbComp))
  {relation : Set (StmtIn × WitIn)}

section Perfect

variable [∀ i, SampleableType (pSpec.Challenge i)]

/-- **[CO25, Construction 4.3]** — Perfect completeness of the salted DSFS argument.
The ideal oracle samples a uniform hash function on the finite statement type. -/
theorem duplex_sponge_fiat_shamir_perfect_completeness
    (saltLength : ℕ) [SampleableType (Vector U saltLength)]
    (hTerminal : IP.PreservesTerminalState impl)
    (hComplete : IP.completeness init impl relation 0) :
    (IP.duplexSpongeFiatShamirUniformOptimized (U := U) saltLength).completeness
      (DuplexSpongeOracleFamily.sampleWithState init)
      (DuplexSpongeOracleFamily.withStatefulOracle impl) relation 0 :=
  (Completeness.uniform_completeness_iff saltLength IP _ impl hTerminal relation 0).mpr
    (FullWalk.uniform_perfectCompleteness saltLength IP init impl relation hComplete)

/-- Serializing the DSFS payload preserves perfect completeness. -/
theorem duplex_sponge_fiat_shamir_bytes_perfect_completeness
    {saltLength : ℕ} [SampleableType (Vector U saltLength)]
    (serializer : Serializer (DSFSTypedNARGString pSpec U saltLength))
    (hTerminal : IP.PreservesTerminalState impl)
    (hComplete : IP.completeness init impl relation 0) :
    (IP.duplexSpongeFiatShamirBytesUniformOptimized saltLength serializer).completeness
      (DuplexSpongeOracleFamily.sampleWithState init)
      (DuplexSpongeOracleFamily.withStatefulOracle impl) relation 0 := by
  rw [InteractiveProtocol.duplexSpongeFiatShamirBytesUniformOptimized,
    NonInteractiveArgument.Randomized.completeness,
    NonInteractiveArgument.serialize_completeness_iff]
  exact duplex_sponge_fiat_shamir_perfect_completeness IP init impl saltLength hTerminal hComplete

end Perfect

section Quantitative

variable (bias : Codec.DecoderBias (inferInstance : Codec pSpec U))

variable [∀ i, SampleableType (pSpec.Challenge i)] {ε : ℝ≥0}

/-- For an interactive protocol with completeness error `ε`, the salted duplex-sponge
Fiat–Shamir payload has completeness error at most `ε + min 1 (L² / |U|^C) + ∑ᵢ εᵢ`.

* `L = ⌈δ / R⌉ + ∑ⱼ ⌈ℓⱼ / R⌉` is `CompletenessError.blockBudget saltLength`, with
  salt length `δ = saltLength` and encoded message lengths `ℓⱼ`. The sum includes all
  messages, including the terminal prover messages whose absorption the compiler skips.
* `R = SpongeSize.R U` and `C = SpongeSize.C U` are the rate and capacity in units of `U`.
* `εᵢ = bias.bound i` bounds the total-variation distance from uniform at verifier round `i`.

The compiler samples a uniform private salt and derives verifier messages from the sponge.
The proof compares those messages with uniform samples from the interactive protocol's verifier
message spaces. The verifier message handlers omitted by the compiled prover must preserve the
ambient state.
`NondegenerateRounds` requires nonempty encoded prover messages and no two adjacent verifier
messages. `Nondegeneracy.lean` explains the resulting sponge schedule.

For `ε = 0` and `εᵢ = 0` at every verifier round, the bound reduces to `min 1 (L² / |U|^C)`.
The exact zero-error guarantee is stated by `duplex_sponge_fiat_shamir_perfect_completeness`
under its own hypotheses. -/
theorem duplex_sponge_fiat_shamir_payload_completeness
    (saltLength : ℕ) [SampleableType (Vector U saltLength)]
    (hNondegenerate : NondegenerateRounds pSpec)
    (hTerminal : IP.PreservesTerminalState impl)
    (hComplete : IP.completeness init impl relation ε) :
    (IP.duplexSpongeFiatShamirUniformOptimized (U := U) saltLength).completeness
      (DuplexSpongeOracleFamily.sampleWithState init)
      (DuplexSpongeOracleFamily.withStatefulOracle impl) relation
      (ε + (spongeLoss (pSpec := pSpec) (U := U) saltLength +
        ∑ i, bias.bound i)) :=
  (Completeness.uniform_completeness_iff saltLength IP _ impl hTerminal relation _).mpr
    (FullWalk.uniform_completeness saltLength bias IP init impl relation ε hNondegenerate hComplete)

/-- The serialized salted DSFS argument has the same completeness error bound
`ε + min 1 (L² / |U|^C) + ∑ᵢ εᵢ` as `duplex_sponge_fiat_shamir_payload_completeness`. -/
theorem duplex_sponge_fiat_shamir_completeness
    {saltLength : ℕ} [SampleableType (Vector U saltLength)]
    (serializer : Serializer (DSFSTypedNARGString pSpec U saltLength))
    (hNondegenerate : NondegenerateRounds pSpec)
    (hTerminal : IP.PreservesTerminalState impl)
    (hComplete : IP.completeness init impl relation ε) :
    (IP.duplexSpongeFiatShamirBytesUniformOptimized saltLength serializer).completeness
      (DuplexSpongeOracleFamily.sampleWithState init)
      (DuplexSpongeOracleFamily.withStatefulOracle impl) relation
      (ε + (spongeLoss (pSpec := pSpec) (U := U) saltLength +
        ∑ i, bias.bound i)) := by
  rw [InteractiveProtocol.duplexSpongeFiatShamirBytesUniformOptimized,
    NonInteractiveArgument.Randomized.completeness,
    NonInteractiveArgument.serialize_completeness_iff]
  exact duplex_sponge_fiat_shamir_payload_completeness IP init impl bias saltLength
    hNondegenerate hTerminal hComplete

end Quantitative

end DuplexSpongeFS.Optimized
