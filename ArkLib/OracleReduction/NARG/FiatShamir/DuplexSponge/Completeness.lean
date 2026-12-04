/-
Copyright (c) 2024-2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao, Chung Thai Nguyen, Michele Orrù, Yuxi Zheng
-/
module

public import ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Construction
public import ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Completeness.Execution
public import ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Completeness.Capacity
public import ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Nondegeneracy
public import ArkLib.OracleReduction.NARG.FiatShamir.DecoderBias
import ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Completeness.Bounds

/-!
# Completeness of duplex-sponge Fiat–Shamir

The structured and serialized arguments share the stateful ambient oracle handler of the interactive
protocol. The leading slot supplies private uniform draws to both parties, including the prover’s
salt. The ambient and public sponge oracles follow it in the compiled interface.
`DuplexSpongeOracleFamily.sampleWithState` samples the public sponge realization independently
of the ambient initialization.
The optimized prover omits the terminal sponge work. The omitted challenge
handlers must preserve the ambient state, as stated by
`InteractiveProtocol.PreservesTerminalState`.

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

export CompletenessError (payload_perfectCompleteness_fixed)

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
    (IP.duplexSpongeFiatShamirUniform (U := U) saltLength).completeness
      (DuplexSpongeOracleFamily.sampleWithState init)
      (DuplexSpongeOracleFamily.withStatefulOracle impl) relation 0 :=
  statefulPerfectCompleteness saltLength IP init impl relation hTerminal hComplete

/-- Serializing the typed DSFS argument preserves perfect completeness. -/
theorem duplex_sponge_fiat_shamir_bytes_perfect_completeness
    {saltLength : ℕ} [SampleableType (Vector U saltLength)]
    (serializer : Serializer (DSFSTypedNARGString pSpec U saltLength))
    (hTerminal : IP.PreservesTerminalState impl)
    (hComplete : IP.completeness init impl relation 0) :
    (IP.duplexSpongeFiatShamirBytesUniform saltLength serializer).completeness
      (DuplexSpongeOracleFamily.sampleWithState init)
      (DuplexSpongeOracleFamily.withStatefulOracle impl) relation 0 := by
  rw [InteractiveProtocol.duplexSpongeFiatShamirBytesUniform,
    NonInteractiveArgument.Randomized.completeness,
    NonInteractiveArgument.serialize_completeness_iff]
  exact duplex_sponge_fiat_shamir_perfect_completeness IP init impl saltLength hTerminal hComplete

end Perfect

section Quantitative

variable (bias : Codec.DecoderBias (inferInstance : Codec pSpec U))

variable [∀ i, VCVCompatible (pSpec.Challenge i)]
  [∀ i, SampleableType (pSpec.Challenge i)] {ε : ℝ≥0}

/-- Completeness error of the typed salted duplex-sponge Fiat–Shamir argument, for an
interactive protocol with completeness error `ε`. ArkLib result; CO25 states no DSFS
completeness theorem.

The bound is `ε + spongeLoss saltLength + ∑ i, bias.bound i`:
* `CompletenessError.spongeLoss saltLength` is `min 1 (L ^ 2 / |U| ^ C)`, where `C` is the
  capacity `SpongeSize.C U` and `L = CompletenessError.blockBudget saltLength` is
  `⌈saltLength / R⌉` plus `⌈ℓ / R⌉` for each encoded message of length `ℓ`, with rate
  `R = SpongeSize.R U`. `L` also counts terminal prover messages, which the compiled prover
  does not absorb.
* `bias.bound i` bounds the total-variation distance from uniform of the decoder at verifier
  round `i` (`ProtocolSpec.Codec.DecoderBias`).

The compiler uses the caller's uniform salt and per-round challenge samplers. The challenge
handlers omitted by the compiled prover must preserve the ambient state. `NondegenerateRounds`
requires strictly alternating rounds with nonempty encoded messages; `Nondegeneracy.lean`
explains what fails in the sponge schedule without it. This proof uses only its positive
prover-message lengths and the absence of adjacent verifier messages.

For `ε = 0` and zero decoder bias the bound is `spongeLoss saltLength`, which is weaker than
`duplex_sponge_fiat_shamir_perfect_completeness`. That theorem needs neither
`NondegenerateRounds` nor a decoder bias. -/
theorem duplex_sponge_fiat_shamir_payload_completeness
    (saltLength : ℕ) [SampleableType (Vector U saltLength)]
    (hNondegenerate : NondegenerateRounds pSpec)
    (hTerminal : IP.PreservesTerminalState impl)
    (hComplete : IP.completeness init impl relation ε) :
    (IP.duplexSpongeFiatShamirUniform (U := U) saltLength).completeness
      (DuplexSpongeOracleFamily.sampleWithState init)
      (DuplexSpongeOracleFamily.withStatefulOracle impl) relation
      (ε + (spongeLoss (pSpec := pSpec) (U := U) saltLength +
        ∑ i, bias.bound i)) :=
  statefulCompleteness saltLength bias IP init impl relation ε hNondegenerate hTerminal hComplete

/-- The serialized salted DSFS argument has the completeness error bound of
`duplex_sponge_fiat_shamir_payload_completeness`, under the same hypotheses.
ArkLib result; CO25 states no DSFS completeness theorem. -/
theorem duplex_sponge_fiat_shamir_completeness
    {saltLength : ℕ} [SampleableType (Vector U saltLength)]
    (serializer : Serializer (DSFSTypedNARGString pSpec U saltLength))
    (hNondegenerate : NondegenerateRounds pSpec)
    (hTerminal : IP.PreservesTerminalState impl)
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
    hNondegenerate hTerminal hComplete

end Quantitative

end DuplexSpongeFS
