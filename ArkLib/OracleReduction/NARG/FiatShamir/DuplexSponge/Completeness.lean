/-
Copyright (c) 2024-2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao, Chung Thai Nguyen, Michele Orrù, Yuxi Zheng
-/
module

public import ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Construction
public import ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Completeness.Execution

/-!
# Completeness of duplex-sponge Fiat–Shamir

The structured and serialized arguments share the stateful ambient oracle handler of the interactive
protocol. The source prover and verifier can draw from a separate uniform-coin slot. In the
compiled interface that slot follows the public sponge oracle and also supplies the salt.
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

end DuplexSpongeFS
