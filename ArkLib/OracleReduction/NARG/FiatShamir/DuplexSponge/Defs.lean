/-
Copyright (c) 2024-2025 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao, Chung Thai Nguyen, Yuxi Zheng, Michele Orrù, Devon Tuma
-/
module

public import ArkLib.OracleReduction.NARG.FiatShamir.Codec
public import ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Sponge
public import ArkLib.OracleReduction.NARG.FiatShamir.Canonical.Construction
public import ArkLib.OracleReduction.Security.OracleSampling
public import VCVio.OracleComp.SimSemantics.StateT.StateProjection

/-!
# Duplex-sponge Fiat–Shamir oracle and payload interfaces

This module describes the ideal hash and permutation oracles and the proof payload.
The prover and verifier are defined in `Construction.lean`.

## Main definitions

* `OracleSpec.duplexSpongeOracle` and `OracleSpec.duplexSpongeForwardOracle` specify the full
  public oracle and the verifier's restricted oracle.
* `OracleSpec.D_𝔖.sample` samples the ideal public oracle once.
  `OracleSpec.D_𝔖.sampleWithState` pairs it with an independent ambient initialization.
* `OracleSpec.D_𝔖.realizationAnswer` interprets a fixed realization.
  `OracleSpec.D_𝔖.withStatefulOracle` combines it with the ambient stateful handler.
* `DSFSTypedNARGString` pairs the salt with the prover messages, and `DSFSNARGString` is its byte
  representation. The prover and verifier algorithms are in `Construction.lean`.

## Main results

* `OracleSpec.D_𝔖.answer_run` gives the answer to each query and preserves the sampled realization.
-/

@[expose] public section

namespace OracleSpec

/-- **[CO25, Definition 4.2]** The oracle specification for duplex sponge Fiat-Shamir
(Definition 4.3); its distribution is the paper's `𝒟_𝔖` (`D_𝔖`). The index consists of
`(h, p, p⁻¹)`, where:
- `h : ByteArray → Vector U (SpongeSize.C U)`
is the hash function (assumed to be random oracle)
(Note: input could be different from `ByteArray`)
- `p : Vector U (SpongeSize.N U) → Vector U (SpongeSize.N U)`
is the forward direction of the random permutation
- `p⁻¹ : Vector U (SpongeSize.N U) → Vector U (SpongeSize.N U)`
is the backward direction of the random permutation
-/
@[reducible]
def duplexSpongeOracle (StartType : Type) (U : Type) [SpongeUnit U] [SpongeSize U] :
    OracleSpec (StartType ⊕ CanonicalSpongeState U ⊕ CanonicalSpongeState U) :=
  (StartType →ₒ Vector U (SpongeSize.C U)) + permutationOracle (CanonicalSpongeState U)

/-- **[CO25, Definition 4.2]** Forward-only sub-spec of `duplexSpongeOracle`: only `h` and
the permutation slot `p` are exposed. The backward slot `p⁻¹` is omitted.

This is the type-level encoding of [CO25, Figure 4, line 3] — `𝒱^{h,p}` — the honest verifier in
the DSFS hybrid experiment has no syntactic access to `p⁻¹`. Used as the typing surface of the
verify helpers (`deriveTranscriptDSFS{,Salted}`) and a parallel narrow-typed verifier surface
`Verifier.duplexSpongeFiatShamirForward`. The wide reduction surface
`Reduction.duplexSpongeFiatShamir{,Salted}` keeps the full `duplexSpongeOracle` because
`NonInteractiveReduction` requires uniform spec across prover and verifier.
-/
@[reducible]
def duplexSpongeForwardOracle (StartType : Type) (U : Type) [SpongeUnit U] [SpongeSize U] :
    OracleSpec (StartType ⊕ CanonicalSpongeState U) :=
  (StartType →ₒ Vector U (SpongeSize.C U)) + forwardPermutationOracle (CanonicalSpongeState U)

section OracleDistribution

/-- One sampled realization of the DSFS ideal oracle distribution `𝒟_𝔖`:
a random function `h : StartType → Σ^c` and a random permutation `p : Σ^{r+c} → Σ^{r+c}`.
The inverse oracle `p⁻¹` is *derived* as `p.symm`, not sampled — the bijection invariant
`p ∘ p⁻¹ = id` holds by construction since the carrier is `Equiv.Perm`. -/
abbrev DuplexSpongeOracleFamily (StartType : Type) (U : Type) [SpongeUnit U] [SpongeSize U] :=
  (QueryImpl (StartType →ₒ Vector U (SpongeSize.C U)) Id) ×
    Equiv.Perm (CanonicalSpongeState U)

/-- Deterministic answers from one sampled hash and permutation. -/
def D_𝔖.realizationAnswer {StartType U : Type} [SpongeUnit U] [SpongeSize U]
    (realization : DuplexSpongeOracleFamily StartType U) :
    QueryImpl (duplexSpongeOracle StartType U) Id where
  toFun
  | .inl q => realization.1 q
  | .inr (.inl q) => realization.2 q
  | .inr (.inr q) => realization.2.symm q

/-- **[CO25, Definition 4.2]** Interpret one sampled `𝒟_𝔖` realization as the concrete `(h, p, p⁻¹)`
query implementation. -/
@[reducible]
def duplexSpongeOracleQueryImpl
    {StartType U : Type} [SpongeUnit U] [SpongeSize U]
    (realization : DuplexSpongeOracleFamily StartType U) :
    QueryImpl (duplexSpongeOracle StartType U) ProbComp where
  toFun q := pure (D_𝔖.realizationAnswer realization q)

/-- **[CO25, Definition 4.2]** Answer using the initially sampled pair `(h, p) ← 𝒟_𝔖` throughout the
experiment. Hash queries use `h`, forward queries use `p`, and inverse queries use `p.symm`. The
pair is read but never modified: this handler does not sample a new oracle. -/
def D_𝔖.answer {StartType U : Type} [SpongeUnit U] [SpongeSize U] :
    QueryImpl (duplexSpongeOracle StartType U)
      (StateT (DuplexSpongeOracleFamily StartType U) ProbComp) where
  toFun q := do
    let realization ← get
    StateT.lift (duplexSpongeOracleQueryImpl realization q)

/-- **[CO25, Construction 4.3]** Oracle implementation with stateless ambient queries.
The sampled sponge realization is shared and unchanged throughout the execution. -/
def D_𝔖.withOracle {ι : Type} {oSpec : OracleSpec ι} {StartType U : Type}
    [SpongeUnit U] [SpongeSize U] (oSpecImpl : QueryImpl oSpec ProbComp) :
    QueryImpl (oSpec + duplexSpongeOracle StartType U)
      (StateT (DuplexSpongeOracleFamily StartType U) ProbComp) where
  toFun
  | .inl q => StateT.lift (oSpecImpl q)
  | .inr q => D_𝔖.answer q

/-- Interpret the ambient oracles statefully and keep the public sponge realization fixed. -/
def D_𝔖.withStatefulOracle {ι σ StmtIn U : Type} {oSpec : OracleSpec ι}
    [SpongeUnit U] [SpongeSize U] (impl : QueryImpl oSpec (StateT σ ProbComp)) :
    QueryImpl (oSpec + duplexSpongeOracle StmtIn U)
      (StateT (σ × DuplexSpongeOracleFamily StmtIn U) ProbComp) where
  toFun
  | .inl q => StateT.mk fun (s, realization) =>
      (fun x => (x.1, x.2, realization)) <$> (impl q).run s
  | .inr q => StateT.mk fun (s, realization) =>
      pure (D_𝔖.realizationAnswer realization q, (s, realization))

/-- **[CO25, Definition 4.2]** Fixed-oracle contract: every query returns the prescribed
deterministic answer together with the unchanged realization. In particular there is no per-query
resampling or failure. This equation applies to every realization, irrespective of the distribution
used to sample it. -/
@[simp]
theorem D_𝔖.answer_run {StartType U : Type} [SpongeUnit U] [SpongeSize U]
    (realization : DuplexSpongeOracleFamily StartType U)
    (q : (duplexSpongeOracle StartType U).Domain) :
    (D_𝔖.answer q).run realization =
      match q with
      | Sum.inl x => pure (realization.1 x, realization)
      | Sum.inr (Sum.inl s) => pure (realization.2 s, realization)
      | Sum.inr (Sum.inr s) => pure (realization.2.symm s, realization) := by
  rcases q with x | s | s <;>
    simp [D_𝔖.answer, D_𝔖.realizationAnswer]

/-- `CanonicalSpongeState U = Vector U (SpongeSize.N U)` is `VCVCompatible` whenever `U` is.
Needed so `VCVCompatible U` implies `SampleableType (Equiv.Perm (CanonicalSpongeState U))`. -/
instance instVCVCompatibleCanonicalSpongeState
    {U : Type} [SpongeUnit U] [SpongeSize U] [VCVCompatible U] :
    VCVCompatible (CanonicalSpongeState U) :=
  (inferInstance : VCVCompatible (Vector U (SpongeSize.N U)))

/-- **[CO25, Definition 4.2]** Uniform random-function distribution for the `h` component of
`𝒟_𝔖`. -/
noncomputable def duplexSpongeHashOracleDistribution (StartType U : Type) [SpongeUnit U]
    [SpongeSize U] [VCVCompatible StartType] [VCVCompatible U] :
    (ProbComp (QueryImpl (StartType →ₒ Vector U (SpongeSize.C U)) Id)) :=
  QueryImpl.mk <$> uniformSample _
    (h := SampleableType.piOfFintype fun _ : StartType => Vector U (SpongeSize.C U))

/-- **[CO25, Definition 4.2]** Uniform random-permutation distribution for the `(p, p⁻¹)` component
of `𝒟_𝔖`.

Only `p` is sampled; `p⁻¹` is derived as `p.symm`. -/
noncomputable def duplexSpongePermutationOracleDistribution (U : Type) [SpongeUnit U] [SpongeSize U]
    [VCVCompatible U] :
    ProbComp (Equiv.Perm (CanonicalSpongeState U)) :=
  uniformSample _ (h := SampleableType.ofFintype _)

/-- **[CO25, Definition 4.2]** Ideal duplex-sponge oracle distribution `𝒟_𝔖`.

Samples `h` as a uniform random function and `p` as a uniform random permutation, then answers
inverse-permutation queries using `p.symm`. -/
noncomputable def D_𝔖.sample (StartType U : Type) [SpongeUnit U] [SpongeSize U]
    [VCVCompatible StartType] [VCVCompatible U] :
    ProbComp (DuplexSpongeOracleFamily StartType U) := do
  let h ← duplexSpongeHashOracleDistribution StartType U
  let p ← duplexSpongePermutationOracleDistribution U
  pure (h, p)

/-- Initialize ambient state and independently sample the public sponge realization. -/
noncomputable def D_𝔖.sampleWithState {σ StmtIn U : Type}
    [SpongeUnit U] [SpongeSize U] [VCVCompatible StmtIn] [VCVCompatible U]
    (init : ProbComp σ) : ProbComp (σ × DuplexSpongeOracleFamily StmtIn U) := do
  return (← init, ← D_𝔖.sample StmtIn U)

/-- Supporting lemma for **[CO25, Definition 4.2]**: `D_𝔖.sample` samples `h` and `p` uniformly. -/
@[simp]
lemma D_𝔖.sample_eq
    (StartType U : Type) [SpongeUnit U] [SpongeSize U]
    [VCVCompatible StartType] [VCVCompatible U] :
    (D_𝔖.sample StartType U) =
      (do
        let h ← duplexSpongeHashOracleDistribution StartType U
        let p ← uniformSample _ (h := SampleableType.ofFintype _)
        pure (h, p)) := rfl

end OracleDistribution

end OracleSpec

open ProtocolSpec

variable {n : ℕ}

/-- Public DSFS NARG strings are bytes, parsed by a canonical byte serializer. -/
abbrev DSFSNARGString := ByteArray

/-- Salt and typed prover messages before canonical byte serialization. -/
abbrev DSFSTypedNARGString (pSpec : ProtocolSpec n) (U : Type) (δ : Nat) :=
  FiatShamirNARGString pSpec U δ
