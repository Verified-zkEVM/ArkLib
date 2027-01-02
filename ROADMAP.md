# Roadmap

This page is ArkLib's public status and direction: what is complete, what is in progress, and where
the library is going. Use [open issues](https://github.com/Verified-zkEVM/ArkLib/issues) for
assignments and [CONTRIBUTING.md](CONTRIBUTING.md) for the development and review process. The
[design roadmap](docs/design/05-roadmap.md) owns the implementation plan for the interaction
layer; this page does not repeat it.

## Priority: replace the legacy layer

ArkLib has two layers: the legacy layer (`ArkLib/OracleReduction/`) and the interaction layer,
whose core (`ArkLib/Interactive/`) is meant to replace it.
[README.md](README.md#two-layers) gives an overview, and
[Limitations of the legacy layer](docs/design/legacy-layer-limitations.md) explains why the
replacement is needed.

On 2026-12-31, ArkLib adopted the **native-only rule** from the 2026-12-11 update to
[issue #1410](https://github.com/Verified-zkEVM/ArkLib/issues/1410) for every protocol.
Port each legacy protocol to the interaction layer and prove its security there, or delete it.
Deleting legacy code requires no proof of correspondence with the native version.

1. Port the remaining parts of Binius (generic Basefold components, ring switching and
   FRI-Binius). Port Hachi after
   implementing native transcript trees and coordinate-wise special soundness (#1410).
2. Delete `ArkLib/OracleReduction/`.

The interaction layer supports execution, composition,
[context lifting](docs/design/interaction-layer/lift-context.md) and security proofs.
Native protocols and components include Sum-check, FRI, batched FRI, the
Binary Basefold block, [Spartan](docs/design/interaction-rebuild/D19-spartan.md),
[Plonk](docs/design/interaction-rebuild/D20-plonk.md), WHIR, `VanishingCheck` and `Batching`.
Spartan and Plonk exist only on the interaction layer, and so does the standalone Sum-check
specification. Ring switching and Hachi keep their own Sum-check rounds on the legacy layer. KZG
also has no legacy dependencies.

ArkLib deleted the bridge between the two layers on 2026-12-31. No module under
`ArkLib/Interactive/` or `ArkLib/ProofSystem/Sumcheck/` imports the legacy layer.

Until the port is complete, ArkLib makes no backward-compatibility guarantees and does not
promise deprecation periods; see the [compatibility policy](CONTRIBUTING.md#compatibility-policy).

## Complete

Every result below is on `main` and depends only on Lean's standard axioms
(`propext`, `Classical.choice`, `Quot.sound`). Theorem names are full Lean names. Each theorem's
docstring states its hypotheses; read them before relying on a result. The interaction-layer status
page, [`docs/design/00-current-status.md`](docs/design/00-current-status.md), records that layer's APIs
and remaining proof gaps in detail.

### Protocols and commitments

The following protocols have formal specifications and the security results listed below.
Executable implementations are available for selected protocols; each entry names them. Unless an
entry says so, the specification is not claimed to be executable. The legacy version of
Binary Basefold remains in the tree pending removal.

- **Sum-check** ([`ProofSystem/Sumcheck/`](ArkLib/ProofSystem/Sumcheck/)), in the interaction
  layer: `Sumcheck.Summand.sumcheck_completeness`,
  `Sumcheck.Summand.sumcheck_nonAdaptiveSoundness` with error `k * (deg / |R|)`,
  `Sumcheck.Summand.sumcheck_rbrSoundness` with error at most `deg / |R|` per challenge,
  and `Sumcheck.Summand.sumcheck_rbrKnowledgeSoundness` with the same errors. Checked
  Sum-check and the zero-check (`Summand.checkedSumcheck`, `Summand.zeroCheck`) have the same four
  theorems. Its verifier and honest prover are computable;
  `lake exe sumcheck-runtime` runs them over `ZMod 17` with CompPoly messages and inputs.
- **FRI** ([`ProofSystem/Fri/`](ArkLib/ProofSystem/Fri/)). `Fri.fri_completeness` proves
  perfect completeness on codewords, and `Fri.fri_closeCompleteness` proves completeness on
  `δ`-close input words with error `Fri.completenessError s δ l`. `Fri.fri_nonAdaptiveSoundness`
  and `Fri.fri_rbrSoundness` prove soundness and round-by-round soundness, and
  `Fri.fri_rbrKnowledgeSoundness` proves round-by-round knowledge soundness with the computable
  extractor `Fri.extractPolynomial`. `Fri.fri_nonAdaptiveKnowledgeSoundnessWithResources_le`
  ([`Fri/MeasuredKnowledgeSoundness.lean`](ArkLib/ProofSystem/Fri/MeasuredKnowledgeSoundness.lean))
  proves straight-line knowledge soundness with that extractor and the per-kind instruction
  budget `Fri.extractCostBound`; `lake exe fri-extractor-runtime` runs the extractor program. The
  [extractor-efficiency design](docs/design/03a-extractor-efficiency.md) states what such budgets
  do and do not certify.
- **Batched FRI** ([`Fri/Batched/`](ArkLib/ProofSystem/Fri/Batched/)). The block
  `Fri.batchedFri` runs a batching round followed by FRI. `Fri.batchedFri_completeness` proves
  perfect completeness, `Fri.batchedFri_nonAdaptiveSoundness` proves soundness with error the
  batching error plus the FRI error, and `Fri.batchedFri_rbrKnowledgeSoundness` proves
  round-by-round knowledge soundness. Instances in
  [`Fri/Batched/Generators.lean`](ArkLib/ProofSystem/Fri/Batched/Generators.lean) cover
  affine-space, power and multilinear generators.
- **Binary Basefold**
  ([`ProofSystem/Binius/BinaryBasefold/`](ArkLib/ProofSystem/Binius/BinaryBasefold/)).
  In the interaction layer, `Binius.BinaryBasefold.basefold_rbrKnowledgeSoundness` proves
  round-by-round knowledge soundness. The legacy version includes perfect completeness,
  round-by-round knowledge soundness and ordinary knowledge soundness of the full protocol.
  Its main theorem is
  `Binius.BinaryBasefold.FullBinaryBasefold.fullOracleReduction_perfectCompleteness_and_knowledgeSoundness`.
  The full oracle reduction is a noncomputable specification.
- **Ring switching** ([`ProofSystem/RingSwitching/`](ArkLib/ProofSystem/RingSwitching/)): shared
  head, product-sumcheck and terminal phases.
  `RingSwitching.Packing.RingSwitch.perfectCompleteness_and_knowledgeSoundness` gives perfect
  completeness and knowledge soundness with error `bat.error + 2m / |C|`. It is instantiated at
  Binius's tensor profile and composed with Binary Basefold as FRI-Binius
  ([`Binius/FRIBinius/`](ArkLib/ProofSystem/Binius/FRIBinius/)):
  `Binius.FRIBinius.RingSwitch.fullReduction_perfectCompleteness_and_knowledgeSoundness` proves
  perfect completeness on exact encodings and ordinary knowledge soundness, obtained from
  round-by-round knowledge soundness through the proved guarded bridge
  `Verifier.GuardedForm.knowledgeSoundness_of_rbrKnowledgeSoundness`. The unrolled protocol of
  DP24 Construction 5.1 for `K = GF(2)`, in which the Binary Basefold sum-check is the ring-switching sum-check,
  is `Binius.FRIBinius.Unrolled.fullReduction_perfectCompleteness_and_knowledgeSoundness`, with
  error bound DP24 equation (43). The
  [consumer guide](docs/wiki/ring-switching-consumers.md) records the interfaces.
- **Spartan** ([`ProofSystem/Spartan/`](ArkLib/ProofSystem/Spartan/)): Spartan
  for R1CS on the interaction layer, written as one `protocol` block, `Spartan.spartan`.
  `Spartan.spartan_perfectlyComplete` and `Spartan.spartan_rbrKnowledgeSoundness` use the set
  of instance-witness pairs `Spartan.r1csRelation`. Over a finite field with uniform challenges,
  `Spartan.spartan_nonAdaptiveSoundness` and `Spartan.spartan_nonAdaptiveKnowledgeSoundness`
  give error `(4 ℓ_m + 2 ℓ_n + 1) / |R|`. The latter uses the unit decoder.
  `Spartan.spartan_nonAdaptiveKnowledgeSoundnessWithExtractor` gives the same bound for any
  decoder with `Spartan.spartanStraightLineExtractor`. The block takes power-of-two R1CS sizes.
  ArkLib deleted the legacy seven-stage oracle reduction (`Spartan.oracleReduction`).
- **Plonk** ([`ProofSystem/Plonk/`](ArkLib/ProofSystem/Plonk/)): the unblinded polynomial IOP
  of Plonk on the interaction layer, written as one `protocol` block, `Plonk.plonk`, for the wire
  relation `Plonk.wireRelation`, and `Plonk.plonkCircuit` for the circuit relation
  `Plonk.circuitRelation`. Over a finite field with `N` rows and uniform challenges:
  `Plonk.plonk_completeness`, with error `3N / |F|`; `Plonk.plonk_rbrKnowledgeSoundness`, with
  the error of each challenge node; `Plonk.plonk_nonAdaptiveSoundness` and
  `Plonk.plonk_nonAdaptiveKnowledgeSoundnessWithExtractor`, with error `(7N - 3) / |F|`; and the
  same theorems for `Plonk.plonkCircuit`. The prover, the verifier, the sampler and the extractors
  `Plonk.plonkExtractor` and `Plonk.plonkCircuitExtractor` are executable.
- **Toy problem** ([`ProofSystem/ToyProblem/`](ArkLib/ProofSystem/ToyProblem/)): Constructions 6.2
  and 6.9 of ABF26 on the interaction layer, written with the `protocol` notation. Proved:
  `ToyProblem.Spec.oracleReduction_perfectCompleteness`;
  `ToyProblem.Spec.oracleVerifier_rbrKnowledgeSoundness`;
  `ToyProblem.Spec.oracleVerifier_knowledgeSoundness_winningSetUpperBound`; the same for
  Construction 6.9. The prover, the verifier and the sampler are executable. The interleaved
  Reed–Solomon (IRS) instantiation in
  [`ToyProblem/Impl/IRS.lean`](ArkLib/ProofSystem/ToyProblem/Impl/IRS.lean) has executable
  straightline and round-by-round extractors, named in its knowledge-soundness theorems. These
  theorems bound probabilities only: the protocol has no measured extraction bound. The FRS
  instantiation in
  [`ToyProblem/Impl/FRS.lean`](ArkLib/ProofSystem/ToyProblem/Impl/FRS.lean) fixes reference
  parameters; its generator and encoders are noncomputable.
  `lake exe toyproblem-runtime` runs both protocols on a small IRS fixture.
- **KZG** ([`Commitments/Functional/KZG/`](ArkLib/Commitments/Functional/KZG/)): the scheme in
  additive notation over a field, with computable commitment, opening and verification. Proved:
  pointwise correctness (`KZG.verifyOpening_generateOpening`), and explicit reductions whose
  output wins VCVio's games pointwise in the trapdoor: `KZG.evalBindingReduction_wins` (evaluation
  binding to `TSDH.experiment`) and `KZG.FunctionBinding.functionBindingReduction_wins` (function
  binding to `ARSDH.experiment`, with `O(n + L)` group operations). Game-level bounds:
  `KZG.evalBinding_le_tsdh` and `KZG.functionBinding_le_arsdh` bound each binding game by the
  matching VCVio experiment run on the reduction, and `KZG.evalBinding_le_of_tsdh` and
  `KZG.functionBinding_le_of_arsdh` assume the hardness bound over an explicit adversary class.
  In the AGM, extractability and both binding games reduce computably to `(n, 1)`-PairingDLog
  with additive error `1 / |F|`, assuming a nonzero pairing value and a complete root finder.
  The reduction covers `n = 0`; CompPoly's finite-field root backend meets the root-finder
  contract under its splitter-validity hypothesis.
  In the Type 3 generic group model, `KZG.Generic.evalBinding_le_generic` and
  `KZG.Generic.functionBinding_le_generic` bound the existing games by
  `((n + 1) * (q + 2*n + 3) * (q + 2*n + 4) + 2) / |F|`, assuming only `e g₁ g₂ ≠ 0`, with no
  source-group surjectivity assumption. FKL translation and first-inconsistent-claim recovery
  use at most `q + n + 1`
  group operations, independently of the number of openings.
- **Hachi** ([`Commitments/Functional/Hachi/`](ArkLib/Commitments/Functional/Hachi/)): the
  nonrecursive opening argument, with coordinate-wise special soundness of each iteration
  (`ArkLib.Lattices.Ajtai.InnerOuter.hachi_iteration_coordinateWiseSpecialSoundWithEscape`) and a
  computable honest run. At the formalized parameter profile the inner Module-SIS target is
  trivially solvable, so the weak-binding reduction gives no concrete binding guarantee there
  (`Commitments/Functional/Hachi/Params.lean`).
- **STIR components** ([`ProofSystem/Stir/`](ArkLib/ProofSystem/Stir/)): the proximity gap
  (`STIR.proximity_gap`, Theorem 4.1 of [ACFY24stir]), out-of-domain sampling, quotienting and
  combination. The STIR protocol and its round-by-round soundness theorem are not yet formalized.

### Framework

- **Legacy-layer security theory**
  ([`OracleReduction/Security/`](ArkLib/OracleReduction/Security/)): completeness, soundness,
  knowledge soundness and round-by-round soundness notions; one round-by-round knowledge
  soundness notion under the default names `rbrKnowledgeSoundness` and
  `rbrKnowledgeSoundnessWith`, proved bridges from round-by-round to ordinary knowledge soundness
  for guarded verifiers (`GuardedBridges.lean`), guarded sequential composition and context
  lifting.
- **Coordinate-wise special soundness** and transcript trees, with computable tree-based
  extractors ([`CoordinateWiseSpecialSoundness/`](ArkLib/OracleReduction/Security/CoordinateWiseSpecialSoundness/),
  [`TranscriptTree/`](ArkLib/OracleReduction/Security/TranscriptTree/)).
- **Reusable components** ([`ProofSystem/Component/`](ArkLib/ProofSystem/Component/)): a
  witness-sending stage (`SendWitness.lean`) and a claim-reduction stage (`ReduceClaim.lean`).
- **Fiat–Shamir**. The [canonical transform](ArkLib/Interactive/FiatShamir/) preserves
  completeness in the random oracle model and transfers soundness and knowledge soundness
  from state restoration. The [duplex-sponge compiler](ArkLib/Interactive/FiatShamir/DuplexSponge/)
  works on general protocol trees and preserves perfect completeness for fixed and random
  sponges. ArkLib does not yet prove the random-sponge bound for sources with nonzero
  completeness error ([#1851](https://github.com/Verified-zkEVM/ArkLib/issues/1851)).
  The compiler transfers honest-verifier zero knowledge of the source reduction to single-proof
  adaptive zero knowledge under the sampler, codec, budget and stateless ambient-oracle conditions
  in ArkLib's adaptation of [CO25, Theorem 7.1]. For static codecs, ArkLib also adapts
  [CO25, Theorems 6.1 and 6.2] for soundness and knowledge soundness.
- **Interaction layer** ([`ArkLib/Interactive/`](ArkLib/Interactive/)): execution,
  soundness, round-by-round soundness, knowledge state functions and their composition, and
  state-restoration soundness and knowledge soundness on any protocol tree, with per-node errors
  and the bound `(Q + k) * error`. The game is an unsalted tree variant of the cited salted
  games. The adversary may interleave private coins with its oracle queries; a coin sampler that
  may fail has no counterpart. FRI consumes the knowledge state functions:
  `Fri.fri_rbrKnowledgeSoundness` proves round-by-round knowledge soundness, and
  [`Fri/MeasuredKnowledge.lean`](ArkLib/ProofSystem/Fri/MeasuredKnowledge.lean) defines
  `Fri.friMeasuredStages` and `Fri.friMeasuredKnowledgeStateFunction`, proves that their composed
  program computes `extractAlong`, and bounds its cost.
  `Fri.fri_nonAdaptiveKnowledgeSoundnessWithResources` proves straight-line knowledge soundness of
  FRI with that extractor and budget. WHIR uses the state-restoration theorems for knowledge
  soundness and Fiat–Shamir extraction. The old generic implementation that lived under
  `ArkLib/Interactive/Oracle/` was retired, and that path now holds current oracle modules; the
  [migration list](docs/design/interaction-layer/migration-list.md) records its replacements. The
  [interaction-layer status page](docs/design/00-current-status.md) has the details.
- **Measured extraction**: PolyFun's game-independent measured programs and declared instruction
  budgets (`PolyFun.PFunctor.Free.Cost.Measured`, with oracle-cost lemmas in
  `VCVio.OracleComp.QueryTracking.MeasuredProgram`), their
  [knowledge-soundness adapter](ArkLib/OracleReduction/Security/Resources.lean), and native measured
  stages for knowledge state functions
  (`Interactive/Security/RoundByRound/MeasuredExtraction.lean`).
  Composition (`MeasuredStages.programAlong`) preserves the named extractor and sums its stage
  budgets. FRI and WHIR both have measured straight-line knowledge soundness
  (`Fri.fri_nonAdaptiveKnowledgeSoundnessWithResources` and
  `Whir.whir_nonAdaptiveKnowledgeSoundnessWithResources`). WHIR also instantiates the
  measured state-restoration and Fiat–Shamir theorems
  ([D23](docs/design/interaction-rebuild/D23-resource-indexed-security.md)) in
  [`Whir/Protocol/MeasuredKnowledge.lean`](ArkLib/ProofSystem/Whir/Protocol/MeasuredKnowledge.lean).
  These two results remain open for FRI. The
  [extractor-efficiency design](docs/design/03a-extractor-efficiency.md) states their accounting scope.
- **Commitment games**: binding and extractability experiments that keep the oracle state left by
  setup ([`Commitments/Functional/Basic.lean`](ArkLib/Commitments/Functional/Basic.lean)).

## In progress

- **Rewinding knowledge soundness.** Implement the interaction-layer instance of VCVio's
  rewinding engine ([#1410](https://github.com/Verified-zkEVM/ArkLib/issues/1410)).
- **Akita.** A recursive lattice polynomial commitment with checkpoint extraction
  ([#1378](https://github.com/Verified-zkEVM/ArkLib/issues/1378)).
- **Reusable ring switching and Flock.** Interaction-layer reference-Flock conformance and the Flock
  instance used by leanerVM
  ([#1286](https://github.com/Verified-zkEVM/ArkLib/issues/1286),
  [leanerVM#3](https://github.com/Verified-zkEVM/leanerVM/issues/3)).
- **Binius.** The remaining Binius interfaces, rejection semantics and proofs
  ([#893](https://github.com/Verified-zkEVM/ArkLib/issues/893)).
- **STIR protocol.** Construction 5.2 and its round-by-round soundness (Lemma 5.4, Theorem 5.1),
  tied to a concrete prover and verifier
  ([#1292](https://github.com/Verified-zkEVM/ArkLib/issues/1292)).
- **BitZ.** The use of the CRT overflow bound in Round 2.
- **Group models.** ArkLib's side of the generic and algebraic group model consolidation in VCVio
  ([#1310](https://github.com/Verified-zkEVM/ArkLib/issues/1310)).

## Directions

- **Cryptographic compilation.** Turn oracle guarantees into commitment and opening obligations
  through the BCS transform, and connect protocols to concrete opening arguments, Merkle
  commitments and Fiat-Shamir transcripts. The
  [compiler design](docs/design/04-oracle-elimination-compiler.md) and
  [issue #627](https://github.com/Verified-zkEVM/ArkLib/issues/627) describe the approach.
- **Hachi recursion.** The recursive opening of [NOZ26] is not formalized, and an earlier
  unfinished implementation was removed. Any recursive opening would be new work; the
  [audit](docs/kb/audits/noz26-recursion-z-packing.md) records the obstacle.
- **Further protocols and properties.** WHIR, zero knowledge, pairing-based systems,
  Twist/Shout, IVC folding and a mechanized PCP theorem, as concrete clients require them.
- **Implementations.** Prove optimized algorithms agree with their specifications, exercise honest
  and rejecting runs, and measure actual workloads. Computable polynomials, fields and NTT kernels
  belong in [CompPoly](https://github.com/Verified-zkEVM/CompPoly); generic probability, oracle games
  and resource accounting in [VCVio](https://github.com/Verified-zkEVM/VCVio); interaction
  structure in [PolyFun](https://github.com/Verified-zkEVM/PolyFun).

## What counts as complete

A delivery names its theorem, hypotheses, concrete consumer and transitive axiom report. Keep
mathematical security, legacy-to-interaction correspondence, execution tests and compiled
implementation claims
distinct. The [axiom regression gate](docs/wiki/quickstart.md#filling-a-sorry-or-work-that-must-stay-axiom-clean)
rejects new admissions; a successful build or a deleted declaration alone does not close a proof
obligation.
