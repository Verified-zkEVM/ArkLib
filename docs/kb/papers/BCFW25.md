---
kind: paper
bibkey: BCFW25
title: "Linear time accumulation schemes"
year: "2025"
bib_source: blueprint/src/references.bib
canonical_url: https://eprint.iacr.org/2025/753
source_metadata: ../sources/BCFW25/metadata.yml
status: investigated
related_concepts:
  - reed-solomon-proximity
related_modules:
  - ArkLib/Data/CodingTheory/ExtensionCodes.lean
  - ArkLib/OracleReduction/Security/RoundByRound.lean
  - ArkLib/Interactive/Security/RoundByRound/KnowledgeSoundness.lean
  - ArkLib/ProofSystem/Fri/Knowledge.lean
  - ArkLib/ProofSystem/Fri/Batched/Knowledge.lean
  - ArkLib/ProofSystem/Fri/ExtractionCost.lean
  - ArkLib/ProofSystem/Fri/MeasuredKnowledge.lean
---

# BCFW25

## At A Glance

`BCFW25` is Bünz–Chiesa–Fenzi–Wang, *Linear-Time Accumulation Schemes*, ePrint 2025/753.
Its subject is accumulation (proof-carrying data) with a linear-time accumulation prover.

The directly formalized result is `BCFW25` **Lemma D.3**, the statement that an extension code
has the same list size as the interleaved base code, which `ABF26` restates as Lemma 2.21.
The paper's WARP knowledge framework also provides a close structural precedent for ArkLib's
witness-indexed states and backward extraction. This does not mean that the accumulation
scheme or its compiler theorem has been formalized.

## What ArkLib Uses From This Paper

- **Definitions 4.1-4.2 and Appendix B.** The interaction layer's `KnowledgeStateFunction` and
  `rbrKnowledgeSoundness` generalize Definitions 4.1–4.2 and cite them. The
  [source crosswalk](../audits/interaction-literature-map.md#arc-warp-and-the-librarys-actual-knowledge-notion)
  records the fixed-prefix bad event, endpoint laws, extractor observations and computational
  requirements. At `ace55c3e29`, the legacy code cited ABF26 A.5 instead; a structural match to
  WARP does not by itself establish historical authorship of a code change. Appendix C's
  comparison carries an extractor-consistency premise and is not an unconditional equivalence.
- **Lemma D.3 (extension-code list size).** Formalized as
  `CodingTheory.lambda_extensionCode_eq_lambda_interleaved`:
  `Λ(C_F, δ) = Λ(C_B^{⋈e}, δ)`, both sides being `ListDecodability.Lambda` (the sup over centers),
  both normalized by the block length `n` — never by `n·e`. The proof is a genuine blockwise
  isometry: `Equiv.piCongrRight (fun _ ↦ φ)` combined with Mathlib's `hammingDist_comp`.
- **§D.2's extension-field presentation setup**, which `ABF26` Definition 2.19 packages and ArkLib
  implements as `CodingTheory.ExtensionFieldPresentation` (`ψ = algebraMap`, `φ = basis.equivFun`,
  `e = Module.finrank B F`), together with the notion of a *systematic* presentation
  (`IsSystematic`).

## Main ArkLib Touchpoints

- [Legacy security](../../../ArkLib/OracleReduction/Security/RoundByRound.lean): `WitMid`,
  `extractMid`, `KnowledgeStateFunction`, and the fixed-prefix `rbrKnowledgeSoundness`.
  #1421 deleted the averaged variant.
- [Interaction-layer round-by-round security](../../../ArkLib/Interactive/Security/RoundByRound/KnowledgeSoundness.lean):
  `KnowledgeStateFunction` and `rbrKnowledgeSoundness`, with witness carriers that read the whole
  prefix. The salted state-restoration game of Definitions B.1 and B.2, with a separate
  prover-chosen salt field per round, has no dedicated counterpart. The fixed-round module that
  modeled salted moves was removed on December 12, 2026. It used the backward extraction of
  Construction B.5 and proved, for its own game, the probability bound that corresponds to
  Theorem B.4, but not the theorem's bound on extraction time. The
  [state-restoration game][bcfw-sr-game] on arbitrary protocol specs adds no salt of its own. A
  protocol can carry a salt in its prover messages, and the salt is then part of every later key,
  but no theorem treats a separate prover-chosen salt field per round. For this tree variant of
  the game, `Verifier.srKnowledgeSoundness_of_rbrKnowledgeSoundness_uniform` in
  [`OfRoundByRound.lean`][bcfw-sr-thm] proves the error bound of Theorem B.4, without its
  extraction time. It is not a proved
  specialization of the paper's experiment. With the named extractor
  `KnowledgeStateFunction.srExtractor`, which runs the backward maps along the completed
  transcript as in Construction B.5, the bound is
  `Verifier.srKnowledgeSoundnessWithExtractor_of_rbrKnowledgeSoundness`. Its witness interface is
  narrower: one input witness type and a decoded output witness. The closed-oracle form has a
  partial counterpart through `OracleVerifier.toPlain` and
  `Choreo.srKnowledgeSoundness_of_rbrKnowledgeSoundness`. See the
  [correspondence note](../audits/interaction-state-restoration-correspondence.md).

  [bcfw-sr-game]: ../../../ArkLib/Interactive/Security/StateRestoration/Game.lean
  [bcfw-sr-thm]: ../../../ArkLib/Interactive/Security/StateRestoration/OfRoundByRound.lean

- [FRI round-by-round knowledge soundness](../../../ArkLib/ProofSystem/Fri/Knowledge.lean):
  `Fri.fri_rbrKnowledgeSoundness` instantiates the interaction-layer definition for FRI,
  with the computable extractor `Fri.extractPolynomial`. The
  [FRI design record, section 8.4](../../design/interaction-rebuild/D17-fri.md#84-relation-to-bcfw25-definitions-41-and-42)
  maps the theorem to Definitions 4.1–4.2.
- [Batched FRI round-by-round knowledge soundness](../../../ArkLib/ProofSystem/Fri/Batched/Knowledge.lean):
  `Fri.batchedFri_rbrKnowledgeSoundness` instantiates the same definition for batched FRI,
  with a noncomputable extractor for the batching round. The
  [FRI design record, section 9.4](../../design/interaction-rebuild/D17-fri.md#94-knowledge-soundness)
  describes the proof.
- [FRI measured knowledge state function](../../../ArkLib/ProofSystem/Fri/MeasuredKnowledge.lean):
  `Fri.friMeasuredKnowledgeStateFunction` names a state function for FRI with a guarded
  query leaf and gives it stage programs over the arithmetic instruction set. Along every
  transcript the composed extraction program costs at most `extractCostBound n s d d` for each
  kind of instruction
  ([FRI design record, section 8.7](../../design/interaction-rebuild/D17-fri.md#87-the-measured-state-function)).
- [FRI knowledge soundness with a measured extractor](../../../ArkLib/ProofSystem/Fri/MeasuredKnowledgeSoundness.lean):
  `Fri.fri_nonAdaptiveKnowledgeSoundnessWithResources` proves straight-line knowledge soundness
  of FRI under fresh uniform challenges, with the extractor of that state function. A named
  program realizes the extractor, and every execution path of that program costs at most
  `extractCostBound n s d d` for each kind of instruction.
- [`ArkLib/Data/CodingTheory/ExtensionCodes.lean`](../../../ArkLib/Data/CodingTheory/ExtensionCodes.lean)
  — `ExtensionFieldPresentation`, `IsSystematic`, `extensionEncode`, its `F`-linear-map packaging,
  systematic identity and range bridge, `extensionCode` / `extensionCodeSubmodule`, presentation
  independence, DP25 distance preservation, and `lambda_extensionCode_eq_lambda_interleaved`.

## Version Notes

- **Key normalization.** The coding-theory key is `BCFW25`; `WARP` is an existing bibliography
  alias for the same paper, with this page as its shared landing page. Do not use `BuenzCFW25`.
  A citation key with
  no `references.bib` entry makes `scripts/kb/extract_lean_citations.py` drop the entire citing
  file from the citation map, so a single bad spelling silently loses a file's whole citation
  record. The same applies to the Diamond–Posen result cited alongside it, which is `DP25`.
- Tracked as ePrint 2025/753. Two reference copies exist locally:
  `~/abf26-refs/bcfw25.pdf` (build date 2025-05-28) and `~/abf26-refs/BuenzCFW25.pdf` (build date
  2026-06-18). Appendix numbering (`D.2`, `D.3`) was checked against the later copy. Note the
  PDF title is *Linear-Time Accumulation Schemes*; the BibTeX `title` field is unhyphenated.
- The October 3, 2026 interaction audit inspected the 76-page revision with a June 17, 2026
  cover date and June 18, 2026 ePrint metadata. Its exact PDF hash is in the source metadata.

## Known Divergences From ArkLib

- **The `δ ∈ (0,1)` window is not enforced, and need not be.** Lemma D.3 is true at `δ = 0` and
  `δ ≥ 1` as well; the isometry argument never uses the window. Accordingly
  `lambda_extensionCode_eq_lambda_interleaved` carries no hypothesis on `δ`.
- **Both the encoder and image formulations are present.** `extensionEncode` states D2.20 at
  encoder level and `extensionEncodeLinearMap` proves that it is the asserted `F`-linear code map;
  `extensionEncode_comp_algebraMap` proves the §D.2 identity `C_F(ψ ∘ v) = ψ ∘ C_B(v)`, and
  `range_extensionEncode` connects its image to `extensionCode`. The image-level form
  `mem_extensionCode_comp_algebraMap_iff` is retained as a reusable consequence.
- **The §D.2 identity does not need a systematic presentation.** Both statements above are
  proved for an *arbitrary* presentation, where the printed remark (and ABF26's remark after
  D2.20) assumes systematicity. The mechanism: `φ_j(ψ x) = x · φ_j(1)` for every `j`, so the
  `j`-th coordinate row of an embedded message is the rescaling `φ_j(1) • v`, and `B`-linearity
  of the base encoder moves that scalar through `encode`; the reverse direction rescales by
  `φ_j(1)⁻¹` at any `j` with `φ_j(1) ≠ 0`, and one exists because `1 ≠ 0` in `F`.
  Systematicity only specialises the scalars to `(1, 0, …, 0)`. `IsSystematic` is kept for
  fidelity to the source, with no consumer.
- **The extension code provably does not depend on the presentation.**
  `extensionCodeSubmodule P C_B = Submodule.span F ((fun c i ↦ algebraMap B F (c i)) '' C_B)`
  (compiled), from which `extensionCode P C_B = extensionCode P' C_B` for any two presentations
  `P`, `P'`. So the `ExtensionFieldPresentation` apparatus is optional for Definition 2.20, and
  the long hand proof of `F`-scalar closure (`extensionCode_smul_mem`) is a one-liner from
  `Submodule.span`. These facts are exposed as `extensionCode_eq_span` and
  `extensionCode_presentation_independent`.
- **Mathlib overlaps, resolved.** `ExtensionFieldPresentation.coord` is a `noncomputable abbrev`
  for `Module.Basis.coord`, with `coord_eq_basis_coord` as the `rfl` witness, so the "no parallel
  implementation" claim now holds for `coord` as well as for `ψ` (`algebraMap`, injective by
  `FaithfulSMul.algebraMap_injective`) and `φ` (`Basis.equivFun`). Additivity and `B`-linearity
  of the coordinate maps are Mathlib's `map_add`/`map_smul` on the underlying `LinearMap`; no
  ArkLib restatements exist or are needed.
- The statement uses `Code.interleavedCodeSet` raw rather than the equivalent `C ^⋈ κ` notation;
  the underlying object is the right one, so this is cosmetic.
- **FRI round-by-round knowledge soundness is an instance of ArkLib's unmeasured, per-radius
  variant of Definitions 4.1–4.2, not of the definitions themselves.** `Fri.fri_rbrKnowledgeSoundness` inherits the general differences listed in
  the "Differences from the papers" section of
  [`KnowledgeSoundness.lean`](../../../ArkLib/Interactive/Security/RoundByRound/KnowledgeSoundness.lean).
  For FRI they have these consequences:
  - *Endpoints.* Conditions 1 and 3 hold in one direction each, through the typed maps
    `extractRoot` and `extractLeaf`. The root state of the state function that the proof builds is
    exactly the input relation, but the theorem is an existential and does not export this. At the
    leaf only the forward direction holds. The query round's leaf state can be true on a rejected
    transcript, for example when the extracted polynomial is close to the input word but a sampled
    fold check fails.
  - *Radius.* The theorem fixes one `δ` (and one `θ`), and each instance has its own state
    function. Definition 4.2 asks for one state function and extractor for every radius in its
    range `0 < δ < δ⋆`. The input
    relation uses strict distance `< δ`, where the paper's bound is closed.
  - *Timing.* The theorem is an existential over a state function whose maps carry no time bound.
    The query round's leaf algorithm has an operation bound as a measured program over the
    arithmetic instruction set: `Fri.extractProgram` returns `extractPolynomial`, and
    `Fri.profileArithmetic_extractProgram_le` bounds its instructions, scan and
    interpolation together, for each kind. The state function of the theorem does not carry this
    budget. The measured state function `Fri.friMeasuredKnowledgeStateFunction` carries
    it. It pairs the named state function `Fri.friKnowledgeStateFunction`, whose leaf has a
    guard on the size of the final polynomial that does not change the knowledge relation, with
    the stage programs `Fri.friMeasuredStages`. The other stages are free, and along every
    transcript the composed extraction program costs at most `extractCostBound n s d d`.
    Definition 4.2 bounds the extractor's running time at each round. The count covers declared
    arithmetic instructions only. `Fri.fri_nonAdaptiveKnowledgeSoundnessWithResources` states
    straight-line knowledge soundness of FRI with this extractor and budget, and no theorem states
    round-by-round knowledge soundness with this time bound. A state-restoration knowledge theorem
    for FRI with this extractor is intended, not existing. The Choreo state-restoration theorem has
    no measured form yet.
- **Batched FRI round-by-round knowledge soundness is an instance of the same per-radius variant,
  with a noncomputable batching extractor.** `Fri.batchedFri_rbrKnowledgeSoundness`
  inherits the endpoint, per-radius and timing differences listed above for FRI, with one change
  to the radius: the batched input relation `batchedProximityRelation` uses closed joint distance
  `≤ δ`, and only the intermediate FRI relation at the combined word uses strict distance `< δ`.
  At the batching round, its leaf map picks a
  witness for the original words with `Classical.epsilon`, independently of the seed and of the
  output witness. BCFW25's construction instead recovers the witness by erasure correction on the
  agreement set of the output witness and relies on mutual correlated agreement. ArkLib's seed
  bound needs only ordinary correlated agreement (`caError`), and its extractor carries no
  running-time bound.

## Open Formalization Gaps

- **The accumulation scheme itself remains unformalized.** The linear-time accumulation
  prover and its security have no completed ArkLib counterpart. The Appendix D coding result
  and the structural knowledge-state precedent should be distinguished from such a theorem.
  Accumulation would require development at the `ProofSystem`/`Commitments` layer.
- **An exact WARP specialization remains open.** The interaction layer's
  `KnowledgeStateFunction` permits witness transformations across prover moves and has one-way
  root and leaf laws. Its backward maps carry no time bound; measured extraction counts declared
  instructions only. Recovering Definitions 4.1–4.2 and the source's extraction-time accounting
  requires explicit bridge theorems.

## Source Access

- Source metadata: [`../sources/BCFW25/metadata.yml`](../sources/BCFW25/metadata.yml)
- Public reference: [`blueprint/src/references.bib`](../../../blueprint/src/references.bib)
