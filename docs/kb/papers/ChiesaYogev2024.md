---
kind: paper
bibkey: ChiesaYogev2024
title: "Building Cryptographic Proofs from Hash Functions"
year: 2024
bib_source: blueprint/src/references.bib
source_metadata: ../sources/ChiesaYogev2024/metadata.yml
status: investigated
canonical_url: https://snargsbook.org/
related_concepts:
  - interactive-oracle-proofs
related_modules:
  - ArkLib/Interactive/ProtocolSpec.lean
  - ArkLib/Interactive/Security/Composition/Soundness.lean
  - ArkLib/OracleReduction/Security/RoundByRound.lean
  - ArkLib/ProofSystem/Sumcheck/Loop.lean
---

# ChiesaYogev2024

## At A Glance

Alessandro Chiesa and Eylon Yogev's *Building Cryptographic Proofs from Hash Functions* is a
required long-term coverage target for ArkLib's interaction framework. The ambition is to
formalize the book in ArkLib's language, including its more general reductions and dependent
interfaces. It is not enough to reuse the book's terminology for a different security experiment.

The repository bibliography retains its 2024 key. The comparison below uses version 1.2 of
March 25, 2026, at the pinned source revision in the metadata.

## What ArkLib Uses From This Paper

The book provides concrete security experiments and a modular route from oracle proofs to
hash-based arguments: round-by-round and state-restoration security, interactive compilation
using commitments, hash-chain Fiat-Shamir, and knowledge extraction with explicit losses.
It also covers material outside this route, including zero knowledge, preprocessing and witness
indistinguishability. Whole-book coverage remains an ambition, not a completed theorem inventory.

The [detailed comparison and research notes](../audits/chiesa-yogev-interaction.md) distinguish
source definitions, implemented results, proposed bridges and unanswered design questions.

## Main ArkLib Touchpoints

- [Native interaction protocols](../../../ArkLib/Interactive/ProtocolSpec.lean) and the runtime
  results of [composition soundness](../../../ArkLib/Interactive/Security/Composition/Soundness.lean)
  supply execution and reduction semantics, including persistent oracle state.
- [Sum-check soundness](../../../ArkLib/ProofSystem/Sumcheck/Loop.lean) is an
  ordinary-security client, not yet a formalization of the book's whole security pipeline.
- [Legacy round-by-round security](../../../ArkLib/OracleReduction/Security/RoundByRound.lean)
  has one fixed-prefix notion; #1413 and #1421 removed the execution-averaged and one-shot
  variants. Its knowledge variant needs separate access and timing comparisons.
- [Legacy transcript-tree extraction](../../../ArkLib/OracleReduction/Security/TranscriptTree/Composition.lean)
  contains reusable mathematical composition results, distinct from an efficient tree-finding
  algorithm with black-box prover access.
- The [state-restoration game][sr-game] (`srGame`) is an unsalted tree variant of the IP game
  of Definition 13.2.1 and the IOP game of Definition 23.2.1, on arbitrary protocol specs. Both
  cited games key each challenge by a prefix that includes a separate prover-chosen salt field
  per round. The prover may reuse a salt or choose it from earlier answers, and two moves that
  differ only in salt can receive different answers there. `srGame` adds no salt: a key is an
  input statement and a challenge node. At a fixed input and fixed preceding prover messages, a
  salt outside the messages cannot change the key. A salt encoded in a prover message changes
  every later key. On the alternating tree of the cited protocol's messages and challenges, with
  a fixed number of rounds, the same inputs and alphabets, and empty salts, the keys correspond
  one to one, but no theorem proves that `srGame` specializes to the cited games.
  [CO25](CO25.md) Definitions 3.12–3.14 are salted in the same way.
- `Verifier.srSoundness` and `Verifier.srKnowledgeSoundness` state soundness and knowledge
  soundness in `srGame`, and the module that proves them cites Definitions 13.2.1–13.2.3. The
  extractors differ. Definition 13.2.3 fixes one time-bounded extractor for all salt sizes,
  instance bounds, budgets and deterministic provers. `Verifier.srKnowledgeSoundness` allows a
  different extractor at each budget, places no time bound on it, and gives it the completed
  view, the converted output witness and both query logs.
- The [round-by-round module][sr-thm] proves, for `srGame`, bounds of the form of Theorems
  31.2.1 and 31.3.1 with `t = Q` (`Verifier.srSoundness_of_rbrSoundness_uniform`,
  `Verifier.srKnowledgeSoundness_of_rbrKnowledgeSoundness_uniform`), and a finer bound with
  per-node errors. The bounds correspond to the cited theorems, but no theorem derives the
  cited theorems from them. The knowledge theorems also need a compatibility premise `hrel` on
  the terminal decoder. A deterministic extractor of the prover-message form of Construction
  31.3.2 is covered by
  `Verifier.srKnowledgeSoundnessWithExtractor_of_rbrKnowledgeSoundness_of_factors` under its
  `factors` premise. Whenever decoding succeeds and the verifier accepts with an output related to
  the decoded witness, backward extraction must equal a given function of the statement and the
  prover messages alone.
- No theorem treats a game with a separate prover-chosen salt field per round. The fixed-round
  module that modeled salted moves for oracle protocols was removed on December 12, 2026. It
  extracted backward along the transcript and proved, for its own game, the probability bound that
  corresponds to Theorem 31.3.1. It did not prove the extractor's running time, which
  Definition 23.2.3 requires. Its closed-oracle variant, in which the verifier's output includes
  output oracle data, has a partial counterpart: oracle verifiers enter the tree game through
  `OracleVerifier.toPlain`, and `Choreo.srKnowledgeSoundness_of_rbrKnowledgeSoundness` covers oracle
  protocols with uniform challenges and no world oracle. The [correspondence note][sr-note]
  records both.

- The [design roadmap](../../design/05-roadmap.md) lists the remaining interaction-layer work.

[sr-game]: ../../../ArkLib/Interactive/Security/StateRestoration/Game.lean
[sr-thm]: ../../../ArkLib/Interactive/Security/StateRestoration/OfRoundByRound.lean
[sr-note]: ../audits/interaction-state-restoration-correspondence.md

## Known Divergences From ArkLib

ArkLib has dependent interaction trees, output claims and virtual oracle interfaces, refined
message types, and explicit shared-state execution. The book's relevant IOP experiments use
fixed-round strings and precisely specified randomness and extractor observations. Some
differences are useful generalizations; others are missing specialization or compiler proofs.
The detailed comparison records which is which rather than assuming equivalence.

## Source Access

- [Official book site](https://snargsbook.org/).
- [Pinned official TeX source](https://github.com/hash-based-snargs-book/hash-based-snargs-book/blob/305fa3d9d19ee6dba135de64b3156d1760df8426/snargs-book.tex).
- [Source metadata](../sources/ChiesaYogev2024/metadata.yml). No book artifact is vendored here.
