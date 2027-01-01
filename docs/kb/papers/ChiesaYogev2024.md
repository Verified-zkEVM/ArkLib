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
  - ArkLib/Interactive/BCS/Compiler.lean
  - ArkLib/Interactive/BCS/Completeness.lean
  - ArkLib/Interactive/BCS/Soundness.lean
  - ArkLib/Interactive/BCS/KnowledgeSoundness.lean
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
- The [state-restoration game][sr-game] (`srGame`) is a tree variant of the IP game of
  Definition 13.2.1 and the IOP game of Definition 23.2.1, on arbitrary protocol specs. A key is
  an input statement and a challenge node. The node records the prover messages before the
  challenge but not the earlier challenges. `srGame` has no salt field of its own. A salt is a
  prover message, and it changes every later key. Two protocol transforms add salts:
  - `p.salt S` ([salted protocol][salt-spec], [salted game][salt-sr]) inserts a salt of type
    `S c` right before each challenge node `c`. `Verifier.srSoundness_ignoreSalt` and
    `Verifier.srKnowledgeSoundness_ignoreSalt` bound its game by the round-by-round errors of
    `p`.
  - `saltedProtocol U δ p` ([DSFS salt][dsfs-salt]) sends one salt before the first move.
    `DuplexSponge.srSoundness_prependSaltVerifier` bounds its game by the round-by-round errors
    of `p`.

  On a fixed alternating schedule with `k` rounds, the game of `V.ignoreSalt S` specializes
  Definition 23.2.1 as follows. The key of the round-`i` challenge is the instance and the
  node after `Π₁, σ₁, …, Πᵢ, σᵢ`, which is the book's query `(x, (Π₁, …, Πᵢ), (σ₁, …, σᵢ))`
  to `rndᵢ`. The depth of the node identifies `i`, so one keyed oracle plays the role of the
  independent functions `rndᵢ`. A repeated key replays the cached answer, as a repeated query
  to `rndᵢ` does. The book's salts are bit strings of one size `s` in every round; `S c` may be
  any type. When every keyed prover query counts toward the budget `Q`, including a repeated
  one (`hcounts`), `Q` plays the role of the move budget `t`. The bound
  `Q * (⨆ c, ε c) + ⨆ path, ∑ c ∈ challengeNodesOn plainRoles p path, ε c` is at most
  `(Q + k) * e`, the form of Theorem 31.2.1 with `t = Q`. The final
  transcript carries its salts. The verifier reads each challenge at the key of the final salted
  prefix, as in step 3 of the book's game. Differences remain: the Lean game allows dependent
  trees, puts no salt before a trailing prover message, and states no bound on the instance size.
  No theorem proves the specialization.

  Construction 25.2.6 reduces the IP game of interactive BCS to this IOP game. It replaces the
  round-`j` salt `σⱼ` by `(rtⱼ, σⱼ)`, where `rtⱼ` is the round-`j` Merkle root. In Lean this is
  the game of `V.toPlain.ignoreSalt S'` with `S' c` the product of the root and salt types, so
  `Verifier.srSoundness_ignoreSalt` already bounds the target of that reduction.
  [CO25](CO25.md) Definitions 3.12–3.14 take a salt size for every round. In the remark before
  Theorem 3.18, CO25 writes the salt sizes for one `δ`-bit salt as `(δ, 0, …, 0)`.
  Construction 3.17 keys round `i` by `(x, τ, α₁, …, αᵢ)`. In `saltedProtocol U δ p`, the prover
  sends `δ` symbols from `U` before the first message. The salt lengths match for `U = Bool`.
  For a byte alphabet, `δ` symbols carry `8δ` bits.
  `DuplexSponge.srSoundness_prependSaltVerifier_uniform` gives the
  `(t + k) · ε` form of Theorem 31.2.1 for this game. Theorem 3.18 of CO25 transfers the
  state-restoration bound to canonical Fiat–Shamir. The comparison of key formats is informal.
- `Verifier.srSoundness` and `Verifier.srKnowledgeSoundness` state soundness and knowledge
  soundness in `srGame`, and the module that proves them cites Definitions 13.2.1–13.2.3. The
  extractors differ. Definition 13.2.3 fixes one time-bounded extractor for all salt sizes,
  instance bounds, budgets and deterministic provers. `Verifier.srKnowledgeSoundness` allows a
  different extractor at each budget, places no time bound on it, and gives it the completed
  view, the decoded output witness and both query logs.
- The [round-by-round module][sr-thm] proves, for `srGame`, bounds of the form of Theorems
  31.2.1 and 31.3.1 with `t = Q` (`Verifier.srSoundness_of_rbrSoundness_uniform`,
  `Verifier.srKnowledgeSoundness_of_rbrKnowledgeSoundness_uniform`), and a finer bound with
  per-node errors. The bounds correspond to the cited theorems, but no theorem derives the
  cited theorems from them. The game and the knowledge state function `F` share
  `outputRelation` and the fixed witness type `DecodedWit`. `KnowledgeStateFunction.srExtractor`
  runs backward extraction directly on the witness from the payload reader.
  `Verifier.srKnowledgeSoundnessWithExtractor_of_rbrKnowledgeSoundness_of_factors` covers a
  deterministic extractor of the prover-message form of Construction 31.3.2 under its `factors`
  premise. For every statement, transcript and witness `w` for which the verifier can accept an
  output `t` from some world state with `(t, w) ∈ outputRelation`, backward extraction on `w`
  must equal a given function of the statement and prover messages alone.
- The fixed-round module that modeled salted moves for oracle protocols was removed on
  December 12, 2026. It extracted backward along the transcript and proved, for its own game, the
  probability bound that corresponds to Theorem 31.3.1. It did not prove the extractor's running
  time, which Definition 23.2.3 requires. Its closed-oracle variant, in which the verifier's
  output includes output oracle data, has a partial counterpart: oracle verifiers enter the tree
  game through `OracleVerifier.toPlain`, and `Choreo.srKnowledgeSoundness_of_rbrKnowledgeSoundness`
  covers oracle protocols with uniform challenges. The plain verifier takes any `world`
  over the empty oracle specification with `[Nonempty world.State]`. The
  [correspondence note][sr-note] records both.

- The [design roadmap](../../design/05-roadmap.md) lists the remaining interaction-layer work.

[sr-game]: ../../../ArkLib/Interactive/Security/StateRestoration/Game.lean
[sr-thm]: ../../../ArkLib/Interactive/Security/StateRestoration/OfRoundByRound.lean
[sr-note]: ../audits/interaction-state-restoration-correspondence.md
[salt-spec]: ../../../ArkLib/Interactive/ProtocolSpec/Salt.lean
[salt-sr]: ../../../ArkLib/Interactive/Security/StateRestoration/Salt.lean
[dsfs-salt]: ../../../ArkLib/Interactive/FiatShamir/DuplexSponge/SaltedVerifier.lean

## Known Divergences From ArkLib

ArkLib has dependent interaction trees, output claims and virtual oracle interfaces, refined
message types, and explicit shared-state execution. The book's relevant IOP experiments use
fixed-round strings and precisely specified randomness and extractor observations. Some
differences are useful generalizations; others are missing specialization or compiler proofs.
The detailed comparison records which is which rather than assuming equivalence.

### Departures from Construction 24.1.1

ArkLib's [interactive BCS compiler](../../../ArkLib/Interactive/BCS/Compiler.lean) implements
a variant of [Construction 24.1.1][bcs-construction]. Public messages can select different
continuations. The statement contains the clear input oracle data. The source reduction has
no output oracles. Each oracle message uses a functional commitment with a fixed public
parameter. All commitment schemes share one ambient oracle. Typed tags can separate queries, but
establishing equivalence to the book's independent round oracles requires a separate proof.

The prover sends a single claims message followed by sequential, possibly interactive,
openings. The book requires coverage of the reads. ArkLib requires exactly the distinct reads
in first-read order for each oracle message. The verifier can therefore reject an authentic extra
answer, duplicate or permutation before making a world query. The opening protocol depends
on the query list. The compiler imposes no power-of-two restriction. A Merkle adapter may
impose one. The book's communication and hash counts need separate analysis for each adapter.

The book alternates roots and challenges. ArkLib keeps the source schedule, including
consecutive commitments and a final send with no following challenge. Even a path with no
committed oracle messages sends a unit claims message. An unread oracle message contributes an
empty batch. Queries to a single oracle message can select different answer types.

The book checks a decision bit. On success the compiled verifier returns the source
statement, and the prover retains its own statement and witness.
[Completeness](../../../ArkLib/Interactive/BCS/Completeness.lean) requires the statements
to agree and the witness to satisfy the output relation. Perfectly correct single openings preserve
the source completeness error for a lazy random oracle starting from any cache.

[Theorem 24.3.1 and Lemma 24.3.2][bcs-security] motivate
[adaptive soundness](../../../ArkLib/Interactive/BCS/Soundness.lean). The prover chooses the
input before interaction. The theorem allows arbitrary languages and charges a sum over
extraction games, including distinct alternatives under public choices. One game can handle
mutually exclusive oracle messages. The proof requires earlier verifier calls to preserve the selected
check's acceptance probability. It uses separate prover and verifier budgets. The batch
extraction game counts both disagreement with publication-time extraction and a change in
extraction at the final prover log. A single-opening bound need not transfer to batches in
a stateful world because rejection can skip checks and change the state seen by later claims.

The replay lemma `source_accepts_of_compiled_accepts` transfers acceptance in one direction
only, from the compiled verifier to the source verifier.

The [Merkle tests](../../../ArkLibTest/Interactive/BCS/Merkle.lean) bound the cost of one
check by the tree depth for ArkLib's unsalted commitment and by depth plus one for the
salted adapter. The extra call hashes the salted leaf.

[Straight-line knowledge soundness](../../../ArkLib/Interactive/BCS/KnowledgeSoundness.lean)
extends the interactive argument beyond Chapter 24. The source bound covers every record
the source prover can supply. The saved input selects the decoder, while the relation
and extractor use the actual input. The reduction records the actual input, compiled
transcript and prover output. The extractor reconstructs the source transcript from the
final prover log. The same extraction games account for disagreement and drift. State restoration
and noninteractive arguments are separate questions.

[bcs-construction]: https://github.com/hash-based-snargs-book/hash-based-snargs-book/blob/305fa3d9d19ee6dba135de64b3156d1760df8426/snargs-book.tex#L16994-L17059
[bcs-security]: https://github.com/hash-based-snargs-book/hash-based-snargs-book/blob/305fa3d9d19ee6dba135de64b3156d1760df8426/snargs-book.tex#L17341-L17425

## Source Access

- [Official book site](https://snargsbook.org/).
- [Pinned official TeX source](https://github.com/hash-based-snargs-book/hash-based-snargs-book/blob/305fa3d9d19ee6dba135de64b3156d1760df8426/snargs-book.tex).
- [Source metadata](../sources/ChiesaYogev2024/metadata.yml). No book artifact is vendored here.
