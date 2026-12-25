# Interaction-layer rebuild: design records

The rebuild replaces the current interaction layer (`ArkLib/Interactive/`) with a new
interaction layer built on one protocol tree and a lens signature. The generic theory lives
in PolyFun under `PolyFun/Interaction/TwoParty/Lens/`; the ArkLib specialization lives under
`ArkLib/Interactive/`. The legacy layer (`ArkLib/OracleReduction/`) stays in place for the
protocols that still use it.

The first milestone has three parts: an embedding of the legacy layer into the interaction
layer, Sumcheck written in the interaction layer, and a proof that the new Sumcheck is
equivalent to the embedded legacy Sumcheck at a stated observation (record D8).

Each record below states one design decision precisely enough to approve before the code that
implements it is written. A Lean block marked "intended, not existing" specifies work and is not
evidence that a declaration exists or that a theorem is proved. Some records also quote
implemented declarations, for example the statements in [D17](D17-fri.md) sections 5, 7 and 8.
The record names the modules that hold them, and the Lean source is the authority.

## Fixed premises

Every record assumes the following commitments.

- Challenges never change the protocol spec of the rest of the protocol, in plain or oracle protocols.
  Public prover messages may. Oracle messages never do.
- Nothing rejects early. The interaction runs every round and every composed stage; the verifier
  decides once, at the end.
- Verifiers are public-coin and passive: a sampler draws the challenges, and a decision runs
  after the interaction. Private-coin verifiers are out of scope.
- Fiat–Shamir applies to plain protocols only. Oracle protocols reach a non-interactive argument
  through BCS; nothing hashes a whole oracle message.
- Generic theory lives in PolyFun and ArkLib specializes it. No lens is used as a runtime
  conversion between two tree types.
- The current interaction layer is reference material only. No compatibility shims are added.

## Order of work

| PR | Repository | Content |
|---|---|---|
| PolyFun PR P | PolyFun | Adds the lens-based two-party API: signatures, uniform effect slots, run, composition, iteration, swap, and the transcript ledger |
| VCVio PR R | VCVio | Moves the PolyFun pin to P's merge revision |
| ArkLib PR A | ArkLib | Adds the new core: signatures, passive verifiers, oracle families, composition, security definitions; bumps VCVio to R |
| ArkLib PR B | ArkLib | Embeds the legacy layer and proves execution correspondence and security transfers |
| ArkLib PR C | ArkLib | Writes Sumcheck in the interaction layer and proves it equivalent to the embedded legacy Sumcheck |
| ArkLib PR D | ArkLib | Ports the remaining oracle and security support and tests, then removes the current interaction layer |
| PolyFun PR P-clean | PolyFun | Removes the superseded two-party API |
| VCVio PR R-clean | VCVio | Moves the PolyFun pin to P-clean's merge revision |
| ArkLib PR E | ArkLib | Moves the VCVio pin to R-clean's merge revision, closing the dependency chain |

The order is P, R, A, B, C, D, P-clean, R-clean, E. The first milestone's mathematics is
complete when C merges.

### Interface rework

Records D10, D11 and D12 propose a rework of the interfaces of the interaction layer
(`ArkLib/Interactive/`) as it is on `main`. Each PR stacks on the previous one and keeps every
downstream module building. Reworks 1 through 6 have merged; reworks 7 through 9 are planned. The
follow-up to Rework 6 drops the ambient oracle from oracle reductions
([implementation notes, entry 29](IMPLEMENTATION-NOTES.md#29-oracle-reductions-have-no-ambient-oracle)).

| PR | Content | Records | Status |
|---|---|---|---|
| Rework 1 ([#1698](https://github.com/Verified-zkEVM/ArkLib/pull/1698)) | Renames transcripts and prover strategies at fixed role assignments: `Transcript`, `OracleTranscript`, `ViewTranscript`, `ProverStrategy`, `Generic.*` | none | merged |
| Rework 2 | Plain verifier output types | D11 | merged (#1700) |
| Rework 3 | `verify` on one transcript; deletes `PlainView`, `toPlainView` and `View`; renames `decide` to `verify` | D11 | merged (#1701) |
| Rework 4 | Plain witnesses and prover outputs; the `Prover` function type; completeness without decoders | D11 | merged (#1702) |
| Rework 5 | Plain set relations replace `Relation`, `Relation.Family`, `pairWitness` and `sigmaCast`; plain extraction outcomes; measurable spaces inside the definitions | D10, D12 | merged (#1703) |
| Rework 6 | Oracle security through `OracleProtocolSpec.toPlain` and `OracleVerifier.toPlain` | D11 | merged (#1704, #1705) |
| Rework 7 | Resources on adversary and extraction models | D12 | planned |
| Rework 8 | Distinguisher and simulator interfaces for zero knowledge | D12 | planned |
| Rework 9 | Send-then combinator and public-coin wrappers | D11 | planned |

Rewinding (record D12, section 5) is a design note only; issue #1410 tracks its implementation.

## Records

| Record | Owns | Implemented by | Status |
|---|---|---|---|
| [D0](D0-tree-and-transcripts.md) | One protocol tree `FreeM P PUnit`, the lens signature into `rolePoly`, and the two transcript types `Path` and `PathAlong` (`Transcript` in the core) | P | Proposed: awaiting maintainer approval |
| [D1](D1-signatures-and-shape.md) | Plain and oracle positions, their signatures, and the rule that challenges and oracle payloads cannot select the continuation | A | Proposed: awaiting maintainer approval |
| [D2](D2-ownership-and-universes.md) | Ownership read from the signature, the universe policy, and role-free metadata | P, A | Proposed: awaiting maintainer approval; universe policy adopted 2026-11-25, migration pending |
| [D3](D3-transcript-indexed-state.md) | Which data is indexed by the full transcript, the verifier view transcript (`ViewTranscript s`), or the path of the protocol spec | P, A | Proposed: awaiting maintainer approval; D11 replaced its decision typing (#1701) |
| [D4](D4-paired-run-and-passive-verifier.md) | Uniform effect slots, the two run schedules and their exchange, the legacy slot correspondence, zero rounds, swap, and the passive verifier | P, A, B | Proposed: awaiting maintainer approval |
| [D5](D5-composition.md) | Sequential composition, its run laws, prefix decomposition, the end-decided composed verifier, and iteration | P, A | Proposed: awaiting maintainer approval |
| [D6](D6-oracle-access.md) | Oracle families along a completed path, the output oracle map (which may read the statement and the verifier view), and query routing | A, D | Proposed: awaiting maintainer approval; D11 replaced its path-indexed outputs (#1700) |
| [D7](D7-security-definitions.md) | Security experiments, adversary classes, admissibility, node-indexed errors, and transfer obligations | A, B, C, D | Proposed: awaiting maintainer approval |
| [D8](D8-legacy-equivalence-observation.md) | The common observation for legacy equivalence and the Sumcheck equivalence statement | B, C | Proposed: awaiting maintainer approval |
| [D9](D9-quantum-provers.md) | Which parties may be quantum, the quantum prover type, adversary models for the security notions, and what transfers to quantum provers | A (model argument); post-milestone quantum track | Proposed: awaiting maintainer approval |
| [D10](D10-relations-on-data.md) | Relations as plain sets, relations on oracle data or on oracle answers, the extensionality criterion, and promises as `L ∪ ¬A` | Rework 5 | Proposed: awaiting maintainer approval |
| [D11](D11-plain-interfaces-and-one-transcript.md) | Plain statement, witness and output types, `verify` on one transcript, the `Prover` type, send-then, and oracle security through `toPlain` | Reworks 2, 3, 4, 6, 9 | Proposed: awaiting maintainer approval |
| [D12](D12-resources-and-rewinding.md) | Resources and resource-typed errors on adversary and extraction models, zero-knowledge interfaces, realization certificates, and the rewinding design | Reworks 5, 7, 8; rewinding later (#1410) | Proposed: awaiting maintainer approval |
| [D13](D13-choreo.md) | One protocol description (`Choreo` over `Mode.Tree`), generic `RBRSoundnessTree`, `Choreo.erase`, sequential `bind` with `Agrees`, `StageChain` RBR composition, and Sumcheck | #1715–#1719, #1727 | Proposed: awaiting maintainer approval |
| [D14](D14-sumcheck-summands.md) | Summands of Sum-check (`Sumcheck.Summand`: public statement, oracles, `poly_fix`), one round, chain and set of security theorems for every summand, and the boundary with functional commitments, the compiler, code-presented summands and knowledge soundness | #1731 | Proposed: awaiting maintainer approval |
| [D15](D15-protocol-notation.md) | The names and docstrings of the `Choreo` and `VerifierComp` steps, and the `protocol` notation that writes a script one step per line | #1732 (renames), #1733 (notation) | Proposed: awaiting maintainer approval |
| [D16](D16-security-alongside-scripts.md) | Security proofs that follow a script line by line: bad events at challenge lines (`BadEventTree`), compiled into `RBRSoundnessTree`, with round-by-round and ordinary soundness for plain, oracle and `Choreo` verifiers | #1735 | Proposed: awaiting maintainer approval |
| [D17](D17-fri.md) | FRI and batched FRI as `protocol` blocks that call their rounds: the word history, the query program, completeness, and round-by-round soundness and soundness from per-challenge bad events | #1737 | Proposed: awaiting maintainer approval |
| [D18](D18-binary-basefold.md) | Binary Basefold as one `protocol` block of nested loops: departures from [DP24], perfect completeness, round-by-round soundness of a block, and the plan for round-by-round knowledge soundness from the legacy mathematics | branch `feat/binary-basefold-protocol` | Proposed: awaiting maintainer approval |
| [D19](D19-spartan.md) | Spartan for R1CS as one `protocol` block whose seven lines run its stages: the witness step, the zero-check round, two Sum-checks, the row values, the batching challenge and the final check; the read-back of the verifier's checks; perfect completeness, round-by-round soundness, round-by-round knowledge soundness, soundness, and knowledge soundness with a straight-line extractor, all composed from the stages | the Spartan PR stacked on #1756 | Proposed: awaiting maintainer approval |
| [D20](D20-plonk.md) | PLONK's unblinded polynomial IOP as one `protocol` block whose five lines run its stages: the wire oracle, the copy-constraint challenge, the grand product, the power batch and the quotient zero test; the stage contracts and the seam table; CompPoly's bounded-degree polynomials as oracles, completeness with an error from bad events, the reusable blocks over finite domains and a multiplicative subgroup, and the security theorems for the wire and circuit relations with the legacy error ledger | the CompPoly and ArkLib stack planned in D20, section 13 | Proposed: awaiting maintainer approval |
| [D21](D21-sumcheck-codecs.md) | Sum-check rounds generic in the codec (how the round polynomial travels, with `Node` points and `∞`) and the rule (the linear identity the verifier checks), with one soundness argument for every codec; the four axes of production sum-checks (codec, rule, summand, composition) and a plan of ten numbered PRs plus PRs 1b and 3b, each with its consumer | PR 1 of its section 9, then the later PRs of section 9 | Proposed: design choices accepted 2026-12-11 |
| [D22](D22-whir.md) | WHIR lane codes, stages and security | #1802 | Decided |
| [D23](D23-resource-indexed-security.md) | Resource-indexed security: one named extractor per notion, realized by a measured program within a cost bound in the query budget and the statement; the measured state-restoration and Fiat–Shamir forms, the cost parameter, and the interface of adversary cost classes | the PR that adds it | Proposed: awaiting maintainer approval |
| [D24](D24-zero-knowledge-whir.md) | Zero-knowledge WHIR on D22: hiding levels as lanes of an evaluable code, the mask claim as a linear claim, the code switch and the masked final step as scripts of D22's stages with a few new pieces, the direct output map of the code switch, and honest-verifier zero knowledge for oracle reductions | the PR that adds it | Proposed: awaiting maintainer approval |

For the first milestone's PRs (P to E above), a record is committed and approved before the PR
that implements it starts: D0, D2, D4 and D5 before P; D1–D7 before A; D8 before B's execution
theorem and before C.

## Terms

- **Legacy layer:** `ArkLib/OracleReduction/`, with fixed-length `ProtocolSpec n`.
- **Current interaction layer:** the frozen code under `ArkLib/Interactive/` and
  `ArkLib/ProofSystem/Sumcheck/Interaction/`, which the rebuild replaces.
- **Interaction layer:** the rebuilt layer under `ArkLib/Interactive/`.
- **Focal party / counterpart:** the two participants of a PolyFun two-party run. In ArkLib the
  prover is focal and the verifier's sampler is the counterpart.
- **Choreography (`Choreo`):** the single-source protocol description layer over ArkLib's
  `ProtocolSpec` and `OracleProtocolSpec` trees, which ArkLib defines over PolyFun's `FreeM` (`D13`). A
  plain-mode script projects to the honest prover, verifier and joint execution
  (`plainJointRun`). An oracle-mode script over a base scope projects to the honest prover,
  oracle verifier, `Accepts` certificate, plain erasure (`Choreo.erase`) and joint execution
  (`jointRun`).
