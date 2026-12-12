# D22. The WHIR family: lane codes, stages and compositions

**Status:** Decided: the design choices of section 9 are settled. PR 1 of section 8 is open.
**Implemented by:** PR 1 of section 8, then the later PRs of section 8.
**Scope:** One formalization of WHIR (ACFY24, Construction 5.1) on the interaction layer that also
states the variants deployed in practice: prime-field WHIR over a plain monomial basis, binary-field
WHIR over the novel basis, affine folds with overflow, and Ligerito. The record fixes the data
layer (lane codes, weights, linear claims), the transcript layer (a library of stage scripts) and
the security layer (one invariant, one lemma per stage, one theorem per composition).

Every Lean block in this record is intended, not existing. Names that exist on `main`
(`9863da872b`) are cited with their files. Facts about systems outside ArkLib come from a survey
written for this record that is not in the repository. Its research subagents read the pinned
sources of the systems named below; their file and line citations were not all reopened.

## 1. Goal

ArkLib should state each deployed WHIR verifier as it runs, with its messages, challenges and
checks in the order the code sends them, and prove its round-by-round knowledge soundness natively
on the interaction layer. One proof per stage should cover every system that uses the stage.
The main theorem of each instance should read like the instance's own security statement.

## 2. What varies across systems

The survey read the reference WHIR crate (`worldfnd/whir`), Plonky3's `p3-whir` (prime and
Boolean), OpenVM v2 (SWIRL), Pico 3, Ziren 2, SP1, LambdaVM, Airbender's release candidate,
ProveKit, leanVM, Flock, Ligerito and its implementations, and the BitZ papers and prototypes.
All of them fold `2 ^ k` lanes of an interleaved word by `k` Sum-check rounds, commit the folded
message on a new domain, and turn reads of the old word into linear claims on the new message.
They differ in these parameters.

| Axis | Options seen |
|---|---|
| Lane code | multilinear extension on the power curve (ACFY24, OpenVM, Pico); plain monomial coefficients (reference crate, Plonky3, SP1, Ziren, ProveKit); the novel basis over a binary field (leanVM, Flock, Plonky3 Boolean); other linear codes (Ligerito) |
| Probe basis | the same as the column reads, or a different one (Plonky3 probes the multilinear extension on the power curve while its reads use coefficients) |
| First word | one table; base-to-extension embedding; stacking, jagged layouts or concatenated roots read at one index |
| Round message | the Sum-check codecs of D21 |
| Fold | scalar; affine folds with a degree overflow (binary-field consumers); levels with `k = 0` |
| Out-of-domain samples | none (Ligerito, unique decoding); one block of probes then answers; alternating probe and answer |
| Query positions | i.i.d. with repeats; sorted and deduplicated; a uniform subset; stratified; full enumeration on small domains |
| Prover reply before batching | none; expected symbols (Ligerito); an introductory quadratic (Flock) |
| Batching | powers of one challenge; independent coefficients; an equality tensor over query ordinals; seeds drawn before, with, or after the positions |
| Final queries | each checked, or one random combination checked |
| Final residual | direct sum; a tail Sum-check; a deferred weight returned to the caller |

The main difference is transcript order, not algebra. A single code-switch script with a choice of
seed layout cannot express OpenVM, Ziren, Flock, LambdaVM or Plonky3.

## 3. Data layer (PR 1)

A level has `k` lane bits and `c` message bits. Its message is `m : Fin (2 ^ (k + c)) → F`, and
the lane bits are the lowest `k` bits of the index. Bits are little-endian, as in Spartan's
`Realization.tableEval`, and fixing the lowest variable to `a` sends `T` to
`j ↦ (1 - a) T(2j) + a T(2j+1)`, as `foldStep` in BinaryBasefold.

- **`EvaluableWeight F n`**: a table with an executable evaluator equal to its multilinear
  extension. Constructors: equality weights `eq z`, power-point weights `powEq ζ`, dense tables,
  sums, scalar multiples and restriction of the lowest variable.
- **`LaneCode F c ι`**: a column weight per position. Its encoder is
  `enc m x = ⟪colWeight x, m⟫`, so the verifier evaluates every column functional it needs.
- **`ProductEncoding`**: `enc m x = ∑ w, m w ∏ l, b (w_l) l (dom x)` with
  `b e l = coeff l e 0 + coeff l e 1 · P_l`, `P_l` of degree exactly `2 ^ l` and `coeff l`
  invertible. Its range is `ReedSolomon.code dom (2 ^ c)`, so every Reed–Solomon, Johnson and
  proximity-gap result on `main` applies. Three instances:

  | Instance | `P_l` | `b 0`, `b 1` | Encoding |
  |---|---|---|---|
  | `powLagrange` | `X ^ 2 ^ l` | `1 - P_l`, `P_l` | multilinear extension of `m` at `(x, x², x⁴, …)` |
  | `powMonomial` | `X ^ 2 ^ l` | `1`, `P_l` | `∑ w, m w · x ^ w` |
  | `novelMonomial` | normalized subspace polynomial `Ŵ_l` | `1`, `P_l` | additive NTT of `m` |

- **Interleaved level words**: `levelWord C k m x u = enc (lane u of m) x`. Reading the folded
  column at `x` gives the encoding of the folded message at `x` (`foldColumn_levelWord`). This is
  the identity that turns column reads into linear claims.
- **`LinearClaim`**: a weight and a value, with combination and its error identity.
- **Read-back to ACFY24**: for a linear weight, ACFY24's constrained Reed–Solomon code
  (`ReedSolomon.constrainedCode`, `ArkLib/Data/CodingTheory/ReedSolomon/Constrained.lean`) is the
  set of `powLagrange` encodings whose message satisfies the claim.

ACFY24's Construction 5.1 commits one Reed–Solomon word and folds it on fibers. It enters through a
fiber chart, an `OracleMap` from a word on `L` to the interleaved word on `L ^ (2 ^ k)` (PR 6).

General weights with a degree in the claimed value (ACFY24's `ŵ`) and masked claims for zero
knowledge are later extensions.

## 4. Transcript layer: stage scripts

Each stage is an `OracleScript` in the `protocol` notation of D15, with `eval_*` lemmas, over a
common round state: the level, the challenges so far, the running claim, the pending reads, and
the old and new oracles.

| Stage | Nodes | Parameter |
|---|---|---|
| `foldRound R` | message (codec), challenge | fold rule |
| `commit` | oracle, overflow message | next lane code |
| `oodBlock P s` | challenge tuple, answer tuple | probe |
| `oodSeq P s` | `s` × (challenge, answer) | probe |
| `positions S` | challenge | position sampler |
| `reply Q` | message | expected symbols or introductory quadratic |
| `batchSeed B` | challenge | batching schedule |
| `readColumns` | verifier queries | virtual fold of the read columns |
| `finalMessage` | message | |
| `finalCheck` | verifier step, optional challenge | per query or combined |
| `tail` | `Sumcheck.sumcheckWith` (`CodecLoop.lean:156`) | codec |
| `terminal` | verifier step | direct sum or deferred weight |

A system is a list of stages per level, composed with `Choreo` bind and `repeatUp`:

```text
ACFY24 level   = repeat k (foldRound scalar) ; commit ; oodBlock 1 ; positions+seed ; readColumns
Ligerito level = repeat k (foldRound scalar) ; commit ; positions subset ; reply symbols ;
                 batchSeed independent ; readColumns
leanVM level   = repeat k (foldRound affine) ; commit ; oodBlock 1 ; positions+seed ; readColumns
```

## 5. Security layer

Each parameter carries its laws: a fold rule its completeness identity, claim-root bound and
mutual-correlated-agreement bound; a probe its collision bound; a sampler its miss law for a fixed
bad set; a batching schedule its zero-evasion bound over the error vectors a prover can reach. The
invariant is the candidate list: for the current oracle, the messages whose encodings agree with
it on enough columns, each with the running claim. Each challenge-bearing stage has one
round-by-round lemma through `Choreo.oracleVerifier_rbrKnowledgeSoundness_of_badEvents`, generic
over its parameter's laws. A system's theorem is the composition, and its error function is built
with `repeatNodes` and `combineDraw` as `friRbrError` is, with read-back lemmas in the system's own
terms. Proximity-gap thresholds are hypotheses or per-instance certificates; no instance assumes
the general capacity conjecture.

## 6. Outside the opening

- **Ring switching** is one parametrized reduction before WHIR. Diamond–Posen, Binius, binius64,
  leanVM, Flock and Plonky3's bit openings differ only in the random map the verifier draws, and
  the error follows from that map. Its output is a weighted claim on the already committed table,
  which is WHIR's input. ArkLib has ring switching on the legacy layer
  (`ArkLib/ProofSystem/RingSwitching/`); the algebra ports and the security is proved natively.
- **BitZ** reduces a ring claim to a binary-field claim on the same packed oracle and composes
  before the opening the same way.
- **Prime fields** need no ring switch: extension challenges over base-field data are an embedding
  of the first word.

## 7. Siblings

STIR (quotient transition), FRI and BaseFold (linked query paths, already on `main`), zero-knowledge
WHIR (persistent mask claims) and interleaved column tests (Ligero, Vortex) are separate protocols.
They can share the data layer of section 3.

## 8. PR plan

| PR | Content | Depends on |
|---|---|---|
| 1 | Data layer of section 3 with runtime tests | `main` |
| 2 | Fold rules with their laws: scalar and two affine forms with overflow | 1 |
| 3 | Stage library of section 4 with `eval_*` lemmas and completeness | 2 |
| 4 | Laws: probe collisions, sampler miss laws, batching zero evasion | 1 |
| 5 | Candidate-list invariant and stage lemmas | 3, 4 |
| 6 | Instances: ACFY24 with the fiber chart (the index-based fold of #1669 becomes its query algorithm), leanVM, a second binary-field consumer | 5 |
| 7 | Ring switching on the interaction layer | 1 |
| 8 | Affine mutual-correlated-agreement bound with a free threshold | `main` |
| 9 | Further instances: Plonky3, the reference crate, OpenVM and Pico, Ligerito and Flock | 5 |

Issue #1753 maps onto this plan: its foldable-code items become lane codes and fold rules, its
linear constraint items PR 1, its out-of-domain and batching items PR 4, and its protocol items
PRs 3 to 6.

## 9. Design decisions

1. **Levels.** A level is a lane-interleaved word over a `LaneCode`. The three Reed–Solomon
   product encodings of section 3 are the instances. Construction 5.1 enters through the fiber
   chart. Other linear codes fit the interface, and no instance of one is planned here.
2. **Folds.** A fold rule is a parameter with laws (completeness identity, claim-root bound,
   mutual-correlated-agreement bound). Instances: the scalar fold and two affine folds with
   overflow.
3. **Claims.** Claims are linear, with executable weights, and a final weight can be returned to
   the caller instead of evaluated. For linear weights, ACFY24's constrained code is read back
   exactly (section 3). No surveyed system uses a weight that is nonlinear in the claimed value,
   so this plan does not formalize one.
4. **Decoding regime.** Security proofs use Johnson-bound list decoding from the first security
   PR. Unique decoding is the case of list size 1.
5. **Transcripts.** A library of stage scripts with one invariant. Each system is a composition
   of stages, not a choice of options in one script.
6. **Batching.** Each batching schedule is an explicit parameter (which power or coefficient
   multiplies which claim, and when the seed is drawn) with its own zero-evasion proof over the
   errors a prover can reach.
7. **Boundary.** WHIR starts from one weighted claim on one first word, which may be virtual (an
   `OracleMap` of committed oracles, as in batched FRI). Ring switching, BitZ, base-to-extension
   embeddings, stacking and claim batching are reductions before it.
8. **Exactness.** Each instance models its verifier's transcript as the code runs it: stage
   order, samplers and coefficients. Hashing, nonce placement and grinding stay in the
   Fiat–Shamir compiler.
9. **Bit order.** Lane bits are the lowest bits and are folded first. A system that rotates
   variables does so inside its weight evaluator.
10. **Sum-check rounds.** Round messages use the codecs of D21; each instance picks the codec its
    verifier uses, and the tail stage is `Sumcheck.sumcheckWith`.
