# D11. Plain interfaces and one transcript

**Status:** Proposed: awaiting maintainer approval.
**Implemented by:** Interface reworks 2 (plain outputs), 3 (one-transcript verify), 4 (plain
witnesses and prover outputs), 6 (oracle security through `toPlain`) and 9 (send-then); see the
order of work in the [README](README.md#interface-rework).

Names follow PR #1698 (`Transcript`, `OracleTranscript`, `ViewTranscript`, `ProverStrategy`,
`Generic.*`). On `main` the same objects are still called `Readable.*`, `Prover` and
`Transcript roles`. Lean blocks marked "intended, not existing" specify work; the other blocks
quote `main`.

## Decision

### 1. Plain output types (rework 2)

A verifier's output statement type and an oracle verifier's output oracle bundle no longer
depend on the shape path:

```lean
-- intended, not existing (ArkLib/Interactive/Verifier.lean, Oracle/Verifier.lean)
structure Verifier (ambient : OracleSpec ι) (protocol : Protocol) (StmtIn StmtOut : Type)
structure OracleVerifier (ambient : OracleSpec ι) (protocol : OracleProtocol)
    (StmtIn StmtOut : Type) (inputOracles outputOracles : OracleBundle)
```

On `main` they are `StmtOut : Path protocol → Type` (`ArkLib/Interactive/Verifier.lean:53`) and
`outputOracles : Path protocol → OracleBundle` (`ArkLib/Interactive/Oracle/Verifier.lean:102`).
Output languages become `Set StmtOut` and output relations `Set (StmtOut × WitOut)` (record D10).

Sequential composition keeps a suffix protocol that depends on the prefix path,
`protocol₂ : Path protocol₁ → Protocol`, and a family of suffix verifiers
`V₂ : (path₁ : Path protocol₁) → Verifier ambient (protocol₂ path₁) StmtMid StmtOut`. The
composed verifier has output `StmtOut`. Since no output type is indexed by a path any more,
`splitFamily` and `OracleVerifier.splitOutputs` (`ArkLib/Interactive/Composition.lean:230` and
`:756`) go away.

**The one remaining path index.** The composition theorems for a dependent suffix
(`appendDep`, an intended name; nothing by that name exists on `main`) take an intermediate
relation indexed by the prefix path, `relMid : Path protocol₁ → Set (StmtMid × WitMid)`. Which
intermediate claims are true can depend on the branch the prefix took, because the suffix
protocol does. The intermediate statement type itself is plain. A protocol whose output
statement depends on a public message returns a sigma type over that message, or is written
with the send-then combinator of section 4.

### 2. Verify on one transcript (rework 3)

The decision takes one transcript, and the second commit of rework 3 renames `decide` to
`verify`:

```lean
-- intended, not existing
verify : StmtIn → Transcript protocol → OptionT (OracleComp ambient) StmtOut

-- oracle verifier
verify : StmtIn → (v : ViewTranscript protocol) →
  OptionT (OracleComp (ambient + (pathBundle inputOracles protocol v.path).spec)) StmtOut
outputMap : StmtIn → (v : ViewTranscript protocol) →
  OracleMap (pathBundle inputOracles protocol v.path) outputOracles
```

`PlainView`, `toPlainView` and `View` (`ArkLib/Interactive/Protocol.lean:204` and `:208`; the
oracle `View` in `ArkLib/Interactive/Oracle/Protocol.lean`) are deleted, with their `split`
forms. The forms on `main` that already take one transcript, `Readable.Verifier.decide` and
`Readable.OracleVerifier.decide` (`ArkLib/Interactive/Verifier.lean:79`,
`ArkLib/Interactive/Oracle/Verifier.lean:130`), become the library forms.

The oracle verifier's query spec is indexed by `v.path`, the path of the view, while a run
answers oracle queries from the oracles on the full transcript's path `tr.path`. The two are
equal by `path_mapMoves` (`ArkLib/Interactive/Transcript.lean:135`), but not definitionally.
Exactly one definition transports the run's oracle implementation along that equation, and one
helper runs a decision against it. Every other statement reaches the transport through the
helper's equations.

A plain verifier needs no transport: its spec does not depend on the transcript.

### 3. Plain witnesses and prover outputs (rework 4)

```lean
-- intended, not existing (ArkLib/Interactive/Reduction.lean)
abbrev Prover (ambient : OracleSpec ι) (protocol : Protocol) (StmtIn WitIn StmtOut WitOut : Type) :=
  StmtIn → WitIn → ProverStrategy (unifSpec + ambient) protocol (fun _ => StmtOut × WitOut)

structure Reduction (ambient : OracleSpec ι) (protocol : Protocol)
    (StmtIn WitIn StmtOut WitOut : Type) where
  prover : Prover ambient protocol StmtIn WitIn StmtOut WitOut
  verifier : Verifier ambient protocol StmtIn StmtOut
```

On `main`, `WitIn : StmtIn → Type` and the prover output is a family over transcripts
(`ArkLib/Interactive/Reduction.lean:56`). After #1698 the name `Prover` is free for the function
type above, and `ProverStrategy` is the strategy at fixed role assignments.

**Completeness without decoders.** For every `(stmt, wit) ∈ relIn`, with probability at least
`1 - ε` the honest run accepts with some `stmtOut`, the prover outputs `(stmtOut', witOut)` with
`stmtOut' = stmtOut`, and `(stmtOut, witOut) ∈ relOut`. The `readStatement` and `readWitness`
arguments of `Reduction.completeness` (`ArkLib/Interactive/Security/Completeness.lean:141`) and
the `witness` conversion go away, because the prover's output already has the relation's types.

Adversarial provers keep an arbitrary output type. Record D12 restricts soundness to output
`Unit` and gives the lemma that relates the two.

### 4. Send-then and public-coin wrappers (rework 9)

**Send-then.** A protocol whose prover first sends a header `h : H` that fixes the shape and the
witness type of the rest is a message followed by a family of reductions:

```lean
-- intended, not existing
def Reduction.sendThen (header : StmtIn → (h : H) × BodyWit h → H)
    (body : (h : H) → Reduction ambient (protocol h) (StmtIn × H) (BodyWit h) StmtOut WitOut) :
    Reduction ambient (.message H protocol) StmtIn ((h : H) × BodyWit h) StmtOut WitOut
```

The honest prover sends `w.1` and runs `body w.1` on `w.2`. Because `h` is the first message,
the body is indexed by the value the transcript records and no cast arises. The signature above is
a sketch; the exact form of `header` is part of rework 9.

**Public-coin wrappers.** Most protocols use no ambient oracle. Wrappers named `pure*` fix
`ambient := []ₒ` and the world to VCVio's `StatefulOracle.empty`, and answer the challenges
with `StatefulOracle.fresh` (`VCVio/OracleComp/StatefulOracle/Basic.lean`). The experiment's
oracle is then `StatefulOracle.empty.prod (.fresh (challengeSpec …))`. They state
completeness, soundness and knowledge soundness without a world argument.

### 5. Oracle security through `toPlain` (rework 6)

An oracle protocol becomes a plain protocol by sending every oracle message in the clear:

```lean
-- intended, not existing (ArkLib/Interactive/Oracle/ToPlain.lean)
def OracleProtocol.toPlain : OracleProtocol → Protocol      -- by recursion on the tree
theorem toPlain_message : (message X rest).toPlain = .message X (fun x => (rest x).toPlain)
theorem toPlain_oracle : (oracle X I rest).toPlain = .message X (fun _ => rest.toPlain)
theorem toPlain_challenge : (challenge C rest).toPlain = .challenge C rest.toPlain

def OracleVerifier.toPlain (V : OracleVerifier ambient protocol StmtIn StmtOut ins outs) :
    Verifier ambient protocol.toPlain (StmtIn × ins.Data) (StmtOut × outs.Data)
```

An oracle message becomes a message whose continuation ignores its value. Hence `toPlain`
respects the fixed premise that oracle messages never select shape. `OracleVerifier.toPlain`
answers the oracle queries of `verify` from the input data and the message values, with
`simulateQ` and `OracleBundle.answer`, and computes the output data with `(V.outputMap stmt v).f`
(`OracleMap.f`, `ArkLib/Relation/OracleBundle.lean:134`). Rework 6 proves the equivalences
`OracleTranscript protocol ≃ Transcript protocol.toPlain`, between the challenge nodes of the two
protocols, and between their prover strategies.

Soundness, knowledge soundness and both round-by-round notions of an oracle verifier are then
defined as the plain notions of `V.toPlain`, as legacy special soundness already does
(`OracleVerifier.specialSound := verifier.toVerifier.specialSound`,
`ArkLib/OracleReduction/Security/SpecialSoundness.lean:135`). Oracle completeness on `main`
already takes inputs as pairs `(x, d)` of a statement and input oracle data
(`OracleReduction.completeness`, `ArkLib/Interactive/Security/Completeness.lean`). Rework 6
proves an `_iff` lemma against each current oracle statement before deleting it. This removes the
parallel families `OracleVerifier.soundnessUsing` and `validAcceptance*`
(`ArkLib/Interactive/Security/Soundness.lean`).

Because `toPlain` gives the verifier the data, these notions see relations on data (record D10). It
does not cover three things, which keep oracle-specific statements: query complexity (how many
oracle queries `verify` makes), zero knowledge against an oracle verifier (through `toPlain` the
simulator would have to produce the whole oracle data, not only the answers to the verifier's
queries), and the keying of state-restoration games. Those games key
challenges by the input statement and the challenge node (`keyedChallengeSpec`,
`ArkLib/Interactive/Security/StateRestoration/Keyed.lean`). An oracle message does not branch
the tree (`OraclePoly`, `ArkLib/Interactive/Signature.lean:103`), and an oracle protocol's
challenge node therefore records no oracle payloads. A challenge node of `toPlain` records them.
The plain game would key challenges by payloads that the oracle game never sees.

## Why

**The casts.** On `main` the output type is indexed by the shape path, and a run produces a
transcript whose path is computed from it. Composition splits the appended path with
`Path.split` (`splitFamily` reads its output there), while runs split transcripts with
`Generic.Transcript.split` and map views with `mapMoves`. The two give equal paths only by a
proof (`Transcript.split_paths_eq`, `ArkLib/Interactive/Composition.lean:119`; `path_mapMoves`).
The output type is a function of the path. Every lemma that relates a composed decision to its
parts must therefore move the output along that proof. About 15 public lemmas do so, with a
transport (`TranscriptAt.split`), a heterogeneous equality (`TranscriptAt.split_val`;
`Verifier.append_decide_transcript` is stated with `≍`) or `sigmaCast` (sequential
completeness, `ArkLib/Interactive/Security/Composition/Completeness.lean`). The readable adapters
`Readable.Verifier.toVerifier` and `Readable.OracleVerifier.toOracleVerifier` cast along
`path_ofTranscript` as well.

With a plain output type the decision's result type no longer depends on the path, and these
statements become equations between values of one type. The only dependence left is the oracle
spec of an oracle verifier, which section 2 confines to one definition.

**Record D3's reason, revisited.** Record D3 typed the decision against `(p : Path s) × View s p`
to avoid a cast in the index of `OracleComp`. That choice kept the decision free of casts, but
moved them into the lemmas that split views (`View.split`, `PlainView.split`) and into the
output families, where every composition statement meets them. Section 2 accepts one cast in
one definition instead. The typing guarantee of D3 stays: an oracle verifier still receives a
`ViewTranscript`, which holds no oracle payloads.

**Plain witnesses and outputs** follow from record D10. Once relations are sets over plain
types, the prover's output and the extractor's result can have those types. The decoders that
translated between them are then unnecessary.

**`toPlain`** replaces a second copy of every security notion with one definition and one
equivalence. The legacy layer has used this route for special soundness.

## Alternatives considered

- **Keep path-indexed outputs and add better split lemmas.** The lemmas would still be stated
  with `≍` or a transport, because the two splits are equal only propositionally. Every new
  composition result would meet the same problem.
- **Decision on the full `Transcript` with an independence law** (D3's second alternative). An
  oracle verifier would receive payloads as values. `ViewTranscript` keeps D3's guarantee by
  type.
- **Keep both the path-and-view form and the one-transcript form.** This is the state on `main`.
  The conversion between them is where the casts sit today.
- **Oracle notions stated directly** (today's `OracleVerifier.soundnessUsing` family). Each notion
  and each composition theorem exists twice.

## Consequences

- Record D3's decision typing and record D6's path-indexed output family are replaced once
  reworks 2 and 3 merge. So is the section "Verifier outputs are indexed by the shape path" in
  [IMPLEMENTATION-NOTES.md](IMPLEMENTATION-NOTES.md). Those records keep their other decisions.
- `Outcome` (`ArkLib/Interactive/Execution.lean:127`) loses its path-indexed output family.
- About 100 files change in each of reworks 2 and 3, and about 60 in rework 4 (estimates from
  searches on #1698's head). Each changed security statement is reviewed for the same meaning,
  not for the same text.
- Test files with dependent routing (`ArkLibTest/Interactive/Oracle/DependentRouting.lean`) move
  to sigma-typed outputs or to send-then.

## Open points

- Whether `appendDep` is a separate combinator or the only `append`, with the non-dependent case
  as a special case.
- The final signature of `sendThen`: whether the header is read from the witness, from the
  statement, or from both.
- Whether the oracle-verifier transport of section 2 is defined in `Oracle/Verifier.lean` or in
  the run (`Execution.lean`).
- How much of query complexity can still be stated through `toPlain`, by counting the queries
  `OracleVerifier.toPlain` answers from data.
