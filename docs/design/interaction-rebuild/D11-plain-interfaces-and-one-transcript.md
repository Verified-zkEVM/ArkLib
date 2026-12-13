# D11. Plain interfaces and one transcript

**Status:** Proposed: awaiting maintainer approval.
**Implemented by:** Interface reworks 2 (plain outputs), 3 (one-transcript verify), 4 (plain
witnesses and prover outputs), 6 (oracle security through `toPlain`) and 9 (send-then); see the
order of work in the [README](README.md#interface-rework). Oracle reductions drop the ambient
oracle parameter in the follow-up recorded in
[implementation notes, entry 29](IMPLEMENTATION-NOTES.md#29-oracle-reductions-have-no-ambient-oracle).

Names are those on `main` since PR #1698 (`Transcript`, `OracleTranscript`, `ViewTranscript`,
`ProverStrategy`, `Generic.*`). The one-transcript verifier forms are still in the `Readable`
namespace. Lean blocks marked "intended, not existing" specify work; the other blocks quote
`main`.

## Decision

### 1. Plain output types (rework 2)

A verifier's output statement type and an oracle verifier's output oracle bundle no longer
depend on the path of the protocol spec:

```lean
-- intended, not existing (ArkLib/Interactive/Verifier.lean, Oracle/Verifier.lean)
structure Verifier (ambient : OracleSpec ι) (protocol : ProtocolSpec) (StmtIn StmtOut : Type)
structure OracleVerifier (protocol : OracleProtocolSpec)
    (StmtIn StmtOut : Type) (inputOracles outputOracles : OracleBundle)
```

`Verifier` keeps its `ambient` oracle spec, while `OracleVerifier` omits it
([implementation notes, entry 29](IMPLEMENTATION-NOTES.md#29-oracle-reductions-have-no-ambient-oracle)).

On `main` they are `StmtOut : Path protocol → Type` (`ArkLib/Interactive/Verifier.lean:53`) and
`outputOracles : Path protocol → OracleBundle` (`ArkLib/Interactive/Oracle/Verifier.lean:103`).

Rework 2 changes only the output types. The relations stay `Relation` and `Relation.Family` until
rework 5, and rework 2 passes constant families (`fun _ => StmtOut`) where a statement takes a
family over the path of the protocol spec. Rework 5 then makes output languages `Set StmtOut` and output
relations `Set (StmtOut × WitOut)` (record D10), and removes the constant families.

Sequential composition keeps a suffix protocol that depends on the prefix path,
`protocol₂ : Path protocol₁ → ProtocolSpec`, and a family of suffix verifiers
`V₂ : (path₁ : Path protocol₁) → Verifier ambient (protocol₂ path₁) StmtMid StmtOut`. The
composed verifier has output `StmtOut`. Since no output type is indexed by a path any more,
`splitFamily` and `OracleVerifier.splitOutputs` (`ArkLib/Interactive/Composition.lean:232` and
`:760`) go away.

**No path index remains.** The composition theorems for a dependent suffix take a plain
intermediate relation on `StmtMid`, like every other relation. The first stage's completeness
gives a plain output relation, which cannot read the prefix path, so an intermediate relation
indexed by that path would need its own completeness statement for the first stage. A protocol
whose intermediate claim depends on the branch the prefix took records that branch in the
intermediate statement: the prefix verifier sees the transcript and can output its path, or the
part of it the suffix needs. Likewise, a protocol whose output statement depends on a public
message returns a sigma type over that message, or is written with the send-then combinator of
section 4.

### 2. Verify on one transcript (rework 3)

The decision takes one transcript, and the second commit of rework 3 renames `decide` to
`verify`:

```lean
-- intended, not existing
verify : StmtIn → Transcript protocol → OptionT (OracleComp ambient) StmtOut

-- oracle verifier (no ambient oracle; see implementation notes, entry 29)
verify : StmtIn → (v : ViewTranscript protocol) →
  OptionT (OracleComp (pathBundle inputOracles protocol v.path).spec) StmtOut
outputMap : StmtIn → (v : ViewTranscript protocol) →
  OracleMap (pathBundle inputOracles protocol v.path) outputOracles
```

`PlainView`, `toPlainView` and `View` (`ArkLib/Interactive/ProtocolSpec.lean:210` and `:214`; the
oracle `View` in `ArkLib/Interactive/Oracle/ProtocolSpec.lean:309`) are deleted, with their `split`
forms. The forms on `main` that already take one transcript, `Readable.Verifier.decide` and
`Readable.OracleVerifier.decide` (`ArkLib/Interactive/Verifier.lean:79`,
`ArkLib/Interactive/Oracle/Verifier.lean:131`), become the library forms.

The oracle verifier's query spec is indexed by `v.path`, the path of the view, while a run
answers oracle queries from the oracles on the full transcript's path `tr.path`. The two are
equal by `Generic.Transcript.path_mapMoves` (`ArkLib/Interactive/Transcript.lean:141`), but not
definitionally.
Exactly one definition transports the run's oracle implementation along that equation, and one
helper runs a decision against it. Every other statement reaches the transport through the
helper's equations.

A plain verifier needs no transport: its spec does not depend on the transcript.

### 3. Plain witnesses and prover outputs (rework 4)

```lean
-- intended, not existing (ArkLib/Interactive/Reduction.lean)
abbrev Prover (ambient : OracleSpec ι) (protocol : ProtocolSpec) (StmtIn WitIn StmtOut WitOut : Type) :=
  StmtIn → WitIn → ProverStrategy (unifSpec + ambient) protocol (fun _ => StmtOut × WitOut)

structure Reduction (ambient : OracleSpec ι) (protocol : ProtocolSpec)
    (StmtIn WitIn StmtOut WitOut : Type) where
  prover : Prover ambient protocol StmtIn WitIn StmtOut WitOut
  verifier : Verifier ambient protocol StmtIn StmtOut

-- oracle reductions have no ambient oracle (ArkLib/Interactive/Oracle/Reduction.lean)
abbrev OracleProver (protocol : OracleProtocolSpec)
    (StmtIn : Type) (inputOracles : OracleBundle) (WitIn StmtOut : Type)
    (outputOracles : OracleBundle) (WitOut : Type) :=
  StmtIn → inputOracles.Data → WitIn →
    OracleProverStrategy unifSpec protocol
      (fun _ => OracleVerifier.Output StmtOut outputOracles × WitOut)

structure OracleReduction (protocol : OracleProtocolSpec)
    (StmtIn : Type) (inputOracles : OracleBundle) (WitIn : Type)
    (StmtOut : Type) (outputOracles : OracleBundle) (WitOut : Type) where
  prover : OracleProver protocol StmtIn inputOracles WitIn StmtOut outputOracles WitOut
  verifier : OracleVerifier protocol StmtIn StmtOut inputOracles outputOracles
```

`OracleProver` and `OracleReduction` omit `ambient` and run the honest prover over `unifSpec`
([implementation notes, entry 29](IMPLEMENTATION-NOTES.md#29-oracle-reductions-have-no-ambient-oracle)).

On `main`, `WitIn : StmtIn → Type` and the prover output is a family over transcripts
(`ArkLib/Interactive/Reduction.lean:56`). Since #1698 the name `Prover` is free for the function
type above, and `ProverStrategy` is the strategy at fixed role assignments.

Rework 4 comes before rework 5, which replaces `Relation`. Rework 4 therefore states relations
through temporary adapters: a `Relation` whose witness family is constant, as `Relation.ofRel`
builds (`ArkLib/Relation/Basic.lean`), and the plain witness type `W` in place of
`inputRelation.Witness stmt`. Rework 5 deletes the adapters.

**Completeness without decoders.** For every `(stmt, wit) ∈ relIn`, with probability at least
`1 - ε` the honest run accepts with some `stmtOut`, the prover outputs `(stmtOut', witOut)` with
`stmtOut' = stmtOut`, and `(stmtOut, witOut) ∈ relOut`. The `readStatement` and `readWitness`
arguments of `Reduction.completeness` (`ArkLib/Interactive/Security/Completeness.lean:142`) and
the `witness` conversion go away, because the prover's output already has the relation's types.

Adversarial provers keep an arbitrary output type. Record D12 restricts soundness to output
`Unit` and gives the lemma that relates the two.

### 4. Send-then and public-coin wrappers (rework 9)

**Send-then.** A protocol whose prover first sends a header `h : H` that fixes the protocol spec and the
witness type of the rest is a message followed by a family of reductions:

```lean
-- intended, not existing
def Reduction.sendThen
    (body : (h : H) → Reduction ambient (protocol h) (StmtIn × H) (BodyWit h) StmtOut WitOut) :
    Reduction ambient (.message H protocol) StmtIn ((h : H) × BodyWit h) StmtOut WitOut
```

The honest prover sends `w.1` and runs `body w.1` on `w.2`, which has type `BodyWit w.1`. Because
`h` is the first message, the body is indexed by the value the transcript records and no cast
arises. A variant that computes the header from the statement as well must return the witness
with it, as `header : StmtIn → WitIn → (h : H) × BodyWit h`. A header function that returns only
`h : H` gives no evidence that the witness has type `BodyWit h`.

**Public-coin wrappers.** Most plain protocols use no ambient oracle. Wrappers named `pure*` fix
`ambient := []ₒ` and the world to VCVio's `StatefulOracle.empty`, and answer the challenges
with `StatefulOracle.fresh` (`VCVio/OracleComp/StatefulOracle/Basic.lean`). The experiment's
oracle is then `StatefulOracle.empty.prod (.fresh (challengeSpec …))`. They state
completeness, soundness and knowledge soundness without a world argument.

### 5. Oracle security through `toPlain` (rework 6)

An oracle protocol becomes a plain protocol by sending every oracle message in the clear:

```lean
-- intended, not existing (ArkLib/Interactive/Oracle/ToPlain.lean)
def OracleProtocolSpec.toPlain : OracleProtocolSpec → ProtocolSpec      -- by recursion on the tree
theorem toPlain_message : (message X rest).toPlain = .message X (fun x => (rest x).toPlain)
theorem toPlain_oracle : (oracle X I rest).toPlain = .message X (fun _ => rest.toPlain)
theorem toPlain_challenge : (challenge C rest).toPlain = .challenge C rest.toPlain

def OracleVerifier.toPlain (V : OracleVerifier protocol StmtIn StmtOut ins outs) :
    Verifier []ₒ protocol.toPlain (StmtIn × ins.Data) (OracleVerifier.Output StmtOut outs)

def OracleProtocolSpec.routeChallenges (protocol : OracleProtocolSpec) :
    QueryImpl (([]ₒ : OracleSpec PEmpty.{1}) + challengeSpec plainRoles protocol.toPlain)
      (OracleComp (challengeSpec oracleRoles protocol))
```

An oracle message becomes a message whose continuation ignores its value. Hence `toPlain` respects
the fixed premise that oracle messages never select the continuation. Because `OracleVerifier` has
no ambient oracle ([implementation notes, entry
29](IMPLEMENTATION-NOTES.md#29-oracle-reductions-have-no-ambient-oracle)), `OracleVerifier.toPlain`
produces a plain verifier over the empty ambient spec `[]ₒ`, and
`OracleProtocolSpec.routeChallenges` routes `[]ₒ + challengeSpec plainRoles protocol.toPlain` into
the oracle protocol's challenge spec by erasing each plain challenge node. `OracleVerifier.toPlain`
answers the oracle queries of `verify` from the input data and the message values, with `simulateQ`
and `OracleBundle.answer`, and computes the output data with `(V.outputMap stmt v).f`
(`OracleMap.f`, `ArkLib/Relation/OracleBundle.lean:134`). Two equivalences are targets of rework 6:
`OracleTranscript protocol ≃ Transcript protocol.toPlain`, and the equivalence between the prover
strategies of the two protocols.

**Challenge nodes do not correspond one to one.** In `toPlain` an oracle payload becomes an
ordinary message, and an ordinary message is a branch label, even when every branch has the same
continuation. An oracle message of type `Bool` followed by a challenge has one oracle challenge
node but two plain challenge nodes, one for each payload. In the oracle protocol the oracle
position has a single branch (`OraclePoly`, `ArkLib/Interactive/Signature.lean:103`), and the
challenge node records no payload. Rework 6 therefore relates the nodes by an erasure map, not by
an equivalence:

```lean
-- intended, not existing
/-- Forget the oracle payloads that a plain challenge node of `toPlain` records. -/
def ChallengeNode.erase :
    ChallengeNode plainRoles protocol.toPlain → ChallengeNode oracleRoles protocol
```

together with a correspondence between full prefixes. Challenge distributions and node-indexed
errors pull back along the map: the plain challenge oracle answers node `n` with the oracle
protocol's distribution at `n.erase`, and a round-by-round error `ε` on oracle nodes becomes
`ε ∘ ChallengeNode.erase`. Record D7 indexes round-by-round errors by challenge node. Each
round-by-round equivalence is therefore stated with these pullbacks. A shared handler, such as a
cached challenge oracle, keys its queries by the erased node wherever the oracle experiment shares a
challenge between payloads.

Soundness, knowledge soundness and both round-by-round notions of an oracle verifier are then
defined as the plain notions of `V.toPlain`, with round-by-round errors pulled back along
`ChallengeNode.erase`. Legacy special soundness already takes this route
(`OracleVerifier.specialSound := verifier.toVerifier.specialSound`,
`ArkLib/OracleReduction/Security/SpecialSoundness.lean:135`). Oracle completeness on `main`
already takes inputs as pairs `(x, d)` of a statement and input oracle data
(`OracleReduction.completeness`, `ArkLib/Interactive/Security/Completeness.lean`). Rework 6
proved an `_iff` lemma against each ambient-oracle statement, and the no-ambient refactor then
removed the parallel families `OracleVerifier.soundnessUsing`, `soundnessWith`,
`validAcceptanceUsing`, and `validAcceptanceWith`, leaving `OracleVerifier.validAcceptance`
deterministic (`ArkLib/Interactive/Security/Soundness.lean`, `Oracle/Accepts.lean`).

Because `toPlain` gives the verifier the data, these notions see relations on data (record D10). It
does not cover three things, which keep oracle-specific statements: query complexity (how many
oracle queries `verify` makes), zero knowledge against an oracle verifier (through `toPlain` the
simulator would have to produce the whole oracle data, not only the answers to the verifier's
queries), and the keying of state-restoration games.

The library has two state-restoration games, and they key challenges differently. The
statement-keyed game for plain protocols keys a challenge by the input statement and the challenge
node (`keyedChallengeSpec`, `ArkLib/Interactive/Security/StateRestoration/Keyed.lean:26`). On
`toPlain` its nodes record the oracle payloads. The fixed-round oracle game keys a challenge by
the input, the oracle messages so far and a salt per round (`Key`,
`ArkLib/Interactive/Security/StateRestoration/Game.lean:87`), and
`stateRestoration_knowledge_soundness` (`StateRestoration/KnowledgeSoundness.lean:295`) is stated
for it. `toPlain` does not identify the two keyings, because of the salts. Rework 6 keeps each
game with its keys explicit, and states state-restoration results for the game they are proved
for.

> **Update, December 12, 2026.** This paragraph describes the library when the record was written.
> The fixed-round oracle game, `Keyed.lean` and the former `Game.lean` were removed. The
> interaction layer now has one state-restoration game, `srGame`, keyed by `keyedChallengeSpec`
> in the new `StateRestoration/Game.lean`. Oracle verifiers enter it through `toPlain`.
> [Current status](../00-current-status.md#interaction-layer-security) describes the game and its
> theorems. The rationale above for keeping each game's keys explicit still applies.

## Rationale

**The casts.** On `main` the output type is indexed by the path of the protocol spec, and a run produces a
transcript whose path is computed from it. Composition splits the appended path with
`Path.split` (`splitFamily` reads its output there), while runs split transcripts with
`Generic.Transcript.split` and map views with `Generic.Transcript.mapMoves`. The two give equal
paths only by a proof (`Generic.Transcript.split_paths_eq`,
`ArkLib/Interactive/Composition.lean:119`; `Generic.Transcript.path_mapMoves`).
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
- **Oracle notions stated directly** (formerly the `OracleVerifier.soundnessUsing` family). Each notion
  and each composition theorem exists twice.

## Consequences

- Record D3's decision typing and record D6's path-indexed output family are replaced once
  reworks 2 and 3 merge. So is the section "Verifier outputs are indexed by the path of the protocol spec" in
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
- The final signature of `sendThen`: whether the header is read from the witness alone, as in
  section 4, or from the statement and the witness, with the witness returned beside it.
- Whether the oracle-verifier transport of section 2 is defined in `Oracle/Verifier.lean` or in
  the run (`Execution.lean`).
- How much of query complexity can still be stated through `toPlain`, by counting the queries
  `OracleVerifier.toPlain` answers from data.
