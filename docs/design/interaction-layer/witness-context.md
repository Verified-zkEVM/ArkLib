# Witness types indexed by the prover's context

**Status:** Draft for discussion. Nothing in this note is implemented.
**Base:** `origin/main` at `985998d8db`.

This note proposes one typing rule for witnesses and the security definitions that follow from
it. The rule removes the output decoder from knowledge soundness, so that knowledge soundness
reads the prover's witness directly, as in Chiesa and Yogev, *Building Cryptographic Proofs from
Hash Functions*, Definition 10.2 (CY). It keeps witness types that depend on data, such as a
trace length, which the prover knows when it outputs its witness.

Lean blocks marked "intended, not existing" specify work. They are not evidence that a
declaration exists or that a theorem is proved.

## The problem

### Knowledge soundness reads the witness through a decoder that the caller chooses

In CY Definition 10.2 the prover outputs a witness `w'`, the verifier outputs a statement `x'`,
and the bad event is that `(x', w')` lies in the output relation while the extractor fails. The
legacy layer states exactly this: `Verifier.knowledgeSoundnessWith`
(`ArkLib/OracleReduction/Security/Basic.lean:379`) checks `(stmtOut, witOut) ∈ relOut` on the
prover's own `witOut`.

The interaction layer reads the witness through `Extractor.OutputDecoder`
(`ArkLib/Interactive/Security/Extractor.lean:301`), which the theorem statement supplies:

```lean
structure Extractor.OutputDecoder (outputRelation : Relation.Family (Path protocol) StmtOut) where
  claim   : ∀ tr, ProverOut tr → Option (StmtOut tr.path)
  witness : ∀ (obs : Outcome roles protocol ProverOut StmtOut) t, obs.2.2 = some t →
    Option ((outputRelation obs.1.path).Witness t)
  convert : ∀ tr t, (outputRelation tr.path).Witness t → WitOut tr
```

Every knowledge-soundness notion takes one: the classical plain and oracle forms
(`Security/KnowledgeSoundness.lean`), the adaptive state-restoration forms
(`Security/StateRestoration/Adaptive.lean`), the NARG forms (`NonInteractive/Security.lean`),
and the Fiat–Shamir transfer (`FiatShamir/KnowledgeSoundness.lean`). Because the caller chooses
the decoder, the definitions accept unfaithful statements:

1. **Vacuity.** The decoder `witness := fun _ _ _ => none` never yields a valid output, so every
   verifier is knowledge sound with error 0.
2. **Input dependence.** The NARG and adaptive notions take `StmtIn → OutputDecoder`. The same
   accepted proof can be valid under one input statement and invalid under another.
3. **Reading challenges the prover never saw.** In the state-restoration game the prover fixes its
   payload before the game completes the challenges. Since #1661 the decoder reads the completed
   view. The test with a Boolean payload decoded as `payload XOR challenge` and an output relation
   that accepts only `true` gives error 1/2 for a failing extractor. Under a direct read, a prover
   that submits `true` is valid with probability 1, so the true error is 1.
4. **Guessing.** A decoder that reads a guess from the payload and returns a valid witness only
   when the guess matches the verdict makes an always-accepting verifier look knowledge sound.

The canonical decoders in the library all read the witness directly: `OutputReader.ofPair`, the
unit decoder of `proofOutput`, `knowledgeOutputDecoder`
(`ArkLib/Interactive/Legacy/Security.lean:501`) and `knowledgeOutputDecoderOn`
(`ArkLib/Interactive/Legacy/OracleKnowledge.lean:188`). Decoders that do anything else appear
only in tests and as the generic parameter of the Fiat–Shamir transfer.

### Why a decoder exists

The first judgement in #1473 (Nov 9) already had a witness reader
`witness : ∀ obs stmt, verdict obs = some stmt → Witness stmt`. The reason is typing, and it is
real:

- A prover outputs a value of an abstract type `ProverOut tr`, not a pair of statement and
  witness.
- `Relation.Witness : S → Type` (`ArkLib/Relation/Basic.lean:31`) makes the witness type depend
  on the statement. The statement that matters is the verifier's output `t`.
- In NARG and state-restoration games the prover fixes its output before `t` exists. Lean cannot
  give the prover an output of type `Witness t` for a `t` that the run has not produced yet.

On paper there is no problem: `w'` is a bit string, and a string of the wrong shape simply fails
the relation. In Lean the witness type itself depends on `t`, so some function must turn the
prover's output into a `Witness t`. The defect is not that a function exists. The defect is that
the theorem statement chooses it.

Later changes widened the choice. #1647 (Dec 2) made the readers return `Option` and packaged
them as `OutputDecoder`. #1661 (Dec 2, from issues #1649 and #1651) let the state-restoration
decoder read the completed view, motivated by the XOR example above, and let the round-by-round
decoder fail, because a round-by-round witness family can be empty on rejected transcripts.

### Where challenges enter witness types

Record D1 (`docs/design/interaction-rebuild/D1-signatures-and-shape.md`) erases challenges and
oracle payloads from the shape path: `Transcript.path` keeps the prover messages and drops the
rest (`ArkLib/Interactive/Transcript.lean:87`). Output statement types are indexed by the path
(`StmtOut : Path protocol → Type`), so they follow D1.

Witness types do not. `(outputRelation path).Witness t` depends on the statement value `t`, and
`t` may contain challenges, such as the Sumcheck point or a random prime. A relation can
therefore make a witness type depend on a challenge, which D1 forbids for shapes for the same
reason: Fiat–Shamir must not change types when it replaces challenges with hash outputs.

Composition carries the same dependence across seams. `Reduction.append`
(`ArkLib/Interactive/Composition/Reduction.lean:175`) has the prefix prover hand over
`(t : StmtOut tr.path) × W₂ tr.path t`. The suffix's witness type `W₂ path t` depends on the
middle statement `t`, which may contain prefix challenges.

## Proposal

### The rule

Every relation family has a *context*. Witness types depend on the context only. Statement values
enter only the relation's predicate.

```lean
-- intended, not existing
/-- A relation family whose witness type depends on the context only. -/
structure CtxRelation (Ctx : Type) (Stmt : Ctx → Type) where
  Witness : Ctx → Type
  rel : (c : Ctx) → Stmt c → Witness c → Prop
```

In today's API this is a `Relation.Family Ctx Stmt` whose member at `c` is
`Relation.ofRel (rel c)`, with witness type `Witness c`.

The context of a run is the data the prover knows and did not receive as a challenge:

- **Input context:** data fixed before the run, such as a constraint-system index, a size bound,
  or the input statement itself when the run starts.
- **Output context:** the input context and the prover's messages. It never contains a challenge.

### Security definitions read the witness directly

The prover's output contains a value `w : Witness ctxOut`. Because the prover knows `ctxOut` when
it outputs, this is CY's `w'` with a Lean type.

- **Knowledge soundness:** the bad event is
  `rel ctxOut verdict w ∧ the extractor fails`, where `verdict` is the verifier's output.
- **Completeness:** on an honest run, the verifier accepts with `verdict` and
  `rel ctxOut verdict w` holds.
- **Soundness:** unchanged. It talks about languages and needs no witness.

No decoder, no `Option` reader and no claim reader appear in these definitions. The extractor
receives `w` at its own type.

```lean
-- intended, not existing
def Verifier.knowledgeSoundness
    (relIn : CtxRelation CtxIn StmtIn) (relOut : CtxRelation CtxOut StmtOut)
    (ctxOut : (c : CtxIn) → Path (protocol c) → CtxOut)
    (V : Verifier …) (ε : …) : Prop :=
  ∃ E, ∀ c stmt P, Pr[ let (tr, w, verdict) ← run P V c stmt;
      (∃ t, verdict = some t ∧ relOut.rel (ctxOut c tr.path) t w) ∧
      ¬ relIn.rel c stmt (E c stmt tr w) ] ≤ ε
```

### Composition

The suffix's context is computed from the prefix's context and the prefix path. Its input
statement is the prefix's output statement, and its input witness has type `W₂ ctx₂`, which the
prefix prover can produce because it knows `ctx₂`.

```lean
-- intended, not existing
def Reduction.append
    (R₁ : Reduction … (protocol₁ c) StmtIn (relIn.Witness c) StmtOut
      (fun tr => StmtOut tr.path × W₂ (ctx₂ c tr.path)))
    (R₂ : (c₂ : Ctx₂) → Reduction … (protocol₂ c₂) (StmtMid c₂) (W₂ c₂) …) : …
```

The honest prefix prover still hands its own copy of the middle statement to the suffix prover,
because the suffix strategy needs it. That copy is strategy data. It is not an index of the
witness type, and the security definitions never read it.

This is the `SharedIn` design of the deleted generic layer (`ArkLib/Interaction/Reduction.lean`
before #1573), where `WitnessIn : SharedIn → Type`,
`WitnessOut : (i : SharedIn) → Path (Tree i) → Type`, and `Reduction.then` gave the suffix the
shared input `⟨i, stmtIn, tr₁⟩`. That layer recorded challenges in paths, so its shared input
could contain challenges. This proposal is `SharedIn` with D1's path.

### Structure chosen by a challenge

A protocol whose witness would naturally live in a structure chosen by a challenge, such as
BitZ or Zinc reducing modulo a random prime `q`, has two options:

1. **Fixed-width carrier.** The witness uses a type that does not depend on `q`, such as integer
   coefficients with a size bound, and the relation reduces modulo `q`. D1 already prescribes this
   for shapes: "A protocol whose structure depends on a verifier-sampled parameter (for example a
   random prime) uses a fixed-width carrier and a decoder, not a shape-changing challenge." The
   reduction modulo `q` belongs to the relation and is fixed before any prover exists.
2. **Echo.** The prover repeats `q` in a public message, and the verifier rejects unless it
   matches the challenge. The path then contains `q`, so witness types may depend on it. The
   prover knows the type because it wrote the message, and Fiat–Shamir still fixes the tree by
   the proof's prover messages.

## Why the rule gives faithful definitions

- **Faithful to CY.** The prover knows its output context when it outputs, so the witness it
  outputs is CY's `w'`, checked against the verifier's `x'`.
- **The four defects become inexpressible.** No caller-chosen function stands between the prover's
  output and the relation, so the `none` decoder, input-dependent decoders, challenge-reading
  decoders and guessing decoders cannot be written.
- **Fiat–Shamir.** The transformation keeps prover messages and replaces challenges, so it keeps
  every context and every witness type. The transfer needs no decoder parameter.
- **Knowledge soundness implies soundness.** If the output relation's language is contained in the
  output language that soundness uses, a valid output gives a witness, so the knowledge bad event
  contains the soundness bad event on false inputs. The theorem needs no completeness condition
  on a decoder.

## What the rule gives up

- A witness type can no longer depend on a statement value outside the context. The fix is to put
  the data that determines the type into the context. Every relation can be re-encoded this way
  with the same language, for example with the carrier `Σ s, Witness s` and a check that the first
  component equals the statement.
- Record D3 (`docs/design/interaction-rebuild/D3-transcript-indexed-state.md`) indexes party
  outputs by the full transcript. That stays: the honest prover may output challenge-dependent
  data. The rule constrains only the witness that relations and security definitions read.
- Round-by-round intermediate witnesses stay indexed by the transcript prefix. The extractor
  builds them after it sees the prefix, so they raise no typing problem.

## Impact on the library

- **Production protocols.** Sumcheck is the only production protocol on the interaction layer.
  Its output relations have `Witness _ := Unit` (`ArkLib/ProofSystem/Sumcheck/Indexed.lean:394`,
  `ArkLib/ProofSystem/Sumcheck/IntervalSoundness.lean:52`), and its input relation
  `Spec.relationRound` is a legacy `Set` with witness `Unit`. Legacy relations have constant
  witness types, so the legacy embedding fits the rule without change.
- **Definitions to change.** The knowledge-soundness and completeness notions listed above,
  `Extractor.OutputDecoder` and `Extractor.OutputReader`, `OutputJudgement`'s witness reader,
  `Reduction.append` and its completeness theorem (the `hglue` hypothesis reads a handed-over
  witness), the state-restoration decoders and the Fiat–Shamir transfer.
- **Tests that use statement-dependent witness types.**
  - `ArkLibTest/Interactive/DependentWitness.lean` and
    `ArkLibTest/Interactive/Reduction/AppendCompleteness.lean` use `Witness n := Fin (n + 1)`.
    At the top level the input statement is context, so these stay. At the seam of the append
    test the middle statement is a verifier output and must move into the suffix context.
  - `ArkLibTest/Interactive/Security/KnowledgeComposition.lean:282` uses
    `Fin (payload tr.1 + 1)`, where `payload tr.1` is an oracle message. See open point 1.
  - `ArkLibTest/Interactive/StateRestorationWitness.lean`, `NARGDecoder.lean`,
    `NARGExtractionSequence.lean`, `AdaptiveWitness.lean` and `Security.lean` test decoders and
    change with them. The XOR, guessing and `none` decoders become counterexamples that no longer
    type-check, or claims that fail under the direct read.

## Alternatives considered

- **Keep caller-chosen decoders and require them to be complete.** A local branch
  (`fix/ks-faithful-decoder`, unpushed) tried this. The completeness condition is not a notion
  from the literature, and each of three review rounds found a gap in it: verdict timing,
  state-restoration randomness, and empty witness types.
- **The prover names the statement** (the witness type `Σ s, Witness s`, as in today's handover
  `(t : StmtOut) × W₂ t`). This is faithful when the prover can predict the verifier's output. When
  the witness type depends on a value the prover cannot predict, it forces a guess and
  under-counts the bad event relative to CY. It also brings back a claim reader.
- **A parser owned by the relation** (`parse : ∀ t, Raw → Option (Witness t)`, fixed with the
  relation). This is faithful, but it adds machinery that the context rule makes unnecessary.
- **Constant witness types only** (`Relation.ofRel` everywhere). This loses witness types that
  follow a size the prover chose, such as a trace length or a constraint-system index.

## Open points

1. **Path or prover messages.** Oracle messages are prover messages, so the prover knows them,
   but D1 erases them from the path. The knowledge-composition test indexes a witness type by an
   oracle payload. Decide whether the output context is the input context and the path, or the
   input context and every prover message (public and oracle), and what Fiat–Shamir and BCS need.
2. **Trees indexed by the input context.** `SharedIn` had `Tree : SharedIn → TypeTree`. Today a
   protocol is a fixed parameter of `Reduction`, so a protocol whose round count follows an input
   size is a Lean family of reductions. Decide whether that is enough for adaptive statement
   choice, where the prover picks the size.
3. **Round-by-round to state restoration.** Check that the transfer reads the final witness
   directly once round-by-round witness families end in a context-indexed output witness.
4. **Completeness readers.** Completeness still reads a claim through a caller-chosen reader.
   A bad reader there can make a broken honest prover look complete. Decide whether completeness
   adopts the direct read in the same change.
5. **The echo pattern.** Decide whether the library accepts it or always requires a fixed-width
   carrier.

## Prototype acceptance

A prototype should show each of the following against the real API, or show why the design must
change:

1. Knowledge soundness, completeness and soundness, plain and oracle, with direct reads.
2. The NARG and adaptive state-restoration notions with one output relation for all inputs.
3. The XOR, guessing, `none` and input-dependent decoders cannot be expressed, and the
   always-accepting verifier with an empty input relation is not knowledge sound below error 1.
4. A Jolt-like protocol: the prover sends a trace length `T`, the witness is a trace of length `T`,
   and the output witness is a polynomial in `log T` variables.
5. A BitZ-like random prime, once with a fixed-width carrier and once with an echo.
6. Composition of two stages whose suffix context depends on the prefix path, with completeness and
   knowledge soundness.
7. The Fiat–Shamir transfer of knowledge soundness with no decoder parameter.
8. Knowledge soundness implies soundness.
9. The legacy bridge for constant witness types, and Sumcheck's knowledge statement.
