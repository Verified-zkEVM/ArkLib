# D10. Relations on data, and the extensionality criterion

**Status:** Proposed: awaiting maintainer approval.
**Implemented by:** Interface rework 5 (plain set relations); see the order of work in the
[README](README.md#interface-rework).

Names are those on `main` since PR #1698. `Transcript` is the transcript of a plain protocol.
`OracleTranscript` and `ViewTranscript` are the full and verifier-visible transcripts of an oracle
protocol.
`ProverStrategy` is the focal strategy, and `Generic.*` holds the versions at an arbitrary role
assignment. Lean blocks marked "intended, not existing" specify work; the other blocks quote
`main`.

## Decision

**Relations are sets.** A relation between statements of type `Stmt` and witnesses of type
`Wit` is a `Set (Stmt × Wit)`. Its language is the set of statements with a related witness.

```lean
-- intended, not existing (ArkLib/Relation/Basic.lean)
abbrev Relation.language {Stmt Wit : Type} (R : Set (Stmt × Wit)) : Set Stmt :=
  {stmt | ∃ wit, (stmt, wit) ∈ R}
```

The following go away in the Interactive layer and its consumers (Sumcheck, FRI, Fiat–Shamir):

- the structure `Relation` with a statement-dependent `Witness : S → Type`
  (`ArkLib/Relation/Basic.lean:31`);
- `Relation.Family`, `Relation.const` and `Relation.ofRel` (same file, lines 48–59);
- `pairWitness` and `pairWitness_honest_iff` (same file);
- `sigmaCast` (`ArkLib/ToMathlib/Logic/SigmaCast.lean`). Its uses on `main` are in
  `pairWitness`, in the composed reductions (`ArkLib/Interactive/Composition/Reduction.lean`, lines
  110, 212, 413, 455 and 513), and in sequential completeness
  (`ArkLib/Interactive/Security/Composition/Completeness.lean`). In the composed reductions it
  transports both the prover's output and the verifier's verdict. `pairWitness` is generic over
  an equality of dependent pairs; its caller in sequential completeness supplies the equality
  from the split of an appended transcript. In the composition uses the cast transports a
  dependent output or witness along that split: a value indexed by the shape path, or, at
  `Composition/Reduction.lean:95–112`, by the full suffix transcript. With plain output types
  (record D11) and plain witnesses, none of these uses remains;
- the witness decoders of `OutputJudgement` (`ArkLib/Interactive/Security/Model.lean:87`) and
  the sigma-typed extraction outcome (`ExtractionInterface.experiment`,
  `ArkLib/Interactive/Security/Extractor.lean:66`), which become plain products
  (record D12).

Most relations on `main` already use one witness type for every statement. `Relation.ofRel` is
`⟨fun _ => W, rel⟩`, the constraint-system relations use `Witness := fun _ => W i` and
`fun _ => PUnit` (`ArkLib/ProofSystem/ConstraintSystem/Basic.lean:75` and `:84`), and the
Sumcheck relations used `Witness _ := Unit` (for example `ArkLib/ProofSystem/Sumcheck/Indexed.lean`,
which a PR of 2026-12-10 removed). The relative Sum-check that replaced them states its claims as a
plain set, `Sumcheck.Relative.Summand.language`.
The legacy layer states its relations as `Set (StmtIn × WitIn)` already
(`ArkLib/OracleReduction/Security/Basic.lean`). A relation whose witness type truly depends on
the statement uses one sigma type `(s : S) × W s` as its plain witness type, or a send-then
reduction (record D11). The lifted relation then keeps the equality between the witness's tag and
the input statement: `{x | ∃ h : x.2.1 = x.1, R.rel x.1 (h ▸ x.2.2)}` for a dependent `R`.

**Oracle relations: on data or on answers.** An oracle bundle `B : OracleBundle`
(`ArkLib/Relation/OracleBundle.lean:38`) has concrete data `B.Data` and answers every query
through `B.answer : B.Data → QueryImpl B.spec Id`. Its behaviors are all such answer functions,
`B.Behavior := QueryImpl B.spec Id` (same file, line 52), whether or not some data realizes
them. A relation on an oracle statement takes one of two forms:

- *on data:* a `Set ((Stmt × B.Data) × Wit)`. This is what oracle security through `toPlain`
  sees (record D11), because `toPlain` turns the oracle into its data, part of the statement.
- *on answers:* a `Set ((Stmt × B.Behavior) × Wit)`, read on data through `B.answer`.

```lean
-- intended, not existing (checked in a prototype; see "Evidence" below)
abbrev OracleRel (Stmt : Type) (B : OracleBundle) (Wit : Type) : Type :=
  Set ((Stmt × B.Behavior) × Wit)

def OracleRel.onData (R : OracleRel Stmt B Wit) : Set ((Stmt × B.Data) × Wit) :=
  {x | ((x.1.1, B.answer x.1.2), x.2) ∈ R}
```

**The extensionality criterion.** A relation on data comes from a relation on answers exactly
when it is extensional: it never separates two data values with the same answers.

```lean
-- intended, not existing (checked in a prototype)
theorem OracleRel.exists_onData_iff (S : Set ((Stmt × B.Data) × Wit)) :
    (∃ R : OracleRel Stmt B Wit, R.onData = S) ↔
      ∀ s d d' w, B.answer d = B.answer d' → (((s, d), w) ∈ S ↔ ((s, d'), w) ∈ S)
```

**Promises.** A relation on answers states every promise explicitly. Suppose the honest data type
guarantees a property `A` of the answers, for example that they come from a polynomial of
bounded degree. Then the soundness language on answers is `L ∪ ¬A`. Answers outside the promise
are in the language, and soundness says nothing about them. The `Relation` docstring on `main`
states this convention for soundness (`ArkLib/Relation/Basic.lean:17–19`).

Knowledge soundness needs more care. When `Aᶜ` is nonempty, the relation `R ∪ {x | x.1 ∉ A}`
has language `L ∪ Aᶜ` only if the witness type is inhabited. With `Wit := Empty` it stays empty,
and the extractor would have to find a witness that does not exist. (When `A` holds for every
statement, `Aᶜ` is empty and the two languages agree even for an empty witness type.) A promise
relation for knowledge soundness therefore does one of the following:

- it requires `Nonempty Wit`, and uses `R ∪ {x | x.1 ∉ A}`;
- it uses the witness type `Option Wit`, with `none` related exactly to the statements outside
  the promise;
- it keeps `R` and guards the knowledge claim by the promise directly: the bad event counts only
  statements in `A`.

**When to use which form.**

- State a relation **on data** when the protocol is a polynomial IOP whose oracle data type
  already carries the promise (a degree bound, a code membership) and the next step is a
  compiler that supplies it. The relation needs no translation. The cost: the type invariant
  binds a malicious prover too, and the soundness statement silently assumes the promise. The
  compiler (a polynomial commitment, BCS with a proximity test) must discharge it.
- State a relation **on answers** when the statement must keep its meaning across a change of
  representation (two data types with the same queries), a compiler, or a virtual oracle built
  from other oracles. A relation on answers means the same thing after each of these, and every
  promise is visible as `L ∪ ¬A`. The cost: each promise is written out, and the relation must
  not depend on the representation. The criterion above makes that checkable.

A relation decided by a query program, `ofCheck check := {x | simulate x.1.2 (check x.1.1 x.2)
= true}` for `check : Stmt → Wit → OracleComp B.spec Bool`, is always a relation on answers. The
converse fails. Take an infinite field `F`, at least one variable, and a bundle whose queries are
evaluations at points of `Fⁿ` and whose behaviors are all total evaluation functions `Fⁿ → F`.
Let `LowDegree` say that a behavior agrees everywhere with a polynomial of degree at most `deg`.
Suppose `check` decided `LowDegree`. Since `check` queries only `B.spec`, it is deterministic given
the answers. Run it on the zero polynomial: it accepts after finitely many queries. Change the
answer at one point outside that query path to a nonzero value. `check` sees the same answers and
accepts again, but the new behavior is not low degree, because a polynomial that vanishes on all
of `Fⁿ` except one point is zero.

## Evidence

The prototype `OracleRelationPrototype.lean` (a scratch file built against `main`, not part of
the library) checks the following in Lean:

- `OracleRel.onData_congr` and `OracleRel.exists_onData_iff`, as stated above.
- For Sumcheck, with `polyBundle R n deg` whose data is `R⦃≤ deg⦄[X Fin n]` and whose queries are
  evaluations, the round claim on answers is `LowDegree b ∧ behaviorRoundSum … = target`. On data
  it equals the `indexedRelation` of the time (`ArkLib/ProofSystem/Sumcheck/IndexedDomain.lean`,
  since removed), because the data type carries the degree bound.
- The soundness language on answers, `{x | (∃ w, (x, w) ∈ roundRel) ∨ ¬LowDegree x.2}`,
  restricted to answers of data, is the language of that `indexedRelation`.
- The final round claim equals `ofCheck finalCheck ∩ {x | LowDegree x.1.2}`, where `finalCheck`
  queries the challenge point and compares with the target. The degree conjunct cannot be dropped:
  `finalCheck` alone does not express it.

These build on the Sumcheck behavior relations that were on `main` when the prototype ran
(`behaviorRoundSum`, `behaviorRoundRelation`, `behaviorRoundRelation_last` in
`ArkLib/ProofSystem/Sumcheck/Behavior.lean`). A PR of 2026-12-10 removed that module with the rest
of the interaction-layer Sum-check, and the relative Sum-check in
`ArkLib/ProofSystem/Sumcheck/Relative/` replaces it.

## Rationale

The dependent `Relation` exists so that a witness type can depend on the statement. On `main`
almost no relation uses that freedom. Every security notion still carries its cost: knowledge
soundness carries `[∀ stmt, MeasurableSpace (inputRelation.Witness stmt)]` binders
(`ArkLib/Interactive/Security/KnowledgeSoundness.lean:99`), extraction outcomes are sigma types,
completeness needs `readWitness` decoders (`ArkLib/Interactive/Security/Completeness.lean`), and
composition needs `pairWitness` and `sigmaCast` to move witnesses between statements. Plain
sets remove all of these, and they match the legacy layer and the literature.

The data-or-answers choice is a real choice, not a style question. On data, Sumcheck's round
relation is short, but the degree bound sits in the type `R⦃≤ deg⦄[X Fin n]`, and a soundness
theorem stated there does not show that it assumes honest degree. On answers, the assumption is
the visible disjunct `¬LowDegree`. The extensionality criterion says when the two agree. With
it, one can check that a relation written on data transfers to answers.

## Alternatives considered

- **Keep `Relation` and add plain wrappers.** Two relation types would coexist, and every
  composition lemma would need both forms. The dependent form has few users.
- **Answers only.** Every oracle relation would then be written through `Behavior`. Polynomial
  IOPs that are compiled right away would carry promises they never use, and every oracle notion
  would need an `onData` step, because `toPlain` (record D11) sees data, not answers.
- **Data only.** Promises stay hidden in data types, and a relation that distinguishes two
  representations with the same answers would be accepted silently. Virtual oracles have no
  natural data type.

## Consequences

- Security notions lose the witness-family binders, the sigma types and the decoders. Their
  statements change shape. Each changed statement is reviewed for the same meaning, not for the
  same text.
- `Relation.language` becomes a function on sets. Statements that used `Relation.Family` over
  the shape path take a plain output relation (record D11). The intermediate relation of a
  dependent composition is plain as well.
- Oracle relations in the library state whether they are on data or on answers. A relation on
  answers lists its promises.

## Open points

- Whether `OracleRel`, `onData` and `exists_onData_iff` enter the library in rework 5 or wait for
  the first protocol that needs a relation on answers (a virtual oracle or a compiler).
- The round-by-round knowledge state functions keep witnesses indexed by the transcript
  (`appendWitness` in `ArkLib/Interactive/Security/Composition/KnowledgeStateFunction.lean`).
  This record does not change them. Whether they also become plain is a separate decision.
- The name of the promise-language helper (for example `Set.withPromise L A := L ∪ Aᶜ`), and
  whether knowledge soundness takes the promise as a separate argument instead of a union.
