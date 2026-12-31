# D23. Resource-indexed security notions

**Status:** Proposed: awaiting maintainer approval. Section 4 is implemented; sections 5 to 7 are
later work.
**Implemented by:** the PR that adds this record, for the state-restoration and Fiat–Shamir
extractors of section 4. The follow-ups of section 9 cover the rest.
**Scope:** Which security notions of the interaction layer carry a cost bound, the shape each one
should take, and how the cost model enters as a parameter. The record covers extractors in full
and adversary classes at the level of their interface.

Lean blocks marked "intended, not existing" specify work. The other names are on the branch of
the implementing PR, with their files.

## 1. Decision

Every knowledge notion of the interaction layer gets a cost-indexed form with three parts:

1. **One named extractor.** The same extractor `E` meets the probability statement at every
   query budget `Q`, with an error `error Q`.
2. **Realized by a measured program.** `E` returns the run of a named
   `PFunctor.FreeM.MeasuredProgram` on every input. The programs of section 4 are computable,
   and `#eval` runs them.
3. **A cost bound.** Every completed path of the program costs at most `budget n stmt` on an
   input whose prover log has `n` counted queries, where `stmt` is the input statement. The bound
   may therefore depend on the query budget and on the statement. The cost is the sum of declared
   prices on the path. Section 5 explains when the budget also bounds the number of operations.
   Selecting the program, its view of the input, the answers
   to its operations and the code between them are free. A program built with
   `MeasuredProgram.ofFun` has no operations and costs nothing. A cost bound is therefore
   evidence only for a named program with a reviewed instruction set, and it is not a
   running-time bound.

The cost type `ω` is a parameter. PolyFun's cost language supplies it, and a change of cost model
maps one instance to another (section 5). The probability-only notions stay as they are. Each
measured form implies its probability-only form by projection.

## 2. What carries a cost today

| Notion | Module | Cost today |
|---|---|---|
| Round-by-round knowledge (stage maps) | `Security/RoundByRound/MeasuredExtraction` | Yes: `MeasuredKnowledgeStateFunction` names a budgeted program per stage; `MeasuredStages.programAlong` composes them along a transcript |
| Straight-line knowledge | `Security/MeasuredKnowledgeSoundness`, `Security/Implications/MeasuredKnowledgeSoundness` | Yes: `nonAdaptiveKnowledgeSoundnessWithResources` for plain and oracle verifiers, and the Choreo form |
| Composition of state functions | `Security/Composition/MeasuredStages`, `Choreo/MeasuredKnowledge` | Yes: append, change of input statement, `bindPath`, `bind`, `repeatUp`, bad events |
| State-restoration knowledge | `Security/StateRestoration/Notions` | No before this PR. Now `srKnowledgeSoundnessWithResources` (section 4) |
| Fiat–Shamir knowledge (NARG) | `NonInteractive/Security`, `FiatShamir/KnowledgeSoundness` | No before this PR. Now `NARG.Verifier.knowledgeSoundnessWithResources` and the Fiat–Shamir corollary (section 4) |
| Choreo state-restoration and Fiat–Shamir knowledge | `Choreo/MeasuredFiatShamir` | Yes for an empty ambient oracle. Shared ambient queries remain open (follow-up 4) |
| Insertion, salting and grinding (#1807) | `Security/{RoundByRound,StateRestoration}/{Insert,Salt,Grind}`, `FiatShamir/{Salt,Grind}` | No. They name their extractor, but carry no program. Section 7 |
| Zero-knowledge simulators | `Security/ZeroKnowledge` | No: the simulator type places no running-time bound |
| Adversary classes | `Security/Model` (`AdversaryModel`), `Security/StateRestoration` (`srModel`) | Query budgets only. No time or space bound on any adversary |
| Computational games, such as functional-commitment binding | `Commitments/Functional/Basic` (`binding`) | No: `binding` quantifies over every adversary. A computational assumption cannot enter until the adversary class has a cost (section 6) |

Legacy `knowledgeSoundnessWithResources` (`OracleReduction/Security/Resources.lean`) and FRI's
legacy certificate carry a cost. They are outside the interaction layer and keep their own API.

## 3. Target shape

**Knowledge notions.** For a notion with extractor type `Ext`, probability statement
`Sound E Q ε` and program input `Input`, the measured form is

```lean
-- intended, not existing: a schematic of the shape; section 4 has the instances
def KnowledgeWithResources (E : Ext) (error : ℕ → ℝ≥0∞)
    (program : Key → MeasuredProgram Input (Option WitIn) ω) (budget : ℕ → StmtIn → ω) : Prop :=
  (∀ Q, Sound E Q (error Q)) ∧ E.RealizedBy program ∧
    ∀ key, (program key).CostWithin (fun x => countedQueries x) (fun n => budget n key.stmt)
```

`Key` is what selects the program: the statement, path and completed view for state
restoration, the statement and proof for a NARG. Selecting the program is free, as in every
measured contract of [the extractor-efficiency chapter](../03a-extractor-efficiency.md). The
target API gives each form three lemmas. Section 4 proves all three for state restoration and for
the NARG form:

- **forget**: the probability statement at each `Q`, and the existential notion;
- **mono**: a larger error and a larger budget;
- **charge bound**: with a monotone budget, every path costs at most `budget Q stmt` on the
  outcomes of a `Q`-bounded adversary.

**Transfers.** A theorem that builds a knowledge notion from another one builds the program from
the source program and the budget from the source budget. Section 4 does this for state
restoration and Fiat–Shamir. Section 7 states it for the transformations of #1807.

**Adversary classes.** Section 6 gives the interface only.

## 4. State restoration and Fiat–Shamir (implemented)

**State restoration.** `Security/StateRestoration/Measured.lean` defines

```lean
-- abridged from `Security/StateRestoration/Measured.lean`
def SRExtractor.Program ambient StmtIn protocol WitIn WitOut ω :=
  (stmt : StmtIn) → (path : Path protocol) → TranscriptAt plainRoles protocol path →
    MeasuredProgram (WitOut stmt path × QueryLog World × QueryLog ambient) (Option WitIn) ω

def Verifier.srKnowledgeSoundnessWithResources ... (E : SRExtractor ...) (error : ℕ → ℝ≥0∞)
    (program : SRExtractor.Program ...) (budget : ℕ → StmtIn → ω) : Prop :=
  (∀ queryBound, V.srKnowledgeSoundnessWith ... E queryBound (error queryBound)) ∧
    E.RealizedBy program ∧
    ∀ stmt path view, (program stmt path view).CostWithin
      (fun x => SRExtractor.countedQueries counts x.2.1) (fun n => budget n stmt)
```

The program reads the converted output witness, the prover's log and the verifier's log. The
size of an input is the number of counted queries in the prover's log.
`srGame_countedQueries_le` shows that this number is at most `Q` on every supported outcome of a
`Q`-bounded prover. For a budget monotone in the number of counted queries, `charge_le` turns
the size bound into the bound `budget Q stmt` on those outcomes. The forget lemmas are
`knowledgeSoundnessWith`, `knowledgeSoundness` and `exists_forall_knowledgeSoundnessWith`.
`mono` weakens the error and the budget, and `mapCost` changes the cost model (section 5).

**Transfer from round-by-round knowledge.** `StateRestoration/MeasuredOfRoundByRound.lean`
starts from a measured knowledge state function `M`, a terminal decoder `decode` and a budgeted
program `decodeProgram` for it. `MeasuredKnowledgeStateFunction.srProgram` runs `decodeProgram`
on the converted witness and then `M.stages.programAlong` along the completed view.
`Verifier.srKnowledgeSoundnessWithResources_of_rbrKnowledgeSoundness` proves the measured form
for `M.srExtractor decode` with this program, the error of
`Verifier.srKnowledgeSoundness_of_rbrKnowledgeSoundness`, and the budget

```text
decodeBound stmt + (leafBound + moves • stepBound + rootBound)
```

where `decodeBound` bounds the decoding budgets, the stage bounds are those of
`MeasuredStages.BudgetAtMost`, and `moves` bounds the number of moves on every path. This budget
does not grow with `Q`, because the program reads no log. The `_uniform` form has error
`(Q + k) * e`.

**Fiat–Shamir.** `NonInteractive/MeasuredSecurity.lean` defines the NARG form
`NARG.Verifier.knowledgeSoundnessWithResources` for a straight-line extractor and an
`Extractor.StraightLine.LogProgram`, with the same three parts.
`NARG.nargProgram_countedQueries_le` and `NARG.Verifier.knowledgeSoundnessWithResources.charge_le`
are the NARG counterparts of `srGame_countedQueries_le` and the state-restoration `charge_le`.
`FiatShamir/MeasuredKnowledgeSoundness.lean` then proves:

- `FiatShamir.viewProgram readCost stmt path` reads the completed view from the verifier's log
  with one read per challenge node of the path, at price `readCost`. The answer to a read is the
  log's entry at that key, if any. `run_viewProgram` shows that it returns `completeFromLog`.
- `FiatShamir.extractorProgram readCost program` runs `viewProgram` and then the
  state-restoration program at the view. `SRExtractor.toNARG_realizedByLogProgram` shows that
  `E.toNARG` returns its run.
- `Verifier.fiatShamir_knowledgeSoundnessWithResources_of_sr` turns the measured
  state-restoration form into the measured NARG form with the same error and the budget
  `k • readCost + budget n stmt`, where `k` bounds the challenge nodes on every path. It assumes
  that `budget` is monotone in `n` and nonnegative at `n = 0`, which covers a run that stops at
  a missing entry, and that `0 ≤ readCost`.
- `Verifier.fiatShamir_knowledgeSoundnessWithResources_of_rbrKnowledgeSoundness` combines the two
  transfers: error `(Q + k) * e` and budget
  `k • readCost + (decodeBound stmt + (leafBound + moves • stepBound + rootBound))`.

The read charge counts the reads of the verifier's log, at most one per challenge on the path.
A read that finds no entry is charged too, and the program stops there.
Finding an entry in the log is part of the answer to the read and is free, as every answer of a
measured program is. A charge per entry scanned would make the cost depend on the length of the
verifier's log, which the prover's query count does not bound (follow-up 6).

**What is not charged.** The common exclusions of
[the extractor-efficiency chapter](../03a-extractor-efficiency.md#proof-and-accounting-boundary)
apply: selecting
the program, its view, the answers to its operations and pure code between operations. In
addition, the game's payload reader and `readWitness`, the completion of the view in the
state-restoration game, and the decoder of the NARG game are not charged.

**Restriction.** `RealizedBy` asks that `E` return `pure` of the program's run. A realized
extractor is therefore deterministic and makes no oracle query. The round-by-round extractors
and their Fiat–Shamir translations meet this. A probabilistic extractor needs a measured
program with coin operations (follow-up 5).

## 5. The cost parameter

The cost type `ω` of the straight-line form and of every measured form in section 4 is a parameter.
The definitions need
`[Add ω] [Zero ω] [LE ω]`; the transfers need an ordered additive monoid
(`[AddCommMonoid ω] [PartialOrder ω] [IsOrderedAddMonoid ω]`), because they add budgets along a
composition and compare them.

- **Per-kind counts.** The round-by-round transfer works in `Kind → ℕ`: one count per kind of
  instruction, the cost type of `MeasuredKnowledgeStateFunction`. FRI's stage programs use this
  form with `extractCostBound n s d d`.
- **Change of cost model.** PolyFun's `MeasuredProgram.mapCost φ` maps every price by `φ`.
  `CostWithin.mapCost` pushes a size contract forward along a monotone additive map
  `φ : ω →+ ω'`, and `costWithin_pi_iff` and `costWithin_finsetSum` move between per-kind and
  total counts. For finitely many kinds, a measured form at `Kind → ℕ` therefore gives one at `ℕ`,
  for the total or for any natural weighting of the kinds, with the budget mapped by `φ`. If each
  instruction adds one to exactly its own kind, the total is the number of declared instructions.
  For infinitely many kinds, no monotone additive map from `Kind → ℕ` to `ℕ` gives every kind
  weight one. A sum over finitely many selected kinds does not count the others. Finitely supported
  counts, `Kind →₀ ℕ`, have a total for every type of kinds.
  `Verifier.srKnowledgeSoundnessWithResources.mapCost` and
  `NARG.Verifier.knowledgeSoundnessWithResources.mapCost` map a whole measured form along `φ`.
  `Verifier.nonAdaptiveKnowledgeSoundnessWithResources.mapCost` and its oracle form do the same for
  the straight-line form.
- **Prices and counts.** A budget bounds the sum of the declared prices on every completed path. It
  bounds the number of instructions if `ω` is a counting cost type (PolyFun's `PFunctor.CountCost`)
  and no price is `0`, by `PFunctor.FreeM.Path.length_le_total`. Examples are `ℕ`, `Kind →₀ ℕ`, and
  `Kind → ℕ` with finitely many kinds. A price of `0` hides an instruction, and prices of opposite
  sign cancel.
- **PolyFun's cost language.** PolyFun's worst-case cost (`PFunctor.FreeM.cost`, in
  `Cost/Value.lean`) and its polynomial envelopes (`PolyCost`, `FamilyPolyCost`, in
  `Cost/Sized/Growth.lean`) use the same `MeasuredProgram` and `CostWithin`. A
  security-parameter family of measured forms with a polynomial envelope is then a statement
  about `budget` alone. The reference cost language (PolyFun issue #507) and the cost gradings
  and changes of cost model of PolyFun PR #670 would instantiate `ω` without changing the
  definitions here.

## 6. Adversary-side cost classes (interface only)

Today every adversary class is a query budget or nothing. Functional-commitment binding
quantifies over every adversary, which limits it to statistical binding. A computational
statement needs a class of adversaries within a cost, and record D12 already gives adversary
models a `Resource` and a `cost`. This record fixes the interface shape and leaves the
implementation to follow-up 8.

```lean
-- intended, not existing
/-- Adversaries of type `Adv` that run as measured programs within a resource. -/
structure CostClass (Adv : Type w) (ω : Type) [Add ω] [Zero ω] [Preorder ω] where
  /-- A program and its size measure for each adversary. -/
  Program : Adv → Type
  /-- The adversary is the run of the program. -/
  realizes : ∀ adv, Program adv → Prop
  /-- Every completed path of the program costs at most `r`. -/
  within : ∀ adv, Program adv → ω → Prop
  within_mono : ∀ adv p r r', r ≤ r' → within adv p r → within adv p r'

/-- The adversaries within `r`. -/
def CostClass.Within (C : CostClass Adv ω) (r : ω) : Set Adv :=
  {adv | ∃ p, C.realizes adv p ∧ C.within adv p r}
```

A game then quantifies over `C.Within r` and states its error as a function of `r`, as D12's
errors are functions of the model's resource. An adversary's oracle queries are operations of its
program. A query budget is then the special case that charges each query one and every other
operation zero. Probabilistic polynomial time is a family of classes indexed by the security
parameter with a polynomial envelope, as in PolyFun's `FamilyPolyCost`; PolyFun PR #665
(`TimeAdm`, `IsPPTOn`) and PR #671 (timed simulation) supply the corresponding notions there.
The interface keeps the cost model a parameter, for the same reasons as section 5.

## 7. Transformations of #1807

PR #1807 adds insertion, salting and grinding as transformations of a `ProtocolSpec`, with
round-by-round, state-restoration and Fiat–Shamir transfers. Its knowledge transfers already name
their extractor: `KnowledgeStateFunction.insertMessages` runs the source extractor on
`Transcript.original π tr`. They carry no program. Once #1807 merges, each transfer needs a
measured form:

- `MeasuredKnowledgeStateFunction.insertMessages`: the stage programs of the source, read through
  the map to the original transcript. Removing the inserted messages is a map on the view. It
  is free under the exclusions of section 4, and the stage bounds stay the same.
- the measured state-restoration and Fiat–Shamir transfers for `ofInserted`, `ignoreSalt` and
  `withGrinding`, from section 4's theorems and that measured state function. The budget is the
  source budget with `moves` and `k` counted in the source protocol.

This PR does not touch the files of #1807.

## 8. Comparison with Chiesa–Yogev

[ChiesaYogev2024, v1.2, Definition 13.2.3] defines straight-line state-restoration knowledge
soundness of an IP with error `κ(s, n, t)` and extraction time `et(s, n, t)`. One probabilistic
extractor must work for every salt size `s`, instance size bound `n`, move budget `t` and
deterministic `t`-move prover. It receives the instance, the prover messages, the salts, the
challenges and the prover's move-response trace, and it runs in time `et(s, n, t)`.
[ChiesaYogev2024, v1.2, Definition 23.2.1] defines the state-restoration game for IOPs, in which
the prover sends IOP strings and salts, and each challenge is a function of the instance and the
strings and salts so far. Definition 23.2.3 states the knowledge notion for that game in the
form of 13.2.3.

| | Chiesa–Yogev 13.2.3 / 23.2.3 | `srKnowledgeSoundnessWithResources` |
|---|---|---|
| Extractor | one for all `s`, `n`, `t` | one for all `Q` |
| Error | `κ(s, n, t)` | `error Q` |
| Cost | running time `et(s, n, t)` | `budget n stmt` bounds the sum of declared prices in `ω` (section 5) |
| Size of the input | the bound `n` on the instance | the statement itself; a bound in the instance size is a special case |
| Budget index | move budget `t` | counted prover queries in the log; at most `Q` on the game's outcomes |
| Salt | a separate argument `s` | none in the game; #1807 adds salt as prover messages |
| Provers | deterministic, `t`-move | every prover within the query budget, including randomized ones |
| Extractor input | instance, messages, salts, challenges, move-response trace | statement, path, completed view, output witness, both public logs |
| Extractor kind | probabilistic | deterministic and query-free, when realized (section 4) |
| Oracles (23.2.1) | IOP strings in the game | Choreo covers `OracleVerifier.toPlain` with an empty ambient oracle (follow-up 4) |

The two notions have different interfaces, and neither implies the other in general. ArkLib
quantifies over every prover within the query budget and gives the extractor the converted
output witness of a reduction. Its failure event also asks for a valid decoded witness. A
decoder that rejects every output therefore makes the event empty. Chiesa–Yogev ask for
extraction on every accepting proof within the instance bound. Realized extractors are deterministic.
The cost is the sum of declared prices. Under the conditions in section 5, the budget also
bounds the number of operations. A running-time claim needs the
[execution contract](../03b-extractor-execution.md).

## 9. Follow-ups

These go on issue #1769.

1. **Game-side query count for NARG** (done). `NARG.nargProgram_countedQueries_le` bounds by `Q`
   the counted entries of the public log of every outcome of a `Q`-bounded prover's program, as
   `srGame_countedQueries_le` does for `srGame`.
   `NARG.Verifier.knowledgeSoundnessWithResources.charge_le` bounds the program's cost by
   `budget Q stmt` on those logs.
2. **Measured transfers for #1807.** Once #1807 merges, add the measured forms of section 7.
3. **Measured FRI.** Apply the theorems of section 4 to `Fri.friMeasuredKnowledgeStateFunction`
   for state-restoration and Fiat–Shamir knowledge of FRI.
4. **Oracle and Choreo state restoration.** For an empty ambient oracle,
   [`Choreo/MeasuredFiatShamir.lean`](../../../ArkLib/Interactive/Choreo/MeasuredFiatShamir.lean)
   proves `Choreo.toPlain_srKnowledgeSoundnessWithResources` and
   `Choreo.toPlain_fiatShamir_knowledgeSoundnessWithResources`. Extending these results to shared
   ambient queries remains open (see the [roadmap](../05-roadmap.md#native-resource-composition)).
5. **Probabilistic extractors.** A realization notion for extractors that draw coins or query
   oracles, with programs whose operations include those draws.
6. **Log-length charges.** A variant whose size measure also counts the verifier's log, so that a
   per-entry scan of the log can be charged.
7. **Change of cost model** (done). `Verifier.srKnowledgeSoundnessWithResources.mapCost` and
   `NARG.Verifier.knowledgeSoundnessWithResources.mapCost` map each measured form along a
   monotone additive map `φ`, from `CostWithin.mapCost`.
   `Verifier.nonAdaptiveKnowledgeSoundnessWithResources.mapCost` and its oracle form do so for the
   straight-line form. They keep the extractor and the error,
   map every price of the program with `MeasuredProgram.mapCost φ` and map the budget by `φ`.
8. **Adversary cost classes.** Implement section 6 and restate functional-commitment binding over
   a cost class, after D12's rework 7.
9. **Per-kind move counts and path-dependent budgets.** Let the budget depend on the path, or on
   separate message and challenge counts (`MeasuredStages.ProtocolBudgetAtMost`), instead of one
   uniform `moves` bound.
