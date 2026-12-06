# Protocol definitions and their roles

**Status:** proposed direction, 2026-12-06. This chapter states intended contracts. The
declarations it cites exist on `main`; the definitions and theorems it calls planned do not yet
exist. [Sum-check](interaction-layer/sumcheck.md#target-design-definitions-and-their-roles) is
the first protocol to follow it.

A protocol in ArkLib has one canonical definition: a modular one, assembled from small
reductions, computable, and the only one on which security is proved. Its unrolled form writes
the same protocol out round by round for auditing. Efficient implementations are separate code
connected to it by data refinement. This chapter applies to every protocol on the interaction
layer, including Sum-check, FRI, BaseFold, Spartan and WHIR.

The rule exists because protocols have accumulated versions without roles. At `b03032ef92`,
`ArkLib/ProofSystem/Sumcheck` held seven versions of Sum-check in 11,782 lines. Two of its
verifiers, `indexedVerifier` and `intervalVerifier`, are equal by unfolding
(`intervalVerifier_full_run`), yet each has its own round-by-round soundness proof.

## Definitions and their roles

| Definition | Purpose | Security | Connection to the modular definition |
|---|---|---|---|
| Modular | The canonical definition, composed from building blocks; other protocols compose with it | Proved here, once | Not applicable |
| Unrolled | Auditing: the same protocol written flat, with every message, challenge and check visible, as a paper presents it | Inherited | Derived by unfolding the modular definition, or proved to agree with it |
| Efficient implementation | Speed | By refinement | Data refinement |

**Every definition is computable.** The modular and unrolled definitions run on concrete inputs
as they stand; there is no separate executable version. Where a mathematical type is not
computable, as with Mathlib polynomials, the definition uses a computable type with a proved
equivalence, such as a CompPoly polynomial, and proofs pass through that equivalence. A
computable definition need not be fast: it may evaluate each sum directly.

## The modular definition

The modular definition is assembled from small reductions with the interaction layer's
composition operators:

- sequential composition, `append`, with `Reduction.append_completeness`,
  `Verifier.append_soundness` and `rbrKnowledgeSoundness_append`
  (`Security/Composition/RoundByRoundKnowledge.lean`);
- lifting a reduction into a larger statement and oracle context, `liftContext`, with
  `Verifier.liftContext_completeness`, `Verifier.liftContext_soundness`,
  `Verifier.liftContext_rbrSoundness` and `Verifier.liftContext_rbrKnowledgeSoundness`;
- iteration of a round-indexed family, `StageChain.Composed.iterate`
  (`StageChain/Composed.lean`), whose statement and oracle types may depend on the round:
  `Fin (n + 1) → Type` and `Fin (n + 1) → OracleBundle`.

**Building blocks state relative claims.** A building block's input and output claims refer to
the block's own data, not to its position in the enclosing protocol. A Sum-check round reduces
`Σ_{x ∈ D^(k+1)} f(x) = t` to `Σ_{x ∈ D^k} f(r, x) = g(r)`, where `f` is what the verifier
can query. It does not reduce a claim about "round `i` of `n`" that carries the challenges drawn
so far. The data that an absolute claim would carry moves into a virtual oracle (the next `f`
is the previous one with its first variable fixed) or into the context that `liftContext`
supplies. A FRI folding round likewise reduces proximity of `f` to one code to proximity of the
folded function to the next code, with no reference to the round index beyond the code
parameters.

Absolute claims cost three things, all seen in the current Sum-check code:

- every split of a run needs index arithmetic and transports along equalities such as
  `count + 1 + start = count + (1 + start)`;
- a round-by-round state that refers to the last round ties the soundness proof to that
  endpoint, which limits `intervalVerifier_soundness` to suffixes;
- a full run, a partial run and a single round each need their own completeness and soundness
  statements.

With relative claims, a partial run is the iteration of fewer rounds, and each block's security
is proved once, at the block.

**Security follows from composition.** A protocol proves completeness and round-by-round
(knowledge) soundness for each building block. The composition theorems then give the protocol's
security with the summed errors, and `Verifier.soundness_of_rbrSoundness` turns round-by-round
soundness into soundness.

**Planned: security of iteration.** Stage chains have completeness theorems only
(`Security/Composition/ChainCompleteness.lean`). Soundness, round-by-round soundness and
round-by-round knowledge soundness for `StageChain.Composed.iterate` are planned, proved once
from the `append` theorems. Sum-check, FRI and BaseFold need them.

## The unrolled definition

The composed modular definition already specifies the whole protocol; its unrolled form writes
that protocol as one flat interaction, with each message, each challenge and each verifier check
in order and the challenges visible as a vector. A reader can compare it line by line with a
paper or a protocol specification, and an auditor can check that no check is missing.

Preferably the unrolled form is obtained by unfolding the modular definition, so that nothing
needs proving. A hand-written unrolled form, for example one whose layout follows a paper, is
connected by agreement (below). Either way it proves no security theorem of its own.

## Efficient implementations and data refinement

An efficient implementation uses different algorithms and datatypes from the definition: field
elements in Montgomery form, multilinear polynomials as evaluation tables that the prover halves
each round, mutable arrays, and messages as bytes. Some concrete values have no counterpart in
the definition, and the definition's operations have no counterpart step for step. Equal
behavior on the definition's types therefore cannot be stated directly. The connection is a data
refinement:

- an abstraction function, or relation, from each concrete type to the definition's type;
- each concrete prover and verifier step commutes with the abstraction;
- messages cross the boundary through encoding and decoding functions that are inverse on valid
  inputs, and the concrete verifier rejects every input that does not decode.

Soundness depends only on the verifier, so the verifier's refinement is the one that security
rests on. The prover's refinement gives completeness; a randomized prover's refinement is an
equality of output distributions. The verifier's refinement must preserve every check of the
definition, including checks on values the prover sends in the clear. A check lost between
specification and code is the failure mode of the Plonky3 FRI verifier, which did not check
the degree of the final polynomial.

If the efficient code is written outside Lean and extracted, for example from Rust with Hax or
Aeneas, the refinement also depends on the extraction tool.
[End state, section 6](00-end-state.md#6-refinement-obligations-at-the-executable-boundary)
lists further obligations at this boundary: randomness and hash APIs, partiality, memory traces,
resource use, and constant-time behavior.

## Connecting definitions

**Agreement transfers security.** `Interactive.OracleVerifier.Agrees V V'`
(`Security/Agreement.lean`) says that two oracle verifiers on the same protocol tree decide the
same way on every completed run. Agreeing verifiers satisfy the same security notions:
`Agrees.completeness_iff`, `Agrees.soundness_iff`, `Agrees.knowledgeSoundness_iff`,
`Agrees.rbrSoundness_iff` and `Agrees.rbrKnowledgeSoundness_iff`. `OracleVerifier.cast`
transports a verifier along an equality of protocol trees and keeps its security
(`soundness_cast`, `rbrSoundness_cast`, `rbrKnowledgeSoundness_cast`). Connecting a hand-written
unrolled definition therefore needs two facts: the composed protocol tree equals the flat one,
and after that transport the two verifiers agree. The honest provers are connected by an
equality of run distributions.

These rules keep the number of definitions small:

- **Prove security once**, on the modular definition. No other definition proves a security
  theorem independently.
- **Give each definition a role** from the table above. Two definitions with the same role are
  duplicates; keep one.
- **Read a hard connection proof as a warning.** If two definitions are costly to connect, they
  model different things, or one of them has the wrong abstraction.
- **Budget for maintenance.** Each definition must be updated when the interaction layer
  changes, so each extra definition and its connection proof should stay small.

## One protocol description

Today each definition is written by hand. In the end state, one protocol description drives
all of them: the verifier, the honest prover and the unrolled form are derived from it, and all
of them run. The connection between the modular and unrolled forms then holds by construction.
Efficient implementations remain separate and connect by data refinement.

A choreography design, in which one script describes a run from both parties' views and the
verifier and prover are its projections, is a candidate for this description. It is not on
`main`. The roles and rules above apply to hand-written definitions until a description
language lands, and they are the contract such a language must meet.

## Planned work

1. Soundness, round-by-round soundness and round-by-round knowledge soundness for
   `StageChain.Composed.iterate`.
2. Sum-check as the first instance: a computable relative round, its iteration, and its unrolled
   form. The
   [Sum-check target design](interaction-layer/sumcheck.md#target-design-definitions-and-their-roles)
   gives the steps and the duplicates they remove.
3. FRI and BaseFold folding rounds as relative building blocks on the same iteration theorem.

The [roadmap](05-roadmap.md#protocol-definitions) records these items with their acceptance
checks.
