# Witness types indexed by the prover's context

**Status** Draft design against ArkLib at `985998d8db`. The owner has settled the output index.
The Lean sketches specify prototype targets. They have not been elaborated.

A reduction should check the witness the prover actually outputs against the statement the
verifier actually accepts. Give the witness a type indexed by the input context and the public
prover messages on the shape path. This Lean typing rule lets the prover submit a witness before
the verifier decides. It also lets a prover choose a size that determines its witness type.

## The problem

### The current judgement can change the submitted witness

Chiesa and Yogev (CY) state straight-line knowledge soundness for **proofs** in Definition
23.1.6 of the edition pinned by ArkLib. Their event is acceptance and failure to extract a
valid input witness. Section 10.2 of that edition concerns adaptive soundness. The corresponding
**reduction** event checks the verifier's output instance and the prover's output witness
together. Arnon, Boneh, and Fenzi give that event explicitly in Definition A.3 for interactive
oracle reductions (IORs). ArkLib's legacy `Verifier.knowledgeSoundnessWith` checks precisely
this output pair. The paper also bounds extraction time. ArkLib's classical straight-line
interface by itself gives no such bound. [CY, pinned edition](https://github.com/hash-based-snargs-book/hash-based-snargs-book/blob/305fa3d9d19ee6dba135de64b3156d1760df8426/snargs-book.pdf) · [IOR Definition A.3](https://eprint.iacr.org/2026/680.pdf#page=44) · [Legacy game, line 379](../../../ArkLib/OracleReduction/Security/Basic.lean#L379)

The interaction layer lets a strategy return an arbitrary `ProverOut tr`.
A member of `Relation.Family (Path protocol) StmtOut` has witness type
`(outputRelation tr.path).Witness t` at the verifier's accepted value `t`.
The return type of the strategy cannot refer to that future value. To bridge the two types,
`Extractor.OutputDecoder` lets the caller read an optional claim from the prover output,
read an optional relation witness from the whole outcome at an accepted verdict, and convert
that witness to the extractor's input type. `OutputJudgement.valid` uses the verdict and the
decoded witness. Only `OutputJudgement.honest` also checks claim agreement.
[Relation](../../../ArkLib/Relation/Basic.lean#L31) · [Decoder](../../../ArkLib/Interactive/Security/Extractor.lean#L301) · [Both events](../../../ArkLib/Interactive/Security/Model.lean#L116)

The classical plain and oracle wrappers take a decoder. The adaptive interactive and NARG
wrappers take a decoder **per chosen statement**. The plain state-restoration (SR) knowledge **definition** takes separate functions for the claim, the witness, and conversion. The generic knowledge
definition takes a judgement and an extraction interface. Round-by-round (RBR) knowledge
already accepts a terminal witness directly. These differences matter in four examples.

| Case | What the present game establishes |
| --- | --- |
| Missing witness | A witness reader that always returns `none` gives the knowledge bad event mass zero. The extractor must still meet its marginal and cost obligations. |
| Chosen input | In `NARGDecoder` the same unit proof, witness, and verdict yield a valid output only on the true input. The *output relation* accepts the unit pair on either input. The decoder makes the difference. |
| Completed challenge | In `StateRestorationWitness.Coin`, at budget zero, XOR of a fixed Boolean payload with a fresh completion bit gives sharp error ½ for the named failing extractor. Reading the payload directly gives bad mass 1 for payload `true` and 0 for `false`. Thus the worst-case error for that extractor changes to 1. |
| Guess of a fresh verdict | In `NARGExtractionSequence.FreshBit`, `guessDecoder.witness` already returns the submitted bit. The **relation** requires equality with a bit the decision draws later. Error ½ persists under a direct read. The composed unit-output verifier still has error 1 on the false input. |

The last case distinguishes an artificial decoder filter from a genuine relation. If the relation
accepts every bit, a caller could previously discard mismatches at decoding time. Removing that
choice restores bad mass 1 for a failing extractor. If the relation itself requires a match,
changing its event would change the mathematical claim. [Input-dependent test](../../../ArkLibTest/Interactive/NARGDecoder.lean) · [XOR test](../../../ArkLibTest/Interactive/StateRestorationWitness.lean#L154) · [Fresh-bit counterexample](../../../ArkLibTest/Interactive/NARGExtractionSequence.lean#L208)

### History of the interface

The dates below are GitHub merge dates in UTC. The two December merges occurred on December 2
in Arizona.

| Merge | Relevant change |
| --- | --- |
| [#1473](https://github.com/Verified-zkEVM/ArkLib/pull/1473), Nov 9, `3b2e5039ce` | The original core `OutputJudgement` in `ArkLib/Interaction/Core/Security/Completeness.lean` took a total witness reader with result `P.Witness () stmt` given `verdict obs = some stmt`. |
| [#1573](https://github.com/Verified-zkEVM/ArkLib/pull/1573), Nov 25, `3ce0c95d9f` | Removed the older generic layer. Its `Reduction.then` passed `⟨i, stmt, tr₁⟩` to the suffix. Its middle statement and witness *types* depended on `i` and the old tree path. That path could record challenge values. |
| [#1647](https://github.com/Verified-zkEVM/ArkLib/pull/1647), Dec 3, `438c85d9ea` | Added plain statement-keyed SR. Made claim and witness readouts optional and introduced `Extractor.OutputReader` and `Extractor.OutputDecoder`. |
| [#1661](https://github.com/Verified-zkEVM/ArkLib/pull/1661), Dec 3, `e54ac52386` | Addressed [#1649](https://github.com/Verified-zkEVM/ArkLib/issues/1649) from #1647 by passing the authoritative completed view to the SR witness reader, allowing optional claims in concrete completeness, and updating the legacy constructors. Addressed [#1651](https://github.com/Verified-zkEVM/ArkLib/issues/1651) from #1648 by allowing the SR-to-RBR witness conversion to fail and requiring it to succeed on supported valid acceptances. |

GitHub records #1649 as closed and #1651 as open at this audit on December 5. The merged
code contains the partial conversion requested in #1651.

The legacy bridges use `Extractor.OutputReader.ofPair`, which reads the second component,
and use identity conversion. The NARG proof specialization supplies the unique unit witness.
The Fiat–Shamir transfer constructs SR readouts from the supplied NARG decoder. Its
`FiatShamir.srWitness` ignores the completed SR view. General SR readouts can use it.
[Plain bridge](../../../ArkLib/Interactive/Legacy/Security.lean#L501) · [Oracle bridge](../../../ArkLib/Interactive/Legacy/OracleKnowledge.lean#L188) · [Unit specialization](../../../ArkLib/Interactive/NonInteractive/Security.lean#L125) · [SR translation](../../../ArkLib/Interactive/FiatShamir/KnowledgeSoundness.lean#L102)

## Proposal

### The context and the prover output

Use the same index for the tree's continuation, the output statement type, and the output
witness type. At input context `c` and tree `tree c`, the output index is `⟨c, tr.path⟩`.
D1 keeps the public prover messages in that path. It erases the values of challenges and oracle
messages. The prover knows the public messages it submits. In the BCS transformation a
commitment replaces an oracle payload on the compiled public path. The commitment alone supplies no payload with which to index a
compiled witness.
[D1](../interaction-rebuild/D1-signatures-and-shape.md) · [Transcript.path](../../../ArkLib/Interactive/Transcript.lean#L87) · [Oracle elimination design](../04-oracle-elimination-compiler.md)

```lean
-- intended, not existing
structure CtxRelation (C : Type) (S : C → Type) where
  Witness : C → Type
  rel : (c : C) → S c → Witness c → Prop

def CtxRelation.language {C : Type} {S : C → Type} (R : CtxRelation C S) (c : C) :
    Set (S c) := {x | ∃ w, R.rel c x w}

variable {C : Type} (tree : C → Protocol) (S : C → Type)
abbrev EndCtx := (c : C) × Path (tree c)
variable (T : EndCtx tree → Type)
variable (I : CtxRelation C S) (O : CtxRelation (EndCtx tree) T)

-- At a fixed c these are ordinary output families for the existing runner.
abbrev Submitted (c : C) (tr : Transcript plainRoles (tree c)) :=
  O.Witness ⟨c, tr.path⟩
abbrev HonestOut (c : C) (tr : Transcript plainRoles (tree c)) :=
  Option (T ⟨c, tr.path⟩) × O.Witness ⟨c, tr.path⟩
```

A context-indexed relation embeds into today's API as `fun c => Relation.ofRel (I.rel c)`.
Choose the public input context with the protocol, before the security quantifiers. For example,
an indexed constraint system can put its size in `c` and its instance values in `S c`.
A top-level game may put the entire explicit input in `c` when the parties have it. At an
internal boundary the only extension is the prefix path. Treating the verifier's verdict, its
oracle answers, or its concrete output oracles as a fresh input context would evade the rule.
Changing the value of a public input may change a relation explicitly indexed by that input.
For a theorem about one output relation independent of the chosen statement, quantify over
`x : S c` with the same `O`, or prove the relation factors through the advertised size.

Use the witness itself as the malicious prover's return value. A strategy may carry arbitrary
private data before returning it. An honest reduction also returns its own claim when it has
one. The optional claim accommodates honest endpoints with no claim on rejection. At an append
boundary the prefix hands a statement to the suffix prover. The pair
`(t : T k) × O.Witness k` supplies a total claim and uses the same witness type at every
`t`. Prefix completeness reads this pair as `(some t, w)`. D3 still allows arbitrary transcript-indexed private outputs in the execution API.
A protocol that keeps auxiliary output can put it beside the witness and use a fixed product
projection. Changing that auxiliary data alone cannot change the witness that the game checks.

### Security definitions

Here are the intended plain interfaces at one fixed input context. In these signatures `s` is
its tree, `X` its statement type, `A` its input witness type, and `rin : X → A → Prop` its input
predicate. Write `T : Path s → Type` and `O : CtxRelation (Path s) T` for the restrictions
of the global families at that context. The same `O` applies to every `x : X`. The signatures use one ambient specification for both parties. The existing lawful embeddings
extend them to a smaller verifier specification. The soundness signature already exists.

```lean
-- intended, not existing
variable {ι X A : Type} {ambient : OracleSpec ι} {s : Protocol}
variable {T : Path s → Type}
abbrev W (O : CtxRelation (Path s) T) (tr : Transcript plainRoles s) := O.Witness tr.path
abbrev H (O : CtxRelation (Path s) T) (tr : Transcript plainRoles s) :=
  Option (T tr.path) × W O tr
local notation "RunOracle" => StatefulOracle unifSpec (ambient + challengeSpec plainRoles s)

Reduction.completeness
  (rin : X → A → Prop) (O : CtxRelation (Path s) T)
  (R : Reduction ambient s X (fun _ => A) T (H O)) (oracle : RunOracle) (ε : ℝ≥0∞) : Prop
Verifier.soundness (V : Verifier ambient s X T) (oracle : RunOracle)
  (Lin : Set X) (Lout : (p : Path s) → Set (T p)) (ε : ℝ≥0∞) : Prop
Verifier.classicalKnowledgeSoundnessWith (V : Verifier ambient s X T) (oracle : RunOracle)
  (rin : X → A → Prop) (O : CtxRelation (Path s) T)
  (E : Extractor.StraightLine ambient s (fun _ : X => A) (W O)) (ε : ℝ≥0∞) : Prop
Verifier.classicalKnowledgeSoundness (V : Verifier ambient s X T) (oracle : RunOracle)
  (rin : X → A → Prop) (O : CtxRelation (Path s) T) (ε : ℝ≥0∞) : Prop
```

Write `v` for the verifier's optional verdict and `p` for the path in the outcome.

- **Completeness.** For all `x w` with `rin x w`, run the honest prover on that very `w`.
  With probability at least `1 - ε`, its output `(claim, w')` satisfies
  `∃ t, v = some t ∧ claim = some t ∧ O.rel p t w'`. Compare the two parties' actual
  outputs even at a terminal reduction. Reading only the verifier's statement would certify
  a prover that hands the wrong statement to the next stage. A failed run contributes no
  success mass. For a proof the accepting claim and output witness can both be unit.
- **Soundness.** For every adversary and arbitrary private output family, the probability of
  `x ∉ Lin ∧ ∃ t, v = some t ∧ t ∈ Lout p` is at most `ε`. Keep the existing
  language-based definition and its quantification over provers that need never produce a witness.
- **Knowledge soundness with extractor `E`.** For every adversary let `μ` be the joint
  extraction experiment on `⟨x, obs, extracted⟩`. Its projection onto `(x, obs)` must equal
  the run distribution, its interface cost must meet the budget, and it must satisfy
  `μ {⟨x, obs, extracted⟩ | (∃ t, obs.2.2 = some t ∧ O.rel obs.1.path t obs.2.1) ∧ ∀ w ∈ extracted, ¬ rin x w} ≤ ε`.
  On acceptance pass the submitted `obs.2.1` to `E` with
  the input, transcript, and the two world-query logs in the state left by the run.
  The bridge to the decoder interface fills its unused claim field with `none`. The
  validity event uses the verifier's verdict and the submitted witness.
  On rejection record `none`. Extraction may also return `none` on acceptance. Classical
  straight-line cost is zero. Use the discrete spaces and marginal condition of the present
  model. Knowledge soundness quantifies `∃ E` **before** the adversary.

For oracle reductions the same three signatures use `s : OracleProtocol`, `oracleRoles`,
input bundle `B`, and output bundles `D : Path s → OracleBundle`. More precisely substitute
`X × B.Data` for the input relation domain and `U p := T p × (D p).Data` for the output
relation domain. Take `O : CtxRelation (Path s) U`, `W tr := O.Witness tr.path`, and
`H tr := Option (U tr.path) × W tr`. The reduction argument is
`OracleReduction ambient s X B (fun _ => A) T D H`, the verifier argument is
`OracleVerifier ambient s X T B D`, and the extractor is
`Extractor.OracleStraightLine ambient s (fun _ : X × B.Data => A) W`.
The honest claim comparison includes the materialized output data. The verifier itself still
receives only the explicit input and query access. [Oracle verifier and output](../../../ArkLib/Interactive/Oracle/Verifier.lean#L102) · [Completeness](../../../ArkLib/Interactive/Security/Completeness.lean#L142) · [Knowledge soundness](../../../ArkLib/Interactive/Security/KnowledgeSoundness.lean)

### Composition

**Append works with a shared middle relation and agreement on the middle statement.** Fix
`c` and write `M p` for the prefix output statement type and `B p` for its witness type.
The middle context is `⟨c,p⟩`. In particular, the suffix witness family is constant in its
input statement. Today's `Reduction.append` takes a dependent pair at the handover, even
when the witness fibre is constant. Use `(t : M p) × B p` with the same `B p` at every `t`.

```lean
-- intended, not existing as a context-indexed API
variable {s₁ : Protocol} {s₂ : Path s₁ → Protocol}
variable {M B : Path s₁ → Type}
variable {U : (p : Path s₁) → Path (s₂ p) → Type}
variable {Out : (p : Path s₁) → Transcript plainRoles (s₂ p) → Type}

Reduction.append
  (R₁ : Reduction ambient s₁ X (fun _ => A) M (fun tr => (t : M tr.path) × B tr.path))
  (R₂ : (p : Path s₁) → Reduction ambient (s₂ p) (M p) (fun _ => B p) (U p) (Out p)) :
  Reduction ambient (s₁.append s₂) X (fun _ => A) (splitFamily U) (splitOut Out)
```

Choose `Out p tr₂` with its witness field at `⟨⟨c,p⟩,tr₂.path⟩`.
`Path.split` and `Transcript.split_paths_eq` identify this index on an appended run.
The suffix prover receives the prefix prover's pair. The suffix verifier receives the accepted
prefix verdict. Prefix completeness establishes equality of the two statements and validity
of the handed-over witness. With one middle relation and identity input conversion, today's
`hglue` follows by projection. The proof still needs `hreorder` (or its pure or stateless
sufficient condition) and suffix completeness from **every** possible ambient start state.
The error remains `ε₁ + ε₂`. The oracle theorem also takes `OutputCompatibility` to construct
the appended verifier. [Append](../../../ArkLib/Interactive/Composition/Reduction.lean#L175) · [Plain and oracle completeness](../../../ArkLib/Interactive/Security/Composition/Completeness.lean#L327)

**Knowledge composition still needs a seam proof.** `KnowledgeStateFunction.append` requires
every true suffix root to extract `some w` with `validMid stmt tr₁ w`. A common carrier gives
the right type for `w`. It supplies no proof of validity. The standalone plain
`Verifier.rbrKnowledgeSoundness_append_prefix` additionally identifies every supported accepted
middle statement with `mid stmt tr₁`, relates the suffix input predicate to prefix validity
(`glue`), and transfers the output predicate (`hout`). With shared relations
`midWitness` can be identity and `outWitness` can transport along the split. Keep the
accepted-middle premise and the combined draws and errors. The oracle code proves acceptance
decomposition with routed data and a shared intermediate state. Its fixture composes
certificates using a separate acceptance lemma. It supplies no general standalone oracle
knowledge composition theorem. Unconditional sequential composition of classical NARG knowledge
fails even with direct reads, as the fresh-bit test above shows.
[Certificate seam](../../../ArkLib/Interactive/Security/Composition/KnowledgeStateFunction.lean#L590) · [Standalone theorem and oracle decomposition](../../../ArkLib/Interactive/Security/Composition/RoundByRoundKnowledge.lean#L440)

### Oracle outputs and context lenses

**Oracle routing works with path-indexed carriers.** D3 and D6 distinguish the shape path,
the verifier view, and the full transcript. `decide` sees public messages, challenge values,
and markers for sent oracles. It reaches payloads through queries. `outputMap` sees the
explicit input, path, and view and returns a lawful `OracleMap`. Its data component can
materialize an output from the input and sent oracles. Its query implementation must agree
with that data component. It cannot query the ambient oracle or take the decision result as
an argument. Consequently a challenge may change the *value* of an exported oracle, even for
the same path and witness type. The output predicate may inspect the accepted pair. An answer-only relation additionally
needs invariance under equal oracle behaviour.
[D3](../interaction-rebuild/D3-transcript-indexed-state.md) · [D6](../interaction-rebuild/D6-oracle-access.md) · [Output compatibility](../../../ArkLib/Interactive/Composition.lean#L769)

**Lifting needs maps between the declared contexts.** Use `f : Couter → Cinner` and a
statement projection `∀ c, Souter c → Sinner (f c)`. Instantiate today's lenses on the
same tree at each context (or transport along a specified tree equality). The output indices
then correspond by `⟨c,p⟩ ↦ ⟨f c,p⟩`. The honest `WitnessLens.lift` may compute a new
*witness value* from the input witness and the full transcript. It must also map an honest
inner claim by the statement lens. The lifted prover commits to its outer witness in its
own output. For extraction, `witOutProj` projects that outer witness into the inner carrier
and `witInLift` lifts an extracted input witness back. These maps belong to a proof relating
two protocols, after each game's relation and direct read have been fixed.

Retain `ContextLens.IsComplete` on compatible honest outcomes, `StatementLens.IsSound`, and
`ExtractorLens.IsKnowledgeSound`. The RBR knowledge lift uses a nonempty inner input witness
type at each projected input for its second disjunct. The existing transfer covers RBR
knowledge. A classical straight-line transfer would need a separate extractor and experiment
law. The oracle lens's `projOracle` sees the outer explicit input, and `liftOracle` also sees
the path. Neither sees the completed view. When the two runs have the same outer input and path, a lift can implement
`x ↦ f (xor x r)` for a challenge `r` that the lens cannot see only if the inner output data
supplies the necessary dependence on `r`.
[Plain lenses](../../../ArkLib/Interactive/LiftContext.lean#L54) · [Oracle lenses](../../../ArkLib/Interactive/Oracle/LiftContext.lean#L102) · [Lift-context record](lift-context.md)

### Round-by-round knowledge and state restoration

**The direct terminal witness works. Restricting every intermediate witness would fail.**
At a fixed context the intended verifier-level RBR signature is the following specialisation.
The oracle version uses the materialized claim type above and a draw on `viewRoles`. Its
local errors and intermediate witnesses still use the full prefix.

```lean
-- intended, not existing as a context-indexed API
abbrev Verifier.rbrKnowledgeSoundness {σ : Type} [Nonempty σ]
    (V : Verifier ambient s X T) (impl : QueryImpl ambient (StateT σ ProbComp))
    (rin : X → A → Prop) (O : CtxRelation (Path s) T)
    (draw : PrefixDraw plainRoles ProbComp s) (ε : PrefixError plainRoles s) : Prop :=
  Interactive.rbrKnowledgeSoundness plainRoles s rin
    (fun x tr (w : O.Witness tr.path) =>
      V.validAcceptance impl x tr {t | O.rel tr.path t w}) draw ε
```

The certificate still quantifies over every receiver prefix and history. Its bad challenge
takes a false state at the backward image of a witness to a true state at that witness.
`extractLeaf` takes the supplied terminal witness into a possibly history-dependent
certificate witness. `extractStep` moves it backwards and `extractRoot` returns an optional
input witness. The root obligation applies on every input. The terminal obligation uses
`V.validAcceptance` from a supported verifier decision at some ambient state.
[RBR definition](../../../ArkLib/Interactive/Security/RoundByRound/KnowledgeSoundness.lean#L126) · [Backward extraction](../../../ArkLib/Interactive/Security/RoundByRound/Extraction.lean#L195)

In the plain SR game the adversary submits `⟨x,p,w'⟩` before the game completes the keyed
challenges and runs the decision. Set `W x tr := O.Witness tr.path` at the RBR boundary
and use the **same predicate** `O.rel` there. Given `view : PlainView s p`, transport
`w' : O.Witness p` along `view.2.symm` and apply `F.extractAlong x view.1` to it.
This transport only changes the name of the path. In today's theorem `decode` specialises
to `some` and `hrel` follows with the same witness. The completed challenges can affect
backward extraction even though they cannot change the submitted witness.
[SR game](../../../ArkLib/Interactive/Security/StateRestoration/Plain.lean#L56) · [RBR implication](../../../ArkLib/Interactive/Security/StateRestoration/OfRoundByRound.lean#L267)

Issue #1651 matters when *reusing* a certificate with a different terminal type. Its fixture
uses `{_ : Unit // challenge tr = true}`, empty on the rejecting transcript. A total map
from the new unit carrier into that old type cannot exist there. Restate the terminal type as
`Unit` and use the accepting predicate for the challenge condition, or retain a partial
conversion as a lemma about that particular certificate with a proof of success on valid
acceptances. A total `extractLeaf` into an empty *internal* leaf from an inhabited external
carrier is likewise impossible. Such a certificate must change its internal state (for example,
use an optional internal witness and a false predicate at failure). The direct SR game
requires no default witness of an empty type. A trace-only extractor still needs the
factorisation premise in the existing `_of_factors` theorem.

Keep the present hypotheses of the node-indexed implication: uniform samplable challenges,
decidable keys, a nonempty ambient state for the verifier wrapper, and a counting predicate
that counts every keyed challenge query. At adversary budget `Q` the bound is
`Q * (⨆ i, ε i) + ⨆ p, ∑ i ∈ challengeNodesOn plainRoles s p, ε i`.
If each node error is at most `e` and each path has at most `k` challenge nodes, one
certificate extractor works at every `Q` with error `(Q + k) * e`.
[Uniform bound and factorisation](../../../ArkLib/Interactive/Security/StateRestoration/OfRoundByRound.lean#L291)

### Adaptive games and the Fiat–Shamir transfer

**At a fixed context the games work with a single output relation.** A tagged classical
prover has a fixed input. An adaptive interactive prover first chooses an input and private
state using coins and world queries, then interacts on that input. The extractor receives the
chooser's world log followed by the prover's log. A NARG prover chooses its input, proof, and
private output in its bounded program. An SR adversary can query the statement-keyed cache
*before* submitting its input, path, and witness. Completion and extraction use the state
that program left. Keep these experiments distinct. For SR and NARG apply `IsQueryBoundP`
to the adversary's program with its original counting predicate. The verifier's completion
and extraction queries do not consume that budget.
[Adaptive experiment](../../../ArkLib/Interactive/Security/StateRestoration/Adaptive.lean#L79) · [NARG game](../../../ArkLib/Interactive/NonInteractive/Security.lean#L48) · [SR notions](../../../ArkLib/Interactive/Security/StateRestoration/Notions.lean#L105)

Below, `Proof` is the single NARG message, `U : Proof → Type` its output statement family,
and `m` the ambient specification of the NARG. An input predicate with fixed carrier `A`
uses the type `X → A → Prop`. The SR game uses `ambient` for source verifier queries.
All three knowledge games use the marginal, cost, and bad event specified above.

```lean
-- intended, not existing
Verifier.adaptiveKnowledgeSoundnessWith
  (V : Verifier ambient s X T) (world : StatefulOracle unifSpec ambient)
  (rin : X → A → Prop) (O : CtxRelation (Path s) T) {Adv : Type u}
  (play : Adv → AdaptiveProver ambient X s (fun tr => O.Witness tr.path))
  (E : Extractor.StraightLine ambient s (fun _ : X => A) (fun tr => O.Witness tr.path))
  (ε : ℝ≥0∞) : Prop

NARG.Verifier.knowledgeSoundnessWith {j : Type} {m : OracleSpec j}
  {Proof : Type} {U : Proof → Type}
  (V : NARG.Verifier m X Proof U) (world : StatefulOracle unifSpec m)
  (counts : ℕ ⊕ j → Prop) [DecidablePred counts]
  (rin : X → A → Prop) (O : CtxRelation Proof U) (Q : ℕ)
  (E : Extractor.StraightLine m (Protocol.narg Proof) (fun _ : X => A)
    (fun tr => O.Witness (Protocol.narg.pathEquiv tr.path))) (ε : ℝ≥0∞) : Prop

Verifier.srKnowledgeSoundnessWith
  (V : Verifier ambient s X T) (world : StatefulOracle unifSpec ambient)
  (counts : ℕ ⊕ (ι ⊕ (X × ChallengeNode plainRoles s)) → Prop) [DecidablePred counts]
  [DecidableEq X] [DecidableEq (ChallengeNode plainRoles s)]
  [∀ q, SampleableType (challengeSpec plainRoles s q)]
  (rin : X → A → Prop) (O : CtxRelation (Path s) T)
  (E : SRExtractor ambient X s (fun _ => A) (fun _ p => O.Witness p))
  (Q : ℕ) (ε : ℝ≥0∞) : Prop
```

Adaptive interactive knowledge and fixed-budget SR knowledge existentially quantify the named
extractor. Uniform NARG knowledge at `error : ℕ → ℝ≥0∞` means `∃ E, ∀ Q, With E Q (error Q)`,
where `With` denotes its fixed-budget game. SR and NARG soundness keep their language arguments
and bound the same false-input event as ordinary soundness in their respective bounded games.

**Fiat–Shamir works for plain protocols.** The compiler sends the source shape path as one
message. The compiled decision applies `Protocol.narg.pathEquiv` and completes that path using
keys `(x, challengeNode)`. The current honest `FiatShamir.ProverOutput` also retains the
source view and its private output. Project the honest claim and witness when compiling a
context-typed reduction. The authoritative view for verification and extraction always comes
from completion or its log. An adversary's private copy cannot supply it.

```lean
-- intended, not existing
variable [DecidableEq X] [DecidableEq (ChallengeNode plainRoles s)]
variable [∀ q, SampleableType (challengeSpec plainRoles s q)]
local notation "FSWorld" => ambient + keyedChallengeSpec X s
local notation "FS" => Protocol.narg (Path s)

theorem Verifier.fiatShamir_knowledgeSoundness_iff_sr
    (world : StatefulOracle unifSpec ambient) (V : Verifier ambient s X T)
    (counts : ℕ ⊕ (ι ⊕ (X × ChallengeNode plainRoles s)) → Prop) [DecidablePred counts]
    (rin : X → A → Prop) (O : CtxRelation (Path s) T) (Q : ℕ)
    (E : Extractor.StraightLine FSWorld FS (fun _ : X => A)
      (fun tr => O.Witness (Protocol.narg.pathEquiv tr.path))) (ε : ℝ≥0∞) :
    NARG.Verifier.knowledgeSoundnessWith V.fiatShamir (world.prod (.cached _))
      counts rin O Q E ε ↔
    V.srKnowledgeSoundnessWith world counts rin O E.toSR Q ε
```

The uniform version quantifies one extractor before all budgets on **each** side. The reverse
direction uses `SRExtractor.toNARG` and the round trip `E.toNARG.toSR = E`. The fixed-extractor
equivalence still needs the projection of the joint experiment, both query-bound translations,
and the reconstruction of the completed view from the verifier log. The compiled protocol
has no challenges of its own. The common index identifies the witness through this projection.
It proves neither equality of the logs nor a BCS security transfer.
[Compiler](../../../ArkLib/Interactive/FiatShamir/Compiler.lean#L45) · [Extractor translations](../../../ArkLib/Interactive/FiatShamir/Extractor.lean#L118) · [Existing transfer](../../../ArkLib/Interactive/FiatShamir/KnowledgeSoundness.lean)

**Adaptive choice of tree size needs a game that binds the choice.** For a public size fixed
by setup, use the ordinary Lean family `(c : C) → Reduction … (tree c) …`. For a size that
the prover announces during the protocol, use one tree with an initial public size message
and the appropriate subtree. If the input already specifies the size, the verifier must
check the announced size against it. This encodes an extra message and changes the proof
path and the keyed oracle. Any claim of equivalence to the original protocol needs a proof.

For a size chosen *as part of the input*, retain the family of trees and add a dependent
adaptive game around it. The core `Reduction` need not change. The chooser must return a
tagged instance, the run must select that fibre, and a single extractor must handle every
choice. The present fixed-tree `AdaptiveProver`, `keyedChallengeSpec`, `AdversaryModel`'s
common outcome type, and NARG proof type do not express all these dependencies by themselves.
Even with a constant tree, a witness type that varies with the chosen input needs an
input-indexed prover output or a tagged representation connected to the input by a proof.

```lean
-- intended, not existing: types for the adaptive family
variable {C : Type}
abbrev Instance (S : C → Type) := (c : C) × S c
abbrev Key (S : C → Type) (tree : C → Protocol) :=
  (x : Instance S) × ChallengeNode plainRoles (tree x.1)
abbrev KeyAnswer (S : C → Type) (tree : C → Protocol) (k : Key S tree) :=
  challengeSpec plainRoles (tree k.1.1) k.2
-- An SR program can query any key before it submits this dependent result.
abbrev Submission (S : C → Type) (tree : C → Protocol) {T : EndCtx tree → Type}
    (O : CtxRelation (EndCtx tree) T) :=
  (x : Instance S) × (p : Path (tree x.1)) × O.Witness ⟨x.1, p⟩
```

For interactive choice, bind `⟨x,state⟩` in the chooser's oracle state and run
`prover x state` at `tree x.1`. For SR use one cached oracle for the specification
`KeyAnswer S tree : OracleSpec (Key S tree)`. Include the full input statement in the key even when two
statements have the same size. Pack outcomes as `Σ x, OutcomeAt x` and extraction results
as `Σ x, OutcomeAt x × Option (I.Witness x.1)`. This makes the marginal compare the chosen
input and the run in its own fibre. For example, if independent Boolean keys at two sizes each give a favourable bit with
probability ½, an adversary that samples both can choose a favourable size with probability ¾.
A per-size bound proved from a fresh cache cannot be applied after that selection. Prove
the game projection and budget preservation first for a constant tree, then for two genuinely
different trees, before generalising the Fiat–Shamir theorem to this game.

### Structure chosen by a challenge

Use a challenge-independent carrier when a verifier samples a modulus `q`. For example, the
prover can submit bounded integer coefficients and the fixed predicate can interpret them in
`ZMod q` using the accepted statement. The equality or range test belongs to the relation.
A tagged carrier `Σ t, W t` with a tag-equality test can preserve a language while forcing
the prover to predict a verdict. Equality of languages alone gives no equality of knowledge
errors.

Allow an explicit public echo only as a change to the protocol. The prover sends `q'` at
a public message node, the verifier checks `q' = q`, and the carrier can depend on `q'`.
This adds a message and changes the compiled proof and possibly its costs. A malicious prover
can echo a different value and select its subtree before rejection. The bounds must cover
those paths too. D1 enforces a structural rule about indices. It cannot prevent a public
message from being correlated with a prior challenge.

## Limits of the rule

**Knowledge soundness does not imply general language soundness.** From
`O.rel p t w'` one can infer `t ∈ O.language p`. To use a knowledge bound for soundness,
one needs the converse *for the witness actually available to the adversary at submission
time*. Even equality of languages gives only an existential witness, possibly after the
verifier decides. In the fresh-bit example every Boolean verdict has an equality witness.
Language soundness has error 1, whereas the first verifier has knowledge error at most ½.
The legacy theorem concludes `relationSoundness`, which tests the actual pair. For a
unit-output proof with the universally valid unit witness, an arbitrary soundness prover
can discard its private output and return unit. The knowledge event then contains the false-input
soundness event, and the marginal equality transfers its probability. More generally a
reduction needs a witness-producing prover transformation that preserves the run, the
relevant acceptance event, and any adversary budget. [Language soundness](../../../ArkLib/Interactive/Security/Soundness.lean) · [Legacy implication](../../../ArkLib/OracleReduction/Security/UnboundedExtraction.lean#L163)

A type restriction also cannot force a relation author to state the intended predicate.
A relation that is always false has an empty language. A sparse or empty witness carrier
can restrict which adversaries can even finish a run. For a protocol that permits malformed
submissions, give the submitted value a carrier large enough to represent them and reject them
in the fixed predicate. A parser fixed by the relation is one way to define that predicate.
Putting an arbitrary decoder back into the theorem would let callers change the event for a
fixed relation. Local commits `7db2cad998` and `979ddf3d86` explored adding conditions on
decoders. Their conditions would add a premise to every affected security statement.

## Impact on the library

| Client at the base revision | Consequence |
| --- | --- |
| `ArkLibTest/Interactive/Security/KnowledgeComposition.lean:282,286` | Replace the boundary `Fin (payload tr.1 + 1)` with `Nat` and its final product with `Nat × Unit`. Require `j < n + 1` in the middle and final predicates. The predicate can read `n` from the accepted claim's oracle data because `firstVerifier` exports it and `secondVerifier` passes it through. An unexported payload would need an explicit statement or oracle carrying the bound. Internal `Witness` fibres may still use `Fin (n+1)`. |
| Same file, `challengeCertificate` and `challenge_composed` | The public path contains no bit. Use a natural-number boundary witness and require `w ≤ t` at the accepted middle value `t = bitClaim b`. In this fixture the suffix returns its input, which makes the bound available at the final verdict. Keep the challenge-dependent internal leaf. Adapting a total leaf map requires a value even for out-of-range inputs. Prove its behaviour on valid inputs. |
| `Reduction/AppendCompleteness.lean` and `DependentWitness.lean` under `ArkLibTest/Interactive/` | The top-level halving input can use its public size as context. The zero-round prefix cannot add its computed middle statement to its path. Use a bound from the original input, or `Nat` with the middle bound in the predicate. Test the tag lens on the projected input. |
| `ArkLibTest/Interactive/StateRestorationWitness.lean` | Both the verdict-indexed `if t then Bool else Empty` and the challenge-indexed external RBR terminal subtype need re-encoding. A fixed Boolean or unit carrier with the appropriate predicate suffices for their respective tests. Keep the zero-query XOR and empty-on-rejection cases as distinct regressions. |
| `ArkLibTest/Interactive/Security/StateRestoration.lean`, `FinOut` and `clampOut` | This separate fixed-round **oracle** SR fixture bounds its certificate output by a sent oracle message. Its adversary submits a `Nat`. Keep `Nat` at the public boundary and the bound in the relation. Clamping can implement an internal extraction step if it agrees with the public witness on valid pairs. The fixed-round theorem takes a total `readWitness` into its certificate and a `fullTranscript` premise. It differs from the plain adaptive SR game. [Fixture](../../../ArkLibTest/Interactive/Security/StateRestoration.lean#L495) · [Oracle SR theorem](../../../ArkLib/Interactive/Security/StateRestoration/KnowledgeSoundness.lean#L328) |
| `Security.lean`, `Security/MeasuredExtraction.lean`, and `Oracle/LoggedExecution.lean` under `ArkLibTest/Interactive/` | `BoundedIndex` and the measured `OutWitness` depend on **public** messages and factor through the path. `coinKnowledge` uses a challenge in an internal state. `firstOut` in logged execution depends on an oracle send but is private strategy output. Each remains expressible in its current role. |
| `Oracle/AnswerOnlyRelations.lean` under `ArkLibTest/Interactive/` | `answerRelation` and `closedRelation` are general relations with a `Fin` bound from the explicit claim. They can remain general relations. Using either as an output boundary requires an independent carrier or a public size. Preserve `language_congr` for equal oracle answers. |
| Sumcheck and the legacy bridges | `indexedInputRelation`, `indexedOutputRelation`, `intervalInputRelation`, and `intervalOutputRelation` use `Unit`. `Sumcheck.verifier_knowledgeSoundness` uses the legacy `Spec.relationRound` at both endpoints with unit witness. The carriers fit. Port the bridge statements and remove their decoder arguments. [Indexed](../../../ArkLib/ProofSystem/Sumcheck/Indexed.lean#L388) · [Interval](../../../ArkLib/ProofSystem/Sumcheck/IntervalSoundness.lean#L46) · [Compatibility verifier](../../../ArkLib/ProofSystem/Sumcheck/Knowledge.lean#L35) |

Port the concrete judgements and extractor games together. Downstream users include agreement
and legacy transport, append and chain completeness, context lifting, FS completeness and
the round-spec transfers. Keep general `Relation`, transcript-indexed strategies, and generic
RBR certificates available for private proof constructions. The boundary rule governs their
use in the public reduction games.

## Prototype findings

The prototype lives under `ArkLib/Interactive/Prototype/WitnessContext/`. Each item
names its Lean declarations and any change to the design.

1. `honest_some`, `valid_some`, `honest_none`, and `valid_none` in [Basic.lean](../../../ArkLib/Interactive/Prototype/WitnessContext/Basic.lean)
   characterize acceptance and rejection for both roles. [Examples/Events.lean](../../../ArkLib/Interactive/Prototype/WitnessContext/Examples/Events.lean)
   instantiates the events for plain and materialized oracle statements. Its `not_sound`,
   `not_knowledgeSound`, and `wrong_claim_not_complete` give the mass-one and wrong-claim
   counterexamples with the proposed event definitions.
2. [Examples/Readouts.lean](../../../ArkLib/Interactive/Prototype/WitnessContext/Examples/Readouts.lean)
   rejects all four readers at elaboration. Its `badMass_submit` gives bad mass one for a
   true submission and zero for a false submission, and `validOn_false_iff_true` fixes the
   same output fields at either input. `first_bound` and `composite_error` in
   [Examples/FreshBit.lean](../../../ArkLib/Interactive/Prototype/WitnessContext/Examples/FreshBit.lean)
   retain the half-error bound and the error-one composition counterexample.
3. `trace_carrier` and `polynomial_carrier` in
   [Examples/PublicSizes.lean](../../../ArkLib/Interactive/Prototype/WitnessContext/Examples/PublicSizes.lean)
   follow the public size through the path split. The prefix prover sends the exponent in its
   tagged input witness, and `checkSize_eq_some` shows that the prefix verifier checks it
   against the input statement. The polynomial fixture uses Mathlib's noncomputable
   `MvPolynomial.C` to construct the suffix witness.
4. `firstPath_same_view` and `challenge_paths` in
   [Examples/ExcludedIndices.lean](../../../ArkLib/Interactive/Prototype/WitnessContext/Examples/ExcludedIndices.lean)
   show which data the path excludes. `middle_export_iff`, `suffixRoot_extract_validMid`,
   `composed_rbrKnowledgeSoundness_view`, and `challenge_composed` retain the bounds in the
   predicates and compose the certificates with natural-number boundary witnesses. A negative
   test rejects the oracle-payload-dependent carrier.
5. `same_path`, `same_carrier`, and `coefficients_iff` in
   [Examples/Modulus.lean](../../../ArkLib/Interactive/Prototype/WitnessContext/Examples/Modulus.lean)
   give the fixed-width representation and its reduction modulo the accepted prime.
   `echo_carrier`, `echo_of_verdict`, and `verdict_none_of_ne` show that adding a checked
   public echo permits a carrier `ZMod echo`.
6. `append_complete` in [Composition.lean](../../../ArkLib/Interactive/Prototype/WitnessContext/Composition.lean)
   checks the direct suffix event and adds the component errors. `twoBranch_complete`,
   `accepted_oracle_eq_routed`, `halfReduction_lifted_complete`, and `halfReduction_lifted_rbr`
   in [Examples/Composition.lean](../../../ArkLib/Interactive/Prototype/WitnessContext/Examples/Composition.lean)
   exercise append and context lifting, and `challenge_composed` exercises the plain RBR
   append theorem. The handover uses a dependent pair with a constant witness fibre to match
   the existing append API.
7. `srKnowledgeSoundnessWith_of_rbr` in
   [RoundByRound.lean](../../../ArkLib/Interactive/Prototype/WitnessContext/RoundByRound.lean)
   uses the same certificate extractor at each budget and retains the node and path
   error bound. `acceptTrue_zero` in [Examples/Coin.lean](../../../ArkLib/Interactive/Prototype/WitnessContext/Examples/Coin.lean)
   recovers zero error with a unit terminal witness. A negative test rejects a submitted
   carrier that takes the completed view.
8. `fixedEmbedding_experiment` in [Adaptive.lean](../../../ArkLib/Interactive/Prototype/WitnessContext/Adaptive.lean)
   recovers the fixed-tree joint experiment by using its existing cache in the same
   chooser, verifier, and extractor sequencing as the dependent game.
   `choose_bound_iff`, `different_sizes`, `different_inputs`, `chosenPath`, and
   `extract_matches_verdict` in [Examples/AdaptiveSize.lean](../../../ArkLib/Interactive/Prototype/WitnessContext/Examples/AdaptiveSize.lean)
   exercise the dependent cache and the two-size submission. Given the two bits in the cache,
   verification and extraction complete without another draw and return the same bit.
   The wrapper keeps the input tag in the keys and in the joint outcome.
9. `knowledgeSoundnessWith_iff_sr`, `knowledgeSoundness_iff_sr`,
   `knowledgeSoundness_of_rbr`, `experiment_extraction`, the two budget equivalences, and
   `completeness` in [FiatShamir.lean](../../../ArkLib/Interactive/Prototype/WitnessContext/FiatShamir.lean)
   transfer the direct witness through the existing compiler. The honest prover projects
   its claim and witness to the path carried by the compiled proof.
10. `proofSoundness_of_knowledgeSoundness` in
    [NonInteractive.lean](../../../ArkLib/Interactive/Prototype/WitnessContext/NonInteractive.lean)
    preserves the prover's query budget when replacing its output with unit.
    `not_languageSound` in [Examples/FreshBit.lean](../../../ArkLib/Interactive/Prototype/WitnessContext/Examples/FreshBit.lean)
    gives the language soundness counterexample. The plain and oracle legacy equivalences
    and `Sumcheck.verifier_knowledgeSoundness` in
    [Compat.lean](../../../ArkLib/Interactive/Prototype/WitnessContext/Compat.lean) retain
    the legacy output pair and use its witness component directly. The auxiliary claim
    has no role in the validity predicate.

## Prototype acceptance

Each item specifies a Lean theorem or a negative elaboration test. The protocol names below
refer to small fixtures to implement unless an existing declaration is named.

1. **The three events.** Prove `honest (tr, (claim,w), some t) ↔ claim = some t ∧ O.rel p t w`
   and `valid (tr,w,some t) ↔ O.rel p t w`, and prove both events false on rejection.
   Instantiate both equivalences for plain statements and materialized oracle claims.
   Prove that the unit-output always-accepting verifier on an empty input relation satisfies
   neither knowledge soundness nor soundness for `ε < 1` in a mass-one experiment.
   With a valid input, an honest reduction that always emits the wrong Boolean claim must fail
   completeness at zero.
2. **Readout regressions.** With fixed `O`, require `#check_failure` on passing a `none`,
   XOR, input-selected, or verdict-filtering reader where the new knowledge signature expects
   an extractor. With the relation held fixed, the public definition takes no readout argument.
   On the existing zero-query XOR fixture prove
   `badMass (submit b) = if b then 1 else 0` for the failing extractor. In the fixed-unit
   NARG fixture prove `validOn false obs ↔ validOn true obs` for identical output fields.
   Retain `FreshBit.first_bound` and the failure of `NARG.Verifier.seq` below error 1 for
   its actual equality relation.
3. **Public sizes.** For a public first message `k : Nat` specifying `T = 2^k`, construct a
   handover with trace carrier `Fin (2^k) → F` and a suffix output with polynomial carrier
   `MvPolynomial (Fin k) F` for a commutative semiring `F`. Prove the witness projections
   have these types at the split path. If the trace is an *input* witness, put its size in the
   input context or package the size with the trace and verify the announced size.
4. **Excluded indices.** Exhibit two `firstPath n b choice` transcripts with equal path and
   verifier view but different `n`. Prove the fixed-carrier middle relation at the exported
   `n` accepts exactly `claim = true ∧ j < n+1`. Reprove `suffixRoot_extract_validMid`
   and `composed_rbrKnowledgeSoundness_view`. Require `#check_failure` for supplying
   `fun tr : Transcript oracleRoles firstProtocol => Fin (payload tr.1 + 1)` as a
   `Path firstProtocol → Type` family. Give the analogous challenge pair at `challengeProtocol`
   and reprove `challenge_composed` with the bound in the relation.
5. **Modulus and echo.** For two prime challenges, prove path equality and equality of witness
   carriers for the fixed-width protocol. Prove its predicate agrees with coefficient reduction
   modulo the accepted prime. For the echo version prove
   `verdict = some t → echo = challenge` and that the submitted witness has carrier
   `ZMod echo` for either challenge. A mismatched echo must have verdict `none`.
6. **Append and lift.** Instantiate the signature above at a prefix with two public branches.
   Prove `(R₁.append R₂).completeness … (ε₁ + ε₂)` from the two component bounds, run
   reordering, and suffix completeness at every start state, with identity witness handover.
   Prove the plain RBR append conclusion with its identified middle claim. For oracle append
   prove that the accepted materialized claim equals the routed suffix claim under
   `OutputCompatibility`. For the tag lens prove `halfReduction`'s lifted completeness and
   an RBR lift at the same error under `IsKnowledgeSound` and the inner nonemptiness premise.
7. **RBR to SR.** Prove `V.srKnowledgeSoundnessWith … (F.srExtractorDirect) Q (srError Q)`,
   where `srError Q` is the node supremum plus path-sum bound displayed above. Use the same `F` for all budgets. Recover zero error for `Coin.acceptTrue`
   at every `Q`. Require `#check_failure` on using the completed `PlainView` as an argument
   to the SR prover's submitted witness family.
8. **Adaptive size.** Prove the fixed-tree embedding preserves the joint distribution of the
   chosen input, outcome, and extraction result. For two sizes with different trees, give
   one bounded adversary that queries a key at each size and then selects an input. Prove the
   returned path has type `Path (tree x.1)`, both pre-choice queries count, and extraction
   uses the same cache. Include two unequal inputs of the same size and prove their tagged
   keys differ. This tests the proposed wrapper independently of fixed-size security.
9. **Fiat–Shamir.** Prove the displayed fixed-extractor equivalence, its
   `∃ E, ∀ Q` version, and the RBR corollary with error `fun Q => (Q + k : ℕ) * e`.
   Prove the projection preserves the chosen input and extracted witness. Prove
   `IsQueryBoundP` in both directions. Recover `Reduction.fiatShamir_completeness` with
   the honest claim/witness projection and the same error.
10. **Soundness and compatibility.** Prove the unit-output implication
    `proofKnowledgeSoundness ε → proofSoundness ε` with the same adversary budget.
    In the fresh-bit example prove language soundness fails below 1 even with
    `Lout = O.language`. Recover `Legacy.knowledgeSoundnessWith_iff` and
    `Legacy.oracleKnowledgeSoundnessWith_iff` for constant carriers with the existing coin
    and log translations. Recover `Sumcheck.verifier_knowledgeSoundness` with its original
    hypotheses and sum of `deg / Fintype.card R` over challenge indices.

The open implementation question is whether a tagged outcome suffices to reuse the existing
measure interface and one dependent key specification suffices for the shared cache. Items 8 and 9 give the evidence
needed to extend the fixed-context transfer. The path decision, direct honest claim comparison,
and direct terminal RBR witness do not depend on that extension.
