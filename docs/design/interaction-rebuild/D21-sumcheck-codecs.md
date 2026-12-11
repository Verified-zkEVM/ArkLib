# D21. Sum-check rounds with codecs and rules

**Status:** Proposed: awaiting maintainer approval.
**Implemented by:** PR 1 of section 9 (not yet opened), then the later PRs of section 9.
**Scope:** The round of the relative Sum-check (`ArkLib/ProofSystem/Sumcheck/Relative/`) becomes
generic in two things: how the round polynomial travels from prover to verifier (the *codec*),
and which linear identity the verifier checks on it (the *rule*). One soundness theorem covers
every codec and every rule. The other variations of production sum-checks become summand
constructions with language theorems, or `protocol` blocks that compose existing scripts. The
record ends with a plan of ten PRs, each with the consumer it unblocks.

Every Lean block in this record is intended, not existing, unless it is marked as a quotation.
Quotations and line numbers refer to ArkLib `main` at `a99d3e97b0` and to CompPoly at its manifest
pin `86af59e4b5`. The record builds on [D14](D14-sumcheck-summands.md), which defines summands,
the round, the loop and their security theorems, and on [D15](D15-protocol-notation.md), which
defines the `protocol` notation.

The facts about systems outside ArkLib come from a survey written for this record. The survey is
not in the repository. It read these pins: Jolt (`a16z/jolt` at `e81e51a9`), Binius64
(`binius-zk/binius64` at `487127b4`), old Binius (`1b09443b`), leanVM (`leanEthereum/leanVM` at
`e45d0e4`), WHIR (`ab4f564`) and Flock (`succinctlabs/flock` at `d5050a6b`). Research subagents
read those repositories, and their file and line citations were not all reopened. Section 11
lists these claims, and every other claim the survey could not verify, as open.

## 1. Goal

ArkLib should be able to state, in the interaction layer, the sum-checks that production systems
run, with the messages they send and the checks they make. It should prove their security once,
in the round, and get each system's error from that one proof. The plain protocol should stay
readable as it is today, and Spartan and the zero-check should keep their statements.

## 2. ArkLib today

The relative Sum-check lives in `ArkLib/ProofSystem/Sumcheck/Relative/`. D14 describes it. The
parts this record changes are these.

- `roundProtocol R deg` (`Basic.lean:104`) is one message in `Message R deg`, then one challenge
  in `R`. `Message R deg` (`Impl/Representation.lean:26`) is `{p : CPolynomial R // p.degree ≤
  deg}`, a coefficient array, and `evaluate` (`:29`) is Horner evaluation.
- `Summand.round` (`Round.lean:98`) is the round script. Quotation:

  ```lean
  def round (k : ℕ) (W : Type := Unit) :
      Choreo.OracleScript (R × S.Stmt (k + 1)) (S.Oracle (k + 1)) (R × S.Stmt k) (S.Oracle k)
        (roundProtocol R deg) W W :=
    protocol
      input (t, x), oracles o
      prover sends g : Message R deg := roundMessage deg D (S.poly x o)
      verifier checks "sum" : ∑ i, evaluate R deg g (D i) = t
      verifier sends challenge r : R
      output (evaluate R deg g r, S.fixStmt r x), oracles (S.fixOracle r).comp o
  ```

  The grid is `D : Fin d → R` (`Round.lean:80`). The theorems of the round are `eval_round`
  (`:112`), `round_perfectlyComplete` (`:172`), `round_completeness` (`:195`) and
  `round_rbrSoundness` (`:215`, error `deg / |R|`, through
  `Probability.prob_agreement_of_sum_ne`).
- `Summand.sumcheck` (`Loop.lean:264`) runs the round in a `repeat downward` line over
  `sumcheckProtocol R deg n` (`:122`). Its security theorems are `sumcheck_perfectlyComplete`
  (`:465`), `sumcheck_rbrSoundness` (`:515`, through `Choreo.rbrSoundness_repeatDown_uniform`),
  `sumcheck_soundness` (`:529`, error `n * deg / |R|`) and `sumcheck_rbrKnowledgeSoundness`
  (`:541`, witness `Unit`, through `Choreo.rbrKnowledgeSoundness_of_rbrSoundness`). Read-back
  theorems such as `eval_sumcheck_checks` (`:399`) state what the loop checks and outputs.
- `Choreo.rbrSoundness_repeatDown` (`Interactive/Choreo/Soundness.lean:195`) takes a sampler and
  an error for each level. A loop whose round changes with the level therefore needs no new
  loop theorem.

The consumers inside ArkLib are these.

- **Spartan** (`ArkLib/ProofSystem/Spartan/Choreo/Protocol.lean:149-160`, [D19](D19-spartan.md))
  runs `(residualSummand R pp).eqWeighted.sumcheck ![0, 1] pp.ℓ_m` and
  `(batchedSummand R pp).sumcheck ![0, 1] pp.ℓ_n`. Its proofs unfold `sumcheckProtocol R (2 + 1)`
  and use the loop's read-back theorems. Its error is `(4ℓ_m + 2ℓ_n + 1) / |R|`
  (`Spartan.totalError`, `Security.lean:36`).
- **The zero-check** (`zeroCheck`, `Checked.lean:318`) draws an eq point, runs the loop over
  `eqWeighted`, and checks the final claim. Its error is `n / |R| + n (degG + 1) / |R|`.
- **Binary Basefold** (PR #1758, branch `feat/binary-basefold-protocol`, not on `main`) defines
  its own round, because its honest message comes from a witness. It reuses
  `roundProtocol L 2` and the Boolean check.
- **GKR** (PR #818, open) is written against the legacy layer: it imports
  `ArkLib.OracleReduction` and `Sumcheck/Spec/General`.

No module of the relative layer imports `ArkLib.OracleReduction`, `ArkLib.Interactive.Legacy`,
`Sumcheck/Spec`, `Sumcheck/Structured` or `Impl/Projection`. New modules keep that rule.

## 3. The four axes

In every system the survey read, a round has the same shape. The prover sends a univariate
polynomial of bounded degree. The verifier checks a public linear identity on it, draws a
challenge, and takes the polynomial's value at the challenge as the next claim. Every variation
in practice changes one of four things.

1. **The codec**: how the polynomial travels. It may travel as coefficients or as values at
   nodes, and one entry may be omitted and recovered from the claim.
2. **The rule**: which linear identity the verifier checks. Examples are a sum over a finite
   grid, a sum over the projective grid `{0, ∞}`, Gruen's eq-weighted identity, and vanishing on
   a skip domain.
3. **The summand**: which polynomial is summed. Examples are another binding order, dummy
   variables for batching, linear combinations, regrouped variables for univariate skip, and
   products that share an oracle for GKR.
4. **The composition**: how rounds and loops combine. Examples are the segments of a batch, claim
   reductions and GKR layers.

ArkLib adds axes 1 and 2 as parameters of the round, with one soundness theorem for every codec
and rule. It adds axis 3 as summand constructions with language theorems, and it writes axis 4 as
`protocol` blocks with `run` lines. None of this needs new Choreo notation.

| Variation | Axis | Production users (survey) | PR |
|---|---|---|---|
| Compressed coefficients (one coefficient omitted) | codec | Jolt, Binius64, leanVM, WHIR | 1 |
| Values at nodes, possibly at `∞`, possibly one omitted | codec | Flock; ePrint 2025/1117, 2026/587, 2026/762 | 1b |
| Challenges from a subset of the field | round parameter | ePrint 2026/762 §5 | 2 |
| Gruen's eq factor on the wire | rule and summand | Binius64, leanVM, Flock | 3 |
| Binding order and point order | summand | all | 4 |
| Projective grid `{0, ∞}` | rule and summand | ePrint 2026/762; Binius64 library code | 5 |
| Univariate skip, sum and zero forms | rule, summand and round view | Jolt, Binius64, Flock | 6 |
| Batching of different sizes, with offsets | summand and composition | Jolt, Binius64, leanVM | 7 |
| Claim reduction | composition | Jolt, HyperPlonk, Binius64, Flock | 8 |
| GKR layers | summand and composition | Binius64, leanVM, LogUp-GKR | 9 |
| Code-presented summands (Basefold, FRI-Binius, WHIR) | summand and round view | Binius64, Flock | 10 |

Prover-side techniques (split eq, small-value rounds, evaluation at `∞` inside the prover,
streaming) change no message and no check. ArkLib's honest provers are specifications, and these
techniques stay outside the library.

## 4. Nodes, rules and codecs

This section is the content of PR 1, with the evaluation codecs of PR 1b in section 4.4.

### 4.1 Nodes

A node is a point of `R` or `∞`. A polynomial of degree at most `deg` takes at `∞` its
coefficient of `X ^ deg`.

```lean
/-- A node of a round rule or a codec: a point of `R`, or `∞`. -/
inductive Node (R : Type) where
  | pt (x : R)
  | infty
  deriving DecidableEq

/-- The value of `g` at a node: `g(x)` at a point `x`, and the coefficient of `X ^ deg` at `∞`. -/
def evalNode (g : Message R deg) : Node R → R
  | .pt x => evaluate R deg g x
  | .infty => g.val.coeff deg
```

The constructor is `infty`, not `inf`, because `inf` reads as the lattice operation in Mathlib.

### 4.2 Rules

A rule is a public linear identity on the round polynomial: a weighted sum of its values at
nodes.

```lean
/-- A round rule with `m` terms: the identity `∑ i, weight i * g(node i) = t`. -/
structure Rule (R : Type) (m : ℕ) where
  node : Fin m → Node R
  weight : Fin m → R

/-- The left side of the rule's identity at `g`. -/
def Rule.apply (ρ : Rule R m) (g : Message R deg) : R :=
  ∑ i, ρ.weight i * evalNode g (ρ.node i)

/-- The rule of a plain round over the grid `D`: every node a point of `D`, every weight `1`. -/
def Rule.grid (D : Fin d → R) : Rule R d := ⟨fun i => .pt (D i), fun _ => 1⟩

theorem Rule.apply_grid : (Rule.grid D).apply g = ∑ i, evaluate R deg g (D i)

/-- The weight the rule puts on the coefficient of `X ^ j`. -/
def Rule.coeffWeight (ρ : Rule R m) (j : Fin (deg + 1)) : R := ρ.apply (Message.monomial j)
```

`Rule.apply` is linear in `g` (`Rule.apply_add`, `Rule.apply_smul`). Each round identity of the
survey is a rule.

| Identity | Nodes | Weights | Weight on `cⱼ` (`coeffWeight`) |
|---|---|---|---|
| Boolean: `s(0) + s(1) = C` | `pt 0, pt 1` | `1, 1` | `2` for `c₀`, `1` for `j ≥ 1` |
| Grid `D`: `∑ s(D i) = C` | `pt (D i)` | `1` | `∑ i, D i ^ j` |
| Projective: `s(0) + s(∞) = C` | `pt 0, infty` | `1, 1` | `1` for `c₀` and `c_deg` when `deg ≥ 1`, `0` otherwise |
| Gruen: `(1 − α) s(0) + α s(1) = C` | `pt 0, pt 1` | `1 − α, α` | `1` for `c₀`, `α` for `j ≥ 1` |

In PR 1 the round uses only `Rule.grid D`, the rule of today's summands. Rules with other nodes
or weights enter the round when summands carry them: weights in PR 3, `∞` nodes in PR 5, and
vector rules for the zero form of univariate skip in PR 6.

### 4.3 Codecs

A codec fixes the message type and two maps. The honest prover encodes the round polynomial. The
verifier decodes a message into a polynomial, using the rule and the claim.

```lean
/-- A codec for round polynomials of degree at most `deg`: what the prover sends, and how the
verifier reads a polynomial back from it. -/
structure Codec (R : Type) [CommSemiring R] (deg : ℕ) where
  /-- The type of round messages. -/
  Msg : Type
  /-- Decidable equality of messages, which the Fiat–Shamir compiler needs on transcripts. -/
  [decEq : DecidableEq Msg]
  /-- The honest message for the round polynomial `g`. -/
  encode : Message R deg → Msg
  /-- The polynomial the verifier reads from the message `msg`, given the rule and the claim. -/
  decode {m : ℕ} : Rule R m → R → Msg → Message R deg

/-- The codec recovers every polynomial from its honest message and its true claim. -/
def Codec.Lawful (C : Codec R deg) (ρ : Rule R m) : Prop :=
  ∀ g, C.decode ρ (ρ.apply g) (C.encode g) = g

/-- Every message decodes to a polynomial that satisfies the rule at the claim. -/
def Codec.Determines (C : Codec R deg) (ρ : Rule R m) : Prop :=
  ∀ t msg, ρ.apply (C.decode ρ t msg) = t
```

`Lawful` is what completeness needs (section 5). Soundness needs no law at all. `Determines`
holds for compressed codecs and states that their check never fails. A production verifier with
a compressed codec makes no check, and `Determines` connects it to the round, which does.

**Codecs in PR 1.** Both are computable.

- `Codec.plain`. `Msg := Message R deg`, and `encode` and `decode` are the identity. It is lawful
  for every rule.
- `Codec.omitCoeff j`, for `j : Fin (deg + 1)` over a commutative ring. `Msg := Fin deg → R`.
  `encode g` lists the coefficients of `g` except `cⱼ`. `decode ρ t msg` inserts `0` at position
  `j` to get `p₀`, then sets `cⱼ := t − ρ.apply p₀`. When `ρ.coeffWeight j = 1`, the codec is
  lawful and determines the rule (`omitCoeff_lawful`, `omitCoeff_determines`). The proofs use
  only the linearity of `Rule.apply`.

| System (survey) | Rule | Codec | `coeffWeight = 1` |
|---|---|---|---|
| Jolt, every batched round | Boolean | `omitCoeff 1` | yes |
| WHIR | Boolean | `omitCoeff 1` | yes |
| leanVM, plain rounds over `GF(2¹²⁸)` | Boolean | `omitCoeff 1` | yes |
| Binius64, plain rounds | Boolean | `omitCoeff deg` | yes, for `deg ≥ 1`, in characteristic 2 too |
| Binius64, `{0, ∞}` rounds | projective (PR 5) | `omitCoeff deg` | yes, for `deg ≥ 1` |
| Binius64 MLE-check, leanVM eq rounds | Gruen (PR 3) | `omitCoeff 0` | yes |

The Boolean rule puts weight `2` on `c₀`, which is `0` in characteristic 2. Binary systems
therefore never omit `c₀` from a Boolean round. The table matches what they do.

### 4.4 Evaluation codecs (PR 1b)

These codecs need a field with decidable equality, because decoding interpolates.

- `Codec.evals ν`, for `ν : Fin (deg + 1) → Node R` with distinct finite nodes and at most one
  `∞`. `encode g := fun i => evalNode g (ν i)`. If `∞` is not a node, `decode` interpolates the
  values with `CLagrange.interpolate` (CompPoly, `Univariate/Lagrange.lean`). If `∞` is a node
  with value `a`, `decode` returns `a • N + L`, where `N` is the monic polynomial that vanishes on
  the `deg` finite nodes and `L` interpolates the finite values. The decoder ignores the rule and
  the claim. The codec is lawful for every rule. `CLagrange.cinterpolate_eq_interpolate` connects
  the computable interpolation to Mathlib's `Lagrange.interpolate` for the proofs.
- `Codec.evalsOmit ν j`. `Msg := Fin deg → R`: the values at every node but `ν j`. Let `Lᵢ` be the
  basis polynomial of node `i` (`Lᵢ(ν i') = 1` if `i = i'` and `0` otherwise). Then
  `ρ.apply g = ∑ i, g(ν i) · ρ.apply Lᵢ`, and `decode` solves this for the omitted value, dividing
  by `ρ.apply L_j`. The codec is lawful when `ρ.apply L_j ≠ 0`.

Flock sends `G(1)` and `G(∞)` under Gruen's rule. The omitted node is `0`, and
`ρ.apply L₀ = 1 − α`, which is `1 + rᵢ` in characteristic 2. This is Flock's division (survey;
section 11, item 7). When `ρ.apply L_j = 0`, the field's `x / 0 = 0` makes `decode` total, and
soundness still holds, because soundness assumes no law. Only completeness fails at such a rule,
and for Flock that happens with probability `1 / |F|` over the eq point (derived). PR 1b states
completeness under `ρ.apply L_j ≠ 0` and leaves the probabilistic version to PR 3.

### 4.5 The round and the loop

PR 1 adds a round and a loop that take a codec. Today's `round` and `sumcheck` stay as they are.

```lean
/-- The shape of a round with codec `C`: one message in `C.Msg`, then one challenge in `R`. -/
abbrev Codec.roundProtocol (C : Codec R deg) : OracleProtocol :=
  .liftBind (.message C.Msg) fun _ => .liftBind (.challenge R) fun _ => .pure ()

def roundWith (C : Codec R deg) (k : ℕ) (W : Type := Unit) :
    Choreo.OracleScript (R × S.Stmt (k + 1)) (S.Oracle (k + 1)) (R × S.Stmt k) (S.Oracle k)
      C.roundProtocol W W :=
  protocol
    input (t, x), oracles o
    prover sends msg : C.Msg := C.encode (roundMessage deg D (S.poly x o))
    verifier checks "sum" : ∑ i, evaluate R deg (C.decode (Rule.grid D) t msg) (D i) = t
    verifier sends challenge r : R
    output (evaluate R deg (C.decode (Rule.grid D) t msg) r, S.fixStmt r x),
      oracles (S.fixOracle r).comp o

def sumcheckWith (C : Codec R deg) (n : ℕ) (W : Type := Unit) := -- `repeat downward`, as `sumcheck`
```

The check line writes `(Rule.grid D).apply g` as the sum it equals (`Rule.apply_grid`). With this
form, `roundWith .plain` unfolds to today's round:

```lean
theorem roundWith_plain : S.roundWith D .plain k W = S.round D k W := rfl
theorem sumcheckWith_plain : S.sumcheckWith D .plain n W = S.sumcheck D n W := rfl
```

If `rfl` fails because of how the notation elaborates, PR 1 proves the two equalities by
unfolding, and states them as theorems either way. `Codec.plain.roundProtocol` is
`roundProtocol R deg` by `rfl`, and the loop's protocol is `sumcheckProtocol R deg n` by `rfl`.

## 5. Security of the generic round

### 5.1 The argument

Let the input claim `(t, x)` with oracle data `o` be false, and let `h` be the honest round
polynomial. Then `(Rule.grid D).apply h ≠ t`, because the claim is the statement that this sum
equals `t` (`sumcheckLang`). Let the verifier accept a message `msg`, and let
`g := C.decode (Rule.grid D) t msg`. The check gives `(Rule.grid D).apply g = t`. Hence `g ≠ h`,
and they differ at some point `D a`. Two polynomials of degree at most `deg` whose sums over a
finite set differ agree at a uniform `r` with probability at most `deg / |R|`
(`Probability.prob_agreement_of_sum_ne`, `ArkLib/Data/Probability/Instances.lean:81`, applied to
the set `{D a}`, as `round_rbrSoundness` does). The output claim
`(g(r), S.fixStmt r x)` is true exactly when `g(r) = h(r)`.

The argument uses nothing about `decode`. It is today's proof of `round_rbrSoundness` with `g`
replaced by `C.decode (Rule.grid D) t msg`. Soundness therefore holds for every codec, lawful or
not. A codec that decodes badly can only make the honest prover fail, which `Lawful` excludes.

Completeness: on a true claim, `t = (Rule.grid D).apply h`. The honest prover sends `C.encode h`,
and `Lawful` gives `C.decode (Rule.grid D) t (C.encode h) = h`. The check passes, and the output
claim `(h(r), S.fixStmt r x)` is true, as in `round_perfectlyComplete`.

When a later PR gives the round another rule `ρ`, the argument needs two facts about `ρ`: the
input claim is true exactly when `ρ.apply h = t`, and the output claim at `r` is true exactly
when it equals `h(r)`. Those are the language theorems that PR 3, PR 5 and PR 6 prove for their
summands and views. The probabilistic step does not change.

### 5.2 Statements

PR 1 proves, for every codec `C`:

- `roundWith_perfectlyComplete (hC : C.Lawful (Rule.grid D))`, with the hypotheses of
  `round_perfectlyComplete`, and `roundWith_completeness`;
- `roundWith_rbrSoundness`, with error `deg / |R|`, and no hypothesis on `C`;
- `sumcheckWith_perfectlyComplete (hC : C.Lawful (Rule.grid D))` and `sumcheckWith_completeness`;
- `sumcheckWith_rbrSoundness`, `sumcheckWith_soundness` (error `n * deg / |R|`) and
  `sumcheckWith_rbrKnowledgeSoundness` (witness `Unit`), with no hypothesis on `C`, composed
  through `Choreo.rbrSoundness_repeatDown_uniform` and
  `Choreo.rbrKnowledgeSoundness_repeatDown_uniform` as today.

The loop's error function and its bound (`sumcheckRbrError`, `sumcheckRbrError_le`,
`sum_challengeNodesOn_sumcheckRbrError_le`) get codec versions over `C.roundProtocol`, or are
generalized over the message type, whichever keeps today's statements unchanged.

The plain theorems keep their statements. Each may become a corollary of its codec version
through `roundWith_plain` or `sumcheckWith_plain`, if the proof is shorter that way.

### 5.3 Read-back theorems

- `eval_roundWith`: the codec round, run on the transcript `⟨msg, r⟩`, makes the check and
  produces the output of the plain round run on `⟨C.decode (Rule.grid D) t msg, r⟩`. This states
  that a codec changes only the wire.
- `eval_sumcheckWith`: the same for the loop, with every message of the transcript decoded
  against its round's claim.
- `check_roundWith_of_determines (hC : C.Determines (Rule.grid D))`: the check of the codec round
  is always `true`. With `omitCoeff_determines`, it states that a compressed verifier that skips
  the check accepts exactly what the round accepts.
- Tests (`ArkLibTest/ProofSystem/Sumcheck/Relative/`): Jolt's recovery
  `c₁ = t − 2c₀ − c₂ − … − c_deg` for `omitCoeff 1` on the Boolean rule, and Binius64's recovery
  of the top coefficient in characteristic 2, both as executable checks and as `example`s.

## 6. The other axes

This section fixes the shape of PRs 2 to 10. Each PR will refine its part of this section before
it is implemented.

### 6.1 Challenge type (PR 2)

The round takes a challenge type `Ch` with an injection `ι : Ch ↪ R`, defaulting to `R` and the
identity. The verifier draws `c : Ch` and uses `ι c`. The error becomes `deg / |Ch|`. This covers
the Montgomery subsets of ePrint 2026/762 §5. Spartan, the zero-check and Basefold keep `Ch = R`.

### 6.2 Weighted rules and the Gruen summand (PR 3)

`Summand` gains a weight for each variable, with default `1`, so that a summand describes a
weighted sum. The rule of the round at level `k + 1` is `(D, weight x 0)`. With weight `1` the
language is today's `sumcheckLang`.

The Gruen summand `eqFactored G` sums `eq(τ, x) · G(x)` with the eq factor as the weight: weights
`1 − τ₀` and `τ₀` on the grid `![0, 1]`. Its round polynomial has degree `degG`, one less than
`eqWeighted`'s, and its error is `degG / |R|` per round instead of `(degG + 1) / |R|`. A theorem
states that its language equals the language of `eqWeighted` with scalar `1`. Its final claim is
`G(r) = t`, and its `FinalEval` is `G`'s.

The zero-check moves to `eqFactored`. Spartan's first Sum-check can move to it, and its error
would become `(3ℓ_m + 2ℓ_n + 1) / |R|` (derived, section 11). Section 11 lists the choice between
a weight field and a separate structure as an open question for PR 3.

### 6.3 Binding order (PR 4)

A summand may present its variables in another order. `oracleSummandRev`, or a general
`Summand.rename`, presents the oracle polynomial with renamed variables, so that the first round
binds the last variable. `recordChallenges` gets a variant that prepends. Read-back theorems
state the final point in each order. These cost no soundness error.

### 6.4 Projective grid (PR 5)

Summand grids may contain `∞` nodes. This needs one CompPoly operation: the coefficient of
`X₀ ^ deg` as a polynomial in the remaining variables, with its lemma about `partialEvalFirst`.
The round theorem does not change. A read-back theorem states ePrint 2026/762 Prop. 3.1: on
`{0, ∞}ⁿ`, a multilinear polynomial's values are its monomial coefficients.

### 6.5 Round views and univariate skip (PR 6)

A univariate-skip round has another degree and grid than the rounds after it, and a Basefold
round reads its honest message from a witness. To reuse the round theorem, PR 6 defines the round
over a *view*: the input and output statement and oracle types, the honest message, the rule,
`fixStmt`, `fixOracle`, and the two language laws of section 5.1. `Summand.round` becomes the view
of a summand at level `k`. The skip regrouping `Summand.skip κ D φ` has a language theorem, and
the skip view has degree `d (|D| − 1)` on the grid `D`. The zero form uses a *vector rule*, an
identity for each point of `D`, and the codec `vanishOn D`.

### 6.6 Summand transformers and batching (PR 7)

`Summand.sum λ S` is the linear combination of summands `S i`, with statement
`(i : Fin m) → (S i).Stmt k` and the product oracle bundle `OracleBundle.indexed`
(`ArkLib/Relation/OracleBundle.lean:119`). Dummy summands implement the four padding conventions
the survey found: scaling (Jolt, characteristic other than 2), zero extension (Jolt in
characteristic 2, Binius64), corner (leanVM, SWIRL) and projective (ePrint 2026/762). A batched
Sum-check over instances of different sizes runs by *segments*: maximal runs of rounds in which
each instance keeps one role (pending, active or finished). Each segment is an ordinary loop over
a `Summand.sum`. Offsets name the alignment, instead of "front-loaded", which sources use for
opposite alignments. The first form is a fixed instance list written out segment by segment,
which keeps level arithmetic local.

### 6.7 Claim reduction (PR 8)

`sameClaimPoint` combines claims at one point with one challenge (error `(m − 1) / |Ch|`).
`claimReduction` combines claims at different points by a Sum-check on
`Summand.sum ρ (fun i => eqWeighted (fᵢ, zᵢ))` and a final check with one evaluation per oracle.

### 6.8 Shared-oracle products and GKR layers (PR 9)

A product of two restrictions of one oracle (D14 section 6, item 5) gives the summand of a GKR
layer. A layer runs a Gruen loop on it. Then the prover sends the two child values, the verifier
checks the gate at them and draws `μ`, and the next claim is the line through them at `μ`. The
layers form a `repeat` over the layer index.

### 6.9 Code-presented summands (PR 10)

D14 section 4 defines `CodeSummand`, a summand whose oracle is a code word with a witness. With
round views that read the witness, Binary Basefold's own round (PR #1758) becomes the library
round, and ring switching moves to the interaction layer.

## 7. Decisions

1. **The verifier decodes, then checks the rule.** The check line is the same for every codec:
   the decoded polynomial satisfies the rule at the claim. Soundness then needs no law on the
   codec, and a decoder that divides by a weight that may vanish is still sound.
2. **`Lawful` and `Determines` are propositions about a codec and a rule, not fields of the
   codec.** One codec, such as `omitCoeff 0`, is lawful for some rules and not others. The
   theorems take the law they need as a hypothesis.
3. **`encode` does not read the rule.** No codec in the survey needs the rule to encode.
   `decode` reads the rule and the claim, because compressed codecs solve for an entry.
4. **`Codec` carries `DecidableEq Msg` as an instance field.** The Fiat–Shamir corollaries of
   `ArkLib/Interactive/Choreo/FiatShamir.lean` need decidable equality on challenge nodes, which
   contain the earlier messages. A field makes `DecidableEq C.Msg` available for every codec
   without unfolding the codec's definition.
5. **`round` and `sumcheck` keep their definitions and statements.** The codec versions are new
   declarations, equal to them at `Codec.plain` (section 4.5). Spartan and the zero-check change
   nothing in PR 1.
6. **`omitCoeff` asks for weight `1`, not for a unit weight.** Every compressed coefficient codec
   in the survey omits an entry of weight `1`. Weight `1` needs no division and works over any
   commutative ring. A codec that divides by a unit weight can be added when a consumer needs it.
7. **The node at infinity is `Node.infty`** (section 4.1).
8. **Composition uses existing notation.** Every block of section 6 is written with `prover
   sends`, `verifier checks`, `verifier sends challenge`, `run` and `repeat`.

## 8. Alternatives considered

- **A codec-supplied check.** The survey's sketch gave each codec a Boolean `accepts` with the
  law `accepts ρ t msg = true ↔ ρ.apply (decode ρ t msg) = t`. A compressed codec could then skip
  the check, as production verifiers do. Soundness would need that law, and the codecs would no
  longer share one check line. `Determines` and `check_roundWith_of_determines` give the same
  information as a theorem about the uniform check.
- **A default codec argument on `round` and `sumcheck`.** `round (C : Codec R deg := .plain)`
  would avoid new names. Spartan's proofs rewrite with `sumcheckProtocol R (2 + 1)` and the loop's
  read-back theorems, and a protocol written as `C.roundProtocol` would break those rewrites at
  the default. Separate declarations with `_plain` equalities avoid the risk.
- **The check written as `(Rule.grid D).apply g = t`.** It reads uniformly with later rules, but
  it differs from today's check by `1 *` in each term, and `roundWith_plain` would no longer be
  `rfl`. PR 3 writes the check through the rule when the rule gains weights.
- **A rule field in `Summand` in PR 1.** The language of a summand is fixed by `sumcheckLang`,
  which is the grid rule. A rule field would need a weighted language, which is PR 3.
- **A generic message type with an evaluation map.** The removed interaction-layer Sum-check had
  a round "at any message carrier `M` with evaluation `eval`" (survey; section 11, item 11). A
  carrier with evaluation cannot express a compressed message, whose value depends on the claim.

## 9. Plan

Each step is one PR. Each keeps the existing theorems with unchanged statements, unless it says
otherwise. The consumer is the development each PR unblocks, inside ArkLib or outside it.

| # | PR | Content | Consumer |
|---|---|---|---|
| 1 | Codecs, nodes and rules | `Node`, `evalNode`, `Rule`, `Codec`, `Lawful`, `Determines`; codecs `plain` and `omitCoeff`; `roundWith`, `sumcheckWith`, their security theorems for every codec, and the read-back theorems of section 5.3; tests | Exact round messages for Jolt, WHIR, leanVM plain rounds and Binius64 plain rounds. Inside ArkLib, Spartan and the zero-check are unchanged |
| 1b | Evaluation codecs | `evals ν`, `evalsOmit ν j`, with Lagrange interpolation from CompPoly | Flock (with PR 3), ePrint 2025/1117, 2026/587, 2026/762 (with PR 5) |
| 2 | Challenge type | `Ch` and `ι : Ch ↪ R` in the round and its sampler, default `R` | Montgomery-subset challenges (ePrint 2026/762 §5) |
| 3 | Weighted rules and the Gruen summand | weights in `Summand`, default `1`; `eqFactored` with its language theorem and `FinalEval`; the zero-check on `eqFactored`; Spartan's first Sum-check on `eqFactored` | The zero-check and Spartan inside ArkLib (Spartan's error drops from `4ℓ_m` to `3ℓ_m` in the first term, which changes the statement of its error); Binius64 MLE-check, leanVM eq rounds, Flock zero-check rounds, Jolt's `EqFactored` format |
| 4 | Binding order | `Summand.rename` or `oracleSummandRev`, prepend and append records of challenges, final-point read-back theorems | The point conventions of Jolt (window reversal), Binius64, leanVM and WHIR |
| 5 | Projective grid | `∞` nodes in summand grids, CompPoly's top-coefficient partial evaluation, the projective `oracleSummand`, the Prop. 3.1 read-back, projective dummy summands | ePrint 2026/762, Binius64's `{0, ∞}` Sum-check, a WHIR pairing in the monomial basis |
| 6 | Round views and univariate skip | the view structure; `Summand.round` as a view; `Summand.skip κ D φ`; the sum-form skip view; vector rules and `vanishOn` for the zero form; the skip zero-check with Gruen App. A.4's error | Jolt's uniskip rounds, Binius64's BitAnd zero-check, Flock's zero-check and lincheck |
| 7 | Batching | `Summand.sum`, the four dummy conventions, segments, a batched block for a fixed instance list, with its security theorems | Every Jolt stage, Binius64's padded batches, leanVM's table Sum-check. Inside ArkLib, Spartan's `batchedSummand` could become a `Summand.sum` |
| 8 | Claim reduction | `sameClaimPoint`, `claimReduction` | Jolt's stage 8, HyperPlonk's BatchEval, Binius64's `batch_eval`, Flock's merged opening (with PR 10) |
| 9 | Shared-oracle products and GKR layers | the D14 section 6 item 5 product, the GKR layer block (radix 2 and `2^s`, product and fraction gates), layered `repeat` | GKR (PR #818) rebased onto the interaction layer; Binius64's prodcheck and fracaddcheck, leanVM's bus GKR, LogUp-GKR |
| 10 | Code-presented summands | D14 section 4 `CodeSummand`, views that read a witness, ring switching on the interaction layer | Binary Basefold (PR #1758 to #1762) on the library round; FRI-Binius, WHIR, Flock's opening |

**Order.** PRs 1, 2 and 4 are independent. PR 1b needs PR 1. PR 3 needs PR 1, because the Gruen
format omits `c₀` through `omitCoeff 0`. PR 6 needs PRs 1 and 3. PR 7 needs PR 1, and PR 5 for
the projective convention. PR 9 needs PR 3. PR 10 needs D14 section 4 to be approved, and the
Basefold stack need not wait for it.

## 10. Fit with ArkLib's rules, and risks

- **Readable specifications.** The plain round stays as it is. Each wire format is a codec
  connected to the plain round by `eval_roundWith`. Read-back theorems state the identity checked,
  the point order and the batched claim.
- **Security by rounds.** Every theorem is a round theorem, or a composition through `repeat` and
  `bind`. None transfers a result from the legacy layer.
- **Computability.** Encoders, decoders, interpolation (CompPoly `CLagrange`), `evalNode`,
  weights, padding factors and the skip regrouping are computable. Only errors in `ℝ≥0∞` are
  `noncomputable`, as `sumcheckRbrError` is today.
- **Imports.** New modules live in `Sumcheck/Relative/` and import the relative layer,
  `Impl/Representation`, `Impl/IndexedProjection`, CompPoly and Choreo. They do not reuse
  `Sumcheck/Domain.lean`, whose embeddings into `R` exclude `∞` and repeated nodes.
- **Risk: weights in `Summand` (PR 3).** A new field with a default changes the structure. Each
  summand built with anonymous-constructor syntax would need the field. This has not been
  counted.
- **Risk: level arithmetic in batch role switches (PR 7).** The fixed-list form keeps the casts
  local.

## 11. Open items

**Questions for the maintainer.** These are open until the maintainer answers. The record will
state the answers here.

1. PR 1 scope: coefficient codecs in PR 1 and evaluation codecs in a PR 1b (recommended), or all
   four codecs in PR 1, as the survey planned.
2. The check: one decoded check for every codec (decision 1, recommended), or a check supplied by
   each codec with a law (section 8).
3. The API: new `roundWith` and `sumcheckWith` beside unchanged `round` and `sumcheck`
   (decision 5, recommended), or a default codec argument on `round` and `sumcheck`.
4. PR 3: a weight field with default `1` in `Summand` (recommended by the survey), or a separate
   weighted structure that leaves `Summand` unchanged.

**Claims of the survey that are not verified.** The survey could not verify these. They stay open
until a PR that relies on one of them checks it.

1. leanVM's earlier KoalaBear design (univariate skip over a prime field) is recollection. It
   lives only in the repository's history, which the survey did not read.
2. Lasso's use of GKR grand products for offline memory checking is recollection.
3. Jolt's field at `e81e51a9` (the BN254 scalar field) and the width of its challenges are
   recollection.
4. The LogUp-GKR description comes from SWIRL. The survey did not read the original paper by
   Papini and Haböck.
5. The survey did not read Posen's note on sum-check batching or the Binius blueprint that SWIRL
   cites.
6. The facts about Jolt, Binius64, old Binius, leanVM, WHIR and Flock, and their file and line
   citations, come from subagent reads at the pinned commits. The survey did not reopen each
   line. Sections 3, 4 and 9 of this record use them for the codec table and the consumers.
7. Flock's recovery `G(0) = (C + rᵢ · G(1)) / (1 + rᵢ)` reads `rᵢ` as the round's eq coordinate,
   from the form of the identity. The subagent did not state it.
8. What leanVM's specification means by "back-loaded", in terms of offsets, is not established.
9. How Jolt resolves the final claims at the uniskip point, through Lagrange-weighted rows, is not
   verified.
10. The ePrint numbers 2026/1329 (Flock) and 2026/2494 (AG skip) are as a subagent recorded them,
    and so are Flock's figures for AG.
11. The generic message carrier of the removed interaction-layer Sum-check comes from
    `docs/design/interaction-layer/sumcheck.md:101`. The survey did not read the removed code.
12. These are derived by hand, not proved in Lean: Spartan's error `(3ℓ_m + 2ℓ_n + 1) / |R|`
    under Gruen; the number of skip values that suffices; the `1 / |F|` per GKR layer for the
    line; the claim-reduction error `(m − 1) / |F| + 2ℓ / |F|`; the behaviour of casts in the
    segment design; the costs of old Binius's join-late and leave-early switches, and the attack
    in characteristic 2 on a join-late coefficient drawn in advance; and the probability
    `1 / |F|` with which `evalsOmit` fails completeness for Flock (section 4.4).
13. Resolved: `OracleBundle.indexed` (`ArkLib/Relation/OracleBundle.lean:119`) is the dependent
    product over an index type, with `OracleMap.reindex`, `component` and `tuple`. The
    Fiat–Shamir corollaries need decidable equality on challenge nodes, which decision 4
    provides for codec messages.
14. The claim that Jolt's book is stale on the round format rests on a subagent's comparison of
    `appendix/sumcheck.md:16` with the code.
