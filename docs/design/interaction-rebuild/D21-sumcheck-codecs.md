# D21. Sum-check rounds with codecs and rules

**Status:** Approved: the maintainer accepted the four design choices of section 11 on
2026-12-11, and PR 1 has merged.
**Implemented by:** PR 1 of section 9 (#1781, merged), then the later PRs of section 9.
**Scope:** The round of the Sum-check (`ArkLib/ProofSystem/Sumcheck/`) becomes
generic in two things: how the round polynomial travels from prover to verifier (the *codec*),
and which linear identity the verifier checks on it (the *rule*). One soundness argument covers
every codec, and every rule whose nodes are points of `R`. A rule with a node at `∞` also needs
`R` to be a commutative ring without zero divisors (section 5.1). The other variations of
production sum-checks become summand constructions with language theorems, or `protocol` blocks
that compose existing scripts. The record ends with a plan of ten numbered PRs, plus PR 1b for
the evaluation codecs, PR 3b for Spartan's move to the Gruen form and PR 3c for completeness under
Gruen's rule with codecs that fail at one value of the eq coordinate. Section 9 lists them, each
with the consumer it unblocks.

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

The Sum-check lives in `ArkLib/ProofSystem/Sumcheck/`. D14 describes it. The
parts this record changes are these.

- `roundProtocolSpec R deg` (`Basic.lean:104`) is one message in `Message R deg`, then one challenge
  in `R`. `Message R deg` (`Impl/Representation.lean:48`) is `{p : CPolynomial R // p.degree ≤
  deg}`, a coefficient array, and `evaluate` (`:51`) is Horner evaluation.
- `Summand.round` (`Round.lean:98`) is the round script. Quotation:

  ```lean
  def round (k : ℕ) (W : Type := Unit) :
      Choreo.OracleScript (R × S.Stmt (k + 1)) (S.Oracle (k + 1)) (R × S.Stmt k) (S.Oracle k)
        (roundProtocolSpec R deg) W W :=
    protocol
      input (t, x), oracles o
      prover sends g : Message R deg := roundMessage deg D (S.poly x o)
      verifier checks "sum" : ∑ i, evaluate R deg g (D i) = t
      verifier sends challenge r : R
      output (evaluate R deg g r, S.fixStmt r x), oracles (S.fixOracle r).comp o
  ```

  The grid is `D : Fin d → R` (`Round.lean:80`). The theorems of the round are `eval_round`
  (`:112`), `round_perfectlyComplete` (`:172`), `round_completeness` (`:195`) and
  `round_rbrSoundnessUsing` (`:215`, error `deg / |R|`, through
  `Probability.prob_agreement_of_sum_ne`).
- `Summand.sumcheck` (`Loop.lean:264`) runs the round in a `repeat downward` line over
  `sumcheckProtocolSpec R deg n` (`:122`). Its security theorems are `sumcheck_perfectlyComplete`
  (`:465`), `sumcheck_rbrSoundness` (`:515`, through `Choreo.rbrSoundness_repeatDown`),
  `sumcheck_nonAdaptiveSoundness` (`:529`, error `n * deg / |R|`) and `sumcheck_rbrKnowledgeSoundness`
  (`:541`, witness `Unit`, through `Choreo.rbrKnowledgeSoundnessUsing_of_rbrSoundnessUsing`). Read-back
  theorems such as `eval_sumcheck_checks` (`:399`) state what the loop checks and outputs.
- `Choreo.rbrSoundnessUsing_repeatDown` (`Interactive/Choreo/Soundness.lean:195`) takes a sampler and
  an error for each level. A loop whose round changes with the level therefore needs no new
  loop theorem.

The consumers inside ArkLib are these.

- **Spartan** (`ArkLib/ProofSystem/Spartan/Protocol.lean:149-160`, [D19](D19-spartan.md))
  runs `(residualSummand R pp).eqWeighted.sumcheck ![0, 1] pp.ℓ_m` and
  `(batchedSummand R pp).sumcheck ![0, 1] pp.ℓ_n`. Its proofs unfold `sumcheckProtocolSpec R (2 + 1)`
  and use the loop's read-back theorems. Its error is `(4ℓ_m + 2ℓ_n + 1) / |R|`.
  `Spartan.sum_spartanError_le` (`Spartan/Security.lean:184-186`) bounds the errors along
  every path by this value, and `Spartan.spartan_nonAdaptiveSoundness`
  (`Spartan/Security.lean:339-343`) states soundness with it. Both write the bound out.
  `Spartan.totalError` (`ArkLib/ProofSystem/Spartan/Error.lean:21`) defines the same value in
  `ℝ≥0`, and the two agree after coercion: the proof of `sum_spartanError_le` rewrites the bound
  as `Spartan.totalError` (`Spartan/Security.lean:176-177`). The legacy Spartan, which also
  used it, was deleted in #1775.
- **The zero-check** (`zeroCheck`, `Checked.lean:318`) draws an eq point, runs the loop over
  `eqWeighted`, and checks the final claim. Its error is `n / |R| + n (degG + 1) / |R|`.
- **Binary Basefold** (PR #1758, branch `feat/binary-basefold-protocol`, not on `main`) defines
  its own round, because its honest message comes from a witness. It reuses
  `roundProtocolSpec L 2` and the Boolean check.
- **GKR** (PR #818, open) is written against the legacy layer: it imports
  `ArkLib.OracleReduction` and `Sumcheck/Spec/General`.

No module of the Sum-check layer imports `ArkLib.OracleReduction`, `ArkLib.Interactive.Legacy`,
`Sumcheck/Spec` or `Sumcheck/Structured`. New modules keep that rule.

## 3. The four axes

In every system the survey read, a round has the same shape. The prover sends a univariate
polynomial of bounded degree. The verifier checks a public linear identity on it, draws a
challenge, and takes the polynomial's value at the challenge as the next claim. Every variation
in practice changes one of four things.

1. **The codec**: how the polynomial travels. It may travel as coefficients or as values at
   nodes, and one entry may be omitted and recovered from the claim.
2. **The rule**: which linear identity the verifier checks. Examples are a sum over a finite
   grid, a sum over the projective grid `{0, ∞}` and Gruen's eq-weighted identity. A scalar
   `Rule` expresses these weighted sums. Vanishing on a skip domain is a vector of identities,
   which a round view checks (section 6.5).
3. **The summand**: which polynomial is summed. Examples are another binding order, dummy
   variables for batching, linear combinations, regrouped variables for univariate skip, and
   products that share an oracle for GKR.
4. **The composition**: how rounds and loops combine. Examples are the segments of a batch, claim
   reductions and GKR layers.

ArkLib adds axes 1 and 2 as parameters of the round, with one soundness argument for every codec
and rule (section 5.1 states what it needs of `R` for each kind of rule). It adds axis 3 as
summand constructions with language theorems, and it writes axis 4 as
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

This section is the content of PR 1, with the evaluation codecs of PR 1b in section 4.4. PR 1
puts nodes, rules and codecs in `Sumcheck/Codec.lean`, the round in `CodecRound.lean`
and the loop in `CodecLoop.lean`, next to `Round.lean` and `Loop.lean`.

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

`Message` is a subtype of `CPolynomial R` with a degree bound (`Impl/Representation.lean:48`), and
`Impl/Representation.lean` has no bounded arithmetic. PR 1 adds the two constructions it needs,
both computable:

- `Message.ofFn : (Fin (deg + 1) → R) → Message R deg`, the polynomial with the given
  coefficients, from `CPolynomial.ofFn` and `coeff_ofFn` (CompPoly `Univariate/Basic.lean:207,211`)
  and the degree bound from `CPolynomial.degree_le_iff_coeff_zero`;
- `Message.monomial j`, the polynomial `X ^ j`, as `Message.ofFn (Pi.single j 1)`.

With them come `Message.ext_coeff` (a message is determined by its coefficients up to
`X ^ deg`), `Message.ofFn_coeff` and `evaluate_eq_sum_coeff`. `Rule.apply` is linear in the
coefficients: `Rule.apply_eq_sum_coeff` writes `ρ.apply g` as `∑ j, cⱼ * ρ.coeffWeight j`, where
`cⱼ` is the coefficient of `X ^ j` in `g`. Each round identity of the survey that checks one
weighted sum is a rule. The zero form of univariate skip checks
several identities at once and is not one (section 6.5).

| Identity | Nodes | Weights | Weight on `cⱼ` (`coeffWeight`) |
|---|---|---|---|
| Boolean: `s(0) + s(1) = C` | `pt 0, pt 1` | `1, 1` | `2` for `c₀`, `1` for `j ≥ 1` |
| Grid `D`: `∑ s(D i) = C` | `pt (D i)` | `1` | `∑ i, D i ^ j`, with `0 ^ 0 = 1` and repeated points counted |
| Projective: `s(0) + s(∞) = C` | `pt 0, infty` | `1, 1` | for `deg ≥ 1`: `1` for `c₀` and `c_deg`, `0` otherwise; for `deg = 0`: `2` for `c₀` |
| Gruen: `(1 − α) s(0) + α s(1) = C` | `pt 0, pt 1` | `1 − α, α` | `1` for `c₀`, `α` for `j ≥ 1` |

In PR 1 the round uses only `Rule.grid D`, the rule of today's summands. Rules with other nodes
or weights enter the round when summands carry them: weights in PR 3 and `∞` nodes in PR 5. The
zero form of univariate skip checks a vector of identities, and its round view supplies that
check (PR 6, section 6.5).

### 4.3 Codecs

A codec fixes the message type and two maps. The honest prover encodes the round polynomial. The
verifier decodes a message into a polynomial, using the rule and the claim.

```lean
/-- A codec for round polynomials of degree at most `deg`: what the prover sends, and how the
verifier reads a polynomial back from it. -/
structure Codec (R : Type) [CommSemiring R] (deg : ℕ) where
  /-- The type of round messages. -/
  Msg : Type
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

`Lawful` is a sufficient condition for perfect completeness (section 5), and the proof uses it only
at honest messages. It is not necessary: over `𝔽₂` with `deg = 2`, a decoder that adds `X ^ 2 + X`
to every message keeps every value on `𝔽₂`, and the grid round stays complete. Soundness needs no
law at all. `Determines ρ` states that the check against `ρ` never fails. It holds for `omitCoeff j`
exactly when `ρ.coeffWeight j = 1`, and for `evalsOmit ν j` when `ρ.apply Lⱼ`, the rule applied to
the basis polynomial of the omitted node (section 4.4), is not zero. The rule's nodes need not be
the codec's nodes. A production verifier with a compressed codec makes no check. `Determines` for
the rule in use permits this and connects that verifier to the round, which checks. Where
`Determines` fails, the check stays. For example, take `evalsOmit` at the nodes `(0, 1, ∞)` over
`𝔽₅` with `deg = 2` and Gruen's rule at `α = 1`, so that the omitted value at `0` has weight `0`.
With target `1` and both sent values zero, the decoder returns `0` and the check `g(1) = 1` fails.
For a zero honest summand, a verifier without the check would accept this false claim and pass on a
true one at every challenge.

**Codecs in PR 1.** Both are computable.

- `Codec.plain`. `Msg := Message R deg`, and `encode` and `decode` are the identity. It is lawful
  for every rule.
- `Codec.omitCoeff j`, for `j : Fin (deg + 1)` over a commutative ring. `Msg := Fin deg → R`.
  `encode g` lists the coefficients of `g` except `cⱼ`. `decode ρ t msg` forms
  `p₀ := Message.ofFn (Fin.insertNth j 0 msg)`, then returns
  `Message.ofFn (Fin.insertNth j (t − ρ.apply p₀) msg)`. Write `w := ρ.coeffWeight j`. Decoding
  the honest message of `g` at its true claim gives `p₀ + w cⱼ X ^ j`, and the rule applied to
  any decoded message is `ρ.apply p₀ + w (t − ρ.apply p₀)`. Each of the two laws therefore holds
  exactly when `w = 1` (`omitCoeff_lawful_iff`, `omitCoeff_determines_iff`). The proofs use only
  the linearity of `Rule.apply`.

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
  `deg + 1` values with `CompPoly.CPolynomial.CLagrange.interpolate` (CompPoly
  `Univariate/Lagrange.lean:195`). If `∞` is a node with value `a`, `decode` returns `a • N + L`.
  Here `N := ∏ (X − xᵢ)` over the `deg` finite nodes is monic of degree `deg`, and `L` interpolates
  the finite values with degree less than `deg`. At `deg = 0`, `N = 1` and `L = 0`. Then
  `a • N + L` has degree at most `deg`, takes the finite values, and has coefficient `a` at
  `X ^ deg`. It is the only such polynomial: the difference of two has coefficient `0` at
  `X ^ deg` and `deg` distinct roots. The decoder ignores the rule and the claim, and the codec is
  lawful for every rule. `CLagrange.cinterpolate_eq_interpolate` (`:226`) connects the computable
  interpolation to Mathlib's `Lagrange.interpolate` for the proofs.
- `Codec.evalsOmit ν j`. `Msg := Fin deg → R`: the values at every node but `ν j`. Let `Lᵢ` be the
  basis polynomial of node `i`: the decoding of the unit vector at `i`, which has value `1` at
  `ν i` and `0` at the other nodes, `∞` included. Write `wᵢ := ρ.apply Lᵢ`. Then
  `ρ.apply g = ∑ i, wᵢ · g(ν i)`, and `decode` solves for the omitted value,
  `vⱼ := (t − ∑ i ≠ j, vᵢ wᵢ) / wⱼ`, and then decodes as `evals ν` does. When `wⱼ ≠ 0`, the codec
  determines the rule for all nodes, and it is lawful when the nodes are distinct.

Flock sends `G(1)` and `G(∞)` under Gruen's rule. The omitted node is `0`, and
`ρ.apply L₀ = 1 − α`, which is `1 + rᵢ` in characteristic 2. This is Flock's division (survey;
section 11, item 7). When `ρ.apply L_j = 0`, the field's `x / 0 = 0` makes `decode` total, and
soundness still holds, because soundness assumes no law. At such a rule `Determines` also fails,
because the sent values fix the rule's value, and completeness may fail. For Flock the weight is
`0` when the eq coordinate is `α = 1`, which a uniform coordinate hits with probability `1 / |F|`.
That bounds the completeness loss from one coordinate. Whether the honest run then fails depends
on the omitted value and on the later challenge, and a bound over several rounds is a separate
composition. PR 1b states completeness under `w_j ≠ 0`, and PR 3 states completeness only for
codecs that are lawful at every Gruen rule. The probabilistic completeness of codecs that fail at
one value of the eq coordinate, such as `evalsOmit` at `α = 1` for Flock, is PR 3c, a named
follow-up after PRs 1b and 3. It needs the eq point to be uniform: a union bound over the `n`
coordinates of a uniform `τ` bounds the loss by `n / |R|` (derived, section 11, item 12), while a
point with a coordinate equal to `1` can make the honest run fail.

**Declarations of PR 1b.** PR 1b puts these in `Sumcheck/CodecEvals.lean`, over a field
`R` with `[DecidableEq R]`, for `ν : Fin (deg + 1) → Node R`. The node hypothesis is
`Function.Injective ν`. It states both conditions at once: the finite nodes are distinct, and
at most one node is `∞`. The codecs take no hypothesis. The proofs of value recovery, uniqueness
and `Lawful` for both codecs assume distinct nodes. The degree bound, the Mathlib form of
the decoded polynomial, its linearity, and `Determines` for `evalsOmit ν j` hold for all nodes.
Without the hypothesis, `wⱼ ≠ 0` does not make `evalsOmit ν j` lawful. With `deg = 1`, both
nodes at `∞`, and the rule `g(0) = t`, every basis polynomial is the constant `1`. The honest
message of `X` then decodes to `0` instead of `X`, although the check passes.

```lean
/-- The point of a finite node, and `0` at `∞`. -/
def Node.point : Node R → R

/-- The indices of the finite nodes, and of the nodes at `∞`. -/
def finiteNodes (ν : Fin n → Node R) : Finset (Fin n)
def inftyNodes (ν : Fin n → Node R) : Finset (Fin n)

/-- `N = ∏ (X − xᵢ)` over the finite nodes. -/
def finiteNodal (ν : Fin n → Node R) : CPolynomial R

/-- The computable interpolant `a • N + L`, linear in the values `v`: `a` is the sum of the
values at `∞`, and `L` is `CLagrange.interpolate` of the values at the finite nodes. -/
def nodeInterpolant (ν : Fin (deg + 1) → Node R) : (Fin (deg + 1) → R) →ₗ[R] CPolynomial R

/-- The interpolant as a message, with the degree bound as its proof. -/
def nodeInterpolate (ν : Fin (deg + 1) → Node R) (v : Fin (deg + 1) → R) : Message R deg

/-- The basis polynomial `Lᵢ`, and the weight `wᵢ = ρ.apply Lᵢ`. -/
def nodeBasis (ν) (i : Fin (deg + 1)) : Message R deg := nodeInterpolate ν (Pi.single i 1)
def Rule.nodeWeight (ρ : Rule R m) (ν) (i : Fin (deg + 1)) : R := ρ.apply (nodeBasis ν i)

abbrev Codec.evals (ν : Fin (deg + 1) → Node R) : Codec R deg where
  Msg := Fin (deg + 1) → R
  encode g i := evalNode g (ν i)
  decode _ _ v := nodeInterpolate ν v

abbrev Codec.evalsOmit (ν : Fin (deg + 1) → Node R) (j : Fin (deg + 1)) : Codec R deg where
  Msg := Fin deg → R
  encode g := Fin.removeNth j fun i => evalNode g (ν i)
  decode ρ t msg := nodeInterpolate ν (Fin.insertNth j
    ((t - ∑ i, ρ.nodeWeight ν (j.succAbove i) * msg i) / ρ.nodeWeight ν j) msg)
```

Two choices that section 4.4 left open. First, `a` is the sum of the values at the `∞` nodes,
not the value at a found index. With no `∞` node the sum is `0`. Then `a • N` vanishes and the
interpolant is `L`, and the decoder needs no case split. With one `∞` node the sum is its value.
Second, `nodeInterpolate` returns the interpolant itself, with no hypothesis on the nodes. For all
nodes the interpolant has degree at most `deg` (`degree_toPoly_nodeInterpolant_le`), and this
bound is the proof in the message (`val_nodeInterpolate` is `rfl`). `L` has degree at most one
less than the number of finite nodes. With a node at `∞` there are at most `deg` finite nodes, and
`N` has degree at most `deg`. The decoder stays total and computable.

The theorems, with `hν : Function.Injective ν` where marked:

- `toPoly_nodeInterpolant`: the Mathlib polynomial of the interpolant is
  `C a * Lagrange.nodal (finiteNodes ν) x + Lagrange.interpolate (finiteNodes ν) x v`, through
  `CLagrange.cinterpolate_eq_interpolate`;
- `degree_toPoly_nodeInterpolant_le` and `val_nodeInterpolate`: the interpolant has degree at most
  `deg`, and the decoded message is the interpolant, for all nodes;
- `toPoly_nodeInterpolate`, and the two cases `toPoly_nodeInterpolate_of_forall_ne_infty`
  (Mathlib's `Lagrange.interpolate` over all nodes, when no node is `∞`) and
  `toPoly_nodeInterpolate_of_eq_infty` (`C (v j) * nodal + interpolate` over the other nodes,
  when `inftyNodes ν = {j}`, with no hypothesis on the finite nodes);
- `evalNode_nodeInterpolate (hν)`: the decoded polynomial takes the value `v i` at `ν i`;
- `eq_of_forall_evalNode_eq (hν)`: two messages with the same values at the nodes are equal;
- `nodeInterpolate_eq_iff (hν)`: `nodeInterpolate ν v = g` exactly when `g` takes the values `v`
  at the nodes, the uniqueness of the decoded polynomial;
- `Codec.evals_lawful (hν) ρ`: `(evals ν).Lawful ρ` for every rule;
- `coeff_nodeInterpolate`, `Rule.apply_nodeInterpolate`: the decoder is linear, and
  `ρ.apply (nodeInterpolate ν v) = ∑ i, wᵢ * v i`, with no hypothesis;
- `evalNode_nodeBasis (hν)` and `Rule.apply_eq_sum_nodeWeight (hν)`:
  `ρ.apply g = ∑ i, wᵢ * g(ν i)`;
- `Codec.evalNode_evalsOmit_decode_succAbove (hν)` and `Codec.evalNode_evalsOmit_decode_self
  (hν)`: the decoded polynomial keeps the sent values and takes the solved value at `ν j`;
- `Codec.apply_evalsOmit_decode`, `Codec.evalsOmit_determines_iff`: `evalsOmit ν j` determines
  `ρ` exactly when `wⱼ ≠ 0`, with no hypothesis on `ν`;
- `Codec.evalsOmit_lawful_iff (hν)`: with distinct nodes, it is lawful exactly when `wⱼ ≠ 0`;
- the corollaries `Summand.roundWith_evals_perfectlyComplete`, `roundWith_evals_completeness`,
  `sumcheckWith_evals_perfectlyComplete` and `sumcheckWith_evals_completeness` (under `hν`), the
  four `evalsOmit` versions (under `hν` and `(Rule.grid D).nodeWeight ν j ≠ 0`), and
  `check_roundWith_evalsOmit` (the check always passes, under the weight condition only);
- `sum_evaluate_nodeInterpolate_grid` and `Summand.eval_roundWith_evals_grid`: when the nodes are
  the distinct points of the grid, the check of the round reads `∑ i, v i = t`.

The soundness theorems of PR 1 apply to both codecs unchanged, since they assume nothing of the
codec. PR 1b adds no soundness statement.

The tests are in `ArkLibTest/ProofSystem/Sumcheck/CodecEvals.lean`.

### 4.5 The round and the loop

PR 1 adds a round and a loop that take a codec. Today's `round` and `sumcheck` stay as they are.

```lean
/-- The protocol spec of a round with codec `C`: one message in `C.Msg`, then one challenge in `R`. -/
abbrev Codec.roundProtocolSpec (C : Codec R deg) : OracleProtocolSpec :=
  .liftBind (.message C.Msg) fun _ => .liftBind (.challenge R) fun _ => .pure ()

def roundWith (C : Codec R deg) (k : ℕ) (W : Type := Unit) :
    Choreo.OracleScript (R × S.Stmt (k + 1)) (S.Oracle (k + 1)) (R × S.Stmt k) (S.Oracle k)
      C.roundProtocolSpec W W :=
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

A probe at `a99d3e97b0` elaborated `Node`, `Rule`, `Codec`, `Codec.plain`, `roundWith` as
written above, and `roundWith_plain` by `rfl`, with `Codec.plain` an ordinary `def`. PR 1 makes
`Codec.plain` and `Codec.omitCoeff` reducible (`abbrev`), so that their message types unfold
during elaboration and instance search, and both equalities still hold by `rfl`. Then
`Codec.plain.roundProtocolSpec` is `roundProtocolSpec R deg` by `rfl`, and the loop's protocol is
`sumcheckProtocolSpec R deg n` by `rfl`. The notation emits `Choreo.send`,
`Choreo.challenge` and `Choreo.check "sum" (decide φ)` (`Choreo/Notation.lean:837-854`), and both
checks decide the same proposition with the same `DecidableEq R` once the identity decoder
reduces. The loop's equality holds the same way: PR 1 proves both equalities by `rfl`, and both
also elaborate by `rfl` in a module that imports PR 1. Because the codecs are reducible, instance
search unfolds their message types, `Message R deg` and `Fin deg → R`, and reuses the existing
`DecidableEq` instances of those types, given `[DecidableEq R]`. Neither codec needs an instance of
its own.

## 5. Security of the generic round

### 5.1 The argument

Let the input claim `(t, x)` with oracle data `o` be false, and let `h` be the honest round
polynomial. Then `(Rule.grid D).apply h ≠ t`, because the claim is the statement that this sum
equals `t` (`sumcheckLang`). Let `msg` be any message, and let
`g := C.decode (Rule.grid D) t msg`, which is fixed before `r` is drawn. The script draws `r`
whether or not the check passes, and the verifier evaluates the check on the whole transcript
(`Round.lean:94-96`). If the sum check passes, then `(Rule.grid D).apply g = t`. Hence `g` and `h`
have different sums over `D`, and they differ at some point `D a`. Two polynomials of degree at
most `deg` whose sums over a finite set differ agree at a uniform `r` with probability at most
`deg / |R|` (`Probability.prob_agreement_of_sum_ne`, `ArkLib/Data/Probability/Instances.lean:81`,
applied to the set `{D a}`, as `round_rbrSoundnessUsing` does). The output claim
`(g(r), S.fixStmt r x)` is true exactly when `g(r) = h(r)`.

The argument uses nothing about `decode`. It is today's proof of `round_rbrSoundnessUsing` with `g`
replaced by `C.decode (Rule.grid D) t msg`. Soundness therefore holds for every codec, lawful or
not. A codec that decodes badly can only make the honest prover fail, which `Lawful` excludes.

Completeness: on a true claim, `t = (Rule.grid D).apply h`. The honest prover sends `C.encode h`,
and `Lawful` gives `C.decode (Rule.grid D) t (C.encode h) = h`. The check passes, and the output
claim `(h(r), S.fixStmt r x)` is true, as in `round_perfectlyComplete`.

When a later PR gives the round another rule `ρ`, the argument needs three things. The first two
are language laws: the input claim is true exactly when `ρ.apply h = t`, and the output claim at
`r` is true exactly when it equals `h(r)`. The third is a separation step: from
`ρ.apply g ≠ ρ.apply h`, a bound on the probability that `g(r) = h(r)`.

- **Rules whose nodes are points.** Some term differs. Then `g` and `h` differ at a node, and
  `prob_agreement_of_sum_ne` applies to that singleton, over any finite semiring domain, as
  today. This covers weighted rules (PR 3).
- **Rules with a node at `∞`.** The difference may sit only in the coefficient of `X ^ deg`, and
  over a semiring two such polynomials can agree everywhere. Over the Boolean semiring (`∨` as
  addition, `∧` as multiplication), `h = 1` and `g = 1 + X` have different top coefficients and
  the same value at both points. These rules (PR 5) therefore need `R` to be a commutative ring
  without zero divisors, where distinct polynomials of degree at most `deg` agree at a uniform
  point with probability at most `deg / |R|` (`Probability.prob_degreeLE_eval_eq_le`,
  `ArkLib/Data/Probability/Instances.lean:69`).
- **Challenge subsets (PR 2).** The bound counts agreements on the image of `ι : Ch ↪ R`, with a
  uniform sampler on a finite `Ch`, and becomes `deg / |Ch|`. For rules with point nodes it
  splits as `prob_agreement_of_sum_ne` does (`Instances.lean:81-154`). Over a ring, the difference
  of the two polynomials has at most `deg` roots in the image. Over the two-element semiring,
  degree `0` gives no agreement after separation, and positive degree gives at most one agreement
  on all of `R`, hence on the image. PR 2 states both cases, so that the subset bound keeps
  today's semiring hypotheses for grid rules.
- **Vector rules and witness rounds** need more than a scalar rule (sections 6.5 and 6.9).

### 5.2 Statements

PR 1 proves, for every codec `C`:

- `roundWith_perfectlyComplete (hC : C.Lawful (Rule.grid D))`, with the hypotheses of
  `round_perfectlyComplete`, and `roundWith_completeness`;
- `roundWith_rbrSoundness`, with error `deg / |R|`, and no hypothesis on `C`;
- `sumcheckWith_perfectlyComplete (hC : C.Lawful (Rule.grid D))` and `sumcheckWith_completeness`;
- `sumcheckWith_rbrSoundness`, `sumcheckWith_nonAdaptiveSoundness` (error `n * deg / |R|`) and
  `sumcheckWith_rbrKnowledgeSoundness` (witness `Unit`), with no hypothesis on `C`, composed
  through `Choreo.rbrSoundness_repeatDown` and
  `Choreo.rbrKnowledgeSoundness_repeatDown` as today.

The loop's error function and its bound (`sumcheckRbrError`, `sumcheckRbrError_le`,
`sum_challengeNodesOn_sumcheckRbrError_le`) get codec versions over `C.roundProtocolSpec`
(`Codec.sumcheckRbrError` and its lemmas), which keeps today's statements unchanged. At the plain
codec the error is today's by `rfl` (`Codec.sumcheckRbrError_plain`). The codec theorems draw
their challenges uniformly in the soundness theorems: the round theorems with
`Choreo.uniformDraw C.roundProtocolSpec`, where today's round uses `draw`, and the loop theorems with
`Choreo.uniformDraw (C.sumcheckProtocolSpec n)`. The completeness theorems of reductions accept every
challenge oracle, as today's do.

The plain theorems keep their statements. Each may become a corollary of its codec version
through `roundWith_plain` or `sumcheckWith_plain`, if the proof is shorter that way.

### 5.3 Read-back theorems

- `eval_roundWith`: the codec round, run on the transcript `⟨msg, r, ⟨⟩⟩`, has the same `eval`
  triple (check log, output claim and output oracle data) as the plain round run on
  `⟨C.decode (Rule.grid D) t msg, r, ⟨⟩⟩`. This states that a codec changes only the wire.
- `eval_sumcheckWith`: the same for the loop. The transcript map `C.decodeTranscript D n t` takes
  the number of rounds `n` and the initial target `t`. It maps the empty transcript of
  `n = 0` rounds to itself, and for `n + 1` rounds it sets
  `C.decodeTranscript D (n + 1) t ⟨msg, r, tail⟩ := ⟨g, r, C.decodeTranscript D n (g(r)) tail⟩`
  with `g := C.decode (Rule.grid D) t msg`, where `tail` is a transcript of `n` rounds. The proof
  follows the recursion of the loop's read-back theorems (`Loop.lean:154-163,285-287`) with
  `Choreo.eval_bind`, and it holds on transcripts whose checks fail.
- `check_roundWith_of_determines (hC : C.Determines (Rule.grid D))`: the check of the codec round
  is always `true`. With `omitCoeff_determines_iff`, it states that a compressed verifier that
  skips the check accepts exactly the transcripts the round accepts, with the same output. Its
  check log differs, because it has no check.
- Tests (`ArkLibTest/ProofSystem/Sumcheck/`), as executable checks of the recovered
  coefficients and of the verifier's sum, and as `example`s: Jolt's recovery
  `c₁ = t − 2c₀ − ∑_{j ≥ 2} cⱼ` for `omitCoeff 1` on the Boolean rule, and Binius64's recovery
  `c_deg = t + ∑_{1 ≤ j < deg} cⱼ` in characteristic 2 for `omitCoeff deg`, both with
  `deg ≥ 1`.

## 6. The other axes

This section fixes the shape of PRs 2 to 10. Each PR will refine its part of this section before
it is implemented.

### 6.1 Challenge type (PR 2)

The round takes a challenge type `Ch` with an injection `ι : Ch ↪ R`. The verifier draws `c : Ch`
and uses `ι c`. The error becomes `deg / |Ch|`, from an agreement count on the image of `ι`,
split into the ring and two-element cases of section 5.1, and a uniform sampler on a finite `Ch`.
This covers the Montgomery subsets of ePrint 2026/762 §5. The definitions indexed by `R` stay
available, and Spartan, the zero-check and Basefold keep `Ch = R`.

**Refinement.** PR 2 adds the declarations below and changes no existing statement.

The bound lives in a new file `ArkLib/Data/Probability/SubsetAgreement.lean`, beside
`Instances.lean`. Its proofs adapt the arguments of `prob_degreeLE_eval_eq_le` and
`prob_agreement_of_sum_ne` to the image of `ι`. The new file does not import `Instances.lean`.
Instead `Instances.lean` imports it and proves `prob_agreement_of_sum_ne`, with its statement
unchanged, as `prob_agreement_embedding_of_sum_ne` at `Function.Embedding.refl R`. The split of
a finite semiring and the ring structure built from an additive inverse of `1` then have one proof.
The sampler is `$ᵗ Ch`, and the probabilities count agreements at `ι c`.

```lean
-- Ring case: `[CommRing R] [NoZeroDivisors R]`, any `R`.
lemma prob_degreeLE_eval_embedding_eq_le (ι : Ch ↪ R) {p q : Polynomial.degreeLE R d}
    (hne : p ≠ q) :
    Pr{let c ← $ᵗ Ch}[p.val.eval (ι c) = q.val.eval (ι c)] ≤
      (((d : ℝ≥0) / Fintype.card Ch : ℝ≥0) : ℝ≥0∞)

-- Two-element case: `[CommSemiring R]` with every element `0` or `1`.
lemma prob_eval_embedding_eq_le_of_eq_zero_or_eq_one (hR : ∀ a : R, a = 0 ∨ a = 1)
    (ι : Ch ↪ R) {p q : Polynomial.degreeLE R d} (hne : ∃ r, p.val.eval r ≠ q.val.eval r) : …

-- Semiring case: `[CommSemiring R] [IsDomain R] [Finite R]`.
lemma prob_eval_embedding_eq_le_of_eval_ne (ι : Ch ↪ R) {p q : Polynomial.degreeLE R d}
    (hne : ∃ r, p.val.eval r ≠ q.val.eval r) : …
lemma prob_agreement_embedding_of_sum_ne (ι : Ch ↪ R) (S : Finset R)
    (p q : Polynomial.degreeLE R d)
    (hne : ∑ x ∈ S, p.val.eval x ≠ ∑ x ∈ S, q.val.eval x) : …
```

Each lemma has `[Fintype Ch] [SampleableType Ch]` and the same right side, `d / |Ch|`. The
sampling assumptions differ from those of the bound over all of `R`: `prob_agreement_of_sum_ne`
samples from `R` and asks `[Fintype R] [SampleableType R]`, and the new lemmas sample from `Ch`.
Only the proofs need finiteness of `R`. They use `[Finite R]`, as the linter for unused `Fintype`
hypotheses requires. The semiring case rests on the split of a finite commutative semiring
satisfying `IsDomain R` (`IsDomain.exists_add_one_eq_zero_or_forall_eq_zero_or_eq_one`): either
some `a` has `a + 1 = 0`, and `R` is a ring, or every element is `0` or `1`. In the ring case the
difference `p - q` has at most `d` roots, and `ι` maps the agreements in `Ch` into them. In the
two-element case, degree `0` gives no agreement, and positive degree gives at most one agreement
on `R`, hence at most one in `Ch`. `Instances.lean` also proves `prob_polynomial_eval_eq_le` as the
ring case at the identity. The root count then has one proof.

The round and the loop live in new files `Sumcheck/CodecSubsetRound.lean` and
`CodecSubsetLoop.lean`. The names say "subset", because the challenges range over the image of
`ι`.

```lean
/-- One message in `C.Msg`, then one challenge in `Ch`. -/
abbrev Codec.subsetRoundProtocolSpec (C : Codec R deg) (Ch : Type) : OracleProtocolSpec :=
  .liftBind (.message C.Msg) fun _ => .liftBind (.challenge Ch) fun _ => .pure ()

def roundWithSubset (ι : Ch ↪ R) (k : ℕ) (W : Type := Unit) :
    Choreo.OracleScript (R × S.Stmt (k + 1)) (S.Oracle (k + 1)) (R × S.Stmt k) (S.Oracle k)
      (C.subsetRoundProtocolSpec Ch) W W :=
  protocol
    input (t, x), oracles o
    prover sends msg : C.Msg := C.encode (roundMessage deg D (S.poly x o))
    verifier checks "sum" : ∑ i, evaluate R deg (C.decode (Rule.grid D) t msg) (D i) = t
    verifier sends challenge c : Ch
    output (evaluate R deg (C.decode (Rule.grid D) t msg) (ι c), S.fixStmt (ι c) x),
      oracles (S.fixOracle (ι c)).comp o

-- `repeat downward` over `roundWithSubset`, as `sumcheckWith` is over `roundWith`
def sumcheckWithSubset (ι : Ch ↪ R) (n : ℕ) (W : Type := Unit)
```

`ι` has no default value: a default would also have to fix the implicit type `Ch`. The default
case is `roundWith` itself. At `Ch = R` and `ι = Function.Embedding.refl R` the subset round and
loop are `roundWith` and `sumcheckWith` by `rfl` (`roundWithSubset_refl`,
`sumcheckWithSubset_refl`), and so are the protocols (`Codec.subsetRoundProtocolSpec_self`,
`Codec.subsetSumcheckProtocolSpec_self`) and the error (`Codec.subsetSumcheckRbrError_self`).

Statements, for every codec `C`:

- read-back: `eval_roundWithSubset` (the subset round on `⟨msg, c, ⟨⟩⟩` evaluates as `roundWith`
  on `⟨msg, ι c, ⟨⟩⟩`, by `rfl`) and `eval_sumcheckWithSubset` (the loop on `tr` evaluates as
  `sumcheckWith` on `C.embedChallenges ι n tr`, the transcript with every challenge `c` replaced
  by `ι c`); `eval_sumcheckWithSubset_eq_sumcheck` composes this with `eval_sumcheckWith` to reach
  the plain loop; `check_roundWithSubset_of_determines`;
- completeness: `roundWithSubset_perfectlyComplete`, `roundWithSubset_completeness`,
  `sumcheckWithSubset_perfectlyComplete` and `sumcheckWithSubset_completeness`, under
  `C.Lawful (Rule.grid D)` and `S.IsFixInvariantOn ι inv`. This predicate asks that fixing a
  variable keeps the invariant `inv` at the points `ι c` only. `IsFixInvariant` asks it at every
  point of `R`, which an invariant such as "every recorded challenge lies in the image of `ι`"
  fails. `IsFixInvariant.isFixInvariantOn` turns the old hypothesis into the new one;
- soundness, over a finite commutative semiring `R` satisfying `IsDomain R` (`[Finite R]`), with
  `[Fintype Ch] [SampleableType Ch]` and no hypothesis on `C`: `roundWithSubset_rbrSoundness`
  (error `deg / |Ch|`, sampler `Choreo.uniformDraw (C.subsetRoundProtocolSpec Ch)`),
  `sumcheckWithSubset_rbrSoundness` (error `C.subsetSumcheckRbrError Ch n`),
  `sumcheckWithSubset_nonAdaptiveSoundness` (error `n * deg / |Ch|`) and
  `sumcheckWithSubset_rbrKnowledgeSoundness` (witness `Unit`).

The soundness theorems need no `SampleableType R`, because the verifier never samples from `R`.
At `Ch = R` and `Function.Embedding.refl R` they prove the statements of PR 1's soundness
theorems. `CodecRound.lean` and `CodecLoop.lean` stay unchanged, because `CodecSubsetRound.lean`
imports `CodecRound.lean` for `eval_roundWith` and `check_roundWith_of_determines`. Restating
PR 1's theorems as corollaries would need the shared proofs in a module below both. `roundWith` and
`sumcheckWith` stay the entry points for challenges from all of `R`.
The tests (`ArkLibTest/ProofSystem/Sumcheck/Challenge.lean`) run the subset round and loop
over `ZMod 7` with `Ch = Fin 3` and `ι = ![1, 2, 4]`, the nonzero squares. They read back a
two-round transcript with `omitCoeff 1` as a plain transcript, check an invariant that holds only
on the image of `ι`, and state that the error at `Ch = R` is PR 1's.

### 6.2 Weighted rules and the Gruen summand (PR 3)

A weighted summand adds, for each level `k`, statement `x` and variable `j : Fin k`, a weight
`weight x j : Fin d → R` on the grid `D`. Three things specify it.

- **The language.** The claim `(t, x)` with oracle data `o` is true when
  `∑ y : Fin k → Fin d, (∏ j, weight x j (y j)) · F(D ∘ y) = t`, with `F = S.poly x o`.
- **The tail-weight law.** Fixing the first variable keeps the weights of the others:
  `weight (S.fixStmt r x) j = weight x j.succ`. `poly_fix` alone does not give this. Over a
  field of odd characteristic, with the constant `1` on a Boolean grid, weights `[1, 0]` that
  change to `[1, 1]` after a fix change the next true sum from `1` to `2`.
- **The honest message.** `h(X) = ∑ y, (∏ j, weight x j.succ (y j)) · F(X, D ∘ y)`, and the rule
  of the round is `(fun i => .pt (D i), weight x 0)`.

The Gruen summand `eqFactored G` sums `eq(τ, x) · G(x)` with the eq factor as the weight: weights
`1 − τ₀` and `τ₀` on the grid `![0, 1]`. Its round polynomial has degree at most `degG`, where
`eqWeighted`'s has degree at most `degG + 1`, and its error is `degG / |R|` per round instead of
`(degG + 1) / |R|`.

**Refinement for PR 3.** Following answer 4 of section 11, PR 3 adds a structure next to
`Summand` and leaves `Summand` unchanged. The names below are those of the PR.

`Weighted.lean` holds the structure, its language and the honest message.

```lean
/-- A summand with a grid and weights on the grid, one weight function per variable. -/
structure WeightedSummand (R : Type) [CommSemiring R] [DecidableEq R] (deg d : ℕ) : Type 1
    extends Summand R deg where
  grid : Fin d → R
  weight {k : ℕ} : Stmt k → Fin k → Fin d → R
  weight_fixStmt {k : ℕ} (r : R) (x : Stmt (k + 1)) (j : Fin k) :
    weight (fixStmt r x) j = weight x j.succ

def WeightedSummand.language (S : WeightedSummand R deg d) (k : ℕ) :
    Set ((R × S.Stmt k) × (S.Oracle k).Data) :=
  {q | ∑ y : Fin k → Fin d, (∏ j, S.weight q.1.2 j (y j)) *
      (S.poly q.1.2 q.2).val.eval (S.grid ∘ y) = q.1.1}
```

The structure extends `Summand`: `S.Stmt`, `S.poly`, `S.fixStmt`, `S.poly_fix`, `S.fixStmts`,
`S.IsFixInvariant` and the `FinalEval` of `S.toSummand` are those of the summand.
`WeightedSummand.relation inv k` pairs the language with an invariant, as `Summand.relation`
does. The declarations about the language are these.

- `language_eq_of_weight_eq_one k`: if every weight at level `k` is `1`, then
  `S.language k = S.toSummand.language S.grid k`. `Summand.toWeighted S D` is `S` with the grid
  `D` and every weight `1`, and `toWeighted_language` states
  `(S.toWeighted D).language k = S.language D k`.
- `language_zero`: with no variables left the weights are the empty product, and
  `S.language 0 = S.toSummand.language S.grid 0`. The final check of `FinalEval` therefore
  decides the final claims of a weighted loop.
- `lineMessage z f`, the computable message `f(X, z)` (ArkLib's
  `Sumcheck.Impl.Computable.restrictionSum` at one point, in
  `ArkLib/ProofSystem/Sumcheck/Impl/IndexedProjection.lean`, with its degree lemma
  `restrictionSum_degree_le`),
  and `weightedRoundMessage D w f := Message.ofFn` of the coefficients
  `∑ y, (∏ j, w j (y j)) · coeff_i(f(X, D ∘ y))`, with `evaluate_weightedRoundMessage`.
- `S.rule x := ⟨fun i => .pt (S.grid i), S.weight x 0⟩` and
  `S.honestMessage x o := weightedRoundMessage S.grid (fun j => S.weight x j.succ) (S.poly x o)`,
  for `x : S.Stmt (k + 1)`.
- The two language laws of section 5.1. `mem_language_succ_iff`: the claim `(t, x)` with oracle
  data `o` is true exactly when `(S.rule x).apply (S.honestMessage x o) = t`.
  `mem_language_fix_iff`: the claim `(a, S.fixStmt r x)` with oracle data `(S.fixOracle r).f o`
  is true exactly when `a` is the honest message at `r`. The second law is where the tail-weight
  law enters.

`WeightedRound.lean` holds the round, for any codec `C : Codec R deg`.

```lean
def WeightedSummand.roundWith (C : Codec R deg) (k : ℕ) (W : Type := Unit) :
    Choreo.OracleScript (R × S.Stmt (k + 1)) (S.Oracle (k + 1)) (R × S.Stmt k) (S.Oracle k)
      C.roundProtocolSpec W W :=
  protocol
    input (t, x), oracles o
    prover sends msg : C.Msg := C.encode (S.honestMessage x o)
    verifier checks "sum" :
      ∑ i, S.weight x 0 i * evaluate R deg (C.decode (S.rule x) t msg) (S.grid i) = t
    verifier sends challenge r : R
    output (evaluate R deg (C.decode (S.rule x) t msg) r, S.fixStmt r x),
      oracles (S.fixOracle r).comp o
```

The check line writes `(S.rule x).apply g = t` as the sum it equals (`rule_apply`), as PR 1's
round does for the grid. The theorems are `eval_roundWith` (the check log, output claim and output
data on `⟨msg, r, ⟨⟩⟩`), `eval_roundWith_eq_plain` (a codec changes only the wire: the round with
`C` on `⟨msg, r, ⟨⟩⟩` is the round with `Codec.plain` on the decoded message),
`check_roundWith_of_determines`, `oracleVerifier_roundWith`,
`roundWith_perfectlyComplete (hC : ∀ x, C.Lawful (S.rule x))`, `roundWith_completeness` and
`roundWith_rbrSoundness` (error `deg / |R|`, no hypothesis on `C`). Soundness uses the separation
step of section 5.1 for rules whose nodes are points: if the decoded `g` satisfies the rule and the
honest `h` does not, then `g` and `h` differ at some grid point `D a`, and
`Probability.prob_agreement_of_sum_ne` on `{D a}` bounds the agreement at `r`. The hypotheses are
those of PR 1: `R` is a finite commutative semiring satisfying `IsDomain R`. The separation step
is the lemma `prob_evaluate_eq_le_of_weighted_sum_ne`: if `∑ i, w i · h(D i) ≠ ∑ i, w i · g(D i)`,
then `h(r) = g(r)` with probability at most `deg / |R|`.

`WeightedLoop.lean` holds the loop `S.sumcheckWith C n W`, a `repeat downward` line over
`S.roundWith C k W` on the protocol `C.sumcheckProtocolSpec n` of PR 1, with the error
`C.sumcheckRbrError n` of PR 1. Its theorems are `sumcheckWith_eq_repeatDown`,
`sumcheckWith_succ`, `oracleVerifier_sumcheckWith`, the read-back theorems, and
`sumcheckWith_perfectlyComplete n (hC : ∀ (k : Fin n) (x : S.Stmt (k + 1)), C.Lawful (S.rule x))`,
which asks for a lawful codec only at the rounds the loop runs,
`sumcheckWith_completeness`, `sumcheckWith_rbrSoundness` (through
`Choreo.rbrSoundness_repeatDown`), `sumcheckWith_nonAdaptiveSoundness` (error `n * deg / |R|`) and
`sumcheckWith_rbrKnowledgeSoundness` (witness `Unit`, through
`Choreo.rbrKnowledgeSoundness_repeatDown`). The read-back theorems are these.

- `eval_sumcheckWith`: the loop with `C` on a transcript `tr` has the `eval` triple of the loop
  with `Codec.plain` on `S.decodeTranscript C n c tr`. Because the rule of a round depends on its
  statement, the transcript map reads the whole claim `c = (t, x)`: it decodes the first message
  against `S.rule x` and `t`, and the rest against the next claim `(g(r), S.fixStmt r x)`.
- For the plain codec, on transcripts of `sumcheckProtocolSpec R deg n`: `eval_sumcheckWith_output`
  states the output claim and oracle data at once, and its projections are
  `eval_sumcheckWith_stmt` (`S.fixStmts r x`), `eval_sumcheckWith_data` (`(S.fixOracles r).f o`)
  and `eval_sumcheckWith_target` (`sumcheckTarget`).
- `eval_sumcheckWith_checks`: with the plain codec, round `i` checks
  `∑ j, weight x i j · gᵢ(D j)` against the target of round `i`, where `x` is the input
  statement. The tail-weight law turns the weight of round `i`'s own statement at its first
  variable into `weight x i`.
- `Summand.eval_poly_fixStmts_fixOracles`: after the loop fixes every variable at `r`, the
  constant `S.poly (S.fixStmts r x) ((S.fixOracles r).f o)` is `F(r)`, with `F = S.poly x o`.

`EqFactored.lean` holds the Gruen summand.

```lean
def Summand.eqFactored (G : Summand R degG) : WeightedSummand R degG 2 where
  Stmt k := G.Stmt k × (Fin k → R)
  Oracle := G.Oracle
  poly x o := G.poly x.1 o
  fixStmt r x := (G.fixStmt r x.1, Fin.tail x.2)
  fixOracle := G.fixOracle
  poly_fix r x o := G.poly_fix r x.1 o
  grid := ![0, 1]
  weight x j := ![1 - x.2 j, x.2 j]
  weight_fixStmt _ _ _ := rfl
```

It needs a commutative ring. Unlike `eqWeighted`, the statement carries no scalar: the eq factor
of a fixed variable leaves the claim, because the next target is `h(r)` and not `eq(τ₀, r) h(r)`.
The declarations are `mem_eqFactored_language`, `eqFactored_language` (the language at level `k`
is the preimage of `G.eqWeighted.language ![0, 1] k` under `(t, (g, τ)) ↦ (t, (g, 1, τ))`, with
the membership form `mem_eqFactored_language_iff_eqWeighted`), `mem_eqFactored_language_zero`
(the final claim states `G(r) = t`, with `G(r)` the constant `G.poly g o` after the rounds),
`eqFactored_fixStmts` and `fixOracles_eqFactored` (after every variable is fixed, the statement
and the oracles are those of `G`), `IsFixInvariant.eqFactored`, `FinalEval.eqFactored` (the
program of `G` on the statement of `G`), and `rule_eqFactored`: the rule of a round at `(g, τ)` is
`Rule.gruen (τ 0)`. With `eval_poly_fixStmts_fixOracles`, `mem_eqFactored_language_fixStmts`
states that the final claim `(t, (g, τ))` fixed at `r` is true exactly when `G(r) = t`, with
`G = G.poly g o`. `eqFactored_lawful_of_gruen` states that a codec lawful for every Gruen rule is
lawful for the rule of every round of `eqFactored`.

`Codec.lean` gains the rule `Rule.gruen α := ⟨![.pt 0, .pt 1], ![1 − α, α]⟩` over a commutative
ring, `Rule.apply_gruen` and its weights on the coefficients, `Rule.coeffWeight_gruen_zero` (`1`)
and `Rule.coeffWeight_gruen_of_ne_zero` (`α`). With them, `Codec.omitCoeff_zero_lawful_gruen` and
`Codec.omitCoeff_zero_determines_gruen` (in the `omitCoeff` section of `Codec.lean`) state that
`Codec.omitCoeff 0` is lawful for every Gruen rule and determines it, through `omitCoeff_lawful_iff`
and `omitCoeff_determines_iff`. `Codec.omitCoeff_zero_decode_gruen_coeff_zero` states the recovered
coefficient, `c₀ = t − α (c₁ + ⋯ + c_deg)`, and `eqFactored_omitCoeff_zero_lawful` and
`eqFactored_omitCoeff_zero_determines` state the two facts for the rule of every round of
`eqFactored`. The survey reports (section 11, item 6) that Binius64 and leanVM send Gruen rounds in
this wire format. If so, their rounds are the weighted round on `eqFactored` with `omitCoeff 0`.
Only the round's sum check is then redundant, because the decoded message always satisfies it. The
final check is essential: it is the check that ties the last claim to `G`.

`ZeroCheckGruen.lean` holds the zero-check on `eqFactored`, next to `zeroCheck` and with names
that do not clash.

- `G.drawEqFactoredPoint k` draws `τ` as `drawEqPoint` does and outputs `((0, (g, τ)), o)`. Its
  security comes from that of `drawEqPoint` through `mem_eqFactored_language_iff_eqWeighted`:
  perfect completeness, and round-by-round soundness with error `k / |R|`.
- `G.gruenZeroCheckReduction C n` runs the draw, then `G.eqFactored.sumcheckWith C n`, on the
  protocol `C.gruenZeroCheckReductionProtocolSpec n` with the error
  `C.gruenZeroCheckReductionRbrError n`. Completeness assumes
  `hC : ∀ α, C.Lawful (Rule.gruen α)`. The reduction is round-by-round sound, sound with error
  `n / |R| + n * degG / |R|`, and round-by-round knowledge sound with witness `Unit`, for every
  codec.
- `G.gruenZeroCheck C E n` adds the final check `E.eqFactored.finalCheck`, with the same errors
  (`C.gruenZeroCheckRbrError n`). `gruenZeroCheck_omitCoeff_zero_completeness` instantiates
  completeness with `omitCoeff 0`.

Tests (`ArkLibTest/ProofSystem/Sumcheck/Weighted.lean`) run, over `ZMod 7`, the honest
weighted round, the weighted loop and the Gruen zero-check with the plain codec and with
`omitCoeff 0`. They check the recovered `c₀` against the honest message, and check that a false
claim is rejected at fixed challenges: by the plain round, and by the zero-check on a summand that
does not vanish on the cube. They decode a compressed transcript with `decodeTranscript`, check
that the compressed loop on it equals the plain loop on the decoded transcript, and read the check
log and final target through `eval_sumcheckWith_checks` and `sumcheckTarget`. Over `ZMod 2` they
check the recovery standalone, run the round and the loop directly on a summand with both codecs,
where the plain round rejects a false claim that `omitCoeff 0` accepts, and run the zero-check.

**Left open by PR 3.** PR 3's completeness theorems assume a codec that is lawful at every
Gruen rule. The probabilistic completeness of codecs that fail at one value of the eq coordinate,
such as PR 1b's `evalsOmit` under Gruen's rule, where the omitted node's weight `1 − α` vanishes at
`α = 1` (section 4.4), is PR 3c, after PRs 1b and 3. Weights on `∞` nodes are PR 5.

The first consumer is a weighted loop and the zero-check on `eqFactored`. Spartan's first
Sum-check can then move to it, as its own reviewable step (PR 3b), because it changes Spartan's
transcript and statements:

- `drawEqPoint` today outputs `(0, (g, 1, τ))` (`ZeroCheck.lean:230-236`), and Spartan's
  row-values block reads `(t, (x, c, _))` and checks `c · (v_A · v_B − v_C) = t`
  (`Spartan/RowValues.lean:133-142`). The Gruen block drops `c`. The step needs a draw for
  `eqFactored`, a row-values check without `c` with its zero-error theorem, the zero-check's final
  evaluation, and new read-back and security statements. PR 3's `drawEqFactoredPoint` is a draw
  for `eqFactored`.
- The error ledger becomes `ℓ_m + 2ℓ_m + 1 + 2ℓ_n`, that is `(3ℓ_m + 2ℓ_n + 1) / |R|` (derived,
  section 11). PR 3b either gives it its own expression or changes `Spartan.totalError`, whose
  only user is now the error proof of the Spartan script (`Spartan/Security.lean:176-177`).

### 6.3 Binding order (PR 4)

A summand may present its variables in another order. PR 4 adds the reversed order for plain
Sum-check, `oracleSummandRev`, and a record of the challenges that prepends,
`recordChallengesRev`. Read-back theorems state the final point in each order. Neither costs
soundness error.

**Decision: `oracleSummandRev`, not a general `Summand.rename`.** A `Summand` fixes only its first
variable: its fields are `fixStmt r` and `fixOracle r`, and `poly_fix` relates them to
`partialEvalFirst r`. Presenting the variables of an arbitrary summand in another order, while
keeping its statement and oracle families, would need a fix of another variable, and the
structure provides none. For example, a summand whose polynomial is `X₀` with two variables left
and a constant with one variable left can fix its first variable. Fixing its last variable leaves
`X₀`, which its family with one variable left cannot present. A `Summand.rename` therefore cannot
be built from the fields of `S` alone. A renaming that also changes the statement or oracle
families is not excluded, and PR 4 does not attempt it. The reversal lives on the input oracle,
where fixing the last variable is a virtual oracle with one query. A general binding order for the
input oracle is possible: a family `pos : (k : ℕ) → Fin (k + 1)` that names the variable the
round with `k + 1` variables left binds. Section 11 records it as open, because no consumer in
the survey has been checked to need an order other than first-to-last or last-to-first.

**Polynomials and the virtual oracle.**

```lean
def reverseVars {k : ℕ} (f : Input R deg k) : Input R deg k :=
  ⟨CMvPolynomial.rename Fin.rev f.val, _⟩
theorem eval_reverseVars (f : Input R deg k) (x : Fin k → R) :
    (reverseVars f).val.eval x = f.val.eval (x ∘ Fin.rev)
theorem reverseVars_reverseVars (f : Input R deg k) : reverseVars (reverseVars f) = f

def partialEvalLast (r : R) (f : Input R deg (k + 1)) : Input R deg k :=
  reverseVars ((fixFirstVar r).f (reverseVars f))
theorem eval_partialEvalLast (r : R) (f : Input R deg (k + 1)) (x : Fin k → R) :
    (partialEvalLast r f).val.eval x = f.val.eval (Fin.snoc x r)

def fixLastVar (r : R) : OracleMap (input R deg (k + 1)) (input R deg k) where
  f := partialEvalLast r
  impl.toFun x := liftM ((input R deg (k + 1)).spec.query (Fin.snoc x r))
  law f x := (eval_partialEvalLast r f x).symm
```

`reverseVars` is CompPoly's computable `CMvPolynomial.rename`. Its degree bound and evaluation
move to Mathlib through `CPoly.fromCMvPolynomial_rename`,
`MvPolynomial.degreeOf_rename_of_injective` and `MvPolynomial.eval_rename`.

**The reversed summand.**

```lean
def oracleSummandRev : Summand R deg where
  Stmt _ := Unit
  Oracle := input R deg
  poly _ f := reverseVars f
  fixStmt _ _ := ()
  fixOracle r := fixLastVar r
  poly_fix := -- `reverseVars_reverseVars`

theorem language_oracleSummandRev (k : ℕ) :
    (oracleSummandRev R deg).language D k = (oracleSummand R deg).language D k

def Summand.FinalEval.oracleSummandRev (deg : ℕ) : (oracleSummandRev R deg).FinalEval
```

`language_oracleSummandRev` reindexes the sum over the grid by `y ↦ y ∘ Fin.rev`. The loop's
security theorems then hold for the reversed loop on the language of plain Sum-check, with the
errors of the plain loop. Each corollary is the general theorem rewritten with
`language_oracleSummandRev`:

- `oracleSummandRev_sumcheck_completeness [Nontrivial R] (n) (oracle)`: completeness with error
  `0` from `{q | q.1 ∈ (oracleSummand R deg).language D n}` to the same set at `0`;
- `oracleSummandRev_sumcheck_rbrSoundness (n)`: error `sumcheckRbrError R deg n`;
- `oracleSummandRev_sumcheck_nonAdaptiveSoundness (n)`: error `n * deg / |R|`;
- `oracleSummandRev_sumcheck_rbrKnowledgeSoundness (n)`: witness `Unit`, errors
  `sumcheckRbrError R deg n`.

The soundness corollaries assume what the loop's soundness theorems assume: `R` is a finite
commutative semiring satisfying `IsDomain R`, and the challenges are uniform. The final-check
program of the reversed summand is that of plain Sum-check, one query at the empty point. With no
variables left, reversing changes nothing.

**Records of the challenges.** `recordChallenges` (existing) appends each challenge to a list in
the statement. `recordChallengesRev` prepends it:

```lean
def Summand.recordChallengesRev : Summand R deg where
  Stmt k := S.Stmt k × List R
  Oracle := S.Oracle
  poly x o := S.poly x.1 o
  fixStmt r x := (S.fixStmt r x.1, r :: x.2)
  fixOracle := S.fixOracle
  poly_fix r x o := S.poly_fix r x.1 o

def Summand.FinalEval.recordChallengesRev (E : S.FinalEval) : S.recordChallengesRev.FinalEval
```

The name says what the record lists: the challenges latest first, the reverse of draw order.
`FinalEval.recordChallengesRev` takes the summand implicitly, as `FinalEval.recordChallenges`
does. A caller therefore switches the record order without changing the call.
The language and fix lemmas, for both records:

- `mem_recordChallenges_language`, `mem_recordChallengesRev_language`: a claim
  `((t, (x, l)), o)` holds exactly when `((t, x), o)` holds for `S` (by `Iff.rfl`);
- `fixStmts_recordChallenges`: `S.recordChallenges.fixStmts r (x, l) =
  (S.fixStmts r x, l ++ List.ofFn r)`;
- `fixStmts_recordChallengesRev`: `S.recordChallengesRev.fixStmts r (x, l) =
  (S.fixStmts r x, (List.ofFn r).reverse ++ l)`;
- `fixOracles_recordChallenges`, `fixOracles_recordChallengesRev` (`@[simp]`): the record has
  the oracle maps of `S`.

**Read-back theorems.** One statement covers every summand. It is added to `Summand.lean` beside
`fixOracles`, and the loop version is in `BindingOrder.lean`:

```lean
theorem Summand.eval_poly_fixStmts_fixOracles (r : Fin k → R) (x : S.Stmt k)
    (o : (S.Oracle k).Data) :
    (S.poly (S.fixStmts r x) ((S.fixOracles r).f o)).val.eval Fin.elim0 =
      (S.poly x o).val.eval r
theorem Summand.eval_sumcheck_poly (n W c o tr) :
    (S.poly ((S.sumcheck D n W c).eval o tr).2.1.2 ((S.sumcheck D n W c).eval o tr).2.2).val.eval
        Fin.elim0 = (S.poly c.2 o).val.eval (sumcheckChallenges R deg n tr)
```

The first follows from `poly_fix` one variable at a time. The statements below about the two
summands specialize it. Write `r = sumcheckChallenges R deg n tr` for the challenges in draw
order. On every transcript, also a rejected one:

- `eval_sumcheck_recordChallenges_point`: the list in the output statement from
  `(t, (x, l))` is `l ++ List.ofFn r`;
- `eval_sumcheck_recordChallengesRev_point`: it is `(List.ofFn r).reverse ++ l`;
- `point_of_verifyWith_eq_some_recordChallenges` and `..._recordChallengesRev`: the same for the
  output that the verifier accepts;
- `eval_fixOracles_oracleSummand`, `eval_sumcheck_oracleSummand_data`: the final oracle of the
  forward loop holds `f(r)` (`eval_poly_fixStmts_fixOracles` with the identity summand);
- `eval_fixOracles_oracleSummandRev`, `eval_sumcheck_oracleSummandRev_data`: the final oracle of
  the reversed loop holds `f(r ∘ Fin.rev)` (`eval_poly_fixStmts_fixOracles` with
  `eval_reverseVars` at no variables and at the input).

Four theorems combine both. Each starts from `(t, ((), []))`, and each states the final oracle
value `f(p)` and the recorded list:

| Theorem | Point `p` of `f` | Recorded list |
|---|---|---|
| `eval_sumcheck_oracleSummand_recordChallenges` | `r` | `List.ofFn p` |
| `eval_sumcheck_oracleSummand_recordChallengesRev` | `r` | `(List.ofFn p).reverse` |
| `eval_sumcheck_oracleSummandRev_recordChallenges` | `r ∘ Fin.rev` | `(List.ofFn p).reverse` |
| `eval_sumcheck_oracleSummandRev_recordChallengesRev` | `r ∘ Fin.rev` | `List.ofFn p` |

A consumer picks the row that matches its binding order and the order in which it writes the
final point. `List.ofFn_comp_rev` (`List.ofFn (r ∘ Fin.rev) = (List.ofFn r).reverse`, in
`ArkLib/ToMathlib/List/Basic.lean`) converts between the two ways of writing a reversed point.

**Tests.** Over `ZMod 7` and `{0, 1}`, on `f = 1 + 2x₀ + 3x₁ + x₀x₁` with challenges `3` and `5`:

- The reversed loop sends the messages `4` and `3 + 5X`, accepts `1` with the final claim
  `f(5, 3) = 0`, and rejects `2`. The forward loop's final claim is `f(3, 5) = 2`.
- The checked reversed loop (`checkedSumcheck` with `FinalEval.oracleSummandRev`) accepts `1` and
  rejects `2`.
- A test replays the honest transcript for `f`, with the claim `1`, against the constant
  polynomial `1` as the oracle. Both round checks read the same messages and targets and pass, and
  the loop's verifier accepts with the final claim `0`. The final check compares `0` with `1` and
  fails. This case therefore fails if the final check is skipped.
- A query to the final oracle of the reversed loop makes one query to `f`, at `(5, 3)`.
- Starting with `[6]`, the checked loop over `recordChallengesRev` with
  `FinalEval.recordChallengesRev` accepts `1` and rejects `2` at the first sum check.
- From the empty list, `recordChallenges` records `[3, 5]` and `recordChallengesRev` records
  `[5, 3]` over both summands. From `[6]` they record `[6, 3, 5]` and `[5, 3, 6]`.
- `example`s instantiate all four rows of the table, `eval_sumcheck_poly`, the language theorem
  and the soundness corollary.

### 6.4 Projective grid (PR 5)

Summand grids may contain `∞` nodes, and their soundness theorem assumes a commutative ring
without zero divisors (section 5.1). The round needs the coefficient of `X₀ ^ deg` as a polynomial
in the remaining variables. CompPoly computes it as `finSuccEquivNth 0` followed by `coeff deg`
(`Multivariate/FinSuccEquiv.lean:146-150,225-231`), which ArkLib already uses to build round
polynomials (`Impl/IndexedProjection.lean:67-69`). PR 5 names a wrapper for it and proves its
degree bound and its commutation with fixing the other variables. A read-back theorem states
ePrint 2026/762 Prop. 3.1: on `{0, ∞}ⁿ`, a multilinear polynomial's values are its monomial
coefficients. The projective dummy summand needs `deg ≥ 1`; at `deg = 0` its constant would be
counted twice.

### 6.5 Round views and univariate skip (PR 6)

A univariate-skip round has another degree and grid than the rounds after it. To reuse the round
theorem, PR 6 defines the round over a *view*: the input and output statement and oracle types, the
honest message, the rule, `fixStmt`, `fixOracle`, and the two language laws of section 5.1.
`Summand.round` becomes the view of a summand at level `k`. The skip regrouping `Summand.skip κ D φ`
has a language theorem, and the skip view has degree `d (|D| − 1)` on the grid `D`. The zero form
checks that the round polynomial vanishes on `D`. Over a field, when `D` has two distinct points and
the messages include the linear polynomials, no scalar identity `ρ.apply g = t` expresses this:
evaluation at two distinct points has rank two on that space, and a scalar linear map has rank at
most one. For the Boolean sum, for example, `g = 2X − 1` over a field of odd characteristic sums to
`0` and does not vanish at `0` or `1`. A singleton `D` needs only one evaluation, which a scalar
rule expresses. The view therefore supplies its checked predicate, or a rule typed by its claim
space, together with the separation step of section 5.1: a false input and a passed check give a
point of `D` where `g` and `h` differ. Soundness must not rest on the codec `vanishOn D`. The final
evaluation off the grid must use the same regrouped polynomial as the rounds: interpolating the
whole table and multiplying interpolated factors agree on the grid and can differ elsewhere.

The skip zero-check composes three reductions. The input claim is that the regrouped polynomial
vanishes on `D × {0, 1}^{n − κ}`. A draw of `α ∈ R^{n − κ}` reduces it to the claim that the
eq-weighted slice `h_α(Y) = ∑_z eq(α, z) F(Y, z)` vanishes on `D`, with error `(n − κ) / |R|`.
This draw is its own reduction, because a false grid claim alone gives no separating point: for
one tail variable and `F(Y, Z) = Z`, the grid claim is false and `h_0 = 0`. The skip view then
works from a false claim about `h_α`, and the Gruen rounds of PR 3 follow. The error ledger
charges the draw before composing the skip and Gruen rounds.

A Basefold round reads its honest message from a witness. Its view does not inherit the round
theorem, because the language quantifies over witnesses (section 6.9).

### 6.6 Summand transformers and batching (PR 7)

`Summand.sum a S` is the linear combination of summands `S i` over a finite index type `ℓ`, with
statement `(i : ℓ) → (S i).Stmt k` and the product oracle bundle `OracleBundle.indexed`
(`ArkLib/Relation/OracleBundle.lean:119`). `Summand.sumOf S` carries the weights `a : ℓ → R` in
its statement, so that a verifier who draws them can pass them to the loop.

**PR 7a: the batch of one arity.** The first step batches claims about members with the same
number of variables and the same degree bound, in two parts.

1. `Batching.combineClaims G` (`ArkLib/ProofSystem/Batching/Claims.lean`) combines a family of
   claims `(tᵢ, xᵢ)` with the weights `G σ` of a generator `G` at a uniform seed `σ`, and outputs
   the target `G σ ⬝ᵥ t`, the weights and the statements. It is not specific to Sum-check: the
   true value of claim `i` is any function of its statement and the shared oracle data. Its
   soundness is an instance of `Batching.IsGeneratorBatch`: a false family has the nonzero error
   vector `t − value`, and the combined claim is true only when the dot product of the weights with
   that vector is zero.
   The weights come from the existing generators: the powers of one challenge
   (`powerBatchGenerator`, error `(m − 1) / |R|`), affine weights `(1, r)` (`AffineSpaceGenerator`)
   and independent weights (`independentGenerator`, error `1 / |R|`). A drawn coefficient decoded
   from a smaller carrier is a generator on that carrier, with its own pointwise bound.
2. `Summand.batchedSumcheck S D G n` (`ArkLib/ProofSystem/Sumcheck/Batch.lean`) runs
   `combineClaims G`, then the loop over `sumOf S`. `Summand.gridSum` is the true value of a member
   claim, and `combinedLanguage_gridSum` identifies the true combined claims with the language of
   `sumOf S`. The block is perfectly complete and round-by-round sound with the generator's error
   at the seed and `deg / |R|` at every round.

**Members of different sizes and degrees (PRs 7b to 7d).** Dummy summands implement the four
padding conventions the survey found: scaling (Jolt, characteristic other than 2), zero extension
(Jolt in characteristic 2, Binius64), corner (leanVM, SWIRL) and projective (ePrint 2026/762).
Padding lifts every member to the batch's variables with a factor in the variables outside its
window, and the padded member sums to the same value. Offsets name the alignment, instead of
"front-loaded", which sources use for opposite alignments. A fixed batch is then one
`Summand.sum` of padded members and one loop at the maximum degree `deg`, whose codec depends on
the level (section 11, answer 10). At level `k`, the codec sends `d_k + 1` coefficients, where
`d_k` is the largest degree of a member at that round, and decodes by padding with zeros.
Completeness needs a law that bounds the degree of the summand at each level by `d_k`, which
follows from the members' degree schedules. Soundness holds with error `deg / |R|` per round
without the law, and `d_k / |R|` with it. `Choreo.rbrSoundnessUsing_repeatDown` already takes a
protocol and an error per level (section 2).

**Segments, for a loop that stops early.** An earlier version of this section ran batches by
*segments*: maximal runs of rounds in which each instance keeps one role (pending, active or
finished). Answer 10 of section 11 replaces them for fixed batches. They remain the model for a
fixed exit after a prefix of rounds (PR 7d), which stops a loop at an interior level.

A segment is not simply a loop over `Summand.sum`. `Summand.poly` has exactly its level's number
of variables (`Summand.lean:140`), and `sumcheck` always ends at level `0` (`Loop.lean:264-273`).
A member that starts a two-round segment with five variables ends it with three, and its
polynomial does not enter a two-variable sum. Before answer 10, this section left two handoffs
open. PR 7d uses the first, a *residual-sum summand*: for each member, it sums over the member's
variables that the prefix does not bind, so that every member has the prefix's number of
variables, and it carries the member's residual claim at the end of the prefix. There
`Summand.splitClaim` takes the running claim of the members that continue from the prover. The
other option, a partial loop that stops at an interior level, still needs a common arity at its
entrance: with two active members of residual arities five and two, a two-round partial loop can
stop the first at three, but the two input polynomials do not enter one `Summand.sum`
(`Summand.lean:133-149`). The handoff comes with a language equality at both ends of the prefix,
for the combined target that the rest of the batch reads. A projective batch uses one degree
bound for all members, because widening the bound changes the value at `∞`: for `p = X` it is `1`
at bound `1` and `0` at bound `2`. Batching and projective padding are separate review units.

### 6.7 Claim reduction (PR 8)

Claims at one point are combined with one challenge by `Batching.combineClaims` with
`powerBatchGenerator` (PR 7a, error `(m − 1) / |R|`). This record called that step
`sameClaimPoint`. It is an instance, not a separate declaration.
`claimReduction` combines claims about linear forms `∑ y, wᵢ(y) fᵢ(y)` whose weights `wᵢ` the
verifier evaluates from the statement, by a Sum-check on the sum of the summands
`Summand.mulPublic wᵢ fᵢ` (PR 8a, section 11, answer 6). Claims at different points are the
multilinear case `wᵢ = eq(zᵢ, ·)`, with `eqWeighted (fᵢ, zᵢ)`. That case needs multilinear oracles,
or the interpolation identity `∀ z, ∑ y, eq(z, y) f(y) = f(z)` as a hypothesis: over `ZMod 7`,
the multilinear interpolation of the Boolean values of `X²` at `2` is `2`, not `4`. After the
loop, a step reports the factor values at the final point (PR 8b, section 11, answer 7).

### 6.8 Shared-oracle products and GKR layers (PR 9)

A product of two restrictions of one oracle (D14 section 6, item 5) gives the summand of a GKR
layer. A layer runs a Gruen loop on it. Then the prover sends the two child values, the verifier
checks the gate at them and draws `μ`, and the next claim is the line through them at `μ`. The
layers form a `repeat` over the layer index. A layer of radix `2^s` sends the `2^s` child values
of a subcube, and the next claim is their multilinear interpolation at a point `μ ∈ R^s` with
independent uniform coordinates. If a sent value differs from the honest one, the difference of
the two interpolations is a nonzero multilinear polynomial in `s` variables, of total degree at
most `s`. The bad event is that, after the prover fixes the child values, a false input with a
passing gate check and a wrong corner still yields an interpolated claim equal to the true
next-layer value at `μ`. It has probability at most `s / |R|`. This term covers the handoff
only. The Gruen loop of the layer keeps its own error.

### 6.9 Code-presented summands (PR 10)

D14 section 4 proposes `CodeSummand`, a summand whose oracle is a code word with a witness, and
defers its interface to the first consumer. In a code-presented round the honest polynomial may
depend on the witness, and the language may quantify over several witnesses. D14 bounds the
error by a list size and a reflection step, `listSize * deg / |R| + reflectError` (D14
section 4). A witness argument to the honest encoder does not give the single-polynomial
language laws of section 5.1. PR 10 therefore reuses the round script and the agreement lemma,
and proves the language and soundness of the code relation separately.

Its first consumer is Binary Basefold in the unique-witness case. At PR #1758
(`c6b5610dbe`), `BinaryBasefold/BlockSoundness.lean:89-100` defines the claim language with an
existential over the multilinear tied to the first committed word, and
`sumcheckRound_rbrSoundness` (`:138-167`) assumes at most one such witness and proves the bound
`2 / |L|`. At PR #1762 (`21e45174d3`), `Knowledge/Relations.lean:246-278` proves that
uniqueness from unique decoding under the basis and block-size hypotheses, and
`Knowledge/SumcheckRound.lean:35-49` charges the fresh folding bad event separately. PR 10
reuses the library script for that unique-witness language and keeps the folding and query
obligations separate. D14's list and reflection argument waits for a consumer that needs it.
Ring switching then moves to the interaction layer.

## 7. Decisions

1. **The verifier decodes, then checks the rule.** The check line is the same for every codec:
   the decoded polynomial satisfies the rule at the claim. Soundness then needs no law on the
   codec, and a decoder that divides by a weight that may vanish is still sound.
2. **`Lawful` and `Determines` are propositions about a codec and a rule, not fields of the
   codec.** One codec, such as `omitCoeff 0`, is lawful for some rules and not others. The
   theorems take the law they need as a hypothesis.
3. **`encode` does not read the rule.** No codec in the survey needs the rule to encode.
   `decode` reads the rule and the claim, because compressed codecs solve for an entry.
4. **`Codec` has no decidable-equality field.** PR 1's verifier, sampler and error sum need no
   equality on messages. The Fiat–Shamir corollaries of `ArkLib/Interactive/Choreo/FiatShamir.lean`
   need decidable equality on challenge nodes, whose paths contain the earlier messages, and on
   the input. Equality of messages is one ingredient of an executable node equality, and today's
   plain Sum-check test supplies node equality by hand
   (`ArkLibTest/Interactive/Choreo/FiatShamir.lean:195-204`). The codecs of PR 1 are reducible,
   so instance search unfolds their message types (`Message R deg` and `Fin deg → R`) and reuses
   the existing instances of those types, given `[DecidableEq R]`. A later codec that is not
   reducible registers an instance of its own, and a generic statement that needs one takes
   `[DecidableEq C.Msg]`.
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
  would avoid new names. Spartan's proofs rewrite with `sumcheckProtocolSpec R (2 + 1)` and the loop's
  read-back theorems, and a protocol written as `C.roundProtocolSpec` would break those rewrites at
  the default. Separate declarations with `_plain` equalities avoid the risk.
- **The check written as `(Rule.grid D).apply g = t`.** It reads uniformly with later rules, but
  it differs from today's check by `1 *` in each term, and `roundWith_plain` would no longer be
  `rfl`. PR 3 writes the check through the rule when the rule gains weights.
- **A rule field in `Summand` in PR 1.** The language of a summand is fixed by `sumcheckLang`,
  which is the grid rule. A rule field would need a weighted language, which is PR 3.
- **A generic message type with an evaluation map.** The removed interaction-layer Sum-check had
  a round "at any message carrier `M` with evaluation `eval`" (`docs/design/interaction-layer/
  sumcheck.md:101`). A fixed `eval : M → R → R` cannot evaluate a compressed wire message alone,
  because its recovery depends on the claim. D21 keeps the claim and the rule outside the message
  and passes them to `decode`.

## 9. Plan

The plan has ten numbered steps, plus PR 1b for the evaluation codecs (section 11, answer 1),
PR 3b for Spartan's move to the Gruen form and PR 3c for the probabilistic completeness of
section 4.4. Each step is one PR. Each keeps the existing theorems with unchanged statements,
unless it says otherwise. The consumer is the development each PR unblocks,
inside ArkLib or outside it.

| # | PR | Content | Consumer |
|---|---|---|---|
| 1 | Codecs, nodes and rules | `Node`, `evalNode`, `Rule`, `Message.ofFn`, `Message.monomial`, `Codec`, `Lawful`, `Determines`; codecs `plain` and `omitCoeff`; `roundWith`, `sumcheckWith`, their security theorems for every codec, and the read-back theorems of section 5.3; tests | Exact round messages for Jolt, WHIR, leanVM plain rounds and Binius64 plain rounds. Inside ArkLib, Spartan and the zero-check are unchanged, which checks compatibility |
| 1b | Evaluation codecs | `evals ν`, `evalsOmit ν j`, with the interpolation of section 4.4. **Status:** implemented | An example with a finite rule and `∞` on the wire; Flock's round format (with PR 3, and PR 3c for completeness); ePrint 2025/1117, 2026/587, 2026/762 (with PR 5) |
| 2 | Challenge type | the agreement bound on the image of `ι : Ch ↪ R`, with the ring and two-element cases; then the subset round and loop `roundWithSubset` and `sumcheckWithSubset` with a uniform sampler on `Ch`, beside `roundWith` and `sumcheckWith` for challenges from all of `R` (section 6.1). **Status:** implemented | Montgomery-subset challenges (ePrint 2026/762 §5) |
| 3 | Weighted rules and the Gruen summand | the weighted language, tail-weight law and honest message of section 6.2; `eqFactored` with its language theorem and `FinalEval`; a weighted loop; the zero-check on `eqFactored`. **Status:** implemented | The zero-check inside ArkLib; Binius64 MLE-check, leanVM eq rounds, Flock zero-check rounds (soundness only, completeness with PR 3c), Jolt's `EqFactored` format |
| 3b | Spartan on the Gruen form | the draw for `eqFactored`, the row-values check without `c`, Spartan's new read-back and security statements, and its error `(3ℓ_m + 2ℓ_n + 1) / |R|` as a new expression | Spartan (its transcript and error statements change) |
| 3c | Probabilistic completeness under Gruen's rule | completeness, with a loss of at most `n / |R|` over a uniform eq point, of codecs that fail at one value of the eq coordinate (section 4.4); instantiated for `evalsOmit` | Flock's zero-check rounds with honest completeness |
| 4 | Binding order | `oracleSummandRev` with `reverseVars`, `partialEvalLast`, `fixLastVar`, its `FinalEval`, `language_oracleSummandRev` and the four security corollaries; `recordChallengesRev` with its `FinalEval`; `eval_poly_fixStmts_fixOracles` for every summand; fix and read-back theorems for both records and both orders (section 6.3). **Status:** implemented. A `Summand.rename` that keeps the statement and oracle families of `S` cannot be built from its fields (section 6.3). A general binding order for the input oracle is open (section 11) | The first-to-last and last-to-first point conventions of Jolt, Binius64, leanVM and WHIR. Jolt's window reversal, a mixed order, is prospective until the open item of section 11 checks it |
| 5 | Projective grid | `∞` nodes in summand grids with the ring hypothesis of section 5.1, a wrapper for the top coefficient in one variable and its lemmas, the projective `oracleSummand`, the Prop. 3.1 read-back | ePrint 2026/762, Binius64's `{0, ∞}` Sum-check, a WHIR pairing in the monomial basis |
| 6 | Round views and univariate skip | the view structure with its checked predicate; `Summand.round` as a view; `Summand.skip κ D φ`; the sum-form skip view first; then the zero form with its vector predicate and completeness argument, the eq draw into the slice language, and the skip zero-check with Gruen App. A.4's error | Jolt's uniskip rounds, Binius64's BitAnd zero-check, Flock's zero-check and lincheck |
| 7 | Batching | 7a: `Batching.combineClaims` with a generator, `Summand.sum`, `Summand.sumOf` and the batched block of one arity. **Status:** 7a implemented. 7b: the loop with a codec per level; 7c: padding, zero extension first; 7d: the exit after a fixed prefix of rounds (section 6.6). Projective padding (with PR 5) and join-late and leave-early switches come later | Every Jolt stage, Binius64's padded batches, leanVM's table Sum-check. Inside ArkLib, Spartan's `batchedSummand` could become a `Summand.sum` |
| 8 | Claim reduction | 8a: `Summand.mulPublic` and `claimReduction`, with `eqWeighted` as the case at points; 8b: the step that reports factor values (section 6.7) | Jolt's stage 8, HyperPlonk's BatchEval, Binius64's `batch_eval`, Flock's merged opening (with PR 10) |
| 9 | Shared-oracle products and GKR layers | the D14 section 6 item 5 product; a radix-2 product layer with its gate handoff and line bound first; then fraction gates and radix `2^s`, whose handoff is multilinear interpolation on a subcube at a point of `R^s`, with bound `s / |R|` for that handoff; layered `repeat` | GKR (PR #818) proved directly on the interaction layer; Binius64's prodcheck and fracaddcheck, leanVM's bus GKR, LogUp-GKR |
| 10 | Code-presented summands | the unique-witness language of Binary Basefold on the library round script, with its own soundness proof and separate folding and query obligations (section 6.9); ring switching on the interaction layer; D14's `CodeSummand` and list argument when a consumer needs them | Binary Basefold (PR #1758 to #1762) first; then FRI-Binius, WHIR, Flock's opening |

**Order.** PRs 1 and 4 are independent. PR 2's bound is independent, and its subset variants
`roundWithSubset` and `sumcheckWithSubset` need PR 1, whose `roundWith` stays the entry point for
challenges from all of `R`. PR 1b needs PR 1. PR 3 needs PR 1, because the Gruen format omits `c₀`
through `omitCoeff 0`, and PR 3b needs PR 3. PR 3c needs PRs 1b and 3. PR 5 needs PR 1. PR 6 needs
PRs 1 and 3, and either PR 1b or CompPoly's interpolation directly. PR 7 needs PR 1, and PR 5 for
projective padding. PR 8's `claimReduction` needs PR 7. PR 9 needs PR 3. PR 10 needs PR 6 and the
decision on D14 section 4, and the Basefold stack need not wait for it.

## 10. Fit with ArkLib's rules, and risks

- **Readable specifications.** The plain round stays as it is. Each wire format is a codec
  connected to the plain round by `eval_roundWith`. Read-back theorems state the identity checked,
  the point order and the batched claim.
- **Security by rounds.** Every theorem is a round theorem, or a composition through `repeat` and
  `bind`. None transfers a result from the legacy layer.
- **Computability.** Encoders, decoders, interpolation (CompPoly `CLagrange`), `evalNode`,
  weights, padding factors and the skip regrouping are computable. Only errors in `ℝ≥0∞` are
  `noncomputable`, as `sumcheckRbrError` is today.
- **Imports.** New modules live in `Sumcheck/` and import the Sum-check layer,
  `Impl/Representation`, `Impl/IndexedProjection`, CompPoly and Choreo. They do not reuse
  `Sumcheck/Domain.lean`, whose embeddings into `R` exclude `∞` and repeated nodes.
- **Risk: weights in `Summand` (PR 3).** If the weights are a field with a default, each summand
  built with anonymous-constructor syntax needs the field. This has not been counted. A separate
  weighted structure avoids the risk (section 11, question 4).
- **Risk: projective rounds over semirings (PR 5).** The separation step of section 5.1 fails for
  `∞` nodes over semirings, which is why PR 5 assumes a ring.
- **Risk: level arithmetic in batch role switches (PR 7).** The fixed-list form keeps the casts
  local.

## 11. Open items

**Questions for the maintainer.** The maintainer answered these four questions on 2026-12-11
and accepted the recommendation in each.

1. PR 1 scope: coefficient codecs in PR 1 and evaluation codecs in a PR 1b (recommended), or all
   four codecs in PR 1, as the survey planned. **Answer:** PR 1 has `plain` and `omitCoeff`, and
   PR 1b has `evals` and `evalsOmit`.
2. The check: one decoded check for every codec (decision 1, recommended), or a check supplied by
   each codec with a law (section 8). **Answer:** one decoded check for every codec.
3. The API: new `roundWith` and `sumcheckWith` beside unchanged `round` and `sumcheck`
   (decision 5, recommended), or a default codec argument on `round` and `sumcheck`.
   **Answer:** new `roundWith` and `sumcheckWith`, equal to `round` and `sumcheck` at
   `Codec.plain` by `rfl`.
4. PR 3: a separate weighted structure that pairs a summand with its grid and weights and leaves
   `Summand` unchanged (recommended), or a weight field with default `1` in `Summand`, as the
   survey proposed. The grid is an argument of the round today, not a field of `Summand`. A
   weight field would therefore also need the grid in `Summand`. A separate structure reuses
   `poly_fix` and `FinalEval`, has a weight-one specialization, and changes only the consumers
   that choose the weighted protocol. **Answer:** a separate weighted structure.

**Questions on PRs 7 to 9.** The maintainer answered these on 2026-12-12 and accepted the
recommendation in each.

5. Where the claim combination lives. **Answer:** `Batching.combineClaims` in
   `ArkLib/ProofSystem/Batching/Claims.lean`, beside `IsGeneratorBatch`, with the weights from a
   `Generator`, so that proof systems outside Sum-check can use it. `sameClaimPoint` is its
   instance with `powerBatchGenerator`, and the step moves from PR 8 to PR 7a (sections 6.6 and
   6.7).
6. Claim reduction over linear forms. **Answer:** `claimReduction` takes public weights that the
   verifier evaluates from the statement, through a summand `Summand.mulPublic w f` that keeps the
   oracle bundle of `f` (PR 8a). `eqWeighted` keeps its definition, and a theorem connects it.
   Spartan therefore does not change. The form at points needs multilinear oracles, or the
   interpolation identity `∀ z, ∑ y, eq(z, y) f(y) = f(z)` as a hypothesis.
7. A step that reports factor values after a final claim. **Answer:** a generic PR 8b step with a
   gate `(ι → R) → R` and one message `ι → R`, with error 0 when the summand at level 0 is the gate
   of its factors. Spartan's row-values check can become an instance later. Scaling one claim by a
   drawn coefficient needs no new declaration: it is a generator batch with the one-point generator
   `β ↦ fun _ => β`.
8. The insertion position of a product layer. **Answer:** PR 9 adds the position `pos` to the
   restriction constructor and to the handoff point together, and proves the interpolation
   identity before the `s / |R|` bound. The layer's loop still binds first to last. Item 15 below
   therefore stays open.
9. Work outside PRs 7 to 9. **Answer:** decoded weighted rounds, with an agreement bound `δ` per
   decoded atom, become a PR 2b after PR 7a, built when a consumer needs them. A loop whose
   challenges come from a sampled ring gets its own design record when a consumer needs it. A
   shared statement that a polynomial vanishes on a finite set waits for PR 6's zero form, its
   only planned consumer (tracker issue #1769, section 2).
10. Batches whose members have different numbers of variables, and round degrees that change
    inside a member's window. **Answer:** one loop at the maximum degree, whose codec depends on
    the level and sends `d_k + 1` coefficients at level `k` (section 6.6). Members of different
    sizes are padded to the batch's variables, with zero extension first. A fixed batch then has
    no segment handoffs. The other option, segments that also end where a member's degree changes,
    with a cast of the degree bound, is not taken. A fixed exit after a prefix of rounds
    (`Summand.splitClaim`: the prover sends the running claim of the members that continue) stops
    a loop at an interior level. It alone needs a summand that sums out the variables the prefix
    does not bind, and it comes last (PR 7d).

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
   line. Sections 3, 4 and 9 of this record use them for the codec table and the consumers, and
   section 6.2 uses them for the wire format of the Gruen rounds of Binius64 and leanVM.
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
    `1 / |F|` with which one eq coordinate makes Flock's omitted-node weight vanish
    (section 4.4).
13. Resolved: `OracleBundle.indexed` (`ArkLib/Relation/OracleBundle.lean:119`) is the dependent
    product over an index type, with `OracleMap.reindex`, `component` and `tuple`
    (`:238,261,268`). The Fiat–Shamir corollaries need decidable equality on challenge nodes and
    on the input (`ArkLib/Interactive/Choreo/FiatShamir.lean:78-90`). Decision 4 says how codec
    messages provide their part.
14. The claim that Jolt's book is stale on the round format rests on a subagent's comparison of
    `appendix/sumcheck.md:16` with the code.
15. **A general binding order for the input oracle.** `oracleSummandAt pos`, with `pos : (k : ℕ) →
    Fin (k + 1)` the variable that the round with `k + 1` variables left binds, would cover every
    order: `pos k = 0` is `oracleSummand` and `pos k = Fin.last k` is `oracleSummandRev`. Its
    summand renames `f` along the permutation that the positions define, and its `poly_fix` needs a
    CompPoly lemma that `partialEvalFirst` commutes with that renaming. PR 4 does not add it. A
    mixed order cannot run as two loops instead, because the loop always ends at level `0` (section
    6.6). The survey names a "window reversal" in Jolt. The survey did not record which variables
    each of Jolt's, Binius64's, leanVM's and WHIR's sum-checks binds first, and this PR did not
    check it (section 11, item 6). The first consumer that needs an order other than first-to-last
    or last-to-first should add `oracleSummandAt`.
