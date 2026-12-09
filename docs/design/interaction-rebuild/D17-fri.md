# D17. FRI as `Choreo` scripts

**Status:** Proposed: awaiting maintainer approval.
**Implemented by:** the FRI `Choreo` PR (scripts and completeness). Soundness is the next PR.
**Scope:** FRI written in the `protocol` notation (D15), its composition as a `StageChain` (D13),
and its completeness, in the folder `ArkLib/ProofSystem/Fri/Choreo/`:

- `Rounds.lean`: the committed words, the query program and the three scripts.
- `Chain.lean`: the uniform challenge samplers and the chain.
- `Completeness.lean`: completeness of each stage and of the chain.

The executable test is `ArkLibTest/ProofSystem/Fri/Choreo.lean`. Section 7 describes the
security plan, which is intended, not existing.

## 1. Goal

FRI should read in ArkLib as it reads in a paper, and its security should be proved in the
interaction layer from framework-free mathematics. No module in `ArkLib/ProofSystem/Fri/Choreo/`
imports the legacy layer (`ArkLib.OracleReduction`, `ArkLib.Interactive.Legacy`,
`ArkLib.ProofSystem.Fri.Spec`, `ArkLib.ProofSystem.BatchedFri` or another legacy protocol
specification), and no result transfers from it. The lane check `no_legacy_imports.py` enforces
the import rule.

## 2. Parameters

The parameters follow the legacy specification `Fri.Spec`:

| Parameter | Meaning |
|---|---|
| `ω : SmoothCosetFftDomain n F` | the initial evaluation domain, a coset of size `2 ^ n` |
| `s : Fin (k + 1) → ℕ+` | folding exponents: round `i` folds by the factor `2 ^ s i` |
| `d : ℕ+` | the degree bound of the final polynomial |
| `l : ℕ` | the number of queries |

There are `k` fold rounds that commit an oracle and one final fold that sends a polynomial in the
clear, `k + 1` folds in total. The prover starts from a polynomial of degree less than
`2 ^ (∑ j, s j) * d` (`Fri.foldingDegree s d 0`). Completeness assumes that the folds fit in the
domain, `∑ j, s j ≤ n`. The legacy theorem assumes `2 ^ (∑ j, s j) * d ≤ 2 ^ n`, which implies
it.

## 3. The scripts

### 3.1 As they read

```lean
-- Fold round i < k (foldRound s i)
protocol
  input α, oracles f, witness p
  verifier sends challenge β : F
  prover sends oracle g : F → F := fun x => (fold s i.castSucc p β).eval x
  output Fin.snoc α β, oracles appendWord f g, witness fold s i.castSucc p β

-- The final fold (finalFold s d)
protocol
  input α, oracles f, witness p
  verifier sends challenge β : F
  prover sends q : CPolynomial F := fold s (Fin.last k) p β
  verifier checks "degree" : q.natDegree < d
  output (Fin.snoc α β, q), oracles f, witness q

-- The query round (queryRound ω s l)
protocol
  input (α, q), oracles f
  verifier sends challenge zs : Fin l → Fin (2 ^ n)
  verifier runs _ := checkQueries ω s f α q zs
  output (α, q), oracles f
```

The statement is the list of challenges so far, `α : Fin i → F`. The final fold adds the final
polynomial `q`. The witness is the prover's current polynomial. `fold s j p β` is
`cpolyFold p (2 ^ s j) β`. Its value at `y` is the interpolant of `p` on the points whose
`2 ^ s j`-th power is `y`, evaluated at `β`.

### 3.2 The query program

`checkQueries ω s f α q zs` is a `VerifierComp` program. For each query position `z` in `zs` and
each level `i ≤ k`, `checkFold` does the following:

1. It reads word `i` at the `2 ^ s i` points `fiberPoint ω s z i t` of the domain of word `i`,
   `ω.subdomain (foldingPrefix s i)`. These are the points whose `2 ^ s i`-th power is
   `foldPoint ω s z i = ω z ^ 2 ^ foldingPrefix s (i + 1)` (`fiberPoint_pow`). Their indices are
   `fiberIndex (s i) u t`, where `u` is the index of `z` in that domain.
2. It reads the next value at `foldPoint ω s z i`: word `i + 1` if `i < k`, and the final
   polynomial `q` if `i = k` (`nextValue`).
3. It checks `RoundConsistency.roundConsistencyCheck (α i) points next`: the interpolant of the
   values read in step 1, evaluated at `α i`, equals the next value.

`eval_queryRound` states the result: one check named `"fold"` per query and level, in order,
each equal to `foldConsistent ω s w α q (zs m) i`.

## 4. Decisions

### 4.1 Word history

Every committed word has type `F → F`. After `i` folds the verifier holds the history
`Fin (i + 1) → F → F` in one oracle, `historySlot F i`, whose interface answers the query `(j, x)`
with `w j x` (`historyInterface`). A fold round extends the history with `appendWord f g`, whose
data is `Fin.snoc` of the old history and the new word.

The alternatives were words on their own domains, `Fin (2 ^ (n - foldingPrefix s j)) → F`, or the
legacy `FinalOracleStatement`, indexed by subtypes of the domain. Both give each word a different
type that depends on `foldingPrefix s j`, which needs casts whenever an index is rewritten. With
`F → F` there are none: the history is a plain `Fin.snoc`, and the relations and proofs in
`Completeness.lean` use `Fin.snoc_castSucc` and `Fin.snoc_last` only. The soundness mathematics
fits this form. `Fri.exists_polynomial_agree_on_schedule` takes `w : Fin (k + 2) → F → F`, and a
word on its own domain is `fun z => w j (ω.subdomain (foldingPrefix s j) z)`. The verifier queries
word `j` only at points of its domain, so values off the domain never matter.

### 4.2 Query positions in the initial domain

The verifier samples each query as a position `z : Fin (2 ^ n)` of the initial domain, as the
legacy specification does. The points read at level `i` are domain points at the indices
`fiberIndex`, which is the form `RoundConsistency.roundConsistencyCheck_eq_foldValue` uses for
soundness. All `l` positions come in one challenge, `Fin l → Fin (2 ^ n)`, drawn by `queryDraw` as
`$ᵗ (Fin l → Fin (2 ^ n))`. The bad event of the query round is then one event of one challenge
(section 7).

### 4.3 The `verifier runs` line

The query round needs a loop over queries and levels with checks inside. The `protocol` notation
had no line for that. This PR adds `verifier runs v := prog` to D15. It expands to
`Choreo.verifierRun prog fun v => k` and follows the rules of query lines (D15 §5): the bound name
is public, the program receives oracle handles only, and a program after the last move becomes
part of the decision. The program is a `VerifierComp` term, which a reader trusts as far as its
definition (`checkQueries`).

### 4.4 Composition

`chain ω s d l` is `StageChain.Composed.iterate k (foldSegment s) (tail ω s d l)`. Segment `i`
is the fold round `i` as one `cons` stage, and `tail` is two `cons` stages, the final fold and
the query round. The statement and oracle types are indexed by the boundary `i : Fin (k + 1)`
(`Fin i → F` and `historySlot F i`), which is the form `Composed.iterate` takes. FRI needs no
`Composed.append`. The honest provers are `StageChain.Provers.iterate` over the same segments
(`provers`).

### 4.5 Computability

The scripts, the samplers, the chain and the provers are computable. The test defines the chain
verifier and the chain prover over `ZMod 17` without `noncomputable` and runs every stage under
`#eval`. `StageChain.Provers.cons` stores a completeness error `ε : ℝ≥0∞` beside each prover. FRI
passes `0`, which is computable. Moving that error out of `Provers` into the completeness
theorems is a change to `ChainCompleteness.lean`, outside this PR.

## 5. Completeness

`Completeness.lean` proves perfect completeness on codewords, the statement of the legacy
`Fri.Spec.perfect_completeness`.

| Theorem | Statement |
|---|---|
| `foldRound_completeness` | fold round `i` takes `foldRel ω s d i` to `foldRel ω s d (i + 1)` with error `0` |
| `finalFold_completeness` | the final fold takes `foldRel ω s d k` to `finalRel ω s d` with error `0` |
| `queryRound_completeness` | if `∑ j, s j ≤ n`, the query round keeps `finalRel ω s d` with error `0` |
| `chain_completeness` | if `∑ j, s j ≤ n`, the chain takes `foldRel ω s d 0` to `finalRel ω s d` with error `0` |

Each holds for every stateless challenge implementation. `foldRel ω s d i` says that there are
polynomials `Q 0, …, Q i` that fold into each other with the challenges, the input word agrees
with `Q 0` on `ω`, every later word is the evaluation map of its polynomial, the prover holds
`Q i`, and `Q i` has degree less than `foldingDegree s d i`. At `i = 0` this is the codeword
condition (`mem_foldRel_zero`): the input word is the evaluation of `p` on `ω` and `p` has degree
less than `2 ^ (∑ j, s j) * d`. `finalRel` also fixes the final polynomial and bounds its degree
by `d`.

The query round is the only stage with real work. `foldConsistent_eq_true` shows that honest
words pass every check: the values read at level `i` are values of `Q i` on a fiber, the next
value is `Q (i + 1)` at the fiber's image, and `roundConsistencyCheck_eq_true_of_pow_eq` applies
with `fiberPoint_injective` and `fiberPoint_pow`.

## 6. Reused mathematics

This PR moves two framework-free files out of `Fri/Spec/`, next to `Fri/FoldingSoundness.lean`.
Declaration names and statements are unchanged, and the legacy files import the moved modules.

| File | Content |
|---|---|
| `ArkLib/ProofSystem/Fri/Agreement.lean` | `foldingPrefix`, `foldingDegree` and their lemmas, and `exists_polynomial_agree_on_schedule` |
| `ArkLib/ProofSystem/Fri/QueryCompleteness.lean` | `cleanFirstQueries`, `completenessError` and the counting lemmas for clean first blocks |

The scripts and proofs also use these existing modules:

- `ArkLib/ProofSystem/Fri/RoundConsistency.lean`: `roundConsistencyCheck`,
  `roundConsistencyCheck_eq_true_of_pow_eq` (completeness) and
  `roundConsistencyCheck_eq_foldValue` (soundness).
- CompPoly's `cpolyFold` and `cpolyFold_natDegree_le`.
- `ArkLib/Data/Domain/CosetFftDomain/`: `subdomain`, `sqFoldMapGen`,
  `pow_eq_subdomain_sqFoldMapGen` and `injective`.

## 7. Security plan (intended, not existing)

None of this section exists yet. The soundness PR follows it.

1. **RBR soundness from bad events.** Each challenge gets a bad event, and D16's bad-event theorem
   turns the bounds into round-by-round soundness of the chain. Fold `i` costs `foldingError i`:
   its bad event is that folding a word far from the code with the challenge gives a word close
   to the folded code, which `Fri/FoldingSoundness.lean` bounds through the MCA error. The query
   vector costs `(1 - min θ δ) ^ l`: if no fold was bad, the first word that disagrees with the
   honest history disagrees on at least a `min θ δ` fraction of positions, and each of the `l`
   independent queries misses that set with probability at most `1 - min θ δ`.
   `roundConsistencyCheck_eq_foldValue` and `exists_polynomial_agree_on_schedule` connect a
   passing check to agreement with the folded polynomials.
2. **Soundness.** Ordinary soundness follows from RBR soundness, with error
   `∑ i, foldingError i + (1 - min θ δ) ^ l`.
3. **Knowledge soundness** comes later, with an extractor that decodes the input word.
4. **Batched FRI** adds one batching round in front of the chain. The verifier sends a challenge,
   and the fold rounds run on a virtual combined oracle whose answers combine the batched words.
   No combined word is committed.

`foldingError` and `soundnessError` are defined in the legacy `Fri/Spec/` modules today. The
soundness PR must move them, or the framework-free parts of them, next to
`Fri/FoldingSoundness.lean` before it can use them.

## 8. Open items

- The chain test runs each stage with fixed challenges and threads the outputs. It does not run
  `(provers ω s d l).reduction` end to end, which needs a challenge handler for the whole chain
  protocol.
- The fold rounds make no checks. All consistency checks are in the query round, as in the paper.
