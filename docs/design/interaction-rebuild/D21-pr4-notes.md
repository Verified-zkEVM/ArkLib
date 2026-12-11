# D21 PR 4 notes: binding order (refinement of section 6.3)

This file holds the refinement of D21 section 6.3 and the status of PR 4 in section 9. D21 is not
on `main` yet. The maintainer will fold this file into D21 and then delete it. Every declaration
named here exists in `ArkLib/ProofSystem/Sumcheck/Relative/BindingOrder.lean` on branch
`feat/sumcheck-binding-order`, unless the text says otherwise. The tests are in
`ArkLibTest/ProofSystem/Sumcheck/Relative/BindingOrder.lean`.

## Replacement text for section 6.3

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
- `oracleSummandRev_sumcheck_soundness (n)`: error `n * deg / |R|`;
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
final point. `List.ofFn_comp_rev` (`List.ofFn (r ∘ Fin.rev) = (List.ofFn r).reverse`) converts
between the two ways of writing a reversed point. It lives in `BindingOrder.lean` for now. It
belongs in `ArkLib/ToMathlib/List/Basic.lean`, which PR 4 does not own (section 11).

**Tests.** Over `ZMod 7` and `{0, 1}`, on `f = 1 + 2x₀ + 3x₁ + x₀x₁` with challenges `3` and `5`:
the reversed loop sends the messages `4` and `3 + 5X`, accepts `1` with the final claim
`f(5, 3) = 0`, and rejects `2`. The forward loop's final claim is `f(3, 5) = 2`. The checked reversed loop
(`checkedSumcheck` with `FinalEval.oracleSummandRev`) accepts `1` and rejects `2`. On the honest
transcript of `f`, the constant `1` passes both round checks for the claim `1`. The loop's verifier
accepts it with the false final claim `0`, and the checked verifier rejects it. This case therefore
fails if the final check is skipped. A query to the final oracle of the reversed loop makes one
query to `f`, at `(5, 3)`. The checked loop over `recordChallengesRev` with
`FinalEval.recordChallengesRev`, from the list `[6]`, accepts `1` and rejects `2`. From the empty
list, `recordChallenges` records `[3, 5]` and `recordChallengesRev` records `[5, 3]` over both
summands, and from `[6]` they record `[6, 3, 5]` and `[5, 3, 6]`. `example`s instantiate all four
rows of the table, `eval_sumcheck_poly`, the language theorem and the soundness corollary.

## Status for the PR 4 row of section 9

| # | PR | Content | Consumer |
|---|---|---|---|
| 4 | Binding order | `oracleSummandRev` with `reverseVars`, `partialEvalLast`, `fixLastVar`, its `FinalEval`, `language_oracleSummandRev` and the four security corollaries; `recordChallengesRev` with its `FinalEval`; `eval_poly_fixStmts_fixOracles` for every summand; fix and read-back theorems for both records and both orders (section 6.3). **Status:** implemented on `feat/sumcheck-binding-order`. A `Summand.rename` that keeps the statement and oracle families of `S` cannot be built from its fields (section 6.3). A general binding order for the input oracle is open (section 11) | The first-to-last and last-to-first point conventions of Jolt, Binius64, leanVM and WHIR. Jolt's window reversal, a mixed order, is prospective until the open item of section 11 checks it |

## Open items for section 11

- **A general binding order for the input oracle.** `oracleSummandAt pos`, with
  `pos : (k : ℕ) → Fin (k + 1)` the variable that the round with `k + 1` variables left binds,
  would cover every order: `pos k = 0` is `oracleSummand` and `pos k = Fin.last k` is
  `oracleSummandRev`. Its summand renames `f` along the permutation that the positions define,
  and its `poly_fix` needs a CompPoly lemma that `partialEvalFirst` commutes with that renaming.
  PR 4 does not add it. A mixed order cannot run as two loops instead, because the loop always
  ends at level `0` (section 6.6). The survey names a "window reversal" in Jolt. The survey did
  not record which variables each of Jolt's, Binius64's, leanVM's and WHIR's sum-checks binds
  first, and this PR did not check it (section 11, item 6). The first consumer that needs an order
  other than first-to-last or last-to-first should add `oracleSummandAt`.
- **The home of `List.ofFn_comp_rev`.** The lemma needs only lists and `Fin`, and it belongs in
  `ArkLib/ToMathlib/List/Basic.lean` with the same name and orientation. PR 4 does not own that
  file, and the lemma stays in `BindingOrder.lean` until the maintainer moves it.
