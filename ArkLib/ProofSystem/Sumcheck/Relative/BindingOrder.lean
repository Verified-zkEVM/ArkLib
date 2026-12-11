/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import ArkLib.ProofSystem.Sumcheck.Relative.FinalEval
public import ArkLib.ProofSystem.Sumcheck.Relative.Loop
public import CompPoly.Multivariate.Rename

/-!
# Binding order and point order of relative Sum-check

Each round of the loop `Sumcheck.Relative.Summand.sumcheck` fixes the first variable of the
summand. Over `oracleSummand`, the summand is the oracle polynomial `f` itself, and the rounds bind
the variables of `f` from the first to the last: after the challenges `r₁, …, r_n`, in draw order,
the final oracle holds `f(r₁, …, r_n)`. Production systems also bind the variables from the last
to the first, and they write the final point in either order. This file provides both choices.

* **Binding order.** `oracleSummandRev R deg` presents the oracle polynomial `f` with its variables
  reversed (`reverseVars`), so that the first round binds the last variable of `f`. Fixing the
  first variable of the summand fixes the last variable of `f` (`fixLastVar`). After the
  challenges `r₁, …, r_n`, the final oracle holds `f(r_n, …, r₁)`
  (`eval_sumcheck_oracleSummandRev_data`).
* **Point order.** `S.recordChallenges` appends each challenge to a list in the statement, and
  `S.recordChallengesRev` prepends it. From the empty list, the first lists the challenges in draw
  order and the second in the reverse order (`eval_sumcheck_recordChallenges_point`,
  `eval_sumcheck_recordChallengesRev_point`).

The sum of a polynomial over the grid `D ∘ y`, for every `y : Fin k → Fin d`, does not depend on
the order of the variables. The claims about `oracleSummandRev R deg` are therefore exactly the
claims about `oracleSummand R deg` (`language_oracleSummandRev`), and the loop over the reversed
summand has the completeness and soundness of plain Sum-check with the same error, stated on the
language of `oracleSummand R deg`. Recording the challenges does not change the summand or the
oracles, and costs no error either.

For the two summands and the two records, the final oracle answers `f` at a point `p`, and the
list in the final statement is `p` itself or `p` reversed. With `r` the challenges in draw order
and `rev` the reversal of `Fin n`:

| Summand | Record | Final oracle | Recorded list |
|---|---|---|---|
| `oracleSummand` | `recordChallenges` | `f(r)` | `r`, the point of `f` |
| `oracleSummand` | `recordChallengesRev` | `f(r)` | `r` reversed |
| `oracleSummandRev` | `recordChallenges` | `f(r ∘ rev)` | `r ∘ rev` reversed |
| `oracleSummandRev` | `recordChallengesRev` | `f(r ∘ rev)` | `r ∘ rev`, the point of `f` |

## Main definitions

* `Sumcheck.Relative.reverseVars`: a polynomial in `Input R deg k` with its variables in reverse
  order.
* `Sumcheck.Relative.partialEvalLast`, `Sumcheck.Relative.fixLastVar`: the polynomial with its last
  variable fixed, and the virtual oracle that answers its queries by one query to the polynomial.
* `Sumcheck.Relative.oracleSummandRev`: plain Sum-check that binds the last variable first.
* `Sumcheck.Relative.Summand.recordChallengesRev`: the summand `S` with the challenges drawn so far
  prepended to a list in the statement.
* `Sumcheck.Relative.Summand.FinalEval.oracleSummandRev`,
  `Sumcheck.Relative.Summand.FinalEval.recordChallengesRev`: their final-check programs.

## Main results

* `Sumcheck.Relative.language_oracleSummandRev`: the claims about `oracleSummandRev R deg` are the
  claims about `oracleSummand R deg`.
* `Sumcheck.Relative.oracleSummandRev_sumcheck_completeness`,
  `oracleSummandRev_sumcheck_rbrSoundness`, `oracleSummandRev_sumcheck_soundness`,
  `oracleSummandRev_sumcheck_rbrKnowledgeSoundness`: the loop over the reversed summand is
  complete and sound for the language of plain Sum-check, with error `n * deg / |R|`.
* `Sumcheck.Relative.Summand.fixStmts_recordChallenges`,
  `Sumcheck.Relative.Summand.fixStmts_recordChallengesRev`: after `k` fixes, the list of the
  statement has the challenges appended in draw order, or prepended in reverse order.
* `Sumcheck.Relative.Summand.eval_sumcheck_poly`: for every summand, the constant summand of the
  loop's output is the input summand at the challenges in draw order.
* `Sumcheck.Relative.eval_sumcheck_oracleSummand_data`,
  `Sumcheck.Relative.eval_sumcheck_oracleSummandRev_data`: the final oracle holds `f(r)`, or
  `f(r ∘ rev)`.
* `Sumcheck.Relative.eval_sumcheck_oracleSummand_recordChallenges` and its three companions: the
  four rows of the table above.
* `List.ofFn_comp_rev`: `List.ofFn (r ∘ Fin.rev)` is `List.ofFn r` reversed. It converts between
  the two ways of writing a reversed point.

## Implementation notes

* **No general renaming of a summand.** A `Summand` fixes only its first variable
  (`Summand.fixStmt`, `Summand.fixOracle`). Presenting the variables of an arbitrary summand in
  another order, with its own statement and oracle families, would need a fix of another variable,
  which the structure does not provide. For example, a summand whose polynomial is `X₀` with two
  variables left and a constant with one can fix its first variable, but fixing its last variable
  leaves `X₀`, which its family with one variable left cannot present. A renaming with richer
  statement or oracle families is not excluded. The reversal here is a summand of its own, over the
  input oracle, whose fix of the last variable is a virtual oracle with one query (`fixLastVar`).
* **Computable reversal.** `reverseVars` is CompPoly's `CMvPolynomial.rename` along `Fin.rev`, and
  `partialEvalLast` reverses, fixes the first variable and reverses back. The proofs move to
  Mathlib's `MvPolynomial.rename` through `CPoly.fromCMvPolynomial_rename`.
-/

@[expose] public section

namespace Sumcheck.Relative

open scoped ENNReal NNReal
open CPoly Interactive Interaction OracleComp

/-- **Reversing the list of a tuple.** `List.ofFn (r ∘ Fin.rev)` is `List.ofFn r` reversed. -/
theorem _root_.List.ofFn_comp_rev {α : Type*} {n : ℕ} (r : Fin n → α) :
    List.ofFn (r ∘ Fin.rev) = (List.ofFn r).reverse :=
  List.ext_getElem (by simp) fun i h₁ h₂ => by
    simp only [List.getElem_ofFn, Function.comp_apply, List.getElem_reverse, Fin.rev]
    congr 2
    simp only [List.length_ofFn] at h₁ h₂ ⊢
    omega

/-! ### Reversing the variables of a polynomial -/

section Reverse

variable {R : Type} [CommSemiring R] [DecidableEq R] {deg : ℕ}

/-- **The polynomial `f` with its variables in reverse order**: `CMvPolynomial.rename Fin.rev f`,
the polynomial `x ↦ f(x ∘ Fin.rev)` (`eval_reverseVars`). Renaming along a bijection keeps the
degree in each variable, and the result stays in `Input R deg k`. -/
def reverseVars {k : ℕ} (f : Input R deg k) : Input R deg k :=
  ⟨CMvPolynomial.rename Fin.rev f.val, fun j => by
    have h := MvPolynomial.degreeOf_rename_of_injective (p := CPoly.fromCMvPolynomial f.val)
      Fin.rev_injective (Fin.rev j)
    rw [Fin.rev_rev] at h
    rw [congrFun (degreeOf_equiv (S := R) (p := CMvPolynomial.rename Fin.rev f.val)) j,
      fromCMvPolynomial_rename, h, ← congrFun (degreeOf_equiv (S := R) (p := f.val)) (Fin.rev j)]
    exact f.property _⟩

/-- The reversed polynomial at `x` is `f` at `x ∘ Fin.rev`. -/
theorem eval_reverseVars {k : ℕ} (f : Input R deg k) (x : Fin k → R) :
    (reverseVars f).val.eval x = f.val.eval (x ∘ Fin.rev) := by
  change (CMvPolynomial.rename Fin.rev f.val).eval x = _
  rw [CPoly.eval_equiv, CPoly.eval_equiv, fromCMvPolynomial_rename, MvPolynomial.eval_rename]

/-- Reversing the variables twice gives the polynomial back. -/
@[simp]
theorem reverseVars_reverseVars {k : ℕ} (f : Input R deg k) : reverseVars (reverseVars f) = f :=
  Subtype.ext <| (rename_rename Fin.rev Fin.rev f.val).trans <| by
    rw [Fin.rev_involutive.comp_self, rename_id]

/-- **The polynomial `f` with its last variable fixed to `r`**: reverse the variables, fix the
first one to `r` (`fixFirstVar`) and reverse back. It is the polynomial `x ↦ f(x, r)`, that is,
`f` at `Fin.snoc x r` (`eval_partialEvalLast`). -/
def partialEvalLast {k : ℕ} (r : R) (f : Input R deg (k + 1)) : Input R deg k :=
  reverseVars ((fixFirstVar r).f (reverseVars f))

/-- `partialEvalLast r f` at `x` is `f` at `Fin.snoc x r`. -/
theorem eval_partialEvalLast {k : ℕ} (r : R) (f : Input R deg (k + 1)) (x : Fin k → R) :
    (partialEvalLast r f).val.eval x = f.val.eval (Fin.snoc x r) := by
  rw [partialEvalLast, eval_reverseVars]
  change (CMvPolynomial.partialEvalFirst r (reverseVars f).val).eval (x ∘ Fin.rev) = _
  rw [CMvPolynomial.partialEvalFirst_eval, eval_reverseVars, Fin.cons_comp_rev,
    Function.comp_assoc, Fin.rev_involutive.comp_self, Function.comp_id]

/-- **The virtual oracle `f(·, r)`.** It turns the input oracle with `k + 1` variables into the
input oracle with `k` variables by fixing the last variable to `r`. Its data is
`partialEvalLast r f`, and it answers a query `x` with the single query `Fin.snoc x r` to `f`. It
is the `fixOracle` of `oracleSummandRev`, as `fixFirstVar` is that of `oracleSummand`. -/
def fixLastVar {k : ℕ} (r : R) : OracleMap (input R deg (k + 1)) (input R deg k) where
  f := partialEvalLast r
  impl.toFun x := liftM ((input R deg (k + 1)).spec.query (Fin.snoc x r))
  law f x := (eval_partialEvalLast r f x).symm

end Reverse

/-! ### The summand that binds the last variable first -/

section OracleSummandRev

variable (R : Type) [CommSemiring R] [DecidableEq R] (deg : ℕ)

/-- **Plain Sum-check that binds the last variable first.** As in `oracleSummand`, the oracle with
`k` variables left is the input oracle `input R deg k` and the statement is empty. The summand of
the oracle data `f` is `f` with its variables reversed (`reverseVars`), and fixing the first
variable of the summand to `r` fixes the last variable of `f` (`fixLastVar r`). The first round
therefore binds the last variable of `f`, and after the challenges `r₁, …, r_n` in draw order the
final oracle holds `f(r_n, …, r₁)` (`eval_sumcheck_oracleSummandRev_data`). A claim `((t, ()), f)`
holds exactly when it holds for `oracleSummand` (`language_oracleSummandRev`). -/
def oracleSummandRev : Summand R deg where
  Stmt _ := Unit
  Oracle := input R deg
  poly _ f := reverseVars f
  fixStmt _ _ := ()
  fixOracle r := fixLastVar r
  poly_fix r _ f := by
    change (reverseVars (reverseVars ((fixFirstVar r).f (reverseVars f)))).val = _
    rw [reverseVars_reverseVars]
    rfl

variable {R deg} {d : ℕ} (D : Fin d → R)

/-- **The claims about the reversed summand are those of plain Sum-check.** A claim
`((t, ()), f)` with `k` variables left holds for `oracleSummandRev R deg` exactly when it holds for
`oracleSummand R deg`, that is, when `f` sums to `t` over the grid `D`: the map `y ↦ y ∘ Fin.rev`
permutes the points of the grid. -/
theorem language_oracleSummandRev (k : ℕ) :
    (oracleSummandRev R deg).language D k = (oracleSummand R deg).language D k := by
  ext ⟨⟨t, u⟩, f⟩
  refine Iff.of_eq (congrArg (· = t) ?_)
  let e : (Fin k → Fin d) ≃ (Fin k → Fin d) :=
    Function.Involutive.toPerm (fun y => y ∘ Fin.rev) fun y =>
      funext fun i => congrArg y (Fin.rev_rev i)
  exact Fintype.sum_equiv e _ _ fun y => eval_reverseVars f (D ∘ y)

/-- **Completeness of the reversed loop on the true claims**, with error `0` for every challenge
oracle: from a claim with `n` variables left in the language of plain Sum-check, the verifier of
`(oracleSummandRev R deg).sumcheck D n` accepts and the final claim is in the language of plain
Sum-check with no variables left. It is `sumcheck_completeness_top` with
`language_oracleSummandRev`. -/
theorem oracleSummandRev_sumcheck_completeness [Nontrivial R] (n : ℕ)
    (oracle : StatefulOracle unifSpec (challengeSpec oracleRoles (sumcheckProtocol R deg n))) :
    (Choreo.oracleReduction ((oracleSummandRev R deg).sumcheck D n)).completeness oracle
      {q | q.1 ∈ (oracleSummand R deg).language D n}
      {q | q.1 ∈ (oracleSummand R deg).language D 0} 0 := by
  have h := (oracleSummandRev R deg).sumcheck_completeness_top D n oracle
  rwa [language_oracleSummandRev, language_oracleSummandRev] at h

end OracleSummandRev

section OracleSummandRevSoundness

variable {R : Type} [CommSemiring R] [DecidableEq R] [IsDomain R] [Fintype R] [SampleableType R]
  {deg : ℕ} {d : ℕ} (D : Fin d → R)

/-- **Round-by-round soundness of the reversed loop**, for the language of plain Sum-check, with
the error `sumcheckRbrError` of the plain loop, at most `deg / |R|` at every challenge, when `R` is
a finite commutative semiring satisfying `IsDomain R` and the challenges are uniform. It is
`sumcheck_rbrSoundness` with `language_oracleSummandRev`. -/
theorem oracleSummandRev_sumcheck_rbrSoundness (n : ℕ) :
    (Choreo.oracleVerifier ((oracleSummandRev R deg).sumcheck D n)).rbrSoundness
      ((oracleSummand R deg).language D n) ((oracleSummand R deg).language D 0)
      ⟨Choreo.uniformDraw (sumcheckProtocol R deg n)⟩ (sumcheckRbrError R deg n) := by
  have h := (oracleSummandRev R deg).sumcheck_rbrSoundness D n
  rwa [language_oracleSummandRev, language_oracleSummandRev] at h

/-- **Soundness of the reversed loop**, for the language of plain Sum-check, with error
`n * deg / |R|`, when `R` is a finite commutative semiring satisfying `IsDomain R` and the
challenges are uniform: binding the last variable first costs no error. It is
`sumcheck_soundness` with `language_oracleSummandRev`. -/
theorem oracleSummandRev_sumcheck_soundness (n : ℕ) :
    (Choreo.oracleVerifier ((oracleSummandRev R deg).sumcheck D n)).soundness
      (.ofStateless ⟨Choreo.uniformDraw (sumcheckProtocol R deg n)⟩)
      ((oracleSummand R deg).language D n) ((oracleSummand R deg).language D 0)
      ((n : ℝ≥0∞) * (((deg : ℝ≥0) / Fintype.card R : ℝ≥0) : ℝ≥0∞)) := by
  have h := (oracleSummandRev R deg).sumcheck_soundness D n
  rwa [language_oracleSummandRev, language_oracleSummandRev] at h

/-- **Round-by-round knowledge soundness of the reversed loop**, with witness `Unit`, for the
language of plain Sum-check and the errors of `oracleSummandRev_sumcheck_rbrSoundness`. It is
`sumcheck_rbrKnowledgeSoundness` with `language_oracleSummandRev`. -/
theorem oracleSummandRev_sumcheck_rbrKnowledgeSoundness (n : ℕ) :
    (Choreo.oracleVerifier ((oracleSummandRev R deg).sumcheck D n)).rbrKnowledgeSoundnessOfNodes
      (fun c (_ : Unit) => c ∈ (oracleSummand R deg).language D n)
      (fun _ _ out (_ : Unit) => out ∈ (oracleSummand R deg).language D 0)
      ⟨Choreo.uniformDraw (sumcheckProtocol R deg n)⟩ (sumcheckRbrError R deg n) := by
  have h := (oracleSummandRev R deg).sumcheck_rbrKnowledgeSoundness D n
  rwa [language_oracleSummandRev, language_oracleSummandRev] at h

end OracleSummandRevSoundness

/-! ### Recording the challenges in either order -/

namespace Summand

variable {R : Type} [CommSemiring R] [DecidableEq R] {deg : ℕ} (S : Summand R deg)

/-- **Record the challenges in the statement, the latest first.** The statement of
`S.recordChallengesRev` is a statement of `S` together with a list, and fixing the first variable
to `r` puts `r` at the front of the list. The summand and the oracles are those of `S`. Starting
from the empty list, the final claim of the `k`-round loop `sumcheck` lists the challenges
`r_k, …, r₁`, the reverse of the order in which they were drawn (`fixStmts_recordChallengesRev`).
`S.recordChallenges` appends instead and lists them in draw order. -/
def recordChallengesRev : Summand R deg where
  Stmt k := S.Stmt k × List R
  Oracle := S.Oracle
  poly x o := S.poly x.1 o
  fixStmt r x := (S.fixStmt r x.1, r :: x.2)
  fixOracle := S.fixOracle
  poly_fix r x o := S.poly_fix r x.1 o

variable {d : ℕ} (D : Fin d → R)

/-- A claim about `S.recordChallenges` holds exactly when the claim about `S`, without the list,
holds: the record does not enter the summand. -/
theorem mem_recordChallenges_language {k : ℕ} (t : R) (x : S.Stmt k) (l : List R)
    (o : (S.Oracle k).Data) :
    ((t, (x, l)), o) ∈ S.recordChallenges.language D k ↔ ((t, x), o) ∈ S.language D k :=
  Iff.rfl

/-- A claim about `S.recordChallengesRev` holds exactly when the claim about `S`, without the list,
holds: the record does not enter the summand. -/
theorem mem_recordChallengesRev_language {k : ℕ} (t : R) (x : S.Stmt k) (l : List R)
    (o : (S.Oracle k).Data) :
    ((t, (x, l)), o) ∈ S.recordChallengesRev.language D k ↔ ((t, x), o) ∈ S.language D k :=
  Iff.rfl

/-- **The statement of `S.recordChallenges` after every variable is fixed**, to `r 0`, …,
`r (k - 1)` in this order: the statement of `S` after the same fixes, and the list `l` followed by
the challenges in draw order. -/
theorem fixStmts_recordChallenges {k : ℕ} (r : Fin k → R) (x : S.Stmt k) (l : List R) :
    S.recordChallenges.fixStmts r (x, l) = (S.fixStmts r x, l ++ List.ofFn r) := by
  induction k generalizing l with
  | zero => exact congrArg (S.fixStmts r x, ·) (List.append_nil l).symm
  | succ k ih =>
    refine (ih (Fin.tail r) (S.fixStmt (r 0) x) (l ++ [r 0])).trans ?_
    rw [List.ofFn_succ, List.append_assoc]
    rfl

/-- **The statement of `S.recordChallengesRev` after every variable is fixed**, to `r 0`, …,
`r (k - 1)` in this order: the statement of `S` after the same fixes, and the challenges in the
reverse of draw order followed by the list `l`. -/
theorem fixStmts_recordChallengesRev {k : ℕ} (r : Fin k → R) (x : S.Stmt k) (l : List R) :
    S.recordChallengesRev.fixStmts r (x, l) = (S.fixStmts r x, (List.ofFn r).reverse ++ l) := by
  induction k generalizing l with
  | zero => rfl
  | succ k ih =>
    refine (ih (Fin.tail r) (S.fixStmt (r 0) x) (r 0 :: l)).trans ?_
    rw [List.ofFn_succ, List.reverse_cons, List.append_assoc]
    rfl

/-- Fixing every variable of the oracles of `S.recordChallenges` fixes them in the oracles of `S`:
the record has the oracles and the `fixOracle` of `S`. -/
@[simp]
theorem fixOracles_recordChallenges {k : ℕ} (r : Fin k → R) :
    S.recordChallenges.fixOracles r = S.fixOracles r := by
  induction k with
  | zero => rfl
  | succ k ih =>
    exact congrArg (fun m => OracleMap.comp m (S.fixOracle (r 0))) (ih (Fin.tail r))

/-- Fixing every variable of the oracles of `S.recordChallengesRev` fixes them in the oracles of
`S`: the record has the oracles and the `fixOracle` of `S`. -/
@[simp]
theorem fixOracles_recordChallengesRev {k : ℕ} (r : Fin k → R) :
    S.recordChallengesRev.fixOracles r = S.fixOracles r := by
  induction k with
  | zero => rfl
  | succ k ih =>
    exact congrArg (fun m => OracleMap.comp m (S.fixOracle (r 0))) (ih (Fin.tail r))

variable {S} in
/-- **The program of `S.recordChallengesRev`.** The summand and the oracles are those of `S`, and
the program is that of `S` on the part of the statement about `S`. -/
def FinalEval.recordChallengesRev (E : S.FinalEval) : S.recordChallengesRev.FinalEval where
  eval x := E.eval x.1
  eval_eq x o := E.eval_eq x.1 o

/-! ### The recorded point at the end of the loop -/

section Loop

variable [Nontrivial R]

/-- **The final summand of the loop is the input summand at the challenges.** On every transcript
`tr`, also a rejected one, the loop from the claim `c` with oracle data `o` outputs a statement and
oracle data whose constant summand is `S.poly c.2 o` at `r = sumcheckChallenges R deg n tr`, the
challenges in draw order. It combines `eval_sumcheck_stmt`, `eval_sumcheck_data` and
`eval_poly_fixStmts_fixOracles`. -/
theorem eval_sumcheck_poly (n : ℕ) (W : Type) (c : R × S.Stmt n) (o : (S.Oracle n).Data)
    (tr : OracleTranscript (sumcheckProtocol R deg n)) :
    (S.poly ((S.sumcheck D n W c).eval o tr).2.1.2 ((S.sumcheck D n W c).eval o tr).2.2).val.eval
        Fin.elim0 = (S.poly c.2 o).val.eval (sumcheckChallenges R deg n tr) := by
  rw [eval_sumcheck_stmt, eval_sumcheck_data]
  exact S.eval_poly_fixStmts_fixOracles _ c.2 o

/-- **The recorded point of the loop over `S.recordChallenges`.** On every transcript `tr`, also a
rejected one, the list in the output statement from `(t, (x, l))` is `l` followed by the challenges
`sumcheckChallenges R deg n tr` in draw order. -/
theorem eval_sumcheck_recordChallenges_point (n : ℕ) (W : Type) (t : R) (x : S.Stmt n)
    (l : List R) (o : (S.Oracle n).Data) (tr : OracleTranscript (sumcheckProtocol R deg n)) :
    ((S.recordChallenges.sumcheck D n W (t, (x, l))).eval o tr).2.1.2.2 =
      l ++ List.ofFn (sumcheckChallenges R deg n tr) :=
  (congrArg Prod.snd (S.recordChallenges.eval_sumcheck_stmt D n W (t, (x, l)) o tr)).trans
    (congrArg Prod.snd (S.fixStmts_recordChallenges _ x l))

/-- **The recorded point of the loop over `S.recordChallengesRev`.** On every transcript `tr`, also
a rejected one, the list in the output statement from `(t, (x, l))` is the challenges
`sumcheckChallenges R deg n tr` in the reverse of draw order, followed by `l`. -/
theorem eval_sumcheck_recordChallengesRev_point (n : ℕ) (W : Type) (t : R) (x : S.Stmt n)
    (l : List R) (o : (S.Oracle n).Data) (tr : OracleTranscript (sumcheckProtocol R deg n)) :
    ((S.recordChallengesRev.sumcheck D n W (t, (x, l))).eval o tr).2.1.2.2 =
      (List.ofFn (sumcheckChallenges R deg n tr)).reverse ++ l :=
  (congrArg Prod.snd (S.recordChallengesRev.eval_sumcheck_stmt D n W (t, (x, l)) o tr)).trans
    (congrArg Prod.snd (S.fixStmts_recordChallengesRev _ x l))

/-- **The recorded point of an accepted run over `S.recordChallenges`.** If the verifier accepts
the claim `(t, (x, l))` on the transcript `tr` and outputs `out`, then the list of `out` is `l`
followed by the challenges in draw order. -/
theorem point_of_verifyWith_eq_some_recordChallenges {n : ℕ} {W : Type} {t : R} {x : S.Stmt n}
    {l : List R} {o : (S.Oracle n).Data} {tr : OracleTranscript (sumcheckProtocol R deg n)}
    {out : R × S.recordChallenges.Stmt 0}
    (h : (Choreo.oracleVerifier (S.recordChallenges.sumcheck D n W)).verifyWith (t, (x, l))
      (toView (sumcheckProtocol R deg n) tr) (o, viewMessages (sumcheckProtocol R deg n) tr) =
        some out) :
    out.2.2 = l ++ List.ofFn (sumcheckChallenges R deg n tr) := by
  rw [S.recordChallenges.output_sumcheck_eq_of_verifyWith_eq_some D h]
  exact congrArg Prod.snd (S.fixStmts_recordChallenges _ x l)

/-- **The recorded point of an accepted run over `S.recordChallengesRev`.** If the verifier
accepts the claim `(t, (x, l))` on the transcript `tr` and outputs `out`, then the list of `out` is
the challenges in the reverse of draw order, followed by `l`. -/
theorem point_of_verifyWith_eq_some_recordChallengesRev {n : ℕ} {W : Type} {t : R}
    {x : S.Stmt n} {l : List R} {o : (S.Oracle n).Data}
    {tr : OracleTranscript (sumcheckProtocol R deg n)} {out : R × S.recordChallengesRev.Stmt 0}
    (h : (Choreo.oracleVerifier (S.recordChallengesRev.sumcheck D n W)).verifyWith (t, (x, l))
      (toView (sumcheckProtocol R deg n) tr) (o, viewMessages (sumcheckProtocol R deg n) tr) =
        some out) :
    out.2.2 = (List.ofFn (sumcheckChallenges R deg n tr)).reverse ++ l := by
  rw [S.recordChallengesRev.output_sumcheck_eq_of_verifyWith_eq_some D h]
  exact congrArg Prod.snd (S.fixStmts_recordChallengesRev _ x l)

end Loop

end Summand

/-! ### The final point of the input polynomial -/

section FinalPoint

variable {R : Type} [CommSemiring R] [DecidableEq R] [Nontrivial R] {deg : ℕ}

/-- **The program of the reversed summand.** With no variables left, reversing the variables does
not change the constant, and the program is that of plain Sum-check: one query to the oracle, at
the empty point. -/
def Summand.FinalEval.oracleSummandRev (deg : ℕ) : (oracleSummandRev R deg).FinalEval where
  eval x := (Summand.FinalEval.oracleSummand (R := R) deg).eval x
  eval_eq x f := ((Summand.FinalEval.oracleSummand (R := R) deg).eval_eq x f).trans <|
    Prod.ext rfl <| by
      change f.val.eval Fin.elim0 = (reverseVars f).val.eval Fin.elim0
      exact (congrArg (fun x => CMvPolynomial.eval x f.val)
        (Subsingleton.elim (α := Fin 0 → R) _ _)).trans (eval_reverseVars f Fin.elim0).symm

omit [Nontrivial R] in
/-- **Plain Sum-check binds the variables in draw order.** After every variable of the input
oracle is fixed to `r 0`, …, `r (k - 1)` in this order, the final oracle holds the constant
`f(r)`. -/
theorem eval_fixOracles_oracleSummand {k : ℕ} (r : Fin k → R) (f : Input R deg k) :
    (((oracleSummand R deg).fixOracles r).f f).val.eval Fin.elim0 = f.val.eval r :=
  (oracleSummand R deg).eval_poly_fixStmts_fixOracles r () f

omit [Nontrivial R] in
/-- **The reversed summand binds the variables in reverse order.** After every variable of the
reversed summand is fixed to `r 0`, …, `r (k - 1)` in this order, the final oracle holds the
constant `f(r ∘ Fin.rev)`: the first challenge `r 0` is the last coordinate of the point of `f`. -/
theorem eval_fixOracles_oracleSummandRev {k : ℕ} (r : Fin k → R) (f : Input R deg k) :
    (((oracleSummandRev R deg).fixOracles r).f f).val.eval Fin.elim0 =
      f.val.eval (r ∘ Fin.rev) :=
  ((eval_reverseVars (((oracleSummandRev R deg).fixOracles r).f f) Fin.elim0).trans
      (congrArg (CMvPolynomial.eval · _) (Subsingleton.elim (α := Fin 0 → R) _ _))).symm.trans <|
    ((oracleSummandRev R deg).eval_poly_fixStmts_fixOracles r () f).trans (eval_reverseVars f r)

variable {d : ℕ} (D : Fin d → R)

/-- **The final oracle of plain Sum-check.** On every transcript `tr`, also a rejected one, the
loop over `oracleSummand R deg` sends the input polynomial `f` to the constant `f(r)`, where
`r = sumcheckChallenges R deg n tr` lists the challenges in draw order. -/
theorem eval_sumcheck_oracleSummand_data (n : ℕ) (W : Type) (c : R × Unit) (f : Input R deg n)
    (tr : OracleTranscript (sumcheckProtocol R deg n)) :
    (((oracleSummand R deg).sumcheck D n W c).eval f tr).2.2.val.eval Fin.elim0 =
      f.val.eval (sumcheckChallenges R deg n tr) :=
  (congrArg (fun o : Input R deg 0 => o.val.eval Fin.elim0)
    ((oracleSummand R deg).eval_sumcheck_data D n W c f tr)).trans
    (eval_fixOracles_oracleSummand _ f)

/-- **The final oracle of the reversed loop.** On every transcript `tr`, also a rejected one, the
loop over `oracleSummandRev R deg` sends the input polynomial `f` to the constant `f(r ∘ Fin.rev)`,
where `r = sumcheckChallenges R deg n tr` lists the challenges in draw order: the point of `f` is
the challenges latest first. -/
theorem eval_sumcheck_oracleSummandRev_data (n : ℕ) (W : Type) (c : R × Unit)
    (f : Input R deg n) (tr : OracleTranscript (sumcheckProtocol R deg n)) :
    (((oracleSummandRev R deg).sumcheck D n W c).eval f tr).2.2.val.eval Fin.elim0 =
      f.val.eval (sumcheckChallenges R deg n tr ∘ Fin.rev) :=
  (congrArg (fun o : Input R deg 0 => o.val.eval Fin.elim0)
    ((oracleSummandRev R deg).eval_sumcheck_data D n W c f tr)).trans
    (eval_fixOracles_oracleSummandRev _ f)

/-- **Forward binding, point recorded in draw order.** On every transcript `tr`, the loop over
`(oracleSummand R deg).recordChallenges` from `(t, ((), []))` ends with the final oracle `f(p)`
and the recorded list `p`, where `p = sumcheckChallenges R deg n tr`: the recorded list is the
point of `f`, in the order of its variables. -/
theorem eval_sumcheck_oracleSummand_recordChallenges (n : ℕ) (W : Type) (t : R)
    (f : Input R deg n) (tr : OracleTranscript (sumcheckProtocol R deg n)) :
    (((oracleSummand R deg).recordChallenges.sumcheck D n W (t, ((), []))).eval f tr).2.2.val.eval
        Fin.elim0 = f.val.eval (sumcheckChallenges R deg n tr) ∧
      (((oracleSummand R deg).recordChallenges.sumcheck D n W (t, ((), []))).eval f tr).2.1.2.2 =
        List.ofFn (sumcheckChallenges R deg n tr) :=
  ⟨(congrArg (fun o : Input R deg 0 => o.val.eval Fin.elim0)
      ((oracleSummand R deg).recordChallenges.eval_sumcheck_data D n W (t, ((), [])) f
        tr)).trans <|
    (congrArg (fun m => (OracleMap.f m f : Input R deg 0).val.eval Fin.elim0)
      ((oracleSummand R deg).fixOracles_recordChallenges _)).trans
      (eval_fixOracles_oracleSummand _ f),
    ((oracleSummand R deg).eval_sumcheck_recordChallenges_point D n W t () [] f tr).trans
      (List.nil_append _)⟩

/-- **Forward binding, point recorded in reverse order.** On every transcript `tr`, the loop over
`(oracleSummand R deg).recordChallengesRev` from `(t, ((), []))` ends with the final oracle `f(p)`
and the recorded list `p` reversed, where `p = sumcheckChallenges R deg n tr`: the recorded list
is the point of `f` from its last variable to its first. -/
theorem eval_sumcheck_oracleSummand_recordChallengesRev (n : ℕ) (W : Type) (t : R)
    (f : Input R deg n) (tr : OracleTranscript (sumcheckProtocol R deg n)) :
    (((oracleSummand R deg).recordChallengesRev.sumcheck D n W (t, ((), []))).eval f
        tr).2.2.val.eval Fin.elim0 = f.val.eval (sumcheckChallenges R deg n tr) ∧
      (((oracleSummand R deg).recordChallengesRev.sumcheck D n W (t, ((), []))).eval f
        tr).2.1.2.2 = (List.ofFn (sumcheckChallenges R deg n tr)).reverse :=
  ⟨(congrArg (fun o : Input R deg 0 => o.val.eval Fin.elim0)
      ((oracleSummand R deg).recordChallengesRev.eval_sumcheck_data D n W (t, ((), [])) f
        tr)).trans <|
    (congrArg (fun m => (OracleMap.f m f : Input R deg 0).val.eval Fin.elim0)
      ((oracleSummand R deg).fixOracles_recordChallengesRev _)).trans
      (eval_fixOracles_oracleSummand _ f),
    ((oracleSummand R deg).eval_sumcheck_recordChallengesRev_point D n W t () [] f tr).trans
      (List.append_nil _)⟩

/-- **Reverse binding, point recorded in draw order.** On every transcript `tr`, the loop over
`(oracleSummandRev R deg).recordChallenges` from `(t, ((), []))` ends with the final oracle
`f(p)` and the recorded list `p` reversed, where `p = sumcheckChallenges R deg n tr ∘ Fin.rev`:
the recorded list is the point of `f` from its last variable to its first. -/
theorem eval_sumcheck_oracleSummandRev_recordChallenges (n : ℕ) (W : Type) (t : R)
    (f : Input R deg n) (tr : OracleTranscript (sumcheckProtocol R deg n)) :
    (((oracleSummandRev R deg).recordChallenges.sumcheck D n W (t, ((), []))).eval f
        tr).2.2.val.eval Fin.elim0 = f.val.eval (sumcheckChallenges R deg n tr ∘ Fin.rev) ∧
      (((oracleSummandRev R deg).recordChallenges.sumcheck D n W (t, ((), []))).eval f
        tr).2.1.2.2 = (List.ofFn (sumcheckChallenges R deg n tr ∘ Fin.rev)).reverse :=
  ⟨(congrArg (fun o : Input R deg 0 => o.val.eval Fin.elim0)
      ((oracleSummandRev R deg).recordChallenges.eval_sumcheck_data D n W (t, ((), [])) f
        tr)).trans <|
    (congrArg (fun m => (OracleMap.f m f : Input R deg 0).val.eval Fin.elim0)
      ((oracleSummandRev R deg).fixOracles_recordChallenges _)).trans
      (eval_fixOracles_oracleSummandRev _ f),
    ((oracleSummandRev R deg).eval_sumcheck_recordChallenges_point D n W t () [] f tr).trans
      (by rw [List.nil_append, List.ofFn_comp_rev, List.reverse_reverse])⟩

/-- **Reverse binding, point recorded in reverse order.** On every transcript `tr`, the loop over
`(oracleSummandRev R deg).recordChallengesRev` from `(t, ((), []))` ends with the final oracle
`f(p)` and the recorded list `p`, where `p = sumcheckChallenges R deg n tr ∘ Fin.rev`: the
recorded list is the point of `f`, in the order of its variables. -/
theorem eval_sumcheck_oracleSummandRev_recordChallengesRev (n : ℕ) (W : Type) (t : R)
    (f : Input R deg n) (tr : OracleTranscript (sumcheckProtocol R deg n)) :
    (((oracleSummandRev R deg).recordChallengesRev.sumcheck D n W (t, ((), []))).eval f
        tr).2.2.val.eval Fin.elim0 = f.val.eval (sumcheckChallenges R deg n tr ∘ Fin.rev) ∧
      (((oracleSummandRev R deg).recordChallengesRev.sumcheck D n W (t, ((), []))).eval f
        tr).2.1.2.2 = List.ofFn (sumcheckChallenges R deg n tr ∘ Fin.rev) :=
  ⟨(congrArg (fun o : Input R deg 0 => o.val.eval Fin.elim0)
      ((oracleSummandRev R deg).recordChallengesRev.eval_sumcheck_data D n W (t, ((), [])) f
        tr)).trans <|
    (congrArg (fun m => (OracleMap.f m f : Input R deg 0).val.eval Fin.elim0)
      ((oracleSummandRev R deg).fixOracles_recordChallengesRev _)).trans
      (eval_fixOracles_oracleSummandRev _ f),
    ((oracleSummandRev R deg).eval_sumcheck_recordChallengesRev_point D n W t () [] f tr).trans
      (by rw [List.append_nil, List.ofFn_comp_rev])⟩

end FinalPoint

end Sumcheck.Relative
