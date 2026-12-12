/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao, František Silváši, Julian Sutherland, Ilia Vlasov, Alexander Hicks
-/
module

public import ArkLib.Interactive.Choreo.Notation
public import ArkLib.ProofSystem.Fri.Agreement
public import ArkLib.ProofSystem.Fri.RoundConsistency

/-!
# The rounds of FRI as `Choreo` scripts

FRI tests whether a word on a smooth coset FFT domain `ω` of size `2 ^ n` is close to a
polynomial of low degree. Fix folding exponents `s : Fin (k + 1) → ℕ+`, a final degree bound `d`
and a number `l` of queries. The folds must fit in the domain, `∑ j, s j ≤ n` (see *The folding
schedule* below). The prover starts from a polynomial `p₀` of degree less than
`2 ^ (∑ j, s j) * d`, whose evaluations on `ω` are the input word.

* **Fold round `i`** (`foldRound`, for `i < k`). The verifier sends a challenge `β`. The prover
  folds its polynomial `p` to `fold s i p β` and sends its evaluations as an oracle `g : F → F`.
  The degree of the fold is at most the degree of `p` divided by `2 ^ s i`, rounded down.
* **Final fold** (`finalFold`). The verifier sends a challenge `β`. The prover folds once more and
  sends the result `q` in the clear. The verifier checks that `q` has degree less than `d`.
* **Query round** (`queryRound`). The verifier sends `l` positions of the initial domain and runs
  `checkQueries`, which checks every fold along the path of each position.

Written in the `protocol` notation, the scripts read

```
-- foldRound s i
protocol
  input α, oracles f, witness p
  verifier sends challenge β : F
  prover sends oracle g : F → F := fun x => (fold s i.castSucc p β).eval x
  output Fin.snoc α β, oracles appendWord f g, witness fold s i.castSucc p β

-- finalFold s d
protocol
  input α, oracles f, witness p
  verifier sends challenge β : F
  prover sends q : CPolynomial F := fold s (Fin.last k) p β
  verifier checks "degree" : q.natDegree < d
  output (Fin.snoc α β, q), oracles f, witness q

-- queryRound ω s hs l
protocol
  input (α, q), oracles f
  verifier sends challenge zs : Fin l → Fin (2 ^ n)
  verifier runs _ := checkQueries ω s hs f α q zs
  output (α, q), oracles f
```

## The folding schedule

The query program, `queryRound` and the block `Fri.Choreo.fri` take a proof
`hs : ∑ j, s j ≤ n` that the folds fit in the domain. The proof is erased at runtime, and the
definitions stay computable. Without it, a fold could be larger than the domain of its word. The
`2 ^ s i` indices that the query program reads at level `i` would then repeat, and the
interpolation nodes would not be distinct. The fold check could then accept words far from every
codeword. The proof enters the program through `fiberIndex`, whose index needs it to fit in the
domain without wrap-around.

## Committed words

After `i` folds the verifier has oracle access to the words `w 0, …, w i`, each a function
`F → F`, through the oracle `historySlot F i`: a query `(j, x)` returns `w j x`. Word `j` is meant
to be evaluated on the domain `ω.subdomain (foldingPrefix s j)` of size
`2 ^ (n - foldingPrefix s j)`, and the verifier's decision only asks for it there. The history
that a round exports still answers a query at every point of `F`. A fold round extends the
history by one word with `appendWord`. The extended history answers a query to an old word from
the old history and a query to the new word from the new oracle. Since every word has the same
type, the history needs no casts between domain sizes. `Fri.exists_polynomial_agree_on_schedule`
states its hypotheses on words of the same form, `w : Fin (k + 2) → F → F`.

## The query program

Fix a position `z : Fin (2 ^ n)` and a level `i ≤ k`. The verifier reads word `i` at the
`2 ^ s i` distinct points of the domain of word `i` whose `2 ^ s i`-th power is
`foldPoint ω s z i = ω z ^ 2 ^ foldingPrefix s (i + 1)` (`fiberPoint`). The points are the domain
points at the indices `fiberIndex`. The verifier interpolates these values and checks that the
interpolant at `α i` equals the next value (`nextValue`). The next value is word `i + 1` at
`foldPoint ω s z i` if `i < k`, and the final polynomial there if `i = k`. `checkQueries` writes
the query phase as two `for` loops, over the queries and over the levels:

```
for z in List.ofFn zs do
  for i in List.finRange (k + 1) do
    let S := fiberPoint ω s hs z i
    let ys ← readWord f i S
    let next ← nextValue ω s f q z i
    check "fold" ((interpolant S ys).eval (α i) == next)
```

The check is `RoundConsistency.roundConsistencyCheck` written out, and `foldConsistent` states it
on the words themselves.

## Main definitions

* `Fri.Choreo.historySlot`, `Fri.Choreo.wordSlot`, `Fri.Choreo.appendWord`: the committed words.
* `Fri.Choreo.fold`: the honest fold of round `j`.
* `Fri.Choreo.fiberIndex`, `Fri.Choreo.fiberPoint`, `Fri.Choreo.foldPoint`: the points the query
  program reads.
* `Fri.Choreo.readWord`, `Fri.Choreo.nextValue`, `Fri.Choreo.interpolant`,
  `Fri.Choreo.checkQueries`: the query program.
* `Fri.Choreo.foldRound`, `Fri.Choreo.finalFold`, `Fri.Choreo.queryRound`: the scripts.

## Main results

* `Fri.Choreo.eval_foldRound`, `Fri.Choreo.eval_finalFold`, `Fri.Choreo.eval_queryRound`: what each
  script checks and outputs on a transcript.
* `Fri.Choreo.eval_checkQueries`: the checks of the query program, one per query and level.
* `Fri.Choreo.fiberPoint_injective`, `Fri.Choreo.fiberPoint_pow`: the fiber of a query has
  `2 ^ s i` distinct points with the same image under `x ↦ x ^ 2 ^ s i`.

## References

* [Ben-Sasson, E., Bentov, I., Horesh, Y., and Riabzev, M., *Fast Reed–Solomon Interactive Oracle
  Proofs of Proximity*][BBHR18FRI]
-/

@[expose] public section

namespace Fri.Choreo

open Interactive Interactive.Choreo Domain CompPoly
open CompPoly.CPolynomial.FoldingPolynomial (cpolyFold)
open CosetFftDomainClass (sqFoldMapGen)
open scoped Interactive.Choreo.ProtocolNotation

variable {F : Type}

/-! ### Committed words -/

variable (F) in
/-- The query interface of the words `w 0, …, w i` committed after `i` folds: the query `(j, x)`
asks for `w j x`. Each answer is one field element. The default interface of a function type
would instead answer `j` with the whole word `w j`. -/
@[reducible]
def historyInterface (i : ℕ) : OracleInterface (Fin (i + 1) → F → F) where
  Query := Fin (i + 1) × F
  spec := (Fin (i + 1) × F) →ₒ F
  answer w q := w q.1 q.2

variable (F) in
/-- **The words committed after `i` folds**, `w 0, …, w i`, queried pointwise through
`historyInterface`. -/
@[reducible]
def historySlot (i : ℕ) : OracleSlot :=
  ⟨Fin (i + 1) → F → F, historyInterface F i⟩

variable (F) in
/-- One committed word `F → F`, queried pointwise. -/
@[reducible]
def wordSlot : OracleSlot :=
  ⟨F → F, OracleInterface.instFunction⟩

/-- **Append a word to the history.** From the history `f` of `i + 1` words, made at an earlier
scope, and a new word `g`, the history of `i + 2` words. Its data is `Fin.snoc` of the two. It
answers a query `(j, x)` with one query `(j, x)` to `f` when `j ≤ i`, and with one query `x` to
`g` when `j = i + 1`. -/
def appendWord {c₀ c : OracleScope} [PrefixOf c₀ c] {i : ℕ}
    (f : OracleHandle c₀ (historySlot F i)) (g : OracleHandle c (wordSlot F)) :
    OracleHandle c (historySlot F (i + 1)) where
  f d := Fin.snoc (α := fun _ => F → F) ((OracleMap.weaken (c := c) f).f d) (g.f d)
  impl.toFun q :=
    if h : (q.1 : ℕ) < i + 1 then (OracleMap.weaken (c := c) f).impl (⟨q.1, h⟩, q.2)
    else g.impl q.2
  law d q := by
    obtain ⟨j, x⟩ := q
    by_cases h : (j : ℕ) < i + 1
    · refine (congrArg _ (dite_eq_left h)).trans
        (((OracleMap.weaken (c := c) f).law d (⟨j, h⟩, x)).trans ?_)
      change _ = Fin.snoc (α := fun _ => F → F) _ _ (Fin.castSucc ⟨j, h⟩) x
      rw [Fin.snoc_castSucc]
      rfl
    · refine (congrArg _ (dite_eq_right h)).trans ((g.law d x).trans ?_)
      have hj : j = Fin.last (i + 1) := Fin.ext (by rw [Fin.val_last]; have := j.isLt; omega)
      subst hj
      change _ = Fin.snoc (α := fun _ => F → F) _ _ (Fin.last (i + 1)) x
      rw [Fin.snoc_last]
      rfl

/-- The data of `appendWord f g` is the data of `f` with the word of `g` appended. -/
@[simp]
theorem appendWord_f {c₀ c : OracleScope} [PrefixOf c₀ c] {i : ℕ}
    (f : OracleHandle c₀ (historySlot F i)) (g : OracleHandle c (wordSlot F))
    (d : c.bundle.Data) :
    (appendWord f g).f d =
      Fin.snoc (α := fun _ => F → F) ((OracleMap.weaken (c := c) f).f d) (g.f d) :=
  rfl

/-! ### The points of a query -/

variable [Field F] {n k : ℕ}

/-- For `r ≤ m` and `t < 2 ^ r`, the index `u mod 2 ^ (m - r) + t * 2 ^ (m - r)` is less than
`2 ^ m`. -/
theorem mod_add_mul_lt_two_pow {m r : ℕ} (hr : r ≤ m) (u : ℕ) {t : ℕ} (ht : t < 2 ^ r) :
    u % 2 ^ (m - r) + t * 2 ^ (m - r) < 2 ^ m :=
  calc u % 2 ^ (m - r) + t * 2 ^ (m - r)
      < 2 ^ (m - r) + t * 2 ^ (m - r) :=
        Nat.add_lt_add_right (Nat.mod_lt u (Nat.two_pow_pos (m - r))) _
    _ = (t + 1) * 2 ^ (m - r) := by ring
    _ ≤ 2 ^ r * 2 ^ (m - r) := Nat.mul_le_mul_right _ ht
    _ = 2 ^ m := by rw [← pow_add, Nat.add_sub_cancel' hr]

/-- **The indices of a fiber.** In a domain of size `2 ^ m`, for `r ≤ m`, the `2 ^ r` indices
`u mod 2 ^ (m - r) + t * 2 ^ (m - r)`, for `t < 2 ^ r`. They are distinct
(`fiberIndex_injective`), and the points at these indices are the points whose `2 ^ r`-th power is
that of the point at `u` (`fiberIndex_pow`). The hypothesis `r ≤ m` keeps every index below
`2 ^ m` (`mod_add_mul_lt_two_pow`). -/
def fiberIndex {m r : ℕ} (hr : r ≤ m) (u : Fin (2 ^ m)) (t : Fin (2 ^ r)) : Fin (2 ^ m) :=
  ⟨u.val % 2 ^ (m - r) + t.val * 2 ^ (m - r), mod_add_mul_lt_two_pow hr u.val t.isLt⟩

@[simp]
theorem fiberIndex_val {m r : ℕ} (hr : r ≤ m) (u : Fin (2 ^ m)) (t : Fin (2 ^ r)) :
    (fiberIndex hr u t).val = u.val % 2 ^ (m - r) + t.val * 2 ^ (m - r) :=
  rfl

/-- The `2 ^ r` indices of a fiber are distinct. -/
theorem fiberIndex_injective {m r : ℕ} (hr : r ≤ m) (u : Fin (2 ^ m)) :
    Function.Injective (fiberIndex hr u) := by
  intro t t' h
  have h' := congrArg Fin.val h
  rw [fiberIndex_val, fiberIndex_val] at h'
  exact Fin.ext (Nat.eq_of_mul_eq_mul_right (Nat.two_pow_pos _) (Nat.add_left_cancel h'))

/-- The points of a fiber have the same `2 ^ r`-th power as the point at `u`. -/
theorem fiberIndex_pow {m r : ℕ} (hr : r ≤ m) (D : SmoothCosetFftDomain m F) (u : Fin (2 ^ m))
    (t : Fin (2 ^ r)) : D (fiberIndex hr u t) ^ 2 ^ r = D u ^ 2 ^ r := by
  rw [← CosetFftDomainClass.pow_eq_subdomain_sqFoldMapGen,
    ← CosetFftDomainClass.pow_eq_subdomain_sqFoldMapGen]
  congr 1
  refine Fin.ext ?_
  simp only [CosetFftDomainClass.sqFoldMapGen, fiberIndex_val, Nat.add_mul_mod_self_right,
    Nat.mod_mod]

/-- A point of a subdomain is a power of a point of the domain. -/
theorem subdomain_apply_eq_pow (ω : SmoothCosetFftDomain n F) (r : ℕ) (v : Fin (2 ^ (n - r))) :
    ω.subdomain r v =
      ω ⟨v.val, v.isLt.trans_le (Nat.pow_le_pow_right two_pos (Nat.sub_le n r))⟩ ^ 2 ^ r := by
  rw [← CosetFftDomainClass.pow_eq_subdomain_sqFoldMapGen]
  congr 1
  exact Fin.ext (Nat.mod_eq_of_lt v.isLt).symm

variable (ω : SmoothCosetFftDomain n F) (s : Fin (k + 1) → ℕ+)

/-- If the folds fit in the domain, `∑ j, s j ≤ n`, the fold of round `i` fits in the domain of
word `i`: `s i ≤ n - foldingPrefix s i`. -/
theorem le_sub_foldingPrefix (hs : ∑ j, (s j : ℕ) ≤ n) (i : Fin (k + 1)) :
    (s i : ℕ) ≤ n - foldingPrefix s i.castSucc := by
  have hi := (foldingPrefix_le s i.succ).trans hs
  rw [foldingPrefix_succ] at hi
  omega

variable (hs : ∑ j, (s j : ℕ) ≤ n)

/-- **The point of word `i + 1` on the path of the query `z`**: `ω z ^ 2 ^ foldingPrefix s (i + 1)`.
For `i = k` it is the point at which the verifier evaluates the final polynomial. -/
def foldPoint (z : Fin (2 ^ n)) (i : Fin (k + 1)) : F :=
  ω z ^ 2 ^ foldingPrefix s i.succ

/-- **The points that the query `z` reads from word `i`**: the `2 ^ s i` points of the domain
`ω.subdomain (foldingPrefix s i)` of word `i` at the indices `fiberIndex`. Their `2 ^ s i`-th power
is `foldPoint ω s z i` (`fiberPoint_pow`). The proof `hs` that the folds fit in the domain makes
them distinct (`fiberPoint_injective`). -/
def fiberPoint (z : Fin (2 ^ n)) (i : Fin (k + 1)) (t : Fin (2 ^ (s i : ℕ))) : F :=
  ω.subdomain (foldingPrefix s i.castSucc)
    (fiberIndex (le_sub_foldingPrefix s hs i) (sqFoldMapGen (i := foldingPrefix s i.castSucc) z) t)

/-- The points that a query reads from word `i` are `2 ^ s i` distinct points. -/
theorem fiberPoint_injective (z : Fin (2 ^ n)) (i : Fin (k + 1)) :
    Function.Injective (fiberPoint ω s hs z i) :=
  (CosetFftDomainClass.injective _).comp (fiberIndex_injective _ _)

/-- **The points of a fiber fold to the next point**: the `2 ^ s i`-th power of every point that
the query `z` reads from word `i` is `foldPoint ω s z i`. -/
theorem fiberPoint_pow (z : Fin (2 ^ n)) (i : Fin (k + 1)) (t : Fin (2 ^ (s i : ℕ))) :
    fiberPoint ω s hs z i t ^ 2 ^ (s i : ℕ) = foldPoint ω s z i := by
  rw [fiberPoint, fiberIndex_pow, CosetFftDomainClass.pow_eq_subdomain_sqFoldMapGen, ← pow_mul,
    ← pow_add, foldPoint, foldingPrefix_succ]

/-! ### The query program -/

open VerifierComp (ofFn query) in
/-- **Word `i` at the points `xs`**: the values of word `i` of the history `f` at `xs 0, …,
xs (m - 1)`, read with one query each, in this order. -/
def readWord {c₀ c : OracleScope} [PrefixOf c₀ c] (f : OracleHandle c₀ (historySlot F k))
    (i : Fin (k + 1)) {m : ℕ} (xs : Fin m → F) : VerifierComp c (Fin m → F) :=
  ofFn m fun t => query f (i, xs t)

omit [Field F] in
/-- Under total evaluation, `readWord f i xs` makes no checks and returns word `i` at the points
`xs`. -/
@[simp]
theorem eval_readWord {c₀ c : OracleScope} [inst : PrefixOf c₀ c]
    (f : OracleHandle c₀ (historySlot F k)) (i : Fin (k + 1)) {m : ℕ} (xs : Fin m → F)
    (d : c.bundle.Data) :
    (readWord f i xs : VerifierComp c (Fin m → F)).eval d =
      ([], fun t => f.f (inst.map.f d) i (xs t)) :=
  VerifierComp.eval_ofFn_of_checks_eq_nil d _ _ fun _ => rfl

open VerifierComp (query) in
/-- **The value after level `i` on the path of the query `z`**: one query to word `i + 1` at
`foldPoint ω s z i` if `i < k`, and the final polynomial `q` there, with no query, if `i = k`. -/
def nextValue {c₀ c : OracleScope} [PrefixOf c₀ c] (f : OracleHandle c₀ (historySlot F k))
    (q : CPolynomial F) (z : Fin (2 ^ n)) (i : Fin (k + 1)) : VerifierComp c F :=
  if h : (i : ℕ) < k then query f (⟨i + 1, by omega⟩, foldPoint ω s z i)
  else pure (q.eval (foldPoint ω s z i))

/-- Under total evaluation, `nextValue` makes no checks and returns word `i + 1` at
`foldPoint ω s z i` if `i < k`, and the final polynomial there if `i = k`. -/
theorem eval_nextValue {c₀ c : OracleScope} [inst : PrefixOf c₀ c]
    (f : OracleHandle c₀ (historySlot F k)) (q : CPolynomial F) (z : Fin (2 ^ n))
    (i : Fin (k + 1)) (d : c.bundle.Data) :
    (nextValue ω s f q z i : VerifierComp c F).eval d =
      ([], if h : (i : ℕ) < k then f.f (inst.map.f d) ⟨i + 1, by omega⟩ (foldPoint ω s z i)
        else q.eval (foldPoint ω s z i)) := by
  unfold nextValue
  split_ifs <;> rfl

variable [DecidableEq F]

/-- **The honest fold of round `j`**: `cpolyFold p (2 ^ s j) β`. If `y` has `2 ^ s j` distinct
`2 ^ s j`-th roots in `F`, its value at `y` is the interpolant of `p` on these roots, evaluated at
`β`. The points of a query fiber are such roots (`fiberPoint_injective`, `fiberPoint_pow`). Its
degree is at most the degree of `p` divided by `2 ^ s j`, rounded down
(`CompPoly.CPolynomial.FoldingPolynomial.cpolyFold_natDegree_le`). -/
abbrev fold (j : Fin (k + 1)) (p : CPolynomial F) (β : F) : CPolynomial F :=
  cpolyFold p (2 ^ (s j : ℕ)) β

/-- **The interpolant of the values `ys` at the points `xs`**: the polynomial of degree less than
`m` that takes the value `ys t` at `xs t` for every `t`, when the points are distinct. -/
abbrev interpolant {m : ℕ} (xs ys : Fin m → F) : CPolynomial F :=
  CPolynomial.CLagrange.interpolate Finset.univ xs ys

/-- **The fold check of the query `z` at level `i`** on the committed words `w` and the final
polynomial `q`. It holds when the interpolant of the values of word `i` at the points
`fiberPoint ω s hs z i` takes the next value at `α i`. The next value is word `i + 1` at
`foldPoint ω s z i` if `i < k`, and `q` there if `i = k`. -/
def foldConsistent (w : Fin (k + 1) → F → F) (α : Fin (k + 1) → F) (q : CPolynomial F)
    (z : Fin (2 ^ n)) (i : Fin (k + 1)) : Bool :=
  RoundConsistency.roundConsistencyCheck (α i)
    (fun t => (fiberPoint ω s hs z i t, w i (fiberPoint ω s hs z i t)))
    (if h : (i : ℕ) < k then w ⟨i + 1, by omega⟩ (foldPoint ω s z i)
      else q.eval (foldPoint ω s z i))

open VerifierComp (check) in
/-- **The query phase of FRI.** For each query `z`, in order, the verifier walks the path of `z`
from level `0` to level `k`. At level `i` it reads word `i` at the `2 ^ s i` points `S` of the
fiber of `z` (`fiberPoint`, `readWord`) and reads the next value (`nextValue`). It then checks that
the interpolant of the values on `S`, evaluated at the challenge `α i`, equals the next value.
`eval_checkQueries` states the checks. -/
def checkQueries {c₀ c : OracleScope} [PrefixOf c₀ c] (f : OracleHandle c₀ (historySlot F k))
    (α : Fin (k + 1) → F) (q : CPolynomial F) {l : ℕ} (zs : Fin l → Fin (2 ^ n)) :
    VerifierComp c Unit := do
  for z in List.ofFn zs do
    for i in List.finRange (k + 1) do
      -- the `2 ^ s i` points of the domain of word `i` over the next point
      let S := fiberPoint ω s hs z i
      -- word `i` on these points
      let ys ← readWord f i S
      -- word `i + 1` at the next point, or the final polynomial there when `i = k`
      let next ← nextValue ω s f q z i
      -- the interpolant of the values, at the challenge `α i`, is the next value
      check "fold" ((interpolant S ys).eval (α i) == next)

/-- **The checks of the query phase**: for each query `zs m`, in order, the fold checks
`foldConsistent` at the levels `0, …, k`, on the words that `f` selects. -/
theorem eval_checkQueries {c₀ c : OracleScope} [inst : PrefixOf c₀ c]
    (f : OracleHandle c₀ (historySlot F k)) (α : Fin (k + 1) → F) (q : CPolynomial F) {l : ℕ}
    (zs : Fin l → Fin (2 ^ n)) (d : c.bundle.Data) :
    (checkQueries ω s hs f α q zs : VerifierComp c Unit).eval d =
      ((List.finRange l).flatMap fun m => (List.finRange (k + 1)).map fun i =>
        ⟨"fold", foldConsistent ω s hs (f.f (inst.map.f d)) α q (zs m) i⟩, ()) := by
  simp only [checkQueries, VerifierComp.eval_monadBind]
  simp [eval_nextValue, foldConsistent, RoundConsistency.roundConsistencyCheck, List.ofFn_eq_map,
    List.flatMap_map, ← List.map_eq_flatMap]

/-! ### The scripts -/

variable (F) in
/-- The protocol of a fold round: a challenge in `F`, then an oracle word `F → F`. -/
abbrev foldProtocolSpec : OracleProtocolSpec :=
  OracleProtocolSpec.challenge F
    (OracleProtocolSpec.oracle (F → F) OracleInterface.instFunction OracleProtocolSpec.done)

variable (F) in
/-- The protocol of the final fold: a challenge in `F`, then the final polynomial in the clear. -/
abbrev finalProtocolSpec : OracleProtocolSpec :=
  OracleProtocolSpec.challenge F (OracleProtocolSpec.message (CPolynomial F) fun _ => OracleProtocolSpec.done)

variable (n) in
/-- The protocol of the query round: one challenge, `l` positions of the initial domain. -/
abbrev queryProtocolSpec (l : ℕ) : OracleProtocolSpec :=
  OracleProtocolSpec.challenge (Fin l → Fin (2 ^ n)) OracleProtocolSpec.done

/-- **Fold round `i`**, for `i < k`, from the history of `i + 1` words to the history of `i + 2`.
The statement is the list `α` of the challenges so far and the prover's witness is its current
polynomial `p`. The verifier sends `β`, and the prover sends the evaluations of
`fold s i p β` as the new word `g`. The round makes no checks: the query round checks the fold. -/
def foldRound (i : Fin k) :
    OracleScript (Fin i → F) (historySlot F i).bundle (Fin (i + 1) → F)
      (historySlot F (i + 1)).bundle (foldProtocolSpec F) (CPolynomial F) (CPolynomial F) :=
  protocol
    input α, oracles f, witness p
    verifier sends challenge β : F
    prover sends oracle g : F → F := fun x => (fold s i.castSucc p β).eval x
    output Fin.snoc α β, oracles appendWord f g, witness fold s i.castSucc p β

/-- **The final fold.** The verifier sends `β`, the prover sends `q = fold s k p β` in the clear,
and the verifier checks that `q` has degree less than `d`. The output statement is the list of all
`k + 1` challenges with `q`. The history of `k + 1` words is forwarded. -/
def finalFold (d : ℕ+) :
    OracleScript (Fin k → F) (historySlot F k).bundle ((Fin (k + 1) → F) × CPolynomial F)
      (historySlot F k).bundle (finalProtocolSpec F) (CPolynomial F) (CPolynomial F) :=
  protocol
    input α, oracles f, witness p
    verifier sends challenge β : F
    prover sends q : CPolynomial F := fold s (Fin.last k) p β
    verifier checks "degree" : q.natDegree < d
    output (Fin.snoc α β, q), oracles f, witness q

/-- **The query round.** The verifier sends `l` positions `zs` of the initial domain and checks
every fold on the path of each (`checkQueries`). The statement, the history and the witness are
forwarded. The proof `hs : ∑ j, s j ≤ n` that the folds fit in the domain is a precondition,
erased at runtime. It makes the points that a query reads at each level distinct
(`fiberPoint_injective`). -/
def queryRound (l : ℕ) :
    OracleScript ((Fin (k + 1) → F) × CPolynomial F) (historySlot F k).bundle
      ((Fin (k + 1) → F) × CPolynomial F) (historySlot F k).bundle (queryProtocolSpec n l)
      (CPolynomial F) (CPolynomial F) :=
  protocol
    input (α, q), oracles f
    verifier sends challenge zs : Fin l → Fin (2 ^ n)
    verifier runs _ := checkQueries ω s hs f α q zs
    output (α, q), oracles f

/-- On the transcript `(β, g)`, fold round `i` makes no checks, appends `β` to the challenges and
appends `g` to the words. -/
@[simp]
theorem eval_foldRound (i : Fin k) (α : Fin i → F) (w : Fin (i + 1) → F → F) (β : F)
    (g : F → F) :
    (foldRound s i α).eval w ⟨β, ⟨g, ⟨⟩⟩⟩ =
      ([], Fin.snoc α β, Fin.snoc (α := fun _ => F → F) w g) :=
  rfl

/-- On the transcript `(β, q)`, the final fold checks that `q` has degree less than `d` and
forwards the words. It outputs `q` and the challenges with `β` appended. -/
@[simp]
theorem eval_finalFold (d : ℕ+) (α : Fin k → F) (w : Fin (k + 1) → F → F) (β : F)
    (q : CPolynomial F) :
    (finalFold s d α).eval w ⟨β, ⟨q, ⟨⟩⟩⟩ =
      ([⟨"degree", decide (q.natDegree < d)⟩], (Fin.snoc α β, q), w) :=
  rfl

/-- On the queries `zs`, the query round makes the fold checks `foldConsistent` for each query
and level, in order. It forwards the statement and the words. -/
@[simp]
theorem eval_queryRound (l : ℕ) (α : Fin (k + 1) → F) (q : CPolynomial F)
    (w : Fin (k + 1) → F → F) (zs : Fin l → Fin (2 ^ n)) :
    (queryRound ω s hs l (α, q)).eval w ⟨zs, ⟨⟩⟩ =
      ((List.finRange l).flatMap fun m => (List.finRange (k + 1)).map fun i =>
        ⟨"fold", foldConsistent ω s hs w α q (zs m) i⟩, (α, q), w) := by
  simp only [queryRound, withInputOracles, Choreo.eval, VerifierComp.eval_monadBind,
    eval_checkQueries, VerifierComp.eval_monadPure, List.append_nil]
  rfl

end Fri.Choreo
