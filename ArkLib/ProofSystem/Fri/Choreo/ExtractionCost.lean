/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import ArkLib.ProofSystem.Fri.Choreo.Extraction
public import ArkLib.ToCompPoly.Univariate.ArithmeticEvaluation
public import ArkLib.ToCompPoly.Univariate.ArithmeticMeasured

/-!
# The FRI extractor as a measured program

This module gives the FRI extractor `extractPolynomial` (`Extraction.lean`), scan and
interpolation together, as a named program over the arithmetic instruction set
`CompPoly.ArithmeticSpec F`. It proves that the program returns `extractPolynomial` and bounds the
instructions it makes, for each kind of instruction, by an explicit vector.

The program has three layers.

* **The fold check** (`foldCheckProgram`). At a position `z` and a level `i`, it interpolates word
  `i` at the `2 ^ s i` points `fiberPoint ω s hs z i` with the nodal interpolation
  `CompPoly.Arithmetic.interpolateNodal`, evaluates the interpolant at `α i` by Horner's method,
  computes the next value and compares the two with one equality test. The next value is word
  `i + 1` at `foldPoint ω s z i` if `i < k`. If `i = k`, it is the final polynomial `q` there,
  evaluated by Horner's method. The program returns `foldConsistent ω s hs w α q z i`, the check of
  the protocol, computed through the same interpolant.
* **The scan** (`scanProgram`). It tests the positions in index order with the fold checks at the
  levels `0, …, k`, stops at a position's first failing check, and stops the scan once it has kept
  `D = 2 ^ (∑ j, s j) * d` positions, as `takeFilterFin` does. It returns `selectedPositions`.
* **The extractor** (`extractProgram`). It runs the scan, then `interpolateNodal` at the points of
  the kept positions, as `extractPolynomial` does. It returns `extractPolynomial`.

The cost of the fold check at the last level grows with the number of coefficients of `q`, and
nothing else in the input `(w, α, q)` bounds that number: the extractor runs on every statement,
including those whose final polynomial fails the degree check of the final fold. The budgets
therefore take a bound `e` on the number of coefficients of `q`. A final polynomial of degree less
than `d`, which passes that check, has at most `d` coefficients
(`CompPoly.CPolynomial.size_le_of_natDegree_lt`), and `e = d` then gives a budget in the protocol
parameters alone (`profileArithmetic_extractProgram_le_of_natDegree_lt`).

## What is charged

The program charges the instructions of `CompPoly.ArithmeticOp F` that it and the programs it
calls make: field additions, subtractions, multiplications, inversions and equality tests, the
node and value reads of `interpolateNodal`, the coefficient reads of Horner evaluation and of
`interpolateNodal`, and the metadata ticks of these programs. The program does not charge:

* computing the fiber points `fiberPoint ω s hs z i`, the fold points `foldPoint ω s z i` and the
  domain points `ω z` from `ω` and `s`;
* reading the words `w` and the challenges `α`, and building the node and value arrays of the
  interpolations from the words;
* direct access to the supplied final polynomial `q` and to the length of its coefficient array.
  Horner evaluation charges one coefficient read per coefficient of `q`, and nothing else
  charges for `q`;
* index arithmetic, list traversal, the scan's bookkeeping and the code between instructions;
* the bit complexity of field elements.

The bounds are therefore operation counts for the stated instruction set, not running time. The
legacy extractor (`ArkLib/ProofSystem/Fri/Spec/Extraction/`) charges more: reads of the retained
words, domain points, challenges and final polynomial, a request for the degree of the final
polynomial, setup and cache operations, and point arithmetic such as the squarings that compute
projected query points. The count of this module is narrower in those respects.

## Main definitions

* `Fri.Choreo.allProgram`, `Fri.Choreo.takeFilterFromProgram`: `List.all` with its short-circuit
  and `takeFilterFrom` with its early stop, over certified checks.
* `Fri.Choreo.foldCheckProgram`, `Fri.Choreo.foldCheckBound`: the fold check and its budget.
* `Fri.Choreo.scanProgram`, `Fri.Choreo.scanBound`: the scan and its budget.
* `Fri.Choreo.extractProgram`, `Fri.Choreo.extractCostBound`: the extractor and its budget.
* `Fri.Choreo.ExtractorInput`, `Fri.Choreo.extractBudgetedProgram`: the extractor as a
  `PFunctor.FreeM.BudgetedProgram` on the inputs whose final polynomial has at most `e`
  coefficients.

## Main statements

* `Fri.Choreo.profileArithmetic_foldCheckProgram_fst`,
  `Fri.Choreo.profileArithmetic_foldCheckProgram_le`: the fold check returns `foldConsistent` and
  fits `foldCheckBound`.
* `Fri.Choreo.profileArithmetic_scanProgram_fst`, `Fri.Choreo.profileArithmetic_scanProgram_le`:
  the scan returns `selectedPositions` and fits `scanBound`.
* `Fri.Choreo.profileArithmetic_extractProgram_fst`,
  `Fri.Choreo.profileArithmetic_extractProgram_le`: the extractor returns `extractPolynomial` and
  fits `extractCostBound`.
* `Fri.Choreo.profileArithmetic_extractProgram_le_of_natDegree_lt`: for a final polynomial of
  degree less than `d`, the extractor fits `extractCostBound` with `e = d`.
* `Fri.Choreo.extractCostBound_le`: the closed form of the field-operation coordinates.
* `Fri.Choreo.extractBudgetedProgram_budget`: the budget of the packaged extractor is
  `extractCostBound`.

## Implementation notes

* **Every path.** An answer of `ArithmeticSpec F` is fixed by its instruction. Each program
  therefore has one completed path, and its profile is the charge of that path
  (`CompPoly.costAtMost_arithmeticMeasuredProgram_iff`). A profile bound bounds every execution
  path.
* **The interpolation budget.** The extractor interpolates at the `m ≤ D` kept positions. The
  budget `nodalInterpolationProfileBound m` is not monotone in `m`. The extractor's budget uses
  `nodalInterpolationProfileBoundUpTo D`, the componentwise maximum of
  `nodalInterpolationProfileBound m` over at most `D` nodes. No single node count need maximize
  every coordinate: at `D = 4` the maximum of `add` comes from four nodes and the maximum of `eq`
  from three.
* **What the closed form overcounts.** `extractCostBound_le` charges every one of the `2 ^ n`
  positions all `k + 1` fold checks and the evaluation of `q`, while the scan stops at a
  position's first failing check and after `D` kept positions. It charges every level `M`, a
  common upper bound on the fiber sizes, and it uses the factor `8` of
  `nodalInterpolationProfileBound_le_eight_mul_sq` for all five field coordinates. Its term
  `8 * D ^ 2` budgets the final interpolation through the cap `D` on the number of kept
  positions.
* **The knowledge state function.** `extractBudgetedProgram` is meant to be the program of the
  query round's leaf stage in a measured knowledge state function for `fri`
  (`KnowledgeStateFunction.MeasuredStages`). The query round's leaf map receives every final
  statement, including one whose final polynomial fails the degree check. A leaf stage is indexed
  by the statement and the transcript prefix, which fix `q`, and it can choose
  `e := q.val.size`. A uniform cap `e = d` needs the degree-check hypothesis `q.natDegree < d`.
  That state function also needs a measured composition, `MeasuredStages` for
  `KnowledgeStateFunction.append` and for the Choreo `bind` and `repeatUp` rules, which is
  intended, not existing.

## References

* [Garreta, A., Mohnblatt, N., Wagner, B., *A Simplified Round-by-round Soundness Proof
  of FRI*][GMW25]
-/

@[expose] public section

namespace Fri.Choreo

open Domain CompPoly OracleComp PFunctor.FreeM

variable {F : Type} [Field F] [DecidableEq F]

/-! ### Certified scans -/

section Scans

/-- **`List.all` as a program.** From a certified program `check a` for each `p a`, it runs the
checks along `l` in order and stops at the first that fails. It returns `l.all p`. -/
def allProgram {A : Type} (p : A → Bool)
    (check : (a : A) → OracleComp (ArithmeticSpec F) {b : Bool // b = p a}) :
    (l : List A) → OracleComp (ArithmeticSpec F) {b : Bool // b = l.all p}
  | [] => pure ⟨true, rfl⟩
  | a :: l => do
    let b ← check a
    if hb : b.val = true then
      let r ← allProgram p check l
      pure ⟨r.val, by rw [r.property, List.all_cons, ← b.property, hb, Bool.true_and]⟩
    else
      pure ⟨false, by rw [List.all_cons, ← b.property, Bool.eq_false_iff.2 hb, Bool.false_and]⟩

/-- If each check `check a` costs at most `B a`, then `allProgram p check l` costs at most the sum
of `B` along `l`. -/
theorem profileArithmetic_allProgram_le {A : Type} (p : A → Bool)
    (check : (a : A) → OracleComp (ArithmeticSpec F) {b : Bool // b = p a})
    (B : A → ArithmeticCost) (hB : ∀ a, (profileArithmetic (check a)).2 ≤ B a) (l : List A) :
    (profileArithmetic (allProgram p check l)).2 ≤ (l.map B).sum := by
  induction l with
  | nil => simp [allProgram]
  | cons a l ih =>
    intro kind
    simp only [allProgram, profileArithmetic_bind_certified, List.map_cons, List.sum_cons,
      Pi.add_apply]
    by_cases hp : p a = true
    · simp only [hp, dite_true, profileArithmetic_bind_certified, profileArithmetic_pure,
        add_zero]
      exact Nat.add_le_add (hB a kind) (ih kind)
    · simp only [hp, Bool.false_eq_true, dite_false, profileArithmetic_pure, Pi.zero_apply,
        add_zero]
      exact (hB a kind).trans (Nat.le_add_right _ _)

/-- **`takeFilterFrom` as a program.** From a certified program `check z` for each `p z`, it runs
the checks at the indices `i, i + 1, …` in order, among at most `r` indices, and stops as soon as
`m` of them have passed. It returns `takeFilterFrom p m i r`. -/
def takeFilterFromProgram {N : ℕ} (p : Fin N → Bool)
    (check : (z : Fin N) → OracleComp (ArithmeticSpec F) {b : Bool // b = p z}) :
    (m i r : ℕ) → OracleComp (ArithmeticSpec F) {l : List (Fin N) // l = takeFilterFrom p m i r}
  | 0, _, _ => pure ⟨[], by simp [takeFilterFrom]⟩
  | _ + 1, _, 0 => pure ⟨[], by simp [takeFilterFrom]⟩
  | m + 1, i, r + 1 =>
    if h : i < N then do
      let b ← check ⟨i, h⟩
      if hb : b.val = true then
        let rest ← takeFilterFromProgram p check m (i + 1) r
        pure ⟨⟨i, h⟩ :: rest.val, by
          rw [rest.property, takeFilterFrom, dite_eq_left h, ite_eq_left (b.property ▸ hb)]⟩
      else
        let rest ← takeFilterFromProgram p check (m + 1) (i + 1) r
        pure ⟨rest.val, by
          rw [rest.property, takeFilterFrom, dite_eq_left h,
            ite_eq_right fun hp => hb (b.property.trans hp)]⟩
    else pure ⟨[], by rw [takeFilterFrom, dite_eq_right h]⟩

/-- If each check costs at most `C`, then `takeFilterFromProgram p check m i r`, which runs at
most `r` checks, costs at most `r • C`. -/
theorem profileArithmetic_takeFilterFromProgram_le {N : ℕ} (p : Fin N → Bool)
    (check : (z : Fin N) → OracleComp (ArithmeticSpec F) {b : Bool // b = p z})
    (C : ArithmeticCost) (hC : ∀ z, (profileArithmetic (check z)).2 ≤ C) (m i r : ℕ) :
    (profileArithmetic (takeFilterFromProgram p check m i r)).2 ≤ r • C := by
  induction r generalizing m i with
  | zero =>
    intro kind
    cases m <;> simp [takeFilterFromProgram]
  | succ r ih =>
    intro kind
    cases m with
    | zero => simp [takeFilterFromProgram]
    | succ m =>
      rw [succ_nsmul, Pi.add_apply]
      by_cases h : i < N
      · simp only [takeFilterFromProgram, h, dite_true, profileArithmetic_bind_certified,
          Pi.add_apply]
        by_cases hp : p ⟨i, h⟩ = true
        · simp only [hp, dite_true, profileArithmetic_bind_certified, profileArithmetic_pure,
            add_zero]
          exact (Nat.add_le_add (hC _ kind) (ih m (i + 1) kind)).trans_eq (Nat.add_comm _ _)
        · simp only [hp, Bool.false_eq_true, dite_false, profileArithmetic_bind_certified,
            profileArithmetic_pure, add_zero]
          exact (Nat.add_le_add (hC _ kind) (ih (m + 1) (i + 1) kind)).trans_eq (Nat.add_comm _ _)
      · simp [takeFilterFromProgram, h]

end Scans

/-! ### The fold check -/

variable {n k : ℕ} (ω : SmoothCosetFftDomain n F) (s : Fin (k + 1) → ℕ+)
  (hs : ∑ j, (s j : ℕ) ≤ n) (d : ℕ+)

omit [DecidableEq F] in
/-- The array of the values of `xs : Fin m → F`, read at `t : Fin m` with default `0`, gives
`xs t`. -/
private theorem getD_ofFn {m : ℕ} (xs : Fin m → F) (t : Fin m) :
    (Array.ofFn xs)[t.val]?.getD 0 = xs t := by
  simp

/-- The interpolant at `m` distinct points has at most `m` coefficients. -/
private theorem size_interpolate_le {m : ℕ} {xs : Fin m → F} (hxs : Function.Injective xs)
    (ys : Fin m → F) :
    (CPolynomial.CLagrange.interpolate Finset.univ xs ys).val.size ≤ m := by
  rw [← CPolynomial.mem_degreeLT_iff_size_le, CPolynomial.degreeLT_toPoly,
    Polynomial.mem_degreeLT, CPolynomial.CLagrange.cinterpolate_eq_interpolate]
  simpa using Lagrange.degree_interpolate_lt (s := Finset.univ) ys hxs.injOn

/-- **The next value of the fold check** as a program: word `i + 1` at the fold point
`foldPoint ω s z i`, read without charge, if `i < k`, and the final polynomial `q` at that point,
evaluated by Horner's method, if `i = k`. -/
def nextValueProgram (w : Fin (k + 1) → F → F) (q : CPolynomial F) (z : Fin (2 ^ n))
    (i : Fin (k + 1)) :
    OracleComp (ArithmeticSpec F) {a : F // a =
      if h : (i : ℕ) < k then w ⟨i + 1, by omega⟩ (foldPoint ω s z i)
      else q.eval (foldPoint ω s z i)} :=
  if h : (i : ℕ) < k then pure ⟨w ⟨i + 1, by omega⟩ (foldPoint ω s z i), by rw [dite_eq_left h]⟩
  else do
    let a ← Arithmetic.evalRawHorner q.val (foldPoint ω s z i)
    pure ⟨a.val, by rw [dite_eq_right h, a.property, CPolynomial.Raw.eval_val]⟩

/-- **The fold check as a program.** At the position `z` and the level `i`, it interpolates word
`i` at the `2 ^ s i` points `fiberPoint ω s hs z i` with `interpolateNodal`, evaluates the
interpolant at `α i` by Horner's method, computes the next value (`nextValueProgram`) and compares
the two with one equality test. It returns `foldConsistent ω s hs w α q z i`. -/
def foldCheckProgram (w : Fin (k + 1) → F → F) (α : Fin (k + 1) → F) (q : CPolynomial F)
    (z : Fin (2 ^ n)) (i : Fin (k + 1)) :
    OracleComp (ArithmeticSpec F) {b : Bool // b = foldConsistent ω s hs w α q z i} := do
  let p ← Arithmetic.interpolateNodal (Array.ofFn (fiberPoint ω s hs z i))
    (Array.ofFn fun t => w i (fiberPoint ω s hs z i t)) (2 ^ (s i : ℕ))
  let y ← Arithmetic.evalRawHorner p.val.val (α i)
  let next ← nextValueProgram ω s w q z i
  let b ← Arithmetic.eq y.val next.val
  pure ⟨b.val, by
    rw [b.property, y.property, CPolynomial.Raw.eval_val, p.property, next.property]
    simp only [getD_ofFn]
    rfl⟩

/-- The fold check returns `foldConsistent ω s hs w α q z i`. -/
theorem profileArithmetic_foldCheckProgram_fst (w : Fin (k + 1) → F → F) (α : Fin (k + 1) → F)
    (q : CPolynomial F) (z : Fin (2 ^ n)) (i : Fin (k + 1)) :
    (profileArithmetic (foldCheckProgram ω s hs w α q z i)).1.val =
      foldConsistent ω s hs w α q z i :=
  profileArithmetic_certified_val _

/-- **The budget of a fold check** at the level `i`, for a final polynomial of at most `e`
coefficients: `nodalInterpolationProfileBound (2 ^ s i)` for the interpolation,
`linearPassProfile (2 ^ s i)` for the Horner evaluation of the interpolant, `linearPassProfile e`
for the Horner evaluation of the final polynomial at the last level, and one equality test. -/
def foldCheckBound (e : ℕ) (i : Fin (k + 1)) : ArithmeticCost :=
  Arithmetic.nodalInterpolationProfileBound (2 ^ (s i : ℕ)) +
    Arithmetic.linearPassProfile (2 ^ (s i : ℕ)) +
    (if (i : ℕ) < k then 0 else Arithmetic.linearPassProfile e) +
    Pi.single ArithmeticCostKind.eq 1

omit [Field F] [DecidableEq F] in
/-- An equality test costs one equality test. -/
private theorem arithmeticCost_eq (a b : F) :
    arithmeticCost (ArithmeticOp.eq a b) = Pi.single ArithmeticCostKind.eq 1 := by
  funext kind
  cases kind <;> simp [arithmeticCost, ArithmeticOp.costKind]

/-- The next value costs nothing below the last level, and one Horner evaluation of `q` at the
last level. -/
private theorem profileArithmetic_nextValueProgram_le (w : Fin (k + 1) → F → F)
    (q : CPolynomial F) (z : Fin (2 ^ n)) (i : Fin (k + 1)) {e : ℕ} (hq : q.val.size ≤ e) :
    (profileArithmetic (nextValueProgram ω s w q z i)).2 ≤
      if (i : ℕ) < k then 0 else Arithmetic.linearPassProfile e := by
  intro kind
  by_cases h : (i : ℕ) < k
  · simp [nextValueProgram, h]
  · simp only [nextValueProgram, h, dite_false, ite_false, profileArithmetic_bind_certified,
      profileArithmetic_pure, add_zero]
    rw [Arithmetic.profileArithmetic_evalRawHorner]
    exact Arithmetic.linearPassProfile_mono hq kind

/-- **The cost of a fold check.** For a final polynomial `q` of at most `e` coefficients, the fold
check at the level `i` costs at most `foldCheckBound s e i`. -/
theorem profileArithmetic_foldCheckProgram_le (w : Fin (k + 1) → F → F) (α : Fin (k + 1) → F)
    (q : CPolynomial F) (z : Fin (2 ^ n)) (i : Fin (k + 1)) {e : ℕ} (hq : q.val.size ≤ e) :
    (profileArithmetic (foldCheckProgram ω s hs w α q z i)).2 ≤ foldCheckBound s e i := by
  intro kind
  have hnext : (profileArithmetic (nextValueProgram ω s w q z i)).2 kind ≤
      (if (i : ℕ) < k then 0 else Arithmetic.linearPassProfile e) kind :=
    profileArithmetic_nextValueProgram_le ω s w q z i hq kind
  have hsize : (CPolynomial.CLagrange.interpolate Finset.univ
      (fun t : Fin (2 ^ (s i : ℕ)) => (Array.ofFn (fiberPoint ω s hs z i))[t.val]?.getD 0)
      (fun t => (Array.ofFn fun t => w i (fiberPoint ω s hs z i t))[t.val]?.getD 0)).val.size ≤
      2 ^ (s i : ℕ) := by
    simpa only [getD_ofFn] using size_interpolate_le (fiberPoint_injective ω s hs z i)
      (fun t => w i (fiberPoint ω s hs z i t))
  have hhorner : Arithmetic.linearPassProfile _ kind ≤
      Arithmetic.linearPassProfile (2 ^ (s i : ℕ)) kind :=
    Arithmetic.linearPassProfile_mono hsize kind
  have hinterp := Arithmetic.profileArithmetic_interpolateNodal_le
    (Array.ofFn (fiberPoint ω s hs z i)) (Array.ofFn fun t => w i (fiberPoint ω s hs z i t))
    (2 ^ (s i : ℕ)) kind
  simp only [foldCheckProgram, profileArithmetic_bind_certified, profileArithmetic_eq,
    profileArithmetic_pure, arithmeticCost_eq, Pi.add_apply, add_zero, foldCheckBound]
  rw [Arithmetic.profileArithmetic_evalRawHorner]
  omega

/-! ### The scan -/

/-- **The check of one position** as a program: the fold checks at the levels `0, …, k`, in order,
stopping at the first that fails. It returns the predicate of `selectedPositions`. -/
def positionCheckProgram (w : Fin (k + 1) → F → F) (α : Fin (k + 1) → F) (q : CPolynomial F)
    (z : Fin (2 ^ n)) :
    OracleComp (ArithmeticSpec F)
      {b : Bool // b = (List.finRange (k + 1)).all fun i => foldConsistent ω s hs w α q z i} :=
  allProgram _ (foldCheckProgram ω s hs w α q z) (List.finRange (k + 1))

/-- **The scan as a program.** It tests the positions in index order with `positionCheckProgram`
and stops once it has kept `2 ^ (∑ j, s j) * d` of them, as `takeFilterFin` does. It returns
`selectedPositions ω s hs d w α q`. -/
def scanProgram (w : Fin (k + 1) → F → F) (α : Fin (k + 1) → F) (q : CPolynomial F) :
    OracleComp (ArithmeticSpec F)
      {zs : List (Fin (2 ^ n)) // zs = selectedPositions ω s hs d w α q} :=
  takeFilterFromProgram _ (positionCheckProgram ω s hs w α q) (2 ^ (∑ j, (s j : ℕ)) * d) 0 (2 ^ n)

/-- The scan returns `selectedPositions ω s hs d w α q`. -/
theorem profileArithmetic_scanProgram_fst (w : Fin (k + 1) → F → F) (α : Fin (k + 1) → F)
    (q : CPolynomial F) :
    (profileArithmetic (scanProgram ω s hs d w α q)).1.val = selectedPositions ω s hs d w α q :=
  profileArithmetic_certified_val _

variable (n) in
/-- **The budget of the scan**, for a final polynomial of at most `e` coefficients: `2 ^ n`
positions, each charged the fold checks at all `k + 1` levels. -/
def scanBound (e : ℕ) : ArithmeticCost :=
  2 ^ n • ∑ i, foldCheckBound s e i

/-- **The cost of the scan.** For a final polynomial `q` of at most `e` coefficients, the scan
costs at most `scanBound n s e`: it tests at most `2 ^ n` positions, with at most `k + 1` fold
checks at each. -/
theorem profileArithmetic_scanProgram_le (w : Fin (k + 1) → F → F) (α : Fin (k + 1) → F)
    (q : CPolynomial F) {e : ℕ} (hq : q.val.size ≤ e) :
    (profileArithmetic (scanProgram ω s hs d w α q)).2 ≤ scanBound n s e := by
  refine profileArithmetic_takeFilterFromProgram_le _ _ _ (fun z => ?_) _ _ _
  rw [Fin.sum_univ_def]
  exact profileArithmetic_allProgram_le _ _ _
    (fun i => profileArithmetic_foldCheckProgram_le ω s hs w α q z i hq) _

/-! ### The extractor -/

/-- **The FRI extractor as a program.** It runs the scan (`scanProgram`) and interpolates the
input word `w 0` at the points `ω z` of the kept positions with `interpolateNodal`, as
`extractPolynomial` does. It returns `extractPolynomial ω s hs d w α q`. -/
def extractProgram (w : Fin (k + 1) → F → F) (α : Fin (k + 1) → F) (q : CPolynomial F) :
    OracleComp (ArithmeticSpec F) {p : CPolynomial F // p = extractPolynomial ω s hs d w α q} := do
  let zs ← scanProgram ω s hs d w α q
  let p ← Arithmetic.interpolateNodal (zs.val.map fun z => ω z).toArray
    (zs.val.map fun z => w 0 (ω z)).toArray zs.val.length
  pure ⟨p.val, by rw [p.property, extractPolynomial, profileArithmetic_certified_fst, zs.property]⟩

/-- The extractor program returns `extractPolynomial ω s hs d w α q`. -/
theorem profileArithmetic_extractProgram_fst (w : Fin (k + 1) → F → F) (α : Fin (k + 1) → F)
    (q : CPolynomial F) :
    (profileArithmetic (extractProgram ω s hs d w α q)).1.val = extractPolynomial ω s hs d w α q :=
  profileArithmetic_certified_val _

variable (n) in
/-- **The budget of the extractor**, for a final polynomial of at most `e` coefficients: the scan
budget `scanBound n s e` plus the interpolation budget `nodalInterpolationProfileBoundUpTo D` on
at most `D = 2 ^ (∑ j, s j) * d` nodes. -/
def extractCostBound (e : ℕ) : ArithmeticCost :=
  scanBound n s e + Arithmetic.nodalInterpolationProfileBoundUpTo (2 ^ (∑ j, (s j : ℕ)) * d)

/-- **The cost of the extractor.** For a final polynomial `q` of at most `e` coefficients, the
extractor program costs at most `extractCostBound n s d e`, for each kind of instruction. -/
theorem profileArithmetic_extractProgram_le (w : Fin (k + 1) → F → F) (α : Fin (k + 1) → F)
    (q : CPolynomial F) {e : ℕ} (hq : q.val.size ≤ e) :
    (profileArithmetic (extractProgram ω s hs d w α q)).2 ≤ extractCostBound n s d e := by
  intro kind
  have hscan : (profileArithmetic (scanProgram ω s hs d w α q)).2 kind ≤ scanBound n s e kind :=
    profileArithmetic_scanProgram_le ω s hs d w α q hq kind
  have hlen := length_selectedPositions_le ω s hs d w α q
  have hinterp := Arithmetic.profileArithmetic_interpolateNodal_le
    ((selectedPositions ω s hs d w α q).map fun z => ω z).toArray
    ((selectedPositions ω s hs d w α q).map fun z => w 0 (ω z)).toArray
    (selectedPositions ω s hs d w α q).length kind
  have hupTo : Arithmetic.nodalInterpolationProfileBound _ kind ≤
      Arithmetic.nodalInterpolationProfileBoundUpTo (2 ^ (∑ j, (s j : ℕ)) * d) kind :=
    Arithmetic.nodalInterpolationProfileBound_le_upTo hlen kind
  simp only [extractProgram, profileArithmetic_bind_certified, profileArithmetic_pure,
    Pi.add_apply, add_zero, extractCostBound]
  omega

/-- **The cost of the extractor at a final polynomial of degree less than `d`.** Such a polynomial
passes the degree check of the final fold, and the extractor program costs at most
`extractCostBound n s d d`. -/
theorem profileArithmetic_extractProgram_le_of_natDegree_lt (w : Fin (k + 1) → F → F)
    (α : Fin (k + 1) → F) (q : CPolynomial F) (hq : q.natDegree < (d : ℕ)) :
    (profileArithmetic (extractProgram ω s hs d w α q)).2 ≤ extractCostBound n s d d :=
  profileArithmetic_extractProgram_le ω s hs d w α q (CPolynomial.size_le_of_natDegree_lt q hq)

/-! ### The closed form -/

/-- Below its last level, a sum over `Fin (k + 1)` that is `0` except at the last level is its
value there. -/
private theorem sum_last_level (k a : ℕ) :
    (∑ i : Fin (k + 1), if (i : ℕ) < k then 0 else a) = a := by
  rw [Fin.sum_univ_castSucc]
  simp

/-- **The closed form of the extractor's field operations.** Let `M` be a common upper bound on
the fiber sizes `2 ^ s j`, for example `M = 2 ^ (max_j s j)`, and let the final polynomial have at
most `e` coefficients. Then the budget `extractCostBound n s d e` allows at most
`2 ^ n * ((k + 1) * (8 * M ^ 2 + M + 1) + e) + 8 * D ^ 2` additions, and as many subtractions,
multiplications, inversions and equality tests, where `D = 2 ^ (∑ j, s j) * d`.

The bound charges every one of the `2 ^ n` positions all `k + 1` fold checks and the evaluation of
the final polynomial, while the scan stops at a position's first failing check and after `D` kept
positions. It charges every level the common bound `M`. Each fold check is charged `8 * M ^ 2` for
the interpolation, `M` for the evaluation of the interpolant and one equality test. The term
`8 * D ^ 2` budgets the final interpolation through the cap `D` on the number of kept positions.
The factor `8` is the one of `nodalInterpolationProfileBound_le_eight_mul_sq`, which covers the
additions of the nodal method and the Lagrange-basis fallback below four nodes, and it is used for
all five coordinates. -/
theorem extractCostBound_le (e M : ℕ) (hM : ∀ j, 2 ^ (s j : ℕ) ≤ M) {kind : ArithmeticCostKind}
    (hkind : kind ∈ [.add, .sub, .mul, .inv, .eq]) :
    extractCostBound n s d e kind ≤
      2 ^ n * ((k + 1) * (8 * M ^ 2 + M + 1) + e) + 8 * (2 ^ (∑ j, (s j : ℕ)) * d) ^ 2 := by
  have hcheck : ∀ i, foldCheckBound s e i kind ≤
      (8 * M ^ 2 + M + 1) + if (i : ℕ) < k then 0 else e := by
    intro i
    have hinterp := Arithmetic.nodalInterpolationProfileBound_le_eight_mul_sq
      (2 ^ (s i : ℕ)) hkind
    have hsq : 8 * (2 ^ (s i : ℕ)) ^ 2 ≤ 8 * M ^ 2 :=
      Nat.mul_le_mul_left 8 (Nat.pow_le_pow_left (hM i) 2)
    have hMi := hM i
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hkind
    simp only [foldCheckBound, Pi.add_apply]
    split_ifs <;>
      rcases hkind with rfl | rfl | rfl | rfl | rfl <;>
      simp [Arithmetic.linearPassProfile] at hinterp ⊢ <;> omega
  have hsum : (∑ i, foldCheckBound s e i) kind ≤ (k + 1) * (8 * M ^ 2 + M + 1) + e := by
    rw [Finset.sum_apply]
    refine (Finset.sum_le_sum fun i _ => hcheck i).trans_eq ?_
    rw [Finset.sum_add_distrib, sum_last_level, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul]
  have hupTo := Arithmetic.nodalInterpolationProfileBoundUpTo_le_eight_mul_sq
    (2 ^ (∑ j, (s j : ℕ)) * d) hkind
  simp only [extractCostBound, scanBound, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  exact Nat.add_le_add (Nat.mul_le_mul_left _ hsum) hupTo

/-! ### The budgeted program -/

variable (F k) in
/-- **The extractor's inputs with a final polynomial of at most `e` coefficients**: the committed
words `w`, the fold challenges `α` and the final polynomial `q`, with `q.val.size ≤ e`. -/
abbrev ExtractorInput (e : ℕ) : Type :=
  {x : (Fin (k + 1) → F → F) × (Fin (k + 1) → F) × CPolynomial F // x.2.2.val.size ≤ e}

/-- **The FRI extractor as a budgeted program.** On the inputs `(w, α, q)` whose final polynomial
has at most `e` coefficients, the measured program of `extractProgram` realizes
`extractPolynomial ω s hs d w α q`, and every execution path costs at most
`extractCostBound n s d e`. -/
def extractBudgetedProgram (e : ℕ) :
    BudgetedProgram
      (fun x : ExtractorInput F k e => extractPolynomial ω s hs d x.1.1 x.1.2.1 x.1.2.2)
      ArithmeticCost :=
  arithmeticBudgetedProgram _ (fun x => extractProgram ω s hs d x.1.1 x.1.2.1 x.1.2.2)
    (extractCostBound n s d e)
    fun x => profileArithmetic_extractProgram_le ω s hs d x.1.1 x.1.2.1 x.1.2.2 x.2

/-- The budget of `extractBudgetedProgram` is `extractCostBound n s d e`. -/
@[simp]
theorem extractBudgetedProgram_budget (e : ℕ) :
    (extractBudgetedProgram ω s hs d e).budget = extractCostBound n s d e :=
  rfl

end Fri.Choreo
