/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import ArkLib.ProofSystem.Whir.Constrained
public import ArkLib.ProofSystem.Whir.FoldingRound.Scalar
public import ArkLib.ProofSystem.Whir.Protocol.Security
public import ArkLib.Data.CodingTheory.Basic.BlockRelDistance
public import ArkLib.Data.CodingTheory.ProximityGap.Folding
public import VCVio.OracleComp.QueryTracking.RunLog

/-!
# The fiber chart of a smooth domain

[ACFY24] commits to a Reed–Solomon codeword `f` on a smooth domain `L` of size `2 ^ (k + n)` and
reads it in blocks: the block of `z ∈ L ^ (2 ^ k)` is the fiber of the map `x ↦ x ^ (2 ^ k)` over
`z`. The generic WHIR protocol instead commits to an interleaved word: a column of `2 ^ k` row
values at every position of a domain of size `2 ^ n`. This file relates the two views.

The index `y + 2 ^ n * j` of the smooth domain is point `j` of the fiber over position `y` of the
folded domain `L ^ (2 ^ k)`. The fiber points are `x₀ ζ ^ j` for a primitive `2 ^ k`-th root of
unity `ζ`, so the `2 ^ k` values of `f` on a fiber determine a polynomial of degree below `2 ^ k`
by an inverse discrete Fourier transform. The column of the interleaved word at `y` lists the
coefficients of that polynomial in the basis of the multilinear encoding. On a codeword of the
`powMultilinear` encoding with `k + c` bits, the chart gives the interleaved word of the same
message under the `powMultilinear` encoding of the folded domain with `c` bits.

All maps of the chart are computable. The oracle implementation queries each index in the
fiber once. It pairs opposite roots at each round and interpolates at a bit of the requested
row index. Interpolating instead at the verifier's field challenges gives the folded value.

## Main definitions

* `Whir.FiberChart.fiberIdx y j`: point `j` of the fiber over position `y`, as an index of the
  smooth domain.
* `Whir.FiberChart.foldedDomain D`: the folded domain `D ^ (2 ^ k)`, a smooth domain of size
  `2 ^ n`.
* `Whir.FiberChart.smoothCode D c` and `Whir.FiberChart.foldedCode D c`: the `powMultilinear`
  codes on the smooth and the folded domain.
* `Whir.FiberChart.fiberWord D f`: the interleaved word of a word `f` on the smooth domain.
* `Whir.FiberChart.fiberOracleMap D` implements each column query by smooth-word queries.
* `Whir.FiberChart.fiberButterfly D y` computes a column from the ordered fiber at `y`.
* `Whir.FiberChart.smoothWord D o`: the word on the smooth domain of an interleaved word `o`.
* `Whir.FiberChart.fiberAgreement D f g`: the number of fibers on which `f` and `g` agree.
* `Whir.FiberChart.SmoothRel D c A`: the input relation of WHIR on the smooth domain, stated with
  the constrained Reed–Solomon code.

## Main statements

* `Whir.FiberChart.fiberWord_enc`: the chart maps the smooth codeword of a message to the
  interleaved word of the message on the folded domain.
* `Whir.FiberChart.fiberWord_smoothWord` and `Whir.FiberChart.smoothWord_fiberWord`: the two maps
  of the chart are inverse to each other.
* `Whir.FiberChart.fiberOracleMap_runLog` gives the exact query log for a column.
* `Whir.FiberChart.simulate_fiberOracleMap` proves that routing a computation through the
  oracle map gives the same result as running it against the interleaved word.
* `Whir.FiberChart.scalar_foldList_readFiber_eq_iteratedFoldWord` identifies the scalar
  verifier's folded query answer with iterated folding on an arbitrary smooth word.
* `Whir.FiberChart.card_agree_fiberWord`: two interleaved words agree at as many positions as the
  smooth words agree on fibers.
* `Whir.FiberChart.fiberAgreement_add_blockDistance`: the fiber agreement and the block distance
  of [ACFY24], Definition 4.17, add up to `2 ^ n`.
* `Whir.FiberChart.whirInRel_fiberWord_iff_constrained`: the input relation of WHIR on the chart
  of `f` holds exactly when the smooth codeword of the message lies in the constrained
  Reed–Solomon code ([ACFY24], Definition 4.5) and agrees with `f` on at least `A` fibers.
* `Whir.FiberChart.exists_whirInRel_full_iff`: at threshold `2 ^ n`, the relation has a witness
  exactly when `f` lies in the constrained Reed–Solomon code.
* `Whir.FiberChart.mem_honestRel_fiberWord`: a word of the constrained Reed–Solomon code gives an
  honest input of WHIR on its chart.

## References

* [Arnon, G., Chiesa, A., Fenzi, G., and Yogev, E., *WHIR: Reed–Solomon Proximity Testing
    with Super-Fast Verification*][ACFY24]
-/

@[expose] public section

namespace Whir

namespace FiberChart

open Domain Finset

variable {F : Type} [Field F] {k n : ℕ}

/-! ## Indices of the fibers -/

/-- **Point `j` of the fiber over position `y`**, as the index `y + 2 ^ n * j` of the smooth
domain of size `2 ^ (k + n)`. -/
def fiberIdx (y : Fin (2 ^ n)) (j : Fin (2 ^ k)) : Fin (2 ^ (k + n)) :=
  ⟨y.val + 2 ^ n * j.val, by rw [Nat.add_comm k n]; exact row_index_lt y j⟩

/-- The position of the folded domain whose fiber contains the index `i`: `i % 2 ^ n`. -/
def fiberBase (i : Fin (2 ^ (k + n))) : Fin (2 ^ n) :=
  ⟨i.val % 2 ^ n, Nat.mod_lt _ (Nat.two_pow_pos n)⟩

/-- The place of the index `i` in its fiber: `i / 2 ^ n`. -/
def fiberPos (i : Fin (2 ^ (k + n))) : Fin (2 ^ k) :=
  ⟨i.val / 2 ^ n, by
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos n), ← pow_add]
    exact i.isLt⟩

/-- Every index is a point of the fiber over its base, at its place. -/
@[simp]
theorem fiberIdx_fiberBase_fiberPos (i : Fin (2 ^ (k + n))) :
    fiberIdx (fiberBase i) (fiberPos i) = i :=
  Fin.ext (Nat.mod_add_div i.val (2 ^ n))

/-- Point `j` of the fiber over `y` has base `y`. -/
@[simp]
theorem fiberBase_fiberIdx (y : Fin (2 ^ n)) (j : Fin (2 ^ k)) :
    fiberBase (fiberIdx y j) = y := by
  apply Fin.ext
  change (y.val + 2 ^ n * j.val) % 2 ^ n = y.val
  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt y.isLt]

/-- Point `j` of the fiber over `y` has place `j`. -/
@[simp]
theorem fiberPos_fiberIdx (y : Fin (2 ^ n)) (j : Fin (2 ^ k)) :
    fiberPos (fiberIdx y j) = j := by
  apply Fin.ext
  change (y.val + 2 ^ n * j.val) / 2 ^ n = j.val
  rw [Nat.add_mul_div_left _ _ (Nat.two_pow_pos n), Nat.div_eq_of_lt y.isLt, Nat.zero_add]

/-! ## The folded domain and the codes -/

/-- A smooth domain transported along an equality of log-sizes. -/
def castDomain {m m' : ℕ} (h : m = m') (D : SmoothCosetFftDomain m F) :
    SmoothCosetFftDomain m' F :=
  h ▸ D

/-- **The folded domain** `D ^ (2 ^ k)` of a smooth domain `D` of size `2 ^ (k + n)`: the
subdomain of `D` of log-size `n`, with points `D i ^ (2 ^ k)`. -/
def foldedDomain (D : SmoothCosetFftDomain (k + n) F) : SmoothCosetFftDomain n F :=
  castDomain (Nat.add_sub_cancel_left k n) (CosetFftDomainClass.subdomain D k)

/-- Transporting the domain preserves evaluation at the same numerical index. -/
private lemma castDomain_apply {a b : ℕ} (h : a = b) (D : SmoothCosetFftDomain a F)
    (u : Fin (2 ^ b)) (v : Fin (2 ^ a)) (hu : u.val = v.val) :
    castDomain h D u = D v := by
  subst b
  exact congrArg D (Fin.ext hu)

/-- **Position `y` of the folded domain** is the `2 ^ k`-th power of every point of the fiber
over `y`. -/
theorem foldedDomain_apply (D : SmoothCosetFftDomain (k + n) F) (y : Fin (2 ^ n))
    (j : Fin (2 ^ k)) : foldedDomain D y = D (fiberIdx y j) ^ 2 ^ k := by
  rw [← CosetFftDomainClass.pow_eq_subdomain_sqFoldMapGen]
  apply castDomain_apply
  simp [CosetFftDomainClass.sqFoldMapGen, fiberIdx, Nat.mod_eq_of_lt y.isLt]

/-- Raising a domain point to the block size gives the point at its base. -/
private lemma pow_eq_foldedDomain (D : SmoothCosetFftDomain (k + n) F)
    (i : Fin (2 ^ (k + n))) : D i ^ 2 ^ k = foldedDomain D (fiberBase i) := by
  rw [foldedDomain_apply D _ (fiberPos i), fiberIdx_fiberBase_fiberPos]

/-- **The `powMultilinear` code on the smooth domain** with `c` message bits. -/
abbrev smoothCode (D : SmoothCosetFftDomain (k + n) F) (c : ℕ) :
    EvaluableCode F c (Fin (2 ^ (k + n))) :=
  (ProductEncoding.powMultilinear (D : Fin (2 ^ (k + n)) ↪ F) c).toEvaluableCode

/-- **The `powMultilinear` encoding on the folded domain** with `c` message bits. -/
abbrev foldedEncoding (D : SmoothCosetFftDomain (k + n) F) (c : ℕ) :
    ProductEncoding F c (Fin (2 ^ n)) :=
  ProductEncoding.powMultilinear (foldedDomain D : Fin (2 ^ n) ↪ F) c

/-- **The `powMultilinear` code on the folded domain** with `c` message bits. With `k` row bits
it commits to messages of `k + c` bits. -/
abbrev foldedCode (D : SmoothCosetFftDomain (k + n) F) (c : ℕ) :
    EvaluableCode F c (Fin (2 ^ n)) :=
  (foldedEncoding D c).toEvaluableCode

/-! ## The two maps of the chart -/

/-- **Coefficient `w` of the fiber polynomial** over `y`: the coefficient of `X ^ w` of the
polynomial of degree below `2 ^ k` that takes the values of `f` on the fiber. The fiber points are
`x₀ ζ ^ j`, so the inverse discrete Fourier transform gives it as
`2⁻ᵏ ∑ⱼ f(xⱼ) xⱼ⁻ʷ`. -/
def fiberCoeff (D : SmoothCosetFftDomain (k + n) F) (f : Fin (2 ^ (k + n)) → F)
    (y : Fin (2 ^ n)) (w : Fin (2 ^ k)) : F :=
  ((2 ^ k : ℕ) : F)⁻¹ * ∑ j : Fin (2 ^ k), f (fiberIdx y j) * (D (fiberIdx y j) ^ w.val)⁻¹

/-- **The interleaved word of a smooth word.** The column at `y` lists the coefficients of the
fiber polynomial over `y` in the basis `∏ₗ (bₗ ? X ^ (2 ^ l) : 1 - X ^ (2 ^ l))` of the multilinear
encoding: entry `u` is the sum of the monomial coefficients `w` whose bits are among those of
`u`. -/
def fiberWord (D : SmoothCosetFftDomain (k + n) F) (f : Fin (2 ^ (k + n)) → F) :
    Fin (2 ^ n) → Fin (2 ^ k) → F :=
  fun y u => ∑ w ∈ univ.filter (fun w : Fin (2 ^ k) => w.val &&& u.val = w.val),
    fiberCoeff D f y w

/-- **The smooth word of an interleaved word.** Its value at the index `i` is the column at the
base of `i`, folded at the powers `D i ^ (2 ^ l)` of the point of `i`. -/
def smoothWord (D : SmoothCosetFftDomain (k + n) F) (o : Fin (2 ^ n) → Fin (2 ^ k) → F) :
    Fin (2 ^ (k + n)) → F :=
  fun i => foldColumn (fun l : Fin k => D i ^ 2 ^ (l : ℕ)) (o (fiberBase i))

/-- **The smooth word of an interleaved codeword** is the smooth codeword of the same message:
folding the column at `y` at the powers of a fiber point evaluates the message there. -/
theorem smoothWord_interleavedWord (D : SmoothCosetFftDomain (k + n) F) {c : ℕ}
    (m : Fin (2 ^ (k + c)) → F) :
    smoothWord D ((foldedCode D c).interleavedWord k m) = (smoothCode D (k + c)).enc m := by
  funext i
  rw [smoothWord, EvaluableCode.foldColumn_interleavedWord]
  unfold foldedCode foldedEncoding smoothCode
  rw [ProductEncoding.powMultilinear_enc_apply, ProductEncoding.powMultilinear_enc_apply,
    tableEval_foldRows]
  congr 1
  funext l
  refine Fin.addCases (fun j => ?_) (fun j => ?_) l
  · rw [Fin.append_left]
    rfl
  · rw [Fin.append_right]
    change foldedDomain D (fiberBase i) ^ 2 ^ j.val = D i ^ 2 ^ (k + j.val)
    rw [← pow_eq_foldedDomain, ← pow_mul, ← pow_add]

/-- The indicator that the bits of `w` occur in the input represents the monomial `X ^ w`
when the variables are successive squares of `x`. -/
private lemma tableEval_mask (x : F) (w : ℕ) (hw : w < 2 ^ k) :
    tableEval (fun u : Fin (2 ^ k) => if w &&& u.val = w then (1 : F) else 0)
      (fun l => x ^ 2 ^ l.val) = x ^ w := by
  induction k generalizing x w with
  | zero =>
    have : w = 0 := by simpa using hw
    subst w
    simp [tableEval, eqKernel]
  | succ k ih =>
    have hp : (fun l : Fin (k + 1) => x ^ 2 ^ l.val) =
        Fin.cons x (fun l : Fin k => (x ^ 2) ^ 2 ^ l.val) := by
      funext l
      cases l using Fin.cases with
      | zero => simp
      | succ l => simp [pow_succ', pow_mul]
    rw [hp, ← tableEval_partialEvalLow]
    rw [pow_succ] at hw
    obtain ⟨v, hv, he⟩ : ∃ v < 2 ^ k, w = 2 * v ∨ w = 2 * v + 1 :=
      ⟨w / 2, by omega, by omega⟩
    let T := fun u : Fin (2 ^ k) => if v &&& u.val = v then (1 : F) else 0
    have ht : tableEval T (fun l => (x ^ 2) ^ 2 ^ l.val) = (x ^ 2) ^ v := ih _ _ hv
    rcases he with rfl | rfl
    · rw [← pow_mul] at ht
      refine Eq.trans (congrArg (fun t => tableEval t _) ?_) ht
      funext u
      simp only [partialEvalLow, T, ← Nat.bit_true_apply]
      simp only [← Nat.bit_false_apply, Nat.land_bit]
      simp [Nat.bit_false_apply]
      split <;> ring
    · rw [pow_succ' x (2 * v), pow_mul x, ← ht, ← tableEval_smul]
      congr 1
      funext u
      simp only [partialEvalLow, T, Pi.smul_apply, smul_eq_mul, ← Nat.bit_true_apply]
      simp only [← Nat.bit_false_apply, Nat.land_bit]
      have hne : 2 * (v &&& u.val) ≠ 2 * v + 1 := by omega
      simp [Nat.bit_false_apply, Nat.bit_true_apply, hne]

/-- Folding a column of the chart at the powers of `x` evaluates its fiber polynomial. -/
private lemma foldColumn_fiberWord (D : SmoothCosetFftDomain (k + n) F)
    (f : Fin (2 ^ (k + n)) → F) (y : Fin (2 ^ n)) (x : F) :
    foldColumn (fun l : Fin k => x ^ 2 ^ l.val) (fiberWord D f y) =
      ∑ w : Fin (2 ^ k), fiberCoeff D f y w * x ^ w.val := by
  have he : fiberWord D f y = ∑ w : Fin (2 ^ k), fiberCoeff D f y w •
      (fun u : Fin (2 ^ k) => if w.val &&& u.val = w.val then (1 : F) else 0) := by
    funext u
    simp [fiberWord, sum_filter]
  rw [foldColumn, he, tableEval_sum]
  exact sum_congr rfl fun w _ => by rw [tableEval_smul, tableEval_mask x w.val w.isLt]

/-- The sum of powers of a ratio vanishes for distinct points in the same fiber. -/
private lemma sum_ratio_pow (D : SmoothCosetFftDomain (k + n) F)
    (y : Fin (2 ^ n)) (i j : Fin (2 ^ k)) (hne : j ≠ i) :
    ∑ w : Fin (2 ^ k), (D (fiberIdx y i) / D (fiberIdx y j)) ^ w.val = 0 := by
  have hj := CosetFftDomainClass.ne_zero D (fiberIdx y j)
  have hr : D (fiberIdx y i) / D (fiberIdx y j) ≠ 1 := by
    intro h
    have he := CosetFftDomainClass.injective D ((div_eq_one_iff_eq hj).mp h)
    exact hne (by simpa using congrArg fiberPos he.symm)
  rw [Fin.sum_univ_eq_sum_range (fun w => (D (fiberIdx y i) / D (fiberIdx y j)) ^ w)]
  apply (mul_eq_zero.mp _).resolve_right (sub_ne_zero.mpr hr)
  rw [geom_sum_mul, div_pow, ← foldedDomain_apply, ← foldedDomain_apply,
    div_self (CosetFftDomainClass.ne_zero _ _), sub_self]

/-- The inverse Fourier coefficients interpolate the original word on each fiber. -/
private lemma foldColumn_fiberWord_apply (D : SmoothCosetFftDomain (k + n) F)
    (f : Fin (2 ^ (k + n)) → F) (y : Fin (2 ^ n)) (i : Fin (2 ^ k)) :
    foldColumn (fun l : Fin k => D (fiberIdx y i) ^ 2 ^ l.val) (fiberWord D f y) =
      f (fiberIdx y i) := by
  have hn : ((2 ^ k : ℕ) : F) ≠ 0 := by
    by_cases hk : k = 0
    · simp [hk]
    have : NeZero (k + n) := ⟨by omega⟩
    rw [Nat.cast_pow, Nat.cast_ofNat]
    exact pow_ne_zero _ (CosetFftDomainClass.domain_implies_2_ne_0 D)
  rw [foldColumn_fiberWord]
  unfold fiberCoeff
  simp only [mul_assoc, sum_mul, ← mul_sum]
  rw [sum_comm]
  have hterm (j : Fin (2 ^ k)) (w : Fin (2 ^ k)) :
      (D (fiberIdx y j) ^ w.val)⁻¹ * D (fiberIdx y i) ^ w.val =
        (D (fiberIdx y i) / D (fiberIdx y j)) ^ w.val := by
    rw [div_pow, div_eq_mul_inv, mul_comm]
  simp only [hterm, ← mul_sum]
  rw [sum_eq_single i]
  · simp only [div_self (CosetFftDomainClass.ne_zero D _), one_pow, sum_const, card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one]
    rw [mul_comm (f _), inv_mul_cancel_left₀ hn]
  · intro j _ hne
    rw [sum_ratio_pow D y i j hne, mul_zero]
  · simp

/-- **The chart inverts `smoothWord`.** A column of `2 ^ k` values is determined by its folds at
the `2 ^ k` points of a fiber. -/
theorem fiberWord_smoothWord (D : SmoothCosetFftDomain (k + n) F)
    (o : Fin (2 ^ n) → Fin (2 ^ k) → F) : fiberWord D (smoothWord D o) = o := by
  funext y
  let dom : Fin (2 ^ k) ↪ F :=
    ⟨fun i => D (fiberIdx y i), fun _ _ h => by
      simpa using congrArg fiberPos (CosetFftDomainClass.injective D h)⟩
  apply (ProductEncoding.powMultilinear dom k).enc_injective (by rw [Fintype.card_fin])
  funext i
  rw [ProductEncoding.powMultilinear_enc_apply, ProductEncoding.powMultilinear_enc_apply]
  have h := foldColumn_fiberWord_apply D (smoothWord D o) y i
  rw [smoothWord, fiberBase_fiberIdx] at h
  exact h

/-- **`smoothWord` inverts the chart.** The fiber polynomial takes the values of `f` on the
fiber. -/
theorem smoothWord_fiberWord (D : SmoothCosetFftDomain (k + n) F) (f : Fin (2 ^ (k + n)) → F) :
    smoothWord D (fiberWord D f) = f := by
  funext i
  have h := foldColumn_fiberWord_apply D f (fiberBase i) (fiberPos i)
  rw [fiberIdx_fiberBase_fiberPos] at h
  exact h

/-- **Exact encoding equivalence.** The chart maps the smooth codeword of a message `m` of
`k + c` bits to the interleaved word of `m` on the folded domain with `k` row bits. -/
theorem fiberWord_enc (D : SmoothCosetFftDomain (k + n) F) {c : ℕ}
    (m : Fin (2 ^ (k + c)) → F) :
    fiberWord D ((smoothCode D (k + c)).enc m) = (foldedCode D c).interleavedWord k m := by
  rw [← smoothWord_interleavedWord, fiberWord_smoothWord]

/-- **Honest inputs from the constrained Reed–Solomon code.** For `c ≤ n`, a word `f` of the
constrained Reed–Solomon code of a claim is the smooth codeword of a message whose chart is an
honest input of WHIR: the claim holds, the rows have degree below `2 ^ c`, and the chart of `f`
is the interleaved word of the message. -/
theorem mem_honestRel_fiberWord (D : SmoothCosetFftDomain (k + n) F) {c : ℕ} (hc : c ≤ n)
    (cl : LinearClaim F (k + c)) {f : Fin (2 ^ (k + n)) → F}
    (hf : f ∈ ReedSolomon.constrainedCode D (k + c) (linearWeightPoly cl.weight) cl.value) :
    ∃ m, f = (smoothCode D (k + c)).enc m ∧
      ((cl, fiberWord D f), m) ∈ honestRel (foldedCode D c) k (2 ^ c) := by
  obtain ⟨m, rfl, h⟩ := (mem_constrainedCode_iff D (by omega) _ _ f).1 hf
  exact ⟨m, rfl, h, rowsSupportLT_two_pow k m, fiberWord_enc D m⟩

/-! ## Agreement -/

/-- **Agreement of columns is agreement on fibers.** The columns of the charts of `f` and `g` at
`y` are equal exactly when `f` and `g` agree on the fiber over `y`. -/
theorem fiberWord_apply_eq_iff (D : SmoothCosetFftDomain (k + n) F)
    (f g : Fin (2 ^ (k + n)) → F) (y : Fin (2 ^ n)) :
    fiberWord D f y = fiberWord D g y ↔ ∀ j, f (fiberIdx y j) = g (fiberIdx y j) := by
  constructor
  · intro h j
    have h' := congrFun (smoothWord_fiberWord D f) (fiberIdx y j)
    have h'' := congrFun (smoothWord_fiberWord D g) (fiberIdx y j)
    rw [← h', ← h'']
    simp only [smoothWord, fiberBase_fiberIdx, h]
  · intro h
    funext u
    simp only [fiberWord, fiberCoeff, h]

/-! ## The indexed butterfly -/

section Butterfly

variable {N : ℕ}

/-- The first of the two roots of the point at index `i`. -/
def butterflyLeft (i : Fin (2 ^ (N - 1))) : Fin (2 ^ N) :=
  ⟨i.val, i.isLt.trans_le (Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _))⟩

/-- The opposite root lies half a domain away. -/
def butterflyRight (h : 0 < N) (i : Fin (2 ^ (N - 1))) : Fin (2 ^ N) :=
  ⟨i.val + 2 ^ (N - 1), by
    have hn : 2 ^ N = 2 ^ (N - 1) * 2 := by rw [← pow_succ, Nat.sub_add_cancel h]
    omega⟩

private lemma roots_ne (h : 0 < N) (i : Fin (2 ^ (N - 1))) :
    butterflyLeft i ≠ butterflyRight h i := by
  simp [butterflyLeft, butterflyRight]

private lemma roots_sq (D : SmoothCosetFftDomain N F) (h : 0 < N)
    (i : Fin (2 ^ (N - 1))) :
    D (butterflyLeft i) ^ 2 = D.subdomain 1 i ∧
      D (butterflyRight h i) ^ 2 = D.subdomain 1 i := by
  have he (j : Fin (2 ^ N)) (hj : j.val % 2 ^ (N - 1) = i.val) :
      D j ^ 2 = D.subdomain 1 i := by
    have hi : CosetFftDomainClass.sqFoldMapGen (i := 1) j = i := Fin.ext hj
    simpa only [hi, pow_one] using
      (CosetFftDomainClass.pow_eq_subdomain_sqFoldMapGen (ω := D) (i := 1) j).symm
  exact ⟨he _ (Nat.mod_eq_of_lt i.isLt), he _ (by simp [butterflyRight, Nat.mod_eq_of_lt i.isLt])⟩

/-- Evaluate a sequence of binary folds by pairing indices from the two halves of each domain. -/
def butterfly (D : SmoothCosetFftDomain N F) (f : Fin (2 ^ N) → F) :
    (m : ℕ) → m ≤ N → (Fin m → F) → Fin (2 ^ (N - m)) → F
  | 0, _, _, i => f i
  | m + 1, hm, α, i =>
    let h : 0 < N - m := by omega
    let prev := butterfly D f m (by omega) (fun j => α j.castSucc)
    let a := prev (butterflyLeft i)
    let b := prev (butterflyRight h i)
    (a + b) / 2 + α (Fin.last m) * ((a - b) / (2 * D.subdomain m (butterflyLeft i)))

private theorem butterfly_eq [DecidableEq F] (D : SmoothCosetFftDomain N F)
    (f : Fin (2 ^ N) → F) {m : ℕ} (hm : m ≤ N) (α : Fin m → F) :
    butterfly D f m hm α = ProximityGap.iteratedFoldWord D f m α := by
  induction m with
  | zero => rfl
  | succ m ih =>
    funext i
    have h : 0 < N - m := by omega
    obtain ⟨hl, hr⟩ := roots_sq (D.subdomain m) h i
    rw [ProximityGap.iteratedFoldWord_succ',
      ProximityGap.foldWord_k_1_of_sq_roots (roots_ne h i) hl hr, butterfly, ih]

/-- Interpolating at one coordinate leaves all other coordinates fixed. -/
private theorem tableEval_pair (T : Fin (2 ^ k) → F) (r u v : Fin k → F) (l : Fin k)
    {x : F} (hx : x ≠ 0) (htwo : (2 : F) ≠ 0) (hu : u l = x) (hv : v l = -x)
    (h : ∀ j, j ≠ l → u j = r j ∧ v j = r j) :
    (tableEval T u + tableEval T v) / 2 +
      r l * ((tableEval T u - tableEval T v) / (2 * x)) = tableEval T r := by
  unfold tableEval
  rw [← sum_add_distrib, ← sum_sub_distrib, sum_div, sum_div, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun b _ => ?_
  let p (z : Fin k → F) (i : Fin k) := bitsOf b i * z i + (1 - bitsOf b i) * (1 - z i)
  let w := ∏ i ∈ univ.erase l, p r i
  have he (z : Fin k → F) (hz : ∀ i, i ≠ l → z i = r i) :
      eqKernel (bitsOf b) z = p z l * w := by
    rw [eqKernel, ← mul_prod_erase univ (p z) (mem_univ l)]
    exact congrArg (p z l * ·) (prod_congr rfl fun i hi => by
      simp only [p, hz i (mem_erase.mp hi).1])
  rw [he u (fun i hi => (h i hi).1), he v (fun i hi => (h i hi).2), he r (fun _ _ => rfl)]
  simp only [p, hu, hv]
  field_simp
  ring

/-- The first `m` coordinates are challenges. The rest are successive squares of `x`. -/
private def partialPoint {m : ℕ} (α : Fin m → F) (x : F) : Fin k → F :=
  fun l => if h : l.val < m then α ⟨l.val, h⟩ else x ^ 2 ^ (l.val - m)

private theorem partialPoint_step {m : ℕ} (hm : m < k) (α : Fin (m + 1) → F)
    {x : F} (hx : x ≠ 0) (htwo : (2 : F) ≠ 0) (T : Fin (2 ^ k) → F) :
    let u : Fin k → F := partialPoint (fun j : Fin m => α j.castSucc) x
    let v : Fin k → F := partialPoint (fun j : Fin m => α j.castSucc) (-x)
    (tableEval T u + tableEval T v) / 2 +
      α (Fin.last m) * ((tableEval T u - tableEval T v) / (2 * x)) =
        tableEval T (partialPoint α (x ^ 2)) := by
  let l : Fin k := ⟨m, hm⟩
  have ha : α (Fin.last m) = partialPoint α (x ^ 2) l := by
    simp [partialPoint, l, Fin.last]
  rw [ha]
  refine tableEval_pair T _ _ _ l hx htwo (by simp [partialPoint, l])
    (by simp [partialPoint, l]) ?_
  intro j hj
  have hj' : j.val ≠ m := fun e => hj (Fin.ext e)
  by_cases h : j.val < m
  · simp only [partialPoint, dite_eq_left h, dite_eq_left (show j.val < m + 1 by omega)]
    exact ⟨rfl, rfl⟩
  · simp only [partialPoint, dite_eq_right h, dite_eq_right (show ¬ j.val < m + 1 by omega)]
    rw [show j.val - m = (j.val - (m + 1)) + 1 by omega, pow_succ', pow_mul, pow_mul, neg_sq]
    exact ⟨rfl, rfl⟩

/-- After `m` folds the remaining variables still range over powers of the current point. -/
private theorem butterfly_partial (D : SmoothCosetFftDomain (k + n) F)
    (o : Fin (2 ^ n) → Fin (2 ^ k) → F) (y : Fin (2 ^ n)) {m : ℕ} (hm : m ≤ k)
    (α : Fin m → F) (i : Fin (2 ^ (k + n - m))) (hi : i.val % 2 ^ n = y.val) :
    butterfly D (smoothWord D o) m (by omega) α i =
      tableEval (o y) (partialPoint α (D.subdomain m i)) := by
  induction m with
  | zero =>
    have hy : fiberBase i = y := Fin.ext hi
    simp [butterfly, smoothWord, hy, foldColumn]
    congr 1
  | succ m ih =>
    have h : 0 < k + n - m := by omega
    obtain ⟨hl, hr⟩ := roots_sq (D.subdomain m) h i
    have hneg : D.subdomain m (butterflyRight h i) = -D.subdomain m (butterflyLeft i) :=
      (eq_or_eq_neg_of_sq_eq_sq _ _ (hr.trans hl.symm)).resolve_left fun e =>
        roots_ne h i (CosetFftDomainClass.injective _ e.symm)
    have hr' : (butterflyRight h i).val % 2 ^ n = y.val := by
      have hd : 2 ^ n ∣ 2 ^ (k + n - m - 1) := pow_dvd_pow _ (by omega)
      rw [butterflyRight, Nat.add_mod, hi, Nat.mod_eq_zero_of_dvd hd, Nat.add_zero,
        Nat.mod_eq_of_lt y.isLt]
    have : NeZero (k + n) := ⟨by omega⟩
    rw [CosetFftDomain.subdomain_subdomain_one] at hl
    rw [butterfly]
    rw [ih (by omega) _ (butterflyLeft i) hi, ih (by omega) _ _ hr', hneg, ← hl]
    exact partialPoint_step hm α (CosetFftDomainClass.ne_zero _ _)
      (CosetFftDomainClass.domain_implies_2_ne_0 D) _

/-- Index `y` in the domain left after `k` binary folds. -/
def foldedIdx (k : ℕ) (y : Fin (2 ^ n)) : Fin (2 ^ (k + n - k)) :=
  ⟨y.val, by simp⟩

private theorem butterfly_fiberWord (D : SmoothCosetFftDomain (k + n) F)
    (f : Fin (2 ^ (k + n)) → F) (y : Fin (2 ^ n)) (α : Fin k → F) :
    butterfly D f k (by omega) α (foldedIdx k y) = foldColumn α (fiberWord D f y) := by
  have he (x : F) : partialPoint α x = (α : Fin k → F) := by
    funext l
    simp [partialPoint, l.isLt]
  have h := butterfly_partial D (fiberWord D f) y le_rfl α (foldedIdx k y)
    (Nat.mod_eq_of_lt y.isLt)
  rwa [smoothWord_fiberWord, he] at h

/-- For any smooth word and challenges, folding the column at `y` gives the iterated binary
fold at the corresponding position of the folded domain. -/
theorem foldColumn_fiberWord_eq_iteratedFoldWord [DecidableEq F]
    (D : SmoothCosetFftDomain (k + n) F) (f : Fin (2 ^ (k + n)) → F) (y : Fin (2 ^ n))
    (α : Fin k → F) :
    foldColumn α (fiberWord D f y) =
      ProximityGap.iteratedFoldWord D f k α (foldedIdx k y) := by
  rw [← butterfly_fiberWord, butterfly_eq]

/-- Given just the values in one fiber, interpolate each pair of opposite roots successively
at the bits of the requested row index. The resulting column is in multilinear coordinates. -/
def fiberButterfly (D : SmoothCosetFftDomain (k + n) F) (y : Fin (2 ^ n))
    (values : Fin (2 ^ k) → F) : Fin (2 ^ k) → F :=
  fun u => butterfly D (fun i => values (fiberPos i)) k (by omega) (bitsOf u) (foldedIdx k y)

/-- The indexed butterfly on the ordered fiber values gives the same column as the inverse
Fourier formula for the chart. -/
theorem fiberButterfly_eq (D : SmoothCosetFftDomain (k + n) F) (f : Fin (2 ^ (k + n)) → F)
    (y : Fin (2 ^ n)) :
    fiberButterfly D y (fun j => f (fiberIdx y j)) = fiberWord D f y := by
  funext u
  rw [fiberButterfly, butterfly_fiberWord, foldColumn, tableEval_bitsOf]
  exact congrFun ((fiberWord_apply_eq_iff D _ f y).mpr (fun j => by
    rw [fiberPos_fiberIdx])) u

end Butterfly

/-! ## Smooth-word queries -/

open Interactive OracleComp

/-- The smooth-word oracle answers a single evaluation index with one field element. -/
abbrev smoothBundle (F : Type) (m : ℕ) : OracleBundle :=
  OracleBundle.of (Fin (2 ^ m) → F) OracleInterface.instFunction

/-- Collect the values in increasing fiber order, then apply the indexed butterfly. -/
def readFiber (D : SmoothCosetFftDomain (k + n) F) (y : Fin (2 ^ n)) :
    OracleComp (smoothBundle F (k + n)).spec (Fin (2 ^ k) → F) :=
  fiberButterfly D y <$> Fin.mOfFn (2 ^ k) fun j =>
    liftM ((smoothBundle F (k + n)).spec.query (fiberIdx y j))

/-- Every smooth word gives the chart's answer at the requested column. -/
theorem fiberOracleMap_law (D : SmoothCosetFftDomain (k + n) F)
    (f : Fin (2 ^ (k + n)) → F) (y : Fin (2 ^ n)) :
    simulateQ ((smoothBundle F (k + n)).answer f) (readFiber D y) = fiberWord D f y := by
  rw [readFiber, simulateQ_map, simulateQ_fin_mOfFn_pure _ _ (fun j => f (fiberIdx y j))
    (fun _ => rfl)]
  exact fiberButterfly_eq D f y

/-- The oracle map from a smooth word to its interleaved chart. -/
def fiberOracleMap (D : SmoothCosetFftDomain (k + n) F) :
    OracleMap (smoothBundle F (k + n)) (wordSlot F (Fin (2 ^ n)) k).bundle where
  f := fiberWord D
  impl := ⟨readFiber D⟩
  law := fiberOracleMap_law D

private lemma flatten_singletons {β : Type} {m : ℕ} (f : Fin m → β) :
    (List.ofFn fun i => [f i]).flatten = List.ofFn f := by
  induction m with
  | zero => simp
  | succ m ih => simp [List.ofFn_succ, ih]

/-- The implementation reads each index of the fiber once, in order, and no other indices. -/
theorem fiberOracleMap_runLog (D : SmoothCosetFftDomain (k + n) F)
    (f : Fin (2 ^ (k + n)) → F) (y : Fin (2 ^ n)) :
    runLog ((smoothBundle F (k + n)).answer f) ((fiberOracleMap D).impl y) =
      List.ofFn fun j => ⟨fiberIdx y j, f (fiberIdx y j)⟩ := by
  change runLog _ (readFiber D y) = _
  simp only [readFiber, runLog_map, runLog_fin_mOfFn, runLog_query]
  exact flatten_singletons _

/-- Replacing each column query by smooth-word queries preserves the result of any computation,
including computations that choose later positions from the answers to earlier queries. -/
theorem simulate_fiberOracleMap (D : SmoothCosetFftDomain (k + n) F)
    (f : Fin (2 ^ (k + n)) → F) {α : Type}
    (program : OracleComp (wordSlot F (Fin (2 ^ n)) k).bundle.spec α) :
    simulateQ ((smoothBundle F (k + n)).answer f) (simulateQ (fiberOracleMap D).impl program) =
      simulateQ ((wordSlot F (Fin (2 ^ n)) k).bundle.answer (fiberWord D f)) program :=
  (fiberOracleMap D).simulate_eq f program

/-- Folding the column obtained from smooth queries gives the same value as folding the
whole smooth word and selecting the corresponding point. -/
theorem foldColumn_readFiber_eq_iteratedFoldWord [DecidableEq F]
    (D : SmoothCosetFftDomain (k + n) F) (f : Fin (2 ^ (k + n)) → F) (y : Fin (2 ^ n))
    (α : Fin k → F) :
    foldColumn α (Id.run (simulateQ ((smoothBundle F (k + n)).answer f)
      ((fiberOracleMap D).impl y))) =
        ProximityGap.iteratedFoldWord D f k α (foldedIdx k y) := by
  rw [(fiberOracleMap D).law]
  exact foldColumn_fiberWord_eq_iteratedFoldWord D f y α

section Scalar

variable [DecidableEq F] [Fintype F]

/-- Scalar rounds consume the challenges in order from the lowest row bit to the highest.
Their singleton pre-challenges leave the column unchanged. -/
theorem scalar_foldList_eq_foldColumn (ι : Type) [Fintype ι] (c : ℕ) (z : F) (α : Fin k → F)
    (col : Fin (2 ^ k) → F) :
    (FoldingRound.scalar F ι c).foldList z (List.ofFn fun i => (PUnit.unit, α i)) col =
      foldColumn α col := by
  induction k with
  | zero => simp [FoldingRound.foldList, foldColumn, tableEval, eqKernel]
  | succ k ih =>
    rw [List.ofFn_succ, FoldingRound.foldList]
    refine (ih (Fin.tail α) (partialEvalLow (α 0) col)).trans ?_
    exact (tableEval_partialEvalLow (α 0) col (Fin.tail α)).trans
      (congrArg (tableEval col) (Fin.cons_self_tail α))

/-- The scalar verifier's folded value from a smooth oracle agrees with iterated binary folding
for every challenge vector, even when the committed word is arbitrary. -/
theorem scalar_foldList_readFiber_eq_iteratedFoldWord (D : SmoothCosetFftDomain (k + n) F)
    (c : ℕ) (f : Fin (2 ^ (k + n)) → F) (y : Fin (2 ^ n)) (α : Fin k → F) :
    (FoldingRound.scalar F (Fin (2 ^ n)) c).foldList (foldedDomain D y)
      (List.ofFn fun i => (PUnit.unit, α i))
      (Id.run (simulateQ ((smoothBundle F (k + n)).answer f) ((fiberOracleMap D).impl y))) =
        ProximityGap.iteratedFoldWord D f k α (foldedIdx k y) := by
  rw [scalar_foldList_eq_foldColumn, foldColumn_readFiber_eq_iteratedFoldWord]

end Scalar

/-! ## Fiber distance -/

variable [DecidableEq F]

/-- **The fiber agreement** of two smooth words: the number of positions of the folded domain on
whose whole fiber the two words agree. -/
def fiberAgreement (_D : SmoothCosetFftDomain (k + n) F) (f g : Fin (2 ^ (k + n)) → F) : ℕ :=
  (univ.filter fun y : Fin (2 ^ n) => ∀ j : Fin (2 ^ k), f (fiberIdx y j) = g (fiberIdx y j)).card

/-- **Position agreement of the charts is fiber agreement.** -/
theorem card_agree_fiberWord (D : SmoothCosetFftDomain (k + n) F)
    (f g : Fin (2 ^ (k + n)) → F) :
    (univ.filter fun y => fiberWord D f y = fiberWord D g y).card = fiberAgreement D f g :=
  congrArg card (filter_congr fun y _ => fiberWord_apply_eq_iff D f g y)

/-- **Fiber agreement and block distance.** The fibers on which two words agree and the blocks on
which they disagree partition the folded domain. -/
theorem fiberAgreement_add_blockDistance (D : SmoothCosetFftDomain (k + n) F)
    (f g : Fin (2 ^ (k + n)) → F) :
    fiberAgreement D f g + BlockRelDistance.blockDistance k D f g = 2 ^ n := by
  let agree := fun y : Fin (2 ^ n) => ∀ j : Fin (2 ^ k), f (fiberIdx y j) = g (fiberIdx y j)
  have hcard : (univ.filter fun y => ¬agree y).card = BlockRelDistance.blockDistance k D f g := by
    unfold BlockRelDistance.blockDistance BlockRelDistance.disagreementSet
    apply card_bij (fun y _ => foldedDomain D y)
    · intro y hy
      obtain ⟨j, hj⟩ := not_forall.mp (mem_filter.mp hy).2
      refine mem_filter.mpr ⟨?_, fiberIdx y j, ?_, hj⟩
      · rw [foldedDomain_apply D y j, ← CosetFftDomainClass.pow_eq_subdomain_sqFoldMapGen]
        exact CosetFftDomainClass.mem_toFinset_self
      · rw [CosetFftDomainClass.mem_blockIdx, ← foldedDomain_apply]
    · exact fun _ _ _ _ he => CosetFftDomainClass.injective _ he
    · intro z hz
      obtain ⟨_, i, hi, hne⟩ := mem_filter.mp hz
      rw [CosetFftDomainClass.mem_blockIdx, pow_eq_foldedDomain] at hi
      refine ⟨fiberBase i, mem_filter.mpr ⟨mem_univ _, fun h => hne ?_⟩, hi⟩
      simpa only [fiberIdx_fiberBase_fiberPos] using h (fiberPos i)
  rw [← hcard, fiberAgreement, card_filter_add_card_filter_not agree, card_univ, Fintype.card_fin]

/-! ## The input relation of WHIR on the chart -/

variable [Fintype F] {c : ℕ}

/-- **The input relation on the chart.** The input relation of WHIR with the folded code holds on
the chart of `f` exactly when the claim holds on the message and the smooth codeword of the
message agrees with `f` on at least `A` fibers. -/
theorem whirInRel_fiberWord_iff (D : SmoothCosetFftDomain (k + n) F) (A : ℕ)
    (cl : LinearClaim F (k + c)) (f : Fin (2 ^ (k + n)) → F) (m : Fin (2 ^ (k + c)) → F) :
    whirInRel (foldedCode D c) k A (cl, fiberWord D f) m ↔
      cl.Holds m ∧ A ≤ fiberAgreement D ((smoothCode D (k + c)).enc m) f := by
  rw [whirInRel_iff, ← fiberWord_enc D]
  exact and_congr_right fun _ => by rw [← card_agree_fiberWord]

/-- **Constrained Reed–Solomon read-back of the input relation.** For `c ≤ n`, the input relation
of WHIR on the chart of `f` holds exactly when the smooth codeword of the message lies in the
constrained Reed–Solomon code of the claim and agrees with `f` on at least `A` fibers. -/
theorem whirInRel_fiberWord_iff_constrained (D : SmoothCosetFftDomain (k + n) F) (hc : c ≤ n)
    (A : ℕ) (cl : LinearClaim F (k + c)) (f : Fin (2 ^ (k + n)) → F)
    (m : Fin (2 ^ (k + c)) → F) :
    whirInRel (foldedCode D c) k A (cl, fiberWord D f) m ↔
      (smoothCode D (k + c)).enc m ∈
          ReedSolomon.constrainedCode D (k + c) (linearWeightPoly cl.weight) cl.value ∧
        A ≤ fiberAgreement D ((smoothCode D (k + c)).enc m) f := by
  rw [whirInRel_fiberWord_iff, mem_constrainedCode_iff D (by omega)]
  refine and_congr_left fun _ => ⟨fun h => ⟨m, rfl, h⟩, fun ⟨m', he, h⟩ => ?_⟩
  have hcard : 2 ^ (k + c) ≤ Fintype.card (Fin (2 ^ (k + n))) := by
    rw [Fintype.card_fin]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  obtain rfl := ProductEncoding.enc_injective _ hcard he
  exact h

/-- **Block agreement with a constrained codeword.** For `c ≤ n`, the input relation of WHIR on
the chart of `f` has a witness exactly when some word of the constrained Reed–Solomon code of the
claim agrees with `f` on at least `A` fibers. -/
theorem exists_whirInRel_iff (D : SmoothCosetFftDomain (k + n) F) (hc : c ≤ n) (A : ℕ)
    (cl : LinearClaim F (k + c)) (f : Fin (2 ^ (k + n)) → F) :
    (∃ m, whirInRel (foldedCode D c) k A (cl, fiberWord D f) m) ↔
      ∃ g ∈ ReedSolomon.constrainedCode D (k + c) (linearWeightPoly cl.weight) cl.value,
        A ≤ fiberAgreement D g f := by
  constructor
  · rintro ⟨m, hm⟩
    exact ⟨_, ((whirInRel_fiberWord_iff_constrained D hc A cl f m).1 hm)⟩
  · rintro ⟨g, hg, hA⟩
    obtain ⟨m, rfl, -⟩ := (mem_constrainedCode_iff D (by omega) _ _ g).1 hg
    exact ⟨m, (whirInRel_fiberWord_iff_constrained D hc A cl f m).2 ⟨hg, hA⟩⟩

/-- **Membership in the constrained Reed–Solomon code.** For `c ≤ n`, the input relation of WHIR
at threshold `2 ^ n` on the chart of `f` has a witness exactly when `f` lies in the constrained
Reed–Solomon code of the claim. -/
theorem exists_whirInRel_full_iff (D : SmoothCosetFftDomain (k + n) F) (hc : c ≤ n)
    (cl : LinearClaim F (k + c)) (f : Fin (2 ^ (k + n)) → F) :
    (∃ m, whirInRel (foldedCode D c) k (2 ^ n) (cl, fiberWord D f) m) ↔
      f ∈ ReedSolomon.constrainedCode D (k + c) (linearWeightPoly cl.weight) cl.value := by
  rw [exists_whirInRel_iff D hc]
  constructor
  · rintro ⟨g, hg, h⟩
    have he : g = f := by
      unfold fiberAgreement at h
      conv_lhs at h => rw [← Fintype.card_fin (2 ^ n), ← card_univ]
      have hall := card_filter_eq_iff.mp (le_antisymm (card_filter_le _ _) h)
      funext i
      simpa only [fiberIdx_fiberBase_fiberPos] using hall (fiberBase i) (mem_univ _) (fiberPos i)
    exact he ▸ hg
  · intro hf
    exact ⟨f, hf, by simp [fiberAgreement]⟩

/-- **The input relation of WHIR on the smooth domain.** The smooth codeword of the message lies
in the constrained Reed–Solomon code of the claim and agrees with the smooth word `x.2` on at
least `A` fibers. -/
def SmoothRel (D : SmoothCosetFftDomain (k + n) F) (c A : ℕ) :
    LinearClaim F (k + c) × (Fin (2 ^ (k + n)) → F) → (Fin (2 ^ (k + c)) → F) → Prop :=
  fun x m => (smoothCode D (k + c)).enc m ∈
      ReedSolomon.constrainedCode D (k + c) (linearWeightPoly x.1.weight) x.1.value ∧
    A ≤ fiberAgreement D ((smoothCode D (k + c)).enc m) x.2

/-- **The input relation of WHIR is the smooth relation** read through the chart: for `c ≤ n`,
`whirInRel` holds on an interleaved word exactly when `SmoothRel` holds on its smooth word. -/
theorem whirInRel_iff_smoothRel (D : SmoothCosetFftDomain (k + n) F) (hc : c ≤ n) (A : ℕ)
    (x : LinearClaim F (k + c) × (wordSlot F (Fin (2 ^ n)) k).bundle.Data)
    (m : Fin (2 ^ (k + c)) → F) :
    whirInRel (foldedCode D c) k A x m ↔ SmoothRel D c A (x.1, smoothWord D x.2) m := by
  obtain ⟨cl, o⟩ := x
  have h := whirInRel_fiberWord_iff_constrained D hc A cl (smoothWord D o) m
  rwa [fiberWord_smoothWord] at h

end FiberChart

end Whir
