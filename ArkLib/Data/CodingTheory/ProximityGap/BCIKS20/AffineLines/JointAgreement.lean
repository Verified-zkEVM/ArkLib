/-
Copyright (c) 2024-2025 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao, Katerina Hristova, František Silváši, Julian Sutherland,
         Ilia Vlasov, Chung Thai Nguyen
-/
module

public import ArkLib.Data.CodingTheory.ProximityGap.BCIKS20.Prelude
public import ArkLib.Data.CodingTheory.ProximityGap.BCIKS20.AffineLines.GoodCoeffs
public import ArkLib.Data.CodingTheory.ReedSolomon
-- `simp` must reduce `Polynomial.instAdd`, whose body mathlib does not expose.
import all Mathlib.Algebra.Polynomial.Basic

/-!
# ArkLib.Data.CodingTheory.ProximityGap.BCIKS20.AffineLines.JointAgreement

Definitions and results for this component of ArkLib.
-/

@[expose] public section

namespace ProximityGap

open NNReal Finset Function ProbabilityTheory Code
open scoped BigOperators LinearCode

universe u v w k l

section CoreResults
variable {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
         {F : Type u} [Field F] [DecidableEq F]

open scoped Polynomial.Bivariate in
open Polynomial in
omit [DecidableEq F] in
/-- If the coefficient polynomials `a t` have degree at most `d`, then `∑ t, a t * Y ^ t` has
`X`-degree at most `d`. -/
private theorem degreeX_sum_monomial_le {m d : ℕ} {a : Fin m → F[X]}
    (ha : ∀ t, (a t).natDegree ≤ d) :
    Polynomial.Bivariate.degreeX (∑ t : Fin m, Polynomial.monomial t.val (a t)) ≤ d := by
  unfold Polynomial.Bivariate.degreeX
  refine Finset.sup_le fun n _ => ?_
  rw [Polynomial.finsetSum_coeff]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun t _ => ?_
  rw [Polynomial.coeff_monomial_apply]
  split_ifs
  · exact ha t
  · simp

open scoped BigOperators in
open scoped Polynomial.Bivariate in
open Polynomial in
open Polynomial.Bivariate in
open BerlekampWelch in
omit [DecidableEq ι] in
theorem RS_exists_bivariate_AB_of_goodCoeffs_card_gt
    {deg : ℕ} {domain : ι ↪ F} {δ : ℝ≥0} [NeZero deg]
    (hdeg : deg ≤ Fintype.card ι)
    (hδ : δ ≤ relativeUniqueDecodingRadius (ι := ι) (F := F)
      (C := ReedSolomon.code domain deg))
    (u : WordStack F (Fin 2) ι)
    (S : Finset F) (hgood : ∀ z ∈ S, δᵣ(u 0 + z • u 1, ReedSolomon.code domain deg) ≤ δ)
    (hS : S.card > Fintype.card ι) :
    ∃ A B : F[X][Y],
      A ≠ 0 ∧
      Polynomial.Bivariate.degreeX A ≤ Nat.floor (δ * Fintype.card ι) ∧
      Polynomial.Bivariate.natDegreeY A ≤ Nat.floor (δ * Fintype.card ι) ∧
      Polynomial.Bivariate.degreeX B ≤ Nat.floor (δ * Fintype.card ι) + deg - 1 ∧
      Polynomial.Bivariate.natDegreeY B ≤ Nat.floor (δ * Fintype.card ι) + 1 ∧
      (∀ i : ι,
        Polynomial.Bivariate.evalX (domain i) B =
          (Polynomial.C (u 0 i) + Polynomial.X * Polynomial.C (u 1 i)) *
            Polynomial.Bivariate.evalX (domain i) A) := by
  classical
  let e : ℕ := Nat.floor (δ * Fintype.card ι)
  have hker :
      ∃ a : Fin (e + 1) → F[X],
        ∃ b : Fin (e + deg) → F[X],
          a ≠ 0 ∧
            (∀ t, (a t).natDegree ≤ e) ∧
              (∀ s, (b s).natDegree ≤ e + 1) ∧
                Matrix.mulVec
                    (BW_homMatrix (ι := ι) e deg
                      (fun i => (Polynomial.C (domain i) : F[X]))
                      (fun i => Polynomial.C (u 0 i) + Polynomial.X * Polynomial.C (u 1 i)))
                    (Fin.append a b) = 0 := by
    simpa [e] using
      (RS_exists_kernelVec_BW_homMatrix_of_goodCoeffs_card_gt (deg := deg) (domain := domain)
        (δ := δ) u hdeg hδ S hgood hS)
  rcases hker with ⟨a, b, ha_ne, ha_deg, hb_deg, hMul⟩
  let A0 : F[X][Y] := ∑ t : Fin (e + 1), Polynomial.monomial t.val (a t)
  let B0 : F[X][Y] := ∑ s : Fin (e + deg), Polynomial.monomial s.val (b s)
  let A : F[X][Y] := (Polynomial.Bivariate.swap (R := F)) A0
  let B : F[X][Y] := (Polynomial.Bivariate.swap (R := F)) B0
  have hcoeffA0 : ∀ n : ℕ, ∀ hn : n < e + 1, A0.coeff n = a ⟨n, hn⟩ := by
    intro n hn
    classical
    simp [A0, Finsupp.single_apply]
    have hsum :
        (∑ t : Fin (e + 1), (if ⟨n, hn⟩ = t then a t else (0 : F[X]))) = a ⟨n, hn⟩ := by
      simp
    simpa [Fin.ext_iff] using hsum
  have hcoeffA0_big : ∀ N : ℕ, e < N → A0.coeff N = 0 := by
    intro N hN
    classical
    have hN' : e + 1 ≤ N := Nat.succ_le_of_lt hN
    have hne : ∀ t : Fin (e + 1), (t : ℕ) ≠ N := by
      intro t
      have ht : (t : ℕ) < N := lt_of_lt_of_le t.isLt hN'
      exact Nat.ne_of_lt ht
    simp [A0, hne]
  have hcoeffB0_big : ∀ N : ℕ, e + deg - 1 < N → B0.coeff N = 0 := by
    intro N hN
    classical
    have hdegpos : 0 < deg := Nat.pos_of_ne_zero (NeZero.ne deg)
    have hpos : 1 ≤ e + deg := Nat.succ_le_of_lt (Nat.add_pos_right e hdegpos)
    have hN' : e + deg ≤ N := by
      have : (e + deg - 1) + 1 ≤ N := by
        simpa [Nat.succ_eq_add_one] using Nat.succ_le_of_lt hN
      simpa [Nat.sub_add_cancel hpos, Nat.add_assoc] using this
    have hne : ∀ t : Fin (e + deg), (t : ℕ) ≠ N := by
      intro t
      have ht : (t : ℕ) < N := lt_of_lt_of_le t.isLt hN'
      exact Nat.ne_of_lt ht
    simp [B0, hne]
  refine ⟨A, B, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- A ≠ 0
    have hex : ∃ t : Fin (e + 1), a t ≠ 0 := by
      by_contra h
      apply ha_ne
      funext t
      have : a t = 0 := by
        by_contra ht
        exact h ⟨t, ht⟩
      simpa using this
    rcases hex with ⟨t0, ht0⟩
    have hcoeff : A0.coeff t0.val = a t0 := by
      simpa using (hcoeffA0 t0.val t0.isLt)
    have hA0 : A0 ≠ 0 := by
      intro hzero
      apply ht0
      have : A0.coeff t0.val = 0 := by simp [hzero]
      simpa [hcoeff] using this
    intro hzero
    apply hA0
    exact (Polynomial.Bivariate.swap (R := F)).injective (by simp [A, hzero])
  · -- degreeX A bound
    have hnatY_A0 : Polynomial.Bivariate.natDegreeY A0 ≤ e := by
      unfold Polynomial.Bivariate.natDegreeY
      exact (Polynomial.natDegree_le_iff_coeff_eq_zero).2 hcoeffA0_big
    have hdegX : Polynomial.Bivariate.degreeX A = Polynomial.Bivariate.natDegreeY A0 := by
      simpa [A] using (ps_degree_x_swap (F := F) (f := A0))
    simpa [hdegX] using hnatY_A0
  · -- natDegreeY A bound
    have hdegX_A0 : Polynomial.Bivariate.degreeX A0 ≤ e := degreeX_sum_monomial_le ha_deg
    have hnatY : Polynomial.Bivariate.natDegreeY A = Polynomial.Bivariate.degreeX A0 := by
      simpa [A] using (ps_nat_degree_y_swap (F := F) (f := A0))
    simpa [hnatY] using hdegX_A0
  · -- degreeX B bound
    have hnatY_B0 : Polynomial.Bivariate.natDegreeY B0 ≤ e + deg - 1 := by
      unfold Polynomial.Bivariate.natDegreeY
      exact (Polynomial.natDegree_le_iff_coeff_eq_zero).2 hcoeffB0_big
    have hdegX : Polynomial.Bivariate.degreeX B = Polynomial.Bivariate.natDegreeY B0 := by
      simpa [B] using (ps_degree_x_swap (F := F) (f := B0))
    simpa [hdegX] using hnatY_B0
  · -- natDegreeY B bound
    have hdegX_B0 : Polynomial.Bivariate.degreeX B0 ≤ e + 1 := degreeX_sum_monomial_le hb_deg
    have hnatY : Polynomial.Bivariate.natDegreeY B = Polynomial.Bivariate.degreeX B0 := by
      simpa [B] using (ps_nat_degree_y_swap (F := F) (f := B0))
    simpa [hnatY] using hdegX_B0
  · -- main identity
    intro i
    have hEvalX_A :
        Polynomial.Bivariate.evalX (domain i) A =
          Polynomial.Bivariate.evalY (domain i) A0 := by
      simpa [A] using (ps_eval_y_eq_eval_x_swap (F := F) (y := domain i) (f := A0)).symm
    have hEvalX_B :
        Polynomial.Bivariate.evalX (domain i) B =
          Polynomial.Bivariate.evalY (domain i) B0 := by
      simpa [B] using (ps_eval_y_eq_eval_x_swap (F := F) (y := domain i) (f := B0)).symm
    rw [hEvalX_B, hEvalX_A]
    have hEq_all :
        ∀ i : ι,
          (∑ t : Fin (e + 1), a t * (Polynomial.C (domain i) : F[X]) ^ t.val) *
              (Polynomial.C (u 0 i) + Polynomial.X * Polynomial.C (u 1 i))
            = ∑ s : Fin (e + deg), b s * (Polynomial.C (domain i) : F[X]) ^ s.val :=
      (BW_homMatrix_mulVec_eq_zero_iff (ι := ι) (R := F[X]) e deg
          (fun i => (Polynomial.C (domain i) : F[X]))
          (fun i => Polynomial.C (u 0 i) + Polynomial.X * Polynomial.C (u 1 i))
          a b).1 hMul
    have hEvalA :
        Polynomial.Bivariate.evalY (domain i) A0 =
          ∑ t : Fin (e + 1), a t * (Polynomial.C (domain i) : F[X]) ^ t.val := by
      classical
      simp [Polynomial.Bivariate.evalY, A0, Polynomial.eval_finsetSum]
    have hEvalB :
        Polynomial.Bivariate.evalY (domain i) B0 =
          ∑ s : Fin (e + deg), b s * (Polynomial.C (domain i) : F[X]) ^ s.val := by
      classical
      simp [Polynomial.Bivariate.evalY, B0, Polynomial.eval_finsetSum]
    have hEq_eval :
        Polynomial.Bivariate.evalY (domain i) A0 *
            (Polynomial.C (u 0 i) + Polynomial.X * Polynomial.C (u 1 i))
          = Polynomial.Bivariate.evalY (domain i) B0 := by
      simpa [hEvalA, hEvalB] using (hEq_all i)
    calc
      Polynomial.Bivariate.evalY (domain i) B0
          = Polynomial.Bivariate.evalY (domain i) A0 *
              (Polynomial.C (u 0 i) + Polynomial.X * Polynomial.C (u 1 i)) := by
              simpa using hEq_eval.symm
      _ = (Polynomial.C (u 0 i) + Polynomial.X * Polynomial.C (u 1 i)) *
            Polynomial.Bivariate.evalY (domain i) A0 := by
            -- commutativity in `F[X]`
            exact (mul_comm (Polynomial.Bivariate.evalY (domain i) A0)
              (Polynomial.C (u 0 i) + Polynomial.X * Polynomial.C (u 1 i)))

/-- The affine function `z ↦ a + z * b` has at most one zero in `S`, unless `a = b = 0`. -/
private theorem card_filter_add_mul_eq_zero_le (a b : F) (S : Finset F) :
    (S.filter (fun z : F => a + z * b = 0)).card ≤ if a = 0 ∧ b = 0 then S.card else 1 := by
  split_ifs with hcommon
  · exact Finset.card_filter_le _ _
  · by_cases hb : b = 0
    · have ha : a ≠ 0 := fun ha => hcommon ⟨ha, hb⟩
      have hfilter : S.filter (fun z : F => a + z * b = 0) = ∅ :=
        Finset.filter_eq_empty_iff.2 fun z _ => by rw [hb, mul_zero, add_zero]; exact ha
      rw [hfilter, Finset.card_empty]
      exact zero_le_one
    · exact Finset.card_le_one.mpr fun z1 hz1 z2 hz2 => by
        have hz1_eq : a + z1 * b = 0 := (Finset.mem_filter.mp hz1).2
        have hz2_eq : a + z2 * b = 0 := (Finset.mem_filter.mp hz2).2
        have hmul : (z1 - z2) * b = 0 := by
          calc
            (z1 - z2) * b = (a + z1 * b) - (a + z2 * b) := by ring
            _ = 0 := by rw [hz1_eq, hz2_eq]; ring
        rcases mul_eq_zero.mp hmul with hzero | hzero
        · exact sub_eq_zero.mp hzero
        · exact (hb hzero).elim

omit [DecidableEq ι] in
/-- If more than `|ι|` points `u 0 + z • u 1` of a line are `δ`-close to the zero code, then `u 0`
and `u 1` both vanish on a common set of at least `(1 - δ) * |ι|` coordinates. -/
private theorem RS_jointAgreement_code_zero_of_goodCoeffs_card_gt {domain : ι ↪ F} {δ : ℝ≥0}
    (u : WordStack F (Fin 2) ι)
    (S : Finset F) (hgood : ∀ z ∈ S, δᵣ(u 0 + z • u 1, ReedSolomon.code domain 0) ≤ δ)
    (hS : S.card > Fintype.card ι) :
    jointAgreement (C := ReedSolomon.code domain 0) (δ := δ) (W := u) := by
  classical
  set n : ℕ := Fintype.card ι
  set e : ℕ := Nat.floor (δ * n)
  let S0 : Finset ι := Finset.univ.filter (fun i => u 0 i = 0 ∧ u 1 i = 0)
  have hcode0_zero : ∀ w ∈ (ReedSolomon.code domain 0 : Set (ι → F)), w = 0 := by
    simp [ReedSolomon.code_zero]
  have hzero_card :
      ∀ z ∈ S,
        n - e ≤ (Finset.univ.filter (fun i : ι => u 0 i + z * u 1 i = 0)).card := by
    intro z hz
    have hz_rel : δᵣ(u 0 + z • u 1, ReedSolomon.code domain 0) ≤ δ :=
      hgood z hz
    have hz_zero : δᵣ(u 0 + z • u 1, (0 : ι → F)) ≤ δ := by
      rw [Code.relCloseToCode_iff_relCloseToCodeword_of_minDist] at hz_rel
      rcases hz_rel with ⟨w, hwmem, hwdist⟩
      rwa [hcode0_zero w hwmem] at hwdist
    obtain ⟨Tz, hTz_card, hTz_agree⟩ :=
      (Code.relCloseToWord_iff_exists_agreementCols
        (u := u 0 + z • u 1) (v := (0 : ι → F)) (δ := δ)).1 hz_zero
    have hTz_sub :
        Tz ⊆ Finset.univ.filter (fun i : ι => u 0 i + z * u 1 i = 0) := by
      intro i hi
      exact Finset.mem_filter.2 ⟨Finset.mem_univ i, (hTz_agree i).1 hi⟩
    exact le_trans hTz_card (Finset.card_le_card hTz_sub)
  have hsum_lower :
      S.card * (n - e) ≤
        S.sum (fun z => (Finset.univ.filter (fun i : ι => u 0 i + z * u 1 i = 0)).card) := by
    simpa [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using
      (Finset.sum_le_sum fun z hz => hzero_card z hz)
  have hsum_eq :
      S.sum (fun z => (Finset.univ.filter (fun i : ι => u 0 i + z * u 1 i = 0)).card)
        =
      Finset.univ.sum (fun i : ι =>
          (S.filter (fun z : F => u 0 i + z * u 1 i = 0)).card) := by
    simp only [Finset.card_filter]
    exact Finset.sum_comm
  have hcount_bound :
      ∀ i : ι,
        (S.filter (fun z : F => u 0 i + z * u 1 i = 0)).card
          ≤ if i ∈ S0 then S.card else 1 := by
    intro i
    simpa only [S0, Finset.mem_filter, Finset.mem_univ, true_and] using
      card_filter_add_mul_eq_zero_le (u 0 i) (u 1 i) S
  have hsum_upper :
      Finset.univ.sum (fun i : ι => (S.filter (fun z : F => u 0 i + z * u 1 i = 0)).card)
        ≤ S0.card * S.card + (n - S0.card) := by
    have hbound :
        Finset.univ.sum (fun i : ι =>
            (S.filter (fun z : F => u 0 i + z * u 1 i = 0)).card) ≤
          Finset.univ.sum (fun i : ι => if i ∈ S0 then S.card else 1) := by
      exact Finset.sum_le_sum (fun i _ => hcount_bound i)
    have hsum_bound :
        Finset.univ.sum (fun i : ι => if i ∈ S0 then S.card else 1)
          = S0.card * S.card + (n - S0.card) := by
      change _ = S0.card * S.card + (Fintype.card ι - S0.card)
      have hsplit := Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset ι)) (p := fun i : ι => i ∈ S0)
      rw [Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.card_univ] at hsplit
      rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul, mul_one,
        Finset.filter_mem_eq_inter, Finset.univ_inter]
      omega
    exact le_trans hbound (le_of_eq hsum_bound)
  have hS0_card_nat : n - e ≤ S0.card := by
    have hmain :
        S.card * (n - e) ≤ S0.card * S.card + (n - S0.card) := by
      calc
        S.card * (n - e)
            ≤ S.sum (fun z =>
              (Finset.univ.filter (fun i : ι => u 0 i + z * u 1 i = 0)).card) :=
          hsum_lower
        _ = Finset.univ.sum (fun i : ι =>
              (S.filter (fun z : F => u 0 i + z * u 1 i = 0)).card) :=
          hsum_eq
        _ ≤ S0.card * S.card + (n - S0.card) :=
          hsum_upper
    by_contra hS0_small
    have hlt : S0.card < n - e := lt_of_not_ge hS0_small
    have hsucc : S0.card + 1 ≤ n - e := Nat.succ_le_of_lt hlt
    have hupper_lt :
        S0.card * S.card + (n - S0.card) < S0.card * S.card + S.card := by
      refine Nat.add_lt_add_left ?_ (S0.card * S.card)
      exact lt_of_le_of_lt (Nat.sub_le n S0.card) hS
    have hmid_le :
        S0.card * S.card + S.card ≤ S.card * (n - e) := by
      simpa [Nat.mul_add, Nat.mul_comm, Nat.mul_left_comm, Nat.add_comm, Nat.add_left_comm,
        Nat.add_assoc] using Nat.mul_le_mul_left S.card hsucc
    have hcontra :
        S0.card * S.card + (n - S0.card) < S.card * (n - e) :=
      lt_of_lt_of_le hupper_lt hmid_le
    exact (not_lt_of_ge hmain) hcontra
  have hS0_card :
      (1 - δ) * (Fintype.card ι : ℝ≥0) ≤ (S0.card : ℝ≥0) := by
    have hnat : n - Nat.floor (δ * n) ≤ S0.card := by
      simpa [n, e] using hS0_card_nat
    simpa [n] using (Code.relDist_floor_bound_iff_complement_bound n S0.card δ).mp hnat
  refine ⟨S0, hS0_card, ?_⟩
  use Code.finMapTwoWords (0 : ι → F) (0 : ι → F)
  intro k
  fin_cases k
  · constructor
    · exact (ReedSolomon.code domain 0).zero_mem
    · intro i hi
      have : u 0 i = 0 := by
        have hi' : i ∈ S0 := hi
        simpa [S0] using (Finset.mem_filter.mp hi').2.1
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_univ i, by simpa [Code.finMapTwoWords] using this.symm⟩
  · constructor
    · exact (ReedSolomon.code domain 0).zero_mem
    · intro i hi
      have : u 1 i = 0 := by
        have hi' : i ∈ S0 := hi
        simpa [S0] using (Finset.mem_filter.mp hi').2.2
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_univ i, by simpa [Code.finMapTwoWords] using this.symm⟩

open scoped Polynomial.Bivariate in
open Polynomial in
omit [DecidableEq F] in
/-- Evaluating `f(X, Y)` at `Y = z` leaves a polynomial of degree at most the `X`-degree of `f`. -/
private theorem evalY_natDegree_le_degreeX (z : F) (f : F[X][Y]) :
    (Polynomial.Bivariate.evalY z f).natDegree ≤ Polynomial.Bivariate.degreeX f := by
  have heval :
      Polynomial.Bivariate.evalY z f =
        ∑ j ∈ f.support, f.coeff j * (Polynomial.C z : F[X]) ^ j := by
    simp [Polynomial.Bivariate.evalY, Polynomial.eval_eq_sum, Polynomial.sum_def]
  rw [heval]
  refine
    Polynomial.natDegree_sum_le_of_forall_le
      (s := f.support)
      (f := fun j => f.coeff j * (Polynomial.C z : F[X]) ^ j)
      (n := Polynomial.Bivariate.degreeX f)
      ?_
  intro j hj
  have hj_le :
      (f.coeff j).natDegree ≤ Polynomial.Bivariate.degreeX f :=
    Polynomial.Bivariate.coeff_natDegree_le_degreeX f j
  have hmul :
      (f.coeff j * (Polynomial.C z : F[X]) ^ j).natDegree ≤ (f.coeff j).natDegree := by
    simpa [Polynomial.C_pow] using
      (Polynomial.natDegree_mul_C_le (f := f.coeff j) (a := z ^ j))
  exact le_trans hmul hj_le

open scoped Polynomial.Bivariate in
open Polynomial in
omit [DecidableEq F] in
/-- The two variables of a bivariate polynomial can be evaluated in either order. -/
private theorem evalX_eval_eq_evalY_eval (x z : F) (f : F[X][Y]) :
    (Polynomial.Bivariate.evalX x f).eval z = (Polynomial.Bivariate.evalY z f).eval x := by
  calc
    (Polynomial.Bivariate.evalX x f).eval z
        = (f.map (Polynomial.evalRingHom x)).eval z := by
            simp [ps_eval_x_eq_map]
    _ = f.eval₂ (Polynomial.evalRingHom x) z := by
          simpa using
            (Polynomial.eval_map (f := Polynomial.evalRingHom x) (p := f) (x := z))
    _ = (Polynomial.eval (Polynomial.C z) f).eval x := by
          simpa [Polynomial.Bivariate.evalY] using
            (Polynomial.eval₂_at_apply
              (p := f) (f := Polynomial.evalRingHom x) (r := Polynomial.C z))
    _ = (Polynomial.Bivariate.evalY z f).eval x := by
          simp [Polynomial.Bivariate.evalY]

open scoped Polynomial.Bivariate in
open Polynomial in
omit [Nonempty ι] [DecidableEq ι] in
/-- If `B(x, Y) = (u 0 + Y * u 1) * A(x, Y)` at the evaluation points `x`, and `p` is `e`-close to
`u 0 + z • u 1`, then `B(X, z) = p(X) * A(X, z)` for `A`, `B` and `p` of small degree. -/
private theorem evalY_eq_mul_evalY_of_hammingDist_le
    {deg e : ℕ} {domain : ι ↪ F} {u : WordStack F (Fin 2) ι} {A B : F[X][Y]}
    (hcard : 2 * e + deg ≤ Fintype.card ι)
    (hA_degX : Polynomial.Bivariate.degreeX A ≤ e)
    (hB_degX : Polynomial.Bivariate.degreeX B ≤ e + deg - 1)
    (hAB : ∀ i : ι,
      Polynomial.Bivariate.evalX (domain i) B =
        (Polynomial.C (u 0 i) + Polynomial.X * Polynomial.C (u 1 i)) *
          Polynomial.Bivariate.evalX (domain i) A)
    {z : F} {p : F[X]} (hp_deg : p.natDegree < deg)
    (hp_dist : Δ₀(u 0 + z • u 1, p.eval ∘ domain) ≤ e) :
    Polynomial.Bivariate.evalY z B = p * Polynomial.Bivariate.evalY z A := by
  classical
  let Dz : F[X] := Polynomial.Bivariate.evalY z B - p * Polynomial.Bivariate.evalY z A
  obtain ⟨Tz, hTz_card, hTz_agree⟩ :=
    (Code.closeToWord_iff_exists_agreementCols
      (u := u 0 + z • u 1) (v := p.eval ∘ domain) (e := e)).1 hp_dist
  have hDz_eval :
      ∀ x ∈ Tz.image domain, Dz.eval x = 0 := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨i, hiTz, rfl⟩
    have hi_eq : u 0 i + z * u 1 i = p.eval (domain i) := by
      simpa [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using (hTz_agree i).1 hiTz
    have hEq_eval :
        (Polynomial.Bivariate.evalY z B).eval (domain i) =
          (p * Polynomial.Bivariate.evalY z A).eval (domain i) := by
      calc
        (Polynomial.Bivariate.evalY z B).eval (domain i)
            = (Polynomial.Bivariate.evalX (domain i) B).eval z :=
              (evalX_eval_eq_evalY_eval (domain i) z B).symm
        _ = (((Polynomial.C (u 0 i) + Polynomial.X * Polynomial.C (u 1 i)) *
              Polynomial.Bivariate.evalX (domain i) A)).eval z := by
              rw [hAB i]
        _ = (u 0 i + z * u 1 i) * (Polynomial.Bivariate.evalX (domain i) A).eval z := by
              simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C,
                Polynomial.eval_X]
        _ = p.eval (domain i) * (Polynomial.Bivariate.evalY z A).eval (domain i) := by
              rw [hi_eq, evalX_eval_eq_evalY_eval]
        _ = (p * Polynomial.Bivariate.evalY z A).eval (domain i) :=
              (Polynomial.eval_mul).symm
    exact (Polynomial.eval_sub _ _ _).trans (sub_eq_zero.2 hEq_eval)
  have hDz_deg :
      Dz.natDegree ≤ e + deg - 1 := by
    have hB_eval_deg : (Polynomial.Bivariate.evalY z B).natDegree ≤ e + deg - 1 :=
      le_trans (evalY_natDegree_le_degreeX z B) hB_degX
    have hA_eval_deg : (Polynomial.Bivariate.evalY z A).natDegree ≤ e := by
      exact le_trans (evalY_natDegree_le_degreeX z A) hA_degX
    have hprod_deg :
        (p * Polynomial.Bivariate.evalY z A).natDegree ≤ e + deg - 1 := by
      have hmul :
          (p * Polynomial.Bivariate.evalY z A).natDegree ≤
            p.natDegree + (Polynomial.Bivariate.evalY z A).natDegree := by
        exact Polynomial.natDegree_mul_le
          (p := p) (q := Polynomial.Bivariate.evalY z A)
      have hsum :
          p.natDegree + (Polynomial.Bivariate.evalY z A).natDegree ≤
            (deg - 1) + e := Nat.add_le_add (Nat.le_pred_of_lt hp_deg) hA_eval_deg
      have hsum' :
          p.natDegree + (Polynomial.Bivariate.evalY z A).natDegree ≤ e + deg - 1 := by
        omega
      exact le_trans hmul hsum'
    exact le_trans (Polynomial.natDegree_sub_le _ _) (max_le hB_eval_deg hprod_deg)
  have hdeg_lt :
      Dz.natDegree < (Tz.image domain).card := by
    have hlt : e + deg - 1 < Fintype.card ι - e := by
      omega
    have hcard_lt : e + deg - 1 < Tz.card := lt_of_lt_of_le hlt hTz_card
    have himg :
        (Tz.image domain).card = Tz.card :=
      Finset.card_image_of_injective _ domain.injective
    exact lt_of_le_of_lt hDz_deg (himg ▸ hcard_lt)
  have hDz_zero : Dz = 0 := by
    exact
      Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero'
        (p := Dz) (s := Tz.image domain) hDz_eval hdeg_lt
  exact sub_eq_zero.1 hDz_zero

open scoped Polynomial.Bivariate in
open Polynomial in
omit [Nonempty ι] [DecidableEq ι] in
/-- If `P` has `X`-degree less than `deg` and `P(x, Y) = u 0 + Y * u 1` at the evaluation points `x`
of at least `(1 - δ) * |ι|` coordinates, then `u 0` and `u 1` have joint agreement. -/
private theorem RS_jointAgreement_of_evalX_eq
    {deg : ℕ} {domain : ι ↪ F} {δ : ℝ≥0} {u : WordStack F (Fin 2) ι} {P : F[X][Y]}
    (hP_degX : Polynomial.Bivariate.degreeX P < deg)
    (S : Finset ι) (hS : (1 - δ) * (Fintype.card ι : ℝ≥0) ≤ (S.card : ℝ≥0))
    (hP_eval : ∀ i ∈ S, Polynomial.Bivariate.evalX (domain i) P =
      Polynomial.C (u 0 i) + Polynomial.X * Polynomial.C (u 1 i)) :
    jointAgreement (C := ReedSolomon.code domain deg) (δ := δ) (W := u) := by
  classical
  let v0 : ι → F := (P.coeff 0).eval ∘ domain
  let v1 : ι → F := (P.coeff 1).eval ∘ domain
  have hv_mem (j : ℕ) : ((P.coeff j).eval ∘ domain) ∈ ReedSolomon.code domain deg :=
    ReedSolomon.mem_code_of_polynomial_of_natDegree_lt_of_eval (P.coeff j)
      ((Polynomial.Bivariate.coeff_natDegree_le_degreeX P j).trans_lt hP_degX) (fun _ => rfl)
  refine ⟨S, hS, ?_⟩
  use Code.finMapTwoWords v0 v1
  intro k
  fin_cases k
  · constructor
    · exact hv_mem 0
    · intro i hi
      have hcoeff := congrArg (fun p : F[X] => p.coeff 0) (hP_eval i hi)
      simp only [Polynomial.Bivariate.evalX_eq_map, Polynomial.coeff_map,
        Polynomial.coe_evalRingHom, Polynomial.coeff_add, Polynomial.coeff_C_zero,
        Polynomial.coeff_X_mul_zero, add_zero] at hcoeff
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, hcoeff⟩
  · constructor
    · exact hv_mem 1
    · intro i hi
      have hcoeff := congrArg (fun p : F[X] => p.coeff 1) (hP_eval i hi)
      simp only [Polynomial.Bivariate.evalX_eq_map, Polynomial.coeff_map,
        Polynomial.coe_evalRingHom, Polynomial.coeff_add, Polynomial.coeff_C_succ,
        Polynomial.coeff_X_mul, Polynomial.coeff_C_zero, zero_add] at hcoeff
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, hcoeff⟩

open scoped Polynomial.Bivariate in
open Polynomial in
omit [DecidableEq ι] in
/-- If `0 < deg ≤ |ι|` and more than `|ι|` points `u 0 + z • u 1` are `δ`-close to the code, for `δ`
at most the relative unique-decoding radius, then `u 0` and `u 1` have joint agreement. -/
private theorem RS_jointAgreement_of_goodCoeffs_card_gt_of_deg_le_card
    {deg : ℕ} {domain : ι ↪ F} {δ : ℝ≥0} [NeZero deg]
    (hdeg_le : deg ≤ Fintype.card ι)
    (hδ : δ ≤ relativeUniqueDecodingRadius (ι := ι) (F := F)
      (C := ReedSolomon.code domain deg))
    (u : WordStack F (Fin 2) ι)
    (S : Finset F) (hgood : ∀ z ∈ S, δᵣ(u 0 + z • u 1, ReedSolomon.code domain deg) ≤ δ)
    (hS : S.card > Fintype.card ι) :
    jointAgreement (C := ReedSolomon.code domain deg) (δ := δ) (W := u) := by
  classical
  set n : ℕ := Fintype.card ι
  set e : ℕ := Nat.floor (δ * n)
  have hn_pos : 0 < n := by
    simp [n]
  have hdeg_pos : 0 < deg := NeZero.pos deg
  have hBW : 2 * e < n - deg + 1 := by
    simpa [n, e] using
      (RS_BW_bound_of_le_relUDR (deg := deg) (domain := domain) (δ := δ) hdeg_le hδ)
  have h2e_deg_le_n : 2 * e + deg ≤ n := by
    omega
  have hgood_pos : 0 < S.card := lt_trans hn_pos hS
  let P_x : Finset F := Finset.univ.map domain
  let P_y : Finset F := S
  have : Nonempty P_x := by
    apply Finset.Nonempty.to_subtype
    simp [P_x]
  have : Nonempty P_y := by
    apply Finset.Nonempty.to_subtype
    exact Finset.card_pos.mp hgood_pos
  obtain ⟨A, B, hA0, hA_degX, hA_degY, hB_degX, hB_degY, hAB⟩ :=
    RS_exists_bivariate_AB_of_goodCoeffs_card_gt
      (deg := deg) (domain := domain) (δ := δ) hdeg_le hδ u S hgood hS
  let quot_x : F → F[X] := fun z =>
    if hz : z ∈ S then
      Classical.choose (RS_exists_Pz_of_relDist_le
        (deg := deg) (domain := domain) (δ := δ) u (z := z) (hgood z hz))
    else 0
  let quot_y : F → F[X] := fun x =>
    Polynomial.C (u 0 (Function.invFun domain x)) +
      Polynomial.X * Polynomial.C (u 1 (Function.invFun domain x))
  have h_card_Px : (⟨n, hn_pos⟩ : ℕ+) ≤ P_x.card := by
    simp [P_x, n]
  have h_card_Py : (⟨S.card, hgood_pos⟩ : ℕ+) ≤ P_y.card := by
    simp [P_y]
  have h_quot_x :
      ∀ z ∈ P_y,
        (quot_x z).natDegree ≤ (e + deg - 1) - e ∧
          Polynomial.Bivariate.evalY z B = (quot_x z) * (Polynomial.Bivariate.evalY z A) := by
    intro z hz
    have hz_good : z ∈ S := by simpa [P_y] using hz
    let Pz : F[X] := Classical.choose
      (RS_exists_Pz_of_relDist_le (deg := deg)
        (domain := domain) (δ := δ) u (z := z) (hgood z hz_good))
    have hPz :
        Pz.natDegree < deg ∧
          Δ₀(u 0 + z • u 1, Pz.eval ∘ domain) ≤ e :=
      Classical.choose_spec
        (RS_exists_Pz_of_relDist_le
          (deg := deg) (domain := domain) (δ := δ) u (z := z) (hgood z hz_good))
    have hquot_def : quot_x z = Pz := by
      simp [quot_x, hz_good, Pz]
    refine ⟨?_, ?_⟩
    · have hPz_le : Pz.natDegree ≤ deg - 1 := Nat.le_pred_of_lt hPz.1
      have harith : deg - 1 ≤ (e + deg - 1) - e := by omega
      rw [hquot_def]
      exact le_trans hPz_le harith
    · rw [hquot_def]
      exact evalY_eq_mul_evalY_of_hammingDist_le (e := e) h2e_deg_le_n
        hA_degX hB_degX hAB hPz.1 hPz.2
  have h_quot_y :
      ∀ x ∈ P_x,
        (quot_y x).natDegree ≤ (e + 1) - e ∧
          Polynomial.Bivariate.evalX x B = (quot_y x) * (Polynomial.Bivariate.evalX x A) := by
    intro x hx
    rcases Finset.mem_map.mp hx with ⟨i, -, rfl⟩
    have hinv : Function.invFun domain (domain i) = i :=
      Function.leftInverse_invFun domain.injective i
    change (Polynomial.C (u 0 (Function.invFun domain (domain i))) +
        Polynomial.X * Polynomial.C (u 1 (Function.invFun domain (domain i)))).natDegree ≤
          (e + 1) - e ∧ _ = (Polynomial.C (u 0 (Function.invFun domain (domain i))) +
        Polynomial.X * Polynomial.C (u 1 (Function.invFun domain (domain i)))) * _
    rw [hinv, Nat.add_sub_cancel_left]
    exact ⟨(Polynomial.natDegree_add_le _ _).trans (max_le
      ((Polynomial.natDegree_C _).trans_le zero_le_one)
      ((Polynomial.natDegree_mul_C_le _ _).trans Polynomial.natDegree_X_le)), hAB i⟩
  have h_le_1 :
      1 >
        ((((e + deg - 1 : ℕ) : ℚ) / ((⟨n, hn_pos⟩ : ℕ+) : ℚ)) +
          (((e + 1 : ℕ) : ℚ) / ((⟨S.card, hgood_pos⟩ : ℕ+) : ℚ))) := by
    change ((e + deg - 1 : ℕ) : ℚ) / n + ((e + 1 : ℕ) : ℚ) / S.card < 1
    have hnq_pos : (0 : ℚ) < n := Nat.cast_pos.2 hn_pos
    have hfrac_lt : ((e + 1 : ℕ) : ℚ) / S.card < ((e + 1 : ℕ) : ℚ) / n :=
      div_lt_div_of_pos_left (Nat.cast_pos.2 (Nat.succ_pos e)) hnq_pos
        (Nat.cast_lt.2 hS)
    have hsum_eq : ((e + deg - 1 : ℕ) : ℚ) / n + ((e + 1 : ℕ) : ℚ) / n =
        ((2 * e + deg : ℕ) : ℚ) / n := by
      rw [← add_div, ← Nat.cast_add, show e + deg - 1 + (e + 1) = 2 * e + deg by omega]
    have hle_one : ((2 * e + deg : ℕ) : ℚ) / n ≤ 1 :=
      (div_le_one hnq_pos).2 (Nat.cast_le.2 h2e_deg_le_n)
    exact ((add_lt_add_of_le_of_lt le_rfl hfrac_lt).trans_eq hsum_eq).trans_le hle_one
  obtain ⟨P, hBA, hP_degX, hP_degY, ⟨Q_x, hQx_card, hQx_sub, hQx_eval⟩, _⟩ :=
    polishchuk_spielman
      (a_x := e) (a_y := e) (b_x := e + deg - 1) (b_y := e + 1)
      (n_x := ⟨n, hn_pos⟩) (n_y := ⟨S.card, hgood_pos⟩)
      (h_bx_ge_ax := by omega) (h_by_ge_ay := by omega)
      (A := A) (B := B) hA0 hA_degX hB_degX hA_degY hB_degY
      P_x P_y quot_x quot_y h_card_Px h_card_Py h_quot_x h_quot_y h_le_1
  have hP_degX' : Polynomial.Bivariate.degreeX P ≤ deg - 1 := by
    omega
  let S0 : Finset ι := Q_x.preimage domain domain.injective.injOn
  have hS0_card_nat : n - e ≤ S0.card := by
    have himg : S0.map domain = Q_x := by
      ext x
      constructor
      · intro hx
        rcases Finset.mem_map.mp hx with ⟨i, hi, rfl⟩
        exact Finset.mem_preimage.mp hi
      · intro hx
        rcases Finset.mem_map.mp (hQx_sub hx) with ⟨i, -, rfl⟩
        exact Finset.mem_map.mpr ⟨i, Finset.mem_preimage.mpr hx, rfl⟩
    have hcard_eq : S0.card = Q_x.card := by
      calc
        S0.card = (S0.map domain).card := by symm; simp
        _ = Q_x.card := by simp [himg]
    exact by simpa [S0, hcard_eq, n, e] using hQx_card
  have hS0_card :
      (1 - δ) * (Fintype.card ι : ℝ≥0) ≤ (S0.card : ℝ≥0) := by
    have hnat : n - Nat.floor (δ * n) ≤ S0.card := by
      simpa [n, e] using hS0_card_nat
    simpa [n] using (Code.relDist_floor_bound_iff_complement_bound n S0.card δ).mp hnat
  refine RS_jointAgreement_of_evalX_eq
    (lt_of_le_of_lt hP_degX' (Nat.pred_lt hdeg_pos.ne')) S0 hS0_card fun i hi => ?_
  have hEval : Polynomial.Bivariate.evalX (domain i) P = quot_y (domain i) :=
    hQx_eval _ (Finset.mem_preimage.mp hi)
  simpa only [quot_y, Function.leftInverse_invFun domain.injective i] using hEval

open Polynomial in
omit [DecidableEq ι] in
/-- If `|ι| < deg`, then every word is a Reed-Solomon codeword, so any two words have joint
agreement. -/
private theorem RS_jointAgreement_of_card_lt_deg {deg : ℕ} {domain : ι ↪ F} {δ : ℝ≥0}
    (hdeg_gt : Fintype.card ι < deg) (u : WordStack F (Fin 2) ι) :
    jointAgreement (C := ReedSolomon.code domain deg) (δ := δ) (W := u) := by
  classical
  let p0 : F[X] := Lagrange.interpolate Finset.univ domain (u 0)
  let p1 : F[X] := Lagrange.interpolate Finset.univ domain (u 1)
  have hp_mem (p : F[X]) (w : ι → F)
      (hp_eval : ∀ i, p.eval (domain i) = w i)
      (hp_deg : p.degree < (Fintype.card ι : WithBot ℕ)) :
      w ∈ ReedSolomon.code domain deg := by
    refine ⟨p, ?_, ?_⟩
    · have hdeg_gt' : (Fintype.card ι : WithBot ℕ) < deg := by
        exact_mod_cast hdeg_gt
      have hp_deg' : p.degree < deg := lt_of_lt_of_le hp_deg (le_of_lt hdeg_gt')
      simpa [Polynomial.mem_degreeLT] using hp_deg'
    · ext i
      exact hp_eval i
  have hp0_deg : p0.degree < (Fintype.card ι : WithBot ℕ) := by
    simpa [p0] using
      (Lagrange.degree_interpolate_lt (s := Finset.univ) (v := domain) (r := u 0)
        (by intro x _ y _ hxy; exact domain.injective hxy))
  have hp1_deg : p1.degree < (Fintype.card ι : WithBot ℕ) := by
    simpa [p1] using
      (Lagrange.degree_interpolate_lt (s := Finset.univ) (v := domain) (r := u 1)
        (by intro x _ y _ hxy; exact domain.injective hxy))
  have hp0_eval : ∀ i, p0.eval (domain i) = u 0 i := by
    intro i
    simpa [p0] using
      (Lagrange.eval_interpolate_at_node (s := Finset.univ)
        (v := domain) (r := u 0)
        (by intro x hx y hy hxy; exact domain.injective hxy)
        (by simp : i ∈ (Finset.univ : Finset ι)))
  have hp1_eval : ∀ i, p1.eval (domain i) = u 1 i := by
    intro i
    simpa [p1] using
      (Lagrange.eval_interpolate_at_node (s := Finset.univ)
        (v := domain) (r := u 1)
        (by intro x hx y hy hxy; exact domain.injective hxy)
        (by simp : i ∈ (Finset.univ : Finset ι)))
  have huniv_card :
      (1 - δ) * (Fintype.card ι : ℝ≥0) ≤
        ((Finset.univ : Finset ι).card : ℝ≥0) := by
    simp
  refine ⟨Finset.univ, huniv_card, ?_⟩
  use Code.finMapTwoWords (u 0) (u 1)
  intro k
  fin_cases k
  · constructor
    · exact hp_mem p0 (u 0) hp0_eval hp0_deg
    · intro i hi
      simp [Code.finMapTwoWords]
  · constructor
    · exact hp_mem p1 (u 1) hp1_eval hp1_deg
    · intro i hi
      simp [Code.finMapTwoWords]

open scoped BigOperators in
open scoped Polynomial.Bivariate in
open Polynomial in
open Polynomial.Bivariate in
open BerlekampWelch in
omit [DecidableEq ι] in
theorem RS_jointAgreement_of_goodCoeffs_card_gt {deg : ℕ} {domain : ι ↪ F} {δ : ℝ≥0}
    (hδ : δ ≤ relativeUniqueDecodingRadius (ι := ι) (F := F)
      (C := ReedSolomon.code domain deg))
    (u : WordStack F (Fin 2) ι)
    (S : Finset F) (hgood : ∀ z ∈ S, δᵣ(u 0 + z • u 1, ReedSolomon.code domain deg) ≤ δ)
    (hS : S.card > Fintype.card ι) :
    jointAgreement (C := ReedSolomon.code domain deg) (δ := δ) (W := u) := by
  by_cases hdeg_zero : deg = 0
  · subst hdeg_zero
    exact RS_jointAgreement_code_zero_of_goodCoeffs_card_gt u S hgood hS
  · by_cases hdeg_le : deg ≤ Fintype.card ι
    · have : NeZero deg := ⟨hdeg_zero⟩
      exact RS_jointAgreement_of_goodCoeffs_card_gt_of_deg_le_card hdeg_le hδ u S hgood hS
    · exact RS_jointAgreement_of_card_lt_deg (Nat.lt_of_not_ge hdeg_le) u

end CoreResults

end ProximityGap
