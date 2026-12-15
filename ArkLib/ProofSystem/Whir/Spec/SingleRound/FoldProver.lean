/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dom Henderson, František Silváši, Julian Sutherland
-/
module

public import ArkLib.ProofSystem.Sumcheck.Spec.SingleRound
public import ArkLib.ProofSystem.Whir.Spec.Data
public import ArkLib.ProofSystem.Whir.Spec.SingleRound.FoldPSpec
public import ArkLib.ProofSystem.Whir.Spec.Utils

/-! # WHIR: prover of the fold phase -/

@[expose]
public section

namespace Whir

namespace Spec

open Polynomial MvPolynomial in
structure ProverStateRound0
  {F : Type} [Field F]
  {log_order : ℕ}
  (domain : Domain.SmoothCosetFftDomain log_order F)
  (num_sumcheck_rounds : ℕ)
  (num_vars : ℕ)
  (degZ degX : ℕ)
where
  α : Fin num_sumcheck_rounds → F
  f_hat : F⦃≤ 1⦄[X Fin num_vars]
  sumcheck_target : F
  ω_hat : WeightPolynomial F num_vars degZ degX

open Polynomial MvPolynomial in
structure ProverStateRound1
  {F : Type} [Field F] [DecidableEq F]
  {log_order : ℕ}
  (domain : Domain.SmoothCosetFftDomain log_order F)
  (num_sumcheck_rounds : ℕ)
  (num_vars : ℕ)
  (degZ degX : ℕ)
where
  α : Fin num_sumcheck_rounds → F
  f_hat : F⦃≤ 1⦄[X Fin num_vars]
  g : (domain.subdomain num_sumcheck_rounds) → F
  g_hat : F⦃≤ 1⦄[X Fin (num_vars - num_sumcheck_rounds)]
  ω_hat : WeightPolynomial F num_vars degZ degX
  sumcheck_target : F

open Polynomial MvPolynomial in
structure ProverStateRound2
  {F : Type} [Field F] [DecidableEq F]
  {log_order : ℕ}
  (domain : Domain.SmoothCosetFftDomain log_order F)
  (num_sumcheck_rounds : ℕ)
  (num_vars : ℕ)
  (degZ degX : ℕ)
where
  α : Fin num_sumcheck_rounds → F
  f_hat : F⦃≤ 1⦄[X Fin num_vars]
  g : (domain.subdomain num_sumcheck_rounds) → F
  g_hat : F⦃≤ 1⦄[X Fin (num_vars - num_sumcheck_rounds)]
  sumcheck_target : F
  ω_hat : WeightPolynomial F num_vars degZ degX
  z0 : Fin (num_vars - num_sumcheck_rounds) → F

open Polynomial MvPolynomial in
structure ProverStateRound3
  {F : Type} [Field F] [DecidableEq F]
  {log_order : ℕ}
  (domain : Domain.SmoothCosetFftDomain log_order F)
  (num_sumcheck_rounds : ℕ)
  (num_vars : ℕ)
  (degZ degX : ℕ)
where
  α : Fin num_sumcheck_rounds → F
  f_hat : F⦃≤ 1⦄[X Fin num_vars]
  g : (domain.subdomain num_sumcheck_rounds) → F
  g_hat : F⦃≤ 1⦄[X Fin (num_vars - num_sumcheck_rounds)]
  sumcheck_target : F
  ω_hat : WeightPolynomial F num_vars degZ degX
  y : F
  z0 : Fin (num_vars - num_sumcheck_rounds) → F

open Polynomial MvPolynomial in
structure ProverStateRound4
  {F : Type} [Field F] [DecidableEq F]
  {log_order : ℕ}
  (domain : Domain.SmoothCosetFftDomain log_order F)
  (num_sumcheck_rounds : ℕ)
  (num_vars : ℕ)
  (degZ degX : ℕ)
  (num_queries : ℕ)
where
  α : Fin num_sumcheck_rounds → F
  f_hat : F⦃≤ 1⦄[X Fin num_vars]
  g : (domain.subdomain num_sumcheck_rounds) → F
  g_hat : F⦃≤ 1⦄[X Fin (num_vars - num_sumcheck_rounds)]
  γ : F
  sumcheck_target : F
  ω_hat : WeightPolynomial F num_vars degZ degX
  y : F
  zs : Fin (num_queries + 1) → Fin (num_vars - num_sumcheck_rounds) → F


-- TODO generalise and move
open MvPolynomial in
lemma g_hat_degree {F : Type} [inst : Field F] {log_order : ℕ}
    (domain : Domain.SmoothCosetFftDomain log_order F)
  {num_vars degZ degX : ℕ}
  (num_sumcheck_rounds : Fin (num_vars + 1))
  (state : ProverStateRound0 domain (↑num_sumcheck_rounds) num_vars degZ degX) :
  let alpha := state.α;
  let f_hat := state.f_hat;
  f_hat.val.eval₂ C (fun (v : Fin num_vars) ↦
    if h : v.val < num_sumcheck_rounds.val
    then C (alpha ⟨↑v, h⟩)
    else X ⟨↑v - ↑num_sumcheck_rounds, by grind⟩
  ) ∈
    F⦃≤ 1⦄[X Fin (num_vars - ↑num_sumcheck_rounds)] := by
  rw [MvPolynomial.mem_restrictDegree_iff_degreeOf_le]
  intros i
  have h := state.f_hat.2
  unfold MvPolynomial.eval₂
  rw [MvPolynomial.degreeOf_le_iff]
  simp only [dite_pow, MvPolynomial.mem_support_iff, AddMonoidAlgebra.coeff_finsuppSum,
    Finsupp.sum_apply, coeff_C_mul, ne_eq]
  intros m h'
  rw [sum_def] at h'
  rcases Finset.exists_ne_zero_of_sum_ne_zero h' with ⟨m', m'_in, h'⟩
  simp only [ne_eq, mul_eq_zero, not_or] at h'
  obtain ⟨m'_is_f_hat_coeff, h'⟩ := h'
  simp only [Finsupp.prod] at h'
  have :
    (∏ x ∈ m'.support,
      if h : ↑x < num_sumcheck_rounds.1
      then C (state.α ⟨↑x, h⟩) ^ m' x
      else
        (X (⟨x.1 - num_sumcheck_rounds.1, by grind⟩ :
          Fin (num_vars - num_sumcheck_rounds.1)) :
          F[X Fin (num_vars - num_sumcheck_rounds.1)]) ^ m' x) =
        MvPolynomial.monomial
          (∑ x ∈ m'.support,
            if h : ↑x < num_sumcheck_rounds.1 then 0
            else Finsupp.single
              (⟨x.1 - num_sumcheck_rounds.1, by grind⟩ :
                Fin (num_vars - num_sumcheck_rounds.1)) (m' x))
          (∏ x ∈ m'.support,
            if h : ↑x < num_sumcheck_rounds.1 then state.α ⟨↑x, h⟩ ^ m' x else 1) := by
    rw [monomial_sum_prod]
    refine Finset.prod_congr rfl fun x _ => ?_
    split_ifs
    · rw [← C_pow, C_apply]
    · rw [MvPolynomial.X_pow_eq_monomial]
  rw [this, coeff_monomial] at h'
  split_ifs at h' with h''
  · rw [← h'', Finsupp.finsetSum_apply]
    rw [Finset.sum_eq_single ⟨i.1 + num_sumcheck_rounds.1, by omega⟩]
    · simp only [add_lt_iff_neg_right, not_lt_zero, ↓reduceDIte, add_tsub_cancel_right,
      Fin.eta, Finsupp.single_eq_same, ge_iff_le]
      apply (mem_restrictDegree _ _ _).mp h m' m'_in
    · intro x _ h''
      split
      · rfl
      · rw [Finsupp.single_apply]
        split_ifs with hi
        · exfalso
          apply h''
          ext
          simp only [Fin.ext_iff] at hi
          simp only
          omega
        · rfl
    · intro h''
      rw [Finsupp.notMem_support_iff.mp h'']
      simp
  · simp at h'


open MvPolynomial in
noncomputable def foldProver
  {ι : Type} (oSpec : OracleSpec ι)
  {F : Type} [Field F] [DecidableEq F] [SampleableType F] [Inhabited F]
  {log_order : ℕ}
  (domain : Domain.SmoothCosetFftDomain log_order F)
  (num_vars : ℕ)
  {degZ degX : ℕ} [NeZero degZ] [NeZero degX]
  (num_sumcheck_rounds : Fin (num_vars + 1))
  (num_queries : ℕ) :
  OracleProver
    oSpec
    (Statement F num_vars degZ degX × Sumcheck.Spec.StatementRound F num_vars num_sumcheck_rounds)
    (OracleStatementPre domain)
    (WitnessPreSumcheck F num_vars)
    (Statement F (num_vars - num_sumcheck_rounds) degZ degX)
    (OracleStatementPre (Domain.CosetFftDomain.subdomain domain num_sumcheck_rounds.1))
    (WitnessPreSumcheck F (num_vars - num_sumcheck_rounds))
    (foldPSpec domain num_sumcheck_rounds num_queries)
where
  PrvState (round : Fin 5) := match round with
    | 0 => ProverStateRound0 domain num_sumcheck_rounds num_vars degZ degX
    | 1 => ProverStateRound1 domain num_sumcheck_rounds num_vars degZ degX
    | 2 => ProverStateRound2 domain num_sumcheck_rounds num_vars degZ degX
    | 3 => ProverStateRound3 domain num_sumcheck_rounds num_vars degZ degX
    | 4 => ProverStateRound4 domain num_sumcheck_rounds num_vars degZ degX num_queries

  input ins :=
    let whir_statement := ins.1.1.1
    let sumcheck_statement := ins.1.1.2
    let witness := ins.2
    {
      α := sumcheck_statement.challenges
      f_hat := witness.f_hat
      sumcheck_target := sumcheck_statement.target
      ω_hat := whir_statement.weightPolynomial
    }

  sendMessage msgIdx state := match msgIdx with
    | ⟨0, h⟩ => do -- send folded function
      let alpha := state.α -- Fin num_sumcheck_rounds → F
                         -- challenges from sumcheck
      let f_hat := state.f_hat
      let g_hat_val : F[X Fin (num_vars - ↑num_sumcheck_rounds)] :=
        f_hat.val.eval₂
          MvPolynomial.C
          (fun v ↦
            if h : v.val < num_sumcheck_rounds.val
            then MvPolynomial.C (alpha ⟨v.val, h⟩)
            else MvPolynomial.X ⟨v.val - num_sumcheck_rounds, by grind⟩
          )
      let g_hat := ⟨g_hat_val, g_hat_degree domain num_sumcheck_rounds state⟩
      let g : domain.subdomain num_sumcheck_rounds.1 → F := fun x =>
        g_hat.val.eval (fun i ↦ (x : F) ^ (2 ^ i.1))
      let msg := g
      let newState := {
        α := state.α
        f_hat := f_hat
        g := g
        g_hat := g_hat
        sumcheck_target := state.sumcheck_target
        ω_hat := state.ω_hat
      }
      return (msg, newState)
    | ⟨1, h⟩ => nomatch h
    | ⟨2, h⟩ => do -- out of domain answer
      let g_hat := state.g_hat
      let z0 := state.z0
      let y0 : F := g_hat.val.eval z0
      let msg := y0
      let newState := {
        α := state.α
        f_hat := state.f_hat
        g := state.g
        g_hat := state.g_hat
        sumcheck_target := state.sumcheck_target
        ω_hat := state.ω_hat
        y := y0
        z0 := state.z0
      }
      return (msg, newState)
    | ⟨3, h⟩ => nomatch h

  receiveChallenge msgIdx state := match msgIdx with
    | ⟨0, h⟩ => nomatch h
    | ⟨1, h⟩ => do -- receive out of domain sample
      return fun challenge => (
        let z0 : F := challenge
        let z0 : Fin (num_vars - ↑num_sumcheck_rounds) → F :=
          fun i ↦ z0 ^ (2 ^ i.1)
        let newState := {
          α := state.α
          f_hat := state.f_hat
          g := state.g
          g_hat := state.g_hat
          sumcheck_target := state.sumcheck_target
          ω_hat := state.ω_hat
          z0 := z0
        }
        newState
      )
    | ⟨2, h⟩ => nomatch h
    | ⟨3, h⟩ => do
      return fun challenge => (
        let zs := challenge.1
        let zs := Fin.cases state.z0
          (fun i e ↦ (domain.subdomain num_sumcheck_rounds (zs i)) ^ (2 ^ e.1))
        let γ := challenge.2
        let newState := {
          α := state.α
          γ := γ
          f_hat := state.f_hat
          g := state.g
          g_hat := state.g_hat
          sumcheck_target := state.sumcheck_target
          ω_hat := state.ω_hat
          y := state.y
          zs := zs
        }
        newState -- set up for next round
      )

  output state := do
    -- Fold(f, α)(z) = ĝ(pow(z, m - k)), see
    -- `ProximityGap.iteratedFoldWord_eq_evalOnPoints_powAlgHom` (Claim 4.15 of [ACFY24])
    let ys : Vector F (num_queries + 1) := Vector.cast (by grind) (
      #v[state.y] ++
      Vector.ofFn (fun j : Fin num_queries => state.g_hat.val.eval (state.zs j.succ))
    )
    let γ : F := state.γ
    let zs := state.zs
    --
    let αs_poly : Fin num_sumcheck_rounds → F[X Fin (num_vars - num_sumcheck_rounds + 1)] :=
      fun i => MvPolynomial.C (state.α i)
    -- (Z, ..α, ..X)
    let w_hat_vars : Fin (num_vars + 1) → F[X Fin (num_vars - num_sumcheck_rounds + 1)] :=
      Fin.cases
        (MvPolynomial.X 0)
        (fun (x : Fin num_vars) => if h : x.val < num_sumcheck_rounds
          then αs_poly ⟨x.val, h⟩
          else MvPolynomial.X (Fin.mk (x.val - num_sumcheck_rounds + 1) (by grind))
        )
    --
    let γ_poly : F[X Fin (num_vars - num_sumcheck_rounds + 1)] := MvPolynomial.C γ
    let eq : Fin (num_queries + 1) → F[X Fin (num_vars - num_sumcheck_rounds + 1)] := fun i =>
      ∏ (j : Fin (num_vars - num_sumcheck_rounds)), (
        let b := MvPolynomial.C (zs i j)
        let z := MvPolynomial.X j.succ
        b * z + (1 - b) * (1 - z)
      )
    --
    let newWeightPolynomial : WeightPolynomial F (num_vars - num_sumcheck_rounds) degZ degX :=
      ⟨
        state.ω_hat.val.eval₂ MvPolynomial.C w_hat_vars +
        MvPolynomial.X 0 * ∑ (i : Fin (num_queries + 1)), γ_poly ^ (i.val + 1) * eq i,
        Utils.whirWeightPolynomial_mem_restrictDegree state.ω_hat.2 state.α zs γ
      ⟩
    let newTarget :=
      state.sumcheck_target + ∑ i, γ ^ (i.1 + 1) * ys.get i
    --
    let statement := {
      target := newTarget
      weightPolynomial := newWeightPolynomial
    }
    let oracleStatement := fun idx => match idx with
      | .CodeWord => state.g
    let witness := {
      f_hat := state.g_hat
    }
    --
    return ((statement, oracleStatement), witness)

end Spec

end Whir

end
