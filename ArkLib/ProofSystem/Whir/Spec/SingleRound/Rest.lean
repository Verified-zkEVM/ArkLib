/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dom Henderson, František Silváši, Julian Sutherland
-/
module

public import ArkLib.ProofSystem.Whir.Spec.SingleRound.Sumcheck

@[expose]
public section

namespace Whir

namespace Spec

section ProtocolSpec

-- The non-sumcheck parts of the pSpec
namespace pSpec

def sendFoldedFunction
    {F : Type} [Field F] [DecidableEq F]
    {n : ℕ}
    (domain : Domain.SmoothCosetFftDomain n F)
    (k : ℕ)
: ProtocolSpec 1 :=
    ⟨
        !v[.P_to_V],
        !v[domain.subdomain k → F]
    ⟩

def outOfDomainSample (F : Type)
: ProtocolSpec 1 :=
    ⟨
        !v[.V_to_P],
        !v[F]
    ⟩

def outOfDomainAnswer (F : Type)
: ProtocolSpec 1 :=
    ⟨
        !v[.P_to_V],
        !v[F]
    ⟩

def shiftQueriesAndCombinationRandomness
    {F : Type} [Field F] [DecidableEq F]
    (num_sumcheck_rounds : ℕ)
    (num_queries : ℕ) --t
    {n}
    (domain : Domain.SmoothCosetFftDomain n F) -- L
: ProtocolSpec 1 :=
    let Zs := (Fin num_queries → (domain.subdomain num_sumcheck_rounds).toFinset)
⟨
    !v[.V_to_P],
    !v[Zs × F]
⟩

end pSpec

end ProtocolSpec


def restPSpec
  {F : Type} [Field F] [DecidableEq F]
  {log_order : ℕ}
  (domain : Domain.SmoothCosetFftDomain log_order F)
  {num_vars : ℕ}
  (num_sumcheck_rounds : Fin (num_vars + 1))
  (num_queries : ℕ)
: ProtocolSpec 4 :=
  (pSpec.sendFoldedFunction domain num_sumcheck_rounds) ++ₚ
  (pSpec.outOfDomainSample F) ++ₚ
  (pSpec.outOfDomainAnswer F) ++ₚ
  (pSpec.shiftQueriesAndCombinationRandomness num_sumcheck_rounds num_queries domain)

def restPSpec.foldedFunction
  {F : Type} [Field F] [DecidableEq F]
  {log_order : ℕ}
  {domain : Domain.SmoothCosetFftDomain log_order F}
  {num_vars : ℕ}
  {num_sumcheck_rounds : Fin (num_vars + 1)}
  {num_queries : ℕ}
: (restPSpec domain num_sumcheck_rounds num_queries).MessageIdx := ⟨0, rfl⟩
def restPSpec.outOfDomainSample
  {F : Type} [Field F] [DecidableEq F]
  {log_order : ℕ}
  {domain : Domain.SmoothCosetFftDomain log_order F}
  {num_vars : ℕ}
  {num_sumcheck_rounds : Fin (num_vars + 1)}
  {num_queries : ℕ}
: (restPSpec domain num_sumcheck_rounds num_queries).ChallengeIdx := ⟨1, rfl⟩
def restPSpec.outOfDomainAnswer
  {F : Type} [Field F] [DecidableEq F]
  {log_order : ℕ}
  {domain : Domain.SmoothCosetFftDomain log_order F}
  {num_vars : ℕ}
  {num_sumcheck_rounds : Fin (num_vars + 1)}
  {num_queries : ℕ}
: (restPSpec domain num_sumcheck_rounds num_queries).MessageIdx := ⟨2, rfl⟩
def restPSpec.shiftQueriesAndCombinationRandomness
  {F : Type} [Field F] [DecidableEq F]
  {log_order : ℕ}
  {domain : Domain.SmoothCosetFftDomain log_order F}
  {num_vars : ℕ}
  {num_sumcheck_rounds : Fin (num_vars + 1)}
  {num_queries : ℕ}
: (restPSpec domain num_sumcheck_rounds num_queries).ChallengeIdx := ⟨3, rfl⟩


instance restPSpecInstance
  {F : Type} [Field F] [DecidableEq F]
  {log_order : ℕ}
  (domain : Domain.SmoothCosetFftDomain log_order F)
  {num_vars : ℕ}
  (num_sumcheck_rounds : Fin (num_vars + 1))
  (num_queries : ℕ)
  (idx : (restPSpec domain num_sumcheck_rounds num_queries).MessageIdx)
: OracleInterface ((restPSpec domain num_sumcheck_rounds num_queries).Message idx)
where
  Query := match idx with
    | ⟨0, _⟩ =>  domain.subdomain num_sumcheck_rounds.1
    | ⟨1, h⟩ => nomatch h
    | ⟨2, _⟩ => Unit
    | ⟨3, h⟩ => nomatch h
  toOC.spec := match idx with
    | ⟨0, _⟩ =>  fun _ => F
    | ⟨1, h⟩ => nomatch h
    | ⟨2, _⟩ => fun _ => F
    | ⟨3, h⟩ => nomatch h
  toOC.impl := match idx with
    | ⟨0, _⟩ => fun point => do
      let folded_function ← read
      return (folded_function point)
    | ⟨1, h⟩ => nomatch h
    | ⟨2, _⟩ => fun _ => do
      let answer ← read
      return answer
    | ⟨3, h⟩ => nomatch h

open Polynomial MvPolynomial in
structure ProverStateRound0
  {F : Type} [Field F]
  {log_order : ℕ}
  (domain : Domain.SmoothCosetFftDomain log_order F)
  (num_sumcheck_rounds : ℕ)
  (num_vars : ℕ)
where
  α : Fin num_sumcheck_rounds → F
  f_hat : F⦃≤ 1⦄[X Fin num_vars]
  h_hat_k : F⦃≤ 2⦄[X]
  ω_hat : F⦃≤ 1⦄[X Fin (num_vars + 1)]

open Polynomial MvPolynomial in
structure ProverStateRound1
  {F : Type} [Field F] [DecidableEq F]
  {log_order : ℕ}
  (domain : Domain.SmoothCosetFftDomain log_order F)
  (num_sumcheck_rounds : ℕ)
  (num_vars : ℕ)
where
  α : Fin num_sumcheck_rounds → F
  f_hat : F⦃≤ 1⦄[X Fin num_vars]
  g : (domain.subdomain num_sumcheck_rounds) → F
  g_hat : F⦃≤ 1⦄[X Fin (num_vars - num_sumcheck_rounds)]
  ω_hat : F⦃≤ 1⦄[X Fin (num_vars + 1)]
  h_hat_k : F⦃≤ 2⦄[X]

open Polynomial MvPolynomial in
structure ProverStateRound2
  {F : Type} [Field F] [DecidableEq F]
  {log_order : ℕ}
  (domain : Domain.SmoothCosetFftDomain log_order F)
  (num_sumcheck_rounds : ℕ)
  (num_vars : ℕ)
where
  α : Fin num_sumcheck_rounds → F
  f_hat : F⦃≤ 1⦄[X Fin num_vars]
  g : (domain.subdomain num_sumcheck_rounds) → F
  g_hat : F⦃≤ 1⦄[X Fin (num_vars - num_sumcheck_rounds)]
  h_hat_k : F⦃≤ 2⦄[X]
  ω_hat : F⦃≤ 1⦄[X Fin (num_vars + 1)]
  z0 : Fin (num_vars - num_sumcheck_rounds) → F

open Polynomial MvPolynomial in
structure ProverStateRound3
  {F : Type} [Field F] [DecidableEq F]
  {log_order : ℕ}
  (domain : Domain.SmoothCosetFftDomain log_order F)
  (num_sumcheck_rounds : ℕ)
  (num_vars : ℕ)
where
  α : Fin num_sumcheck_rounds → F
  f_hat : F⦃≤ 1⦄[X Fin num_vars]
  g : (domain.subdomain num_sumcheck_rounds) → F
  g_hat : F⦃≤ 1⦄[X Fin (num_vars - num_sumcheck_rounds)]
  h_hat_k : F⦃≤ 2⦄[X]
  ω_hat : F⦃≤ 1⦄[X Fin (num_vars + 1)]
  y : F
  z0 : Fin (num_vars - num_sumcheck_rounds) → F

open Polynomial MvPolynomial in
structure ProverStateRound4
  {F : Type} [Field F] [DecidableEq F]
  {log_order : ℕ}
  (domain : Domain.SmoothCosetFftDomain log_order F)
  (num_sumcheck_rounds : ℕ)
  (num_vars : ℕ)
  (num_queries : ℕ)
where
  α : Fin num_sumcheck_rounds → F
  f_hat : F⦃≤ 1⦄[X Fin num_vars]
  g : (domain.subdomain num_sumcheck_rounds) → F
  g_hat : F⦃≤ 1⦄[X Fin (num_vars - num_sumcheck_rounds)]
  γ : F
  h_hat_k : F⦃≤ 2⦄[X]
  ω_hat : F⦃≤ 1⦄[X Fin (num_vars + 1)]
  y : F
  zs : Fin (num_queries + 1) → Fin (num_vars - num_sumcheck_rounds) → F

open MvPolynomial in
noncomputable def restProver
  {ι : Type} (oSpec : OracleSpec ι)
  {F : Type} [Field F] [DecidableEq F] [SampleableType F] [Inhabited F]
  {log_order : ℕ}
  (domain : Domain.SmoothCosetFftDomain log_order F)
  (num_vars : ℕ)
  (num_sumcheck_rounds : Fin (num_vars + 1))
  (h_num_sumcheck_rounds : num_sumcheck_rounds > 0)
  (num_queries : ℕ)
:
  OracleProver
    oSpec
    (Statement F num_vars × Sumcheck.Spec.StatementRound F num_vars num_sumcheck_rounds)
    (OracleStatementMid domain)
    (WitnessPreSumcheck F num_vars)
    (Statement F (num_vars - num_sumcheck_rounds))
    (OracleStatementPre (Domain.CosetFftDomain.subdomain domain num_sumcheck_rounds.1))
    (WitnessPreSumcheck F (num_vars - num_sumcheck_rounds))
    (restPSpec domain num_sumcheck_rounds num_queries)
where
  PrvState (round : Fin 5) := match round with
    | 0 => ProverStateRound0 domain num_sumcheck_rounds num_vars
    | 1 => ProverStateRound1 domain num_sumcheck_rounds num_vars
    | 2 => ProverStateRound2 domain num_sumcheck_rounds num_vars
    | 3 => ProverStateRound3 domain num_sumcheck_rounds num_vars
    | 4 => ProverStateRound4 domain num_sumcheck_rounds num_vars num_queries

  input ins :=
    let whir_statement := ins.1.1.1
    let sumcheck_statement := ins.1.1.2
    let oracle_statement := ins.1.2
    let witness := ins.2
    {
      α := sumcheck_statement.challenges
      f_hat := witness.f_hat
      h_hat_k := oracle_statement .SumcheckResult
      ω_hat := whir_statement.weightPolynomial
    }

  sendMessage msgIdx state := match msgIdx with
    | ⟨0, h⟩ => do -- send folded function
      let alpha := state.α -- Fin num_sumcheck_rounds → F
                         -- challenges from sumcheck
      let f_hat := state.f_hat
      let g_hat_val : F[X Fin (num_vars - ↑num_sumcheck_rounds)] :=
        MvPolynomial.eval₂
          MvPolynomial.C
          (fun v ↦
            if h : v.val < num_sumcheck_rounds.val
            then MvPolynomial.C (alpha ⟨v.val, h⟩)
            else MvPolynomial.X ⟨v.val - num_sumcheck_rounds, by grind⟩
          )
          f_hat.1
      let g_hat  :=
        ⟨
          g_hat_val,
          by
            rw [MvPolynomial.mem_restrictDegree_iff_degreeOf_le]
            dsimp [g_hat_val]
            intros i
            have h := f_hat.2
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
                then C (alpha ⟨↑x, h⟩) ^ m' x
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
                      if h : ↑x < num_sumcheck_rounds.1 then alpha ⟨↑x, h⟩ ^ m' x else 1) := by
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
        ⟩
      let g : domain.subdomain num_sumcheck_rounds.1 → F := fun x =>
        MvPolynomial.eval (fun i ↦ (x : F) ^ (2 ^ i.1)) g_hat.1
      let msg := g
      let newState := {
        α := state.α
        f_hat := f_hat
        g := g
        g_hat := g_hat
        h_hat_k := state.h_hat_k
        ω_hat := state.ω_hat
      }
      return (msg, newState)
    | ⟨1, h⟩ => nomatch h
    | ⟨2, h⟩ => do -- out of domain answer
      let g_hat := state.g_hat
      let z0 := state.z0
      let y0 : F := MvPolynomial.eval z0 g_hat
      let newState := {
        α := state.α
        f_hat := state.f_hat
        g := state.g
        g_hat := state.g_hat
        h_hat_k := state.h_hat_k
        ω_hat := state.ω_hat
        y := y0
        z0 := state.z0
      }
      return (y0, newState)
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
          h_hat_k := state.h_hat_k
          ω_hat := state.ω_hat
          z0 := z0
        }
        newState
      )
    | ⟨2, h⟩ => nomatch h
    | ⟨3, h⟩ => do
      return fun challenge => (
        let zs := challenge.1
        let zs := Fin.cases state.z0 (fun i e ↦ (zs i) ^ (2 ^ e.1))
        let γ := challenge.2
        let newState := {
          α := state.α
          γ := γ
          f_hat := state.f_hat
          g := state.g
          g_hat := state.g_hat
          h_hat_k := state.h_hat_k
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
      Vector.ofFn (fun j : Fin num_queries => MvPolynomial.eval (state.zs j.succ) state.g_hat.val)
    )
    let γ : F := state.γ
    let α_k : F := state.α ⟨num_sumcheck_rounds.val - 1, by grind⟩
    let h_hat_k := state.h_hat_k.val
    let sum := (ys.mapIdx (fun idx y =>
      let pow := (List.replicate (idx + 1) γ).prod
      pow * y
    )).sum
    let newTarget := Polynomial.eval α_k h_hat_k + sum
    let zs := state.zs
    let αs_poly : Fin num_sumcheck_rounds → F[X Fin (num_vars - num_sumcheck_rounds + 1)] :=
      fun i => MvPolynomial.C (state.α i)
    let w_hat_vars : Fin (num_vars + 1) → F[X Fin (num_vars - num_sumcheck_rounds + 1)] :=
      Fin.cases
        (MvPolynomial.X 0)
        (fun (x : Fin num_vars) => if h : x.val < num_sumcheck_rounds
          then αs_poly ⟨x.val, h⟩
          else MvPolynomial.X (Fin.mk (x.val - num_sumcheck_rounds + 1) (by grind))
        )
    let specialisedWeightPolynomial : F[X Fin (num_vars - num_sumcheck_rounds + 1)] :=
      MvPolynomial.eval₂ MvPolynomial.C w_hat_vars state.ω_hat.val
    let γ_poly : F[X Fin (num_vars - num_sumcheck_rounds + 1)] := MvPolynomial.C γ
    let eq : Fin (num_queries + 1) → F[X Fin (num_vars - num_sumcheck_rounds + 1)] := fun i =>
      ∏ (j : Fin (num_vars - num_sumcheck_rounds)), (
        let b := MvPolynomial.C (zs i j)
        let z := MvPolynomial.X j.succ
        b * z + (1 - b) * (1 - z)
      )
    let sum : F[X Fin (num_vars - num_sumcheck_rounds + 1)] :=
      MvPolynomial.X 0 * ∑ (i : Fin (num_queries + 1)), γ_poly ^ (i.val + 1) * eq i
    let newWeightPolynomial : F⦃≤1⦄[X Fin (num_vars - num_sumcheck_rounds + 1)] :=
      ⟨specialisedWeightPolynomial + sum,
        whirWeightPolynomial_mem_restrictDegree_one _ state.ω_hat.2 state.α zs γ⟩
    let newCodeWord := state.g
    let newCodeWordPolynomial := state.g_hat
    let statement := {
      target := newTarget
      weightPolynomial := newWeightPolynomial
    }
    let oracleStatement := fun idx => match idx with
      | .CodeWord => newCodeWord
    let witness := {
      f_hat := state.g_hat
    }
    return ((statement, oracleStatement), witness)

section SubdomainSqrt

variable {F : Type} [Field F] [DecidableEq F]
  {log_order : ℕ} [NeZero log_order]
  {domain : Domain.SmoothCosetFftDomain log_order F}
  {m : Type → Type} [Monad m]

@[grind =]
theorem mem_subdomain_one_iff_exists_sq {x : F} :
  x ∈ (domain.subdomain 1).toFinset ↔ ∃ y : domain, y.1 * y.1 = x := by
  open Domain CosetFftDomainClass in
  rw [CosetFftDomain.mem_toFinset_iff_mem]
  constructor
  · intro hx
    obtain ⟨y, hy, rfl⟩ :=
      root_exists (ω := domain) (i := 0) (j := 1) NeZero.one_le (by simpa using hx)
    exact ⟨⟨y, CosetFftDomain.mem_toFinset_iff_mem.2 (mem_subdomain_0_iff_mem.1 hy)⟩, by ring⟩
  · rintro ⟨⟨y, hy⟩, rfl⟩
    simpa [← pow_two] using pow_mem_subdomain_of_mem_subdomain_0 (ω := domain) (i := 1)
      NeZero.one_le (mem_subdomain_0_iff_mem.2 (CosetFftDomain.mem_toFinset_iff_mem.1 hy))

noncomputable def subdomainSqrt
  (z : domain.subdomain 1) : domain := (mem_subdomain_one_iff_exists_sq.1 z.2).choose

namespace IKnowWhatIamDoing

scoped prefix:max "√" => subdomainSqrt

scoped instance (priority := low) instNegDomain : Neg domain where
  neg x :=
    ⟨
      -x.1,
      Domain.CosetFftDomain.mem_toFinset_iff_mem.2
        (Domain.CosetFftDomainClass.neg_mem_domain_of_mem
          (Domain.CosetFftDomain.mem_toFinset_iff_mem.1 x.2))
    ⟩

@[simp, grind _=_]
lemma neg_domain_val {x : domain} : (-x).1 = -x.1 := rfl

end IKnowWhatIamDoing

open IKnowWhatIamDoing in
omit [NeZero log_order] in
/--
Paper's `Fold`.
The `domain` has a square root of `z`, so I noncomputably choose the one I want,
because I am evil 😈.

Junk value `0` when `log_order = 0`, where `domain` has a single point and no square roots.
-/
noncomputable def foldAtPoint
  (f : domain → m F) -- codeword
  (α : F) -- challenge
  (z : domain.subdomain 1) -- evaluation_point
  : m F :=
  if h : log_order = 0 then pure 0 else
  haveI : NeZero log_order := ⟨h⟩
  do
  let x   : domain := √z
  let fx  : F      ← f x
  let fy  : F      ← f (-x)
  let lhs : F      := (fx + fy) / 2
  let rhs : F      := α * ((fx - fy) / (2 * x))
  return lhs + rhs

omit [NeZero log_order] in
/--
Paper's hidden recursive `Fold`. Who's evil 😈 now...

> For k ≤ m and α=(α1,...,αk) ∈ Fk we define Fold(f,α): L(2k) → F to equal Fold(f,α) := fk
> where fk is defined recursively as follows: f0 := f, and fi := Fold(fi−1,αi).
> For a set S ⊆ FL we sometimes denote Fold(S,α) := {Fold(f,α) | f ∈ S}.
-/
noncomputable def foldAtPointRec
  (f : domain → m F) -- codeword
  (k : ℕ) -- folding_factor
  (α : Fin k → F) -- challenges
  (z : domain.subdomain k) -- evaluation_point
  : m F :=
  match k with
  | 0 => f ⟨z.1, by simpa using z.2⟩
  | k + 1 =>
    foldAtPoint
      (foldAtPointRec f k (Fin.init α))
      (α (Fin.last k))
      ⟨z.1, by simp⟩

end SubdomainSqrt

section Accessors

variable {OSpecIdx : Type} {oSpec : OracleSpec OSpecIdx}
  {F : Type} [Field F] [DecidableEq F]
  {log_order : ℕ} {domain : Domain.SmoothCosetFftDomain log_order F}
  {num_vars : ℕ} {num_sumcheck_rounds : Fin (num_vars + 1)} {num_queries : ℕ}

abbrev Oracle
  (oSpec : OracleSpec OSpecIdx)
  (domain : Domain.SmoothCosetFftDomain log_order F)
  (num_sumcheck_rounds : Fin (num_vars + 1))
  (num_queries : ℕ) :=
  OracleComp (
    oSpec +
    ([OracleStatementMid domain]ₒ +
    [(restPSpec domain num_sumcheck_rounds num_queries).Message]ₒ)
  )

namespace Oracle

/-- `fᵢ₋₁(x)` -/
def codeWord (x : domain) : Oracle oSpec domain num_sumcheck_rounds num_queries F :=
  OracleComp.queryBind (Sum.inr (Sum.inl ⟨.CodeWord, x⟩)) pure

/-- `hᵢ₋₁,ₖᵢ₋₁(x)` -/
def sumcheckResult (x : F) : Oracle oSpec domain num_sumcheck_rounds num_queries F :=
  OracleComp.queryBind (Sum.inr (Sum.inl ⟨.SumcheckResult, x⟩)) pure

/-- `yᵢ,₀` -/
def outOfDomainAnswer : Oracle oSpec domain num_sumcheck_rounds num_queries F :=
  OracleComp.queryBind (Sum.inr (Sum.inr ⟨restPSpec.outOfDomainAnswer, ()⟩)) pure

end Oracle

namespace Challenges

def shiftQueries (challenges : (restPSpec domain num_sumcheck_rounds num_queries).Challenges) :
  Fin num_queries → domain.subdomain num_sumcheck_rounds :=
  (challenges restPSpec.shiftQueriesAndCombinationRandomness).1

def combinationRandomness
  (challenges : (restPSpec domain num_sumcheck_rounds num_queries).Challenges) : F :=
  (challenges restPSpec.shiftQueriesAndCombinationRandomness).2

end Challenges

end Accessors

open Polynomial MvPolynomial in
noncomputable def restVerifier
  {OSpecIdx : Type} (oSpec : OracleSpec OSpecIdx)
  {F : Type} [Field F] [DecidableEq F] [SampleableType F]
  {log_order : ℕ}
  (domain : Domain.SmoothCosetFftDomain log_order F)
  (num_vars : ℕ)
  (num_sumcheck_rounds : Fin (num_vars + 1))
  (num_queries : ℕ)
:
  OracleVerifier
    oSpec
    (Statement F num_vars × Sumcheck.Spec.StatementRound F num_vars num_sumcheck_rounds)
    (OracleStatementMid domain)
    (Statement F (num_vars - num_sumcheck_rounds))
    (OracleStatementPre (Domain.CosetFftDomain.subdomain domain num_sumcheck_rounds.1))
    (restPSpec domain num_sumcheck_rounds num_queries) :=
    letI Pythia := Oracle oSpec domain num_sumcheck_rounds num_queries
    {
      verify statement challenges :=
      /-
        2. Check main loop: For i = 1, ..., M - 1:
      -/
      let (whirStatement, sumcheckStatement) := statement
      let f_sub_i_sub_one : domain → Pythia _ := Oracle.codeWord
      /-
        a) Let gᵢ₋₁ := Fold(fᵢ₋₁, αᵢ₋₁).
      -/
      let g :=
        foldAtPointRec
          f_sub_i_sub_one -- fᵢ₋₁
          num_sumcheck_rounds -- k
          sumcheckStatement.challenges -- αᵢ₋₁

      /-
        b) ... appropriate locations.
        NB: Technically, the appropriate locations are `fx ← f x` and `f (-x)` in `foldAtPoint`.
      -/
      let shiftPoints := Challenges.shiftQueries challenges
      do
        /-
          Compute the points {gᵢ₋₁(zᵢ,ⱼ)}ⱼ∈[tᵢ₋₁] by querying fᵢ₋₁
        -/
        let gMapShiftpoints ← (Vector.finRange num_queries).mapM fun j ↦ g (shiftPoints j)
        let γᵢ : F := Challenges.combinationRandomness challenges
        let yᵢ₀ : F ← (Oracle.outOfDomainAnswer : Pythia _)
        let αs : Fin num_sumcheck_rounds → F := sumcheckStatement.challenges
        let αs_poly : Fin num_sumcheck_rounds → F[X Fin (num_vars - num_sumcheck_rounds + 1)] :=
          fun i => MvPolynomial.C (αs i)
        let w_hat_vars : Fin (num_vars + 1) → _ := Fin.cases
          (MvPolynomial.X 0)
          (fun (x : Fin num_vars) => if h: x.val < num_sumcheck_rounds
            then αs_poly ⟨x.val, h⟩
            else  MvPolynomial.X (Fin.mk (x.val - num_sumcheck_rounds + 1) (by grind))
          )
        let w_hat : F[X Fin (num_vars - num_sumcheck_rounds + 1)] :=
          MvPolynomial.eval₂ MvPolynomial.C w_hat_vars whirStatement.weightPolynomial.val
        let z0 := challenges restPSpec.outOfDomainSample
        let zs : Fin (num_queries + 1) → F :=
          Fin.cases z0 (shiftPoints ·)
        let γ_poly : F[X Fin (num_vars - num_sumcheck_rounds + 1)] := MvPolynomial.C γᵢ
        let eq
          : Fin (num_queries + 1 ) → F[X Fin (num_vars - num_sumcheck_rounds + 1)]
        := fun i =>
          ∏ (j : Fin (num_vars - num_sumcheck_rounds)), (
            let b := (MvPolynomial.C ((zs i)^(2^j.val)))
            let z := (MvPolynomial.X j.succ)
            b*z + (1 - b) * (1 - z)
          )
        let sum : F[X Fin (num_vars - num_sumcheck_rounds + 1)] :=
          ∑ (i: Fin (num_queries + 1)), γ_poly^(i.val + 1) * eq i
        let w_hat' : F[X Fin (num_vars - num_sumcheck_rounds + 1)] := w_hat + MvPolynomial.X 0 * sum
        return {
          /-
            `ĥᵢ₋₁,ₖᵢ₋₁(αᵢ₋₁,ₖᵢ₋₁) + γᵢ · yᵢ,₀ + ∑_{j=1}^{tᵢ₋₁} γᵢ^{j+1} · gᵢ₋₁(zᵢ,ⱼ)`
          -/
          target :=
            sumcheckStatement.target +
            γᵢ * yᵢ₀ +
            ∑ j : Fin num_queries, γᵢ ^ (j.1 + 1) * gMapShiftpoints.get j
          weightPolynomial :=
            ⟨
              w_hat',
              whirWeightPolynomial_mem_restrictDegree_one _ whirStatement.weightPolynomial.2
                αs (fun i j => zs i ^ 2 ^ j.val) γᵢ
            ⟩
        }

      outputOracle := Sum.inr {
        materializeOutput challenges oracles messages oracleIdx := match oracleIdx with
          | .CodeWord => messages ⟨0, rfl⟩
        simulateOutputQuery challenges query := match query with
          | ⟨.CodeWord, x⟩ => OracleComp.queryBind
            (Sum.inr (Sum.inr ⟨⟨0, rfl⟩, x⟩))
            (fun result => do return result)
        simulateOutputQuery_eq := by
          intro challenges oStmt messages q
          rcases q with ⟨⟨_ | n, hn⟩, args⟩
          · rfl
          · omega
      }
    }

noncomputable def restReduction
  {ι : Type} (oSpec : OracleSpec ι)
  {F : Type} [Field F] [DecidableEq F] [SampleableType F] [Inhabited F]
  {log_order : ℕ}
  (domain : Domain.SmoothCosetFftDomain log_order F)
  (num_vars : ℕ)
  (num_sumcheck_rounds : Fin (num_vars + 1))
  (h_num_sumcheck_rounds : num_sumcheck_rounds > 0)
  (num_queries : ℕ)
: OracleReduction
    oSpec
    (StmtIn := (Statement F num_vars) ×
      (Sumcheck.Spec.StatementRound F num_vars num_sumcheck_rounds)
    )
    (OStmtIn := (OracleStatementMid domain))
    (WitIn := WitnessPreSumcheck F num_vars)
    (StmtOut := (Statement F (num_vars - num_sumcheck_rounds)))
    (OStmtOut := (OracleStatementPre (domain.subdomain num_sumcheck_rounds)))
    (WitOut := WitnessPreSumcheck F (num_vars - num_sumcheck_rounds))
    (pSpec := restPSpec domain num_sumcheck_rounds num_queries)
where
  prover := restProver oSpec domain num_vars num_sumcheck_rounds h_num_sumcheck_rounds num_queries
  verifier :=
    restVerifier oSpec domain num_vars num_sumcheck_rounds num_queries

end Spec

end Whir

end
