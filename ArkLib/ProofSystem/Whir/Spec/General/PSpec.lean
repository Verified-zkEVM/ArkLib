/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dom Henderson, František Silváši, Julian Sutherland
-/
module

public import ArkLib.ProofSystem.Whir.Spec.General.RoundTypes

@[expose]
public section Public

namespace Whir

namespace Spec

section RecSpec

variable {F : Type} [Field F] [DecidableEq F]
         {log_order : ℕ}
         {num_vars : ℕ}
         {num_sumcheck_rounds : Fin (num_vars + 1)}

@[grind .]
lemma lt_numVarsRec_add_one_of_sum {num_vars M : ℕ} {k : ℕ → ℕ} {i : Fin M}
  (h : ∑ j : Fin M, k j ≤ num_vars) : k i < numVarsRec num_vars k i + 1 := by
  rw [numVarsRec_eq, Fin.sum_univ_eq_sum_range k i]
  rw [Fin.sum_univ_eq_sum_range k M] at h
  have h_prefix : ∑ j ∈ Finset.range (i.val + 1), k j ≤ ∑ j ∈ Finset.range M, k j :=
    Finset.sum_le_sum_of_subset (Finset.range_subset_range.mpr i.isLt)
  rw [Finset.sum_range_succ] at h_prefix
  omega

/--
The statement is like this to ensure good defeq behaviour and typeclass inference.
-/
abbrev pSpecDefeqViable
  (domain : Domain.SmoothCosetFftDomain log_order F)
  (num_vars : ℕ)
  (num_sumcheck_rounds : ℕ → ℕ)
  (num_queries : ℕ)
  (round : ℕ)
  (h : num_sumcheck_rounds round < numVarsRec num_vars num_sumcheck_rounds round + 1) :=
  let r : Fin (numVarsRec num_vars num_sumcheck_rounds round + 1) :=
    ⟨num_sumcheck_rounds round, h⟩
  Sumcheck.Spec.pSpec F (deg := 2) r ++ₚ
  restPSpec (subdomainRec domain num_sumcheck_rounds round) r num_queries


end RecSpec


section EndingSpec

open MvPolynomial in
/--
p. 33 - 3. + 4.
-/
abbrev pSpecFinal
         (F : Type) [Field F] [DecidableEq F]
         (num_vars : ℕ)
         {log_order : ℕ}
         (repetition_param : ℕ)
         (final_folding_parameter : ℕ)
         (domain : Domain.SmoothCosetFftDomain log_order F) : ProtocolSpec 2 :=
  ⟨
    !v[.P_to_V, .V_to_P],
    !v[
      F⦃≤1⦄[X Fin num_vars],
      Fin repetition_param → domain.subdomain final_folding_parameter
      -- L_{M-1}^{2^{k_{M-1}}}
      --         _____________ this does this bit, so we need to pass `L_{M-1}`
    ]
  ⟩

instance {F} [Field F] [DecidableEq F] {num_vars} {repetition_param log_order : ℕ}
         {final_folding_parameter : ℕ}
         {domain : Domain.SmoothCosetFftDomain log_order F} :
  ∀ j,
    OracleInterface (
      (pSpecFinal F num_vars repetition_param
                  final_folding_parameter domain).Message j)
  | _ => OracleInterface.instDefault

end EndingSpec

end Spec

end Whir

end Public
