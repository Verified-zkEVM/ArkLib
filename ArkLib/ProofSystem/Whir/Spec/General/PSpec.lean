/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dom Henderson, František Silváši, Julian Sutherland
-/
module

public import ArkLib.ProofSystem.Sumcheck.Spec.General
public import ArkLib.ProofSystem.Whir.Spec.General.RoundTypes
public import ArkLib.ProofSystem.Whir.Spec.SingleRound.FoldPSpec

/-! # WHIR: protocol specifications of the rounds and the final step -/

@[expose]
public section Public

namespace Whir

namespace Spec

section RecSpec

variable {F : Type} [Field F] [DecidableEq F]
         {log_order : ℕ}

/--
The statement is like this to ensure good defeq behaviour and typeclass inference.
-/
abbrev pSpecDefeqViable
  (domain : Domain.SmoothCosetFftDomain log_order F)
  (num_vars degZ degX : ℕ)
  (num_sumcheck_rounds : ℕ → ℕ)
  (num_queries : ℕ)
  (round : ℕ)
  (h : num_sumcheck_rounds round < numVarsRec num_vars num_sumcheck_rounds round + 1) :=
  letI numVarsRound := numVarsRec num_vars num_sumcheck_rounds round
  let r : Fin (numVarsRound + 1) := ⟨num_sumcheck_rounds round, h⟩
  Sumcheck.Spec.pSpec F (deg := degZ + degX) r ++ₚ
  foldPSpec (subdomainRec domain num_sumcheck_rounds round) r num_queries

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
         (_domain : Domain.SmoothCosetFftDomain log_order F) : ProtocolSpec 2 :=
  ⟨
    !v[.P_to_V, .V_to_P],
    !v[
      F⦃≤1⦄[X Fin num_vars],
      Fin repetition_param → Fin (2 ^ (log_order - final_folding_parameter))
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

/-- The final queries of `pSpecFinal` are sampled uniformly from
`Fin (2 ^ (log_order - final_folding_parameter))`. -/
instance {F} [Field F] [DecidableEq F] {num_vars} {repetition_param log_order : ℕ}
    {final_folding_parameter : ℕ}
    {domain : Domain.SmoothCosetFftDomain log_order F} :
    ∀ j,
      SampleableType
        ((pSpecFinal F num_vars repetition_param final_folding_parameter domain).Challenge j)
  | ⟨0, h⟩ => nomatch h
  | ⟨1, _⟩ =>
    (inferInstance :
      SampleableType (Fin repetition_param → Fin (2 ^ (log_order - final_folding_parameter))))

end EndingSpec

end Spec

end Whir

end Public
