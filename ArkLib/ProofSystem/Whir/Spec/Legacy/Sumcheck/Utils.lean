/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dom Henderson, František Silváši, Julian Sutherland
-/
module

public import ArkLib.ProofSystem.Sumcheck.Spec.General

/-! # WHIR: the sumcheck rounds of a WHIR round

A WHIR round runs only the first `num_rounds` rounds of sum-check, so it composes the single-round
oracle reductions of `Sumcheck.Spec.SingleRound` directly. -/

@[expose]
public section

namespace Whir

namespace Spec

/-- The first `num_rounds` rounds of sum-check over `n` variables. -/
noncomputable def sumcheckRounds
  {ι : Type} (oSpec : OracleSpec ι)
  (R : Type) [CommSemiring R] [DecidableEq R] [SampleableType R]
  {m : ℕ} (D : Fin m ↪ R)
  (n deg : ℕ)
  (num_rounds : Fin (n + 1)) :
  OracleReduction oSpec
    (Sumcheck.Spec.StatementRound R n 0) (Sumcheck.Spec.OracleStatement R n deg) Unit
    (Sumcheck.Spec.StatementRound R n num_rounds) (Sumcheck.Spec.OracleStatement R n deg) Unit
    (Sumcheck.Spec.pSpec R deg num_rounds) :=
  OracleReduction.seqCompose
    (oSpec := oSpec)
    (Stmt := fun i : Fin (num_rounds + 1) =>
      Sumcheck.Spec.StatementRound R n (i.castLE (by grind)))
    (OStmt := fun _ => Sumcheck.Spec.OracleStatement R n deg)
    (Wit := fun _ => Unit)
    (pSpec := fun _ => Sumcheck.Spec.SingleRound.pSpec R deg)
    (R := fun i =>
      Sumcheck.Spec.SingleRound.oracleReduction R n deg D oSpec (i.castLE (by grind)))

end Spec

end Whir

end
