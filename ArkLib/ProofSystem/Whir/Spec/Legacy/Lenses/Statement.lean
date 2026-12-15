/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dom Henderson, František Silváši, Julian Sutherland
-/
module

public import ArkLib.ProofSystem.Sumcheck.Spec.SingleRound
public import ArkLib.ProofSystem.Whir.Spec.Shared.Data

/-! # WHIR: statement lens into sumcheck -/

@[expose]
public section Public

namespace Whir.Spec.Statement

def sumcheckLens
    {F : Type} [Field F]
  (num_vars : ℕ)
  {degZ degX : ℕ}
  (num_sumcheck_rounds : (Fin (num_vars + 1))) :
  Statement.Lens
  (OuterStmtIn := Statement F num_vars degZ degX)
  (InnerStmtIn := Sumcheck.Spec.StatementRound F num_vars 0)
  (InnerStmtOut := Sumcheck.Spec.StatementRound F num_vars num_sumcheck_rounds)
  (OuterStmtOut :=
    (Statement F num_vars degZ degX) ×
    (Sumcheck.Spec.StatementRound F num_vars num_sumcheck_rounds)
  )
where
  toFunA (x : Statement F num_vars degZ degX) := {
    target := x.target
    challenges := fun x => nomatch x :
    Sumcheck.Spec.StatementRound F num_vars 0
  }
  toFunB x y := ⟨x, y⟩

-- TODO prove maintainance of properties

end Whir.Spec.Statement

end Public
