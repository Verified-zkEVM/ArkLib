/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dom Henderson, František Silváši, Julian Sutherland
-/
module

public import ArkLib.Interactive.Choreo.Notation
public import ArkLib.ProofSystem.Whir.Spec.Shared.Folding
public import ArkLib.ProofSystem.Whir.Spec.Shared.Transition

/-!
# WHIR: oracle slots and the virtual fold oracle

The data that the WHIR scripts and their specification share: the oracle slot of a word, the
statement of the specification after some sumcheck rounds, and the virtual oracle `Fold(f, α)`.
All of it is computable.
-/

@[expose]
public section

namespace Whir

namespace Spec

open Interactive Interactive.Choreo Polynomial MvPolynomial

variable {F : Type} [Field F] [DecidableEq F]
  {log_order : ℕ}
  {num_vars degZ degX : ℕ}

variable (F) in
/-- A word on a domain of size `2 ^ log_order`, queried by index. -/
@[reducible]
def wordSlot (log_order : ℕ) : OracleSlot :=
  ⟨Fin (2 ^ log_order) → F, OracleInterface.instFunction⟩

variable (F) in
/-- A WHIR statement after `k` sumcheck rounds, with their challenges. -/
abbrev SumcheckStatement (num_vars degZ degX k : ℕ) : Type :=
  Statement F num_vars degZ degX × (Fin k → F)

omit [DecidableEq F] in
/-- The virtual oracle `Fold(f, α)`: a query reads `f` and folds the answers. -/
def foldMap
    (domain : Domain.SmoothCosetFftDomain log_order F)
    {k : ℕ}
    (α : Fin k → F)
    (h : k ≤ log_order) :
    OracleMap (wordSlot F log_order).bundle (wordSlot F (log_order - k)).bundle where
  f w := foldAtPointRec (m := Id) domain w α h
  impl.toFun q :=
    foldAtPointRec domain (fun i ↦ liftM ((wordSlot F log_order).bundle.spec.query i)) α h q
  law w q := simulateQ_foldAtPointRec _ domain _ w (fun _ ↦ rfl) α h q

end Spec

end Whir

end
