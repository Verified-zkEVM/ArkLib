/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dom Henderson, František Silváši, Julian Sutherland
-/
module

public import ArkLib.Interactive.Choreo.Notation
public import ArkLib.ProofSystem.Whir.Spec.Folding
public import ArkLib.ProofSystem.Whir.Spec.Transition

/-!
# WHIR: oracle slots and the virtual fold oracle

The data that the WHIR scripts and their specification share: the oracle slot of a word, the
statement of the specification after some sumcheck rounds, and the virtual oracle `Fold(f, α)`.
All of it is computable.

## References

* [Arnon, G., Chiesa, A., Fenzi, G., and Yogev, E., *WHIR: Reed–Solomon Proximity Testing
    with Super-Fast Verification*][ACFY24]
-/

@[expose]
public section

namespace Whir

namespace Spec

open Interactive Interactive.Choreo Polynomial MvPolynomial

variable {F : Type} [Field F] [DecidableEq F]
  {logOrder : ℕ}
  {numVars degZ degX : ℕ}

variable (F) in
/-- A word on a domain of size `2 ^ logOrder`, queried by index. -/
@[reducible]
def wordSlot (logOrder : ℕ) : OracleSlot :=
  ⟨Fin (2 ^ logOrder) → F, OracleInterface.instFunction⟩

variable (F) in
/-- A WHIR statement after `k` sumcheck rounds, with their challenges. -/
abbrev SumcheckStatement (numVars degZ degX k : ℕ) : Type :=
  Statement F numVars degZ degX × (Fin k → F)

omit [DecidableEq F] in
/-- The virtual oracle `Fold(f, α)`: a query reads `f` and folds the answers. -/
def foldMap
    (domain : Domain.SmoothCosetFftDomain logOrder F)
    {k : ℕ}
    (α : Fin k → F)
    (h : k ≤ logOrder) :
    OracleMap (wordSlot F logOrder).bundle (wordSlot F (logOrder - k)).bundle where
  f w := foldAtPointRec (m := Id) domain w α h
  impl.toFun q :=
    foldAtPointRec domain (fun i ↦ liftM ((wordSlot F logOrder).bundle.spec.query i)) α h q
  law w q := simulateQ_foldAtPointRec _ domain _ w (fun _ ↦ rfl) α h q

end Spec

end Whir

end
