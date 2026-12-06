/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import ArkLib.Relation.OracleInterface
public import ArkLib.Relation.Prelude

/-!
# Relations

A relation between statements of type `Stmt` and witnesses of type `Wit` is a set
`R : Set (Stmt × Wit)`, and `(stmt, wit) ∈ R` says that `wit` is a witness for `stmt`. Its
language `R.language` (`Set.language`, in `ArkLib/Relation/Prelude.lean`) consists of the
statements with a related witness.

A relation whose witness type depends on the statement, `W : Stmt → Type`, takes the sigma type
`(stmt : Stmt) × W stmt` as its witness type and requires the tag to equal the statement:
`{x | ∃ h : x.2.1 = x.1, R x.1 (h ▸ x.2.2)}`.

To encode a promise problem with promise `A` and language `L` for soundness, use the
language `L ∪ Aᶜ`, which includes the gap statements. Express well-formedness of public
parameters as a theorem hypothesis or use a subtype of well-formed statements.
-/
