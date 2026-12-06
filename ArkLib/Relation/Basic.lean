/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import ArkLib.Relation.OracleInterface

/-!
# Relations

A `Relation S` relates statements of type `S` to witnesses whose type may depend on the
statement. Its language consists of the statements with a related witness.

To encode a promise problem with promise `A` and language `L` for soundness, use the
language `L ∪ ¬A`, which includes the gap statements. Express well-formedness of public
parameters as a theorem hypothesis or use a subtype of well-formed statements.

`Relation.Family Ctx T` gives a relation on `T ctx` for each public context `ctx`, such
as the shape path of a protocol run.
-/

@[expose] public section

namespace Interactive.Oracle

/-- A relation between statements of type `S` and witnesses whose type depends on the statement. -/
structure Relation (S : Type) : Type 1 where
  /-- Witnesses can depend on the statement. -/
  Witness : S → Type
  /-- The relation between a statement and its witnesses. -/
  rel : (stmt : S) → Witness stmt → Prop

namespace Relation

variable {S : Type}

/-- The language of `R`: the statements that have a related witness. -/
def language (R : Relation S) : Set S := {stmt | ∃ wit, R.rel stmt wit}

@[simp] theorem mem_language {R : Relation S} {stmt : S} :
    stmt ∈ R.language ↔ ∃ wit, R.rel stmt wit := Iff.rfl

/-- A relation for each context. -/
abbrev Family (Ctx : Type) (T : Ctx → Type) : Type 1 := (ctx : Ctx) → Relation (T ctx)

/-- A relation with a constant witness type. -/
abbrev ofRel {W : Type} (rel : S → W → Prop) : Relation S := ⟨fun _ => W, rel⟩

end Relation

end Interactive.Oracle
