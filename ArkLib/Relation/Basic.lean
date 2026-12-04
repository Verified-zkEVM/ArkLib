/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import ArkLib.Relation.OracleInterface
public import ArkLib.ToMathlib.Logic.SigmaCast

/-!
# Relations

A `Relation S` relates statements of type `S` to witnesses whose type may depend on the
statement. Its language consists of the statements with a related witness.

To encode a promise problem with promise `A` and language `L` for soundness, use the
language `L ∪ ¬A`, which includes the gap statements. Express well-formedness of public
parameters as a theorem hypothesis or use a subtype of well-formed statements.

`Relation.Family Ctx T` gives a relation on `T ctx` for each public context `ctx`, such
as the shape path of a protocol run. `Relation.const` uses the same relation in every
context.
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

/-- The language of each relation in a family. -/
abbrev Family.language {Ctx : Type} {T : Ctx → Type} (F : Family Ctx T) (ctx : Ctx) :
    Set (T ctx) :=
  (F ctx).language

/-- The family that uses the same relation in every context. -/
abbrev const (R : Relation S) (Ctx : Type) : Family Ctx (fun _ => S) := fun _ => R

/-- A relation with a constant witness type. -/
abbrev ofRel {W : Type} (rel : S → W → Prop) : Relation S := ⟨fun _ => W, rel⟩

/-- A witness reader for a value at the index `y`, built from a reader at an equal index `x`. -/
def pairWitness {A : Type} {B : A → Type} {F : (a : A) → B a → Type}
    (R : (a : A) → (b : B a) → Relation (F a b)) {x y : (a : A) × B a} (h : x = y)
    (v : Option (F y.1 y.2))
    (read : ∀ t, v.map (sigmaCast F h.symm) = some t → Option ((R x.1 x.2).Witness t)) :
    ∀ t, v = some t → Option ((R y.1 y.2).Witness t) := by
  subst h
  exact fun t ht => read t (by rw [ht]; rfl)

/-- The honest event read through `pairWitness` is the honest event at the original index. -/
theorem pairWitness_honest_iff {A : Type} {B : A → Type} {F : (a : A) → B a → Type}
    (R : (a : A) → (b : B a) → Relation (F a b)) {x y : (a : A) × B a} (h : x = y)
    (v : Option (F y.1 y.2)) (claim : Option (F x.1 x.2))
    (read : ∀ t, v.map (sigmaCast F h.symm) = some t → Option ((R x.1 x.2).Witness t)) :
    (∃ t, ∃ hv : v = some t, claim.map (sigmaCast F h) = some t ∧
        ∃ w, pairWitness R h v read t hv = some w ∧ (R y.1 y.2).rel t w) ↔
      (∃ t, ∃ hv : v.map (sigmaCast F h.symm) = some t, claim = some t ∧
        ∃ w, read t hv = some w ∧ (R x.1 x.2).rel t w) := by
  subst h
  cases claim <;> cases v <;> rfl

end Relation

end Interactive.Oracle
