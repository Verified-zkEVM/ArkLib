/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import ArkLib.Relation.OracleInterface
public import ArkLib.ToMathlib.Logic.SigmaCast

/-!
# Relations and promise relations

A `Relation S` relates statements of type `S` to witnesses whose type may depend on the
statement. Its `language` holds at a statement that has a related witness.

A `PromiseRelation S` extends a relation with a promise `admissible` on statements, and every
related statement satisfies the promise. It splits statements three ways, as a promise problem
does:

* the YES side: statements in the language;
* the NO side: admissible statements outside the language;
* the gap: statements outside the promise.

Soundness bounds acceptance only on the NO side. Composition uses the promise as an interface
condition: an intermediate statement outside the next protocol's promise is charged separately.
The promise defaults to `True`, so a definition without a promise omits both promise fields.
`Relation.toPromiseRelation`, also a coercion, gives a relation the trivial promise.

The output statement of a protocol may have a type that depends on a public context, such as the
shape path of the run. `PromiseRelation.Family Ctx T` is one promise relation for each context
`ctx`, on statements of type `T ctx`. `PromiseRelation.const` uses one promise relation in every
context.

Neither notion depends on a protocol tree or an execution strategy.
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

/-- Membership means existence of a related witness. -/
def language (R : Relation S) (stmt : S) : Prop := ∃ wit, R.rel stmt wit

end Relation

/-- A relation with a promise `admissible` on statements. Every related statement satisfies the
promise. Admissible statements outside the language form the NO side of a promise problem, and
statements outside the promise form its gap. The promise defaults to `True`. -/
structure PromiseRelation (S : Type) : Type 1 extends Relation S where
  /-- The promise: statement-level assumptions, well-formedness and invariants. -/
  admissible : S → Prop := fun _ => True
  /-- Every related statement satisfies the promise. -/
  rel_admissible : ∀ stmt wit, rel stmt wit → admissible stmt := by intros; trivial

namespace PromiseRelation

variable {S : Type}

/-- Membership means existence of a related witness, as for the underlying relation. -/
def language (P : PromiseRelation S) (stmt : S) : Prop := P.toRelation.language stmt

/-- Language membership entails the statement's admissibility. -/
theorem language_admissible (P : PromiseRelation S) {stmt : S} (h : P.language stmt) :
    P.admissible stmt := by
  obtain ⟨wit, hw⟩ := h
  exact P.rel_admissible stmt wit hw

/-- One promise relation for each public context `ctx`, on statements of type `T ctx`. -/
abbrev Family (Ctx : Type) (T : Ctx → Type) : Type 1 := (ctx : Ctx) → PromiseRelation (T ctx)

/-- The family that uses the promise relation `P` in every context. -/
abbrev const (P : PromiseRelation S) (Ctx : Type) : Family Ctx (fun _ => S) := fun _ => P

/-- The promise relation with witness type `W` at every statement, related by `rel`, and the
trivial promise. -/
abbrev ofRel {W : Type} (rel : S → W → Prop) : PromiseRelation S where
  Witness _ := W
  rel := rel

/-- A witness reader for a value at the index `y`, built from a reader at an equal index `x`. -/
def pairWitness {A : Type} {B : A → Type} {F : (a : A) → B a → Type}
    (R : (a : A) → (b : B a) → PromiseRelation (F a b)) {x y : (a : A) × B a} (h : x = y)
    (v : Option (F y.1 y.2))
    (read : ∀ t, v.map (sigmaCast F h.symm) = some t → Option ((R x.1 x.2).Witness t)) :
    ∀ t, v = some t → Option ((R y.1 y.2).Witness t) := by
  subst h
  exact fun t ht => read t (by rw [ht]; rfl)

/-- The honest event read through `pairWitness` is the honest event at the original index. -/
theorem pairWitness_honest_iff {A : Type} {B : A → Type} {F : (a : A) → B a → Type}
    (R : (a : A) → (b : B a) → PromiseRelation (F a b)) {x y : (a : A) × B a} (h : x = y)
    (v : Option (F y.1 y.2)) (stmt : F x.1 x.2)
    (read : ∀ t, v.map (sigmaCast F h.symm) = some t → Option ((R x.1 x.2).Witness t)) :
    (∃ t, ∃ hv : v = some t, sigmaCast F h stmt = t ∧
        ∃ w, pairWitness R h v read t hv = some w ∧ (R y.1 y.2).rel t w) ↔
      (∃ t, ∃ hv : v.map (sigmaCast F h.symm) = some t, stmt = t ∧
        ∃ w, read t hv = some w ∧ (R x.1 x.2).rel t w) := by
  subst h
  cases v with
  | none => simp
  | some a =>
    constructor
    · rintro ⟨t, hv, hs, hr⟩
      cases hv
      exact ⟨a, rfl, hs, hr⟩
    · rintro ⟨t, hv, hs, hr⟩
      cases hv
      exact ⟨a, rfl, hs, hr⟩

end PromiseRelation

/-- A relation with the trivial promise: every statement is admissible. -/
@[reducible] def Relation.toPromiseRelation {S : Type} (R : Relation S) : PromiseRelation S :=
  { toRelation := R }

instance {S : Type} : Coe (Relation S) (PromiseRelation S) := ⟨Relation.toPromiseRelation⟩

@[simp] theorem Relation.toPromiseRelation_language {S : Type} (R : Relation S) :
    R.toPromiseRelation.language = R.language := rfl

@[simp] theorem Relation.toPromiseRelation_admissible {S : Type} (R : Relation S) (stmt : S) :
    R.toPromiseRelation.admissible stmt := trivial

end Interactive.Oracle
