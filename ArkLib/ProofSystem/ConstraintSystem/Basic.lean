/-
Copyright (c) 2025 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import ArkLib.Relation.Basic

/-!
# Universal constraint system abstraction

This file introduces a small theory of constraint systems that provides a uniform interface
for the various concrete systems used across ArkLib (R1CS, Plonkish, lookups, memory
checking, AIR, CCS, and DSL-level systems such as Clean's `FormalCircuit`).

The goals are:

1. **Unify**: capture the common shape `(index, statement, oracle statement, witness,
   satisfies)` so that protocols and compilers can be written once and instantiated for any
   concrete CS.
2. **Compose**: introduce morphisms `ConstraintSystem.Hom` that transport satisfiability
   along index/statement/witness maps, modelling reductions between constraint systems
   (e.g. Clean gadget → R1CS row block, Plonkish → CCS, Plain R1CS → padded R1CS).
3. **Extend with behaviour**: add a `BehavioralContract` layer that pairs a CS with
   user-facing I/O contracts (assumptions + spec), in the style of Clean's `FormalCircuit`.

## Design notes

- A constraint system bundles one `Interactive.Oracle.Relation` per index. A relation has no
  promise on statements. `toPromiseRelation` gives it the trivial promise for the security
  definitions.
- The index is `Index`; at index `i` the statement is `Stmt i × OStmt i`. The two components
  distinguish in-the-clear data from committed/oracle data. Use `PUnit` for an absent
  oracle component, or a dependent function type for multiple oracle slots.
- Witnesses belong to the underlying `Relation` and may depend on the entire statement.
  `satisfies` abbreviates `Relation.rel`, and satisfiability is `Relation.language` for
  the full statement, including the fixed oracle data.
- Morphisms are one-way (completeness-preserving). Soundness-reflecting variants
  (extractors, embeddings, isos) are future work.
-/

@[expose] public section

open Interactive.Oracle

/-- An indexed relation whose statements are split into clear and oracle data. -/
structure ConstraintSystem : Type 1 where
  /-- Public context parametrising the family (sizes, shape parameters, etc.). -/
  Index : Type
  /-- In-the-clear component of each statement. -/
  Stmt : Index → Type
  /-- Oracle component of each statement; use `PUnit` when absent. -/
  OStmt : Index → Type
  /-- The underlying relation at each index, on pairs of statement components. -/
  toRelation : (i : Index) → Relation (Stmt i × OStmt i)

namespace ConstraintSystem

variable (C : ConstraintSystem)

/-- The underlying relation with the trivial promise, as the security definitions take it. -/
abbrev toPromiseRelation (i : C.Index) : PromiseRelation (C.Stmt i × C.OStmt i) :=
  (C.toRelation i).toPromiseRelation

/-- The underlying relation's witness family, specialized to the split statement. -/
abbrev Wit (i : C.Index) (s : C.Stmt i) (o : C.OStmt i) :=
  (C.toRelation i).Witness (s, o)

/-- The underlying relation, with the statement components supplied separately. -/
abbrev satisfies (i : C.Index) (s : C.Stmt i) (o : C.OStmt i) (w : C.Wit i s o) : Prop :=
  (C.toRelation i).rel (s, o) w

/-- Build a constraint system from a plain indexed relation (no oracle statement slot). -/
def ofRelation
    {Idx : Type} {S : Idx → Type} {W : Idx → Type}
    (rel : (i : Idx) → S i → W i → Prop) : ConstraintSystem where
  Index := Idx
  Stmt := S
  OStmt := fun _ => PUnit
  toRelation i := { Witness := fun _ => W i, rel := fun c w => rel i c.1 w }

/-- Build a witness-free constraint system over the public and oracle statement components. -/
def ofWitnessFree
    {Idx : Type} {S O : Idx → Type}
    (rel : (i : Idx) → S i → O i → Prop) : ConstraintSystem where
  Index := Idx
  Stmt := S
  OStmt := O
  toRelation i := { Witness := fun _ => PUnit, rel := fun c _ => rel i c.1 c.2 }

end ConstraintSystem

/-!
## Morphisms between constraint systems

A `ConstraintSystem.Hom` transports valid instances of one constraint system to valid
instances of another. It consists of:

- `index` — a map of shape indices (e.g. scale the size of an R1CS instance);
- `stmt`, `oStmt`, `wit` — compatible maps of statement, oracle-statement, and witness
  data that in general may depend on the input in-the-clear statement;
- `preserves` — the core axiom that maps satisfying triples to satisfying triples.

Intuitively, `Hom C D` is a *completeness-preserving* reduction from `C` to `D`: if you can
satisfy `C` at some index, you can satisfy `D` at the image index, with an explicit
construction of the needed data. Soundness-reflecting morphisms (with extractors) are a
strict strengthening and are future work.

The name `Hom` follows Mathlib convention (`RelHom`, `RingHom`, `LinearMap`). A future
extension can add `ConstraintSystem.Hom.Embedding` or `ConstraintSystem.Iso` without
renaming anything.
-/

namespace ConstraintSystem

/-- A completeness-preserving morphism between constraint systems. -/
@[ext]
structure Hom (C D : ConstraintSystem) where
  /-- Map on index types. -/
  index : C.Index → D.Index
  /-- Map on in-the-clear statements. -/
  stmt : (i : C.Index) → C.Stmt i → D.Stmt (index i)
  /-- Map on oracle/committed statement data. It may depend on the in-the-clear statement
    as well, which is needed e.g. when the index encodes a global shape and the statement
    fixes public inputs before committed data is computed. -/
  oStmt : (i : C.Index) → (s : C.Stmt i) → C.OStmt i → D.OStmt (index i)
  /-- Map on statement-dependent witnesses, using both input statement components. -/
  wit : (i : C.Index) → (s : C.Stmt i) → (o : C.OStmt i) →
    C.Wit i s o → D.Wit (index i) (stmt i s) (oStmt i s o)
  /-- Preservation property: valid instances map to valid instances. -/
  preserves : ∀ i s o w,
    C.satisfies i s o w → D.satisfies (index i) (stmt i s) (oStmt i s o) (wit i s o w)

namespace Hom

/-- The identity morphism on a constraint system. -/
def id (C : ConstraintSystem) : Hom C C where
  index := _root_.id
  stmt := fun _ => _root_.id
  oStmt := fun _ _ => _root_.id
  wit := fun _ _ _ => _root_.id
  preserves := fun _ _ _ _ h => h

/-- Composition of two morphisms. Reads right-to-left as usual. -/
def comp {C D E : ConstraintSystem} (g : Hom D E) (f : Hom C D) : Hom C E where
  index := g.index ∘ f.index
  stmt := fun i s => g.stmt (f.index i) (f.stmt i s)
  oStmt := fun i s o => g.oStmt (f.index i) (f.stmt i s) (f.oStmt i s o)
  wit := fun i s o w =>
    g.wit (f.index i) (f.stmt i s) (f.oStmt i s o) (f.wit i s o w)
  preserves := fun i s o w h =>
    g.preserves (f.index i) (f.stmt i s) (f.oStmt i s o) (f.wit i s o w) (f.preserves i s o w h)

variable {C D E F : ConstraintSystem}

@[simp] theorem id_comp (f : Hom C D) : (id D).comp f = f := rfl

@[simp] theorem comp_id (f : Hom C D) : f.comp (id C) = f := rfl

theorem comp_assoc (h : Hom E F) (g : Hom D E) (f : Hom C D) :
    (h.comp g).comp f = h.comp (g.comp f) := rfl

end Hom

/-- Morphisms preserve membership in the underlying relation's language. -/
theorem Hom.isSatisfiable_map {C D : ConstraintSystem} (f : Hom C D)
    {i : C.Index} {s : C.Stmt i} {o : C.OStmt i} (hs : (C.toRelation i).language (s, o)) :
    (D.toRelation (f.index i)).language (f.stmt i s, f.oStmt i s o) := by
  obtain ⟨w, h⟩ := hs
  exact ⟨f.wit i s o w, f.preserves i s o w h⟩

end ConstraintSystem

/-!
## Behavioural contracts

In DSL-level systems like Clean, a circuit is bundled with a user-facing contract:
preconditions (`Assumptions`) on the statement and a high-level specification (`Spec`)
relating statement and witness. A `BehavioralContract` lifts this pattern onto an
arbitrary constraint system: at a fixed index, one provides such a contract together with
proofs that the underlying constraints *imply* the spec under the assumptions (soundness
of the gadget) and that a satisfying witness *exists* under the assumptions (completeness).

This gives us a clean target for migrating Clean's `FormalCircuit` into ArkLib without a
Clean-specific protocol bridge.
-/

namespace ConstraintSystem

/-- A behavioural contract for a constraint system at a fixed index, consisting of an
`Assumptions` precondition on the in-the-clear statement and a `Spec` postcondition
relating statement and witness, together with soundness and completeness proofs tying the
contract to the underlying satisfiability relation. -/
structure BehavioralContract (C : ConstraintSystem) (i : C.Index) where
  /-- Precondition on the in-the-clear statement under which the contract applies. -/
  Assumptions : C.Stmt i → Prop
  /-- High-level specification relating the full statement and its witness. -/
  Spec : (s : C.Stmt i) → (o : C.OStmt i) → C.Wit i s o → Prop
  /-- Soundness: if the assumptions hold and the underlying constraints are satisfied,
    the spec holds for the recovered witness. -/
  soundness : ∀ s o w, Assumptions s → C.satisfies i s o w → Spec s o w
  /-- Completeness: if the assumptions hold, there exist oracle and witness data making
    the underlying constraints satisfied *and* the spec true. -/
  completeness : ∀ s, Assumptions s → ∃ o w, C.satisfies i s o w ∧ Spec s o w

namespace BehavioralContract

variable {C : ConstraintSystem} {i : C.Index} (B : BehavioralContract C i)

/-- Under the assumptions, the constraint system is satisfiable at `i` for every statement.
This is the most immediately useful corollary of `completeness`. -/
theorem isSatisfiable_of_assumptions {s : C.Stmt i} (hs : B.Assumptions s) :
    ∃ o, (C.toRelation i).language (s, o) := by
  obtain ⟨o, w, hsat, _⟩ := B.completeness s hs
  exact ⟨o, w, hsat⟩

end BehavioralContract

end ConstraintSystem
