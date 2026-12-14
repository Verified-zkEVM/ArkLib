/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
import ArkLib.ProofSystem.ConstraintSystem.Basic

/-! Acceptance checks for claim-dependent witnesses and executable morphism composition. -/

open ConstraintSystem

/-- At claim `c`, a witness is a number at most `c.2` that equals `c.1`. -/
private abbrev boundedRel (c : Nat × Nat) (w : Fin (c.2 + 1)) : Prop := w.val = c.1

/-- The claim-dependent witness type is encoded as a sigma type whose tag equals the claim. -/
private abbrev bounded : ConstraintSystem where
  Index := Unit
  Stmt := fun _ => Nat
  OStmt := fun _ => Nat
  Wit := fun _ => (c : Nat × Nat) × Fin (c.2 + 1)
  toRelation _ := {x | ∃ h : x.2.1 = x.1, boundedRel x.1 (h ▸ x.2.2)}

private def shift : Hom bounded bounded where
  index := id
  stmt := fun _ s => s + 1
  oStmt := fun _ _ o => o + 1
  wit := fun _ _ _ w => ⟨(w.1.1 + 1, w.1.2 + 1), w.2.succ⟩
  preserves := fun _ s o w h => by
    obtain ⟨⟨a, b⟩, f⟩ := w
    obtain ⟨h, hv⟩ := h
    cases h
    exact ⟨rfl, congrArg Nat.succ hv⟩

-- Oracle data is fixed by language membership, rather than existentially hidden.
example : (2, 3) ∈ (bounded.toRelation ()).language :=
  (Set.mem_language_iff _ _).mpr ⟨⟨(2, 3), ⟨2, by decide⟩⟩, rfl, rfl⟩
example : (2, 0) ∉ (bounded.toRelation ()).language := by
  rw [Set.mem_language_iff]
  rintro ⟨⟨c, w⟩, h, hw⟩
  cases h
  have h := w.isLt
  change w.val = 2 at hw
  rw [hw] at h
  exact Nat.not_lt_zero 1 (Nat.lt_of_succ_lt_succ h)

private def contract : BehavioralContract bounded () where
  Assumptions := fun _ => True
  Spec := fun s _ w => w.2.val = s
  soundness := fun _ _ w _ h => by
    obtain ⟨c, f⟩ := w
    obtain ⟨h, hv⟩ := h
    cases h
    exact hv
  completeness := fun s _ => ⟨s, ⟨(s, s), ⟨s, Nat.lt_succ_self s⟩⟩, ⟨rfl, rfl⟩, rfl⟩

example (s : Nat) : ∃ o, (s, o) ∈ (bounded.toRelation ()).language :=
  contract.isSatisfiable_of_assumptions trivial

-- Dependent witnesses remain executable through nontrivial composition.
run_cmd do
  unless ((shift.comp shift).wit () 0 0 ⟨(0, 0), ⟨0, by decide⟩⟩).2.val == 2 do
    throwError "composed witness map returned the wrong value"

example : (3, 4) ∈ (bounded.toRelation ()).language :=
  shift.isSatisfiable_map (s := 2) (o := 3)
    ((Set.mem_language_iff _ _).mpr ⟨⟨(2, 3), ⟨2, by decide⟩⟩, rfl, rfl⟩)

example : ((4 : Nat), PUnit.unit) ∈ ((ConstraintSystem.ofRelation
    (fun (_ : Unit) (s w : Nat) => s = w)).toRelation ()).language :=
    (Set.mem_language_iff _ _).mpr ⟨(4 : Nat), rfl⟩

example : ((4 : Nat), (4 : Nat)) ∈ ((ConstraintSystem.ofWitnessFree
    (fun (_ : Unit) (s o : Nat) => s = o)).toRelation ()).language :=
    (Set.mem_language_iff _ _).mpr ⟨PUnit.unit, rfl⟩
