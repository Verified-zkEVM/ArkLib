/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nico Arqueros
-/
import ArkLib.Data.Lattices.CyclotomicRing.SharedSetup
import Mathlib.Algebra.Field.ZMod
import VCVio.OracleComp.RunIO

/-!
# Tagged Module-SIS candidates

The two tags use different degrees and widths. At the zero setup each unit vector is in
the kernel, but the second tag's shortness test accepts only the last unit vector.
The prefix example counts the setups that give each tag after checking its candidate.

Parts of this file were produced with OpenAI Codex.
-/

namespace ArkLib.Lattices.SharedSetup.Test

open CyclotomicModulus

private instance : Fact (Nat.Prime 5) := ⟨by decide⟩

private def degree (i : Bool) := if i then 1 else 0
private def width (i : Bool) := if i then 2 else 1
private abbrev Entry (i : Bool) := Rq (powTwoCyclotomic (R := ZMod 5) (degree i))
private abbrev Challenge (i : Bool) := PolyMatrix (Entry i) 1 (width i)
private abbrev Setup := Challenge false × Challenge true
private abbrev Candidate := Output (ZMod 5) degree width

private def view : ∀ i, Setup ≃ Challenge i × Challenge (!i)
  | false => Equiv.refl _
  | true => Equiv.prodComm _ _

private def unitVector : ∀ i, PolyVec (Entry i) (width i)
  | false => ![1]
  | true => ![0, 1]

private def short (i : Bool) (x : PolyVec (Entry i) (width i)) := decide (x = unitVector i)

private def check := successTag (rows := fun _ ↦ 1) (Tail := fun i ↦ Challenge (!i)) view short

private def first : Candidate := some ⟨false, ![1]⟩
private def second : Candidate := some ⟨true, ![0, 1]⟩

example : check 0 first = some false := by decide +kernel
example : check 0 second = some true := by decide +kernel
example : check 0 (some ⟨true, ![1, 0]⟩) = none := by decide +kernel
example : check ((Matrix.of fun _ _ ↦ 1), 0) first = none := by decide +kernel
example : check 0 none = none := by decide
example : ModuleSIS.relation _ (fun _ ↦ true) (0 : Challenge true) (candidate true first) =
    false := by decide +kernel

example : candidate true first = 0 := by decide
example : candidate false (none : Candidate) = 0 := by decide

end ArkLib.Lattices.SharedSetup.Test

namespace ArkLibTest.PrefixGame

open ArkLib.Lattices ArkLib.Lattices.CyclotomicModulus ArkLib.Lattices.SharedSetup
open scoped ENNReal Rq

private instance : Fact (Nat.Prime 5) := ⟨by decide⟩
private abbrev F := ZMod 5
private abbrev Setup := Fin 4 → F
private abbrev Cell := Rq (powTwoCyclotomic (R := F) 1)

private def cols (i : Bool) : ℕ := if i then 2 else 1
private abbrev one (_ : Bool) : ℕ := 1
private abbrev Tail (i : Bool) := Fin (4 - one i * cols i * 2 ^ one i) → F

private theorem fit (i : Bool) : one i * cols i * 2 ^ one i ≤ 4 := by
  cases i <;> decide

private def view (i : Bool) : Setup ≃ PolyMatrix Cell (one i) (cols i) × Tail i :=
  Prefix.view one one cols fit i

private def unitVector : (i : Bool) → PolyVec Cell (cols i)
  | false => ![1]
  | true => ![0, 1]

private def short (i : Bool) (v : PolyVec Cell (cols i)) : Bool := decide (v = unitVector i)

private def choose (s : Setup) : Output F one cols :=
  if s 0 = 0 ∧ s 1 = 0 then some ⟨false, unitVector false⟩
  else if s 2 = 0 ∧ s 3 = 0 then some ⟨true, unitVector true⟩
  else none

private def chosen (s : Setup) := successTag (α := one) view short s (choose s)

/-- info: (25, 24, 49) -/
#guard_msgs in
#eval ((Finset.univ.filter fun s => chosen s = some false).card,
       (Finset.univ.filter fun s => chosen s = some true).card,
       (Finset.univ.filter fun s => (chosen s).isSome).card)

private def finder (s : Setup) : ProbComp (Output F one cols) := pure (choose s)

example :
    ∑ i, ModuleSIS.advantage _ (one i) (cols i) (short i)
      (solver (α := one) view finder i) =
    ((Finset.univ.filter fun s => (chosen s).isSome).card : ℝ≥0∞) / 625 := by
  refine (advantage_eq_sum (α := one) view short finder).symm.trans ?_
  simp only [advantage, experiment, finder, prEvent_norm]
  rw [SampleableType.prEvent_uniformSample]
  simp only [Setup, F, Fintype.card_pi, ZMod.card, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, Nat.reducePow, Nat.cast_ofNat, chosen]
  congr! 3

open OracleComp.ProgramLogic

/-- info: [some false, none] -/
#guard_msgs in
#eval [1, 2].mapM fun time ↦ OracleComp.runIO do
  let out ← timeout (fun s : Setup ↦ pure (time, choose s)) 1 0
  return successTag (α := one) view short 0 out

private def timed (s : Setup) : ProbComp (ℕ × Output F one cols) := do
  let i ← $[0..3]
  return if i = 0 then (2, choose s) else (0, none)

example : advantage (α := one) view short (fun s ↦ Prod.snd <$> timed s) ≤ 2 / 4 := by
  have hT : wp (($ᵗ Setup) >>= timed) (fun run ↦ run.1) ≤ 2 / 4 := by
    simp only [timed, wp_bind, wp_pure, apply_ite Prod.fst, wp_const]
    simp [wp_uniformFin]
  refine (advantage_le_div_add_sum (α := one) view short timed 1 (by decide) _ hT).trans ?_
  rw [← advantage_eq_sum]
  have hzero : advantage (α := one) view short (timeout timed 1) = 0 := by
    unfold advantage experiment timeout timed
    simp only [bind_assoc, pure_bind]
    apply prEvent_bind_eq_of_forall_eq _ (by simp)
    intro s
    apply prEvent_bind_eq_of_forall_eq _ (by simp)
    intro i
    by_cases h : i = 0 <;> simp [h, successTag]
  simp [hzero]

/--
info: 'ArkLib.Lattices.SharedSetup.advantage_eq_sum' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms advantage_eq_sum

/--
info: 'ArkLib.Lattices.SharedSetup.advantage_le_div_add_sum' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms advantage_le_div_add_sum

end ArkLibTest.PrefixGame
