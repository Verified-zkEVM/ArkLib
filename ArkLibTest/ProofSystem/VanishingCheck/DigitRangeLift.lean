/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nico Arqueros
-/

import ArkLib.ProofSystem.VanishingCheck.DigitRangeLift
import ArkLib.Commitments.Functional.Hachi.RingSwitch.LiftRelations

/-!
# Two quotient lifts, a scalar row and padding over the field of order 17

The table is `(1, 1, 1, u)`. Both witnesses read the first digit twice to form `1 + X`.
The quadratic row uses multiplier `X`, target `tX − 1` and quotient `1 − uX`.
The quartic row uses multiplier `X³`, target `X³ − 1` and quotient `1`.
The scalar row checks that the first two digits have weighted sum `1 + 2 = 3`.

With `t = 1` and `u = 0`, both lifts hold. Changing only `u` to 1 gives the
quadratic residual `a(a² + 1)`, which vanishes at zero and the two modulus roots.
For `t = 3` and `u = 1` the residual is `a³ − a`. This false ring row attains
the bound of three points before batching.

Parts of this file were produced with OpenAI Codex.
-/

namespace DigitRangeLiftTest

open ArkLib.Lattices ArkLib.Lattices.CyclotomicModulus ArkLib.Lattices.Ajtai.InnerOuter
open RingSwitching.Lift RingSwitching.Lift.Batching CompPoly
open VanishingCheck.DigitRange VanishingCheck.DigitRange.Fusion
open scoped ENNReal ProbabilityTheory

/--
info: 'RingSwitching.Lift.Batching.holds_of_trees' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms RingSwitching.Lift.Batching.holds_of_trees

/--
info: 'RingSwitching.Lift.Batching.prEvent_batch_le_of_not_holds' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms RingSwitching.Lift.Batching.prEvent_batch_le_of_not_holds

/--
info: 'VanishingCheck.DigitRange.Fusion.lifted_nonAdaptiveSoundness' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms VanishingCheck.DigitRange.Fusion.lifted_nonAdaptiveSoundness

/--
info: 'VanishingCheck.DigitRange.Fusion.ring_nonAdaptiveSoundness' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms VanishingCheck.DigitRange.Fusion.ring_nonAdaptiveSoundness

private instance : Fact (Nat.Prime 17) := ⟨by decide⟩
private abbrev F := ZMod 17
private abbrev Φ (e : ℕ) := powTwoCyclotomic (R := F) e

private def cell (x : Cube 2) (y : Cube 2) : F := if y = x then 1 else 0

private def digits (u : F) (x : Cube 2) : F := if x = ![1, 1] then u else 1

private def layout (e : ℕ) : Layout F (Cube 2) 1 (Φ e).φ.natDegree where
  witness _ j := if j.val < 2 then cell ![0, 0] else 0
  quotient j :=
    if e = 1 then
      if j.val = 0 then cell ![0, 1] else -cell ![1, 1]
    else if j.val = 0 then cell ![1, 0] else 0

private def X : CPolynomial F := CPolynomial.X

private def target (t : F) : CPolynomial F := CPolynomial.C t * X - 1

private def rows (t a : F) (i : Cube 2) : Row F (Cube 2) :=
  if i 0 = 0 then
    if i 1 = 0 then
      publicRow (RingHom.id F) a (Φ 1).φ (fun _ ↦ X) (target t) (layout 1)
    else
      publicRow (RingHom.id F) a (Φ 2).φ (fun _ ↦ X ^ 3) (X ^ 3 - 1) (layout 2)
  else if i 1 = 0 then
    ⟨fun x ↦ cell ![0, 0] x + 2 * cell ![0, 1] x, 3⟩
  else ⟨0, 0⟩

private def check (t a : F) (τ : Fin 2 → F) (u : F) : Bool :=
  let z := batch (rows t a) τ
  row z.weight (digits u) == z.target

private def points : List F := (List.range 17).map Nat.cast

/-- info: true -/
#guard_msgs in
#eval points.all fun a ↦ check 1 a ![3, 5] 0

/-- info: [0, 4, 13] -/
#guard_msgs in
#eval (points.filter fun a ↦ check 1 a ![0, 0] 1).map ZMod.val

/-- info: [0, 1, 16] -/
#guard_msgs in
#eval (points.filter fun a ↦ check 3 a ![0, 0] 1).map ZMod.val

/-- info: [(11, 5), (7, 7), (3, 3), (0, 0), (16, 2)] -/
#guard_msgs in
#eval [![0, 0], ![0, 1], ![1, 0], ![1, 1], ![3, 5]].map fun τ ↦
  let z := batch (rows 3 2) τ
  ((row z.weight (digits 1)).val, z.target.val)

/-- Recover the actual ring witness from the table, independently of the quotient digit. -/
private abbrev small (u : F) : RingRow F where
  S := Rq (Φ 1)
  P := cyclotomicPresentation (Φ 1)
  laws := isPresentation_cyclotomic (Φ 1) (by rw [powTwoCyclotomic_natDegree]; decide)
  n := 1
  width := 1
  M := fun _ _ ↦ Rq.mk (Φ 1) X
  z := fun _ ↦ readRq (Φ 1) ((layout 1).witness 0) (digits u)
  y := fun _ ↦ Rq.mk (Φ 1) (target 3)
  i := 0

private theorem encodes (u : F) : Encodes (small u) (layout 1) (digits u) := by
  intro j
  exact decode_readRq (Φ 1) ((layout 1).witness j) (digits u)

/-- info: 1 -/
#guard_msgs in
#eval ((small 1).z 0).val.coeff 1 |>.val

private theorem reduced_X : (Rq.mk (Φ 1) X).val = X := by
  apply (Φ 1).reduce_eq_self_of_degree_lt
  rw [powTwoCyclotomic_toPoly_degree, X, CPolynomial.X_toPoly, Polynomial.degree_X]
  decide

private theorem reduced_target : (Rq.mk (Φ 1) (target 3)).val = target 3 := by
  apply (Φ 1).reduce_eq_self_of_degree_lt
  apply Polynomial.degree_lt_degree
  rw [← CPolynomial.natDegree_toPoly (Φ 1).φ, powTwoCyclotomic_natDegree,
    target, CPolynomial.toPoly_sub, CPolynomial.toPoly_mul, CPolynomial.toPoly_one,
    X, CPolynomial.X_toPoly, CPolynomial.C_toPoly]
  exact lt_of_le_of_lt (Polynomial.natDegree_sub_le _ _) (by
    simp only [Polynomial.natDegree_one, max_lt_iff]
    exact ⟨lt_of_le_of_lt (Polynomial.natDegree_C_mul_le _ _) (by simp), by decide⟩)

private theorem slot (a : F) :
    rows 3 a ![0, 0] = project (small 1) (layout 1) (RingHom.id F) a := by
  change publicRow (RingHom.id F) a (Φ 1).φ (fun _ ↦ X) (target 3) (layout 1) =
    publicRow _ _ (Φ 1).φ (fun _ ↦ (Rq.mk (Φ 1) X).val) (Rq.mk (Φ 1) (target 3)).val _
  rw [reduced_X, reduced_target]

private theorem bad : ¬ (small 1).Holds := by
  intro h
  have hp := RingRow.passes_honestQuotient (rows := fun _ : Unit ↦ small 1) (fun _ ↦ h)
    (RingHom.id F) 4 ()
  have hw : ((small 1).z 0).val.toPoly = 1 + Polynomial.X := by
    rw [← show decode ((layout 1).witness 0) (digits 1) = ((small 1).z 0).val.toPoly from
      encodes 1 0]
    apply decode_eq
    · rw [powTwoCyclotomic_natDegree]
      exact lt_of_le_of_lt (Polynomial.natDegree_add_le _ _) (by simp)
    intro i
    have hi : i.val < 2 := i.isLt.trans_eq (powTwoCyclotomic_natDegree (R := F) 1)
    have hr : (layout 1).witness 0 i = cell ![0, 0] := ite_eq_left hi
    rw [hr]
    rcases (show i.val = 0 ∨ i.val = 1 by omega) with he | he <;>
      simp [dotProduct, cell, digits, Polynomial.coeff_X, Polynomial.coeff_one, he]
  dsimp only [Presentation.RowPassesAt, Presentation.rowSum] at hp
  rw [Fin.sum_univ_one] at hp
  change RingSwitching.evalAt (RingHom.id F) (4 : F)
      ((Rq.mk (Φ 1) X).val.toPoly * ((small 1).z 0).val.toPoly) =
    RingSwitching.evalAt _ _ (Rq.mk (Φ 1) (target 3)).val.toPoly +
      RingSwitching.evalAt _ _ (Φ 1).φ.toPoly * _ at hp
  rw [reduced_X, reduced_target, hw] at hp
  apply (by decide : (4 : F) * (1 + 4) ≠ 3 * 4 - 1)
  simpa [RingSwitching.evalAt_apply, Φ, powTwoCyclotomic_toPoly, target, X, CPolynomial.X_toPoly,
    CPolynomial.toPoly_mul, CPolynomial.toPoly_sub, CPolynomial.C_toPoly,
    CPolynomial.toPoly_one, show (4 : F) ^ 2 + 1 = 0 by decide] using hp

example :
    Pr{let (a, τ) ← challenges F 2}[(batch (rows 3 a) τ).residual (digits 1) = 0] ≤
      (5 : ℝ≥0∞) / 17 := by
  refine (prEvent_batch_le_of_not_holds (φ := RingHom.id F) Function.injective_id
    (encodes 1) bad (rows 3) ![0, 0] slot).trans_eq ?_
  have hd : (small 1).degree = 2 := powTwoCyclotomic_natDegree (R := F) 1
  rw [hd, ZMod.card]
  norm_num

open Interactive

private def mask : Finset (Cube 1) := {fun _ ↦ 0}

/-- At point 2, the lift of X · X = −1 with quotient 1 gives weights (2, −1).
Batching with (2, 1) at 3 gives (2, 5), the row in the base-4 fusion test. -/
private def transcriptPasses (y : F) : Bool :=
  let L : Layout F (Cube 1) 1 (Φ 1).φ.natDegree :=
    ⟨fun _ j x ↦ if (x 0).val = j.val then 1 else 0,
      fun j x ↦ if j.val = 0 ∧ x 0 = 1 then 1 else 0⟩
  let lift := fun a ↦ publicRow (RingHom.id F) a (Φ 1).φ (fun _ ↦ X) (CPolynomial.C y) L
  let scalar : Row F (Cube 1) := ⟨fun x ↦ if x 0 = 0 then 2 else 1, 1⟩
  let family := fun a (i : Cube 1) ↦ if i 0 = 0 then lift a else scalar
  let tr : OracleTranscript (liftedProtocolSpec F 1 mask .b4) :=
    ⟨(2, ![3]), ![7], ![-4, 4], (3 : F), (6 : F), (7 : F), (11 : F), ![0, 2, 1],
      (4 : F), (4 : F), ⟨⟩⟩
  let out := (lifted family mask .b4 ()).eval (fun x ↦ if x 0 = 0 then 0 else 1) tr
  out.1.all (·.holds)

/-- info: [true, false] -/
#guard_msgs in
#eval [transcriptPasses (-1), transcriptPasses 1]

-- Repeating label 1 at both levels selects only the padding slot, even for the false row.
/-- info: true -/
#guard_msgs in
#eval points.all fun a ↦ check 3 a ![1, 1] 1

/-- Even if the second challenge depends on the first, the false row cannot pass
a full binary tree at each of four distinct field points. -/
example (S : Finset F) (hs : S.card = 4) (a : F → Fin 2 → F) (b : F → Fin 2 → Fin 2 → F)
    (ha : ∀ x, Function.Injective (a x)) (hb : ∀ x i, Function.Injective (b x i)) :
    ¬ ∀ x ∈ S, ∀ i j, (batch (rows 3 x) ![a x i, b x i j]).residual (digits 1) = 0 := by
  intro h
  refine bad (holds_of_trees (φ := RingHom.id F) Function.injective_id (encodes 1)
    (rows 3) ![0, 0] (S := S) ?_ (fun x _ ↦ slot x) ?_)
  · have hd : (small 1).degree = 2 := powTwoCyclotomic_natDegree (R := F) 1
    rw [hd, hs]
  · intro x hx
    refine ⟨.node (a x) (fun i ↦ .node (b x i) (fun _ ↦ .leaf)),
      ⟨ha x, fun i ↦ ⟨hb x i, fun _ ↦ trivial⟩⟩, ?_⟩
    intro i j
    exact h x hx i j

open OracleComp Interaction

/-- The two orders give the same distribution for any computation after the three draws. -/
example {K Y : Type} [SampleableType K] [MeasurableSpace Y] (s k : ℕ)
    (next : K → (Fin k → K) → (Fin s → K) → ProbComp Y) :
    𝒟[do
      let (a, τ₁) ← challenges K s
      let τ₀ ← $ᵗ (Fin k → K)
      next a τ₀ τ₁] =
    𝒟[do
      let a ← $ᵗ K
      let τ₀ ← $ᵗ (Fin k → K)
      let τ₁ ← $ᵗ (Fin s → K)
      next a τ₀ τ₁] := by
  simp only [challenges, bind_assoc, pure_bind]
  exact evalDist_bind_congr ($ᵗ K) _ _ fun a ↦
    OracleComp.evalDist_bind_bind_swap_of_uniform _ _ (fun τ₁ τ₀ ↦ next a τ₀ τ₁)

/-- A single quadratic row needs no batching bits. Its cost is three, the base-4 range
tree costs six and fusion with empty support costs seven, all divided by seventeen. -/
example {P : OracleTranscript (liftedProtocolSpec F 0 (∅ : Finset (Cube 2)) .b4) → Type}
    (prover : OracleProverStrategy unifSpec _ P) :
    let oracle := StatefulOracle.fresh
      (challengeSpec oracleRoles (liftedProtocolSpec F 0 (∅ : Finset (Cube 2)) .b4))
    let verifier := Choreo.oracleVerifier (lifted (s := 0) (fun a _ ↦ rows 3 a ![0, 0]) ∅ .b4)
    Pr{let ⟨_, _, decision⟩ ← oracle.experiment (verifier.run () (digits 1) prover)}[
      ∃ out, decision = some out ∧ out ∈ output F 2] ≤ (16 : ℝ≥0∞) / 17 := by
  intro oracle verifier
  let : MeasurableSpace (Outcome oracleRoles (liftedProtocolSpec F 0 (∅ : Finset (Cube 2)) .b4)
      P (OracleVerifier.Output (Claim F 2) (Reduction.table F 2))) := ⊤
  rw [prEvent_eq_evalDist_of_discrete]
  have hs := ring_nonAdaptiveSoundness (small 1) (layout 1) (φ := RingHom.id F)
    Function.injective_id (s := 0) (fun a _ ↦ rows 3 a ![0, 0]) Fin.elim0 slot ∅ .b4
  refine ((verifier.nonAdaptiveSoundness_iff oracle _ _ _).mp hs P ((), digits 1)
    (fun hm ↦ bad ((mem_ringInput_iff _ _ (RingHom.id F)
      Function.injective_id _ (encodes 1)).mp hm))
    prover).trans_eq ?_
  have hd : (small 1).degree = 2 := powTwoCyclotomic_natDegree (R := F) 1
  rw [hd, ZMod.card, Reduction.numerator_eq]
  change ((16 : ℕ) : ℝ≥0∞) / 17 = 16 / 17
  norm_num

end DigitRangeLiftTest
