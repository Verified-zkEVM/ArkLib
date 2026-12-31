/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nico Arqueros
-/

import ArkLib.ProofSystem.VanishingCheck.DigitRangeFusion

/-!
# Checking the fused digit transcripts

Take the witness (0, 1), the public row (2, 5) and binary support at index 0.
At range point 3 the paired claim is 6. In the cubic the row contributes
`2X + 3X²`. The coefficient of `X(X + 1)` is `γ(5X − 2) + ζ(2X − 2)`.
These give the expected constant, quadratic and cubic coefficients below.

Parts of this file were produced with OpenAI Codex.
-/

namespace DigitRangeFusionTest

open CPoly Interactive VanishingCheck.DigitRange VanishingCheck.DigitRange.Fusion

/--
info: 'VanishingCheck.DigitRange.Fusion.input_of_sums' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms VanishingCheck.DigitRange.Fusion.input_of_sums

/--
info: 'VanishingCheck.DigitRange.Fusion.binary_of_vanishes' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms VanishingCheck.DigitRange.Fusion.binary_of_vanishes

/--
info: 'VanishingCheck.DigitRange.Fusion.exists_rbrSoundness' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms VanishingCheck.DigitRange.Fusion.exists_rbrSoundness

/--
info: 'VanishingCheck.DigitRange.Fusion.combined_nonAdaptiveSoundness' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms VanishingCheck.DigitRange.Fusion.combined_nonAdaptiveSoundness

/--
info: 'VanishingCheck.DigitRange.Fusion.combined_perfectlyComplete' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms VanishingCheck.DigitRange.Fusion.combined_perfectlyComplete

private instance : Fact (Nat.Prime 97) := ⟨by decide⟩
private abbrev E := ZMod 97

private def mask : Finset (Cube 1) := {fun _ ↦ 0}
private def m (x : Cube 1) : E := if x 0 = 0 then 2 else 5
private def w (x : Cube 1) : E := if x 0 = 0 then 0 else 1

/-- info: [0, 36, 69] -/
#guard_msgs in
#eval
  let S := (summand m mask).toWeighted ![0, 1]
  let c : Mix E 1 := ⟨![3], 7, 11⟩
  let msg := S.honestMessage (c, Reduction.Prefix.empty) w
  List.ofFn ((Sumcheck.Codec.omitCoeff 1 : Sumcheck.Codec E 3).encode msg) |>.map ZMod.val

/-- info: (6, 43) -/
#guard_msgs in
#eval
  let u := ![(4 : E)]
  let r := ![(3 : E)]
  let indicator := CMvPolynomial.MLE fun x ↦ if x ∈ mask then (1 : E) else 0
  (((restricted mask r).eval u).val, ((CMvPolynomial.eqPolynomial r).eval u * indicator.eval u).val)

private def runOne (V s ζ γ : E) (msg : Fin 3 → E) (v : E) : Bool × ℕ × ℕ :=
  let tr : OracleTranscript (fusedProtocolSpec E mask) := ⟨ζ, γ, msg, (4 : E), v, ⟨⟩⟩
  let out := (fused m mask V (![3], s)).eval w tr
  (out.1.all (·.holds), (out.2.1.1 0).val, out.2.1.2.val)

/-- info: [(true, 4, 4), (true, 4, 4), (true, 4, 4)] -/
#guard_msgs in
#eval
  [runOne 5 6 7 11 ![0, 36, 69] 4, runOne 5 6 2 2 ![0, 9, 14] 4,
   runOne 5 6 0 0 ![0, 3, 0] 4]

/-- info: [false, false, false, false, false] -/
#guard_msgs in
#eval
  [(runOne 6 6 7 11 ![0, 36, 69] 4).1, (runOne 5 7 7 11 ![0, 36, 69] 4).1,
   (runOne 5 6 11 7 ![0, 36, 69] 4).1, (runOne 5 6 7 11 ![0, 36, 70] 4).1,
   (runOne 5 6 7 11 ![0, 36, 69] 5).1]

/-- info: (true, 7) -/
#guard_msgs in
#eval
  let digits := fun x : Cube 1 ↦ if x 0 = 0 then (-1 : E) else 1
  let tr : OracleTranscript (fusedProtocolSpec E mask) :=
    ⟨(7 : E), (11 : E), ![-2, 15, 82], (4 : E), (7 : E), ⟨⟩⟩
  let out := (fused m mask 3 (![3], 6)).eval digits tr
  (out.1.all (·.holds), ((CMvPolynomial.MLE digits).eval out.2.1.1).val)

/-- info: (true, [2, 4], 0) -/
#guard_msgs in
#eval
  let tr : OracleTranscript (fusedProtocolSpec E (∅ : Finset (Cube 2))) :=
    ⟨(11 : E), ![0, 0, 0], (2 : E), ![0, 0, 0], (4 : E), (0 : E), ⟨⟩⟩
  let out := (fused (fun _ : Cube 2 ↦ (0 : E)) ∅ 0 (![1, 2], 0)).eval (fun _ ↦ 0) tr
  (out.1.all (·.holds), (List.ofFn out.2.1.1).map ZMod.val, out.2.1.2.val)

/-- info: (true, false) -/
#guard_msgs in
#eval
  let tr : OracleTranscript (fusedProtocolSpec E (∅ : Finset (Cube 0))) :=
    ⟨(0 : E), (1 : E), ⟨⟩⟩
  let out := (fused (fun _ : Cube 0 ↦ (0 : E)) ∅ 0 (Fin.elim0, 0)).eval (fun _ ↦ 0) tr
  (out.1.all (·.holds), out.2.1.2 == (0 : E))

private def base4 (s v : E) : Bool × ℕ × ℕ :=
  let tr : OracleTranscript (combinedProtocolSpec E mask .b4) :=
    ⟨![7], ![93, 4], (3 : E), s, (7 : E), (11 : E), ![0, 36, 69], (4 : E), v, ⟨⟩⟩
  let out := (combined m mask 5 .b4 ()).eval w tr
  (out.1.all (·.holds), (out.2.1.1 0).val, out.2.1.2.val)

/-- info: [(true, 4, 4), (false, 4, 4), (false, 4, 5)] -/
#guard_msgs in
#eval [base4 6 4, base4 7 4, base4 6 5]

/-- info: (true, 4, 11) -/
#guard_msgs in
#eval
  let digits := fun x : Cube 1 ↦ if x 0 = 0 then (3 : E) else 5
  let tr : OracleTranscript (combinedProtocolSpec E (∅ : Finset (Cube 1)) .b16) :=
    ⟨![7], ![74, 23], (3 : E), ![9, 80], (2 : E), ![47, 94, 70, 66], (5 : E), (5 : E),
      (11 : E), ![60, 52, 8], (4 : E), (11 : E), ⟨⟩⟩
  let out := (combined m ∅ 31 .b16 ()).eval digits tr
  (out.1.all (·.holds), (out.2.1.1 0).val, out.2.1.2.val)

open MvPolynomial in
example {F : Type} [Field F] [DecidableEq F] (weights digits : Cube 2 → F)
    (I : Finset (Cube 2)) (V : F) (a : Fin 2 → F) (d : Fin 2 → Fin 2 → F)
    (ha : Function.Injective a) (hd : ∀ i, Function.Injective (d i))
    (s : Fin 2 → Fin 2 → F)
    (h : ∀ i j, ∀ z : F, z = 0 ∨ z = 1 → ∃ g₁ g₂ : F, g₁ ≠ g₂ ∧
      ∀ g, g = g₁ ∨ g = g₂ →
        let r : Fin 2 → F := Fin.cons (a i) (Fin.cons (d i j) Fin.elim0)
        (start V (r, s i j) z g, digits) ∈ (summand weights I).language ![0, 1] 2) :
    ∀ x ∈ I, digits x = -1 ∨ digits x = 0 := by
  let tree : NestedEvaluationTree F 2 (fun _ ↦ 2) :=
    .node a fun i ↦ .node (d i) fun _ ↦ .leaf
  have ht : tree.IsDistinct := ⟨ha, fun i ↦ ⟨hd i, fun _ ↦ trivial⟩⟩
  refine binary_of_vanishes I digits (fun _ ↦ le_rfl) tree ht ?_
  intro i j
  let r : Fin 2 → F := Fin.cons (a i) (Fin.cons (d i j) Fin.elim0)
  exact (input_of_sums weights I V digits (r, s i j) 0 1 (fun _ ↦ zero_ne_one) (h i j)).2.1

open OracleComp Interaction
open scoped ENNReal

example {P : OracleTranscript (combinedProtocolSpec E mask .b16) → Type}
    (prover : OracleProverStrategy unifSpec _ P) :
    let verifier := Choreo.oracleVerifier (combined m mask 7 .b16)
    let oracle := StatefulOracle.fresh
      (challengeSpec oracleRoles (combinedProtocolSpec E mask .b16))
    Pr{let ⟨_, _, decision⟩ ← oracle.experiment (verifier.run () (fun _ ↦ 1) prover)}[
      ∃ out, decision = some out ∧ out ∈ output E 1] ≤ (13 : ℝ≥0∞) / 97 := by
  intro verifier oracle
  have bad : ((), (fun _ ↦ 1)) ∉ combinedInput m mask 7 .b16 := by
    intro h
    have hx := h.2.2 (fun _ ↦ 0) (Finset.mem_singleton_self _)
    exact absurd hx (by decide)
  let : MeasurableSpace (Outcome oracleRoles (combinedProtocolSpec E mask .b16) P
      (OracleVerifier.Output (Claim E 1) (Reduction.table E 1))) := ⊤
  rw [prEvent_eq_evalDist_of_discrete]
  refine ((verifier.nonAdaptiveSoundness_iff oracle _ _ _).mp
    (combined_nonAdaptiveSoundness m mask 7 .b16) P ((), fun _ ↦ 1) bad prover).trans_eq ?_
  change ((13 : ℕ) : ℝ≥0∞) / Fintype.card E = 13 / 97
  rw [ZMod.card]
  norm_num

end DigitRangeFusionTest
