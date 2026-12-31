/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nico Arqueros
-/

import ArkLib.ProofSystem.VanishingCheck.DigitRangeReduction

/-!
# One fixed digit table through the entire range reduction

In one variable the child polynomials are lines through the two Boolean values.
The transcripts below give the nonconstant coefficients of their products,
with root equality point 7. The final value interpolates the paired entries.
For base 64 the table is (3, 25). The two boundaries check targets 15 and 83,
then the leaf check reconstructs 73 from the reported value 72.

Parts of this file were produced with OpenAI Codex.
-/

namespace DigitRangeReductionTest

open CPoly Interactive VanishingCheck.DigitRange VanishingCheck.DigitRange.Reduction

/--
info: 'VanishingCheck.DigitRange.Reduction.perfectlyComplete' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms VanishingCheck.DigitRange.Reduction.perfectlyComplete

/--
info: 'VanishingCheck.DigitRange.Reduction.nonAdaptiveSoundness' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms VanishingCheck.DigitRange.Reduction.nonAdaptiveSoundness

/--
info: 'VanishingCheck.DigitRange.Reduction.validAcceptance_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms VanishingCheck.DigitRange.Reduction.validAcceptance_iff

/--
info: 'VanishingCheck.DigitRange.Reduction.exists_rbrSoundness' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms VanishingCheck.DigitRange.Reduction.exists_rbrSoundness

private instance : Fact (Nat.Prime 97) := ⟨by decide⟩
private abbrev E := ZMod 97

private def runOne (b : Base) (x y : E) (tr : OracleTranscript (reductionProtocolSpec E 1 b)) :
    Bool × ℕ × ℕ :=
  let w := fun i : Fin 1 → Fin 2 ↦ if i 0 = 0 then x else y
  let out := (reduction E 1 b ()).eval w tr
  (out.1.all (·.holds), (out.2.1.1 0).val, out.2.1.2.val)

private def base16 (v : Fin 2 → E) (ρ z : E) :=
  runOne .b16 3 5 ⟨![7], ![74, 23], (3 : E), v, ρ, ![47, 94, 70, 66], (5 : E), z, ⟨⟩⟩

private def base64 (ρ σ : E) :=
  runOne .b64 3 25
    ⟨![7], ![46, 51], (3 : E), ![76, 27], ρ, ![13, 10, 18, 76], (5 : E),
      ![19, 8, 22, 81, 73, 35, 19, 77], σ, ![38, 82, 80, 34], (8 : E), (72 : E), ⟨⟩⟩

/-- info: [(true, 3, 6), (true, 3, 36), (true, 5, 5), (true, 5, 53), (true, 8, 72)] -/
#guard_msgs in
#eval
  [runOne .b4 0 1 ⟨![7], ![93, 4], (3 : E), (6 : E), ⟨⟩⟩,
   runOne .b8 0 3 ⟨![7], ![18, 32, 69, 75], (3 : E), (36 : E), ⟨⟩⟩,
   base16 ![9, 80] 2 5,
   runOne .b32 3 12 ⟨![7], ![57, 50, 67, 20], (3 : E), ![66, 75, 76, 5], (2 : E),
     ![4, 76, 1, 82], (5 : E), (53 : E), ⟨⟩⟩,
   base64 2 7]

/-- info: [false, false, false, false, false, false] -/
#guard_msgs in
#eval
  [(base16 ![9, 81] 2 5).1, (base16 ![80, 9] 2 5).1, (base16 ![9, 80] 0 5).1,
   (base16 ![9, 80] 2 6).1, (base64 1 7).1, (base64 2 2).1]

/-- info: (true, [2, 4], 0, 2) -/
#guard_msgs in
#eval
  let w := fun x : Fin 2 → Fin 2 ↦ if x 0 = 0 then (0 : E) else -1
  let tr : OracleTranscript (reductionProtocolSpec E 2 .b4) :=
    ⟨![0, 0], ![0, 0], (2 : E), ![0, 0], (4 : E), (0 : E), ⟨⟩⟩
  let out := (reduction E 2 .b4 ()).eval w tr
  let r := out.2.1.1
  (out.1.all (·.holds), (List.ofFn r).map ZMod.val, out.2.1.2.val,
    (paired ((CMvPolynomial.MLE w).eval r)).val)

private def noRounds (x z : E) : Bool × Bool :=
  let tr : OracleTranscript (reductionProtocolSpec E 0 .b4) := ⟨(Fin.elim0 : Fin 0 → E), z, ⟨⟩⟩
  let out := (reduction E 0 .b4 ()).eval (fun _ ↦ x) tr
  (out.1.all (·.holds), out.2.1.2 == paired x)

/-- info: [(true, true), (true, false), (false, true)] -/
#guard_msgs in
#eval [noRounds 0 0, noRounds 2 0, noRounds 2 6]

example {q : ℕ} [Fact (Nat.Prime q)] {F : Type} [Field F]
    (φ : ZMod q →+* F) (k : ℕ) (b : Base) (w : (Fin k → Fin 2) → ZMod q)
    (hw : ((), φ ∘ w) ∈ input F k b) (x : Fin k → Fin 2) :
    (w x).valMinAbs.natAbs ≤ b.size / 2 :=
  ((Balanced.map_iff b φ φ.injective (w x)).mp (hw x)).valMinAbs_natAbs_le

open OracleComp Probability ProbabilityTheory Interaction
open scoped ENNReal

example {F : Type} [Field F] [DecidableEq F] (k : ℕ) (b : Base)
    (d : (Fin k → Fin 2) → ℤ)
    (hd : ∀ x, -((b.size / 2 : ℕ) : ℤ) ≤ d x ∧ d x < (b.size / 2 : ℕ)) :
    let w := fun x ↦ (d x : F)
    ∀ obs ∈ support (Choreo.jointRun (reduction F k b) () w ()),
      obs.2.2 = some obs.2.1.1 ∧ obs.2.1.1 ∈ output F k := by
  intro w
  exact perfectlyComplete F k b ((), w) ()
    ((mem_input_iff F k b w).mpr fun x ↦ ⟨_, (hd x).1, (hd x).2, rfl⟩)

example {P : OracleTranscript (reductionProtocolSpec E 1 .b16) → Type}
    (prover : OracleProverStrategy unifSpec _ P) :
    let V := Choreo.oracleVerifier (reduction E 1 .b16)
    let oracle := StatefulOracle.fresh (challengeSpec oracleRoles (reductionProtocolSpec E 1 .b16))
    Pr{let ⟨_, _, decision⟩ ← oracle.experiment (V.run () (fun _ ↦ (8 : E)) prover)}[
      ∃ out, decision = some out ∧ out ∈ output E 1] ≤ (8 : ℝ≥0∞) / 97 := by
  intro V oracle
  have bad : ¬ Balanced .b16 (8 : E) := by
    rintro ⟨j, hj, h⟩
    change j < 8 at hj
    interval_cases j <;> revert h <;> decide
  let : MeasurableSpace (Outcome oracleRoles (reductionProtocolSpec E 1 .b16) P
      (OracleVerifier.Output ((Fin 1 → E) × E) (table E 1))) := ⊤
  rw [prEvent_eq_evalDist_of_discrete]
  refine ((V.nonAdaptiveSoundness_iff oracle _ _ _).mp (nonAdaptiveSoundness E 1 .b16) P
    ((), fun _ ↦ 8) (fun h ↦ bad (h fun _ ↦ 0)) prover).trans_eq ?_
  change ((8 : ℕ) : ℝ≥0∞) / Fintype.card E = 8 / 97
  rw [ZMod.card]
  norm_num

example :
    ∃ e, (Choreo.oracleVerifier (reduction E 2 .b64)).rbrSoundness
        (input E 2 .b64) (output E 2) e ∧
      (∀ c, e c ≤ (7 : ℝ≥0∞) / 97) ∧
      ∀ path, ∑ c ∈ challengeNodesOn oracleRoles (reductionProtocolSpec E 2 .b64) path,
        e c ≤ (30 : ℝ≥0∞) / 97 := by
  obtain ⟨e, he, hc, hp⟩ := exists_rbrSoundness E 2 .b64
  refine ⟨e, he, ?_, ?_⟩
  · change ∀ c, e c ≤ ((7 : ℕ) : ℝ≥0∞) / 97
    simpa [E, ZMod.card, maxDegree] using hc
  · simpa [E, ZMod.card, numerator_eq] using hp

/-- info: [46, 51] -/
#guard_msgs in
#eval
  let S := (level E 1 2 Base.b64.rootChild (fun _ : Fin 1 ↦ 0)).eqFactored
  let msg := S.honestMessage ((![1], Prefix.empty), ![7])
    (fun x ↦ if x 0 = 0 then (3 : E) else 25)
  List.ofFn ((Sumcheck.Codec.omitCoeff 0 : Sumcheck.Codec E 2).encode msg) |>.map ZMod.val

end DigitRangeReductionTest
