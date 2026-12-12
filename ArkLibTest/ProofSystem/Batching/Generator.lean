/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
import ArkLib.ProofSystem.Batching.Generator
import ArkLib.Interactive.Choreo.Notation
import Mathlib.Algebra.Field.ZMod

/-!
# Generator batches over `ZMod 7`

Two toy stages over `F = ZMod 7` have the shape of the generator batches of Spartan and of the
Sum-check zero-check. Each is a `Choreo` script whose verifier draws one seed and outputs a claim
that combines the input claims with the weights of a generator. The checks show that each stage is
a generator batch (`Batching.IsGeneratorBatch`) and derive its round-by-round soundness from
`Batching.IsGeneratorBatch.rbrSoundness`. They also run the verifier of each stage at every seed
and count the seeds where a false input claim gives a true output claim.

* **Batching claimed values** (`batchValues`), as in Spartan's `batch`. The statement is a vector
  `c : Fin 3 → F` of claimed values, and the input oracle holds the true values `t`. The claim is
  `c = t`. The verifier draws weights `ρ` with the independent generator and outputs the claim
  `ρ ⬝ᵥ t = ρ ⬝ᵥ c`. The error vector is `c - t`. For `c = (1, 1, 1)` and `t = (1, 2, 3)`, the
  output claim holds at `49` of the `343` seeds, the error `1 / 7`.
* **Drawing the point of the eq weight** (`drawPoint`), as in the zero-check's `drawEqPoint`. The
  input oracle is a table `t` on the cube `{0, 1}^2`, and the claim is that `t` vanishes on the
  cube. The verifier draws a point `τ` and outputs the claim `∑ y, eq(τ, y) t(y) = 0`. The error
  vector is `t`. For the indicator of `(1, 1)`, the output claim holds at `13` of the `49` seeds,
  below the error `2 / 7` (`14` seeds).
-/

namespace Batching.GeneratorTest

open scoped ENNReal Interactive.Choreo.ProtocolNotation
open Interactive Interactive.Choreo Interaction OracleComp CoreDefinitions

/-- The test field `ZMod 7`. -/
abbrev F := ZMod 7

/-- `7` is prime, which gives `ZMod 7` its field structure. -/
instance : Fact (Nat.Prime 7) := ⟨by decide⟩

/-- The uniform sampler of `ZMod 7`, the one of `Fin 7`. -/
instance : SampleableType F := inferInstanceAs (SampleableType (Fin 7))

/-- The `7` field elements. -/
def elements : List F := (List.finRange 7).map fun a => (a.val : F)

/-! ### Batching claimed values with the independent generator -/

/-- The input oracle of `batchValues`: the vector of true values, read whole by one query. -/
abbrev ValuesOracle : OracleBundle := OracleBundle.of (Fin 3 → F) OracleInterface.instDefault

/-- The claims `(c, t)` whose claimed values `c` are the true values `t`. -/
def valuesLanguage : Set ((Fin 3 → F) × ValuesOracle.Data) := {q | q.1 = q.2}

/-- The claims `((ρ, a), t)` whose target `a` is the combination `ρ ⬝ᵥ t` of the true values. -/
def targetLanguage : Set (OracleVerifier.Output ((Fin 3 → F) × F) ValuesOracle) :=
  {q | q.1.1 ⬝ᵥ q.2 = q.1.2}

/-- The verifier draws weights `ρ` and outputs the target `ρ ⬝ᵥ c` of the claimed values. -/
def batchValues : OracleScript (Fin 3 → F) ValuesOracle ((Fin 3 → F) × F) ValuesOracle
    (OracleProtocolSpec.challenge (Fin 3 → F) OracleProtocolSpec.done) :=
  protocol
    input c, oracles t
    verifier sends challenge ρ : Fin 3 → F
    output (ρ, ρ ⬝ᵥ c), oracles t

/-- `batchValues` batches with the independent generator, with the error vector `c - t`: the
output claim `ρ ⬝ᵥ t = ρ ⬝ᵥ c` says that `ρ ⬝ᵥ (c - t) = 0`. -/
theorem isGeneratorBatch_batchValues :
    IsGeneratorBatch (independentGenerator (Fin 3) F) batchValues valuesLanguage
      targetLanguage := by
  rintro ⟨c, t⟩ hfalse
  refine ⟨c - t, sub_ne_zero.mpr hfalse, fun ρ hρ => ?_⟩
  change ρ ⬝ᵥ t = ρ ⬝ᵥ c at hρ
  change ρ ⬝ᵥ (c - t) = 0
  rw [dotProduct_sub, hρ, sub_self]

/-- Round-by-round soundness of `batchValues`, with the exact error `1 / 7` of the independent
generator at the seed. -/
example : (oracleVerifier batchValues).rbrSoundness valuesLanguage targetLanguage
    ⟨uniformDraw (OracleProtocolSpec.challenge (Fin 3 → F) OracleProtocolSpec.done)⟩
    (fun _ => 1 / Fintype.card F) :=
  isGeneratorBatch_batchValues.rbrSoundness fun v hv =>
    (prob_dotProduct_independentGenerator_eq_zero v hv).le

/-- All `343` seeds `ρ : Fin 3 → F`. -/
def seeds₃ : List (Fin 3 → F) :=
  elements.flatMap fun a => elements.flatMap fun b => elements.map fun c => ![a, b, c]

-- On the false claim `c = (1, 1, 1)` with true values `t = (1, 2, 3)`, the verifier's output
-- claim holds at `49` of the `343` seeds.
/-- info: 49 -/
#guard_msgs in
#eval (seeds₃.filter fun ρ =>
  let out := ((batchValues ![1, 1, 1]).eval ![1, 2, 3] ⟨ρ, ⟨⟩⟩).2
  out.1.1 ⬝ᵥ out.2 = out.1.2).length

/-! ### Drawing the point of the eq weight -/

/-- The input oracle of `drawPoint`: a table on the cube `{0, 1}^2`, read whole by one query. -/
abbrev TableOracle : OracleBundle :=
  OracleBundle.of ((Fin 2 → Fin 2) → F) OracleInterface.instDefault

/-- The claims whose table vanishes on the cube. -/
def vanishingLanguage : Set (Unit × TableOracle.Data) := {q | q.2 = 0}

/-- The claims `(τ, t)` with `∑ y, eq(τ, y) t(y) = 0`. -/
def eqWeightedLanguage : Set (OracleVerifier.Output (Fin 2 → F) TableOracle) :=
  {q | eqGenerator F 2 q.1 ⬝ᵥ q.2 = 0}

/-- The verifier draws a point `τ` and outputs it with the table. -/
def drawPoint : OracleScript Unit TableOracle (Fin 2 → F) TableOracle
    (OracleProtocolSpec.challenge (Fin 2 → F) OracleProtocolSpec.done) :=
  protocol
    input (), oracles t
    verifier sends challenge τ : Fin 2 → F
    output τ, oracles t

/-- `drawPoint` batches with the eq generator, with the table itself as the error vector. -/
theorem isGeneratorBatch_drawPoint :
    IsGeneratorBatch (eqGenerator F 2) drawPoint vanishingLanguage eqWeightedLanguage :=
  fun _ hfalse => ⟨_, hfalse, fun _ hτ => hτ⟩

/-- Round-by-round soundness of `drawPoint`, with the error `2 / 7` of the eq generator at the
seed. -/
example : (oracleVerifier drawPoint).rbrSoundness vanishingLanguage eqWeightedLanguage
    ⟨uniformDraw (OracleProtocolSpec.challenge (Fin 2 → F) OracleProtocolSpec.done)⟩
    (fun _ => (2 : ℝ≥0∞) / Fintype.card F) := by
  exact_mod_cast isGeneratorBatch_drawPoint.rbrSoundness prob_dotProduct_eqGenerator_eq_zero_le

/-- The same, with the zero-evasion error of the eq generator, capped at one. -/
example : (oracleVerifier drawPoint).rbrSoundness vanishingLanguage eqWeightedLanguage
    ⟨uniformDraw (OracleProtocolSpec.challenge (Fin 2 → F) OracleProtocolSpec.done)⟩
    (fun _ => ENNReal.ofReal (cappedError (2 / Fintype.card F : NNReal))) :=
  isGeneratorBatch_drawPoint.rbrSoundness_of_isZeroEvading (isZeroEvadingGenerator_eqGenerator 2)

/-- All `49` seeds `τ : Fin 2 → F`. -/
def seeds₂ : List (Fin 2 → F) :=
  elements.flatMap fun a => elements.map fun b => ![a, b]

/-- The indicator of the cube point `(1, 1)`, a table that does not vanish on the cube. -/
def indicatorOneOne : (Fin 2 → Fin 2) → F := fun y => if y = ![1, 1] then 1 else 0

-- On the indicator of `(1, 1)`, the output claim says `τ₀ τ₁ = 0`. It holds at `13` of the `49`
-- seeds.
/-- info: 13 -/
#guard_msgs in
#eval (seeds₂.filter fun τ =>
  let out := ((drawPoint ()).eval indicatorOneOne ⟨τ, ⟨⟩⟩).2
  eqGenerator F 2 out.1 ⬝ᵥ out.2 = 0).length

-- The shared theorems rest on the standard axioms only.
run_cmd do
  for decl in [``Batching.IsGeneratorBatch.rbrSoundness,
      ``Batching.IsGeneratorBatch.rbrSoundness_of_isZeroEvading,
      ``Batching.GeneratorTest.isGeneratorBatch_batchValues,
      ``Batching.GeneratorTest.isGeneratorBatch_drawPoint] do
    for ax in ← Lean.collectAxioms decl do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax} in {decl}"

end Batching.GeneratorTest
