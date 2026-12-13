/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
import ArkLib.ProofSystem.Batching.Claims
import Mathlib.Algebra.Field.ZMod

/-!
# Combining claims over `ZMod 7`

These checks run the verifier of `Batching.combineClaims` over `F = ZMod 7` on three claims about
one oracle, which holds the true values `t : Fin 3 → F`. Claim `i` is a target with no statement
(`Unit`), and it is true when the target is `t i`. For each generator, the checks compute the
combined claim at a fixed seed and count the seeds at which a false family gives a true combined
claim.

* **Powers of one challenge** (`powerBatchGenerator F 3`), the combination of claims at one point
  with one challenge. The targets `(1, 2, 3)` against the true values `(0, 2, 4)` have the error
  vector `e = (1, 0, -1)`. At the seed `2`, the weights are `(1, 2, 4)`, the combined target is
  `1 + 4 + 12 = 3`, and the combined true value is `0 + 4 + 16 = 6`. The combined claim holds
  exactly when `1 - σ² = 0`, at the two seeds `1` and `6`: the error `(3 - 1) / 7` is attained.
* **Independent weights** (`independentGenerator (Fin 3) F`). At the seed `(3, 1, 2)`, the combined
  target is `3 + 2 + 6 = 4`. The combined claim of the same false family holds exactly when
  `ρ₀ = ρ₂`, at `49` of the `343` seeds, the error `1 / 7`.
* **Affine weights** (`AffineSpaceGenerator F 2`, weights `(1, r₀, r₁)`). The combined claim holds
  exactly when `1 - r₁ = 0`, at `7` of the `49` seeds, the error `1 / 7`.
* **A zero weight.** The family with the one false claim `5 ≠ 2` at index `1` has the error vector
  `(0, 3, 0)`. The powers of the seed `0` are `(1, 0, 0)`, and the combined claim holds there. This
  is the only bad seed.
* **A true family** gives a true combined claim at all `7` seeds.
-/

namespace Batching.ClaimsTest

open scoped ENNReal NNReal
open Interactive Interactive.Choreo Interaction OracleComp CoreDefinitions

/-- The test field `ZMod 7`. -/
abbrev F := ZMod 7

/-- `7` is prime, which gives `ZMod 7` its field structure. -/
instance : Fact (Nat.Prime 7) := ⟨by decide⟩

/-- The uniform sampler of `ZMod 7`, the one of `Fin 7`. -/
instance : SampleableType F := inferInstanceAs (SampleableType (Fin 7))

/-- The input oracle: the vector of true values, read whole by one query. -/
abbrev ValuesOracle : OracleBundle := OracleBundle.of (Fin 3 → F) OracleInterface.instDefault

/-- The true value of claim `i` is entry `i` of the oracle. The claims have no statement. -/
def value (i : Fin 3) (_ : Unit) (t : ValuesOracle.Data) : F := t i

/-- The family of claims with targets `targets` and no statements. -/
def claims (targets : Fin 3 → F) : (i : Fin 3) → F × Unit := fun i => (targets i, ())

/-- Whether the output of `combineClaims` at the seed `σ` is a true combined claim, computed from
the weights and statements in the output and the oracle data. -/
def accepts {S : Type} (G : Generator S (Fin 3) F) (targets t : Fin 3 → F) (σ : S) : Bool :=
  let out := ((combineClaims (B := ValuesOracle) G Unit (claims targets)).eval t ⟨σ, ⟨⟩⟩).2
  out.1.1 == out.1.2.1 ⬝ᵥ fun i => value i (out.1.2.2 i) out.2

/-- The `7` field elements. -/
def elements : List F := (List.finRange 7).map fun a => (a.val : F)

/-- All `49` seeds `r : Fin 2 → F`. -/
def seeds₂ : List (Fin 2 → F) :=
  elements.flatMap fun a => elements.map fun b => ![a, b]

/-- All `343` seeds `ρ : Fin 3 → F`. -/
def seeds₃ : List (Fin 3 → F) :=
  elements.flatMap fun a => elements.flatMap fun b => elements.map fun c => ![a, b, c]

/-! ### Powers of one challenge -/

-- At the seed `2`, the verifier outputs the weights `(1, 2, 4)` and the combined target `3`,
-- keeps the oracle data, and makes no check.
/-- info: true -/
#guard_msgs in
#eval
  let (checks, (target, weights, _), data) :=
    (combineClaims (B := ValuesOracle) (powerBatchGenerator F 3) Unit
      (claims ![1, 2, 3])).eval ![0, 2, 4] ⟨(2 : F), ⟨⟩⟩
  checks.isEmpty && target == 3 && weights 0 == 1 && weights 1 == 2 && weights 2 == 4 &&
    data 0 == 0 && data 1 == 2 && data 2 == 4

-- The verifier passes the statements through in their order. Here they are the labels
-- `31, 41, 59`.
/-- info: [31, 41, 59] -/
#guard_msgs in
#eval
  let (_, (_, _, stmts), _) :=
    (combineClaims (Stmt := fun _ => ℕ) (B := ValuesOracle) (powerBatchGenerator F 3) Unit
      (fun i => ((0 : F), ![31, 41, 59] i))).eval ![0, 2, 4] ⟨(2 : F), ⟨⟩⟩
  List.ofFn fun i => stmts i

-- The combined true value at the seed `2` is `6`, not the target `3`: the combined claim is false.
/-- info: false -/
#guard_msgs in
#eval accepts (powerBatchGenerator F 3) ![1, 2, 3] ![0, 2, 4] 2

-- The false family gives a true combined claim at the two seeds `1` and `6`, the roots of
-- `1 - σ²`: the error `2 / 7` of the powers generator is attained.
/-- info: [1, 6] -/
#guard_msgs in
#eval elements.filter fun σ => accepts (powerBatchGenerator F 3) ![1, 2, 3] ![0, 2, 4] σ

/-! ### Independent and affine weights -/

-- At the seed `(3, 1, 2)`, the independent weights are the seed, and the combined target is `4`.
/-- info: true -/
#guard_msgs in
#eval
  let (_, (target, weights, _), _) :=
    (combineClaims (B := ValuesOracle) (independentGenerator (Fin 3) F) Unit
      (claims ![1, 2, 3])).eval ![0, 2, 4] ⟨![3, 1, 2], ⟨⟩⟩
  target == 4 && weights 0 == 3 && weights 1 == 1 && weights 2 == 2

-- The false family gives a true combined claim at `49` of the `343` independent seeds.
/-- info: 49 -/
#guard_msgs in
#eval (seeds₃.filter fun ρ =>
  accepts (independentGenerator (Fin 3) F) ![1, 2, 3] ![0, 2, 4] ρ).length

-- The affine weights are `(1, r₀, r₁)`. At the seed `(5, 3)`, the combined target is
-- `1 + 10 + 9 = 6`.
/-- info: true -/
#guard_msgs in
#eval
  let (_, (target, weights, _), _) :=
    (combineClaims (B := ValuesOracle) (AffineSpaceGenerator F 2) Unit
      (claims ![1, 2, 3])).eval ![0, 2, 4] ⟨![5, 3], ⟨⟩⟩
  target == 6 && weights 0 == 1 && weights 1 == 5 && weights 2 == 3

-- The false family gives a true combined claim at the `7` affine seeds with `r₁ = 1`.
/-- info: 7 -/
#guard_msgs in
#eval (seeds₂.filter fun r =>
  accepts (AffineSpaceGenerator F 2) ![1, 2, 3] ![0, 2, 4] r).length

/-! ### A zero weight and a true family -/

-- The one false claim at index `1` is hidden by the zero weights `(1, 0, 0)` of the seed `0`,
-- and by no other seed.
/-- info: [0] -/
#guard_msgs in
#eval elements.filter fun σ => accepts (powerBatchGenerator F 3) ![0, 5, 4] ![0, 2, 4] σ

-- A true family gives a true combined claim at every seed, for each generator.
/-- info: (7, 343, 49) -/
#guard_msgs in
#eval
  ((elements.filter fun σ => accepts (powerBatchGenerator F 3) ![0, 2, 4] ![0, 2, 4] σ).length,
    (seeds₃.filter fun ρ =>
      accepts (independentGenerator (Fin 3) F) ![0, 2, 4] ![0, 2, 4] ρ).length,
    (seeds₂.filter fun r => accepts (AffineSpaceGenerator F 2) ![0, 2, 4] ![0, 2, 4] r).length)

/-! ### Errors -/

/-- **Combining claims at one point with one challenge.** With the powers of one seed, the error
at the seed is the zero-evasion error `(3 - 1) / 7` of the powers generator, capped at one. -/
example :
    (oracleVerifier (combineClaims (Stmt := fun _ => Unit) (B := ValuesOracle)
      (powerBatchGenerator F 3))).rbrSoundness
      (claimsLanguage value) (combinedLanguage value)
      ⟨uniformDraw (combineClaimsProtocolSpec F)⟩
      (fun _ => ENNReal.ofReal (cappedError ((3 - 1 : ℕ) / Fintype.card F : ℝ≥0))) :=
  combineClaims_rbrSoundness_of_isZeroEvading value _
    (isZeroEvadingGenerator_powerBatchGenerator 3)

/-- With independent weights, the error at the seed is exactly `1 / 7`
(`CoreDefinitions.prob_dotProduct_independentGenerator_eq_zero`). -/
example :
    (oracleVerifier (combineClaims (Stmt := fun _ => Unit) (B := ValuesOracle)
      (independentGenerator (Fin 3) F))).rbrSoundness
      (claimsLanguage value) (combinedLanguage value)
      ⟨uniformDraw (combineClaimsProtocolSpec (Fin 3 → F))⟩ (fun _ => 1 / Fintype.card F) :=
  combineClaims_rbrSoundness value _ fun v hv =>
    (prob_dotProduct_independentGenerator_eq_zero v hv).le

-- The theorems of the step rest on the standard axioms only.
run_cmd do
  for decl in [``Batching.combineClaims_perfectlyComplete,
      ``Batching.isGeneratorBatch_combineClaims, ``Batching.combineClaims_rbrSoundness,
      ``Batching.combineClaims_rbrSoundness_of_isZeroEvading] do
    for ax in ← Lean.collectAxioms decl do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax} in {decl}"

end Batching.ClaimsTest
