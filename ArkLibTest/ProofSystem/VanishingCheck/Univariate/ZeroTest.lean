/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
import ArkLib.ProofSystem.VanishingCheck.Univariate.ZeroTest
import ArkLib.Data.Polynomial.EvaluationDomain
import Mathlib.Algebra.Field.ZMod

/-!
# The zero test over `ZMod 13`

These checks run the zero test `VanishingCheck.Univariate.zeroTest` over `ZMod 13` on the
residual `Residual.ofOracle 4`. The residual is one polynomial oracle of degree at most `4`, which
is the polynomial of the claim. The checks use two domains.

* **Arbitrary points.** `D₁ = finiteDomain {2, 5, 9}` evaluates its nodal polynomial as the
  product `(z - 2)(z - 5)(z - 9)`. The polynomial `good₁` takes the values `0, 0, 0, 4, 7` at the
  nodes `2, 5, 9, 1, 3`, and vanishes on `D₁`. The polynomial `bad₁` takes the value `1` at `5`
  instead.
* **Roots of unity.** `D₂ = rootsOfUnityDomain 5`, the fourth roots of unity `{1, 5, 12, 8}`,
  evaluates its nodal polynomial as `z ^ 4 - 1`. The polynomial `good₂` is `8 (X ^ 4 - 1)`, which
  takes the values `0, 0, 0, 0, 3` at the nodes `1, 5, 12, 8, 2`. The polynomial `bad₂` takes the
  value `1` at `12` instead.

`EvaluationDomain.Computable.interpolateLT` computes all four polynomials. The honest prover
sends the quotient by the nodal polynomial, and the verifier accepts `good₁` and `good₂` at every
point `ζ`. On `bad₁` the honest quotient leaves the remainder `c (X - 2)(X - 9)`, and the verifier
accepts only at `ζ ∈ {2, 9}`. On `bad₂` the remainder is `c (X - 1)(X - 5)(X - 8)`, and the
verifier accepts only at `ζ ∈ {1, 5, 8}`.

A cheating prover sends the honest quotient of `good₁` for the claim `bad₁`. The check then
passes exactly where `bad₁ - good₁` vanishes, at the four points `{1, 2, 3, 9}`, two of them
outside the domain. The soundness error `d / |F| = 4 / 13` is attained. The same holds on `D₂`
with the points `{1, 2, 5, 8}`.

The examples instantiate completeness, round-by-round soundness and knowledge soundness at these
domains. A check with `Lean.collectAxioms` confirms that the security theorems use no axiom beyond
`propext`, `Classical.choice` and `Quot.sound`.
-/

namespace VanishingCheck.Univariate.ZeroTestTest

open scoped ENNReal
open CompPoly Interactive Interaction OracleComp OracleSpec FiniteDomainQuotient

/-- The test field `ZMod 13`. -/
abbrev F := ZMod 13

/-- `13` is prime, which gives `ZMod 13` its field structure. -/
instance : Fact (Nat.Prime 13) := ⟨by decide⟩

/-- The uniform sampler of `ZMod 13`, the one of `Fin 13`. -/
instance : SampleableType F := inferInstanceAs (SampleableType (Fin 13))

/-- The residual: one polynomial oracle of degree at most `4`, with no statement. -/
abbrev P := Residual.ofOracle (F := F) 4

/-- The domain of three arbitrary points `{2, 5, 9}`. -/
def D₁ : Domain F := finiteDomain {2, 5, 9}

/-- `5` is a primitive fourth root of unity in `ZMod 13`. -/
theorem primitive : IsPrimitiveRoot (5 : F) 4 := by
  apply (IsPrimitiveRoot.iff (by decide)).mpr
  constructor
  · decide
  · intro l hl hlt
    have h : ∀ i : Fin 4, 0 < i.val → (5 : F) ^ i.val ≠ 1 := by decide
    exact h ⟨l, hlt⟩ hl

/-- The fourth roots of unity `{1, 5, 12, 8}`, with nodal evaluation `z ^ 4 - 1`. -/
def D₂ : Domain F := rootsOfUnityDomain 5 primitive (by decide)

/-- `D₁` has `3 ≤ 4` points. -/
theorem card₁ : D₁.points.card ≤ 4 := by decide

/-- `D₂` has `4 ≤ 4` points. -/
theorem card₂ : D₂.points.card ≤ 4 := (EvaluationDomain.card_points _).le

/-- Five nodes for interpolation, the points of `D₁` first. -/
def nodes₁ : EvaluationDomain F 5 := ⟨![2, 5, 9, 1, 3], by decide⟩

/-- Five nodes for interpolation, the points of `D₂` first. -/
def nodes₂ : EvaluationDomain F 5 := ⟨![1, 5, 12, 8, 2], by decide⟩

/-- A polynomial of degree at most `4` that vanishes on `D₁`. -/
def good₁ : CPolynomial.DegreeLT F 5 :=
  EvaluationDomain.Computable.interpolateLT nodes₁ ![0, 0, 0, 4, 7]

/-- `good₁` with the value `1` at `5`, which does not vanish on `D₁`. -/
def bad₁ : CPolynomial.DegreeLT F 5 :=
  EvaluationDomain.Computable.interpolateLT nodes₁ ![0, 1, 0, 4, 7]

/-- The polynomial `8 (X ^ 4 - 1)`, which vanishes on `D₂`. -/
def good₂ : CPolynomial.DegreeLT F 5 :=
  EvaluationDomain.Computable.interpolateLT nodes₂ ![0, 0, 0, 0, 3]

/-- `good₂` with the value `1` at `12`, which does not vanish on `D₂`. -/
def bad₂ : CPolynomial.DegreeLT F 5 :=
  EvaluationDomain.Computable.interpolateLT nodes₂ ![0, 0, 1, 0, 3]

/-! ### The domains and the claims -/

-- The roots of unity are `1, 5, 12, 8`. Both nodal evaluations of `D₂` give `7 ^ 4 - 1 = 8` at
-- `7`: the closed form `z ^ 4 - 1` and the product over the points.
/-- info: true -/
#guard_msgs in
#eval D₂.points == {1, 5, 12, 8} && D₂.evalNodal 7 == 8 &&
  (finiteDomain D₂.points).evalNodal 7 == 8

-- `good₁` and `good₂` vanish on their domains, and `bad₁` and `bad₂` do not.
/-- info: (true, false, true, false) -/
#guard_msgs in
#eval (decide (∀ x ∈ D₁.points, good₁.val.eval x = 0),
  decide (∀ x ∈ D₁.points, bad₁.val.eval x = 0),
  decide (∀ x ∈ D₂.points, good₂.val.eval x = 0),
  decide (∀ x ∈ D₂.points, bad₂.val.eval x = 0))

-- The honest quotient of `good₂ = 8 (X ^ 4 - 1)` is the constant `8`.
/-- info: true -/
#guard_msgs in
#eval (List.finRange 13).all fun i => (P.quotient D₂ () good₂).val.eval (i.val : F) == 8

/-! ### Honest runs -/

/-- The challenge handler of the zero test, which answers `ζ`. -/
def zetaChallenge (D : Domain F) (ζ : F) :
    QueryImpl (challengeSpec oracleRoles (zeroTestProtocolSpec F D 4)) Id where
  toFun c := match c with
    | ⟨.inl ⟨⟩, h⟩ => nomatch h
    | ⟨.inr ⟨_, .inl ⟨⟩⟩, _⟩ => pure ζ
    | ⟨.inr ⟨_, .inr ⟨_, n⟩⟩, _⟩ => n.elim

/-- The public coins, which the honest prover never reads. -/
def coins : QueryImpl unifSpec Id where
  toFun n := pure ⟨0, Nat.zero_lt_succ n⟩

/-- Run the honest prover of the zero test on `D` against its verifier, on the oracle `f` with
challenge `ζ`. -/
def run (D : Domain F) (f : CPolynomial.DegreeLT F 5) (ζ : F) :=
  simulateQ (coins + zetaChallenge D ζ)
    ((Choreo.oracleReduction (zeroTest P D)).runOutcome () f ())

/-- The points `ζ` at which the honest run on `D` and the oracle `f` accepts. -/
def honestAccepting (D : Domain F) (f : CPolynomial.DegreeLT F 5) : List F :=
  (List.finRange 13).filterMap fun i =>
    if (run D f (i.val : F)).2.2.isSome then some (i.val : F) else none

-- The verifier accepts the honest quotient of `good₁` and `good₂` at every point.
/-- info: true -/
#guard_msgs in
#eval honestAccepting D₁ good₁ == List.ofFn (fun i : Fin 13 => (i.val : F)) &&
  honestAccepting D₂ good₂ == List.ofFn (fun i : Fin 13 => (i.val : F))

-- On `bad₁`, the honest quotient leaves the remainder `c (X - 2)(X - 9)`, and the verifier
-- accepts only at its roots.
/-- info: [2, 9] -/
#guard_msgs in
#eval honestAccepting D₁ bad₁

-- On `bad₂`, the remainder is `c (X - 1)(X - 5)(X - 8)`.
/-- info: [1, 5, 8] -/
#guard_msgs in
#eval honestAccepting D₂ bad₂

-- The run on `bad₁` at `ζ = 7` rejects.
/-- info: true -/
#guard_msgs in
#eval (run D₁ bad₁ 7).2.2.isNone

/-! ### A cheating prover -/

/-- The points `ζ` at which the verifier on `D` accepts the oracle `t` for the claim `f`. -/
def accepting (D : Domain F) (f : CPolynomial.DegreeLT F 5)
    (t : CPolynomial.DegreeLT F (4 - D.points.card + 1)) : List F :=
  (List.finRange 13).filterMap fun i =>
    ((Choreo.oracleVerifier (zeroTest P D)).decisionOn ((), f) ⟨t, (i.val : F), ⟨⟩⟩).map
      fun _ => (i.val : F)

-- For the claim `bad₁`, the quotient of `good₁` passes where `bad₁ - good₁` vanishes: at four
-- points, the degree bound `d = 4`. Two of them, `1` and `3`, lie outside the domain.
/-- info: [1, 2, 3, 9] -/
#guard_msgs in
#eval accepting D₁ bad₁ (P.quotient D₁ () good₁)

/-- info: [1, 2, 5, 8] -/
#guard_msgs in
#eval accepting D₂ bad₂ (P.quotient D₂ () good₂)

/-! ### The security theorems -/

/-- At `d = 4` over `ZMod 13`, the soundness error `d / |F|` is `4 / 13`. -/
theorem error_eq : ((4 : ℕ) : ℝ≥0∞) / Fintype.card F = 4 / 13 := by
  rw [ZMod.card]
  norm_num

example : Choreo.PerfectlyComplete (zeroTest P D₁) {x | x.1 ∈ P.language D₁.points} Set.univ :=
  zeroTest_perfectlyComplete P D₁

example : (Choreo.oracleVerifier (zeroTest P D₂)).rbrSoundness (P.language D₂.points) Set.univ
    (fun _ => 4 / 13) := by
  rw [← error_eq]
  exact zeroTest_rbrSoundness P D₂ card₂

example : (Choreo.oracleVerifier (zeroTest P D₁)).nonAdaptiveKnowledgeSoundness
    (.ofStateless ⟨Choreo.uniformDraw _⟩)
    {q : (Unit × CPolynomial.DegreeLT F 5) × Unit | q.1 ∈ P.language D₁.points} Set.univ
    (Extractor.OutputDecoder.unit (ProverOut := fun _ => Unit)) (4 / 13) := by
  rw [← error_eq]
  exact zeroTest_nonAdaptiveKnowledgeSoundness P D₁ card₁

-- The security theorems rest on the standard axioms only. The check accepts any subset of them.
run_cmd do
  for decl in [``VanishingCheck.Univariate.zeroTest_perfectlyComplete,
      ``VanishingCheck.Univariate.zeroTest_rbrSoundness,
      ``VanishingCheck.Univariate.zeroTest_rbrKnowledgeSoundness,
      ``VanishingCheck.Univariate.zeroTest_nonAdaptiveKnowledgeSoundnessWithExtractor,
      ``VanishingCheck.Univariate.zeroTest_nonAdaptiveKnowledgeSoundness] do
    for ax in ← Lean.collectAxioms decl do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax} in {decl}"

end VanishingCheck.Univariate.ZeroTestTest
