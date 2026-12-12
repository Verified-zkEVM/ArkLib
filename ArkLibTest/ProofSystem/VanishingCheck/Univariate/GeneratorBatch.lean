/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
import ArkLib.ProofSystem.VanishingCheck.Univariate.GeneratorBatch
import ArkLib.ProofSystem.VanishingCheck.Univariate.ZeroTest
import ArkLib.Data.Polynomial.EvaluationDomain
import Mathlib.Algebra.Field.ZMod

/-!
# Generator batching with affine weights over `ZMod 13`

These checks batch three residuals of degree at most `4` over `ZMod 13` with the affine generator
`AffineSpaceGenerator F 2`. This generator sends the seed `σ = (σ₀, σ₁)` to the weights
`(1, σ₀, σ₁)`. It is not a power generator: its seed is a pair, and its weights are not the
powers of one element. The first residual is the polynomial of the input oracle, and its
evaluator makes one query. The other two are the polynomials of the statement, which the verifier
evaluates in the clear. `Residual.ofBatch` combines them. The checks then run generator batching
followed by the zero test of the batch on the domain `H = finiteDomain {2, 5, 9}`.

* **The honest family.** The oracle and both statement polynomials vanish on `H`. Every seed
  gives a batch that vanishes on `H`, and the composite accepts at every seed.
* **A false family.** The first statement polynomial is the constant `1`. The batch is the
  vanishing part plus the constant `σ₀`, and it vanishes on `H` exactly when `σ₀ = 0`. That is
  `13` seeds of `169`, which attains the error `1 / 13` of the affine generator
  (`CoreDefinitions.prob_dotProduct_affineSpaceGenerator_eq_zero_le`). At every other seed, the
  honest quotient of the batch leaves the remainder `σ₀`, and the zero test rejects at every
  point.

The examples instantiate completeness and round-by-round soundness of batching with the affine
generator, and round-by-round soundness of the zero test on the batch.
-/

namespace VanishingCheck.Univariate.GeneratorBatchTest

open scoped ENNReal
open CompPoly Interactive Interaction OracleComp OracleSpec FiniteDomainQuotient CoreDefinitions

/-- The test field `ZMod 13`. -/
abbrev F := ZMod 13

/-- `13` is prime, which gives `ZMod 13` its field structure. -/
instance : Fact (Nat.Prime 13) := ⟨by decide⟩

/-- The uniform sampler of `ZMod 13`, the one of `Fin 13`. -/
instance : SampleableType F := inferInstanceAs (SampleableType (Fin 13))

/-- The input oracles: one polynomial of degree at most `4`. -/
abbrev In : OracleBundle :=
  OracleBundle.of (CPolynomial.DegreeLT F 5) CPolynomial.DegreeLT.instOracleInterface

/-- The statement: two public polynomials of degree at most `4`. -/
abbrev Stmt := CPolynomial.DegreeLT F 5 × CPolynomial.DegreeLT F 5

/-- The polynomial of the input oracle, as a residual. The evaluator queries the oracle once. -/
def oracleResidual : Residual F Stmt In 4 where
  poly _ o := o
  evalAt _ z := (Residual.ofOracle (F := F) 4).evalAt () z
  eval_evalAt _ o z := (Residual.ofOracle (F := F) 4).eval_evalAt () o z

/-- The `j`-th polynomial of the statement, as a residual. The evaluator makes no query. -/
def publicResidual (j : Fin 2) : Residual F Stmt In 4 where
  poly s _ := ![s.1, s.2] j
  evalAt s z := pure ((![s.1, s.2] j).1.eval z)
  eval_evalAt _ _ _ := rfl

/-- The three residuals: the oracle, then the two statement polynomials. -/
def R : Fin 3 → Residual F Stmt In 4 := ![oracleResidual, publicResidual 0, publicResidual 1]

/-- The affine generator `(σ₀, σ₁) ↦ (1, σ₀, σ₁)`. -/
abbrev G : Generator (Fin 2 → F) (Fin 3) F := AffineSpaceGenerator F 2

/-- The batch of `R` with the weights of `G`. -/
abbrev B : Residual F (Stmt × (Fin 2 → F)) In 4 := Residual.ofBatch G R

/-- The domain `{2, 5, 9}`. -/
def H : Domain F := finiteDomain {2, 5, 9}

/-- `H` has `3 ≤ 4` points. -/
theorem cardH : H.points.card ≤ 4 := by decide

/-- Generator batching of `R` with `G`. -/
def batchStage :=
  generatorBatch G (fun i => (R i).poly) B (Residual.ofBatch_poly_toPoly G R)

/-- Generator batching of `R` with `G`, followed by the zero test of the batch on `H`. -/
def batchThenZeroTest (s : Stmt) := (batchStage s).bind (zeroTest B H)

/-- Five nodes for interpolation, the points of `H` first. -/
def nodes : EvaluationDomain F 5 := ⟨![2, 5, 9, 1, 3], by decide⟩

/-- The polynomial of degree at most `4` with the values `v` at `2, 5, 9, 1, 3`. -/
def poly (v : Fin 5 → F) : CPolynomial.DegreeLT F 5 :=
  EvaluationDomain.Computable.interpolateLT nodes v

/-- The oracle polynomial, which vanishes on `H`. -/
def oraclePoly : CPolynomial.DegreeLT F 5 := poly ![0, 0, 0, 4, 7]

/-- Two statement polynomials that vanish on `H`. -/
def goodStmt : Stmt := (poly ![0, 0, 0, 1, 1], poly ![0, 0, 0, 2, 5])

/-- A statement whose first polynomial is the constant `1`. -/
def badStmt : Stmt := (poly ![1, 1, 1, 1, 1], poly ![0, 0, 0, 2, 5])

/-- All `169` seeds `(σ₀, σ₁)`. -/
def seeds : List (Fin 2 → F) :=
  (List.finRange 13).flatMap fun a => (List.finRange 13).map fun b => ![(a.val : F), (b.val : F)]

/-! ### The batch -/

/-- The seeds at which the batch of the claim `(s, o)` vanishes on `H`. -/
def vanishingSeeds (s : Stmt) : List (Fin 2 → F) :=
  seeds.filter fun σ => decide (∀ x ∈ H.points, (B.poly (s, σ) oraclePoly).1.eval x = 0)

-- The batch of the honest family vanishes on `H` at all `169` seeds.
/-- info: 169 -/
#guard_msgs in
#eval (vanishingSeeds goodStmt).length

-- The batch of the false family vanishes on `H` at the `13` seeds with `σ₀ = 0`.
/-- info: true -/
#guard_msgs in
#eval (vanishingSeeds badStmt).length == 13 && (vanishingSeeds badStmt).all (· 0 == 0)

-- The evaluator of the batch makes no checks and returns the value of the batch. At `(1, 3)`
-- and the point `7`, the batch of the false family is `oraclePoly + 1 + 3 · s₂`.
/-- info: true -/
#guard_msgs in
#eval
  let q : Stmt × (Fin 2 → F) := (badStmt, ![1, 3])
  let (checks, v) := Choreo.VerifierComp.eval (c := .base In) oraclePoly (B.evalAt q 7)
  checks.isEmpty && v == (B.poly q oraclePoly).1.eval 7 &&
    v == oraclePoly.1.eval 7 + 1 + 3 * badStmt.2.1.eval 7

/-! ### Batching, then the zero test -/

/-- The handler of one challenge `C`, which answers `a`. -/
def challengeAnswer {C : Type} (a : C)
    (c : ChallengeNode oracleRoles (OracleProtocolSpec.challenge C OracleProtocolSpec.done)) :
    Id (challengeSpec oracleRoles (OracleProtocolSpec.challenge C OracleProtocolSpec.done) c) :=
  match c with
  | ⟨.inl _, _⟩ => pure a
  | ⟨.inr ⟨_, c⟩, _⟩ => nomatch c

/-- The handler of the zero test, which answers `ζ`. -/
def zetaChallenge (ζ : F) (c : ChallengeNode oracleRoles (zeroTestProtocolSpec F H 4)) :
    Id (challengeSpec oracleRoles (zeroTestProtocolSpec F H 4) c) :=
  match c with
  | ⟨.inl ⟨⟩, h⟩ => nomatch h
  | ⟨.inr ⟨_, .inl ⟨⟩⟩, _⟩ => pure ζ
  | ⟨.inr ⟨_, .inr ⟨_, n⟩⟩, _⟩ => n.elim

/-- The handler of batching followed by the zero test, which answers the seed `σ` and then the
point `ζ`. -/
def challenges (σ : Fin 2 → F) (ζ : F) :
    QueryImpl (challengeSpec oracleRoles
      (PFunctor.FreeM.append (OracleProtocolSpec.challenge (Fin 2 → F) OracleProtocolSpec.done)
        fun _ => zeroTestProtocolSpec F H 4)) Id where
  toFun := combineDraw oracleRoles (OracleProtocolSpec.challenge (Fin 2 →
    F) OracleProtocolSpec.done) _
    (challengeAnswer σ) fun _ => zetaChallenge ζ

/-- The public coins, which the honest prover never reads. -/
def coins : QueryImpl unifSpec Id where
  toFun n := pure ⟨0, Nat.zero_lt_succ n⟩

/-- Run the honest prover of batching followed by the zero test against its verifier. The run
uses the statement `s` and the oracle `oraclePoly`, with the seed `σ` and the point `ζ`. -/
def run (s : Stmt) (σ : Fin 2 → F) (ζ : F) :=
  simulateQ (coins + challenges σ ζ)
    ((Choreo.oracleReduction batchThenZeroTest).runOutcome s oraclePoly ())

-- On the honest family, the verifier accepts at every seed.
/-- info: true -/
#guard_msgs in
#eval seeds.all fun σ => (run goodStmt σ 7).2.2.isSome

-- On the false family, the verifier accepts at `ζ = 7` exactly at the `13` seeds with `σ₀ = 0`.
/-- info: true -/
#guard_msgs in
#eval
  let accepted := seeds.filter fun σ => (run badStmt σ 7).2.2.isSome
  accepted.length == 13 && accepted.all (· 0 == 0)

-- At the seed `(1, 3)` the remainder of the batch is the constant `1`, and the verifier rejects
-- at every point.
/-- info: true -/
#guard_msgs in
#eval (List.finRange 13).all fun i => (run badStmt ![1, 3] (i.val : F)).2.2.isNone

/-! ### The security theorems -/

example : Choreo.PerfectlyComplete batchStage
    {x | x.1 ∈ familyLanguage (fun i => (R i).poly) H.points} {x | x.1 ∈ B.language H.points} :=
  generatorBatch_perfectlyComplete G _ B _ H.points

example : (Choreo.oracleVerifier batchStage).rbrSoundness
    (familyLanguage (fun i => (R i).poly) H.points) (B.language H.points)
    ⟨Choreo.uniformDraw (OracleProtocolSpec.challenge (Fin 2 → F) OracleProtocolSpec.done)⟩
    (fun _ => 1 / Fintype.card F) :=
  generatorBatch_rbrSoundness G _ B _ H.points (prob_dotProduct_affineSpaceGenerator_eq_zero_le 2)

example : (Choreo.oracleVerifier (zeroTest B H)).rbrSoundness (B.language H.points) Set.univ
    ⟨Choreo.uniformDraw (zeroTestProtocolSpec F H 4)⟩ (fun _ =>
      ((4 : ℕ) : ℝ≥0∞) / Fintype.card F) :=
  zeroTest_rbrSoundness B H cardH

-- The security theorems of batching rest on the standard axioms only. The check accepts any
-- subset of them.
run_cmd do
  for decl in [``VanishingCheck.Univariate.generatorBatch_perfectlyComplete,
      ``VanishingCheck.Univariate.generatorBatch_rbrSoundness,
      ``VanishingCheck.Univariate.generatorBatch_rbrSoundness_of_isZeroEvading,
      ``VanishingCheck.Univariate.generatorBatch_rbrKnowledgeSoundness,
      ``VanishingCheck.Univariate.powerBatch_rbrSoundness] do
    for ax in ← Lean.collectAxioms decl do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax} in {decl}"

end VanishingCheck.Univariate.GeneratorBatchTest
