/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Julian Sutherland
-/

import ArkLib.ProofSystem.Whir.Spec.Interaction.Completeness
import ArkLib.ProofSystem.Whir.Spec.Interaction.Soundness
import Mathlib.Algebra.Field.ZMod
import VCVio.OracleComp.RunIO

/-!
# WHIR: the computable scripts run over `ZMod 17`

The fixture has two variables. The witness is `f̂ = 1 + 2 X₀ + 3 X₁ + 4 X₀ X₁`, the weight is
`ŵ = Z · eq((3, 5), X)` with `eq(z, X) = ∏ᵢ (zᵢ Xᵢ + (1 - zᵢ) (1 - Xᵢ))`, and the target is
`f̂(3, 5) = 1 + 6 + 15 + 60 = 82 = 14`. The domain is the eight-point coset `3 · ⟨2⟩`, with the
points `3, 6, 12, 7, 14, 11, 5, 10`. All values are in `ZMod 17`.

1. The degree bounds of the fixture hold, so `mk?` returns the carriers.
2. `compose`: `ŵ(f̂(X), X)` at `(2, 7)` is `f̂(2, 7) · eq((3, 5), (2, 7))`. Here
   `f̂(2, 7) = 82 = 14` and `eq((3, 5), (2, 7)) = (6 + 2) · (35 + 24) = 472 = 13`, and
   `14 · 13 = 182 = 12`.
3. `roundMessageC` in round `0`: the round polynomial is
   `h(X) = (5 X - 2) · (-4 · (1 + 2 X) + 5 · (4 + 6 X)) = (5 X - 2) · (16 + 22 X)`. Then
   `h(0) + h(1) = -32 + 114 = 82 = 14`, the target, and `h(4) = 18 · 104 = 2`.
4. `fold` and `fixPrefix` at `α = 4`: `f̂(4, X₁) = 9 + 2 X₁` and the weight is `Z · eq(5, X₁)`,
   since `eq(3, 4) = 18 = 1`. The weighted sum is `9 · (-4) + 11 · 5 = 19 = 2 = h(4)`.
5. `encode`: the word of `f̂(z, z²)` on the coset is `6, 16, 8, 4, 16, 15, 8, 3`. At `z = 6`,
   `z² = 2` and `f̂(6, 2) = 1 + 12 + 6 + 48 = 67 = 16`, so `evalPow 6 = 16`.
6. `cNextStatement` with `z₀ = 6`, `y₀ = 16`, the shift queries `1` and `5` and `γ = 3`: the new
   statement keeps the weight constraint, because `∑_b f̂(b) · eq(z, b) = f̂(z)`.
7. `cFinalCheck` holds on the honest word, and fails when a queried value is changed.
8. `whir` with one WHIR round, one sumcheck round in each iteration and two queries: the verifier
   accepts the honest prover on the target `14`, and rejects on the target `13`, because the
   first sumcheck check `h(0) + h(1) = 13` fails. The challenges are drawn uniformly in `IO`.
   Both answers hold for every challenge.

The last two commands check that `whir_rbrSoundness` and `whir_completeness` depend on no axiom
other than `propext`, `Classical.choice` and `Quot.sound`.
-/

namespace Whir.Spec.ComputableTest

open Domain CPoly
open Interactive Interactive.Choreo Interaction OracleComp
open Sumcheck.Impl.Representation (evaluate)

private instance : Fact (Nat.Prime 17) := ⟨by decide⟩

/-- The field of the fixture. -/
private abbrev K := ZMod 17

/-- The generator `2` of the subgroup of order `8`. -/
private def root : Kˣ := ⟨2, 9, by decide, by decide⟩

/-- The coset `3 · ⟨2⟩`. -/
private def domain : SmoothCosetFftDomain 3 K where
  subgroupDomain :=
    { toFun := fun i ↦ root ^ i.toAdd.val
      map_one' := by decide
      map_mul' := by decide }
  subgroupDomain_inj := by decide
  cosetGenerator := ⟨3, 6, by decide, by decide⟩

/-- The witness `f̂ = 1 + 2 X₀ + 3 X₁ + 4 X₀ X₁`. -/
private def fPoly : CMvPolynomial 2 K :=
  CMvPolynomial.C 1 + CMvPolynomial.C 2 * CMvPolynomial.X 0 +
    CMvPolynomial.C 3 * CMvPolynomial.X 1 +
    CMvPolynomial.C 4 * CMvPolynomial.X 0 * CMvPolynomial.X 1

/-- The weight `ŵ = Z · eq((3, 5), X)`. -/
private def wPoly : CMvPolynomial 3 K :=
  cNextWeight (m := 2) (t := 0) 0 1 (fun _ ↦ ![3, 5])

/-- The fixture, when the degree bounds hold. -/
private def fixture : Option (CMultilinear K 2 × CWeightPolynomial K 2 1 1) := do
  let f ← CMultilinear.mk? fPoly
  let w ← CWeightPolynomial.mk? wPoly
  pure (f, w)

/-- The values of a list as natural numbers. -/
private def vals (l : List K) : List ℕ := l.map ZMod.val

/-- info: true -/
#guard_msgs in
#eval fixture.isSome

/-- info: some [12, 12] -/
#guard_msgs in
#eval fixture.map fun (f, w) ↦
  vals [(f.compose w).val.eval ![2, 7],
    fPoly.eval ![2, 7] * (CMvPolynomial.eqPolynomial ![3, 5]).eval ![2, 7]]

/-- info: some [14, 2] -/
#guard_msgs in
#eval fixture.map fun (f, w) ↦
  let h := roundMessageC (num_vars := 2) (k := 1) (0 : Fin 1) Fin.elim0 f w
  vals [evaluate K 2 h 0 + evaluate K 2 h 1, evaluate K 2 h 4]

/-- info: some [2] -/
#guard_msgs in
#eval fixture.map fun (f, w) ↦
  vals [cWeightSum (f.fixPrefix 1 ![4]).val (w.fold ![4]).val]

/-- info: some ([6, 16, 8, 4, 16, 15, 8, 3], 16) -/
#guard_msgs in
#eval fixture.map fun (f, _) ↦
  (vals (List.ofFn (f.encode domain)), (f.evalPow 6).val)

/-- info: some true -/
#guard_msgs in
#eval fixture.map fun (f, w) ↦
  let s := cNextStatement domain w 14 6 (f.evalPow 6) ![1, 5] 3
    (fun j ↦ f.encode domain (![1, 5] j))
  decide (cWeightSum f.val s.weightPolynomial.val = s.target)

/-- info: some (true, false) -/
#guard_msgs in
#eval fixture.map fun (f, w) ↦
  (decide (cFinalCheck domain w 14 f ![1, 5] fun ℓ ↦ f.encode domain (![1, 5] ℓ)),
    decide (cFinalCheck domain w 14 f ![1, 5] fun ℓ ↦ f.encode domain (![1, 5] ℓ) + 1))

/-! ### The whole protocol -/

/-- One WHIR round, one sumcheck round in each iteration and two queries. -/
private def params : FoldingParams 2 where
  num_whir_rounds := 1
  num_sumcheck_rounds := fun _ ↦ 1
  sum_num_sumcheck_rounds_le := by decide
  num_queries := fun _ ↦ 2

/-- The domains of the iterations, as subdomains of the coset. -/
private def domains : Domains K params := Domains.ofSubdomains params domain (by decide)

/-- The protocol specification of the run. -/
private abbrev spec : OracleProtocolSpec := whirProtocolSpec 1 1 params domains

/-- The run of the honest prover against the verifier on the target `σ`. -/
private def whirOutcome (f : CMultilinear K 2) (w : CWeightPolynomial K 2 1 1) (σ : K) :=
  simulateQ (QueryImpl.id' unifSpec + QueryImpl.mk (uniformDraw spec))
    ((Choreo.oracleReduction (whir (degZ := 1) (degX := 1) params domains)).runOutcome
      (⟨σ, w⟩, Fin.elim0) (f.encode domain) f)

/-- Whether the verifier accepts the honest prover on the target `σ`. -/
private def whirAccepts (σ : K) : IO Bool := do
  match fixture with
  | none => pure false
  | some (f, w) =>
    let outcome ← OracleComp.runIO (whirOutcome f w σ)
    pure outcome.2.2.isSome

/-- info: (true, false) -/
#guard_msgs in
#eval do return (← whirAccepts 14, ← whirAccepts 13)

/-! ### Axioms -/

/--
info: 'Whir.Spec.whir_rbrSoundness' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Whir.Spec.whir_rbrSoundness

/--
info: 'Whir.Spec.whir_completeness' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Whir.Spec.whir_completeness

end Whir.Spec.ComputableTest
