/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
import ArkLib.ProofSystem.Plonk.Protocol
import Mathlib.Algebra.Field.ZMod
import VCVio.OracleComp.RunIO

/-!
# Compiled checks of PLONK as a protocol block

This executable compiles and runs the PLONK block `Plonk.plonk` over `ZMod 17` and `ZMod 13`. The
honest prover runs against the oracle verifier, and the sampler `Choreo.uniformDraw` draws every
challenge. Fixed runs answer the sampler's calls to the uniform-selection oracle from a list of
numbers, and random runs answer them with `IO.rand` through `OracleComp.runIO`.

The fixtures are those of `ArkLibTest/ProofSystem/Plonk/Protocol.lean`, whose module docstring
derives every expected value by hand.

* **The circuit `x₀ + x₀ = x₁` over `ZMod 17`**, with the public input `x₀ = 1` and the witness
  `x₁ = 2`. At `(β, γ, α, ζ) = (1, 4, 3, 5)` the honest accumulator is `Z = X`, the quotient is
  `10X`, and the verifier accepts.
* **The sign fixture of design record D20, section 3.5, over `ZMod 13`.** At
  `(β, γ, α, ζ) = (1, 4, 1, 2)` the honest quotient is `t = 2X² + 7X - 1`, the batch is `11` at
  `2`, and the verifier accepts. The legacy sign of the permutation residual gives the batch `9`.
  The verifier rejects the same messages when the transcript carries `α = 2`.
* **Random runs over `ZMod 17`.** Each run draws its challenges at random, from a fixed seed of
  `IO.rand`, which makes the runs the same on every machine. The honest accumulator is correct
  when the copy denominator has no root on `H = {1, -1}`, and then the verifier must accept. A run
  that draws a root of the denominator is counted and not checked. The check fails if no run is
  checked.

## Main definitions

* `PlonkRuntime.fixedRun`: run the honest prover of a PLONK index against its verifier, with the
  challenges drawn from a list of numbers.
* `PlonkRuntime.randomRun`: the same run with random challenges, in `IO`.
* `PlonkRuntime.runChecks`: the compiled checks.
-/

namespace PlonkRuntime

open CompPoly Interactive Interaction OracleComp OracleSpec Plonk

/-- Answer each call to the uniform-selection oracle with the next number of the list, reduced
into range, and with `0` once the list is empty. -/
def listCoins : QueryImpl unifSpec (StateM (List ℕ)) where
  toFun n := do
    match ← get with
    | [] => pure ⟨0, Nat.succ_pos n⟩
    | c :: rest => do
      set rest
      pure ⟨c % (n + 1), Nat.mod_lt _ (Nat.succ_pos n)⟩

/-- The honest run of `plonk ix` on the public input `x` and the wires `a`, as a computation over
the uniform-selection oracle. The sampler `Choreo.uniformDraw (plonkProtocolSpec ix)` draws the
challenges. -/
def honestRun {F : Type} [Field F] [DecidableEq F] [SampleableType F] (ix : Index F)
    (x : Fin ix.ℓ → F) (a : Wires ix) :=
  simulateQ (QueryImpl.id' unifSpec + QueryImpl.mk (Choreo.uniformDraw (plonkProtocolSpec ix)))
    ((Choreo.oracleReduction (plonk ix)).runOutcome x () a)

/-- Run `honestRun ix x a` with the challenges drawn from the numbers `coins`. -/
def fixedRun {F : Type} [Field F] [DecidableEq F] [SampleableType F] (ix : Index F)
    (x : Fin ix.ℓ → F) (a : Wires ix) (coins : List ℕ) :=
  (simulateQ listCoins (honestRun ix x a)).run' coins

/-- Run `honestRun ix x a` with random challenges. -/
def randomRun {F : Type} [Field F] [DecidableEq F] [SampleableType F] (ix : Index F)
    (x : Fin ix.ℓ → F) (a : Wires ix) :=
  OracleComp.runIO (honestRun ix x a)

/-! ### The circuit over `ZMod 17` -/

/-- The field `ZMod 17` of the circuit. -/
abbrev F := ZMod 17

/-- `17` is prime, which gives `ZMod 17` its field structure. -/
instance : Fact (Nat.Prime 17) := ⟨by decide⟩

/-- The uniform sampler of `ZMod 17`, the one of `Fin 17`. -/
instance : SampleableType F := inferInstanceAs (SampleableType (Fin 17))

/-- `16 = -1` is a primitive square root of unity in `ZMod 17`. -/
theorem primitive : IsPrimitiveRoot (16 : F) (1 + 1) := by
  apply (IsPrimitiveRoot.iff (by decide)).mpr
  constructor
  · decide
  · intro l hl hlt
    have h : l = 1 := by omega
    subst l
    decide

/-- The coset multipliers `1, 2, 3` over `{1, -1}`. -/
def labels : CosetLabels (EvaluationDomain.primitiveRoot (16 : F) primitive) where
  k₁ := 2
  k₂ := 3
  k₁_ne_zero := by decide
  k₂_ne_zero := by decide
  disjoint_left_right := Set.disjoint_range_iff.mpr (by decide)
  disjoint_left_output := Set.disjoint_range_iff.mpr (by decide)
  disjoint_right_output := Set.disjoint_range_iff.mpr (by decide)

/-- The index of the circuit `x₀ + x₀ = x₁` with one public input. -/
def ix : Index F where
  m := 2
  n := 1
  ℓ := 1
  cs := ![Gate.add 0 0 1]
  hℓ := by decide
  ω := 16
  hω := primitive
  labels := labels
  two_le := le_refl 2

/-- The public input `x₀ = 1`. -/
def x : Fin 1 → F := fun _ => 1

/-- The honest wires of the assignment `x₀ = 1`, `x₁ = 2`. -/
def wires : Wires ix := Plonk.Assembly.honestWires ix.domain ix.cs ix.hℓ x fun _ => 2

/-- Whether the copy denominator at the challenges `(β, γ)` has no root on `H = {1, -1}`. -/
def denominatorNonzero (βγ : F × F) : Bool :=
  [(1 : F), 16].all fun h =>
    (Plonk.GrandProduct.denominator ix.ω ix.hω ix.prepared ix.labels wires βγ.1 βγ.2).eval h != 0

/-! ### The sign fixture over `ZMod 13` -/

/-- The field `ZMod 13` of the sign fixture. -/
abbrev K := ZMod 13

/-- `13` is prime, which gives `ZMod 13` its field structure. -/
instance : Fact (Nat.Prime 13) := ⟨by decide⟩

/-- The uniform sampler of `ZMod 13`, the one of `Fin 13`. -/
instance : SampleableType K := inferInstanceAs (SampleableType (Fin 13))

/-- `12 = -1` is a primitive square root of unity in `ZMod 13`. -/
theorem primitiveK : IsPrimitiveRoot (12 : K) (0 + 2) := by
  apply (IsPrimitiveRoot.iff (by decide)).mpr
  constructor
  · decide
  · intro l hl hlt
    have h : l = 1 := by omega
    subst l
    decide

/-- The coset multipliers `1, 2, 3` over `{1, -1}` in `ZMod 13`. -/
def labelsK : CosetLabels (EvaluationDomain.primitiveRoot (12 : K) primitiveK) where
  k₁ := 2
  k₂ := 3
  k₁_ne_zero := by decide
  k₂_ne_zero := by decide
  disjoint_left_right := Set.disjoint_range_iff.mpr (by decide)
  disjoint_left_output := Set.disjoint_range_iff.mpr (by decide)
  disjoint_right_output := Set.disjoint_range_iff.mpr (by decide)

/-- The index of the sign fixture: two rows with zero selectors, whose left and right wires are
shared across the rows and whose output wires are distinct. -/
def signIndex : Index K where
  m := 4
  n := 2
  ℓ := 0
  cs := ![{ qL := 0, qR := 0, qO := 0, qM := 0, qC := 0, a := 0, b := 1, c := 2 },
    { qL := 0, qR := 0, qO := 0, qM := 0, qC := 0, a := 0, b := 1, c := 3 }]
  hℓ := by decide
  ω := 12
  hω := primitiveK
  labels := labelsK
  two_le := le_refl 2

/-- The zero wires. -/
def zeroWires : Wires signIndex := fun _ => 0

/-! ### The checks -/

/-- Run a named check, failing with an error if it returns `false`. -/
def check (label : String) (ok : Unit → Bool) : IO Unit := do
  unless ok () do throw (IO.userError s!"PLONK runtime check failed: {label}")
  IO.println s!"ok: {label}"

/-- The compiled checks of the PLONK block. -/
def runChecks : IO Unit := do
  check "an honest run over ZMod 17 accepts with Z = X and the quotient 10X" fun _ =>
    let run := fixedRun ix x wires [1, 4, 3, 5]
    let tr := run.1
    let βγ : F × F := tr.2.1
    let α : F := tr.2.2.2.1
    let ζ : F := tr.2.2.2.2.2.1
    run.2.2.isSome && βγ == (1, 4) && α == 3 && ζ == 5 &&
      (List.finRange 3).map (fun c => (tr.1 c).val.val) == [#[1], #[1], #[10, 8]] &&
      tr.2.2.1.val.val == #[0, 1] && tr.2.2.2.2.1.val.val == #[0, 10]
  let sign := fixedRun signIndex Fin.elim0 zeroWires [1, 4, 1, 2]
  let Z : CPolynomial.DegreeLT K signIndex.N := sign.1.2.2.1
  let t := sign.1.2.2.2.2.1
  check "the sign fixture accepts with Z(-1) = 5 and the quotient 2X² + 7X - 1" fun _ =>
    sign.2.2.isSome && Z.val.eval (-1) == 5 && t.val.val == #[12, 7, 2]
  check "the sign fixture batch is 11 at 2, and the legacy sign gives 9" fun _ =>
    let a : Fin 3 → K := fun _ => 0
    let perm := permValue signIndex 1 4 2 a (Z.val.eval 2) (Z.val.eval (12 * 2))
    let bnd := boundaryValue signIndex 2 (Z.val.eval 2)
    ((plonkBatch signIndex).poly ((Fin.elim0, (1, 4)), 1) (((), zeroWires), Z)).val.eval 2 == 11 &&
      t.val.eval 2 * (2 ^ 2 - 1) == 11 && gateValue signIndex Fin.elim0 2 a - perm + bnd == 9
  check "the verifier rejects the honest messages of the sign fixture under α = 2" fun _ =>
    let verdict (α : K) := (Choreo.oracleVerifier (plonk signIndex)).decisionOn (Fin.elim0, ())
      (plonkTranscript signIndex zeroWires (1, 4) Z α t 2)
    (verdict 1).isSome && (verdict 2).isNone
  IO.setRandSeed 1789
  let mut checked := 0
  for _ in List.range 40 do
    let run ← randomRun ix x wires
    let βγ : F × F := run.1.2.1
    let α : F := run.1.2.2.2.1
    let ζ : F := run.1.2.2.2.2.2.1
    if denominatorNonzero βγ then
      unless run.2.2.isSome do
        throw (IO.userError s!"PLONK runtime check failed: a random run rejects at \
          (β, γ, α, ζ) = ({βγ.1.val}, {βγ.2.val}, {α.val}, {ζ.val})")
      checked := checked + 1
  check s!"random honest runs accept ({checked} of 40 had no root of the denominator on H)"
    fun _ => checked > 0

end PlonkRuntime

/-- Run every compiled PLONK check. -/
def main : IO Unit :=
  PlonkRuntime.runChecks
