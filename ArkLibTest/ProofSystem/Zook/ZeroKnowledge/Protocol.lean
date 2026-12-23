/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Julian Sutherland
-/

import ArkLibTest.ProofSystem.Zook.Interaction.Protocol

/-!
# ZOOK: the honest execution and the simulator run over `ZMod 7`

These checks run `zookExecution`, the honest execution of ZOOK [CFW26] that the zero-knowledge
theorem is stated for, and its simulator `zookSimulator`. The fixture is that of
`ArkLibTest/ProofSystem/Zook/Interaction/Protocol.lean`: one stage and the base case over `ZMod 7`,
the message `msg₀` and its word `word₀`. The coins are counted from a seed `s`: the draw number
`i` from `Fin (n + 1)` answers `i % (n + 1)`. The first two draws are `ε = s` and `γ = s + 1`.

## The sumcheck part of the honest view

The mask of the input is `σ = ((1, 2), (3, 4))` and `m = (2)`. The mask polynomial is
`U(X) = 2 ((X + 3) + (2 X + 4) X) = 6 + 3 X + 4 X²`, and its sum over the hypercube is
`μ̃ = U(0) + U(1) = 6 + 6 = 5`. The form `(1, 2 | 3, 4)` and the message `(1, 3 | 4, 1)` fold to
`(1 + X, 3 + X)` and `(1 + 2 X, 4 + 4 X)`, whose product is `6 + 5 X + 6 X²`. Its values at `0`
and `1` are `6` and `3`, and their sum is the claim `2`. The honest first message is therefore
`ĥ(X) = (6 + 3 X + 4 X²) + ε (6 + 5 X + 6 X²)`. For the seed `3`, `ε = 3` and `γ = 4`, and
`ĥ(X) = 3 + 4 X + X²`, with `ĥ(0) + ĥ(1) = 3 + 1 = 4 = μ̃ + 2 ε`.

The execution draws `26` coins: `ε` and `γ`, the out-of-domain pad, the `4 + 2` entries of the
mask and the seeds of the second encoding, the `3` challenges of the code switch, the `6 + 6`
entries of the mask of the base case, and its `2` challenges. These are the `19` private coins of
the honest prover of the script `zook` and the `7` challenges of its verifier.

## Two checks of the verifier on a view

`checks` evaluates two checks of the verifier on a view. The first round polynomial has the sum
`μ̃ + μ ε`. The answer `(f*, r*)` of the base case encodes to `g + y' γ` at the spot-check
position, where `y'` is the word of the second code and `g` the mask word.

1. On the true claim `2`, the honest view and the simulated view pass both checks, for the seeds
   `0` to `6`.
2. On the false claim `3`, the simulated view passes both checks: the simulator reads the claim
   and no witness. The honest view fails the sum check, because `ĥ(0) + ĥ(1) = 5 + 2 ε`, unless
   `ε = 0`, which is the seed `0`. The two views differ on a false claim, and
   `zookExecution_hvzk` is stated for true claims.

The simulators of the encodings and of the out-of-domain zero-evader are parameters of
`zookSimulator`. Here they answer uniformly. The two checks hold for every answer of these
simulators: the simulator of the base case computes the mask word from the answer that it is
given.

## References

* [Chiesa, A., Fenzi, G., and Weissenberg, G., *Zero-Knowledge IOPPs for Constrained
    Interleaved Codes*][CFW26]
-/

namespace Whir.Zook.ZeroKnowledgeTest

open OracleComp Whir.Zook.ProtocolTest

/-- The honest execution of ZOOK with one stage on the fixture. -/
def execution :=
  zookExecution (R := F) (M := F) (St₀ := Unit) (Ch := Ch) (dₘ := 1) (d := 1) (w := 1)
    (ι := fun _ ↦ Fin 7) (Dood := fun _ ↦ F) (Dze := fun _ ↦ F) (K := dimK) (ℓ := dimℓ)
    (a := dimA) (r := fun _ ↦ 1) (rood := fun _ ↦ 1) (tood := fun _ ↦ 1) (t := fun _ ↦ 1)
    1 m (fun i ↦ rs (dimℓ i) (dimA i) 1) dim_eq zeood ze S₀

/-- A distinguisher that makes no query. -/
def noDistinguisher : UniformQuery Unit Unit Unit 0 Unit Unit where
  init _ := pure ()
  decide _ _ _ := pure ()

/-- The simulator of ZOOK with one stage on the fixture. The simulators of the encodings and of
the out-of-domain zero-evader answer uniformly. -/
def simulator :=
  zookSimulator (R := F) (M := F) (St₀ := Unit) (Ch := Ch) (dₘ := 1) (d := 1) (w := 1)
    (ι := fun _ ↦ Fin 7) (Dood := fun _ ↦ F) (Dze := fun _ ↦ F) (K := dimK) (ℓ := dimℓ)
    (a := dimA) (r := fun _ ↦ 1) (rood := fun _ ↦ 1) (tood := fun _ ↦ 1) (t := fun _ ↦ 1)
    1 m (fun i ↦ rs (dimℓ i) (dimA i) 1) dim_eq zeood ze S₀
    (fun _ _ ↦ $ᵗ (Fin 1 → Fin 1 → F)) (fun _ ↦ $ᵗ (F × (Fin 1 → F))) noDistinguisher

/-- The mask `((1, 2), (3, 4))` and the seeds `(5, 6)` of the input randomness `rand₀`. -/
def maskSeed₀ : Mask F (dimK 0) 1 3 × Rows F (dimK 0) 1 := maskSeed F (dimK 0) 1 3 1 rand₀

/-- info: ([[1, 2], [3, 4]], [[5], [6]]) -/
#guard_msgs in
#eval (List.ofFn fun i ↦ List.ofFn (maskSeed₀.1 i),
  [List.ofFn (maskSeed₀.2 ![0]), List.ofFn (maskSeed₀.2 ![1])])

/-- The verifier's view of one stage and the base case on the fixture: the view of the sumcheck
and of the code switch, the spot-check position with the symbol of the second word there, and the
view of the base case. -/
abbrev View : Type :=
  CompView
    (CompView (SumcheckView F Ch (dimK 0) 1) (Fin 7) (BHypercube (dimK 0) → Fin 1 → F)
      (SwitchView F F F 1) 1)
    (Fin 7) (BHypercube (dimK 1) → Fin 1 → F)
    (BaseView F F (BHypercube (dimK 1) → Fin 1 → F) Ch
      (2 ^ dimK 1 * dimℓ 1 + 2 ^ dimK 1 * dimA 1) (2 ^ dimK 1 * (p 1 3 + 1)) 1) 1

/-- The sumcheck part of a view: `μ̃`, `ε`, `γ` and the coefficients of the round polynomial. -/
def sumcheckData (v : View) : F × F × F × List F :=
  let sc := v.1.1
  let γs : Fin 1 → Ch := sc.2.2.1
  let hs : Fin 1 → UniPoly F 3 := sc.2.2.2
  (sc.1, (sc.2.1 : F), (γs 0 : F), List.ofFn (hs 0))

/-- Two checks of the verifier on a view, for the claim `μ`: the first round polynomial has the
sum `μ̃ + μ ε`, and the answer of the base case passes the spot check. -/
def checks (μ : F) (v : View) : Bool × Bool :=
  let sc := v.1.1
  let hs : Fin 1 → UniPoly F 3 := sc.2.2.2
  let base := v.2.2
  (decide ((hs 0).eval (0 : F) + (hs 0).eval (1 : F) = sc.1 + μ * (sc.2.1 : F)),
    decide (∀ i b c,
      Enc_C_flatₗ (k := dimK 1) (rs (dimℓ 1) (dimA 1) 1) base.2.2.2 (v.2.1.1 i) b c =
        base.2.1 i b c + v.2.1.2 i b c * (base.1 : F)))

/-- The view of the honest execution on the claim `μ`, with the coins counted from `s`, and the
number of coins drawn. -/
def honestRun (μ : F) (s : ℕ) : View × ℕ :=
  let out := (simulateQ countingCoins
    (execution.extView noDistinguisher (μ, ()) word₀ (msg₀, maskSeed₀))).run s
  (out.1.1, out.2 - s)

/-- The view of the simulator on the claim `μ` with oracle access to the input word, with the
coins counted from `s`. -/
def simulatedRun (μ : F) (s : ℕ) : View :=
  let out := (simulateQ countingCoins
    (simulator.simView (V := View) (tailSel (q := fun _ ↦ 1) (bs := fun _ ↦ 0)
      (bb := fun _ ↦ 1) (fun _ ↦ Fin.elim0) (fun _ ↦ id) 1 0) (μ, ()) word₀)).run s
  out.1.1

/-- info: ((5, 3, 4, [3, 4, 1]), 26) -/
#guard_msgs in
#eval (sumcheckData (honestRun 2 3).1, (honestRun 2 3).2)

/-- info: [(5, 0, 1, [6, 3, 4]), (5, 1, 2, [5, 1, 3])] -/
#guard_msgs in
#eval [0, 1].map fun s ↦ sumcheckData (honestRun 2 s).1

/-- info: (true, true) -/
#guard_msgs in
#eval ((List.range 7).all fun s ↦ checks 2 (honestRun 2 s).1 == (true, true),
  (List.range 7).all fun s ↦ checks 2 (simulatedRun 2 s) == (true, true))

/-- info: ([(true, true), (false, true), (false, true), (false, true)], true) -/
#guard_msgs in
#eval ((List.range 4).map fun s ↦ checks 3 (honestRun 3 s).1,
  (List.range 7).all fun s ↦ checks 3 (simulatedRun 3 s) == (true, true))

end Whir.Zook.ZeroKnowledgeTest
