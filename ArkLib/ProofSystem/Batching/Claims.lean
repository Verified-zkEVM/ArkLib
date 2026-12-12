/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import ArkLib.ProofSystem.Batching.Generator
public import ArkLib.Interactive.Choreo.Completeness
public import ArkLib.Interactive.Choreo.Notation

/-!
# Combining claims with the weights of a generator

A verifier often holds several claims about the same oracle data and wants to check only one. Claim
`i` is a *target* `tᵢ`, the claimed value, and a public statement `xᵢ`. It holds when
`tᵢ = value i xᵢ o`, where `value i` computes the true value from the statement and the oracle data
`o`. The verifier draws a seed `σ`, takes the weights `a = G σ` of a generator `G`
(`CoreDefinitions.Generator`), and outputs the combined claim `a ⬝ᵥ t = a ⬝ᵥ (value i xᵢ o)ᵢ`.
The output keeps the weights and the statements, so that the next protocol knows which combination
it checks, and it keeps the oracles.

```
-- Batching.combineClaims G
protocol
  input c, oracles o
  verifier sends challenge σ : S
  output (G σ ⬝ᵥ (fun i => (c i).1), G σ, fun i => (c i).2), oracles o
```

If some claim is false, the error vector `e = t - (value i xᵢ o)ᵢ` is nonzero, and the combined
claim holds exactly when `G σ ⬝ᵥ e = 0`. The step is therefore a generator batch
(`Batching.IsGeneratorBatch`), and its round-by-round error at the seed is the probability that
the weights of a uniform seed are orthogonal to a fixed nonzero vector
(`Batching.IsGeneratorBatch.rbrSoundness`). The existing generators give the usual batching rules:

* the powers `(1, σ, …, σ^(m-1))` of one field element (`CoreDefinitions.powerBatchGenerator`),
  with error `(m - 1) / |F|`. This is the combination of `m` claims at one point with one
  challenge;
* the affine weights `(1, r₁, …, r_m)` (`CoreDefinitions.AffineSpaceGenerator`), with error
  `1 / |F|`;
* independent weights `ρ ↦ ρ` (`CoreDefinitions.independentGenerator`), with error `1 / |F|`.

When the claims are Sum-check claims about several summands on one grid, the combined claim is a
Sum-check claim about their linear combination (`Sumcheck.Summand.combinedLanguage_gridSum`), and
`Sumcheck.Summand.batchedSumcheck` runs Sum-check on it.

## Main definitions

* `Batching.combineClaimsProtocolSpec S`: the protocol spec of the step, one challenge `σ : S`.
* `Batching.claimsLanguage value`: the families of claims in which every claim holds.
* `Batching.combinedLanguage value`: the combined claims that hold, with the weights in the public
  statement.
* `Batching.combineClaims G`: the one-challenge script that combines the claims with the weights
  `G σ`.

## Main statements

* `Batching.eval_combineClaims`: at the seed `σ`, the verifier makes no check and outputs the
  combined target, the weights `G σ`, the statements and the oracle data.
* `Batching.combineClaims_perfectlyComplete`: true claims give a true combined claim at every
  seed, over any commutative semiring.
* `Batching.isGeneratorBatch_combineClaims`: over a commutative ring, the step is a generator batch
  for `G`, with error vector the targets minus the true values.
* `Batching.combineClaims_rbrSoundness`: the step is round-by-round sound with error `ε` at the
  seed, when the weights of a uniform seed are orthogonal to each fixed nonzero vector with
  probability at most `ε`.
* `Batching.combineClaims_rbrSoundness_of_isZeroEvading`: the same with the zero-evasion error of
  a zero-evading generator over a field.

## Implementation notes

* **Shared oracles.** All claims read the same oracle data `o : B.Data`. A family of claims about
  separate oracles uses an indexed bundle (`OracleBundle.indexed`), and `value i` reads its own
  component.
* **The weights stay in the statement.** The output statement is `(target, G σ, statements)`, not
  `(target, σ, statements)`, so that the next stage reads the weights without the generator.
  `Sumcheck.Summand.sumOf` reads them this way.
* **The prover's state.** The step passes the prover's private state, of any type `W`, through
  unchanged. It defaults to `Unit`.
-/

@[expose] public section

namespace Batching

open scoped ENNReal ProbabilityTheory Interactive.Choreo.ProtocolNotation
open Interactive Interactive.Choreo Interaction OracleComp CoreDefinitions ProbabilityTheory

/-- **The protocol spec of `combineClaims`**: the verifier sends one challenge, the seed
`σ : S`. The prover sends nothing. -/
abbrev combineClaimsProtocolSpec (S : Type) : OracleProtocolSpec :=
  OracleProtocolSpec.challenge S OracleProtocolSpec.done

variable {S ℓ F : Type} {Stmt : ℓ → Type} {B : OracleBundle}

/-! ### The languages -/

section Languages

variable (value : (i : ℓ) → Stmt i → B.Data → F)

/-- **The families of true claims.** A family assigns to each index `i` a claim `c i`, a target
`(c i).1` and a public statement `(c i).2`. With the oracle data `o`, the family is true when every
target is the true value: `(c i).1 = value i (c i).2 o` for every `i`. -/
def claimsLanguage : Set (((i : ℓ) → F × Stmt i) × B.Data) :=
  {q | ∀ i, (q.1 i).1 = value i (q.1 i).2 q.2}

/-- A family of claims `(c, o)` is true exactly when `(c i).1 = value i (c i).2 o` for every
`i`. -/
theorem mem_claimsLanguage (c : (i : ℓ) → F × Stmt i) (o : B.Data) :
    (c, o) ∈ claimsLanguage value ↔ ∀ i, (c i).1 = value i (c i).2 o :=
  Iff.rfl

variable [Fintype ℓ] [CommSemiring F]

/-- **The true combined claims.** A combined claim is a target `t`, weights `a : ℓ → F` and one
statement `x i` for each index. With the oracle data `o`, it is true when `t` is the combination
`a ⬝ᵥ (value i (x i) o)ᵢ` of the true values. The weights are part of the public statement, so
the claim names the linear combination it asserts. -/
def combinedLanguage : Set ((F × (ℓ → F) × ((i : ℓ) → Stmt i)) × B.Data) :=
  {q | q.1.1 = q.1.2.1 ⬝ᵥ fun i => value i (q.1.2.2 i) q.2}

/-- A combined claim `((t, a, x), o)` is true exactly when `t = a ⬝ᵥ (value i (x i) o)ᵢ`. -/
theorem mem_combinedLanguage (t : F) (a : ℓ → F) (x : (i : ℓ) → Stmt i) (o : B.Data) :
    ((t, a, x), o) ∈ combinedLanguage value ↔ t = a ⬝ᵥ fun i => value i (x i) o :=
  Iff.rfl

end Languages

/-! ### The step -/

section Step

variable [Fintype ℓ] [CommSemiring F]

/-- **Combining claims with the weights of a generator.** On a family of claims `c`, the
verifier draws a seed `σ : S` and outputs the combined target `G σ ⬝ᵥ ((c i).1)ᵢ`, the weights
`G σ` and the statements `((c i).2)ᵢ`. It makes no check and reads no oracle, and the oracles pass
through unchanged. The prover's private state has type `W`, which defaults to `Unit`. -/
def combineClaims (G : Generator S ℓ F) (W : Type := Unit) :
    Choreo.OracleScript ((i : ℓ) → F × Stmt i) B (F × (ℓ → F) × ((i : ℓ) → Stmt i)) B
      (combineClaimsProtocolSpec S) W W :=
  protocol
    input c, oracles o
    verifier sends challenge σ : S
    output (G σ ⬝ᵥ (fun i => (c i).1), G σ, fun i => (c i).2), oracles o

/-- At the seed `σ`, `combineClaims` makes no check and outputs the combined target
`G σ ⬝ᵥ ((c i).1)ᵢ`, the weights `G σ`, the statements and the input oracle data. -/
@[simp]
theorem eval_combineClaims (G : Generator S ℓ F) (W : Type) (c : (i : ℓ) → F × Stmt i)
    (o : B.Data) (σ : S) :
    (combineClaims G W c).eval o ⟨σ, ⟨⟩⟩ =
      ([], (G σ ⬝ᵥ (fun i => (c i).1), G σ, fun i => (c i).2), o) :=
  rfl

variable (value : (i : ℓ) → Stmt i → B.Data → F)

/-- **Perfect completeness of `combineClaims`**, for every generator over a commutative semiring
and every type `W` of prover state. If every target is its true value, the combinations of the
targets and of the true values with the same weights are equal, at every seed. The prover's
state is not constrained. -/
theorem combineClaims_perfectlyComplete (G : Generator S ℓ F) (W : Type) :
    Choreo.PerfectlyComplete (combineClaims (Stmt := Stmt) (B := B) G W)
      {q | q.1 ∈ claimsLanguage value} {q | q.1 ∈ combinedLanguage value} := by
  rintro ⟨c, o⟩ w hc obs hobs
  simp only [Choreo.jointRun, combineClaims, Choreo.withInputOracles,
    Choreo.jointRunAux_challenge, Choreo.jointRunAux_finish, pure_bind, simulateQ_pure,
    support_bind, support_pure, Set.mem_iUnion, Set.mem_singleton_iff, exists_prop,
    Choreo.VerifierComp.eval_monadPure] at hobs
  obtain ⟨σ, -, rfl⟩ := hobs
  change ∀ i, (c i).1 = value i (c i).2 o at hc
  exact ⟨rfl, congrArg (G σ ⬝ᵥ ·) (funext hc)⟩

end Step

/-! ### Soundness -/

section Soundness

variable [Fintype ℓ] (value : (i : ℓ) → Stmt i → B.Data → F)

/-- **`combineClaims` is a generator batch** for `G`, over a commutative ring. Take a false
family of claims `(c, o)`. Its error vector `e = ((c i).1 - value i (c i).2 o)ᵢ` is nonzero, and
the combined claim at a seed `σ` holds only when `G σ ⬝ᵥ e = 0`. -/
theorem isGeneratorBatch_combineClaims [CommRing F] (G : Generator S ℓ F) :
    IsGeneratorBatch G (combineClaims (Stmt := Stmt) (B := B) G) (claimsLanguage value)
      (combinedLanguage value) := by
  rintro ⟨c, o⟩ hfalse
  refine ⟨fun i => (c i).1 - value i (c i).2 o,
    fun h0 => hfalse fun i => sub_eq_zero.mp (congrFun h0 i), fun σ hσ => ?_⟩
  change G σ ⬝ᵥ (fun i => (c i).1) = G σ ⬝ᵥ (fun i => value i (c i).2 o) at hσ
  change G σ ⬝ᵥ ((fun i => (c i).1) - fun i => value i (c i).2 o) = 0
  rw [dotProduct_sub, hσ, sub_self]

variable [SampleableType S]

/-- **Round-by-round soundness of `combineClaims`**, with error `ε` at the seed, over a
commutative ring. The hypothesis `hG` bounds by `ε` the probability that the weights `G σ` of a
uniform seed are orthogonal to a fixed nonzero vector. From a false family of claims, the combined
claim holds only when the weights are orthogonal to the nonzero error vector
(`isGeneratorBatch_combineClaims`), and `Batching.IsGeneratorBatch.rbrSoundness` makes this
probability the error of the seed. -/
theorem combineClaims_rbrSoundness [CommRing F] (G : Generator S ℓ F) {ε : ℝ≥0∞}
    (hG : ∀ v : ℓ → F, v ≠ 0 → Pr{let σ ← $ᵗ S}[G σ ⬝ᵥ v = 0] ≤ ε) :
    (Choreo.oracleVerifier (combineClaims (Stmt := Stmt) (B := B) G)).rbrSoundness
      (claimsLanguage value) (combinedLanguage value)
      ⟨Choreo.uniformDraw (combineClaimsProtocolSpec S)⟩ (fun _ => ε) :=
  (isGeneratorBatch_combineClaims value G).rbrSoundness hG

/-- **Round-by-round soundness of `combineClaims` with a zero-evading generator**, over a field:
the error at the seed is the zero-evasion error `ε` of `G`
(`CoreDefinitions.IsZeroEvadingGenerator.prob_le`). -/
theorem combineClaims_rbrSoundness_of_isZeroEvading [Field F] (G : Generator S ℓ F)
    {ε : unitInterval} (hG : IsZeroEvadingGenerator G ε) :
    (Choreo.oracleVerifier (combineClaims (Stmt := Stmt) (B := B) G)).rbrSoundness
      (claimsLanguage value) (combinedLanguage value)
      ⟨Choreo.uniformDraw (combineClaimsProtocolSpec S)⟩ (fun _ => ENNReal.ofReal ε) :=
  (isGeneratorBatch_combineClaims value G).rbrSoundness_of_isZeroEvading hG

end Soundness

end Batching
