/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import ArkLib.ProofSystem.Sumcheck.Loop
public import ArkLib.ProofSystem.Batching.Generator

/-!
# The zero-check reduction

A zero-check proves that a summand `G` vanishes on the Boolean cube `{0, 1}^n`. The zero-check
reduction turns this claim into a final claim about the weighted summand `G.eqWeighted` with no
variables left, in two steps: the verifier draws a point `τ`, and Sum-check over `G.eqWeighted`
runs on the claim `∑ y, eq(τ, y) G(y) = 0`. This file defines both steps and the reduction, and
proves their security. `G.zeroCheck E n` (`Sumcheck/Checked.lean`) runs the final check
after the reduction. It needs a program `E : G.FinalEval` that evaluates the final summand of `G`
from oracle queries.

Notation:

* `G : Summand R degG` is the summand of the zero-check: the claim is that `G` vanishes on the
  cube.
* `n` (or `k` for the first step alone) is the number of variables of `G`.

**Drawing the point of the `eq` weight** (`G.drawEqPoint k`). This step is one verifier move with
a single challenge, whose value is a point `τ : Fin k → R` of `R^k`. It is not `k` challenges in
`R`: the stage has one challenge node, and `eqPointDraw` draws all of `τ` at once. On the claim
`(g, o)` about `G`, the step outputs the claim `((0, (g, 1, τ)), o)` about `G.eqWeighted`, which
states `∑ y ∈ {0, 1}^k, eq(τ, y) G(y) = 0` (`mem_eqWeighted_language`). The oracles pass through
unchanged: the step adds no oracle and makes no query, and the prover sends nothing.

```
-- G.drawEqPoint k
protocol
  input g, oracles o
  verifier sends challenge τ : Fin k → R
  output ((0 : R), (g, (1 : R), τ)), oracles o
```

Its input language `G.zeroCheckLanguage k` holds the claims `(g, o)` such that `G.poly g o` is zero
at every point `![0, 1] ∘ y` of the cube. Its output language is `G.eqWeighted.language ![0, 1] k`.

**The zero-check reduction** (`G.zeroCheckReduction n`). It runs `drawEqPoint`, then the
Sum-check loop over `G.eqWeighted` on the grid `![0, 1]` (`zeroCheckReduction_eq_bind`):

```
-- G.zeroCheckReduction n W
protocol
  input g
  run G.drawEqPoint n W
  run G.eqWeighted.sumcheck ![0, 1] n W
```

It reduces a claim in `G.zeroCheckLanguage n` to the final claim `(t, (g, c, τ))` about
`G.eqWeighted` with no variables left, over the oracles `G.eqWeighted.Oracle 0`. The final claim is
not checked here.

## Security

**Completeness.** If `G` vanishes on the cube, every term of `∑ y, eq(τ, y) G(y)` is zero, and the
target `0` is correct for every `τ`. Drawing `τ` is therefore perfectly complete
(`drawEqPoint_perfectlyComplete`), and so is the reduction, through the loop's completeness
(`zeroCheckReduction_perfectlyComplete`). The output relation of `drawEqPoint` carries an
invariant of `G` in the form that `IsFixInvariant.eqWeighted` keeps through the rounds of
Sum-check over `G.eqWeighted`.

**Soundness.** Let `G` be nonzero at some point of the cube, and let `v y = G(![0, 1] ∘ y)` be its
values there. The sum `∑ y, eq(τ, y) G(y)` is the product `eq(τ, ·) ⬝ᵥ v` of the weights of the
eq generator `CoreDefinitions.eqGenerator` with `v`
(`mem_eqWeighted_language_iff_dotProduct_eqGenerator`). `drawEqPoint` is therefore a generator
batch with error vector `v` (`isGeneratorBatch_drawEqPoint`, `Batching.IsGeneratorBatch`). The
eq generator's Schwartz–Zippel bound (`CoreDefinitions.prob_dotProduct_eqGenerator_eq_zero_le`)
says that a uniform `τ` makes the product zero with probability at most `k / |R|`, when `R` is a
finite integral domain. This is the error at the one challenge node of `drawEqPoint`
(`drawEqPoint_rbrSoundnessUsing`). Otherwise the Sum-check claim with target `0` is false, and the
round-by-round soundness of Sum-check over `G.eqWeighted`, with error `(degG + 1) / |R|` at each
of its `n` challenges, applies to it. The reduction is round-by-round sound with these errors
(`zeroCheckReductionRbrError`), and sound with error `n / |R| + n * (degG + 1) / |R|`.

## Main definitions

* `Sumcheck.eqPointProtocolSpec`, `Sumcheck.eqPointDraw`: the protocol spec of
  `drawEqPoint`, one challenge `τ : Fin k → R`, and its uniform sampler.
* `Sumcheck.zeroCheckReductionProtocolSpec`, `Sumcheck.zeroCheckReductionRbrError`:
  the protocol spec of the reduction and its round-by-round error.
* `Sumcheck.Summand.drawEqPoint`: the step that draws `τ`, as a `Choreo` script.
* `Sumcheck.Summand.zeroCheckReduction`: `drawEqPoint` followed by the Sum-check loop over
  `G.eqWeighted`.
* `Sumcheck.Summand.zeroCheckLanguage`, `Sumcheck.Summand.zeroCheckRelation`:
  the claims that `G` vanishes on the cube, and those claims together with a prover state that
  satisfies an invariant.

## Main statements

* `Sumcheck.Summand.oracleVerifier_drawEqPoint`: the verifier of `drawEqPoint` is the
  same for every type of prover state.
* `Sumcheck.Summand.drawEqPoint_perfectlyComplete`,
  `Sumcheck.Summand.drawEqPoint_completeness`: drawing `τ` is perfectly complete.
* `Sumcheck.Summand.zeroCheckRelation_top`: with the trivial invariant, the zero-check
  relation is the zero-check language.
* `Sumcheck.Summand.mem_eqWeighted_language_iff_dotProduct_eqGenerator`: the output claim of
  `drawEqPoint` is the batch of the values of `G` on the cube with the eq generator.
* `Sumcheck.Summand.isGeneratorBatch_drawEqPoint`: `drawEqPoint` is a generator batch for the eq
  generator.
* `Sumcheck.Summand.prob_mem_eqWeighted_language_le`: the Schwartz–Zippel bound `k / |R|` for a
  uniform `τ` (Spartan, Lemma 4.3).
* `Sumcheck.Summand.drawEqPoint_rbrSoundnessUsing`: round-by-round soundness of
  `drawEqPoint`, with error `k / |R|` at its one challenge.
* `Sumcheck.Summand.zeroCheckReduction_perfectlyComplete`,
  `Sumcheck.Summand.zeroCheckReduction_completeness`: the reduction is perfectly
  complete.
* `Sumcheck.Summand.zeroCheckReduction_rbrSoundness`,
  `Sumcheck.Summand.zeroCheckReduction_nonAdaptiveSoundness`,
  `Sumcheck.Summand.zeroCheckReduction_rbrKnowledgeSoundness`: the reduction is
  round-by-round sound with error `n / |R|` at `τ` and `(degG + 1) / |R|` at the challenge of
  every round, sound with error `n / |R| + n * (degG + 1) / |R|`, and round-by-round knowledge
  sound with witness `Unit`.

## Implementation notes

* **The grid.** Sum-check after `drawEqPoint` runs over the grid `![0, 1]`, on which the Boolean
  weight of `eqWeighted` interpolates (`Summand.eqWeighted`). The input language reads `G` at the
  points `![0, 1] ∘ y` of the same grid, and the eq generator `CoreDefinitions.eqGenerator` reads
  them as `fun i => (y i : R)`. The two agree because `![0, 1] b = (b : R)` for `b : Fin 2`.
* **Query cost.** The output oracles of `drawEqPoint` are its input oracles, and its verifier
  makes no query. A query to the final oracles of the reduction therefore makes the queries of
  Sum-check and no more.
* **Uniform challenges.** The samplers of the reduction's theorems are `Choreo.uniformDraw` of its
  protocol. On `eqPointProtocolSpec` it is `eqPointDraw` (`uniformDraw_eqPointProtocolSpec`), the
  sampler of `drawEqPoint_rbrSoundnessUsing`.
-/

@[expose] public section

namespace Sumcheck

open scoped ENNReal NNReal Interactive.Choreo.ProtocolNotation
open CPoly Interactive Interaction OracleComp

/-! ### Protocols and errors -/

section Protocol

variable (R : Type) (k : ℕ)

/-- **The protocol spec of `drawEqPoint`**: one verifier move, a single challenge whose value is a
point `τ : Fin k → R` of `R^k`, not `k` challenges in `R`. The prover sends nothing. -/
abbrev eqPointProtocolSpec : OracleProtocolSpec :=
  OracleProtocolSpec.challenge (Fin k → R) OracleProtocolSpec.done

/-- The uniform sampler of `eqPointProtocolSpec`: the point `τ` is drawn at once with
`$ᵗ (Fin k → R)`. -/
def eqPointDraw [SampleableType R] :
    (c : ChallengeNode oracleRoles (eqPointProtocolSpec R k)) →
      ProbComp (challengeSpec oracleRoles (eqPointProtocolSpec R k) c)
  | ⟨.inl _, _⟩ => $ᵗ (Fin k → R)
  | ⟨.inr ⟨_, c⟩, _⟩ => nomatch c

/-- The uniform sampler of `eqPointProtocolSpec` is `eqPointDraw`: the point `τ` is drawn with
`$ᵗ (Fin k → R)`. -/
theorem uniformDraw_eqPointProtocolSpec [SampleableType R] :
    Choreo.uniformDraw (eqPointProtocolSpec R k) = eqPointDraw R k := by
  funext c
  match c with
  | ⟨.inl _, _⟩ => rfl
  | ⟨.inr ⟨_, c⟩, _⟩ => exact nomatch c

end Protocol

section ReductionProtocol

variable (R : Type) [CommSemiring R] (deg : ℕ)

/-- **The protocol spec of `zeroCheckReduction`**: `eqPointProtocolSpec`, which draws
`τ : Fin n → R`, then the `n` rounds of the Sum-check loop over the weighted summand, of degree
`deg + 1`. -/
abbrev zeroCheckReductionProtocolSpec (n : ℕ) : OracleProtocolSpec :=
  PFunctor.FreeM.append (eqPointProtocolSpec R n) fun _ => sumcheckProtocolSpec R (deg + 1) n

variable [Fintype R]

/-- **The round-by-round error of `zeroCheckReduction`**: `n / |R|` at the challenge `τ` of
`drawEqPoint`, and the error `sumcheckRbrError` of the loop over the weighted summand,
`(deg + 1) / |R|` at the challenge of every round. It is noncomputable only because the error is a
real number. -/
noncomputable def zeroCheckReductionRbrError (n : ℕ) :
    ChallengeNode oracleRoles (zeroCheckReductionProtocolSpec R deg n) → ℝ≥0∞ :=
  combineDraw (m := fun _ => ℝ≥0∞) oracleRoles (eqPointProtocolSpec R n)
    (fun _ => sumcheckProtocolSpec R (deg + 1) n)
    (fun _ => (((n : ℝ≥0) / Fintype.card R : ℝ≥0) : ℝ≥0∞))
    fun _ => sumcheckRbrError R (deg + 1) n

/-- The round-by-round error of `zeroCheckReduction` is at most the larger of `n / |R|`, the error
at `τ`, and `(deg + 1) / |R|`, the error at the challenge of every round. -/
theorem zeroCheckReductionRbrError_le (n : ℕ)
    (c : ChallengeNode oracleRoles (zeroCheckReductionProtocolSpec R deg n)) :
    zeroCheckReductionRbrError R deg n c ≤
      max (((n : ℝ≥0) / Fintype.card R : ℝ≥0) : ℝ≥0∞)
        ((((deg + 1 : ℕ) : ℝ≥0) / Fintype.card R : ℝ≥0) : ℝ≥0∞) :=
  combineDraw_le oracleRoles _ _ _ _ (fun _ => le_max_left _ _)
    (fun _ c => (sumcheckRbrError_le R (deg + 1) n c).trans (le_max_right _ _)) c

open PFunctor FreeM in
/-- **The error along a path of `zeroCheckReduction`.** Every path meets `τ` once and the
challenges of the `n` rounds once each, and the errors along it sum to at most
`n / |R| + n * (deg + 1) / |R|`. -/
theorem sum_challengeNodesOn_zeroCheckReductionRbrError_le (n : ℕ)
    (path : Path (zeroCheckReductionProtocolSpec R deg n)) :
    ∑ c ∈ challengeNodesOn oracleRoles (zeroCheckReductionProtocolSpec R deg n) path,
        zeroCheckReductionRbrError R deg n c ≤
      (((n : ℝ≥0) / Fintype.card R : ℝ≥0) : ℝ≥0∞) +
        (n : ℝ≥0∞) * ((((deg + 1 : ℕ) : ℝ≥0) / Fintype.card R : ℝ≥0) : ℝ≥0∞) := by
  rw [zeroCheckReductionRbrError, sum_challengeNodesOn_combineDraw]
  refine add_le_add ?_ (sum_challengeNodesOn_sumcheckRbrError_le R (deg + 1) n _)
  obtain ⟨_, ⟨⟩⟩ := (Path.split _ _ path).1
  rw [sum_challengeNodesOn_receiver (h := rfl), challengeNodesOn_pure, Finset.sum_empty, add_zero]

end ReductionProtocol

namespace Summand

variable {R : Type} [CommRing R] [DecidableEq R] {degG : ℕ} (G : Summand R degG)

/-! ### Drawing the point of the `eq` weight -/

/-- **The step that draws the point of the `eq` weight**, as a `Choreo` script on the claim `g`
about `G` with `k` variables left and input oracles `o`. It is one verifier move: the verifier
sends a single challenge, a point `τ : Fin k → R` of `R^k` (not `k` challenges in `R`). The step
outputs the claim `((0, (g, 1, τ)), o)` about `G.eqWeighted`: the target `0`, the statement `g` of
`G`, the scalar `1` and the point `τ`. The oracles pass through unchanged, and the prover sends
nothing. The prover's private state has type `W`, which defaults to `Unit`, and the prover hands it
on unchanged. The verifier does not depend on `W` (`oracleVerifier_drawEqPoint`). -/
def drawEqPoint (k : ℕ) (W : Type := Unit) :
    Choreo.OracleScript (G.Stmt k) (G.Oracle k) (R × G.eqWeighted.Stmt k)
      (G.eqWeighted.Oracle k) (eqPointProtocolSpec R k) W W :=
  protocol
    input g, oracles o
    verifier sends challenge τ : Fin k → R
    output ((0 : R), (g, (1 : R), τ)), oracles o

/-- On the challenge `τ`, `drawEqPoint` makes no checks and outputs the claim
`((0, (g, 1, τ)), o)`. -/
@[simp]
theorem eval_drawEqPoint (k : ℕ) (W : Type) (g : G.Stmt k) (o : (G.Oracle k).Data)
    (τ : Fin k → R) :
    (G.drawEqPoint k W g).eval o ⟨τ, ⟨⟩⟩ = ([], ((0 : R), (g, (1 : R), τ)), o) :=
  rfl

/-- **The verifier of `drawEqPoint` does not depend on the prover state.** The script of
`G.drawEqPoint k W` differs from that of `G.drawEqPoint k`, where `W := Unit`, only in the
prover's private state, which the verifier never reads. A composition can therefore store the
verifier of `G.drawEqPoint k` and run the prover of `G.drawEqPoint k W` against it. -/
theorem oracleVerifier_drawEqPoint (k : ℕ) (W : Type) :
    Choreo.oracleVerifier (G.drawEqPoint k W) = Choreo.oracleVerifier (G.drawEqPoint k) :=
  rfl

/-- **The claims that `G` vanishes on the cube**: the statements `g` and oracle data `o` such
that `G.poly g o` is zero at every point `![0, 1] ∘ y` of `{0, 1}^k`, for `y : Fin k → Fin 2`. -/
def zeroCheckLanguage (k : ℕ) : Set (G.Stmt k × (G.Oracle k).Data) :=
  {q | ∀ y : Fin k → Fin 2, (G.poly q.1 q.2).val.eval ((![0, 1] : Fin 2 → R) ∘ y) = 0}

omit [DecidableEq R] in
/-- The entries of the grid `![0, 1]` are the casts of the points of `Fin 2`, the points of the cube
that `MvPolynomial.MLE` reads. -/
private theorem boolean_apply (b : Fin 2) : (![0, 1] : Fin 2 → R) b = ((b : ℕ) : R) := by
  fin_cases b <;> simp

/-- **The claims that `G` vanishes on the cube, together with a prover state that satisfies
`inv`**: the pairs `((g, o), w)` with `(g, o) ∈ G.zeroCheckLanguage k` and `inv k g o w`. The
invariant is that of `G`, as in `Summand.relation`. -/
def zeroCheckRelation {W : Type} (inv : (k : ℕ) → G.Stmt k → (G.Oracle k).Data → W → Prop)
    (k : ℕ) : Set ((G.Stmt k × (G.Oracle k).Data) × W) :=
  {q | q.1 ∈ G.zeroCheckLanguage k ∧ inv k q.1.1 q.1.2 q.2}

/-- **With the trivial invariant, the zero-check relation is the true claims.**
`G.zeroCheckRelation ⊤ k` holds for a pair exactly when its claim lies in
`G.zeroCheckLanguage k`. -/
theorem zeroCheckRelation_top {W : Type} (k : ℕ) :
    G.zeroCheckRelation (⊤ : (k : ℕ) → G.Stmt k → (G.Oracle k).Data → W → Prop) k =
      {q | q.1 ∈ G.zeroCheckLanguage k} :=
  Set.ext fun _ => ⟨And.left, fun h => ⟨h, trivial⟩⟩

/-- **Perfect completeness of `drawEqPoint`**, for every invariant `inv` of `G`: from a
claim that `G` vanishes on the cube and a prover state `w` that satisfies `inv`, every honest run
makes the verifier accept, the output claim `((0, (g, 1, τ)), o)` about `G.eqWeighted` is true,
and the prover hands on `w`. Every term of `∑ y, eq(τ, y) G(y)` is zero, and the target `0` is
therefore correct for every `τ` (`mem_eqWeighted_language`). -/
theorem drawEqPoint_perfectlyComplete (k : ℕ) {W : Type}
    (inv : (k : ℕ) → G.Stmt k → (G.Oracle k).Data → W → Prop) :
    Choreo.PerfectlyComplete (G.drawEqPoint k W) (G.zeroCheckRelation inv k)
      (G.eqWeighted.relation ![0, 1] (fun k x o w => inv k x.1 o w) k) := by
  rintro ⟨g, o⟩ w ⟨hzero, hw⟩ obs hobs
  simp only [Choreo.jointRun, drawEqPoint, Choreo.withInputOracles,
    Choreo.jointRunAux_challenge, Choreo.jointRunAux_finish, pure_bind, simulateQ_pure,
    support_bind, support_pure, Set.mem_iUnion, Set.mem_singleton_iff, exists_prop,
    Choreo.VerifierComp.eval_monadPure] at hobs
  obtain ⟨τ, -, rfl⟩ := hobs
  refine ⟨rfl, ?_, hw⟩
  refine (G.mem_eqWeighted_language ![0, 1] 0 g 1 τ o).mpr ?_
  rw [one_mul]
  exact Finset.sum_eq_zero fun y _ => by
    rw [show (G.poly g o).val.eval ((![0, 1] : Fin 2 → R) ∘ y) = 0 from hzero y, mul_zero]

/-- **Perfect completeness of `drawEqPoint` as an oracle reduction**, for every challenge oracle
`oracle`: the reduction of the step is complete with error `0`
(`drawEqPoint_perfectlyComplete`). -/
theorem drawEqPoint_completeness (k : ℕ) {W : Type}
    (inv : (k : ℕ) → G.Stmt k → (G.Oracle k).Data → W → Prop)
    (oracle : StatefulOracle unifSpec (challengeSpec oracleRoles (eqPointProtocolSpec R k))) :
    (Choreo.oracleReduction (G.drawEqPoint k W)).completeness oracle
      (G.zeroCheckRelation inv k)
      (G.eqWeighted.relation ![0, 1] (fun k x o w => inv k x.1 o w) k) 0 :=
  (G.drawEqPoint_perfectlyComplete k inv).completeness oracle

/-! ### Soundness of `drawEqPoint` -/

/-- **The claim after `drawEqPoint` as a batch with the eq generator.** The claim
`((0, (g, 1, τ)), o)` about `G.eqWeighted` holds exactly when the weights `eq(τ, ·)` of the eq
generator (`CoreDefinitions.eqGenerator`) are orthogonal to the values of `G.poly g o` on the
cube. The weights of `eqWeighted` on the grid `![0, 1]` are those of the eq generator, because
`![0, 1] b = (b : R)` for `b : Fin 2`. -/
theorem mem_eqWeighted_language_iff_dotProduct_eqGenerator {k : ℕ} (g : G.Stmt k)
    (τ : Fin k → R) (o : (G.Oracle k).Data) :
    ((0, (g, 1, τ)), o) ∈ G.eqWeighted.language ![0, 1] k ↔
      CoreDefinitions.eqGenerator R k τ ⬝ᵥ
        (fun y => (G.poly g o).val.eval ((![0, 1] : Fin 2 → R) ∘ y)) = 0 := by
  rw [G.mem_eqWeighted_language, one_mul]
  simp only [dotProduct, CoreDefinitions.eqGenerator, boolean_apply]

/-- **`drawEqPoint` is a generator batch** for the eq generator on `{0, 1}^k`
(`CoreDefinitions.eqGenerator`). The error vector is the table of values of `G.poly g o` on the
whole cube. If the input claim `(g, o)` that `G` vanishes on the cube is false, this vector is
nonzero. The output claim at `τ` holds exactly when the weights `eq(τ, ·)` are orthogonal to it
(`mem_eqWeighted_language_iff_dotProduct_eqGenerator`). -/
theorem isGeneratorBatch_drawEqPoint (k : ℕ) :
    Batching.IsGeneratorBatch (CoreDefinitions.eqGenerator R k) (G.drawEqPoint k)
      (G.zeroCheckLanguage k) (G.eqWeighted.language ![0, 1] k) := by
  rintro ⟨g, o⟩ hfalse
  exact ⟨fun y => (G.poly g o).val.eval ((![0, 1] : Fin 2 → R) ∘ y),
    fun h0 => hfalse fun y => congrFun h0 y,
    fun τ hτ => (G.mem_eqWeighted_language_iff_dotProduct_eqGenerator g τ o).mp hτ⟩

section Soundness

variable [IsDomain R] [Fintype R] [SampleableType R]

/-- **The Schwartz–Zippel bound of `drawEqPoint`** (Spartan, Lemma 4.3). If the claim `(g, o)`
that `G` vanishes on the cube is false, a uniform `τ : Fin k → R` makes the claim
`((0, (g, 1, τ)), o)` about `G.eqWeighted` true with probability at most `k / |R|`, when `R` is a
finite integral domain. The output claim holds exactly when `eq(τ, ·)` is orthogonal to the
nonzero vector of values of `G` on the cube (`mem_eqWeighted_language_iff_dotProduct_eqGenerator`),
and the eq generator bounds this probability
(`CoreDefinitions.prob_dotProduct_eqGenerator_eq_zero_le`). -/
theorem prob_mem_eqWeighted_language_le {k : ℕ} (g : G.Stmt k) (o : (G.Oracle k).Data)
    (h : (g, o) ∉ G.zeroCheckLanguage k) :
    Pr{let τ ← $ᵗ (Fin k → R)}[((0, (g, 1, τ)), o) ∈ G.eqWeighted.language ![0, 1] k] ≤
      (((k : ℝ≥0) / Fintype.card R : ℝ≥0) : ℝ≥0∞) := by
  simp_rw [G.mem_eqWeighted_language_iff_dotProduct_eqGenerator]
  rw [ENNReal.coe_div (by simp), ENNReal.coe_natCast, ENNReal.coe_natCast]
  exact CoreDefinitions.prob_dotProduct_eqGenerator_eq_zero_le _ fun h0 => h fun y => congrFun h0 y

/-- **Round-by-round soundness of `drawEqPoint`**, with error `k / |R|` at its one challenge node,
when `R` is a finite integral domain and the point `τ` is drawn uniformly from `R^k`
(`eqPointDraw`). The step is a generator batch for the eq generator
(`isGeneratorBatch_drawEqPoint`). If the input claim is false, the vector of values of `G` on the
cube is nonzero. The output claim holds exactly when `eq(τ, ·)` is orthogonal to this vector.
The Schwartz–Zippel bound of the eq generator
(`CoreDefinitions.prob_dotProduct_eqGenerator_eq_zero_le`) bounds this probability by `k / |R|`,
and `Batching.IsGeneratorBatch.rbrSoundness` makes it the error of the challenge. -/
theorem drawEqPoint_rbrSoundnessUsing (k : ℕ) :
    (Choreo.oracleVerifier (G.drawEqPoint k)).rbrSoundnessUsing (G.zeroCheckLanguage k)
      (G.eqWeighted.language ![0, 1] k) ⟨eqPointDraw R k⟩
      (fun _ => (((k : ℝ≥0) / Fintype.card R : ℝ≥0) : ℝ≥0∞)) := by
  rw [← uniformDraw_eqPointProtocolSpec]
  refine (G.isGeneratorBatch_drawEqPoint k).rbrSoundness fun v hv => ?_
  rw [ENNReal.coe_div (by simp), ENNReal.coe_natCast, ENNReal.coe_natCast]
  exact CoreDefinitions.prob_dotProduct_eqGenerator_eq_zero_le v hv

end Soundness

/-! ### The zero-check reduction -/

section Reduction

variable [Nontrivial R]

/-- **The zero-check reduction.** On a claim about `G` with `n` variables left, `drawEqPoint`
draws the point `τ` and reduces the claim that `G` vanishes on the cube to the Sum-check claim
`∑ y, eq(τ, y) G(y) = 0` about `G.eqWeighted`. The Sum-check loop over the grid `![0, 1]` then
reduces that claim to the final claim `(t, (g, c, τ))` about `G.eqWeighted` with no variables left,
over the oracles `G.eqWeighted.Oracle 0`. The reduction does not check the final claim:
`Summand.zeroCheck` runs the final check after it. The prover's private state has type `W`, which
defaults to `Unit`. -/
def zeroCheckReduction (n : ℕ) (W : Type := Unit) :
    Choreo.OracleScript (G.Stmt n) (G.Oracle n) (R × G.eqWeighted.Stmt 0)
      (G.eqWeighted.Oracle 0) (zeroCheckReductionProtocolSpec R degG n) W W :=
  protocol
    input g
    run G.drawEqPoint n W
    run G.eqWeighted.sumcheck ![0, 1] n W

/-- `zeroCheckReduction` is `drawEqPoint` bound to the Sum-check loop over `G.eqWeighted`, by
definition. -/
theorem zeroCheckReduction_eq_bind (n : ℕ) (W : Type) :
    G.zeroCheckReduction n W =
      fun g => (G.drawEqPoint n W g).bind (G.eqWeighted.sumcheck ![0, 1] n W) :=
  rfl

/-- **Perfect completeness of `zeroCheckReduction`**, for every type `W` of prover state and every
invariant `inv` of `G` that fixing a variable keeps: from a claim that `G` vanishes on the cube and
a prover state that satisfies `inv`, every honest run makes the verifier accept, the final claim
about `G.eqWeighted` is true, and the final prover state satisfies `inv`. It composes
`drawEqPoint_perfectlyComplete` and `sumcheck_perfectlyComplete` over `G.eqWeighted`, whose
invariant `IsFixInvariant.eqWeighted` gives. -/
theorem zeroCheckReduction_perfectlyComplete (n : ℕ) {W : Type}
    (inv : (k : ℕ) → G.Stmt k → (G.Oracle k).Data → W → Prop) (hinv : G.IsFixInvariant inv) :
    Choreo.PerfectlyComplete (G.zeroCheckReduction n W) (G.zeroCheckRelation inv n)
      (G.eqWeighted.relation ![0, 1] (fun k x o w => inv k x.1 o w) 0) :=
  Choreo.PerfectlyComplete.bind (G.drawEqPoint_perfectlyComplete n inv)
    (G.eqWeighted.sumcheck_perfectlyComplete ![0, 1] n _ hinv.eqWeighted)

/-- **Completeness of `zeroCheckReduction` on the true claims**, with error `0` for every
challenge oracle `oracle`: from a claim that `G` vanishes on the cube, the verifier accepts and the
final claim about `G.eqWeighted` is true. It is `zeroCheckReduction_perfectlyComplete` with the
invariant `⊤` (`zeroCheckRelation_top`, `relation_top`). -/
theorem zeroCheckReduction_completeness (n : ℕ)
    (oracle : StatefulOracle unifSpec
      (challengeSpec oracleRoles (zeroCheckReductionProtocolSpec R degG n))) :
    (Choreo.oracleReduction (G.zeroCheckReduction n)).completeness oracle
      {q | q.1 ∈ G.zeroCheckLanguage n} {q | q.1 ∈ G.eqWeighted.language ![0, 1] 0} 0 := by
  have h := (G.zeroCheckReduction_perfectlyComplete n (W := Unit) ⊤
    IsFixInvariant.top).completeness oracle
  rwa [zeroCheckRelation_top, show G.eqWeighted.relation ![0, 1]
    (fun k x o w => (⊤ : (k : ℕ) → G.Stmt k → (G.Oracle k).Data → Unit → Prop) k x.1 o w) 0 =
      {q | q.1 ∈ G.eqWeighted.language ![0, 1] 0} from G.eqWeighted.relation_top ![0, 1] 0] at h

end Reduction

section ReductionSoundness

variable [IsDomain R] [Fintype R] [SampleableType R]

/-- **Round-by-round soundness of `zeroCheckReduction`**, with the error
`zeroCheckReductionRbrError`: `n / |R|` at `τ` and `(degG + 1) / |R|` at the challenge of every
round (`zeroCheckReductionRbrError_le`), when `R` is a finite integral domain and the challenges
are uniform. From a claim that `G` does not vanish on the cube, the verifier outputs a true final
claim about `G.eqWeighted` only after a bad challenge. It composes `drawEqPoint_rbrSoundnessUsing`
and `sumcheck_rbrSoundness` over `G.eqWeighted` with `Choreo.rbrSoundnessUsing_bind`. -/
theorem zeroCheckReduction_rbrSoundness (n : ℕ) :
    (Choreo.oracleVerifier (G.zeroCheckReduction n)).rbrSoundness (G.zeroCheckLanguage n)
      (G.eqWeighted.language ![0, 1] 0)
      (zeroCheckReductionRbrError R degG n) := by
  have h := Choreo.rbrSoundnessUsing_bind (G.drawEqPoint n) (G.eqWeighted.sumcheck ![0, 1] n)
    (G.drawEqPoint_rbrSoundnessUsing n) (G.eqWeighted.sumcheck_rbrSoundness ![0, 1] n)
  rw [zeroCheckReduction_eq_bind, Choreo.rbrSoundness_iff_uniformDraw, Choreo.uniformDraw_append,
    uniformDraw_eqPointProtocolSpec]
  unfold zeroCheckReductionRbrError
  exact h

/-- **Soundness of `zeroCheckReduction`**, with error `n / |R| + n * (degG + 1) / |R|`, when `R`
is a finite integral domain and the challenges are uniform: on a claim about a summand `G` that
does not vanish on the cube, every prover makes the verifier output a true final claim about
`G.eqWeighted` with at most this probability. The errors of `zeroCheckReduction_rbrSoundness` sum
to this bound along every path (`sum_challengeNodesOn_zeroCheckReductionRbrError_le`). -/
theorem zeroCheckReduction_nonAdaptiveSoundness (n : ℕ) :
    (Choreo.oracleVerifier (G.zeroCheckReduction n)).nonAdaptiveSoundness
      (.ofStateless ⟨Choreo.uniformDraw (zeroCheckReductionProtocolSpec R degG n)⟩)
      (G.zeroCheckLanguage n) (G.eqWeighted.language ![0, 1] 0)
      ((((n : ℝ≥0) / Fintype.card R : ℝ≥0) : ℝ≥0∞) +
        (n : ℝ≥0∞) * ((((degG + 1 : ℕ) : ℝ≥0) / Fintype.card R : ℝ≥0) : ℝ≥0∞)) :=
  Choreo.nonAdaptiveSoundness_of_rbrSoundnessUsing_le (G.zeroCheckReduction_rbrSoundness n)
    (sum_challengeNodesOn_zeroCheckReductionRbrError_le R degG n)

/-- **Round-by-round knowledge soundness of `zeroCheckReduction`**, with witness `Unit` and the
errors of `zeroCheckReduction_rbrSoundness`. The input relation holds at `(g, ())` when `G`
vanishes on the cube for the claim `g`, and a valid output is a true final claim about
`G.eqWeighted`. It composes the round-by-round soundness of `drawEqPoint`
(`Choreo.rbrKnowledgeSoundnessUsing_of_rbrSoundnessUsing`) and `sumcheck_rbrKnowledgeSoundness` over
`G.eqWeighted` with `Choreo.rbrKnowledgeSoundnessUsing_bind`. -/
theorem zeroCheckReduction_rbrKnowledgeSoundness (n : ℕ) :
    (Choreo.oracleVerifier (G.zeroCheckReduction n)).rbrKnowledgeSoundness
      (fun g (_ : Unit) => g ∈ G.zeroCheckLanguage n)
      (fun _ _ out (_ : Unit) => out ∈ G.eqWeighted.language ![0, 1] 0)
      (zeroCheckReductionRbrError R degG n) := by
  have h := Choreo.rbrKnowledgeSoundnessUsing_bind (G.drawEqPoint n)
    (G.eqWeighted.sumcheck ![0, 1] n)
    (Choreo.rbrKnowledgeSoundnessUsing_of_rbrSoundnessUsing (G.drawEqPoint_rbrSoundnessUsing n))
    (G.eqWeighted.sumcheck_rbrKnowledgeSoundness ![0, 1] n)
  rw [zeroCheckReduction_eq_bind, Choreo.rbrKnowledgeSoundness_iff_uniformDraw,
    Choreo.uniformDraw_append, uniformDraw_eqPointProtocolSpec]
  unfold zeroCheckReductionRbrError
  exact h

end ReductionSoundness

end Summand

end Sumcheck
