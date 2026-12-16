/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import ArkLib.ProofSystem.Sumcheck.Checked
public import ArkLib.ProofSystem.Sumcheck.EqFactored
public import ArkLib.ProofSystem.Sumcheck.WeightedLoop

/-!
# The zero-check with Gruen's rounds

A zero-check proves that a summand `G` vanishes on the Boolean cube `{0, 1}^n`. Like
`Summand.zeroCheckReduction`, this zero-check draws a point `τ` and runs Sum-check on the claim
`∑ y ∈ {0, 1}^n, eq(τ, y) G(y) = 0`. It runs that Sum-check over the Gruen summand `G.eqFactored`
instead of `G.eqWeighted`: the eq factor stays in the weights of the rounds, each round sends a
polynomial of degree at most `degG` instead of at most `degG + 1`, and each round's check is
Gruen's rule `(1 − τ₀) h(0) + τ₀ h(1) = t` (`Summand.rule_eqFactored`). The rounds send their
polynomials through a codec `C`. With `C = Codec.omitCoeff 0` the prover leaves out the constant
coefficient and the verifier recovers it from the claim.

**Drawing the point of the `eq` weight** (`G.drawEqFactoredPoint k`). The step is
`Summand.drawEqPoint` with the output claim about `G.eqFactored`: on the claim `(g, o)` about `G`
it draws `τ : Fin k → R` in one challenge and outputs `((0, (g, τ)), o)`.

```
-- G.drawEqFactoredPoint k
protocol
  input g, oracles o
  verifier sends challenge τ : Fin k → R
  output ((0 : R), (g, τ)), oracles o
```

**The reduction and the zero-check.** `G.gruenZeroCheckReduction C n` runs `drawEqFactoredPoint`,
then the weighted loop over `G.eqFactored` with the codec `C`. `G.gruenZeroCheck C E n` runs the
final check of `G.eqFactored`, the program `E` of `G`, after it.

```
-- G.gruenZeroCheckReduction C n W
protocol
  input g
  run G.drawEqFactoredPoint n W
  run G.eqFactored.sumcheckWith C n W

-- G.gruenZeroCheck C E n W
protocol
  input g
  run G.gruenZeroCheckReduction C n W
  run E.eqFactored.finalCheck W
```

## Security

**Completeness.** If `G` vanishes on the cube, the target `0` is correct for every `τ`
(`drawEqFactoredPoint_perfectlyComplete`). The weighted loop is perfectly complete when the codec
is lawful for Gruen's rule at every `α` (`hC : ∀ α, C.Lawful (Rule.gruen α)`). The codec
`omitCoeff 0` is (`Codec.omitCoeff_zero_lawful_gruen`), and so is the plain codec.

**Soundness.** The claim about `G.eqFactored` is the claim about `G.eqWeighted` with scalar `1`
(`Summand.mem_eqFactored_language_iff_eqWeighted`). The draw of `τ` is therefore a generator
batch for the eq generator with the error vector of `drawEqPoint`, the values of `G` on the cube
(`isGeneratorBatch_drawEqFactoredPoint`). The Schwartz–Zippel bound of the eq generator then
bounds the error of `τ` by `n / |R|` (`drawEqFactoredPoint_rbrSoundnessUsing`). Each round of the
weighted loop has error `degG / |R|` for every codec. The reduction and the zero-check are
round-by-round sound with these errors, and sound with error `n / |R| + n * degG / |R|`. The
zero-check over `G.eqWeighted` has error `n / |R| + n * (degG + 1) / |R|`.

## Main definitions

* `Sumcheck.Codec.gruenZeroCheckReductionProtocolSpec`,
  `Sumcheck.Codec.gruenZeroCheckProtocolSpec`: the protocol specs of the reduction and the
  zero-check.
* `Sumcheck.Codec.gruenZeroCheckReductionRbrError`,
  `Sumcheck.Codec.gruenZeroCheckRbrError`: their round-by-round errors.
* `Sumcheck.Summand.drawEqFactoredPoint`: the step that draws `τ` and outputs a claim
  about `G.eqFactored`.
* `Sumcheck.Summand.gruenZeroCheckReduction`: `drawEqFactoredPoint` followed by the
  weighted loop over `G.eqFactored` with a codec.
* `Sumcheck.Summand.gruenZeroCheck`: the reduction followed by the final check.

## Main results

* `Sumcheck.Summand.isGeneratorBatch_drawEqFactoredPoint`: the draw of `τ` is a generator batch
  for the eq generator.
* `Sumcheck.Summand.drawEqFactoredPoint_perfectlyComplete`,
  `Sumcheck.Summand.drawEqFactoredPoint_rbrSoundnessUsing`: security of the draw of `τ`, with
  error `k / |R|`.
* `Sumcheck.Summand.gruenZeroCheckReduction_perfectlyComplete`,
  `Sumcheck.Summand.gruenZeroCheckReduction_completeness`,
  `Sumcheck.Summand.gruenZeroCheckReduction_rbrSoundness`,
  `Sumcheck.Summand.gruenZeroCheckReduction_nonAdaptiveSoundness`,
  `Sumcheck.Summand.gruenZeroCheckReduction_rbrKnowledgeSoundness`: security of the
  reduction.
* `Sumcheck.Summand.gruenZeroCheck_perfectlyComplete`,
  `Sumcheck.Summand.gruenZeroCheck_completeness`,
  `Sumcheck.Summand.gruenZeroCheck_rbrSoundness`,
  `Sumcheck.Summand.gruenZeroCheck_nonAdaptiveSoundness`,
  `Sumcheck.Summand.gruenZeroCheck_rbrKnowledgeSoundness`: security of the zero-check.
* `Sumcheck.Summand.gruenZeroCheck_omitCoeff_zero_completeness`: the zero-check with the
  codec `omitCoeff 0` is complete.

## Implementation notes

* **Names.** The names carry `gruen` and `EqFactored` so that they sit beside those of
  `Summand.zeroCheckReduction` and `Summand.zeroCheck` without a clash.
* **Uniform challenges.** The samplers of the theorems are `Choreo.uniformDraw` of the protocol.
  On `eqPointProtocolSpec` it is `eqPointDraw` (`uniformDraw_eqPointProtocolSpec`), and on the final
  check it is `FinalEval.finalCheckDraw` (`uniformDraw_done`).
-/

@[expose] public section

namespace Sumcheck

open scoped ENNReal NNReal Interactive.Choreo.ProtocolNotation
open CPoly Interactive Interaction OracleComp PFunctor

/-! ### Protocols and errors -/

namespace Codec

variable {R : Type} [CommSemiring R] {deg : ℕ} (C : Codec R deg)

/-- **The protocol spec of `gruenZeroCheckReduction`**: `eqPointProtocolSpec`, which draws
`τ : Fin n → R`, then the `n` rounds of the loop with the codec `C`. -/
abbrev gruenZeroCheckReductionProtocolSpec (n : ℕ) : OracleProtocolSpec :=
  FreeM.append (eqPointProtocolSpec R n) fun _ => C.sumcheckProtocolSpec n

/-- **The protocol spec of `gruenZeroCheck`**: the protocol spec of the reduction, then the final
check, which has no moves. -/
abbrev gruenZeroCheckProtocolSpec (n : ℕ) : OracleProtocolSpec :=
  FreeM.append (C.gruenZeroCheckReductionProtocolSpec n) fun _ => OracleProtocolSpec.done

variable [Fintype R]

/-- **The round-by-round error of `gruenZeroCheckReduction`**: `n / |R|` at the challenge `τ`, and
the error `C.sumcheckRbrError n` of the loop, `deg / |R|` at the challenge of every round. It is
noncomputable only because the error is a real number. -/
noncomputable def gruenZeroCheckReductionRbrError (n : ℕ) :
    ChallengeNode oracleRoles (C.gruenZeroCheckReductionProtocolSpec n) → ℝ≥0∞ :=
  combineDraw (m := fun _ => ℝ≥0∞) oracleRoles (eqPointProtocolSpec R n)
    (fun _ => C.sumcheckProtocolSpec n)
    (fun _ => (((n : ℝ≥0) / Fintype.card R : ℝ≥0) : ℝ≥0∞))
    fun _ => C.sumcheckRbrError n

/-- The round-by-round error of `gruenZeroCheckReduction` is at most the larger of `n / |R|`, the
error at `τ`, and `deg / |R|`, the error at the challenge of every round. -/
theorem gruenZeroCheckReductionRbrError_le (n : ℕ)
    (c : ChallengeNode oracleRoles (C.gruenZeroCheckReductionProtocolSpec n)) :
    C.gruenZeroCheckReductionRbrError n c ≤
      max (((n : ℝ≥0) / Fintype.card R : ℝ≥0) : ℝ≥0∞)
        (((deg : ℝ≥0) / Fintype.card R : ℝ≥0) : ℝ≥0∞) :=
  combineDraw_le oracleRoles _ _ _ _ (fun _ => le_max_left _ _)
    (fun _ c => (C.sumcheckRbrError_le n c).trans (le_max_right _ _)) c

open FreeM in
/-- **The error along a path of `gruenZeroCheckReduction`.** Every path meets `τ` once and the
challenges of the `n` rounds once each, and the errors along it sum to at most
`n / |R| + n * deg / |R|`. -/
theorem sum_challengeNodesOn_gruenZeroCheckReductionRbrError_le (n : ℕ)
    (path : Path (C.gruenZeroCheckReductionProtocolSpec n)) :
    ∑ c ∈ challengeNodesOn oracleRoles (C.gruenZeroCheckReductionProtocolSpec n) path,
        C.gruenZeroCheckReductionRbrError n c ≤
      (((n : ℝ≥0) / Fintype.card R : ℝ≥0) : ℝ≥0∞) +
        (n : ℝ≥0∞) * (((deg : ℝ≥0) / Fintype.card R : ℝ≥0) : ℝ≥0∞) := by
  rw [gruenZeroCheckReductionRbrError, sum_challengeNodesOn_combineDraw]
  refine add_le_add ?_ (C.sum_challengeNodesOn_sumcheckRbrError_le n _)
  obtain ⟨_, ⟨⟩⟩ := (Path.split _ _ path).1
  rw [sum_challengeNodesOn_receiver (h := rfl), challengeNodesOn_pure, Finset.sum_empty, add_zero]

/-- **The round-by-round error of `gruenZeroCheck`**: the error `gruenZeroCheckReductionRbrError`
of the reduction. The final check has no challenges. It is noncomputable only because the error
is a real number. -/
noncomputable def gruenZeroCheckRbrError (n : ℕ) :
    ChallengeNode oracleRoles (C.gruenZeroCheckProtocolSpec n) → ℝ≥0∞ :=
  combineDraw (m := fun _ => ℝ≥0∞) oracleRoles (C.gruenZeroCheckReductionProtocolSpec n)
    (fun _ => OracleProtocolSpec.done) (C.gruenZeroCheckReductionRbrError n) fun _ _ => 0

/-- The round-by-round error of `gruenZeroCheck` is at most the larger of `n / |R|`, the error at
`τ`, and `deg / |R|`, the error at the challenge of every round. -/
theorem gruenZeroCheckRbrError_le (n : ℕ)
    (c : ChallengeNode oracleRoles (C.gruenZeroCheckProtocolSpec n)) :
    C.gruenZeroCheckRbrError n c ≤
      max (((n : ℝ≥0) / Fintype.card R : ℝ≥0) : ℝ≥0∞)
        (((deg : ℝ≥0) / Fintype.card R : ℝ≥0) : ℝ≥0∞) :=
  combineDraw_le oracleRoles _ _ _ _ (C.gruenZeroCheckReductionRbrError_le n)
    (fun _ _ => bot_le) c

open FreeM in
/-- **The error along a path of `gruenZeroCheck`.** The errors along every path sum to at most
`n / |R| + n * deg / |R|`: those of the reduction do
(`sum_challengeNodesOn_gruenZeroCheckReductionRbrError_le`), and the final check has no
challenges. -/
theorem sum_challengeNodesOn_gruenZeroCheckRbrError_le (n : ℕ)
    (path : Path (C.gruenZeroCheckProtocolSpec n)) :
    ∑ c ∈ challengeNodesOn oracleRoles (C.gruenZeroCheckProtocolSpec n) path,
        C.gruenZeroCheckRbrError n c ≤
      (((n : ℝ≥0) / Fintype.card R : ℝ≥0) : ℝ≥0∞) +
        (n : ℝ≥0∞) * (((deg : ℝ≥0) / Fintype.card R : ℝ≥0) : ℝ≥0∞) := by
  rw [gruenZeroCheckRbrError, sum_challengeNodesOn_combineDraw]
  obtain ⟨⟩ := (Path.split _ _ path).2
  rw [challengeNodesOn_pure, Finset.sum_empty, add_zero]
  exact C.sum_challengeNodesOn_gruenZeroCheckReductionRbrError_le n _

end Codec

namespace Summand

variable {R : Type} [CommRing R] [DecidableEq R] {degG : ℕ} (G : Summand R degG)

/-! ### Drawing the point of the `eq` weight -/

/-- **The step that draws the point of the `eq` weight for the Gruen summand**, as a `Choreo`
script on the claim `g` about `G` with `k` variables left and input oracles `o`. The verifier
sends a single challenge, a point `τ : Fin k → R`, and the step outputs the claim
`((0, (g, τ)), o)` about `G.eqFactored`, which states `∑ y, eq(τ, y) G(y) = 0` over the cube
(`mem_eqFactored_language_iff_eqWeighted`). The oracles pass through unchanged, and the prover
sends nothing. The prover's private state has type `W`, which defaults to `Unit`, and the prover
hands it on unchanged. -/
def drawEqFactoredPoint (k : ℕ) (W : Type := Unit) :
    Choreo.OracleScript (G.Stmt k) (G.Oracle k) (R × G.eqFactored.Stmt k)
      (G.eqFactored.Oracle k) (eqPointProtocolSpec R k) W W :=
  protocol
    input g, oracles o
    verifier sends challenge τ : Fin k → R
    output ((0 : R), (g, τ)), oracles o

/-- On the challenge `τ`, `drawEqFactoredPoint` makes no checks and outputs the claim
`((0, (g, τ)), o)`. -/
@[simp]
theorem eval_drawEqFactoredPoint (k : ℕ) (W : Type) (g : G.Stmt k) (o : (G.Oracle k).Data)
    (τ : Fin k → R) :
    (G.drawEqFactoredPoint k W g).eval o ⟨τ, ⟨⟩⟩ = ([], ((0 : R), (g, τ)), o) :=
  rfl

/-- **The verifier of `drawEqFactoredPoint` does not depend on the prover state**: the scripts
for different `W` differ only in the prover's private state, which the verifier never reads. -/
theorem oracleVerifier_drawEqFactoredPoint (k : ℕ) (W : Type) :
    Choreo.oracleVerifier (G.drawEqFactoredPoint k W) =
      Choreo.oracleVerifier (G.drawEqFactoredPoint k) :=
  rfl

/-- **Perfect completeness of `drawEqFactoredPoint`**, for every invariant `inv` of `G`: from a
claim that `G` vanishes on the cube and a prover state `w` that satisfies `inv`, every honest run
makes the verifier accept, the output claim `((0, (g, τ)), o)` about `G.eqFactored` is true, and
the prover hands on `w`. Every term of `∑ y, eq(τ, y) G(y)` is zero
(`mem_eqFactored_language`). -/
theorem drawEqFactoredPoint_perfectlyComplete (k : ℕ) {W : Type}
    (inv : (k : ℕ) → G.Stmt k → (G.Oracle k).Data → W → Prop) :
    Choreo.PerfectlyComplete (G.drawEqFactoredPoint k W) (G.zeroCheckRelation inv k)
      (G.eqFactored.relation (fun k x o w => inv k x.1 o w) k) := by
  rintro ⟨g, o⟩ w ⟨hzero, hw⟩ obs hobs
  simp only [Choreo.jointRun, drawEqFactoredPoint, Choreo.withInputOracles,
    Choreo.jointRunAux_challenge, Choreo.jointRunAux_finish, pure_bind, simulateQ_pure,
    support_bind, support_pure, Set.mem_iUnion, Set.mem_singleton_iff, exists_prop,
    Choreo.VerifierComp.eval_monadPure] at hobs
  obtain ⟨τ, -, rfl⟩ := hobs
  refine ⟨rfl, ?_, hw⟩
  refine (G.mem_eqFactored_language 0 g τ o).mpr ?_
  exact Finset.sum_eq_zero fun y _ => by
    rw [show (G.poly g o).val.eval ((![0, 1] : Fin 2 → R) ∘ y) = 0 from hzero y, mul_zero]

/-- **`drawEqFactoredPoint` is a generator batch** for the eq generator on `{0, 1}^k`
(`CoreDefinitions.eqGenerator`), with the error vector of `isGeneratorBatch_drawEqPoint`: the
values of `G.poly g o` on the cube. The output claim about `G.eqFactored` is the claim about
`G.eqWeighted` with scalar `1` (`mem_eqFactored_language_iff_eqWeighted`). -/
theorem isGeneratorBatch_drawEqFactoredPoint (k : ℕ) :
    Batching.IsGeneratorBatch (CoreDefinitions.eqGenerator R k) (G.drawEqFactoredPoint k)
      (G.zeroCheckLanguage k) (G.eqFactored.language k) := by
  rintro ⟨g, o⟩ hfalse
  obtain ⟨v, hv, horthogonal⟩ := G.isGeneratorBatch_drawEqPoint k (g, o) hfalse
  exact ⟨v, hv, fun τ hτ =>
    horthogonal τ ((G.mem_eqFactored_language_iff_eqWeighted 0 g τ o).mp hτ)⟩

/-- **Round-by-round soundness of `drawEqFactoredPoint`**, with error `k / |R|` at its one
challenge node, when `R` is a finite integral domain and `τ` is drawn uniformly from `R^k`
(`eqPointDraw`). The step is a generator batch for the eq generator
(`isGeneratorBatch_drawEqFactoredPoint`), and the Schwartz–Zippel bound of the eq generator
(`CoreDefinitions.prob_dotProduct_eqGenerator_eq_zero_le`) is the error of the challenge
(`Batching.IsGeneratorBatch.rbrSoundness`). -/
theorem drawEqFactoredPoint_rbrSoundnessUsing [IsDomain R] [Fintype R] [SampleableType R] (k : ℕ) :
    (Choreo.oracleVerifier (G.drawEqFactoredPoint k)).rbrSoundnessUsing (G.zeroCheckLanguage k)
      (G.eqFactored.language k) ⟨eqPointDraw R k⟩
      (fun _ => (((k : ℝ≥0) / Fintype.card R : ℝ≥0) : ℝ≥0∞)) := by
  rw [← uniformDraw_eqPointProtocolSpec]
  refine (G.isGeneratorBatch_drawEqFactoredPoint k).rbrSoundness fun v hv => ?_
  rw [ENNReal.coe_div (by simp), ENNReal.coe_natCast, ENNReal.coe_natCast]
  exact CoreDefinitions.prob_dotProduct_eqGenerator_eq_zero_le v hv

/-! ### The reduction -/

section Reduction

variable (C : Codec R degG)

section Defs

variable [Nontrivial R]

/-- **The zero-check reduction with Gruen's rounds.** On a claim about `G` with `n` variables
left, `drawEqFactoredPoint` draws `τ` and reduces the claim that `G` vanishes on the cube to the
claim `∑ y, eq(τ, y) G(y) = 0` about `G.eqFactored`. The weighted loop with the codec `C` then
reduces it to the final claim `G(r) = t` (`mem_eqFactored_language_zero`). Each round checks
Gruen's rule on a polynomial of degree at most `degG`. The reduction does not check the final claim:
`gruenZeroCheck` runs the final check after it. The prover's private state has type `W`, which
defaults to `Unit`. -/
def gruenZeroCheckReduction (n : ℕ) (W : Type := Unit) :
    Choreo.OracleScript (G.Stmt n) (G.Oracle n) (R × G.eqFactored.Stmt 0)
      (G.eqFactored.Oracle 0) (C.gruenZeroCheckReductionProtocolSpec n) W W :=
  protocol
    input g
    run G.drawEqFactoredPoint n W
    run G.eqFactored.sumcheckWith C n W

/-- `gruenZeroCheckReduction` is `drawEqFactoredPoint` bound to the weighted loop over
`G.eqFactored`, by definition. -/
theorem gruenZeroCheckReduction_eq_bind (n : ℕ) (W : Type) :
    G.gruenZeroCheckReduction C n W =
      fun g => (G.drawEqFactoredPoint n W g).bind (G.eqFactored.sumcheckWith C n W) :=
  rfl

/-- **Perfect completeness of `gruenZeroCheckReduction`**, when the codec is lawful for Gruen's
rule at every `α`, for every type `W` of prover state and every invariant `inv` of `G` that fixing
a variable keeps. It composes `drawEqFactoredPoint_perfectlyComplete` and
`WeightedSummand.sumcheckWith_perfectlyComplete` over `G.eqFactored`, whose invariant
`IsFixInvariant.eqFactored` gives. -/
theorem gruenZeroCheckReduction_perfectlyComplete (hC : ∀ α : R, C.Lawful (Rule.gruen α))
    (n : ℕ) {W : Type} (inv : (k : ℕ) → G.Stmt k → (G.Oracle k).Data → W → Prop)
    (hinv : G.IsFixInvariant inv) :
    Choreo.PerfectlyComplete (G.gruenZeroCheckReduction C n W) (G.zeroCheckRelation inv n)
      (G.eqFactored.relation (fun k x o w => inv k x.1 o w) 0) :=
  Choreo.PerfectlyComplete.bind (G.drawEqFactoredPoint_perfectlyComplete n inv)
    (G.eqFactored.sumcheckWith_perfectlyComplete C n (fun _ => G.eqFactored_lawful_of_gruen C hC) _
      hinv.eqFactored)

/-- **Completeness of `gruenZeroCheckReduction` on the true claims**, when the codec is lawful for
Gruen's rule at every `α`, with error `0` for every challenge oracle `oracle`: from a claim that
`G` vanishes on the cube, the verifier accepts and the final claim about `G.eqFactored` is true.
It is `gruenZeroCheckReduction_perfectlyComplete` with the invariant `⊤`. -/
theorem gruenZeroCheckReduction_completeness (hC : ∀ α : R, C.Lawful (Rule.gruen α)) (n : ℕ)
    (oracle : StatefulOracle unifSpec
      (challengeSpec oracleRoles (C.gruenZeroCheckReductionProtocolSpec n))) :
    (Choreo.oracleReduction (G.gruenZeroCheckReduction C n)).completeness oracle
      {q | q.1 ∈ G.zeroCheckLanguage n} {q | q.1 ∈ G.eqFactored.language 0} 0 := by
  have h := (G.gruenZeroCheckReduction_perfectlyComplete C hC n (W := Unit) ⊤
    IsFixInvariant.top).completeness oracle
  rwa [zeroCheckRelation_top, show G.eqFactored.relation
    (fun k x o w => (⊤ : (k : ℕ) → G.Stmt k → (G.Oracle k).Data → Unit → Prop) k x.1 o w) 0 =
      {q | q.1 ∈ G.eqFactored.language 0} from G.eqFactored.relation_top 0] at h

end Defs

section Soundness

variable [IsDomain R] [Fintype R] [SampleableType R]

/-- **Round-by-round soundness of `gruenZeroCheckReduction`**, for every codec, with the error
`C.gruenZeroCheckReductionRbrError n`: `n / |R|` at `τ` and `degG / |R|` at the challenge of
every round (`Codec.gruenZeroCheckReductionRbrError_le`), when `R` is a finite integral domain and
the challenges are uniform. It composes `drawEqFactoredPoint_rbrSoundnessUsing` and
`WeightedSummand.sumcheckWith_rbrSoundness` with `Choreo.rbrSoundnessUsing_bind`. -/
theorem gruenZeroCheckReduction_rbrSoundness (n : ℕ) :
    (Choreo.oracleVerifier (G.gruenZeroCheckReduction C n)).rbrSoundness (G.zeroCheckLanguage n)
      (G.eqFactored.language 0)
      (C.gruenZeroCheckReductionRbrError n) := by
  have h := Choreo.rbrSoundnessUsing_bind (G.drawEqFactoredPoint n) (G.eqFactored.sumcheckWith C n)
    (G.drawEqFactoredPoint_rbrSoundnessUsing n) (G.eqFactored.sumcheckWith_rbrSoundness C n)
  rw [gruenZeroCheckReduction_eq_bind, Choreo.rbrSoundness_iff_uniformDraw,
    Choreo.uniformDraw_append, uniformDraw_eqPointProtocolSpec]
  unfold Codec.gruenZeroCheckReductionRbrError
  exact h

/-- **Soundness of `gruenZeroCheckReduction`**, for every codec, with error
`n / |R| + n * degG / |R|`, when `R` is a finite integral domain and the challenges are uniform:
on a claim about a summand `G` that does not vanish on the cube, every prover makes the verifier
output a true final claim about `G.eqFactored` with at most this probability
(`Codec.sum_challengeNodesOn_gruenZeroCheckReductionRbrError_le`). -/
theorem gruenZeroCheckReduction_nonAdaptiveSoundness (n : ℕ) :
    (Choreo.oracleVerifier (G.gruenZeroCheckReduction C n)).nonAdaptiveSoundness
      (.ofStateless ⟨Choreo.uniformDraw (C.gruenZeroCheckReductionProtocolSpec n)⟩)
      (G.zeroCheckLanguage n) (G.eqFactored.language 0)
      ((((n : ℝ≥0) / Fintype.card R : ℝ≥0) : ℝ≥0∞) +
        (n : ℝ≥0∞) * (((degG : ℝ≥0) / Fintype.card R : ℝ≥0) : ℝ≥0∞)) :=
  Choreo.nonAdaptiveSoundness_of_rbrSoundnessUsing_le (G.gruenZeroCheckReduction_rbrSoundness C n)
    (C.sum_challengeNodesOn_gruenZeroCheckReductionRbrError_le n)

/-- **Round-by-round knowledge soundness of `gruenZeroCheckReduction`**, for every codec, with
witness `Unit` and the errors of `gruenZeroCheckReduction_rbrSoundness`. It composes the
round-by-round soundness of `drawEqFactoredPoint`
(`Choreo.rbrKnowledgeSoundnessUsing_of_rbrSoundnessUsing`) and
`WeightedSummand.sumcheckWith_rbrKnowledgeSoundness` with `Choreo.rbrKnowledgeSoundnessUsing_bind`.
-/
theorem gruenZeroCheckReduction_rbrKnowledgeSoundness (n : ℕ) :
    (Choreo.oracleVerifier (G.gruenZeroCheckReduction C n)).rbrKnowledgeSoundness
      (fun g (_ : Unit) => g ∈ G.zeroCheckLanguage n)
      (fun _ _ out (_ : Unit) => out ∈ G.eqFactored.language 0)
      (C.gruenZeroCheckReductionRbrError n) := by
  have h := Choreo.rbrKnowledgeSoundnessUsing_bind (G.drawEqFactoredPoint n)
    (G.eqFactored.sumcheckWith C n)
    (Choreo.rbrKnowledgeSoundnessUsing_of_rbrSoundnessUsing
      (G.drawEqFactoredPoint_rbrSoundnessUsing n))
    (G.eqFactored.sumcheckWith_rbrKnowledgeSoundness C n)
  rw [gruenZeroCheckReduction_eq_bind, Choreo.rbrKnowledgeSoundness_iff_uniformDraw,
    Choreo.uniformDraw_append, uniformDraw_eqPointProtocolSpec]
  unfold Codec.gruenZeroCheckReductionRbrError
  exact h

end Soundness

end Reduction

/-! ### The zero-check -/

section ZeroCheck

variable (C : Codec R degG) (E : G.FinalEval)

section Defs

variable [Nontrivial R]

/-- **The zero-check with Gruen's rounds**, `G.gruenZeroCheck C E n W`: the reduction
`G.gruenZeroCheckReduction C n W`, then the final check `E.eqFactored.finalCheck W`, which runs
the program `E` of `G` and compares its result with the target. The block outputs `()` with no
oracles. The prover's private state has type `W`, which defaults to `Unit`. -/
def gruenZeroCheck (n : ℕ) (W : Type := Unit) :
    Choreo.OracleScript (G.Stmt n) (G.Oracle n) Unit OracleBundle.empty
      (C.gruenZeroCheckProtocolSpec n) W W :=
  protocol
    input g
    run G.gruenZeroCheckReduction C n W
    run E.eqFactored.finalCheck W

/-- `gruenZeroCheck` is the reduction bound to the final check of `G.eqFactored`, by
definition. -/
theorem gruenZeroCheck_eq_bind (n : ℕ) (W : Type) :
    G.gruenZeroCheck C E n W =
      fun g => (G.gruenZeroCheckReduction C n W g).bind (E.eqFactored.finalCheck W) :=
  rfl

/-- **Perfect completeness of `gruenZeroCheck`**, when the codec is lawful for Gruen's rule at
every `α`, for every type `W` of prover state and every invariant `inv` of `G` that fixing a
variable keeps: from a claim that `G` vanishes on the cube and a prover state that satisfies
`inv`, every honest run makes the verifier accept. It composes
`gruenZeroCheckReduction_perfectlyComplete` and `FinalEval.finalCheck_perfectlyComplete`, through
`WeightedSummand.relation_zero`. -/
theorem gruenZeroCheck_perfectlyComplete (hC : ∀ α : R, C.Lawful (Rule.gruen α)) (n : ℕ)
    {W : Type} (inv : (k : ℕ) → G.Stmt k → (G.Oracle k).Data → W → Prop)
    (hinv : G.IsFixInvariant inv) :
    Choreo.PerfectlyComplete (G.gruenZeroCheck C E n W) (G.zeroCheckRelation inv n) Set.univ := by
  have h := G.gruenZeroCheckReduction_perfectlyComplete C hC n inv hinv
  rw [WeightedSummand.relation_zero] at h
  exact Choreo.PerfectlyComplete.bind h (E.eqFactored.finalCheck_perfectlyComplete _ _)

/-- **Completeness of `gruenZeroCheck` on the true claims**, when the codec is lawful for Gruen's
rule at every `α`, with error `0` for every challenge oracle `oracle`: from a claim that `G`
vanishes on the cube, the verifier accepts (`gruenZeroCheck_perfectlyComplete` with the invariant
`⊤`). -/
theorem gruenZeroCheck_completeness (hC : ∀ α : R, C.Lawful (Rule.gruen α)) (n : ℕ)
    (oracle : StatefulOracle unifSpec
      (challengeSpec oracleRoles (C.gruenZeroCheckProtocolSpec n))) :
    (Choreo.oracleReduction (G.gruenZeroCheck C E n)).completeness oracle
      {q | q.1 ∈ G.zeroCheckLanguage n} Set.univ 0 := by
  have h := (G.gruenZeroCheck_perfectlyComplete C E hC n (W := Unit) ⊤
    IsFixInvariant.top).completeness oracle
  rwa [zeroCheckRelation_top] at h

/-- **Completeness of the zero-check with the codec `omitCoeff 0`**, with error `0` for every
challenge oracle: the prover leaves out the constant coefficient of every round polynomial, the
verifier recovers it from the claim, and on a claim that `G` vanishes on the cube the verifier
accepts. `omitCoeff 0` is lawful for Gruen's rule (`Codec.omitCoeff_zero_lawful_gruen`). -/
theorem gruenZeroCheck_omitCoeff_zero_completeness (n : ℕ)
    (oracle : StatefulOracle unifSpec
      (challengeSpec oracleRoles
        ((Codec.omitCoeff 0 : Codec R degG).gruenZeroCheckProtocolSpec n))) :
    (Choreo.oracleReduction (G.gruenZeroCheck (Codec.omitCoeff 0) E n)).completeness oracle
      {q | q.1 ∈ G.zeroCheckLanguage n} Set.univ 0 :=
  G.gruenZeroCheck_completeness _ E Codec.omitCoeff_zero_lawful_gruen n oracle

end Defs

section Soundness

variable [IsDomain R] [Fintype R] [SampleableType R]

/-- **Round-by-round soundness of `gruenZeroCheck`**, for every codec, with the error
`C.gruenZeroCheckRbrError n`: `n / |R|` at `τ` and `degG / |R|` at the challenge of every round
(`Codec.gruenZeroCheckRbrError_le`), when `R` is a finite integral domain and the challenges are
uniform. It composes `gruenZeroCheckReduction_rbrSoundness` and
`FinalEval.finalCheck_rbrSoundnessUsing` with `Choreo.rbrSoundnessUsing_bind`, through
`WeightedSummand.language_zero`. -/
theorem gruenZeroCheck_rbrSoundness (n : ℕ) :
    (Choreo.oracleVerifier (G.gruenZeroCheck C E n)).rbrSoundness (G.zeroCheckLanguage n)
      Set.univ
        (C.gruenZeroCheckRbrError n) := by
  have h₁ := G.gruenZeroCheckReduction_rbrSoundness C n
  rw [WeightedSummand.language_zero] at h₁
  have h := Choreo.rbrSoundnessUsing_bind (G.gruenZeroCheckReduction C n) E.eqFactored.finalCheck h₁
    (E.eqFactored.finalCheck_rbrSoundnessUsing _)
  rw [gruenZeroCheck_eq_bind, Choreo.rbrSoundness_iff_uniformDraw, Choreo.uniformDraw_append
    (C.gruenZeroCheckReductionProtocolSpec n),
    uniformDraw_done]
  unfold Codec.gruenZeroCheckRbrError
  exact h

/-- **Soundness of `gruenZeroCheck`**, for every codec, with error `n / |R| + n * degG / |R|`, when
`R` is a finite integral domain and the challenges are uniform: on a claim about a summand `G`
that does not vanish on the cube, every prover makes the verifier accept with at most this
probability (`Codec.sum_challengeNodesOn_gruenZeroCheckRbrError_le`). -/
theorem gruenZeroCheck_nonAdaptiveSoundness (n : ℕ) :
    (Choreo.oracleVerifier (G.gruenZeroCheck C E n)).nonAdaptiveSoundness
      (.ofStateless ⟨Choreo.uniformDraw (C.gruenZeroCheckProtocolSpec n)⟩)
      (G.zeroCheckLanguage n) Set.univ
      ((((n : ℝ≥0) / Fintype.card R : ℝ≥0) : ℝ≥0∞) +
        (n : ℝ≥0∞) * (((degG : ℝ≥0) / Fintype.card R : ℝ≥0) : ℝ≥0∞)) :=
  Choreo.nonAdaptiveSoundness_of_rbrSoundnessUsing_le (G.gruenZeroCheck_rbrSoundness C E n)
    (C.sum_challengeNodesOn_gruenZeroCheckRbrError_le n)

/-- **Round-by-round knowledge soundness of `gruenZeroCheck`**, for every codec, with witness
`Unit` and the errors of `gruenZeroCheck_rbrSoundness`. The input relation holds at `(g, ())`
when `G` vanishes on the cube for the claim `g`, and every output is valid. -/
theorem gruenZeroCheck_rbrKnowledgeSoundness (n : ℕ) :
    (Choreo.oracleVerifier (G.gruenZeroCheck C E n)).rbrKnowledgeSoundness
      (fun g (_ : Unit) => g ∈ G.zeroCheckLanguage n) (fun _ _ out (_ : Unit) => out ∈ Set.univ)
      (C.gruenZeroCheckRbrError n) := by
  have h₁ := G.gruenZeroCheckReduction_rbrKnowledgeSoundness C n
  rw [WeightedSummand.language_zero] at h₁
  have h := Choreo.rbrKnowledgeSoundnessUsing_bind (G.gruenZeroCheckReduction C n)
    E.eqFactored.finalCheck h₁
    (Choreo.rbrKnowledgeSoundnessUsing_of_rbrSoundnessUsing
      (E.eqFactored.finalCheck_rbrSoundnessUsing _))
  rw [gruenZeroCheck_eq_bind, Choreo.rbrKnowledgeSoundness_iff_uniformDraw,
    Choreo.uniformDraw_append (C.gruenZeroCheckReductionProtocolSpec n),
    uniformDraw_done]
  unfold Codec.gruenZeroCheckRbrError
  exact h

end Soundness

end ZeroCheck

end Summand

end Sumcheck
