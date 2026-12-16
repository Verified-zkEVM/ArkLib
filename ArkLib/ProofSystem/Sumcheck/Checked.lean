/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import ArkLib.ProofSystem.Sumcheck.Loop
public import ArkLib.ProofSystem.Sumcheck.FinalEval
public import ArkLib.ProofSystem.Sumcheck.ZeroCheck

/-!
# Sum-check with its final check, and the zero-check

This module closes two reductions with the final check (`FinalEval.finalCheck`): the Sum-check
loop (`Summand.sumcheck`) and the zero-check reduction (`Summand.zeroCheckReduction`). Both blocks
are `protocol` blocks of `run` lines, and each `run` line binds the script before it to the next
one with `Choreo.bind`.

Notation:

* `S : Summand R deg` is a summand, the polynomial whose sum Sum-check proves.
* `D : Fin d → R` is the grid: Sum-check sums the summand over the points `D ∘ x`, for
  `x : Fin k → Fin d`.
* `E : S.FinalEval` (or `E : G.FinalEval`) is a query program that computes the constant summand
  of a final claim from queries to its oracles.
* `G : Summand R degG` is the summand of a zero-check, which claims that `G` vanishes on the cube.

```
-- S.checkedSumcheck D E n W
protocol
  input c
  run S.sumcheck D n W
  run E.finalCheck W

-- G.zeroCheck E n W
protocol
  input g
  run G.zeroCheckReduction n W
  run E.eqWeighted.finalCheck W
```

`S.checkedSumcheck D E n` decides a claim about the summand `S` with `n` variables left: the loop
reduces it to a final claim, and the final check computes the constant summand with the query
program `E` and compares it with the target. `G.zeroCheck E n` decides the claim that `G`
vanishes on the cube `{0, 1}ⁿ`: the zero-check reduction draws `τ` and runs Sum-check over
`G.eqWeighted`, and the final check decides the final claim with the program `E.eqWeighted`
(`zeroCheck_eq_bind`). The closed forms need the program `E`. A summand without one can still run
the loop or the zero-check reduction and leave the final claim to a later stage.

Every security theorem composes those of the parts with the theorems about `Choreo.bind`:
`Choreo.PerfectlyComplete.bind`, `Choreo.rbrSoundnessUsing_bind` and
`Choreo.rbrKnowledgeSoundnessUsing_bind`. The round-by-round errors are `combineDraw` of the errors
of the parts (`checkedSumcheckRbrError`, `zeroCheckRbrError`). The final check adds error `0`.
Separate lemmas bound the errors at every challenge and sum them along every path, and soundness
follows from `Choreo.nonAdaptiveSoundness_of_rbrSoundnessUsing_le`.

## Main definitions

* `Sumcheck.checkedSumcheckProtocolSpec`, `Sumcheck.zeroCheckProtocolSpec`: the
  protocol specs of the two blocks.
* `Sumcheck.checkedSumcheckRbrError`, `Sumcheck.zeroCheckRbrError`: their
  round-by-round errors.
* `Sumcheck.Summand.checkedSumcheck`: the Sum-check loop followed by the final check.
* `Sumcheck.Summand.zeroCheck`: the zero-check reduction followed by the final check of
  `G.eqWeighted`.

## Main statements

* `Sumcheck.Summand.checkedSumcheck_perfectlyComplete`,
  `Sumcheck.Summand.checkedSumcheck_completeness`: `checkedSumcheck` is perfectly
  complete.
* `Sumcheck.Summand.checkedSumcheck_rbrSoundness`,
  `Sumcheck.Summand.checkedSumcheck_nonAdaptiveSoundness`,
  `Sumcheck.Summand.checkedSumcheck_rbrKnowledgeSoundness`: `checkedSumcheck` is
  round-by-round sound with error at most `deg / |R|` at every challenge, sound with error
  `n * deg / |R|`, and round-by-round knowledge sound with witness `Unit`.
* `Sumcheck.Summand.zeroCheck_perfectlyComplete`,
  `Sumcheck.Summand.zeroCheck_completeness`: `zeroCheck` is perfectly complete.
* `Sumcheck.Summand.zeroCheck_rbrSoundness`,
  `Sumcheck.Summand.zeroCheck_nonAdaptiveSoundness`,
  `Sumcheck.Summand.zeroCheck_rbrKnowledgeSoundness`: `zeroCheck` is round-by-round
  sound with error `n / |R|` at `τ` and `(degG + 1) / |R|` at the challenge of every round, sound
  with error `n / |R| + n * (degG + 1) / |R|`, and round-by-round knowledge sound with witness
  `Unit`.

## Implementation notes

* **The grid of the zero-check.** `zeroCheck` takes no grid. `drawEqPoint` outputs a claim about
  `G.eqWeighted` over the grid `![0, 1]`, on which the weight `eq(τ, y)` is the Boolean `eq`
  polynomial, and Sum-check runs over that grid.
* **Uniform challenges.** The samplers are `Choreo.uniformDraw` of the protocols. On the final
  check it is `FinalEval.finalCheckDraw` (`uniformDraw_done`), the sampler of its soundness
  theorem.
-/

@[expose] public section

namespace Sumcheck

open scoped ENNReal NNReal Interactive.Choreo.ProtocolNotation
open CPoly CompPoly Interactive Interaction OracleComp PFunctor FreeM

/-! ### Protocols and errors -/

section Protocol

variable (R : Type) [CommSemiring R] (deg : ℕ)

/-- **The protocol spec of `checkedSumcheck`**: the `n` rounds of the Sum-check loop, then the final
check, which has no moves. -/
abbrev checkedSumcheckProtocolSpec (n : ℕ) : OracleProtocolSpec :=
  FreeM.append (sumcheckProtocolSpec R deg n) fun _ => OracleProtocolSpec.done

/-- **The protocol spec of `zeroCheck`**: the protocol spec of the zero-check reduction, which draws
`τ : Fin n → R` and runs the `n` rounds over the weighted summand, of degree `deg + 1`, then the
final check, which has no moves. -/
abbrev zeroCheckProtocolSpec (n : ℕ) : OracleProtocolSpec :=
  FreeM.append (zeroCheckReductionProtocolSpec R deg n) fun _ => OracleProtocolSpec.done

/-- The uniform sampler of the protocol with no moves is `FinalEval.finalCheckDraw`: neither
draws anything. -/
theorem uniformDraw_done :
    Choreo.uniformDraw OracleProtocolSpec.done = Summand.FinalEval.finalCheckDraw := by
  funext c
  exact c.val.elim

variable [Fintype R]

/-- **The round-by-round error of `checkedSumcheck`**: the error `sumcheckRbrError` of the loop,
`deg / |R|` at the challenge of every round. The final check has no challenges. It is
noncomputable only because the error is a real number. -/
noncomputable def checkedSumcheckRbrError (n : ℕ) :
    ChallengeNode oracleRoles (checkedSumcheckProtocolSpec R deg n) → ℝ≥0∞ :=
  combineDraw (m := fun _ => ℝ≥0∞) oracleRoles (sumcheckProtocolSpec R deg n)
    (fun _ => OracleProtocolSpec.done) (sumcheckRbrError R deg n) fun _ _ => 0

/-- The round-by-round error of `checkedSumcheck` is at most `deg / |R|` at every challenge. -/
theorem checkedSumcheckRbrError_le (n : ℕ)
    (c : ChallengeNode oracleRoles (checkedSumcheckProtocolSpec R deg n)) :
    checkedSumcheckRbrError R deg n c ≤ (((deg : ℝ≥0) / Fintype.card R : ℝ≥0) : ℝ≥0∞) :=
  combineDraw_le oracleRoles _ _ _ _ (sumcheckRbrError_le R deg n) (fun _ _ => bot_le) c

/-- **The error along a path of `checkedSumcheck`.** The errors along every path sum to at most
`n * deg / |R|`: those of the loop do (`sum_challengeNodesOn_sumcheckRbrError_le`), and the final
check has no challenges. -/
theorem sum_challengeNodesOn_checkedSumcheckRbrError_le (n : ℕ)
    (path : Path (checkedSumcheckProtocolSpec R deg n)) :
    ∑ c ∈ challengeNodesOn oracleRoles (checkedSumcheckProtocolSpec R deg n) path,
        checkedSumcheckRbrError R deg n c ≤
      (n : ℝ≥0∞) * (((deg : ℝ≥0) / Fintype.card R : ℝ≥0) : ℝ≥0∞) := by
  rw [checkedSumcheckRbrError, sum_challengeNodesOn_combineDraw]
  obtain ⟨⟩ := (Path.split _ _ path).2
  rw [challengeNodesOn_pure, Finset.sum_empty, add_zero]
  exact sum_challengeNodesOn_sumcheckRbrError_le R deg n _

/-- **The round-by-round error of `zeroCheck`**: the error `zeroCheckReductionRbrError` of the
zero-check reduction, which is `n / |R|` at the challenge `τ` and `(deg + 1) / |R|` at the
challenge of every round. The final check has no challenges. It is noncomputable only because the
error is a real number. -/
noncomputable def zeroCheckRbrError (n : ℕ) :
    ChallengeNode oracleRoles (zeroCheckProtocolSpec R deg n) → ℝ≥0∞ :=
  combineDraw (m := fun _ => ℝ≥0∞) oracleRoles (zeroCheckReductionProtocolSpec R deg n)
    (fun _ => OracleProtocolSpec.done) (zeroCheckReductionRbrError R deg n) fun _ _ => 0

/-- The round-by-round error of `zeroCheck` is at most the larger of `n / |R|`, the error at `τ`,
and `(deg + 1) / |R|`, the error at the challenge of every round. -/
theorem zeroCheckRbrError_le (n : ℕ)
    (c : ChallengeNode oracleRoles (zeroCheckProtocolSpec R deg n)) :
    zeroCheckRbrError R deg n c ≤
      max (((n : ℝ≥0) / Fintype.card R : ℝ≥0) : ℝ≥0∞)
        ((((deg + 1 : ℕ) : ℝ≥0) / Fintype.card R : ℝ≥0) : ℝ≥0∞) :=
  combineDraw_le oracleRoles _ _ _ _ (zeroCheckReductionRbrError_le R deg n)
    (fun _ _ => bot_le) c

/-- **The error along a path of `zeroCheck`.** The errors along every path sum to at most
`n / |R| + n * (deg + 1) / |R|`: those of the zero-check reduction do
(`sum_challengeNodesOn_zeroCheckReductionRbrError_le`), and the final check has no challenges. -/
theorem sum_challengeNodesOn_zeroCheckRbrError_le (n : ℕ)
    (path : Path (zeroCheckProtocolSpec R deg n)) :
    ∑ c ∈ challengeNodesOn oracleRoles (zeroCheckProtocolSpec R deg n) path,
        zeroCheckRbrError R deg n c ≤
      (((n : ℝ≥0) / Fintype.card R : ℝ≥0) : ℝ≥0∞) +
        (n : ℝ≥0∞) * ((((deg + 1 : ℕ) : ℝ≥0) / Fintype.card R : ℝ≥0) : ℝ≥0∞) := by
  rw [zeroCheckRbrError, sum_challengeNodesOn_combineDraw]
  obtain ⟨⟩ := (Path.split _ _ path).2
  rw [challengeNodesOn_pure, Finset.sum_empty, add_zero]
  exact sum_challengeNodesOn_zeroCheckReductionRbrError_le R deg n _

end Protocol

namespace Summand

/-! ### Sum-check with its final check -/

section Checked

variable {R : Type} [CommSemiring R] [DecidableEq R] {deg : ℕ} (S : Summand R deg)
  {d : ℕ} (D : Fin d → R) (E : S.FinalEval)

section Defs

variable [Nontrivial R]

/-- **Sum-check with its final check**, `S.checkedSumcheck D E n W`. On a claim about `S` with
`n` variables left, the loop `S.sumcheck D n W` reduces the claim to a final claim, and the final
check `E.finalCheck W` decides it. It needs the query program `E : S.FinalEval`, which evaluates
the final summand from oracle queries: the final check runs it and checks that its value is the
target. The block outputs `()` with no oracles. The prover's private state has type `W`, which
defaults to `Unit`. -/
def checkedSumcheck (n : ℕ) (W : Type := Unit) :
    Choreo.OracleScript (R × S.Stmt n) (S.Oracle n) Unit OracleBundle.empty
      (checkedSumcheckProtocolSpec R deg n) W W :=
  protocol
    input c
    run S.sumcheck D n W
    run E.finalCheck W

/-- `checkedSumcheck` is the loop bound to the final check, by definition. -/
theorem checkedSumcheck_eq_bind (n : ℕ) (W : Type) :
    S.checkedSumcheck D E n W = fun c => (S.sumcheck D n W c).bind (E.finalCheck W) :=
  rfl

/-- **Perfect completeness of `checkedSumcheck`**, for every type `W` of prover state and every
invariant `inv` that fixing a variable keeps: from a true claim with `n` variables left and a
prover state that satisfies `inv`, every honest run makes the verifier accept. It composes
`sumcheck_perfectlyComplete` and `FinalEval.finalCheck_perfectlyComplete`. -/
theorem checkedSumcheck_perfectlyComplete (n : ℕ) {W : Type}
    (inv : (k : ℕ) → S.Stmt k → (S.Oracle k).Data → W → Prop) (hinv : S.IsFixInvariant inv) :
    Choreo.PerfectlyComplete (S.checkedSumcheck D E n W) (S.relation D inv n) Set.univ :=
  Choreo.PerfectlyComplete.bind (S.sumcheck_perfectlyComplete D n inv hinv)
    (E.finalCheck_perfectlyComplete D inv)

/-- **Completeness of `checkedSumcheck` on the true claims**, with error `0` for every challenge
oracle `oracle`: from a true claim with `n` variables left, the verifier accepts. It is
`checkedSumcheck_perfectlyComplete` with the invariant `⊤` (`relation_top`). -/
theorem checkedSumcheck_completeness (n : ℕ)
    (oracle : StatefulOracle unifSpec
      (challengeSpec oracleRoles (checkedSumcheckProtocolSpec R deg n))) :
    (Choreo.oracleReduction (S.checkedSumcheck D E n)).completeness oracle
      {q | q.1 ∈ S.language D n} Set.univ 0 := by
  have h := (S.checkedSumcheck_perfectlyComplete D E n (W := Unit) ⊤
    IsFixInvariant.top).completeness oracle
  rwa [relation_top] at h

end Defs

section Soundness

variable [IsDomain R] [Fintype R] [SampleableType R]

/-- **Round-by-round soundness of `checkedSumcheck`**, with the error `checkedSumcheckRbrError`,
which is at most `deg / |R|` at every challenge (`checkedSumcheckRbrError_le`), when `R` is a finite
commutative semiring satisfying `IsDomain R` and the challenges are uniform. From a false claim, the
verifier accepts with an output in `Set.univ`, that is, at all, only after a bad challenge. It
composes `sumcheck_rbrSoundness` and `FinalEval.finalCheck_rbrSoundnessUsing` with
`Choreo.rbrSoundnessUsing_bind`. -/
theorem checkedSumcheck_rbrSoundness (n : ℕ) :
    (Choreo.oracleVerifier (S.checkedSumcheck D E n)).rbrSoundness (S.language D n) Set.univ
      (checkedSumcheckRbrError R deg n) := by
  have h := Choreo.rbrSoundnessUsing_bind (S.sumcheck D n) E.finalCheck
    (S.sumcheck_rbrSoundness D n)
    (E.finalCheck_rbrSoundnessUsing D)
  rw [checkedSumcheck_eq_bind, Choreo.rbrSoundness_iff_uniformDraw, Choreo.uniformDraw_append,
    uniformDraw_done]
  unfold checkedSumcheckRbrError
  exact h

/-- **Soundness of `checkedSumcheck`**, with error `n * deg / |R|`, when `R` is a finite integral
domain and the challenges are uniform: on a false claim with `n` variables left, every prover
makes the verifier accept with probability at most `n * deg / |R|`. The errors of
`checkedSumcheck_rbrSoundness` sum to this bound along every path
(`sum_challengeNodesOn_checkedSumcheckRbrError_le`). -/
theorem checkedSumcheck_nonAdaptiveSoundness (n : ℕ) :
    (Choreo.oracleVerifier (S.checkedSumcheck D E n)).nonAdaptiveSoundness
      (.ofStateless ⟨Choreo.uniformDraw (checkedSumcheckProtocolSpec R deg n)⟩) (S.language D n)
      Set.univ ((n : ℝ≥0∞) * (((deg : ℝ≥0) / Fintype.card R : ℝ≥0) : ℝ≥0∞)) :=
  Choreo.nonAdaptiveSoundness_of_rbrSoundnessUsing_le (S.checkedSumcheck_rbrSoundness D E n)
    (sum_challengeNodesOn_checkedSumcheckRbrError_le R deg n)

/-- **Round-by-round knowledge soundness of `checkedSumcheck`**, with witness `Unit` and the errors
of `checkedSumcheck_rbrSoundness`. The input relation holds at `(c, ())` when `c` is a true claim
with `n` variables left, and every output is valid. It composes `sumcheck_rbrKnowledgeSoundness`
and the final check's round-by-round soundness
(`Choreo.rbrKnowledgeSoundnessUsing_of_rbrSoundnessUsing`) with
`Choreo.rbrKnowledgeSoundnessUsing_bind`. -/
theorem checkedSumcheck_rbrKnowledgeSoundness (n : ℕ) :
    (Choreo.oracleVerifier (S.checkedSumcheck D E n)).rbrKnowledgeSoundness
      (fun c (_ : Unit) => c ∈ S.language D n) (fun _ _ out (_ : Unit) => out ∈ Set.univ)
      (checkedSumcheckRbrError R deg n) := by
  have h := Choreo.rbrKnowledgeSoundnessUsing_bind (S.sumcheck D n) E.finalCheck
    (S.sumcheck_rbrKnowledgeSoundness D n)
    (Choreo.rbrKnowledgeSoundnessUsing_of_rbrSoundnessUsing (E.finalCheck_rbrSoundnessUsing D))
  rw [checkedSumcheck_eq_bind, Choreo.rbrKnowledgeSoundness_iff_uniformDraw,
    Choreo.uniformDraw_append, uniformDraw_done]
  unfold checkedSumcheckRbrError
  exact h

end Soundness

end Checked

/-! ### The zero-check -/

section ZeroCheck

variable {R : Type} [CommRing R] [DecidableEq R] {degG : ℕ} (G : Summand R degG)
  (E : G.FinalEval)

section Defs

variable [Nontrivial R]

/-- **The zero-check**, `G.zeroCheck E n W`: the zero-check reduction, then the final check. On
a claim about `G` with `n` variables left, `G.zeroCheckReduction n W` draws `τ`, reduces the claim
that `G` vanishes on the cube to the Sum-check claim `∑ y, eq(τ, y) G(y) = 0` about
`G.eqWeighted`, and runs Sum-check over the grid `![0, 1]` to a final claim. The final check
`E.eqWeighted.finalCheck W` decides that claim. It needs the query program `E : G.FinalEval`,
which evaluates the final summand of `G` from oracle queries; `E.eqWeighted` multiplies it by the
scalar of the claim. The block outputs `()` with no oracles. The prover's private state has type
`W`, which defaults to `Unit`. -/
def zeroCheck (n : ℕ) (W : Type := Unit) :
    Choreo.OracleScript (G.Stmt n) (G.Oracle n) Unit OracleBundle.empty
      (zeroCheckProtocolSpec R degG n) W W :=
  protocol
    input g
    run G.zeroCheckReduction n W
    run E.eqWeighted.finalCheck W

/-- `zeroCheck` is the zero-check reduction bound to the final check of `G.eqWeighted`, by
definition. -/
theorem zeroCheck_eq_bind (n : ℕ) (W : Type) :
    G.zeroCheck E n W = fun g => (G.zeroCheckReduction n W g).bind (E.eqWeighted.finalCheck W) :=
  rfl

/-- **Perfect completeness of `zeroCheck`**, for every type `W` of prover state and every
invariant `inv` of `G` that fixing a variable keeps: from a claim that `G` vanishes on the cube
and a prover state that satisfies `inv`, every honest run makes the verifier accept. It composes
`zeroCheckReduction_perfectlyComplete` and `FinalEval.finalCheck_perfectlyComplete` over
`G.eqWeighted`. -/
theorem zeroCheck_perfectlyComplete (n : ℕ) {W : Type}
    (inv : (k : ℕ) → G.Stmt k → (G.Oracle k).Data → W → Prop) (hinv : G.IsFixInvariant inv) :
    Choreo.PerfectlyComplete (G.zeroCheck E n W) (G.zeroCheckRelation inv n) Set.univ :=
  Choreo.PerfectlyComplete.bind (G.zeroCheckReduction_perfectlyComplete n inv hinv)
    (E.eqWeighted.finalCheck_perfectlyComplete ![0, 1] _)

/-- **Completeness of `zeroCheck` on the true claims**, with error `0` for every challenge oracle
`oracle`: from a claim that `G` vanishes on the cube, the verifier accepts. It is
`zeroCheck_perfectlyComplete` with the invariant `⊤` (`zeroCheckRelation_top`). -/
theorem zeroCheck_completeness (n : ℕ)
    (oracle : StatefulOracle unifSpec
      (challengeSpec oracleRoles (zeroCheckProtocolSpec R degG n))) :
    (Choreo.oracleReduction (G.zeroCheck E n)).completeness oracle
      {q | q.1 ∈ G.zeroCheckLanguage n} Set.univ 0 := by
  have h := (G.zeroCheck_perfectlyComplete E n (W := Unit) ⊤
    IsFixInvariant.top).completeness oracle
  rwa [zeroCheckRelation_top] at h

end Defs

section Soundness

variable [IsDomain R] [Fintype R] [SampleableType R]

/-- **Round-by-round soundness of `zeroCheck`**, with the error `zeroCheckRbrError`: `n / |R|` at
`τ` and `(degG + 1) / |R|` at the challenge of every round (`zeroCheckRbrError_le`), when `R` is a
finite integral domain and the challenges are uniform. It composes
`zeroCheckReduction_rbrSoundness` and `FinalEval.finalCheck_rbrSoundnessUsing` over `G.eqWeighted`
with `Choreo.rbrSoundnessUsing_bind`. -/
theorem zeroCheck_rbrSoundness (n : ℕ) :
    (Choreo.oracleVerifier (G.zeroCheck E n)).rbrSoundness (G.zeroCheckLanguage n) Set.univ
      (zeroCheckRbrError R degG n) := by
  have h := Choreo.rbrSoundnessUsing_bind (G.zeroCheckReduction n) E.eqWeighted.finalCheck
    (G.zeroCheckReduction_rbrSoundness n) (E.eqWeighted.finalCheck_rbrSoundnessUsing ![0, 1])
  rw [zeroCheck_eq_bind, Choreo.rbrSoundness_iff_uniformDraw, Choreo.uniformDraw_append
    (zeroCheckReductionProtocolSpec R degG n),
    uniformDraw_done]
  unfold zeroCheckRbrError
  exact h

/-- **Soundness of `zeroCheck`**, with error `n / |R| + n * (degG + 1) / |R|`, when `R` is a
finite integral domain and the challenges are uniform: on a claim about a summand `G` that does
not vanish on the cube, every prover makes the verifier accept with at most this probability. The
errors of `zeroCheck_rbrSoundness` sum to this bound along every path
(`sum_challengeNodesOn_zeroCheckRbrError_le`). -/
theorem zeroCheck_nonAdaptiveSoundness (n : ℕ) :
    (Choreo.oracleVerifier (G.zeroCheck E n)).nonAdaptiveSoundness
      (.ofStateless ⟨Choreo.uniformDraw (zeroCheckProtocolSpec R degG n)⟩)
      (G.zeroCheckLanguage n) Set.univ
      ((((n : ℝ≥0) / Fintype.card R : ℝ≥0) : ℝ≥0∞) +
        (n : ℝ≥0∞) * ((((degG + 1 : ℕ) : ℝ≥0) / Fintype.card R : ℝ≥0) : ℝ≥0∞)) :=
  Choreo.nonAdaptiveSoundness_of_rbrSoundnessUsing_le (G.zeroCheck_rbrSoundness E n)
    (sum_challengeNodesOn_zeroCheckRbrError_le R degG n)

/-- **Round-by-round knowledge soundness of `zeroCheck`**, with witness `Unit` and the errors of
`zeroCheck_rbrSoundness`. The input relation holds at `(g, ())` when `G` vanishes on the cube for
the claim `g`, and every output is valid. It composes `zeroCheckReduction_rbrKnowledgeSoundness`
and the final check's round-by-round soundness
(`Choreo.rbrKnowledgeSoundnessUsing_of_rbrSoundnessUsing`) with
`Choreo.rbrKnowledgeSoundnessUsing_bind`. -/
theorem zeroCheck_rbrKnowledgeSoundness (n : ℕ) :
    (Choreo.oracleVerifier (G.zeroCheck E n)).rbrKnowledgeSoundness
      (fun g (_ : Unit) => g ∈ G.zeroCheckLanguage n) (fun _ _ out (_ : Unit) => out ∈ Set.univ)
      (zeroCheckRbrError R degG n) := by
  have h := Choreo.rbrKnowledgeSoundnessUsing_bind (G.zeroCheckReduction n) E.eqWeighted.finalCheck
    (G.zeroCheckReduction_rbrKnowledgeSoundness n)
    (Choreo.rbrKnowledgeSoundnessUsing_of_rbrSoundnessUsing
      (E.eqWeighted.finalCheck_rbrSoundnessUsing ![0, 1]))
  rw [zeroCheck_eq_bind, Choreo.rbrKnowledgeSoundness_iff_uniformDraw, Choreo.uniformDraw_append
    (zeroCheckReductionProtocolSpec R degG n),
    uniformDraw_done]
  unfold zeroCheckRbrError
  exact h

end Soundness

end ZeroCheck

end Summand

end Sumcheck
