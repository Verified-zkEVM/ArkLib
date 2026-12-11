/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import ArkLib.ProofSystem.Sumcheck.Relative.Round
public import ArkLib.Data.MvPolynomial.Multilinear

/-!
# The zero-check round over relative Sum-check

A zero-check proves that a summand `G` vanishes on the Boolean cube `{0, 1}^k`. It is one
challenge round in front of Sum-check over the weighted summand `G.eqWeighted`. This file defines
that round and proves its security. Running the round in front of the `k` rounds of Sum-check is
left to a caller (intended, not existing here).

**The zero-check round** (`G.zeroCheckRound k`). On the claim `(g, o)` about `G`, the verifier
sends a point `τ : Fin k → R`, drawn uniformly (`zeroCheckDraw`). The round outputs the claim
`((0, (g, 1, τ)), o)` about `G.eqWeighted`, which states `∑ y ∈ {0, 1}^k, eq(τ, y) G(y) = 0`
(`mem_eqWeighted_language`). The oracles pass through unchanged: the round adds no oracle and makes
no query, and the prover sends nothing. Sum-check over `G.eqWeighted` on the grid `![0, 1]` then
reduces this claim to a claim with no variables left.

Written in the `protocol` notation, the zero-check round reads

```
-- G.zeroCheckRound k
protocol
  input g, oracles o
  verifier sends challenge τ : Fin k → R
  output ((0 : R), (g, (1 : R), τ)), oracles o
```

Its input language `G.zeroCheckLanguage k` holds the claims `(g, o)` such that `G.poly g o` is zero
at every point `![0, 1] ∘ y` of the cube. Its output language is `G.eqWeighted.language ![0, 1] k`.

## Security

**Completeness.** If `G` vanishes on the cube, every term of `∑ y, eq(τ, y) G(y)` is zero, and the
target `0` is correct for every `τ`. The round is therefore perfectly complete
(`zeroCheckRound_perfectlyComplete`), and its reduction is complete for every challenge oracle
(`zeroCheckRound_completeness`). The output relation carries an invariant of `G` in the form
that `IsFixInvariant.eqWeighted` keeps through the rounds of Sum-check over `G.eqWeighted`.

**Soundness.** Let `G` be nonzero at some point of the cube, and let `v y = G(![0, 1] ∘ y)` be its
values there. The sum `∑ y, eq(τ, y) G(y)` is the multilinear extension `MLE v` evaluated at `τ`
(`MvPolynomial.MLE_eval`). This polynomial is nonzero (`MvPolynomial.MLE_eq_zero_iff`) and has
degree at most `1` in each of its `k` variables (`MvPolynomial.MLE_degreeOf`). By the
Schwartz–Zippel lemma (`Probability.prob_polynomial_identity_le`) a uniform `τ` makes it zero with
probability at most `k / |R|` (`prob_mem_eqWeighted_language_le`), when `R` is a finite integral
domain. This is the round's error (`zeroCheckRound_rbrSoundness`). Otherwise the Sum-check claim
with target `0` is false, and the round-by-round soundness of Sum-check over `G.eqWeighted`, with
error `(degG + 1) / |R|` at each of its `k` challenges, applies to it.

## Main definitions

* `Sumcheck.Relative.zeroCheckProtocol`, `Sumcheck.Relative.zeroCheckDraw`: the shape of the
  zero-check round, one challenge `τ : Fin k → R`, and its uniform sampler.
* `Sumcheck.Relative.Summand.zeroCheckRound`: the zero-check round as a `Choreo` script.
* `Sumcheck.Relative.Summand.zeroCheckLanguage`, `Sumcheck.Relative.Summand.zeroCheckRelation`:
  the claims that `G` vanishes on the cube, and those claims together with a prover state that
  satisfies an invariant.

## Main statements

* `Sumcheck.Relative.Summand.oracleVerifier_zeroCheckRound`: the verifier of the round is the same
  for every type of prover state.
* `Sumcheck.Relative.Summand.zeroCheckRound_perfectlyComplete`,
  `Sumcheck.Relative.Summand.zeroCheckRound_completeness`: the round is perfectly complete.
* `Sumcheck.Relative.Summand.zeroCheckRelation_top`: with the trivial invariant, the relation of
  the round is its language.
* `Sumcheck.Relative.Summand.prob_mem_eqWeighted_language_le`: the Schwartz–Zippel bound
  `k / |R|` of the round.
* `Sumcheck.Relative.Summand.zeroCheckRound_rbrSoundness`: round-by-round soundness of the round,
  with error `k / |R|`.

## Implementation notes

* **The grid.** Sum-check after the round runs over the grid `![0, 1]`, on which the Boolean
  weight of `eqWeighted` interpolates (`Summand.eqWeighted`). The input language reads `G` at the
  points `![0, 1] ∘ y` of the same grid, and the multilinear extension of `MvPolynomial.MLE` reads
  them at `fun i => (y i : R)`. The two agree because `![0, 1] b = (b : R)` for `b : Fin 2`.
* **Query cost.** The output oracles of the zero-check round are its input oracles, and its
  verifier makes no query. A query to the final oracles of the round followed by Sum-check
  therefore makes the queries of Sum-check and no more.
-/

@[expose] public section

namespace Sumcheck.Relative

open scoped ENNReal NNReal Interactive.Choreo.ProtocolNotation
open CPoly Interactive Interaction OracleComp

section Protocol

variable (R : Type) (k : ℕ)

/-- **The shape of the zero-check round**: the verifier sends one challenge, a point
`τ : Fin k → R`. The prover sends nothing. -/
abbrev zeroCheckProtocol : OracleProtocol :=
  OracleProtocol.challenge (Fin k → R) OracleProtocol.done

/-- The uniform sampler of `zeroCheckProtocol`: the point `τ` is drawn with `$ᵗ (Fin k → R)`. -/
def zeroCheckDraw [SampleableType R] :
    (c : ChallengeNode oracleRoles (zeroCheckProtocol R k)) →
      ProbComp (challengeSpec oracleRoles (zeroCheckProtocol R k) c)
  | ⟨.inl _, _⟩ => $ᵗ (Fin k → R)
  | ⟨.inr ⟨_, c⟩, _⟩ => nomatch c

end Protocol

namespace Summand

variable {R : Type} [CommRing R] [DecidableEq R] {degG : ℕ} (G : Summand R degG)

/-! ### The round and its languages -/

/-- **The zero-check round** over the summand `G`, as a `Choreo` script on the claim `g` with
`k` variables left and input oracles `o`. The verifier sends a point `τ : Fin k → R`, and the
round outputs the claim `((0, (g, 1, τ)), o)` about `G.eqWeighted`: the target `0`, the statement
`g` of `G`, the scalar `1` and the point `τ`. The oracles pass through unchanged, and the prover
sends nothing. The prover's private state has type `W`, which defaults to `Unit`, and the prover
hands it on unchanged. The verifier does not depend on `W`
(`oracleVerifier_zeroCheckRound`). -/
def zeroCheckRound (k : ℕ) (W : Type := Unit) :
    Choreo.OracleScript (G.Stmt k) (G.Oracle k) (R × G.eqWeighted.Stmt k)
      (G.eqWeighted.Oracle k) (zeroCheckProtocol R k) W W :=
  protocol
    input g, oracles o
    verifier sends challenge τ : Fin k → R
    output ((0 : R), (g, (1 : R), τ)), oracles o

/-- On the challenge `τ`, the zero-check round makes no checks and outputs the claim
`((0, (g, 1, τ)), o)`. -/
@[simp]
theorem eval_zeroCheckRound (k : ℕ) (W : Type) (g : G.Stmt k) (o : (G.Oracle k).Data)
    (τ : Fin k → R) :
    (G.zeroCheckRound k W g).eval o ⟨τ, ⟨⟩⟩ = ([], ((0 : R), (g, (1 : R), τ)), o) :=
  rfl

/-- **The verifier of the zero-check round does not depend on the prover state.** The script of
`G.zeroCheckRound k W` differs from that of `G.zeroCheckRound k`, where `W := Unit`, only in the
prover's private state, which the verifier never reads. A composition can therefore store the
verifier of `G.zeroCheckRound k` and run the prover of `G.zeroCheckRound k W` against it. -/
theorem oracleVerifier_zeroCheckRound (k : ℕ) (W : Type) :
    Choreo.oracleVerifier (G.zeroCheckRound k W) = Choreo.oracleVerifier (G.zeroCheckRound k) :=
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

/-- **Perfect completeness of the zero-check round**, for every invariant `inv` of `G`: from a
claim that `G` vanishes on the cube and a prover state `w` that satisfies `inv`, every honest run
makes the verifier accept, the output claim `((0, (g, 1, τ)), o)` about `G.eqWeighted` is true,
and the prover hands on `w`. Every term of `∑ y, eq(τ, y) G(y)` is zero, and the target `0` is
therefore correct for every `τ` (`mem_eqWeighted_language`). -/
theorem zeroCheckRound_perfectlyComplete (k : ℕ) {W : Type}
    (inv : (k : ℕ) → G.Stmt k → (G.Oracle k).Data → W → Prop) :
    Choreo.PerfectlyComplete (G.zeroCheckRound k W) (G.zeroCheckRelation inv k)
      (G.eqWeighted.relation ![0, 1] (fun k x o w => inv k x.1 o w) k) := by
  rintro ⟨g, o⟩ w ⟨hzero, hw⟩ obs hobs
  simp only [Choreo.jointRun, zeroCheckRound, Choreo.withInputOracles,
    Choreo.jointRunAux_challenge, Choreo.jointRunAux_finish, pure_bind, simulateQ_pure,
    support_bind, support_pure, Set.mem_iUnion, Set.mem_singleton_iff, exists_prop,
    Choreo.VerifierComp.eval_monadPure] at hobs
  obtain ⟨τ, -, rfl⟩ := hobs
  refine ⟨rfl, ?_, hw⟩
  refine (G.mem_eqWeighted_language ![0, 1] 0 g 1 τ o).mpr ?_
  rw [one_mul]
  exact Finset.sum_eq_zero fun y _ => by
    rw [show (G.poly g o).val.eval ((![0, 1] : Fin 2 → R) ∘ y) = 0 from hzero y, mul_zero]

/-- **Perfect completeness of the zero-check round as an oracle reduction**, for every challenge
oracle `oracle`: the reduction of the round is complete with error `0`
(`zeroCheckRound_perfectlyComplete`). -/
theorem zeroCheckRound_completeness (k : ℕ) {W : Type}
    (inv : (k : ℕ) → G.Stmt k → (G.Oracle k).Data → W → Prop)
    (oracle : StatefulOracle unifSpec (challengeSpec oracleRoles (zeroCheckProtocol R k))) :
    (Choreo.oracleReduction (G.zeroCheckRound k W)).completeness oracle
      (G.zeroCheckRelation inv k)
      (G.eqWeighted.relation ![0, 1] (fun k x o w => inv k x.1 o w) k) 0 :=
  (G.zeroCheckRound_perfectlyComplete k inv).completeness oracle

/-! ### The bad event of the round -/

section Soundness

variable [IsDomain R] [Fintype R] [SampleableType R]

/-- **The Schwartz–Zippel bound of the zero-check round.** If `G.poly g o` is nonzero at some point
of the cube, a uniform `τ : Fin k → R` makes the claim `((0, (g, 1, τ)), o)` about `G.eqWeighted`
true with probability at most `k / |R|`. The claim states that the multilinear extension of the
values of `G` on the cube vanishes at `τ` (`MvPolynomial.MLE_eval`). This extension is a nonzero
polynomial (`MvPolynomial.MLE_eq_zero_iff`) with degree at most `1` in each of its `k` variables
(`MvPolynomial.MLE_degreeOf`), and `Probability.prob_polynomial_identity_le` bounds the
probability that it vanishes. -/
theorem prob_mem_eqWeighted_language_le {k : ℕ} (g : G.Stmt k) (o : (G.Oracle k).Data)
    (h : (g, o) ∉ G.zeroCheckLanguage k) :
    Pr{let τ ← $ᵗ (Fin k → R)}[((0, (g, 1, τ)), o) ∈ G.eqWeighted.language ![0, 1] k] ≤
      (((k : ℝ≥0) / Fintype.card R : ℝ≥0) : ℝ≥0∞) := by
  classical
  let v : (Fin k → Fin 2) → R := fun y => (G.poly g o).val.eval ((![0, 1] : Fin 2 → R) ∘ y)
  have hv : MvPolynomial.MLE v ≠ 0 := fun h0 =>
    h fun y => (MvPolynomial.MLE_eq_zero_iff v).mp h0 y
  have hmem : ∀ τ : Fin k → R, ((0, (g, 1, τ)), o) ∈ G.eqWeighted.language ![0, 1] k →
      MvPolynomial.eval τ (MvPolynomial.MLE v) = 0 := fun τ hτ => by
    rw [G.mem_eqWeighted_language, one_mul] at hτ
    rw [MvPolynomial.MLE_eval, ← hτ]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [MvPolynomial.eqTilde_eq_prod]
    congr 1
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [boolean_apply]
    ring
  refine (prEvent_mono _ _ _ hmem).trans ?_
  refine (Probability.prob_polynomial_identity_le (d := 2) _ hv fun i =>
    (MvPolynomial.MLE_degreeOf v i).trans_lt one_lt_two).trans_eq ?_
  rw [ENNReal.coe_div (by simp), ENNReal.coe_natCast, ENNReal.coe_natCast, Nat.add_one_sub_one,
    mul_one]

/-- **Round-by-round soundness of the zero-check round**, with error `k / |R|` at its challenge,
when `R` is a finite integral domain and `τ` is drawn uniformly (`zeroCheckDraw`). From a claim
that `G` does not vanish on the cube, the output claim about `G.eqWeighted` is true with
probability at most `k / |R|` (`prob_mem_eqWeighted_language_le`). -/
theorem zeroCheckRound_rbrSoundness (k : ℕ) :
    (Choreo.oracleVerifier (G.zeroCheckRound k)).rbrSoundness (G.zeroCheckLanguage k)
      (G.eqWeighted.language ![0, 1] k) ⟨zeroCheckDraw R k⟩
      (fun _ => (((k : ℝ≥0) / Fintype.card R : ℝ≥0) : ℝ≥0∞)) := by
  refine RBRSoundnessTree.oracleVerifier_rbrSoundness _ _ _ _ _ fun ⟨g, o⟩ hfalse => ?_
  refine .oracleChallenge (fun τ => ((0, (g, 1, τ)), o) ∈ G.eqWeighted.language ![0, 1] k)
    (fun _ => G.prob_mem_eqWeighted_language_le g o hfalse) fun τ => .done fun hbad hacc => hbad ?_
  rw [Choreo.oracleVerifier_validAcceptance_iff, eval_zeroCheckRound] at hacc
  exact hacc.2

end Soundness

end Summand

end Sumcheck.Relative
