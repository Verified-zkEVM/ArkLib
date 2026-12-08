/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import ArkLib.Interactive.Choreo.Projection
public import ArkLib.Interactive.Security.RoundByRound.Tree
public import ArkLib.Interactive.Security.Composition.RoundByRoundSoundness
public import ArkLib.Interactive.Security.Composition.ChainCompleteness
public import ArkLib.Interactive.Security.Implications.RoundByRound
public import ArkLib.Data.Probability.Instances
public import ArkLib.ProofSystem.Sumcheck.Impl.IndexedProjection
public import ArkLib.ProofSystem.Sumcheck.MessageTree
public import CompPoly.Multivariate.PartialEval

/-!
# Relative Sum-check

The Sum-check protocol reduces a claim about a sum over a grid to a claim about one evaluation.
Fix a commutative semiring `R`, an evaluation domain `D : Fin d → R` and a degree bound `deg`. A
claim with `k` variables left is a pair `(t, f)` of a target `t : R` and a polynomial `f` in `k`
variables with degree at most `deg` in each variable, and it holds when
`∑ x : Fin k → Fin d, f (D ∘ x) = t` (`sumcheckLang`).

One round (`round`) reduces a claim with `k + 1` variables to a claim with `k` variables. The
prover sends the univariate polynomial
`g(X) = ∑ x : Fin k → Fin d, f(X, D ∘ x)` as an oracle (`roundMessage`). The verifier draws
`r : R`, checks `∑ i, g(D i) = t` with `d` queries to `g`, and outputs the claim `(g(r), f(r, ·))`.
If the input claim is false and the check passes, the prover's message sums to `t` over `D` and
the honest `g` does not. The two messages are then different polynomials of degree at most `deg`.
When `R` is a finite integral domain and `r` is uniform on `R`, they agree at `r` with probability
at most `deg / |R|`. The soundness theorems therefore assume `IsDomain R` and `Fintype R` and draw
the challenges uniformly. Without `IsDomain R` the bound can fail: over `ZMod 4`, the polynomial
`2X` has degree `1` and the two roots `0` and `2`.

## Relative rounds and the virtual oracle

The round is *relative*: its input and output are claims of the same form, one variable apart,
rather than a round of a fixed `n`-variable protocol that carries the challenges drawn so far.
The output oracle is the virtual oracle `fixFirstVar r`. Its data is `f(r, ·)`, computed by
`CMvPolynomial.partialEvalFirst`, and it answers a query `x` with one query `Fin.cons r x` to the
input oracle. In the usual presentation the round-`i` claim is about `f` at the challenge prefix
`(r₁, …, rᵢ)`. Here the prefix lives in the oracle instead of the statement, so one round
definition serves every round, with no prefix of challenges in its types.

## The chain and its security

`chain D k` is the `k`-round protocol: `k` copies of `round`, from `k` variables down to `0`,
built with `StageChain.Composed.iterateDownFree` from one `consFree` segment per round
(`roundSegment`). The chain does not check its final claim: it outputs the claim `(t, f)` with
`0` variables, which holds when `f() = t` (`mem_sumcheckLang_zero`). A downstream verifier checks
it with one query to the output oracle. Security follows from the one-round theorems by composition:
`StageChain.Provers.completeness` composes `round_completeness`, and
`StageChain.RbrSoundnessStages.composed` composes `round_rbrSoundness`. Every path of the chain
meets `k` challenges, so `OracleVerifier.soundness_of_rbrSoundness_uniform` turns the bound
`deg / |R|` at each challenge into soundness with error `k * deg / |R|`.

## Main definitions

* `Sumcheck.Relative.input`: the input oracle with `k` variables left.
* `Sumcheck.Relative.fixFirstVar`: the virtual oracle that fixes the first variable to `r`.
* `Sumcheck.Relative.roundPolynomial`, `Sumcheck.Relative.roundMessage`: the honest round
  polynomial and the message that carries it.
* `Sumcheck.Relative.round`: the round as a `Choreo` script. Its verifier, prover and reduction
  are `Choreo.oracleVerifier`, `Choreo.oracleProver` and `Choreo.oracleReduction` of the script.
* `Sumcheck.Relative.sumcheckLang`: the claims that hold.
* `Sumcheck.Relative.chain`: the `k`-round protocol, with `Sumcheck.Relative.provers` and
  `Sumcheck.Relative.rbrStages` its completeness and soundness certificates.

## Main results

* `Sumcheck.Relative.round_completeness`, `Sumcheck.Relative.round_rbrSoundness`: one round is
  perfectly complete and round-by-round sound with error `deg / |R|`.
* `Sumcheck.Relative.chain_completeness`: the chain is perfectly complete.
* `Sumcheck.Relative.chain_rbrSoundness`, `Sumcheck.Relative.rbrStages_error_le`: the chain is
  round-by-round sound with error at most `deg / |R|` at every challenge.
* `Sumcheck.Relative.chain_soundness`: the chain is sound with error `k * deg / |R|`.

## Implementation notes

* **CompPoly carriers.** The input oracle holds a `CPoly.CMvPolynomial` and the message a
  `CompPoly.CPolynomial` (`Sumcheck.Impl.Representation.Message`), not Mathlib polynomials. So the
  honest message, the virtual oracle and the round script are computable, and the protocol runs
  under `#eval`. The proofs move to Mathlib through `Representation.toMessage` and
  `CPoly.fromCMvPolynomial`.
* **Recursion on the number of remaining variables.** The chain is indexed by the number `k` of
  variables left, and `chain D (k + 1)` is a round in front of `chain D k` by definition. The
  `Fin`-indexed `StageChain.Composed.iterate` would index the input bundle by
  `fun i : Fin (n + 1) => input (n - i)` and need casts between `n - i.succ + 1` and `n - i`
  at every round. The count-down iterators `StageChain.Composed.iterateDownFree`,
  `StageChain.Provers.iterateDown` and `StageChain.RbrSoundnessStages.iterateDown` need none.
* **`consFree` and query cost.** The output oracle of a round does not depend on the input
  statement. `StageChain.Composed.consFree` uses this to compose output oracles without running
  the earlier verifiers again. Each round's map `fixFirstVar r` answers a query with one query to
  its input, so a query to the final oracle of `chain D k` makes one query to the input oracle, at
  the point `(r₁, …, r_k)`. With `StageChain.Composed.cons`, each query would first run every
  earlier round's accepted-statement program (the `outQ` of `Choreo.oracleAccepts`), which
  queries the round message to compute `g(r)`, even on a transcript that fails the check.
* **Uniform challenges.** The chain draws every challenge with `$ᵗ R` (`draw`), which is what the
  soundness bound needs. Completeness holds for every stateless challenge implementation, but
  `chain` still needs `SampleableType R` to store `draw` in each stage.

## References

* [Lund, C., Fortnow, L., Karloff, H., and Nisan, N., *Algebraic methods for interactive proof
  systems*][LFKN92]
* [Thaler, J., *Proofs, Arguments, and Zero-Knowledge*][Thaler2023], §4.1
-/

@[expose] public section

namespace Sumcheck.Relative

open scoped ENNReal NNReal
open CPoly CompPoly Interactive Interaction OracleComp
open Interactive.Choreo (VerifierComp)
open Sumcheck.Impl.Representation (Message evaluate toMessage evaluate_eq toMessage_val)

variable {R : Type} [CommSemiring R] (deg : ℕ)

/-! ### Oracle data and claims -/

variable (R) in
/-- Polynomials in `k` variables over `R` with degree at most `deg` in each variable: the data of
the input oracle with `k` variables left. -/
abbrev Input (k : ℕ) : Type := {p : CMvPolynomial k R // ∀ j, p.degreeOf j ≤ deg}

variable (R) in
/-- **The input oracle with `k` variables left.** It holds a polynomial in `Input R deg k` and
answers a point `x : Fin k → R` with the value of the polynomial at `x`. -/
@[reducible]
def input (k : ℕ) : OracleBundle :=
  OracleBundle.of (Input R deg k)
    { Query := Fin k → R
      spec := (Fin k → R) →ₒ R
      answer p x := p.val.eval x }

variable (R) in
/-- The shape of one round: the prover sends a `Message R deg` as an oracle answering evaluation
queries, then the verifier sends a challenge in `R`. It is `Interpreted.protocol` with one
round, the protocol whose challenge `draw` samples. -/
abbrev roundProtocol : OracleProtocol :=
  Interpreted.protocol R (Message R deg) (evaluate R deg) 1

variable (R) in
/-- The uniform challenge sampler of `roundProtocol`: the one challenge is drawn with `$ᵗ R`. -/
def draw [SampleableType R] (c : ChallengeNode oracleRoles (roundProtocol R deg)) :
    ProbComp (challengeSpec oracleRoles (roundProtocol R deg) c) :=
  letI := Interpreted.challengeSampleable R (Message R deg) (evaluate R deg) 1 c
  $ᵗ _

variable {d : ℕ} (D : Fin d → R)

/-- **The Sum-check claims with `k` variables left**: pairs `(t, f)` with
`∑ x : Fin k → Fin d, f(D ∘ x) = t`. The sum runs over indices into `D`, so a point that `D` lists
twice is counted twice. -/
def sumcheckLang (k : ℕ) : Set (R × Input R deg k) :=
  {q | ∑ x : Fin k → Fin d, q.2.val.eval (D ∘ x) = q.1}

/-- With no variables left, a claim `(t, f)` holds exactly when the constant `f()` is `t`. -/
@[simp]
theorem mem_sumcheckLang_zero (t : R) (f : Input R deg 0) :
    (t, f) ∈ sumcheckLang deg D 0 ↔ f.val.eval Fin.elim0 = t := by
  simp only [sumcheckLang, Set.mem_ofPred_eq, Fintype.sum_unique]
  rw [Subsingleton.elim (D ∘ default) Fin.elim0]

/-- **The verifier's check in a round.** With the round message in scope as the oracle `g`, it
checks `∑ i, g(D i) = t` with `d` queries to `g` and returns the new claim `g(r)` with one more
query. `round` runs it once the challenge `r` is drawn. Run against the oracles
(`VerifierComp.run`), it stops at a failing check, so it asks for `g(r)` only after the check
passes. -/
def roundCheck [DecidableEq R] {c : Choreo.OracleScope}
    (g : Choreo.OracleHandle c ⟨Message R deg, Interpreted.messageInterface (evaluate R deg)⟩)
    (t r : R) : VerifierComp c R := do
  let sum ← VerifierComp.sumFin d fun i => VerifierComp.ask g (D i)
  VerifierComp.check "sum" (decide (sum = t))
  VerifierComp.ask g r

/-- Under total evaluation, the verifier's check makes one named check, `∑ i, g(D i) = t`, and
returns the candidate value `g(r)`. `eval` computes `g(r)` also when the check fails; the
verifier outputs it only when the check passes. -/
@[simp]
theorem eval_roundCheck [DecidableEq R] {c : Choreo.OracleScope}
    (g : Choreo.OracleHandle c ⟨Message R deg, Interpreted.messageInterface (evaluate R deg)⟩)
    (t r : R) (data : c.bundle.Data) :
    (roundCheck deg D g t r).eval data =
      ([⟨"sum", decide (∑ i, evaluate R deg (g.f data) (D i) = t)⟩],
        evaluate R deg (g.f data) r) := by
  rw [roundCheck, VerifierComp.eval_monadBind,
    VerifierComp.eval_sumFin_of_checks_eq_nil d _ _ fun _ => rfl]
  rfl

variable [DecidableEq R]

section Round

variable [Nontrivial R]

/-- Fixing the first variable does not raise the degree in any remaining variable:
`(partialEvalFirst r f).degreeOf j ≤ f.degreeOf j.succ`. This packages CompPoly's bound on each
monomial, `CMvPolynomial.partialEvalFirst_degreeOf_le`, as a bound on the polynomial. -/
theorem degreeOf_partialEvalFirst_le {k : ℕ} (r : R) (j : Fin k)
    (f : CMvPolynomial (k + 1) R) :
    (CMvPolynomial.partialEvalFirst r f).degreeOf j ≤ f.degreeOf j.succ :=
  Finset.sup_le fun m hm => CMvPolynomial.partialEvalFirst_degreeOf_le r j f
    (fun m' hm' => Finset.le_sup (f := fun m : CMvMonomial (k + 1) => m.degreeOf j.succ)
      (by simpa using hm')) m (by simpa using hm)

variable {deg} in
/-- **The virtual oracle `f(r, ·)`.** It turns the input oracle with `k + 1` variables into the
input oracle with `k` variables by fixing the first variable to `r`. Its data is
`CMvPolynomial.partialEvalFirst r f`, which keeps the degree bound, and it answers a query `x`
with the single query `Fin.cons r x` to `f`. This is the output oracle of `round`. -/
def fixFirstVar {k : ℕ} (r : R) : OracleMap (input R deg (k + 1)) (input R deg k)
    where
  f p := ⟨CMvPolynomial.partialEvalFirst r p.val, fun j =>
    (degreeOf_partialEvalFirst_le r j p.val).trans (p.property j.succ)⟩
  impl.toFun x := liftM ((input R deg (k + 1)).spec.query (Fin.cons r x))
  law p x := (CMvPolynomial.partialEvalFirst_eval r p.val x).symm

/-! ### The honest round message -/

/-- **The honest round polynomial** `g(X) = ∑ x : Fin k → Fin d, f(X, D ∘ x)`, computed on
CompPoly's carriers as `Impl.Computable.restrictionSum` at variable `0` with the points `D ∘ x`:
split off the first variable, evaluate the coefficients at `D ∘ x` and sum over every `x`. It
agrees with `indexedRoundPolynomial` at round `0`
with no challenges, without the casts that its prefix of challenges needs. -/
def roundPolynomial {k : ℕ} (f : CMvPolynomial (k + 1) R) : CPolynomial R :=
  Impl.Computable.restrictionSum 0 (fun x : Fin k → Fin d => D ∘ x) f

/-- The honest round polynomial is the sum of the restrictions of `f` to the lines through
`D ∘ x` in the first variable. -/
theorem roundPolynomial_toPoly {k : ℕ} (f : CMvPolynomial (k + 1) R) :
    (roundPolynomial D f).toPoly =
      ∑ x : Fin k → Fin d, (CPoly.fromCMvPolynomial f).evalExcept (0 : Fin (k + 1)) (D ∘ x) :=
  Impl.Computable.restrictionSum_toPoly 0 _ f

/-- The honest round polynomial has degree at most `deg` when `f` has degree at most `deg` in
its first variable. -/
theorem roundPolynomial_degree_le {k : ℕ} (f : CMvPolynomial (k + 1) R)
    (hf : f.degreeOf 0 ≤ deg) :
    (roundPolynomial D f).degree ≤ deg :=
  Impl.Computable.restrictionSum_degree_le 0 _ f hf

/-- **The honest round message**: `roundPolynomial D f` with its degree bound, the oracle message
that the honest prover sends in `round`. -/
def roundMessage {k : ℕ} (f : Input R deg (k + 1)) :
    Message R deg :=
  ⟨roundPolynomial D f.val, roundPolynomial_degree_le deg D f.val (f.property 0)⟩

/-- The honest message at `y` is the sum of `f(y, D ∘ x)` over every `x`. -/
theorem evaluate_roundMessage {k : ℕ} (f : Input R deg (k + 1)) (y : R) :
    evaluate R deg (roundMessage deg D f) y =
      ∑ x : Fin k → Fin d, f.val.eval (Fin.cons y (D ∘ x)) := by
  rw [evaluate_eq, toMessage_val]
  change (roundPolynomial D f.val).toPoly.eval y = _
  simp only [roundPolynomial_toPoly, Polynomial.eval_finsetSum, MvPolynomial.eval_evalExcept,
    Fin.insertNth_zero', CPoly.eval_equiv]

/-- Summing the honest message over `D` gives the sum of `f` over the whole grid. -/
theorem sum_evaluate_roundMessage {k : ℕ} (f : Input R deg (k + 1)) :
    ∑ i, evaluate R deg (roundMessage deg D f) (D i) =
      ∑ x : Fin (k + 1) → Fin d, f.val.eval (D ∘ x) := by
  simp only [evaluate_roundMessage]
  rw [← Fintype.sum_prod_type']
  exact Fintype.sum_equiv (Fin.consEquiv fun _ => Fin d) _ _ fun ⟨a, x⟩ => by
    simp only [Fin.consEquiv_apply, Fin.comp_cons]

/-- The honest message at `r` is the sum of the virtual oracle `f(r, ·)` over the grid. -/
theorem evaluate_roundMessage_eq_sum_fixFirstVar {k : ℕ} (f : Input R deg (k + 1)) (r : R) :
    evaluate R deg (roundMessage deg D f) r =
      ∑ x : Fin k → Fin d, ((fixFirstVar r).f f).val.eval (D ∘ x) := by
  simp only [evaluate_roundMessage, fixFirstVar, CMvPolynomial.partialEvalFirst_eval]

/-! ### One round -/

/-- **One round of relative Sum-check**, as a `Choreo` script with claim `t`. The prover sends
`roundMessage deg D f` as an oracle `g`. The verifier draws `r`, checks `∑ i, g(D i) = t` with
`d` queries to `g`, and outputs the claim `g(r)` about the virtual oracle `fixFirstVar r`. The
check `roundCheck` sits in the body of `finish`, so the output oracle map does not depend on `t`.
-/
def round (k : ℕ) (t : R) :
    Choreo .oracle (.base (input R deg (k + 1))) (input R deg k) Unit Unit R
      (roundProtocol R deg) :=
  .sendOracleInterface (Message R deg) (Interpreted.messageInterface (evaluate R deg))
    (fun () f => pure (roundMessage deg D f, ())) fun g =>
  .challenge R fun r =>
  .finish ((fixFirstVar r).comp (OracleMap.fst _ _)) (roundCheck deg D g t r)

/-- On the transcript `(g, r)`, the round makes the one check `∑ i, g(D i) = t` and outputs the
claim `g(r)` about `fixFirstVar r`. `Choreo.eval` is total: it records the check and computes the
output also on transcripts where the check fails. -/
@[simp]
theorem eval_round (k : ℕ) (t : R) (f : Input R deg (k + 1)) (g : Message R deg) (r : R) :
    (round deg D k t).eval f ⟨g, r, ⟨⟩⟩ =
      ([⟨"sum", decide (∑ i, evaluate R deg g (D i) = t)⟩], evaluate R deg g r,
        (fixFirstVar r).f f) := by
  dsimp only [round, Choreo.eval]
  rw [eval_roundCheck]
  rfl

/-- **Perfect completeness of one round**, for every stateless challenge implementation
(`.ofStateless challenges`): from a true claim with `k + 1` variables, the honest prover makes the
verifier accept, and the output claim with `k` variables is true. The check passes by
`sum_evaluate_roundMessage` and the output claim holds by
`evaluate_roundMessage_eq_sum_fixFirstVar`. -/
theorem round_completeness (k : ℕ)
    (challenges : QueryImpl (challengeSpec oracleRoles (roundProtocol R deg)) ProbComp) :
    (Choreo.oracleReduction (round deg D k)).completeness (.ofStateless challenges)
      {q | q.1 ∈ sumcheckLang deg D (k + 1)} {q | q.1 ∈ sumcheckLang deg D k} 0 := by
  refine Choreo.oracleReduction_completeness_of_jointRun _ _ _ ?_ _
  rintro ⟨t, f⟩ ⟨⟩ hrel obs hobs
  simp only [Choreo.jointRun, round] at hobs
  rw [Choreo.jointRunAux_sendOracleInterface, Choreo.liftUnif_pure, pure_bind] at hobs
  dsimp only at hobs
  rw [Choreo.jointRunAux_challenge] at hobs
  simp only [Choreo.jointRunAux_finish, simulateQ_bind, simulateQ_pure, support_bind,
    support_pure, Set.mem_iUnion, Set.mem_singleton_iff, exists_prop, exists_eq_left,
    eval_roundCheck] at hobs
  obtain ⟨res, ⟨r, -, rfl⟩, rfl⟩ := hobs
  change ∑ x, f.val.eval (D ∘ x) = t at hrel
  dsimp only [OracleMap.snd, OracleMap.fst, OracleMap.comp, Function.comp_apply]
  simp only [sum_evaluate_roundMessage, hrel]
  simp [sumcheckLang, evaluate_roundMessage_eq_sum_fixFirstVar]

/-! ### The chain -/

section Chain

variable [SampleableType R]

/-- **One round as a chain segment**: `round deg D k` in front of a `Free` chain `t` from `k`
variables, with challenges drawn by `draw`. The output oracle of the round is `fixFirstVar r`
whatever the claim, so the round is a `consFree` stage and the result is again `Free`.
`chain` iterates this segment. -/
def roundSegment (k : ℕ) (t : StageChain.Composed R (input R deg k) R (input R deg 0))
    (ht : t.Free) :
    (c : StageChain.Composed R (input R deg (k + 1)) R (input R deg 0)) × c.Free :=
  StageChain.Composed.consFreeSeg (roundProtocol R deg) (Choreo.oracleVerifier (round deg D k))
    (draw R deg) (Choreo.oracleAccepts (round deg D k))
    ((Choreo.oracleVerifier (round deg D k)).outputMap 0) (fun _ => rfl) t ht

/-- **The `k`-round Sum-check protocol**, from claims with `k` variables to claims with none: `k`
copies of `round`, each drawing its challenge with `$ᵗ R`. `chain D (k + 1)` is `round deg D k`
in front of `chain D k`, with no casts between the rounds. -/
def chain (k : ℕ) : StageChain.Composed R (input R deg k) R (input R deg 0) :=
  (StageChain.Composed.iterateDownFree (StmtIn := fun _ => R) (B := input R deg)
    (roundSegment deg D) (.nil _) (StageChain.Composed.nil_free _) k).1

/-- **The honest provers of `chain`**: the stage of `chain D k` that runs `round deg D i` gets
the prover of `round deg D i`, for `i` from `k - 1` down to `0`, each with completeness error `0`.
`chain D 0` has no stages and no prover moves. The chain prover is `(provers deg D k).prover`. -/
def provers (k : ℕ) :
    StageChain.Provers {q : (R × Input R deg 0) × Unit | q.1 ∈ sumcheckLang deg D 0}
      (chain deg D k).chain Unit {q | q.1 ∈ sumcheckLang deg D k} :=
  StageChain.Provers.iterateDown (c := fun k => (chain deg D k).chain) (W := fun _ => Unit)
    (R := fun k => {q | q.1 ∈ sumcheckLang deg D k})
    (fun k Ps => .cons _ (Choreo.oracleProver (round deg D k)) 0 fun _ => Ps) .nil k

/-- **Perfect completeness of the chain**, for every stateless challenge implementation
(`.ofStateless challenges`): from a true claim with `k` variables, the honest provers make the
chain verifier accept, and the final claim is true. Every stage is complete by
`round_completeness`, and `StageChain.Provers.completeness` composes them. The theorem needs
`SampleableType R` only because `chain` stores the uniform sampler `draw` in each stage; the
completeness experiment draws challenges from `challenges`. -/
theorem chain_completeness (k : ℕ)
    (challenges : QueryImpl (challengeSpec oracleRoles (chain deg D k).chain.protocol) ProbComp) :
    ((provers deg D k).reduction (chain deg D k).compatibility).completeness
      (.ofStateless challenges) {q | q.1 ∈ sumcheckLang deg D k}
      {q | q.1 ∈ sumcheckLang deg D 0} 0 := by
  have hcomplete : (provers deg D k).Complete :=
    StageChain.Provers.iterateDown_complete _ _ (fun k _ hPs => by
      exact StageChain.Provers.complete_cons _ _ _ _ (round_completeness deg D k) fun _ => hPs)
      (by exact trivial) k
  have herror : (provers deg D k).error ≤ k • 0 + 0 :=
    StageChain.Provers.iterateDown_error_le _ _ (fun _ _ => by
      exact (StageChain.Provers.error_cons _ _ _ _).trans_le
        (add_le_add le_rfl (iSup_le fun _ => le_rfl))) k
  exact OracleReduction.completeness_mono
    ((provers deg D k).completeness _ hcomplete challenges) (by simpa using herror)

/-- Every path of `chain D k` meets at most `k` challenges, one per round. This is the count that
`OracleVerifier.soundness_of_rbrSoundness_uniform` needs for `chain_soundness`. -/
theorem card_challengeNodesOn_chain (k : ℕ)
    (path : PFunctor.FreeM.Path (chain deg D k).chain.protocol) :
    (challengeNodesOn oracleRoles (chain deg D k).chain.protocol path).card ≤ k := by
  simpa using card_challengeNodesOn_countdown_le (fun k => (chain deg D k).chain.protocol)
    (fun _ => roundProtocol R deg) (fun _ => rfl) (fun _ => 1) 0
    (fun _ path => by
      rcases path with ⟨g, r, ⟨⟩⟩
      rw [card_challengeNodesOn_sender rfl, card_challengeNodesOn_receiver rfl,
        challengeNodesOn_pure, Finset.card_empty])
    (fun _ => Nat.le_of_eq rfl) k path

end Chain

end Round

section Soundness

variable [IsDomain R] [Fintype R] [SampleableType R]

/-- **Round-by-round soundness of one round**, with error `deg / |R|` at its challenge, when `R` is
a finite integral domain and the challenge is drawn uniformly (`draw`). From a false claim `t`, the
prover's message `g` either fails the check, or sums to `t` over `D` while the honest message does
not. In the second case the two messages differ, and the output claim is true only if `g` agrees
with the honest message at `r`, which has probability at most `deg / |R|`
(`Probability.prob_agreement_of_sum_ne`). -/
theorem round_rbrSoundness (k : ℕ) :
    (Choreo.oracleVerifier (round deg D k)).rbrSoundness (sumcheckLang deg D (k + 1))
      (sumcheckLang deg D k) ⟨draw R deg⟩
      (fun _ => (((deg : ℝ≥0) / Fintype.card R : ℝ≥0) : ℝ≥0∞)) := by
  refine RBRSoundnessTree.oracleVerifier_rbrSoundness _ _ _ _ _ fun ⟨t, f⟩ hfalse => ?_
  refine .oracleKeep fun g => ?_
  let good (r : R) : Prop := (∑ i, evaluate R deg g (D i) = t) ∧
    (evaluate R deg g r, (fixFirstVar r).f f) ∈ sumcheckLang deg D k
  refine .oracleChallenge good (fun _ => ?_) fun r => .done fun hbad hacc => hbad ?_
  · change Pr{let r ← $ᵗ R}[good r] ≤ (((deg : ℝ≥0) / Fintype.card R : ℝ≥0) : ℝ≥0∞)
    by_cases hsum : ∑ i, evaluate R deg g (D i) = t
    · obtain ⟨a, ha⟩ :
          ∃ a, evaluate R deg (roundMessage deg D f) (D a) ≠ evaluate R deg g (D a) := by
        by_contra! h
        exact hfalse ((sum_evaluate_roundMessage deg D f).symm.trans
          ((Finset.sum_congr rfl fun a _ => h a).trans hsum))
      refine (prEvent_mono _ _ _ fun r hr => ?_).trans (Probability.prob_agreement_of_sum_ne {D a}
        (toMessage R deg (roundMessage deg D f)) (toMessage R deg g)
        (by simpa [← evaluate_eq] using ha))
      rw [← evaluate_eq, ← evaluate_eq, evaluate_roundMessage_eq_sum_fixFirstVar]
      exact hr.2
    · exact (prEvent_eq_zero_of_forall_not _ _ fun r hr => hsum hr.1).trans_le bot_le
  · rw [Choreo.oracleVerifier_validAcceptance_iff, eval_round] at hacc
    simp only [List.mem_singleton, forall_eq] at hacc
    exact ⟨of_decide_eq_true hacc.1, hacc.2⟩

/-- **The round-by-round soundness certificate of `chain`**: `round_rbrSoundness` at every
stage, with error `deg / |R|`. It is noncomputable only because the error is a real number. -/
noncomputable def rbrStages (k : ℕ) :
    StageChain.RbrSoundnessStages (sumcheckLang deg D 0) (chain deg D k).chain
      (sumcheckLang deg D k) :=
  StageChain.RbrSoundnessStages.iterateDown (c := fun k => (chain deg D k).chain)
    (L := sumcheckLang deg D)
    (fun k T => .cons _ (Choreo.oracleAccepts (round deg D k)) _ (round_rbrSoundness deg D k)
      fun _ => T) .nil k

/-- **Round-by-round soundness of the chain**, with error `(rbrStages deg D k).error`, which is
at most `deg / |R|` at every challenge (`rbrStages_error_le`). -/
theorem chain_rbrSoundness (k : ℕ) :
    (chain deg D k).verifier.rbrSoundness (sumcheckLang deg D k) (sumcheckLang deg D 0)
      ⟨(chain deg D k).chain.draw⟩ (rbrStages deg D k).error :=
  (rbrStages deg D k).composed (chain deg D k)

/-- The round-by-round soundness error of the chain is at most `deg / |R|` at every challenge,
because every stage's error is. The bound is the per-round bound of `round_rbrSoundness`, which
assumes a finite integral domain and uniform challenges. -/
theorem rbrStages_error_le (k : ℕ)
    (ch : ChallengeNode oracleRoles (chain deg D k).chain.protocol) :
    (rbrStages deg D k).error ch ≤ (((deg : ℝ≥0) / Fintype.card R : ℝ≥0) : ℝ≥0∞) := by
  have h : (rbrStages deg D k).StageErrorsLE (((deg : ℝ≥0) / Fintype.card R : ℝ≥0) : ℝ≥0∞) :=
    StageChain.RbrSoundnessStages.iterateDown_errorsLE _ _
      (fun _ _ hT => by exact ⟨fun _ => le_rfl, fun _ => hT⟩) (by exact trivial) k
  exact (rbrStages deg D k).error_le h ch

/-- **Soundness of the chain**, with error `k * deg / |R|`, when `R` is a finite integral domain and
the chain draws its challenges uniformly (`draw`): from a false claim with `k` variables, every
prover makes the chain verifier output a true final claim with probability at most `k * deg / |R|`.
This follows from `chain_rbrSoundness`, `rbrStages_error_le` and `card_challengeNodesOn_chain`. -/
theorem chain_soundness (k : ℕ) :
    (chain deg D k).verifier.soundness (.ofStateless ⟨(chain deg D k).chain.draw⟩)
      (sumcheckLang deg D k) (sumcheckLang deg D 0)
      ((k : ℝ≥0∞) * (((deg : ℝ≥0) / Fintype.card R : ℝ≥0) : ℝ≥0∞)) := by
  simpa only [nsmul_eq_mul] using OracleVerifier.soundness_of_rbrSoundness_uniform
    (chain_rbrSoundness deg D k) (rbrStages_error_le deg D k) (card_challengeNodesOn_chain deg D k)

end Soundness

end Sumcheck.Relative
