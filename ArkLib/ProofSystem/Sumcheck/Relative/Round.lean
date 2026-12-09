/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import ArkLib.ProofSystem.Sumcheck.Relative.Summand
public import ArkLib.Interactive.Security.RoundByRound.Tree
public import ArkLib.Data.Probability.Instances

/-!
# One round of relative Sum-check over a summand

`S.round D k` reduces a claim about the summand `S` with `k + 1` variables left to a claim with
`k` variables left. On the claim `(t, x)` with oracle data `o`, let `F = S.poly x o`. The prover
sends the univariate polynomial `g(X) = ∑ y : Fin k → Fin d, F(X, D ∘ y)` as an oracle
(`roundMessage`). The verifier draws `r : R`, checks `∑ i, g(D i) = t` with `d` queries to `g`
(`roundCheck`), and outputs the claim `(g(r), S.fixStmt r x)` about the virtual oracles
`S.fixOracle r`. The output oracles do not depend on the claim (`outputMap_round`).

If the input claim is false and the check passes, the prover's message sums to `t` over `D` and
the honest message does not. The two messages are then different polynomials of degree at most
`deg`. By `S.poly_fix` the output claim is true only if they agree at `r`. When `R` is a finite
integral domain and `r` is uniform on `R`, this has probability at most `deg / |R|`. The soundness
theorem therefore assumes `IsDomain R` and `Fintype R` and draws the challenge uniformly. Without
`IsDomain R` the bound can fail: over `ZMod 4`, the polynomial `2X` has degree `1` and the two
roots `0` and `2`.

## Main definitions

* `Sumcheck.Relative.Summand.round`: the round as a `Choreo` script. Its verifier, prover and
  reduction are `Choreo.oracleVerifier`, `Choreo.oracleProver` and `Choreo.oracleReduction` of the
  script.
* `Sumcheck.Relative.Summand.roundOutputMap`: the output oracles of a round, `S.fixOracle r`.

## Main results

* `Sumcheck.Relative.Summand.round_completeness`: one round is perfectly complete.
* `Sumcheck.Relative.Summand.round_rbrSoundness`: one round is round-by-round sound with error
  `deg / |R|`.
-/

@[expose] public section

namespace Sumcheck.Relative.Summand

open scoped ENNReal NNReal
open CPoly CompPoly Interactive Interaction OracleComp
open Interactive.Choreo (VerifierComp)
open Sumcheck.Impl.Representation (Message evaluate toMessage evaluate_eq toMessage_val)

variable {R : Type} [CommSemiring R] [DecidableEq R] {deg : ℕ} (S : Summand R deg)
  {d : ℕ} (D : Fin d → R)

section Nontrivial

variable [Nontrivial R]

/-- **One round of relative Sum-check over the summand `S`**, as a `Choreo` script on the claim
`(t, x)` with `k + 1` variables left. The prover sends `roundMessage deg D (S.poly x o)` as an
oracle `g`, where `o` is the input oracle data. The verifier draws `r`, checks
`∑ i, g(D i) = t` with `d` queries to `g`, and outputs the claim `(g(r), S.fixStmt r x)` about the
virtual oracles `S.fixOracle r`. Because the check sits in the body of `finish`, the output
oracle map does not depend on the claim. -/
def round (k : ℕ) (claim : R × S.Stmt (k + 1)) :
    Choreo .oracle (.base (S.Oracle (k + 1))) (S.Oracle k) Unit Unit (R × S.Stmt k)
      (roundProtocol R deg) :=
  .sendOracleInterface (Message R deg) (Interpreted.messageInterface (evaluate R deg))
    (fun () o => pure (roundMessage deg D (S.poly claim.2 o), ())) fun g =>
  .challenge R fun r =>
  .finish ((S.fixOracle r).comp (OracleMap.fst _ _)) do
    let value ← roundCheck deg D g claim.1 r
    pure (value, S.fixStmt r claim.2)

/-- On the transcript `(g, r)`, the round makes the one check `∑ i, g(D i) = t` and outputs the
claim `(g(r), S.fixStmt r x)` about the oracle data `(S.fixOracle r).f o`. `Choreo.eval` is total:
it records the check and computes the output also on transcripts where the check fails. -/
@[simp]
theorem eval_round (k : ℕ) (t : R) (x : S.Stmt (k + 1)) (o : (S.Oracle (k + 1)).Data)
    (g : Message R deg) (r : R) :
    (S.round D k (t, x)).eval o ⟨g, r, ⟨⟩⟩ =
      ([⟨"sum", decide (∑ i, evaluate R deg g (D i) = t)⟩], (evaluate R deg g r, S.fixStmt r x),
        (S.fixOracle r).f o) := by
  dsimp only [round, Choreo.eval]
  rw [VerifierComp.eval_monadBind, eval_roundCheck]
  rfl

/-- **The output oracles of a round** on the view `v` with challenge `r`: the oracles
`S.fixOracle r` over the input oracles. They query neither the claim nor the round message
(`outputMap_round`). -/
def roundOutputMap (k : ℕ) :
    (v : ViewTranscript (roundProtocol R deg)) →
      OracleMap (pathBundle (S.Oracle (k + 1)) (roundProtocol R deg) v.path) (S.Oracle k)
  | ⟨⟨⟩, r, ⟨⟩⟩ =>
    ((S.fixOracle r).comp (OracleMap.fst _ _)).comp
      ((OracleMap.fst _ _).pair ((OracleMap.fst _ _).comp (OracleMap.snd _ _)))

/-- The output oracle map of the round's verifier is `roundOutputMap` for every claim. -/
theorem outputMap_round (k : ℕ) (claim : R × S.Stmt (k + 1)) :
    (Choreo.oracleVerifier (S.round D k)).outputMap claim = S.roundOutputMap k := by
  funext v
  rcases v with ⟨⟨⟩, r, ⟨⟩⟩
  rfl

/-- **Perfect completeness of one round**, for every stateless challenge implementation
(`.ofStateless challenges`): from a true claim with `k + 1` variables left, the honest prover
makes the verifier accept, and the output claim with `k` variables left is true. The check passes
by `sum_evaluate_roundMessage`, and the output claim holds by `S.poly_fix` and
`evaluate_roundMessage_eq_sum_fixFirstVar`. -/
theorem round_completeness (k : ℕ)
    (challenges : QueryImpl (challengeSpec oracleRoles (roundProtocol R deg)) ProbComp) :
    (Choreo.oracleReduction (S.round D k)).completeness (.ofStateless challenges)
      {q | q.1 ∈ S.language D (k + 1)} {q | q.1 ∈ S.language D k} 0 := by
  refine Choreo.oracleReduction_completeness_of_jointRun _ _ _ ?_ _
  rintro ⟨⟨t, x⟩, o⟩ ⟨⟩ hrel obs hobs
  simp only [Choreo.jointRun, round] at hobs
  rw [Choreo.jointRunAux_sendOracleInterface, Choreo.liftUnif_pure, pure_bind] at hobs
  dsimp only at hobs
  rw [Choreo.jointRunAux_challenge] at hobs
  simp only [Choreo.jointRunAux_finish, simulateQ_bind, simulateQ_pure, support_bind,
    support_pure, Set.mem_iUnion, Set.mem_singleton_iff, exists_prop, exists_eq_left,
    VerifierComp.eval_monadBind, VerifierComp.eval_monadPure, eval_roundCheck] at hobs
  obtain ⟨res, ⟨r, -, rfl⟩, rfl⟩ := hobs
  change ∑ y, (S.poly x o).val.eval (D ∘ y) = t at hrel
  dsimp only [OracleMap.snd, OracleMap.fst, OracleMap.comp, Function.comp_apply]
  simp only [sum_evaluate_roundMessage, hrel]
  simp [language, sumcheckLang, S.poly_fixStmt_fixOracle,
    evaluate_roundMessage_eq_sum_fixFirstVar]

end Nontrivial

section Soundness

variable [IsDomain R] [Fintype R] [SampleableType R]

/-- **Round-by-round soundness of one round**, with error `deg / |R|` at its challenge, when `R` is
a finite integral domain and the challenge is drawn uniformly (`draw`). Let `F` be the summand of
a false claim `(t, x)`. The prover's message `g` either fails the check, or sums to `t` over `D`
while the honest message for `F` does not. In the second case the two messages differ. By
`S.poly_fix` the output claim is true only if `g` agrees with the honest message at `r`, which has
probability at most `deg / |R|` (`Probability.prob_agreement_of_sum_ne`). The bound holds for every
summand. -/
theorem round_rbrSoundness (k : ℕ) :
    (Choreo.oracleVerifier (S.round D k)).rbrSoundness (S.language D (k + 1))
      (S.language D k) ⟨draw R deg⟩
      (fun _ => (((deg : ℝ≥0) / Fintype.card R : ℝ≥0) : ℝ≥0∞)) := by
  refine RBRSoundnessTree.oracleVerifier_rbrSoundness _ _ _ _ _ fun ⟨⟨t, x⟩, o⟩ hfalse => ?_
  refine .oracleKeep fun g => ?_
  let good (r : R) : Prop := (∑ i, evaluate R deg g (D i) = t) ∧
    ((evaluate R deg g r, S.fixStmt r x), (S.fixOracle r).f o) ∈ S.language D k
  refine .oracleChallenge good (fun _ => ?_) fun r => .done fun hbad hacc => hbad ?_
  · change Pr{let r ← $ᵗ R}[good r] ≤ (((deg : ℝ≥0) / Fintype.card R : ℝ≥0) : ℝ≥0∞)
    by_cases hsum : ∑ i, evaluate R deg g (D i) = t
    · obtain ⟨a, ha⟩ : ∃ a, evaluate R deg (roundMessage deg D (S.poly x o)) (D a) ≠
          evaluate R deg g (D a) := by
        by_contra! h
        exact hfalse ((sum_evaluate_roundMessage deg D (S.poly x o)).symm.trans
          ((Finset.sum_congr rfl fun a _ => h a).trans hsum))
      refine (prEvent_mono _ _ _ fun r hr => ?_).trans (Probability.prob_agreement_of_sum_ne {D a}
        (toMessage R deg (roundMessage deg D (S.poly x o))) (toMessage R deg g)
        (by simpa [← evaluate_eq] using ha))
      rw [← evaluate_eq, ← evaluate_eq, evaluate_roundMessage_eq_sum_fixFirstVar,
        ← S.poly_fixStmt_fixOracle]
      exact hr.2
    · exact (prEvent_eq_zero_of_forall_not _ _ fun r hr => hsum hr.1).trans_le bot_le
  · rw [Choreo.oracleVerifier_validAcceptance_iff, eval_round] at hacc
    simp only [List.mem_singleton, forall_eq] at hacc
    exact ⟨of_decide_eq_true hacc.1, hacc.2⟩

end Soundness

end Sumcheck.Relative.Summand
