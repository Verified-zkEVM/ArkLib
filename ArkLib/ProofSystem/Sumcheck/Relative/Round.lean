/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import ArkLib.ProofSystem.Sumcheck.Relative.Summand
public import ArkLib.Interactive.Choreo.Notation
public import ArkLib.Interactive.Choreo.Completeness
public import ArkLib.Interactive.Choreo.Projection
public import ArkLib.Interactive.Security.RoundByRound.Tree
public import ArkLib.Data.Probability.Instances

/-!
# One round of relative Sum-check over a summand

`S.round D k W` reduces a claim about the summand `S` with `k + 1` variables left to a claim with
`k` variables left. `W` is the type of the prover's private state and defaults to `Unit`. On the
claim `(t, x)` with oracle data `o`, let `F = S.poly x o`. The prover sends the univariate
polynomial `g(X) = ∑ y : Fin k → Fin d, F(X, D ∘ y)` in the clear (`roundMessage`). The verifier
draws `r : R`, accepts when `∑ i, g(D i) = t`, and outputs the claim `(g(r), S.fixStmt r x)` about
the virtual oracles `S.fixOracle r`. The verifier evaluates `g` itself and makes no oracle
queries. The script is written in the `protocol` notation
(`Interactive.Choreo.ProtocolNotation`).

The script places the check before the challenge line. The check therefore reads only data fixed
before `r` is drawn: the claim and `g`. The check does not stop the run. The verifier
`Choreo.oracleVerifier (S.round D k W)` runs the whole interaction, including the draw of `r`, and
evaluates the check on the completed transcript. The soundness proof uses only that `g` is fixed
before `r` is drawn.

The output oracle map depends only on `r`: it reads neither the claim nor `g`. The output oracle
data `(S.fixOracle r).f o` also depends on the input oracle data `o` (`outputMap_round`).

The prover's private state has any type `W`, and the round passes it on unchanged. The verifier
does not depend on `W` (`oracleVerifier_round`). `round_perfectlyComplete` takes an invariant
`inv` of the statement, the oracle data and the prover state, and a proof
`hinv : S.IsFixInvariant inv` that fixing a variable keeps it.
It goes from `S.relation D inv (k + 1)` to `S.relation D inv k`. A caller with no prover state
uses `inv := ⊤` and `IsFixInvariant.top`.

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
* `Sumcheck.Relative.Summand.roundOutputMap`: the output oracles of a round, `S.fixOracle r` over
  the input oracles.

## Main results

* `Sumcheck.Relative.Summand.oracleVerifier_round`: the verifier of a round is the same for every
  type of prover state.
* `Sumcheck.Relative.Summand.round_perfectlyComplete`: one round is perfectly complete for every
  type of prover state and every invariant that fixing a variable keeps.
* `Sumcheck.Relative.Summand.round_completeness`: the same for the oracle reduction of the round,
  with error `0` for every challenge oracle.
* `Sumcheck.Relative.Summand.round_rbrSoundness`: one round is round-by-round sound with error
  `deg / |R|`.
-/

@[expose] public section

namespace Sumcheck.Relative.Summand

open scoped ENNReal NNReal Interactive.Choreo.ProtocolNotation
open CPoly CompPoly Interactive Interaction OracleComp
open Sumcheck.Impl.Representation (Message evaluate toMessage evaluate_eq toMessage_val)

variable {R : Type} [CommSemiring R] [DecidableEq R] {deg : ℕ} (S : Summand R deg)
  {d : ℕ} (D : Fin d → R)

section Nontrivial

variable [Nontrivial R]

/-- **One round of relative Sum-check over the summand `S`**, as a `Choreo` script on the claim
`(t, x)` with `k + 1` variables left and input oracles `o`. The prover sends the honest round
polynomial `g = roundMessage deg D (S.poly x o)` in the clear. The verifier draws `r`, accepts when
`∑ i, g(D i) = t`, and outputs the claim `(g(r), S.fixStmt r x)` about the virtual oracles
`S.fixOracle r` over `o`. The verifier reads `g` and queries no oracle. The prover's private state
has type `W`, which defaults to `Unit`, and the prover hands it on unchanged. The verifier does
not depend on `W` (`oracleVerifier_round`).

The check line comes before the challenge line, which means the check reads only the claim and
`g`, both fixed before `r` is drawn. The verifier evaluates the check on the completed transcript,
after `r` is drawn. The output oracle map depends only on `r`, and the output oracle data
`(S.fixOracle r).f o` also depends on `o` (`outputMap_round`). -/
def round (k : ℕ) (W : Type := Unit) :
    Choreo.OracleScript (R × S.Stmt (k + 1)) (S.Oracle (k + 1)) (R × S.Stmt k) (S.Oracle k)
      (roundProtocol R deg) W W :=
  protocol
    input (t, x), oracles o
    prover sends g : Message R deg := roundMessage deg D (S.poly x o)
    verifier checks "sum" : ∑ i, evaluate R deg g (D i) = t
    verifier sends challenge r : R
    output (evaluate R deg g r, S.fixStmt r x), oracles (S.fixOracle r).comp o

/-- On the transcript `(g, r)`, the round makes the one check `∑ i, g(D i) = t` and outputs the
claim `(g(r), S.fixStmt r x)` about the oracle data `(S.fixOracle r).f o`. `Choreo.eval` is total:
it records the check and computes the output also on transcripts where the check fails. -/
@[simp]
theorem eval_round (k : ℕ) (W : Type) (t : R) (x : S.Stmt (k + 1))
    (o : (S.Oracle (k + 1)).Data) (g : Message R deg) (r : R) :
    (S.round D k W (t, x)).eval o ⟨g, r, ⟨⟩⟩ =
      ([⟨"sum", decide (∑ i, evaluate R deg g (D i) = t)⟩], (evaluate R deg g r, S.fixStmt r x),
        (S.fixOracle r).f o) :=
  rfl

/-- **The verifier of a round does not depend on the prover state.** The script of
`S.round D k W` differs from that of `S.round D k`, where `W := Unit`, only in the prover's
private state, which the verifier never reads. A theorem about the verifier of `S.round D k`
therefore holds for the verifier of `S.round D k W`. -/
theorem oracleVerifier_round (k : ℕ) (W : Type) :
    Choreo.oracleVerifier (S.round D k W) = Choreo.oracleVerifier (S.round D k) :=
  rfl

/-- **The output oracle map of a round** on the view `⟨g, r, ⟨⟩⟩`: the virtual oracles
`S.fixOracle r` over the input oracles. Since the round message is public, the oracles along the
path are the input oracles and the empty bundle, `(S.Oracle (k + 1)).sum OracleBundle.empty`. The
map reads neither the claim nor `g`. Its output data `(S.fixOracle r).f o` depends on `r` and on
the input oracle data `o`. -/
def roundOutputMap (k : ℕ) :
    (v : ViewTranscript (roundProtocol R deg)) →
      OracleMap (pathBundle (S.Oracle (k + 1)) (roundProtocol R deg) v.path) (S.Oracle k)
  | ⟨_, r, ⟨⟩⟩ => (S.fixOracle r).comp (OracleMap.fst _ _)

omit [Nontrivial R] in
/-- **The output oracle data of a round.** On a view with the challenge `r = v.2.1`, the output
map of the round sends the input oracle data `data.1` to `(S.fixOracle r).f data.1`. -/
theorem roundOutputMap_f (k : ℕ) (v : ViewTranscript (roundProtocol R deg))
    (data : (pathBundle (S.Oracle (k + 1)) (roundProtocol R deg) v.path).Data) :
    (S.roundOutputMap k v).f data = (S.fixOracle v.2.1).f data.1 := by
  rcases v with ⟨g, r, ⟨⟩⟩
  rfl

/-- **The output oracle map of a round does not depend on the claim.** For every claim, the
round's verifier maps the view `⟨g, r, ⟨⟩⟩` to the oracles `S.fixOracle r` over the input
oracles, which is `roundOutputMap`. In particular the map reads neither the claim nor `g`. -/
theorem outputMap_round (k : ℕ) (claim : R × S.Stmt (k + 1)) :
    (Choreo.oracleVerifier (S.round D k)).outputMap claim = S.roundOutputMap k := by
  -- The notation writes the output oracles as `((S.fixOracle r).comp (OracleMap.id _)).weaken`,
  -- which composes `S.fixOracle r` with two identity maps. Each identity map runs the queries
  -- through one more `simulateQ`, and `simulateQ_ofLift_eq_self` removes it (`hid`).
  have hid {A B : OracleBundle} (m : OracleMap A B) : m.comp (OracleMap.id A) = m := by
    obtain ⟨f, impl, law⟩ := m
    simp only [OracleMap.comp, OracleMap.mk.injEq]
    exact ⟨rfl, QueryImpl.ext fun q => simulateQ_ofLift_eq_self (impl q)⟩
  funext v
  rcases v with ⟨g, r, ⟨⟩⟩
  change (((S.fixOracle r).comp (OracleMap.id _)).comp (OracleMap.id _)).comp
    (OracleMap.fst _ _) = (S.fixOracle r).comp (OracleMap.fst _ _)
  rw [hid, hid]

/-- **Perfect completeness of one round**, for every type `W` of prover state and every invariant
`inv` that fixing a variable keeps: from a true claim with `k + 1` variables left and a prover
state `w` that satisfies `inv`, every honest run makes the verifier accept, the output claim with
`k` variables left is true, and the prover hands on the same `w`, which satisfies `inv` for the
output claim. The proof holds for every challenge `r`. The check passes by
`sum_evaluate_roundMessage`, and the output claim holds by `S.poly_fix` and
`evaluate_roundMessage_eq_sum_fixFirstVar`. With `W := Unit` and the invariant `⊤`, the
relations are the true claims. -/
theorem round_perfectlyComplete (k : ℕ) {W : Type}
    (inv : (k : ℕ) → S.Stmt k → (S.Oracle k).Data → W → Prop) (hinv : S.IsFixInvariant inv) :
    Choreo.PerfectlyComplete (S.round D k W) (S.relation D inv (k + 1)) (S.relation D inv k) := by
  rintro ⟨⟨t, x⟩, o⟩ w ⟨hrel, hw⟩ obs hobs
  have hsum : ∑ i, evaluate R deg (roundMessage deg D (S.poly x o)) (D i) = t :=
    (sum_evaluate_roundMessage deg D (S.poly x o)).trans hrel
  simp only [Choreo.jointRun, round, Choreo.withInputOracles] at hobs
  rw [Choreo.jointRunAux_send, Choreo.liftUnif_pure, pure_bind] at hobs
  dsimp only at hobs
  rw [Choreo.jointRunAux_check, Choreo.jointRunAux_challenge] at hobs
  simp only [Choreo.jointRunAux_finish, simulateQ_bind, simulateQ_pure, support_bind,
    support_pure, Set.mem_iUnion, Set.mem_singleton_iff, exists_prop, exists_eq_left,
    Choreo.VerifierComp.eval_monadPure] at hobs
  obtain ⟨_, ⟨r, -, rfl⟩, rfl⟩ := hobs
  dsimp only [OracleMap.weaken, Choreo.PrefixOf.map, OracleMap.comp, OracleMap.id,
    Function.comp_apply]
  simp only [hsum, decide_true, List.all_nil, Bool.and_true, ite_true]
  refine ⟨trivial, ?_, hinv r x o w hw⟩
  simp [language, sumcheckLang, S.poly_fixStmt_fixOracle, evaluate_roundMessage_eq_sum_fixFirstVar]

/-- **Perfect completeness of one round as an oracle reduction**, for every challenge oracle
`oracle`, stateful or stateless: the reduction of the round is complete with error `0` from
`S.relation D inv (k + 1)` to `S.relation D inv k` (`round_perfectlyComplete`). -/
theorem round_completeness (k : ℕ) {W : Type}
    (inv : (k : ℕ) → S.Stmt k → (S.Oracle k).Data → W → Prop) (hinv : S.IsFixInvariant inv)
    (oracle : StatefulOracle unifSpec (challengeSpec oracleRoles (roundProtocol R deg))) :
    (Choreo.oracleReduction (S.round D k W)).completeness oracle
      (S.relation D inv (k + 1)) (S.relation D inv k) 0 :=
  (S.round_perfectlyComplete D k inv hinv).completeness oracle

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
  refine .messageKeep fun g => ?_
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
