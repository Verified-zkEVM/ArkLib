/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import ArkLib.ProofSystem.Sumcheck.Relative.Weighted
public import ArkLib.ProofSystem.Sumcheck.Relative.CodecRound

/-!
# One round of weighted relative Sum-check with a codec

`S.roundWith C k W` reduces a weighted claim about `S : WeightedSummand R deg d` with `k + 1`
variables left to a weighted claim with `k` variables left, with the round polynomial sent
through the codec `C`. On the claim `(t, x)` with oracle data `o`, the honest prover sends
`C.encode h`, where `h = S.honestMessage x o` is the honest round polynomial. The verifier reads
the polynomial `g = C.decode (S.rule x) t msg` from the message `msg`, draws `r : R`, accepts when
the rule of the round holds,

`∑ i, S.weight x 0 i · g(S.grid i) = t`,

and outputs the claim `(g(r), S.fixStmt r x)` about the virtual oracles `S.fixOracle r`. The check
is `(S.rule x).apply g = t`, written as the sum it equals (`WeightedSummand.rule_apply`), as the
round of `Summand.roundWith` writes the grid rule.

Security follows design record D21 (section 5.1). It uses the two language laws of
`Sumcheck/Relative/Weighted.lean` and the separation step for rules whose nodes are points.

* **Completeness** holds when the codec is lawful for the rule of every statement:
  `C.decode (S.rule x) t (C.encode h) = h` when `t = (S.rule x).apply h`
  (`roundWith_perfectlyComplete`).
* **Soundness** needs nothing of the codec. On a false claim the honest `h` does not satisfy the
  rule at `t`. If the decoded `g` does, then the two differ at some grid point `S.grid a`, and they
  agree at a uniform `r` with probability at most `deg / |R|`
  (`Probability.prob_agreement_of_sum_ne` on `{S.grid a}`). By the second language law, the
  output claim is true exactly when they agree at `r` (`roundWith_rbrSoundness`).

When the codec determines the rule, the check always passes (`check_roundWith_of_determines`). A
verifier that skips the check then accepts the transcripts that the round accepts and outputs the
same claim. Design record D21 (section 11, item 6) reports such verifiers, with `Codec.omitCoeff 0`
on Gruen's rule, in production code. Only the round's sum check is redundant: the final check
after the loop still decides the claim.

## Main definitions

* `Sumcheck.Relative.WeightedSummand.roundWith`: the weighted round with the codec `C` as a
  `Choreo` script.

## Main results

* `Sumcheck.Relative.WeightedSummand.eval_roundWith`: the check and the output of a round.
* `Sumcheck.Relative.WeightedSummand.eval_roundWith_eq_plain`: a round with a codec checks and
  outputs what the round with the plain codec does on the decoded message.
* `Sumcheck.Relative.WeightedSummand.check_roundWith_of_determines`: when the codec determines
  the round's rule, the check passes on every transcript.
* `Sumcheck.Relative.WeightedSummand.roundWith_perfectlyComplete`,
  `Sumcheck.Relative.WeightedSummand.roundWith_completeness`: the round is perfectly complete when
  the codec is lawful for the round's rules.
* `Sumcheck.Relative.prob_evaluate_eq_le_of_weighted_sum_ne`: the separation step for rules
  whose nodes are points.
* `Sumcheck.Relative.WeightedSummand.roundWith_rbrSoundness`: the round is round-by-round sound
  with error `deg / |R|` for every codec.
-/

@[expose] public section

namespace Sumcheck.Relative.WeightedSummand

open scoped ENNReal NNReal Interactive.Choreo.ProtocolNotation
open CPoly CompPoly Interactive Interaction OracleComp
open Sumcheck.Impl.Representation (Message evaluate toMessage evaluate_eq)

variable {R : Type} [CommSemiring R] [DecidableEq R] {deg d : ℕ} (S : WeightedSummand R deg d)
  (C : Codec R deg)

section Nontrivial

variable [Nontrivial R]

/-- **One round of weighted relative Sum-check over `S` with the codec `C`**, as a `Choreo` script
on the claim `(t, x)` with `k + 1` variables left and input oracles `o`. The prover sends
`C.encode h`, where `h = S.honestMessage x o` is the honest round polynomial. The verifier reads
the polynomial `g = C.decode (S.rule x) t msg` from the message `msg`, draws `r`, accepts when
`∑ i, S.weight x 0 i · g(S.grid i) = t`, and outputs the claim `(g(r), S.fixStmt r x)` about the
virtual oracles `S.fixOracle r` over `o`. The prover's private state has type `W`, which defaults
to `Unit`, and the prover hands it on unchanged.

The check is the identity `(S.rule x).apply g = t` of the round's rule, written as the sum it
equals (`rule_apply`). The check line comes before the challenge line: the check reads only the
claim and `msg`, both fixed before `r` is drawn. -/
def roundWith (k : ℕ) (W : Type := Unit) :
    Choreo.OracleScript (R × S.Stmt (k + 1)) (S.Oracle (k + 1)) (R × S.Stmt k) (S.Oracle k)
      C.roundProtocol W W :=
  protocol
    input (t, x), oracles o
    prover sends msg : C.Msg := C.encode (S.honestMessage x o)
    verifier checks "sum" :
      ∑ i, S.weight x 0 i * evaluate R deg (C.decode (S.rule x) t msg) (S.grid i) = t
    verifier sends challenge r : R
    output (evaluate R deg (C.decode (S.rule x) t msg) r, S.fixStmt r x),
      oracles (S.fixOracle r).comp o

/-- **The check and the output of a round.** On the transcript `⟨msg, r, ⟨⟩⟩`, with
`g = C.decode (S.rule x) t msg`, the round makes the one check
`∑ i, S.weight x 0 i · g(S.grid i) = t` and outputs the claim `(g(r), S.fixStmt r x)` about the
oracle data `(S.fixOracle r).f o`. This holds also on transcripts where the check fails. -/
@[simp]
theorem eval_roundWith (k : ℕ) (W : Type) (t : R) (x : S.Stmt (k + 1))
    (o : (S.Oracle (k + 1)).Data) (msg : C.Msg) (r : R) :
    (S.roundWith C k W (t, x)).eval o ⟨msg, r, ⟨⟩⟩ =
      ([⟨"sum", decide (∑ i, S.weight x 0 i *
          evaluate R deg (C.decode (S.rule x) t msg) (S.grid i) = t)⟩],
        (evaluate R deg (C.decode (S.rule x) t msg) r, S.fixStmt r x), (S.fixOracle r).f o) :=
  rfl

/-- **A codec changes only the wire.** On the transcript `⟨msg, r, ⟨⟩⟩`, the round with the codec
`C` makes the check and outputs the claim and oracle data that the round with the plain codec
makes on `⟨g, r, ⟨⟩⟩`, where `g = C.decode (S.rule x) t msg` is the decoded polynomial. -/
theorem eval_roundWith_eq_plain (k : ℕ) (W : Type) (t : R) (x : S.Stmt (k + 1))
    (o : (S.Oracle (k + 1)).Data) (msg : C.Msg) (r : R) :
    (S.roundWith C k W (t, x)).eval o ⟨msg, r, ⟨⟩⟩ =
      (S.roundWith .plain k W (t, x)).eval o ⟨C.decode (S.rule x) t msg, r, ⟨⟩⟩ :=
  rfl

/-- **The check of a round with a codec that determines the round's rule always passes.** If
every message decodes, at every claim `t`, to a polynomial that satisfies the rule `S.rule x` at
`t`, then the round's one check is `true` on every transcript. A verifier that skips the check
therefore accepts the same transcripts and outputs the same claim. -/
theorem check_roundWith_of_determines (k : ℕ) (W : Type) (t : R) (x : S.Stmt (k + 1))
    (hC : C.Determines (S.rule x)) (o : (S.Oracle (k + 1)).Data) (msg : C.Msg) (r : R) :
    ((S.roundWith C k W (t, x)).eval o ⟨msg, r, ⟨⟩⟩).1 = [⟨"sum", true⟩] := by
  have h := hC t msg
  rw [rule_apply] at h
  rw [eval_roundWith, h]
  simp

/-- **The verifier of a weighted round does not depend on the prover state.** The script of
`S.roundWith C k W` differs from that of `S.roundWith C k`, where `W := Unit`, only in the
prover's private state, which the verifier never reads. -/
theorem oracleVerifier_roundWith (k : ℕ) (W : Type) :
    Choreo.oracleVerifier (S.roundWith C k W) = Choreo.oracleVerifier (S.roundWith C k) :=
  rfl

/-- **Perfect completeness of one weighted round with a codec**, when the codec is lawful for the
rule of every statement with `k + 1` variables left, for every type `W` of prover state and every
invariant `inv` that fixing a variable keeps. From a true claim `(t, x)`, the honest message `h`
satisfies the rule at `t` (`mem_language_succ_iff`), the law `hC` decodes `C.encode h` to `h`, and
the output claim `(h(r), S.fixStmt r x)` is true for every `r` (`mem_language_fix_iff`). The law
is used only at the honest round polynomials. -/
theorem roundWith_perfectlyComplete (k : ℕ) (hC : ∀ x : S.Stmt (k + 1), C.Lawful (S.rule x))
    {W : Type} (inv : (k : ℕ) → S.Stmt k → (S.Oracle k).Data → W → Prop)
    (hinv : S.IsFixInvariant inv) :
    Choreo.PerfectlyComplete (S.roundWith C k W) (S.relation inv (k + 1)) (S.relation inv k) := by
  rintro ⟨⟨t, x⟩, o⟩ w ⟨hrel, hw⟩ obs hobs
  have happly : (S.rule x).apply (S.honestMessage x o) = t :=
    (S.mem_language_succ_iff t x o).mp hrel
  have hsum : ∑ i, S.weight x 0 i * evaluate R deg (S.honestMessage x o) (S.grid i) = t :=
    (S.rule_apply x _).symm.trans happly
  have hdec : C.decode (S.rule x) t (C.encode (S.honestMessage x o)) = S.honestMessage x o := by
    have h := hC x (S.honestMessage x o)
    rwa [happly] at h
  simp only [Choreo.jointRun, roundWith, Choreo.withInputOracles] at hobs
  rw [Choreo.jointRunAux_send, Choreo.liftUnif_pure, pure_bind] at hobs
  dsimp only at hobs
  rw [Choreo.jointRunAux_check, Choreo.jointRunAux_challenge] at hobs
  simp only [Choreo.jointRunAux_finish, simulateQ_bind, simulateQ_pure, support_bind,
    support_pure, Set.mem_iUnion, Set.mem_singleton_iff, exists_prop, exists_eq_left,
    Choreo.VerifierComp.eval_monadPure] at hobs
  obtain ⟨_, ⟨r, -, rfl⟩, rfl⟩ := hobs
  dsimp only [OracleMap.weaken, Choreo.PrefixOf.map, OracleMap.comp, OracleMap.id,
    Function.comp_apply]
  simp only [hdec, hsum, decide_true, List.all_nil, Bool.and_true, ite_true]
  exact ⟨trivial, (S.mem_language_fix_iff _ r x o).mpr rfl, hinv r x o w hw⟩

/-- **Perfect completeness of one weighted round as an oracle reduction**, when the codec is
lawful for the round's rules, for every challenge oracle `oracle`, stateful or stateless: the
reduction is complete with error `0` (`roundWith_perfectlyComplete`). -/
theorem roundWith_completeness (k : ℕ) (hC : ∀ x : S.Stmt (k + 1), C.Lawful (S.rule x))
    {W : Type} (inv : (k : ℕ) → S.Stmt k → (S.Oracle k).Data → W → Prop)
    (hinv : S.IsFixInvariant inv)
    (oracle : StatefulOracle unifSpec (challengeSpec oracleRoles C.roundProtocol)) :
    (Choreo.oracleReduction (S.roundWith C k W)).completeness oracle
      (S.relation inv (k + 1)) (S.relation inv k) 0 :=
  (S.roundWith_perfectlyComplete C k hC inv hinv).completeness oracle

end Nontrivial

section Soundness

variable [IsDomain R] [Fintype R] [SampleableType R]

omit [DecidableEq R] in
/-- **The separation step for rules whose nodes are points.** If two round polynomials `h` and `g`
of degree at most `deg` have different weighted sums `∑ i, w i · h(D i)` and `∑ i, w i · g(D i)`
over the points `D`, they differ at some point `D a`. They are therefore different polynomials,
and a uniform `r` makes them agree with probability at most `deg / |R|`
(`Probability.prob_agreement_of_sum_ne` on `{D a}`). The weights may be anything, including `0`
and repeated points. With every weight `1` it is the step of the plain round. -/
theorem _root_.Sumcheck.Relative.prob_evaluate_eq_le_of_weighted_sum_ne {d : ℕ} (D w : Fin d → R)
    (h g : Message R deg)
    (hne : ∑ i, w i * evaluate R deg h (D i) ≠ ∑ i, w i * evaluate R deg g (D i)) :
    Pr{let r ← $ᵗ R}[evaluate R deg h r = evaluate R deg g r] ≤
      (((deg : ℝ≥0) / Fintype.card R : ℝ≥0) : ℝ≥0∞) := by
  classical
  obtain ⟨a, ha⟩ : ∃ a, evaluate R deg h (D a) ≠ evaluate R deg g (D a) := by
    by_contra! H
    exact hne (Finset.sum_congr rfl fun a _ => by rw [H a])
  refine (prEvent_mono _ _ _ fun r hr => ?_).trans (Probability.prob_agreement_of_sum_ne {D a}
    (toMessage R deg h) (toMessage R deg g) (by simpa [← evaluate_eq] using ha))
  rw [← evaluate_eq, ← evaluate_eq]
  exact hr

/-- **Round-by-round soundness of one weighted round with a codec**, with error `deg / |R|` at its
challenge, for every codec `C`, when `R` is a finite commutative semiring satisfying `IsDomain R`
and the challenge is uniform. The decoded polynomial `g = C.decode (S.rule x) t msg` depends only
on the claim and the message, both fixed before `r` is drawn. On a false claim, the honest
message `h` does not satisfy the round's rule at `t` (`mem_language_succ_iff`). Either the check
fails, or `g` satisfies the rule and differs from `h` at some grid point. In the second case the
output claim is true only if `g` and `h` agree at `r` (`mem_language_fix_iff`), which has
probability at most `deg / |R|` (`prob_evaluate_eq_le_of_weighted_sum_ne`). The theorem assumes
nothing of the codec. -/
theorem roundWith_rbrSoundness (k : ℕ) :
    (Choreo.oracleVerifier (S.roundWith C k)).rbrSoundness (S.language (k + 1))
      (S.language k) ⟨Choreo.uniformDraw C.roundProtocol⟩
      (fun _ => (((deg : ℝ≥0) / Fintype.card R : ℝ≥0) : ℝ≥0∞)) := by
  refine RBRSoundnessTree.oracleVerifier_rbrSoundness _ _ _ _ _ fun ⟨⟨t, x⟩, o⟩ hfalse => ?_
  refine .messageKeep fun msg => ?_
  set g := C.decode (S.rule x) t msg
  let good (r : R) : Prop := (∑ i, S.weight x 0 i * evaluate R deg g (S.grid i) = t) ∧
    ((evaluate R deg g r, S.fixStmt r x), (S.fixOracle r).f o) ∈ S.language k
  refine .oracleChallenge good (fun _ => ?_) fun r => .done fun hbad hacc => hbad ?_
  · change Pr{let r ← $ᵗ R}[good r] ≤ (((deg : ℝ≥0) / Fintype.card R : ℝ≥0) : ℝ≥0∞)
    by_cases hsum : ∑ i, S.weight x 0 i * evaluate R deg g (S.grid i) = t
    · refine (prEvent_mono _ _ _ fun r hr => (S.mem_language_fix_iff _ r x o).mp hr.2).trans
        (prob_evaluate_eq_le_of_weighted_sum_ne S.grid (S.weight x 0) _ g fun heq => ?_)
      refine hfalse ((S.mem_language_succ_iff t x o).mpr ?_)
      rw [rule_apply, heq, hsum]
    · exact (prEvent_eq_zero_of_forall_not _ _ fun r hr => hsum hr.1).trans_le bot_le
  · rw [Choreo.oracleVerifier_validAcceptance_iff, eval_roundWith] at hacc
    simp only [List.mem_singleton, forall_eq] at hacc
    exact ⟨of_decide_eq_true hacc.1, hacc.2⟩

end Soundness

end Sumcheck.Relative.WeightedSummand
