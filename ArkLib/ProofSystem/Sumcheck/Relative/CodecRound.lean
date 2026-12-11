/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import ArkLib.ProofSystem.Sumcheck.Relative.Codec
public import ArkLib.ProofSystem.Sumcheck.Relative.Round
public import ArkLib.Interactive.Choreo.Draw

/-!
# One round of relative Sum-check with a codec

`S.roundWith D C k W` is the round `S.round D k W` with the round polynomial sent through the
codec `C`. On the claim `(t, x)` with oracle data `o`, the honest prover sends `C.encode h`, where
`h = roundMessage deg D (S.poly x o)` is the honest round polynomial. The verifier reads the
polynomial `g = C.decode (Rule.grid D) t msg` from the message `msg`, draws `r : R`, accepts when
`∑ i, g(D i) = t`, and outputs the claim `(g(r), S.fixStmt r x)` about the virtual oracles
`S.fixOracle r`. With the plain codec this is today's round, by definition (`roundWith_plain`).

A codec changes only the wire. On the transcript `⟨msg, r, ⟨⟩⟩` the round checks and outputs what
the plain round does on `⟨g, r, ⟨⟩⟩` (`eval_roundWith`). The security theorems follow the proofs
for the plain round with `g` in place of the plain message.

* **Completeness** holds when the codec is lawful for the grid rule:
  `C.decode (Rule.grid D) t (C.encode h) = h` when `t` is the sum of `h` over `D`
  (`roundWith_perfectlyComplete`). The proof applies the law only to honest round polynomials, and
  the law is not necessary: a decoder that keeps the values of `h` at `D` and at every challenge
  also gives a perfectly complete round.
* **Soundness** needs nothing of the codec. The polynomial `g` depends only on the claim and the
  message, both fixed before `r` is drawn, and the argument of `round_rbrSoundness` applies to it
  (`roundWith_rbrSoundness`).

When the codec determines the grid rule, the check always passes (`check_roundWith_of_determines`).
A compressed verifier that skips the check, as production verifiers with `Codec.omitCoeff` do,
then accepts the transcripts that the round accepts and outputs the same claim.

The design is in `docs/design/interaction-rebuild/D21-sumcheck-codecs.md`.

## Main definitions

* `Sumcheck.Relative.Codec.roundProtocol`: the shape of a round with the codec `C`, one message
  in `C.Msg` and then one challenge in `R`.
* `Sumcheck.Relative.Summand.roundWith`: the round with the codec `C` as a `Choreo` script.
* `Sumcheck.Relative.Summand.roundWithOutputMap`: the output oracles of a round with a codec.

## Main results

* `Sumcheck.Relative.Summand.roundWith_plain`: with the plain codec, the round is `S.round D k W`.
* `Sumcheck.Relative.Summand.eval_roundWith`: a round with a codec checks and outputs what the
  plain round does on the decoded message.
* `Sumcheck.Relative.Summand.check_roundWith_of_determines`: when the codec determines the grid
  rule, the check of the round passes on every transcript.
* `Sumcheck.Relative.Summand.roundWith_perfectlyComplete`,
  `Sumcheck.Relative.Summand.roundWith_completeness`: the round is perfectly complete when the
  codec is lawful for the grid rule.
* `Sumcheck.Relative.Summand.roundWith_rbrSoundness`: the round is round-by-round sound with
  error `deg / |R|` for every codec.
-/

@[expose] public section

namespace Sumcheck.Relative

open scoped ENNReal NNReal Interactive.Choreo.ProtocolNotation
open CPoly CompPoly Interactive Interaction OracleComp
open Sumcheck.Impl.Representation (Message evaluate toMessage evaluate_eq toMessage_val)

variable {R : Type} [CommSemiring R] {deg : ℕ}

/-- **The shape of a round with the codec `C`**: the prover sends a public message in `C.Msg`,
then the verifier sends a challenge in `R`. With the plain codec it is `roundProtocol R deg`, by
definition. -/
abbrev Codec.roundProtocol (C : Codec R deg) : OracleProtocol :=
  .liftBind (.message C.Msg) fun _ => .liftBind (.challenge R) fun _ => .pure ()

namespace Summand

variable [DecidableEq R] (S : Summand R deg) {d : ℕ} (D : Fin d → R) (C : Codec R deg)

section Nontrivial

variable [Nontrivial R]

/-- **One round of relative Sum-check over the summand `S` with the codec `C`**, as a `Choreo`
script on the claim `(t, x)` with `k + 1` variables left and input oracles `o`. The prover sends
`C.encode h`, where `h = roundMessage deg D (S.poly x o)` is the honest round polynomial. The
verifier reads the polynomial `g = C.decode (Rule.grid D) t msg` from the message `msg`, draws
`r`, accepts when `∑ i, g(D i) = t`, and outputs the claim `(g(r), S.fixStmt r x)` about the
virtual oracles `S.fixOracle r` over `o`. The prover's private state has type `W`, which defaults
to `Unit`, and the prover hands it on unchanged.

The check is the identity of the grid rule, `(Rule.grid D).apply g = t`, written as the sum it
equals (`Rule.apply_grid`). In this form the round with `Codec.plain` is `S.round D k W` by
definition (`roundWith_plain`). As in `S.round`, the check line comes before the challenge line:
the check reads only the claim and `msg`, both fixed before `r` is drawn. -/
def roundWith (k : ℕ) (W : Type := Unit) :
    Choreo.OracleScript (R × S.Stmt (k + 1)) (S.Oracle (k + 1)) (R × S.Stmt k) (S.Oracle k)
      C.roundProtocol W W :=
  protocol
    input (t, x), oracles o
    prover sends msg : C.Msg := C.encode (roundMessage deg D (S.poly x o))
    verifier checks "sum" : ∑ i, evaluate R deg (C.decode (Rule.grid D) t msg) (D i) = t
    verifier sends challenge r : R
    output (evaluate R deg (C.decode (Rule.grid D) t msg) r, S.fixStmt r x),
      oracles (S.fixOracle r).comp o

/-- **With the plain codec, the round is today's round**, by definition. -/
theorem roundWith_plain (k : ℕ) (W : Type) : S.roundWith D .plain k W = S.round D k W :=
  rfl

/-- **A codec changes only the wire.** On the transcript `⟨msg, r, ⟨⟩⟩`, the round with the codec
`C` makes the check and outputs the claim and oracle data that the plain round makes on
`⟨g, r, ⟨⟩⟩`, where `g = C.decode (Rule.grid D) t msg` is the decoded polynomial (`eval_round`).
This holds also on transcripts where the check fails. -/
@[simp]
theorem eval_roundWith (k : ℕ) (W : Type) (t : R) (x : S.Stmt (k + 1))
    (o : (S.Oracle (k + 1)).Data) (msg : C.Msg) (r : R) :
    (S.roundWith D C k W (t, x)).eval o ⟨msg, r, ⟨⟩⟩ =
      (S.round D k W (t, x)).eval o ⟨C.decode (Rule.grid D) t msg, r, ⟨⟩⟩ :=
  rfl

/-- **The check of a round with a codec that determines the grid rule always passes.** If every
message decodes to a polynomial whose sum over `D` is the claim, then the round's one check is
`true` on every transcript. A verifier that skips the check therefore accepts the same
transcripts and outputs the same claim. Its list of checks is empty instead of
`[⟨"sum", true⟩]`. With `Codec.omitCoeff_determines_iff`, this applies to `Codec.omitCoeff j`
exactly when the grid rule's weight on the coefficient of `X ^ j` is `1`. -/
theorem check_roundWith_of_determines (hC : C.Determines (Rule.grid D)) (k : ℕ) (W : Type)
    (t : R) (x : S.Stmt (k + 1)) (o : (S.Oracle (k + 1)).Data) (msg : C.Msg) (r : R) :
    ((S.roundWith D C k W (t, x)).eval o ⟨msg, r, ⟨⟩⟩).1 = [⟨"sum", true⟩] := by
  have h := hC t msg
  rw [Rule.apply_grid] at h
  rw [eval_roundWith, eval_round, h]
  simp

/-- **The verifier of a round with a codec does not depend on the prover state.** The script of
`S.roundWith D C k W` differs from that of `S.roundWith D C k`, where `W := Unit`, only in the
prover's private state, which the verifier never reads. -/
theorem oracleVerifier_roundWith (k : ℕ) (W : Type) :
    Choreo.oracleVerifier (S.roundWith D C k W) = Choreo.oracleVerifier (S.roundWith D C k) :=
  rfl

/-- **The output oracle map of a round with a codec** on the view `⟨msg, r, ⟨⟩⟩`: the virtual
oracles `S.fixOracle r` over the input oracles. It is `roundOutputMap` with the message type
`C.Msg`, and it reads neither the claim nor `msg`. -/
def roundWithOutputMap (k : ℕ) :
    (v : ViewTranscript C.roundProtocol) →
      OracleMap (pathBundle (S.Oracle (k + 1)) C.roundProtocol v.path) (S.Oracle k)
  | ⟨_, r, ⟨⟩⟩ => (S.fixOracle r).comp (OracleMap.fst _ _)

/-- **The output oracle map of a round with a codec does not depend on the claim.** For every
claim, the round's verifier maps the view `⟨msg, r, ⟨⟩⟩` to the oracles `S.fixOracle r` over the
input oracles, which is `roundWithOutputMap`. -/
theorem outputMap_roundWith (k : ℕ) (claim : R × S.Stmt (k + 1)) :
    (Choreo.oracleVerifier (S.roundWith D C k)).outputMap claim = S.roundWithOutputMap C k := by
  -- As in `outputMap_round`, the notation composes `S.fixOracle r` with two identity maps, and
  -- `simulateQ_ofLift_eq_self` removes them (`hid`).
  have hid {A B : OracleBundle} (m : OracleMap A B) : m.comp (OracleMap.id A) = m := by
    obtain ⟨f, impl, law⟩ := m
    simp only [OracleMap.comp, OracleMap.mk.injEq]
    exact ⟨rfl, QueryImpl.ext fun q => simulateQ_ofLift_eq_self (impl q)⟩
  funext v
  rcases v with ⟨msg, r, ⟨⟩⟩
  change (((S.fixOracle r).comp (OracleMap.id _)).comp (OracleMap.id _)).comp
    (OracleMap.fst _ _) = (S.fixOracle r).comp (OracleMap.fst _ _)
  rw [hid, hid]

/-- **Perfect completeness of one round with a codec**, when the codec is lawful for the grid
rule, for every type `W` of prover state and every invariant `inv` that fixing a variable keeps.
From a true claim `(t, x)`, the claim `t` is the sum of the honest round polynomial `h` over `D`,
which is `(Rule.grid D).apply h` (`Rule.apply_grid`). The law `hC` then decodes the honest message
`C.encode h` to `h`, and the run is that of `round_perfectlyComplete`. The law is used only at
the honest round polynomials. -/
theorem roundWith_perfectlyComplete (hC : C.Lawful (Rule.grid D)) (k : ℕ) {W : Type}
    (inv : (k : ℕ) → S.Stmt k → (S.Oracle k).Data → W → Prop) (hinv : S.IsFixInvariant inv) :
    Choreo.PerfectlyComplete (S.roundWith D C k W) (S.relation D inv (k + 1))
      (S.relation D inv k) := by
  rintro ⟨⟨t, x⟩, o⟩ w ⟨hrel, hw⟩ obs hobs
  have hsum : ∑ i, evaluate R deg (roundMessage deg D (S.poly x o)) (D i) = t :=
    (sum_evaluate_roundMessage deg D (S.poly x o)).trans hrel
  have hdec : C.decode (Rule.grid D) t (C.encode (roundMessage deg D (S.poly x o))) =
      roundMessage deg D (S.poly x o) := by
    have h := hC (roundMessage deg D (S.poly x o))
    rwa [Rule.apply_grid, hsum] at h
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
  refine ⟨trivial, ?_, hinv r x o w hw⟩
  simp [language, sumcheckLang, S.poly_fixStmt_fixOracle, evaluate_roundMessage_eq_sum_fixFirstVar]

/-- **Perfect completeness of one round with a codec as an oracle reduction**, when the codec is
lawful for the grid rule, for every challenge oracle `oracle`, stateful or stateless: the reduction
is complete with error `0` (`roundWith_perfectlyComplete`). -/
theorem roundWith_completeness (hC : C.Lawful (Rule.grid D)) (k : ℕ) {W : Type}
    (inv : (k : ℕ) → S.Stmt k → (S.Oracle k).Data → W → Prop) (hinv : S.IsFixInvariant inv)
    (oracle : StatefulOracle unifSpec (challengeSpec oracleRoles C.roundProtocol)) :
    (Choreo.oracleReduction (S.roundWith D C k W)).completeness oracle
      (S.relation D inv (k + 1)) (S.relation D inv k) 0 :=
  (S.roundWith_perfectlyComplete D C hC k inv hinv).completeness oracle

end Nontrivial

section Soundness

variable [IsDomain R] [Fintype R] [SampleableType R]

/-- **Round-by-round soundness of one round with a codec**, with error `deg / |R|` at its
challenge, for every codec `C`, when `R` is a finite commutative semiring satisfying `IsDomain R`
and the challenge is uniform.
The decoded polynomial `g = C.decode (Rule.grid D) t msg` depends only on the claim and the
message, both fixed before `r` is drawn. The argument of `round_rbrSoundness` applies to `g`. On a
false claim, either the check fails or `g` and the honest round polynomial have different sums
over `D`. In the second case the output claim is true only if the two agree at `r`, which has
probability at most `deg / |R|` (`Probability.prob_agreement_of_sum_ne`). The theorem assumes
nothing of the codec. A codec that decodes badly can only make the honest prover fail. -/
theorem roundWith_rbrSoundness (k : ℕ) :
    (Choreo.oracleVerifier (S.roundWith D C k)).rbrSoundness (S.language D (k + 1))
      (S.language D k) ⟨Choreo.uniformDraw C.roundProtocol⟩
      (fun _ => (((deg : ℝ≥0) / Fintype.card R : ℝ≥0) : ℝ≥0∞)) := by
  refine RBRSoundnessTree.oracleVerifier_rbrSoundness _ _ _ _ _ fun ⟨⟨t, x⟩, o⟩ hfalse => ?_
  refine .messageKeep fun msg => ?_
  set g := C.decode (Rule.grid D) t msg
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
  · rw [Choreo.oracleVerifier_validAcceptance_iff, eval_roundWith, eval_round] at hacc
    simp only [List.mem_singleton, forall_eq] at hacc
    exact ⟨of_decide_eq_true hacc.1, hacc.2⟩

end Soundness

end Summand

end Sumcheck.Relative
