/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/

import ArkLib.Interactive.Security.RoundByRound.Tree
import ArkLib.ProofSystem.Sumcheck.Loop
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.Roots

/-!
# Acceptance tests for `RBRSoundnessTree`

These tests exercise `RBRSoundnessTree` on a multi-round oracle verifier and on a plain one-round
verifier, and check the axioms of the results.

1. The Sum-check loop `Sumcheck.Summand.sumcheck` with `k` rounds, over any summand and any domain.
   The test proves its round-by-round soundness with error `deg / |R|` at every challenge through
   `RBRSoundnessTree.oracleVerifier_rbrSoundnessUsing`, with one tree per false claim that recurses
   on the number of rounds. The library proves the same result
   (`Sumcheck.Summand.sumcheck_rbrSoundness` with `sumcheckRbrError_le`) by composing the
   certificates of the rounds instead.
2. A plain one-round polynomial-claim verifier (`PlainPoly`, `plainRoles`). The test proves its
   round-by-round soundness through `RBRSoundnessTree.verifier_rbrSoundnessUsing` and runs the
   verifier over `ZMod 5`.
3. A one-round oracle protocol whose prover sends an oracle `g : C → Bool` that the verifier
   queries at a challenge point. The test proves its round-by-round soundness with the oracle
   message constructor `RBRSoundnessTree.oracleKeep`, and checks that the verifier accepts the
   honest answer and rejects the other one.
4. A check that the tree API and the test theorems use only the standard axioms.

## Main definitions

* `Security.RoundByRoundTreeTests.loopTree`: the tree of the Sum-check loop from a claim, gated by a
  proposition that records the checks passed so far.
* `Security.RoundByRoundTreeTests.plainSumcheckVerifier`: the plain one-round verifier.
* `Security.RoundByRoundTreeTests.oracleMessageChoreo`: the one-round protocol with an oracle
  message.

## Main results

* `Security.RoundByRoundTreeTests.validAcceptance_sumcheck_succ`: the loop with `k + 1` rounds
  accepts only if its first check passes and the loop with `k` rounds accepts from the first
  round's output claim.
* `Security.RoundByRoundTreeTests.sumcheck_rbrSoundness_via_RBRSoundnessTree`: round-by-round
  soundness of the loop through `RBRSoundnessTree`.
* `Security.RoundByRoundTreeTests.plainSumcheckVerifier_rbrSoundnessUsing`: round-by-round soundness
  of the plain verifier.
* `Security.RoundByRoundTreeTests.oracleMessage_rbrSoundnessUsing`: round-by-round soundness of the
  protocol with an oracle message, with error `(|C| - 1) / |C|`.

## Implementation notes

The loop's tree carries a gate `P` in its state, `P ∧ q ∈ S.language D k`. After a round, the
gate becomes `P` and the round's check. A transcript whose check fails therefore reaches a false
state with an acceptance predicate that also fails, and the tree needs no separate branch for a
rejected round. The protocol of the loop with `k + 1` rounds unfolds by definition to a round
followed by the loop with `k` rounds, and the tree recurses on `k` with no casts.
-/

open scoped ENNReal NNReal
open Polynomial PFunctor FreeM Interactive Interaction Interaction.TwoParty.Lens
  OracleComp OracleSpec

namespace Security.RoundByRoundTreeTests

/-! ### The Sum-check loop via `RBRSoundnessTree` -/

section RelativeLoop

open Sumcheck Sumcheck.Summand
open Sumcheck.Impl.Representation (Message evaluate toMessage evaluate_eq)

variable {R : Type} [CommSemiring R] [DecidableEq R] [SampleableType R]
  {deg : ℕ} (S : Summand R deg) {d : ℕ} (D : Fin d → R)

section Acceptance

variable [Nontrivial R]

omit [SampleableType R] in
/-- The loop with `k + 1` rounds accepts validly only if its first round's check passes and the
loop with `k` rounds accepts validly from the first round's output claim. `loopTree` uses this
step to pass the acceptance predicate of the longer loop to the tree of the shorter one. The proof
reads both acceptances with `Choreo.oracleVerifier_validAcceptance_iff` and splits the evaluation
of the loop with `Choreo.eval_bind` and `eval_round`. -/
theorem validAcceptance_sumcheck_succ (k : ℕ) (t : R) (x : S.Stmt (k + 1))
    (o : (S.Oracle (k + 1)).Data) (g : Message R deg) (r : R)
    (tr : OracleTranscript (sumcheckProtocolSpec R deg k))
    (h : (Choreo.oracleVerifier (S.sumcheck D (k + 1))).validAcceptance ((t, x), o) ⟨g, r, tr⟩
      (S.language D 0)) :
    ∑ i, evaluate R deg g (D i) = t ∧
      (Choreo.oracleVerifier (S.sumcheck D k)).validAcceptance
        ((evaluate R deg g r, S.fixStmt r x), (S.fixOracle r).f o) tr (S.language D 0) := by
  have he : (S.sumcheck D (k + 1) Unit (t, x)).eval o ⟨g, r, tr⟩ =
      ([⟨"sum", decide (∑ i, evaluate R deg g (D i) = t)⟩] ++
          ((S.sumcheck D k Unit (evaluate R deg g r, S.fixStmt r x)).eval
            ((S.fixOracle r).f o) tr).1,
        ((S.sumcheck D k Unit (evaluate R deg g r, S.fixStmt r x)).eval
            ((S.fixOracle r).f o) tr).2.1,
        ((S.sumcheck D k Unit (evaluate R deg g r, S.fixStmt r x)).eval
            ((S.fixOracle r).f o) tr).2.2) :=
    Choreo.eval_bind (S.round D k Unit (t, x)) (S.sumcheck D k Unit) o
      (⟨g, r, ⟨⟩⟩ : OracleTranscript (roundProtocolSpec R deg)) tr
  obtain ⟨hchk, hout⟩ := (Choreo.oracleVerifier_validAcceptance_iff _ _ _ _ _).mp h
  rw [he] at hchk hout
  exact ⟨of_decide_eq_true (hchk _ (List.mem_append_left _ (List.mem_singleton_self _))),
    (Choreo.oracleVerifier_validAcceptance_iff _ _ _ _ _).mpr
      ⟨fun c hc => hchk c (List.mem_append_right _ hc), hout⟩⟩

end Acceptance

section Soundness

variable [IsDomain R] [Fintype R]

/-- If the claim `((t, x), o)` with `k + 1` variables left is false, a uniform challenge `r` makes
the first round's check on the message `g` pass and its output claim true with probability at most
`deg / |R|`. This is the challenge bound at every round of `loopTree`. The argument is the one in
`Sumcheck.Summand.round_rbrSoundnessUsing`: a message that passes the check differs from the
honest message, and the two agree at `r` with probability at most `deg / |R|`. -/
theorem prob_round_flip (k : ℕ) (t : R) (x : S.Stmt (k + 1)) (o : (S.Oracle (k + 1)).Data)
    (hfalse : ((t, x), o) ∉ S.language D (k + 1)) (g : Message R deg) :
    Pr{let r ← $ᵗ R}[∑ i, evaluate R deg g (D i) = t ∧
        ((evaluate R deg g r, S.fixStmt r x), (S.fixOracle r).f o) ∈ S.language D k] ≤
      (((deg : ℝ≥0) / Fintype.card R : ℝ≥0) : ℝ≥0∞) := by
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

/-- **The tree of the loop with `k` rounds from the claim `q`, gated by `P`.** The state at the
root is `P ∧ q ∈ S.language D k`, and the tree certifies the acceptance predicate
`P ∧ (Choreo.oracleVerifier (S.sumcheck D k)).validAcceptance q tr (S.language D 0)`. A round
keeps the state across its message `g` and, after its challenge `r`, moves to the state of the
loop with `k` rounds from the output claim, gated by `P` and the round's check. The gate makes a
failed check a false state, and the subtree after it needs no separate case. It is noncomputable
only because its type mentions the real error `deg / |R|`. -/
noncomputable def loopTree : (k : ℕ) → (P : Prop) →
    (q : (R × S.Stmt k) × (S.Oracle k).Data) →
    RBRSoundnessTree oracleRoles (sumcheckProtocolSpec R deg k) (P ∧ q ∈ S.language D k)
      (fun tr => P ∧
        (Choreo.oracleVerifier (S.sumcheck D k)).validAcceptance q tr (S.language D 0))
      ⟨Choreo.uniformDraw (sumcheckProtocolSpec R deg k)⟩
      (fun _ => (((deg : ℝ≥0) / Fintype.card R : ℝ≥0) : ℝ≥0∞))
  | 0, P, q => .done fun hfalse ⟨hP, hacc⟩ => hfalse ⟨hP, by
      exact ((Choreo.oracleVerifier_validAcceptance_iff _ q.1 q.2 _ _).mp hacc).2⟩
  | k + 1, P, ((t, x), o) =>
    .messageKeep fun g =>
      .oracleChallenge
        (fun r => (P ∧ ∑ i, evaluate R deg g (D i) = t) ∧
          ((evaluate R deg g r, S.fixStmt r x), (S.fixOracle r).f o) ∈ S.language D k)
        (fun hfalse => by
          change Pr{let r ← $ᵗ R}[_] ≤ _
          by_cases hP : P
          · simp only [hP, true_and]
            exact prob_round_flip S D k t x o (fun h => hfalse ⟨hP, h⟩) g
          · exact (prEvent_eq_zero_of_forall_not _ _ fun r hr => hP hr.1.1).trans_le bot_le)
        fun r =>
          (loopTree k (P ∧ ∑ i, evaluate R deg g (D i) = t)
            ((evaluate R deg g r, S.fixStmt r x), (S.fixOracle r).f o)).weaken (fun h => h)
            fun tr ⟨hP, hacc⟩ =>
              have h := validAcceptance_sumcheck_succ S D k t x o g r tr hacc
              ⟨⟨hP, h.1⟩, h.2⟩

/-- **Round-by-round soundness of the Sum-check loop through `RBRSoundnessTree`**, with error
`deg / |R|` at every challenge. This re-proves `Sumcheck.Summand.sumcheck_rbrSoundness`
with the constant bound of `sumcheckRbrError_le`, by
`RBRSoundnessTree.oracleVerifier_rbrSoundnessUsing` on one tree per false claim (`loopTree`) instead
of composing the rounds' certificates. -/
theorem sumcheck_rbrSoundness_via_RBRSoundnessTree (k : ℕ) :
    (Choreo.oracleVerifier (S.sumcheck D k)).rbrSoundness (S.language D k) (S.language D 0)
      (fun _ => (((deg : ℝ≥0) / Fintype.card R : ℝ≥0) : ℝ≥0∞)) :=
  RBRSoundnessTree.oracleVerifier_rbrSoundnessUsing _ _ _ _ _ fun q hq =>
    (loopTree S D k True q).weaken (fun _ h => hq h.2) fun _ h => ⟨trivial, h⟩

end Soundness

end RelativeLoop

/-! ### Plain-mode RBR test -/

section PlainRBR

/-- Plain 1-round protocol: prover sends a degree-`deg` univariate polynomial `g`, verifier sends a
challenge `r`. -/
abbrev plainPolyProtocolSpec (R : Type) [Semiring R] (deg : ℕ) : ProtocolSpec :=
  ProtocolSpec.message R⦃≤ deg⦄[X] fun _ => ProtocolSpec.challenge R ProtocolSpec.done

/-- Plain 1-round verifier checking `g(0) + g(1) = claim` and outputting `(f, r, g(r))`. -/
def plainSumcheckVerifier (R : Type) [CommRing R] [DecidableEq R] (deg : ℕ) :
    Verifier ([]ₒ : OracleSpec PEmpty.{1}) (plainPolyProtocolSpec R deg)
      (R⦃≤ deg⦄[X] × R) (R⦃≤ deg⦄[X] × R × R) where
  verify stmt tr := OptionT.mk (pure (
    let g := tr.1
    let r := tr.2.1
    if g.val.eval 0 + g.val.eval 1 = stmt.2 then some (stmt.1, r, g.val.eval r) else none))

/-- Input language: `f(0) + f(1) = claim`. -/
def plainInLang (R : Type) [CommRing R] (deg : ℕ) : Set (R⦃≤ deg⦄[X] × R) :=
  {x | x.1.val.eval 0 + x.1.val.eval 1 = x.2}

/-- Output language: `f(r) = val`. -/
def plainOutLang (R : Type) [CommRing R] (deg : ℕ) : Set (R⦃≤ deg⦄[X] × R × R) :=
  {y | y.1.val.eval y.2.1 = y.2.2}

/-- Uniform challenge draw for `plainPolyProtocolSpec`. -/
def plainUniformDraw (R : Type) [Semiring R] [SampleableType R] (deg : ℕ) :
    QueryImpl (challengeSpec plainRoles (plainPolyProtocolSpec R deg)) ProbComp :=
  ⟨fun
    | ⟨.inl ⟨⟩, h⟩ => nomatch h
    | ⟨.inr ⟨_, .inl ⟨⟩⟩, _⟩ => (SampleableType.selectElem : ProbComp R)
    | ⟨.inr ⟨_, .inr ⟨⟨⟩, n⟩⟩, _⟩ => n.elim⟩

/-- Plain-mode RBR soundness proved via `RBRSoundnessTree.verifier_rbrSoundnessUsing` and
`RBRSoundnessTree.plain*` smart constructors. -/
theorem plainSumcheckVerifier_rbrSoundnessUsing {R : Type} [Field R] [Fintype R] [DecidableEq R]
    [SampleableType R] (deg : ℕ) :
    (plainSumcheckVerifier R deg).rbrSoundnessUsing
      ⟨Unit, pure (), QueryImpl.empty⟩ (plainUniformDraw R deg)
      (plainInLang R deg) (plainOutLang R deg)
      (fun _ => (((deg : ℝ≥0) / Fintype.card R : ℝ≥0) : ℝ≥0∞)) := by
  refine RBRSoundnessTree.verifier_rbrSoundnessUsing
    (plainSumcheckVerifier R deg) ⟨Unit, pure (), QueryImpl.empty⟩ _ _ _ _ ?_
  rintro ⟨f, claim⟩ hnotIn
  refine .plainMessageKeep fun g => ?_
  let bad : R → Prop := fun r =>
    g.val.eval 0 + g.val.eval 1 = claim ∧ f.val.eval r = g.val.eval r
  refine .plainChallenge bad ?_ fun r => .done ?_
  · intro _
    change Pr{let r ← $ᵗ R}[bad r] ≤ _
    by_cases hsum : g.val.eval 0 + g.val.eval 1 = claim
    · have hne : f.val - g.val ≠ 0 := by
        intro hz
        have heq : f.val = g.val := sub_eq_zero.mp hz
        exact hnotIn (by change f.val.eval 0 + f.val.eval 1 = claim; rw [heq, hsum])
      have hdeg : (f.val - g.val).natDegree ≤ deg :=
        le_trans (Polynomial.natDegree_sub_le _ _)
          (max_le (Polynomial.mem_degreeLE.mp f.property |> Polynomial.natDegree_le_of_degree_le)
                  (Polynomial.mem_degreeLE.mp g.property |> Polynomial.natDegree_le_of_degree_le))
      have hsub : ∀ r : R, bad r → r ∈ (f.val - g.val).roots.toFinset := by
        intro r ⟨_, hr⟩
        simp only [Multiset.mem_toFinset, Polynomial.mem_roots hne,
          Polynomial.IsRoot.def, Polynomial.eval_sub, sub_eq_zero]
        exact hr
      calc Pr{let r ← $ᵗ R}[bad r]
          ≤ Pr{let r ← $ᵗ R}[r ∈ (f.val - g.val).roots.toFinset] :=
              prEvent_mono _ _ _ hsub
        _ = ((f.val - g.val).roots.toFinset.card : ℝ≥0∞) / Fintype.card R := by
            rw [SampleableType.prEvent_uniformSample, Finset.filter_mem_eq_inter,
              Finset.univ_inter]
        _ ≤ (((deg : ℝ≥0) / Fintype.card R : ℝ≥0) : ℝ≥0∞) := by
            rw [ENNReal.coe_div (Nat.cast_ne_zero.mpr Fintype.card_ne_zero),
              ENNReal.coe_natCast, ENNReal.coe_natCast]
            gcongr
            exact_mod_cast le_trans (Multiset.toFinset_card_le _)
              (le_trans (Polynomial.card_roots' _) hdeg)
    · exact le_of_eq_of_le (prEvent_eq_zero_of_forall_not _ _ fun _ ⟨hs, _⟩ => hsum hs) zero_le
  · intro hnotBad hacc
    rw [Verifier.validAcceptance, Verifier.validAcceptance_iff_support] at hacc
    rcases hacc with ⟨_, ⟨f', r', v'⟩, _, hsup, hout⟩
    dsimp only [plainSumcheckVerifier, OptionT.run, OptionT.mk] at hsup
    simp only [simulateQ_pure, StateT.run_pure, support_pure,
      Set.mem_singleton_iff, Prod.mk.injEq] at hsup
    obtain ⟨hsome, _⟩ := hsup
    by_cases hsum : g.val.eval 0 + g.val.eval 1 = claim
    · simp only [hsum, ↓reduceIte, Option.some.injEq] at hsome
      rcases hsome with ⟨rfl, rfl, rfl⟩
      exact hnotBad ⟨hsum, hout⟩
    · simp only [hsum, ↓reduceIte, reduceCtorEq] at hsome

private instance : Fact (Nat.Prime 5) := ⟨by decide⟩

/-- Executable caller exercising `plainSumcheckVerifier` code generation over `ZMod 5`. -/
def runPlainSumcheckVerifierZMod5 (stmt : (ZMod 5)⦃≤ 1⦄[X] × ZMod 5)
    (tr : Transcript (plainPolyProtocolSpec (ZMod 5) 1)) :
    Option ((ZMod 5)⦃≤ 1⦄[X] × ZMod 5 × ZMod 5) :=
  simulateQ (QueryImpl.empty : QueryImpl []ₒ Id)
    (((plainSumcheckVerifier (ZMod 5) 1).verify stmt tr).run)

example (g : (ZMod 5)⦃≤ 1⦄[X]) (r : ZMod 5) (h : g.val.eval 0 + g.val.eval 1 = 0) :
    (runPlainSumcheckVerifierZMod5 (g, 0) ⟨g, ⟨r, ⟨⟩⟩⟩).isSome = true := by
  simp [runPlainSumcheckVerifierZMod5, plainSumcheckVerifier, h]
  rfl

example (g : (ZMod 5)⦃≤ 1⦄[X]) (r : ZMod 5) (h : g.val.eval 0 + g.val.eval 1 ≠ 0) :
    runPlainSumcheckVerifierZMod5 (g, 0) ⟨g, ⟨r, ⟨⟩⟩⟩ = none := by
  simp [runPlainSumcheckVerifierZMod5, plainSumcheckVerifier, h]
  rfl

/-- Concrete instance of `plainSumcheckVerifier_rbrSoundnessUsing` with error bound `1 / 5 < 1`. -/
theorem plainSumcheckVerifier_rbrSoundnessUsing_zmod5 :
    (plainSumcheckVerifier (ZMod 5) 1).rbrSoundnessUsing
      ⟨Unit, pure (), QueryImpl.empty⟩ (plainUniformDraw (ZMod 5) 1)
      (plainInLang (ZMod 5) 1) (plainOutLang (ZMod 5) 1)
      (fun _ => (((1 : ℝ≥0) / 5 : ℝ≥0) : ℝ≥0∞)) := by
  simpa using plainSumcheckVerifier_rbrSoundnessUsing (R := ZMod 5) 1

example : (((1 : ℝ≥0) / 5 : ℝ≥0) : ℝ≥0∞) < 1 := by norm_num

end PlainRBR

/-! ### An oracle message that the verifier queries -/

section OracleMessage

open Interactive.Choreo

variable (C : Type)

/-- The slot of the oracle message `g : C → Bool`, queried pointwise. -/
abbrev boolSlot : OracleSlot := ⟨C → Bool, OracleInterface.instFunction⟩

/-- The protocol of `oracleMessageChoreo`: the prover sends an oracle `g : C → Bool`, then the
verifier draws a point `z : C`. -/
abbrev oracleMessageProtocolSpec : OracleProtocolSpec :=
  OracleProtocolSpec.oracle (C → Bool) OracleInterface.instFunction
    (OracleProtocolSpec.challenge C OracleProtocolSpec.done)

/-- A one-round oracle protocol for the claim that the public function `f : C → Bool` is `true`
everywhere. The honest prover sends `g = f` as an oracle. The verifier draws `z`, queries `g` at
`z`, checks that the answer equals `f z` and that it is `true`, outputs `z` and forwards `g`. -/
def oracleMessageChoreo (f : C → Bool) :
    Choreo .oracle (.base OracleBundle.empty) (boolSlot C).bundle Unit Unit C
      (oracleMessageProtocolSpec C) :=
  .sendOracle (C → Bool) OracleInterface.instFunction (fun () _ => pure (f, ())) fun hG =>
  .challenge C fun z =>
  .finish hG do
    let gz : Bool ← VerifierComp.query hG z
    VerifierComp.check "agrees" (decide (gz = f z))
    VerifierComp.check "true" gz
    pure z

/-- The verifier's checks and output on the transcript `⟨g, z⟩`: it compares the answer `g z`
with `f z` and with `true`. -/
theorem eval_oracleMessageChoreo (f g : C → Bool) (z : C) (d : OracleBundle.empty.Data) :
    (oracleMessageChoreo C f).eval d ⟨g, ⟨z, ⟨⟩⟩⟩ =
      ([⟨"agrees", decide (g z = f z)⟩, ⟨"true", g z⟩], z, g) :=
  rfl

/-- The input language of `oracleMessageChoreo`: `f` is `true` everywhere. -/
def oracleMessageLang : Set ((C → Bool) × OracleBundle.empty.Data) :=
  {x | ∀ c, x.1 c = true}

/-- The uniform draw at the challenge node of `oracleMessageProtocolSpec`. The root node is the
oracle message, which is not a challenge. -/
def oracleMessageDraw [SampleableType C] :
    QueryImpl (challengeSpec oracleRoles (oracleMessageProtocolSpec C)) ProbComp :=
  ⟨fun
    | ⟨.inl ⟨⟩, h⟩ => nomatch h
    | ⟨.inr ⟨⟨⟩, .inl ⟨⟩⟩, _⟩ => (SampleableType.selectElem : ProbComp C)
    | ⟨.inr ⟨⟨⟩, .inr ⟨_, n⟩⟩, _⟩ => n.elim⟩

/-- **Round-by-round soundness with an oracle message**, with error `(|C| - 1) / |C|`, through
`RBRSoundnessTree.oracleVerifier_rbrSoundnessUsing`. If `f c₀ = false`, the tree keeps the false
state across the oracle message `g` (`oracleKeep`), and the challenge makes the state `f z = true`
true only when `z ≠ c₀`. A transcript is then accepted only if the answer `g z` to the verifier's
query equals both `f z` and `true`, so a false final state rejects whichever answer `g z` gives. -/
theorem oracleMessage_rbrSoundnessUsing [Fintype C] [SampleableType C] :
    (Choreo.oracleVerifier (oracleMessageChoreo C)).rbrSoundnessUsing
      (oracleMessageDraw C) (oracleMessageLang C) Set.univ
      (fun _ => ((Fintype.card C - 1 : ℕ) : ℝ≥0∞) / Fintype.card C) := by
  refine RBRSoundnessTree.oracleVerifier_rbrSoundnessUsing _ _ _ _ _ ?_
  classical
  rintro ⟨f, d⟩ hf
  refine .oracleKeep fun g => .oracleChallenge (fun z => f z = true) (fun _ => ?_)
    fun z => .done fun hz hacc => ?_
  · obtain ⟨c₀, hc₀⟩ : ∃ c₀, f c₀ ≠ true := by
      simpa [oracleMessageLang] using hf
    refine le_of_le_of_eq (prEvent_mono_of_support _ _ (· ≠ c₀) fun z _ hz hzc => ?_) ?_
    · exact hc₀ (hzc ▸ hz)
    · change Pr{let x ← $ᵗ C}[x ≠ c₀] = _
      rw [SampleableType.prEvent_uniformSample, Finset.filter_ne' Finset.univ c₀,
        Finset.card_erase_of_mem (Finset.mem_univ c₀), Finset.card_univ]
      rfl
  · obtain ⟨hchecks, -⟩ := (Choreo.oracleVerifier_validAcceptance_iff _ _ _ _ _).mp hacc
    rw [eval_oracleMessageChoreo] at hchecks
    have hagree := of_decide_eq_true (hchecks _ (List.mem_cons_self ..))
    have htrue : g z = true := hchecks _ (List.mem_cons_of_mem _ (List.mem_singleton_self _))
    exact hz (hagree.symm.trans htrue)

/-- The verifier distinguishes the two answers of the oracle query: with `f` true everywhere,
the honest message `g = f` passes both checks at every point, while the message that is `false`
everywhere fails the check against `f`. -/
example (z : Bool) (d : OracleBundle.empty.Data) :
    ((oracleMessageChoreo Bool fun _ => true).eval d ⟨fun _ => true, ⟨z, ⟨⟩⟩⟩).1.all
        (·.holds) = true ∧
      ((oracleMessageChoreo Bool fun _ => true).eval d ⟨fun _ => false, ⟨z, ⟨⟩⟩⟩).1.all
        (·.holds) = false :=
  ⟨rfl, rfl⟩

end OracleMessage

end Security.RoundByRoundTreeTests

/-! ### Axiom checks -/

run_cmd do
  for decl in [``Interactive.RBRSoundnessTree.stateAt_proverMove,
      ``Interactive.RBRSoundnessTree.stateAt_fullTranscript,
      ``Interactive.RBRSoundnessTree.stateAt_challengeBound,
      ``Interactive.RBRSoundnessTree.toRbrSoundnessUsing,
      ``Interactive.RBRSoundnessTree.verifier_rbrSoundnessUsing,
      ``Interactive.RBRSoundnessTree.oracleVerifier_rbrSoundnessUsing,
      ``Security.RoundByRoundTreeTests.sumcheck_rbrSoundness_via_RBRSoundnessTree,
      ``Security.RoundByRoundTreeTests.plainSumcheckVerifier_rbrSoundnessUsing,
      ``Security.RoundByRoundTreeTests.plainSumcheckVerifier_rbrSoundnessUsing_zmod5,
      ``Security.RoundByRoundTreeTests.oracleMessage_rbrSoundnessUsing] do
    for ax in ← Lean.collectAxioms decl do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax} in {decl}"
