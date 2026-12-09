/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
import ArkLib.ProofSystem.Sumcheck.Relative.Chain
import Mathlib.Algebra.Field.ZMod

/-!
# Relative Sum-check inside a larger protocol

These tests run relative Sum-check as the middle part of a protocol whose other data passes through
the Sum-check rounds unchanged, in the shape that Spartan needs. The protocol `framedProtocol`
appends three parts with `StageChain.Composed.append`:

1. `commitStage`: from a claim `t` about the input oracle `f`, the prover sends the committed
   oracle, its witness `w`, and the verifier draws `τ`.
2. `Sf.chain D 2`: two Sum-check rounds over `Sf = S.frame F Bc`, plain Sum-check (`S`) framed by
   `τ` in the statement and the committed oracle (`Bc`). The rounds fix the variables of `f` and
   carry `τ` and the committed oracle unchanged. The prover carries `w` as its private state.
3. `finalStage`: the prover sends `v = w(τ, τ)`. The verifier queries the final summand oracle and
   checks that it answers the final claim (`"final"`), and queries the carried oracle at `(τ, τ)`
   and checks that it answers `v` (`"opening"`).

`framed_completeness` derives perfect completeness from `StageChain.Provers.completeness_append`,
and `framed_soundness` derives soundness with error `(1 + (2 + 0)) • (1 / 7)` from
`StageChain.RbrSoundnessStages.soundness_append`. Neither proof looks at the transcripts of the
appended protocol.

The runs use `ZMod 7`, `f = 1 + 2x₀ + 3x₁ + x₀x₁` with `∑ f = 1` over `{0, 1}²`, the witness
`g = 2 + x₀x₁`, `τ = 4` or `τ = 2`, and the round challenges `3` and `5`. The honest prover makes
the verifier accept the true claim `1` and reject the false claim `2`. Its final message is
`g(4, 4) = 4` with `τ = 4` and `g(2, 2) = 6` with `τ = 2`. The two values of `τ` test both uses of
the `τ` that the rounds carry: the final prover reads it, and so does the final verifier, which
accepts `6` and rejects `4` with `τ = 2`. The final stage also rejects a wrong opening and a wrong
final claim. A query to the committed oracle after the two rounds makes one query, the same one, to
the committed oracle before them, and a query to the final summand oracle makes one query to `f`,
at `(3, 5)`.

## Implementation notes

* **The summand.** Spartan's summand `eq(τ, ·) · G` reads `τ`. These tests use plain Sum-check,
  whose summand ignores `τ`, to test the frame alone. The frame works the same way for every
  summand `S`. A product summand needs `partialEvalFirst` of a product, which follows from
  `bind₁_mul`, and a degree bound for products, which follows from `degreeOf_equiv`,
  `CPoly.map_mul` and Mathlib's `MvPolynomial.degreeOf_mul_le`. Neither waits on a new CompPoly
  result.
* **Completeness needs an invariant.** The final stage opens the committed oracle at a value that
  the prover computes from its witness, which is complete only if the carried oracle is the
  witness. The invariant `committed` records this, and `Sf.provers D committed 2` keeps it through
  the rounds because fixing a variable leaves the carried oracle alone (`IsFixInvariant`).
* **Soundness comes from the summand claim.** The input language is the Sum-check claim about `f`.
  The final stage is sound for `Sf.language D 0` because its `"final"` check compares the summand
  oracle with the final claim: a false final claim fails it. The `"opening"` check reads only the
  committed oracle and `τ`, which the framed language ignores. A false claim does not make it
  fail, and it adds nothing to this soundness statement.
-/

namespace Sumcheck.RelativeFrameTest

open CPoly Interactive Interaction OracleComp OracleSpec Sumcheck.Relative
  Sumcheck.Relative.Summand
open scoped ENNReal NNReal Interactive.Choreo.ProtocolNotation

/-- The test field `ZMod 7`. -/
abbrev F := ZMod 7

/-- `7` is prime, which gives `ZMod 7` its field structure. -/
instance : Fact (Nat.Prime 7) := ⟨by decide⟩

/-- The evaluation domain `{0, 1}`. -/
def D : Fin 2 → F := ![0, 1]

/-- Plain Sum-check over `F` with degree bound `1`: the oracle holds the summand. -/
abbrev S : Summand F 1 := oracleSummand F 1

/-- The committed oracle: a polynomial in two variables of degree at most `1` in each, which
answers a point with its value there. -/
abbrev Bc : OracleBundle := input F 1 2

/-- Plain Sum-check framed by the challenge `τ` in the statement and the committed oracle. -/
abbrev Sf : Summand F 1 := S.frame F Bc

/-! ### The three parts -/

/-- The protocol of the commit stage: the prover sends the committed oracle, then the verifier
sends `τ`. -/
abbrev commitProtocol : OracleProtocol :=
  OracleProtocol.oracle (Input F 1 2) Bc.toInterface (OracleProtocol.challenge F .done)

/-- The output oracles of the commit stage: the input oracle `f`, which becomes the summand oracle
of `Sf`, and the committed oracle, which `Sf` carries. The scope of the commit stage after its
oracle message is `f` then the committed oracle, the same bundle as `Sf.Oracle 2`. -/
def commitOracles :
    OracleMap (Choreo.OracleScope.extend (.base (input F 1 2))
      (OracleBundle.of (Input F 1 2) Bc.toInterface)).bundle (Sf.Oracle 2) :=
  OracleMap.id _

/-- **The commit stage.** From the claim `t` about the input oracle `f`, the prover sends its
witness `w` as the committed oracle and the verifier draws `τ`. The stage outputs the claim `t`
about `f`, framed by `τ` and the committed oracle, and makes no checks. The prover keeps `w`. -/
def commitScript :
    Choreo.OracleScript (F × Unit) (input F 1 2) (F × Sf.Stmt 2) (Sf.Oracle 2) commitProtocol
      (Input F 1 2) (Input F 1 2) :=
  protocol
    input (t, ()), witness w
    prover sends oracle _c : Input F 1 2 using Bc.toInterface := w
    verifier sends challenge τ : F
    output (t, ((), τ)), oracles commitOracles

/-- The protocol of the final stage: the prover sends one value. -/
abbrev finalProtocol : OracleProtocol := OracleProtocol.message F fun _ => OracleProtocol.done

/-- The summand oracle with no variables left, as the oracle of a query line. -/
abbrev constSlot : Choreo.OracleSlot := ⟨Input F 1 0, (input F 1 0).toInterface⟩

/-- The committed oracle, as the oracle of a query line. -/
abbrev commitSlot : Choreo.OracleSlot := ⟨Input F 1 2, Bc.toInterface⟩

/-- Query access to the summand oracle of a final claim of `Sf`, the left part of its oracles. -/
def summandOracle : Choreo.OracleHandle (.base (Sf.Oracle 0)) constSlot :=
  OracleMap.fst _ _

/-- Query access to the committed oracle that the rounds carry, the right part of the oracles of
`Sf`. -/
def committedOracle : Choreo.OracleHandle (.base (Sf.Oracle 0)) commitSlot :=
  OracleMap.snd _ _

/-- **The final stage.** On the final claim `t` with the challenge `τ`, the prover sends
`v = w(τ, τ)` from its witness `w`. The verifier queries the summand oracle, which is constant, and
checks that it answers `t`. It queries the committed oracle at `(τ, τ)` and checks that it answers
`v`. The stage outputs `()` and no oracles. -/
def finalScript :
    Choreo.OracleScript (F × Sf.Stmt 0) (Sf.Oracle 0) Unit OracleBundle.empty finalProtocol
      (Input F 1 2) Unit :=
  protocol
    input (t, ((), τ)), witness w
    prover sends v : F := w.val.eval ![τ, τ]
    verifier queries a : F := summandOracle Fin.elim0
    verifier queries b : F := committedOracle (![τ, τ])
    verifier checks "final" : a = t
    verifier checks "opening" : b = v
    output (), witness ()

/-- The challenge sampler of the commit stage, which draws `τ` with `$ᵗ F`. -/
def commitDraw :
    (c : ChallengeNode oracleRoles commitProtocol) →
      ProbComp (challengeSpec oracleRoles commitProtocol c)
  | ⟨.inl ⟨⟩, h⟩ => nomatch h
  | ⟨.inr ⟨_, .inl ⟨⟩⟩, _⟩ => $ᵗ F
  | ⟨.inr ⟨_, .inr ⟨_, n⟩⟩, _⟩ => n.elim

/-- The challenge sampler of the final stage, which has no challenges. -/
def finalDraw :
    (c : ChallengeNode oracleRoles finalProtocol) →
      ProbComp (challengeSpec oracleRoles finalProtocol c)
  | ⟨.inl ⟨⟩, h⟩ => nomatch h
  | ⟨.inr ⟨_, n⟩, _⟩ => n.elim

/-- The commit stage as a chain of one stage, with the certificate `Choreo.oracleAccepts`. -/
def commitStage : StageChain.Composed (F × Unit) (input F 1 2) (F × Sf.Stmt 2) (Sf.Oracle 2) :=
  .cons commitProtocol (Choreo.oracleVerifier commitScript) commitDraw
    (Choreo.oracleAccepts commitScript) fun _ => .nil _

/-- The final stage as a chain of one stage, with the certificate `Choreo.oracleAccepts`. -/
def finalStage : StageChain.Composed (F × Sf.Stmt 0) (Sf.Oracle 0) Unit OracleBundle.empty :=
  .cons finalProtocol (Choreo.oracleVerifier finalScript) finalDraw
    (Choreo.oracleAccepts finalScript) fun _ => .nil _

/-- **The whole protocol**: the commit stage, then the two Sum-check rounds over `Sf`, then the
final stage, appended with `StageChain.Composed.append`. -/
def framedProtocol : StageChain.Composed (F × Unit) (input F 1 2) Unit OracleBundle.empty :=
  commitStage.append ((Sf.chain D 2).append finalStage)

/-! ### Completeness -/

/-- **The invariant of the honest prover**: the committed oracle that the rounds carry is the
prover's witness. -/
def committed : (k : ℕ) → Sf.Stmt k → (Sf.Oracle k).Data → Input F 1 2 → Prop :=
  fun _ _ o w => o.2 = w

/-- Fixing a variable keeps `committed`, since it leaves the carried oracle alone. -/
theorem committed_isFixInvariant : Sf.IsFixInvariant committed :=
  fun _ _ _ _ h => h

/-- The final relation: every output of the final stage, with every prover state. -/
abbrev accepted : Set ((Unit × OracleBundle.empty.Data) × Unit) := Set.univ

/-- The honest prover of the commit stage, from a true claim about `f` with any witness to a true
framed claim whose committed oracle is the witness. -/
def commitProvers :
    StageChain.Provers (Sf.relation D committed 2) commitStage.chain (Input F 1 2)
      {q | q.1 ∈ S.language D 2} :=
  .cons _ (Choreo.oracleProver commitScript) fun _ => .nil

/-- The honest prover of the final stage, from a true final claim whose committed oracle is the
witness. -/
def finalProvers :
    StageChain.Provers accepted finalStage.chain (Input F 1 2) (Sf.relation D committed 0) :=
  .cons _ (Choreo.oracleProver finalScript) fun _ => .nil

/-- **The honest provers of the whole protocol**, appended part by part. The Sum-check rounds get
`Sf.provers D committed 2`, which carry the witness of type `Input F 1 2`. -/
def framedProvers :
    StageChain.Provers accepted framedProtocol.chain (Input F 1 2) {q | q.1 ∈ S.language D 2} :=
  commitProvers.append ((Sf.provers D committed 2).append finalProvers)

/-- **Perfect completeness of the commit stage.** From a true claim about `f`, the output claim
about `f` is true for every `τ`, and the committed oracle is the witness. -/
theorem commit_completeness
    (oracle : StatefulOracle unifSpec (challengeSpec oracleRoles commitProtocol)) :
    (Choreo.oracleReduction commitScript).completeness oracle {q | q.1 ∈ S.language D 2}
      (Sf.relation D committed 2) 0 := by
  refine Choreo.oracleReduction_completeness_of_jointRun _ _ _ ?_ oracle
  rintro ⟨⟨t, ⟨⟩⟩, h⟩ w hrel obs hobs
  simp only [Choreo.jointRun, commitScript] at hobs
  rw [Choreo.jointRunAux_sendOracle, Choreo.liftUnif_pure, pure_bind] at hobs
  dsimp only at hobs
  rw [Choreo.jointRunAux_challenge] at hobs
  simp only [Choreo.jointRunAux_finish, simulateQ_bind, simulateQ_pure, support_bind, support_pure,
    Set.mem_iUnion, Set.mem_singleton_iff, exists_prop, exists_eq_left,
    Choreo.VerifierComp.eval_monadPure] at hobs
  obtain ⟨_, ⟨τ, -, rfl⟩, rfl⟩ := hobs
  exact ⟨rfl, hrel, rfl⟩

/-- **Perfect completeness of the final stage.** On a true final claim whose committed oracle is
the witness, both checks pass: the summand oracle answers the claim, and the committed oracle
answers the prover's value at `(τ, τ)`. -/
theorem final_completeness
    (oracle : StatefulOracle unifSpec (challengeSpec oracleRoles finalProtocol)) :
    (Choreo.oracleReduction finalScript).completeness oracle (Sf.relation D committed 0)
      accepted 0 := by
  refine Choreo.oracleReduction_completeness_of_jointRun _ _ _ ?_ oracle
  rintro ⟨⟨t, ⟨⟩, τ⟩, ob⟩ w ⟨hrel, hw⟩ obs hobs
  simp only [Choreo.jointRun, finalScript] at hobs
  rw [Choreo.jointRunAux_send, Choreo.liftUnif_pure, pure_bind] at hobs
  dsimp only at hobs
  simp only [Choreo.jointRunAux_proverUpdate, Choreo.jointRunAux_finish, simulateQ_bind,
    simulateQ_pure, support_bind, support_pure, Set.mem_iUnion, Set.mem_singleton_iff,
    exists_prop] at hobs
  obtain ⟨_, ⟨_, -, rfl⟩, rfl⟩ := hobs
  obtain ⟨o, b⟩ := ob
  change b = w at hw
  subst hw
  have ht : o.val.eval Fin.elim0 = t := (S.mem_language_zero D t () o).mp hrel
  refine ⟨?_, trivial⟩
  have hchecks : ∀ x ∈ ([⟨"final", decide (o.val.eval Fin.elim0 = t)⟩,
      ⟨"opening", decide (b.val.eval ![τ, τ] = b.val.eval ![τ, τ])⟩] : List Choreo.VerifierCheck),
      x.holds = true := by
    simp [ht]
  simp only [Bool.true_and]
  exact ite_eq_left_of_eq_true _ _ (eq_true (List.all_eq_true.mpr hchecks))

/-- The provers of the commit stage are complete with error `0`. -/
theorem commitProvers_complete : commitProvers.Complete 0 :=
  (StageChain.Provers.complete_cons (ε₀ := 0) (ε' := 0) _ (Choreo.oracleProver commitScript)
    (fun _ => .nil) (fun challenges => commit_completeness (.ofStateless challenges))
    fun _ => trivial).mono (by simp)

/-- The provers of the final stage are complete with error `0`. -/
theorem finalProvers_complete : finalProvers.Complete 0 :=
  (StageChain.Provers.complete_cons (ε₀ := 0) (ε' := 0) _ (Choreo.oracleProver finalScript)
    (fun _ => .nil) (fun challenges => final_completeness (.ofStateless challenges))
    fun _ => trivial).mono (by simp)

/-- **Perfect completeness of the whole protocol**, for every challenge sampler, from
`StageChain.Provers.completeness_append` and the completeness of the three parts. The Sum-check
rounds are complete by `Summand.provers_complete` with the invariant `committed`. -/
theorem framed_completeness
    (challenges : QueryImpl (challengeSpec oracleRoles framedProtocol.chain.protocol) ProbComp) :
    (framedProvers.reduction framedProtocol.compatibility).completeness (.ofStateless challenges)
      {q | q.1 ∈ S.language D 2} accepted 0 := by
  have h := StageChain.Provers.completeness_append commitProvers _ commitProvers_complete
    (StageChain.Provers.complete_append _ _ (Sf.provers_complete D committed_isFixInvariant 2)
      finalProvers_complete) framedProtocol.compatibility challenges
  rwa [add_zero, add_zero] at h

/-! ### Soundness -/

/-- **Round-by-round soundness of the commit stage** with error `0`. From a false claim about `f`,
the output claim about `f` is false for every committed oracle and every `τ`, since the framed
language reads only `f` (`mem_frame_language`). -/
theorem commit_rbrSoundness :
    (Choreo.oracleVerifier commitScript).rbrSoundness (S.language D 2) (Sf.language D 2)
      ⟨commitDraw⟩ (fun _ => 0) := by
  refine RBRSoundnessTree.oracleVerifier_rbrSoundness _ _ _ _ _ fun ⟨⟨t, ⟨⟩⟩, h⟩ hfalse => ?_
  refine .oracleKeep fun _ => .oracleChallenge (fun _ => False) (fun _ => by simp) fun τ =>
    .done fun _ hacc => hfalse ?_
  rw [Choreo.oracleVerifier_validAcceptance_iff] at hacc
  exact hacc.2

/-- **Round-by-round soundness of the final stage** with error `0`. It has no challenges, and the
`"final"` check rejects every false final claim. -/
theorem final_rbrSoundness :
    (Choreo.oracleVerifier finalScript).rbrSoundness (Sf.language D 0) Set.univ
      ⟨finalDraw⟩ (fun _ => 0) := by
  refine RBRSoundnessTree.oracleVerifier_rbrSoundness _ _ _ _ _
    fun ⟨⟨t, ⟨⟩, τ⟩, ob⟩ hfalse => ?_
  refine .messageKeep fun v => .done fun _ hacc => hfalse ?_
  rw [Choreo.oracleVerifier_validAcceptance_iff] at hacc
  obtain ⟨o, b⟩ := ob
  have hfinal : decide (o.val.eval Fin.elim0 = t) = true := hacc.1 _ List.mem_cons_self
  exact (S.mem_language_zero D t () o).mpr (of_decide_eq_true hfinal)

/-- The error of one Sum-check round, `1 / 7`. -/
noncomputable abbrev roundError : ℝ≥0∞ := ((((1 : ℕ) : ℝ≥0) / Fintype.card F : ℝ≥0) : ℝ≥0∞)

/-- The round-by-round soundness certificate of the commit stage. It is noncomputable because the
errors are extended nonnegative reals. -/
noncomputable def commitStages :
    StageChain.RbrSoundnessStages (Sf.language D 2) commitStage.chain (S.language D 2) :=
  .cons _ (Choreo.oracleAccepts commitScript) (fun _ => 0) commit_rbrSoundness fun _ => .nil

/-- The round-by-round soundness certificate of the final stage. -/
noncomputable def finalStages :
    StageChain.RbrSoundnessStages Set.univ finalStage.chain (Sf.language D 0) :=
  .cons _ (Choreo.oracleAccepts finalScript) (fun _ => 0) final_rbrSoundness fun _ => .nil

/-- The commit stage's error `0` is at most the round error. -/
theorem commitStages_errorsLE : commitStages.StageErrorsLE roundError :=
  ⟨fun _ => bot_le, fun _ => trivial⟩

/-- The final stage has no challenges, and its error `0` is at most the round error. -/
theorem finalStages_errorsLE : finalStages.StageErrorsLE roundError :=
  ⟨fun _ => bot_le, fun _ => trivial⟩

/-- Every round of the Sum-check chain over `Sf` has error `1 / 7`. -/
theorem chainStages_errorsLE : (Sf.rbrStages D 2).StageErrorsLE roundError :=
  StageChain.RbrSoundnessStages.iterateDown_errorsLE _ _
    (fun _ _ hT => by exact ⟨fun _ => le_rfl, fun _ => hT⟩) (by exact trivial) 2

/-- Every path of the commit stage meets one challenge, `τ`. -/
theorem card_challengeNodesOn_commit (path : PFunctor.FreeM.Path commitStage.chain.protocol) :
    (challengeNodesOn oracleRoles commitStage.chain.protocol path).card ≤ 1 :=
  StageChain.card_challengeNodesOn_cons_le (k₁ := 1) (k₂ := 0) _ _ _
    (fun path => by
      rcases path with ⟨c, τ, ⟨⟩⟩
      rw [card_challengeNodesOn_sender rfl, card_challengeNodesOn_receiver rfl,
        challengeNodesOn_pure, Finset.card_empty])
    (fun _ _ => Nat.le_of_eq rfl) path

/-- The final stage has no challenges. -/
theorem card_challengeNodesOn_final (path : PFunctor.FreeM.Path finalStage.chain.protocol) :
    (challengeNodesOn oracleRoles finalStage.chain.protocol path).card ≤ 0 :=
  StageChain.card_challengeNodesOn_cons_le (k₁ := 0) (k₂ := 0) _ _ _
    (fun path => by
      rcases path with ⟨v, ⟨⟩⟩
      rw [card_challengeNodesOn_sender rfl, challengeNodesOn_pure, Finset.card_empty])
    (fun _ _ => Nat.le_of_eq rfl) path

/-- **Soundness of the whole protocol** with error `(1 + (2 + 0)) • (1 / 7)`: a false claim about
`f` makes the verifier accept with probability at most `3 / 7`. The stages, the error bounds and the
challenge counts of the three parts give it through
`StageChain.RbrSoundnessStages.soundness_append`. -/
theorem framed_soundness :
    framedProtocol.verifier.soundness (.ofStateless ⟨framedProtocol.chain.draw⟩)
      (S.language D 2) Set.univ ((1 + (2 + 0)) • roundError) :=
  StageChain.RbrSoundnessStages.soundness_append commitStages
    ((Sf.rbrStages D 2).append finalStages) commitStages_errorsLE
    (StageChain.RbrSoundnessStages.stageErrorsLE_append _ _ chainStages_errorsLE
      finalStages_errorsLE)
    card_challengeNodesOn_commit
    (StageChain.Composed.card_challengeNodesOn_append_le _ _ (Sf.card_challengeNodesOn_chain D 2)
      card_challengeNodesOn_final)
    framedProtocol.compatibility

/-! ### Runs -/

/-- The polynomial `1 + 2x₀ + 3x₁ + x₀x₁`, with sum `1` over `{0, 1}²` and `f(3, 5) = 2`. -/
def f : Input F 1 2 :=
  ⟨1 + CMvPolynomial.C 2 * CMvPolynomial.X 0 + CMvPolynomial.C 3 * CMvPolynomial.X 1 +
    CMvPolynomial.X 0 * CMvPolynomial.X 1, by decide +kernel⟩

/-- The witness `2 + x₀x₁`, with `g(4, 4) = 18 = 4`. -/
def g : Input F 1 2 :=
  ⟨CMvPolynomial.C 2 + CMvPolynomial.X 0 * CMvPolynomial.X 1, by decide +kernel⟩

/-- The challenge handler of the commit stage, which answers `τ`. -/
def commitChallenge (τ : F) (c : ChallengeNode oracleRoles commitProtocol) :
    Id (challengeSpec oracleRoles commitProtocol c) :=
  match c with
  | ⟨.inl ⟨⟩, h⟩ => nomatch h
  | ⟨.inr ⟨_, .inl ⟨⟩⟩, _⟩ => pure τ
  | ⟨.inr ⟨_, .inr ⟨_, n⟩⟩, _⟩ => n.elim

/-- The challenge handler of one round, which answers `r`. -/
def roundChallenge (r : F) (c : ChallengeNode oracleRoles (roundProtocol F 1)) :
    Id (challengeSpec oracleRoles (roundProtocol F 1) c) :=
  match c with
  | ⟨.inl ⟨⟩, h⟩ => nomatch h
  | ⟨.inr ⟨_, .inl ⟨⟩⟩, _⟩ => pure r
  | ⟨.inr ⟨_, .inr ⟨⟨⟩, n⟩⟩, _⟩ => n.elim

/-- The challenge handler of the final stage, which has no challenges. -/
def finalChallenge (c : ChallengeNode oracleRoles finalProtocol) :
    Id (challengeSpec oracleRoles finalProtocol c) :=
  match c with
  | ⟨.inl ⟨⟩, h⟩ => nomatch h
  | ⟨.inr ⟨_, n⟩, _⟩ => n.elim

/-- The challenge handler of the whole protocol. -/
def framedChallenges (τ r₀ r₁ : F) :
    QueryImpl (challengeSpec oracleRoles framedProtocol.chain.protocol) Id where
  toFun := combineDraw oracleRoles commitStage.chain.protocol _
    (combineDraw oracleRoles commitProtocol _ (commitChallenge τ) fun _ c => nomatch c.val)
    fun _ => combineDraw oracleRoles (Sf.chain D 2).chain.protocol _
      (combineDraw oracleRoles (roundProtocol F 1) _ (roundChallenge r₀) fun _ =>
        combineDraw oracleRoles (roundProtocol F 1) _ (roundChallenge r₁) fun _ c => nomatch c.val)
      fun _ => combineDraw oracleRoles finalProtocol _ finalChallenge fun _ c => nomatch c.val

/-- The public coins, which the honest prover never reads. -/
def coins : QueryImpl unifSpec Id where
  toFun n := pure ⟨0, Nat.zero_lt_succ n⟩

/-- Run the honest provers of the whole protocol against its verifier on the claim `t` about `f`
with the witness `g`, with the challenge `τ` and the round challenges `3` and `5`. -/
def runFramed (τ t : F) :=
  simulateQ (coins + framedChallenges τ 3 5)
    ((framedProvers.reduction framedProtocol.compatibility).runOutcome (t, ()) f g)

/-- The message `v` of the final stage in a transcript of the whole protocol. The transcript is
split after the commit stage and again after the Sum-check rounds, and `v` is the one message of
the final stage. -/
def finalMessage (tr : OracleTranscript framedProtocol.chain.protocol) : F :=
  let afterCommit := (Generic.Transcript.split commitStage.chain.protocol
    (fun _ => ((Sf.chain D 2).append finalStage).chain.protocol) tr).2
  (Generic.Transcript.split (Sf.chain D 2).chain.protocol (fun _ => finalStage.chain.protocol)
    afterCommit).2.1

-- With `τ = 4`, the verifier accepts the true claim `1`, and the final prover sends
-- `g(4, 4) = 18 = 4`.
/-- info: true -/
#guard_msgs in
#eval
  let run := runFramed 4 1
  run.2.2.isSome && finalMessage run.1 == 4

-- With `τ = 2`, the verifier accepts the true claim `1`, and the final prover sends
-- `g(2, 2) = 6`. The final message depends on the `τ` drawn in the commit stage.
/-- info: true -/
#guard_msgs in
#eval
  let run := runFramed 2 1
  run.2.2.isSome && finalMessage run.1 == 6

-- The verifier rejects the false claim `2`: the first round's check fails.
/-- info: true -/
#guard_msgs in
#eval (runFramed 4 2).2.2.isNone

/-- The final summand oracle of the honest run, `f(3, 5) = 2` as a constant polynomial. -/
def fFinal : Input F 1 0 := (fixFirstVar (5 : F)).f ((fixFirstVar (3 : F)).f f)

/-- The decision of the final stage's verifier on the final claim `t` with the challenge `τ`, the
final summand oracle `fFinal` and the committed oracle `g`, when the prover sends `v`. -/
def finalDecision (τ t v : F) : Option (Unit × OracleBundle.empty.Data) :=
  finalStage.verifier.decisionOn ((t, ((), τ)), (fFinal, g)) ⟨v, ⟨⟩⟩

-- With `τ = 4`, the final stage accepts the honest final claim `2` with the opening `g(4, 4) = 4`.
-- It rejects the opening `5` and the final claim `3`.
/-- info: true -/
#guard_msgs in
#eval
  (finalDecision 4 2 4).isSome && (finalDecision 4 2 5).isNone && (finalDecision 4 3 4).isNone

-- With `τ = 2`, the final stage queries the committed oracle at `(2, 2)`. It accepts the opening
-- `g(2, 2) = 6` and rejects the opening `4`, which is the correct opening at `τ = 4`.
/-- info: true -/
#guard_msgs in
#eval (finalDecision 2 2 6).isSome && (finalDecision 2 2 4).isNone

/-- The honest transcript of the two Sum-check rounds over `Sf` on `f`, with challenges `3` and
`5`. The round messages are those of plain Sum-check, since the summand of `Sf` reads only `f`. -/
def framedTranscript : OracleTranscript (Sf.chain D 2).chain.protocol :=
  ⟨roundMessage 1 D f, (3 : F), roundMessage 1 D ((fixFirstVar (3 : F)).f f), (5 : F), ⟨⟩⟩

/-- Answer one query to the final oracles of the Sum-check rounds over `Sf` from `f` and `g`, and
log every query it makes to the oracles before the rounds: `.inl` for a query to `f` and `.inr` for
a query to the committed oracle. Since the round messages are public, the path bundle has no other
oracles. -/
def framedQueryLog (q : (Sf.Oracle 0).Query) :
    (Sf.Oracle 0).spec q × List ((F × F) ⊕ (F × F)) :=
  let tr := framedTranscript
  let data : (pathBundle (Sf.Oracle 2) (Sf.chain D 2).chain.protocol (toView _ tr).path).Data :=
    ((f, g), viewMessages _ tr)
  let log : QueryImpl
      (pathBundle (Sf.Oracle 2) (Sf.chain D 2).chain.protocol (toView _ tr).path).spec
      (StateM (List ((F × F) ⊕ (F × F)))) := ⟨fun q => do
    match q with
    | .inl (.inl x) => modify (· ++ [.inl (x 0, x 1)])
    | .inl (.inr x) => modify (· ++ [.inr (x 0, x 1)])
    | .inr q => nomatch q
    pure (OracleBundle.answer _ data q)⟩
  (simulateQ log (((Sf.chain D 2).verifier.outputMap (1, ((), 4)) (toView _ tr)).impl q)).run []

-- The final summand oracle answers `f(3, 5) = 2` with one query, to `f` at `(3, 5)`.
/-- info: true -/
#guard_msgs in
#eval
  let log : F × List ((F × F) ⊕ (F × F)) := framedQueryLog (.inl Fin.elim0)
  log == (2, [.inl (3, 5)])

-- The committed oracle after the rounds answers `g(4, 4) = 4` with one query, the same query to
-- the committed oracle before them.
/-- info: true -/
#guard_msgs in
#eval
  let log : F × List ((F × F) ⊕ (F × F)) := framedQueryLog (.inr ![4, 4])
  log == (4, [.inr (4, 4)])

end Sumcheck.RelativeFrameTest
