/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import ArkLib.Interactive.BCS.General.Prover
public import ArkLib.Interactive.BCS.OpeningCorrectness

/-!
# Correctness of interactive commitments and opening phases

An interactive commitment is correct with error `δ` if an honest commit phase followed by an honest
opening of true answers is accepted with probability at least `1 - δ`. An opening phase is correct
if the same holds for all commit phases along a source path and one opening of all true claims. The
sequential opening phase is correct if every commitment is, and its error on a source path is the
sum of the errors of the commitments on that path.

The ambient oracle is a fixed table of answers in this file. The probability is over the private
coins of the prover and the challenges, which are uniform.
`ArkLib.Interactive.BCS.General.Completeness` transfers the results to a lazily sampled random
oracle.

## Main definitions

* `ChallengeDraw q`, `ChallengeDraw.IsUniform`: a way to draw every challenge of the protocol `q`,
  and the condition that every draw is uniform.
* `runWithDraws q P draw`: the run of an honest prover on challenges drawn by `draw`.
* `runOpening`: the run of an opening protocol, with the verdict of its verifier.
* `InteractiveCommitment.commitThenOpen`, `OpeningPhase.commitThenOpen`: an honest commit phase, or
  all of them along a source path, followed by an honest opening of true answers.
* `commitAll s r draws messages`: the honest commit phases for the messages on the source path `r`.
* `InteractiveCommitment.Correct F table δ`: correctness of an interactive commitment.
* `OpeningPhase.Correct phase table error`: correctness of an opening phase, with an error for each
  source path.
* `OracleErrors p`, `OracleErrors.sumAlong`: an error for each oracle message of `p`, and the sum of
  these errors along a source path.
* `CommitPlan.Correct table s errors`: every commitment in the plan `s` is correct.

## Main statements

* `runWithDraws_evalDistEq`: the distribution of a run does not depend on how the uniform challenges
  are drawn.
* `ChallengeDraw.rootDraw_evalDistEq`: two uniform draws give the first challenge the same
  distribution.
* `ChallengeDraw.combine_first_second`: a draw for an appended protocol combines its restrictions
  to the two parts.
* `sequentialOpeningPhase_correct`: if every commitment of the plan is correct, the sequential
  opening phase is correct, and the errors add up along the source path.

`ArkLib.Interactive.BCS.General.CommitmentCorrectness` proves that the basic interactive commitments
are correct.

## Implementation notes

In a compiled protocol the type of a challenge, and so the way to draw it, may depend on all earlier
public messages. The definitions of correctness therefore quantify over every family of uniform
draws that depends on the earlier commitments. `runWithDraws_evalDistEq` shows that the choice does
not matter. If some challenge type has no uniform draw, no such family exists and the correctness
statement says nothing. The completeness theorems assume that every challenge of the compiled
protocol can be sampled.

A kept oracle message needs no commitment, and `CommitPlan.Correct` puts no condition on its error.
`OracleErrors.sumAlong` does not know the plan and adds the errors of all oracle messages on the
path. Assign error zero to every kept message, since any other error only weakens the bound.

## References

* [Ben-Sasson, E., Chiesa, A., and Spooner, N., *Interactive Oracle Proofs*][BCS16]
* [Chiesa, A., and Yogev, E., *Building Cryptographic Proofs from Hash Functions*][ChiesaYogev2024],
  Construction 24.1.1.

Parts of this file were produced with Claude (Anthropic).
-/

@[expose] public section

namespace Interactive.BCS.General

open Interaction PFunctor FreeM Interaction.TwoParty.Lens OracleComp OracleSpec
open scoped ENNReal

variable {ι : Type} {ambient : OracleSpec.{0, 0} ι} {X : Type} {I : OracleInterface X}
  {p : OracleProtocolSpec} {D : Type}

/-- Equal computations have equal distributions. -/
theorem evalDistEq_of_eq {α : Type} {program program' : ProbComp α} (h : program = program') :
    program =ᵈ program' := h ▸ .refl _

/-! ### Uniform challenges -/

/-- A way to draw every challenge of the protocol `q` from private coins. -/
abbrev ChallengeDraw (q : OracleProtocolSpec) := QueryImpl (challengeSpec oracleRoles q) ProbComp

namespace ChallengeDraw

/-- Every challenge is drawn uniformly. -/
def IsUniform {q : OracleProtocolSpec} (draw : ChallengeDraw q) : Prop :=
  ∀ c, ∃ inst : SampleableType (challengeSpec oracleRoles q c), draw c = @uniformSample _ inst

/-- The draws for the first protocol of an appended protocol. -/
def first {q : OracleProtocolSpec} {k : Path q → OracleProtocolSpec}
    (draw : ChallengeDraw (q.append k)) : ChallengeDraw q :=
  ⟨prefixDraw oracleRoles q k draw⟩

/-- The draws for the second protocol of an appended protocol, at a path of the first. -/
def second {q : OracleProtocolSpec} {k : Path q → OracleProtocolSpec}
    (draw : ChallengeDraw (q.append k)) (r : Path q) : ChallengeDraw (k r) :=
  ⟨suffixDraw oracleRoles q k draw r⟩

/-- The draws for the protocol after the first move. -/
def child {a : OraclePos} {next : OraclePoly.B a → OracleProtocolSpec}
    (draw : ChallengeDraw (.liftBind a next)) (b : OraclePoly.B a) : ChallengeDraw (next b) :=
  ⟨childDraw oracleRoles a next draw b⟩

/-- Uniform draws stay uniform in the protocol after the first move. -/
theorem IsUniform.child {a : OraclePos} {next : OraclePoly.B a → OracleProtocolSpec}
    {draw : ChallengeDraw (.liftBind a next)} (h : draw.IsUniform) (b : OraclePoly.B a) :
    (draw.child b).IsUniform :=
  fun c => h ⟨.inr ⟨b, c.val⟩, c.property⟩

/-- Uniform draws for an appended protocol are uniform draws for its first protocol. -/
theorem IsUniform.first : {q : OracleProtocolSpec} → {k : Path q → OracleProtocolSpec} →
    {draw : ChallengeDraw (q.append k)} → draw.IsUniform → draw.first.IsUniform
  | .pure _, _, _, _ => fun c => c.val.elim
  | .liftBind a next, k, draw, h => by
    rintro ⟨x | ⟨b, c⟩, hc⟩
    · exact h ⟨.inl x, hc⟩
    · exact IsUniform.first (q := next b) (k := fun r => k ⟨b, r⟩)
        (draw := ⟨fun c => draw ⟨.inr ⟨b, c.val⟩, c.property⟩⟩)
        (fun c => h ⟨.inr ⟨b, c.val⟩, c.property⟩) ⟨c, hc⟩

/-- Uniform draws for an appended protocol are uniform draws for its second protocol, at every path
of the first. -/
theorem IsUniform.second : {q : OracleProtocolSpec} → {k : Path q → OracleProtocolSpec} →
    {draw : ChallengeDraw (q.append k)} → draw.IsUniform → (r : Path q) →
      (draw.second r).IsUniform
  | .pure _, _, _, h, ⟨⟩ => h
  | .liftBind _ next, k, draw, h, ⟨b, r⟩ =>
    IsUniform.second (q := next b) (k := fun r => k ⟨b, r⟩)
      (draw := ⟨fun c => draw ⟨.inr ⟨b, c.val⟩, c.property⟩⟩)
      (fun c => h ⟨.inr ⟨b, c.val⟩, c.property⟩) r

/-- Two uniform draws of the same challenge have the same distribution. -/
theorem IsUniform.evalDistEq {q : OracleProtocolSpec} {draw draw' : ChallengeDraw q}
    (h : draw.IsUniform) (h' : draw'.IsUniform) (c : ChallengeNode oracleRoles q) :
    draw c =ᵈ draw' c := by
  obtain ⟨a, ha⟩ := h c
  obtain ⟨b, hb⟩ := h' c
  rw [ha, hb]
  exact SampleableType.uniformSample_eq_dist a b

/-- Two uniform draws give the challenge at the root the same distribution, also when the protocols
differ after the root. -/
theorem rootDraw_evalDistEq {a : OraclePos} {next next' : OraclePoly.B a → OracleProtocolSpec}
    {draw : ChallengeDraw (.liftBind a next)} {draw' : ChallengeDraw (.liftBind a next')}
    (hdraw : draw.IsUniform) (hdraw' : draw'.IsUniform) (h : owner oracleRoles a = .receiver) :
    rootDraw oracleRoles a next draw h =ᵈ rootDraw oracleRoles a next' draw' h := by
  obtain ⟨i, hi⟩ := hdraw ⟨.inl ⟨⟩, h⟩
  obtain ⟨j, hj⟩ := hdraw' ⟨.inl ⟨⟩, h⟩
  unfold rootDraw
  rw [hi, hj]
  exact SampleableType.uniformSample_eq_dist i j

/-- A draw for an appended protocol combines its restrictions to the two parts. -/
theorem combine_first_second {q : OracleProtocolSpec}
    {k : Path q → OracleProtocolSpec} (draw : ChallengeDraw (q.append k)) :
    (⟨combineDraw oracleRoles q k draw.first fun r => draw.second r⟩ :
      ChallengeDraw (q.append k)) = draw :=
  congrArg QueryImpl.mk (combineDraw_prefixDraw_suffixDraw oracleRoles q k draw)

end ChallengeDraw

/-- The run of the honest prover `P` of the protocol `q` on challenges drawn by `draw`. It returns
the full transcript and the output of `P`. -/
def runWithDraws (q : OracleProtocolSpec) {Out : OracleTranscript q → Type}
    (P : OracleProverStrategy (unifSpec + ambient) q Out) (draw : ChallengeDraw q) :
    OracleComp (unifSpec + ambient) ((tr : OracleTranscript q) × Out tr × Unit) :=
  Interaction.TwoParty.Lens.run q P (sampler oracleRoles q fun c => liftCompLeft (draw c))

/-- At a fixed table, a computation that only uses private coins is unchanged. -/
theorem simulateQ_unifFwdAnswerImpl_liftCompLeft {α : Type} (table : QueryImpl ambient Id)
    (program : ProbComp α) :
    simulateQ (unifFwdAnswerImpl table) (liftCompLeft program) = program :=
  simulateQ_unifFwdAnswerImpl_liftM table program

/-- At a fixed table, a computation that only queries the ambient oracle is a value. -/
theorem simulateQ_unifFwdAnswerImpl_liftCompRight {α : Type} (table : QueryImpl ambient Id)
    (program : OracleComp ambient α) :
    simulateQ (unifFwdAnswerImpl table) (liftCompRight program) =
      pure (evalWithAnswerFn table program) :=
  (QueryImpl.simulateQ_add_liftComp_right (unifSpec.passthrough : QueryImpl unifSpec ProbComp)
    (table.liftTarget ProbComp) program).trans (simulateQ_liftTarget table program)

/-- At a fixed table, the distribution of a run does not depend on how the uniform challenges are
drawn. -/
theorem runWithDraws_evalDistEq (table : QueryImpl ambient Id) (q : OracleProtocolSpec)
    {Out : OracleTranscript q → Type} (P : OracleProverStrategy (unifSpec + ambient) q Out)
    {draw draw' : ChallengeDraw q} (h : draw.IsUniform) (h' : draw'.IsUniform) :
    simulateQ (unifFwdAnswerImpl table) (runWithDraws q P draw) =ᵈ
      simulateQ (unifFwdAnswerImpl table) (runWithDraws q P draw') := by
  suffices key : ∀ {β : Type}
      (g : (tr : OracleTranscript q) × Out tr × Unit → OracleComp (unifSpec + ambient) β),
      simulateQ (unifFwdAnswerImpl table) (runWithDraws q P draw >>= g) =ᵈ
        simulateQ (unifFwdAnswerImpl table) (runWithDraws q P draw' >>= g) by
    simpa only [_root_.bind_pure] using key pure
  unfold runWithDraws
  induction q using FreeM.rec with
  | pure u => exact fun g => .refl _
  | liftBind a next ih =>
    intro β g
    cases a with
    | message X =>
      erw [run_sampler_sender (roles := oracleRoles) (a := .message X) (next := next) rfl,
        run_sampler_sender (roles := oracleRoles) (a := .message X) (next := next) rfl,
        cast_eq, simulateQ_bind, simulateQ_bind]
      exact EvalDistEq.bind_right _ fun x => ih x.1 x.2 (h.child x.1) (h'.child x.1) _
    | challenge C =>
      erw [run_sampler_receiver (roles := oracleRoles) (a := .challenge C) (next := next) rfl,
        run_sampler_receiver (roles := oracleRoles) (a := .challenge C) (next := next) rfl,
        cast_eq, simulateQ_bind, simulateQ_bind]
      refine EvalDistEq.bind_right _ fun respond => ?_
      erw [simulateQ_bind, simulateQ_bind, simulateQ_unifFwdAnswerImpl_liftCompLeft,
        simulateQ_unifFwdAnswerImpl_liftCompLeft]
      exact EvalDistEq.bind (h.evalDistEq h' ⟨.inl ⟨⟩, rfl⟩) fun x =>
        ih () (respond x) (h.child ()) (h'.child ()) _
    | oracle X I =>
      erw [run_sampler_sender (roles := oracleRoles) (a := .oracle X I) (next := next) rfl,
        run_sampler_sender (roles := oracleRoles) (a := .oracle X I) (next := next) rfl,
        cast_eq, simulateQ_bind, simulateQ_bind]
      exact EvalDistEq.bind_right _ fun x => ih () x.2 (h.child ()) (h'.child ()) _

/-- `run_andThen` for challenges drawn from private coins. -/
theorem runWithDraws_andThen {β : Type} (q : OracleProtocolSpec) (k : Path q → OracleProtocolSpec)
    {Mid : OracleTranscript q → Type} (P : OracleProverStrategy (unifSpec + ambient) q Mid)
    (next : (tr : OracleTranscript q) → Mid tr →
      OracleProverStrategy (unifSpec + ambient) (k (toView q tr).path) (fun _ => D))
    (draw : ChallengeDraw (q.append k))
    (g : (first : ViewWithMessages q) × ViewWithMessages (k first.view.path) → D →
      OracleComp (unifSpec + ambient) β) :
    (runWithDraws (q.append k) (OracleProverStrategy.andThen q k P next) draw >>= fun z =>
      g (ViewWithMessages.split q k (viewWithMessages _ z.1)) z.2.1) =
    (runWithDraws q P draw.first >>= fun z =>
      runWithDraws (k (toView q z.1).path) (next z.1 z.2.1) (draw.second (toView q z.1).path) >>=
        fun w => g ⟨viewWithMessages q z.1, viewWithMessages _ w.1⟩ w.2.1) := by
  have hfirst : (prefixDraw oracleRoles q k fun c => liftCompLeft (extraSpec := ambient) (draw c)) =
      fun c => liftCompLeft (draw.first c) := by
    funext c
    exact prefixDraw_comp oracleRoles (m := ProbComp) (m' := OracleComp (unifSpec + ambient))
      (fun x => liftCompLeft x) q k draw c
  have hsecond : (suffixDraw oracleRoles q k
      fun c => liftCompLeft (extraSpec := ambient) (draw c)) =
      fun r c => liftCompLeft (draw.second r c) := by
    funext r c
    exact suffixDraw_comp oracleRoles (m := ProbComp) (m' := OracleComp (unifSpec + ambient))
      (fun x => liftCompLeft x) q k draw r c
  have h := run_andThen q k P next (fun c => liftCompLeft (draw c)) g
  rw [hfirst, hsecond] at h
  exact h

/-! ### Running an opening protocol -/

/-- Run the honest prover `P` of an opening protocol on challenges drawn by `draw`, and return the
verdict of the verifier `V`. The queries of `V` to its input oracles are answered from `oracles`. -/
def runOpening {q : OracleProtocolSpec} {In : OracleBundle}
    (P : OracleProverStrategy (unifSpec + ambient) q (fun _ => PUnit))
    (V : AmbientOracleVerifier ambient q PUnit PUnit In .empty) (oracles : In.Data)
    (draw : ChallengeDraw q) : OracleComp (unifSpec + ambient) (Option PUnit) := do
  let ⟨tr, _, _⟩ ← runWithDraws q P draw
  liftCompRight (V.verifyWith ⟨⟩ (toView q tr) (oracles, viewMessages q tr)).run

/-- At a fixed table, the distribution of the verdict of an opening does not depend on how the
uniform challenges are drawn. -/
theorem runOpening_evalDistEq (table : QueryImpl ambient Id) {q : OracleProtocolSpec}
    {In : OracleBundle} (P : OracleProverStrategy (unifSpec + ambient) q (fun _ => PUnit))
    (V : AmbientOracleVerifier ambient q PUnit PUnit In .empty) (oracles : In.Data)
    {draw draw' : ChallengeDraw q} (h : draw.IsUniform) (h' : draw'.IsUniform) :
    simulateQ (unifFwdAnswerImpl table) (runOpening P V oracles draw) =ᵈ
      simulateQ (unifFwdAnswerImpl table) (runOpening P V oracles draw') := by
  unfold runOpening
  rw [simulateQ_bind, simulateQ_bind]
  exact EvalDistEq.bind (runWithDraws_evalDistEq table q P h h') fun _ => .refl _

/-- The opening protocol without messages: run the prover, then the verifier. -/
theorem runOpening_done {In : OracleBundle}
    (P : OracleProverStrategy (unifSpec + ambient) .done (fun _ => PUnit))
    (V : AmbientOracleVerifier ambient .done PUnit PUnit In .empty) (oracles : In.Data)
    (draw : ChallengeDraw .done) :
    runOpening P V oracles draw = (show OracleComp (unifSpec + ambient) PUnit from P) >>= fun _ =>
      liftCompRight (V.verifyWith ⟨⟩ ⟨⟩ (oracles, ⟨⟩)).run := by
  unfold runOpening runWithDraws
  erw [run_done (l := oracleRoles) (OutP := fun _ => PUnit) (OutC := fun _ => Unit) P (pure ()),
    bind_assoc]
  refine bind_congr fun _ => ?_
  simp only [LawfulMonad.pure_bind]
  rfl

/-- Appending two openings: the verdict of the combined opening is the verdict of the first opening
and, if it accepts, the verdict of the second. The second opening uses further input oracles. -/
theorem runOpening_append {q₁ q₂ : OracleProtocolSpec} {In₁ In₂ : OracleBundle}
    (P₁ : OracleProverStrategy (unifSpec + ambient) q₁ (fun _ => PUnit))
    (P₂ : OracleProverStrategy (unifSpec + ambient) q₂ (fun _ => PUnit))
    (V₁ : AmbientOracleVerifier ambient q₁ PUnit PUnit In₁ .empty)
    (V₂ : AmbientOracleVerifier ambient q₂ PUnit PUnit In₂ .empty)
    (oracles₁ : In₁.Data) (oracles₂ : In₂.Data)
    (draw : ChallengeDraw (q₁.append fun _ => q₂)) :
    runOpening (OracleProverStrategy.andThen q₁ (fun _ => q₂) P₁ fun _ _ => P₂)
      ((V₁.passThrough In₂).append (fun _ => V₂) (.ofEmpty _ _)) (oracles₁, oracles₂) draw =
    (do
      let ⟨tr₁, _, _⟩ ← runWithDraws q₁ P₁ draw.first
      let ⟨tr₂, _, _⟩ ← runWithDraws q₂ P₂ (draw.second (toView q₁ tr₁).path)
      liftCompRight (do
        let _ ← V₁.verifyWith ⟨⟩ (toView q₁ tr₁) (oracles₁, viewMessages q₁ tr₁)
        V₂.verifyWith ⟨⟩ (toView q₂ tr₂) (oracles₂, viewMessages q₂ tr₂) :
          OptionT (OracleComp ambient) PUnit).run) := by
  refine Eq.trans ?_ (runWithDraws_andThen q₁ (fun _ => q₂) P₁ (fun _ _ => P₂) draw
    fun seen _ => liftCompRight (do
      let _ ← V₁.verifyWith ⟨⟩ seen.1.view (oracles₁, seen.1.messages)
      V₂.verifyWith ⟨⟩ seen.2.view (oracles₂, seen.2.messages) :
        OptionT (OracleComp ambient) PUnit).run)
  refine bind_congr fun z => ?_
  obtain ⟨tr, _, _⟩ := z
  dsimp only
  rw [AmbientOracleVerifier.append_verifyWith, AmbientOracleVerifier.passThrough_verifyWith]
  rfl

/-! ### The honest commit phases -/

namespace CommitChoice

/-- A way to draw the challenges in the commit phase of one oracle message. -/
@[implicit_reducible]
def CommitDraw : CommitChoice ambient I → Type
  | .keep => PUnit
  | .commit F _ => ChallengeDraw F.commitProtocolSpec

/-- The challenges in the commit phase of one oracle message are uniform. -/
def CommitDraw.IsUniform : {choice : CommitChoice ambient I} → choice.CommitDraw → Prop
  | .keep, _ => True
  | .commit _ _, draw => ChallengeDraw.IsUniform draw

/-- An honest commit phase for the message `x`. Nothing happens if the message is kept. -/
def honestCommit : (choice : CommitChoice ambient I) → choice.CommitDraw → X →
    OracleComp (unifSpec + ambient) choice.CommitterState
  | .keep, _, _ => pure ⟨⟩
  | .commit F _, draw, x => do
    let ⟨tr, aux, _⟩ ← runWithDraws F.commitProtocolSpec (F.committer x) draw
    return ⟨tr, aux⟩

/-- The committed message for the source message `x`, if the message is committed. -/
def committedMessage : (choice : CommitChoice ambient I) → X → choice.CommittedMessage
  | .keep, _ => ⟨⟩
  | .commit _ _, x => x

/-- An honest commit phase for the message `x` and an honest opening of the claims `c`, with the
verdict of the opening verifier. -/
def commitThenOpen (choice : CommitChoice ambient I) (x : X) (c : choice.Claim)
    (commitDraw : choice.CommitDraw)
    (openDraw : (state : choice.CommitterState) →
      ChallengeDraw (choice.openProtocolSpec state.toView.toCommitment c)) :
    OracleComp (unifSpec + ambient) (Option PUnit) := do
  let state ← choice.honestCommit commitDraw x
  runOpening (choice.openProver x state c) (choice.openVerifier state.toView c) (state.oracles x)
    (openDraw state)

end CommitChoice

/-- A way to draw the challenges in all commit phases along the source path `r`. The draws for a
commit phase may depend on the public messages of the earlier commit phases. -/
@[implicit_reducible]
def CommitDraws : {p : OracleProtocolSpec} → CommitPlan ambient p → Path p → Type
  | .pure _, _, _ => PUnit
  | .liftBind (.message _) next, s, ⟨x, r⟩ => CommitDraws (p := next x) (s x) r
  | .liftBind (.challenge _) next, s, ⟨_, r⟩ => CommitDraws (p := next ()) s r
  | .liftBind (.oracle _ _) next, s, ⟨_, r⟩ =>
    s.1.CommitDraw × (s.1.Commitment → CommitDraws (p := next ()) s.2 r)

/-- All challenges in the commit phases along the source path are uniform. -/
def CommitDraws.IsUniform : {p : OracleProtocolSpec} → {s : CommitPlan ambient p} → {r : Path p} →
    CommitDraws s r → Prop
  | .pure _, _, _, _ => True
  | .liftBind (.message _) next, _, ⟨x, _⟩, draws => IsUniform (p := next x) draws
  | .liftBind (.challenge _) next, _, ⟨_, _⟩, draws => IsUniform (p := next ()) draws
  | .liftBind (.oracle _ _) next, _, ⟨_, _⟩, draws =>
    draws.1.IsUniform ∧ ∀ commitment, IsUniform (p := next ()) (draws.2 commitment)

/-- The honest commit phases for the source oracle messages along `r`, one after the other. -/
def commitAll : {p : OracleProtocolSpec} → (s : CommitPlan ambient p) → (r : Path p) →
    CommitDraws s r → (oracleMessageBundle p r).Data →
      OracleComp (unifSpec + ambient) (CommitterStates s r)
  | .pure _, _, _, _, _ => pure ⟨⟩
  | .liftBind (.message _) next, s, ⟨x, r⟩, draws, messages =>
    commitAll (p := next x) (s x) r draws messages
  | .liftBind (.challenge _) next, s, ⟨_, r⟩, draws, messages =>
    commitAll (p := next ()) s r draws messages
  | .liftBind (.oracle _ _) next, s, ⟨_, r⟩, draws, messages => do
    let state ← s.1.honestCommit draws.1 messages.1
    let states ← commitAll (p := next ()) s.2 r (draws.2 state.toView.toCommitment) messages.2
    return (state, states)

/-- The source messages along `r` that the plan commits to. -/
def committedMessages : {p : OracleProtocolSpec} → (s : CommitPlan ambient p) → (r : Path p) →
    (oracleMessageBundle p r).Data → CommittedMessages s r
  | .pure _, _, _, _ => ⟨⟩
  | .liftBind (.message _) next, s, ⟨x, r⟩, messages =>
    committedMessages (p := next x) (s x) r messages
  | .liftBind (.challenge _) next, s, ⟨_, r⟩, messages =>
    committedMessages (p := next ()) s r messages
  | .liftBind (.oracle _ _) next, s, ⟨_, r⟩, messages =>
    (s.1.committedMessage messages.1, committedMessages (p := next ()) s.2 r messages.2)

/-- After honest commit phases, the kept messages and the committed messages together are the source
messages. -/
theorem sourceMessages_oracles : {p : OracleProtocolSpec} → (s : CommitPlan ambient p) →
    (r : Path p) → (messages : (oracleMessageBundle p r).Data) → (states : CommitterStates s r) →
    sourceMessages s r states.toViews.toCommitments (states.oracles messages)
      (committedMessages s r messages) = messages
  | .pure _, _, _, _, _ => rfl
  | .liftBind (.message _) next, s, ⟨x, r⟩, messages, states =>
    sourceMessages_oracles (p := next x) (s x) r messages states
  | .liftBind (.challenge _) next, s, ⟨_, r⟩, messages, states =>
    sourceMessages_oracles (p := next ()) s r messages states
  | .liftBind (.oracle _ _) next, s, ⟨_, r⟩, messages, states => by
    refine Prod.ext ?_ (sourceMessages_oracles (p := next ()) s.2 r messages.2 states.2)
    obtain ⟨choice, s⟩ := s
    obtain ⟨state, states⟩ := states
    cases choice <;> rfl

/-- The honest claims agree with the committed messages. -/
theorem claimsAgree_claimsFor : {p : OracleProtocolSpec} → (s : CommitPlan ambient p) →
    (r : Path p) → (messages : (oracleMessageBundle p r).Data) →
    (queries : List (oracleMessageBundle p r).Query) →
    ClaimsAgree s r (claimsFor s r messages queries) (committedMessages s r messages)
  | .pure _, _, _, _, _ => trivial
  | .liftBind (.message _) next, s, ⟨x, r⟩, messages, queries =>
    claimsAgree_claimsFor (p := next x) (s x) r messages queries
  | .liftBind (.challenge _) next, s, ⟨_, r⟩, messages, queries =>
    claimsAgree_claimsFor (p := next ()) s r messages queries
  | .liftBind (.oracle _ _) next, s, ⟨_, r⟩, messages, queries => by
    refine ⟨?_, claimsAgree_claimsFor (p := next ()) s.2 r messages.2 _⟩
    obtain ⟨choice, s⟩ := s
    cases choice
    · trivial
    · rfl

/-! ### Correctness -/

/-- An honest commit phase of `F` for the message `x` and an honest opening of the claims `c`, with
the verdict of the opening verifier. -/
def InteractiveCommitment.commitThenOpen (F : InteractiveCommitment ambient X I) (x : X)
    (c : Claim I) (commitDraw : ChallengeDraw F.commitProtocolSpec)
    (openDraw : (tr : OracleTranscript F.commitProtocolSpec) → F.Aux tr →
      ChallengeDraw (F.openProtocolSpec (toView F.commitProtocolSpec tr).path c)) :
    OracleComp (unifSpec + ambient) (Option PUnit) := do
  let ⟨tr, aux, _⟩ ← runWithDraws F.commitProtocolSpec (F.committer x) commitDraw
  runOpening (F.openProver x tr aux c) (F.openVerifier (toView F.commitProtocolSpec tr) c)
    (viewMessages F.commitProtocolSpec tr) (openDraw tr aux)

/-- The interactive commitment `F` is correct with error `δ` when the ambient oracle answers from
`table`. For every message `x` and every list of queries, an honest commit phase for `x` followed by
an honest opening of the true answers is accepted with probability at least `1 - δ` over the private
coins and uniform challenges. -/
def InteractiveCommitment.Correct (F : InteractiveCommitment ambient X I)
    (table : QueryImpl ambient Id) (δ : ℝ≥0∞) : Prop :=
  ∀ (x : X) (queries : List I.Query),
    let c : Claim I := ⟨queries, I.batch.answer x queries⟩
    ∀ (commitDraw : ChallengeDraw F.commitProtocolSpec)
      (openDraw : (tr : OracleTranscript F.commitProtocolSpec) → F.Aux tr →
        ChallengeDraw (F.openProtocolSpec (toView F.commitProtocolSpec tr).path c)),
      commitDraw.IsUniform → (∀ tr aux, (openDraw tr aux).IsUniform) →
      1 - δ ≤ Pr{let verdict ← simulateQ (unifFwdAnswerImpl table) <|
        F.commitThenOpen x c commitDraw openDraw}[verdict.isSome]

/-- The honest commit phases for the source messages along `r`, followed by an honest run of the
opening phase on the claims `c`, with the verdict of the opening phase. -/
def OpeningPhase.commitThenOpen {s : CommitPlan ambient p} (phase : OpeningPhase s) (r : Path p)
    (messages : (oracleMessageBundle p r).Data) (c : Claims s r) (commitDraws : CommitDraws s r)
    (openDraw : (states : CommitterStates s r) →
      ChallengeDraw (phase.spec r states.toViews.toCommitments c)) :
    OracleComp (unifSpec + ambient) (Option PUnit) := do
  let states ← commitAll s r commitDraws messages
  runOpening (phase.prover r messages states c) (phase.verifier r states.toViews c)
    (states.oracles messages) (openDraw states)

/-- The opening phase `phase` is correct with error `error r` on the source path `r` when the
ambient oracle answers from `table`. For all source messages and all claims that are true for them,
the honest commit phases followed by an honest run of the opening phase are accepted with
probability at least `1 - error r` over the private coins and uniform challenges. -/
def OpeningPhase.Correct {s : CommitPlan ambient p} (phase : OpeningPhase s)
    (table : QueryImpl ambient Id) (error : Path p → ℝ≥0∞) : Prop :=
  ∀ (r : Path p) (messages : (oracleMessageBundle p r).Data) (c : Claims s r),
    ClaimsAgree s r c (committedMessages s r messages) →
    ∀ (commitDraws : CommitDraws s r)
      (openDraw : (states : CommitterStates s r) →
        ChallengeDraw (phase.spec r states.toViews.toCommitments c)),
      commitDraws.IsUniform → (∀ states, (openDraw states).IsUniform) →
      1 - error r ≤ Pr{let verdict ← simulateQ (unifFwdAnswerImpl table) <|
          phase.commitThenOpen r messages c commitDraws openDraw}[verdict.isSome]

/-- An error for every oracle message of a protocol. It may depend on the public messages sent
before the oracle message. For a commit plan that keeps some messages, assign error zero to the kept
ones, because `OracleErrors.sumAlong` also adds their errors. -/
@[implicit_reducible]
def OracleErrors : OracleProtocolSpec → Type
  | .pure _ => PUnit
  | .liftBind (.message X) next => (x : X) → OracleErrors (next x)
  | .liftBind (.challenge _) next => OracleErrors (next ())
  | .liftBind (.oracle _ _) next => ℝ≥0∞ × OracleErrors (next ())

/-- The sum of the errors of all oracle messages on a source path, kept or committed. -/
noncomputable def OracleErrors.sumAlong : {p : OracleProtocolSpec} → OracleErrors p → Path p → ℝ≥0∞
  | .pure _, _, _ => 0
  | .liftBind (.message _) next, errors, ⟨x, r⟩ => sumAlong (p := next x) (errors x) r
  | .liftBind (.challenge _) next, errors, ⟨_, r⟩ => sumAlong (p := next ()) errors r
  | .liftBind (.oracle _ _) next, errors, ⟨_, r⟩ =>
    errors.1 + sumAlong (p := next ()) errors.2 r

/-- The commitment for one oracle message is correct with error `δ`. There is no condition on a kept
message, which is correct with every error, in particular with error zero. -/
def CommitChoice.Correct : CommitChoice ambient I → QueryImpl ambient Id → ℝ≥0∞ → Prop
  | .keep, _, _ => True
  | .commit F _, table, δ => F.Correct table δ

/-- Every commitment in the plan `s` is correct with the error that `errors` gives to its oracle
message, when the ambient oracle answers from `table`. -/
def CommitPlan.Correct (table : QueryImpl ambient Id) : {p : OracleProtocolSpec} →
    CommitPlan ambient p → OracleErrors p → Prop
  | .pure _, _, _ => True
  | .liftBind (.message X) next, s, errors =>
    ∀ x : X, Correct table (p := next x) (s x) (errors x)
  | .liftBind (.challenge _) next, s, errors => Correct table (p := next ()) s errors
  | .liftBind (.oracle _ _) next, s, errors =>
    s.1.Correct table errors.1 ∧ Correct table (p := next ()) s.2 errors.2

/-! ### Correctness of the sequential opening phase -/

/-- If each of two verdicts is acceptance up to an error, both are, up to the sum of the errors. -/
private theorem one_sub_add_le_prEvent_both {prog : ProbComp (Option PUnit × Option PUnit)}
    {x y : ℝ≥0∞} (h₁ : 1 - x ≤ Pr{let w ← prog}[w.1.isSome])
    (h₂ : 1 - y ≤ Pr{let w ← prog}[w.2.isSome]) :
    1 - (x + y) ≤ Pr{let w ← (fun w => w.1.bind fun _ => w.2) <$> prog}[w.isSome] := by
  have flip (q : Option PUnit × Option PUnit → Prop) (z : ℝ≥0∞)
      (h : 1 - z ≤ Pr{let w ← prog}[q w]) : Pr{let w ← prog}[¬ q w] ≤ z := by
    rw [prEvent_not_eq_one_sub]
    exact (tsub_le_tsub_left h 1).trans tsub_tsub_le
  rw [prEvent_map]
  suffices h : Pr{let w ← prog}[¬ (w.1.bind fun _ => w.2).isSome] ≤ x + y by
    rw [prEvent_not_eq_one_sub] at h
    exact (tsub_le_tsub_left h 1).trans tsub_tsub_le
  refine (prEvent_mono_of_support _ _ (fun w => ¬ w.1.isSome ∨ ¬ w.2.isSome) ?_).trans
    ((prEvent_or_le _ _ _).trans (add_le_add
      (flip (fun w => w.1.isSome) _ h₁) (flip (fun w => w.2.isSome) _ h₂)))
  rintro ⟨_ | _, _ | _⟩ _ <;> simp

/-- At a fixed table, two checks in sequence accept exactly when both accept. -/
private theorem evalWithAnswerFn_run_bind (table : QueryImpl ambient Id)
    (first second : OptionT (OracleComp ambient) PUnit) :
    evalWithAnswerFn table (first >>= fun _ => second).run =
      (evalWithAnswerFn table first.run).bind fun _ => evalWithAnswerFn table second.run := by
  rw [OptionT.run_bind, Option.elimM, evalWithAnswerFn_bind]
  cases evalWithAnswerFn table first.run <;> rfl

/-- An honest commit phase and an honest opening of claims that are true for the message are
accepted up to the error of the commitment. A kept message is always accepted. -/
theorem CommitChoice.Correct.commitThenOpen {choice : CommitChoice ambient I}
    {table : QueryImpl ambient Id} {δ : ℝ≥0∞} (h : choice.Correct table δ) (x : X)
    (c : choice.Claim) (hc : choice.ClaimAgrees c (choice.committedMessage x))
    (commitDraw : choice.CommitDraw)
    (openDraw : (state : choice.CommitterState) →
      ChallengeDraw (choice.openProtocolSpec state.toView.toCommitment c))
    (hcommit : commitDraw.IsUniform) (hopen : ∀ state, (openDraw state).IsUniform) :
    1 - δ ≤ Pr{let verdict ← simulateQ (unifFwdAnswerImpl table) <|
      choice.commitThenOpen x c commitDraw openDraw}[verdict.isSome] := by
  cases choice with
  | keep =>
    refine tsub_le_self.trans (le_of_eq ?_)
    have run : CommitChoice.keep.commitThenOpen x c commitDraw openDraw = pure (some ⟨⟩) := by
      refine (LawfulMonad.pure_bind _ _).trans ((runOpening_done _ _ _ _).trans ?_)
      exact (LawfulMonad.pure_bind _ _).trans rfl
    rw [run, simulateQ_pure]
    symm
    rw [prEvent_eq_one_iff]
    intro z hz
    rw [mem_support_pure_iff] at hz
    rw [hz]
    rfl
  | commit F _ =>
    obtain ⟨queries, answers⟩ := c
    obtain rfl : answers = I.batch.answer x queries := hc
    have run : (CommitChoice.commit F _).commitThenOpen x ⟨queries, I.batch.answer x queries⟩
        commitDraw openDraw = F.commitThenOpen x ⟨queries, I.batch.answer x queries⟩ commitDraw
          fun tr aux => openDraw ⟨tr, aux⟩ := by
      unfold CommitChoice.commitThenOpen CommitChoice.honestCommit
      simp only [bind_assoc, LawfulMonad.pure_bind]
      rfl
    rw [run]
    exact h x queries commitDraw (fun tr aux => openDraw ⟨tr, aux⟩) hcommit
      fun tr aux => hopen ⟨tr, aux⟩

/-- The sequential opening phase is correct when every commitment in the plan is correct. Its error
on a source path is the sum of the errors of the commitments on that path. -/
theorem sequentialOpeningPhase_correct (table : QueryImpl ambient Id) {p : OracleProtocolSpec}
    (s : CommitPlan ambient p) (errors : OracleErrors p) (h : s.Correct table errors) :
    (sequentialOpeningPhase s).Correct table errors.sumAlong := by
  induction p with
  | pure u =>
    intro r messages c _ commitDraws openDraw _ _
    refine tsub_le_self.trans (le_of_eq ?_)
    have run : (sequentialOpeningPhase s).commitThenOpen r messages c commitDraws openDraw =
        pure (some ⟨⟩) := by
      refine (LawfulMonad.pure_bind _ _).trans ((runOpening_done _ _ _ _).trans ?_)
      exact (LawfulMonad.pure_bind _ _).trans rfl
    rw [run, simulateQ_pure]
    symm
    rw [prEvent_eq_one_iff]
    intro z hz
    rw [mem_support_pure_iff] at hz
    rw [hz]
    rfl
  | liftBind a next ih =>
    cases a with
    | message X =>
      rintro ⟨x, r⟩ messages c hc commitDraws openDraw hcommit hopen
      exact ih x (s x) (errors x) (h x) r messages c hc commitDraws openDraw hcommit hopen
    | challenge C =>
      rintro ⟨⟨⟩, r⟩ messages c hc commitDraws openDraw hcommit hopen
      exact ih () s errors h r messages c hc commitDraws openDraw hcommit hopen
    | oracle X I =>
      rintro ⟨⟨⟩, r⟩ messages c hc commitDraws openDraw hcommit hopen
      let sim {α : Type} (program : OracleComp (unifSpec + ambient) α) : ProbComp α :=
        simulateQ (unifFwdAnswerImpl table) program
      let commit := sim (s.1.honestCommit commitDraws.1 messages.1)
      let rest (state : s.1.CommitterState) := sim (commitAll (p := next ()) s.2 r
        (commitDraws.2 state.toView.toCommitment) messages.2)
      let run₁ (state : s.1.CommitterState) (states : CommitterStates (p := next ()) s.2 r) :=
        sim (runWithDraws _ (s.1.openProver messages.1 state c.1)
          (ChallengeDraw.first (openDraw (state, states))))
      let run₂ (state : s.1.CommitterState) (states : CommitterStates (p := next ()) s.2 r)
          (r₁ : Path (s.1.openProtocolSpec state.toView.toCommitment c.1)) :=
        sim (runWithDraws _ (sequentialOpenProver (p := next ()) s.2 r messages.2 states c.2)
          (ChallengeDraw.second (openDraw (state, states)) r₁))
      let verdict₁ (state : s.1.CommitterState)
          (tr : OracleTranscript (s.1.openProtocolSpec state.toView.toCommitment c.1)) :=
        evalWithAnswerFn table ((s.1.openVerifier state.toView c.1).verifyWith ⟨⟩ (toView _ tr)
          (state.oracles messages.1, viewMessages _ tr)).run
      let verdict₂ (states : CommitterStates (p := next ()) s.2 r)
          (tr : OracleTranscript (sequentialOpenings (p := next ()) s.2 r
            (CommitterStates.toViews (p := next ()) states).toCommitments c.2)) :=
        evalWithAnswerFn table ((sequentialOpenVerifier (p := next ()) s.2 r
          (CommitterStates.toViews (p := next ()) states) c.2).verifyWith ⟨⟩ (toView _ tr)
            (CommitterStates.oracles (p := next ()) messages.2 states, viewMessages _ tr)).run
      let both : ProbComp (Option PUnit × Option PUnit) := do
        let state ← commit
        let states ← rest state
        let z ← run₁ state states
        let w ← run₂ state states (toView _ z.1).path
        pure (verdict₁ state z.1, verdict₂ states w.1)
      have split : sim ((sequentialOpeningPhase s).commitThenOpen ⟨(), r⟩ messages c commitDraws
          openDraw) = (fun w => w.1.bind fun _ => w.2) <$> both := by
        dsimp only [sim, both, commit, rest, run₁, run₂]
        unfold OpeningPhase.commitThenOpen
        rw [simulateQ_bind]
        erw [commitAll, simulateQ_bind, bind_assoc]
        simp only [_root_.map_bind]
        refine bind_congr fun state => ?_
        erw [simulateQ_bind, bind_assoc]
        refine bind_congr fun states => ?_
        erw [simulateQ_pure, LawfulMonad.pure_bind, runOpening_append, simulateQ_bind]
        refine bind_congr fun z => ?_
        erw [simulateQ_bind]
        refine bind_congr fun w => ?_
        erw [simulateQ_unifFwdAnswerImpl_liftCompRight]
        exact congrArg pure (evalWithAnswerFn_run_bind table _ _)
      have left : 1 - errors.1 ≤ Pr{let w ← both}[w.1.isSome] := by
        have nonempty (state : s.1.CommitterState) :
            Nonempty (CommitterStates (p := next ()) s.2 r) :=
          ⟨(OracleComp.support_nonempty (rest state)).some⟩
        let states₀ (state : s.1.CommitterState) := (nonempty state).some
        refine (h.1.commitThenOpen messages.1 c.1 hc.1 commitDraws.1
          (fun state => ChallengeDraw.first (openDraw (state, states₀ state))) hcommit.1
          fun state => (hopen _).first).trans (le_of_eq ?_)
        rw [← prEvent_map both Prod.fst fun w => w.isSome]
        refine EvalDistEq.prEvent_eq ?_ _
        dsimp only [both]
        unfold CommitChoice.commitThenOpen
        rw [simulateQ_bind, _root_.map_bind]
        refine EvalDistEq.bind_right _ fun state => ?_
        refine ((OracleComp.EvalDistEq.bind_const (rest state) _).symm.trans
          (EvalDistEq.bind_right _ fun states => runOpening_evalDistEq table _ _ _
            (hopen (state, states₀ state)).first (hopen (state, states)).first)).trans ?_
        rw [_root_.map_bind]
        refine EvalDistEq.bind_right _ fun states => ?_
        unfold runOpening
        rw [simulateQ_bind, _root_.map_bind]
        refine EvalDistEq.bind_right _ fun z => ?_
        erw [simulateQ_unifFwdAnswerImpl_liftCompRight]
        rw [_root_.map_bind]
        exact (OracleComp.EvalDistEq.bind_const _ _).symm
      have right : 1 - OracleErrors.sumAlong (p := next ()) errors.2 r ≤
          Pr{let w ← both}[w.2.isSome] := by
        rw [← prEvent_map both Prod.snd fun w => w.isSome]
        dsimp only [both]
        rw [_root_.map_bind]
        refine le_prEvent_bind_of_forall_le _ (OracleComp.prEvent_true_eq_one _) _ _ fun state => ?_
        have nonempty (states : CommitterStates (p := next ()) s.2 r) :
            Nonempty (Path (s.1.openProtocolSpec state.toView.toCommitment c.1)) :=
          ⟨(toView _ (OracleComp.support_nonempty (run₁ state states)).some.1).path⟩
        refine (ih () s.2 errors.2 h.2 r messages.2 c.2 hc.2
          (commitDraws.2 state.toView.toCommitment)
          (fun states => ChallengeDraw.second (openDraw (state, states)) (nonempty states).some)
          (hcommit.2 _) fun states => (hopen _).second _).trans (le_of_eq ?_)
        refine EvalDistEq.prEvent_eq ?_ _
        unfold OpeningPhase.commitThenOpen
        rw [simulateQ_bind, _root_.map_bind]
        refine EvalDistEq.bind_right _ fun states => ?_
        rw [_root_.map_bind]
        refine ((OracleComp.EvalDistEq.bind_const (run₁ state states) _).symm.trans
          (EvalDistEq.bind_right _ fun z => runOpening_evalDistEq table _ _ _
            ((hopen (state, states)).second _)
              ((hopen (state, states)).second (toView _ z.1).path))).trans ?_
        refine EvalDistEq.bind_right _ fun z => ?_
        unfold runOpening
        rw [simulateQ_bind, _root_.map_bind]
        refine EvalDistEq.bind_right _ fun w => ?_
        erw [simulateQ_unifFwdAnswerImpl_liftCompRight]
        exact .refl _
      exact (one_sub_add_le_prEvent_both left right).trans (le_of_eq (by rw [← split]))

end Interactive.BCS.General
