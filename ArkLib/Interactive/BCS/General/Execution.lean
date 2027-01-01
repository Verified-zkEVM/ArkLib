/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import ArkLib.Interactive.BCS.General.Correctness
public import ArkLib.Interactive.BCS.General.Prover

/-!
# Honest runs of the compiled protocol

In an honest run of the compiled protocol, the commit phases alternate with the moves of the source
prover. The source prover makes no ambient query and does not see the commitments. At a fixed table
of ambient answers the run therefore has the same distribution as the following one: run the source
protocol, then all commit phases, then the claims and the opening phase
(`run_commitProver_evalDistEq`). The completeness proof uses this order.

## Main definitions

* `ParsedRun s k`, `parseRun s k`: what the verifier sees of a run of `commitPhase s k`, split into
  its parts. The split reads the view through `parse` and the oracle messages through `route`.
* `commitDraws s k draw r`, `restDraws s k draw r commitments`: the challenges that `draw` gives to
  the commit phases and to the continuation.
* `decideRun s phase V stmt data run`: the decision of the compiled verifier as a function of the
  parsed run: the replay, and then the verifier of the opening phase if the replay accepts.

## Main statements

* `CommitChoice.run_commitProver`: the run of one commit phase and its continuation.
* `run_commitProver_evalDistEq`: the compiled run has the distribution of a source run followed by
  all commit phases and the continuation.
* `verifier_verifyWith_eq_decideRun`: the compiled verifier decides by `decideRun`.

## Implementation notes

The first theorem is an equality of programs. The second is an equality of distributions at a fixed
table, because it moves the later moves of the source prover ahead of the earlier commit phases.

## References

* [Chiesa, A., and Yogev, E., *Building Cryptographic Proofs from Hash Functions*][ChiesaYogev2024],
  Construction 24.1.1.

Parts of this file were produced with Claude (Anthropic).
-/

@[expose] public section

namespace Interactive.BCS.General

open Interaction PFunctor FreeM Interaction.TwoParty.Lens OracleComp OracleSpec

variable {ι : Type} {ambient : OracleSpec.{0, 0} ι} {X : Type} {I : OracleInterface X}
  {p : OracleProtocolSpec} {A D β : Type}

/-! ### One oracle message -/

namespace CommitChoice

/-- What the verifier sees of a run of `choice.commitPhase k`, split into the commit phase and the
continuation `k`. -/
structure ParsedRun (choice : CommitChoice ambient I)
    (k : choice.Commitment → OracleProtocolSpec) where
  /-- The view of the commit phase. -/
  view : choice.CommitmentView
  /-- The data of the oracles that stand for the source oracle message. -/
  oracles : (choice.commitmentOracles view.toCommitment).Data
  /-- The view of the continuation and its oracle messages. -/
  rest : ViewWithMessages (k view.toCommitment)

/-- Split the view and the oracle messages of a run of `choice.commitPhase k`. -/
def parseRun (choice : CommitChoice ambient I) (k : choice.Commitment → OracleProtocolSpec)
    (seen : ViewWithMessages (choice.commitPhase k)) : choice.ParsedRun k :=
  let parsed := choice.parse k seen.view
  let oracles := (choice.route k seen.view).f seen.messages
  ⟨parsed.1, oracles.1, ⟨parsed.2, oracles.2⟩⟩

/-- The challenges that `draw` gives to the commit phase of one oracle message. -/
def commitDraw : (choice : CommitChoice ambient I) →
    (k : choice.Commitment → OracleProtocolSpec) → ChallengeDraw (choice.commitPhase k) →
      choice.CommitDraw
  | .keep, _, _ => ⟨⟩
  | .commit _ _, _, draw => ChallengeDraw.first draw

/-- The challenges that `draw` gives to the continuation of the commit phase of one oracle
message. -/
def restDraw : (choice : CommitChoice ambient I) →
    (k : choice.Commitment → OracleProtocolSpec) → ChallengeDraw (choice.commitPhase k) →
      (commitment : choice.Commitment) → ChallengeDraw (k commitment)
  | .keep, _, draw, _ => ChallengeDraw.child draw ()
  | .commit _ _, _, draw, commitment => ChallengeDraw.second draw commitment

/-- If all challenges are uniform, the challenges of the commit phase are. -/
theorem commitDraw_isUniform (choice : CommitChoice ambient I)
    (k : choice.Commitment → OracleProtocolSpec) {draw : ChallengeDraw (choice.commitPhase k)}
    (h : draw.IsUniform) : (choice.commitDraw k draw).IsUniform := by
  cases choice with
  | keep => trivial
  | commit F _ => exact ChallengeDraw.IsUniform.first h

/-- If all challenges are uniform, the challenges of the continuation are. -/
theorem restDraw_isUniform (choice : CommitChoice ambient I)
    (k : choice.Commitment → OracleProtocolSpec) {draw : ChallengeDraw (choice.commitPhase k)}
    (h : draw.IsUniform) (commitment : choice.Commitment) :
    (choice.restDraw k draw commitment).IsUniform := by
  cases choice with
  | keep => exact ChallengeDraw.IsUniform.child h ()
  | commit F _ => exact ChallengeDraw.IsUniform.second h commitment

/-- A run of `choice.commitProver k x next` is an honest commit phase for `x`, followed by a run of
the prover that `next` gives for the state of the committer. -/
theorem run_commitProver (choice : CommitChoice ambient I)
    (k : choice.Commitment → OracleProtocolSpec) (x : X)
    (next : (state : choice.CommitterState) →
      OracleProverStrategy (unifSpec + ambient) (k state.toView.toCommitment) (fun _ => D))
    (draw : ChallengeDraw (choice.commitPhase k))
    (g : choice.ParsedRun k → D → OracleComp (unifSpec + ambient) β) :
    (runWithDraws (choice.commitPhase k) (choice.commitProver k x next) draw >>= fun z =>
      g (choice.parseRun k (viewWithMessages _ z.1)) z.2.1) =
    (choice.honestCommit (choice.commitDraw k draw) x >>= fun state =>
      runWithDraws (k state.toView.toCommitment) (next state)
        (choice.restDraw k draw state.toView.toCommitment) >>= fun w =>
          g ⟨state.toView, state.oracles x, viewWithMessages _ w.1⟩ w.2.1) := by
  cases choice with
  | keep =>
    refine Eq.trans ?_ (LawfulMonad.pure_bind _ _).symm
    unfold runWithDraws
    erw [run_sampler_sender (roles := oracleRoles) (a := .oracle X I) (next := fun _ => k ⟨⟩) rfl,
      cast_eq, CommitChoice.commitProver, LawfulMonad.pure_bind]
  | commit F _ =>
    refine (runWithDraws_andThen F.commitProtocolSpec k (F.committer x)
      (fun tr aux => next ⟨tr, aux⟩) draw
      fun seen out => g ⟨seen.1.view, seen.1.messages, seen.2⟩ out).trans ?_
    unfold honestCommit
    simp only [bind_assoc, LawfulMonad.pure_bind]
    rfl

end CommitChoice

/-! ### The commit phases of a protocol -/

/-- What the verifier sees of a run of `commitPhase s k`, split into the source protocol, the commit
phases and the continuation `k`. -/
structure ParsedRun (s : CommitPlan ambient p)
    (k : (r : Path p) → Commitments s r → OracleProtocolSpec) where
  /-- The view of the source protocol. -/
  source : ViewTranscript p
  /-- The views of the commit phases, one for each oracle message on the source path. -/
  commitmentViews : CommitmentViews s source.path
  /-- The data of the oracles that stand for the source oracle messages. -/
  oracles : (commitmentOracles s source.path commitmentViews.toCommitments).Data
  /-- The view of the continuation and its oracle messages. -/
  rest : ViewWithMessages (k source.path commitmentViews.toCommitments)

/-- Split the view and the oracle messages of a run of `commitPhase s k`. -/
def parseRun (s : CommitPlan ambient p) (k : (r : Path p) → Commitments s r → OracleProtocolSpec)
    (seen : ViewWithMessages (commitPhase s k)) : ParsedRun s k :=
  let parsed := parse s k seen.view
  let oracles := (route s k seen.view).f seen.messages
  ⟨parsed.1, parsed.2.1, oracles.1, ⟨parsed.2.2, oracles.2⟩⟩

/-- The challenges that `draw` gives to the commit phases along the source path `r`. -/
def commitDraws : {p : OracleProtocolSpec} → (s : CommitPlan ambient p) →
    (k : (r : Path p) → Commitments s r → OracleProtocolSpec) → ChallengeDraw (commitPhase s k) →
      (r : Path p) → CommitDraws s r
  | .pure _, _, _, _, _ => ⟨⟩
  | .liftBind (.message _) next, s, k, draw, ⟨x, r⟩ =>
    commitDraws (p := next x) (s x) (fun r commitments => k ⟨x, r⟩ commitments)
      (ChallengeDraw.child draw x) r
  | .liftBind (.challenge _) next, s, k, draw, ⟨_, r⟩ =>
    commitDraws (p := next ()) s (fun r commitments => k ⟨(), r⟩ commitments)
      (ChallengeDraw.child draw ()) r
  | .liftBind (.oracle _ _) next, s, k, draw, ⟨_, r⟩ =>
    (s.1.commitDraw _ draw, fun commitment => commitDraws (p := next ()) s.2
      (fun r commitments => k ⟨(), r⟩ (commitment, commitments))
      (s.1.restDraw _ draw commitment) r)

/-- The challenges that `draw` gives to the continuation at the source path `r` and the public
messages `commitments` of the commit phases. -/
def restDraws : {p : OracleProtocolSpec} → (s : CommitPlan ambient p) →
    (k : (r : Path p) → Commitments s r → OracleProtocolSpec) → ChallengeDraw (commitPhase s k) →
      (r : Path p) → (commitments : Commitments s r) → ChallengeDraw (k r commitments)
  | .pure _, _, _, draw, _, _ => draw
  | .liftBind (.message _) next, s, k, draw, ⟨x, r⟩, commitments =>
    restDraws (p := next x) (s x) (fun r commitments => k ⟨x, r⟩ commitments)
      (ChallengeDraw.child draw x) r commitments
  | .liftBind (.challenge _) next, s, k, draw, ⟨_, r⟩, commitments =>
    restDraws (p := next ()) s (fun r commitments => k ⟨(), r⟩ commitments)
      (ChallengeDraw.child draw ()) r commitments
  | .liftBind (.oracle _ _) next, s, k, draw, ⟨_, r⟩, commitments =>
    restDraws (p := next ()) s.2
      (fun r rest => k ⟨(), r⟩ (commitments.1, rest))
      (s.1.restDraw _ draw commitments.1) r commitments.2

/-- If all challenges are uniform, the challenges of the commit phases are. -/
theorem commitDraws_isUniform : {p : OracleProtocolSpec} → (s : CommitPlan ambient p) →
    (k : (r : Path p) → Commitments s r → OracleProtocolSpec) →
    {draw : ChallengeDraw (commitPhase s k)} → draw.IsUniform → (r : Path p) →
      (commitDraws s k draw r).IsUniform
  | .pure _, _, _, _, _, _ => trivial
  | .liftBind (.message _) next, s, _, _, h, ⟨x, r⟩ =>
    commitDraws_isUniform (p := next x) (s x) _ (ChallengeDraw.IsUniform.child h x) r
  | .liftBind (.challenge _) next, s, _, _, h, ⟨_, r⟩ =>
    commitDraws_isUniform (p := next ()) s _ (ChallengeDraw.IsUniform.child h ()) r
  | .liftBind (.oracle _ _) next, s, _, _, h, ⟨_, r⟩ =>
    ⟨s.1.commitDraw_isUniform _ h, fun commitment =>
      commitDraws_isUniform (p := next ()) s.2 _ (s.1.restDraw_isUniform _ h commitment) r⟩

/-- If all challenges are uniform, the challenges of the continuation are. -/
theorem restDraws_isUniform : {p : OracleProtocolSpec} → (s : CommitPlan ambient p) →
    (k : (r : Path p) → Commitments s r → OracleProtocolSpec) →
    {draw : ChallengeDraw (commitPhase s k)} → draw.IsUniform → (r : Path p) →
      (commitments : Commitments s r) → (restDraws s k draw r commitments).IsUniform
  | .pure _, _, _, _, h, _, _ => h
  | .liftBind (.message _) next, s, _, _, h, ⟨x, r⟩, commitments =>
    restDraws_isUniform (p := next x) (s x) _ (ChallengeDraw.IsUniform.child h x) r commitments
  | .liftBind (.challenge _) next, s, _, _, h, ⟨_, r⟩, commitments =>
    restDraws_isUniform (p := next ()) s _ (ChallengeDraw.IsUniform.child h ()) r commitments
  | .liftBind (.oracle _ _) next, s, _, _, h, ⟨_, r⟩, commitments =>
    restDraws_isUniform (p := next ()) s.2 _ (s.1.restDraw_isUniform _ h commitments.1) r
      commitments.2

/-- At a fixed table and under uniform challenges, a run of the compiled prover has the distribution
of the following run. First the source prover `P` runs alone, then all commit phases run for the
messages that `P` sent, and then the prover `next` runs. This holds for every continuation `g` that
reads what the verifier sees and the output of the prover. -/
theorem run_commitProver_evalDistEq (table : QueryImpl ambient Id) {p : OracleProtocolSpec}
    (s : CommitPlan ambient p) (k : (r : Path p) → Commitments s r → OracleProtocolSpec)
    (next : (v : ViewTranscript p) → (oracleMessageBundle p v.path).Data →
      (states : CommitterStates s v.path) → A →
      OracleProverStrategy (unifSpec + ambient) (k v.path states.toViews.toCommitments)
        (fun _ => D))
    (P : OracleProverStrategy unifSpec p (fun _ => A))
    {draw : ChallengeDraw (commitPhase s k)} {sourceDraw : ChallengeDraw p}
    (h : draw.IsUniform) (hsource : sourceDraw.IsUniform)
    (g : ParsedRun s k → D → OracleComp (unifSpec + ambient) β) :
    simulateQ (unifFwdAnswerImpl table) (do
      let z ← runWithDraws (commitPhase s k) (commitProver s k next P) draw
      g (parseRun s k (viewWithMessages _ z.1)) z.2.1) =ᵈ
    (do
      let z ← (Interaction.TwoParty.Lens.run p P (sampler oracleRoles p sourceDraw) : ProbComp _)
      let v := toView p z.1
      let messages := viewMessages p z.1
      simulateQ (unifFwdAnswerImpl table) (do
        let states ← commitAll s v.path (commitDraws s k draw v.path) messages
        let w ← runWithDraws _ (next v messages states z.2.1)
          (restDraws s k draw v.path states.toViews.toCommitments)
        g ⟨v, states.toViews, states.oracles messages, viewWithMessages _ w.1⟩ w.2.1)) := by
  induction p with
  | pure u =>
    cases u
    unfold runWithDraws
    erw [commitProver, run_joinSlot, bind_map_left, bind_assoc, simulateQ_bind,
      simulateQ_unifFwdAnswerImpl_liftCompLeft,
      run_done (l := oracleRoles) (OutP := fun _ => A) (OutC := fun _ => Unit) P (pure ()),
      bind_assoc]
    refine EvalDistEq.bind_right _ fun out => ?_
    exact evalDistEq_of_eq
      (congrArg (simulateQ (unifFwdAnswerImpl table)) (LawfulMonad.pure_bind _ _).symm)
  | liftBind a rest ih =>
    cases a with
    | message X =>
      unfold runWithDraws
      erw [commitProver, run_sampler_sender (roles := oracleRoles) (a := .message X)
        (next := fun x => commitPhase (p := rest x) (s x)
          fun r commitments => k ⟨x, r⟩ commitments) rfl,
        run_sampler_sender (roles := oracleRoles) (a := .message X) (next := rest) rfl,
        cast_eq, cast_eq, bind_assoc, simulateQ_bind, simulateQ_unifFwdAnswerImpl_liftCompLeft]
      refine EvalDistEq.bind_right _ fun x => ?_
      erw [LawfulMonad.pure_bind]
      exact ih x.1 (s x.1) (fun r commitments => k ⟨x.1, r⟩ commitments)
        (fun v => next ⟨x.1, v⟩) x.2 (h.child x.1) (hsource.child x.1)
        fun run => g ⟨⟨x.1, run.source⟩, run.commitmentViews, run.oracles, run.rest⟩
    | challenge C =>
      unfold runWithDraws
      erw [commitProver, run_sampler_receiver (roles := oracleRoles) (a := .challenge C)
        (next := fun _ => commitPhase (p := rest ()) s
          fun r commitments => k ⟨(), r⟩ commitments) rfl,
        run_sampler_receiver (roles := oracleRoles) (a := .challenge C) (next := rest) rfl,
        cast_eq, cast_eq, bind_assoc, simulateQ_bind, simulateQ_unifFwdAnswerImpl_liftCompLeft]
      refine EvalDistEq.bind_right _ fun respond => ?_
      erw [LawfulMonad.pure_bind, simulateQ_bind, simulateQ_unifFwdAnswerImpl_liftCompLeft]
      have same : draw ⟨.inl ⟨⟩, rfl⟩ =ᵈ sourceDraw ⟨.inl ⟨⟩, rfl⟩ := by
        obtain ⟨a, ha⟩ := h ⟨.inl ⟨⟩, rfl⟩
        obtain ⟨b, hb⟩ := hsource ⟨.inl ⟨⟩, rfl⟩
        rw [ha, hb]
        exact SampleableType.uniformSample_eq_dist a b
      refine EvalDistEq.bind same fun c => ?_
      exact ih () s (fun r commitments => k ⟨(), r⟩ commitments)
        (fun v => next ⟨c, v⟩) (respond c) (h.child ()) (hsource.child ())
        fun run => g ⟨⟨c, run.source⟩, run.commitmentViews, run.oracles, run.rest⟩
    | oracle X I =>
      have sent := fun (x : X) (tail : OracleProverStrategy unifSpec (rest ()) (fun _ => A)) =>
        s.1.run_commitProver (fun commitment => commitPhase (p := rest ()) s.2
          fun r commitments => k ⟨(), r⟩ (commitment, commitments)) x
        (fun state => commitProver (p := rest ()) s.2
          (fun r commitments => k ⟨(), r⟩ (state.toView.toCommitment, commitments))
          (fun v messages states => next ⟨(), v⟩ (x, messages) (state, states)) tail) draw
        (fun run out =>
          let later := parseRun (p := rest ()) s.2
            (fun r commitments => k ⟨(), r⟩ (run.view.toCommitment, commitments)) run.rest
          g ⟨⟨(), later.source⟩, (run.view, later.commitmentViews), (run.oracles, later.oracles),
            later.rest⟩ out)
      unfold runWithDraws
      erw [commitProver, run_joinSlot, bind_map_left, bind_assoc, simulateQ_bind,
        simulateQ_unifFwdAnswerImpl_liftCompLeft,
        run_sampler_sender (roles := oracleRoles) (a := .oracle X I) (next := rest) rfl, cast_eq]
      refine EvalDistEq.bind_right _ fun x => ?_
      refine EvalDistEq.trans (m' := ProbComp) (my := simulateQ (unifFwdAnswerImpl table) _)
        (evalDistEq_of_eq (congrArg (simulateQ (unifFwdAnswerImpl table)) (sent x.1 x.2))) ?_
      rw [simulateQ_bind]
      have later := fun state : s.1.CommitterState => ih () s.2
        (fun r commitments => k ⟨(), r⟩ (state.toView.toCommitment, commitments))
        (fun v messages states => next ⟨(), v⟩ (x.1, messages) (state, states)) x.2
        (s.1.restDraw_isUniform _ h state.toView.toCommitment) (hsource.child ())
        fun run => g ⟨⟨(), run.source⟩, (state.toView, run.commitmentViews),
          (state.oracles x.1, run.oracles), run.rest⟩
      refine (EvalDistEq.bind_right _ later).trans ?_
      refine (OracleComp.EvalDistEq.bind_bind_swap _ _ _).trans ?_
      refine EvalDistEq.bind_right _ fun z => evalDistEq_of_eq (Eq.symm ?_)
      refine (congrArg (simulateQ (unifFwdAnswerImpl table)) (bind_assoc _ _ _)).trans
        ((simulateQ_bind _ _ _).trans (bind_congr fun state => ?_))
      refine congrArg (simulateQ (unifFwdAnswerImpl table))
        ((bind_assoc _ _ _).trans (bind_congr fun states => ?_))
      exact LawfulMonad.pure_bind _ _

/-! ### The decision of the compiled verifier -/

section Decision

variable {S T : Type} {B : OracleBundle} (s : CommitPlan ambient p) (phase : OpeningPhase s)

/-- The decision of the compiled verifier as a function of the parsed run: the replay, and then the
verifier of the opening phase if the replay accepts. -/
def decideRun (V : OracleVerifier p S T B .empty) (stmt : S) (data : B.Data)
    (run : ParsedRun s (claimsThenOpening s phase)) : OracleComp ambient (Option T) :=
  match (simulateQ ((B.sum (commitmentOracles s run.source.path
      run.commitmentViews.toCommitments)).answer (data, run.oracles))
      (checkedReplay s V stmt run.source run.commitmentViews.toCommitments run.rest.view.1).run :
        Id (Option T)) with
  | none => pure none
  | some out => Option.map (fun _ => out) <$>
    ((phase.verifier run.source.path run.commitmentViews run.rest.view.1).verifyWith ⟨⟩
      run.rest.view.2 (run.oracles, run.rest.messages)).run

/-- The compiled verifier decides by `decideRun`. -/
theorem verifier_verifyWith_eq_decideRun (V : OracleVerifier p S T B .empty) (stmt : S)
    (data : B.Data) (tr : OracleTranscript (protocolWith s phase)) :
    ((verifier s phase V).verifyWith stmt (toView _ tr) (data, viewMessages _ tr)).run =
      decideRun s phase V stmt data (parseRun s (claimsThenOpening s phase)
        (viewWithMessages _ tr)) :=
  congrArg OptionT.run (verifier_verifyWith s phase V stmt (toView _ tr) (data, viewMessages _ tr))

end Decision

end Interactive.BCS.General
