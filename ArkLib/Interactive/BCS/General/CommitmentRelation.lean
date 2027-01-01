/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import ArkLib.Interactive.BCS.General.Completeness
public import ArkLib.Interactive.Security.RoundByRound.ToKnowledgeTree
public import ArkLib.Interactive.Security.Composition.RoundByRoundSoundness

/-!
# Commitment relations and round-by-round security of interactive commitments

An interactive commitment (`InteractiveCommitment`) contains algorithms only. Its security is
stated against a *commitment relation*, as in [BFRW25, Section 4]. The relation is defined on
*checkpoints*: a checkpoint is what is fixed when a commit phase ends, namely the full commit
transcript with its oracle messages and the log of ambient queries. In the oracle model, where the
ambient oracle is empty, the log is empty.

A commitment relation has two parts. `commitsTo c x` says that the checkpoint `c` commits to the
message `x`. `bindingBroken c` says that binding failed in the run that produced `c`. The relation
is binding (`CommitmentRelation.IsBinding`) if a checkpoint at which binding did not fail commits to
at most one message.

Round-by-round security of an interactive commitment in the oracle model has two parts.

* **Round-by-round binding** (`InteractiveCommitment.RbrBinding`). Each challenge of the commit
  phase makes binding fail with probability at most the binding error of its challenge node. This
  is round-by-round soundness of the commit phase for the empty language, where the verifier
  "accepts" a commit transcript if binding failed in it.
* **Opening soundness.** The opening verifier is round-by-round knowledge sound from the promise
  relation (`InteractiveCommitment.promiseRelation`) to the trivial relation. A message `x` is a
  witness for the claims `c` at a checkpoint if the checkpoint commits to `x` and `x` answers the
  claims, or if binding failed.

`InteractiveCommitment.RbrSecure` bundles both parts with `IsBinding`. For a commit plan, relations
and errors are given for each committed oracle message of the plan (`CommitPlan.Relations`,
`CommitPlan.BindingErrors`, `CommitPlan.OpeningErrors`). An opening phase is round-by-round sound
(`OpeningPhase.RbrSound`) if its verifier is round-by-round knowledge sound from the group promise
relation (`CommitPlan.GroupPromise`) over all committed messages of a source path: binding failed
for some committed message, or every checkpoint commits to its message and every claim agrees with
its message. The componentwise relation `CommitPlan.EachPromise`, the promise relation of each
committed message, implies it. The sequential opening phase is sound for the componentwise
relation.

`CommitmentRelation` is the soundness part of Definition 4.2 of [BFRW25]: the relaxed relation and
its failure language. The completeness part of that definition, the YES relation and honest
completeness, is not represented here; correctness of an interactive commitment is
`InteractiveCommitment.Correct`. `InteractiveCommitment.RbrBinding` is
Definitions 4.3 and 4.4, and `InteractiveCommitment.promiseRelation` and `CommitPlan.GroupPromise`
are Definition 4.5, for one message and for a group. `commitsTo` is the complement of the relaxed
relation `R•^NO` of [BFRW25], and `bindingBroken` is its failure language `L×`.

## Main definitions

* `AmbientOracleVerifier.toOracleVerifier`: an ambient oracle verifier for the empty ambient
  oracle, read as an oracle verifier.
* `ofViewMessages`: the full transcript with a given view and given oracle messages.
* `InteractiveCommitment.Checkpoint`, `CommitmentRelation`, `CommitmentRelation.IsBinding`.
* `InteractiveCommitment.oracleCheckpoint`: the checkpoint of a commit view and its oracle messages.
* `InteractiveCommitment.RbrBinding`, `InteractiveCommitment.promiseRelation`,
  `InteractiveCommitment.RbrSecure`.
* `CommitPlan.ForEachCommit`: one entry for each committed oracle message of a commit plan.
* `CommitPlan.RbrBinding`, `CommitPlan.RbrSecure`: the security of every commitment of a plan.
* `CommitPlan.AllCommit`, `CommitPlan.AnyBroken`, `CommitPlan.GroupPromise`,
  `CommitPlan.EachPromise`: the commitment relations along a source path.
* `OpeningPhase.RbrSound`: round-by-round soundness of an opening phase.

## Main statements

* `AmbientOracleVerifier.toOracleVerifier_verifyWith`: the decision of the oracle verifier is the
  ambient decision with no ambient query left.
* `ofViewMessages_toView`: a full transcript is determined by its view and its oracle messages.
* `CommitPlan.EachPromise.groupPromise`: the promise relation of each committed message implies
  the group promise relation.
* `OracleVerifier.rbrKnowledgeSoundnessUsing_of_evalDistEq`, `rbrSoundnessUsing_of_evalDistEq`:
  round-by-round bounds depend only on the distributions of the challenge draws.
* `InteractiveCommitment.rbrBinding_of_rbrSoundness`: round-by-round soundness of the commit phase
  at the uniform draw gives round-by-round binding.

## Implementation notes

* **Uniform draws.** `RbrBinding`, the opening soundness in `RbrSecure` and `OpeningPhase.RbrSound`
  quantify over every draw of uniform challenges (`ChallengeDraw.IsUniform`), not over the draw
  `challengeQueryImpl` of a `SampleableType` instance. The compiled protocol restricts its own draw
  to each commit phase and to the opening phase, and these restrictions are uniform draws, not
  `challengeQueryImpl`. `rbrBinding_of_rbrSoundness` and
  `OracleVerifier.rbrKnowledgeSoundnessUsing_of_uniform` recover the forms with an instance.
* **Errors by path.** The opening errors are indexed by the public messages of the commit phase,
  not by its view, because an error of the compiled protocol is indexed by a challenge node, which
  records public messages and no challenge.
* **Checkpoints of views.** The opening verifier reads the view of the commit phase and its oracle
  messages. `oracleCheckpoint` rebuilds the full commit transcript from them (`ofViewMessages`).

## References

* [Bünz, B., Fenzi, G., Rothblum, R. D., and Wang, W., *TensorSwitch: Nearly Optimal
    Polynomial Commitments from Tensor Codes*][BFRW25], Definitions 4.2–4.5.
* [Ben-Sasson, E., Chiesa, A., and Spooner, N., *Interactive Oracle Proofs*][BCS16]

Parts of this file were produced with Claude (Anthropic).
-/

@[expose] public section

namespace Interactive

open Interaction PFunctor FreeM Interaction.TwoParty.Lens OracleComp OracleSpec
open scoped ENNReal

universe uA

/-! ### Ambient verifiers without an ambient oracle -/

namespace AmbientOracleVerifier

variable {protocol : OracleProtocolSpec} {S T : Type} {In Out : OracleBundle}

/-- An ambient oracle verifier for the empty ambient oracle, read as an oracle verifier. It has no
ambient query to make. -/
def toOracleVerifier (V : AmbientOracleVerifier []ₒ protocol S T In Out) :
    OracleVerifier protocol S T In Out where
  verify stmt v := OptionT.mk (simulateQ
    (QueryImpl.empty (m := OracleComp (pathBundle In protocol v.path).spec) +
      QueryImpl.id' (pathBundle In protocol v.path).spec) (V.verify stmt v).run)
  outputMap := V.outputMap

/-- The decision of `V.toOracleVerifier` on given oracle data is the decision of `V` on the same
data, in which no ambient query remains. -/
theorem toOracleVerifier_verifyWith (V : AmbientOracleVerifier []ₒ protocol S T In Out) (stmt : S)
    (v : ViewTranscript protocol) (data : (pathBundle In protocol v.path).Data) :
    V.toOracleVerifier.verifyWith stmt v data =
      (simulateQ QueryImpl.empty (V.verifyWith stmt v data).run : Id (Option T)) := by
  unfold OracleVerifier.verifyWith toOracleVerifier verifyWith
  rw [OptionT.run_mk, OptionT.run_mk,
    QueryImpl.simulateQ_simulateQ_eq_of_apply
      (impl := QueryImpl.empty (m := Id) + (pathBundle In protocol v.path).answer data),
    QueryImpl.simulateQ_simulateQ_eq_of_apply
      (impl := QueryImpl.empty (m := Id) + (pathBundle In protocol v.path).answer data)]
  · rintro (q | q)
    · exact q.elim
    · simp [OracleBundle.answerWithAmbient]
      rfl
  · rintro (q | q)
    · exact q.elim
    · simp

end AmbientOracleVerifier

/-! ### Transcripts from views and oracle messages -/

/-- The full transcript with the view `v` and the oracle messages `messages` on its path. -/
def ofViewMessages : (q : OracleProtocolSpec) → (v : ViewTranscript q) →
    (oracleMessageBundle q v.path).Data → OracleTranscript q
  | .pure _, _, _ => ⟨⟩
  | .liftBind (.message _) next, ⟨x, v⟩, messages => ⟨x, ofViewMessages (next x) v messages⟩
  | .liftBind (.challenge _) next, ⟨c, v⟩, messages => ⟨c, ofViewMessages (next ()) v messages⟩
  | .liftBind (.oracle _ _) next, ⟨_, v⟩, messages =>
    ⟨messages.1, ofViewMessages (next ()) v messages.2⟩

/-- A full transcript is determined by its view and its oracle messages. -/
theorem ofViewMessages_toView : (q : OracleProtocolSpec) → (tr : OracleTranscript q) →
    ofViewMessages q (toView q tr) (viewMessages q tr) = tr
  | .pure _, ⟨⟩ => rfl
  | .liftBind (.message _) next, ⟨x, tr⟩ =>
    congrArg (fun rest => (⟨x, rest⟩ : OracleTranscript (.liftBind (.message _) next)))
      (ofViewMessages_toView (next x) tr)
  | .liftBind (.challenge _) next, ⟨c, tr⟩ =>
    congrArg (fun rest => (⟨c, rest⟩ : OracleTranscript (.liftBind (.challenge _) next)))
      (ofViewMessages_toView (next ()) tr)
  | .liftBind (.oracle _ _) next, ⟨x, tr⟩ =>
    congrArg (fun rest => (⟨x, rest⟩ : OracleTranscript (.liftBind (.oracle _ _) next)))
      (ofViewMessages_toView (next ()) tr)

/-! ### Round-by-round bounds depend only on the distributions of the draws -/

/-- Events have the same probability under computations with the same distribution. -/
theorem prEvent_eq_of_evalDistEq {α : Type} {mx my : ProbComp α} (h : mx =ᵈ my) (E : α → Prop) :
    Pr{let x ← mx}[E x] = Pr{let x ← my}[E x] := by
  simpa only [bind_pure_comp] using h.prEvent_eq E

/-- The challenge at a cursor has the same distribution under two draws with the same
distributions. -/
theorem sampleAt_evalDistEq {P : PFunctor.{uA, 0}} {roles : PFunctor.Lens P rolePoly}
    {protocol : FreeM P Unit} {draw draw' : QueryImpl (challengeSpec roles protocol) ProbComp}
    (hdraw : ∀ c, draw c =ᵈ draw' c) {a : P.A} {next : P.B a → FreeM P Unit}
    (pathPrefix : Cursor.Spine protocol (.liftBind a next)) (h : owner roles a = .receiver) :
    sampleAt roles draw pathPrefix h =ᵈ sampleAt roles draw' pathPrefix h := by
  unfold sampleAt
  exact (hdraw (spineChallenge roles pathPrefix h)).map
    (fun x => Eq.mp (congrArg (Move roles) (spineNode_position pathPrefix)) x)

/-- Round-by-round soundness depends only on the distribution of the challenge at each node. -/
theorem rbrSoundnessUsing_of_evalDistEq {P : PFunctor.{uA, 0}} {roles : PFunctor.Lens P rolePoly}
    {StmtIn : Type} {protocol : FreeM P Unit} {language : Set StmtIn}
    {accepts : StmtIn → Generic.Transcript roles protocol → Prop}
    {draw draw' : QueryImpl (challengeSpec roles protocol) ProbComp}
    {ε : ChallengeNode roles protocol → ℝ≥0∞} (hdraw : ∀ c, draw c =ᵈ draw' c)
    (h : rbrSoundnessUsing roles protocol language accepts draw ε) :
    rbrSoundnessUsing roles protocol language accepts draw' ε := by
  obtain ⟨F, hF⟩ := h
  refine ⟨F, fun stmt hstmt a next pathPrefix hrec history => ?_⟩
  rw [← prEvent_eq_of_evalDistEq (sampleAt_evalDistEq hdraw pathPrefix hrec)]
  exact hF stmt hstmt a next pathPrefix hrec history

/-- Round-by-round knowledge soundness of an oracle verifier depends only on the distribution of
the challenge at each node. -/
theorem OracleVerifier.rbrKnowledgeSoundnessUsing_of_evalDistEq {protocol : OracleProtocolSpec}
    {StmtIn StmtOut : Type} {In Out : OracleBundle} {WitIn WitOut : Type}
    {V : OracleVerifier protocol StmtIn StmtOut In Out}
    {inputRelation : Set ((StmtIn × In.Data) × WitIn)}
    {outputRelation : Set (OracleVerifier.Output StmtOut Out × WitOut)}
    {draw draw' : QueryImpl (challengeSpec oracleRoles protocol) ProbComp}
    {ε : ChallengeNode oracleRoles protocol → ℝ≥0∞} (hdraw : ∀ c, draw c =ᵈ draw' c)
    (h : V.rbrKnowledgeSoundnessUsing draw inputRelation outputRelation ε) :
    V.rbrKnowledgeSoundnessUsing draw' inputRelation outputRelation ε := by
  rw [OracleVerifier.rbrKnowledgeSoundnessUsing_iff] at h ⊢
  obtain ⟨F, hF⟩ := h
  refine ⟨F, fun stmt a next pathPrefix hrec history => ?_⟩
  rw [← prEvent_eq_of_evalDistEq (sampleAt_evalDistEq hdraw pathPrefix hrec)]
  exact hF stmt a next pathPrefix hrec history

namespace BCS.General

/-- The draw `challengeQueryImpl` of the `SampleableType` instances draws uniform challenges. -/
theorem challengeQueryImpl_isUniform {q : OracleProtocolSpec}
    [inst : ∀ c, SampleableType (challengeSpec oracleRoles q c)] :
    ChallengeDraw.IsUniform (challengeQueryImpl oracleRoles q) :=
  fun c => ⟨inst c, rfl⟩

end BCS.General

/-- Round-by-round knowledge soundness with the `SampleableType` instances holds at every draw of
uniform challenges. -/
theorem OracleVerifier.rbrKnowledgeSoundnessUsing_of_uniform {protocol : OracleProtocolSpec}
    [∀ c, SampleableType (challengeSpec oracleRoles protocol c)]
    {StmtIn StmtOut : Type} {In Out : OracleBundle} {WitIn WitOut : Type}
    {V : OracleVerifier protocol StmtIn StmtOut In Out}
    {inputRelation : Set ((StmtIn × In.Data) × WitIn)}
    {outputRelation : Set (OracleVerifier.Output StmtOut Out × WitOut)}
    {ε : ChallengeNode oracleRoles protocol → ℝ≥0∞}
    (h : V.rbrKnowledgeSoundness inputRelation outputRelation ε)
    {draw : BCS.General.ChallengeDraw protocol} (hdraw : draw.IsUniform) :
    V.rbrKnowledgeSoundnessUsing draw inputRelation outputRelation ε :=
  rbrKnowledgeSoundnessUsing_of_evalDistEq
    ((BCS.General.challengeQueryImpl_isUniform (q := protocol)).evalDistEq hdraw) h

namespace BCS.General

variable {X : Type} {I : OracleInterface X} {p : OracleProtocolSpec}

/-! ### Checkpoints and commitment relations -/

/-- What is fixed when the commit phase of `F` ends: the full commit transcript, with its oracle
messages, and the log of ambient queries. In the oracle model the log is empty. -/
abbrev InteractiveCommitment.Checkpoint {ι : Type} {ambient : OracleSpec.{0, 0} ι}
    (F : InteractiveCommitment ambient X I) : Type :=
  OracleTranscript F.commitProtocolSpec × QueryLog ambient

/-- A commitment relation on checkpoints of type `Checkpoint` and messages of type `X`. A
checkpoint may commit to no message or to several, and binding may fail in the run that produced
it. -/
structure CommitmentRelation (Checkpoint X : Type) where
  /-- The checkpoint `c` commits to the message `x`. -/
  commitsTo : Checkpoint → X → Prop
  /-- Binding failed in the run that produced the checkpoint. -/
  bindingBroken : Checkpoint → Prop

/-- A commitment relation is binding if a checkpoint at which binding did not fail commits to at
most one message. It does not say that the checkpoint commits to some message. -/
def CommitmentRelation.IsBinding {Checkpoint : Type} (R : CommitmentRelation Checkpoint X) :
    Prop :=
  ∀ c x x', ¬ R.bindingBroken c → R.commitsTo c x → R.commitsTo c x' → x = x'

namespace InteractiveCommitment

variable (F : InteractiveCommitment []ₒ X I)

/-- The checkpoint of the commit view `v` with the oracle messages `messages`, in the oracle model:
the full commit transcript that they determine and the empty query log. -/
def oracleCheckpoint (v : ViewTranscript F.commitProtocolSpec)
    (messages : (oracleMessageBundle F.commitProtocolSpec v.path).Data) : F.Checkpoint :=
  (ofViewMessages F.commitProtocolSpec v messages, [])

/-- The checkpoint of the view and the oracle messages of a commit transcript is the transcript. -/
theorem oracleCheckpoint_toView (tr : OracleTranscript F.commitProtocolSpec) :
    F.oracleCheckpoint (toView _ tr) (viewMessages _ tr) = (tr, []) :=
  congrArg (·, []) (ofViewMessages_toView _ tr)

variable {F}

/-- **Round-by-round binding** of the commit phase of `F` for the commitment relation `R`, with the
binding error `ε` at each challenge node. For every draw of
uniform challenges, the commit phase is round-by-round sound for the empty language, where the
verifier accepts a commit transcript `tr` if binding failed at the checkpoint `(tr, [])`.

Spelled out: there is a state function on partial commit transcripts that is false on the empty
transcript, that no prover move makes true, that is true on a full transcript at which binding
failed, and that a challenge at a challenge node `n` makes true with probability at most `ε n`. -/
def RbrBinding (R : CommitmentRelation F.Checkpoint X)
    (ε : ChallengeNode oracleRoles F.commitProtocolSpec → ℝ≥0∞) : Prop :=
  ∀ draw : ChallengeDraw F.commitProtocolSpec, draw.IsUniform →
    rbrSoundnessUsing oracleRoles F.commitProtocolSpec (∅ : Set Unit)
      (fun _ tr => R.bindingBroken (tr, [])) draw ε

/-- Round-by-round soundness of the commit phase at the draw of the `SampleableType` instances,
for the empty language and the failure of binding, is round-by-round binding. -/
theorem rbrBinding_of_rbrSoundness {R : CommitmentRelation F.Checkpoint X}
    {ε : ChallengeNode oracleRoles F.commitProtocolSpec → ℝ≥0∞}
    [∀ c, SampleableType (challengeSpec oracleRoles F.commitProtocolSpec c)]
    (h : rbrSoundness oracleRoles F.commitProtocolSpec (∅ : Set Unit)
      (fun _ tr => R.bindingBroken (tr, [])) ε) :
    RbrBinding R ε :=
  fun _ hdraw => rbrSoundnessUsing_of_evalDistEq
    ((challengeQueryImpl_isUniform (q := F.commitProtocolSpec)).evalDistEq hdraw) h

variable (F) in
/-- The promise relation of the opening of `F` for the claims `c`, after the commit view `v`. The
statement is the commit-phase oracle messages,
the input oracles of the opening verifier. A message `x` is a witness if the checkpoint commits to
`x` and `x` answers the claims, or if binding failed at the checkpoint. -/
def promiseRelation (R : CommitmentRelation F.Checkpoint X)
    (v : ViewTranscript F.commitProtocolSpec) (c : Claim I) :
    Set ((PUnit.{1} × (oracleMessageBundle F.commitProtocolSpec v.path).Data) × X) :=
  {z | (R.commitsTo (F.oracleCheckpoint v z.1.2) z.2 ∧ c.2 = I.batch.answer z.2 c.1) ∨
    R.bindingBroken (F.oracleCheckpoint v z.1.2)}

/-- **Round-by-round security** of an interactive commitment in the oracle model, for the
commitment relation `R`, with the binding error `bindingError` at each challenge node of the commit
phase and the opening error `openingError r c` at each challenge node of the opening protocol for
the commitment `r` and the claims `c`. -/
structure RbrSecure (R : CommitmentRelation F.Checkpoint X)
    (bindingError : ChallengeNode oracleRoles F.commitProtocolSpec → ℝ≥0∞)
    (openingError : (r : Path F.commitProtocolSpec) → (c : Claim I) →
      ChallengeNode oracleRoles (F.openProtocolSpec r c) → ℝ≥0∞) : Prop where
  /-- A checkpoint at which binding did not fail commits to at most one message. -/
  isBinding : R.IsBinding
  /-- Each challenge of the commit phase makes binding fail with small probability. -/
  binding : RbrBinding R bindingError
  /-- For every commit view and claims, and at every draw of uniform challenges, the opening
  verifier is round-by-round knowledge sound from the promise relation to the trivial relation. -/
  opening : ∀ (v : ViewTranscript F.commitProtocolSpec) (c : Claim I)
    (draw : ChallengeDraw (F.openProtocolSpec v.path c)), draw.IsUniform →
      (F.openVerifier v c).toOracleVerifier.rbrKnowledgeSoundnessUsing draw
        (F.promiseRelation R v c) (Set.univ : Set (_ × PUnit)) (openingError v.path c)

end InteractiveCommitment

/-! ### One entry for each committed oracle message of a plan -/

/-- A type of entries for every interactive commitment. -/
abbrev CommitEntry : Type 1 :=
  {X : Type} → {I : OracleInterface X} → InteractiveCommitment []ₒ X I → Type

/-- An entry of type `Entry F` if the choice commits with `F`, and nothing if it keeps the
message. -/
@[implicit_reducible]
def CommitChoice.ForCommit (Entry : CommitEntry) : CommitChoice []ₒ I → Type
  | .keep => PUnit
  | .commit F _ => Entry F

/-- One entry of type `Entry F` for each oracle message of the plan that is committed with `F`, in
every branch of the protocol. -/
@[implicit_reducible]
def CommitPlan.ForEachCommit (Entry : CommitEntry) :
    {p : OracleProtocolSpec} → CommitPlan []ₒ p → Type
  | .pure _, _ => PUnit
  | .liftBind (.message X) next, s => (x : X) → ForEachCommit Entry (p := next x) (s x)
  | .liftBind (.challenge _) next, s => ForEachCommit Entry (p := next ()) s
  | .liftBind (.oracle _ _) next, s =>
    s.1.ForCommit Entry × ForEachCommit Entry (p := next ()) s.2

/-- A commitment relation on the checkpoints of the commitment. -/
abbrev RelationEntry : CommitEntry :=
  fun {X} {_} (F : InteractiveCommitment []ₒ X _) => CommitmentRelation F.Checkpoint X

/-- A binding error at each challenge node of the commit phase. -/
abbrev BindingErrorEntry : CommitEntry :=
  fun {_} {_} F => ChallengeNode oracleRoles F.commitProtocolSpec → ℝ≥0∞

/-- An opening error at each challenge node of each opening protocol, indexed by the commitment and
the claims. -/
abbrev OpeningErrorEntry : CommitEntry :=
  fun {_} {I} F => (r : Path F.commitProtocolSpec) → (c : Claim I) →
    ChallengeNode oracleRoles (F.openProtocolSpec r c) → ℝ≥0∞

/-- A commitment relation for each committed oracle message of the plan. -/
abbrev CommitPlan.Relations (s : CommitPlan []ₒ p) : Type :=
  s.ForEachCommit RelationEntry

/-- A binding error at each challenge node of the commit phase of each committed oracle message. -/
abbrev CommitPlan.BindingErrors (s : CommitPlan []ₒ p) : Type :=
  s.ForEachCommit BindingErrorEntry

/-- An opening error at each challenge node of each opening protocol of each committed oracle
message, indexed by the commitment and the claims. -/
abbrev CommitPlan.OpeningErrors (s : CommitPlan []ₒ p) : Type :=
  s.ForEachCommit OpeningErrorEntry

/-! ### Security of every commitment of a plan -/

namespace CommitChoice

/-- The commitment of a committed message is binding and round-by-round binding. -/
def RbrBinding : (choice : CommitChoice []ₒ I) →
    choice.ForCommit RelationEntry →
    choice.ForCommit BindingErrorEntry → Prop
  | .keep, _, _ => True
  | .commit _ _, R, ε => R.IsBinding ∧ InteractiveCommitment.RbrBinding R ε

/-- The commitment of a committed message is round-by-round secure. -/
def RbrSecure : (choice : CommitChoice []ₒ I) →
    choice.ForCommit RelationEntry →
    choice.ForCommit BindingErrorEntry →
    choice.ForCommit OpeningErrorEntry → Prop
  | .keep, _, _, _ => True
  | .commit F _, R, εb, εo => F.RbrSecure R εb εo

/-- The checkpoint of a committed message commits to `x`. Nothing is asked of a kept message. -/
def Commits : (choice : CommitChoice []ₒ I) →
    choice.ForCommit RelationEntry →
    (view : choice.CommitmentView) → (choice.commitmentOracles view.toCommitment).Data →
    choice.CommittedMessage → Prop
  | .keep, _, _, _, _ => True
  | .commit F _, R, v, messages, x => R.commitsTo (F.oracleCheckpoint v messages) x

/-- Binding failed at the checkpoint of a committed message. It never fails for a kept message. -/
def Broken : (choice : CommitChoice []ₒ I) →
    choice.ForCommit RelationEntry →
    (view : choice.CommitmentView) → (choice.commitmentOracles view.toCommitment).Data → Prop
  | .keep, _, _, _ => False
  | .commit F _, R, v, messages => R.bindingBroken (F.oracleCheckpoint v messages)

/-- The promise relation for one committed message: `promiseRelation` of its commitment. It holds
for a kept message. -/
def Promise : (choice : CommitChoice []ₒ I) →
    choice.ForCommit RelationEntry →
    (view : choice.CommitmentView) → choice.Claim →
    (choice.commitmentOracles view.toCommitment).Data → choice.CommittedMessage → Prop
  | .keep, _, _, _, _, _ => True
  | .commit F _, R, v, c, messages, x => ((⟨⟩, messages), x) ∈ F.promiseRelation R v c

/-- If the promise relation for one message holds, then binding failed, or the checkpoint commits
to the message and the claims agree with it. -/
theorem Promise.broken_or_commits : {choice : CommitChoice []ₒ I} →
    {R : choice.ForCommit RelationEntry} →
    {view : choice.CommitmentView} → {c : choice.Claim} →
    {messages : (choice.commitmentOracles view.toCommitment).Data} →
    {x : choice.CommittedMessage} → choice.Promise R view c messages x →
      choice.Broken R view messages ∨ (choice.Commits R view messages x ∧ choice.ClaimAgrees c x)
  | .keep, _, _, _, _, _, _ => Or.inr ⟨trivial, trivial⟩
  | .commit _ _, _, _, _, _, _, h => h.elim (fun h => Or.inr h) Or.inl

end CommitChoice

namespace CommitPlan

/-- Every commitment of the plan is binding and round-by-round binding, with the given relations
and binding errors. -/
def RbrBinding : {p : OracleProtocolSpec} → (s : CommitPlan []ₒ p) → s.Relations →
    s.BindingErrors → Prop
  | .pure _, _, _, _ => True
  | .liftBind (.message X) next, s, R, ε => ∀ x : X, RbrBinding (p := next x) (s x) (R x) (ε x)
  | .liftBind (.challenge _) next, s, R, ε => RbrBinding (p := next ()) s R ε
  | .liftBind (.oracle _ _) next, s, R, ε =>
    s.1.RbrBinding R.1 ε.1 ∧ RbrBinding (p := next ()) s.2 R.2 ε.2

/-- Every commitment of the plan is round-by-round secure, with the given relations, binding
errors and opening errors. -/
def RbrSecure : {p : OracleProtocolSpec} → (s : CommitPlan []ₒ p) → s.Relations →
    s.BindingErrors → s.OpeningErrors → Prop
  | .pure _, _, _, _, _ => True
  | .liftBind (.message X) next, s, R, εb, εo =>
    ∀ x : X, RbrSecure (p := next x) (s x) (R x) (εb x) (εo x)
  | .liftBind (.challenge _) next, s, R, εb, εo => RbrSecure (p := next ()) s R εb εo
  | .liftBind (.oracle _ _) next, s, R, εb, εo =>
    s.1.RbrSecure R.1 εb.1 εo.1 ∧ RbrSecure (p := next ()) s.2 R.2 εb.2 εo.2

/-- Round-by-round security of every commitment gives round-by-round binding of every
commitment. -/
theorem RbrSecure.rbrBinding : {p : OracleProtocolSpec} → {s : CommitPlan []ₒ p} →
    {R : s.Relations} → {εb : s.BindingErrors} → {εo : s.OpeningErrors} →
    s.RbrSecure R εb εo → s.RbrBinding R εb
  | .pure _, _, _, _, _, _ => trivial
  | .liftBind (.message _) next, _, _, _, _, h => fun x => RbrSecure.rbrBinding (p := next x) (h x)
  | .liftBind (.challenge _) next, _, _, _, _, h => RbrSecure.rbrBinding (p := next ()) h
  | .liftBind (.oracle _ _) next, ⟨choice, _⟩, _, _, _, h => by
    refine ⟨?_, RbrSecure.rbrBinding (p := next ()) h.2⟩
    cases choice with
    | keep => exact trivial
    | commit F _ => exact ⟨h.1.isBinding, h.1.binding⟩

/-- Every checkpoint along the source path `r` commits to its message in `committed`. -/
def AllCommit : {p : OracleProtocolSpec} → (s : CommitPlan []ₒ p) → s.Relations → (r : Path p) →
    (views : CommitmentViews s r) → (commitmentOracles s r views.toCommitments).Data →
    CommittedMessages s r → Prop
  | .pure _, _, _, _, _, _, _ => True
  | .liftBind (.message _) next, s, R, ⟨x, r⟩, views, oracles, committed =>
    AllCommit (p := next x) (s x) (R x) r views oracles committed
  | .liftBind (.challenge _) next, s, R, ⟨_, r⟩, views, oracles, committed =>
    AllCommit (p := next ()) s R r views oracles committed
  | .liftBind (.oracle _ _) next, s, R, ⟨_, r⟩, views, oracles, committed =>
    s.1.Commits R.1 views.1 oracles.1 committed.1 ∧
      AllCommit (p := next ()) s.2 R.2 r views.2 oracles.2 committed.2

/-- Binding failed at the checkpoint of some committed message along the source path `r`. -/
def AnyBroken : {p : OracleProtocolSpec} → (s : CommitPlan []ₒ p) → s.Relations → (r : Path p) →
    (views : CommitmentViews s r) → (commitmentOracles s r views.toCommitments).Data → Prop
  | .pure _, _, _, _, _, _ => False
  | .liftBind (.message _) next, s, R, ⟨x, r⟩, views, oracles =>
    AnyBroken (p := next x) (s x) (R x) r views oracles
  | .liftBind (.challenge _) next, s, R, ⟨_, r⟩, views, oracles =>
    AnyBroken (p := next ()) s R r views oracles
  | .liftBind (.oracle _ _) next, s, R, ⟨_, r⟩, views, oracles =>
    s.1.Broken R.1 views.1 oracles.1 ∨ AnyBroken (p := next ()) s.2 R.2 r views.2 oracles.2

/-- The componentwise promise relation along the source path `r`: the promise relation of each
committed message, with its claims and its checkpoint. It implies the group promise relation
(`EachPromise.groupPromise`), and the sequential opening phase is sound for it. -/
def EachPromise : {p : OracleProtocolSpec} → (s : CommitPlan []ₒ p) → s.Relations →
    (r : Path p) → (views : CommitmentViews s r) → Claims s r →
    (commitmentOracles s r views.toCommitments).Data → CommittedMessages s r → Prop
  | .pure _, _, _, _, _, _, _, _ => True
  | .liftBind (.message _) next, s, R, ⟨x, r⟩, views, c, oracles, committed =>
    EachPromise (p := next x) (s x) (R x) r views c oracles committed
  | .liftBind (.challenge _) next, s, R, ⟨_, r⟩, views, c, oracles, committed =>
    EachPromise (p := next ()) s R r views c oracles committed
  | .liftBind (.oracle _ _) next, s, R, ⟨_, r⟩, views, c, oracles, committed =>
    s.1.Promise R.1 views.1 c.1 oracles.1 committed.1 ∧
      EachPromise (p := next ()) s.2 R.2 r views.2 c.2 oracles.2 committed.2

/-- **The group promise relation** along the source path `r`: binding failed at the checkpoint of
some committed message, or every checkpoint commits to its message in `committed` and every claim
agrees with its message. -/
def GroupPromise {p : OracleProtocolSpec} (s : CommitPlan []ₒ p) (R : s.Relations) (r : Path p)
    (views : CommitmentViews s r) (c : Claims s r)
    (oracles : (commitmentOracles s r views.toCommitments).Data)
    (committed : CommittedMessages s r) : Prop :=
  AnyBroken s R r views oracles ∨
    (AllCommit s R r views oracles committed ∧ ClaimsAgree s r c committed)

/-- The promise relation of each committed message implies the group promise relation: if binding
did not fail for any message, each promise gives that the checkpoint commits and the claims
agree. -/
theorem EachPromise.groupPromise : {p : OracleProtocolSpec} → {s : CommitPlan []ₒ p} →
    {R : s.Relations} → {r : Path p} → {views : CommitmentViews s r} → {c : Claims s r} →
    {oracles : (commitmentOracles s r views.toCommitments).Data} →
    {committed : CommittedMessages s r} → EachPromise s R r views c oracles committed →
      GroupPromise s R r views c oracles committed
  | .pure _, _, _, _, _, _, _, _, _ => Or.inr ⟨trivial, trivial⟩
  | .liftBind (.message _) next, _, _, ⟨x, _⟩, _, _, _, _, h =>
    EachPromise.groupPromise (p := next x) h
  | .liftBind (.challenge _) next, _, _, ⟨_, _⟩, _, _, _, _, h =>
    EachPromise.groupPromise (p := next ()) h
  | .liftBind (.oracle _ _) next, _, _, ⟨_, _⟩, _, _, _, _, h =>
    match CommitChoice.Promise.broken_or_commits h.1,
      EachPromise.groupPromise (p := next ()) h.2 with
    | .inl hb, _ => .inl (.inl hb)
    | .inr _, .inl hb => .inl (.inr hb)
    | .inr ⟨hc, ha⟩, .inr ⟨hcs, has⟩ => .inr ⟨⟨hc, hcs⟩, ⟨ha, has⟩⟩

end CommitPlan

/-- **Round-by-round soundness of an opening phase** for the commitment relations `R`, with the
opening error `ε r commitments c` at each challenge node of the opening protocol. For every source
path `r`, commit views and claims, and at every draw of uniform challenges, the verifier of the
opening phase is round-by-round knowledge sound from the group promise relation to the trivial
relation. A witness is the list of committed messages along `r`. -/
def OpeningPhase.RbrSound {s : CommitPlan []ₒ p} (phase : OpeningPhase s) (R : s.Relations)
    (ε : (r : Path p) → (commitments : Commitments s r) → (c : Claims s r) →
      ChallengeNode oracleRoles (phase.spec r commitments c) → ℝ≥0∞) : Prop :=
  ∀ (r : Path p) (views : CommitmentViews s r) (c : Claims s r)
    (draw : ChallengeDraw (phase.spec r views.toCommitments c)), draw.IsUniform →
    (phase.verifier r views c).toOracleVerifier.rbrKnowledgeSoundnessUsing draw
      {z | CommitPlan.GroupPromise s R r views c z.1.2 z.2} (Set.univ : Set (_ × PUnit))
      (ε r views.toCommitments c)

end BCS.General

end Interactive
