/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import ArkLib.Interactive.BCS.General.TransferTree

/-!
# Round-by-round knowledge soundness of the general BCS compiler

This file proves that the general BCS compiler keeps round-by-round knowledge soundness. Let the
source oracle verifier be round-by-round knowledge sound, let every committed oracle message use a
round-by-round secure commitment, and let the opening phase be round-by-round sound for the group
promise relation. Then the compiled verifier, in the oracle model and read as an oracle verifier,
is round-by-round knowledge sound for the same relations (`compile_rbrKnowledgeSoundness`).

The proof builds one round-by-round knowledge tree of the compiled protocol for each input
statement. `commitTree` (`TransferTree.lean`) builds it through the commit phases from the source
trees. After the commit phases comes the public message with the claims. Its tree
(`claimsTree`) extracts the committed messages with the opening extractor and the source witness
with the source tree of these messages, and continues with the opening tree.

## Main definitions

* `compiledRbrError s phase εV εB εOpen`: the error profile of the compiled protocol. It is `εV` at
  the challenges of the source protocol, the binding errors `εB` at the challenges of the commit
  phases, zero at the claims, and the opening errors `εOpen` at the challenges of the opening
  protocol.
* `replayOutcome`: the outcome of the replay of the source verifier on the claims.
* `claimsTree`: the compiled tree from the claims on.
* `compiledCert`: the round-by-round knowledge certificate of the compiled verifier for one input
  statement. It is computable from knowledge state functions of the source verifier and of the
  opening phase.

## Main statements

* `validAcceptance_assemble`: if the compiled verifier accepts an assembled transcript, the replay
  accepts and the opening verifier accepts.
* `validAcceptance_sourceTranscript`: if the replay accepts and the claims agree with the committed
  messages, the source verifier accepts the source transcript.
* `compile_rbrKnowledgeSoundness_of_rbrBinding`: the transfer theorem from round-by-round binding of
  every commitment.
* `compile_rbrKnowledgeSoundness`: the transfer theorem from round-by-round security of every
  commitment.

## Implementation notes

* **Where binding is used.** The source challenge bound uses that at most one list of committed
  messages commits while binding has not failed (`SourceTrees.prEvent_extractMove_le`). This is the
  only use of `CommitmentRelation.IsBinding`. The opening extractor returns a list that satisfies
  the group promise relation, so the list commits or binding failed.
* **Extractor.** The root map of `compiledCert` applies the root map of the source knowledge state
  function. The extraction map at the claims applies the root map of the opening knowledge state
  function, and maps the output witness through the source tree of the extracted messages. All maps
  are computable when the given knowledge state functions are.
* **Draws.** The hypotheses on the opening phase and on the commitments hold at every uniform draw,
  because the compiled protocol restricts its draw to each part. The source verifier is assumed
  round-by-round knowledge sound at one uniform draw, which is enough because bounds depend only
  on distributions.

## References

* [Ben-Sasson, E., Chiesa, A., and Spooner, N., *Interactive Oracle Proofs*][BCS16]
* [Chiesa, A., and Yogev, E., *Building Cryptographic Proofs from Hash Functions*][ChiesaYogev2024]
* [Bünz, B., Fenzi, G., Rothblum, R. D., and Wang, W., *TensorSwitch: Nearly Optimal
    Polynomial Commitments from Tensor Codes*][BFRW25], Section 4.

Parts of this file were produced with Claude (Anthropic).
-/

@[expose] public section

namespace Interactive.BCS.General

open Interaction PFunctor FreeM Interaction.TwoParty.Lens OracleComp OracleSpec
open scoped ENNReal

variable {p : OracleProtocolSpec} {S T WitIn WitOut : Type} {B : OracleBundle}

/-! ### The error profile -/

/-- **The error profile of the compiled protocol.** It is the source error `εV` at the challenges of
the source protocol, the binding error `εB` of each committed oracle message at the challenges of
its commit phase, and the opening error `εOpen r commitments c` at the challenges of the opening
protocol for the claims `c`. The claims are a prover message, so they have no error. -/
def compiledRbrError (s : CommitPlan []ₒ p) (phase : OpeningPhase s)
    (εV : ChallengeNode oracleRoles p → ℝ≥0∞) (εB : s.BindingErrors)
    (εOpen : (r : Path p) → (commitments : Commitments s r) → (c : Claims s r) →
      ChallengeNode oracleRoles (phase.spec r commitments c) → ℝ≥0∞) :
    ChallengeNode oracleRoles (protocolWith s phase) → ℝ≥0∞ :=
  commitPhaseError s (claimsThenOpening s phase) εV εB fun r cms => nodeCons 0 (εOpen r cms)

/-! ### Decisions on assembled transcripts -/

variable (s : CommitPlan []ₒ p) (phase : OpeningPhase s) (V : OracleVerifier p S T B .empty)

/-- The outcome of the replay of `V` on the claims `c`, with the input oracle data `stmt.2` and the
commitment oracles of the commit transcripts `trs`. -/
def replayOutcome (stmt : S × B.Data) (v : ViewTranscript p) (trs : CommitTranscripts s v.path)
    (c : Claims s v.path) : Option T :=
  (simulateQ ((B.sum (commitmentOracles s v.path trs.toViews.toCommitments)).answer
      (stmt.2, trs.oracles))
    (checkedReplay s V stmt.1 v trs.toViews.toCommitments c).run : Id (Option T))

variable {s phase V}

/-- **Decoding an accepted compiled transcript.** If the compiled verifier accepts the transcript
with the source view `v`, the commit transcripts `trs`, the claims `c` and the opening transcript
`tail`, with an output in `L`, then the replay accepts with an output in `L` and the opening
verifier accepts `tail`. -/
theorem validAcceptance_assemble {stmt : S × B.Data} {v : ViewTranscript p}
    {trs : CommitTranscripts s v.path} {c : Claims s v.path}
    {tail : OracleTranscript (phase.spec v.path trs.toViews.toCommitments c)}
    {L : Set (OracleVerifier.Output T .empty)}
    (h : (verifier s phase V).toOracleVerifier.validAcceptance stmt
      (assemble s (claimsThenOpening s phase) v trs ⟨c, tail⟩) L) :
    (∃ t, replayOutcome s V stmt v trs c = some t ∧ (t, ()) ∈ L) ∧
      ∃ u, (phase.verifier v.path trs.toViews c).toOracleVerifier.verifyWith ⟨⟩ (toView _ tail)
        (trs.oracles, viewMessages _ tail) = some u := by
  obtain ⟨out, hout, hL⟩ := (OracleVerifier.validAcceptance_iff_verifyWith _ _ _ _).mp h
  have hdec : ((verifier s phase V).verifyWith stmt.1
      (toView (protocolWith s phase) (assemble s (claimsThenOpening s phase) v trs ⟨c, tail⟩))
      (stmt.2, viewMessages (protocolWith s phase)
        (assemble s (claimsThenOpening s phase) v trs ⟨c, tail⟩))).run =
      match replayOutcome s V stmt v trs c with
      | none => pure none
      | some t => Option.map (fun _ => t) <$>
        ((phase.verifier v.path trs.toViews c).verifyWith ⟨⟩ (toView _ tail)
          (trs.oracles, viewMessages _ tail)).run :=
    (verifier_verifyWith_eq_decideRun s phase V stmt.1 stmt.2 _).trans
      (congrArg (decideRun s phase V stmt.1 stmt.2)
        (parseRun_assemble s (claimsThenOpening s phase) v trs ⟨c, tail⟩))
  have hrun := (congrArg (fun x => (simulateQ QueryImpl.empty x : Id (Option T))) hdec).symm.trans
    ((AmbientOracleVerifier.toOracleVerifier_verifyWith _ _ _ _).symm.trans hout)
  cases hr : replayOutcome s V stmt v trs c with
  | none =>
    rw [hr] at hrun
    exact absurd hrun (by simp)
  | some t =>
    rw [hr] at hrun
    dsimp only at hrun
    rw [simulateQ_map, ← AmbientOracleVerifier.toOracleVerifier_verifyWith] at hrun
    obtain ⟨u, hu, rfl⟩ := Option.map_eq_some_iff.mp hrun
    exact ⟨⟨_, rfl, hL⟩, u, hu⟩

/-- **The source verifier accepts.** If the replay accepts with output `t`, the claims agree with
the committed messages, and `(t, ())` lies in `L`, then the source verifier accepts the source
transcript with an output in `L`. This is the replay lemma `verifyWith_eq_of_checkedReplay_eq_some`
read on transcripts. -/
theorem validAcceptance_sourceTranscript {stmt : S × B.Data} {v : ViewTranscript p}
    {trs : CommitTranscripts s v.path} {c : Claims s v.path}
    {committed : CommittedMessages s v.path} {t : T} {L : Set (OracleVerifier.Output T .empty)}
    (hr : replayOutcome s V stmt v trs c = some t) (hagree : ClaimsAgree s v.path c committed)
    (hL : (t, ()) ∈ L) :
    V.validAcceptance stmt (sourceTranscript s v trs committed) L := by
  rw [OracleVerifier.validAcceptance_iff_verifyWith]
  refine ⟨t, ?_, hL⟩
  exact (congrArg (fun x : ViewWithMessages p => V.verifyWith stmt.1 x.view (stmt.2, x.messages))
    (viewWithMessages_sourceTranscript s v trs committed)).trans
    (verifyWith_eq_of_checkedReplay_eq_some s V stmt.1 v trs.toViews.toCommitments c stmt.2
      trs.oracles committed hr hagree)

/-! ### The tree from the claims on -/

variable (s phase V)

/-- The validity of an output witness `w` of the source verifier at a full source transcript. -/
abbrev sourceValid (relOut : Set (OracleVerifier.Output T .empty × WitOut)) (stmt : S × B.Data)
    (tr : OracleTranscript p) (w : WitOut) : Prop :=
  V.validAcceptance stmt tr {t | (t, w) ∈ relOut}

/-- The knowledge state functions of the opening phase, one for each source path, commit views,
claims and uniform draw. -/
abbrev OpeningKnowledge (R : s.Relations) : Type 1 :=
  (r : Path p) → (views : CommitmentViews s r) → (c : Claims s r) →
    (draw : ChallengeDraw (phase.spec r views.toCommitments c)) → draw.IsUniform →
    (phase.verifier r views c).toOracleVerifier.KnowledgeStateFunction
      {z | CommitPlan.GroupPromise s R r views c z.1.2 z.2} (Set.univ : Set (_ × PUnit))

variable {s phase V}

/-- **The compiled tree from the claims on.** At the claims `c`, a witness is an output witness of
the source verifier together with a root witness of the opening knowledge state function. Its
state asks that the replay accepts with a valid output and that the opening state is true. The
extraction runs the opening root map to get the committed messages, and maps the output witness
through the source tree of these messages. After the claims comes the opening tree, paired with
the output witness. -/
def claimsTree {relOut : Set (OracleVerifier.Output T .empty × WitOut)} {stmt : S × B.Data}
    {R : s.Relations} (Fo : OpeningKnowledge s phase R)
    {εOpen : (r : Path p) → (commitments : Commitments s r) → (c : Claims s r) →
      ChallengeNode oracleRoles (phase.spec r commitments c) → ℝ≥0∞}
    (hFo : ∀ r views c draw hdraw,
      (Fo r views c draw hdraw).LocallyBounded draw (εOpen r views.toCommitments c))
    {dq : ChallengeDraw p} {εq : ChallengeNode oracleRoles p → ℝ≥0∞}
    (T₀ : SourceTrees (sourceValid V relOut stmt) p dq εq) (π₀ : T₀.Committed)
    (hπ₀ : T₀.commits π₀) (hlift : ∀ tr, T₀.lift π₀ tr = tr)
    (v : ViewTranscript p) (trs : CommitTranscripts s v.path)
    {dl : ChallengeDraw (.pure ())} {εl : ChallengeNode oracleRoles (.pure ()) → ℝ≥0∞}
    (L : SourceTrees (sourceValid V relOut stmt) (.pure ()) dl εl)
    (link : LeafLink (sourceValid V relOut stmt) T₀ L s R v trs)
    (draw : ChallengeDraw (claimsThenOpening s phase v.path trs.toViews.toCommitments))
    (hdraw : draw.IsUniform) :
    RBRKnowledgeTree oracleRoles (claimsThenOpening s phase v.path trs.toViews.toCommitments)
      L.Witness L.state (fun _ => WitOut)
      (fun tr w => (verifier s phase V).toOracleVerifier.validAcceptance stmt
        (assemble s (claimsThenOpening s phase) v trs tr) {t | (t, w) ∈ relOut})
      draw (nodeCons 0 (εOpen v.path trs.toViews.toCommitments)) :=
  let Q (c : Claims s v.path) (w : WitOut) : Prop :=
    ∃ t, replayOutcome s V stmt v trs c = some t ∧ ((t, ()), w) ∈ relOut
  let F (c : Claims s v.path) := Fo v.path trs.toViews c (draw.child c) (hdraw.child c)
  .proverMove rfl (fun c => WitOut × (F c).Witness (⟨⟩, trs.oracles) (.root _) ())
    (fun c z => Q c z.1 ∧ (F c).toFun (⟨⟩, trs.oracles) (.root _) () z.2)
    (fun c z => match (F c).extractRoot (⟨⟩, trs.oracles) z.2 with
      | none => none
      | some committed =>
        some ⟨link.index π₀ committed, (L.tree (link.index π₀ committed)).leafExtract z.1⟩)
    (fun c z hz => by
      obtain ⟨committed, hext, hpromise⟩ := (F c).emptyTranscript _ _ hz.2
      simp only [hext]
      rcases (hpromise : CommitPlan.GroupPromise _ _ _ _ _ _ _) with hbroken | ⟨hall, hagree⟩
      · exact Or.inl (link.broken_of (.inr hbroken))
      · refine Or.inr ⟨link.commits_index π₀ committed hπ₀ hall, ?_⟩
        apply RBRKnowledgeTree.leafValid
        obtain ⟨t, hr, hrel⟩ := hz.1
        change V.validAcceptance stmt (L.lift (link.index π₀ committed) ⟨⟩) _
        rw [link.lift_index, hlift]
        exact validAcceptance_sourceTranscript hr hagree hrel)
    fun c => RBRKnowledgeTree.pairWith (Q c) (fun _ => ⟨⟩)
      (fun tail w hw => by
        obtain ⟨hreplay, u, hu⟩ := validAcceptance_assemble hw
        exact ⟨hreplay, (OracleVerifier.validAcceptance_iff_verifyWith _ _ _ _).mpr
          ⟨u, hu, trivial⟩⟩)
      ((F c).toKnowledgeTree (⟨⟩, trs.oracles) (hFo _ _ _ _ _ _))

/-! ### The certificate and the transfer theorem -/

/-- The source trees at the root of the source protocol: one list, with no committed message yet,
and the tree of the source knowledge state function `FV`. -/
def rootSourceTrees {relIn : Set ((S × B.Data) × WitIn)}
    {relOut : Set (OracleVerifier.Output T .empty × WitOut)}
    (FV : V.KnowledgeStateFunction relIn relOut) {dV : ChallengeDraw p}
    {εV : ChallengeNode oracleRoles p → ℝ≥0∞} (hFV : FV.LocallyBounded dV εV)
    (stmt : S × B.Data) : SourceTrees (sourceValid V relOut stmt) p dV εV where
  Committed := PUnit
  commits _ := True
  broken := False
  unique _ _ _ _ _ := rfl
  Wit _ := FV.Witness stmt (.root p) ()
  good _ := FV.toFun stmt (.root p) ()
  lift _ tr := tr
  tree _ := FV.toKnowledgeTree stmt (hFV stmt)

/-- **The round-by-round knowledge certificate of the compiled verifier** for the input statement
`stmt`, from a locally bounded knowledge state function `FV` of the source verifier, the knowledge
state functions `Fo` of the opening phase, and round-by-round binding of every commitment. It is
computable when `FV` and `Fo` are. -/
def compiledCert {relIn : Set ((S × B.Data) × WitIn)}
    {relOut : Set (OracleVerifier.Output T .empty × WitOut)}
    (FV : V.KnowledgeStateFunction relIn relOut) {dV : ChallengeDraw p}
    {εV : ChallengeNode oracleRoles p → ℝ≥0∞} (hFV : FV.LocallyBounded dV εV)
    (hdV : dV.IsUniform) {R : s.Relations} {εB : s.BindingErrors} (hbind : s.RbrBinding R εB)
    (Fo : OpeningKnowledge s phase R)
    {εOpen : (r : Path p) → (commitments : Commitments s r) → (c : Claims s r) →
      ChallengeNode oracleRoles (phase.spec r commitments c) → ℝ≥0∞}
    (hFo : ∀ r views c draw hdraw,
      (Fo r views c draw hdraw).LocallyBounded draw (εOpen r views.toCommitments c))
    (stmt : S × B.Data) (draw : ChallengeDraw (protocolWith s phase)) (hdraw : draw.IsUniform) :
    RBRKnowledgeCert oracleRoles (protocolWith s phase) WitIn (fun w => (stmt, w) ∈ relIn)
      (fun _ => WitOut)
      (fun tr w => (verifier s phase V).toOracleVerifier.validAcceptance stmt tr
        {t | (t, w) ∈ relOut})
      draw (compiledRbrError s phase εV εB εOpen) where
  WitRoot := (rootSourceTrees FV hFV stmt).Witness
  goodRoot := (rootSourceTrees FV hFV stmt).state
  extractRoot w := w.bind fun z => FV.extractRoot stmt z.2
  extractRoot_valid
    | none, h => h.elim
    | some ⟨_, w⟩, h => FV.emptyTranscript stmt w (h.resolve_left id).2
  tree := commitTree s (claimsThenOpening s phase) R εB hbind
    (fun r cms => nodeCons 0 (εOpen r cms)) _ (rootSourceTrees FV hFV stmt) hdV
    (fun v trs _ _ L link => claimsTree Fo hFo (rootSourceTrees FV hFV stmt) ⟨⟩ trivial
      (fun _ => rfl) v trs L link)
    draw hdraw

/-- **Round-by-round knowledge soundness of the general BCS compiler, from round-by-round
binding.** Suppose that the source verifier `V` is round-by-round knowledge sound from `relIn` to
`relOut` with the error `εV` at a uniform draw, that every commitment of the plan is binding and
round-by-round binding with the errors `εB`, and that the opening phase is round-by-round sound
with the errors `εOpen`. Then the compiled verifier is round-by-round knowledge sound from `relIn`
to `relOut` at every uniform draw, with the error profile `compiledRbrError s phase εV εB εOpen`. -/
theorem compile_rbrKnowledgeSoundness_of_rbrBinding {relIn : Set ((S × B.Data) × WitIn)}
    {relOut : Set (OracleVerifier.Output T .empty × WitOut)}
    {εV : ChallengeNode oracleRoles p → ℝ≥0∞} {dV : ChallengeDraw p} (hdV : dV.IsUniform)
    (hV : V.rbrKnowledgeSoundnessUsing dV relIn relOut εV)
    {R : s.Relations} {εB : s.BindingErrors} (hbind : s.RbrBinding R εB)
    {εOpen : (r : Path p) → (commitments : Commitments s r) → (c : Claims s r) →
      ChallengeNode oracleRoles (phase.spec r commitments c) → ℝ≥0∞}
    (hopen : phase.RbrSound R εOpen)
    {draw : ChallengeDraw (protocolWith s phase)} (hdraw : draw.IsUniform) :
    (verifier s phase V).toOracleVerifier.rbrKnowledgeSoundnessUsing draw relIn relOut
      (compiledRbrError s phase εV εB εOpen) := by
  obtain ⟨FV, hFV⟩ :=
    (OracleVerifier.rbrKnowledgeSoundnessUsing_iff_exists_locallyBounded _ _ _ _ _).mp hV
  have hFo := fun r views c d hd =>
    (OracleVerifier.rbrKnowledgeSoundnessUsing_iff_exists_locallyBounded _ _ _ _ _).mp
      (hopen r views c d hd)
  exact RBRKnowledgeCert.oracleVerifier_rbrKnowledgeSoundnessUsing _ _ _ _ _ fun stmt =>
    compiledCert FV hFV hdV hbind (fun r views c d hd => Classical.choose (hFo r views c d hd))
      (fun r views c d hd => Classical.choose_spec (hFo r views c d hd)) stmt draw hdraw

/-- **Round-by-round knowledge soundness of the general BCS compiler.** Suppose that the source
verifier `V` is round-by-round knowledge sound from `relIn` to `relOut` with the error `εV` at a
uniform draw, that every commitment of the plan is round-by-round secure for the relations `R`
with the binding errors `εB`, and that the opening phase is round-by-round sound for the group
promise relation of `R` with the errors `εOpen`. Then the compiled verifier, with the empty ambient
oracle and read as an oracle verifier, is round-by-round knowledge sound from `relIn` to `relOut`
at every uniform draw. Its error is `εV` at the source challenges, `εB` at the challenges of the
commit phases and `εOpen` at the challenges of the opening phase
(`compiledRbrError s phase εV εB εOpen`). -/
theorem compile_rbrKnowledgeSoundness {relIn : Set ((S × B.Data) × WitIn)}
    {relOut : Set (OracleVerifier.Output T .empty × WitOut)}
    {εV : ChallengeNode oracleRoles p → ℝ≥0∞} {dV : ChallengeDraw p} (hdV : dV.IsUniform)
    (hV : V.rbrKnowledgeSoundnessUsing dV relIn relOut εV)
    {R : s.Relations} {εB : s.BindingErrors} {εO : s.OpeningErrors}
    (hsecure : s.RbrSecure R εB εO)
    {εOpen : (r : Path p) → (commitments : Commitments s r) → (c : Claims s r) →
      ChallengeNode oracleRoles (phase.spec r commitments c) → ℝ≥0∞}
    (hopen : phase.RbrSound R εOpen)
    {draw : ChallengeDraw (protocolWith s phase)} (hdraw : draw.IsUniform) :
    (verifier s phase V).toOracleVerifier.rbrKnowledgeSoundnessUsing draw relIn relOut
      (compiledRbrError s phase εV εB εOpen) :=
  compile_rbrKnowledgeSoundness_of_rbrBinding hdV hV hsecure.rbrBinding hopen hdraw

/-- The transfer theorem with the challenge draws of `SampleableType` instances, for the source
verifier and for the compiled verifier. -/
theorem compile_rbrKnowledgeSoundness_of_sampleable
    [∀ c, SampleableType (challengeSpec oracleRoles p c)]
    [∀ c, SampleableType (challengeSpec oracleRoles (protocolWith s phase) c)]
    {relIn : Set ((S × B.Data) × WitIn)}
    {relOut : Set (OracleVerifier.Output T .empty × WitOut)}
    {εV : ChallengeNode oracleRoles p → ℝ≥0∞} (hV : V.rbrKnowledgeSoundness relIn relOut εV)
    {R : s.Relations} {εB : s.BindingErrors} {εO : s.OpeningErrors}
    (hsecure : s.RbrSecure R εB εO)
    {εOpen : (r : Path p) → (commitments : Commitments s r) → (c : Claims s r) →
      ChallengeNode oracleRoles (phase.spec r commitments c) → ℝ≥0∞}
    (hopen : phase.RbrSound R εOpen) :
    (verifier s phase V).toOracleVerifier.rbrKnowledgeSoundness relIn relOut
      (compiledRbrError s phase εV εB εOpen) :=
  compile_rbrKnowledgeSoundness (challengeQueryImpl_isUniform (q := p)) hV hsecure hopen
    (challengeQueryImpl_isUniform (q := protocolWith s phase))

end Interactive.BCS.General
