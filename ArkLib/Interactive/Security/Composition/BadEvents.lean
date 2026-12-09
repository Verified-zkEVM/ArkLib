/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import ArkLib.Interactive.Security.RoundByRound.BadEvents
public import ArkLib.Interactive.Security.Implications.RoundByRound
public import ArkLib.Interactive.Security.Composition.RoundByRoundKnowledge
public import ArkLib.Interactive.StageChain.Composed
public import ArkLib.Interactive.Oracle.Routing

/-!
# Bad events along composed protocols and stage chains

`ArkLib.Interactive.Security.RoundByRound.BadEvents` states round-by-round soundness through one
bad event per challenge of a protocol (`BadEventTree`). This module builds bad-event trees for
composed protocols from the trees of their parts, so that a protocol written as a `StageChain`
states its bad events stage by stage.

* `BadEventTree.append E₁ E₂` is the tree of `p₁.append p₂`: the events of `E₁` along `p₁`, then,
  after a full transcript `tr₁` of `p₁`, the events of `E₂ tr₁` along `p₂ tr₁.path`. The events
  after the boundary may read the whole transcript `tr₁`.
* `BadEventTree.ofFinThen` is the tree of `StageChain.Composed.ofFinThen n st tail`: one tree
  per uniform stage and one for `tail`. A state of type `State i` is threaded along the boundaries:
  the tree of stage `i` reads the state at boundary `i`, and `step i` computes the state at
  boundary `i + 1` from it and the stage's transcript. For a chain of verifiers, the state is
  usually the boundary statement and oracle data, and `step` is the stage's output.

The bounds compose with the errors combined by `combineDraw`. A bound after a boundary may assume
that no event before it occurred (`bounded_append`), and a chain of bounds may thread a predicate
that holds while no event has occurred (`bounded_ofFinThen`). An accepting transcript of a composed
verifier splits into accepting transcripts of its parts
(`OracleVerifier.validAcceptance_append_transcript`). The terminal obligation of a chain of uniform
stages reduces to two facts (`occurs_ofFinThen_of_validAcceptance`): each accepting stage outputs
the state that `step` computes, and every accepting transcript of the tail makes an event of the
tail's tree occur.

## Main definitions

* `BadEventTree.append`: the bad events of an appended protocol.
* `BadEventTree.ofFinThen`: the bad events of `n` uniform stages followed by a chain.
* `StageChain.Composed.ofFinThenError`: the per-challenge errors of `n` uniform stages followed by
  a chain, combined with `combineDraw`.

## Main statements

* `BadEventTree.occurs_append`, `BadEventTree.bounded_append`: occurrence and bounds of an
  appended tree.
* `sum_challengeNodesOn_combineDraw`: the errors along a path of an appended protocol are the
  errors along its two parts.
* `OracleVerifier.validAcceptance_append_transcript`: an appended verifier accepts a joined
  transcript only if the first verifier accepts the first part and the second verifier accepts the
  second part from the first verifier's output.
* `BadEventTree.bounded_cons`, `BadEventTree.occurs_cons_of_validAcceptance`: the bounds and the
  terminal obligation of the tree of a chain that starts with a stage.
* `BadEventTree.bounded_ofFinThen`, `BadEventTree.occurs_ofFinThen_of_validAcceptance`,
  `StageChain.Composed.iSup_sum_ofFinThenError_le`: the bounds, the terminal obligation and the
  total error of the tree of a chain of uniform stages.
-/

@[expose] public section

namespace Interactive

open Interaction
open PFunctor FreeM Interaction.TwoParty.Lens OracleComp
open scoped ENNReal

universe uA

/- Relating a transcript's path to the paths of its two parts needs `projectPathAlong` to unfold at
the transparency that elaboration uses for assigned metavariables. -/
attribute [local implicit_reducible] projectPathAlong projectPathAlongLocalMap
  Displayed.LocalMap.toHom Displayed.LocalMap.toHomFun

/-! ### Appended protocols -/

namespace BadEventTree

variable {P : PFunctor.{uA, 0}} {roles : PFunctor.Lens P rolePoly0}

/-- **The bad events of an appended protocol.** Along `p₁` the events of `E₁`. After a full
transcript `tr₁` of `p₁`, the events of `E₂ tr₁` along the continuation `p₂ tr₁.path`. The events of
the continuation may read every move of `tr₁`. -/
def append : {p₁ : FreeM P Unit} → {p₂ : Path p₁ → FreeM P Unit} →
    BadEventTree roles p₁ →
    ((tr₁ : Generic.Transcript roles p₁) → BadEventTree roles (p₂ tr₁.path)) →
    BadEventTree roles (p₁.append p₂)
  | _, _, .done, E₂ => E₂ ⟨⟩
  | _, _, .proverMove hsender k, E₂ =>
      .proverMove hsender fun x => (k x).append fun tr₁ => E₂ ⟨x, tr₁⟩
  | _, _, .challenge hrec bad k, E₂ =>
      .challenge hrec bad fun ch => (k ch).append fun tr₁ => E₂ ⟨ch, tr₁⟩

/-- A bad event occurs on a joined transcript of an appended tree exactly when one occurs on the
first part or, in the continuation's tree, on the second part. -/
theorem occurs_append : {p₁ : FreeM P Unit} → {p₂ : Path p₁ → FreeM P Unit} →
    (E₁ : BadEventTree roles p₁) →
    (E₂ : (tr₁ : Generic.Transcript roles p₁) → BadEventTree roles (p₂ tr₁.path)) →
    (tr₁ : Generic.Transcript roles p₁) → (tr₂ : Generic.Transcript roles (p₂ tr₁.path)) →
    ((E₁.append E₂).Occurs (Generic.Transcript.append p₁ p₂ tr₁ tr₂) ↔
      E₁.Occurs tr₁ ∨ (E₂ tr₁).Occurs tr₂)
  | _, _, .done, _, ⟨⟩, _ => ⟨Or.inr, fun h => h.resolve_left id⟩
  | .liftBind _ _, p₂, .proverMove _ k, E₂, ⟨x, tr₁⟩, tr₂ =>
      occurs_append (p₂ := fun path => p₂ ⟨_, path⟩) (k x) (fun tr₁ => E₂ ⟨x, tr₁⟩) tr₁ tr₂
  | .liftBind _ _, p₂, .challenge _ _ k, E₂, ⟨ch, tr₁⟩, tr₂ =>
      (or_congr_right (occurs_append (p₂ := fun path => p₂ ⟨_, path⟩) (k ch)
        (fun tr₁ => E₂ ⟨ch, tr₁⟩) tr₁ tr₂)).trans or_assoc.symm

/-- **Bounds of an appended tree.** If the events of `E₁` are bounded by `ε₁` under `draw₁`, and
after every transcript `tr₁` of `p₁` on which no event of `E₁` occurred the events of `E₂ tr₁` are
bounded by `ε₂ tr₁.path` under `draw₂ tr₁.path`, then the appended tree is bounded by the combined
errors under the combined draws. -/
theorem bounded_append : {p₁ : FreeM P Unit} → {p₂ : Path p₁ → FreeM P Unit} →
    (E₁ : BadEventTree roles p₁) →
    (E₂ : (tr₁ : Generic.Transcript roles p₁) → BadEventTree roles (p₂ tr₁.path)) →
    (draw₁ : QueryImpl (challengeSpec roles p₁) ProbComp) →
    (draw₂ : (path : Path p₁) → QueryImpl (challengeSpec roles (p₂ path)) ProbComp) →
    (ε₁ : ChallengeNode roles p₁ → ℝ≥0∞) →
    (ε₂ : (path : Path p₁) → ChallengeNode roles (p₂ path) → ℝ≥0∞) →
    E₁.Bounded draw₁ ε₁ →
    (∀ tr₁, ¬ E₁.Occurs tr₁ → (E₂ tr₁).Bounded (draw₂ tr₁.path) (ε₂ tr₁.path)) →
    (E₁.append E₂).Bounded
      ⟨combineDraw roles p₁ p₂ (fun c => draw₁ c) fun path c => draw₂ path c⟩
      (combineDraw (m := fun _ => ℝ≥0∞) roles p₁ p₂ ε₁ ε₂)
  | _, _, .done, _, _, _, _, _, _, h₂ => h₂ ⟨⟩ id
  | _, _, .proverMove _ k, E₂, draw₁, draw₂, ε₁, ε₂, h₁, h₂ => fun x =>
      bounded_append (k x) (fun tr₁ => E₂ ⟨x, tr₁⟩) (drawChild roles draw₁ x)
        (fun path => draw₂ ⟨_, path⟩) (errChild roles ε₁ x) (fun path => ε₂ ⟨_, path⟩) (h₁ x)
        fun tr₁ hocc => h₂ ⟨x, tr₁⟩ hocc
  | _, _, .challenge _ _ k, E₂, draw₁, draw₂, ε₁, ε₂, h₁, h₂ =>
      ⟨h₁.1, fun ch hch =>
        bounded_append (k ch) (fun tr₁ => E₂ ⟨ch, tr₁⟩) (drawChild roles draw₁ ch)
          (fun path => draw₂ ⟨_, path⟩) (errChild roles ε₁ ch) (fun path => ε₂ ⟨_, path⟩)
          (h₁.2 ch hch) fun tr₁ hocc => h₂ ⟨ch, tr₁⟩ (Or.rec hch hocc)⟩

end BadEventTree

section Errors

variable {P : PFunctor.{uA, 0}} {roles : PFunctor.Lens P rolePoly0}

/-- **Errors along an appended protocol.** The errors that `combineDraw` combines, summed along a
path of `p₁.append p₂`, are the errors of `ε₁` along the first part of the path (`Path.split`) plus
the errors of `ε₂` along the second part. -/
theorem sum_challengeNodesOn_combineDraw :
    (p₁ : FreeM P Unit) → (p₂ : Path p₁ → FreeM P Unit) →
    (ε₁ : ChallengeNode roles p₁ → ℝ≥0∞) →
    (ε₂ : (path : Path p₁) → ChallengeNode roles (p₂ path) → ℝ≥0∞) →
    (path : Path (p₁.append p₂)) →
    ∑ c ∈ challengeNodesOn roles (p₁.append p₂) path,
        combineDraw (m := fun _ => ℝ≥0∞) roles p₁ p₂ ε₁ ε₂ c =
      ∑ c ∈ challengeNodesOn roles p₁ (Path.split p₁ p₂ path).1, ε₁ c +
        ∑ c ∈ challengeNodesOn roles (p₂ (Path.split p₁ p₂ path).1)
          (Path.split p₁ p₂ path).2, ε₂ _ c
  | .pure _, _, _, _, _ => (zero_add _).symm
  | .liftBind a next, p₂, ε₁, ε₂, ⟨b, path⟩ => by
    have ih := sum_challengeNodesOn_combineDraw (next b) (fun path' => p₂ ⟨b, path'⟩)
      (fun c => ε₁ ⟨.inr ⟨b, c.val⟩, c.property⟩) (fun path' => ε₂ ⟨b, path'⟩) path
    dsimp only [Path.split]
    rcases h : owner roles a
    · rw [sum_challengeNodesOn_sender (next := next) h, ← ih]
      exact sum_challengeNodesOn_sender (next := fun b => (next b).append fun path' =>
        p₂ ⟨b, path'⟩) h _ b path
    · rw [sum_challengeNodesOn_receiver (next := next) h, add_assoc, ← ih]
      exact sum_challengeNodesOn_receiver (next := fun b => (next b).append fun path' =>
        p₂ ⟨b, path'⟩) h _ b path

end Errors

/-! ### Acceptance of an appended verifier on a joined transcript -/

namespace OracleVerifier

variable {protocol₁ : OracleProtocol} {protocol₂ : Path protocol₁ → OracleProtocol}
  {StmtIn StmtMid StmtOut : Type} {inputOracles middle outputOracles : OracleBundle}

/-- **Acceptance splits along a joined transcript.** Suppose the appended verifier
`V₁.append V₂ compatible` accepts the joined transcript of `tr₁` and `tr₂` from the input `x`, with
an output in `outputLanguage`. Then `V₁` accepts `tr₁` from `x` with some statement `mid`, and
`V₂ tr₁.path` accepts `tr₂` from `mid` and the output oracle data of `V₁` on `tr₁`, with an output
in `outputLanguage`. Unlike `validAcceptance_append`, from which it follows, the conclusion reads
the two transcripts directly, without the routing maps: `prefixRoute_viewMessages` and
`suffixRoute_viewMessages` evaluate those maps on a joined transcript. -/
theorem validAcceptance_append_transcript
    (V₁ : OracleVerifier protocol₁ StmtIn StmtMid inputOracles middle)
    (V₂ : (path : Path protocol₁) → OracleVerifier (protocol₂ path) StmtMid StmtOut middle
      outputOracles)
    (compatible : V₁.OutputCompatibility V₂) (x : StmtIn × inputOracles.Data)
    (tr₁ : OracleTranscript protocol₁) (tr₂ : OracleTranscript (protocol₂ tr₁.path))
    (outputLanguage : Set (OracleVerifier.Output StmtOut outputOracles))
    (h : (V₁.append V₂ compatible).validAcceptance x
      (Generic.Transcript.append protocol₁ protocol₂ tr₁ tr₂) outputLanguage) :
    ∃ mid, V₁.verifyWith x.1 (toView protocol₁ tr₁) (x.2, viewMessages protocol₁ tr₁) = some mid ∧
      (V₂ tr₁.path).validAcceptance
        (mid, (V₁.outputMap x.1 (toView protocol₁ tr₁)).f (x.2, viewMessages protocol₁ tr₁))
        tr₂ outputLanguage := by
  obtain ⟨mid, out, hp, hs, ho⟩ := validAcceptance_append V₁ V₂ compatible x _ outputLanguage h
  have hpref := prefixRoute_viewMessages (inputOracles := inputOracles) (protocol₂ := protocol₂)
    x.2 tr₁ tr₂
  have hsuff := suffixRoute_viewMessages V₁ x.1 x.2 tr₁ tr₂
  refine ⟨mid, (congrArg (fun z : (v₁ : ViewTranscript protocol₁) ×
      (pathBundle inputOracles protocol₁ v₁.path).Data => V₁.verifyWith x.1 z.1 z.2)
      hpref).symm.trans hp, (validAcceptance_iff_verifyWith ..).mpr ⟨out, ?_⟩⟩
  exact (congrArg (fun z : (path₁ : Path protocol₁) × (v₂ : ViewTranscript (protocol₂ path₁)) ×
      (pathBundle middle (protocol₂ path₁) v₂.path).Data =>
      (V₂ z.1).verifyWith mid z.2.1 z.2.2 = some out ∧
        (out, ((V₂ z.1).outputMap mid z.2.1).f z.2.2) ∈ outputLanguage) hsuff).mp ⟨hs, ho⟩

end OracleVerifier

/-! ### Chains of uniform stages -/

namespace StageChain.Composed

variable {StmtOut : Type} {Out : OracleBundle}

/-- **The per-challenge errors of `n` uniform stages followed by a chain.** The errors
`stageErr i` at the challenges of stage `i`, and `tailErr` at the challenges of `tail`, combined
along the chain with `combineDraw`. -/
def ofFinThenError : (n : ℕ) → {StmtIn : Fin (n + 1) → Type} →
    {B : Fin (n + 1) → OracleBundle} →
    (st : (i : Fin n) → StageChain.UniformStage StmtIn B i) →
    (tail : StageChain.Composed (StmtIn (Fin.last n)) (B (Fin.last n)) StmtOut Out) →
    (stageErr : (i : Fin n) → ChallengeNode oracleRoles (st i).protocol → ℝ≥0∞) →
    (tailErr : ChallengeNode oracleRoles tail.chain.protocol → ℝ≥0∞) →
    ChallengeNode oracleRoles (ofFinThen n st tail).chain.protocol → ℝ≥0∞
  | 0, _, _, _, _, _, tailErr => tailErr
  | n + 1, _, _, st, tail, stageErr, tailErr =>
    combineDraw (m := fun _ => ℝ≥0∞) oracleRoles (st 0).protocol _ (stageErr 0) fun _ =>
      ofFinThenError n (fun i => (st i.succ).shift) tail (fun i => stageErr i.succ) tailErr

end StageChain.Composed

namespace BadEventTree

variable {StmtOut : Type} {Out : OracleBundle}

/-- **The bad events of `n` uniform stages followed by a chain.** The tree of
`StageChain.Composed.ofFinThen n st tail`: the tree `stage 0 x` along the protocol of stage `0`,
then, after its transcript `tr`, the tree of the remaining stages from the state `step 0 x tr`,
and finally the tree `tailBad` along the protocol of `tail`. The states `State i` are threaded along
the boundaries. -/
def ofFinThen : (n : ℕ) → {StmtIn : Fin (n + 1) → Type} → {B : Fin (n + 1) → OracleBundle} →
    (st : (i : Fin n) → StageChain.UniformStage StmtIn B i) →
    (tail : StageChain.Composed (StmtIn (Fin.last n)) (B (Fin.last n)) StmtOut Out) →
    {State : Fin (n + 1) → Type} →
    (stage : (i : Fin n) → State i.castSucc → BadEventTree oracleRoles (st i).protocol) →
    (step : (i : Fin n) → State i.castSucc → OracleTranscript (st i).protocol → State i.succ) →
    (tailBad : State (Fin.last n) → BadEventTree oracleRoles tail.chain.protocol) →
    State 0 → BadEventTree oracleRoles (StageChain.Composed.ofFinThen n st tail).chain.protocol
  | 0, _, _, _, _, _, _, _, tailBad, x => tailBad x
  | n + 1, _, _, st, tail, State, stage, step, tailBad, x =>
    (stage 0 x).append fun tr =>
      ofFinThen n (fun i => (st i.succ).shift) tail (State := State ∘ Fin.succ)
        (fun i => stage i.succ) (fun i => step i.succ) tailBad (step 0 x tr)

/-- **Bounds of the tree of a chain that starts with a stage.** The protocol, the draws and the
errors of `StageChain.Composed.cons protocol V draw acc rest` are those of the first stage followed
by those of `rest`, and `bounded_append` bounds the appended tree. -/
theorem bounded_cons {StmtIn StmtMid : Type} {B middle : OracleBundle}
    (protocol : OracleProtocol) (V : OracleVerifier protocol StmtIn StmtMid B middle)
    (draw : (c : ChallengeNode oracleRoles protocol) →
      ProbComp (challengeSpec oracleRoles protocol c))
    (acc : V.Accepts)
    (rest : (path : Path protocol) → StageChain.Composed StmtMid middle StmtOut Out)
    (E₁ : BadEventTree oracleRoles protocol)
    (E₂ : (tr : OracleTranscript protocol) → BadEventTree oracleRoles (rest tr.path).chain.protocol)
    (ε₁ : ChallengeNode oracleRoles protocol → ℝ≥0∞)
    (ε₂ : (path : Path protocol) → ChallengeNode oracleRoles (rest path).chain.protocol → ℝ≥0∞)
    (h₁ : E₁.Bounded ⟨draw⟩ ε₁)
    (h₂ : ∀ tr, ¬ E₁.Occurs tr → (E₂ tr).Bounded ⟨(rest tr.path).chain.draw⟩ (ε₂ tr.path)) :
    (E₁.append E₂).Bounded ⟨(StageChain.Composed.cons protocol V draw acc rest).chain.draw⟩
      (combineDraw (m := fun _ => ℝ≥0∞) oracleRoles protocol _ ε₁ ε₂) :=
  bounded_append (p₂ := fun path => (rest path).chain.protocol) E₁ E₂ ⟨draw⟩
    (fun path => ⟨(rest path).chain.draw⟩) ε₁ ε₂ h₁ h₂

/-- **Bounds of the tree of a chain of uniform stages.** Let `Safe i` be a predicate on the states
at boundary `i` such that

* from a safe state, the events of every stage are bounded by `stageErr i` under the stage's draws;
* a stage on which no event occurs takes a safe state to a safe state;
* from a safe state at the last boundary, the events of `tail` are bounded by `tailErr`.

Then from a safe initial state, the tree `ofFinThen` is bounded by `ofFinThenError` under the
chain's draws. -/
theorem bounded_ofFinThen : (n : ℕ) → {StmtIn : Fin (n + 1) → Type} →
    {B : Fin (n + 1) → OracleBundle} →
    (st : (i : Fin n) → StageChain.UniformStage StmtIn B i) →
    (tail : StageChain.Composed (StmtIn (Fin.last n)) (B (Fin.last n)) StmtOut Out) →
    {State : Fin (n + 1) → Type} →
    (stage : (i : Fin n) → State i.castSucc → BadEventTree oracleRoles (st i).protocol) →
    (step : (i : Fin n) → State i.castSucc → OracleTranscript (st i).protocol → State i.succ) →
    (tailBad : State (Fin.last n) → BadEventTree oracleRoles tail.chain.protocol) →
    (stageErr : (i : Fin n) → ChallengeNode oracleRoles (st i).protocol → ℝ≥0∞) →
    (tailErr : ChallengeNode oracleRoles tail.chain.protocol → ℝ≥0∞) →
    (Safe : (i : Fin (n + 1)) → State i → Prop) →
    (∀ i x, Safe i.castSucc x → (stage i x).Bounded ⟨(st i).draw⟩ (stageErr i)) →
    (∀ i x tr, Safe i.castSucc x → ¬ (stage i x).Occurs tr → Safe i.succ (step i x tr)) →
    (∀ x, Safe (Fin.last n) x → (tailBad x).Bounded ⟨tail.chain.draw⟩ tailErr) →
    ∀ x, Safe 0 x →
      (ofFinThen n st tail stage step tailBad x).Bounded
        ⟨(StageChain.Composed.ofFinThen n st tail).chain.draw⟩
        (StageChain.Composed.ofFinThenError n st tail stageErr tailErr)
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _, htail, x, hx => htail x hx
  | n + 1, _, _, st, tail, State, stage, step, tailBad, stageErr, tailErr, Safe, hstage, hstep,
      htail, x, hx =>
    bounded_append (p₂ := fun _ =>
        (StageChain.Composed.ofFinThen n (fun i => (st i.succ).shift) tail).chain.protocol)
      (stage 0 x) (fun tr => ofFinThen n (fun i => (st i.succ).shift) tail
        (State := State ∘ Fin.succ) (fun i => stage i.succ) (fun i => step i.succ) tailBad
        (step 0 x tr))
      ⟨(st 0).draw⟩
      (fun _ => ⟨(StageChain.Composed.ofFinThen n (fun i => (st i.succ).shift) tail).chain.draw⟩)
      (stageErr 0)
      (fun _ => StageChain.Composed.ofFinThenError n (fun i => (st i.succ).shift) tail
        (fun i => stageErr i.succ) tailErr)
      (hstage 0 x hx) fun tr hocc =>
        bounded_ofFinThen n (fun i => (st i.succ).shift) tail (State := State ∘ Fin.succ)
          (fun i => stage i.succ) (fun i => step i.succ) tailBad (fun i => stageErr i.succ) tailErr
          (fun i => Safe i.succ) (fun i => hstage i.succ) (fun i => hstep i.succ) htail
          (step 0 x tr) (hstep 0 x tr hx hocc)

/-- **The terminal obligation of a chain that starts with a stage.** Suppose that whenever the
first stage's verifier `V` accepts a transcript `tr₁` from the input `x` with a statement `mid`, and
the verifier of `rest` accepts a transcript `tr₂` from `mid` and the output data of `V`, an event of
`E₁` occurs on `tr₁` or an event of `E₂ tr₁` occurs on `tr₂`. Then an event of `E₁.append E₂`
occurs on every transcript that the composed verifier of
`StageChain.Composed.cons protocol V draw acc rest` accepts from `x`. -/
theorem occurs_cons_of_validAcceptance {StmtIn StmtMid : Type} {B middle : OracleBundle}
    (protocol : OracleProtocol) (V : OracleVerifier protocol StmtIn StmtMid B middle)
    (draw : (c : ChallengeNode oracleRoles protocol) →
      ProbComp (challengeSpec oracleRoles protocol c))
    (acc : V.Accepts)
    (rest : (path : Path protocol) → StageChain.Composed StmtMid middle StmtOut Out)
    (E₁ : BadEventTree oracleRoles protocol)
    (E₂ : (tr : OracleTranscript protocol) → BadEventTree oracleRoles (rest tr.path).chain.protocol)
    (outputLanguage : Set (OracleVerifier.Output StmtOut Out)) (x : StmtIn × B.Data)
    (h : ∀ tr₁ mid, V.verifyWith x.1 (toView protocol tr₁) (x.2, viewMessages protocol tr₁) =
        some mid → ∀ tr₂, (rest tr₁.path).verifier.validAcceptance
          (mid, (V.outputMap x.1 (toView protocol tr₁)).f (x.2, viewMessages protocol tr₁)) tr₂
          outputLanguage → E₁.Occurs tr₁ ∨ (E₂ tr₁).Occurs tr₂)
    (tr : OracleTranscript (StageChain.Composed.cons protocol V draw acc rest).chain.protocol)
    (hacc : (StageChain.Composed.cons protocol V draw acc rest).verifier.validAcceptance x tr
      outputLanguage) :
    (E₁.append E₂).Occurs tr := by
  rw [← Generic.Transcript.append_split _ _ tr] at hacc ⊢
  obtain ⟨mid, hmid, hrest⟩ := OracleVerifier.validAcceptance_append_transcript _ _ _ x _ _ _ hacc
  exact (occurs_append (p₂ := fun path => (rest path).chain.protocol) E₁ E₂ _ _).mpr
    (h _ mid hmid _ hrest)

/-- **The terminal obligation of a chain of uniform stages.** Let the states be the boundary
statements and oracle data, and let `step i` compute the output of stage `i` whenever its verifier
accepts. If the verifier of `tail` accepts a transcript from a state, with an output in
`outputLanguage`, only when an event of `tailBad` occurs on it, then the same holds for the composed
verifier of `ofFinThen n st tail` and the tree `ofFinThen`. -/
theorem occurs_ofFinThen_of_validAcceptance : (n : ℕ) → {StmtIn : Fin (n + 1) → Type} →
    {B : Fin (n + 1) → OracleBundle} →
    (st : (i : Fin n) → StageChain.UniformStage StmtIn B i) →
    (tail : StageChain.Composed (StmtIn (Fin.last n)) (B (Fin.last n)) StmtOut Out) →
    (stage : (i : Fin n) → StmtIn i.castSucc × (B i.castSucc).Data →
      BadEventTree oracleRoles (st i).protocol) →
    (step : (i : Fin n) → StmtIn i.castSucc × (B i.castSucc).Data →
      OracleTranscript (st i).protocol → StmtIn i.succ × (B i.succ).Data) →
    (tailBad : StmtIn (Fin.last n) × (B (Fin.last n)).Data →
      BadEventTree oracleRoles tail.chain.protocol) →
    (outputLanguage : Set (OracleVerifier.Output StmtOut Out)) →
    (∀ i x tr mid, (st i).verifier.verifyWith x.1 (toView _ tr) (x.2, viewMessages _ tr) =
      some mid →
      step i x tr = (mid, ((st i).verifier.outputMap x.1 (toView _ tr)).f
        (x.2, viewMessages _ tr))) →
    (∀ x tr, tail.verifier.validAcceptance x tr outputLanguage → (tailBad x).Occurs tr) →
    ∀ x tr, (StageChain.Composed.ofFinThen n st tail).verifier.validAcceptance x tr
        outputLanguage →
      (ofFinThen n st tail (State := fun i => StmtIn i × (B i).Data) stage step tailBad x).Occurs tr
  | 0, _, _, _, _, _, _, _, _, _, htail, x, tr, h => htail x tr h
  | n + 1, _, _, st, tail, stage, step, tailBad, outputLanguage, hstep, htail, x, tr, h =>
    occurs_cons_of_validAcceptance _ _ _ _ _ (stage 0 x) _ outputLanguage x
      (fun tr₁ mid hmid tr₂ hrest => .inr <| by
        rw [hstep 0 x tr₁ mid hmid]
        exact occurs_ofFinThen_of_validAcceptance n (fun i => (st i.succ).shift) tail
          (fun i => stage i.succ) (fun i => step i.succ) tailBad outputLanguage
          (fun i => hstep i.succ) htail _ tr₂ hrest) tr h

end BadEventTree

namespace StageChain.Composed

variable {StmtOut : Type} {Out : OracleBundle}

/-- **The total error of a chain of uniform stages.** If the errors along every path of stage `i`
sum to at most `e i`, and those along every path of `tail` to at most `eTail`, then the errors
`ofFinThenError` along every path of the chain sum to at most `∑ i, e i + eTail`. -/
theorem sum_ofFinThenError_le : (n : ℕ) → {StmtIn : Fin (n + 1) → Type} →
    {B : Fin (n + 1) → OracleBundle} →
    (st : (i : Fin n) → StageChain.UniformStage StmtIn B i) →
    (tail : StageChain.Composed (StmtIn (Fin.last n)) (B (Fin.last n)) StmtOut Out) →
    (stageErr : (i : Fin n) → ChallengeNode oracleRoles (st i).protocol → ℝ≥0∞) →
    (tailErr : ChallengeNode oracleRoles tail.chain.protocol → ℝ≥0∞) →
    (e : Fin n → ℝ≥0∞) → (eTail : ℝ≥0∞) →
    (∀ i path, ∑ c ∈ challengeNodesOn oracleRoles (st i).protocol path, stageErr i c ≤ e i) →
    (∀ path, ∑ c ∈ challengeNodesOn oracleRoles tail.chain.protocol path, tailErr c ≤ eTail) →
    ∀ path, ∑ c ∈ challengeNodesOn oracleRoles (ofFinThen n st tail).chain.protocol path,
        ofFinThenError n st tail stageErr tailErr c ≤ ∑ i, e i + eTail
  | 0, _, _, _, _, _, _, e, _, _, htail, path =>
    (htail path).trans_eq (by rw [Finset.univ_eq_empty, Finset.sum_empty, zero_add])
  | n + 1, _, _, st, tail, stageErr, tailErr, e, eTail, hstage, htail, path =>
    ((sum_challengeNodesOn_combineDraw (roles := oracleRoles) (st 0).protocol _ _ _
      path).le.trans (add_le_add (hstage 0 _)
        (sum_ofFinThenError_le n (fun i => (st i.succ).shift) tail (fun i => stageErr i.succ)
          tailErr (fun i => e i.succ) eTail (fun i => hstage i.succ) htail _))).trans_eq
      (by rw [Fin.sum_univ_succ, add_assoc])

/-- The supremum over paths of the errors `ofFinThenError`, as in
`OracleVerifier.soundness_of_badEvents`, is at most `∑ i, e i + eTail` under the hypotheses of
`sum_ofFinThenError_le`. -/
theorem iSup_sum_ofFinThenError_le (n : ℕ) {StmtIn : Fin (n + 1) → Type}
    {B : Fin (n + 1) → OracleBundle}
    (st : (i : Fin n) → StageChain.UniformStage StmtIn B i)
    (tail : StageChain.Composed (StmtIn (Fin.last n)) (B (Fin.last n)) StmtOut Out)
    (stageErr : (i : Fin n) → ChallengeNode oracleRoles (st i).protocol → ℝ≥0∞)
    (tailErr : ChallengeNode oracleRoles tail.chain.protocol → ℝ≥0∞)
    (e : Fin n → ℝ≥0∞) (eTail : ℝ≥0∞)
    (hstage : ∀ i path,
      ∑ c ∈ challengeNodesOn oracleRoles (st i).protocol path, stageErr i c ≤ e i)
    (htail : ∀ path,
      ∑ c ∈ challengeNodesOn oracleRoles tail.chain.protocol path, tailErr c ≤ eTail) :
    ⨆ path : Path (ofFinThen n st tail).chain.protocol,
        ∑ c ∈ challengeNodesOn oracleRoles (ofFinThen n st tail).chain.protocol path,
          ofFinThenError n st tail stageErr tailErr c ≤ ∑ i, e i + eTail :=
  iSup_le (sum_ofFinThenError_le n st tail stageErr tailErr e eTail hstage htail)

end StageChain.Composed

end Interactive
