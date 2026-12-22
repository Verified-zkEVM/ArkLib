/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import ArkLib.Interactive.Security.Composition.RoundByRoundKnowledge
public import ArkLib.Interactive.Security.Implications.RoundByRound
public import ArkLib.Interactive.StageChain.Composed

/-!
# Composing round-by-round soundness bounds

This file proves that round-by-round soundness composes sequentially across `FreeM.append`,
`Verifier.append`, `OracleVerifier.append`, and multi-stage chains (`StageChain.Composed`),
and also provides sequential RBR knowledge-soundness composition for `OracleVerifier.append` and
`StageChain.Composed`.

**How errors combine.** A challenge of the composed protocol is a challenge of exactly one stage,
and its error is that stage's error at that challenge (`combineDraw`, which also combines the
draws). The composed error function is therefore not a sum: the sum happens when round-by-round
soundness gives soundness. Both bounds below hold for the soundness experiment in which every
challenge is drawn fresh from the same `draw` as the round-by-round bounds
(`StatefulOracle.ofStateless draw`). `OracleVerifier.nonAdaptiveSoundness_of_rbrSoundnessUsing`
bounds the soundness error by the supremum, over paths of the protocol spec, of the sum of the
errors at the challenges on the path.
`OracleVerifier.nonAdaptiveSoundness_of_rbrSoundnessUsing_uniform` bounds it by `k • e` when every
error is at most `e` and every path of the protocol spec meets at most `k` challenges.
`StageChain.RbrSoundnessStages.error_le` gives the first hypothesis for a chain from a bound on
every stage.

**Intermediate languages.** In plain mode, the first verifier's accepted output may depend on
the ambient oracle, so `Verifier.rbrSoundnessUsing_append` takes a function `mid` that names the
accepted output and a hypothesis `accepted` that every accepted output equals it; the second
stage's input language `midInLang` may depend on the first transcript. In oracle mode an
`OracleVerifier.Accepts` certificate names the accepted output, so
`OracleVerifier.rbrSoundnessUsing_append` needs no such hypothesis, and one intermediate language
`midLanguage` serves every first transcript.

## Main definitions

* `StateFunction.BoundedAt`, `StateFunction.extendToLanguage`, `StateFunction.condition`,
  `StateFunction.comap`, `StateFunction.child`, `StateFunction.append`: combinators for
  round-by-round soundness state functions.
* `OracleVerifier.appendKnowledgeStateFunction`: the knowledge state function of
  `V₁.append V₂ compatible` from state functions of the parts. Its suffix state functions are
  `OracleVerifier.appendSuffixKnowledgeStateFunction`.
* `StageChain.RbrSoundnessStages`: inductive per-stage RBR soundness specification for a
  `StageChain` / `StageChain.Composed`, including `iterate` and `ofFinThen`.
* `StageChain.RbrSoundnessStages.StageErrorsLE`: every stage's error is at most a given bound.
* `StageChain.RbrSoundnessStages.iterateDown`: RBR soundness stages for a count-down family of
  chains, such as `StageChain.Composed.iterateDownFree`.
* `StageChain.RbrKnowledgeStages`: inductive per-stage RBR knowledge-soundness specification for a
  `StageChain` / `StageChain.Composed`, including `iterate` and `ofFinThen`.
* `StageChain.RbrSoundnessStages.append`, `StageChain.RbrKnowledgeStages.append`: the stages of
  `StageChain.Composed.append` and `StageChain.Composed.appendFree`, from the stages of the two
  parts.

## Main statements

* `rbrSoundnessUsing_append`, `rbrSoundnessUsing_append_of_mid`: generic RBR soundness composition
  over any role assignment `roles : PFunctor.Lens P rolePoly0`.
* `Verifier.rbrSoundnessUsing_append`, `Verifier.rbrSoundnessUsing_append_of_pure`: plain verifier
  RBR soundness composition.
* `OracleVerifier.rbrSoundnessUsing_append`: oracle verifier RBR soundness composition using
  `OracleVerifier.Accepts`.
* `OracleVerifier.rbrKnowledgeSoundnessUsing_append`: oracle verifier RBR knowledge-soundness
  composition using `OracleVerifier.Accepts`, proved with the state function
  `OracleVerifier.appendKnowledgeStateFunction` and its local bound
  `OracleVerifier.locallyBounded_appendKnowledgeStateFunction`. The bound at one statement,
  `OracleVerifier.boundedAt_appendKnowledgeStateFunction`, uses the suffix bound at the
  intermediate claim computed on each prefix transcript, including failed prefixes.
* `OracleVerifier.validAcceptance_append_split`: a valid output of the composed oracle verifier
  splits into an accepted prefix with the certified claim and a valid suffix output.
* `StageChain.RbrSoundnessStages.rbrSoundnessUsing`,
  `StageChain.RbrKnowledgeStages.rbrKnowledgeSoundnessUsing`: multi-stage composition theorems for
  `StageChain.Composed`, `StageChain.Composed.iterate`, and `StageChain.Composed.ofFinThen`.
* `StageChain.RbrSoundnessStages.error_le`, `StageChain.RbrSoundnessStages.iterateDown_errorsLE`:
  the chain's error at each challenge is the error of the stage that draws it, so a bound on
  every stage's error bounds the chain's, also for count-down chains.
* `StageChain.RbrSoundnessStages.nonAdaptiveSoundness`: a chain is sound with error `k • e` if every
  stage's error is at most `e` and every path meets at most `k` challenges.
  `StageChain.card_challengeNodesOn_cons_le` and
  `StageChain.Composed.card_challengeNodesOn_append_le` give the challenge count part by part.
* `StageChain.RbrSoundnessStages.rbrSoundnessUsing_append`,
  `StageChain.RbrSoundnessStages.nonAdaptiveSoundness_append`,
  `StageChain.RbrKnowledgeStages.rbrKnowledgeSoundnessUsing_append`: round-by-round soundness,
  soundness and round-by-round knowledge soundness of an appended chain from those of its parts,
  with each challenge keeping the error of the stage that draws it
  (`StageChain.RbrSoundnessStages.error_append`, `StageChain.RbrKnowledgeStages.error_append`).

## Implementation notes

`StageChain.Composed.append c₁ c₂` has the whole chain `c₁` as its first stage. So the `append`
of stage certificates is `cons` with the composed certificate of `c₁`, and a protocol built from
several stages and chains gets its certificate by `cons` and `append` part by part, then
`rbrSoundnessUsing`, `nonAdaptiveSoundness` or `rbrKnowledgeSoundnessUsing` once for the whole.

At the generic role-assignment level (`roles : PFunctor.Lens P rolePoly0`), `StateFunction.append`
switches from the prefix state function `F₁` to the transcript-indexed suffix state function
`F₂ tr₁` upon crossing the seam `.pure ()`. To handle statements that happen to fall in the
intermediate language `Lmid tr₁` on a lucky prefix transcript, `StateFunction.extendToLanguage`
forces a state function to hold on its input language so that its local challenge bound holds on
every statement.

## References

* [Bünz, B., Chiesa, A., Fenzi, G., Wang, W., *Linear-Time Accumulation Schemes*, ePrint
  2025/753][BCFW25]
-/

@[expose] public section

universe uA

namespace Interactive

open Interaction
open PFunctor FreeM Interaction.TwoParty.Lens OracleComp
open scoped ENNReal

variable {P : PFunctor.{uA, 0}} (roles : PFunctor.Lens P rolePoly0)

namespace StateFunction

variable {roles} {StmtIn : Type}

section combinators

variable {protocol : FreeM P Unit} {language : Set StmtIn}
  {accepts : StmtIn → Generic.Transcript roles protocol → Prop}

/-- Per-statement local challenge bound for a `StateFunction`. `rbrSoundnessUsing` holds iff some
`StateFunction` is bounded at every `stmt ∉ language`. -/
def BoundedAt (F : StateFunction roles protocol StmtIn language accepts)
    (draw : QueryImpl (challengeSpec roles protocol) ProbComp)
    (ε : ChallengeNode roles protocol → ℝ≥0∞) (stmt : StmtIn) : Prop :=
  ∀ (a : P.A) (next : P.B a → FreeM P Unit)
    (pathPrefix : Cursor.Spine protocol (.liftBind a next)) (h : owner roles a = .receiver)
    (history : PartialTranscriptAt roles pathPrefix),
    Pr{let challenge ← sampleAt roles draw pathPrefix h}[
      ¬ F.toFun pathPrefix history stmt ∧
      F.toFun (pathPrefix.comp (.down (roles.toFunB a challenge) (.root _)))
        (PartialTranscriptAt.snoc roles pathPrefix history challenge) stmt] ≤
      ε (spineChallenge roles pathPrefix h)

/-- Make a state function return `True` for every statement inside `language`. When `F` satisfies
`BoundedAt` outside `language`, `F.extendToLanguage` satisfies `BoundedAt` on all statements
`stmt : StmtIn`. -/
def extendToLanguage (F : StateFunction roles protocol StmtIn language accepts) :
    StateFunction roles protocol StmtIn language accepts where
  toFun pathPrefix history stmt := stmt ∈ language ∨ F.toFun pathPrefix history stmt
  emptyTranscript stmt h := by
    rcases h with hL | hF
    · exact hL
    · exact F.emptyTranscript stmt hF
  proverMove pathPrefix history stmt ho hfalse x hgood := by
    rcases hgood with hL | hF
    · exact hfalse (Or.inl hL)
    · exact F.proverMove pathPrefix history stmt ho (fun h => hfalse (Or.inr h)) x hF
  fullTranscript pathPrefix history stmt hfalse :=
    F.fullTranscript pathPrefix history stmt fun h => hfalse (Or.inr h)

/-- `F.extendToLanguage` satisfies `BoundedAt` on every statement whenever `F` satisfies
`BoundedAt` outside `language`. -/
theorem BoundedAt.extendToLanguage
    {F : StateFunction roles protocol StmtIn language accepts}
    {draw : QueryImpl (challengeSpec roles protocol) ProbComp}
    {ε : ChallengeNode roles protocol → ℝ≥0∞}
    (h : ∀ stmt ∉ language, F.BoundedAt draw ε stmt) (stmt : StmtIn) :
    F.extendToLanguage.BoundedAt draw ε stmt := by
  intro a next pathPrefix hr history
  by_cases hL : stmt ∈ language
  · exact le_of_eq_of_le
      (prEvent_eq_zero_of_forall_not _ _ fun _ ⟨hbad, _⟩ => hbad (Or.inl hL)) zero_le
  · refine le_trans (prEvent_mono _ _ _ ?_) (h stmt hL a next pathPrefix hr history)
    rintro challenge ⟨hbad, hgood⟩
    refine ⟨fun hF => hbad (Or.inr hF), ?_⟩
    rcases hgood with hmem | hF
    · exact (hL hmem).elim
    · exact hF

/-- Conjoin a statement predicate `gate` to every state and to the language. -/
def condition (F : StateFunction roles protocol StmtIn language accepts)
    (gate : StmtIn → Prop)
    {accepts' : StmtIn → Generic.Transcript roles protocol → Prop}
    (hout : ∀ stmt tr, accepts' stmt tr → gate stmt ∧ accepts stmt tr) :
    StateFunction roles protocol StmtIn {stmt | gate stmt ∧ stmt ∈ language} accepts' where
  toFun pathPrefix history stmt := gate stmt ∧ F.toFun pathPrefix history stmt
  emptyTranscript stmt h := ⟨h.1, F.emptyTranscript stmt h.2⟩
  proverMove pathPrefix history stmt ho hfalse x hgood :=
    F.proverMove pathPrefix history stmt ho (fun h => hfalse ⟨hgood.1, h⟩) x hgood.2
  fullTranscript pathPrefix history stmt hfalse hacc := by
    obtain ⟨hg, ha⟩ := hout stmt _ hacc
    exact F.fullTranscript pathPrefix history stmt (fun h => hfalse ⟨hg, h⟩) ha

/-- Conjoining `gate` preserves `BoundedAt`. -/
theorem BoundedAt.condition
    {F : StateFunction roles protocol StmtIn language accepts}
    {gate : StmtIn → Prop}
    {accepts' : StmtIn → Generic.Transcript roles protocol → Prop}
    {hout : ∀ stmt tr, accepts' stmt tr → gate stmt ∧ accepts stmt tr}
    {draw : QueryImpl (challengeSpec roles protocol) ProbComp}
    {ε : ChallengeNode roles protocol → ℝ≥0∞} {stmt : StmtIn}
    (h : F.BoundedAt draw ε stmt) :
    (F.condition gate hout).BoundedAt draw ε stmt := by
  intro a next pathPrefix hr history
  refine le_trans (prEvent_mono _ _ _ ?_) (h a next pathPrefix hr history)
  rintro challenge ⟨hbad, hgood⟩
  exact ⟨fun hf => hbad ⟨hgood.1, hf⟩, hgood.2⟩

/-- Pull back a `StateFunction` along a statement map `f : StmtIn' → StmtIn`. -/
def comap {StmtIn' : Type} (f : StmtIn' → StmtIn)
    (F : StateFunction roles protocol StmtIn language accepts)
    {accepts' : StmtIn' → Generic.Transcript roles protocol → Prop}
    (hout : ∀ stmt tr, accepts' stmt tr → accepts (f stmt) tr) :
    StateFunction roles protocol StmtIn' {stmt | f stmt ∈ language} accepts' where
  toFun pathPrefix history stmt := F.toFun pathPrefix history (f stmt)
  emptyTranscript stmt h := F.emptyTranscript (f stmt) h
  proverMove pathPrefix history stmt := F.proverMove pathPrefix history (f stmt)
  fullTranscript pathPrefix history stmt hfalse hacc :=
    F.fullTranscript pathPrefix history (f stmt) hfalse (hout stmt _ hacc)

/-- Pulling back statements preserves `BoundedAt`. -/
theorem BoundedAt.comap {StmtIn' : Type} {f : StmtIn' → StmtIn}
    {F : StateFunction roles protocol StmtIn language accepts}
    {accepts' : StmtIn' → Generic.Transcript roles protocol → Prop}
    {hout : ∀ stmt tr, accepts' stmt tr → accepts (f stmt) tr}
    {draw : QueryImpl (challengeSpec roles protocol) ProbComp}
    {ε : ChallengeNode roles protocol → ℝ≥0∞} {stmt : StmtIn'}
    (h : F.BoundedAt draw ε (f stmt)) :
    (F.comap f hout).BoundedAt draw ε stmt := h

end combinators

section child

variable {a : P.A} {cont : P.B a → FreeM P Unit} {language : Set StmtIn}
  {accepts : StmtIn → Generic.Transcript roles (.liftBind a cont) → Prop}

/-- Restrict a `StateFunction` on `.liftBind a cont` to the subtree after move `x`. Its input
language is the set of statements for which the state at `x` is true. -/
def child (F : StateFunction roles (.liftBind a cont) StmtIn language accepts)
    (x : Move roles a) :
    StateFunction roles (cont (roles.toFunB a x)) StmtIn
      {stmt | F.toFun (.down (roles.toFunB a x) (.root _)) ⟨⟨x, rfl⟩, ⟨⟩⟩ stmt}
      (fun stmt tr => accepts stmt ⟨x, tr⟩) where
  toFun pathPrefix history stmt :=
    F.toFun (.down (roles.toFunB a x) pathPrefix) ⟨⟨x, rfl⟩, history⟩ stmt
  emptyTranscript _ h := h
  proverMove pathPrefix history stmt :=
    F.proverMove (.down (roles.toFunB a x) pathPrefix) ⟨⟨x, rfl⟩, history⟩ stmt
  fullTranscript pathPrefix history stmt :=
    F.fullTranscript (.down (roles.toFunB a x) pathPrefix) ⟨⟨x, rfl⟩, history⟩ stmt

/-- The child restriction inherits `BoundedAt` on every statement `stmt` (at node-restricted
draw and error). -/
theorem BoundedAt.child
    {F : StateFunction roles (.liftBind a cont) StmtIn language accepts}
    {draw : QueryImpl (challengeSpec roles (.liftBind a cont)) ProbComp}
    {ε : ChallengeNode roles (.liftBind a cont) → ℝ≥0∞} {stmt : StmtIn}
    (h : F.BoundedAt draw ε stmt) (x : Move roles a) :
    (F.child x).BoundedAt
      ⟨fun c => draw ⟨.inr ⟨roles.toFunB a x, c.val⟩, c.property⟩⟩
      (fun c => ε ⟨.inr ⟨roles.toFunB a x, c.val⟩, c.property⟩)
      stmt := by
  intro a' next' pathPrefix hr history
  exact h a' next' (.down (roles.toFunB a x) pathPrefix) hr ⟨⟨x, rfl⟩, history⟩

end child

section append

variable {StmtIn : Type}

/-- The predicate of `StateFunction.append`: uses `F₁` strictly inside the prefix, and switches to
`F₂ tr₁` upon reaching the seam `.pure ()`. -/
def appendToFun :
    {protocol₁ : FreeM P Unit} → {protocol₂ : Path protocol₁ → FreeM P Unit} →
    {L₁ : Set StmtIn} →
    {validMid : StmtIn → Generic.Transcript roles protocol₁ → Prop} →
    {Lmid : Generic.Transcript roles protocol₁ → Set StmtIn} →
    {validOutput : StmtIn → Generic.Transcript roles (protocol₁.append protocol₂) → Prop} →
    StateFunction roles protocol₁ StmtIn L₁ validMid →
    ((tr₁ : Generic.Transcript roles protocol₁) →
      StateFunction roles (protocol₂ tr₁.path) StmtIn (Lmid tr₁)
        (fun stmt tr₂ =>
          validOutput stmt (Generic.Transcript.append protocol₁ protocol₂ tr₁ tr₂))) →
    ∀ {t}, (pathPrefix : Cursor.Spine (protocol₁.append protocol₂) t) →
      PartialTranscriptAt roles pathPrefix → StmtIn → Prop
  | .pure _, _, _, _, _, _, _, F₂, _, pathPrefix, history, stmt =>
      (F₂ ⟨⟩).toFun pathPrefix history stmt
  | .liftBind _ _, _, _, _, _, _, F₁, _, _, .root _, _, stmt =>
      F₁.toFun (.root _) ⟨⟩ stmt
  | .liftBind a cont, protocol₂, _, validMid, Lmid, validOutput, F₁, F₂, _, .down b tail,
      history, stmt =>
      PartialTranscriptAt.downCases roles (a := a)
        (next := fun b => (cont b).append fun path => protocol₂ ⟨b, path⟩)
        (motive := fun _ _ _ => Prop)
        (fun x tail history =>
          appendToFun (protocol₂ := fun path => protocol₂ ⟨roles.toFunB a x, path⟩)
            (validMid := fun stmt tr => validMid stmt ⟨x, tr⟩)
            (Lmid := fun tr => Lmid ⟨x, tr⟩)
            (validOutput := fun stmt tr => validOutput stmt ⟨x, tr⟩)
            (F₁.child x) (fun tr => F₂ ⟨x, tr⟩) tail history stmt)
        b tail history

/-- A true composite root state implies a true prefix root state (using the seam condition at a
`.pure ()` prefix). -/
theorem appendToFun_root :
    {protocol₁ : FreeM P Unit} → {protocol₂ : Path protocol₁ → FreeM P Unit} →
    {L₁ : Set StmtIn} →
    {validMid : StmtIn → Generic.Transcript roles protocol₁ → Prop} →
    {Lmid : Generic.Transcript roles protocol₁ → Set StmtIn} →
    {validOutput : StmtIn → Generic.Transcript roles (protocol₁.append protocol₂) → Prop} →
    (F₁ : StateFunction roles protocol₁ StmtIn L₁ validMid) →
    (F₂ : (tr₁ : Generic.Transcript roles protocol₁) →
      StateFunction roles (protocol₂ tr₁.path) StmtIn (Lmid tr₁)
        (fun stmt tr₂ =>
          validOutput stmt (Generic.Transcript.append protocol₁ protocol₂ tr₁ tr₂))) →
    (glue : ∀ tr₁ stmt, stmt ∈ Lmid tr₁ → validMid stmt tr₁) →
    ∀ stmt, appendToFun F₁ F₂ (.root _) ⟨⟩ stmt → F₁.toFun (.root _) ⟨⟩ stmt
  | .pure u, _, _, _, _, _, F₁, F₂, glue, stmt, h => by
      cases u
      by_contra hfalse
      exact F₁.fullTranscript (.root _) ⟨⟩ stmt hfalse
        (glue ⟨⟩ stmt ((F₂ ⟨⟩).emptyTranscript stmt h))
  | .liftBind _ _, _, _, _, _, _, _, _, _, _, h => h

/-- `appendToFun` preserves false states across sender moves. -/
theorem appendToFun_proverMove :
    {protocol₁ : FreeM P Unit} → {protocol₂ : Path protocol₁ → FreeM P Unit} →
    {L₁ : Set StmtIn} →
    {validMid : StmtIn → Generic.Transcript roles protocol₁ → Prop} →
    {Lmid : Generic.Transcript roles protocol₁ → Set StmtIn} →
    {validOutput : StmtIn → Generic.Transcript roles (protocol₁.append protocol₂) → Prop} →
    (F₁ : StateFunction roles protocol₁ StmtIn L₁ validMid) →
    (F₂ : (tr₁ : Generic.Transcript roles protocol₁) →
      StateFunction roles (protocol₂ tr₁.path) StmtIn (Lmid tr₁)
        (fun stmt tr₂ =>
          validOutput stmt (Generic.Transcript.append protocol₁ protocol₂ tr₁ tr₂))) →
    (glue : ∀ tr₁ stmt, stmt ∈ Lmid tr₁ → validMid stmt tr₁) →
    ∀ {a' next'} (pathPrefix : Cursor.Spine (protocol₁.append protocol₂) (.liftBind a' next'))
      history stmt,
      owner roles a' = .sender → ¬ appendToFun F₁ F₂ pathPrefix history stmt → ∀ y,
        ¬ appendToFun F₁ F₂ (pathPrefix.comp (.down (roles.toFunB a' y) (.root _)))
          (PartialTranscriptAt.snoc roles pathPrefix history y) stmt
  | .pure u, _, _, _, _, _, _, F₂, _, _, _, pathPrefix, history, stmt, ho, hfalse, y => by
      cases u
      exact (F₂ ⟨⟩).proverMove pathPrefix history stmt ho hfalse y
  | .liftBind a cont, protocol₂, _, validMid, Lmid, validOutput, F₁, F₂, glue, _, _,
      .root _, _, stmt, ho, hfalse, y => by
      intro hgood
      have hchild := appendToFun_root
        (protocol₂ := fun path => protocol₂ ⟨roles.toFunB a y, path⟩)
        (validMid := fun stmt tr => validMid stmt ⟨y, tr⟩)
        (Lmid := fun tr => Lmid ⟨y, tr⟩)
        (validOutput := fun stmt tr => validOutput stmt ⟨y, tr⟩)
        (F₁.child y) (fun tr => F₂ ⟨y, tr⟩) (fun tr => glue ⟨y, tr⟩) stmt hgood
      exact F₁.proverMove (.root _) ⟨⟩ stmt ho hfalse y hchild
  | .liftBind a cont, protocol₂, _, validMid, Lmid, validOutput, F₁, F₂, glue, _, _,
      .down b tail, history, stmt, ho, hfalse, y => by
      rcases history with ⟨⟨x, rfl⟩, history⟩
      exact appendToFun_proverMove
        (protocol₂ := fun path => protocol₂ ⟨roles.toFunB a x, path⟩)
        (validMid := fun stmt tr => validMid stmt ⟨x, tr⟩)
        (Lmid := fun tr => Lmid ⟨x, tr⟩)
        (validOutput := fun stmt tr => validOutput stmt ⟨x, tr⟩)
        (F₁.child x) (fun tr => F₂ ⟨x, tr⟩) (fun tr => glue ⟨x, tr⟩)
        tail history stmt ho hfalse y

/-- At a full composite transcript, a false `appendToFun` state rejects `validOutput`. -/
theorem appendToFun_fullTranscript :
    {protocol₁ : FreeM P Unit} → {protocol₂ : Path protocol₁ → FreeM P Unit} →
    {L₁ : Set StmtIn} →
    {validMid : StmtIn → Generic.Transcript roles protocol₁ → Prop} →
    {Lmid : Generic.Transcript roles protocol₁ → Set StmtIn} →
    {validOutput : StmtIn → Generic.Transcript roles (protocol₁.append protocol₂) → Prop} →
    (F₁ : StateFunction roles protocol₁ StmtIn L₁ validMid) →
    (F₂ : (tr₁ : Generic.Transcript roles protocol₁) →
      StateFunction roles (protocol₂ tr₁.path) StmtIn (Lmid tr₁)
        (fun stmt tr₂ =>
          validOutput stmt (Generic.Transcript.append protocol₁ protocol₂ tr₁ tr₂))) →
    ∀ (pathPrefix : Cursor.Spine (protocol₁.append protocol₂) (.pure ⟨⟩)) history stmt,
      ¬ appendToFun F₁ F₂ pathPrefix history stmt →
      ¬ validOutput stmt (PartialTranscriptAt.complete roles pathPrefix history)
  | .pure u, _, _, _, _, _, _, F₂, pathPrefix, history, stmt, hfalse => by
      cases u
      exact (F₂ ⟨⟩).fullTranscript pathPrefix history stmt hfalse
  | .liftBind a cont, protocol₂, _, validMid, Lmid, validOutput, F₁, F₂,
      .down b tail, history, stmt, hfalse => by
      rcases history with ⟨⟨x, rfl⟩, history⟩
      exact appendToFun_fullTranscript
        (protocol₂ := fun path => protocol₂ ⟨roles.toFunB a x, path⟩)
        (validMid := fun stmt tr => validMid stmt ⟨x, tr⟩)
        (Lmid := fun tr => Lmid ⟨x, tr⟩)
        (validOutput := fun stmt tr => validOutput stmt ⟨x, tr⟩)
        (F₁.child x) (fun tr => F₂ ⟨x, tr⟩)
        tail history stmt hfalse

/-- Sequential composition of round-by-round soundness state functions over any role assignment
`roles : PFunctor.Lens P rolePoly0`. -/
def append {protocol₁ : FreeM P Unit} {protocol₂ : Path protocol₁ → FreeM P Unit}
    {L₁ : Set StmtIn}
    {validMid : StmtIn → Generic.Transcript roles protocol₁ → Prop}
    {Lmid : Generic.Transcript roles protocol₁ → Set StmtIn}
    {validOutput : StmtIn → Generic.Transcript roles (protocol₁.append protocol₂) → Prop}
    (F₁ : StateFunction roles protocol₁ StmtIn L₁ validMid)
    (F₂ : (tr₁ : Generic.Transcript roles protocol₁) →
      StateFunction roles (protocol₂ tr₁.path) StmtIn (Lmid tr₁)
        (fun stmt tr₂ => validOutput stmt (Generic.Transcript.append protocol₁ protocol₂ tr₁ tr₂)))
    (glue : ∀ tr₁ stmt, stmt ∈ Lmid tr₁ → validMid stmt tr₁) :
    StateFunction roles (protocol₁.append protocol₂) StmtIn L₁ validOutput where
  toFun pathPrefix history stmt := appendToFun F₁ F₂ pathPrefix history stmt
  emptyTranscript stmt h := F₁.emptyTranscript stmt (appendToFun_root F₁ F₂ glue stmt h)
  proverMove := appendToFun_proverMove F₁ F₂ glue
  fullTranscript := appendToFun_fullTranscript F₁ F₂

/-- `BoundedAt` composes along `StateFunction.append` using `combineDraw` for both challenge
distributions and per-node errors. -/
theorem BoundedAt.append :
    {protocol₁ : FreeM P Unit} → {protocol₂ : Path protocol₁ → FreeM P Unit} →
    {L₁ : Set StmtIn} →
    {validMid : StmtIn → Generic.Transcript roles protocol₁ → Prop} →
    {Lmid : Generic.Transcript roles protocol₁ → Set StmtIn} →
    {validOutput : StmtIn → Generic.Transcript roles (protocol₁.append protocol₂) → Prop} →
    (F₁ : StateFunction roles protocol₁ StmtIn L₁ validMid) →
    (F₂ : (tr₁ : Generic.Transcript roles protocol₁) →
      StateFunction roles (protocol₂ tr₁.path) StmtIn (Lmid tr₁)
        (fun stmt tr₂ =>
          validOutput stmt (Generic.Transcript.append protocol₁ protocol₂ tr₁ tr₂))) →
    (glue : ∀ tr₁ stmt, stmt ∈ Lmid tr₁ → validMid stmt tr₁) →
    ∀ (draw₁ : QueryImpl (challengeSpec roles protocol₁) ProbComp)
      (draw₂ : (path : Path protocol₁) → QueryImpl (challengeSpec roles (protocol₂ path)) ProbComp)
      (ε₁ : ChallengeNode roles protocol₁ → ℝ≥0∞)
      (ε₂ : (path : Path protocol₁) → ChallengeNode roles (protocol₂ path) → ℝ≥0∞)
      (stmt : StmtIn),
      F₁.BoundedAt draw₁ ε₁ stmt →
      (∀ tr₁, (F₂ tr₁).BoundedAt (draw₂ tr₁.path) (ε₂ tr₁.path) stmt) →
      (append F₁ F₂ glue).BoundedAt
        ⟨combineDraw roles protocol₁ protocol₂ draw₁ (fun path => draw₂ path)⟩
        (combineDraw (m := fun _ => ℝ≥0∞) roles protocol₁ protocol₂ ε₁ ε₂)
        stmt
  | .pure u, _, _, _, _, _, _, _, _, _, draw₂, _, ε₂, stmt, _, h₂ => by
      cases u
      exact h₂ ⟨⟩
  | .liftBind a cont, protocol₂, _, validMid, Lmid, validOutput, F₁, F₂, glue,
      draw₁, draw₂, ε₁, ε₂, stmt, h₁, h₂ => by
      intro a' next' pathPrefix hr history
      cases pathPrefix with
      | root =>
          refine le_trans (prEvent_mono _ _ _ ?_) (h₁ a cont (.root _) hr ⟨⟩)
          rintro ch ⟨hbad, hgood⟩
          exact ⟨hbad, appendToFun_root
            (protocol₂ := fun path => protocol₂ ⟨roles.toFunB a ch, path⟩)
            (validMid := fun stmt tr => validMid stmt ⟨ch, tr⟩)
            (Lmid := fun tr => Lmid ⟨ch, tr⟩)
            (validOutput := fun stmt tr => validOutput stmt ⟨ch, tr⟩)
            (F₁.child ch) (fun tr => F₂ ⟨ch, tr⟩) (fun tr => glue ⟨ch, tr⟩) stmt hgood⟩
      | down b tail =>
          rcases history with ⟨⟨x, rfl⟩, history⟩
          exact BoundedAt.append
            (protocol₂ := fun path => protocol₂ ⟨roles.toFunB a x, path⟩)
            (validMid := fun stmt tr => validMid stmt ⟨x, tr⟩)
            (Lmid := fun tr => Lmid ⟨x, tr⟩)
            (validOutput := fun stmt tr => validOutput stmt ⟨x, tr⟩)
            (F₁.child x) (fun tr => F₂ ⟨x, tr⟩) (fun tr => glue ⟨x, tr⟩)
            ⟨fun c => draw₁ ⟨.inr ⟨roles.toFunB a x, c.val⟩, c.property⟩⟩
            (fun path => draw₂ ⟨roles.toFunB a x, path⟩)
            (fun c => ε₁ ⟨.inr ⟨roles.toFunB a x, c.val⟩, c.property⟩)
            (fun path => ε₂ ⟨roles.toFunB a x, path⟩)
            stmt (h₁.child x) (fun tr => h₂ ⟨x, tr⟩) a' next' tail hr history

end append

end StateFunction

/-! ### Generic `rbrSoundnessUsing` composition -/

section GenericRbrSoundness

variable {StmtIn : Type}
  {protocol₁ : FreeM P Unit} {protocol₂ : Path protocol₁ → FreeM P Unit}
  {L₁ : Set StmtIn}
  {validMid : StmtIn → Generic.Transcript roles protocol₁ → Prop}
  {validOutput : StmtIn → Generic.Transcript roles (protocol₁.append protocol₂) → Prop}
  {draw₁ : QueryImpl (challengeSpec roles protocol₁) ProbComp}
  {draw₂ : (path : Path protocol₁) → QueryImpl (challengeSpec roles (protocol₂ path)) ProbComp}
  {ε₁ : ChallengeNode roles protocol₁ → ℝ≥0∞}
  {ε₂ : (path : Path protocol₁) → ChallengeNode roles (protocol₂ path) → ℝ≥0∞}

/-- Sequential composition of round-by-round soundness for any role assignment `roles` over
`protocol₁.append protocol₂`. The suffix stage `h₂ tr₁` may use a prefix-transcript-dependent
intermediate language `Lmid tr₁`, as long as `glue` guarantees that every statement in
`Lmid tr₁` makes `validMid` hold. -/
theorem rbrSoundnessUsing_append
    {Lmid : Generic.Transcript roles protocol₁ → Set StmtIn}
    (h₁ : rbrSoundnessUsing roles protocol₁ L₁ validMid draw₁ ε₁)
    (h₂ : ∀ tr₁, rbrSoundnessUsing roles (protocol₂ tr₁.path) (Lmid tr₁)
      (fun stmt tr₂ => validOutput stmt (Generic.Transcript.append protocol₁ protocol₂ tr₁ tr₂))
      (draw₂ tr₁.path) (ε₂ tr₁.path))
    (glue : ∀ tr₁ stmt, stmt ∈ Lmid tr₁ → validMid stmt tr₁) :
    rbrSoundnessUsing roles (protocol₁.append protocol₂) L₁ validOutput
      ⟨combineDraw roles protocol₁ protocol₂ draw₁ (fun path => draw₂ path)⟩
      (combineDraw (m := fun _ => ℝ≥0∞) roles protocol₁ protocol₂ ε₁ ε₂) := by
  obtain ⟨F₁, hF₁⟩ := h₁
  choose F₂ hF₂ using h₂
  refine ⟨StateFunction.append F₁ (fun tr₁ => (F₂ tr₁).extendToLanguage) glue, ?_⟩
  intro stmt hstmt
  exact StateFunction.BoundedAt.append F₁ (fun tr₁ => (F₂ tr₁).extendToLanguage) glue
    draw₁ draw₂ ε₁ ε₂ stmt (hF₁ stmt hstmt)
    (fun tr₁ => StateFunction.BoundedAt.extendToLanguage (hF₂ tr₁) stmt)

/-- Sequential composition of round-by-round soundness through a deterministic intermediate
statement `mid stmt tr₁ : T tr₁`. -/
theorem rbrSoundnessUsing_append_of_mid
    {T : Generic.Transcript roles protocol₁ → Type}
    (mid : (stmt : StmtIn) → (tr : Generic.Transcript roles protocol₁) → T tr)
    {Lmid : (tr₁ : Generic.Transcript roles protocol₁) → Set (T tr₁)}
    {validOutput₂ : (tr₁ : Generic.Transcript roles protocol₁) → T tr₁ →
      Generic.Transcript roles (protocol₂ tr₁.path) → Prop}
    (h₁ : rbrSoundnessUsing roles protocol₁ L₁ validMid draw₁ ε₁)
    (h₂ : ∀ tr₁, rbrSoundnessUsing roles (protocol₂ tr₁.path) (Lmid tr₁) (validOutput₂ tr₁)
      (draw₂ tr₁.path) (ε₂ tr₁.path))
    (glue : ∀ tr₁ stmt, mid stmt tr₁ ∈ Lmid tr₁ → validMid stmt tr₁)
    (hout : ∀ stmt tr₁ tr₂,
      validOutput stmt (Generic.Transcript.append protocol₁ protocol₂ tr₁ tr₂) →
      validOutput₂ tr₁ (mid stmt tr₁) tr₂) :
    rbrSoundnessUsing roles (protocol₁.append protocol₂) L₁ validOutput
      ⟨combineDraw roles protocol₁ protocol₂ draw₁ (fun path => draw₂ path)⟩
      (combineDraw (m := fun _ => ℝ≥0∞) roles protocol₁ protocol₂ ε₁ ε₂) := by
  refine rbrSoundnessUsing_append roles
    (Lmid := fun tr₁ => {stmt | mid stmt tr₁ ∈ Lmid tr₁}) h₁ ?_ glue
  intro tr₁
  obtain ⟨F, hF⟩ := h₂ tr₁
  refine ⟨F.comap (fun stmt => mid stmt tr₁) (fun stmt tr₂ h => hout stmt tr₁ tr₂ h), ?_⟩
  intro stmt hnot
  exact StateFunction.BoundedAt.comap (hF (mid stmt tr₁) hnot)

end GenericRbrSoundness

/-! ### Plain `Verifier.rbrSoundnessUsing_append` -/

section PlainVerifier

variable {ι σ : Type} [Nonempty σ] {StmtIn : Type} {ambient : OracleSpec ι}
  {protocol₁ : ProtocolSpec} {protocol₂ : Path protocol₁ → ProtocolSpec}
  {StmtOut U : Type}

/-- **Round-by-round soundness composes along `Verifier.append` (plain mode).** If `V₁` is
round-by-round sound from `inputLanguage` to `midOutLang`, and each `V₂ tr₁` is round-by-round
sound from `midInLang tr₁` to `outputLanguage`, then `V₁.append V₂` is round-by-round sound from
`inputLanguage` to `outputLanguage`, with the draws and errors combined by `combineDraw`.

* `accepted`: every output that `V₁` accepts on `(stmt, tr₁)`, under any oracle state, is
  `mid stmt tr₁`.
* `glue`: if `mid stmt tr₁` is in the second stage's language `midInLang tr₁`, it is in the first
  stage's output language `midOutLang`. -/
theorem Verifier.rbrSoundnessUsing_append
    (V₁ : Verifier ambient protocol₁ StmtIn StmtOut)
    (V₂ : (path : Path protocol₁) → Verifier ambient (protocol₂ path) StmtOut U)
    (impl : QueryImpl ambient (StateT σ ProbComp))
    {inputLanguage : Set StmtIn} {midOutLang : Set StmtOut}
    {midInLang : Transcript protocol₁ → Set StmtOut} {outputLanguage : Set U}
    {draw₁ : QueryImpl (challengeSpec plainRoles protocol₁) ProbComp}
    {draw₂ : (path : Path protocol₁) →
      QueryImpl (challengeSpec plainRoles (protocol₂ path)) ProbComp}
    {ε₁ : ChallengeNode plainRoles protocol₁ → ℝ≥0∞}
    {ε₂ : (path : Path protocol₁) → ChallengeNode plainRoles (protocol₂ path) → ℝ≥0∞}
    (mid : StmtIn → Transcript protocol₁ → StmtOut)
    (accepted : ∀ stmt tr state t final,
      (some t, final) ∈ support ((simulateQ impl (V₁.verify stmt tr).run).run state) →
      t = mid stmt tr)
    (h₁ : V₁.rbrSoundnessUsing impl inputLanguage midOutLang draw₁ ε₁)
    (h₂ : ∀ tr₁, (V₂ tr₁.path).rbrSoundnessUsing impl (midInLang tr₁) outputLanguage
      (draw₂ tr₁.path) (ε₂ tr₁.path))
    (glue : ∀ stmt tr₁, mid stmt tr₁ ∈ midInLang tr₁ → mid stmt tr₁ ∈ midOutLang) :
    (V₁.append V₂).rbrSoundnessUsing impl inputLanguage outputLanguage
      ⟨combineDraw plainRoles protocol₁ protocol₂ draw₁ (fun path => draw₂ path)⟩
      (combineDraw (m := fun _ => ℝ≥0∞) plainRoles protocol₁ protocol₂ ε₁ ε₂) := by
  let gate := fun tr₁ stmt => V₁.validAcceptance impl stmt tr₁ {t | t = mid stmt tr₁}
  have decompose : ∀ stmt tr₁ tr₂,
      (V₁.append V₂).validAcceptance impl stmt
        (Generic.Transcript.append protocol₁ protocol₂ tr₁ tr₂) outputLanguage →
      gate tr₁ stmt ∧ (V₂ tr₁.path).validAcceptance impl (mid stmt tr₁) tr₂ outputLanguage := by
    intro stmt tr₁ tr₂ h
    obtain ⟨state, t, between, out, final, original, hp, hs, he, ho⟩ :=
      V₁.validAcceptance_append V₂ impl stmt tr₁ tr₂ outputLanguage h
    obtain rfl := accepted stmt tr₁ state t between hp
    refine ⟨(Verifier.validAcceptance_iff_support ..).mpr ⟨state, _, between, hp, rfl⟩,
      (Verifier.validAcceptance_iff_support ..).mpr ⟨between, out, final, hs, ?_⟩⟩
    cases he
    exact ho
  refine Interactive.rbrSoundnessUsing_append plainRoles
    (Lmid := fun tr₁ => {stmt | gate tr₁ stmt ∧ mid stmt tr₁ ∈ midInLang tr₁}) h₁ ?_ ?_
  · intro tr₁
    obtain ⟨F, hF⟩ := h₂ tr₁
    let Fext := F.extendToLanguage
    let G := Fext.comap (fun stmt => mid stmt tr₁) (fun stmt tr₂ h => (decompose stmt tr₁ tr₂ h).2)
    refine ⟨G.condition (gate tr₁) (fun stmt tr₂ h => ⟨(decompose stmt tr₁ tr₂ h).1, h⟩), ?_⟩
    intro stmt _
    exact StateFunction.BoundedAt.condition
      (StateFunction.BoundedAt.comap (StateFunction.BoundedAt.extendToLanguage hF (mid stmt tr₁)))
  · rintro tr₁ stmt ⟨hg, hmid⟩
    obtain ⟨state, t, final, hp, rfl⟩ := (Verifier.validAcceptance_iff_support ..).mp hg
    exact (Verifier.validAcceptance_iff_support ..).mpr
      ⟨state, mid stmt tr₁, final, hp, glue stmt tr₁ hmid⟩

/-- `Verifier.rbrSoundnessUsing_append` when `V₁.verify` returns `pure (mid stmt tr)` without
ambient effects. -/
theorem Verifier.rbrSoundnessUsing_append_of_pure
    (V₁ : Verifier ambient protocol₁ StmtIn StmtOut)
    (V₂ : (path : Path protocol₁) → Verifier ambient (protocol₂ path) StmtOut U)
    (impl : QueryImpl ambient (StateT σ ProbComp))
    {inputLanguage : Set StmtIn} {midOutLang : Set StmtOut}
    {midInLang : Transcript protocol₁ → Set StmtOut} {outputLanguage : Set U}
    {draw₁ : QueryImpl (challengeSpec plainRoles protocol₁) ProbComp}
    {draw₂ : (path : Path protocol₁) →
      QueryImpl (challengeSpec plainRoles (protocol₂ path)) ProbComp}
    {ε₁ : ChallengeNode plainRoles protocol₁ → ℝ≥0∞}
    {ε₂ : (path : Path protocol₁) → ChallengeNode plainRoles (protocol₂ path) → ℝ≥0∞}
    (mid : StmtIn → Transcript protocol₁ → StmtOut)
    (decision : ∀ stmt tr, V₁.verify stmt tr = pure (mid stmt tr))
    (h₁ : V₁.rbrSoundnessUsing impl inputLanguage midOutLang draw₁ ε₁)
    (h₂ : ∀ tr₁, (V₂ tr₁.path).rbrSoundnessUsing impl (midInLang tr₁) outputLanguage
      (draw₂ tr₁.path) (ε₂ tr₁.path))
    (glue : ∀ stmt tr₁, mid stmt tr₁ ∈ midInLang tr₁ → mid stmt tr₁ ∈ midOutLang) :
    (V₁.append V₂).rbrSoundnessUsing impl inputLanguage outputLanguage
      ⟨combineDraw plainRoles protocol₁ protocol₂ draw₁ (fun path => draw₂ path)⟩
      (combineDraw (m := fun _ => ℝ≥0∞) plainRoles protocol₁ protocol₂ ε₁ ε₂) := by
  refine Verifier.rbrSoundnessUsing_append V₁ V₂ impl mid ?_ h₁ h₂ glue
  intro stmt tr state t final h
  rw [decision] at h
  simp only [OptionT.run_pure, simulateQ_pure, StateT.run_pure, _root_.support_pure,
    Set.mem_singleton_iff, Prod.mk.injEq, Option.some.injEq] at h
  exact h.1

end PlainVerifier

/-! ### Oracle `OracleVerifier.rbrSoundnessUsing_append` and `rbrKnowledgeSoundnessUsing_append` -/

section OracleVerifierComposition

variable {StmtIn : Type} {protocol₁ : OracleProtocolSpec}
    {protocol₂ : Path protocol₁ → OracleProtocolSpec}
  {StmtMid StmtOut : Type} {inputOracles middle outputOracles : OracleBundle}

private theorem oracle_decompose_append
    (V₁ : OracleVerifier protocol₁ StmtIn StmtMid inputOracles middle)
    (V₂ : (path : Path protocol₁) → OracleVerifier (protocol₂ path) StmtMid StmtOut
      middle outputOracles)
    (compatible : V₁.OutputCompatibility V₂) (acc₁ : V₁.Accepts)
    (stmt : StmtIn × inputOracles.Data) (tr₁ : OracleTranscript protocol₁)
    (tr₂ : OracleTranscript (protocol₂ tr₁.path))
    (outputLanguage : Set (OracleVerifier.Output StmtOut outputOracles))
    (h : (V₁.append V₂ compatible).validAcceptance stmt
      (Generic.Transcript.append protocol₁ protocol₂ tr₁ tr₂) outputLanguage) :
    V₁.validAcceptance stmt tr₁ {y | y = acc₁.claim stmt tr₁} ∧
      (V₂ tr₁.path).validAcceptance (acc₁.claim stmt tr₁) tr₂ outputLanguage := by
  obtain ⟨out, hr, ho⟩ := (OracleVerifier.validAcceptance_iff_verifyWith ..).mp h
  change (V₁.append V₂ compatible).verifyOn stmt.1 stmt.2
      (Generic.Transcript.append protocol₁ protocol₂ tr₁ tr₂) = some out at hr
  rw [OracleVerifier.append_verifyOn] at hr
  obtain ⟨mid, hp, hs⟩ := Option.bind_eq_some_iff.mp hr
  have hmid : mid = (acc₁.claim stmt tr₁).1 := acc₁.eq_claim stmt tr₁ mid hp
  have hout :
      (V₁.append V₂ compatible).outputOn stmt.1 stmt.2
          (Generic.Transcript.append protocol₁ protocol₂ tr₁ tr₂) =
        (V₂ tr₁.path).outputOn (acc₁.claim stmt tr₁).1 (acc₁.claim stmt tr₁).2 tr₂ := by
    rw [OracleVerifier.append_outputOn V₁ V₂ compatible stmt.1 stmt.2 tr₁ tr₂ mid hp, hmid]
    rfl
  refine ⟨(OracleVerifier.validAcceptance_iff_verifyWith ..).mpr ⟨mid, hp, ?_⟩,
    (OracleVerifier.validAcceptance_iff_verifyWith ..).mpr ⟨out, ?_, ?_⟩⟩
  · change (mid, V₁.outputOn stmt.1 stmt.2 tr₁) = acc₁.claim stmt tr₁
    rw [hmid]
    rfl
  · change (V₂ tr₁.path).verifyOn (acc₁.claim stmt tr₁).1 (acc₁.claim stmt tr₁).2 tr₂ = some out
    rw [← hmid]
    exact hs
  · change (out, (V₂ tr₁.path).outputOn (acc₁.claim stmt tr₁).1 (acc₁.claim stmt tr₁).2 tr₂) ∈
      outputLanguage
    rw [← hout]
    exact ho

/-- **Round-by-round soundness composes along `OracleVerifier.append` (oracle mode).** If `V₁` is
round-by-round sound from `inputLanguage` to `midLanguage`, and each `V₂ path` is round-by-round
sound from `midLanguage` to `outputLanguage`, then `V₁.append V₂ compatible` is round-by-round
sound from `inputLanguage` to `outputLanguage`, with the draws and errors combined by
`combineDraw`. The certificate `acc₁ : V₁.Accepts` names the output that `V₁` accepts on each
first transcript. -/
theorem OracleVerifier.rbrSoundnessUsing_append
    (V₁ : OracleVerifier protocol₁ StmtIn StmtMid inputOracles middle)
    (V₂ : (path : Path protocol₁) → OracleVerifier (protocol₂ path) StmtMid StmtOut
      middle outputOracles)
    (compatible : V₁.OutputCompatibility V₂) (acc₁ : V₁.Accepts)
    {inputLanguage : Set (StmtIn × inputOracles.Data)}
    {midLanguage : Set (OracleVerifier.Output StmtMid middle)}
    {outputLanguage : Set (OracleVerifier.Output StmtOut outputOracles)}
    {draw₁ : QueryImpl (challengeSpec oracleRoles protocol₁) ProbComp}
    {draw₂ : (path : Path protocol₁) →
      QueryImpl (challengeSpec oracleRoles (protocol₂ path)) ProbComp}
    {ε₁ : ChallengeNode oracleRoles protocol₁ → ℝ≥0∞}
    {ε₂ : (path : Path protocol₁) → ChallengeNode oracleRoles (protocol₂ path) → ℝ≥0∞}
    (h₁ : V₁.rbrSoundnessUsing inputLanguage midLanguage draw₁ ε₁)
    (h₂ : ∀ path, (V₂ path).rbrSoundnessUsing midLanguage outputLanguage (draw₂ path) (ε₂ path)) :
    (V₁.append V₂ compatible).rbrSoundnessUsing inputLanguage outputLanguage
      ⟨combineDraw oracleRoles protocol₁ protocol₂ draw₁ (fun path => draw₂ path)⟩
      (combineDraw (m := fun _ => ℝ≥0∞) oracleRoles protocol₁ protocol₂ ε₁ ε₂) := by
  rw [OracleVerifier.rbrSoundnessUsing_iff] at h₁ ⊢
  let gate (tr₁ : OracleTranscript protocol₁) (stmt : StmtIn × inputOracles.Data) : Prop :=
    V₁.validAcceptance stmt tr₁ {y | y = acc₁.claim stmt tr₁}
  refine Interactive.rbrSoundnessUsing_append oracleRoles
    (Lmid := fun tr₁ => {stmt | gate tr₁ stmt ∧ acc₁.claim stmt tr₁ ∈ midLanguage})
    h₁ ?_ ?_
  · intro tr₁
    obtain ⟨F, hF⟩ := (OracleVerifier.rbrSoundnessUsing_iff ..).mp (h₂ tr₁.path)
    let Fext := F.extendToLanguage
    let G := Fext.comap (fun stmt => acc₁.claim stmt tr₁)
      (fun stmt tr₂ h => (oracle_decompose_append V₁ V₂ compatible acc₁ stmt tr₁ tr₂
        outputLanguage h).2)
    refine ⟨G.condition (gate tr₁) (fun stmt tr₂ h =>
      ⟨(oracle_decompose_append V₁ V₂ compatible acc₁ stmt tr₁ tr₂ outputLanguage h).1, h⟩), ?_⟩
    intro stmt _
    exact StateFunction.BoundedAt.condition
      (StateFunction.BoundedAt.comap
        (StateFunction.BoundedAt.extendToLanguage hF (acc₁.claim stmt tr₁)))
  · rintro tr₁ stmt ⟨hg, hmid⟩
    obtain ⟨y, hy, rfl⟩ := hg
    exact ⟨acc₁.claim stmt tr₁, hy, hmid⟩

/-- A valid output of the composed oracle verifier splits at the seam. `V₁` accepts the first
transcript `tr₁` with the claim `acc₁.claim stmt tr₁`, and `V₂ tr₁.path` accepts `tr₂` from that
claim with an output satisfying `relOut₂` at the output witness `outWitness stmt tr₁ tr₂ w`, if
`hout` carries `relOut` to `relOut₂`. -/
theorem OracleVerifier.validAcceptance_append_split
    {W : (StmtIn × inputOracles.Data) → OracleTranscript (protocol₁.append protocol₂) → Type}
    {W₂ : (path : Path protocol₁) → OracleVerifier.Output StmtMid middle →
      OracleTranscript (protocol₂ path) → Type}
    (V₁ : OracleVerifier protocol₁ StmtIn StmtMid inputOracles middle)
    (V₂ : (path : Path protocol₁) → OracleVerifier (protocol₂ path) StmtMid StmtOut
      middle outputOracles)
    (compatible : V₁.OutputCompatibility V₂) (acc₁ : V₁.Accepts)
    {relOut₂ : (path : Path protocol₁) → (t : OracleVerifier.Output StmtMid middle) →
      (tr₂ : OracleTranscript (protocol₂ path)) →
      OracleVerifier.Output StmtOut outputOracles → W₂ path t tr₂ → Prop}
    {relOut : (stmt : StmtIn × inputOracles.Data) →
      (tr : OracleTranscript (protocol₁.append protocol₂)) →
      OracleVerifier.Output StmtOut outputOracles → W stmt tr → Prop}
    (outWitness : ∀ stmt tr₁ tr₂,
      W stmt (Generic.Transcript.append protocol₁ protocol₂ tr₁ tr₂) →
      W₂ tr₁.path (acc₁.claim stmt tr₁) tr₂)
    (hout : ∀ stmt tr₁ tr₂ out w,
      relOut stmt (Generic.Transcript.append protocol₁ protocol₂ tr₁ tr₂) out w →
      relOut₂ tr₁.path (acc₁.claim stmt tr₁) tr₂ out (outWitness stmt tr₁ tr₂ w))
    (stmt : StmtIn × inputOracles.Data) (tr₁ : OracleTranscript protocol₁)
    (tr₂ : OracleTranscript (protocol₂ tr₁.path))
    (w : W stmt (Generic.Transcript.append protocol₁ protocol₂ tr₁ tr₂))
    (h : (V₁.append V₂ compatible).validAcceptance stmt
      (Generic.Transcript.append protocol₁ protocol₂ tr₁ tr₂)
      {out | relOut stmt (Generic.Transcript.append protocol₁ protocol₂ tr₁ tr₂) out w}) :
    V₁.validAcceptance stmt tr₁ {y | y = acc₁.claim stmt tr₁} ∧
      (V₂ tr₁.path).validAcceptance (acc₁.claim stmt tr₁) tr₂
        {out | relOut₂ tr₁.path (acc₁.claim stmt tr₁) tr₂ out (outWitness stmt tr₁ tr₂ w)} := by
  have hd := oracle_decompose_append V₁ V₂ compatible acc₁ stmt tr₁ tr₂ _ h
  refine ⟨hd.1, ?_⟩
  obtain ⟨out, hs, ho⟩ := (OracleVerifier.validAcceptance_iff_verifyWith ..).mp hd.2
  exact (OracleVerifier.validAcceptance_iff_verifyWith ..).mpr
    ⟨out, hs, hout stmt tr₁ tr₂ _ w ho⟩

namespace OracleVerifier

section appendKnowledge

variable {WitIn : (StmtIn × inputOracles.Data) → Type}
  {Wmid : (StmtIn × inputOracles.Data) → OracleTranscript protocol₁ → Type}
  {WitIn₂ : OracleVerifier.Output StmtMid middle → Type}
  {W : (StmtIn × inputOracles.Data) → OracleTranscript (protocol₁.append protocol₂) → Type}
  {W₂ : (path : Path protocol₁) → OracleVerifier.Output StmtMid middle →
    OracleTranscript (protocol₂ path) → Type}
  (V₁ : OracleVerifier protocol₁ StmtIn StmtMid inputOracles middle)
  (V₂ : (path : Path protocol₁) → OracleVerifier (protocol₂ path) StmtMid StmtOut
    middle outputOracles)
  (compatible : V₁.OutputCompatibility V₂) (acc₁ : V₁.Accepts)
  {relIn : (stmt : StmtIn × inputOracles.Data) → WitIn stmt → Prop}
  {relOut₁ : (stmt : StmtIn × inputOracles.Data) → (tr : OracleTranscript protocol₁) →
    OracleVerifier.Output StmtMid middle → Wmid stmt tr → Prop}
  {relMid : (t : OracleVerifier.Output StmtMid middle) → WitIn₂ t → Prop}
  {relOut₂ : (path : Path protocol₁) → (t : OracleVerifier.Output StmtMid middle) →
    (tr₂ : OracleTranscript (protocol₂ path)) →
    OracleVerifier.Output StmtOut outputOracles → W₂ path t tr₂ → Prop}
  {relOut : (stmt : StmtIn × inputOracles.Data) →
    (tr : OracleTranscript (protocol₁.append protocol₂)) →
    OracleVerifier.Output StmtOut outputOracles → W stmt tr → Prop}
  (midWitness : ∀ stmt tr₁, WitIn₂ (acc₁.claim stmt tr₁) → Wmid stmt tr₁)
  (outWitness : ∀ stmt tr₁ tr₂,
    W stmt (Generic.Transcript.append protocol₁ protocol₂ tr₁ tr₂) →
    W₂ tr₁.path (acc₁.claim stmt tr₁) tr₂)

/-- **The suffix state function of a composed oracle verifier**, after the first transcript
`tr₁`: the state function `F₂` of `V₂ tr₁.path`, pulled back along the accepted claim
`acc₁.claim stmt tr₁` and the witness maps `midWitness` and `outWitness`
(`Interactive.KnowledgeStateFunction.comap`), and conditioned on `V₁` accepting `tr₁` with that
claim (`KnowledgeStateFunction.condition`). -/
def appendSuffixKnowledgeStateFunction
    (F₂ : ∀ path, (V₂ path).KnowledgeStateFunction relMid (relOut₂ path))
    (hout : ∀ stmt tr₁ tr₂ out w,
      relOut stmt (Generic.Transcript.append protocol₁ protocol₂ tr₁ tr₂) out w →
      relOut₂ tr₁.path (acc₁.claim stmt tr₁) tr₂ out (outWitness stmt tr₁ tr₂ w))
    (tr₁ : OracleTranscript protocol₁) :
    Interactive.KnowledgeStateFunction oracleRoles (protocol₂ tr₁.path) (StmtIn × inputOracles.Data)
      (fun stmt tr₂ => W stmt (Generic.Transcript.append protocol₁ protocol₂ tr₁ tr₂))
      (fun stmt => Wmid stmt tr₁)
      (fun stmt w => V₁.validAcceptance stmt tr₁ {y | y = acc₁.claim stmt tr₁} ∧
        ∃ v, relMid (acc₁.claim stmt tr₁) v ∧ midWitness stmt tr₁ v = w)
      (fun stmt tr₂ w => (V₁.append V₂ compatible).validAcceptance stmt
        (Generic.Transcript.append protocol₁ protocol₂ tr₁ tr₂)
        {out | relOut stmt (Generic.Transcript.append protocol₁ protocol₂ tr₁ tr₂) out w}) :=
  (Interactive.KnowledgeStateFunction.comap (fun stmt => acc₁.claim stmt tr₁) (F₂ tr₁.path)
    (fun stmt => midWitness stmt tr₁) (fun stmt tr₂ => outWitness stmt tr₁ tr₂)
    fun stmt tr₂ w h =>
      (validAcceptance_append_split V₁ V₂ compatible acc₁ outWitness hout stmt tr₁ tr₂ w h).2)
    |>.condition (fun stmt => V₁.validAcceptance stmt tr₁ {y | y = acc₁.claim stmt tr₁})
      fun stmt tr₂ w h =>
        ⟨(validAcceptance_append_split V₁ V₂ compatible acc₁ outWitness hout stmt tr₁ tr₂ w h).1,
          h⟩

/-- At the seam, a true root state of the suffix state function extracts a valid output witness of
`V₁`: the root map gives `midWitness stmt tr₁ v` for an input witness `v` of `relMid` at the
accepted claim, and `glue` makes it satisfy `relOut₁`. -/
theorem appendSuffixKnowledgeStateFunction_seam
    (F₂ : ∀ path, (V₂ path).KnowledgeStateFunction relMid (relOut₂ path))
    (glue : ∀ stmt tr₁ w, relMid (acc₁.claim stmt tr₁) w →
      relOut₁ stmt tr₁ (acc₁.claim stmt tr₁) (midWitness stmt tr₁ w))
    (hout : ∀ stmt tr₁ tr₂ out w,
      relOut stmt (Generic.Transcript.append protocol₁ protocol₂ tr₁ tr₂) out w →
      relOut₂ tr₁.path (acc₁.claim stmt tr₁) tr₂ out (outWitness stmt tr₁ tr₂ w))
    (tr₁ : OracleTranscript protocol₁) (stmt : StmtIn × inputOracles.Data)
    (w : (appendSuffixKnowledgeStateFunction V₁ V₂ compatible acc₁ midWitness outWitness F₂ hout
      tr₁).Witness stmt (.root _) ⟨⟩)
    (h : (appendSuffixKnowledgeStateFunction V₁ V₂ compatible acc₁ midWitness outWitness F₂ hout
      tr₁).toFun stmt (.root _) ⟨⟩ w) :
    ∃ wit, (appendSuffixKnowledgeStateFunction V₁ V₂ compatible acc₁ midWitness outWitness F₂ hout
      tr₁).extractRoot stmt w = some wit ∧
      V₁.validAcceptance stmt tr₁ {out | relOut₁ stmt tr₁ out wit} := by
  obtain ⟨wit, he, hg, v, hv, rfl⟩ :=
    (appendSuffixKnowledgeStateFunction V₁ V₂ compatible acc₁ midWitness outWitness F₂ hout
      tr₁).emptyTranscript stmt w h
  obtain ⟨y, hy, rfl⟩ := hg
  exact ⟨_, he, acc₁.claim stmt tr₁, hy, glue stmt tr₁ v hv⟩

/-- **The knowledge state function of a composed oracle verifier.** From a state function `F₁` of
`V₁` and state functions `F₂ path` of `V₂ path`, this is
`Interactive.KnowledgeStateFunction.append` of `F₁` and the suffix state functions
`appendSuffixKnowledgeStateFunction`. Before the seam it extracts with `F₁`, after it with
`F₂ tr₁.path` at the accepted claim, and at the seam it maps the suffix input witness to a prefix
output witness with `midWitness`. -/
def appendKnowledgeStateFunction
    (F₁ : V₁.KnowledgeStateFunction relIn relOut₁)
    (F₂ : ∀ path, (V₂ path).KnowledgeStateFunction relMid (relOut₂ path))
    (glue : ∀ stmt tr₁ w, relMid (acc₁.claim stmt tr₁) w →
      relOut₁ stmt tr₁ (acc₁.claim stmt tr₁) (midWitness stmt tr₁ w))
    (hout : ∀ stmt tr₁ tr₂ out w,
      relOut stmt (Generic.Transcript.append protocol₁ protocol₂ tr₁ tr₂) out w →
      relOut₂ tr₁.path (acc₁.claim stmt tr₁) tr₂ out (outWitness stmt tr₁ tr₂ w)) :
    (V₁.append V₂ compatible).KnowledgeStateFunction relIn relOut :=
  Interactive.KnowledgeStateFunction.append F₁
    (appendSuffixKnowledgeStateFunction V₁ V₂ compatible acc₁ midWitness outWitness F₂ hout)
    (appendSuffixKnowledgeStateFunction_seam V₁ V₂ compatible acc₁ midWitness outWitness F₂ glue
      hout)

/-- **The composed state function is bounded at a statement** with the combined draws and errors,
if `F₁` is bounded at `stmt` and, after every first transcript `tr₁`, the state function
`F₂ tr₁.path` is bounded at the intermediate claim `acc₁.claim stmt tr₁`. This claim is
defined even when a prefix check fails. -/
theorem boundedAt_appendKnowledgeStateFunction
    (F₁ : V₁.KnowledgeStateFunction relIn relOut₁)
    (F₂ : ∀ path, (V₂ path).KnowledgeStateFunction relMid (relOut₂ path))
    (glue : ∀ stmt tr₁ w, relMid (acc₁.claim stmt tr₁) w →
      relOut₁ stmt tr₁ (acc₁.claim stmt tr₁) (midWitness stmt tr₁ w))
    (hout : ∀ stmt tr₁ tr₂ out w,
      relOut stmt (Generic.Transcript.append protocol₁ protocol₂ tr₁ tr₂) out w →
      relOut₂ tr₁.path (acc₁.claim stmt tr₁) tr₂ out (outWitness stmt tr₁ tr₂ w))
    {draw₁ : QueryImpl (challengeSpec oracleRoles protocol₁) ProbComp}
    {draw₂ : (path : Path protocol₁) →
      QueryImpl (challengeSpec oracleRoles (protocol₂ path)) ProbComp}
    {ε₁ : ChallengeNode oracleRoles protocol₁ → ℝ≥0∞}
    {ε₂ : (path : Path protocol₁) → ChallengeNode oracleRoles (protocol₂ path) → ℝ≥0∞}
    (stmt : StmtIn × inputOracles.Data)
    (h₁ : Interactive.KnowledgeStateFunction.BoundedAt F₁ draw₁ ε₁ stmt)
    (h₂ : ∀ tr₁ : OracleTranscript protocol₁, Interactive.KnowledgeStateFunction.BoundedAt
      (F₂ tr₁.path) (draw₂ tr₁.path) (ε₂ tr₁.path) (acc₁.claim stmt tr₁)) :
    Interactive.KnowledgeStateFunction.BoundedAt
      (appendKnowledgeStateFunction V₁ V₂ compatible acc₁ midWitness outWitness F₁ F₂ glue hout)
      ⟨combineDraw oracleRoles protocol₁ protocol₂ draw₁ (fun path => draw₂ path)⟩
      (combineDraw (m := fun _ => ℝ≥0∞) oracleRoles protocol₁ protocol₂ ε₁ ε₂) stmt :=
  Interactive.KnowledgeStateFunction.BoundedAt.append _ stmt h₁ fun tr₁ => by
    unfold appendSuffixKnowledgeStateFunction
    exact Interactive.KnowledgeStateFunction.BoundedAtPrefixDraw.condition
      (Interactive.KnowledgeStateFunction.BoundedAtPrefixDraw.comap (h₂ tr₁))

/-- **The composed state function is locally bounded** with the combined draws and errors, if `F₁`
and every `F₂ path` are locally bounded. -/
theorem locallyBounded_appendKnowledgeStateFunction
    (F₁ : V₁.KnowledgeStateFunction relIn relOut₁)
    (F₂ : ∀ path, (V₂ path).KnowledgeStateFunction relMid (relOut₂ path))
    (glue : ∀ stmt tr₁ w, relMid (acc₁.claim stmt tr₁) w →
      relOut₁ stmt tr₁ (acc₁.claim stmt tr₁) (midWitness stmt tr₁ w))
    (hout : ∀ stmt tr₁ tr₂ out w,
      relOut stmt (Generic.Transcript.append protocol₁ protocol₂ tr₁ tr₂) out w →
      relOut₂ tr₁.path (acc₁.claim stmt tr₁) tr₂ out (outWitness stmt tr₁ tr₂ w))
    {draw₁ : QueryImpl (challengeSpec oracleRoles protocol₁) ProbComp}
    {draw₂ : (path : Path protocol₁) →
      QueryImpl (challengeSpec oracleRoles (protocol₂ path)) ProbComp}
    {ε₁ : ChallengeNode oracleRoles protocol₁ → ℝ≥0∞}
    {ε₂ : (path : Path protocol₁) → ChallengeNode oracleRoles (protocol₂ path) → ℝ≥0∞}
    (h₁ : Interactive.KnowledgeStateFunction.LocallyBounded F₁ draw₁ ε₁)
    (h₂ : ∀ path, Interactive.KnowledgeStateFunction.LocallyBounded (F₂ path) (draw₂ path)
      (ε₂ path)) :
    Interactive.KnowledgeStateFunction.LocallyBounded
      (appendKnowledgeStateFunction V₁ V₂ compatible acc₁ midWitness outWitness F₁ F₂ glue hout)
      ⟨combineDraw oracleRoles protocol₁ protocol₂ draw₁ (fun path => draw₂ path)⟩
      (combineDraw (m := fun _ => ℝ≥0∞) oracleRoles protocol₁ protocol₂ ε₁ ε₂) := fun stmt =>
  boundedAt_appendKnowledgeStateFunction V₁ V₂ compatible acc₁ midWitness outWitness F₁ F₂ glue
    hout stmt (h₁ stmt) fun tr₁ => h₂ tr₁.path _

end appendKnowledge

end OracleVerifier

/-- Sequential composition of `OracleVerifier.rbrKnowledgeSoundnessUsing` along
`V₁.append V₂ compatible`, using `acc₁ : V₁.Accepts` to identify the unique intermediate accepted
claim if `V₁` accepts. -/
theorem OracleVerifier.rbrKnowledgeSoundnessUsing_append
    {WitIn : (StmtIn × inputOracles.Data) → Type}
    {Wmid : (StmtIn × inputOracles.Data) → OracleTranscript protocol₁ → Type}
    {WitIn₂ : OracleVerifier.Output StmtMid middle → Type}
    {W : (StmtIn × inputOracles.Data) → OracleTranscript (protocol₁.append protocol₂) → Type}
    {W₂ : (path : Path protocol₁) → OracleVerifier.Output StmtMid middle →
      OracleTranscript (protocol₂ path) → Type}
    (V₁ : OracleVerifier protocol₁ StmtIn StmtMid inputOracles middle)
    (V₂ : (path : Path protocol₁) → OracleVerifier (protocol₂ path) StmtMid StmtOut
      middle outputOracles)
    (compatible : V₁.OutputCompatibility V₂) (acc₁ : V₁.Accepts)
    {relIn : (stmt : StmtIn × inputOracles.Data) → WitIn stmt → Prop}
    {relOut₁ : (stmt : StmtIn × inputOracles.Data) → (tr : OracleTranscript protocol₁) →
      OracleVerifier.Output StmtMid middle → Wmid stmt tr → Prop}
    {relMid : (t : OracleVerifier.Output StmtMid middle) → WitIn₂ t → Prop}
    {relOut₂ : (path : Path protocol₁) → (t : OracleVerifier.Output StmtMid middle) →
      (tr₂ : OracleTranscript (protocol₂ path)) →
      OracleVerifier.Output StmtOut outputOracles → W₂ path t tr₂ → Prop}
    {relOut : (stmt : StmtIn × inputOracles.Data) →
      (tr : OracleTranscript (protocol₁.append protocol₂)) →
      OracleVerifier.Output StmtOut outputOracles → W stmt tr → Prop}
    {draw₁ : QueryImpl (challengeSpec oracleRoles protocol₁) ProbComp}
    {draw₂ : (path : Path protocol₁) →
      QueryImpl (challengeSpec oracleRoles (protocol₂ path)) ProbComp}
    {ε₁ : ChallengeNode oracleRoles protocol₁ → ℝ≥0∞}
    {ε₂ : (path : Path protocol₁) → ChallengeNode oracleRoles (protocol₂ path) → ℝ≥0∞}
    (midWitness : ∀ stmt tr₁, WitIn₂ (acc₁.claim stmt tr₁) → Wmid stmt tr₁)
    (outWitness : ∀ stmt tr₁ tr₂,
      W stmt (Generic.Transcript.append protocol₁ protocol₂ tr₁ tr₂) →
      W₂ tr₁.path (acc₁.claim stmt tr₁) tr₂)
    (h₁ : V₁.rbrKnowledgeSoundnessUsing relIn relOut₁ draw₁ ε₁)
    (h₂ : ∀ path, (V₂ path).rbrKnowledgeSoundnessUsing relMid (relOut₂ path)
      (draw₂ path) (ε₂ path))
    (glue : ∀ stmt tr₁ w, relMid (acc₁.claim stmt tr₁) w →
      relOut₁ stmt tr₁ (acc₁.claim stmt tr₁) (midWitness stmt tr₁ w))
    (hout : ∀ stmt tr₁ tr₂ out w,
      relOut stmt (Generic.Transcript.append protocol₁ protocol₂ tr₁ tr₂) out w →
      relOut₂ tr₁.path (acc₁.claim stmt tr₁) tr₂ out (outWitness stmt tr₁ tr₂ w)) :
    (V₁.append V₂ compatible).rbrKnowledgeSoundnessUsing relIn relOut
      ⟨combineDraw oracleRoles protocol₁ protocol₂ draw₁ (fun path => draw₂ path)⟩
      (combineDraw (m := fun _ => ℝ≥0∞) oracleRoles protocol₁ protocol₂ ε₁ ε₂) := by
  obtain ⟨F₁, hF₁⟩ := (V₁.rbrKnowledgeSoundnessUsing_iff_exists_locallyBounded ..).mp h₁
  choose F₂ hF₂ using fun path =>
    ((V₂ path).rbrKnowledgeSoundnessUsing_iff_exists_locallyBounded ..).mp (h₂ path)
  exact ((V₁.append V₂ compatible).rbrKnowledgeSoundnessUsing_iff_exists_locallyBounded ..).mpr
    ⟨appendKnowledgeStateFunction V₁ V₂ compatible acc₁ midWitness outWitness F₁ F₂ glue hout,
      locallyBounded_appendKnowledgeStateFunction V₁ V₂ compatible acc₁ midWitness
        outWitness F₁ F₂ glue hout hF₁ hF₂⟩

end OracleVerifierComposition

/-! ### `StageChain.Composed` RBR soundness and RBR knowledge soundness -/

/-! ### Challenges along a chain -/

/-- Every path of a chain with a first stage meets at most `k₁ + k₂` challenges, if every path of
the first stage meets at most `k₁` and every path of the rest at most `k₂`, whatever the path of
the first stage. This covers `StageChain.Composed.cons`, `consFree` and `lift`. -/
theorem StageChain.card_challengeNodesOn_cons_le {StmtIn : Type} {B : OracleBundle}
    {protocol : OracleProtocolSpec} {StmtMid StmtOut : Type} {middle outputOracles : OracleBundle}
    (V : OracleVerifier protocol StmtIn StmtMid B middle)
    (draw : (c : ChallengeNode oracleRoles protocol) →
      ProbComp (challengeSpec oracleRoles protocol c))
    (rest : (path : Path protocol) → StageChain StmtMid middle StmtOut outputOracles)
    {k₁ k₂ : ℕ} (h₁ : ∀ path, (challengeNodesOn oracleRoles protocol path).card ≤ k₁)
    (h₂ : ∀ path₁ path, (challengeNodesOn oracleRoles (rest path₁).protocolSpec path).card ≤ k₂)
    (path : Path (StageChain.cons protocol V draw rest).protocolSpec) :
    (challengeNodesOn oracleRoles (StageChain.cons protocol V draw rest).protocolSpec path).card ≤
      k₁ + k₂ :=
  (card_challengeNodesOn_append (roles := oracleRoles) protocol
    (fun path => (rest path).protocolSpec) path).trans_le (add_le_add (h₁ _) (h₂ _ _))

/-- Every path of an appended chain meets at most `k₁ + k₂` challenges, if every path of `c₁` meets
at most `k₁` and every path of `c₂` at most `k₂`. -/
theorem StageChain.Composed.card_challengeNodesOn_append_le {StmtIn StmtMid StmtOut : Type}
    {B middle outputOracles : OracleBundle} (c₁ : StageChain.Composed StmtIn B StmtMid middle)
    (c₂ : StageChain.Composed StmtMid middle StmtOut outputOracles) {k₁ k₂ : ℕ}
    (h₁ : ∀ path, (challengeNodesOn oracleRoles c₁.chain.protocolSpec path).card ≤ k₁)
    (h₂ : ∀ path, (challengeNodesOn oracleRoles c₂.chain.protocolSpec path).card ≤ k₂)
    (path : Path (c₁.append c₂).chain.protocolSpec) :
    (challengeNodesOn oracleRoles (c₁.append c₂).chain.protocolSpec path).card ≤ k₁ + k₂ :=
  StageChain.card_challengeNodesOn_cons_le c₁.verifier c₁.chain.draw (fun _ => c₂.chain) h₁
    (fun _ => h₂) path

/-- **Round-by-round soundness of every stage of a chain.**
`StageChain.RbrSoundnessStages finalLang c L` gives, for each stage of the chain `c`, its input
language, an acceptance certificate, its errors and a proof that the stage is round-by-round
sound from its input language to the input language of the next stage. The first stage starts at
`L` and the last ends at `finalLang`. `StageChain.RbrSoundnessStages.rbrSoundnessUsing` composes
them into round-by-round soundness of the whole chain with errors `error`. -/
inductive StageChain.RbrSoundnessStages {StmtOut : Type} {outputOracles : OracleBundle}
    (finalLang : Set (OracleVerifier.Output StmtOut outputOracles)) :
    {StmtIn : Type} → {B : OracleBundle} → StageChain StmtIn B StmtOut outputOracles →
    Set (StmtIn × B.Data) → Type 1
  /-- The empty chain, whose input and output language is `finalLang`. -/
  | nil : StageChain.RbrSoundnessStages finalLang
      (StageChain.nil (StmtIn := StmtOut) outputOracles) finalLang
  /-- A first stage `V` with input language `L`, followed by the chains `rest path`.
  * `acc`: the certificate that names the output `V` accepts (`OracleVerifier.Accepts`).
  * `Lmid`: the input language of the rest of the chain, which is also the output language of
    `V`.
  * `ε`: the errors of `V` at its challenges.
  * `sound`: `V` is round-by-round sound from `L` to `Lmid` with draws `draw` and errors `ε`.
  * `next`: the certificates for the rest of the chain after each first-stage path. -/
  | cons {StmtIn : Type} {B : OracleBundle} {protocol : OracleProtocolSpec} {StmtMid : Type}
      {middle : OracleBundle} {V : OracleVerifier protocol StmtIn StmtMid B middle}
      {draw : (c : ChallengeNode oracleRoles protocol) →
        ProbComp (challengeSpec oracleRoles protocol c)}
      {rest : (path : Path protocol) → StageChain StmtMid middle StmtOut outputOracles}
      {Lmid : Set (OracleVerifier.Output StmtMid middle)}
      (L : Set (StmtIn × B.Data)) (acc : V.Accepts)
      (ε : ChallengeNode oracleRoles protocol → ℝ≥0∞)
      (sound : V.rbrSoundnessUsing L Lmid ⟨draw⟩ ε)
      (next : (path : Path protocol) → StageChain.RbrSoundnessStages finalLang (rest path) Lmid) :
      StageChain.RbrSoundnessStages finalLang (.cons protocol V draw rest) L

namespace StageChain.RbrSoundnessStages

variable {StmtOut : Type} {outputOracles : OracleBundle}
  {finalLang : Set (OracleVerifier.Output StmtOut outputOracles)}

/-- **The errors of the chain.** Each challenge of the composed protocol belongs to one stage, and
its error is the error that stage gives it (`combineDraw`). `error_le` bounds it by a bound on
every stage. -/
def error : {StmtIn : Type} → {B : OracleBundle} →
    {c : StageChain StmtIn B StmtOut outputOracles} → {L : Set (StmtIn × B.Data)} →
    StageChain.RbrSoundnessStages finalLang c L →
    ChallengeNode oracleRoles c.protocolSpec → ℝ≥0∞
  | _, _, .nil _, _, .nil, ch => ch.val.elim
  | _, _, .cons protocol _ _ rest, _, .cons _ _ ε _ next, ch =>
      combineDraw (m := fun _ => ℝ≥0∞) oracleRoles protocol (fun path => (rest path).protocolSpec)
        ε (fun path => (next path).error) ch

private theorem nil_rbrSoundnessUsing
    (finalLang : Set (OracleVerifier.Output StmtOut outputOracles))
    (draw : QueryImpl (challengeSpec oracleRoles
      (StageChain.nil (StmtIn := StmtOut) outputOracles).protocolSpec) ProbComp) :
    (StageChain.nilVerifier (StmtIn := StmtOut) outputOracles).rbrSoundnessUsing
      finalLang finalLang draw (fun ch => ch.val.elim) := by
  rw [OracleVerifier.rbrSoundnessUsing_iff]
  refine ⟨{ toFun := fun _ _ stmt => stmt ∈ finalLang
            emptyTranscript := fun _ h => h
            proverMove := fun pathPrefix => by cases pathPrefix
            fullTranscript := fun pathPrefix _ stmt hfalse hacc => by
              cases pathPrefix
              obtain ⟨y, hy, hyL⟩ := hacc
              change some stmt = some y at hy
              cases Option.some.inj hy
              exact hfalse hyL }, ?_⟩
  intro stmt _ a next pathPrefix
  cases pathPrefix

/-- **Chain RBR soundness.** Any `StageChain` whose stages satisfy `RbrSoundnessStages` is
round-by-round sound for `c.verifier e` with error `S.error` and draws `c.draw`. -/
theorem rbrSoundnessUsing : {StmtIn : Type} → {B : OracleBundle} →
    {c : StageChain StmtIn B StmtOut outputOracles} → {L : Set (StmtIn × B.Data)} →
    (S : StageChain.RbrSoundnessStages finalLang c L) → (e : c.Compatibility) →
    (c.verifier e).rbrSoundnessUsing L finalLang ⟨c.draw⟩ S.error
  | _, _, .nil _, _, .nil, _ => nil_rbrSoundnessUsing finalLang _
  | _, _, .cons _protocol V _draw rest, _, .cons L acc _ε sound next, e =>
      OracleVerifier.rbrSoundnessUsing_append V (fun path => (rest path).verifier (e.1 path))
        e.2 acc sound (fun path => (next path).rbrSoundnessUsing (e.1 path))

/-- RBR soundness for `StageChain.Composed` given
`S : StageChain.RbrSoundnessStages finalLang c.chain L`. -/
theorem composed {StmtIn : Type} {B : OracleBundle}
    (c : StageChain.Composed StmtIn B StmtOut outputOracles)
    {L : Set (StmtIn × B.Data)} (S : StageChain.RbrSoundnessStages finalLang c.chain L) :
    c.verifier.rbrSoundnessUsing L finalLang ⟨c.chain.draw⟩ S.error :=
  S.rbrSoundnessUsing c.compatibility

/-- Iterated RBR soundness stages for `StageChain.Composed.iterate n seg tail`. -/
def iterate : (n : ℕ) → {S : Fin (n + 1) → Type} → {B : Fin (n + 1) → OracleBundle} →
    {L : (i : Fin (n + 1)) → Set (S i × (B i).Data)} →
    (seg : (i : Fin n) →
      StageChain.Composed (S i.succ) (B i.succ) StmtOut outputOracles →
      StageChain.Composed (S i.castSucc) (B i.castSucc) StmtOut outputOracles) →
    (segS : (i : Fin n) →
      (t : StageChain.Composed (S i.succ) (B i.succ) StmtOut outputOracles) →
      StageChain.RbrSoundnessStages finalLang t.chain (L i.succ) →
      StageChain.RbrSoundnessStages finalLang (seg i t).chain (L i.castSucc)) →
    (tail : StageChain.Composed (S (Fin.last n)) (B (Fin.last n)) StmtOut outputOracles) →
    StageChain.RbrSoundnessStages finalLang tail.chain (L (Fin.last n)) →
    StageChain.RbrSoundnessStages finalLang (StageChain.Composed.iterate n seg tail).chain (L 0)
  | 0, _, _, _, _, _, _, tailS => tailS
  | n + 1, S, B, L, seg, segS, tail, tailS =>
      segS 0 _ (iterate n (S := S ∘ Fin.succ) (B := B ∘ Fin.succ) (L := fun i => L i.succ)
        (fun i => seg i.succ) (fun i => segS i.succ) tail tailS)

/-- RBR soundness stages for `StageChain.Composed.ofFinThen n st tail` from per-stage RBR
soundness proofs. -/
def ofFinThen (n : ℕ) {S : Fin (n + 1) → Type} {B : Fin (n + 1) → OracleBundle}
    (st : (i : Fin n) → StageChain.UniformStage S B i)
    (L : (i : Fin (n + 1)) → Set (S i × (B i).Data))
    (ε : (i : Fin n) → ChallengeNode oracleRoles (st i).protocol → ℝ≥0∞)
    (hsound : ∀ i : Fin n,
      (st i).verifier.rbrSoundnessUsing (L i.castSucc) (L i.succ) ⟨(st i).draw⟩ (ε i))
    (tail : StageChain.Composed (S (Fin.last n)) (B (Fin.last n)) StmtOut outputOracles)
    (tailS : StageChain.RbrSoundnessStages finalLang tail.chain (L (Fin.last n))) :
    StageChain.RbrSoundnessStages finalLang (StageChain.Composed.ofFinThen n st tail).chain
      (L 0) :=
  iterate n (fun i => (st i).seg)
    (fun i _ next => .cons (L i.castSucc) (st i).accepts (ε i) (hsound i) fun _ => next)
    tail tailS

/-- **Every stage's error is at most `e`.** The chain's error at a challenge is the error of the
stage that draws it (`combineDraw`), so this bounds the chain's error at every challenge by `e`
(`error_le`). -/
def StageErrorsLE (e : ℝ≥0∞) : {StmtIn : Type} → {B : OracleBundle} →
    {c : StageChain StmtIn B StmtOut outputOracles} → {L : Set (StmtIn × B.Data)} →
    StageChain.RbrSoundnessStages finalLang c L → Prop
  | _, _, _, _, .nil => True
  | _, _, _, _, .cons _ _ ε _ next => (∀ ch, ε ch ≤ e) ∧ ∀ path, (next path).StageErrorsLE e

/-- If every stage's error is at most `e`, so is the chain's error at every challenge. With
`OracleVerifier.nonAdaptiveSoundness_of_rbrSoundnessUsing_uniform` this gives the soundness bound
`k • e` for a chain with at most `k` challenges on each path. -/
theorem error_le {e : ℝ≥0∞} : {StmtIn : Type} → {B : OracleBundle} →
    {c : StageChain StmtIn B StmtOut outputOracles} → {L : Set (StmtIn × B.Data)} →
    (S : StageChain.RbrSoundnessStages finalLang c L) → S.StageErrorsLE e → ∀ ch, S.error ch ≤ e
  | _, _, _, _, .nil, _, ch => ch.val.elim
  | _, _, .cons protocol _ _ rest, _, .cons _ _ ε _ next, h, ch =>
    combineDraw_le oracleRoles protocol (fun path => (rest path).protocolSpec) ε
      (fun path => (next path).error) h.1 (fun path => error_le (next path) (h.2 path)) ch

/-- **Soundness of a chain from round-by-round soundness of its stages.** If every stage's error is
at most `e` and every path of the chain meets at most `k` challenges, the chain is sound with error
`k • e` when every challenge is drawn fresh from the stages' draws. This is
`OracleVerifier.nonAdaptiveSoundness_of_rbrSoundnessUsing_uniform` applied to `composed` and
`error_le`. `StageChain.card_challengeNodesOn_cons_le` and
`StageChain.Composed.card_challengeNodesOn_append_le` give `hcount` part by part. -/
theorem nonAdaptiveSoundness {StmtIn : Type} {B : OracleBundle}
    (c : StageChain.Composed StmtIn B StmtOut outputOracles) {L : Set (StmtIn × B.Data)}
    (S : StageChain.RbrSoundnessStages finalLang c.chain L) {e : ℝ≥0∞} {k : ℕ}
    (he : S.StageErrorsLE e)
    (hcount : ∀ path, (challengeNodesOn oracleRoles c.chain.protocolSpec path).card ≤ k) :
    c.verifier.nonAdaptiveSoundness (.ofStateless ⟨c.chain.draw⟩) L finalLang (k • e) :=
  OracleVerifier.nonAdaptiveSoundness_of_rbrSoundnessUsing_uniform (S.composed c) (S.error_le he)
    hcount

section append

variable {StmtIn StmtMid : Type} {B middle : OracleBundle}
  {c₁ : StageChain.Composed StmtIn B StmtMid middle}
  {c₂ : StageChain.Composed StmtMid middle StmtOut outputOracles}
  {L : Set (StmtIn × B.Data)} {Lmid : Set (OracleVerifier.Output StmtMid middle)}

/-- **RBR soundness stages of an appended chain.** The stages `S₁` of `c₁`, which end at the
language `Lmid`, then the stages `S₂` of `c₂`, which start from it. The first stage of
`c₁.append c₂` is the whole chain `c₁`, with the certificate `c₁.accepts`, the errors `S₁.error`
and the round-by-round soundness `S₁.composed c₁`. These are also stages of
`StageChain.Composed.appendFree`, which has the same chain. -/
def append (S₁ : StageChain.RbrSoundnessStages Lmid c₁.chain L)
    (S₂ : StageChain.RbrSoundnessStages finalLang c₂.chain Lmid) :
    StageChain.RbrSoundnessStages finalLang (c₁.append c₂).chain L :=
  .cons L c₁.accepts S₁.error (S₁.composed c₁) fun _ => S₂

/-- **The errors of an appended chain.** A challenge of `c₁.append c₂` is a challenge of `c₁` or
of `c₂`, and its error is the error of that part there (`combineDraw`). Each challenge therefore
keeps the error of the stage that draws it. -/
theorem error_append (S₁ : StageChain.RbrSoundnessStages Lmid c₁.chain L)
    (S₂ : StageChain.RbrSoundnessStages finalLang c₂.chain Lmid) :
    (S₁.append S₂).error =
      combineDraw (m := fun _ => ℝ≥0∞) oracleRoles c₁.chain.protocolSpec
        (fun _ => c₂.chain.protocolSpec) S₁.error fun _ => S₂.error :=
  rfl

/-- If every stage of both parts has error at most `e`, so does every stage of the appended
chain. -/
theorem stageErrorsLE_append {e : ℝ≥0∞} (S₁ : StageChain.RbrSoundnessStages Lmid c₁.chain L)
    (S₂ : StageChain.RbrSoundnessStages finalLang c₂.chain Lmid) (h₁ : S₁.StageErrorsLE e)
    (h₂ : S₂.StageErrorsLE e) : (S₁.append S₂).StageErrorsLE e :=
  ⟨S₁.error_le h₁, fun _ => h₂⟩

/-- **Round-by-round soundness of an appended chain**, from the stages of its two parts, with the
errors `error_append`. The compatibility evidence `e` is arbitrary. The theorem therefore
covers both `StageChain.Composed.append` and `StageChain.Composed.appendFree`. -/
theorem rbrSoundnessUsing_append (S₁ : StageChain.RbrSoundnessStages Lmid c₁.chain L)
    (S₂ : StageChain.RbrSoundnessStages finalLang c₂.chain Lmid)
    (e : (c₁.append c₂).chain.Compatibility) :
    ((c₁.append c₂).chain.verifier e).rbrSoundnessUsing L finalLang ⟨(c₁.append c₂).chain.draw⟩
      (S₁.append S₂).error :=
  (S₁.append S₂).rbrSoundnessUsing e

/-- **Soundness of an appended chain.** If every stage of both parts has error at most `e`, and
every path of `c₁` meets at most `k₁` challenges and every path of `c₂` at most `k₂`, the appended
chain is sound with error `(k₁ + k₂) • e` when every challenge is drawn fresh from the stages'
draws. -/
theorem nonAdaptiveSoundness_append {e : ℝ≥0∞} {k₁ k₂ : ℕ}
    (S₁ : StageChain.RbrSoundnessStages Lmid c₁.chain L)
    (S₂ : StageChain.RbrSoundnessStages finalLang c₂.chain Lmid) (he₁ : S₁.StageErrorsLE e)
    (he₂ : S₂.StageErrorsLE e)
    (hcount₁ : ∀ path, (challengeNodesOn oracleRoles c₁.chain.protocolSpec path).card ≤ k₁)
    (hcount₂ : ∀ path, (challengeNodesOn oracleRoles c₂.chain.protocolSpec path).card ≤ k₂)
    (e' : (c₁.append c₂).chain.Compatibility) :
    ((c₁.append c₂).chain.verifier e').nonAdaptiveSoundness
      (.ofStateless ⟨(c₁.append c₂).chain.draw⟩) L finalLang ((k₁ + k₂) • e) :=
  OracleVerifier.nonAdaptiveSoundness_of_rbrSoundnessUsing_uniform
    (rbrSoundnessUsing_append S₁ S₂ e')
    ((S₁.append S₂).error_le (stageErrorsLE_append S₁ S₂ he₁ he₂))
    (StageChain.Composed.card_challengeNodesOn_append_le c₁ c₂ hcount₁ hcount₂)

end append

section iterateDown

variable {S : ℕ → Type} {B : ℕ → OracleBundle}
  {c : (k : ℕ) → StageChain (S k) (B k) StmtOut outputOracles}
  {L : (k : ℕ) → Set (S k × (B k).Data)}

/-- **RBR soundness stages for a count-down family of chains.** `c k` is the chain with `k`
segments left, as in `StageChain.Composed.iterateDownFree`, and `L k` is the language it starts
from. From stages `base` for `c 0` and a builder `step k` that extends stages of `c k` to stages of
`c (k + 1)`, this gives stages of every `c k`. -/
def iterateDown
    (step : (k : ℕ) → StageChain.RbrSoundnessStages finalLang (c k) (L k) →
      StageChain.RbrSoundnessStages finalLang (c (k + 1)) (L (k + 1)))
    (base : StageChain.RbrSoundnessStages finalLang (c 0) (L 0)) :
    (k : ℕ) → StageChain.RbrSoundnessStages finalLang (c k) (L k)
  | 0 => base
  | k + 1 => step k (iterateDown step base k)

/-- If every segment builder keeps every stage's error at most `e`, and `base` has this property,
then so do the count-down stages. With `error_le` this bounds the chain's error by `e` however
many segments it has. -/
theorem iterateDown_errorsLE
    (step : (k : ℕ) → StageChain.RbrSoundnessStages finalLang (c k) (L k) →
      StageChain.RbrSoundnessStages finalLang (c (k + 1)) (L (k + 1)))
    (base : StageChain.RbrSoundnessStages finalLang (c 0) (L 0)) {e : ℝ≥0∞}
    (hstep : ∀ k (T : StageChain.RbrSoundnessStages finalLang (c k) (L k)), T.StageErrorsLE e →
      (step k T).StageErrorsLE e)
    (hbase : base.StageErrorsLE e) : ∀ k, (iterateDown step base k).StageErrorsLE e
  | 0 => hbase
  | k + 1 => hstep k _ (iterateDown_errorsLE step base hstep hbase k)

end iterateDown

end StageChain.RbrSoundnessStages

/-- **Round-by-round knowledge soundness of every stage of a chain.** The knowledge-soundness
analogue of `StageChain.RbrSoundnessStages`: each stage carries an input relation instead of an
input language, and a proof of round-by-round knowledge soundness (with extraction) from its input
relation to the next stage's. The first stage starts at a relation with witness type `Win`, and
the last ends at `relFin`. -/
inductive StageChain.RbrKnowledgeStages {StmtOut : Type} {outputOracles : OracleBundle}
    {Wfin : Type} (relFin : OracleVerifier.Output StmtOut outputOracles → Wfin → Prop) :
    {StmtIn : Type} → {B : OracleBundle} → StageChain StmtIn B StmtOut outputOracles →
    (Win : Type) → (OracleVerifier.Output StmtIn B → Win → Prop) → Type 1
  /-- The empty chain, whose input relation is `relFin` with witness type `Wfin`. -/
  | nil : StageChain.RbrKnowledgeStages relFin
      (StageChain.nil (StmtIn := StmtOut) outputOracles) Wfin relFin
  /-- A first stage `V` with input relation `rel` over witnesses of type `Win`, followed by the
  chains `rest path`. Unlike `StageChain.RbrSoundnessStages.cons`, it also names the intermediate
  witness type `Wmid` of the relation `relMid` between the stages.
  * `acc`: the certificate that names the output `V` accepts (`OracleVerifier.Accepts`).
  * `ε`: the errors of `V` at its challenges.
  * `ks`: `V` is round-by-round knowledge sound from `rel` to `relMid` with draws `draw` and
    errors `ε`.
  * `next`: the certificates for the rest of the chain after each first-stage path, starting at
    `relMid`. -/
  | cons {StmtIn : Type} {B : OracleBundle} {protocol : OracleProtocolSpec} {StmtMid : Type}
      {middle : OracleBundle} {V : OracleVerifier protocol StmtIn StmtMid B middle}
      {draw : (c : ChallengeNode oracleRoles protocol) →
        ProbComp (challengeSpec oracleRoles protocol c)}
      {rest : (path : Path protocol) → StageChain StmtMid middle StmtOut outputOracles}
      {Win Wmid : Type} {relMid : OracleVerifier.Output StmtMid middle → Wmid → Prop}
      (rel : OracleVerifier.Output StmtIn B → Win → Prop)
      (acc : V.Accepts)
      (ε : ChallengeNode oracleRoles protocol → ℝ≥0∞)
      (ks : V.rbrKnowledgeSoundnessUsing (WitIn := fun _ => Win) (W := fun _ _ => Wmid)
        (fun stmt w => rel stmt w) (fun _ _ out w => relMid out w) ⟨draw⟩ ε)
      (next : (path : Path protocol) →
        StageChain.RbrKnowledgeStages relFin (rest path) Wmid relMid) :
      StageChain.RbrKnowledgeStages relFin (.cons protocol V draw rest) Win rel

namespace StageChain.RbrKnowledgeStages

variable {StmtOut : Type} {outputOracles : OracleBundle} {Wfin : Type}
  {relFin : OracleVerifier.Output StmtOut outputOracles → Wfin → Prop}

/-- **The errors of the chain.** Each challenge of the composed protocol belongs to one stage, and
its error is the error that stage gives it (`combineDraw`). -/
def error : {StmtIn : Type} → {B : OracleBundle} →
    {c : StageChain StmtIn B StmtOut outputOracles} → {Win : Type} →
    {rel : OracleVerifier.Output StmtIn B → Win → Prop} →
    StageChain.RbrKnowledgeStages relFin c Win rel →
    ChallengeNode oracleRoles c.protocolSpec → ℝ≥0∞
  | _, _, .nil _, _, _, .nil, ch => ch.val.elim
  | _, _, .cons protocol _ _ rest, _, _, .cons _ _ ε _ next, ch =>
      combineDraw (m := fun _ => ℝ≥0∞) oracleRoles protocol (fun path => (rest path).protocolSpec)
        ε (fun path => (next path).error) ch

private theorem nil_rbrKnowledgeSoundnessUsing
    (relFin : OracleVerifier.Output StmtOut outputOracles → Wfin → Prop)
    (draw : QueryImpl (challengeSpec oracleRoles
      (StageChain.nil (StmtIn := StmtOut) outputOracles).protocolSpec) ProbComp) :
    (StageChain.nilVerifier (StmtIn := StmtOut) outputOracles).rbrKnowledgeSoundnessUsing
      (WitIn := fun _ => Wfin) (W := fun _ _ => Wfin)
      (fun stmt w => relFin stmt w) (fun _ _ out w => relFin out w)
      draw (fun ch => ch.val.elim) := by
  rw [OracleVerifier.rbrKnowledgeSoundnessUsing_iff]
  let F : KnowledgeStateFunction oracleRoles
      (StageChain.nil (StmtIn := StmtOut) outputOracles).protocolSpec
      (OracleVerifier.Output StmtOut outputOracles)
      (fun _ _ => Wfin) (fun _ => Wfin) (fun stmt w => relFin stmt w)
      (fun stmt tr w => (StageChain.nilVerifier outputOracles).validAcceptance stmt tr
        {out | relFin out w}) :=
    { Witness := fun _ {_} _ _ => Wfin
      toFun := fun stmt {_} _ _ w => relFin stmt w
      extractRoot := fun _ w => some w
      extractStep := fun _ {_ _} pathPrefix => by cases pathPrefix
      extractLeaf := fun _ _ _ w => w
      emptyTranscript := fun _ w h => ⟨w, rfl, h⟩
      proverMove := fun pathPrefix => by cases pathPrefix
      fullTranscript := fun pathPrefix _ stmt w hacc => by
        cases pathPrefix
        obtain ⟨out, hy, hrel⟩ := hacc
        change some stmt = some out at hy
        cases Option.some.inj hy
        exact hrel }
  refine ⟨F, fun stmt a next pathPrefix => by cases pathPrefix⟩

/-- **Chain RBR knowledge soundness.** Any `StageChain` whose stages satisfy `RbrKnowledgeStages`
is round-by-round knowledge sound for `c.verifier e` with error `K.error` and draws `c.draw`. -/
theorem rbrKnowledgeSoundnessUsing : {StmtIn : Type} → {B : OracleBundle} →
    {c : StageChain StmtIn B StmtOut outputOracles} → {Win : Type} →
    {rel : OracleVerifier.Output StmtIn B → Win → Prop} →
    (K : StageChain.RbrKnowledgeStages relFin c Win rel) → (e : c.Compatibility) →
    (c.verifier e).rbrKnowledgeSoundnessUsing
      (WitIn := fun _ => Win) (W := fun _ _ => Wfin)
      (fun stmt w => rel stmt w) (fun _ _ out w => relFin out w) ⟨c.draw⟩ K.error
  | _, _, .nil _, _, _, .nil, _ => nil_rbrKnowledgeSoundnessUsing relFin _
  | _, _, .cons _protocol V _draw rest, _, _, .cons _ acc _ε ks next, e =>
      OracleVerifier.rbrKnowledgeSoundnessUsing_append
        V (fun path => (rest path).verifier (e.1 path)) e.2 acc
        (fun _ _ w => w) (fun _ _ _ w => w) ks
        (fun path => (next path).rbrKnowledgeSoundnessUsing (e.1 path))
        (fun _ _ _ h => h) (fun _ _ _ _ _ h => h)

/-- RBR knowledge soundness for `StageChain.Composed` given
`K : StageChain.RbrKnowledgeStages relFin c.chain Win rel`. -/
theorem composed {StmtIn : Type} {B : OracleBundle}
    (c : StageChain.Composed StmtIn B StmtOut outputOracles) {Win : Type}
    {rel : OracleVerifier.Output StmtIn B → Win → Prop}
    (K : StageChain.RbrKnowledgeStages relFin c.chain Win rel) :
    c.verifier.rbrKnowledgeSoundnessUsing
      (WitIn := fun _ => Win) (W := fun _ _ => Wfin)
      (fun stmt w => rel stmt w) (fun _ _ out w => relFin out w) ⟨c.chain.draw⟩ K.error :=
  K.rbrKnowledgeSoundnessUsing c.compatibility

/-- Iterated RBR knowledge-soundness stages for `StageChain.Composed.iterate n seg tail`. -/
def iterate : (n : ℕ) → {S : Fin (n + 1) → Type} → {B : Fin (n + 1) → OracleBundle} →
    {W : Fin (n + 1) → Type} →
    {R : (i : Fin (n + 1)) → OracleVerifier.Output (S i) (B i) → W i → Prop} →
    (seg : (i : Fin n) →
      StageChain.Composed (S i.succ) (B i.succ) StmtOut outputOracles →
      StageChain.Composed (S i.castSucc) (B i.castSucc) StmtOut outputOracles) →
    (segK : (i : Fin n) →
      (t : StageChain.Composed (S i.succ) (B i.succ) StmtOut outputOracles) →
      StageChain.RbrKnowledgeStages relFin t.chain (W i.succ) (R i.succ) →
      StageChain.RbrKnowledgeStages relFin (seg i t).chain (W i.castSucc) (R i.castSucc)) →
    (tail : StageChain.Composed (S (Fin.last n)) (B (Fin.last n)) StmtOut outputOracles) →
    StageChain.RbrKnowledgeStages relFin tail.chain (W (Fin.last n)) (R (Fin.last n)) →
    StageChain.RbrKnowledgeStages relFin (StageChain.Composed.iterate n seg tail).chain (W 0) (R 0)
  | 0, _, _, _, _, _, _, _, tailK => tailK
  | n + 1, S, B, W, R, seg, segK, tail, tailK =>
      segK 0 _ (iterate n (S := S ∘ Fin.succ) (B := B ∘ Fin.succ) (W := W ∘ Fin.succ)
        (R := fun i => R i.succ) (fun i => seg i.succ) (fun i => segK i.succ) tail tailK)

/-- RBR knowledge-soundness stages for `StageChain.Composed.ofFinThen n st tail` from per-stage
RBR knowledge-soundness proofs. -/
def ofFinThen (n : ℕ) {S : Fin (n + 1) → Type} {B : Fin (n + 1) → OracleBundle}
    (st : (i : Fin n) → StageChain.UniformStage S B i)
    (W : Fin (n + 1) → Type)
    (R : (i : Fin (n + 1)) → OracleVerifier.Output (S i) (B i) → W i → Prop)
    (ε : (i : Fin n) → ChallengeNode oracleRoles (st i).protocol → ℝ≥0∞)
    (hks : ∀ i : Fin n,
      (st i).verifier.rbrKnowledgeSoundnessUsing
        (WitIn := fun _ => W i.castSucc) (W := fun _ _ => W i.succ)
        (fun stmt w => R i.castSucc stmt w) (fun _ _ out w => R i.succ out w)
        ⟨(st i).draw⟩ (ε i))
    (tail : StageChain.Composed (S (Fin.last n)) (B (Fin.last n)) StmtOut outputOracles)
    (tailK : StageChain.RbrKnowledgeStages relFin tail.chain (W (Fin.last n)) (R (Fin.last n))) :
    StageChain.RbrKnowledgeStages relFin (StageChain.Composed.ofFinThen n st tail).chain
      (W 0) (R 0) :=
  iterate n (fun i => (st i).seg)
    (fun i _ next => .cons (R i.castSucc) (st i).accepts (ε i) (hks i) fun _ => next)
    tail tailK

section append

variable {StmtIn StmtMid : Type} {B middle : OracleBundle}
  {c₁ : StageChain.Composed StmtIn B StmtMid middle}
  {c₂ : StageChain.Composed StmtMid middle StmtOut outputOracles}
  {Win Wmid : Type} {rel : OracleVerifier.Output StmtIn B → Win → Prop}
  {relMid : OracleVerifier.Output StmtMid middle → Wmid → Prop}

/-- **RBR knowledge-soundness stages of an appended chain.** The stages `K₁` of `c₁`, which end at
the relation `relMid`, then the stages `K₂` of `c₂`, which start from it. The first stage of
`c₁.append c₂` is the whole chain `c₁`, with the certificate `c₁.accepts`, the errors `K₁.error`
and the round-by-round knowledge soundness `K₁.composed c₁`. These are also stages of
`StageChain.Composed.appendFree`, which has the same chain. -/
def append (K₁ : StageChain.RbrKnowledgeStages relMid c₁.chain Win rel)
    (K₂ : StageChain.RbrKnowledgeStages relFin c₂.chain Wmid relMid) :
    StageChain.RbrKnowledgeStages relFin (c₁.append c₂).chain Win rel :=
  .cons rel c₁.accepts K₁.error (K₁.composed c₁) fun _ => K₂

/-- **The errors of an appended chain.** Each challenge keeps the error of the part, and so of the
stage, that draws it (`combineDraw`). -/
theorem error_append (K₁ : StageChain.RbrKnowledgeStages relMid c₁.chain Win rel)
    (K₂ : StageChain.RbrKnowledgeStages relFin c₂.chain Wmid relMid) :
    (K₁.append K₂).error =
      combineDraw (m := fun _ => ℝ≥0∞) oracleRoles c₁.chain.protocolSpec
        (fun _ => c₂.chain.protocolSpec) K₁.error fun _ => K₂.error :=
  rfl

/-- **Round-by-round knowledge soundness of an appended chain**, from the stages of its two parts,
with the errors `error_append`. The compatibility evidence `e` is arbitrary. The theorem therefore
covers both `StageChain.Composed.append` and `StageChain.Composed.appendFree`. -/
theorem rbrKnowledgeSoundnessUsing_append
    (K₁ : StageChain.RbrKnowledgeStages relMid c₁.chain Win rel)
    (K₂ : StageChain.RbrKnowledgeStages relFin c₂.chain Wmid relMid)
    (e : (c₁.append c₂).chain.Compatibility) :
    ((c₁.append c₂).chain.verifier e).rbrKnowledgeSoundnessUsing
      (WitIn := fun _ => Win) (W := fun _ _ => Wfin)
      (fun stmt w => rel stmt w) (fun _ _ out w => relFin out w)
      ⟨(c₁.append c₂).chain.draw⟩ (K₁.append K₂).error :=
  (K₁.append K₂).rbrKnowledgeSoundnessUsing e

end append

end StageChain.RbrKnowledgeStages

end Interactive
