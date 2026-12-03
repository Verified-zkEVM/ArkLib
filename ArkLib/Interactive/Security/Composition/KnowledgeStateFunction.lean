/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import ArkLib.Interactive.Composition
public import ArkLib.Interactive.Security.RoundByRound.Soundness
public import ArkLib.Interactive.Security.RoundByRound.Extraction

/-!
# Composing knowledge state functions

This file cites no paper for this statement. Informally: let `V₁` be round-by-round knowledge
sound from `R_in` to `R_mid`, and every suffix verifier `V₂` from `R_mid` to `R_out`. Then the
composed verifier is round-by-round knowledge sound from `R_in` to `R_out`. Each challenge keeps
the error of the stage it belongs to. The proof glues the two knowledge state functions at the
seam. This file builds the glued state function. `Composition/RoundByRoundKnowledge.lean`
proves its local bound and states the security theorems.

The composition uses the backward extraction, bad challenges and local bounds of
`RoundByRound/Extraction.lean`.

## The composed state function

`KnowledgeStateFunction.append` takes a state function on the prefix protocol and, for every
completed prefix transcript `tr₁`, a state function on the suffix at `tr₁`. The suffix input
witness type is `Wmid stmt tr₁`, so it may read the prefix's oracle messages. The seam condition
says that a true suffix root state gives a valid prefix output at the witness the suffix root
map extracts.

* `extractAlong_append`: extraction along an appended transcript is suffix extraction followed
  by prefix extraction.
* `toFun_leafWitness_append`: the composed state at the leaf is the suffix state at its leaf.
* `combinePrefixDraw` combines the draws and the errors, choosing the suffix draw from the full
  prefix transcript. `LocallyBounded.append` in `Composition/RoundByRoundKnowledge.lean` shows
  that the composed function is locally bounded by these combined errors.

An oracle verifier's draws read only its view. `combineViewPrefixDraw` combines draws over
`viewRoles` and chooses the suffix draw from the shape path and the first stage's view.
`ofView_combineViewPrefixDraw` relates it to `combinePrefixDraw`, and
`appendViewPrefixSampler_eq_combineViewPrefixDraw` identifies the appended sampler.

`Composition/RoundByRoundKnowledge.lean` also defines `KnowledgeStateFunction.guard`, which
restricts a state function to admissible statements, and `KnowledgeStateFunction.comap`, which
changes its statement type. Both keep the local bound.
-/

@[expose] public section

universe uA v

namespace Interactive

open Interaction

open PFunctor FreeM Interaction.TwoParty.Lens OracleComp Oracle MeasureTheory
open scoped ENNReal

variable {P : PFunctor.{uA, 0}} (l : PFunctor.Lens P rolePoly0)

/-- Combine a prefix draw on `s₁` and a family of prefix draws on the suffixes into a prefix
draw on `s₁.append s₂`. The full first transcript selects the suffix draw. With the constant
result family `fun _ => ℝ≥0∞` the same function combines prefix errors
(`combinePrefixError_ofNodes`). -/
def combinePrefixDraw {m : Type → Type v} :
    (s₁ : FreeM P Unit) → (s₂ : Path s₁ → FreeM P Unit) →
    PrefixDraw l m s₁ →
    ((tr₁ : Transcript l s₁) → PrefixDraw l m (s₂ tr₁.path)) →
    PrefixDraw l m (s₁.append s₂)
  | .pure _, _, _, draw₂ => draw₂ ⟨⟩
  | .liftBind a next, s₂, draw₁, draw₂ => fun sp h history => by
    cases sp with
    | root => exact draw₁ (.root _) h ⟨⟩
    | down b tail =>
      rcases history with ⟨⟨x, rfl⟩, history⟩
      exact combinePrefixDraw (next (l.toFunB a x)) (fun p => s₂ ⟨l.toFunB a x, p⟩)
        (fun sp h history => draw₁ (.down _ sp) h ⟨⟨x, rfl⟩, history⟩)
        (fun tr => draw₂ ⟨x, tr⟩) tail h history

/-- Append passive samplers, selecting the suffix sampler from the full first transcript. -/
def appendPrefixSampler {m : Type → Type} [Monad m]
    (s₁ : FreeM P Unit) (s₂ : Path s₁ → FreeM P Unit)
    (draw₁ : PrefixDraw l m s₁)
    (draw₂ : (tr₁ : Transcript l s₁) → PrefixDraw l m (s₂ tr₁.path)) :
    Counterpart l m (s₁.append s₂) (fun _ => Unit) :=
  Counterpart.appendFlatM (prefixSampler l s₁ draw₁)
    (fun tr _ => prefixSampler l _ (draw₂ tr))

/-- Appending prefix samplers is exactly sampling with the combined full-prefix draw. -/
theorem appendPrefixSampler_eq_combinePrefixDraw {m : Type → Type} [Monad m] [LawfulMonad m]
    (s₁ : FreeM P Unit) (s₂ : Path s₁ → FreeM P Unit)
    (draw₁ : PrefixDraw l m s₁)
    (draw₂ : (tr₁ : Transcript l s₁) → PrefixDraw l m (s₂ tr₁.path)) :
    appendPrefixSampler l s₁ s₂ draw₁ draw₂ =
      prefixSampler l (s₁.append s₂) (combinePrefixDraw l s₁ s₂ draw₁ draw₂) := by
  induction s₁ using FreeM.rec with
  | pure x =>
    cases x
    have pureSlot {t : FreeM P Unit}
        (c : Counterpart l m t (fun _ => Unit)) :
        Strategy.joinSlot (pure c) = c := by
      cases t <;> simp only [Strategy.joinSlot, LawfulMonad.pure_bind, id_eq]
    change Strategy.joinSlot ((fun _ : Unit =>
      prefixSampler l (s₂ ⟨⟩) (draw₂ ⟨⟩)) <$> pure ⟨⟩) = _
    rw [LawfulApplicative.map_pure]
    exact pureSlot _
  | liftBind a next ih =>
    simp only [appendPrefixSampler, Counterpart.appendFlatM, PureEnd.graft, prefixSampler,
      FreeM.append_liftBind, samplerNode_map]
    congr 1
    funext x
    exact ih (l.toFunB a x) (fun p => s₂ ⟨l.toFunB a x, p⟩)
      (fun sp h history => draw₁ (.down _ sp) h ⟨⟨x, rfl⟩, history⟩)
      (fun tr => draw₂ ⟨x, tr⟩)

/-- Combining node draws through the full-prefix interface recovers the node combination. -/
theorem combinePrefixDraw_ofNodes {m : Type → Type v} [Functor m]
    (s₁ : FreeM P Unit) (s₂ : Path s₁ → FreeM P Unit)
    (draw₁ : (c : ChallengeNode l s₁) → m (challengeSpec l s₁ c))
    (draw₂ : (p : Path s₁) → (c : ChallengeNode l (s₂ p)) → m (challengeSpec l (s₂ p) c)) :
    (combinePrefixDraw l s₁ s₂ (PrefixDraw.ofNodes l draw₁)
        (fun tr => PrefixDraw.ofNodes l (draw₂ tr.path)) :
      PrefixDraw l m (s₁.append s₂)) =
      (fun {a next} => PrefixDraw.ofNodes l (combineDraw l s₁ s₂ draw₁ draw₂)
        (a := a) (next := next)) := by
  induction s₁ using FreeM.rec with
  | pure _ => rfl
  | liftBind a next ih =>
    funext a' next' sp h history
    cases sp with
    | root => rfl
    | down b tail =>
      rcases history with ⟨⟨x, rfl⟩, history⟩
      exact congrArg (fun d : PrefixDraw l m _ => d tail h history)
        (ih (l.toFunB a x) (fun p => s₂ ⟨l.toFunB a x, p⟩)
          (fun c => draw₁ ⟨.inr ⟨l.toFunB a x, c.val⟩, c.property⟩)
          (fun p => draw₂ ⟨l.toFunB a x, p⟩))

/-- Combining node errors is the history-independent case of combining prefix errors. -/
theorem combinePrefixError_ofNodes
    (s₁ : FreeM P Unit) (s₂ : Path s₁ → FreeM P Unit)
    (ε₁ : ChallengeNode l s₁ → ℝ≥0∞)
    (ε₂ : (p : Path s₁) → ChallengeNode l (s₂ p) → ℝ≥0∞) :
    (combinePrefixDraw (m := fun _ => ℝ≥0∞) l s₁ s₂ (PrefixError.ofNodes l ε₁)
        (fun tr => PrefixError.ofNodes l (ε₂ tr.path)) :
      PrefixError l (s₁.append s₂)) =
      (fun {a next} => PrefixError.ofNodes l
        (combineDraw (m := fun _ => ℝ≥0∞) l s₁ s₂ ε₁ ε₂) (a := a) (next := next)) := by
  induction s₁ using FreeM.rec with
  | pure _ => rfl
  | liftBind a next ih =>
    funext a' next' sp h history
    cases sp with
    | root => rfl
    | down b tail =>
      rcases history with ⟨⟨x, rfl⟩, history⟩
      exact congrArg (fun d : PrefixError l _ => d tail h history)
        (ih (l.toFunB a x) (fun p => s₂ ⟨l.toFunB a x, p⟩)
          (fun c => ε₁ ⟨.inr ⟨l.toFunB a x, c.val⟩, c.property⟩)
          (fun p => ε₂ ⟨l.toFunB a x, p⟩))

/-! ### Oracle-verifier draws through the view -/

section View


/-- Combine view draws for an oracle verifier. The suffix draw is chosen from the shape path and
the verifier's view of the first stage, so oracle messages of the first stage cannot select it. -/
def combineViewPrefixDraw {m : Type → Type v} (s₁ : OracleProtocol)
    (s₂ : Path s₁ → OracleProtocol) (draw₁ : PrefixDraw viewRoles m s₁)
    (draw₂ : (p : Path s₁) → View s₁ p → PrefixDraw viewRoles m (s₂ p)) :
    PrefixDraw viewRoles m (s₁.append s₂) :=
  combinePrefixDraw viewRoles s₁ s₂ draw₁ (fun tr => draw₂ tr.path ⟨tr, rfl⟩)

/-- Reading a combined view draw through the view is the full-prefix combination of the view
draws, with the suffix draw chosen from the first stage's view. -/
theorem ofView_combineViewPrefixDraw {m : Type → Type v} (s₁ : OracleProtocol)
    (s₂ : Path s₁ → OracleProtocol) (draw₁ : PrefixDraw viewRoles m s₁)
    (draw₂ : (p : Path s₁) → View s₁ p → PrefixDraw viewRoles m (s₂ p)) :
    (PrefixDraw.ofView (combineViewPrefixDraw s₁ s₂ draw₁ draw₂) :
      PrefixDraw oracleRoles m (s₁.append s₂)) =
      (fun {a next} => combinePrefixDraw oracleRoles s₁ s₂ (PrefixDraw.ofView draw₁)
        (fun tr₁ => PrefixDraw.ofView (draw₂ tr₁.path (toView s₁ tr₁)))
        (a := a) (next := next)) := by
  induction s₁ using FreeM.rec with
  | pure _ => rfl
  | liftBind a next ih =>
    funext a' next' sp h history
    cases sp with
    | root => rfl
    | down b tail =>
      rcases history with ⟨⟨x, rfl⟩, history⟩
      have key := congrArg (fun d : PrefixDraw oracleRoles m _ => d tail h history)
        (ih (oracleRoles.toFunB a x) (fun p => s₂ ⟨oracleRoles.toFunB a x, p⟩)
          (fun sp h history => draw₁ (.down (oracleRoles.toFunB a x) sp) h
            ⟨⟨eraseOracle.map a x, eraseOracle.branch a x⟩, history⟩)
          (fun p v => draw₂ ⟨oracleRoles.toFunB a x, p⟩
            ⟨⟨eraseOracle.map a x, (congrArg (fun b => Transcript viewRoles (next b))
              (eraseOracle.branch a x)).mpr v.1⟩, by
                obtain ⟨tr, rfl⟩ := v
                cases a <;> rfl⟩))
      cases a <;> exact key

/-- Append oracle-verifier samplers. Each stage draws from the verifier's view, and the suffix
sampler is chosen from the shape path and the first stage's view. -/
def appendViewPrefixSampler {m : Type → Type} [Monad m] (s₁ : OracleProtocol)
    (s₂ : Path s₁ → OracleProtocol) (draw₁ : PrefixDraw viewRoles m s₁)
    (draw₂ : (p : Path s₁) → View s₁ p → PrefixDraw viewRoles m (s₂ p)) :
    Counterpart oracleRoles m (s₁.append s₂) (fun _ => Unit) :=
  appendPrefixSampler oracleRoles s₁ s₂ (PrefixDraw.ofView draw₁)
    (fun tr₁ => PrefixDraw.ofView (draw₂ tr₁.path (toView s₁ tr₁)))

/-- Appending view samplers is sampling with the combined view draw read through the view. -/
theorem appendViewPrefixSampler_eq_combineViewPrefixDraw {m : Type → Type} [Monad m]
    [LawfulMonad m] (s₁ : OracleProtocol) (s₂ : Path s₁ → OracleProtocol)
    (draw₁ : PrefixDraw viewRoles m s₁)
    (draw₂ : (p : Path s₁) → View s₁ p → PrefixDraw viewRoles m (s₂ p)) :
    appendViewPrefixSampler s₁ s₂ draw₁ draw₂ =
      prefixSampler oracleRoles (s₁.append s₂)
        (PrefixDraw.ofView (combineViewPrefixDraw s₁ s₂ draw₁ draw₂)) := by
  rw [appendViewPrefixSampler, appendPrefixSampler_eq_combinePrefixDraw,
    ofView_combineViewPrefixDraw]

end View


namespace KnowledgeStateFunction

variable {l}

/-! ### Sequential composition -/

variable {S : Type}

/-- The witness types of the composite at each cursor of `s₁.append s₂`: the prefix types `W₁`
at cursors in the prefix, and the suffix types `W₂ tr₁` at cursors in the suffix after the
prefix transcript `tr₁`. -/
def appendWitness : {s₁ : FreeM P Unit} → {s₂ : Path s₁ → FreeM P Unit} →
    (W₁ : ∀ (_stmt : S) {t} (sp : Cursor.Spine s₁ t), PartialTranscriptAt l sp → Type) →
    (W₂ : (tr₁ : Transcript l s₁) →
      ∀ (_stmt : S) {t} (sp : Cursor.Spine (s₂ tr₁.path) t), PartialTranscriptAt l sp →
        Type) →
    ∀ (_stmt : S) {t} (sp : Cursor.Spine (s₁.append s₂) t), PartialTranscriptAt l sp → Type
  | .pure _, _, _, W₂, stmt, _, sp, history => W₂ ⟨⟩ stmt sp history
  | .liftBind _ _, _, W₁, _, stmt, _, .root _, _ => W₁ stmt (.root _) ⟨⟩
  | .liftBind a cont, s₂, W₁, W₂, stmt, _, .down b tail, history =>
    PartialTranscriptAt.downCases l (a := a) (next := fun b => (cont b).append (fun p => s₂ ⟨b, p⟩))
      (motive := fun _ _ _ => Type)
      (fun x tail history => appendWitness (s₂ := fun p => s₂ ⟨l.toFunB a x, p⟩)
        (fun stmt {_} sp history => W₁ stmt (.down _ sp) ⟨⟨x, rfl⟩, history⟩) (fun tr => W₂ ⟨x, tr⟩)
        stmt tail history)
      b tail history

/-- The composite state on the witness types `appendWitness`: the prefix state before the seam and
the suffix state after it. -/
def appendToFun :
    {s₁ : FreeM P Unit} → {s₂ : Path s₁ → FreeM P Unit} →
    {Wmid : S → Transcript l s₁ → Type} → {W : S → Transcript l (s₁.append s₂) → Type} →
    {Win : S → Type} →
    {admissible : S → Prop} → {relIn : (stmt : S) → Win stmt → Prop} →
    {validMid : (stmt : S) → (tr : Transcript l s₁) → Wmid stmt tr → Prop} →
    {admissible₂ : Transcript l s₁ → S → Prop} →
    {relMid : (tr₁ : Transcript l s₁) → (stmt : S) → Wmid stmt tr₁ → Prop} →
    {validOutput : (stmt : S) → (tr : Transcript l (s₁.append s₂)) → W stmt tr → Prop} →
    (F₁ : KnowledgeStateFunction l s₁ S Wmid Win admissible relIn validMid) →
    (F₂ : (tr₁ : Transcript l s₁) → KnowledgeStateFunction l (s₂ tr₁.path)
      S (fun stmt tr₂ => W stmt (Transcript.append s₁ s₂ tr₁ tr₂)) (fun stmt => Wmid stmt tr₁)
        (admissible₂ tr₁)
      (relMid tr₁) (fun stmt tr₂ w => validOutput stmt (Transcript.append s₁ s₂ tr₁ tr₂) w)) →
    ∀ {t} (sp : Cursor.Spine (s₁.append s₂) t) (history : PartialTranscriptAt l sp) (stmt : S),
      appendWitness (s₂ := s₂) F₁.Witness (fun tr => (F₂ tr).Witness) stmt sp history → Prop
  | .pure _, _, _, _, _, _, _, _, _, _, _, _, F₂, _, sp, history => fun stmt => (F₂ ⟨⟩).toFun stmt
    sp history
  | .liftBind _ _, _, _, _, _, _, _, _, _, _, _, F₁, _, _, .root _, _ => fun stmt => F₁.toFun stmt
    (.root _) ⟨⟩
  | .liftBind a cont, s₂, Wmid, W, _, _, _, validMid, admissible₂, relMid, validOutput, F₁, F₂, t,
      .down b tail, history =>
    PartialTranscriptAt.downCases l (a := a) (next := fun b => (cont b).append (fun p => s₂ ⟨b, p⟩))
      (t := t)
      (motive := fun b tail history => (stmt : S) →
        appendWitness (s₂ := s₂) F₁.Witness (fun tr => (F₂ tr).Witness) stmt (.down b tail) history
          →
          Prop)
      (fun x tail history => appendToFun (s₂ := fun p => s₂ ⟨l.toFunB a x, p⟩)
        (Wmid := fun stmt tr => Wmid stmt ⟨x, tr⟩) (W := fun stmt tr => W stmt ⟨x, tr⟩)
        (validMid := fun stmt tr w => validMid stmt ⟨x, tr⟩ w)
        (admissible₂ := fun tr => admissible₂ ⟨x, tr⟩) (relMid := fun tr => relMid ⟨x, tr⟩)
        (validOutput := fun stmt tr w => validOutput stmt ⟨x, tr⟩ w)
        (F₁.child x) (fun tr => F₂ ⟨x, tr⟩) tail history)
      b tail history

/-- Input extraction of the composite: through the prefix leaf and the suffix input extraction
when the prefix is a leaf, and the prefix input extraction otherwise. -/
def appendExtractRoot :
    {s₁ : FreeM P Unit} → {s₂ : Path s₁ → FreeM P Unit} →
    {Wmid : S → Transcript l s₁ → Type} → {W : S → Transcript l (s₁.append s₂) → Type} →
    {Win : S → Type} →
    {admissible : S → Prop} → {relIn : (stmt : S) → Win stmt → Prop} →
    {validMid : (stmt : S) → (tr : Transcript l s₁) → Wmid stmt tr → Prop} →
    {admissible₂ : Transcript l s₁ → S → Prop} →
    {relMid : (tr₁ : Transcript l s₁) → (stmt : S) → Wmid stmt tr₁ → Prop} →
    {validOutput : (stmt : S) → (tr : Transcript l (s₁.append s₂)) → W stmt tr → Prop} →
    (F₁ : KnowledgeStateFunction l s₁ S Wmid Win admissible relIn validMid) →
    (F₂ : (tr₁ : Transcript l s₁) → KnowledgeStateFunction l (s₂ tr₁.path)
      S (fun stmt tr₂ => W stmt (Transcript.append s₁ s₂ tr₁ tr₂)) (fun stmt => Wmid stmt tr₁)
        (admissible₂ tr₁)
      (relMid tr₁) (fun stmt tr₂ w => validOutput stmt (Transcript.append s₁ s₂ tr₁ tr₂) w)) →
    (stmt : S) → appendWitness (s₂ := s₂) F₁.Witness (fun tr => (F₂ tr).Witness) stmt (.root _) ⟨⟩ →
      Win stmt
  | .pure _, _, _, _, _, _, _, _, _, _, _, F₁, F₂ => fun stmt w =>
    F₁.extractRoot stmt (F₁.extractLeaf stmt (.root _) ⟨⟩ ((F₂ ⟨⟩).extractRoot stmt w))
  | .liftBind _ _, _, _, _, _, _, _, _, _, _, _, F₁, _ => F₁.extractRoot

/-- Backward extraction of the composite: the prefix step, entering the suffix through
`appendExtractRoot` where a move reaches the seam, and the suffix step after it. -/
def appendExtractStep :
    {s₁ : FreeM P Unit} → {s₂ : Path s₁ → FreeM P Unit} →
    {Wmid : S → Transcript l s₁ → Type} → {W : S → Transcript l (s₁.append s₂) → Type} →
    {Win : S → Type} →
    {admissible : S → Prop} → {relIn : (stmt : S) → Win stmt → Prop} →
    {validMid : (stmt : S) → (tr : Transcript l s₁) → Wmid stmt tr → Prop} →
    {admissible₂ : Transcript l s₁ → S → Prop} →
    {relMid : (tr₁ : Transcript l s₁) → (stmt : S) → Wmid stmt tr₁ → Prop} →
    {validOutput : (stmt : S) → (tr : Transcript l (s₁.append s₂)) → W stmt tr → Prop} →
    (F₁ : KnowledgeStateFunction l s₁ S Wmid Win admissible relIn validMid) →
    (F₂ : (tr₁ : Transcript l s₁) → KnowledgeStateFunction l (s₂ tr₁.path)
      S (fun stmt tr₂ => W stmt (Transcript.append s₁ s₂ tr₁ tr₂)) (fun stmt => Wmid stmt tr₁)
        (admissible₂ tr₁)
      (relMid tr₁) (fun stmt tr₂ w => validOutput stmt (Transcript.append s₁ s₂ tr₁ tr₂) w)) →
    ∀ {a' : P.A} {next' : P.B a' → FreeM P Unit}
      (sp : Cursor.Spine (s₁.append s₂) (.liftBind a' next')) (history : PartialTranscriptAt l sp),
      (stmt : S) → (y : Move l a') →
      appendWitness (s₂ := s₂) F₁.Witness (fun tr => (F₂ tr).Witness) stmt
        (sp.comp (.down (l.toFunB a' y) (.root _))) (PartialTranscriptAt.snoc l sp history y) →
      appendWitness (s₂ := s₂) F₁.Witness (fun tr => (F₂ tr).Witness) stmt sp history
  | .pure _, _, _, _, _, _, _, _, _, _, _, _, F₂, _, _, sp, history =>
    fun stmt => (F₂ ⟨⟩).extractStep stmt sp history
  | .liftBind a _, s₂, Wmid, W, _, _, _, validMid, admissible₂, relMid, validOutput, F₁, F₂, _, _,
      .root _, _ => fun stmt y w =>
    F₁.extractStep stmt (.root _) ⟨⟩ y (appendExtractRoot
        (s₂ := fun p => s₂ ⟨l.toFunB a y, p⟩)
        (Wmid := fun stmt tr => Wmid stmt ⟨y, tr⟩) (W := fun stmt tr => W stmt ⟨y, tr⟩)
        (validMid := fun stmt tr w => validMid stmt ⟨y, tr⟩ w)
        (admissible₂ := fun tr => admissible₂ ⟨y, tr⟩) (relMid := fun tr => relMid ⟨y, tr⟩)
        (validOutput := fun stmt tr w => validOutput stmt ⟨y, tr⟩ w)
        (F₁.child y) (fun tr => F₂ ⟨y, tr⟩) stmt w)
  | .liftBind a cont, s₂, Wmid, W, _, _, _, validMid, admissible₂, relMid, validOutput, F₁, F₂,
      a', next',
      .down b tail, history =>
    PartialTranscriptAt.downCases l (a := a) (next := fun b => (cont b).append (fun p => s₂ ⟨b, p⟩))
      (t := .liftBind a' next')
      (motive := fun b (tail : Cursor.Spine ((cont b).append (fun p => s₂ ⟨b, p⟩))
          (.liftBind a' next')) history =>
        let sp : Cursor.Spine ((FreeM.liftBind a cont).append s₂) (.liftBind a' next') :=
          .down (next := fun b => (cont b).append (fun p => s₂ ⟨b, p⟩)) b tail
        (stmt : S) → (y : Move l a') →
        appendWitness (s₂ := s₂) F₁.Witness (fun tr => (F₂ tr).Witness) stmt
          (sp.comp (.down (l.toFunB a' y) (.root (next' (l.toFunB a' y)))))
          (PartialTranscriptAt.snoc l sp history y) →
        appendWitness (s₂ := s₂) F₁.Witness (fun tr => (F₂ tr).Witness) stmt sp history)
      (fun x tail history => appendExtractStep (s₂ := fun p => s₂ ⟨l.toFunB a x, p⟩)
        (Wmid := fun stmt tr => Wmid stmt ⟨x, tr⟩) (W := fun stmt tr => W stmt ⟨x, tr⟩)
        (validMid := fun stmt tr w => validMid stmt ⟨x, tr⟩ w)
        (admissible₂ := fun tr => admissible₂ ⟨x, tr⟩) (relMid := fun tr => relMid ⟨x, tr⟩)
        (validOutput := fun stmt tr w => validOutput stmt ⟨x, tr⟩ w)
        (F₁.child x) (fun tr => F₂ ⟨x, tr⟩) tail history)
      b tail history

/-- Leaf extraction of the composite, which is the suffix leaf extraction. -/
def appendExtractLeaf :
    {s₁ : FreeM P Unit} → {s₂ : Path s₁ → FreeM P Unit} →
    {Wmid : S → Transcript l s₁ → Type} → {W : S → Transcript l (s₁.append s₂) → Type} →
    {Win : S → Type} →
    {admissible : S → Prop} → {relIn : (stmt : S) → Win stmt → Prop} →
    {validMid : (stmt : S) → (tr : Transcript l s₁) → Wmid stmt tr → Prop} →
    {admissible₂ : Transcript l s₁ → S → Prop} →
    {relMid : (tr₁ : Transcript l s₁) → (stmt : S) → Wmid stmt tr₁ → Prop} →
    {validOutput : (stmt : S) → (tr : Transcript l (s₁.append s₂)) → W stmt tr → Prop} →
    (F₁ : KnowledgeStateFunction l s₁ S Wmid Win admissible relIn validMid) →
    (F₂ : (tr₁ : Transcript l s₁) → KnowledgeStateFunction l (s₂ tr₁.path)
      S (fun stmt tr₂ => W stmt (Transcript.append s₁ s₂ tr₁ tr₂)) (fun stmt => Wmid stmt tr₁)
        (admissible₂ tr₁)
      (relMid tr₁) (fun stmt tr₂ w => validOutput stmt (Transcript.append s₁ s₂ tr₁ tr₂) w)) →
    ∀ (sp : Cursor.Spine (s₁.append s₂) (.pure ⟨⟩)) (history : PartialTranscriptAt l sp) (stmt : S),
      W stmt (PartialTranscriptAt.complete l sp history) →
      appendWitness (s₂ := s₂) F₁.Witness (fun tr => (F₂ tr).Witness) stmt sp history
  | .pure _, _, _, _, _, _, _, _, _, _, _, _, F₂, sp, history => fun stmt => (F₂ ⟨⟩).extractLeaf
    stmt sp history
  | .liftBind a cont, s₂, Wmid, W, _, _, _, validMid, admissible₂, relMid, validOutput, F₁, F₂,
      .down b tail, history =>
    PartialTranscriptAt.downCases l (a := a) (next := fun b => (cont b).append (fun p => s₂ ⟨b, p⟩))
      (t := .pure ⟨⟩)
      (motive := fun b tail history => (stmt : S) →
        W stmt (PartialTranscriptAt.complete l (.down b tail) history) →
        appendWitness (s₂ := s₂) F₁.Witness (fun tr => (F₂ tr).Witness) stmt (.down b tail) history)
      (fun x tail history => appendExtractLeaf (s₂ := fun p => s₂ ⟨l.toFunB a x, p⟩)
        (Wmid := fun stmt tr => Wmid stmt ⟨x, tr⟩) (W := fun stmt tr => W stmt ⟨x, tr⟩)
        (validMid := fun stmt tr w => validMid stmt ⟨x, tr⟩ w)
        (admissible₂ := fun tr => admissible₂ ⟨x, tr⟩) (relMid := fun tr => relMid ⟨x, tr⟩)
        (validOutput := fun stmt tr w => validOutput stmt ⟨x, tr⟩ w)
        (F₁.child x) (fun tr => F₂ ⟨x, tr⟩) tail history)
      b tail history

/-- The composite root state implies the prefix root state at a witness with the same input
extraction. -/
theorem appendToFun_root :
    {s₁ : FreeM P Unit} → {s₂ : Path s₁ → FreeM P Unit} →
    {Wmid : S → Transcript l s₁ → Type} → {W : S → Transcript l (s₁.append s₂) → Type} →
    {Win : S → Type} →
    {admissible : S → Prop} → {relIn : (stmt : S) → Win stmt → Prop} →
    {validMid : (stmt : S) → (tr : Transcript l s₁) → Wmid stmt tr → Prop} →
    {admissible₂ : Transcript l s₁ → S → Prop} →
    {relMid : (tr₁ : Transcript l s₁) → (stmt : S) → Wmid stmt tr₁ → Prop} →
    {validOutput : (stmt : S) → (tr : Transcript l (s₁.append s₂)) → W stmt tr → Prop} →
    (F₁ : KnowledgeStateFunction l s₁ S Wmid Win admissible relIn validMid) →
    (F₂ : (tr₁ : Transcript l s₁) → KnowledgeStateFunction l (s₂ tr₁.path)
      S (fun stmt tr₂ => W stmt (Transcript.append s₁ s₂ tr₁ tr₂)) (fun stmt => Wmid stmt tr₁)
        (admissible₂ tr₁)
      (relMid tr₁) (fun stmt tr₂ w => validOutput stmt (Transcript.append s₁ s₂ tr₁ tr₂) w)) →
    (∀ tr₁ stmt w, (F₂ tr₁).toFun stmt (.root _) ⟨⟩ w →
      validMid stmt tr₁ ((F₂ tr₁).extractRoot stmt w)) →
    ∀ stmt w, appendToFun F₁ F₂ (.root _) ⟨⟩ stmt w →
      ∃ w₁, appendExtractRoot F₁ F₂ stmt w = F₁.extractRoot stmt w₁ ∧
        F₁.toFun stmt (.root _) ⟨⟩ w₁
  | .pure _, _, _, _, _, _, _, _, _, _, _, F₁, _, seam, stmt, w, h =>
    ⟨_, rfl, F₁.fullTranscript _ _ stmt _ (seam ⟨⟩ stmt w h)⟩
  | .liftBind _ _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, w, h => ⟨w, rfl, h⟩

/-- The composite state is preserved backwards across sender moves. -/
theorem appendToFun_send :
    {s₁ : FreeM P Unit} → {s₂ : Path s₁ → FreeM P Unit} →
    {Wmid : S → Transcript l s₁ → Type} → {W : S → Transcript l (s₁.append s₂) → Type} →
    {Win : S → Type} →
    {admissible : S → Prop} → {relIn : (stmt : S) → Win stmt → Prop} →
    {validMid : (stmt : S) → (tr : Transcript l s₁) → Wmid stmt tr → Prop} →
    {admissible₂ : Transcript l s₁ → S → Prop} →
    {relMid : (tr₁ : Transcript l s₁) → (stmt : S) → Wmid stmt tr₁ → Prop} →
    {validOutput : (stmt : S) → (tr : Transcript l (s₁.append s₂)) → W stmt tr → Prop} →
    (F₁ : KnowledgeStateFunction l s₁ S Wmid Win admissible relIn validMid) →
    (F₂ : (tr₁ : Transcript l s₁) → KnowledgeStateFunction l (s₂ tr₁.path)
      S (fun stmt tr₂ => W stmt (Transcript.append s₁ s₂ tr₁ tr₂)) (fun stmt => Wmid stmt tr₁)
        (admissible₂ tr₁)
      (relMid tr₁) (fun stmt tr₂ w => validOutput stmt (Transcript.append s₁ s₂ tr₁ tr₂) w)) →
    (∀ tr₁ stmt w, (F₂ tr₁).toFun stmt (.root _) ⟨⟩ w →
      validMid stmt tr₁ ((F₂ tr₁).extractRoot stmt w)) →
    ∀ {a' : P.A} {next' : P.B a' → FreeM P Unit}
      (sp : Cursor.Spine (s₁.append s₂) (.liftBind a' next'))
      (history : PartialTranscriptAt l sp) stmt,
      owner l a' = .sender → ∀ y w,
      appendToFun F₁ F₂ (sp.comp (.down (l.toFunB a' y) (.root _)))
        (PartialTranscriptAt.snoc l sp history y) stmt w →
      appendToFun F₁ F₂ sp history stmt (appendExtractStep F₁ F₂ sp history stmt y w)
  | .pure _, _, _, _, _, _, _, _, _, _, _, _, F₂, _, _, _, sp, history, stmt, ho, y, w, h =>
    (F₂ ⟨⟩).proverMove sp history stmt ho y w h
  | .liftBind a _, s₂, Wmid, W, _, _, _, validMid, admissible₂, relMid, validOutput, F₁, F₂,
      seam, _, _, .root _, _, stmt, ho, y, w, h => by
    obtain ⟨w₁, he, h₁⟩ := appendToFun_root (s₂ := fun p => s₂ ⟨l.toFunB a y, p⟩)
          (Wmid := fun stmt tr => Wmid stmt ⟨y, tr⟩) (W := fun stmt tr => W stmt ⟨y, tr⟩)
          (validMid := fun stmt tr w => validMid stmt ⟨y, tr⟩ w)
          (admissible₂ := fun tr => admissible₂ ⟨y, tr⟩) (relMid := fun tr => relMid ⟨y, tr⟩)
          (validOutput := fun stmt tr w => validOutput stmt ⟨y, tr⟩ w)
          (F₁.child y) (fun tr => F₂ ⟨y, tr⟩) (fun tr => seam ⟨y, tr⟩) stmt w h
    replace he : _ = w₁ := he
    subst he
    exact F₁.proverMove (.root _) ⟨⟩ stmt ho y _ h₁
  | .liftBind a _, s₂, Wmid, W, _, _, _, validMid, admissible₂, relMid, validOutput, F₁, F₂,
      seam, _, _, .down _ tail, history, stmt, ho, y, w, h => by
    rcases history with ⟨⟨x, rfl⟩, history⟩
    exact appendToFun_send (s₂ := fun p => s₂ ⟨l.toFunB a x, p⟩)
          (Wmid := fun stmt tr => Wmid stmt ⟨x, tr⟩) (W := fun stmt tr => W stmt ⟨x, tr⟩)
          (validMid := fun stmt tr w => validMid stmt ⟨x, tr⟩ w)
          (admissible₂ := fun tr => admissible₂ ⟨x, tr⟩) (relMid := fun tr => relMid ⟨x, tr⟩)
          (validOutput := fun stmt tr w => validOutput stmt ⟨x, tr⟩ w)
          (F₁.child x) (fun tr => F₂ ⟨x, tr⟩) (fun tr => seam ⟨x, tr⟩) tail history stmt ho y w
          h

/-- Accepted suffix outputs give the composite state at the leaf. -/
theorem appendToFun_leaf :
    {s₁ : FreeM P Unit} → {s₂ : Path s₁ → FreeM P Unit} →
    {Wmid : S → Transcript l s₁ → Type} → {W : S → Transcript l (s₁.append s₂) → Type} →
    {Win : S → Type} →
    {admissible : S → Prop} → {relIn : (stmt : S) → Win stmt → Prop} →
    {validMid : (stmt : S) → (tr : Transcript l s₁) → Wmid stmt tr → Prop} →
    {admissible₂ : Transcript l s₁ → S → Prop} →
    {relMid : (tr₁ : Transcript l s₁) → (stmt : S) → Wmid stmt tr₁ → Prop} →
    {validOutput : (stmt : S) → (tr : Transcript l (s₁.append s₂)) → W stmt tr → Prop} →
    (F₁ : KnowledgeStateFunction l s₁ S Wmid Win admissible relIn validMid) →
    (F₂ : (tr₁ : Transcript l s₁) → KnowledgeStateFunction l (s₂ tr₁.path)
      S (fun stmt tr₂ => W stmt (Transcript.append s₁ s₂ tr₁ tr₂)) (fun stmt => Wmid stmt tr₁)
        (admissible₂ tr₁)
      (relMid tr₁) (fun stmt tr₂ w => validOutput stmt (Transcript.append s₁ s₂ tr₁ tr₂) w)) →
    (∀ tr₁ stmt w, (F₂ tr₁).toFun stmt (.root _) ⟨⟩ w →
      validMid stmt tr₁ ((F₂ tr₁).extractRoot stmt w)) →
    ∀ (sp : Cursor.Spine (s₁.append s₂) (.pure ⟨⟩)) (history : PartialTranscriptAt l sp) stmt w,
      validOutput stmt (PartialTranscriptAt.complete l sp history) w →
      appendToFun F₁ F₂ sp history stmt (appendExtractLeaf F₁ F₂ sp history stmt w)
  | .pure _, _, _, _, _, _, _, _, _, _, _, _, F₂, _, sp, history, stmt, w, h =>
    (F₂ ⟨⟩).fullTranscript sp history stmt w h
  | .liftBind a _, s₂, Wmid, W, _, _, _, validMid, admissible₂, relMid, validOutput, F₁, F₂, seam,
      .down _ tail, history, stmt, w, h => by
    rcases history with ⟨⟨x, rfl⟩, history⟩
    exact appendToFun_leaf (s₂ := fun p => s₂ ⟨l.toFunB a x, p⟩)
          (Wmid := fun stmt tr => Wmid stmt ⟨x, tr⟩) (W := fun stmt tr => W stmt ⟨x, tr⟩)
          (validMid := fun stmt tr w => validMid stmt ⟨x, tr⟩ w)
          (admissible₂ := fun tr => admissible₂ ⟨x, tr⟩) (relMid := fun tr => relMid ⟨x, tr⟩)
          (validOutput := fun stmt tr w => validOutput stmt ⟨x, tr⟩ w)
          (F₁.child x) (fun tr => F₂ ⟨x, tr⟩) (fun tr => seam ⟨x, tr⟩) tail history stmt w h


section append

variable {s₁ : FreeM P Unit} {s₂ : Path s₁ → FreeM P Unit}
  {Wmid : S → Transcript l s₁ → Type}
    {W : S → Transcript l (s₁.append s₂) → Type} {Win : S → Type}
  {admissible : S → Prop} {relIn : (stmt : S) → Win stmt → Prop}
  {validMid : (stmt : S) → (tr : Transcript l s₁) → Wmid stmt tr → Prop}
  {admissible₂ : Transcript l s₁ → S → Prop}
  {relMid : (tr₁ : Transcript l s₁) → (stmt : S) → Wmid stmt tr₁ → Prop}
  {validOutput : (stmt : S) → (tr : Transcript l (s₁.append s₂)) → W stmt tr → Prop}

/-- Sequential composition of knowledge state functions. The suffix state functions are indexed
by the prefix transcript, so their states, witnesses and extractors may read every prefix
oracle message. The seam asks that a suffix root state extracts a witness that the prefix accepts
as a valid output on that transcript. -/
def append (F₁ : KnowledgeStateFunction l s₁ S Wmid Win admissible relIn validMid)
    (F₂ : (tr₁ : Transcript l s₁) → KnowledgeStateFunction l (s₂ tr₁.path)
      S (fun stmt tr₂ => W stmt (Transcript.append s₁ s₂ tr₁ tr₂)) (fun stmt => Wmid stmt tr₁)
        (admissible₂ tr₁)
      (relMid tr₁) (fun stmt tr₂ w => validOutput stmt (Transcript.append s₁ s₂ tr₁ tr₂) w))
    (seam : ∀ tr₁ stmt w, (F₂ tr₁).toFun stmt (.root _) ⟨⟩ w →
      validMid stmt tr₁ ((F₂ tr₁).extractRoot stmt w)) :
    KnowledgeStateFunction l (s₁.append s₂) S W Win admissible relIn validOutput where
  Witness := appendWitness F₁.Witness (fun tr => (F₂ tr).Witness)
  toFun stmt {_} sp history := appendToFun F₁ F₂ sp history stmt
  extractRoot := appendExtractRoot F₁ F₂
  extractStep stmt {_ _} sp history := appendExtractStep F₁ F₂ sp history stmt
  extractLeaf stmt sp history := appendExtractLeaf F₁ F₂ sp history stmt
  emptyTranscript stmt hadm w h := by
    obtain ⟨w₁, he, h₁⟩ := appendToFun_root F₁ F₂ seam stmt w h
    exact he ▸ F₁.emptyTranscript stmt hadm w₁ h₁
  proverMove := appendToFun_send F₁ F₂ seam
  fullTranscript := appendToFun_leaf F₁ F₂ seam

/-- A composite root state comes from a prefix root state with the same input extraction. -/
theorem root_append
    (F₁ : KnowledgeStateFunction l s₁ S Wmid Win admissible relIn validMid)
    (F₂ : (tr₁ : Transcript l s₁) → KnowledgeStateFunction l (s₂ tr₁.path)
      S (fun stmt tr₂ => W stmt (Transcript.append s₁ s₂ tr₁ tr₂)) (fun stmt => Wmid stmt tr₁)
        (admissible₂ tr₁)
      (relMid tr₁) (fun stmt tr₂ w => validOutput stmt (Transcript.append s₁ s₂ tr₁ tr₂) w))
    (seam : ∀ tr₁ stmt w, (F₂ tr₁).toFun stmt (.root _) ⟨⟩ w →
      validMid stmt tr₁ ((F₂ tr₁).extractRoot stmt w))
    (stmt : S) (w : (append F₁ F₂ seam).Witness stmt (.root _) ⟨⟩)
    (h : (append F₁ F₂ seam).toFun stmt (.root _) ⟨⟩ w) :
    ∃ w₁, (append F₁ F₂ seam).extractRoot stmt w = F₁.extractRoot stmt w₁ ∧
      F₁.toFun stmt (.root _) ⟨⟩ w₁ :=
  appendToFun_root F₁ F₂ seam stmt w h

end append

/-- Over a leaf prefix, backward extraction of the composite is suffix extraction. -/
theorem extractFrom_append_pure {u : Unit}
    {s₂ : Path (FreeM.pure (P := P) u) → FreeM P Unit}
    {Wmid : S → Transcript l (FreeM.pure u) → Type}
      {W : S → Transcript l ((FreeM.pure u).append s₂) →
      Type}
    {Win : S → Type} {admissible : S → Prop} {relIn : (stmt : S) → Win stmt → Prop}
    {validMid : (stmt : S) → (tr : Transcript l (FreeM.pure u)) → Wmid stmt tr → Prop}
    {admissible₂ : Transcript l (FreeM.pure u) → S → Prop}
    {relMid : (tr₁ : Transcript l (FreeM.pure u)) → (stmt : S) → Wmid stmt tr₁ → Prop}
    {validOutput : (stmt : S) → (tr : Transcript l ((FreeM.pure u).append s₂)) → W stmt tr → Prop}
    (F₁ : KnowledgeStateFunction l (FreeM.pure u) S Wmid Win admissible relIn validMid)
    (F₂ : (tr₁ : Transcript l (FreeM.pure u)) →
      KnowledgeStateFunction l (s₂ tr₁.path)
      S (fun stmt tr₂ => W stmt (Transcript.append _ s₂ tr₁ tr₂)) (fun stmt => Wmid stmt tr₁)
        (admissible₂ tr₁)
      (relMid tr₁) (fun stmt tr₂ w => validOutput stmt (Transcript.append _ s₂ tr₁ tr₂) w))
    (seam : ∀ tr₁ stmt w, (F₂ tr₁).toFun stmt (.root _) ⟨⟩ w →
      validMid stmt tr₁ ((F₂ tr₁).extractRoot stmt w))
    (stmt : S) : ∀ {t : FreeM P Unit} (sp : Cursor.Spine (s₂ ⟨⟩) t)
      (history : PartialTranscriptAt l sp) (tr : Transcript l t)
      (w : W stmt (PartialTranscriptAt.completeWith l sp history tr)),
      (append (s₂ := s₂) F₁ F₂ seam).extractFrom stmt sp history tr w =
        (F₂ ⟨⟩).extractFrom stmt sp history tr w
  | .pure _, _, _, _, _ => rfl
  | .liftBind _ _, sp, history, ⟨y, tr⟩, w =>
    congrArg ((F₂ ⟨⟩).extractStep stmt sp history y)
      (extractFrom_append_pure F₁ F₂ seam stmt (sp.comp _) (PartialTranscriptAt.snoc l sp history y)
        tr w)

/-- Below a first prefix move, backward extraction of the composite is extraction of the
composite of the restricted prefix state function with the matching suffix family. The output
witness is transported to the completed transcript of either side. -/
theorem extractFrom_append_down {a : P.A} {cont : P.B a → FreeM P Unit}
    {s₂ : Path (FreeM.liftBind a cont) → FreeM P Unit}
    {Wmid : S → Transcript l (FreeM.liftBind a cont) → Type}
    {W : S → Transcript l ((FreeM.liftBind a cont).append s₂) → Type} {Win : S → Type}
    {admissible : S → Prop} {relIn : (stmt : S) → Win stmt → Prop}
    {validMid : (stmt : S) → (tr : Transcript l (FreeM.liftBind a cont)) → Wmid stmt tr → Prop}
    {admissible₂ : Transcript l (FreeM.liftBind a cont) → S → Prop}
    {relMid : (tr₁ : Transcript l (FreeM.liftBind a cont)) → (stmt : S) → Wmid stmt tr₁ → Prop}
    {validOutput : (stmt : S) → (tr : Transcript l ((FreeM.liftBind a cont).append s₂)) →
      W stmt tr → Prop}
    (F₁ : KnowledgeStateFunction l (FreeM.liftBind a cont) S Wmid Win admissible
    relIn validMid)
    (F₂ : (tr₁ : Transcript l (FreeM.liftBind a cont)) →
      KnowledgeStateFunction l (s₂ tr₁.path)
      S (fun stmt tr₂ => W stmt (Transcript.append _ s₂ tr₁ tr₂)) (fun stmt => Wmid stmt tr₁)
        (admissible₂ tr₁)
      (relMid tr₁) (fun stmt tr₂ w => validOutput stmt (Transcript.append _ s₂ tr₁ tr₂) w))
    (seam : ∀ tr₁ stmt w, (F₂ tr₁).toFun stmt (.root _) ⟨⟩ w →
      validMid stmt tr₁ ((F₂ tr₁).extractRoot stmt w))
    (stmt : S) (x : Move l a) : ∀ {t : FreeM P Unit}
      (sp : Cursor.Spine ((cont (l.toFunB a x)).append (fun p => s₂ ⟨l.toFunB a x, p⟩)) t)
      (history : PartialTranscriptAt l sp) (tr : Transcript l t) {α : Type} (w : α)
      (e : α = W stmt (PartialTranscriptAt.completeWith l (.down _ sp) ⟨⟨x, rfl⟩, history⟩ tr))
      (e' : α = W stmt ⟨x, PartialTranscriptAt.completeWith l sp history tr⟩),
      (append (s₂ := s₂) F₁ F₂ seam).extractFrom stmt (.down _ sp) ⟨⟨x, rfl⟩, history⟩ tr
          (cast e w) =
        (append (s₂ := fun p => s₂ ⟨l.toFunB a x, p⟩)
          (Wmid := fun stmt tr => Wmid stmt ⟨x, tr⟩) (W := fun stmt tr => W stmt ⟨x, tr⟩)
          (validMid := fun stmt tr w => validMid stmt ⟨x, tr⟩ w)
          (admissible₂ := fun tr => admissible₂ ⟨x, tr⟩) (relMid := fun tr => relMid ⟨x, tr⟩)
          (validOutput := fun stmt tr w => validOutput stmt ⟨x, tr⟩ w)
          (F₁.child x) (fun tr => F₂ ⟨x, tr⟩) (fun tr => seam ⟨x, tr⟩)).extractFrom
            stmt sp history tr (cast e' w)
  | .pure _, _, _, _, _, _, _, _ => rfl
  | .liftBind _ _, sp, history, ⟨y, tr⟩, _, w, e, e' =>
    congrArg ((append (s₂ := fun p => s₂ ⟨l.toFunB a x, p⟩)
          (Wmid := fun stmt tr => Wmid stmt ⟨x, tr⟩) (W := fun stmt tr => W stmt ⟨x, tr⟩)
          (validMid := fun stmt tr w => validMid stmt ⟨x, tr⟩ w)
          (admissible₂ := fun tr => admissible₂ ⟨x, tr⟩) (relMid := fun tr => relMid ⟨x, tr⟩)
          (validOutput := fun stmt tr w => validOutput stmt ⟨x, tr⟩ w)
          (F₁.child x) (fun tr => F₂ ⟨x, tr⟩) (fun tr => seam ⟨x, tr⟩)).extractStep
            stmt sp history y)
      (extractFrom_append_down F₁ F₂ seam stmt x (sp.comp _)
        (PartialTranscriptAt.snoc l sp history y) tr w e e')

/-- `extractFrom_append_down` for an output witness typed at the restricted composite's
completed transcript: the restricted composite's extraction receives the witness unchanged, and
`PartialTranscriptAt.completeWith_down` transports it for the composite's extraction. -/
theorem extractFrom_append_down_family {a : P.A} {cont : P.B a → FreeM P Unit}
    {s₂ : Path (FreeM.liftBind a cont) → FreeM P Unit}
    {Wmid : S → Transcript l (FreeM.liftBind a cont) → Type}
    {W : S → Transcript l ((FreeM.liftBind a cont).append s₂) → Type} {Win : S → Type}
    {admissible : S → Prop} {relIn : (stmt : S) → Win stmt → Prop}
    {validMid : (stmt : S) → (tr : Transcript l (FreeM.liftBind a cont)) → Wmid stmt tr → Prop}
    {admissible₂ : Transcript l (FreeM.liftBind a cont) → S → Prop}
    {relMid : (tr₁ : Transcript l (FreeM.liftBind a cont)) → (stmt : S) → Wmid stmt tr₁ → Prop}
    {validOutput : (stmt : S) → (tr : Transcript l ((FreeM.liftBind a cont).append s₂)) →
      W stmt tr → Prop}
    (F₁ : KnowledgeStateFunction l (FreeM.liftBind a cont) S Wmid Win admissible
    relIn validMid)
    (F₂ : (tr₁ : Transcript l (FreeM.liftBind a cont)) →
      KnowledgeStateFunction l (s₂ tr₁.path)
      S (fun stmt tr₂ => W stmt (Transcript.append _ s₂ tr₁ tr₂)) (fun stmt => Wmid stmt tr₁)
        (admissible₂ tr₁)
      (relMid tr₁) (fun stmt tr₂ w => validOutput stmt (Transcript.append _ s₂ tr₁ tr₂) w))
    (seam : ∀ tr₁ stmt w, (F₂ tr₁).toFun stmt (.root _) ⟨⟩ w →
      validMid stmt tr₁ ((F₂ tr₁).extractRoot stmt w))
    (stmt : S) (x : Move l a) {t : FreeM P Unit}
    (sp : Cursor.Spine ((cont (l.toFunB a x)).append (fun p => s₂ ⟨l.toFunB a x, p⟩)) t)
    (history : PartialTranscriptAt l sp) (tr : Transcript l t)
    (w : W stmt ⟨x, PartialTranscriptAt.completeWith l sp history tr⟩) :
    (append (s₂ := s₂) F₁ F₂ seam).extractFrom stmt (.down _ sp) ⟨⟨x, rfl⟩, history⟩ tr
        (cast (congrArg (W stmt) (PartialTranscriptAt.completeWith_down l
          (next := fun b => (cont b).append (fun p => s₂ ⟨b, p⟩)) x sp history tr).symm) w) =
      (append (s₂ := fun p => s₂ ⟨l.toFunB a x, p⟩)
        (Wmid := fun stmt tr => Wmid stmt ⟨x, tr⟩) (W := fun stmt tr => W stmt ⟨x, tr⟩)
        (validMid := fun stmt tr w => validMid stmt ⟨x, tr⟩ w)
        (admissible₂ := fun tr => admissible₂ ⟨x, tr⟩) (relMid := fun tr => relMid ⟨x, tr⟩)
        (validOutput := fun stmt tr w => validOutput stmt ⟨x, tr⟩ w)
        (F₁.child x) (fun tr => F₂ ⟨x, tr⟩) (fun tr => seam ⟨x, tr⟩)).extractFrom
          stmt sp history tr w :=
  extractFrom_append_down F₁ F₂ seam stmt x sp history tr w _ rfl

/-- Backward extraction along an appended transcript runs the suffix extraction and then the
prefix extraction from its input witness. -/
theorem extractAlong_append :
    {s₁ : FreeM P Unit} → {s₂ : Path s₁ → FreeM P Unit} →
    {Wmid : S → Transcript l s₁ → Type} → {W : S → Transcript l (s₁.append s₂) → Type} →
    {Win : S → Type} →
    {admissible : S → Prop} → {relIn : (stmt : S) → Win stmt → Prop} →
    {validMid : (stmt : S) → (tr : Transcript l s₁) → Wmid stmt tr → Prop} →
    {admissible₂ : Transcript l s₁ → S → Prop} →
    {relMid : (tr₁ : Transcript l s₁) → (stmt : S) → Wmid stmt tr₁ → Prop} →
    {validOutput : (stmt : S) → (tr : Transcript l (s₁.append s₂)) → W stmt tr → Prop} →
    (F₁ : KnowledgeStateFunction l s₁ S Wmid Win admissible relIn validMid) →
    (F₂ : (tr₁ : Transcript l s₁) → KnowledgeStateFunction l (s₂ tr₁.path)
      S (fun stmt tr₂ => W stmt (Transcript.append s₁ s₂ tr₁ tr₂)) (fun stmt => Wmid stmt tr₁)
        (admissible₂ tr₁)
      (relMid tr₁) (fun stmt tr₂ w => validOutput stmt (Transcript.append s₁ s₂ tr₁ tr₂) w)) →
    (seam : ∀ tr₁ stmt w, (F₂ tr₁).toFun stmt (.root _) ⟨⟩ w →
      validMid stmt tr₁ ((F₂ tr₁).extractRoot stmt w)) →
    ∀ (stmt : S) (tr₁ : Transcript l s₁) (tr₂ : Transcript l (s₂ tr₁.path))
      (w : W stmt (Transcript.append s₁ s₂ tr₁ tr₂)),
      (append (s₂ := s₂) F₁ F₂ seam).extractAlong stmt (Transcript.append s₁ s₂ tr₁ tr₂) w =
        F₁.extractAlong stmt tr₁ ((F₂ tr₁).extractAlong stmt tr₂ w)
  | .pure _, _, _, _, _, _, _, _, _, _, _, F₁, F₂, seam, stmt, _, tr₂, _ =>
    congrArg (fun z => F₁.extractRoot stmt (F₁.extractLeaf stmt (.root _) ⟨⟩
      ((F₂ ⟨⟩).extractRoot stmt z)))
      (extractFrom_append_pure F₁ F₂ seam stmt (.root _) ⟨⟩ tr₂ _)
  | .liftBind a _, s₂, Wmid, W, _, _, _, validMid, admissible₂, relMid, validOutput, F₁, F₂, seam,
      stmt, ⟨x, tr₁⟩, tr₂, w =>
    congrArg (fun z => F₁.extractRoot stmt (F₁.extractStep stmt (.root _) ⟨⟩ x z))
      (((congrArg (appendExtractRoot (s₂ := fun p => s₂ ⟨l.toFunB a x, p⟩)
          (Wmid := fun stmt tr => Wmid stmt ⟨x, tr⟩) (W := fun stmt tr => W stmt ⟨x, tr⟩)
          (validMid := fun stmt tr w => validMid stmt ⟨x, tr⟩ w)
          (admissible₂ := fun tr => admissible₂ ⟨x, tr⟩) (relMid := fun tr => relMid ⟨x, tr⟩)
          (validOutput := fun stmt tr w => validOutput stmt ⟨x, tr⟩ w)
          (F₁.child x) (fun tr => F₂ ⟨x, tr⟩) stmt)
        (extractFrom_append_down F₁ F₂ seam stmt x (.root _) ⟨⟩ _ w
          (congrArg (W stmt) (PartialTranscriptAt.completeWith_root l _).symm)
          (congrArg (fun tr => W stmt ⟨x, tr⟩)
            (PartialTranscriptAt.completeWith_root l _).symm))).trans
        (extractAlong_append (s₂ := fun p => s₂ ⟨l.toFunB a x, p⟩)
          (Wmid := fun stmt tr => Wmid stmt ⟨x, tr⟩) (W := fun stmt tr => W stmt ⟨x, tr⟩)
          (validMid := fun stmt tr w => validMid stmt ⟨x, tr⟩ w)
          (admissible₂ := fun tr => admissible₂ ⟨x, tr⟩) (relMid := fun tr => relMid ⟨x, tr⟩)
          (validOutput := fun stmt tr w => validOutput stmt ⟨x, tr⟩ w)
          (F₁.child x) (fun tr => F₂ ⟨x, tr⟩) (fun tr => seam ⟨x, tr⟩) stmt tr₁ tr₂ w)).trans
        (extractFrom_child F₁ stmt x (.root _) ⟨⟩ tr₁ ((F₂ ⟨x, tr₁⟩).extractAlong stmt tr₂ w)
          (congrArg (Wmid stmt) (PartialTranscriptAt.completeWith_root l (s := .liftBind a _) ⟨x,
            tr₁⟩).symm)
          (congrArg (fun tr => Wmid stmt ⟨x, tr⟩)
            (PartialTranscriptAt.completeWith_root l tr₁).symm)).symm)

/-- At a completed composite transcript, the composite state on the leaf witness is the
suffix state on its own leaf witness. -/
theorem toFun_leafWitness_append :
    {s₁ : FreeM P Unit} → {s₂ : Path s₁ → FreeM P Unit} →
    {Wmid : S → Transcript l s₁ → Type} → {W : S → Transcript l (s₁.append s₂) → Type} →
    {Win : S → Type} →
    {admissible : S → Prop} → {relIn : (stmt : S) → Win stmt → Prop} →
    {validMid : (stmt : S) → (tr : Transcript l s₁) → Wmid stmt tr → Prop} →
    {admissible₂ : Transcript l s₁ → S → Prop} →
    {relMid : (tr₁ : Transcript l s₁) → (stmt : S) → Wmid stmt tr₁ → Prop} →
    {validOutput : (stmt : S) → (tr : Transcript l (s₁.append s₂)) → W stmt tr → Prop} →
    (F₁ : KnowledgeStateFunction l s₁ S Wmid Win admissible relIn validMid) →
    (F₂ : (tr₁ : Transcript l s₁) → KnowledgeStateFunction l (s₂ tr₁.path)
      S (fun stmt tr₂ => W stmt (Transcript.append s₁ s₂ tr₁ tr₂)) (fun stmt => Wmid stmt tr₁)
        (admissible₂ tr₁)
      (relMid tr₁) (fun stmt tr₂ w => validOutput stmt (Transcript.append s₁ s₂ tr₁ tr₂) w)) →
    (seam : ∀ tr₁ stmt w, (F₂ tr₁).toFun stmt (.root _) ⟨⟩ w →
      validMid stmt tr₁ ((F₂ tr₁).extractRoot stmt w)) →
    ∀ (stmt : S) (tr₁ : Transcript l s₁) (tr₂ : Transcript l (s₂ tr₁.path))
      (w : W stmt (Transcript.append s₁ s₂ tr₁ tr₂)),
      (append (s₂ := s₂) F₁ F₂ seam).toFun
          stmt (completeSpine l (Transcript.append s₁ s₂ tr₁ tr₂)) (completeMoves l _)
          ((append (s₂ := s₂) F₁ F₂ seam).leafWitness stmt _ w) ↔
        (F₂ tr₁).toFun stmt (completeSpine l tr₂) (completeMoves l tr₂)
          ((F₂ tr₁).leafWitness stmt tr₂ w)
  | .pure _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => Iff.rfl
  | .liftBind a _, s₂, Wmid, W, _, _, _, validMid, admissible₂, relMid, validOutput, F₁, F₂, seam,
      stmt, ⟨x, tr₁⟩, tr₂, w =>
    toFun_leafWitness_append (s₂ := fun p => s₂ ⟨l.toFunB a x, p⟩)
          (Wmid := fun stmt tr => Wmid stmt ⟨x, tr⟩) (W := fun stmt tr => W stmt ⟨x, tr⟩)
          (validMid := fun stmt tr w => validMid stmt ⟨x, tr⟩ w)
          (admissible₂ := fun tr => admissible₂ ⟨x, tr⟩) (relMid := fun tr => relMid ⟨x, tr⟩)
          (validOutput := fun stmt tr w => validOutput stmt ⟨x, tr⟩ w)
          (F₁.child x) (fun tr => F₂ ⟨x, tr⟩) (fun tr => seam ⟨x, tr⟩) stmt tr₁ tr₂ w

end KnowledgeStateFunction

variable {P : PFunctor.{uA, 0}} (l : PFunctor.Lens P rolePoly)

namespace KnowledgeStateFunction

variable {l} {S : Type}

/-- Bounds compose along the composite: prefix challenges keep the prefix bound and suffix
challenges keep the bound of the suffix state function at their prefix transcript. -/
theorem BoundedAt.append :
    {s₁ : FreeM P Unit} → {s₂ : Path s₁ → FreeM P Unit} →
    {Wmid : S → Transcript l s₁ → Type} → {W : S → Transcript l (s₁.append s₂) → Type} →
    {Win : S → Type} →
    {admissible : S → Prop} → {relIn : (stmt : S) → Win stmt → Prop} →
    {validMid : (stmt : S) → (tr : Transcript l s₁) → Wmid stmt tr → Prop} →
    {admissible₂ : Transcript l s₁ → S → Prop} →
    {relMid : (tr₁ : Transcript l s₁) → (stmt : S) → Wmid stmt tr₁ → Prop} →
    {validOutput : (stmt : S) → (tr : Transcript l (s₁.append s₂)) → W stmt tr → Prop} →
    (F₁ : KnowledgeStateFunction l s₁ S Wmid Win admissible relIn validMid) →
    (F₂ : (tr₁ : Transcript l s₁) → KnowledgeStateFunction l (s₂ tr₁.path)
      S (fun stmt tr₂ => W stmt (Transcript.append s₁ s₂ tr₁ tr₂)) (fun stmt => Wmid stmt tr₁)
        (admissible₂ tr₁)
      (relMid tr₁) (fun stmt tr₂ w => validOutput stmt (Transcript.append s₁ s₂ tr₁ tr₂) w)) →
    (seam : ∀ tr₁ stmt w, (F₂ tr₁).toFun stmt (.root _) ⟨⟩ w →
      validMid stmt tr₁ ((F₂ tr₁).extractRoot stmt w)) →
    ∀ (draw₁ : PrefixDraw l ProbComp s₁)
      (draw₂ : (tr₁ : Transcript l s₁) → PrefixDraw l ProbComp (s₂ tr₁.path))
      (ε₁ : PrefixError l s₁)
      (ε₂ : (tr₁ : Transcript l s₁) → PrefixError l (s₂ tr₁.path))
      (stmt : S), F₁.BoundedAt draw₁ ε₁ stmt →
      (∀ tr₁, (F₂ tr₁).BoundedAt (draw₂ tr₁)
        (ε₂ tr₁) stmt) →
      (append (s₂ := s₂) F₁ F₂ seam).BoundedAt (combinePrefixDraw l s₁ s₂ draw₁ draw₂)
        (combinePrefixDraw (m := fun _ => ℝ≥0∞) l s₁ s₂ ε₁ ε₂) stmt
  | .pure _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h₂ => h₂ ⟨⟩
  | .liftBind a cont, s₂, Wmid, W, _, _, _, validMid, admissible₂, relMid, validOutput, F₁, F₂,
      seam, draw₁, draw₂, ε₁, ε₂, stmt, h₁, h₂ => by
    intro a' next' sp ho history
    cases sp with
    | root =>
      refine le_trans (measure_mono ?_) (h₁ a cont (.root _) ho ⟨⟩)
      rintro y ⟨wit, hbad, hgood⟩
      obtain ⟨w₁, he, hw₁⟩ := appendToFun_root (s₂ := fun p => s₂ ⟨l.toFunB a y, p⟩)
          (Wmid := fun stmt tr => Wmid stmt ⟨y, tr⟩) (W := fun stmt tr => W stmt ⟨y, tr⟩)
          (validMid := fun stmt tr w => validMid stmt ⟨y, tr⟩ w)
          (admissible₂ := fun tr => admissible₂ ⟨y, tr⟩) (relMid := fun tr => relMid ⟨y, tr⟩)
          (validOutput := fun stmt tr w => validOutput stmt ⟨y, tr⟩ w)
          (F₁.child y) (fun tr => F₂ ⟨y, tr⟩) (fun tr => seam ⟨y, tr⟩) stmt wit hgood
      replace he : _ = w₁ := he
      subst he
      exact ⟨_, hbad, hw₁⟩
    | down _ tail =>
      rcases history with ⟨⟨x, rfl⟩, history⟩
      exact BoundedAt.append (s₂ := fun p => s₂ ⟨l.toFunB a x, p⟩)
          (Wmid := fun stmt tr => Wmid stmt ⟨x, tr⟩) (W := fun stmt tr => W stmt ⟨x, tr⟩)
          (validMid := fun stmt tr w => validMid stmt ⟨x, tr⟩ w)
          (admissible₂ := fun tr => admissible₂ ⟨x, tr⟩) (relMid := fun tr => relMid ⟨x, tr⟩)
          (validOutput := fun stmt tr w => validOutput stmt ⟨x, tr⟩ w)
          (F₁.child x) (fun tr => F₂ ⟨x, tr⟩) (fun tr => seam ⟨x, tr⟩)
        (fun sp ho history => draw₁ (.down _ sp) ho ⟨⟨x, rfl⟩, history⟩) (fun tr => draw₂ ⟨x, tr⟩)
        (fun sp ho history => ε₁ (.down _ sp) ho ⟨⟨x, rfl⟩, history⟩) (fun tr => ε₂ ⟨x, tr⟩) stmt
        (h₁.child x) (fun tr => h₂ ⟨x, tr⟩) a' next' tail ho history

end KnowledgeStateFunction

end Interactive
