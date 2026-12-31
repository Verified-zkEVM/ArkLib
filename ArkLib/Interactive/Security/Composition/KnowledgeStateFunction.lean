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
* `LocallyBounded.append` in `Composition/RoundByRoundKnowledge.lean` gives each challenge
  the draw and error of its stage. The prefix path selects the suffix draw and error.
* `KnowledgeStateFunction.comap` in the same file changes the statement type and preserves
  the local bound.
-/

@[expose] public section

universe uA

namespace Interactive

open Interaction

open PFunctor FreeM Interaction.TwoParty.Lens OracleComp MeasureTheory
open scoped ENNReal

variable {P : PFunctor.{uA, 0}} (roles : PFunctor.Lens P rolePoly0)

namespace KnowledgeStateFunction

variable {roles}

/-! ### Sequential composition -/

variable {StmtIn : Type}

/-- The composite uses optional prefix witnesses before the seam, so a failed suffix extraction
can propagate backwards. After the seam it uses the suffix witnesses at the prefix transcript. -/
def appendWitness : {protocol₁ : FreeM P Unit} → {protocol₂ : Path protocol₁ → FreeM P Unit} →
    (W₁ : ∀ (_stmt : StmtIn) {t} (pathPrefix : Cursor.Spine protocol₁ t), PartialTranscriptAt roles
      pathPrefix → Type) →
    (W₂ : (tr₁ : Generic.Transcript roles protocol₁) →
      ∀ (_stmt : StmtIn) {t} (pathPrefix : Cursor.Spine (protocol₂ tr₁.path) t),
        PartialTranscriptAt roles pathPrefix →
        Type) →
    ∀ (_stmt : StmtIn) {t} (pathPrefix : Cursor.Spine (protocol₁.append protocol₂) t),
      PartialTranscriptAt roles pathPrefix → Type
  | .pure _, _, _, W₂, stmt, _, pathPrefix, history => W₂ ⟨⟩ stmt pathPrefix history
  | .liftBind _ _, _, W₁, _, stmt, _, .root _, _ => Option (W₁ stmt (.root _) ⟨⟩)
  | .liftBind a cont, protocol₂, W₁, W₂, stmt, _, .down b tail, history =>
    PartialTranscriptAt.downCases roles (a := a) (next := fun b => (cont b).append
      (fun path => protocol₂ ⟨b, path⟩))
      (motive := fun _ _ _ => Type)
      (fun x tail history => appendWitness (protocol₂ := fun path => protocol₂ ⟨roles.toFunB a x,
        path⟩)
        (fun stmt {_} pathPrefix history => W₁ stmt (.down _ pathPrefix) ⟨⟨x, rfl⟩, history⟩)
          (fun tr => W₂ ⟨x, tr⟩)
        stmt tail history)
      b tail history

/-- Before the seam the composite state requires a prefix witness with true state. After the seam
it is the suffix state. -/
def appendToFun :
    {protocol₁ : FreeM P Unit} → {protocol₂ : Path protocol₁ → FreeM P Unit} →
    {Wmid : StmtIn → Generic.Transcript roles protocol₁ → Type} →
      {W : StmtIn → Generic.Transcript roles (protocol₁.append protocol₂) → Type} →
    {WitIn : StmtIn → Type} →
    {relIn : (stmt : StmtIn) → WitIn stmt → Prop} →
    {validMid : (stmt : StmtIn) → (tr : Generic.Transcript roles protocol₁) → Wmid stmt tr → Prop} →
    {relMid : (tr₁ : Generic.Transcript roles protocol₁) → (stmt : StmtIn) → Wmid stmt tr₁ → Prop} →
    {validOutput : (stmt : StmtIn) → (tr : Generic.Transcript roles (protocol₁.append protocol₂))
      → W stmt tr → Prop} →
    (F₁ : KnowledgeStateFunction roles protocol₁ StmtIn Wmid WitIn relIn validMid) →
    (F₂ : (tr₁ : Generic.Transcript roles protocol₁) →
      KnowledgeStateFunction roles (protocol₂ tr₁.path) StmtIn
      (fun stmt tr₂ => W stmt (Generic.Transcript.append protocol₁ protocol₂ tr₁ tr₂))
        (fun stmt => Wmid stmt tr₁)
      (relMid tr₁) (fun stmt tr₂ w => validOutput stmt
        (Generic.Transcript.append protocol₁ protocol₂ tr₁ tr₂) w)) →
    ∀ {t} (pathPrefix : Cursor.Spine (protocol₁.append protocol₂) t) (history : PartialTranscriptAt
      roles pathPrefix) (stmt : StmtIn),
      appendWitness (protocol₂ := protocol₂) F₁.Witness (fun tr => (F₂ tr).Witness) stmt pathPrefix
        history → Prop
  | .pure _, _, _, _, _, _, _, _, _, _, F₂, _, pathPrefix, history => fun stmt =>
    (F₂ ⟨⟩).toFun stmt
    pathPrefix history
  | .liftBind _ _, _, _, _, _, _, _, _, _, F₁, _, _, .root _, _ =>
    fun stmt (w : Option (F₁.Witness stmt (.root _) ⟨⟩)) =>
    ∃ wit ∈ w, F₁.toFun stmt (.root _) ⟨⟩ wit
  | .liftBind a cont, protocol₂, Wmid, W, _, _, validMid, relMid, validOutput, F₁,
    F₂, t,
      .down b tail, history =>
    PartialTranscriptAt.downCases roles (a := a) (next := fun b => (cont b).append
      (fun path => protocol₂ ⟨b, path⟩))
      (t := t)
      (motive := fun b tail history => (stmt : StmtIn) →
        appendWitness (protocol₂ := protocol₂) F₁.Witness (fun tr => (F₂ tr).Witness) stmt
          (.down b tail) history
          →
          Prop)
      (fun x tail history => appendToFun (protocol₂ := fun path => protocol₂ ⟨roles.toFunB a x,
        path⟩)
        (Wmid := fun stmt tr => Wmid stmt ⟨x, tr⟩) (W := fun stmt tr => W stmt ⟨x, tr⟩)
        (validMid := fun stmt tr w => validMid stmt ⟨x, tr⟩ w)
        (relMid := fun tr => relMid ⟨x, tr⟩)
        (validOutput := fun stmt tr w => validOutput stmt ⟨x, tr⟩ w)
        (F₁.child x) (fun tr => F₂ ⟨x, tr⟩) tail history)
      b tail history

/-- At a leaf prefix, run suffix input extraction and pass its result through the prefix leaf
and root maps. At a nonleaf prefix, run prefix input extraction on the optional prefix witness. -/
def appendExtractRoot :
    {protocol₁ : FreeM P Unit} → {protocol₂ : Path protocol₁ → FreeM P Unit} →
    {Wmid : StmtIn → Generic.Transcript roles protocol₁ → Type} →
      {W : StmtIn → Generic.Transcript roles (protocol₁.append protocol₂) → Type} →
    {WitIn : StmtIn → Type} →
    {relIn : (stmt : StmtIn) → WitIn stmt → Prop} →
    {validMid : (stmt : StmtIn) → (tr : Generic.Transcript roles protocol₁) → Wmid stmt tr → Prop} →
    {relMid : (tr₁ : Generic.Transcript roles protocol₁) → (stmt : StmtIn) → Wmid stmt tr₁ → Prop} →
    {validOutput : (stmt : StmtIn) → (tr : Generic.Transcript roles (protocol₁.append protocol₂))
      → W stmt tr → Prop} →
    (F₁ : KnowledgeStateFunction roles protocol₁ StmtIn Wmid WitIn relIn validMid) →
    (F₂ : (tr₁ : Generic.Transcript roles protocol₁) →
      KnowledgeStateFunction roles (protocol₂ tr₁.path) StmtIn
      (fun stmt tr₂ => W stmt (Generic.Transcript.append protocol₁ protocol₂ tr₁ tr₂))
        (fun stmt => Wmid stmt tr₁)
      (relMid tr₁) (fun stmt tr₂ w => validOutput stmt
        (Generic.Transcript.append protocol₁ protocol₂ tr₁ tr₂) w)) →
    (stmt : StmtIn) → appendWitness (protocol₂ := protocol₂) F₁.Witness (fun tr => (F₂ tr).Witness)
      stmt (.root _) ⟨⟩ →
      Option (WitIn stmt)
  | .pure _, _, _, _, _, _, _, _, _, F₁, F₂ => fun stmt w =>
    ((F₂ ⟨⟩).extractRoot stmt w).bind fun wit =>
      F₁.extractRoot stmt (F₁.extractLeaf stmt (.root _) ⟨⟩ wit)
  | .liftBind _ _, _, _, _, _, _, _, _, _, F₁, _ => fun stmt w => w.bind (F₁.extractRoot stmt)

/-- Before the seam, apply the prefix step to the optional witness returned by
`appendExtractRoot`. After the seam, use the suffix step. -/
def appendExtractStep :
    {protocol₁ : FreeM P Unit} → {protocol₂ : Path protocol₁ → FreeM P Unit} →
    {Wmid : StmtIn → Generic.Transcript roles protocol₁ → Type} →
      {W : StmtIn → Generic.Transcript roles (protocol₁.append protocol₂) → Type} →
    {WitIn : StmtIn → Type} →
    {relIn : (stmt : StmtIn) → WitIn stmt → Prop} →
    {validMid : (stmt : StmtIn) → (tr : Generic.Transcript roles protocol₁) → Wmid stmt tr → Prop} →
    {relMid : (tr₁ : Generic.Transcript roles protocol₁) → (stmt : StmtIn) → Wmid stmt tr₁ → Prop} →
    {validOutput : (stmt : StmtIn) → (tr : Generic.Transcript roles (protocol₁.append protocol₂))
      → W stmt tr → Prop} →
    (F₁ : KnowledgeStateFunction roles protocol₁ StmtIn Wmid WitIn relIn validMid) →
    (F₂ : (tr₁ : Generic.Transcript roles protocol₁) →
      KnowledgeStateFunction roles (protocol₂ tr₁.path) StmtIn
      (fun stmt tr₂ => W stmt (Generic.Transcript.append protocol₁ protocol₂ tr₁ tr₂))
        (fun stmt => Wmid stmt tr₁)
      (relMid tr₁) (fun stmt tr₂ w => validOutput stmt
        (Generic.Transcript.append protocol₁ protocol₂ tr₁ tr₂) w)) →
    ∀ {a' : P.A} {next' : P.B a' → FreeM P Unit}
      (pathPrefix : Cursor.Spine (protocol₁.append protocol₂) (.liftBind a' next'))
        (history : PartialTranscriptAt roles pathPrefix),
      (stmt : StmtIn) → (y : Move roles a') →
      appendWitness (protocol₂ := protocol₂) F₁.Witness (fun tr => (F₂ tr).Witness) stmt
        (pathPrefix.comp (.down (roles.toFunB a' y) (.root _))) (PartialTranscriptAt.snoc roles
          pathPrefix history y) →
      appendWitness (protocol₂ := protocol₂) F₁.Witness (fun tr => (F₂ tr).Witness) stmt pathPrefix
        history
  | .pure _, _, _, _, _, _, _, _, _, _, F₂, _, _, pathPrefix, history =>
    fun stmt => (F₂ ⟨⟩).extractStep stmt pathPrefix history
  | .liftBind a _, protocol₂, Wmid, W, _, _, validMid, relMid, validOutput, F₁, F₂,
    _, _,
      .root _, _ => fun stmt y w =>
    (appendExtractRoot
        (protocol₂ := fun path => protocol₂ ⟨roles.toFunB a y, path⟩)
        (Wmid := fun stmt tr => Wmid stmt ⟨y, tr⟩) (W := fun stmt tr => W stmt ⟨y, tr⟩)
        (validMid := fun stmt tr w => validMid stmt ⟨y, tr⟩ w)
        (relMid := fun tr => relMid ⟨y, tr⟩)
        (validOutput := fun stmt tr w => validOutput stmt ⟨y, tr⟩ w)
        (F₁.child y) (fun tr => F₂ ⟨y, tr⟩) stmt w).map (F₁.extractStep stmt (.root _) ⟨⟩ y)
  | .liftBind a cont, protocol₂, Wmid, W, _, _, validMid, relMid, validOutput, F₁,
    F₂,
      a', next',
      .down b tail, history =>
    PartialTranscriptAt.downCases roles (a := a) (next := fun b => (cont b).append
      (fun path => protocol₂ ⟨b, path⟩))
      (t := .liftBind a' next')
      (motive := fun b (tail : Cursor.Spine ((cont b).append (fun path => protocol₂ ⟨b, path⟩))
          (.liftBind a' next')) history =>
        let pathPrefix : Cursor.Spine ((FreeM.liftBind a cont).append protocol₂) (.liftBind a'
          next') :=
          .down (next := fun b => (cont b).append (fun path => protocol₂ ⟨b, path⟩)) b tail
        (stmt : StmtIn) → (y : Move roles a') →
        appendWitness (protocol₂ := protocol₂) F₁.Witness (fun tr => (F₂ tr).Witness) stmt
          (pathPrefix.comp (.down (roles.toFunB a' y) (.root (next' (roles.toFunB a' y)))))
          (PartialTranscriptAt.snoc roles pathPrefix history y) →
        appendWitness (protocol₂ := protocol₂) F₁.Witness (fun tr => (F₂ tr).Witness)
          stmt pathPrefix history)
      (fun x tail history => appendExtractStep (protocol₂ := fun path => protocol₂ ⟨roles.toFunB a
        x,
        path⟩)
        (Wmid := fun stmt tr => Wmid stmt ⟨x, tr⟩) (W := fun stmt tr => W stmt ⟨x, tr⟩)
        (validMid := fun stmt tr w => validMid stmt ⟨x, tr⟩ w)
        (relMid := fun tr => relMid ⟨x, tr⟩)
        (validOutput := fun stmt tr w => validOutput stmt ⟨x, tr⟩ w)
        (F₁.child x) (fun tr => F₂ ⟨x, tr⟩) tail history)
      b tail history

/-- Leaf extraction of the composite, which is the suffix leaf extraction. -/
def appendExtractLeaf :
    {protocol₁ : FreeM P Unit} → {protocol₂ : Path protocol₁ → FreeM P Unit} →
    {Wmid : StmtIn → Generic.Transcript roles protocol₁ → Type} →
      {W : StmtIn → Generic.Transcript roles (protocol₁.append protocol₂) → Type} →
    {WitIn : StmtIn → Type} →
    {relIn : (stmt : StmtIn) → WitIn stmt → Prop} →
    {validMid : (stmt : StmtIn) → (tr : Generic.Transcript roles protocol₁) → Wmid stmt tr → Prop} →
    {relMid : (tr₁ : Generic.Transcript roles protocol₁) → (stmt : StmtIn) → Wmid stmt tr₁ → Prop} →
    {validOutput : (stmt : StmtIn) → (tr : Generic.Transcript roles (protocol₁.append protocol₂))
      → W stmt tr → Prop} →
    (F₁ : KnowledgeStateFunction roles protocol₁ StmtIn Wmid WitIn relIn validMid) →
    (F₂ : (tr₁ : Generic.Transcript roles protocol₁) →
      KnowledgeStateFunction roles (protocol₂ tr₁.path) StmtIn
      (fun stmt tr₂ => W stmt (Generic.Transcript.append protocol₁ protocol₂ tr₁ tr₂))
        (fun stmt => Wmid stmt tr₁)
      (relMid tr₁) (fun stmt tr₂ w => validOutput stmt
        (Generic.Transcript.append protocol₁ protocol₂ tr₁ tr₂) w)) →
    ∀ (pathPrefix : Cursor.Spine (protocol₁.append protocol₂) (.pure ⟨⟩))
      (history : PartialTranscriptAt roles pathPrefix) (stmt : StmtIn),
      W stmt (PartialTranscriptAt.complete roles pathPrefix history) →
      appendWitness (protocol₂ := protocol₂) F₁.Witness (fun tr => (F₂ tr).Witness) stmt pathPrefix
        history
  | .pure _, _, _, _, _, _, _, _, _, _, F₂, pathPrefix, history => fun stmt =>
    (F₂ ⟨⟩).extractLeaf
    stmt pathPrefix history
  | .liftBind a cont, protocol₂, Wmid, W, _, _, validMid, relMid, validOutput, F₁,
    F₂,
      .down b tail, history =>
    PartialTranscriptAt.downCases roles (a := a) (next := fun b => (cont b).append
      (fun path => protocol₂ ⟨b, path⟩))
      (t := .pure ⟨⟩)
      (motive := fun b tail history => (stmt : StmtIn) →
        W stmt (PartialTranscriptAt.complete roles (.down b tail) history) →
        appendWitness (protocol₂ := protocol₂) F₁.Witness (fun tr => (F₂ tr).Witness) stmt
          (.down b tail) history)
      (fun x tail history => appendExtractLeaf (protocol₂ := fun path => protocol₂ ⟨roles.toFunB a
        x,
        path⟩)
        (Wmid := fun stmt tr => Wmid stmt ⟨x, tr⟩) (W := fun stmt tr => W stmt ⟨x, tr⟩)
        (validMid := fun stmt tr w => validMid stmt ⟨x, tr⟩ w)
        (relMid := fun tr => relMid ⟨x, tr⟩)
        (validOutput := fun stmt tr w => validOutput stmt ⟨x, tr⟩ w)
        (F₁.child x) (fun tr => F₂ ⟨x, tr⟩) tail history)
      b tail history

/-- If a true suffix root state extracts a valid prefix output witness, the composite root
state implies the prefix root state at a witness with the same optional input extraction. -/
theorem appendToFun_root :
    {protocol₁ : FreeM P Unit} → {protocol₂ : Path protocol₁ → FreeM P Unit} →
    {Wmid : StmtIn → Generic.Transcript roles protocol₁ → Type} →
      {W : StmtIn → Generic.Transcript roles (protocol₁.append protocol₂) → Type} →
    {WitIn : StmtIn → Type} →
    {relIn : (stmt : StmtIn) → WitIn stmt → Prop} →
    {validMid : (stmt : StmtIn) → (tr : Generic.Transcript roles protocol₁) → Wmid stmt tr → Prop} →
    {relMid : (tr₁ : Generic.Transcript roles protocol₁) → (stmt : StmtIn) → Wmid stmt tr₁ → Prop} →
    {validOutput : (stmt : StmtIn) → (tr : Generic.Transcript roles (protocol₁.append protocol₂))
      → W stmt tr → Prop} →
    (F₁ : KnowledgeStateFunction roles protocol₁ StmtIn Wmid WitIn relIn validMid) →
    (F₂ : (tr₁ : Generic.Transcript roles protocol₁) →
      KnowledgeStateFunction roles (protocol₂ tr₁.path) StmtIn
      (fun stmt tr₂ => W stmt (Generic.Transcript.append protocol₁ protocol₂ tr₁ tr₂))
        (fun stmt => Wmid stmt tr₁)
      (relMid tr₁) (fun stmt tr₂ w => validOutput stmt
        (Generic.Transcript.append protocol₁ protocol₂ tr₁ tr₂) w)) →
    (∀ tr₁ stmt w, (F₂ tr₁).toFun stmt (.root _) ⟨⟩ w →
      ∃ wit, (F₂ tr₁).extractRoot stmt w = some wit ∧ validMid stmt tr₁ wit) →
    ∀ stmt w, appendToFun F₁ F₂ (.root _) ⟨⟩ stmt w →
      ∃ w₁, appendExtractRoot F₁ F₂ stmt w = F₁.extractRoot stmt w₁ ∧
        F₁.toFun stmt (.root _) ⟨⟩ w₁
  | .pure _, _, _, _, _, _, _, _, _, F₁, F₂, seam, stmt, w, h => by
    obtain ⟨wit, he, hv⟩ := seam ⟨⟩ stmt w h
    refine ⟨_, ?_, F₁.fullTranscript _ _ stmt wit hv⟩
    change (((F₂ ⟨⟩).extractRoot stmt w).bind _) = _
    rw [he, Option.bind_some]
  | .liftBind _ _, _, _, _, _, _, _, _, _, F₁, _, _, stmt, w, h => by
    obtain ⟨wit, he, hv⟩ := h
    exact ⟨wit, congrArg (Option.bind · (F₁.extractRoot stmt)) he, hv⟩

/-- The composite state is preserved backwards across sender moves. A true suffix root state
must extract a valid prefix output witness at the seam. -/
theorem appendToFun_send :
    {protocol₁ : FreeM P Unit} → {protocol₂ : Path protocol₁ → FreeM P Unit} →
    {Wmid : StmtIn → Generic.Transcript roles protocol₁ → Type} →
      {W : StmtIn → Generic.Transcript roles (protocol₁.append protocol₂) → Type} →
    {WitIn : StmtIn → Type} →
    {relIn : (stmt : StmtIn) → WitIn stmt → Prop} →
    {validMid : (stmt : StmtIn) → (tr : Generic.Transcript roles protocol₁) → Wmid stmt tr → Prop} →
    {relMid : (tr₁ : Generic.Transcript roles protocol₁) → (stmt : StmtIn) → Wmid stmt tr₁ → Prop} →
    {validOutput : (stmt : StmtIn) → (tr : Generic.Transcript roles (protocol₁.append protocol₂))
      → W stmt tr → Prop} →
    (F₁ : KnowledgeStateFunction roles protocol₁ StmtIn Wmid WitIn relIn validMid) →
    (F₂ : (tr₁ : Generic.Transcript roles protocol₁) →
      KnowledgeStateFunction roles (protocol₂ tr₁.path) StmtIn
      (fun stmt tr₂ => W stmt (Generic.Transcript.append protocol₁ protocol₂ tr₁ tr₂))
        (fun stmt => Wmid stmt tr₁)
      (relMid tr₁) (fun stmt tr₂ w => validOutput stmt
        (Generic.Transcript.append protocol₁ protocol₂ tr₁ tr₂) w)) →
    (∀ tr₁ stmt w, (F₂ tr₁).toFun stmt (.root _) ⟨⟩ w →
      ∃ wit, (F₂ tr₁).extractRoot stmt w = some wit ∧ validMid stmt tr₁ wit) →
    ∀ {a' : P.A} {next' : P.B a' → FreeM P Unit}
      (pathPrefix : Cursor.Spine (protocol₁.append protocol₂) (.liftBind a' next'))
      (history : PartialTranscriptAt roles pathPrefix) stmt,
      owner roles a' = .sender → ∀ y w,
      appendToFun F₁ F₂ (pathPrefix.comp (.down (roles.toFunB a' y) (.root _)))
        (PartialTranscriptAt.snoc roles pathPrefix history y) stmt w →
      appendToFun F₁ F₂ pathPrefix history stmt (appendExtractStep F₁ F₂ pathPrefix history stmt y
        w)
  | .pure _, _, _, _, _, _, _, _, _, _, F₂, _, _, _, pathPrefix, history, stmt, ho, y, w, h =>
    (F₂ ⟨⟩).proverMove pathPrefix history stmt ho y w h
  | .liftBind a _, protocol₂, Wmid, W, _, _, validMid, relMid, validOutput, F₁, F₂,
      seam, _, _, .root _, _, stmt, ho, y, w, h => by
    obtain ⟨w₁, he, h₁⟩ := appendToFun_root (protocol₂ := fun path => protocol₂ ⟨roles.toFunB a y,
      path⟩)
          (Wmid := fun stmt tr => Wmid stmt ⟨y, tr⟩) (W := fun stmt tr => W stmt ⟨y, tr⟩)
          (validMid := fun stmt tr w => validMid stmt ⟨y, tr⟩ w)
          (relMid := fun tr => relMid ⟨y, tr⟩)
          (validOutput := fun stmt tr w => validOutput stmt ⟨y, tr⟩ w)
          (F₁.child y) (fun tr => F₂ ⟨y, tr⟩) (fun tr => seam ⟨y, tr⟩) stmt w h
    exact ⟨_, congrArg (Option.map (F₁.extractStep stmt (.root _) ⟨⟩ y)) he,
      F₁.proverMove (.root _) ⟨⟩ stmt ho y w₁ h₁⟩
  | .liftBind a _, protocol₂, Wmid, W, _, _, validMid, relMid, validOutput, F₁, F₂,
      seam, _, _, .down _ tail, history, stmt, ho, y, w, h => by
    rcases history with ⟨⟨x, rfl⟩, history⟩
    exact appendToFun_send (protocol₂ := fun path => protocol₂ ⟨roles.toFunB a x, path⟩)
          (Wmid := fun stmt tr => Wmid stmt ⟨x, tr⟩) (W := fun stmt tr => W stmt ⟨x, tr⟩)
          (validMid := fun stmt tr w => validMid stmt ⟨x, tr⟩ w)
          (relMid := fun tr => relMid ⟨x, tr⟩)
          (validOutput := fun stmt tr w => validOutput stmt ⟨x, tr⟩ w)
          (F₁.child x) (fun tr => F₂ ⟨x, tr⟩) (fun tr => seam ⟨x, tr⟩) tail history stmt ho y w
          h

/-- Accepted suffix outputs give the composite state at the leaf. -/
theorem appendToFun_leaf :
    {protocol₁ : FreeM P Unit} → {protocol₂ : Path protocol₁ → FreeM P Unit} →
    {Wmid : StmtIn → Generic.Transcript roles protocol₁ → Type} →
      {W : StmtIn → Generic.Transcript roles (protocol₁.append protocol₂) → Type} →
    {WitIn : StmtIn → Type} →
    {relIn : (stmt : StmtIn) → WitIn stmt → Prop} →
    {validMid : (stmt : StmtIn) → (tr : Generic.Transcript roles protocol₁) → Wmid stmt tr → Prop} →
    {relMid : (tr₁ : Generic.Transcript roles protocol₁) → (stmt : StmtIn) → Wmid stmt tr₁ → Prop} →
    {validOutput : (stmt : StmtIn) → (tr : Generic.Transcript roles (protocol₁.append protocol₂))
      → W stmt tr → Prop} →
    (F₁ : KnowledgeStateFunction roles protocol₁ StmtIn Wmid WitIn relIn validMid) →
    (F₂ : (tr₁ : Generic.Transcript roles protocol₁) →
      KnowledgeStateFunction roles (protocol₂ tr₁.path) StmtIn
      (fun stmt tr₂ => W stmt (Generic.Transcript.append protocol₁ protocol₂ tr₁ tr₂))
        (fun stmt => Wmid stmt tr₁)
      (relMid tr₁) (fun stmt tr₂ w => validOutput stmt
        (Generic.Transcript.append protocol₁ protocol₂ tr₁ tr₂) w)) →
    (∀ tr₁ stmt w, (F₂ tr₁).toFun stmt (.root _) ⟨⟩ w →
      ∃ wit, (F₂ tr₁).extractRoot stmt w = some wit ∧ validMid stmt tr₁ wit) →
    ∀ (pathPrefix : Cursor.Spine (protocol₁.append protocol₂) (.pure ⟨⟩))
      (history : PartialTranscriptAt roles pathPrefix) stmt w,
      validOutput stmt (PartialTranscriptAt.complete roles pathPrefix history) w →
      appendToFun F₁ F₂ pathPrefix history stmt (appendExtractLeaf F₁ F₂ pathPrefix history stmt w)
  | .pure _, _, _, _, _, _, _, _, _, _, F₂, _, pathPrefix, history, stmt, w, h =>
    (F₂ ⟨⟩).fullTranscript pathPrefix history stmt w h
  | .liftBind a _, protocol₂, Wmid, W, _, _, validMid, relMid, validOutput, F₁, F₂,
    seam,
      .down _ tail, history, stmt, w, h => by
    rcases history with ⟨⟨x, rfl⟩, history⟩
    exact appendToFun_leaf (protocol₂ := fun path => protocol₂ ⟨roles.toFunB a x, path⟩)
          (Wmid := fun stmt tr => Wmid stmt ⟨x, tr⟩) (W := fun stmt tr => W stmt ⟨x, tr⟩)
          (validMid := fun stmt tr w => validMid stmt ⟨x, tr⟩ w)
          (relMid := fun tr => relMid ⟨x, tr⟩)
          (validOutput := fun stmt tr w => validOutput stmt ⟨x, tr⟩ w)
          (F₁.child x) (fun tr => F₂ ⟨x, tr⟩) (fun tr => seam ⟨x, tr⟩) tail history stmt w h


section append

variable {protocol₁ : FreeM P Unit} {protocol₂ : Path protocol₁ → FreeM P Unit}
  {Wmid : StmtIn → Generic.Transcript roles protocol₁ → Type}
  {W : StmtIn → Generic.Transcript roles (protocol₁.append protocol₂) → Type}
  {WitIn : StmtIn → Type}
  {relIn : (stmt : StmtIn) → WitIn stmt → Prop}
  {validMid : (stmt : StmtIn) → (tr : Generic.Transcript roles protocol₁) → Wmid stmt tr → Prop}
  {relMid : (tr₁ : Generic.Transcript roles protocol₁) → (stmt : StmtIn) → Wmid stmt tr₁ → Prop}
  {validOutput : (stmt : StmtIn) → (tr : Generic.Transcript roles (protocol₁.append protocol₂))
    → W stmt tr → Prop}

/-- Sequential composition of knowledge state functions. The suffix state functions are indexed
by the prefix transcript, so their states, witnesses and extractors may read every prefix
oracle message. The seam asks that a suffix root state extracts a witness that the prefix accepts
as a valid output on that transcript. -/
def append (F₁ : KnowledgeStateFunction roles protocol₁ StmtIn Wmid WitIn relIn validMid)
    (F₂ : (tr₁ : Generic.Transcript roles protocol₁) →
      KnowledgeStateFunction roles (protocol₂ tr₁.path) StmtIn
      (fun stmt tr₂ => W stmt (Generic.Transcript.append protocol₁ protocol₂ tr₁ tr₂))
        (fun stmt => Wmid stmt tr₁)
      (relMid tr₁) (fun stmt tr₂ w => validOutput stmt
        (Generic.Transcript.append protocol₁ protocol₂ tr₁ tr₂) w))
    (seam : ∀ tr₁ stmt w, (F₂ tr₁).toFun stmt (.root _) ⟨⟩ w →
      ∃ wit, (F₂ tr₁).extractRoot stmt w = some wit ∧ validMid stmt tr₁ wit) :
    KnowledgeStateFunction roles (protocol₁.append protocol₂) StmtIn W WitIn relIn
      validOutput where
  Witness := appendWitness F₁.Witness (fun tr => (F₂ tr).Witness)
  toFun stmt {_} pathPrefix history := appendToFun F₁ F₂ pathPrefix history stmt
  extractRoot := appendExtractRoot F₁ F₂
  extractStep stmt {_ _} pathPrefix history := appendExtractStep F₁ F₂ pathPrefix history stmt
  extractLeaf stmt pathPrefix history := appendExtractLeaf F₁ F₂ pathPrefix history stmt
  emptyTranscript stmt w h := by
    obtain ⟨w₁, he, h₁⟩ := appendToFun_root F₁ F₂ seam stmt w h
    exact he ▸ F₁.emptyTranscript stmt w₁ h₁
  proverMove := appendToFun_send F₁ F₂ seam
  fullTranscript := appendToFun_leaf F₁ F₂ seam

/-- A composite root state comes from a prefix root state with the same optional input
extraction, provided every true suffix root state extracts a valid prefix output witness. -/
theorem root_append
    (F₁ : KnowledgeStateFunction roles protocol₁ StmtIn Wmid WitIn relIn validMid)
    (F₂ : (tr₁ : Generic.Transcript roles protocol₁) →
      KnowledgeStateFunction roles (protocol₂ tr₁.path) StmtIn
      (fun stmt tr₂ => W stmt (Generic.Transcript.append protocol₁ protocol₂ tr₁ tr₂))
        (fun stmt => Wmid stmt tr₁)
      (relMid tr₁) (fun stmt tr₂ w => validOutput stmt
        (Generic.Transcript.append protocol₁ protocol₂ tr₁ tr₂) w))
    (seam : ∀ tr₁ stmt w, (F₂ tr₁).toFun stmt (.root _) ⟨⟩ w →
      ∃ wit, (F₂ tr₁).extractRoot stmt w = some wit ∧ validMid stmt tr₁ wit)
    (stmt : StmtIn) (w : (append F₁ F₂ seam).Witness stmt (.root _) ⟨⟩)
    (h : (append F₁ F₂ seam).toFun stmt (.root _) ⟨⟩ w) :
    ∃ w₁, (append F₁ F₂ seam).extractRoot stmt w = F₁.extractRoot stmt w₁ ∧
      F₁.toFun stmt (.root _) ⟨⟩ w₁ :=
  appendToFun_root F₁ F₂ seam stmt w h

end append

/-- Over a leaf prefix, backward extraction of the composite is suffix extraction. -/
theorem extractFrom_append_pure {u : Unit}
    {protocol₂ : Path (FreeM.pure (P := P) u) → FreeM P Unit}
    {Wmid : StmtIn → Generic.Transcript roles (FreeM.pure u) → Type}
      {W : StmtIn → Generic.Transcript roles ((FreeM.pure u).append protocol₂) →
      Type}
    {WitIn : StmtIn → Type} {relIn : (stmt : StmtIn) → WitIn stmt →
      Prop}
    {validMid : (stmt : StmtIn) → (tr : Generic.Transcript roles (FreeM.pure u)) →
      Wmid stmt tr → Prop}
    {relMid : (tr₁ : Generic.Transcript roles (FreeM.pure u)) → (stmt : StmtIn) →
      Wmid stmt tr₁ → Prop}
    {validOutput : (stmt : StmtIn) →
      (tr : Generic.Transcript roles ((FreeM.pure u).append protocol₂)) → W stmt tr → Prop}
    (F₁ : KnowledgeStateFunction roles (FreeM.pure u) StmtIn Wmid WitIn relIn validMid)
    (F₂ : (tr₁ : Generic.Transcript roles (FreeM.pure u)) →
      KnowledgeStateFunction roles (protocol₂ tr₁.path)
      StmtIn (fun stmt tr₂ => W stmt (Generic.Transcript.append _ protocol₂ tr₁ tr₂))
      (fun stmt => Wmid stmt tr₁) (relMid tr₁)
      (fun stmt tr₂ w => validOutput stmt (Generic.Transcript.append _ protocol₂ tr₁ tr₂) w))
    (seam : ∀ tr₁ stmt w, (F₂ tr₁).toFun stmt (.root _) ⟨⟩ w →
      ∃ wit, (F₂ tr₁).extractRoot stmt w = some wit ∧ validMid stmt tr₁ wit)
    (stmt : StmtIn) : ∀ {t : FreeM P Unit} (pathPrefix : Cursor.Spine (protocol₂ ⟨⟩) t)
      (history : PartialTranscriptAt roles pathPrefix) (tr : Generic.Transcript roles t)
      (w : W stmt (PartialTranscriptAt.completeWith roles pathPrefix history tr)),
      (append (protocol₂ := protocol₂) F₁ F₂ seam).extractFrom stmt pathPrefix history tr w =
        (F₂ ⟨⟩).extractFrom stmt pathPrefix history tr w
  | .pure _, _, _, _, _ => rfl
  | .liftBind _ _, pathPrefix, history, ⟨y, tr⟩, w =>
    congrArg ((F₂ ⟨⟩).extractStep stmt pathPrefix history y)
      (extractFrom_append_pure F₁ F₂ seam stmt (pathPrefix.comp _) (PartialTranscriptAt.snoc roles
        pathPrefix history y)
        tr w)

/-- Below a first prefix move, backward extraction of the composite is extraction of the
composite of the restricted prefix state function with the matching suffix family. The output
witness is transported to the completed transcript of either side. -/
theorem extractFrom_append_down {a : P.A} {cont : P.B a → FreeM P Unit}
    {protocol₂ : Path (FreeM.liftBind a cont) → FreeM P Unit}
    {Wmid : StmtIn → Generic.Transcript roles (FreeM.liftBind a cont) → Type}
    {W : StmtIn → Generic.Transcript roles ((FreeM.liftBind a cont).append protocol₂) →
      Type} {WitIn :
      StmtIn → Type}
    {relIn : (stmt : StmtIn) → WitIn stmt → Prop}
    {validMid : (stmt : StmtIn) → (tr : Generic.Transcript roles (FreeM.liftBind a cont)) →
      Wmid stmt tr → Prop}
    {relMid : (tr₁ : Generic.Transcript roles (FreeM.liftBind a cont)) → (stmt : StmtIn) →
      Wmid stmt tr₁ → Prop}
    {validOutput : (stmt : StmtIn) →
      (tr : Generic.Transcript roles ((FreeM.liftBind a cont).append protocol₂)) → W stmt tr → Prop}
    (F₁ : KnowledgeStateFunction roles (FreeM.liftBind a cont) StmtIn Wmid WitIn relIn validMid)
    (F₂ : (tr₁ : Generic.Transcript roles (FreeM.liftBind a cont)) →
      KnowledgeStateFunction roles (protocol₂ tr₁.path)
      StmtIn (fun stmt tr₂ => W stmt (Generic.Transcript.append _ protocol₂ tr₁ tr₂))
      (fun stmt => Wmid stmt tr₁) (relMid tr₁)
      (fun stmt tr₂ w => validOutput stmt (Generic.Transcript.append _ protocol₂ tr₁ tr₂) w))
    (seam : ∀ tr₁ stmt w, (F₂ tr₁).toFun stmt (.root _) ⟨⟩ w →
      ∃ wit, (F₂ tr₁).extractRoot stmt w = some wit ∧ validMid stmt tr₁ wit)
    (stmt : StmtIn) (x : Move roles a) : ∀ {t : FreeM P Unit}
      (pathPrefix : Cursor.Spine ((cont (roles.toFunB a x)).append (fun path => protocol₂
        ⟨roles.toFunB a x, path⟩)) t)
      (history : PartialTranscriptAt roles pathPrefix) (tr : Generic.Transcript roles t)
        {α : Type} (w : α)
      (e : α = W stmt (PartialTranscriptAt.completeWith roles (.down _ pathPrefix) ⟨⟨x, rfl⟩,
        history⟩ tr))
      (e' : α = W stmt ⟨x, PartialTranscriptAt.completeWith roles pathPrefix history tr⟩),
      (append (protocol₂ := protocol₂) F₁ F₂ seam).extractFrom stmt (.down _ pathPrefix) ⟨⟨x, rfl⟩,
        history⟩ tr
          (cast e w) =
        (append (protocol₂ := fun path => protocol₂ ⟨roles.toFunB a x, path⟩)
          (Wmid := fun stmt tr => Wmid stmt ⟨x, tr⟩) (W := fun stmt tr => W stmt ⟨x, tr⟩)
          (validMid := fun stmt tr w => validMid stmt ⟨x, tr⟩ w)
          (relMid := fun tr => relMid ⟨x, tr⟩)
          (validOutput := fun stmt tr w => validOutput stmt ⟨x, tr⟩ w)
          (F₁.child x) (fun tr => F₂ ⟨x, tr⟩) (fun tr => seam ⟨x, tr⟩)).extractFrom
            stmt pathPrefix history tr (cast e' w)
  | .pure _, _, _, _, _, _, _, _ => rfl
  | .liftBind _ _, pathPrefix, history, ⟨y, tr⟩, _, w, e, e' =>
    congrArg ((append (protocol₂ := fun path => protocol₂ ⟨roles.toFunB a x, path⟩)
          (Wmid := fun stmt tr => Wmid stmt ⟨x, tr⟩) (W := fun stmt tr => W stmt ⟨x, tr⟩)
          (validMid := fun stmt tr w => validMid stmt ⟨x, tr⟩ w)
          (relMid := fun tr => relMid ⟨x, tr⟩)
          (validOutput := fun stmt tr w => validOutput stmt ⟨x, tr⟩ w)
          (F₁.child x) (fun tr => F₂ ⟨x, tr⟩) (fun tr => seam ⟨x, tr⟩)).extractStep
            stmt pathPrefix history y)
      (extractFrom_append_down F₁ F₂ seam stmt x (pathPrefix.comp _)
        (PartialTranscriptAt.snoc roles pathPrefix history y) tr w e e')

/-- `extractFrom_append_down` for an output witness typed at the restricted composite's
completed transcript: the restricted composite's extraction receives the witness unchanged, and
`PartialTranscriptAt.completeWith_down` transports it for the composite's extraction. -/
theorem extractFrom_append_down_family {a : P.A} {cont : P.B a → FreeM P Unit}
    {protocol₂ : Path (FreeM.liftBind a cont) → FreeM P Unit}
    {Wmid : StmtIn → Generic.Transcript roles (FreeM.liftBind a cont) → Type}
    {W : StmtIn → Generic.Transcript roles ((FreeM.liftBind a cont).append protocol₂) →
      Type} {WitIn :
      StmtIn → Type}
    {relIn : (stmt : StmtIn) → WitIn stmt → Prop}
    {validMid : (stmt : StmtIn) → (tr : Generic.Transcript roles (FreeM.liftBind a cont)) →
      Wmid stmt tr → Prop}
    {relMid : (tr₁ : Generic.Transcript roles (FreeM.liftBind a cont)) → (stmt : StmtIn) →
      Wmid stmt tr₁ → Prop}
    {validOutput : (stmt : StmtIn) →
      (tr : Generic.Transcript roles ((FreeM.liftBind a cont).append protocol₂)) → W stmt tr → Prop}
    (F₁ : KnowledgeStateFunction roles (FreeM.liftBind a cont) StmtIn Wmid WitIn relIn validMid)
    (F₂ : (tr₁ : Generic.Transcript roles (FreeM.liftBind a cont)) →
      KnowledgeStateFunction roles (protocol₂ tr₁.path)
      StmtIn (fun stmt tr₂ => W stmt (Generic.Transcript.append _ protocol₂ tr₁ tr₂))
      (fun stmt => Wmid stmt tr₁) (relMid tr₁)
      (fun stmt tr₂ w => validOutput stmt (Generic.Transcript.append _ protocol₂ tr₁ tr₂) w))
    (seam : ∀ tr₁ stmt w, (F₂ tr₁).toFun stmt (.root _) ⟨⟩ w →
      ∃ wit, (F₂ tr₁).extractRoot stmt w = some wit ∧ validMid stmt tr₁ wit)
    (stmt : StmtIn) (x : Move roles a) {t : FreeM P Unit}
    (pathPrefix : Cursor.Spine ((cont (roles.toFunB a x)).append
      (fun path => protocol₂ ⟨roles.toFunB a x, path⟩)) t)
    (history : PartialTranscriptAt roles pathPrefix) (tr : Generic.Transcript roles t)
    (w : W stmt ⟨x, PartialTranscriptAt.completeWith roles pathPrefix history tr⟩) :
    (append (protocol₂ := protocol₂) F₁ F₂ seam).extractFrom stmt (.down _ pathPrefix) ⟨⟨x, rfl⟩,
      history⟩ tr
        (cast (congrArg (W stmt) (PartialTranscriptAt.completeWith_down roles
          (next := fun b => (cont b).append (fun path => protocol₂ ⟨b, path⟩)) x pathPrefix history
            tr).symm) w) =
      (append (protocol₂ := fun path => protocol₂ ⟨roles.toFunB a x, path⟩)
        (Wmid := fun stmt tr => Wmid stmt ⟨x, tr⟩) (W := fun stmt tr => W stmt ⟨x, tr⟩)
        (validMid := fun stmt tr w => validMid stmt ⟨x, tr⟩ w)
        (relMid := fun tr => relMid ⟨x, tr⟩)
        (validOutput := fun stmt tr w => validOutput stmt ⟨x, tr⟩ w)
        (F₁.child x) (fun tr => F₂ ⟨x, tr⟩) (fun tr => seam ⟨x, tr⟩)).extractFrom
          stmt pathPrefix history tr w :=
  extractFrom_append_down F₁ F₂ seam stmt x pathPrefix history tr w _ rfl

/-- Backward extraction along an appended transcript runs the suffix extraction and, on success,
uses its result as the output witness for prefix extraction. -/
theorem extractAlong_append :
    {protocol₁ : FreeM P Unit} → {protocol₂ : Path protocol₁ → FreeM P Unit} →
    {Wmid : StmtIn → Generic.Transcript roles protocol₁ → Type} →
      {W : StmtIn → Generic.Transcript roles (protocol₁.append protocol₂) → Type} →
    {WitIn : StmtIn → Type} →
    {relIn : (stmt : StmtIn) → WitIn stmt → Prop} →
    {validMid : (stmt : StmtIn) → (tr : Generic.Transcript roles protocol₁) → Wmid stmt tr → Prop} →
    {relMid : (tr₁ : Generic.Transcript roles protocol₁) → (stmt : StmtIn) → Wmid stmt tr₁ → Prop} →
    {validOutput : (stmt : StmtIn) → (tr : Generic.Transcript roles (protocol₁.append protocol₂))
      → W stmt tr → Prop} →
    (F₁ : KnowledgeStateFunction roles protocol₁ StmtIn Wmid WitIn relIn validMid) →
    (F₂ : (tr₁ : Generic.Transcript roles protocol₁) →
      KnowledgeStateFunction roles (protocol₂ tr₁.path) StmtIn
      (fun stmt tr₂ => W stmt (Generic.Transcript.append protocol₁ protocol₂ tr₁ tr₂))
        (fun stmt => Wmid stmt tr₁)
      (relMid tr₁) (fun stmt tr₂ w => validOutput stmt
        (Generic.Transcript.append protocol₁ protocol₂ tr₁ tr₂) w)) →
    (seam : ∀ tr₁ stmt w, (F₂ tr₁).toFun stmt (.root _) ⟨⟩ w →
      ∃ wit, (F₂ tr₁).extractRoot stmt w = some wit ∧ validMid stmt tr₁ wit) →
    ∀ (stmt : StmtIn) (tr₁ : Generic.Transcript roles protocol₁) (tr₂ : Generic.Transcript roles
      (protocol₂ tr₁.path))
      (w : W stmt (Generic.Transcript.append protocol₁ protocol₂ tr₁ tr₂)),
      (append (protocol₂ := protocol₂) F₁ F₂ seam).extractAlong stmt
        (Generic.Transcript.append protocol₁ protocol₂ tr₁ tr₂) w =
        ((F₂ tr₁).extractAlong stmt tr₂ w).bind (F₁.extractAlong stmt tr₁)
  | .pure _, _, _, _, _, _, _, _, _, F₁, F₂, seam, stmt, _, tr₂, _ =>
    congrArg (fun z => ((F₂ ⟨⟩).extractRoot stmt z).bind fun wit =>
      F₁.extractRoot stmt (F₁.extractLeaf stmt (.root _) ⟨⟩ wit))
      (extractFrom_append_pure F₁ F₂ seam stmt (.root _) ⟨⟩ tr₂ _)
  | .liftBind a _, protocol₂, Wmid, W, _, _, validMid, relMid, validOutput, F₁, F₂,
    seam,
      stmt, ⟨x, tr₁⟩, tr₂, w => by
    refine (congrArg (fun z => (Option.map (F₁.extractStep stmt (.root _) ⟨⟩ x) z).bind
      (F₁.extractRoot stmt))
      ((congrArg (appendExtractRoot (protocol₂ := fun path => protocol₂ ⟨roles.toFunB a x, path⟩)
          (Wmid := fun stmt tr => Wmid stmt ⟨x, tr⟩) (W := fun stmt tr => W stmt ⟨x, tr⟩)
          (validMid := fun stmt tr w => validMid stmt ⟨x, tr⟩ w)
          (relMid := fun tr => relMid ⟨x, tr⟩)
          (validOutput := fun stmt tr w => validOutput stmt ⟨x, tr⟩ w)
          (F₁.child x) (fun tr => F₂ ⟨x, tr⟩) stmt)
        (extractFrom_append_down F₁ F₂ seam stmt x (.root _) ⟨⟩ _ w
          (congrArg (W stmt) (PartialTranscriptAt.completeWith_root roles _).symm)
          (congrArg (fun tr => W stmt ⟨x, tr⟩)
            (PartialTranscriptAt.completeWith_root roles _).symm))).trans
        (extractAlong_append (protocol₂ := fun path => protocol₂ ⟨roles.toFunB a x, path⟩)
          (Wmid := fun stmt tr => Wmid stmt ⟨x, tr⟩) (W := fun stmt tr => W stmt ⟨x, tr⟩)
          (validMid := fun stmt tr w => validMid stmt ⟨x, tr⟩ w)
          (relMid := fun tr => relMid ⟨x, tr⟩)
          (validOutput := fun stmt tr w => validOutput stmt ⟨x, tr⟩ w)
          (F₁.child x) (fun tr => F₂ ⟨x, tr⟩) (fun tr => seam ⟨x, tr⟩) stmt tr₁ tr₂ w))).trans ?_
    refine Option.bind_map.trans ((Option.bind_assoc _ _ _).trans ?_)
    apply congrArg (((F₂ ⟨x, tr₁⟩).extractAlong stmt tr₂ w).bind ·)
    funext wit
    exact congrArg (fun z =>
      F₁.extractRoot stmt (F₁.extractStep stmt (.root _) ⟨⟩ x z))
        (extractFrom_child F₁ stmt x (.root _) ⟨⟩ tr₁ wit
          (congrArg (Wmid stmt) (PartialTranscriptAt.completeWith_root roles (protocol := .liftBind
            a _) ⟨x,
            tr₁⟩).symm)
          (congrArg (fun tr => Wmid stmt ⟨x, tr⟩)
            (PartialTranscriptAt.completeWith_root roles tr₁).symm)).symm

/-- At a completed composite transcript, the composite state on the leaf witness is the
suffix state on its own leaf witness. -/
theorem toFun_leafWitness_append :
    {protocol₁ : FreeM P Unit} → {protocol₂ : Path protocol₁ → FreeM P Unit} →
    {Wmid : StmtIn → Generic.Transcript roles protocol₁ → Type} →
      {W : StmtIn → Generic.Transcript roles (protocol₁.append protocol₂) → Type} →
    {WitIn : StmtIn → Type} →
    {relIn : (stmt : StmtIn) → WitIn stmt → Prop} →
    {validMid : (stmt : StmtIn) → (tr : Generic.Transcript roles protocol₁) → Wmid stmt tr → Prop} →
    {relMid : (tr₁ : Generic.Transcript roles protocol₁) → (stmt : StmtIn) → Wmid stmt tr₁ → Prop} →
    {validOutput : (stmt : StmtIn) → (tr : Generic.Transcript roles (protocol₁.append protocol₂))
      → W stmt tr → Prop} →
    (F₁ : KnowledgeStateFunction roles protocol₁ StmtIn Wmid WitIn relIn validMid) →
    (F₂ : (tr₁ : Generic.Transcript roles protocol₁) →
      KnowledgeStateFunction roles (protocol₂ tr₁.path) StmtIn
      (fun stmt tr₂ => W stmt (Generic.Transcript.append protocol₁ protocol₂ tr₁ tr₂))
        (fun stmt => Wmid stmt tr₁)
      (relMid tr₁) (fun stmt tr₂ w => validOutput stmt
        (Generic.Transcript.append protocol₁ protocol₂ tr₁ tr₂) w)) →
    (seam : ∀ tr₁ stmt w, (F₂ tr₁).toFun stmt (.root _) ⟨⟩ w →
      ∃ wit, (F₂ tr₁).extractRoot stmt w = some wit ∧ validMid stmt tr₁ wit) →
    ∀ (stmt : StmtIn) (tr₁ : Generic.Transcript roles protocol₁) (tr₂ : Generic.Transcript roles
      (protocol₂ tr₁.path))
      (w : W stmt (Generic.Transcript.append protocol₁ protocol₂ tr₁ tr₂)),
      (append (protocol₂ := protocol₂) F₁ F₂ seam).toFun
          stmt (completeSpine roles (Generic.Transcript.append protocol₁ protocol₂ tr₁ tr₂))
            (completeMoves roles _)
          ((append (protocol₂ := protocol₂) F₁ F₂ seam).leafWitness stmt _ w) ↔
        (F₂ tr₁).toFun stmt (completeSpine roles tr₂) (completeMoves roles tr₂)
          ((F₂ tr₁).leafWitness stmt tr₂ w)
  | .pure _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => Iff.rfl
  | .liftBind a _, protocol₂, Wmid, W, _, _, validMid, relMid, validOutput, F₁, F₂,
    seam,
      stmt, ⟨x, tr₁⟩, tr₂, w =>
    toFun_leafWitness_append (protocol₂ := fun path => protocol₂ ⟨roles.toFunB a x, path⟩)
          (Wmid := fun stmt tr => Wmid stmt ⟨x, tr⟩) (W := fun stmt tr => W stmt ⟨x, tr⟩)
          (validMid := fun stmt tr w => validMid stmt ⟨x, tr⟩ w)
          (relMid := fun tr => relMid ⟨x, tr⟩)
          (validOutput := fun stmt tr w => validOutput stmt ⟨x, tr⟩ w)
          (F₁.child x) (fun tr => F₂ ⟨x, tr⟩) (fun tr => seam ⟨x, tr⟩) stmt tr₁ tr₂ w

end KnowledgeStateFunction

end Interactive
