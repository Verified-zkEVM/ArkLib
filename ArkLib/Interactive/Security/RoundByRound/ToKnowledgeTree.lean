/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import ArkLib.Interactive.Security.RoundByRound.Extraction
public import ArkLib.Interactive.Security.RoundByRound.KnowledgeTree

/-!
# From a knowledge state function to a knowledge tree

A round-by-round knowledge tree (`ArkLib.Interactive.Security.RoundByRound.KnowledgeTree`) is the
recursive form of round-by-round knowledge soundness for one statement: it follows the protocol
spec node by node, with a witness type, a predicate and a backward extraction map at each node, and
an error bound at each challenge. `RBRKnowledgeCert.toRbrKnowledgeSoundnessUsing` turns trees
back into round-by-round knowledge soundness.

This file goes the other way. A knowledge state function that meets its local bounds at a statement
gives a tree for that statement. A transformation of protocols can then work on trees: read the
tree of the original protocol, build the tree of the new one by recursion on the protocol spec, and
conclude with the certificate. The insertion of prover messages
(`ArkLib.Interactive.Security.RoundByRound.Insert`) does this.

## Main definitions

* `KnowledgeStateFunction.toKnowledgeTree`: the round-by-round knowledge tree for one statement,
  from a knowledge state function and its local bounds at that statement. It is computable.
* `RBRKnowledgeTree.extractAlong`: backward extraction along a completed transcript, node by node.

## Main statements

* `RBRKnowledgeCert.extractAlong_toKnowledgeStateFunction`: backward extraction with the knowledge
  state function of a family of certificates is the tree extraction followed by the root map.
* `RBRKnowledgeCert.locallyBounded_toKnowledgeStateFunction`: that knowledge state function
  meets the local bounds of the trees.
* `KnowledgeStateFunction.extractAlong_toKnowledgeTree`: the tree of `F` extracts as `F` does.
* `OracleVerifier.rbrKnowledgeSoundnessUsing_mapWitness`: round-by-round knowledge soundness
  carries over along a map of input witnesses. The proof rebuilds the certificate from the tree of
  a locally bounded knowledge state function.
-/

@[expose] public section

universe uA

namespace Interactive

open Interaction
open PFunctor FreeM Interaction.TwoParty.Lens OracleComp
open scoped ENNReal

namespace KnowledgeStateFunction

variable {P : PFunctor.{uA, 0}} {roles : PFunctor.Lens P rolePoly0}

/-- The knowledge tree for `s` uses the witness types, state predicates and backward maps of
`F`. At each challenge node, the local bound for `s` gives the tree's error bound. -/
def toKnowledgeTree {p : FreeM P Unit} {S : Type}
    {I : S → Type} {W : S → Generic.Transcript roles p → Type}
    {R : ∀ s, I s → Prop} {A : ∀ s t, W s t → Prop}
    (F : KnowledgeStateFunction roles p S W I R A)
    {draw : QueryImpl (challengeSpec roles p) ProbComp}
    {ε : ChallengeNode roles p → ℝ≥0∞} (s : S) (h : F.BoundedAt draw ε s) :
    RBRKnowledgeTree roles p (F.Witness s (.root _) ()) (F.toFun s (.root _) ())
      (W s) (A s) draw ε :=
  match p with
  | .pure () => .done (F.extractLeaf s (.root _) ()) (F.fullTranscript (.root _) () s)
  | .liftBind a next =>
    match ha : owner roles a with
    | .sender =>
      .proverMove ha _ _ (F.extractStep s (.root _) ()) (F.proverMove (.root _) () s ha)
        fun x => toKnowledgeTree (F.child x) s (draw := drawChild roles draw x)
          (ε := errChild roles ε x) (h.child x)
    | .receiver =>
      .challenge ha _ _ (F.extractStep s (.root _) ())
        (by
          have he : sampleAt roles draw (.root _) ha = rootDraw roles a next draw ha :=
            LawfulFunctor.id_map _
          rw [← he]
          exact h _ _ (.root _) ha ())
        fun x => toKnowledgeTree (F.child x) s (draw := drawChild roles draw x)
          (ε := errChild roles ε x) (h.child x)
termination_by structural p

end KnowledgeStateFunction

/-! ### Extraction along a transcript -/

namespace RBRKnowledgeTree

variable {P : PFunctor.{uA, 0}} {roles : PFunctor.Lens P rolePoly0}

/-- **Backward extraction along a transcript, node by node.** From an output witness at the
completed transcript `tr`, apply the map of the `done` node, then the `extract` map of every move
from the last one to the first. The result is a root witness. -/
def extractAlong : {p : FreeM P Unit} → {Wit : Type} → {good : Wit → Prop} →
    {W : Generic.Transcript roles p → Type} →
    {validOut : (tr : Generic.Transcript roles p) → W tr → Prop} →
    {draw : QueryImpl (challengeSpec roles p) ProbComp} → {ε : ChallengeNode roles p → ℝ≥0∞} →
    RBRKnowledgeTree roles p Wit good W validOut draw ε →
    (tr : Generic.Transcript roles p) → W tr → Wit
  | _, _, _, _, _, _, _, .done extract _, ⟨⟩, w => extract w
  | _, _, _, _, _, _, _, .proverMove _ _ _ extract _ k, ⟨x, tr⟩, w =>
      extract x ((k x).extractAlong tr w)
  | _, _, _, _, _, _, _, .challenge _ _ _ extract _ k, ⟨x, tr⟩, w =>
      extract x ((k x).extractAlong tr w)

/-- Weakening a tree keeps its extraction. -/
@[simp]
theorem extractAlong_weaken : {p : FreeM P Unit} → {Wit : Type} → {good good' : Wit → Prop} →
    {W : Generic.Transcript roles p → Type} →
    {validOut validOut' : (tr : Generic.Transcript roles p) → W tr → Prop} →
    {draw : QueryImpl (challengeSpec roles p) ProbComp} → {ε : ChallengeNode roles p → ℝ≥0∞} →
    (hgood : ∀ w, good w → good' w) → (hval : ∀ tr w, validOut' tr w → validOut tr w) →
    (T : RBRKnowledgeTree roles p Wit good W validOut draw ε) →
    (tr : Generic.Transcript roles p) → (w : W tr) →
    (T.weaken hgood hval).extractAlong tr w = T.extractAlong tr w
  | _, _, _, _, _, _, _, _, _, _, _, .done _ _, ⟨⟩, _ => rfl
  | _, _, _, _, _, _, _, _, _, _, _, .proverMove _ _ _ extract _ k, ⟨x, tr⟩, w =>
      congrArg (extract x) (extractAlong_weaken _ _ (k x) tr w)
  | _, _, _, _, _, _, _, _, _, _, _, .challenge _ _ _ extract _ k, ⟨x, tr⟩, w =>
      congrArg (extract x) (extractAlong_weaken _ _ (k x) tr w)

/-- Backward extraction with the maps `extractStepAt` and `extractLeafAt` of a tree, from the
cursor `pathPrefix` down the rest `tr` of a transcript. -/
def extractFromAt {p : FreeM P Unit} {Wit : Type} {good : Wit → Prop}
    {W : Generic.Transcript roles p → Type}
    {validOut : (tr : Generic.Transcript roles p) → W tr → Prop}
    {draw : QueryImpl (challengeSpec roles p) ProbComp} {ε : ChallengeNode roles p → ℝ≥0∞}
    (T : RBRKnowledgeTree roles p Wit good W validOut draw ε) : {t : FreeM P Unit} →
    (pathPrefix : Cursor.Spine p t) → (history : PartialTranscriptAt roles pathPrefix) →
    (tr : Generic.Transcript roles t) →
    W (PartialTranscriptAt.completeWith roles pathPrefix history tr) →
    T.WitnessAt pathPrefix history
  | .pure _, pathPrefix, history, _, w => T.extractLeafAt pathPrefix history w
  | .liftBind _ _, pathPrefix, history, ⟨x, tr⟩, w =>
      T.extractStepAt pathPrefix history x
        (T.extractFromAt _ (PartialTranscriptAt.snoc roles pathPrefix history x) tr w)

/-- Below the first move `x` of a prover move, `extractFromAt` is that of the subtree for `x`. -/
theorem extractFromAt_proverMove {a : P.A} {next : P.B a → FreeM P Unit}
    (hsender : owner roles a = .sender) {Wit : Type} {good : Wit → Prop}
    {W : Generic.Transcript roles (.liftBind a next) → Type}
    {validOut : (tr : Generic.Transcript roles (.liftBind a next)) → W tr → Prop}
    {draw : QueryImpl (challengeSpec roles (.liftBind a next)) ProbComp}
    {ε : ChallengeNode roles (.liftBind a next) → ℝ≥0∞}
    (WitNext : Move roles a → Type) (goodNext : ∀ x, WitNext x → Prop)
    (extract : ∀ x, WitNext x → Wit) (hmove : ∀ x w, goodNext x w → good (extract x w))
    (k : ∀ x : Move roles a,
      RBRKnowledgeTree roles (next (roles.toFunB a x)) (WitNext x) (goodNext x)
        (fun tr => W ⟨x, tr⟩) (fun tr => validOut ⟨x, tr⟩)
        (drawChild roles draw x) (errChild roles ε x)) (x : Move roles a) :
    ∀ {t : FreeM P Unit} (pathPrefix : Cursor.Spine (next (roles.toFunB a x)) t)
      (history : PartialTranscriptAt roles pathPrefix) (tr : Generic.Transcript roles t)
      {α : Type} (w : α)
      (e : α = W (PartialTranscriptAt.completeWith roles (.down _ pathPrefix) ⟨⟨x, rfl⟩,
        history⟩ tr))
      (e' : α = W ⟨x, PartialTranscriptAt.completeWith roles pathPrefix history tr⟩),
      (RBRKnowledgeTree.proverMove hsender WitNext goodNext extract hmove k).extractFromAt
          (.down _ pathPrefix) ⟨⟨x, rfl⟩, history⟩ tr (cast e w) =
        (k x).extractFromAt pathPrefix history tr (cast e' w)
  | .pure _, _, _, _, _, _, _, _ => rfl
  | .liftBind _ _, pathPrefix, history, ⟨y, tr⟩, _, w, e, e' =>
    congrArg ((k x).extractStepAt pathPrefix history y)
      (extractFromAt_proverMove hsender WitNext goodNext extract hmove k x (pathPrefix.comp _)
        (PartialTranscriptAt.snoc roles pathPrefix history y) tr w e e')

/-- Below the first challenge `x` of a challenge node, `extractFromAt` is that of the subtree for
`x`. -/
theorem extractFromAt_challenge {a : P.A} {next : P.B a → FreeM P Unit}
    (hrec : owner roles a = .receiver) {Wit : Type} {good : Wit → Prop}
    {W : Generic.Transcript roles (.liftBind a next) → Type}
    {validOut : (tr : Generic.Transcript roles (.liftBind a next)) → W tr → Prop}
    {draw : QueryImpl (challengeSpec roles (.liftBind a next)) ProbComp}
    {ε : ChallengeNode roles (.liftBind a next) → ℝ≥0∞}
    (WitNext : Move roles a → Type) (goodNext : ∀ ch, WitNext ch → Prop)
    (extract : ∀ ch, WitNext ch → Wit)
    (hbound : Pr{let ch ← rootDraw roles a next draw hrec}[∃ w,
      ¬ good (extract ch w) ∧ goodNext ch w] ≤ ε ⟨.inl ⟨⟩, hrec⟩)
    (k : ∀ ch : Move roles a,
      RBRKnowledgeTree roles (next (roles.toFunB a ch)) (WitNext ch) (goodNext ch)
        (fun tr => W ⟨ch, tr⟩) (fun tr => validOut ⟨ch, tr⟩)
        (drawChild roles draw ch) (errChild roles ε ch)) (x : Move roles a) :
    ∀ {t : FreeM P Unit} (pathPrefix : Cursor.Spine (next (roles.toFunB a x)) t)
      (history : PartialTranscriptAt roles pathPrefix) (tr : Generic.Transcript roles t)
      {α : Type} (w : α)
      (e : α = W (PartialTranscriptAt.completeWith roles (.down _ pathPrefix) ⟨⟨x, rfl⟩,
        history⟩ tr))
      (e' : α = W ⟨x, PartialTranscriptAt.completeWith roles pathPrefix history tr⟩),
      (RBRKnowledgeTree.challenge hrec WitNext goodNext extract hbound k).extractFromAt
          (.down _ pathPrefix) ⟨⟨x, rfl⟩, history⟩ tr (cast e w) =
        (k x).extractFromAt pathPrefix history tr (cast e' w)
  | .pure _, _, _, _, _, _, _, _ => rfl
  | .liftBind _ _, pathPrefix, history, ⟨y, tr⟩, _, w, e, e' =>
    congrArg ((k x).extractStepAt pathPrefix history y)
      (extractFromAt_challenge hrec WitNext goodNext extract hbound k x (pathPrefix.comp _)
        (PartialTranscriptAt.snoc roles pathPrefix history y) tr w e e')

/-- At the root, `extractFromAt` is the node-by-node extraction `extractAlong`. -/
theorem extractFromAt_root : {p : FreeM P Unit} → {Wit : Type} → {good : Wit → Prop} →
    {W : Generic.Transcript roles p → Type} →
    {validOut : (tr : Generic.Transcript roles p) → W tr → Prop} →
    {draw : QueryImpl (challengeSpec roles p) ProbComp} → {ε : ChallengeNode roles p → ℝ≥0∞} →
    (T : RBRKnowledgeTree roles p Wit good W validOut draw ε) →
    (tr : Generic.Transcript roles p) → (w : W tr) →
    T.extractFromAt (.root p) ⟨⟩ tr
        (cast (congrArg W (PartialTranscriptAt.completeWith_root roles tr).symm) w) =
      T.extractAlong tr w
  | _, _, _, _, _, _, _, .done _ _, ⟨⟩, _ => rfl
  | _, _, _, _, _, _, _, .proverMove hsender WitNext goodNext extract hmove k, ⟨x, tr⟩, w => by
    have hk := extractFromAt_proverMove hsender WitNext goodNext extract hmove k x (.root _) ⟨⟩
      tr w (by rw [PartialTranscriptAt.completeWith_down, PartialTranscriptAt.completeWith_root])
      (by rw [PartialTranscriptAt.completeWith_root])
    exact congrArg (extract x) (hk.trans (extractFromAt_root (k x) tr w))
  | _, _, _, _, _, _, _, .challenge hrec WitNext goodNext extract hbound k, ⟨x, tr⟩, w => by
    have hk := extractFromAt_challenge hrec WitNext goodNext extract hbound k x (.root _) ⟨⟩
      tr w (by rw [PartialTranscriptAt.completeWith_down, PartialTranscriptAt.completeWith_root])
      (by rw [PartialTranscriptAt.completeWith_root])
    exact congrArg (extract x) (hk.trans (extractFromAt_root (k x) tr w))

end RBRKnowledgeTree

namespace RBRKnowledgeCert

variable {P : PFunctor.{uA, 0}} {roles : PFunctor.Lens P rolePoly0}
  {StmtIn : Type} {WitIn : StmtIn → Type} {protocol : FreeM P Unit}
  {W : StmtIn → Generic.Transcript roles protocol → Type}
  {draw : QueryImpl (challengeSpec roles protocol) ProbComp}
  {ε : ChallengeNode roles protocol → ℝ≥0∞}

/-- Backward extraction from a cursor with the knowledge state function of a family of
certificates is `extractFromAt` of the tree for the statement. -/
theorem extractFrom_toKnowledgeStateFunction (relIn : (stmt : StmtIn) → WitIn stmt → Prop)
    (validOutput : (stmt : StmtIn) → (tr : Generic.Transcript roles protocol) → W stmt tr → Prop)
    (build : ∀ stmt, RBRKnowledgeCert roles protocol (WitIn stmt) (relIn stmt) (W stmt)
      (validOutput stmt) draw ε) (stmt : StmtIn) :
    {t : FreeM P Unit} → (pathPrefix : Cursor.Spine protocol t) →
    (history : PartialTranscriptAt roles pathPrefix) → (tr : Generic.Transcript roles t) →
    (w : W stmt (PartialTranscriptAt.completeWith roles pathPrefix history tr)) →
    (toKnowledgeStateFunction relIn validOutput build).extractFrom stmt pathPrefix history tr w =
      (build stmt).tree.extractFromAt pathPrefix history tr w
  | .pure _, _, _, _, _ => rfl
  | .liftBind _ _, pathPrefix, history, ⟨x, tr⟩, w =>
    congrArg ((build stmt).tree.extractStepAt pathPrefix history x)
      (extractFrom_toKnowledgeStateFunction relIn validOutput build stmt _
        (PartialTranscriptAt.snoc roles pathPrefix history x) tr w)

/-- **Extraction with the knowledge state function of certificates.** Backward extraction along
a transcript with `toKnowledgeStateFunction relIn validOutput build` at the statement `stmt` is
the node-by-node extraction of the tree of `build stmt`, followed by its root map. -/
theorem extractAlong_toKnowledgeStateFunction (relIn : (stmt : StmtIn) → WitIn stmt → Prop)
    (validOutput : (stmt : StmtIn) → (tr : Generic.Transcript roles protocol) → W stmt tr → Prop)
    (build : ∀ stmt, RBRKnowledgeCert roles protocol (WitIn stmt) (relIn stmt) (W stmt)
      (validOutput stmt) draw ε) (stmt : StmtIn) (tr : Generic.Transcript roles protocol)
    (w : W stmt tr) :
    (toKnowledgeStateFunction relIn validOutput build).extractAlong stmt tr w =
      (build stmt).extractRoot ((build stmt).tree.extractAlong tr w) :=
  congrArg (build stmt).extractRoot
    ((extractFrom_toKnowledgeStateFunction relIn validOutput build stmt (.root _) ⟨⟩ tr _).trans
      ((build stmt).tree.extractFromAt_root tr w))

/-- The knowledge state function of a family of certificates meets the local bounds of the
trees: at every challenge node `c`, a bad challenge has probability at most `ε c`. -/
theorem locallyBounded_toKnowledgeStateFunction
    (relIn : (stmt : StmtIn) → WitIn stmt → Prop)
    (validOutput : (stmt : StmtIn) → (tr : Generic.Transcript roles protocol) → W stmt tr → Prop)
    (build : ∀ stmt, RBRKnowledgeCert roles protocol (WitIn stmt) (relIn stmt) (W stmt)
      (validOutput stmt) draw ε) :
    (toKnowledgeStateFunction relIn validOutput build).LocallyBounded draw ε :=
  fun stmt _ _ pathPrefix h history => (build stmt).tree.stateAt_challengeBound pathPrefix h history

end RBRKnowledgeCert

namespace KnowledgeStateFunction

variable {P : PFunctor.{uA, 0}} {roles : PFunctor.Lens P rolePoly0}

/-- **The tree of a knowledge state function extracts as the function does.** Node-by-node
extraction with `F.toKnowledgeTree s h` along `tr` is backward extraction with `F` from the root
cursor, without the root map. -/
theorem extractAlong_toKnowledgeTree : {p : FreeM P Unit} → {S : Type} →
    {I : S → Type} → {W : S → Generic.Transcript roles p → Type} →
    {R : ∀ s, I s → Prop} → {A : ∀ s t, W s t → Prop} →
    (F : KnowledgeStateFunction roles p S W I R A) →
    {draw : QueryImpl (challengeSpec roles p) ProbComp} →
    {ε : ChallengeNode roles p → ℝ≥0∞} → (s : S) → (h : F.BoundedAt draw ε s) →
    (tr : Generic.Transcript roles p) → (w : W s tr) →
    (F.toKnowledgeTree s h).extractAlong tr w =
      F.extractFrom s (.root p) ⟨⟩ tr
        (cast (congrArg (W s) (PartialTranscriptAt.completeWith_root roles tr).symm) w)
  | .pure (), _, _, _, _, _, F, _, _, s, h, ⟨⟩, w => rfl
  | .liftBind a next, _, _, W, _, _, F, draw, ε, s, h, ⟨x, tr⟩, w => by
    have ih := extractAlong_toKnowledgeTree (F.child x) (draw := drawChild roles draw x)
      (ε := errChild roles ε x) s (h.child x) tr w
    have hc := extractFrom_child F s x (.root _) ⟨⟩ tr w
      (congrArg (W s) (PartialTranscriptAt.completeWith_root roles (protocol := .liftBind a next)
        ⟨x, tr⟩).symm)
      (congrArg (fun tr => W s ⟨x, tr⟩) (PartialTranscriptAt.completeWith_root roles tr).symm)
    rw [toKnowledgeTree]
    split
    · exact (congrArg (F.extractStep s (.root _) () x) ih).trans
        (congrArg (F.extractStep s (.root _) () x) hc.symm)
    · exact (congrArg (F.extractStep s (.root _) () x) ih).trans
        (congrArg (F.extractStep s (.root _) () x) hc.symm)

end KnowledgeStateFunction

/-! ### Changing the input witness -/

namespace OracleVerifier

variable {protocol : OracleProtocolSpec} {S T : Type} {In Out : OracleBundle}

/-- **Changing the input witness.** If `V` is round-by-round knowledge sound from `relIn`, it is
round-by-round knowledge sound from `relIn'` with the same errors, provided that `f` maps every
witness in `relIn` to a witness in `relIn'` at the same statement. The extractor applies `f` to
the witness that the old extractor finds. -/
theorem rbrKnowledgeSoundnessUsing_mapWitness {WitIn WitIn' WitOut : Type}
    {V : OracleVerifier protocol S T In Out} {relIn : Set ((S × In.Data) × WitIn)}
    {relIn' : Set ((S × In.Data) × WitIn')}
    {relOut : Set (OracleVerifier.Output T Out × WitOut)}
    {draw : QueryImpl (challengeSpec oracleRoles protocol) ProbComp}
    {ε : ChallengeNode oracleRoles protocol → ℝ≥0∞} (f : WitIn → WitIn')
    (hf : ∀ stmt w, (stmt, w) ∈ relIn → (stmt, f w) ∈ relIn')
    (h : V.rbrKnowledgeSoundnessUsing draw relIn relOut ε) :
    V.rbrKnowledgeSoundnessUsing draw relIn' relOut ε := by
  obtain ⟨F, hF⟩ := (OracleVerifier.rbrKnowledgeSoundnessUsing_iff_exists_locallyBounded
    _ _ _ _ _).mp h
  refine RBRKnowledgeCert.oracleVerifier_rbrKnowledgeSoundnessUsing _ _ _ _ _ fun stmt =>
    { WitRoot := F.Witness stmt (.root protocol) ()
      goodRoot := F.toFun stmt (.root protocol) ()
      extractRoot := fun w => (F.extractRoot stmt w).map f
      extractRoot_valid := fun w hw => ?_
      tree := F.toKnowledgeTree stmt (hF _) }
  obtain ⟨x, hx, hrel⟩ := F.emptyTranscript _ _ hw
  exact ⟨f x, by rw [hx]; rfl, hf _ _ hrel⟩

end OracleVerifier

end Interactive
