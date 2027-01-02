/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import ArkLib.Interactive.Security.RoundByRound.KnowledgeTree

/-!
# Steps of round-by-round knowledge trees

This file reads the first node of a round-by-round knowledge tree (`RBRKnowledgeTree`) without a
case split on its constructor, and builds new trees from old ones. The round-by-round transfer of
the general BCS compiler walks a source tree node by node with these operations.

## Main definitions

* `RBRKnowledgeTree.Step`: the data of a first node, the same for a prover move and a challenge.
* `RBRKnowledgeTree.step`: the first node of a tree.
* `RBRKnowledgeTree.leafExtract`: the output-witness map of a tree for the empty protocol.
* `RBRKnowledgeTree.mapRoot`: change the root witness of a tree along a map.
* `RBRKnowledgeTree.pairWith`: pair every witness of a tree with an output witness of another
  protocol that satisfies a fixed predicate.

## Main statements

* `RBRKnowledgeTree.step_hmove`, `RBRKnowledgeTree.step_hbound`: the obligations of the first node.
* `RBRKnowledgeTree.leafValid`: the obligation of a tree for the empty protocol.

## Implementation notes

The operations are generic over the protocol. The transfer theorem uses them to build the
compiled knowledge tree from the source tree and the opening tree node by node.

## References

* [Ben-Sasson, E., Chiesa, A., and Spooner, N., *Interactive Oracle Proofs*][BCS16]

Parts of this file were produced with Claude (Anthropic).
-/

@[expose] public section

namespace Interactive

open Interaction PFunctor FreeM Interaction.TwoParty.Lens OracleComp
open scoped ENNReal

universe uA

namespace RBRKnowledgeTree

variable {P : PFunctor.{uA, 0}} {roles : PFunctor.Lens P rolePoly0}

/-! ### The first node of a tree -/

/-- The data of the first node of a tree for `.liftBind a next`: the witness type after each move,
the predicate on it, the map back to the root witness, and the tree for the rest of the protocol.
A prover move and a challenge carry the same data. -/
structure Step {a : P.A} {next : P.B a → FreeM P Unit}
    (W : Generic.Transcript roles (.liftBind a next) → Type)
    (validOut : (tr : Generic.Transcript roles (.liftBind a next)) → W tr → Prop)
    (draw : QueryImpl (challengeSpec roles (.liftBind a next)) ProbComp)
    (ε : ChallengeNode roles (.liftBind a next) → ℝ≥0∞) (Wit : Type) : Type (max uA 1) where
  /-- The witness type after the move `x`. -/
  WitNext : Move roles a → Type
  /-- The state predicate after the move `x`. -/
  goodNext : ∀ x, WitNext x → Prop
  /-- The root witness of a witness after the move `x`. -/
  extract : ∀ x, WitNext x → Wit
  /-- The tree for the rest of the protocol after the move `x`. -/
  sub : ∀ x, RBRKnowledgeTree roles (next (roles.toFunB a x)) (WitNext x) (goodNext x)
    (fun tr => W ⟨x, tr⟩) (fun tr => validOut ⟨x, tr⟩) (drawChild roles draw x)
    (errChild roles ε x)

variable {a : P.A} {next : P.B a → FreeM P Unit} {Wit : Type} {good : Wit → Prop}
  {W : Generic.Transcript roles (.liftBind a next) → Type}
  {validOut : (tr : Generic.Transcript roles (.liftBind a next)) → W tr → Prop}
  {draw : QueryImpl (challengeSpec roles (.liftBind a next)) ProbComp}
  {ε : ChallengeNode roles (.liftBind a next) → ℝ≥0∞}

/-- The first node of a tree, whichever constructor it is. -/
def step : RBRKnowledgeTree roles (.liftBind a next) Wit good W validOut draw ε →
    Step W validOut draw ε Wit
  | .proverMove _ WitNext goodNext extract _ k => ⟨WitNext, goodNext, extract, k⟩
  | .challenge _ WitNext goodNext extract _ k => ⟨WitNext, goodNext, extract, k⟩

/-- At a prover move, a true state after the move gives a true root state. -/
theorem step_hmove :
    (T : RBRKnowledgeTree roles (.liftBind a next) Wit good W validOut draw ε) →
    owner roles a = .sender → ∀ x w, T.step.goodNext x w → good (T.step.extract x w)
  | .proverMove _ _ _ _ hmove _, _ => hmove
  | .challenge hrec _ _ _ _ _, h => by cases h.symm.trans hrec

/-- At a challenge, the challenge drawn at the root is bad with probability at most the error of
the root. A challenge is bad if some true state after it maps to a false root state. -/
theorem step_hbound :
    (T : RBRKnowledgeTree roles (.liftBind a next) Wit good W validOut draw ε) →
    (h : owner roles a = .receiver) →
    Pr{let ch ← rootDraw roles a next draw h}[∃ w,
      ¬ good (T.step.extract ch w) ∧ T.step.goodNext ch w] ≤ ε ⟨.inl ⟨⟩, h⟩
  | .proverMove hsender _ _ _ _ _, h => by cases hsender.symm.trans h
  | .challenge _ _ _ _ hbound _, _ => hbound

end RBRKnowledgeTree

namespace RBRKnowledgeTree

variable {P : PFunctor.{uA, 0}} {roles : PFunctor.Lens P rolePoly0}

/-! ### Trees for the empty protocol -/

variable {Wit : Type} {good : Wit → Prop} {W : Generic.Transcript roles (.pure ()) → Type}
  {validOut : (tr : Generic.Transcript roles (.pure ())) → W tr → Prop}
  {draw : QueryImpl (challengeSpec roles (.pure ())) ProbComp}
  {ε : ChallengeNode roles (.pure ()) → ℝ≥0∞}

/-- The map from output witnesses to root witnesses of a tree for the empty protocol. -/
def leafExtract : RBRKnowledgeTree roles (.pure ()) Wit good W validOut draw ε → W ⟨⟩ → Wit
  | .done extract _ => extract

/-- A valid output witness maps to a root witness with a true state. -/
theorem leafValid : (T : RBRKnowledgeTree roles (.pure ()) Wit good W validOut draw ε) →
    ∀ w, validOut ⟨⟩ w → good (T.leafExtract w)
  | .done _ hfull => hfull

end RBRKnowledgeTree

namespace RBRKnowledgeTree

variable {P : PFunctor.{uA, 0}} {roles : PFunctor.Lens P rolePoly0}

/-! ### New trees from old ones -/

/-- Change the root witness of a tree along `ρ`. A true state at a root witness `w'` of the old
tree must give a true state at `ρ w'`. Every other node stays the same. -/
def mapRoot {p : FreeM P Unit} {Wit Wit' : Type} {good : Wit → Prop} {good' : Wit' → Prop}
    {W : Generic.Transcript roles p → Type}
    {validOut : (tr : Generic.Transcript roles p) → W tr → Prop}
    {draw : QueryImpl (challengeSpec roles p) ProbComp} {ε : ChallengeNode roles p → ℝ≥0∞}
    (ρ : Wit' → Wit) (hρ : ∀ w, good' w → good (ρ w))
    (T : RBRKnowledgeTree roles p Wit' good' W validOut draw ε) :
    RBRKnowledgeTree roles p Wit good W validOut draw ε :=
  match T with
  | .done extract hfull => .done (fun w => ρ (extract w)) fun w hw => hρ _ (hfull w hw)
  | .proverMove hsender WitNext goodNext extract hmove k =>
    .proverMove hsender WitNext goodNext (fun x w => ρ (extract x w))
      (fun x w hw => hρ _ (hmove x w hw)) k
  | .challenge hrec WitNext goodNext extract hbound k =>
    .challenge hrec WitNext goodNext (fun x w => ρ (extract x w))
      (le_trans (prEvent_mono _ _ _ fun _ ⟨w, hnot, hw⟩ =>
        ⟨w, fun hg => hnot (hρ _ hg), hw⟩) hbound) k

/-- Pair every witness of a tree with an output witness `w` of another protocol, and add the
predicate `Q w` to every state. The new tree has output witnesses of type `WO`. A valid output
witness `w` of the new tree at a transcript `tr` must satisfy `Q w`, and the fixed output witness
`wo tr` of the old tree must be valid at `tr`. -/
def pairWith {WO : Type} (Q : WO → Prop) : {p : FreeM P Unit} → {Wit : Type} →
    {good : Wit → Prop} → {W : Generic.Transcript roles p → Type} →
    {validOut : (tr : Generic.Transcript roles p) → W tr → Prop} →
    {draw : QueryImpl (challengeSpec roles p) ProbComp} → {ε : ChallengeNode roles p → ℝ≥0∞} →
    (wo : ∀ tr, W tr) → {valid : Generic.Transcript roles p → WO → Prop} →
    (∀ tr w, valid tr w → Q w ∧ validOut tr (wo tr)) →
    RBRKnowledgeTree roles p Wit good W validOut draw ε →
    RBRKnowledgeTree roles p (WO × Wit) (fun z => Q z.1 ∧ good z.2) (fun _ => WO) valid draw ε
  | _, _, _, _, _, _, _, wo, _, hvalid, .done extract hfull =>
    .done (fun w => (w, extract (wo ⟨⟩))) fun w hw =>
      ⟨(hvalid ⟨⟩ w hw).1, hfull _ (hvalid ⟨⟩ w hw).2⟩
  | _, _, _, _, _, _, _, wo, _, hvalid, .proverMove hsender WitNext goodNext extract hmove k =>
    .proverMove hsender (fun x => WO × WitNext x) (fun x z => Q z.1 ∧ goodNext x z.2)
      (fun x z => (z.1, extract x z.2)) (fun x z hz => ⟨hz.1, hmove x z.2 hz.2⟩)
      fun x => pairWith Q (fun tr => wo ⟨x, tr⟩) (fun tr w hw => hvalid ⟨x, tr⟩ w hw) (k x)
  | _, _, _, _, _, _, _, wo, _, hvalid, .challenge hrec WitNext goodNext extract hbound k =>
    .challenge hrec (fun x => WO × WitNext x) (fun x z => Q z.1 ∧ goodNext x z.2)
      (fun x z => (z.1, extract x z.2))
      (le_trans (prEvent_mono _ _ _ fun _ ⟨z, hnot, hz⟩ =>
        ⟨z.2, fun hg => hnot ⟨hz.1, hg⟩, hz.2⟩) hbound)
      fun x => pairWith Q (fun tr => wo ⟨x, tr⟩) (fun tr w hw => hvalid ⟨x, tr⟩ w hw) (k x)

end RBRKnowledgeTree

end Interactive
