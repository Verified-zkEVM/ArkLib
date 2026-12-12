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
an error bound at each challenge. `RBRKnowledgeCert.toRbrKnowledgeSoundnessOfNodes` turns trees
back into round-by-round knowledge soundness.

This file goes the other way. A knowledge state function that meets its local bounds at a statement
gives a tree for that statement. A transformation of protocols can then work on trees: read the
tree of the original protocol, build the tree of the new one by recursion on the protocol spec, and
conclude with the certificate. The insertion of prover messages
(`ArkLib.Interactive.Security.RoundByRound.Insert`) does this.

## Main definitions

* `KnowledgeStateFunction.toKnowledgeTree`: the round-by-round knowledge tree for one statement,
  from a knowledge state function and its local bounds at that statement. It is computable.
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
    {ε : ChallengeNode roles p → ℝ≥0∞} (s : S) (h : F.BoundedAtOfNodes draw ε s) :
    RBRKnowledgeTree roles p (F.Witness s (.root _) ()) (F.toFun s (.root _) ())
      (W s) (A s) draw ε :=
  match p with
  | .pure () => .done (F.extractLeaf s (.root _) ()) (F.fullTranscript (.root _) () s)
  | .liftBind a next => by
    have child (x : Move roles a) := toKnowledgeTree (F.child x) s
      (draw := drawChild roles draw x) (ε := errChild roles ε x) (h.child x)
    cases ha : owner roles a with
    | sender =>
      exact .proverMove ha _ _ (F.extractStep s (.root _) ())
        (F.proverMove (.root _) () s ha) child
    | receiver =>
      refine .challenge ha _ _ (F.extractStep s (.root _) ()) ?_ child
      have he : sampleAt roles draw (.root _) ha = rootDraw roles a next draw ha :=
        LawfulFunctor.id_map _
      rw [← he]
      exact h _ _ (.root _) ha ()
termination_by structural p

end KnowledgeStateFunction

end Interactive
