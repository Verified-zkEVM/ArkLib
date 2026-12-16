/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import ArkLib.Interactive.Choreo.Soundness
public import ArkLib.Interactive.Security.RoundByRound.Extraction
public import PolyFun.PFunctor.Free.Path.Execution

/-!
# Moves and challenges along the paths of composed protocols

A measured extractor runs one stage program per move. Its cost bound therefore requires a bound
on the number of moves per transcript (`MeasuredKnowledgeStateFunction.plainSRProgram_costAtMost`).
The Fiat–Shamir extractor also reads one log entry per challenge
(`Choreo.toPlain_fiatShamir_knowledgeSoundnessWithResources`). This module bounds path lengths
for single nodes, appended protocols and loops, and counts challenges at nodes and in compositions.

The number of moves of a transcript is the length of its leaf cursor (`completeSpine`). It is the
length `FreeM.Path.length` of the path of the protocol spec that the transcript follows
(`Choreo.length_completeSpine`).

## Main statements

* `Choreo.length_completeSpine`: the moves of a transcript are the length of its path.
* `Choreo.pathLength_append`: the length of a path of an appended protocol is the sum of the
  lengths of its two parts.
* `Choreo.pathLength_liftBind_le`, `Choreo.pathLength_append_le`,
  `Choreo.pathLength_repeatProtocolSpec_le`, `Choreo.pathLength_repeatDownProtocolSpec_le`: bounds
  on the lengths of the paths of a node, an appended protocol and the two kinds of loop.
* `Choreo.card_challengeNodesOn_sender_le`, `Choreo.card_challengeNodesOn_receiver_le`,
  `Choreo.card_challengeNodesOn_append_le`: the same for the number of challenges along a path.

## References

* `PolyFun.PFunctor.Free.Path.Execution` defines the length of a path.
-/

@[expose] public section

namespace Interactive

open Interaction
open PFunctor FreeM Interaction.TwoParty.Lens

namespace Choreo

section moves

variable {P : PFunctor.{1, 0}} {roles : PFunctor.Lens P rolePoly0}

/-- **The moves of a transcript are the length of its path.** The leaf cursor of a completed
transcript has one edge per move, as many as the path of the protocol spec that it follows. -/
theorem length_completeSpine : {protocol : FreeM P Unit} →
    (tr : Generic.Transcript roles protocol) →
    (completeSpine roles tr).length = Path.length protocol tr.path
  | .pure _, _ => rfl
  | .liftBind _ _, ⟨_, tr⟩ => congrArg (· + 1) (length_completeSpine tr)

/-- **The length of a path of an appended protocol.** A path of `p₁.append p₂` is a path of `p₁`
followed by a path of the suffix that it selects (`Path.split`), and its length is the sum of the
two lengths. -/
theorem pathLength_append : (p₁ : FreeM P Unit) → (p₂ : Path p₁ → FreeM P Unit) →
    (path : Path (p₁.append p₂)) →
    Path.length (p₁.append p₂) path =
      Path.length p₁ (Path.split p₁ p₂ path).1 +
        Path.length (p₂ (Path.split p₁ p₂ path).1) (Path.split p₁ p₂ path).2
  | .pure _, _, _ => (zero_add _).symm
  | .liftBind _ next, p₂, ⟨b, path⟩ =>
    (congrArg (· + 1) (pathLength_append (next b) (fun path' => p₂ ⟨b, path'⟩) path)).trans
      (Nat.add_right_comm _ _ _)

/-- Every path of a finished protocol has no moves. -/
theorem pathLength_pure_le (u : Unit) (path : Path (FreeM.pure (P := P) u)) :
    Path.length (FreeM.pure u) path ≤ 0 :=
  le_rfl

/-- If every path of every child of a node has at most `m` moves, every path of the node has at
most `m + 1`. -/
theorem pathLength_liftBind_le {a : P.A} {next : P.B a → FreeM P Unit} {m : ℕ}
    (h : ∀ b path, Path.length (next b) path ≤ m) :
    ∀ path, Path.length (FreeM.liftBind a next) path ≤ m + 1
  | ⟨b, path⟩ => Nat.succ_le_succ (h b path)

/-- If every path of `p₁` has at most `m₁` moves and every path of every suffix at most `m₂`,
every path of `p₁.append p₂` has at most `m` moves for every `m ≥ m₁ + m₂`. -/
theorem pathLength_append_le {p₁ : FreeM P Unit} {p₂ : Path p₁ → FreeM P Unit} {m₁ m₂ m : ℕ}
    (h₁ : ∀ path, Path.length p₁ path ≤ m₁) (h₂ : ∀ path₁ path, Path.length (p₂ path₁) path ≤ m₂)
    (hm : m₁ + m₂ ≤ m) : ∀ path, Path.length (p₁.append p₂) path ≤ m := fun path =>
  (pathLength_append p₁ p₂ path).trans_le ((Nat.add_le_add (h₁ _) (h₂ _ _)).trans hm)

/-- **The moves along a path of a loop.** If every path of round `i`'s protocol has at most `m i`
moves and every path of the tail's at most `mTail`, every path of the loop's protocol has at most
`∑ i, m i + mTail`. -/
theorem pathLength_repeatProtocolSpec_le {p : ℕ → FreeM P Unit} :
    (n : ℕ) → (q : FreeM P Unit) → (m : Fin n → ℕ) → (mTail : ℕ) →
    (∀ (i : Fin n) path, Path.length (p i) path ≤ m i) →
    (∀ path, Path.length q path ≤ mTail) →
    ∀ path, Path.length (repeatProtocolSpec p n q) path ≤ ∑ i, m i + mTail
  | 0, _, _, _, _, htail, path => by simpa using htail path
  | n + 1, q, m, mTail, hbody, htail, path => by
      have h := pathLength_repeatProtocolSpec_le n (FreeM.append (p n) fun _ => q)
        (fun i => m i.castSucc) (m (Fin.last n) + mTail) (fun i => hbody i.castSucc)
        (pathLength_append_le (hbody (Fin.last n)) (fun _ => htail) le_rfl) path
      rw [Fin.sum_univ_castSucc, add_assoc]
      exact h

/-- **The moves along a path of a loop that counts down.** If every path of round `k`'s protocol
has at most `m k` moves and every path of the tail's at most `mTail`, every path of the loop's
protocol has at most `∑ k, m k + mTail`. -/
theorem pathLength_repeatDownProtocolSpec_le {p : ℕ → FreeM P Unit} :
    (n : ℕ) → (q : FreeM P Unit) → (m : Fin n → ℕ) → (mTail : ℕ) →
    (∀ (k : Fin n) path, Path.length (p k) path ≤ m k) →
    (∀ path, Path.length q path ≤ mTail) →
    ∀ path, Path.length (repeatDownProtocolSpec p n q) path ≤ ∑ k, m k + mTail
  | 0, _, _, _, _, htail, path => by simpa using htail path
  | n + 1, q, m, mTail, hbody, htail, path => by
      have h := pathLength_repeatDownProtocolSpec_le n q (fun k => m k.castSucc) mTail
        (fun k => hbody k.castSucc) htail
      refine (pathLength_append_le (hbody (Fin.last n)) (fun _ => h) le_rfl path).trans_eq ?_
      rw [Fin.sum_univ_castSucc]
      omega

/-! ### Challenges -/

/-- A finished protocol has no challenges along its path. -/
theorem card_challengeNodesOn_pure_le (u : Unit) (path : Path (FreeM.pure (P := P) u)) :
    (challengeNodesOn roles (FreeM.pure u) path).card ≤ 0 :=
  Finset.card_empty.le

/-- If every path of every child of a sender node meets at most `m` challenges, so does every path
of the node. -/
theorem card_challengeNodesOn_sender_le {a : P.A} {next : P.B a → FreeM P Unit} {m : ℕ}
    (h : owner roles a = .sender)
    (hnext : ∀ b path, (challengeNodesOn roles (next b) path).card ≤ m) :
    ∀ path, (challengeNodesOn roles (FreeM.liftBind a next) path).card ≤ m
  | ⟨b, path⟩ => (card_challengeNodesOn_sender h b path).trans_le (hnext b path)

/-- If every path of every child of a receiver node meets at most `m` challenges, every path of the
node meets at most `m + 1`, the node itself included. -/
theorem card_challengeNodesOn_receiver_le {a : P.A} {next : P.B a → FreeM P Unit} {m : ℕ}
    (h : owner roles a = .receiver)
    (hnext : ∀ b path, (challengeNodesOn roles (next b) path).card ≤ m) :
    ∀ path, (challengeNodesOn roles (FreeM.liftBind a next) path).card ≤ m + 1
  | ⟨b, path⟩ =>
    (card_challengeNodesOn_receiver h b path).trans_le (Nat.succ_le_succ (hnext b path))

/-- If every path of `p₁` meets at most `m₁` challenges and every path of every suffix at most
`m₂`, every path of `p₁.append p₂` meets at most `m` for every `m ≥ m₁ + m₂`. -/
theorem card_challengeNodesOn_append_le {p₁ : FreeM P Unit} {p₂ : Path p₁ → FreeM P Unit}
    {m₁ m₂ m : ℕ} (h₁ : ∀ path, (challengeNodesOn roles p₁ path).card ≤ m₁)
    (h₂ : ∀ path₁ path, (challengeNodesOn roles (p₂ path₁) path).card ≤ m₂) (hm : m₁ + m₂ ≤ m) :
    ∀ path, (challengeNodesOn roles (p₁.append p₂) path).card ≤ m := fun path =>
  (card_challengeNodesOn_append p₁ p₂ path).trans_le ((Nat.add_le_add (h₁ _) (h₂ _ _)).trans hm)

end moves

end Choreo

end Interactive
