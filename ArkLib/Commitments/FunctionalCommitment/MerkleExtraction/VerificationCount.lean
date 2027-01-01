/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import ArkLib.Commitments.FunctionalCommitment.Merkle
public import ArkLib.Commitments.FunctionalCommitment.Extraction

/-!
# Counting the hash queries of Merkle verification

The online extraction game gives the verifier one budget `V` for all of its queries, and a batch
stops at its first rejected path. VCVio's extraction bound instead charges every path in full.
This file shows that the two counts agree: if `V` bounds the verifier's queries, then the
lengths of all claimed authentication paths sum to at most `V`.

## Main definitions

* `OracleComp.ReturnsAfter counted p x m` says that, in every budget for a program that starts
  with `p`, some run of `p` returns `x` after `m` counted queries.

## Main statements

* `FunctionalCommitment.Merkle.returnsAfter_verifyProof`: in a tree with more than one leaf,
  every authentication path has a run that accepts after hashing the whole path.
* `OracleComp.ReturnsAfter.mOfFn`: for a sequence of programs the counts add.

## Implementation notes

`IsQueryBoundP` bounds the queries under all oracle answers, including answers that no single
hash function gives. The last hash of a path can therefore return the claimed root, and a batch
can reach all of its paths. A tree with one leaf is an exception, since its check compares the
leaf with the root and makes no query. There every path is empty and the sum is zero.

## References

* VCVio, `VCVio.CryptoFoundations.MerkleTree.MultiExtractability.Moves` (VCVio#1670), where
  `MoveAdversary.Within` charges every path in full.

Parts of this file were produced with Claude (Anthropic) and Codex (OpenAI).
-/

@[expose] public section

open BinaryTree OracleSpec InductiveMerkleTree

namespace OracleComp

variable {ι : Type} {spec : OracleSpec.{0, 0} ι} (counted : ι → Prop) [DecidablePred counted]
  {β γ : Type}

/-- Some run of `p` returns `x` after `m` counted queries. We state this through budgets: a
bound on `p` followed by any continuation leaves at most `n - m` queries after the output `x`. -/
def ReturnsAfter (p : OracleComp spec β) (x : β) (m : ℕ) : Prop :=
  ∀ (γ : Type) (k : β → OracleComp spec γ) (n : ℕ), IsQueryBoundP (p >>= k) counted n →
    m ≤ n ∧ IsQueryBoundP (k x) counted (n - m)

variable {counted}

/-- Returning a value makes no query. -/
theorem returnsAfter_pure (x : β) : ReturnsAfter counted (pure x : OracleComp spec β) x 0 :=
  fun _ _ _ h => ⟨Nat.zero_le _, h⟩

/-- A counted query can return any answer and costs one. -/
theorem returnsAfter_query {t : ι} (ht : counted t) (x : spec t) :
    ReturnsAfter counted (liftM (spec.query t) : OracleComp spec (spec t)) x 1 := by
  intro γ k n h
  rw [isQueryBoundP_query_bind_iff] at h
  simp only [ht, not_true_eq_false, false_or, ite_true] at h
  exact ⟨h.1, h.2 x⟩

/-- Along a composition the counts of the two chosen runs add. -/
theorem ReturnsAfter.bind {p : OracleComp spec β} {q : β → OracleComp spec γ} {x : β} {y : γ}
    {m m' : ℕ} (hp : ReturnsAfter counted p x m) (hq : ReturnsAfter counted (q x) y m') :
    ReturnsAfter counted (p >>= q) y (m + m') := by
  intro δ k n h
  rw [bind_assoc] at h
  obtain ⟨h₁, h⟩ := hp _ _ n h
  obtain ⟨h₂, h⟩ := hq _ _ _ h
  exact ⟨by omega, by rwa [Nat.sub_sub] at h⟩

/-- Applying a function to the output keeps the count. -/
theorem ReturnsAfter.map {p : OracleComp spec β} {x : β} {m : ℕ}
    (hp : ReturnsAfter counted p x m) (f : β → γ) :
    ReturnsAfter counted (f <$> p) (f x) m := by
  rw [← LawfulMonad.bind_pure_comp]
  exact hp.bind (q := fun x => pure (f x)) (returnsAfter_pure (f x))

/-- A query bound on a program is at least the count of each of its runs. -/
theorem ReturnsAfter.le {p : OracleComp spec β} {x : β} {m n : ℕ}
    (hp : ReturnsAfter counted p x m) (h : IsQueryBoundP p counted n) : m ≤ n :=
  (hp _ pure n (by rwa [bind_pure])).1

/-- Every program returns some output, and this needs no positive budget. -/
theorem exists_returnsAfter_zero [∀ t, Nonempty (spec t)] (p : OracleComp spec β) :
    ∃ x, ReturnsAfter counted p x 0 := by
  induction p using OracleComp.inductionOn with
  | pure x => exact ⟨x, returnsAfter_pure x⟩
  | query_bind t k ih =>
    obtain ⟨answer⟩ := (inferInstance : Nonempty (spec t))
    obtain ⟨x, hx⟩ := ih answer
    refine ⟨x, fun γ next n h => ⟨Nat.zero_le _, ?_⟩⟩
    rw [bind_assoc, isQueryBoundP_query_bind_iff] at h
    refine (hx γ next _ (h.2 answer)).2.mono ?_
    split <;> omega

/-- In a sequence of programs, choose one run of each. The counts add. -/
theorem ReturnsAfter.mOfFn : (L : ℕ) → (p : Fin L → OracleComp spec β) → (m : Fin L → ℕ) →
    (∀ i, ∃ x, ReturnsAfter counted (p i) x (m i)) →
    ∃ v, ReturnsAfter counted (Fin.mOfFn L p) v (∑ i, m i)
  | 0, p, m, _ => by
    refine ⟨Fin.elim0, ?_⟩
    rw [Fin.mOfFn_zero]
    exact returnsAfter_pure _
  | L + 1, p, m, h => by
    obtain ⟨x, hx⟩ := h 0
    obtain ⟨v, hv⟩ := ReturnsAfter.mOfFn L (fun i => p i.succ) (fun i => m i.succ)
      fun i => h i.succ
    refine ⟨Fin.cons x v, ?_⟩
    rw [Fin.mOfFn_succ, Fin.sum_univ_succ]
    refine ReturnsAfter.bind hx (m' := ∑ i : Fin L, m i.succ) ?_
    exact ReturnsAfter.bind hv (m' := 0) (returnsAfter_pure (Fin.cons x v : Fin (L + 1) → β))

end OracleComp

namespace FunctionalCommitment.Merkle

open OracleComp

variable {α : Type}

/-- Every authentication path can be hashed to the end. -/
private theorem returnsAfter_getPutativeRoot {s : Skeleton} (idx : SkeletonLeafIndex s) (leaf : α)
    (path : List.Vector α idx.depth) :
    ∃ root, ReturnsAfter (publicQuerySelector (fun _ => True))
      (liftComp (getPutativeRoot (m := OracleComp (InductiveMerkleTree.spec α)) idx leaf path)
        (unifSpec + InductiveMerkleTree.spec α)) root idx.depth := by
  induction idx with
  | ofLeaf => exact ⟨leaf, returnsAfter_pure leaf⟩
  | ofLeft idx ih =>
    obtain ⟨root, h⟩ := ih path.tail
    refine ⟨root, ?_⟩
    rw [getPutativeRoot, liftComp_bind]
    exact h.bind (returnsAfter_query (spec := unifSpec + InductiveMerkleTree.spec α)
      (t := .inr (root, path.head)) trivial root)
  | ofRight idx ih =>
    obtain ⟨root, h⟩ := ih path.tail
    refine ⟨root, ?_⟩
    rw [getPutativeRoot, liftComp_bind]
    exact h.bind (returnsAfter_query (spec := unifSpec + InductiveMerkleTree.spec α)
      (t := .inr (path.head, root)) trivial root)

variable [DecidableEq α]

/-- In a tree with more than one leaf, the check of an authentication path has a run that
accepts after one hash query per level: the last query returns the claimed root. -/
theorem returnsAfter_verifyProof {l r : Skeleton} (idx : SkeletonLeafIndex (.internal l r))
    (leaf root : α) (path : List.Vector α idx.depth) :
    ReturnsAfter (publicQuerySelector (fun _ => True))
      (liftComp (verifyProof (m := OracleComp (InductiveMerkleTree.spec α)) idx leaf root path)
        (unifSpec + InductiveMerkleTree.spec α)) true idx.depth := by
  have accept : ∀ x : α, x = root → ReturnsAfter (publicQuerySelector (fun _ => True))
      (liftComp (pure (x == root) : OracleComp (InductiveMerkleTree.spec α) Bool)
        (unifSpec + InductiveMerkleTree.spec α)) true 0 := by
    rintro x rfl
    rw [liftComp_pure, beq_self_eq_true]
    exact returnsAfter_pure true
  rw [verifyProof, liftComp_bind]
  cases idx with
  | ofLeft idx =>
    obtain ⟨below, h⟩ := returnsAfter_getPutativeRoot idx leaf path.tail
    rw [getPutativeRoot, liftComp_bind]
    refine ReturnsAfter.bind (x := root) (m := idx.depth + 1) (m' := 0) ?_ (accept root rfl)
    exact h.bind (returnsAfter_query (spec := unifSpec + InductiveMerkleTree.spec α)
      (t := .inr (below, path.head)) trivial root)
  | ofRight idx =>
    obtain ⟨below, h⟩ := returnsAfter_getPutativeRoot idx leaf path.tail
    rw [getPutativeRoot, liftComp_bind]
    refine ReturnsAfter.bind (x := root) (m := idx.depth + 1) (m' := 0) ?_ (accept root rfl)
    exact h.bind (returnsAfter_query (spec := unifSpec + InductiveMerkleTree.spec α)
      (t := .inr (path.head, below)) trivial root)

end FunctionalCommitment.Merkle
