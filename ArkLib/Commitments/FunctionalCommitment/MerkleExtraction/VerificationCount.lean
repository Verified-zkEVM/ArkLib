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
This file shows that `V` also bounds the second count: if the verifier makes at most `V` queries
for all oracle answers, then the lengths of all claimed authentication paths whose targets are
published commitments sum to at most `V`. A claim whose target is not a published commitment
contributes nothing to this sum, whatever path it supplies.

## Main definitions

* `OracleComp.ReturnsAfterAtLeast counted p x m` says that, for suitable oracle answers, the
  program `p` returns `x` after at least `m` counted queries.

## Main statements

* `OracleComp.ReturnsAfterAtLeast.le`: every bound on the counted queries of `p` is at least `m`.
* `OracleComp.ReturnsAfterAtLeast.mOfFn`: for a sequence of programs the lower bounds add.
* `FunctionalCommitment.Merkle.returnsAfterAtLeast_verifyProof`: in a tree with more than one
  leaf, suitable hash answers make the verifier accept an authentication path after at least one
  query per level.

## Implementation notes

The predicate asks for a completed path through the program in the sense of PolyFun
(`PFunctor.FreeM.Path`), and its count is the charge of that path. `IsQueryBoundP` bounds this
charge for all oracle answers, including answers that no single hash function gives. The last hash
of an authentication path can therefore return the claimed root, and a batch can reach all of its
authentication paths. A tree with one leaf is an exception, since its check compares the leaf with
the root and makes no query. There every authentication path is empty and the sum is zero.

## References

* VCVio, `VCVio.CryptoFoundations.MerkleTree.MultiExtractability.Moves` (VCVio#1670), where
  `MoveAdversary.Within` charges every path in full.

Parts of this file were produced with Claude (Anthropic) and Codex (OpenAI).
-/

@[expose] public section

open BinaryTree OracleSpec InductiveMerkleTree

namespace OracleComp

open PFunctor.FreeM

variable {ι : Type} {spec : OracleSpec.{0, 0} ι} (counted : ι → Prop) [DecidablePred counted]
  {β γ : Type}

/-- For suitable oracle answers, `p` returns `x` after at least `m` counted queries: some completed
path through `p` has output `x` and passes at least `m` counted queries. The answers along the path
are arbitrary. In particular, two equal queries may get different answers. -/
def ReturnsAfterAtLeast (p : OracleComp spec β) (x : β) (m : ℕ) : Prop :=
  ∃ path : Path p, output p path = x ∧ m ≤ Path.charge (fun t => if counted t then 1 else 0) p path

variable {counted}

/-- A program that returns a value at once makes at least zero queries. -/
theorem returnsAfterAtLeast_pure (x : β) :
    ReturnsAfterAtLeast counted (pure x : OracleComp spec β) x 0 :=
  ⟨⟨⟩, rfl, Nat.zero_le _⟩

/-- A counted query can return any answer, and it counts once. -/
theorem returnsAfterAtLeast_query {t : ι} (ht : counted t) (x : spec t) :
    ReturnsAfterAtLeast counted (liftM (spec.query t) : OracleComp spec (spec t)) x 1 := by
  refine ⟨⟨x, ⟨⟩⟩, rfl, ?_⟩
  change 1 ≤ (if counted t then 1 else 0) + 0
  rw [ite_eq_left ht, Nat.add_zero]

/-- In a composition the lower bounds of the two parts add. -/
theorem ReturnsAfterAtLeast.bind {p : OracleComp spec β} {q : β → OracleComp spec γ} {x : β}
    {y : γ} {m m' : ℕ} (hp : ReturnsAfterAtLeast counted p x m)
    (hq : ReturnsAfterAtLeast counted (q x) y m') :
    ReturnsAfterAtLeast counted (p >>= q) y (m + m') := by
  obtain ⟨first, rfl, hfirst⟩ := hp
  obtain ⟨second, rfl, hsecond⟩ := hq
  exact ⟨Path.joinBind p q first second, Path.output_joinBind p q first second,
    (Nat.add_le_add hfirst hsecond).trans_eq (Path.charge_joinBind p q first second).symm⟩

/-- Applying a function to the output keeps the lower bound. -/
theorem ReturnsAfterAtLeast.map {p : OracleComp spec β} {x : β} {m : ℕ}
    (hp : ReturnsAfterAtLeast counted p x m) (f : β → γ) :
    ReturnsAfterAtLeast counted (f <$> p) (f x) m := by
  rw [← LawfulMonad.bind_pure_comp]
  exact hp.bind (q := fun x => pure (f x)) (returnsAfterAtLeast_pure (f x))

/-- If `p` can return after at least `m` counted queries, then every bound on its counted queries
is at least `m`. -/
theorem ReturnsAfterAtLeast.le {p : OracleComp spec β} {x : β} {m n : ℕ}
    (hp : ReturnsAfterAtLeast counted p x m) (h : IsQueryBoundP p counted n) : m ≤ n := by
  obtain ⟨path, -, hpath⟩ := hp
  have bound := Path.charge_le_of_isChargeBound ((isQueryBoundP_iff_isChargeBound _ p n).mp h) path
  exact hpath.trans (by rwa [zero_add] at bound)

/-- If every query has an answer, then every program returns some output. The lower bound on its
queries is the trivial one. -/
theorem exists_returnsAfterAtLeast_zero [∀ t, Nonempty (spec t)] (p : OracleComp spec β) :
    ∃ x, ReturnsAfterAtLeast counted p x 0 := by
  obtain ⟨path⟩ := (programProgress_of_nonempty p).nonempty_path
  exact ⟨_, path, rfl, Nat.zero_le _⟩

/-- In a sequence of programs the lower bounds add. -/
theorem ReturnsAfterAtLeast.mOfFn : (L : ℕ) → (p : Fin L → OracleComp spec β) → (m : Fin L → ℕ) →
    (∀ i, ∃ x, ReturnsAfterAtLeast counted (p i) x (m i)) →
    ∃ v, ReturnsAfterAtLeast counted (Fin.mOfFn L p) v (∑ i, m i)
  | 0, p, m, _ => by
    refine ⟨Fin.elim0, ?_⟩
    rw [Fin.mOfFn_zero]
    exact returnsAfterAtLeast_pure _
  | L + 1, p, m, h => by
    obtain ⟨x, hx⟩ := h 0
    obtain ⟨v, hv⟩ := ReturnsAfterAtLeast.mOfFn L (fun i => p i.succ) (fun i => m i.succ)
      fun i => h i.succ
    refine ⟨Fin.cons x v, ?_⟩
    rw [Fin.mOfFn_succ, Fin.sum_univ_succ]
    refine ReturnsAfterAtLeast.bind hx (m' := ∑ i : Fin L, m i.succ) ?_
    exact ReturnsAfterAtLeast.bind hv (m' := 0)
      (returnsAfterAtLeast_pure (Fin.cons x v : Fin (L + 1) → β))

end OracleComp

namespace FunctionalCommitment.Merkle

open OracleComp

variable {α : Type}

/-- For suitable hash answers, the root of an authentication path comes out after at least one
query per level. -/
private theorem returnsAfterAtLeast_getPutativeRoot {s : Skeleton} (idx : SkeletonLeafIndex s)
    (leaf : α) (path : List.Vector α idx.depth) :
    ∃ root, ReturnsAfterAtLeast (publicQuerySelector (fun _ => True))
      (liftComp (getPutativeRoot (m := OracleComp (InductiveMerkleTree.spec α)) idx leaf path)
        (unifSpec + InductiveMerkleTree.spec α)) root idx.depth := by
  induction idx with
  | ofLeaf => exact ⟨leaf, returnsAfterAtLeast_pure leaf⟩
  | ofLeft idx ih =>
    obtain ⟨root, h⟩ := ih path.tail
    refine ⟨root, ?_⟩
    rw [getPutativeRoot, liftComp_bind]
    exact h.bind (returnsAfterAtLeast_query (spec := unifSpec + InductiveMerkleTree.spec α)
      (t := .inr (root, path.head)) trivial root)
  | ofRight idx ih =>
    obtain ⟨root, h⟩ := ih path.tail
    refine ⟨root, ?_⟩
    rw [getPutativeRoot, liftComp_bind]
    exact h.bind (returnsAfterAtLeast_query (spec := unifSpec + InductiveMerkleTree.spec α)
      (t := .inr (path.head, root)) trivial root)

variable [DecidableEq α]

/-- In a tree with more than one leaf, suitable hash answers make the check of an authentication
path accept after at least one query per level: the last query returns the claimed root. -/
theorem returnsAfterAtLeast_verifyProof {l r : Skeleton} (idx : SkeletonLeafIndex (.internal l r))
    (leaf root : α) (path : List.Vector α idx.depth) :
    ReturnsAfterAtLeast (publicQuerySelector (fun _ => True))
      (liftComp (verifyProof (m := OracleComp (InductiveMerkleTree.spec α)) idx leaf root path)
        (unifSpec + InductiveMerkleTree.spec α)) true idx.depth := by
  have accept : ∀ x : α, x = root → ReturnsAfterAtLeast (publicQuerySelector (fun _ => True))
      (liftComp (pure (x == root) : OracleComp (InductiveMerkleTree.spec α) Bool)
        (unifSpec + InductiveMerkleTree.spec α)) true 0 := by
    rintro x rfl
    rw [liftComp_pure, beq_self_eq_true]
    exact returnsAfterAtLeast_pure true
  rw [verifyProof, liftComp_bind]
  cases idx with
  | ofLeft idx =>
    obtain ⟨below, h⟩ := returnsAfterAtLeast_getPutativeRoot idx leaf path.tail
    rw [getPutativeRoot, liftComp_bind]
    refine ReturnsAfterAtLeast.bind (x := root) (m := idx.depth + 1) (m' := 0) ?_ (accept root rfl)
    exact h.bind (returnsAfterAtLeast_query (spec := unifSpec + InductiveMerkleTree.spec α)
      (t := .inr (below, path.head)) trivial root)
  | ofRight idx =>
    obtain ⟨below, h⟩ := returnsAfterAtLeast_getPutativeRoot idx leaf path.tail
    rw [getPutativeRoot, liftComp_bind]
    refine ReturnsAfterAtLeast.bind (x := root) (m := idx.depth + 1) (m' := 0) ?_ (accept root rfl)
    exact h.bind (returnsAfterAtLeast_query (spec := unifSpec + InductiveMerkleTree.spec α)
      (t := .inr (path.head, below)) trivial root)

end FunctionalCommitment.Merkle
