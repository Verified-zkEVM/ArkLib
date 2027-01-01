/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import ArkLib.Commitments.FunctionalCommitment.Batch
public import ArkLib.Commitments.FunctionalCommitment.OneMessage
public import VCVio.CryptoFoundations.MerkleTree.Inductive.Completeness
public import VCVio.CryptoFoundations.VectorCommitment.RomCompleteness
public import ToMathlib.Data.IndexedBinaryTree.Equiv

/-!
# Merkle trees as a functional commitment

This file presents VCVio's inductive Merkle tree (`InductiveMerkleTree`) as a functional
commitment in the random oracle model. The shared oracle is the hash `InductiveMerkleTree.spec α`,
which answers a pair `(l, r) : α × α` with a hash value in `α`.

For a fixed tree shape `s`, the data is a tree of leaf values `d : LeafData α s`, a query is a
leaf index `idx`, and the answer is the leaf value `d.get idx` (`Merkle.leafInterface`). Setup
returns `()`, the commitment is the root of the hash tree that `buildMerkleTree` computes, the
committer keeps that whole tree, and the opening proof at `idx` is the authentication path
`generateProof tree idx`. The verifier runs `verifyProof`, which queries the hash.

The data need not be a tree of leaves. A `LeafEncoding` stores data of another type in the leaves,
so that one leaf answers one query, and `encodedCommitment` commits to the encoded data. This is
possible only for oracle interfaces that have such an encoding: one leaf value represents each
answer, and arbitrary leaves decode to data that gives the answers they represent.

## Main definitions

* `FunctionalCommitment.Merkle.functionalCommitment` is the commitment to a tree of leaf values.
* `FunctionalCommitment.Merkle.LeafEncoding` stores data in the leaves of a tree and decodes leaves.
* `FunctionalCommitment.Merkle.LeafEncoding.raw` takes the leaves themselves as the data, and
  `FunctionalCommitment.Merkle.LeafEncoding.function` stores one function value per leaf.
* `FunctionalCommitment.Merkle.encodedCommitment` is the commitment to encoded data. Its verifier
  `FunctionalCommitment.Merkle.encodedCheck` recomputes the leaf from the query and the answer.

## Main statements

* `FunctionalCommitment.Merkle.correctness` gives adaptive correctness with error `0` from
  every starting cache of the lazy random oracle. It states the acceptance of honest evaluation
  openings in [KZG10] Definition 5 as a probability over the random oracle.
* `FunctionalCommitment.Merkle.exists_leafData_of_agree` shows that the claims are
  `ConsistentData` when claims at the same leaf index never disagree. A binding proof uses it to
  turn a winning output into two claims that disagree at one leaf.
* `FunctionalCommitment.Merkle.encodedCommitment_raw` shows that the raw encoding gives
  `functionalCommitment`.
* `FunctionalCommitment.Merkle.encodedCommitment_fixedOracleCorrectness` shows that, under every
  fixed hash table, the verifier accepts every honest opening of encoded data.

The module `ArkLib.Commitments.FunctionalCommitment.MerkleBinding` proves
`FunctionalCommitment.Merkle.fixedClaimBindingAdvantage_le_birthday` by bounding the
probability that two distinct hash inputs queried during the game receive the same answer.

## References

* [Kate, A., Zaverucha, G. M., and Goldberg, I.,
  *Constant-Size Commitments to Polynomials and Their Applications*][KZG10]
* [Chiesa, A., Guan, Z., Knabenhans, C., and Yu, Z.,
  *On the Fiat–Shamir Security of Succinct Arguments from Functional Commitments*][CGKY25]

Parts of this file were produced with Claude (Anthropic).
-/

@[expose] public section

open OracleComp OracleSpec Interactive Interaction BinaryTree InductiveMerkleTree
open scoped ENNReal

namespace FunctionalCommitment.Merkle

variable (α : Type) (s : Skeleton)

/-- The leaf interface of a tree shape `s`: a query is a leaf index, and the answer is the leaf
value at that index. -/
@[reducible]
def leafInterface : OracleInterface (LeafData α s) where
  Query := SkeletonLeafIndex s
  spec := SkeletonLeafIndex s →ₒ α
  answer d idx := d.get idx

/-- With a fixed hash table `f`, a hash computation lifted into `unifSpec + spec α` returns its
value under `f`. -/
theorem simulateQ_unifFwdAnswerImpl_liftComp {β : Type}
    (f : QueryImpl (InductiveMerkleTree.spec α) Id)
    (oa : OracleComp (InductiveMerkleTree.spec α) β) :
    simulateQ (unifFwdAnswerImpl f) (liftComp oa (unifSpec + InductiveMerkleTree.spec α)) =
      pure (simulateQ f oa) := by
  rw [← VectorCommitment.fixedOracleImpl_eq_unifFwdAnswerImpl f]
  exact VectorCommitment.simulateQ_fixedOracleImpl_liftComp (fun t => f t) oa

variable [DecidableEq α]

/-- The Merkle check: recompute the root from the leaf value and the authentication path with
hash queries, and compare it with the commitment. -/
def check (_ : PUnit) (root : α) (idx : SkeletonLeafIndex s) (leaf : α)
    (proof : List.Vector α idx.depth) : OracleComp (InductiveMerkleTree.spec α) Bool :=
  verifyProof idx leaf root proof

/-- The Merkle tree as a functional commitment over the hash oracle. Commit builds the hash tree,
returns its root and keeps the tree; the opening proof at `idx` is the authentication path. -/
abbrev functionalCommitment :
    FunctionalCommitment (InductiveMerkleTree.spec α) (LeafData α s) (leafInterface α s) :=
  oneMessage (PP := PUnit) (Cm := α) (Aux := FullData α s)
    (Proof := fun idx => List.Vector α idx.depth)
    (pure ⟨⟩)
    (fun _ d => (fun tree => (tree.getRootValue, tree)) <$>
      liftComp (buildMerkleTree (m := OracleComp (InductiveMerkleTree.spec α)) d)
        (unifSpec + InductiveMerkleTree.spec α))
    (fun _ _ _ tree idx => pure (generateProof tree idx))
    (check α s)

/-- The Merkle functional commitment satisfies adaptive evaluation correctness with error `0`
under the lazy random oracle. The result holds for every starting cache, challenge sampler and
set of data choosers. -/
theorem correctness [SampleableType α] (cache : (InductiveMerkleTree.spec α).QueryCache)
    (chal : (functionalCommitment α s).ChallengeSampler)
    (Adv : Set (functionalCommitment α s).DataChooser) :
    (functionalCommitment α s).Correctness (pure cache) (InductiveMerkleTree.spec α).randomOracle
      chal Adv 0 := by
  intro chooser _
  rw [tsub_zero]
  refine le_of_eq (Eq.symm ?_)
  have key := (prEvent_eq_one_simulateQ_romImpl_run_iff
    ((functionalCommitment α s).correctnessGame chal chooser) cache (fun b => b = true)).2 ?_
  · simp only [correctnessExperiment, runGame_eq, LawfulMonad.pure_bind, StateT.run'_eq,
      Functor.map_map]
    exact key
  intro f _
  rw [prEvent_eq_one_iff]
  intro b hb
  rw [correctnessGame_oneMessage] at hb
  simp only [oneMessageCorrectnessGame, simulateQ_bind, simulateQ_pure, simulateQ_map,
    simulateQ_unifFwdAnswerImpl_liftComp, simulateQ_buildMerkleTree, check, verifyProof,
    simulateQ_getPutativeRoot, mem_support_bind_iff, support_pure, support_map,
    Set.mem_singleton_iff, Set.mem_image] at hb
  obtain ⟨-, -, ⟨d, _⟩, -, _, ⟨_, rfl, rfl⟩, idx, -, _, rfl, rfl⟩ := hb
  change ((_ : α) == _) = true
  rw [beq_iff_eq]
  exact functional_completeness idx d fun left right => f (left, right)

/-! ### Leaf data from consistent claims -/

omit [DecidableEq α] in
/-- If claims at the same leaf index always claim the same value, some leaf data answers every
claim (`ConsistentData`). The value `x₀` fills the leaves that no claim mentions. -/
theorem exists_leafData_of_agree {L : ℕ} (x₀ : α)
    (claims : Fin L → (q : (leafInterface α s).Query) × (leafInterface α s).spec q)
    (hagree : ∀ i j, (claims i).1 = (claims j).1 → (claims i).2 = (claims j).2) :
    ConsistentData claims := by
  classical
  refine ⟨LeafData.ofFun s fun idx =>
    if hex : ∃ i, (claims i).1 = idx then (claims hex.choose).2 else x₀, fun i => ?_⟩
  have hex : ∃ j, (claims j).1 = (claims i).1 := ⟨i, rfl⟩
  change LeafData.get _ _ = _
  rw [LeafData.get_ofFun, dite_eq_left_of_eq_true (eq_true hex)]
  exact hagree _ _ hex.choose_spec

/-! ### Encoding data in the leaves -/

/-- A way to store data of type `Data` in the leaves of a Merkle tree of shape `s`, so that
opening one leaf answers one query of the interface `I`. The commitment hashes `leaves d`, and
the verifier recomputes the leaf `encode q r` from the query `q` and the claimed answer `r`. Not
every interface has an encoding: for example, the data must be able to answer all queries with
any combination of encoded answers at distinct positions. -/
structure LeafEncoding {Data : Type} (I : OracleInterface Data) (α : Type) (s : Skeleton) where
  /-- The leaf that answers a query. -/
  position : I.Query → SkeletonLeafIndex s
  /-- The leaf value that represents an answer. -/
  encode : (q : I.Query) → I.spec q → α
  /-- All leaves of the tree for the given data. -/
  leaves : Data → LeafData α s
  /-- Recover data from arbitrary leaves, including leaves that encode no answer. -/
  decode : LeafData α s → Data
  /-- The honest leaf at the position of a query encodes the honest answer. -/
  leaves_get : ∀ d q, (leaves d).get (position q) = encode q (I.answer d q)
  /-- If a leaf encodes the answer `r` to `q`, the decoded data answers `q` by `r`. -/
  answer_decode : ∀ (l : LeafData α s) (q : I.Query) (r : I.spec q),
    l.get (position q) = encode q r → I.answer (decode l) q = r

/-- The data is the tree of leaves itself, as in `functionalCommitment`. -/
def LeafEncoding.raw (α : Type) (s : Skeleton) : LeafEncoding (leafInterface α s) α s where
  position := id
  encode _ r := r
  leaves := id
  decode := id
  leaves_get _ _ := rfl
  answer_decode _ _ _ h := h

/-- Store a function `Q → Symbol` with one symbol per leaf. The equivalence `position` numbers
the leaves, and `symbol` is an encoding of symbols as leaf values with left inverse `value`. -/
def LeafEncoding.function {Q Symbol α : Type} {s : Skeleton}
    (position : Q ≃ SkeletonLeafIndex s) (symbol : Symbol → α) (value : α → Symbol)
    (value_symbol : Function.LeftInverse value symbol) :
    LeafEncoding (Data := Q → Symbol) ⟨Q, Q →ₒ Symbol, fun f q => f q⟩ α s where
  position := position
  encode _ r := symbol r
  leaves f := LeafData.ofFun s fun i => symbol (f (position.symm i))
  decode l q := value (l.get (position q))
  leaves_get f q := by
    rw [LeafData.get_ofFun]
    exact congrArg (fun i => symbol (f i)) (position.symm_apply_apply q)
  answer_decode l q r h := by
    change value (l.get (position q)) = r
    rw [h]
    exact value_symbol r

section Encoded

variable {Data : Type} {I : OracleInterface Data} {α : Type} {s : Skeleton} [DecidableEq α]

/-- The Merkle check for encoded data: check the authentication path from the leaf
`encode q r` at the position of the query `q`. -/
def encodedCheck (enc : LeafEncoding I α s) (_ : PUnit.{1}) (root : α) (q : I.Query) (r : I.spec q)
    (proof : List.Vector α (enc.position q).depth) : OracleComp (InductiveMerkleTree.spec α) Bool :=
  verifyProof (enc.position q) (enc.encode q r) root proof

/-- The Merkle tree as a functional commitment to data stored in its leaves by `enc`. Commit
builds the hash tree over `enc.leaves d`, and the opening proof for `q` is the authentication
path at `enc.position q`. -/
abbrev encodedCommitment (enc : LeafEncoding I α s) :
    FunctionalCommitment (InductiveMerkleTree.spec α) Data I :=
  oneMessage (PP := PUnit) (Cm := α) (Aux := FullData α s)
    (Proof := fun q => List.Vector α (enc.position q).depth)
    (pure ⟨⟩)
    (fun _ d => (fun tree => (tree.getRootValue, tree)) <$>
      liftComp (buildMerkleTree (m := OracleComp (InductiveMerkleTree.spec α)) (enc.leaves d))
        (unifSpec + InductiveMerkleTree.spec α))
    (fun _ _ _ tree q => pure (generateProof tree (enc.position q)))
    (encodedCheck enc)

/-- Storing leaf data unchanged gives `functionalCommitment`. -/
theorem encodedCommitment_raw :
    encodedCommitment (LeafEncoding.raw α s) = functionalCommitment α s := rfl

/-- Under every fixed hash table, the verifier accepts the authentication path of every query to
honestly committed data. -/
theorem encodedCommitment_fixedOracleCorrectness (enc : LeafEncoding I α s)
    (chal : (encodedCommitment enc).ChallengeSampler) :
    (encodedCommitment enc).FixedOracleCorrectness chal := by
  intro table _ _ d committed hcommitted q
  simp only [simulateQ_map, simulateQ_unifFwdAnswerImpl_liftComp, simulateQ_buildMerkleTree,
    support_map, support_pure, Set.image_singleton, Set.mem_singleton_iff] at hcommitted
  subst hcommitted
  intro result hresult
  let path : List.Vector α (enc.position q).depth := generateProof
    (buildMerkleTreeWithHash (enc.leaves d) fun left right => table (left, right)) (enc.position q)
  rw [← _root_.bind_pure (TwoParty.Lens.run _ _ _), run_oneMessageProtocolSpec_bind] at hresult
  change result ∈ support (pure ⟨⟨path, ⟨⟩⟩, ⟨⟩, ⟨⟩⟩ : ProbComp _) at hresult
  rw [mem_support_pure_iff] at hresult
  subst hresult
  have accepted : simulateQ table (verifyProof (m := OracleComp (InductiveMerkleTree.spec α))
      (enc.position q) (enc.encode q (I.answer d q)) (buildMerkleTreeWithHash (enc.leaves d)
        fun left right => table (left, right)).getRootValue path) = true := by
    rw [verifyProof, simulateQ_bind, simulateQ_getPutativeRoot, ← enc.leaves_get]
    change ((_ : α) == _) = true
    rw [beq_iff_eq]
    exact functional_completeness _ _ _
  change simulateQ table ((fun ok => if ok then some PUnit.unit else none) <$> verifyProof _ _ _ _)
    = _
  rw [simulateQ_map]
  exact congrArg (fun ok : Bool => if ok then some PUnit.unit else none) accepted

end Encoded

end FunctionalCommitment.Merkle
