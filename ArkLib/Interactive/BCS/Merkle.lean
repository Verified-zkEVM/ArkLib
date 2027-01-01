/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks, Quang Dao
-/
module

public import ArkLib.Commitments.FunctionalCommitment.MerkleExtraction
public import ArkLib.Interactive.BCS.BatchCorrectness
public import ArkLib.Interactive.BCS.KnowledgeSoundness
public import ArkLib.Interactive.BCS.Soundness
public import ArkLib.Interactive.BCS.Stability
public import VCVio.CryptoFoundations.MerkleTree.Inductive.QueryBound

/-!
# Merkle commitments in interactive BCS

The BCS compiler turns an interactive oracle proof into an interactive argument: the prover commits
to each oracle message and opens the positions that the verifier reads. This file uses a Merkle tree
for every oracle message and bounds the security loss in the random oracle model. All trees use one
hash oracle. Each message has its own tree shape and its own encoding in the leaves. The
oracle interface of the message must have such an encoding (`LeafEncoding`).

Suppose that the source protocol has soundness error `ε`, that the verifier reads at most `rᵢ`
distinct positions of oracle message `i` for all oracle answers, and that the tree of message `i`
has depth `dᵢ` and `ℓᵢ` leaves. Against a prover with `t` hash queries the compiled protocol has
soundness error at most

`ε + ∑ i, (t.choose 2 + min (2 * ℓᵢ - 1) (2 * t + 1) * (t + rᵢ * dᵢ)) / |α|`.

The same bound holds for knowledge soundness. The extractor rebuilds the oracle messages from the
prover's hash log, with a default value for each missing leaf, and runs the source extractor on
them.

## Main definitions

* `MerkleParams` and `MerkleData` choose a tree for each oracle message.
* `merkleSchemes` places a Merkle commitment at every oracle node.
* `merkleExtractors` and `merkleBudgets` give the extractors and the verification costs.
* `merkleExtractionError` is the sum of the extraction errors over all oracle nodes.

## Main statements

* `merkle_onlineExtractable`: the Merkle commitments meet the hypothesis `OnlineExtractable` of the
  compiler's security theorems.
* `bcs_boundedSoundness_merkle`: soundness of the compiled protocol.
* `bcs_boundedKnowledgeSoundness_merkle`: knowledge soundness of the compiled protocol.
* `merkleSchemes_perfectlyCorrect`: every honest opening verifies, so the compiler also preserves
  completeness (`compile_completeness_of_perfectlyCorrect`).

## Implementation notes

`MerkleParams` and the recursive `MerkleData` follow the Merkle instantiation in ArkLib#1866. That
version salts the leaves, hashes them with a separate query and tags each hash input with the index
of its oracle message. Here the leaves are digests, one leaf holds one symbol, and there are no
salts or tags, because the bound of VCVio#1670 covers trees whose leaves are digests. The security
theorems do not need tags: each node has its own extraction game, and that game counts the
hash queries of the whole run.

The sum runs over all oracle nodes of the protocol tree, as in `ExtractionGames.ofNodes`. Nodes on
different branches of a public message count separately.

## References

* [Ben-Sasson, E., Chiesa, A., and Spooner, N., *Interactive Oracle Proofs*][BCS16]
* [Chiesa, A., and Yogev, E., *Building Cryptographic Proofs from Hash Functions*][ChiesaYogev2024],
  Theorem 24.3.1 and Lemma 24.3.2.
* VCVio, `VCVio.CryptoFoundations.MerkleTree.MultiExtractability.MoveBound` (VCVio#1670)

Parts of this file were produced with Claude (Anthropic) and Codex (OpenAI).
-/

@[expose] public section

namespace Interactive.BCS

open BinaryTree Interaction PFunctor FreeM Interaction.TwoParty.Lens OracleComp OracleSpec
open FunctionalCommitment FunctionalCommitment.Merkle
open scoped ENNReal

variable {α : Type} {p : OracleProtocolSpec}

/-- The Merkle tree for one oracle message: its shape, how the message is stored in the leaves,
and the equality test on queries that the compiler uses to remove repeated reads. -/
structure MerkleParams {X : Type} (I : OracleInterface X) (α : Type) where
  /-- The shape of the tree. -/
  shape : Skeleton
  /-- How the leaves store the message. -/
  encoding : LeafEncoding I α shape
  /-- Equality test on the queries to the message. -/
  eqQuery : DecidableEq I.Query

/-- Merkle parameters for every oracle message of a protocol, on all branches. The parameters may
depend on the public messages sent before. -/
@[implicit_reducible]
def MerkleData (α : Type) : OracleProtocolSpec → Type
  | .pure _ => Unit
  | .liftBind (.message X) next => (x : X) → MerkleData α (next x)
  | .liftBind (.challenge _) next => MerkleData α (next ())
  | .liftBind (.oracle _ I) next => MerkleParams I α × MerkleData α (next ())

/-- The tree shape at an oracle node. -/
def MerkleData.shape : {p : OracleProtocolSpec} → MerkleData α p → OracleNode p → Skeleton
  | .pure _, _, i => nomatch i
  | .liftBind (.message _) next, m, ⟨x, i⟩ => shape (p := next x) (m x) i
  | .liftBind (.challenge _) next, m, i => shape (p := next ()) m i
  | .liftBind (.oracle _ _) _, m, .inl _ => m.1.shape
  | .liftBind (.oracle _ _) next, m, .inr i => shape (p := next ()) m.2 i

variable [DecidableEq α]

/-- The Merkle commitment with the given parameters as a scheme of the compiler. -/
def merkleScheme {X : Type} {I : OracleInterface X} (m : MerkleParams I α) :
    Scheme (InductiveMerkleTree.spec α) I :=
  ⟨encodedCommitment m.encoding, ⟨⟩, m.eqQuery⟩

/-- Commit to every oracle message by a Merkle tree. All trees use the same hash oracle. -/
def merkleSchemes : {p : OracleProtocolSpec} → MerkleData α p →
    Schemes (InductiveMerkleTree.spec α) p
  | .pure _, _ => ⟨⟩
  | .liftBind (.message _) next, m => fun x => merkleSchemes (p := next x) (m x)
  | .liftBind (.challenge _) next, m => merkleSchemes (p := next ()) m
  | .liftBind (.oracle _ _) next, m => (merkleScheme m.1, merkleSchemes (p := next ()) m.2)

/-- At every oracle node, rebuild the leaves from the hash log and decode them. A leaf that the
log does not determine gets the value `fill`. -/
def merkleExtractors (fill : α) : {p : OracleProtocolSpec} → (m : MerkleData α p) →
    Extractors (merkleSchemes m)
  | .pure _, _, i => nomatch i
  | .liftBind (.message _) next, m, ⟨x, i⟩ => merkleExtractors fill (p := next x) (m x) i
  | .liftBind (.challenge _) next, m, i => merkleExtractors fill (p := next ()) m i
  | .liftBind (.oracle _ _) _, m, .inl _ => onlineExtractor m.1.encoding fill
  | .liftBind (.oracle _ _) next, m, .inr i => merkleExtractors fill (p := next ()) m.2 i

/-- The budgets of the Merkle compiler. The caller bounds the distinct reads `reads i` of each
oracle message, and checking one read costs at most the depth of its tree. -/
def merkleBudgets (m : MerkleData α p) (fill : α) (reads : OracleNode p → ℕ) :
    Budgets (merkleSchemes m) :=
  fun i => ⟨merkleExtractors fill m i, reads i, (m.shape i).depth⟩

/-- The sum over all oracle nodes of the online extraction error for one commitment, when the
prover makes `t` hash queries. The verifier hashes at most `reads i * (m.shape i).depth` times at
node `i`. -/
noncomputable def merkleExtractionError (m : MerkleData α p) (reads : OracleNode p → ℕ) (t : ℕ) :
    ℝ≥0∞ :=
  ∑' i, onlineExtractionError α (m.shape i).leafCount t (reads i * (m.shape i).depth) 1

/-- One extraction game per oracle node, with the online extraction error of its tree. -/
noncomputable def merkleExtractionGames [DecidableEq (OracleNode p)] (m : MerkleData α p)
    (fill : α) (reads : OracleNode p → ℕ) :
    ExtractionGames (merkleSchemes m) (merkleBudgets m fill reads) :=
  .ofNodes _ _ fun i => onlineExtractionError α (m.shape i).leafCount

/-- The extraction games add up to `merkleExtractionError`. -/
theorem error_merkleExtractionGames [DecidableEq (OracleNode p)] (m : MerkleData α p)
    (fill : α) (reads : OracleNode p → ℕ) (t : ℕ) :
    (merkleExtractionGames m fill reads).error t = merkleExtractionError m reads t := rfl

/-- The challenge samplers for the opening phase. There are no challenges, since an opening is a
single message from the prover. `protocolSampleable` uses this to build the samplers of the compiled
protocol. -/
@[instance_reducible]
def merkleOpeningSampleable : {p : OracleProtocolSpec} → (m : MerkleData α p) →
    OpeningSampleable (merkleSchemes m)
  | .pure _, _, i => nomatch i
  | .liftBind (.message _) next, m, ⟨x, i⟩ => merkleOpeningSampleable (p := next x) (m x) i
  | .liftBind (.challenge _) next, m, i => merkleOpeningSampleable (p := next ()) m i
  | .liftBind (.oracle _ _) _, _, .inl _ => fun _ => by
    rintro ⟨_ | ⟨_, i⟩, h⟩
    · contradiction
    · exact i.elim
  | .liftBind (.oracle _ _) next, m, .inr i => merkleOpeningSampleable (p := next ()) m.2 i

/-- Checking one read costs at most one hash query per level of the tree. -/
theorem merkleScheme_checkBound {X : Type} {I : OracleInterface X} (m : MerkleParams I α) :
    CheckBound ⟨X, I, merkleScheme m⟩ m.shape.depth := by
  intro q _ root r tr
  rw [isQueryBoundP_true_iff]
  change IsTotalQueryBound (ι := α × α) ((fun ok => if ok then some PUnit.unit else none) <$>
    encodedCheck m.encoding ⟨⟩ root q r tr.1) _
  rw [isTotalQueryBound_map_iff]
  exact InductiveMerkleTree.verifyProof_isTotalQueryBound_skeleton_depth (α := α) _ _ root tr.1

/-- The Merkle commitments are perfectly correct: under every fixed hash table, every honest single
opening is accepted. -/
theorem merkleSchemes_perfectlyCorrect (m : MerkleData α p) :
    PerfectlyCorrect (merkleSchemes m) := by
  induction p with
  | pure => trivial
  | liftBind a next ih =>
    cases a with
    | message X => exact fun x => ih x (m x)
    | challenge X => exact ih () m
    | oracle X I =>
      exact ⟨⟨rfl, merkleOpeningSampleable (p := .oracle X I (next ())) m (.inl ()),
        encodedCommitment_fixedOracleCorrectness m.1.encoding _⟩, ih () m.2⟩

variable [SampleableType α]

/-- The random-oracle world: one lazy random oracle that starts empty. -/
abbrev merkleWorld (α : Type) [DecidableEq α] [SampleableType α] :
    StatefulOracle unifSpec (InductiveMerkleTree.spec α) :=
  .ofHandler (InductiveMerkleTree.spec α).randomOracle ∅

/-- The commitment at each oracle node has deterministic setup, bounded checks and online
extractable batch openings. -/
private theorem merkle_batch_extractable (m : MerkleData α p) (fill : α) (i : OracleNode p) :
    (oracleScheme (merkleSchemes m) i).scheme.fc.setup =
      pure (oracleScheme (merkleSchemes m) i).scheme.pp ∧
    CheckBound (oracleScheme (merkleSchemes m) i) (m.shape i).depth ∧
    ∀ chal, (oracleScheme (merkleSchemes m) i).scheme.fc.sequentialBatch.OnlineExtractability
      (merkleWorld α).init (merkleWorld α).impl chal (merkleExtractors fill m i)
      (onlineExtractionError α (m.shape i).leafCount) := by
  induction p with
  | pure => exact i.elim
  | liftBind a next ih =>
    cases a with
    | message X => exact ih i.1 (m i.1) i.2
    | challenge X => exact ih () m i
    | oracle X I =>
      cases i with
      | inl i => exact ⟨rfl, merkleScheme_checkBound m.1, onlineExtractability m.1.encoding fill⟩
      | inr i => exact ih () m.2 i

/-- The Merkle commitments satisfy the extraction hypothesis of the BCS security theorems in the
random-oracle world. Setup is deterministic, earlier hash queries do not change the acceptance
probability of a check, a check costs at most the depth of its tree, and batch openings are online
extractable with the error of `onlineExtractionError`. -/
theorem merkle_onlineExtractable [DecidableEq (OracleNode p)] (m : MerkleData α p) (fill : α)
    (reads : OracleNode p → ℕ) :
    OnlineExtractable (merkleSchemes m) (merkleBudgets m fill reads) (merkleWorld α)
      (merkleExtractionGames m fill reads) := by
  intro i
  obtain ⟨setup, cost, extract⟩ := merkle_batch_extractable m fill i
  exact ⟨setup, stable_randomOracle ∅ _, cost,
    batchSampleable _ (merkleOpeningSampleable m i), extract _⟩

variable {S T W U : Type} {B : OracleBundle} (V : OracleVerifier p S T B .empty)
  (ε : ℝ≥0∞) (t : ℕ) [∀ c, SampleableType (challengeSpec oracleRoles p c)]
  (m : MerkleData α p) (reads : OracleNode p → ℕ)
  [∀ c, SampleableType (challengeSpec plainRoles (protocol (merkleSchemes m)) c)]

/-- **Soundness of the Merkle-compiled protocol.** Suppose that the source verifier has soundness
error at most `ε` for the input language `L` and the output language `K`. Suppose also that every
supported decision log, including one with inconsistent replies, reads at most `reads i` distinct
positions of each oracle message `i`. Then any adaptive prover that makes at most `t` hash queries
chooses an input outside `L` and obtains an accepted output in `K` with probability at most
`ε + merkleExtractionError m reads t`. The value `fill` only occurs in the extractors, and the
conclusion does not depend on it. -/
theorem bcs_boundedSoundness_merkle {fill : α} (L : Set (S × B.Data)) (K : Set T)
    (source : V.nonAdaptiveSoundness L {y | y.1 ∈ K} ε)
    (readBound : ReadBound (merkleSchemes m) (merkleBudgets m fill reads) V) :
    (verifier (merkleSchemes m) V).boundedSoundness (merkleWorld α) (fun _ => True) L K t
      (ε + merkleExtractionError m reads t) := by
  classical
  exact bcs_boundedSoundness (merkleWorld α) V L K ε t (merkleSchemes m)
    (merkleBudgets m fill reads) (merkleExtractionGames m fill reads) source
    readBound (merkle_onlineExtractable m fill reads)

/-- **Knowledge soundness of the Merkle-compiled protocol.** The decoder `D` reads the claimed
output and the output witness off a run of the compiled protocol. Suppose that the source extractor
`E` has knowledge error at most `ε` for the adapted decoder `sourceDecoder p D`. Suppose also that
every supported decision log, including one with inconsistent replies, reads at most `reads i`
distinct positions of each oracle message `i`. The compiled extractor rebuilds the oracle messages
from the prover's hash log, with `fill` for each missing leaf, and runs `E` on them. For any
adaptive prover that makes at most `t` hash queries, the probability of a valid decoded output in
`K` without an extracted witness in `R` is at most `ε + merkleExtractionError m reads t`. -/
theorem bcs_boundedKnowledgeSoundness_merkle (fill : α)
    (R : Set ((S × B.Data) × W)) (K : Set (T × U))
    (E : Extractor.OracleStraightLine p (S × B.Data) W U)
    {O : Transcript (protocol (merkleSchemes m)) → Type}
    (D : S × B.Data → Extractor.OutputDecoder (roles := plainRoles) (ProverOut := O) T U)
    (source : V.nonAdaptiveKnowledgeSoundnessWithExtractor R {z | (z.1.1, z.2) ∈ K}
      (sourceDecoder p D) E ε)
    (readBound : ReadBound (merkleSchemes m) (merkleBudgets m fill reads) V) :
    (verifier (merkleSchemes m) V).boundedKnowledgeSoundnessWithExtractor (merkleWorld α)
      (fun _ => True) R K t D (bcsExtractor _ (merkleExtractors fill m) E)
      (ε + merkleExtractionError m reads t) := by
  classical
  exact bcs_boundedKnowledgeSoundness (merkleWorld α) V R K ε t E (merkleSchemes m)
    (merkleBudgets m fill reads) (merkleExtractionGames m fill reads) D source readBound
    (merkle_onlineExtractable m fill reads)

end Interactive.BCS
