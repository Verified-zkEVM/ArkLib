/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks, Quang Dao
-/

import ArkLib.Interactive.BCS.Merkle
import ArkLib.Interactive.BCS.Stability
import ArkLib.Interactive.Choreo.Notation
import ArkLib.Commitments.FunctionalCommitment.Merkle
import ToMathlib.Data.IndexedBinaryTree.Perfect
import VCVio.CryptoFoundations.MerkleTree.Inductive.QueryBound
import VCVio.CryptoFoundations.MerkleTree.Salted.Defs

/-!
# Merkle openings in the interactive BCS compiler

These tests adapt the tagged commitment schemes of #1866 to one-position checks. Each proof
carries a partial vector of paths. This lets the test submit missing and surplus proofs even
though the outer protocol fixes the number of opening messages. Because the symbolic hash
distinguishes all inputs, rejection depends on the path, index, root or salt under test.

## Main definitions

* `integrity` checks transcripts with honest, moved, missing and corrupted openings.
* `costs` counts the hash queries for the compiled verifier and for authentication alone.
* `wordScript` is a small oracle protocol in which the prover sends a word of four bits, and
  `wordData` commits to the word by a Merkle tree over 256 digests.

## Main statements

The salted adapter has a `CheckBound` of depth plus one because it hashes the leaf and
checks the path. ArkLib's built-in `plainScheme` uses raw leaves and satisfies `CheckBound`
at the tree depth. Both bounds include malformed proofs.

The last section applies `bcs_boundedSoundness_merkle` and `bcs_boundedKnowledgeSoundness_merkle`
to `wordScript`. The source protocol has error zero (`wordSoundness`, `wordKnowledge`), so the
whole error comes from the Merkle tree. For ten hash queries it is `143 / 256` (`wordError`).

## Implementation notes

We count the actual oracle calls of the compiled verifier and compare them with those of
the opening phase in isolation. The full surplus submission has valid paths for all its
claims. Only the replay test excludes it.

## References

* [Chiesa, A., and Yogev, E., *Building Cryptographic Proofs from Hash Functions*][ChiesaYogev2024],
  Construction 24.1.1.
* VCVio, `CryptoFoundations.MerkleTree.Salted.Defs`

Parts of this file were produced with Claude (Anthropic) and Codex (OpenAI).
-/

open OracleComp OracleSpec MerkleTreeHashing Interactive Interaction

namespace Interactive.BCS.MerkleTests

/-- Each digest records its hash input. No input hashes to `junk`. -/
inductive Digest where
  | leaf (tag : ℕ) (value salt : Bool)
  | node (tag : ℕ) (l r : Digest)
  | junk
  deriving DecidableEq

/-- Leaf and node queries share an oracle, with a separate tag for each oracle message. -/
abbrev Input := HashQuery ℕ ℕ (Bool × Bool) Digest

/-- The symbolic hash used for both committing and checking. -/
def hash : Input → Digest
  | .leaf tag (value, salt) => .leaf tag value salt
  | .node tag l r => .node tag l r

/-- Use the oracle message's tag for both leaf and internal hashes. -/
def encoding (tag : ℕ) : QueryEncoding Input Unit Unit (Bool × Bool) Digest where
  leaf _ p := .leaf tag p
  node _ c := .node tag c.1 c.2
  leaf_injective _ := fun _ _ h => (HashQuery.leaf.inj h).2
  node_injective _ := by
    rintro ⟨a, b⟩ ⟨c, d⟩ h
    obtain ⟨-, rfl, rfl⟩ := HashQuery.node.inj h
    rfl

/-- A proof can include paths at arbitrary positions. Verification requires exactly one. -/
abbrev Proof (d : ℕ) := SaltedMerkle.Pf Digest Bool d

/-- The word interface reads a bit at any leaf of the perfect binary tree. -/
abbrev word (d : ℕ) : OracleInterface (Fin (2 ^ d) → Bool) := OracleInterface.instFunction

/-- Use the salted scheme's commitment, opening and check with singleton answer domains. -/
abbrev scheme (tag d : ℕ) : Scheme (Input →ₒ Digest) (word d) :=
  let vc := SaltedMerkle.scheme (encoding tag) d
  ⟨FunctionalCommitment.oneMessage (PP := Unit) (Cm := Digest)
    (Aux := SaltedMerkle.Td Digest Bool d) (Proof := fun _ => Proof d) (pure ())
    (fun _ => vc.commit) (fun _ _ _ td i => pure (vc.opening {i} td))
    (fun _ root i b => vc.check root (PartialVec.restrict (fun _ => b) {i})), (),
    inferInstanceAs (DecidableEq (Fin (2 ^ d)))⟩

/-- Select either the first or the last result for each draw of private coins. -/
def runProver {α : Type} (last : Bool) (oa : OracleComp (unifSpec + (Input →ₒ Digest)) α) :
    α × List Input :=
  (simulateQ (⟨fun
    | .inl n => pure (if last then Fin.last n else (0 : Fin (n + 1)))
    | .inr x => do modify (x :: ·); pure (hash x)⟩ :
    QueryImpl (unifSpec + (Input →ₒ Digest)) (StateM (List Input))) oa).run []

/-- Record both acceptance and the actual number of hash queries. -/
def counted {α : Type} (oa : OracleComp (Input →ₒ Digest) (Option α)) : Bool × ℕ :=
  let r := (simulateQ (⟨fun x => do modify (· + 1); pure (hash x)⟩ :
    QueryImpl (Input →ₒ Digest) (StateM ℕ)) oa).run 0
  (r.1.isSome, r.2)

/-- Both positions 0 and 3 carry `true`, but their paths differ. -/
def bits : Fin 4 → Bool := ![true, false, false, true]

/-- Two depth-two commitments followed by a one-leaf commitment. -/
abbrev source : OracleProtocolSpec :=
  .oracle _ (word 2) (.oracle _ (word 2) (.oracle _ (word 0) .done))

/-- Vary the second tag to compare separate tags for the first two oracle messages with
a control in which they share a tag. -/
abbrev schemes (tag : ℕ) : Schemes (Input →ₒ Digest) source :=
  (scheme 1 2, scheme tag 2, scheme 3 0, PUnit.unit)

/-- Read the designated index in each large word and the unique bit in the final word.
Returning the answers even if they disagree lets a false claim pass replay. -/
def decision : OracleVerifier source (Fin 4) (Bool × Bool × Bool) .empty .empty where
  verify i v := match v with
    | ⟨(), ⟨(), ⟨(), ⟨⟩⟩⟩⟩ =>
      let E := (pathBundle .empty source ⟨(), ⟨(), ⟨(), ⟨⟩⟩⟩⟩).spec
      OptionT.mk do
        let a ← (liftM (E.query (.inr (.inl i))) : OracleComp E Bool)
        let b ← (liftM (E.query (.inr (.inr (.inl i)))) : OracleComp E Bool)
        let c ← (liftM (E.query (.inr (.inr (.inr (.inl (0 : Fin 1)))))) : OracleComp E Bool)
        return some (a, b, c)
  outputMap _ _ := OracleMap.toEmpty _

/-- The parts of an opening that can be corrupted independently of the claim list. -/
structure Record where
  /-- First root. -/
  first : Digest
  /-- Second root. -/
  second : Digest
  /-- One-leaf root. -/
  single : Digest
  /-- First proof. -/
  left : Proof 2
  /-- Second proof. -/
  right : Proof 2
  /-- One-leaf proof. -/
  leaf : Proof 0

/-- Commit to two identical words and a single set bit, then open their requested positions. -/
def honest (tag : ℕ) (i : Fin 4) : Record :=
  let a := (runProver false ((scheme 1 2).fc.commit () bits)).1
  let b := (runProver false ((scheme tag 2).fc.commit () bits)).1
  let c := (runProver false ((scheme 3 0).fc.commit () (fun _ => true))).1
  ⟨a.1, b.1, c.1, SaltedMerkle.opening 2 {i} a.2, SaltedMerkle.opening 2 {i} b.2,
    SaltedMerkle.opening 0 {0} c.2⟩

/-- Claims for the selected positions, with a configurable first answer. -/
abbrev claims (tag : ℕ) (i : Fin 4) (bit : Bool) :
    Claims (schemes tag) ⟨(), ⟨(), ⟨(), ⟨⟩⟩⟩⟩ :=
  (⟨[i], fun _ => bit⟩, ⟨[i], fun _ => bits i⟩, ⟨[(0 : Fin 1)], fun _ => true⟩, ())

/-- Run the full compiled verifier, with the public index and all three openings. -/
def check (tag : ℕ) (i : Fin 4) (bit : Bool) (r : Record) : Bool × ℕ :=
  counted ((verifier (schemes tag) decision).verify (i, ())
    ⟨r.first, ⟨r.second, ⟨r.single, ⟨claims tag i bit, ⟨r.left, ⟨r.right, ⟨r.leaf, ⟨⟩⟩⟩⟩⟩⟩⟩⟩).run

/-- Replace both child digests at every edge with an impossible digest. -/
def corrupt (p : Proof 2) : Proof 2 :=
  fun i => (p i).map fun pp => ⟨pp.salt, pp.path.map fun _ => (.junk, .junk)⟩

/-- Exercise honest and malformed proofs, position changes and root substitutions. -/
def integrity : List (Bool × ℕ) :=
  let r := honest 2 0
  let r' := honest 2 3
  [check 2 0 true r,
   check 2 0 true { r with left := corrupt r.left },
   check 2 0 true { r with right := corrupt r.right },
   check 2 0 true { r with first := r.second, second := r.first },
   check 2 0 true { r with single := .junk },
   check 2 0 false r,
   check 2 0 true { r with left := fun _ => none },
   check 2 0 true { r with left := fun j => (r.left j).or (r'.left j) },
   check 2 3 true r',
   check 2 3 true { r' with left := fun j => if j = 3 then r.left 0 else none }]

/-- Replay alone accepts the wrong first answer. -/
example : replay (schemes 2) decision (0, ()) ⟨(), ⟨(), ⟨(), ⟨⟩⟩⟩⟩ (claims 2 0 false) =
    some (false, true, true) := by decide

/-- info: [true, false, false, false, false, false, false, false, true, false] -/
#guard_msgs in
#eval integrity.map Prod.fst

/-- info: [7, 3, 6, 3, 7, 3, 0, 0, 7, 3] -/
#guard_msgs in
#eval integrity.map Prod.snd

/-- Copying the proof across distinct tags fails. With equal tags the copy is authentic. -/
def copy (tag : ℕ) : Bool :=
  let r := honest tag 0
  (check tag 0 true { r with right := r.left }).1

/-- info: [false, true] -/
#guard_msgs in
#eval [copy 2, copy 1]

/-- Read the tagged leaf inputs sent by the actual commitment algorithm. -/
def leafInputs (last : Bool) : List (ℕ × Bool × Bool) :=
  (runProver last ((scheme 7 1).fc.commit () ![true, false])).2.reverse.filterMap fun
    | .leaf tag pair => some (tag, pair)
    | .node .. => none

/-- info: [[(7, true, true), (7, false, true)], [(7, true, false), (7, false, false)]] -/
#guard_msgs in
#eval [leafInputs false, leafInputs true]

/-! ### A depth-four opening and the same batch without replay -/

/-- Read only the first entry of a sixteen-entry word. -/
abbrev deep : OracleProtocolSpec := .oracle _ (word 4) .done

/-- Use tag seven for the large tree. -/
abbrev large : Schemes (Input →ₒ Digest) deep := (scheme 7 4, PUnit.unit)

/-- Return the first bit. -/
def firstBit : OracleVerifier deep Unit Bool .empty .empty where
  verify _ v := match v with
    | ⟨(), ⟨⟩⟩ =>
      let E := (pathBundle .empty deep ⟨(), ⟨⟩⟩).spec
      OptionT.mk do
        let a ← (liftM (E.query (.inr (.inl (0 : Fin 16)))) : OracleComp E Bool)
        return some a
  outputMap _ _ := OracleMap.toEmpty _

/-- The honest opening state for a word whose first bit alone is set. -/
def largeCommit : Digest × SaltedMerkle.Td Digest Bool 4 :=
  (runProver false ((scheme 7 4).fc.commit () fun i => decide (i = 0))).1

/-- Answer and open the entire supplied list, even if the decision reads fewer bits. -/
abbrev largeClaims (qs : List (Fin 16)) : Claims large ⟨(), ⟨⟩⟩ :=
  (⟨qs, fun i => decide (qs[i] = 0)⟩, ())

/-- Optionally change the salt at the first position, preserving the proof domain. -/
def largeProofs (changeSalt : Bool) : (qs : List (Fin 16)) →
    Transcript (openings large ⟨(), ⟨⟩⟩ (largeClaims qs))
  | [] => ⟨⟩
  | q :: qs =>
    let p := SaltedMerkle.opening 4 {q} largeCommit.2
    let altered : Proof 4 := fun j => (p j).map fun pp => { pp with salt := !pp.salt }
    ⟨if changeSalt then altered else p, largeProofs false qs⟩

/-- Count calls with and without exact-domain replay on the same submission. -/
def costs (qs : List (Fin 16)) (changeSalt : Bool) : (Bool × ℕ) × (Bool × ℕ) :=
  let c := largeClaims qs
  let t := largeProofs changeSalt qs
  let cm := largeCommit.1
  (counted ((verifier large firstBit).verify ((), ()) ⟨cm, ⟨c, t⟩⟩).run,
   counted ((openVerifier large ⟨(), ⟨⟩⟩ c (cm, ())).verify ⟨⟩ t).run)

/-- info: [((true, 5), true, 5), ((false, 0), true, 80), ((false, 0), false, 5)] -/
#guard_msgs in
#eval [costs [0] false, costs (List.finRange 16) false, costs (List.finRange 16) true]

/-- The prefilled key suppresses the first leaf query. The second run reuses the entire path. -/
def cachedChecks : Bool × Bool × ℕ :=
  let c := largeClaims [0]
  let t := largeProofs false [0]
  let verify := ((verifier large firstBit).verify ((), ()) ⟨largeCommit.1, ⟨c, t⟩⟩).run
  let init := (∅ : (Input →ₒ Digest).QueryCache).cacheQuery
    (.leaf 7 (true, true)) (.leaf 7 true true)
  let run := (simulateQ (Input →ₒ Digest).cachingOracle (do
    let a ← verify
    let b ← verify
    pure (a.isSome, b.isSome))).run' init
  let r := (simulateQ (⟨fun x => do modify (· + 1); pure (hash x)⟩ :
    QueryImpl (Input →ₒ Digest) (StateM ℕ)) run).run 0
  (r.1.1, r.1.2, r.2)

/-- info: (true, true, 4) -/
#guard_msgs in
#eval cachedChecks

/-- Rechecking makes at most one call per log entry, including after a mismatch. -/
private theorem recheck_bound (log : (Input →ₒ Digest).QueryLog) :
    IsTotalQueryBound log.recheck log.length := by
  unfold QueryLog.recheck
  generalize true = acc
  induction log generalizing acc with
  | nil => exact isTotalQueryBound_pure _ _
  | cons pair rest ih =>
    rw [List.foldlM_cons, QueryLog.recheckStep, bind_assoc,
      isTotalQueryBound_query_bind_iff, List.length_cons]
    refine ⟨Nat.succ_pos _, fun u => ?_⟩
    rw [pure_bind, Nat.add_sub_cancel]
    exact ih _

/-- The salted adapter charges one leaf hash in addition to the path. -/
example (tag d : ℕ) : CheckBound ⟨_, word d, scheme tag d⟩ (d + 1) := by
  intro i pp root b tr
  let ans := PartialVec.restrict (fun _ => b) {i}
  rw [isQueryBoundP_true_iff]
  change IsTotalQueryBound ((fun ok => if ok then some PUnit.unit else none) <$>
    (SaltedMerkle.pairs (encoding tag) d root ans tr.1).elim (pure false) QueryLog.recheck) _
  rw [isTotalQueryBound_map_iff]
  cases h : SaltedMerkle.pairs (encoding tag) d root ans tr.1 with
  | none => exact isTotalQueryBound_pure _ _
  | some log =>
    refine (recheck_bound log).mono ?_
    simpa only [ans, PartialVec.dom_restrict, Finset.card_singleton, one_mul] using
      SaltedMerkle.length_pairs_le (encoding tag) root ans tr.1 log h

/-! ### ArkLib's unsalted Merkle commitment scheme -/

open BinaryTree FunctionalCommitment

/-- One internal node with two bit leaves. -/
abbrev shape : Skeleton := .internal .leaf .leaf

/-- The built-in Merkle commitment scheme for BCS. -/
abbrev plainScheme : Scheme (InductiveMerkleTree.spec Bool) (Merkle.leafInterface Bool shape) :=
  ⟨Merkle.functionalCommitment Bool shape, ⟨⟩, (SkeletonLeafIndex.perfectEquiv 1).symm.decidableEq⟩

/-- Checking a raw leaf costs at most one hash per level of the built-in tree. -/
example : CheckBound ⟨_, _, plainScheme⟩ shape.depth := by
  intro i pp root b tr
  rw [isQueryBoundP_true_iff]
  change IsTotalQueryBound ((fun ok => if ok then some PUnit.unit else none) <$>
    Merkle.check Bool shape pp root i b tr.1) _
  rw [isTotalQueryBound_map_iff]
  exact InductiveMerkleTree.verifyProof_isTotalQueryBound_skeleton_depth (α := Bool) i b root tr.1

/-- The built-in Merkle scheme is stable from every initial random-oracle cache. -/
example (cache : (InductiveMerkleTree.spec Bool).QueryCache) :
    Stable (.ofHandler (InductiveMerkleTree.spec Bool).randomOracle cache)
      ⟨_, _, plainScheme⟩ :=
  stable_randomOracle cache _

/-- Stability also applies when every hash query uses a fixed answer table. -/
example (table : QueryImpl (InductiveMerkleTree.spec Bool) Id) :
    Stable (.ofStateless (table.liftTarget ProbComp)) ⟨_, _, plainScheme⟩ :=
  stable_of_stateless _ _

/-- Open the left leaf with a sibling supplied by the test. -/
def plainCheck (root sibling : Bool) :
    OracleComp (InductiveMerkleTree.spec Bool) (Option PUnit) :=
  let idx : SkeletonLeafIndex shape := .ofLeft .ofLeaf
  let proof : List.Vector Bool idx.depth := ⟨[sibling], rfl⟩
  ((plainScheme.fc.sequentialBatch.verifier [idx]).verify
    (⟨⟩, root, fun _ => true) ⟨proof, ⟨⟩⟩).run

/-- Commit to two bits and compare the honest proof with a changed sibling under XOR. -/
def plainResults : Bool × Bool × Bool :=
  let H := InductiveMerkleTree.spec Bool
  let handler : QueryImpl H Id := ⟨fun p => xor p.1 p.2⟩
  let coins : QueryImpl (unifSpec + H) Id :=
    ⟨fun | .inl n => (0 : Fin (n + 1)) | .inr q => handler q⟩
  let data : LeafData Bool shape := .internal (.leaf true) (.leaf false)
  let idx : SkeletonLeafIndex shape := .ofLeft .ofLeaf
  let (root, aux) := simulateQ coins (plainScheme.fc.commit ⟨⟩ data)
  let proof := (simulateQ coins (plainScheme.fc.prover idx ⟨⟩ root true data aux)).1
  let sibling := (show List.Vector Bool 1 from proof).head
  (root, (simulateQ handler (plainCheck root sibling)).isSome,
    (simulateQ handler (plainCheck root (!sibling))).isSome)

/-- info: (true, true, false) -/
#guard_msgs in
#eval plainResults

/-- The cached answer fixes the first opening. Only one fresh sample is needed for the
other sibling, even when we check it twice with opposite claimed roots. -/
def cachedPlain : (Bool × Bool × Bool × Bool) × ℕ :=
  let H := InductiveMerkleTree.spec Bool
  let cache := (∅ : H.QueryCache).cacheQuery (true, false) false
  let checks := do
    let a ← plainCheck true false
    let b ← plainCheck false false
    let c ← plainCheck true true
    let d ← plainCheck false true
    pure (a.isSome, b.isSome, c.isSome, d.isSome)
  let experiment := (simulateQ H.randomOracle checks).run' cache
  (simulateQ (⟨fun n => do modify (· + 1); pure (0 : Fin (n + 1))⟩ :
    QueryImpl unifSpec (StateM ℕ)) experiment).run 0

/-- info: ((false, true, true, false), 1) -/
#guard_msgs in
#eval cachedPlain

/-! ### Security of a Merkle-compiled protocol -/

open Interactive.Choreo PFunctor FreeM Interaction.TwoParty.Lens MeasureTheory
open scoped Interactive.Choreo.ProtocolNotation ENNReal

/-- The prover sends its witness, a word of four bits, as an oracle. The verifier checks that the
statement is the first bit of the word, and outputs a bit at a random position. -/
abbrev wordScript : (p : OracleProtocolSpec) ×
    OracleScript (Option Bool) .empty Bool .empty p (Fin 4 → Bool) Unit :=
  ⟨_, protocol
    input x, witness word
    prover sends oracle w : Fin 4 → Bool := word, witness ()
    verifier sends challenge i : Fin 4
    verifier queries a := w (0 : Fin 4)
    verifier checks "first bit" : x = some a
    verifier queries b := w i
    output b⟩

/-- The protocol that the script describes. -/
abbrev wordSpec : OracleProtocolSpec := wordScript.1

/-- The verifier that the script describes. -/
abbrev wordVerifier : OracleVerifier wordSpec (Option Bool) Bool .empty .empty :=
  Choreo.oracleVerifier wordScript.2

/-- Store the word in a tree with four leaves. A bit `b` becomes the digest `b + 1`. -/
def wordData : MerkleData (Fin 256) wordSpec :=
  (⟨.perfect 2, .function (SkeletonLeafIndex.perfectEquiv 2) (fun b => if b then 2 else 1) (· == 2)
    (by decide), inferInstanceAs (DecidableEq (Fin 4))⟩, ⟨⟩)

/-- The verifier reads at most two positions of the word. -/
abbrev wordReads : OracleNode wordSpec → ℕ := fun _ => 2

instance wordSampleable (c : ChallengeNode oracleRoles wordSpec) :
    SampleableType (challengeSpec oracleRoles wordSpec c) := by
  rcases c with ⟨_ | ⟨_, _ | ⟨_, i⟩⟩, h⟩
  · contradiction
  · exact inferInstanceAs (SampleableType (Fin 4))
  · exact i.elim

instance (c : ChallengeNode plainRoles (BCS.protocol (merkleSchemes wordData))) :
    SampleableType (challengeSpec plainRoles (BCS.protocol (merkleSchemes wordData)) c) :=
  protocolSampleable _ wordSampleable (merkleOpeningSampleable wordData) c

/-- Reading the first position and position `i` makes at most two distinct reads. -/
theorem twoReads : ∀ i : Fin 4, (distinct (inferInstanceAs (DecidableEq (Fin 4)))
    ([.inl 0, .inl i] : List (Fin 4 ⊕ Empty))).length ≤ 2 := by decide

/-- The bound of two reads holds for every sequence of oracle answers. -/
theorem wordReadBound (fill : Fin 256) :
    ReadBound (merkleSchemes wordData) (merkleBudgets wordData fill wordReads) wordVerifier := by
  rintro x ⟨⟨⟩, i, ⟨⟩⟩ result log h
  let i : Fin 4 := i
  let path : Path wordSpec := ⟨(), ⟨(), ⟨⟩⟩⟩
  let reads := (pathBundle .empty wordSpec path).spec
  let read (j : Fin 4) : OracleComp reads Bool := liftM (reads.query (.inr (.inl j)))
  change (result, log) ∈ support (withQueryLog (do
    let a ← read 0
    if decide (x = some a) then do
      let b ← read i
      pure (some b)
    else pure none)) at h
  simp only [read, withQueryLog_bind, withQueryLog_query, mem_support_bind_iff] at h
  obtain ⟨_, ⟨a, _, hfirst⟩, h⟩ := h
  rw [mem_support_pure_iff] at hfirst
  subst hfirst
  split_ifs at h
  · rw [_root_.support_map] at h
    obtain ⟨_, hrest, hlog⟩ := h
    simp only [withQueryLog_bind, withQueryLog_query, withQueryLog_pure,
      LawfulApplicative.map_pure, mem_support_bind_iff, mem_support_pure_iff] at hrest
    obtain ⟨_, ⟨b, _, rfl⟩, rfl⟩ := hrest
    obtain rfl := congrArg Prod.snd hlog
    exact ⟨twoReads i, trivial⟩
  · rw [withQueryLog_pure, LawfulApplicative.map_pure, mem_support_pure_iff] at h
    obtain rfl := congrArg Prod.snd h
    exact ⟨(by decide : 1 ≤ 2), trivial⟩

/-- No word has the first bit `none`, so the statement `none` is false. -/
def wordLanguage : Set (Option Bool × OracleBundle.empty.Data) := {x | x.1.isSome}

/-- A witness is a word whose first bit is the statement. -/
def wordRelation : Set ((Option Bool × OracleBundle.empty.Data) × (Fin 4 → Bool)) :=
  {z | z.1.1 = some (z.2 0)}

/-- The source verifier accepts exactly when the statement is the first bit of the word. -/
theorem wordVerifier_eq (x : Option Bool) (tr : OracleTranscript wordSpec) :
    wordVerifier.verifyWith x (toView wordSpec tr) ((), viewMessages wordSpec tr) =
      if x = some (tr.1 0) then some (tr.1 tr.2.1) else none := by
  rw [(Choreo.oracleVerifier_verifyWith_eq wordScript.2 x () tr).1]
  change (if (decide (x = some (tr.1 0)) && true) = true then some (tr.1 tr.2.1) else none) = _
  simp

/-- The source verifier never accepts a false statement. -/
theorem wordSoundness : wordVerifier.nonAdaptiveSoundness wordLanguage
    {y | y.1 ∈ (Set.univ : Set Bool)} 0 := by
  refine (wordVerifier.nonAdaptiveSoundness_iff (.fresh _) _ _ _).mpr ?_
  rintro O' ⟨_ | b, u⟩ hx prover
  · let : MeasurableSpace (Outcome oracleRoles wordSpec O'
      (Bool × OracleBundle.empty.Data)) := ⊤
    refine le_of_eq (evalDist.apply_eq_zero_of_disjoint_support _
      MeasurableSpace.measurableSet_top ?_)
    rintro z hz ⟨y, hy, _⟩
    have h := StatefulOracle.support_experiment_subset _ _ hz
    rw [OracleVerifier.run_eq, mem_support_bind_iff] at h
    obtain ⟨⟨tr, out, _⟩, _, h⟩ := h
    rw [mem_support_pure_iff] at h
    subst z
    have reject := wordVerifier_eq none tr
    dsimp only at hy
    obtain ⟨_, accepted, _⟩ := Option.map_eq_some_iff.mp hy
    exact absurd (reject.symm.trans accepted) (by simp)
  · exact (hx rfl).elim

/-- The source extractor returns the word in the transcript. -/
def wordExtractor : Extractor.OracleStraightLine wordSpec
    (Option Bool × OracleBundle.empty.Data) (Fin 4 → Bool) Unit :=
  fun _ tr _ => pure tr.1

/-- Acceptance forces the first bit of the word to be the statement. -/
theorem wordKnowledge {O : Transcript (BCS.protocol (merkleSchemes wordData)) → Type}
    (D : Option Bool × OracleBundle.empty.Data →
      Extractor.OutputDecoder (roles := plainRoles) (ProverOut := O) Bool Unit) :
    wordVerifier.nonAdaptiveKnowledgeSoundnessWithExtractor wordRelation
      {z | (z.1.1, z.2) ∈ (Set.univ : Set (Bool × Unit))} (sourceDecoder wordSpec D)
      wordExtractor 0 := by
  unfold OracleVerifier.nonAdaptiveKnowledgeSoundnessWithExtractor
    OracleVerifier.nonAdaptiveKnowledgeSoundnessWithExtractorUsing
  rw [OracleVerifier.nonAdaptiveKnowledgeSoundnessWithExtractor_iff]
  simp only [OracleVerifier.nonAdaptiveStraightLine, OracleVerifier.nonAdaptiveModel,
    AdversaryModel.knowledgeSoundnessWithExtractor_ofFamily_iff]
  intro x prover
  refine ⟨wordVerifier.nonAdaptiveStraightLine_marginal (Fin 4 → Bool) (.fresh _) _
    wordExtractor x prover, le_rfl, ?_⟩
  let : MeasurableSpace (Outcome oracleRoles wordSpec
    (fun _ => BCS.Record (Option Bool × OracleBundle.empty.Data) _ O)
    (Bool × OracleBundle.empty.Data) × Option (Fin 4 → Bool)) := ⊤
  refine le_of_eq (evalDist.apply_eq_zero_of_disjoint_support _
    MeasurableSpace.measurableSet_top ?_)
  rintro z hz ⟨⟨y, hy, claimed, hclaimed, _⟩, hbad⟩
  have h := StatefulOracle.support_experiment_subset _ _ hz
  rw [OracleVerifier.extractionGame, mem_support_bind_iff] at h
  obtain ⟨⟨tr, out, dec⟩, hrun, h⟩ := h
  rw [_root_.support_map] at h
  obtain ⟨w, hw, rfl⟩ := h
  change dec = some y at hy
  subst dec
  change (sourceDecoder wordSpec D).witness ⟨tr, out, some y⟩ y rfl = some claimed at hclaimed
  change w ∈ support (((sourceDecoder wordSpec D).witness ⟨tr, out, some y⟩ y rfl).elim
    (pure none) fun _ => pure (some tr.1) :
      OracleComp (unifSpec + challengeSpec oracleRoles wordSpec) (Option (Fin 4 → Bool))) at hw
  rw [hclaimed, Option.elim_some, mem_support_pure_iff] at hw
  subst w
  apply hbad tr.1 rfl
  rw [OracleVerifier.run_eq, mem_support_bind_iff] at hrun
  obtain ⟨⟨t, o, _⟩, _, h⟩ := hrun
  rw [mem_support_pure_iff] at h
  have ht := congrArg Sigma.fst h
  change tr = t at ht
  subst t
  have accepted := congrArg (fun z => z.2.2) h
  obtain ⟨_, accepted, _⟩ := Option.map_eq_some_iff.mp accepted.symm
  have accepted := (wordVerifier_eq x.1 tr).symm.trans accepted
  by_contra wrong
  rw [ite_eq_right (show ¬ x.1 = some (tr.1 0) from wrong)] at accepted
  contradiction

/-- One word, two reads of depth two and ten hash queries give the error
`(45 + min 7 21 * (10 + 4)) / 256`. -/
theorem wordError : merkleExtractionError wordData wordReads 10 = 143 / 256 := by
  have single (f : OracleNode wordSpec → ℝ≥0∞) : ∑' i, f i = f (.inl ()) :=
    tsum_eq_single _ (by rintro (⟨⟩ | i) h; exacts [(h rfl).elim, i.elim])
  rw [merkleExtractionError, single]
  change Merkle.onlineExtractionError (Fin 256) 4 10 (2 * 2) 1 = _
  simp [Merkle.onlineExtractionError, Nat.choose]

/-- An adaptive prover with ten hash queries proves a false statement with probability at most
`143 / 256`. -/
example : (verifier (merkleSchemes wordData) wordVerifier).boundedSoundness (merkleWorld (Fin 256))
    (fun _ => True) wordLanguage Set.univ 10 (143 / 256) := by
  simpa only [zero_add, wordError] using bcs_boundedSoundness_merkle wordVerifier 0 10 wordData
    wordReads (fill := 0) wordLanguage Set.univ wordSoundness (wordReadBound 0)

/-- Against a prover with ten hash queries, the verifier accepts, `D` decodes an output witness and
the compiled extractor still misses a word with the right first bit with probability at most
`143 / 256`. -/
example {O : Transcript (BCS.protocol (merkleSchemes wordData)) → Type}
    (D : Option Bool × OracleBundle.empty.Data →
      Extractor.OutputDecoder (roles := plainRoles) (ProverOut := O) Bool Unit) :
    (verifier (merkleSchemes wordData) wordVerifier).boundedKnowledgeSoundnessWithExtractor
      (merkleWorld (Fin 256)) (fun _ => True) wordRelation Set.univ 10 D
      (bcsExtractor _ (merkleExtractors 0 wordData) wordExtractor) (143 / 256) := by
  simpa only [zero_add, wordError] using bcs_boundedKnowledgeSoundness_merkle wordVerifier 0 10
    wordData wordReads 0 wordRelation Set.univ wordExtractor D (wordKnowledge D) (wordReadBound 0)

/-- The commitment extractor of the compiler runs. An empty hash log determines no leaf. -/
def emptyLogWord (fill : Fin 256) : List Bool :=
  List.ofFn ((merkleExtractors fill wordData (.inl ())).extract ⟨⟩ (7 : Fin 256) [])

/-- info: [[false, false, false, false], [true, true, true, true]] -/
#guard_msgs in
#eval [emptyLogWord 1, emptyLogWord 2]

/-! Both theorems depend only on the standard axioms. -/

/--
info: 'Interactive.BCS.bcs_boundedSoundness_merkle' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms bcs_boundedSoundness_merkle

/--
info: 'Interactive.BCS.bcs_boundedKnowledgeSoundness_merkle' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms bcs_boundedKnowledgeSoundness_merkle

end Interactive.BCS.MerkleTests
