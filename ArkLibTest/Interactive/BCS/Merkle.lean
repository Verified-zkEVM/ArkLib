/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

import ArkLib.Interactive.BCS.Completeness
import ArkLib.Interactive.BCS.Merkle

/-!
# Acceptance tests for the Merkle-backed interactive BCS transform

The tests compile a two-round oracle proof with Merkle slots and run the compiled prover and
verifier. The tests use kernel reduction and execute the compiled code.

The source protocol sends a word `w₁ : Fin 4 → Bool`, then receives a challenge `c : Fin 4`, then
sends a word `w₂ : Fin 2 → Fin 3`, a one-entry word `w₃ : Fin 1 → Bool` and a word
`w₄ : Fin 2 → Bool`. The slots have different lengths and alphabets, and the third is a one-leaf
tree. The decision reads `w₁[c]`, then `w₂` at a position chosen from that answer, then `w₁[c]`
again, then `w₃[0]`. It never reads `w₄`.

The hash function maps each hash input to a symbolic digest with the same structure. It is
injective, so two inputs collide only when they are equal. The prover's coins are all `0`.

## Checks

* The honest run is accepted at every challenge. It opens one position in each of the first
  three slots and none in the fourth.
* The verifier rejects a missing answer with its proof, a missing proof, a wrong value and an
  altered path. It rejects an opening moved to another index, with a wrong and with a right value,
  and an opening read at another index. It rejects a missing answer in the second slot, a wrong
  value and a wrong root in the one-leaf slot, and swapped roots. It rejects valid surplus
  openings without a hash query.
* Replay distinguishes a mismatched input bit from a missing opening.
* In a second protocol, two slots of equal length and alphabet hold equal data. Copying the batch
  of the first slot into the second is rejected when the slots have different tags. With a shared
  tag the roots are equal and the copy is the honest batch, so it is accepted.

Parts of this file were produced with Claude (Anthropic) and Codex (OpenAI).
-/

open OracleComp OracleSpec MerkleTreeHashing Interactive Interaction

namespace Interactive.BCS.MerkleTests

/-- Symbolic digests: the hash of a leaf `v` of slot `tag` is `leaf tag v`, and the hash of two
children is `node tag l r`. `junk` is not a hash. -/
inductive D where
  | leaf (tag v : ℕ)
  | node (tag : ℕ) (l r : D)
  | junk
  deriving DecidableEq

/-- The hash inputs: slot tags and leaf codes in `ℕ`, digests in `D`. -/
abbrev Input := HashQuery ℕ ℕ ℕ D

/-- The hash function. It is injective. -/
def hash : Input → D
  | .leaf tag v => .leaf tag v
  | .node tag l r => .node tag l r

/-- Run a prover step with zero coins and the hash function `hash`. -/
def run {α : Type} (oa : OracleComp (unifSpec + (Input →ₒ D)) α) : α :=
  (simulateQ (r := Id) (⟨fun
    | .inl n => (⟨0, Nat.zero_lt_succ n⟩ : Fin (n + 1))
    | .inr x => hash x⟩ : QueryImpl (unifSpec + (Input →ₒ D)) Id) oa : Id α)

/-- Run a verifier with the hash function `hash`. -/
def runH {α : Type} (oa : OracleComp (Input →ₒ D) α) : α :=
  (simulateQ (r := Id) (⟨hash⟩ : QueryImpl (Input →ₒ D) Id) oa : Id α)

/-! ### The two-round protocol -/

/-- The source schedule: a word of length 4 over `Bool`, a challenge in `Fin 4`, then words of
lengths 2, 1 and 2 over `Fin 3`, `Bool` and `Bool`. -/
abbrev S : Schedule :=
  .oracle (2 ^ 2) Bool (.challenge (Fin 4)
    (.oracle (2 ^ 1) (Fin 3) (.oracle (2 ^ 0) Bool (.oracle (2 ^ 1) Bool .done))))

/-- Discard the unique salt when encoding symbols for the deterministic examples. -/
def unitCode {A : Type} (f : A → ℕ) (hf : Function.Injective f) : A × Unit ↪ ℕ :=
  ⟨fun p => f p.1, fun _ _ h => Prod.ext (hf h) (Subsingleton.elim _ _)⟩

/-- A schedule with genuine random leaf salts also discharges the commitment premise. -/
example : Schemes.PerfectlyComplete (.oracle 2 Bool .done)
    (Schemes.merkle Bool (.oracle 2 Bool .done)
      (L := Bool × Bool) (Salt := Bool) (⟨1, rfl, Function.Embedding.refl _⟩, ()) 0) :=
  Schemes.perfectlyComplete_merkle Bool (.oracle 2 Bool .done)
    (L := Bool × Bool) (Salt := Bool) (⟨1, rfl, Function.Embedding.refl _⟩, ()) 0

/-- Depths and leaf encodings for the four slots. -/
def slotData : S.MerkleData ℕ Unit :=
  (⟨2, rfl, unitCode Bool.toNat (by decide)⟩, ⟨1, rfl, unitCode Fin.val Fin.val_injective⟩,
    ⟨0, rfl, unitCode Bool.toNat (by decide)⟩, ⟨1, rfl, unitCode Bool.toNat (by decide)⟩, ())

/-- The challenge between the first and second commitments does not consume a tag. -/
abbrev merkleSchemes (Y : Type) [DecidableEq Y] : Schemes (HashQuery ℕ ℕ ℕ Y) Y S :=
  Schemes.merkle Y S slotData 1

example (Y : Type) [DecidableEq Y] : merkleSchemes Y =
    (merkleSlot 1 2 (unitCode Bool.toNat (by decide)),
      merkleSlot 2 1 (unitCode Fin.val Fin.val_injective),
      merkleSlot 3 0 (unitCode Bool.toNat (by decide)),
      merkleSlot 4 1 (unitCode Bool.toNat (by decide)), PUnit.unit) :=
  rfl

/-- The Merkle slots over the symbolic digests. -/
abbrev BS : Schemes Input D S := merkleSchemes D

/-- The adaptive decision with a repeated read: `w₁[c]`, then `w₂[w₁[c]]`, then `w₁[c]` again,
then `w₃[0]`. It accepts when the two reads of `w₁[c]` agree, `w₂` has the expected entry and
`w₃[0]` holds. -/
def decision (v : ViewTranscript S.toOracle) :
    OptionT (OracleComp (pathBundle .empty S.toOracle v.path).spec) Unit :=
  match v with
  | ⟨(), ⟨c, ⟨(), ⟨(), ⟨(), ⟨⟩⟩⟩⟩⟩⟩ =>
    let E := (pathBundle .empty S.toOracle ⟨(), ⟨(), ⟨(), ⟨(), ⟨(), ⟨⟩⟩⟩⟩⟩⟩).spec
    OptionT.mk do
      let b ← (liftM (E.query (.inr (.inl c))) : OracleComp E Bool)
      let y ← (liftM (E.query (.inr (.inr (.inl (show Fin (2 ^ 1) from if b then 1 else 0))))) :
        OracleComp E (Fin 3))
      let b' ← (liftM (E.query (.inr (.inl c))) : OracleComp E Bool)
      let z ← (liftM (E.query (.inr (.inr (.inr (.inl (show Fin (2 ^ 0) from 0)))))) :
        OracleComp E Bool)
      pure (if b == b' && y == (if b then 2 else 1) && z then some () else none)

/-- The source oracle proof. The honest prover sends `w₁ = [1, 0, 0, 1]`, `w₂ = [1, 2]`,
`w₃ = [1]` and `w₄ = [0, 1]`. -/
def R : OracleReduction S.toOracle Unit .empty Unit Unit .empty Unit where
  verifier := { verify := fun _ v => decision v, outputMap := fun _ _ => OracleMap.toEmpty _ }
  prover _ _ _ := (pure ⟨![true, false, false, true], (pure fun _ => (pure ⟨![1, 2],
    (pure ⟨![true], (pure ⟨![false, true], (pure (((), ()), ()) : OracleComp unifSpec _)⟩ :
      OracleComp unifSpec _)⟩ : OracleComp unifSpec _)⟩ :
        OracleComp unifSpec _) : OracleComp unifSpec _)⟩ : OracleComp unifSpec _)

/-- The terminal message of the compiled protocol. -/
abbrev T := Openings S BS

/-- The four roots and the terminal message of the honest compiled prover at the challenge `c`. -/
def honest (c : Fin 4) : (D × D × D × D) × T :=
  let p := (reduction S BS R).prover ((), ()) ()
  let r1 := run p
  let k := run r1.2
  let r2 := run (k c)
  let r3 := run r2.2
  let r4 := run r3.2
  let r5 := run r4.2
  ((r1.1, r2.1, r3.1, r4.1), r5.1)

/-- The decision of the compiled verifier at the challenge `c`, on the roots `cm` and the terminal
message `t`. -/
def verdict (c : Fin 4) (cm : D × D × D × D) (t : T) : Bool :=
  (runH ((reduction S BS R).verifier.verify ((), ())
    ⟨cm.1, ⟨c, ⟨cm.2.1, ⟨cm.2.2.1, ⟨cm.2.2.2, ⟨t, ⟨⟩⟩⟩⟩⟩⟩⟩).run).isSome

/-- The positions opened in the four slots. -/
def opened (t : T) : List ℕ × List ℕ × List ℕ × List ℕ :=
  (((List.finRange 4).filter fun i => (t.1.1 i).isSome).map Fin.val,
   ((List.finRange 2).filter fun i => (t.2.1.1 i).isSome).map Fin.val,
   ((List.finRange 1).filter fun i => (t.2.2.1.1 i).isSome).map Fin.val,
   ((List.finRange 2).filter fun i => (t.2.2.2.1.1 i).isSome).map Fin.val)

/-- The honest run is accepted at every challenge. -/
example : ∀ c : Fin 4, verdict c (honest c).1 (honest c).2 = true := by decide

/-- The honest run opens the one position read in each of the first three slots. The repeated
read of `w₁[c]` uses one entry, the read of `w₂` depends on `w₁[c]`, and the fourth slot is never
opened. -/
example : (List.finRange 4).map (fun c => opened (honest c).2) =
    [([0], [1], [0], []), ([1], [0], [0], []), ([2], [0], [0], []), ([3], [1], [0], [])] := by
  decide

/-- Replace the first slot's batch: the answers by `f` and the proofs by `g`, position by
position. -/
def withSlot1 (t : T) (f : Fin 4 → Option Bool → Option Bool)
    (g : Fin 4 → Option (SaltedMerkle.PathProof D Unit 2) →
      Option (SaltedMerkle.PathProof D Unit 2)) : T :=
  ((fun i => f i (t.1.1 i), fun i => g i (t.1.2 i)), t.2)

/-- The honest roots and terminal message at the challenge `0`. -/
def h0 : (D × D × D × D) × T := honest 0

/-- A missing answer and its proof are rejected. -/
example : verdict 0 h0.1 (withSlot1 h0.2 (fun _ _ => none) (fun _ _ => none)) = false := by
  decide

/-- An answer without its proof is rejected. -/
example : verdict 0 h0.1 (withSlot1 h0.2 (fun _ a => a) (fun _ _ => none)) = false := by
  decide

/-- A proof for a position with no answer fails the batch check even if replay ignores it. -/
example : verdict 0 h0.1 (withSlot1 h0.2 (fun _ a => a)
    (fun i a => if i = 1 then h0.2.1.2 0 else a)) = false := by decide

/-- Flipping the first bit redirects the next read to an unopened position. -/
example : verdict 0 h0.1 (withSlot1 h0.2 (fun _ a => a.map not) (fun _ p => p)) = false := by
  decide

/-- An altered path is rejected. -/
example : verdict 0 h0.1 (withSlot1 h0.2 (fun _ a => a)
    (fun _ p => p.map fun p => ⟨(), p.path.map fun _ => (D.junk, D.junk)⟩)) = false := by
  decide

/-- The opening of position `0` moved to position `2` is rejected at the challenge `2`. The value
also differs from `w₁[2]`. -/
example : verdict 2 h0.1 (withSlot1 h0.2 (fun i _ => if i = 2 then h0.2.1.1 0 else none)
    (fun i _ => if i = 2 then h0.2.1.2 0 else none)) = false := by
  decide

/-- The opening of position `0` moved to position `3` is rejected at the challenge `3`, although
the value equals `w₁[3]`: the path does not lead to position `3`. -/
example : verdict 3 h0.1 (withSlot1 h0.2 (fun i _ => if i = 3 then h0.2.1.1 0 else none)
    (fun i _ => if i = 3 then h0.2.1.2 0 else none)) = false := by
  decide

/-- The honest openings of the challenge `0` do not answer the read of position `3` at the
challenge `3`, although `w₁[3] = w₁[0]`. -/
example : verdict 3 h0.1 h0.2 = false := by
  decide

/-- A missing answer in the second slot is rejected. -/
example : verdict 0 h0.1 (h0.2.1, ((fun _ => none, fun _ => none), h0.2.2.2)) = false := by
  decide

/-- The source decision rejects a false bit in the one-leaf slot. -/
example : verdict 0 h0.1
    (h0.2.1, h0.2.2.1, ((fun i => (h0.2.2.2.1.1 i).map not, h0.2.2.2.1.2), h0.2.2.2.2)) =
      false := by
  decide

/-- A wrong root of the one-leaf slot is rejected: its check compares the leaf hash with the
root. -/
example : verdict 0 (h0.1.1, h0.1.2.1, D.junk, h0.1.2.2.2) h0.2 = false := by
  decide

/-- Swapped roots of the first two slots are rejected. -/
example : verdict 0 (h0.1.2.1, h0.1.1, h0.1.2.2) h0.2 = false := by
  decide

/-- A wrong value that the source decision accepts is rejected by the batch check alone. The
batch of the first slot claims `w₁[0] = 0`, and the second slot opens `w₂[0] = 1` with its honest
proof, taken from the honest run at the challenge `1`. Replayed on these answers, the source
decision accepts, so only the check of the first slot can reject. -/
example :
    let a := honest 0
    let b := honest 1
    verdict 0 a.1 ((fun i => (a.2.1.1 i).map not, a.2.1.2), b.2.2.1, a.2.2.2) = false ∧
      (replay S BS R.verifier () () ⟨(), ⟨(show Fin 4 from 0), ⟨(), ⟨(), ⟨(), ⟨⟩⟩⟩⟩⟩⟩
        ((fun i => (a.2.1.1 i).map not, a.2.1.2), b.2.2.1, a.2.2.2)).join.isSome = true := by
  decide

/-- An altered path in the second slot, with the right value, is rejected. -/
example : verdict 0 h0.1 (h0.2.1, ((h0.2.2.1.1, fun i => (h0.2.2.1.2 i).map fun p =>
    ⟨(), p.path.map fun _ => (D.junk, D.junk)⟩), h0.2.2.2)) = false := by
  decide

/-- The extra opening at position 2 is valid but the decision reads only position 0. -/
example :
    let a := honest 0
    let b := honest 2
    verdict 0 a.1 ((fun i => (a.2.1.1 i).or (b.2.1.1 i), fun i => (a.2.1.2 i).or (b.2.1.2 i)),
      a.2.2) = false := by
  decide

/-- The compiled verifier makes at most `(d + 1)` hash queries per opened position. On the honest
terminal message, that is `3` for the first slot, `2` for the second and `1` for the third. -/
example : openingsCost S BS (honest 0).2 = 6 := by decide

/-- Opening every slot costs at most `4 · 3 + 2 · 2 + 1 · 1 + 2 · 2` queries. -/
example : maxOpeningsCost S BS = 21 := by decide

example (tr : Transcript (targetProtocol S BS)) :
    IsTotalQueryBound ((verifier S BS R.verifier).verify ((), ()) tr).run 21 :=
  isTotalQueryBound_verify_maxOpeningsCost S BS R.verifier ((), ()) tr

-- Exercise code generation as well as kernel reduction.
run_cmd do
  for c in List.finRange 4 do
    let (roots, batch) := honest c
    unless verdict c roots batch && openingsCost S BS batch == 6 do
      throwError "unexpected verdict or query cost for challenge {c}"
  if verdict 0 h0.1 (withSlot1 h0.2 (fun _ _ => none) (fun _ _ => none)) then
    throwError "the verifier accepted a missing batch"

/-- Both challenge families come from the single draw in the source schedule. -/
def samplers : S.Samplers := (inferInstanceAs (SampleableType (Fin 4)), ())

local instance : ∀ q, SampleableType (challengeSpec oracleRoles S.toOracle q) :=
  S.sourceSamplers samplers

local instance (Y : Type) [DecidableEq Y] :
    ∀ q, SampleableType (challengeSpec plainRoles (targetProtocol S (merkleSchemes Y)) q) :=
  S.targetSamplers (Openings S (merkleSchemes Y)) (merkleSchemes Y) samplers

/-- The source reduction accepts for all four challenges. -/
theorem source_complete : R.completeness (.fresh _) Set.univ Set.univ 0 := by
  let _ : MeasurableSpace (Outcome oracleRoles S.toOracle
    (fun _ => OracleVerifier.Output Unit .empty × Unit) (OracleVerifier.Output Unit .empty)) := ⊤
  rintro ⟨⟨⟩, ⟨⟩⟩ ⟨⟩ _
  dsimp only
  rw [← prEvent_eq_evalDist_of_discrete, prEvent_eq_one_of_forall_mem_support]
  · simp
  · intro obs hobs
    have hm := StatefulOracle.support_experiment_subset _ _ hobs
    let E := unifSpec + challengeSpec oracleRoles S.toOracle
    let q : E.Domain := .inr ⟨.inr ⟨(), .inl ()⟩, rfl⟩
    let tr (c : Fin 4) : OracleTranscript S.toOracle :=
      ⟨![true, false, false, true], c, ![1, 2], ![true], ![false, true], ()⟩
    rw [OracleReduction.runOutcome, OracleVerifier.run_eq] at hm
    obtain ⟨⟨t, out, u⟩, ht, hobs'⟩ := (mem_support_bind_iff _ _ _).mp hm
    have ha : ∃ c : Fin 4, t = tr c := by
      change (⟨t, out, u⟩ : (_ : OracleTranscript S.toOracle) ×
        ((Unit × OracleBundle.empty.Data) × Unit) × Unit) ∈
        support ((liftM (E.query q) : OracleComp E (Fin 4)) >>= fun c =>
          pure ⟨tr c, (((), ()), ()), ()⟩) at ht
      obtain ⟨c, _, hc⟩ := (mem_support_bind_iff _ _ _).mp ht
      rw [mem_support_pure_iff] at hc
      exact ⟨c, congrArg Sigma.fst hc⟩
    obtain ⟨c, rfl⟩ := ha
    rw [mem_support_pure_iff] at hobs'
    subst obs
    rcases out with ⟨⟨⟨⟩, ⟨⟩⟩, ⟨⟩⟩
    refine OutputJudgement.ofPair_honest_iff.mpr ⟨((), ()), ?_, rfl, Set.mem_univ _⟩
    fin_cases c <;> rfl

/-- The compiled example has zero completeness error without assumed challenge samplers. -/
example {Y : Type} [DecidableEq Y] [SampleableType Y] :
    (reduction S (merkleSchemes Y) R).completeness
      ((StatefulOracle.cached (HashQuery ℕ ℕ ℕ Y →ₒ Y)).prod (.fresh _)) Set.univ Set.univ 0 :=
  reduction_completeness S (merkleSchemes Y) (Schemes.perfectlyComplete_merkle Y S slotData 1)
    R Set.univ Set.univ 0 source_complete

/-! ### Replay with an input oracle -/

/-- One input bit supplied in the clear. -/
@[instance_reducible] def oneInput : OracleBundle :=
  OracleBundle.ofIndexed (fun _ : Unit => Bool) fun _ => OracleInterface.instDefault

/-- Compare the input bit with the entry of the first word selected by the challenge. -/
def inputVerifier : OracleVerifier S.toOracle Unit Unit oneInput .empty where
  verify _ v := match v with
  | ⟨(), ⟨c, ⟨(), ⟨(), ⟨(), ⟨⟩⟩⟩⟩⟩⟩ =>
    let E := (pathBundle oneInput S.toOracle ⟨(), ⟨(), ⟨(), ⟨(), ⟨(), ⟨⟩⟩⟩⟩⟩⟩).spec
    OptionT.mk do
      let b ← (liftM (E.query (.inl ⟨(), ()⟩)) : OracleComp E Bool)
      let x ← (liftM (E.query (.inr (.inl c))) : OracleComp E Bool)
      pure (if b == x then some () else none)
  outputMap _ _ := OracleMap.toEmpty _

/-- At challenge zero, the honest first entry is true. A mismatch gives a negative
decision, while a missing entry prevents replay. -/
def inputReplay (b : Bool) (t : T) : Option (Option Unit) :=
  replay S BS inputVerifier () (fun _ => b)
    ⟨(), ⟨(show Fin 4 from 0), ⟨(), ⟨(), ⟨(), ⟨⟩⟩⟩⟩⟩⟩ t

example : inputReplay true h0.2 = some (some ()) := by decide
example : inputReplay false h0.2 = some none := by decide
example : inputReplay true (honest 1).2 = none := by decide

/-! ### Copying a batch across slots -/

/-- Two words of length 2 over `Bool`. -/
abbrev S₂ : Schedule := .oracle (2 ^ 1) Bool (.oracle (2 ^ 1) Bool .done)

/-- Merkle slots with tags `tag₁` and `tag₂`. -/
abbrev BS₂ (tag₁ tag₂ : ℕ) : Schemes Input D S₂ :=
  (merkleSlot tag₁ 1 (unitCode Bool.toNat (by decide)),
    merkleSlot tag₂ 1 (unitCode Bool.toNat (by decide)), PUnit.unit)

/-- The decision reads position `0` of both words and accepts when they agree. -/
def decision₂ (v : ViewTranscript S₂.toOracle) :
    OptionT (OracleComp (pathBundle .empty S₂.toOracle v.path).spec) Unit :=
  match v with
  | ⟨(), ⟨(), ⟨⟩⟩⟩ =>
    let E := (pathBundle .empty S₂.toOracle ⟨(), ⟨(), ⟨⟩⟩⟩).spec
    OptionT.mk do
      let a ← (liftM (E.query (.inr (.inl (show Fin (2 ^ 1) from 0)))) : OracleComp E Bool)
      let b ← (liftM (E.query (.inr (.inr (.inl (show Fin (2 ^ 1) from 0))))) :
        OracleComp E Bool)
      pure (if a == b then some () else none)

/-- The honest prover sends the same word `[1, 0]` in both slots. -/
def R₂ : OracleReduction S₂.toOracle Unit .empty Unit Unit .empty Unit where
  verifier := { verify := fun _ v => decision₂ v, outputMap := fun _ _ => OracleMap.toEmpty _ }
  prover _ _ _ := (pure ⟨![true, false], (pure ⟨![true, false],
    (pure (((), ()), ()) : OracleComp unifSpec _)⟩ : OracleComp unifSpec _)⟩ :
      OracleComp unifSpec _)

/-- The decision of the compiled verifier with tags `tag₁` and `tag₂` on the honest roots. When
`copy` holds, the batch of the first slot replaces the batch of the second. -/
def copyVerdict (tag₁ tag₂ : ℕ) (copy : Bool) : Bool :=
  let p := (reduction S₂ (BS₂ tag₁ tag₂) R₂).prover ((), ()) ()
  let r1 := run p
  let r2 := run r1.2
  let r3 := run r2.2
  let t : Openings S₂ (BS₂ tag₁ tag₂) := r3.1
  let t' : Openings S₂ (BS₂ tag₁ tag₂) := if copy then (t.1, t.1, t.2.2) else t
  (runH ((reduction S₂ (BS₂ tag₁ tag₂) R₂).verifier.verify ((), ())
    ⟨r1.1, ⟨r2.1, ⟨t', ⟨⟩⟩⟩⟩).run).isSome

/-- With tags `1` and `2`, the honest run is accepted and the copied batch is rejected. -/
example : copyVerdict 1 2 false = true ∧ copyVerdict 1 2 true = false := by decide

/-- With one shared tag, the two trees are equal, so the copied batch is the honest batch of the
second slot and is accepted. -/
example : copyVerdict 1 1 false = true ∧ copyVerdict 1 1 true = true := by decide

/-! ### One read from a 16-entry slot -/

/-- Run a verifier with the hash function `hash`, counting hash queries. -/
def runCount {α : Type} (oa : OracleComp (Input →ₒ D) α) : α × ℕ :=
  (simulateQ (⟨fun x => do modify (· + 1); pure (hash x)⟩ :
    QueryImpl (Input →ₒ D) (StateM ℕ)) oa).run 0

abbrev S₃ : Schedule := .oracle (2 ^ 4) (Fin 16) .done

abbrev BS₃ : Schemes Input D S₃ := (merkleSlot 7 4 (unitCode Fin.val Fin.val_injective), PUnit.unit)

/-- Reads position `0` only. -/
def V₃ : OracleVerifier S₃.toOracle Unit Unit .empty .empty where
  verify _ v := match v with
  | ⟨(), ⟨⟩⟩ =>
    let E := (pathBundle .empty S₃.toOracle ⟨(), ⟨⟩⟩).spec
    OptionT.mk do
      let b ← (liftM (E.query (.inr (.inl (show Fin (2 ^ 4) from 0)))) : OracleComp E (Fin 16))
      pure (if b = 0 then some () else none)
  outputMap _ _ := OracleMap.toEmpty _

def w₃ : Fin (2 ^ 4) → Fin 16 := fun i => i

def com : D × SaltedMerkle.Td D Unit 4 := run (BS₃.1.vc.commit w₃)

def openAt (Q : Finset (Fin (2 ^ 4))) : Openings S₃ BS₃ :=
  ((PartialVec.restrict w₃ Q, BS₃.1.vc.opening Q com.2), ())

def verdictCount (t : Openings S₃ BS₃) : Bool × ℕ :=
  let r := runCount ((verifier S₃ BS₃ V₃).verify ((), ())
    (joinTranscript S₃ BS₃ ⟨(), ⟨⟩⟩ (com.1, ()) t)).run
  (r.1.isSome, r.2)

/-- Exact opening, surplus answers and a missing answer, respectively. -/
example : verdictCount (openAt {0}) = (true, 5) := by decide
example : verdictCount (openAt Finset.univ) = (false, 0) := by decide
example : verdictCount (openAt ∅) = (false, 0) := by decide

/-- The public budget holds for every transcript, regardless of the supplied answers. -/
example (tr : Transcript (targetProtocol S₃ BS₃)) :
    IsTotalQueryBound ((verifier S₃ BS₃ V₃).verify ((), ()) tr).run 5 := by
  refine isTotalQueryBound_verify_reads S₃ BS₃ V₃ ((), ()) (1, ()) ?_ tr
  rintro ⟨⟨⟩, ⟨⟩⟩ z hz
  let E := (pathBundle .empty S₃.toOracle ⟨(), ⟨⟩⟩).spec
  let q : E.Domain := .inr (.inl (show Fin (2 ^ 4) from 0))
  change z ∈ support ((liftM (E.query q) : OracleComp E (Fin 16)) >>= fun b =>
    pure ((if b = 0 then some () else none), [⟨q, b⟩])) at hz
  obtain ⟨b, _, hb⟩ := (mem_support_bind_iff _ _ _).mp hz
  rw [mem_support_pure_iff] at hb
  subst z
  change (slotReads [.inl (0 : Fin 16)] (β := Empty)).card ≤ 1 ∧ True
  exact ⟨by decide, trivial⟩

end Interactive.BCS.MerkleTests
