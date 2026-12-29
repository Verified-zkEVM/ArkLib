/-
Copyright (c) 2024 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import ArkLib.Data.Fin.Tuple.Lemmas
public import ArkLib.OracleReduction.Prelude
public import ArkLib.Relation.OracleInterface

/-!
# Protocol Specifications for (Oracle) Reductions

This file defines the `ProtocolSpec` type, which is used to specify the protocol between the prover
and the verifier.
-/

@[expose] public section

universe u v

open OracleComp OracleSpec

/-- A protocol specification for an interactive protocol with `n` steps consists of:
- A vector of directions `dir` for each step, which is either `.P_to_V` (the prover sends a message
  to the verifier) or `.V_to_P` (the verifier sends a challenge to the prover).
- A vector of types `«Type»` for each step, which is the type of the message or challenge sent in
  that step. -/
@[ext]
structure ProtocolSpec (n : ℕ) where
  /-- The direction of each message in the protocol. -/
  dir : Fin n → Direction
  /-- The type of each message in the protocol. -/
  «Type» : Fin n → Type
deriving Inhabited

variable {n : ℕ}

namespace ProtocolSpec

section Defs

/-- The empty protocol specification, with no messages or challenges, written as `!p[]`. -/
@[reducible]
def empty : ProtocolSpec 0 := ⟨!v[], !v[]⟩

@[inherit_doc] notation "!p[]" => empty

/-- Subtype of `Fin n` for the indices corresponding to messages in a protocol specification -/
@[reducible, simp]
def MessageIdx (pSpec : ProtocolSpec n) :=
  {i : Fin n // pSpec.dir i = Direction.P_to_V}

/-- The first step of a nonempty protocol is a prover message. -/
abbrev StartsWithProverMessage (pSpec : ProtocolSpec (n + 1)) : Prop :=
  pSpec.dir 0 = .P_to_V

/-- A verifier message occurs strictly after this protocol step. -/
def HasLaterVerifierMessage (p : ProtocolSpec n) (j : Fin n) : Prop :=
  ∃ k : Fin n, j < k ∧ p.dir k = .V_to_P

instance (p : ProtocolSpec n) (j : Fin n) : Decidable (HasLaterVerifierMessage p j) :=
  inferInstanceAs (Decidable (∃ k : Fin n, j < k ∧ p.dir k = .V_to_P))

/-- Subtype of `Fin n` for the indices corresponding to challenges in a protocol specification -/
@[reducible, simp]
def ChallengeIdx (pSpec : ProtocolSpec n) :=
  {i : Fin n // pSpec.dir i = Direction.V_to_P}

instance {pSpec : ProtocolSpec n} : CoeHead (MessageIdx pSpec) (Fin n) where
  coe := fun i => i.val
instance {pSpec : ProtocolSpec n} : CoeHead (ChallengeIdx pSpec) (Fin n) where
  coe := fun i => i.val

/-- The type of the `i`-th message in a protocol specification.

This does not distinguish between messages received in full or as an oracle. -/
@[reducible, inline, specialize, simp]
def Message (pSpec : ProtocolSpec n) (i : MessageIdx pSpec) := pSpec.«Type» i.val

/-- Unbundled version of `Message`, which supplies the proof separately from the index. -/
@[reducible, inline, specialize, simp]
def Message' (pSpec : ProtocolSpec n) (i : Fin n) (_ : pSpec.dir i = .P_to_V) := pSpec.«Type» i

/-- The type of the `i`-th challenge in a protocol specification -/
@[reducible, inline, specialize, simp]
def Challenge (pSpec : ProtocolSpec n) (i : ChallengeIdx pSpec) := pSpec.«Type» i.val

/-- Unbundled version of `Challenge`, which supplies the proof separately from the index. -/
@[reducible, inline, specialize, simp]
def Challenge' (pSpec : ProtocolSpec n) (i : Fin n) (_ : pSpec.dir i = .V_to_P) := pSpec.«Type» i

/-- The type of all messages in a protocol specification. Uncurried version of `Message`. -/
@[reducible, inline, specialize]
def Messages (pSpec : ProtocolSpec n) : Type := ∀ i, pSpec.Message i

/-- Unbundled version of `Messages`, which supplies the proof separately from the index. -/
@[reducible, inline, specialize]
def Messages' (pSpec : ProtocolSpec n) : Type :=
  ∀ i, (hi : pSpec.dir i = .P_to_V) → pSpec.«Type» i

/-- The type of all challenges in a protocol specification -/
@[reducible, inline, specialize]
def Challenges (pSpec : ProtocolSpec n) : Type := ∀ i, pSpec.Challenge i

/-- Unbundled version of `Challenges`, which supplies the proof separately from the index. -/
@[reducible, inline, specialize]
def Challenges' (pSpec : ProtocolSpec n) : Type :=
  ∀ i, (hi : pSpec.dir i = .V_to_P) → pSpec.«Type» i

/-- The (full)) transcript of an interactive protocol, which is a list of messages and challenges.

Note that this is definitionally equal to `Transcript (Fin.last n) pSpec`. -/
@[reducible, inline, specialize]
def FullTranscript (pSpec : ProtocolSpec n) := (i : Fin n) → pSpec.«Type» i

section Restrict

variable {n : ℕ}

/-- Take the first `m ≤ n` rounds of a `ProtocolSpec n` -/
@[implicit_reducible]
def take (m : ℕ) (h : m ≤ n) (pSpec : ProtocolSpec n) : ProtocolSpec m :=
  {dir := Fin.take m h pSpec.dir, «Type» := Fin.take m h pSpec.«Type»}

/-- Take the last `m ≤ n` rounds of a `ProtocolSpec n` -/
def rtake (m : ℕ) (h : m ≤ n) (pSpec : ProtocolSpec n) : ProtocolSpec m :=
  {dir := Fin.rtake m h pSpec.dir, «Type» := Fin.rtake m h pSpec.«Type»}

/-- Drop the first `m ≤ n` rounds of a `ProtocolSpec n` -/
def drop (m : ℕ) (h : m ≤ n) (pSpec : ProtocolSpec n) : ProtocolSpec (n - m) :=
  {dir := Fin.drop m h pSpec.dir, «Type» := Fin.drop m h pSpec.«Type»}

/-- Drop the last `m ≤ n` rounds of a `ProtocolSpec n` -/
def rdrop (m : ℕ) (h : m ≤ n) (pSpec : ProtocolSpec n) : ProtocolSpec (n - m) :=
  {dir := Fin.rdrop m h pSpec.dir, «Type» := Fin.rdrop m h pSpec.«Type»}

/-- Extract the slice of the rounds of a `ProtocolSpec n` from `start` to `stop - 1`. -/
def extract (start stop : ℕ) (h1 : start ≤ stop) (h2 : stop ≤ n) (pSpec : ProtocolSpec n) :
    ProtocolSpec (stop - start) where
  dir := Fin.extract start stop h1 h2 pSpec.dir
  «Type» := Fin.extract start stop h1 h2 pSpec.«Type»

/- Instances for accessing slice notation -/

instance : SliceLT (ProtocolSpec n) ℕ
    (fun _ stop => stop ≤ n)
    (fun _ stop _ => ProtocolSpec stop)
    where
  sliceLT := fun v stop h => take stop h v

instance : SliceGE (ProtocolSpec n) ℕ
    (fun _ start => start ≤ n)
    (fun _ start _ => ProtocolSpec (n - start))
    where
  sliceGE := fun v start h => drop start h v

instance : Slice (ProtocolSpec n) ℕ ℕ
    (fun _ start stop => start ≤ stop ∧ stop ≤ n)
    (fun _ start stop _ => ProtocolSpec (stop - start))
    where
  slice := fun v start stop h => extract start stop h.1 h.2 v

variable {m start stop : ℕ} {h : m ≤ n} {h1 : start ≤ stop} {h2 : stop ≤ n}
  {pSpec : ProtocolSpec n}

@[simp] lemma take_dir : pSpec⟦:m⟧.dir = pSpec.dir⟦:m⟧ := rfl
@[simp] lemma take_Type : pSpec⟦:m⟧.«Type» = pSpec.«Type»⟦:m⟧ := rfl
@[simp] lemma drop_dir : pSpec⟦m:⟧.dir = pSpec.dir⟦m:⟧ := rfl
@[simp] lemma drop_Type : pSpec⟦m:⟧.«Type» = pSpec.«Type»⟦m:⟧ := rfl
@[simp] lemma extract_dir : pSpec⟦start:stop⟧.dir = pSpec.dir⟦start:stop⟧ := rfl
@[simp] lemma extract_Type : pSpec⟦start:stop⟧.«Type» = pSpec.«Type»⟦start:stop⟧ := rfl

namespace FullTranscript

variable {pSpec : ProtocolSpec n}

/-- Take the first `m ≤ n` rounds of a (full) transcript for a protocol specification `pSpec` -/
abbrev take (m : ℕ) (h : m ≤ n)
    (transcript : FullTranscript pSpec) : FullTranscript (pSpec.take m h) :=
  Fin.take m h transcript

/-- Take the last `m ≤ n` rounds of a (full) transcript for a protocol specification `pSpec` -/
abbrev rtake (m : ℕ) (h : m ≤ n)
    (transcript : FullTranscript pSpec) : FullTranscript (pSpec.rtake m h) :=
  Fin.rtake m h transcript

abbrev drop (m : ℕ) (h : m ≤ n)
    (transcript : FullTranscript pSpec) : FullTranscript (pSpec.drop m h) :=
  Fin.drop m h transcript

abbrev rdrop (m : ℕ) (h : m ≤ n)
    (transcript : FullTranscript pSpec) : FullTranscript (pSpec.rdrop m h) :=
  Fin.rdrop m h transcript

abbrev extract (start stop : ℕ) (h1 : start ≤ stop) (h2 : stop ≤ n)
    (transcript : FullTranscript pSpec) : FullTranscript (pSpec.extract start stop h1 h2) :=
  Fin.extract start stop h1 h2 transcript

/- Instances for accessing slice notation -/

instance : SliceLT (FullTranscript pSpec) ℕ
    (fun _ stop => stop ≤ n)
    (fun _ stop _ => FullTranscript (pSpec⟦:stop⟧))
    where
  sliceLT := fun v stop h => take stop h v

instance : SliceGE (FullTranscript pSpec) ℕ
    (fun _ start => start ≤ n)
    (fun _ start _ => FullTranscript (pSpec⟦start:⟧))
    where
  sliceGE := fun v start h => drop start h v

instance : Slice (FullTranscript pSpec) ℕ ℕ
    (fun _ start stop => start ≤ stop ∧ stop ≤ n)
    (fun _ start stop _ => FullTranscript (pSpec⟦start:stop⟧))
    where
  slice := fun v start stop h => extract start stop h.1 h.2 v

variable {m start stop : ℕ} {h : m ≤ n} {h1 : start ≤ stop} {h2 : stop ≤ n}
  {pSpec : ProtocolSpec n} {transcript : FullTranscript pSpec}

lemma take_eq_take : transcript⟦:m⟧ = transcript.take m h := rfl
lemma rtake_eq_rtake : transcript⟦m:⟧ = transcript.drop m h := rfl
lemma extract_eq_extract : transcript⟦start:stop⟧ = transcript.extract start stop h1 h2 :=
  rfl

end FullTranscript

end Restrict

/-- Subtype of `Fin k` for the indices corresponding to messages in a protocol specification up to
  round `k` -/
@[reducible, simp]
def MessageIdxUpTo (k : Fin (n + 1)) (pSpec : ProtocolSpec n) : Type :=
  (pSpec⟦:k.val⟧).MessageIdx

lemma MessageIdxUpTo.eq_MessageIdx {k : Fin (n + 1)} {pSpec : ProtocolSpec n} :
    pSpec.MessageIdxUpTo k = {i : Fin k // pSpec.dir (i.castLE (by omega)) = .P_to_V} := rfl

/-- Subtype of `Fin k` for the indices corresponding to challenges in a protocol specification up to
  round `k` -/
@[reducible, simp]
def ChallengeIdxUpTo (k : Fin (n + 1)) (pSpec : ProtocolSpec n) : Type :=
  (pSpec⟦:k.val⟧).ChallengeIdx

/-- The indexed family of messages from the prover up to round `k`. -/
@[reducible, inline, specialize]
def MessageUpTo (k : Fin (n + 1)) (pSpec : ProtocolSpec n) (i : pSpec.MessageIdxUpTo k) :=
  (pSpec⟦:k.val⟧).Message i

/-- The indexed family of challenges from the verifier up to round `k`. -/
@[reducible, inline, specialize]
def ChallengeUpTo (k : Fin (n + 1)) (pSpec : ProtocolSpec n) (i : pSpec.ChallengeIdxUpTo k) :=
  (pSpec⟦:k.val⟧).Challenge i

/-- The type of all messages from the prover up to round `k`. -/
@[reducible, inline, specialize]
def MessagesUpTo (k : Fin (n + 1)) (pSpec : ProtocolSpec n) : Type :=
  ∀ i, pSpec.MessageUpTo k i

/-- The type of all challenges from the verifier up to round `k`. -/
@[reducible, inline, specialize]
def ChallengesUpTo (k : Fin (n + 1)) (pSpec : ProtocolSpec n) : Type :=
  ∀ i, (pSpec.take k k.is_le).Challenge i

/-- A (partial) transcript of a protocol specification, indexed by some `k : Fin (n + 1)`, is a
list of messages from the protocol for all indices `i` less than `k`.

This is defined as the full transcript of the protocol specification up to round `k`. -/
@[reducible, inline, specialize]
def Transcript (k : Fin (n + 1)) (pSpec : ProtocolSpec n) : Type :=
  (pSpec⟦:k.val⟧).FullTranscript

@[simp]
lemma Transcript.def_eq {k : Fin (n + 1)} {pSpec : ProtocolSpec n} :
    (pSpec.take k k.is_le).FullTranscript =
      ((i : Fin k) → pSpec.«Type» (Fin.castLE (by omega) i)) :=
  rfl

end Defs

section Instances

/-- There is only one protocol specification with 0 messages (the empty one) -/
instance : Unique (ProtocolSpec 0) where
  default := empty
  uniq := fun ⟨_, _⟩ => by
    simp only [mk.injEq]
    constructor <;> (funext i; exact Fin.elim0 i)

-- Note these strange instance syntheses. This is necessary to avoid diamonds later on when
-- going to sequential composition.

instance : ∀ i, VCVCompatible (Challenge !p[] i) :=
  fun ⟨i, h⟩ =>
    (Fin.elim0 i : (h' : !p[].dir i = .V_to_P) → VCVCompatible (!p[].Challenge ⟨i, h'⟩)) h
instance : ∀ i, SampleableType (Challenge !p[] i) :=
  fun ⟨i, h⟩ =>
    (Fin.elim0 i : (h' : !p[].dir i = .V_to_P) → SampleableType (!p[].Challenge ⟨i, h'⟩)) h
instance : ∀ i, OracleInterface (Message !p[] i) :=
  fun ⟨i, h⟩ =>
    (Fin.elim0 i : (h' : !p[].dir i = .P_to_V) → OracleInterface (!p[].Message ⟨i, h'⟩)) h

instance : ∀ i, VCVCompatible ((default : ProtocolSpec 0).Challenge i) := fun ⟨i, _⟩ => Fin.elim0 i
instance : ∀ i, SampleableType ((default : ProtocolSpec 0).Challenge i) := fun ⟨i, _⟩ => Fin.elim0 i
instance : ∀ i, OracleInterface ((default : ProtocolSpec 0).Message i) := fun ⟨i, _⟩ => Fin.elim0 i

variable {Msg Chal : Type}

instance : IsEmpty (ChallengeIdx ⟨!v[.P_to_V], !v[Msg]⟩) :=
  ⟨fun ⟨i, h⟩ => by aesop⟩
instance : Unique (MessageIdx ⟨!v[.P_to_V], !v[Msg]⟩) where
  default := ⟨0, by simp⟩
  uniq := fun i => by ext; simp
instance [inst : OracleInterface Msg] : ∀ i, OracleInterface (Message ⟨!v[.P_to_V], !v[Msg]⟩ i)
  | ⟨0, _⟩ => inst
instance : ∀ i, VCVCompatible (Challenge ⟨!v[.P_to_V], !v[Msg]⟩ i)
  | ⟨0, h⟩ => nomatch h
instance : ∀ i, SampleableType (Challenge ⟨!v[.P_to_V], !v[Msg]⟩ i)
  | ⟨0, h⟩ => nomatch h

instance : IsEmpty (MessageIdx ⟨!v[.V_to_P], !v[Chal]⟩) :=
  ⟨fun ⟨i, h⟩ => by aesop⟩
instance : Unique (ChallengeIdx ⟨!v[.V_to_P], !v[Chal]⟩) where
  default := ⟨0, by simp⟩
  uniq := fun i => by ext; simp
instance : ∀ i, OracleInterface (Message ⟨!v[.V_to_P], !v[Chal]⟩ i)
  | ⟨0, h⟩ => nomatch h
instance [inst : VCVCompatible Chal] : ∀ i, VCVCompatible (Challenge ⟨!v[.V_to_P], !v[Chal]⟩ i)
  | ⟨0, _⟩ => inst
instance [inst : SampleableType Chal] : ∀ i, SampleableType (Challenge ⟨!v[.V_to_P], !v[Chal]⟩ i)
  | ⟨0, _⟩ => inst

variable {pSpec : ProtocolSpec n}

instance : Fintype (pSpec.MessageIdx) := Subtype.fintype (fun i => pSpec.dir i = .P_to_V)
instance : Fintype (pSpec.ChallengeIdx) := Subtype.fintype (fun i => pSpec.dir i = .V_to_P)
instance {k : Fin (n + 1)} : Fintype (pSpec.MessageIdxUpTo k) :=
  inferInstanceAs (Fintype <| MessageIdx (pSpec.take k k.is_le))
instance {k : Fin (n + 1)} : Fintype (pSpec.ChallengeIdxUpTo k) :=
  inferInstanceAs (Fintype <| ChallengeIdx (pSpec.take k k.is_le))

end Instances

variable {pSpec : ProtocolSpec n}

/-- The prefix ending immediately after the last prover message; zero when there are none. -/
def proverMessageEnd (pSpec : ProtocolSpec n) : Fin (n + 1) :=
  ⟨Finset.univ.sup fun j : pSpec.MessageIdx => j.val.val + 1,
    (Finset.sup_lt_iff n.succ_pos).2 fun j _ => Nat.succ_lt_succ j.val.isLt⟩

/-- Every prover message belongs to the prefix ending at `proverMessageEnd`. -/
theorem message_lt_proverMessageEnd (pSpec : ProtocolSpec n) (j : pSpec.MessageIdx) :
    j.val.val < (proverMessageEnd pSpec).val :=
  Finset.le_sup (f := fun j : pSpec.MessageIdx => j.val.val + 1) (Finset.mem_univ j)

namespace MessagesUpTo

variable {k : Fin (n + 1)}

/-- For a tuple of messages up to round `k`, take the messages up to round `j : Fin (k + 1)` -/
def take (j : Fin (k + 1)) (messages : MessagesUpTo k pSpec) :
    MessagesUpTo (j.castLE (by omega)) pSpec :=
  fun i => messages ⟨i.val.castLE (by simp; omega), i.property⟩

/-- View a prefix containing every prover message as the full message tuple. -/
def completeMessages (i : Fin (n + 1)) (messages : pSpec.MessagesUpTo i)
    (h : ∀ j : pSpec.MessageIdx, j.val.val < i.val) : pSpec.Messages :=
  fun j => messages ⟨⟨j.val.val, h j⟩, j.property⟩

end MessagesUpTo

namespace Messages

/-- Read a complete message tuple at a message round, exposing the protocol's ambient round type
rather than the proof-indexed `Message` alias. -/
def get (messages : Messages pSpec) (i : Fin n) (hi : pSpec.dir i = .P_to_V) :
    pSpec.«Type» i :=
  messages ⟨i, hi⟩

/-- View a complete message tuple as the prefix containing all protocol rounds. -/
def asUpTo (messages : Messages pSpec) : MessagesUpTo (Fin.last n) pSpec :=
  fun ⟨i, hi⟩ => get messages i (by exact hi)

/-- Take the messages up to round `j : Fin (n + 1)` -/
def take (j : Fin (n + 1)) (messages : Messages pSpec) : MessagesUpTo j pSpec :=
  by exact (by exact messages : MessagesUpTo (Fin.last n) pSpec).take j

end Messages

namespace ChallengesUpTo

variable {k : Fin (n + 1)}

/-- For a tuple of challenges up to round `k`, take the challenges up to round `j : Fin (k + 1)` -/
def take (j : Fin (k + 1)) (challenges : ChallengesUpTo k pSpec) :
    ChallengesUpTo (j.castLE (by omega)) pSpec :=
  fun i => challenges ⟨i.val.castLE (by simp; omega), i.property⟩

end ChallengesUpTo

namespace Challenges

/-- Take the challenges up to round `j : Fin (n + 1)` -/
def take (j : Fin (n + 1)) (challenges : Challenges pSpec) : ChallengesUpTo j pSpec :=
  by exact (by exact challenges : ChallengesUpTo (Fin.last n) pSpec).take j

end Challenges

namespace MessagesUpTo

/-- There is only one transcript for the empty protocol,
  represented as `default : ProtocolSpec 0` -/
instance {k : Fin 1} : Unique (MessagesUpTo k (default : ProtocolSpec 0)) where
  default := fun i => ()
  uniq := by solve_by_elim

/-- There is only one transcript for the empty protocol, represented as `![]` -/
instance {k : Fin 1} : Unique (MessagesUpTo k !p[]) where
  default := fun ⟨⟨i, h⟩, _⟩ => by
    have : k = 0 := Fin.fin_one_eq_zero k
    subst this; simp at h
  uniq := fun _ => by
    ext ⟨⟨i, h⟩, _⟩
    have : k = 0 := Fin.fin_one_eq_zero k
    subst this; simp at h

/-- There is only one transcript for any protocol specification with cutoff index 0 -/
instance : Unique (MessagesUpTo 0 pSpec) where
  default := fun ⟨i, _⟩ => Fin.elim0 i
  uniq := fun T => by ext ⟨i, _⟩; exact Fin.elim0 i

def concat' {k : Fin n}
    (messages : (i : Fin k) → (pSpec.dir (i.castLE (by omega)) = .P_to_V
      → pSpec.«Type» (i.castLE (by omega))))
    (msg : (h : pSpec.dir k = .P_to_V) → pSpec.Message ⟨k, h⟩) :
    (i : Fin (k + 1)) → (pSpec.dir (i.castLE (by omega)) = .P_to_V) →
      pSpec.«Type» (i.castLE (by omega)) :=
  Fin.dconcat messages msg

/-- Concatenate the `k`-th message to the end of the tuple of messages up to round `k`, assuming
  round `k` is a message round. -/
def concat {k : Fin n} (messages : MessagesUpTo k.castSucc pSpec)
    (h : pSpec.dir k = .P_to_V) (msg : pSpec.Message ⟨k, h⟩) : MessagesUpTo k.succ pSpec :=
  fun ⟨i, h⟩ => (concat' (pSpec := pSpec) (fun i hi => messages ⟨i, hi⟩) (fun _ => msg)) i h
  -- fun i => if hi : i.1.1 < k then messages ⟨⟨i.1.1, hi⟩, i.property⟩ else
  --   (by simp [MessageUpTo, Fin.eq_last_of_not_lt hi]; exact msg)

/-- Extend the tuple of messages up to round `k` to up to round `k + 1`, assuming round `k` is a
  challenge round (so no message from the prover is sent). -/
def extend {k : Fin n} (messages : MessagesUpTo k.castSucc pSpec)
    (h : pSpec.dir k = .V_to_P) : MessagesUpTo k.succ pSpec :=
  fun ⟨i, h⟩ => (concat' (pSpec := pSpec) (fun i hi => messages ⟨i, hi⟩) (fun h' => by aesop)) i h
  -- fun i => if hi : i.1.1 < k then messages ⟨⟨i.1.1, hi⟩, i.property⟩ else
  --   -- contradiction proof
  --   (by
  --     haveI hik : i.1 = Fin.last k := Fin.eq_last_of_not_lt hi
  --     haveI := i.property
  --     simp [hik] at this
  --     have : pSpec.dir k = .P_to_V := this
  --     aesop)

instance [inst : ∀ i, DecidableEq (pSpec.Message i)] {k : Fin (n + 1)} :
    DecidableEq (MessagesUpTo k pSpec) :=
  @Fintype.decidablePiFintype _ _ (fun i => inst ⟨i.val.castLE (by omega), i.property⟩) _

end MessagesUpTo

namespace ChallengesUpTo

/-- There is only one transcript for the empty protocol,
  represented as `default : ProtocolSpec 0` -/
instance {k : Fin 1} : Unique (ChallengesUpTo k (default : ProtocolSpec 0)) where
  default := fun i => ()
  uniq := by solve_by_elim

/-- There is only one transcript for the empty protocol, represented as `![]` -/
instance {k : Fin 1} : Unique (ChallengesUpTo k !p[]) where
  default := fun ⟨⟨i, h⟩, _⟩ => by
    have : k = 0 := Fin.fin_one_eq_zero k
    subst this; simp at h
  uniq := fun _ => by
    ext ⟨⟨i, h⟩, _⟩
    have : k = 0 := Fin.fin_one_eq_zero k
    subst this; simp at h

/-- There is only one transcript for any protocol specification with cutoff index 0 -/
instance : Unique (ChallengesUpTo 0 pSpec) where
  default := fun ⟨i, _⟩ => Fin.elim0 i
  uniq := fun T => by ext ⟨i, _⟩; exact Fin.elim0 i

def concat' {k : Fin n}
    (challenges : (i : Fin k) → (pSpec.dir (i.castLE (by omega)) = .V_to_P
      → pSpec.«Type» (i.castLE (by omega))))
    (chal : (h : pSpec.dir k = .V_to_P) → pSpec.Challenge ⟨k, h⟩) :
    (i : Fin (k + 1)) → (pSpec.dir (i.castLE (by omega)) = .V_to_P) →
      pSpec.«Type» (i.castLE (by omega)) :=
  Fin.dconcat challenges chal

/-- Concatenate the `k`-th challenge to the end of the tuple of challenges up to round `k`, assuming
  round `k` is a challenge round. -/
def concat {k : Fin n} (challenges : ChallengesUpTo k.castSucc pSpec)
    (h : pSpec.dir k = .V_to_P) (chal : pSpec.Challenge ⟨k, h⟩) : ChallengesUpTo k.succ pSpec :=
  fun ⟨i, h⟩ => (concat' (pSpec := pSpec) (fun i hi => challenges ⟨i, hi⟩) (fun _ => chal)) i h
  -- fun i => if hi : i.1.1 < k then challenges ⟨⟨i.1.1, hi⟩, i.property⟩ else
  --   (by simp [Fin.eq_last_of_not_lt hi]; exact chal)

/-- Extend the tuple of challenges up to round `k` to up to round `k + 1`, assuming round `k` is a
  message round (so no challenge from the verifier is sent). -/
def extend {k : Fin n} (challenges : ChallengesUpTo k.castSucc pSpec)
    (h : pSpec.dir k = .P_to_V) : ChallengesUpTo k.succ pSpec :=
  fun ⟨i, h⟩ => (concat' (pSpec := pSpec) (fun i hi => challenges ⟨i, hi⟩) (fun h' => by aesop)) i h
  -- fun i => if hi : i.1.1 < k then challenges ⟨⟨i.1.1, hi⟩, i.property⟩ else
  --   -- contradiction proof
  --   (by
  --     haveI := Fin.eq_last_of_not_lt hi
  --     haveI := i.property
  --     simp_all [Fin.castLE])

/-- Read the challenge at the final round of a nonempty challenge prefix. -/
def last {k : Fin n} (cs : ChallengesUpTo k.succ pSpec) (h : pSpec.dir k = .V_to_P) :
    pSpec.Challenge ⟨k, h⟩ :=
  cs ⟨Fin.last k.val, by
    have hlast : (Fin.last k.val).castLE (by omega) = k := by ext; rfl
    change pSpec.dir ((Fin.last k.val).castLE (by omega)) = .V_to_P
    rw [hlast]
    exact h⟩

/-- Read a globally indexed challenge from a prefix known to contain its round. -/
def getAt {k : Fin (n + 1)} (cs : ChallengesUpTo k pSpec) (i : pSpec.ChallengeIdx)
    (hi : i.val.val < k.val) : pSpec.Challenge i :=
  cs ⟨⟨i.val.val, hi⟩, by
    change pSpec.dir i.val = .V_to_P
    exact i.property⟩

end ChallengesUpTo

namespace Transcript

/-- There is only one transcript for the empty protocol -/
instance {k : Fin 1} : Unique (Transcript k (default : ProtocolSpec 0)) where
  default := fun i => ()
  uniq := by solve_by_elim

/-- There is only one transcript for the empty protocol, represented as `![]` -/
instance {k : Fin 1} : Unique (Transcript k !p[]) where
  default := fun ⟨i, h⟩ => by
    have : k = 0 := Fin.fin_one_eq_zero k
    subst this; simp at h
  uniq := fun _ => by
    ext ⟨i, h⟩
    have : k = 0 := Fin.fin_one_eq_zero k
    subst this; simp at h

/-- There is only one transcript for any protocol with cutoff index 0 -/
instance : Unique (Transcript 0 pSpec) where
  default := fun i => Fin.elim0 i
  uniq := fun T => by ext i; exact Fin.elim0 i

/-- Concatenate a message to the end of a partial transcript. This is definitionally equivalent to
    `Fin.snoc`. -/
@[inline]
abbrev concat {m : Fin n} (msg : pSpec.«Type» m) (T : Transcript m.castSucc pSpec) :
    Transcript m.succ pSpec :=
  Fin.snoc T msg

/-- Append one protocol-round value while keeping the restricted transcript representation opaque
to downstream rewriting tactics. -/
def appendRound {m : Fin n} (msg : pSpec.«Type» m) (T : Transcript m.castSucc pSpec) :
    Transcript m.succ pSpec :=
  concat msg T

/-- Appending a message preserves every earlier transcript entry. -/
@[simp]
lemma concat_castSucc {m : Fin n} (msg : pSpec.«Type» m) (T : Transcript m.castSucc pSpec)
    (i : Fin m) : T.concat msg i.castSucc = T i := by
  unfold concat
  exact @Fin.snoc_castSucc m.val (fun i => pSpec⟦:m.succ.val⟧.«Type» i) msg T i

/-- The last entry of a transcript after appending a message is that message. -/
@[simp]
lemma concat_last {m : Fin n} (msg : pSpec.«Type» m) (T : Transcript m.castSucc pSpec) :
    T.concat msg (Fin.last m) = msg := by
  unfold concat
  exact @Fin.snoc_last m.val (fun i => pSpec⟦:m.succ.val⟧.«Type» i) msg T

/-- The sole entry of a one-round transcript after appending its message. -/
@[simp]
lemma concat_zero {pSpec : ProtocolSpec 1} (msg : pSpec.«Type» (0 : Fin 1))
    (T : Transcript (Fin.castSucc (0 : Fin 1)) pSpec) : T.concat msg (0 : Fin 1) = msg := by
  exact concat_last msg T

/-! `concat_castSucc` and `concat_last` above index the transcript by `Fin`, which forces the caller
to already hold the index in the right `Fin` type. Composition proofs instead carry their index
arithmetic in `ℕ` and discharge it with `omega`, so they need the same two computation rules stated
at a raw `ℕ` index with its bound supplied separately. Those forms conclude in `HEq`, since the two
sides then sit at indices that are only propositionally equal. -/

/-- Below the last round, `Transcript.concat` agrees with the transcript it extends.
`ℕ`-indexed, `HEq`-valued form of `concat_castSucc`. -/
lemma concat_apply_lt {m : Fin n} (T : Transcript m.castSucc pSpec) (msg : pSpec.«Type» m)
    (i : ℕ) (hi : i < m.val) (hi' : i < (m.succ : Fin (n + 1)).val) :
    HEq (T.concat msg ⟨i, hi'⟩) (T ⟨i, hi⟩) := by
  unfold concat Fin.snoc
  rw [dite_eq_left hi]
  exact cast_heq _ _

/-- At the last round, `Transcript.concat` returns the newly appended message.
`ℕ`-indexed, `HEq`-valued form of `concat_last`. -/
lemma concat_apply_last {m : Fin n} (T : Transcript m.castSucc pSpec) (msg : pSpec.«Type» m)
    (i : ℕ) (him : i = m.val) (hi' : i < (m.succ : Fin (n + 1)).val) :
    HEq (T.concat msg ⟨i, hi'⟩) msg := by
  subst him
  unfold concat Fin.snoc
  rw [dite_eq_right (Nat.lt_irrefl m.val)]
  exact cast_heq _ _

/-- **Extensionality for partial transcripts at propositionally equal rounds.** Two partial
transcripts whose rounds have equal values are heterogeneously equal when they agree entrywise at
every raw `ℕ` index. Companion of `concat_apply_lt` / `concat_apply_last`: composition proofs
compare transcripts at rounds such as `min k m` or `k - m` that are only propositionally equal. -/
theorem heq_ext {k k' : Fin (n + 1)} {T : Transcript k pSpec} {T' : Transcript k' pSpec}
    (hk : k.val = k'.val)
    (h : ∀ (i : ℕ) (hi : i < k.val) (hi' : i < k'.val), HEq (T ⟨i, hi⟩) (T' ⟨i, hi'⟩)) :
    HEq T T' := by
  obtain rfl : k = k' := Fin.ext hk
  exact heq_of_eq (funext fun i => eq_of_heq (h i.val i.isLt i.isLt))

-- Define conversions to and from `Transcript` with `MessagesUpTo` and `ChallengesUpTo`

variable {k : Fin (n + 1)}

/-- Extract messages from a transcript up to round `k` -/
def toMessagesUpTo (transcript : Transcript k pSpec) : MessagesUpTo k pSpec :=
  fun ⟨i, _⟩ => transcript i

/-- Extract challenges from a transcript up to round `k` -/
def toChallengesUpTo (transcript : Transcript k pSpec) : ChallengesUpTo k pSpec :=
  fun ⟨i, _⟩ => transcript i

def toMessagesChallenges (transcript : Transcript k pSpec) :
    MessagesUpTo k pSpec × ChallengesUpTo k pSpec :=
  (transcript.toMessagesUpTo, transcript.toChallengesUpTo)

def ofMessagesChallenges (messages : MessagesUpTo k pSpec)
    (challenges : ChallengesUpTo k pSpec) : Transcript k pSpec :=
  fun i => match h : pSpec.dir (i.castLE (by omega)) with
  | Direction.P_to_V => messages ⟨i.castLE (by omega), h⟩
  | Direction.V_to_P => challenges ⟨i.castLE (by omega), h⟩

/-- An equivalence between transcripts up to round `k` and the tuple of messages and challenges up
  to round `k`. -/
@[simps!]
def equivMessagesChallenges :
    Transcript k pSpec ≃ (MessagesUpTo k pSpec × ChallengesUpTo k pSpec) where
  toFun := toMessagesChallenges
  invFun := ofMessagesChallenges.uncurry
  left_inv := fun T => by
    ext i
    unfold ofMessagesChallenges toMessagesChallenges toMessagesUpTo toChallengesUpTo
    dsimp only [Function.uncurry]
    split <;> rfl
  right_inv := fun ⟨messages, challenges⟩ => by
    ext i
    · have : pSpec.dir (i.val.castLE (by omega)) = Direction.P_to_V := i.property
      simp [ofMessagesChallenges, toMessagesChallenges, toMessagesUpTo]
      split <;> aesop
    · have : pSpec.dir (i.val.castLE (by omega)) = Direction.V_to_P := i.property
      simp [ofMessagesChallenges, toMessagesChallenges, toChallengesUpTo]
      split <;> aesop

end Transcript

namespace FullTranscript

@[reducible, inline, specialize]
def messages (transcript : FullTranscript pSpec) (i : MessageIdx pSpec) :=
  transcript i.val

@[reducible, inline, specialize]
def challenges (transcript : FullTranscript pSpec) (i : ChallengeIdx pSpec) :=
  transcript i.val

/-- There is only one full transcript (the empty one) for an empty protocol -/
instance : Unique (FullTranscript (default : ProtocolSpec 0)) := inferInstance

/-- Convert a full transcript to the tuple of messages and challenges -/
def toMessagesChallenges (transcript : FullTranscript pSpec) : Messages pSpec × Challenges pSpec :=
  by exact Transcript.toMessagesChallenges (by exact transcript : Transcript (Fin.last n) pSpec)

/-- Convert the tuple of messages and challenges to a full transcript -/
def ofMessagesChallenges (messages : Messages pSpec) (challenges : Challenges pSpec) :
    FullTranscript pSpec :=
  by exact
    (Transcript.ofMessagesChallenges
      (by exact messages : MessagesUpTo (Fin.last n) pSpec)
      (by exact challenges : ChallengesUpTo (Fin.last n) pSpec))

/-- An equivalence between full transcripts and the tuple of messages and challenges. -/
@[simps!]
def equivMessagesChallenges : FullTranscript pSpec ≃ (Messages pSpec × Challenges pSpec) := by
  change Transcript (Fin.last n) pSpec ≃
    (MessagesUpTo (Fin.last n) pSpec × ChallengesUpTo (Fin.last n) pSpec)
  exact Transcript.equivMessagesChallenges

end FullTranscript

/-- The specification of whether each message in a protocol specification is available in full
    (`None`) or received as an oracle (`Some (instOracleInterface (pSpec.Message i))`).

    This is defined as a type class for notational convenience. -/
class OracleInterfaces (pSpec : ProtocolSpec n) where
  oracleInterfaces : ∀ i, Option (OracleInterface (pSpec.Message i))

section OracleInterfaces

variable (pSpec : ProtocolSpec n) [inst : OracleInterfaces pSpec]

/-- Subtype of `pSpec.MessageIdx` for messages that are received as oracles -/
@[reducible, inline, specialize]
def OracleMessageIdx := {i : pSpec.MessageIdx // (inst.oracleInterfaces i).isSome }

/-- The oracle interface instances for messages that are received as oracles -/
instance {i : OracleMessageIdx pSpec} : OracleInterface (pSpec.Message i) :=
  (inst.oracleInterfaces i).get i.property

/-- Subtype of `pSpec.MessageIdx` for messages that are received in full -/
@[reducible, inline, specialize]
def PlainMessageIdx := {i : pSpec.MessageIdx // (inst.oracleInterfaces i).isNone }

/-- The type of messages that are received in full -/
@[reducible, inline, specialize]
def PlainMessage (i : pSpec.PlainMessageIdx) := pSpec.Message i.val

/-- The type of messages that are received as oracles -/
@[reducible, inline, specialize]
def OracleMessage (i : pSpec.OracleMessageIdx) := pSpec.Message i.val

def PlainMessages (pSpec : ProtocolSpec n) [OracleInterfaces pSpec] : Type :=
  ∀ i, pSpec.PlainMessage i

def OracleMessages (pSpec : ProtocolSpec n) [OracleInterfaces pSpec] : Type :=
  ∀ i, pSpec.OracleMessage i

-- TODO: re-define `OracleReduction` to depend on these oracle interfaces, since currently we
-- assume that _all_ messages are available as oracles in an oracle reduction

-- Alternatively, we can define a `HybridReduction` structure, where the oracle interface for each
-- message is optional, that can be specialized to `OracleReduction` and `Reduction`

end OracleInterfaces

/-- Turn each verifier's challenge into an oracle, where querying a unit type gives back the
    challenge.

  This is the default instance for the challenge oracle interface. It may be overridden by
  `challengeOracleInterface{SR/FS}` for state-restoration and/or Fiat-Shamir. -/
@[reducible, inline, specialize]
instance challengeOracleInterface {pSpec : ProtocolSpec n} :
    ∀ i, OracleInterface (pSpec.Challenge i) := fun i =>
  { Query := Unit
    spec := fun _ => pSpec.Challenge i
    answer := fun c _ => c }

-- dtumad: Longer term I think you want this, but need to change `[_]ₒ` stuff for that
@[instance_reducible]
def challengeOracleInterface' {pSpec : ProtocolSpec n} :
    OracleInterface (∀ i, pSpec.Challenge i) where
  Query := pSpec.ChallengeIdx
  spec := pSpec.Challenge
  answer c i := c i

/-- Query a verifier's challenge for a given challenge round `i`, given the default challenge
  oracle interface `challengeOracleInterface`.

  This is the default version for getting challenges, where we query the default
  `challengeOracleInterface`, which accepts trivial input. In contrast, `getChallenge{SR/FS}`
  requires an input statement and prior messages up to that round. -/
@[reducible, inline, specialize]
def getChallenge (pSpec : ProtocolSpec n) (i : pSpec.ChallengeIdx) :
    OracleComp ([pSpec.Challenge]ₒ'challengeOracleInterface) (pSpec.Challenge i) :=
  query (spec := [pSpec.Challenge]ₒ'challengeOracleInterface) ⟨i, ()⟩

/-- Define the query implementation for the verifier's challenge in terms of `ProbComp`.

This is a randomness oracle: it simply calls the `selectElem` method inherited from the
  `SampleableType` instance on the challenge types.
-/
@[simps]
def challengeQueryImpl {pSpec : ProtocolSpec n} [∀ i, SampleableType (pSpec.Challenge i)] :
    QueryImpl ([pSpec.Challenge]ₒ'challengeOracleInterface) ProbComp where
  toFun q := $ᵗ (pSpec.Challenge q.1)

section ChallengeReindex

/-! ### Reindexing challenge oracles

A protocol's challenge oracles embed into another's whenever challenge *indices* embed in a way
that preserves the challenge *types*. That data — an index map `f` together with the transport
`∀ i, q.Challenge (f i) = p.Challenge i` — is all a `SubSpec` needs, so we build the
`SubSpec` / `LawfulSubSpec` / `DisjointSubSpec` package from it once here rather than case by case.

Scope: this is stated for the *default* `challengeOracleInterface`, whose `Query` is `Unit` at
every index — which is what lets `challengeReindexQuery` reuse the query payload across the
reindexing. It does not apply to `challengeOracleInterfaceSR` / `..FS`, whose query type is
index-dependent (`Statement × MessagesUpTo i`); those are `def`s rather than instances, so the
interface is fixed at each declaration below and cannot be silently swapped.

Clients are the composition operators, each of which supplies an index map and a transport lemma.
`++ₚ` supplies `ChallengeIdx.inl` / `ChallengeIdx.inr` with `challenge_append_inl` /
`challenge_append_inr`; `seqCompose` would supply `sigmaChallengeIdxToSeqCompose`, whose transport
follows from `seqCompose_challenge_eq` and `seqComposeChallengeEquiv.left_inv` (not instantiated
here, as nothing consumes it yet). -/

variable {k l : ℕ} {p : ProtocolSpec k} {q : ProtocolSpec l}
  (f : p.ChallengeIdx → q.ChallengeIdx) (hf : ∀ i, q.Challenge (f i) = p.Challenge i)

/-- Forward map on challenge queries induced by an index map: reindex, keep the (trivial) query. -/
@[reducible] def challengeReindexQuery (t : [p.Challenge]ₒ.Domain) : [q.Challenge]ₒ.Domain :=
  ⟨f t.1, t.2⟩

/-- Backward map on challenge responses induced by an index map with matching challenge types:
transport the response along `hf`.

This is the intended transport, but note what does and does not force it. Neither `SubSpec` nor
`LawfulSubSpec` nor `DisjointSubSpec` pins it down: post-composing any fibrewise automorphism of
`p.Challenge t.1` yields a different `onResponse` with the *same* `onQuery` that is equally lawful
and equally disjoint. What pins this definition down is defeq evidence at the client sites — see
the `@[simp]` lemmas `liftM_challenge_append_inl` / `_inr` in `ProtocolSpec/SeqCompose.lean`, which
compute the lifted query and would break if the transport were changed. -/
@[reducible] def challengeReindexResponse (t : [p.Challenge]ₒ.Domain)
    (r : [q.Challenge]ₒ.Range (challengeReindexQuery f t)) : [p.Challenge]ₒ.Range t :=
  show p.Challenge t.1 from (hf t.1) ▸ (show q.Challenge (f t.1) from r)

/-- `challengeReindexResponse` is exactly `cast` along the challenge-type transport. -/
theorem challengeReindexResponse_eq_cast (t : [p.Challenge]ₒ.Domain) :
    challengeReindexResponse f hf t = cast (hf t.1) := rfl

/-- Transporting a challenge response along an equality of challenge types is a bijection.
This is what makes the induced inclusion *lawful*, i.e. uniform-challenge preserving. -/
theorem challengeReindexResponse_bijective (t : [p.Challenge]ₒ.Domain) :
    Function.Bijective (challengeReindexResponse f hf t) :=
  (Equiv.cast (hf t.1)).bijective

/-- An embedding of challenge indices that preserves challenge types induces an inclusion of
challenge oracles.

`monadLift` is spelled out in lens form (rather than left to the class default) so that the lifted
query reduces during `simp` / `rw` matching; see the `OracleSpec.SubSpec` docstring. -/
@[reducible] def subSpecOfChallengeReindex : [p.Challenge]ₒ ⊂ₒ [q.Challenge]ₒ where
  monadLift qry := ⟨challengeReindexQuery f qry.input,
    qry.cont ∘ challengeReindexResponse f hf qry.input⟩
  onQuery := challengeReindexQuery f
  onResponse := challengeReindexResponse f hf

/-- The induced inclusion is lawful: `onResponse` is bijective on every fibre, which is exactly
what VCV-io needs to preserve the uniform distribution on challenges under the lift
(`evalDist_liftComp` and `support_liftComp`). -/
theorem lawfulSubSpecOfChallengeReindex :
    letI := subSpecOfChallengeReindex f hf
    [p.Challenge]ₒ ˡ⊂ₒ [q.Challenge]ₒ := by
  let := subSpecOfChallengeReindex f hf
  exact ⟨challengeReindexResponse_bijective f hf⟩

/-- Two reindexings into a common protocol have disjoint query images as soon as their index maps
do. Completes the package: given the index-level disjointness, no oracle-spec-level reasoning is
needed. -/
theorem disjointSubSpecOfChallengeReindex {k' : ℕ} {p' : ProtocolSpec k'}
    (f' : p'.ChallengeIdx → q.ChallengeIdx) (hf' : ∀ i, q.Challenge (f' i) = p'.Challenge i)
    (hdisj : ∀ i i', f i ≠ f' i') :
    letI := subSpecOfChallengeReindex f hf
    letI := subSpecOfChallengeReindex f' hf'
    OracleSpec.DisjointSubSpec [p.Challenge]ₒ [p'.Challenge]ₒ [q.Challenge]ₒ := by
  let := subSpecOfChallengeReindex f hf
  let := subSpecOfChallengeReindex f' hf'
  exact ⟨fun t t' h => hdisj t.1 t'.1 (congrArg Sigma.fst h)⟩

end ChallengeReindex

/-- The oracle interface for state-restoration and (basic) Fiat-Shamir.

This is the version where we hash the input statement and the entire transcript up to
the point of deriving a new challenge. To be precise:
- The domain of the oracle is `Statement × pSpec.MessagesUpTo i.1.castSucc`
- The range of the oracle is `pSpec.Challenge i`
- The oracle just returns the challenge -/
@[reducible, inline, specialize]
def challengeOracleInterfaceSR (StmtIn : Type) (pSpec : ProtocolSpec n) :
    ∀ i, OracleInterface (pSpec.Challenge i) := fun i =>
  { Query := StmtIn × pSpec.MessagesUpTo i.val.castSucc
    spec := fun _ => pSpec.Challenge i
    answer := fun c _ => c }

/-- The oracle interface for Fiat-Shamir.

This is the (inefficient) version where we hash the input statement and the entire transcript up to
the point of deriving a new challenge. To be precise:
- The domain of the oracle is `Statement × pSpec.MessagesUpTo i.1.castSucc`
- The range of the oracle is `pSpec.Challenge i`

Single-salt Fiat-Shamir and its state-restoration game instantiate the query context
`Statement` with `StmtIn × Salt`. The salt is chosen by the prover and included in each query;
the original IP verifier still receives only `StmtIn` and the protocol transcript. -/
@[inline, reducible]
def srVerifierMessageOracle (Statement : Type) {n : ℕ} (pSpec : ProtocolSpec n) :
    OracleSpec
      ((i : pSpec.ChallengeIdx) × (challengeOracleInterfaceSR Statement pSpec i).Query) :=
  [pSpec.Challenge]ₒ'(challengeOracleInterfaceSR Statement pSpec)

alias fsVerifierMessageOracle := srVerifierMessageOracle

/-- Decidable equality on the query domain of the state-restoration / Fiat-Shamir challenge
oracle. This replaces the bundled `OracleSpec.DecidableEq (srVerifierMessageOracle Statement pSpec)`
instance that the retired bundled class provided. -/
instance instDecidableEqSRChallengeDomain {pSpec : ProtocolSpec n} {Statement : Type}
    [DecidableEq Statement] [∀ i, DecidableEq (pSpec.Message i)] :
    DecidableEq ((i : pSpec.ChallengeIdx) × (challengeOracleInterfaceSR Statement pSpec i).Query) :=
  inferInstanceAs (DecidableEq ((i : pSpec.ChallengeIdx) ×
    (Statement × pSpec.MessagesUpTo i.val.castSucc)))

/-- Define the query implementation for the state-restoration / (slow) Fiat-Shamir oracle (returns a
    challenge given messages up to that point) in terms of `ProbComp`.

  This is a randomness oracle: it simply calls the `selectElem` method inherited from the
  `SampleableType` instance on the challenge types. We may then augment this with `withCaching` to
  obtain a function-like implementation (caches and replays previous queries).

  For implementation with caching, we add `withCaching`.

  For implementation where the whole function is sampled ahead of time, and we answer with that
  function, see `srChallengeQueryImpl'`.
-/
@[inline, specialize, simps]
def srChallengeQueryImpl {Statement : Type} {pSpec : ProtocolSpec n}
    [∀ i, SampleableType (pSpec.Challenge i)] :
    QueryImpl (srVerifierMessageOracle Statement pSpec) ProbComp where
  toFun q := $ᵗ (pSpec.Challenge q.1)

/-- Answer a verifier-message query from a function `f` sampled before the game. The state is
  `f` itself: the query `q` returns `f q` and leaves the state unchanged, so repeated queries get
  the same answer. Nothing is sampled or cached during the game; the caller samples `f` up front,
  as the `init` argument of the state-restoration experiments does.

  TODO: replace eager sampling by a lazily sampled oracle, which needs no finite domain. -/
@[inline, specialize, simps]
def srChallengeQueryImpl' {Statement : Type} {pSpec : ProtocolSpec n} :
    QueryImpl (srVerifierMessageOracle Statement pSpec)
      (StateT (QueryImpl (srVerifierMessageOracle Statement pSpec) Id) ProbComp) where
  toFun q := fun f => pure (f q, f)

alias fsChallengeQueryImpl' := srChallengeQueryImpl'

/-- Query one state-restoration / Fiat-Shamir challenge, with the dependent response type kept
behind a named wrapper so clients need not unfold the oracle-interface encoding. -/
def getChallengeSR {ι : Type} {oSpec : OracleSpec ι} {Statement : Type}
    (i : pSpec.ChallengeIdx) (input : Statement × pSpec.MessagesUpTo i.val.castSucc) :
    OracleComp (oSpec + srVerifierMessageOracle Statement pSpec) (pSpec.Challenge i) :=
  query (spec := srVerifierMessageOracle Statement pSpec) ⟨i, input⟩

namespace MessagesUpTo

/-- Derive the transcript before round `j ≤ k` from the supplied prover messages before `k`,
querying the state-restoration / Fiat-Shamir oracle at each challenge round.

This is used to define `deriveTranscriptSR` and its alias `deriveTranscriptFS`. -/
def deriveTranscriptSRAux {ι : Type} {oSpec : OracleSpec ι} {StmtIn : Type}
    (stmt : StmtIn) (k : Fin (n + 1)) (messages : pSpec.MessagesUpTo k)
    (j : Fin (k + 1)) :
    OracleComp (oSpec + fsVerifierMessageOracle StmtIn pSpec)
      (pSpec.Transcript (j.castLE (by omega))) := do
  Fin.induction (n := k)
    (pure (fun i => i.elim0))
    (fun i ih => do
      let prevTranscript ← ih
      match hDir : pSpec.dir (i.castLE (by omega)) with
      | .V_to_P =>
        let challenge : pSpec.Challenge ⟨i.castLE (by omega), hDir⟩ ←
          getChallengeSR (oSpec := oSpec) ⟨i.castLE (by omega), hDir⟩
            (stmt, messages.take i.castSucc)
        return Transcript.appendRound (pSpec := pSpec) challenge prevTranscript
      | .P_to_V =>
        return Transcript.appendRound (pSpec := pSpec) (messages ⟨i, hDir⟩) prevTranscript)
    j

/-- Reconstruction starts with the empty transcript. -/
lemma deriveTranscriptSRAux_zero {ι : Type} {oSpec : OracleSpec ι} {StmtIn : Type}
    (stmt : StmtIn) (k : Fin (n + 1)) (messages : pSpec.MessagesUpTo k) :
    messages.deriveTranscriptSRAux (oSpec := oSpec) stmt k 0 = pure (fun i => i.elim0) :=
  Fin.induction_zero _ _

/-- Reconstruction appends a message or the next oracle answer. -/
lemma deriveTranscriptSRAux_succ {ι : Type} {oSpec : OracleSpec ι} {StmtIn : Type}
    (stmt : StmtIn) (k : Fin (n + 1)) (messages : pSpec.MessagesUpTo k) (j : Fin k) :
    messages.deriveTranscriptSRAux (oSpec := oSpec) stmt k j.succ = (do
      let prev ← messages.deriveTranscriptSRAux (oSpec := oSpec) stmt k j.castSucc
      match h : pSpec.dir (j.castLE (by omega)) with
      | .V_to_P => do
        let c ← query (spec := fsVerifierMessageOracle StmtIn pSpec)
          ⟨⟨j.castLE (by omega), h⟩, stmt, messages.take j.castSucc⟩
        pure (prev.concat c)
      | .P_to_V => pure (prev.concat (messages ⟨j, h⟩))) :=
  Fin.induction_succ _ _ _

/-- Derive the transcript up to round `k` from the (full) messages, via querying the
    state-restoration / Fiat-Shamir oracle for the challenges. -/
def deriveTranscriptSR {ι : Type} {oSpec : OracleSpec ι} {StmtIn : Type}
    (stmt : StmtIn) (k : Fin (n + 1)) (messages : pSpec.MessagesUpTo k) :
    OracleComp (oSpec + fsVerifierMessageOracle StmtIn pSpec) (pSpec.Transcript k) := do
  deriveTranscriptSRAux stmt k messages (Fin.last k)

alias deriveTranscriptFS := deriveTranscriptSR

end MessagesUpTo

namespace Messages

/-- Derive the full transcript from the prover messages, querying the state-restoration /
Fiat-Shamir oracle at each challenge round. -/
def deriveTranscriptSR {ι : Type} {oSpec : OracleSpec ι} {StmtIn : Type}
    (stmt : StmtIn) (messages : pSpec.Messages) :
    OracleComp (oSpec + fsVerifierMessageOracle StmtIn pSpec) pSpec.FullTranscript := do
  MessagesUpTo.deriveTranscriptSR stmt (Fin.last n) (asUpTo messages)

/-- **[CO25, Construction 3.17]** Derive the transcript from the messages via the Fiat–Shamir
oracle; alias of `deriveTranscriptSR`. -/
alias deriveTranscriptFS := deriveTranscriptSR

end Messages

section TableReconstruction

variable {StmtIn : Type}

/-- The message prefix before a specified round of a longer transcript. -/
def Transcript.messagesBefore {k : Fin (n + 1)}
    (tr : pSpec.Transcript k) (j : Fin n) (h : j.val ≤ k.val) :
    pSpec.MessagesUpTo j.castSucc :=
  tr.toMessagesUpTo.take ⟨j.val, by omega⟩

/-- Earlier message prefixes are unchanged by appending a round. -/
lemma Transcript.messagesBefore_concat {j : Fin n}
    (tr : pSpec.Transcript j.castSucc) (x : pSpec.Type j) (i : Fin n)
    (h : i.val ≤ j.val) :
    (tr.concat x).messagesBefore i (Nat.le_trans h (Nat.le_succ _)) =
      tr.messagesBefore i h := by
  funext q
  unfold messagesBefore
  change tr.concat x (Fin.castSucc
    (⟨q.val.val, Nat.lt_of_lt_of_le q.val.isLt h⟩ : Fin j)) = _
  rw [Transcript.concat_castSucc]
  rfl

/-- A transcript's message projection appends a prover message. -/
lemma Transcript.toMessagesUpTo_concat_message {j : Fin n}
    (tr : pSpec.Transcript j.castSucc) (h : pSpec.dir j = .P_to_V)
    (x : pSpec.Message ⟨j, h⟩) :
    (tr.concat x).toMessagesUpTo = tr.toMessagesUpTo.concat h x := by
  funext q
  rcases q with ⟨i, hi⟩
  unfold Transcript.toMessagesUpTo
  refine Fin.lastCases ?_ (fun i => ?_) i hi
  · intro hi
    dsimp only
    rw [Transcript.concat_last]
    unfold MessagesUpTo.concat MessagesUpTo.concat'
    dsimp only
    erw [Fin.dconcat_last]
  · intro hi
    unfold MessagesUpTo.concat MessagesUpTo.concat'
    dsimp only
    erw [Fin.dconcat_castSucc]
    exact Fin.snoc_castSucc ..

/-- A challenge round does not add a prover message. -/
lemma Transcript.toMessagesUpTo_concat_challenge {j : Fin n}
    (tr : pSpec.Transcript j.castSucc) (h : pSpec.dir j = .V_to_P)
    (x : pSpec.Challenge ⟨j, h⟩) :
    (tr.concat x).toMessagesUpTo = tr.toMessagesUpTo.extend h := by
  funext q
  rcases q with ⟨i, hi⟩
  unfold Transcript.toMessagesUpTo
  refine Fin.lastCases ?_ (fun i => ?_) i hi
  · intro hi
    exact absurd (hi.symm.trans h) (by decide)
  · intro hi
    unfold MessagesUpTo.extend MessagesUpTo.concat'
    dsimp only
    erw [Fin.dconcat_castSucc]
    exact Fin.snoc_castSucc ..

/-- Reconstruct a transcript from messages and a fixed challenge table. -/
def MessagesUpTo.transcriptOfTable {k : Fin (n + 1)}
    (messages : pSpec.MessagesUpTo k) (stmt : StmtIn)
    (f : QueryImpl (srVerifierMessageOracle StmtIn pSpec) Id) : pSpec.Transcript k :=
  Transcript.ofMessagesChallenges messages fun ⟨j, h⟩ =>
    f ⟨⟨j.castLE (by omega), h⟩, stmt,
      messages.take ⟨j.val, by omega⟩⟩

/-- At a message round, reconstruction returns the supplied message. -/
lemma MessagesUpTo.transcriptOfTable_message {k : Fin (n + 1)}
    (messages : pSpec.MessagesUpTo k) (stmt : StmtIn)
    (f : QueryImpl (srVerifierMessageOracle StmtIn pSpec) Id) (i : Fin k)
    (h : pSpec.dir (i.castLE (by omega)) = .P_to_V) :
    messages.transcriptOfTable stmt f i = messages ⟨i, h⟩ := by
  unfold transcriptOfTable Transcript.ofMessagesChallenges
  split <;> rename_i hd
  · rfl
  · exact absurd (h.symm.trans hd) (by decide)

/-- At a challenge round, reconstruction reads the table at the preceding message prefix. -/
lemma MessagesUpTo.transcriptOfTable_challenge {k : Fin (n + 1)}
    (messages : pSpec.MessagesUpTo k) (stmt : StmtIn)
    (f : QueryImpl (srVerifierMessageOracle StmtIn pSpec) Id) (i : Fin k)
    (h : pSpec.dir (i.castLE (by omega)) = .V_to_P) :
    messages.transcriptOfTable stmt f i =
      f ⟨⟨i.castLE (by omega), h⟩, stmt,
        fun q => messages ⟨q.val.castLE (by simp), q.property⟩⟩ := by
  unfold transcriptOfTable Transcript.ofMessagesChallenges
  split <;> rename_i hd
  · exact absurd (h.symm.trans hd) (by decide)
  · rfl

/-- Appending a message preserves table-derived earlier challenges. -/
lemma MessagesUpTo.transcriptOfTable_concat {j : Fin n}
    (messages : pSpec.MessagesUpTo j.castSucc) (h : pSpec.dir j = .P_to_V)
    (msg : pSpec.Message ⟨j, h⟩) (stmt : StmtIn)
    (f : QueryImpl (srVerifierMessageOracle StmtIn pSpec) Id) :
    (messages.concat h msg).transcriptOfTable stmt f =
      (messages.transcriptOfTable stmt f).concat msg := by
  funext i
  refine Fin.lastCases ?_ (fun i => ?_) i
  · rw [MessagesUpTo.transcriptOfTable_message _ _ _ _ h, Transcript.concat_last]
    unfold MessagesUpTo.concat MessagesUpTo.concat'
    dsimp only
    erw [Fin.dconcat_last]
  · rw [Transcript.concat_castSucc]
    cases hd : pSpec.dir (i.castLE (Nat.le_of_lt j.isLt)) with
    | P_to_V =>
      rw [MessagesUpTo.transcriptOfTable_message _ _ _ _ hd,
        MessagesUpTo.transcriptOfTable_message _ _ _ _ hd]
      unfold MessagesUpTo.concat MessagesUpTo.concat'
      dsimp only
      erw [Fin.dconcat_castSucc]
    | V_to_P =>
      rw [MessagesUpTo.transcriptOfTable_challenge _ _ _ _ hd,
        MessagesUpTo.transcriptOfTable_challenge _ _ _ _ hd]
      congr 3
      funext q
      unfold MessagesUpTo.concat MessagesUpTo.concat'
      dsimp only
      erw [Fin.dconcat_castSucc (i :=
        (⟨q.val.val, Nat.lt_trans (show q.val.val < i.val from q.val.isLt) i.isLt⟩ : Fin j))]
      rfl

/-- A challenge round appends precisely the answer stored at its current prefix. -/
lemma MessagesUpTo.transcriptOfTable_extend {j : Fin n}
    (messages : pSpec.MessagesUpTo j.castSucc) (h : pSpec.dir j = .V_to_P)
    (stmt : StmtIn) (f : QueryImpl (srVerifierMessageOracle StmtIn pSpec) Id) :
    (messages.extend h).transcriptOfTable stmt f =
      (messages.transcriptOfTable stmt f).concat (f ⟨⟨j, h⟩, stmt, messages⟩) := by
  funext i
  refine Fin.lastCases ?_ (fun i => ?_) i
  · erw [MessagesUpTo.transcriptOfTable_challenge _ _ _ _ h, Transcript.concat_last]
    congr 3
    funext q
    unfold MessagesUpTo.extend MessagesUpTo.concat'
    dsimp only
    erw [Fin.dconcat_castSucc]
    rfl
  · erw [Transcript.concat_castSucc]
    cases hd : pSpec.dir (i.castLE (Nat.le_of_lt j.isLt)) with
    | P_to_V =>
      rw [MessagesUpTo.transcriptOfTable_message _ _ _ _ hd,
        MessagesUpTo.transcriptOfTable_message _ _ _ _ hd]
      unfold MessagesUpTo.extend MessagesUpTo.concat'
      dsimp only
      erw [Fin.dconcat_castSucc]
    | V_to_P =>
      rw [MessagesUpTo.transcriptOfTable_challenge _ _ _ _ hd,
        MessagesUpTo.transcriptOfTable_challenge _ _ _ _ hd]
      congr 3
      funext q
      unfold MessagesUpTo.extend MessagesUpTo.concat'
      dsimp only
      erw [Fin.dconcat_castSucc (i :=
        (⟨q.val.val, Nat.lt_trans (show q.val.val < i.val from q.val.isLt) i.isLt⟩ : Fin j))]
      rfl

/-- Regard a complete message prefix as the full message function. -/
def MessagesUpTo.toMessages
    (messages : pSpec.MessagesUpTo (Fin.last n)) : pSpec.Messages := messages

/-- Reconstruct a full transcript from a fixed table and all the prover messages. -/
def Messages.transcriptOfTable (messages : pSpec.Messages) (stmt : StmtIn)
    (f : QueryImpl (srVerifierMessageOracle StmtIn pSpec) Id) : pSpec.FullTranscript :=
  MessagesUpTo.transcriptOfTable (k := Fin.last n) messages stmt f

end TableReconstruction

end ProtocolSpec
