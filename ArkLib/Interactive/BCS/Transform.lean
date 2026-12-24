/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/
module

public import ArkLib.Interactive.Oracle.Verifier
public import ArkLib.ToVCVio.NonadaptiveCheck
public import ArkLib.Interactive.Reduction
public import ArkLib.Interactive.Oracle.Reduction
public import ArkLib.Interactive.FiatShamir.DuplexSponge.Soundness.StaticProtocol
public import VCVio.CryptoFoundations.VectorCommitment.Completeness

/-!
# The interactive BCS transform

The interactive BCS transform compiles an interactive oracle reduction into an interactive
reduction over a hash oracle `X →ₒ Y`. The prover commits to each oracle message when it would send
it, and sends the commitment in the clear. After the last challenge, the prover sends one more
message: for each oracle slot, the answers that the verifier reads, with a batch opening proof.
The verifier replays the source decision and compares the answer domains with the logged
reads. Only then does it check each batch against its commitment. The terminal message adds
no challenge.

## Source protocols

The transform accepts a source oracle reduction with these restrictions.

* **Static schedule.** The source protocol spec is `Schedule.toOracle s` for a `Schedule` `s`.
  The type of each public message, oracle message and challenge is fixed in advance and does not
  depend on earlier moves. Every challenge is public.
* **Vector oracles.** Each oracle message is a vector `Fin len → Sym` that the verifier reads one
  entry at a time. Different slots may have different lengths and alphabets.
* **Input oracles in the clear.** The compiled verifier reads the input oracle data as part of its
  statement, as `OracleVerifier.toPlain` does.
* **No output oracles.** The compiled verifier cannot return oracle data that it has not read.
* **Replayable decision.** The decision of an `OracleVerifier` queries only the input oracles and
  the oracle messages of its path, and it has no coins and no other oracle. Its result is then a
  function of the answers to its queries (`OracleVerifier.verifyWith`). The honest prover runs it
  on its own data and logs its reads (`OracleVerifier.verifyWithLog`, the decision log of
  `OracleVerifier.runWithLog`), so it knows which positions to open.

## Commitments

Each oracle slot has its own `SlotCommitment`: a VCVio `DetVectorCommitment` over the common hash
oracle `X →ₒ Y`, with a bound on the hash queries of its check. A commitment opens a set of
positions at once: the answers form a partial vector `PartialVec len Sym`, and one proof covers
all of them. `ArkLib.Interactive.BCS.Merkle` instantiates every slot with a salted Merkle tree.

## The terminal message

The terminal message has the type `Openings s B`: one partial vector and one batch proof per
slot. The type depends only on the schedule and the commitment schemes, not on challenges or
answers. The honest prover opens, in each slot, the distinct positions that the decision reads
(`honestOpenings`). A repeated read uses one entry. Missing answers stop the replay. Extra answers
fail the domain check. Neither case requires hashing. The verifier also rejects if any batch
proof fails or the source decision rejects.

## Main definitions

* `BCS.Schedule`: a static source schedule, with `Schedule.toOracle`.
* `BCS.SlotCommitment`: the commitment scheme of one slot, with its check cost.
* `BCS.Schemes`: one `SlotCommitment` per oracle slot of a schedule.
* `BCS.Commitments`, `BCS.Trapdoors`, `BCS.Openings`: the commitments, the trapdoors and the
  terminal message of one run.
* `BCS.targetSchedule`, `BCS.targetProtocol`: the compiled protocol, a `StaticProtocol`.
* `BCS.SlotCommitment.ofNonadaptiveCheck`: package the prescribed log of a vector commitment.
* `Schedule.sourceSamplers` and `Schedule.targetSamplers`: draw from the same challenge types.
* `BCS.checkedReplay`: require the exact answer domains before hashing.
* `BCS.honestOpenings`: the honest terminal message for a list of reads, and
  `BCS.honestTerminal`: the honest terminal message of a source run.
* `BCS.checkOpenings`: the check of every batch against the commitment of its slot, with its hash
  query budget `BCS.openingsCost`.
* `BCS.replay`: the source decision with its queries answered from the terminal message.
* `BCS.compileProver`, `BCS.verifier`, `BCS.reduction`: the compiled prover, verifier and
  reduction.

`ArkLib.Interactive.BCS.Replay` proves that honest replay returns the source decision and the
converse used by soundness. `ArkLib.Interactive.BCS.Completeness` proves that the transform
preserves the completeness error.

## References

* [Chiesa, A. and Yogev, E., *Building Cryptographic Proofs from Hash Functions*][ChiesaYogev2024],
  Version 1.2, Construction 24.1.1 (interactive BCS).
* VCVio, `VCVio.CryptoFoundations.VectorCommitment.Basic`, for the one-oracle model and the
  `DetVectorCommitment` interface.

Parts of this file were produced with Claude (Anthropic) and Codex (OpenAI).
-/

@[expose] public section

namespace Interactive

open Interaction PFunctor FreeM Interaction.TwoParty.Lens OracleComp OracleSpec

namespace BCS

open DuplexSponge

/-! ### Source schedules -/

/-- A static source schedule. Each move has a type fixed in advance: a public message of type `M`,
an oracle message `Fin len → Sym` read one entry at a time, or a challenge of type `C`. -/
inductive Schedule : Type 1 where
  /-- The end of the interaction. -/
  | done
  /-- A public message of type `M`. -/
  | message (M : Type) (tail : Schedule)
  /-- An oracle message, a vector of length `len` over the alphabet `Sym`. -/
  | oracle (len : ℕ) (Sym : Type) (tail : Schedule)
  /-- A challenge of type `C`. -/
  | challenge (C : Type) (tail : Schedule)

namespace Schedule

/-- The oracle protocol spec of a schedule. An oracle message `Fin len → Sym` answers a query
`i : Fin len` with its entry at `i`. -/
def toOracle : Schedule → OracleProtocolSpec
  | .done => .done
  | .message M tail => .message M fun _ => tail.toOracle
  | .oracle len Sym tail => .oracle (Fin len → Sym) OracleInterface.instFunction tail.toOracle
  | .challenge C tail => .challenge C tail.toOracle

end Schedule

/-! ### Commitment schemes -/

/-- The commitment scheme of one oracle slot: a deterministic vector commitment to vectors
`Fin len → Sym` over the hash oracle `X →ₒ Y`, with commitments `Cm`, trapdoors `Td` and batch
proofs `Pf`. Its check makes at most `checkCost k` hash queries when the partial vector has `k`
entries. -/
structure SlotCommitment (X Y : Type) (len : ℕ) (Sym : Type) where
  /-- The commitments. -/
  Cm : Type
  /-- The trapdoors, kept by the prover to produce openings. -/
  Td : Type
  /-- The batch opening proofs. -/
  Pf : Type
  /-- The vector commitment. -/
  vc : DetVectorCommitment X Y Sym Cm Td Pf len
  /-- Equality of digests used to recheck the prescribed log. -/
  decEq : DecidableEq Y
  /-- The prescribed log and its monotone query budget. -/
  check : letI := decEq; vc.toVectorCommitment.NonadaptiveCheck

namespace SlotCommitment

variable {X Y Sym : Type} {len : ℕ}

/-- Package a vector commitment with its nonadaptive check. -/
def ofNonadaptiveCheck {Cm Td Pf : Type} [DecidableEq Y]
    (vc : DetVectorCommitment X Y Sym Cm Td Pf len)
    (check : vc.toVectorCommitment.NonadaptiveCheck) : SlotCommitment X Y len Sym :=
  ⟨Cm, Td, Pf, vc, inferInstance, check⟩

/-- The prescribed bound on hash queries for a batch of a given size. -/
abbrev checkCost (S : SlotCommitment X Y len Sym) : ℕ → ℕ :=
  letI := S.decEq
  S.check.qVC

/-- A larger batch budget covers a smaller batch. -/
theorem checkCost_mono (S : SlotCommitment X Y len Sym) : Monotone S.checkCost := by
  let _ := S.decEq
  exact S.check.qVC_mono

/-- The slot inherits the query bound of the prescribed log. -/
theorem isTotalQueryBound_check (S : SlotCommitment X Y len Sym)
    (cm : S.Cm) (ans : PartialVec len Sym) (pf : S.Pf) :
    IsTotalQueryBound (S.vc.check cm ans pf) (S.checkCost ans.dom.card) := by
  let _ := S.decEq
  exact S.vc.isTotalQueryBound_check S.check cm ans pf

end SlotCommitment

/-- One commitment scheme for each oracle slot of a schedule, in schedule order. -/
def Schemes (X Y : Type) : Schedule → Type 1
  | .done => PUnit
  | .message _ tail => Schemes X Y tail
  | .oracle len Sym tail => SlotCommitment X Y len Sym × Schemes X Y tail
  | .challenge _ tail => Schemes X Y tail

variable {X Y : Type}

/-- Every slot's vector commitment is perfectly complete against every fixed hash function. -/
def Schemes.PerfectlyComplete : (s : Schedule) → Schemes X Y s → Prop
  | .done, _ => True
  | .message _ tail, B => Schemes.PerfectlyComplete tail B
  | .oracle _ _ tail, B => B.1.vc.PerfectlyComplete ∧ Schemes.PerfectlyComplete tail B.2
  | .challenge _ tail, B => Schemes.PerfectlyComplete tail B

/-- The commitments of one run, one per slot. -/
def Commitments : (s : Schedule) → Schemes X Y s → Type
  | .done, _ => Unit
  | .message _ tail, B => Commitments tail B
  | .oracle _ _ tail, B => B.1.Cm × Commitments tail B.2
  | .challenge _ tail, B => Commitments tail B

/-- The trapdoors of one run, one per slot. -/
def Trapdoors : (s : Schedule) → Schemes X Y s → Type
  | .done, _ => Unit
  | .message _ tail, B => Trapdoors tail B
  | .oracle _ _ tail, B => B.1.Td × Trapdoors tail B.2
  | .challenge _ tail, B => Trapdoors tail B

/-- The terminal message: for each slot, a partial vector of answers and one batch proof. Its type
depends only on the schedule and the schemes. -/
def Openings : (s : Schedule) → Schemes X Y s → Type
  | .done, _ => Unit
  | .message _ tail, B => Openings tail B
  | .oracle len Sym tail, B => (PartialVec len Sym × B.1.Pf) × Openings tail B.2
  | .challenge _ tail, B => Openings tail B

/-! ### The compiled protocol -/

/-- The compiled schedule with terminal message type `T`. Public messages and challenges are
kept, each oracle message becomes its commitment, and the message `T` ends the protocol. -/
def targetSchedule (T : Type) : (s : Schedule) → Schemes X Y s → StaticProtocol
  | .done, _ => .message T .done
  | .message M tail, B => .message M (targetSchedule T tail B)
  | .oracle _ _ tail, B => .message B.1.Cm (targetSchedule T tail B.2)
  | .challenge C tail, B => .challenge C (targetSchedule T tail B)

/-- The compiled protocol spec, ending with the terminal message `Openings s B`. -/
abbrev targetProtocol (s : Schedule) (B : Schemes X Y s) : ProtocolSpec :=
  (targetSchedule (Openings s B) s B).toProtocol

/-- Samplers for the challenge types of a schedule, independent of the prover messages. -/
def Schedule.Samplers : Schedule → Type
  | .done => Unit
  | .message _ tail | .oracle _ _ tail => tail.Samplers
  | .challenge C tail => SampleableType C × tail.Samplers

/-- Sample a source challenge using the sampler at its position in the schedule. -/
@[instance_reducible]
def Schedule.sourceSamplers : (s : Schedule) → s.Samplers →
    ∀ c, SampleableType (challengeSpec oracleRoles s.toOracle c)
  | .done, _, ⟨n, _⟩ => nomatch n
  | .message _ _, _, ⟨.inl _, h⟩ | .oracle _ _ _, _, ⟨.inl _, h⟩ => nomatch h
  | .message _ tail, i, ⟨.inr ⟨_, n⟩, h⟩ => tail.sourceSamplers i ⟨n, h⟩
  | .oracle _ _ tail, i, ⟨.inr ⟨_, n⟩, h⟩ => tail.sourceSamplers i ⟨n, h⟩
  | .challenge _ _, i, ⟨.inl _, _⟩ => i.1
  | .challenge _ tail, i, ⟨.inr ⟨_, n⟩, h⟩ => tail.sourceSamplers i.2 ⟨n, h⟩

/-- Commitments and the terminal message add no draws. Reuse the schedule's samplers. -/
@[instance_reducible]
def Schedule.targetSamplers (T : Type) : (s : Schedule) → (B : Schemes X Y s) → s.Samplers →
    ∀ c, SampleableType (challengeSpec plainRoles (targetSchedule T s B).toProtocol c)
  | .done, _, _, ⟨.inl _, h⟩ => nomatch h
  | .done, _, _, ⟨.inr ⟨_, n⟩, _⟩ => nomatch n
  | .message _ _, _, _, ⟨.inl _, h⟩ | .oracle _ _ _, _, _, ⟨.inl _, h⟩ => nomatch h
  | .message _ tail, B, i, ⟨.inr ⟨_, n⟩, h⟩ => tail.targetSamplers T B i ⟨n, h⟩
  | .oracle _ _ tail, B, i, ⟨.inr ⟨_, n⟩, h⟩ => tail.targetSamplers T B.2 i ⟨n, h⟩
  | .challenge _ _, _, i, ⟨.inl _, _⟩ => i.1
  | .challenge _ tail, B, i, ⟨.inr ⟨_, n⟩, h⟩ => tail.targetSamplers T B i.2 ⟨n, h⟩

/-- Run a source prover strategy and commit to each oracle message when it is sent. After the last
move, `finish` computes the terminal message and the output from the source transcript, the
trapdoors and the source output. -/
def compileProver {Out' T : Type} : (s : Schedule) → (B : Schemes X Y s) →
    {Out : OracleTranscript s.toOracle → Type} →
    (finish : (tr : OracleTranscript s.toOracle) → Trapdoors s B → Out tr →
      OracleComp (unifSpec + (X →ₒ Y)) (T × Out')) →
    OracleProverStrategy unifSpec s.toOracle Out →
    ProverStrategy (unifSpec + (X →ₒ Y)) (targetSchedule T s B).toProtocol (fun _ => Out')
  | .done, _, _, finish, p => do
      let o ← liftComp (show OracleComp unifSpec _ from p) (unifSpec + (X →ₒ Y))
      let r ← finish ⟨⟩ () o
      pure ⟨r.1, pure r.2⟩
  | .message _ tail, B, _, finish, p => do
      let r ← liftComp (show OracleComp unifSpec _ from p) (unifSpec + (X →ₒ Y))
      pure ⟨r.1, compileProver tail B (fun tr td o => finish ⟨r.1, tr⟩ td o) r.2⟩
  | .oracle _ _ tail, B, _, finish, p => do
      let r ← liftComp (show OracleComp unifSpec _ from p) (unifSpec + (X →ₒ Y))
      let c ← B.1.vc.commit r.1
      pure ⟨c.1, compileProver tail B.2 (fun tr td o => finish ⟨r.1, tr⟩ (c.2, td) o) r.2⟩
  | .challenge _ tail, B, _, finish, p => do
      let k ← liftComp (show OracleComp unifSpec _ from p) (unifSpec + (X →ₒ Y))
      pure fun c => compileProver tail B (fun tr td o => finish ⟨c, tr⟩ td o) (k c)

/-- Split a compiled transcript into the source view, the commitments and the terminal message. -/
def splitTranscript {T : Type} : (s : Schedule) → (B : Schemes X Y s) →
    Transcript (targetSchedule T s B).toProtocol → ViewTranscript s.toOracle × Commitments s B × T
  | .done, _, ⟨t, _⟩ => (⟨⟩, (), t)
  | .message _ tail, B, ⟨x, tr⟩ =>
      let r := splitTranscript tail B tr
      (⟨x, r.1⟩, r.2.1, r.2.2)
  | .oracle _ _ tail, B, ⟨cm, tr⟩ =>
      let r := splitTranscript tail B.2 tr
      (⟨(), r.1⟩, (cm, r.2.1), r.2.2)
  | .challenge _ tail, B, ⟨c, tr⟩ =>
      let r := splitTranscript tail B tr
      (⟨c, r.1⟩, r.2.1, r.2.2)

/-- Build a compiled transcript from a source view, the commitments and the terminal message. It
inverts `splitTranscript` (`splitTranscript_joinTranscript`). -/
def joinTranscript {T : Type} : (s : Schedule) → (B : Schemes X Y s) → ViewTranscript s.toOracle →
    Commitments s B → T → Transcript (targetSchedule T s B).toProtocol
  | .done, _, _, _, t => ⟨t, ⟨⟩⟩
  | .message _ tail, B, ⟨x, v⟩, cm, t => ⟨x, joinTranscript tail B v cm t⟩
  | .oracle _ _ tail, B, ⟨_, v⟩, cm, t => ⟨cm.1, joinTranscript tail B.2 v cm.2 t⟩
  | .challenge _ tail, B, ⟨c, v⟩, cm, t => ⟨c, joinTranscript tail B v cm t⟩

/-! ### Openings -/

/-- The positions of the first oracle slot among a list of reads, without repeats. A read of a
later slot is a right injection. -/
def slotReads {len : ℕ} {β : Type} (qs : List (Fin len ⊕ β)) : Finset (Fin len) :=
  (qs.filterMap Sum.getLeft?).toFinset

/-- The reads of oracle messages in a decision log, in order and with repeats. Reads of the input
oracles are dropped: the compiled verifier holds the input oracle data. -/
def messageReads {inputOracles : OracleBundle} {protocol : OracleProtocolSpec}
    {path : Path protocol} (log : QueryLog (pathBundle inputOracles protocol path).spec) :
    List (oracleMessageBundle protocol path).Query :=
  (log.map Sigma.fst).filterMap Sum.getRight?

/-- The honest terminal message for the reads `qs`: in each slot, the restriction of the oracle
message to the positions read in that slot, and the opening of those positions. -/
def honestOpenings : (s : Schedule) → (B : Schemes X Y s) → (v : ViewTranscript s.toOracle) →
    (oracleMessageBundle s.toOracle v.path).Data → Trapdoors s B →
    List (oracleMessageBundle s.toOracle v.path).Query → Openings s B
  | .done, _, _, _, _, _ => ()
  | .message _ tail, B, ⟨_, v⟩, d, td, qs => honestOpenings tail B v d td qs
  | .oracle len _ tail, B, ⟨_, v⟩, d, td, qs =>
      let Q : Finset (Fin len) := slotReads qs
      ((PartialVec.restrict d.1 Q, B.1.vc.opening Q td.1),
        honestOpenings tail B.2 v d.2 td.2 (qs.filterMap Sum.getRight?))
  | .challenge _ tail, B, ⟨_, v⟩, d, td, qs => honestOpenings tail B v d td qs

/-- Compare every answer domain with the distinct positions read in its slot. -/
def exactDomains : (s : Schedule) → (B : Schemes X Y s) → (v : ViewTranscript s.toOracle) →
    Openings s B → List (oracleMessageBundle s.toOracle v.path).Query → Bool
  | .done, _, _, _, _ => true
  | .message _ tail, B, ⟨_, v⟩, t, qs => exactDomains tail B v t qs
  | .oracle _ _ tail, B, ⟨_, v⟩, t, qs =>
      decide (t.1.1.dom = slotReads qs) &&
        exactDomains tail B.2 v t.2 (qs.filterMap Sum.getRight?)
  | .challenge _ tail, B, ⟨_, v⟩, t, qs => exactDomains tail B v t qs

/-- Answer the decision's oracle message queries from the terminal message. A read of a position
without an answer returns `none`. -/
def openedAnswers : (s : Schedule) → (B : Schemes X Y s) → (v : ViewTranscript s.toOracle) →
    Openings s B → QueryImpl (oracleMessageBundle s.toOracle v.path).spec Option
  | .done, _, _, _ => ⟨fun q => q.elim⟩
  | .message _ tail, B, ⟨_, v⟩, t => openedAnswers tail B v t
  | .oracle _ _ tail, B, ⟨_, v⟩, t => ⟨fun
      | .inl i => t.1.1 i
      | .inr q => openedAnswers tail B.2 v t.2 q⟩
  | .challenge _ tail, B, ⟨_, v⟩, t => openedAnswers tail B v t

/-- Check every batch of the terminal message against the commitment of its slot. Every slot is
checked, and the result is the conjunction. -/
def checkOpenings : (s : Schedule) → (B : Schemes X Y s) → Commitments s B → Openings s B →
    OracleComp (X →ₒ Y) Bool
  | .done, _, _, _ => pure true
  | .message _ tail, B, cm, t => checkOpenings tail B cm t
  | .oracle _ _ tail, B, cm, t => do
      let b ← B.1.vc.check cm.1 t.1.1 t.1.2
      let b' ← checkOpenings tail B.2 cm.2 t.2
      pure (b && b')
  | .challenge _ tail, B, cm, t => checkOpenings tail B cm t

/-- The hash query budget of `checkOpenings` on a terminal message: the sum over the slots of the
check cost at the number of answered positions. -/
def openingsCost : (s : Schedule) → (B : Schemes X Y s) → Openings s B → ℕ
  | .done, _, _ => 0
  | .message _ tail, B, t => openingsCost tail B t
  | .oracle _ _ tail, B, t => B.1.checkCost t.1.1.dom.card + openingsCost tail B.2 t.2
  | .challenge _ tail, B, t => openingsCost tail B t

/-- The hash query budget of `checkOpenings` on the honest terminal message for the reads `qs`.
It is the sum over the slots of the check cost at the number of distinct positions read. -/
def readsCost : (s : Schedule) → (B : Schemes X Y s) → (v : ViewTranscript s.toOracle) →
    List (oracleMessageBundle s.toOracle v.path).Query → ℕ
  | .done, _, _, _ => 0
  | .message _ tail, B, ⟨_, v⟩, qs => readsCost tail B v qs
  | .oracle _ _ tail, B, ⟨_, v⟩, qs =>
      B.1.checkCost (slotReads qs).card + readsCost tail B.2 v (qs.filterMap Sum.getRight?)
  | .challenge _ tail, B, ⟨_, v⟩, qs => readsCost tail B v qs

/-! ### The compiled reduction -/

section Transform

variable {StmtIn WitIn StmtOut WitOut : Type} {inputOracles : OracleBundle}

/-- Answer the decision's queries: input oracle queries from the input data `data`, and oracle
message queries from the terminal message `t`. -/
def replayImpl (s : Schedule) (B : Schemes X Y s) (data : inputOracles.Data)
    (v : ViewTranscript s.toOracle) (t : Openings s B) :
    QueryImpl (pathBundle inputOracles s.toOracle v.path).spec Option :=
  ⟨fun
    | .inl q => some (inputOracles.answer data q)
    | .inr q => openedAnswers s B v t q⟩

/-- The source decision replayed on the terminal message. The result is `none` when the decision
reads a position that `t` does not answer, and otherwise `some` of the decision's verdict. -/
def replay (s : Schedule) (B : Schemes X Y s)
    (V : OracleVerifier s.toOracle StmtIn StmtOut inputOracles .empty) (stmt : StmtIn)
    (data : inputOracles.Data) (v : ViewTranscript s.toOracle) (t : Openings s B) :
    Option (Option StmtOut) :=
  simulateQ (replayImpl s B data v t) (V.verify stmt v).run

/-- Replay once with logging. Refuse surplus answers before making any hash query. -/
def checkedReplay (s : Schedule) (B : Schemes X Y s)
    (V : OracleVerifier s.toOracle StmtIn StmtOut inputOracles .empty) (stmt : StmtIn)
    (data : inputOracles.Data) (v : ViewTranscript s.toOracle) (t : Openings s B) :
    Option StmtOut := do
  let (result, log) ← simulateQ (replayImpl s B data v t) (V.verify stmt v).run.withQueryLog
  if exactDomains s B v t (messageReads log) then result else none

/-- Replay the decision and compare the domains before checking the batch proofs.
A failed replay, a source rejection or a domain mismatch costs no hash queries. -/
def verifier (s : Schedule) (B : Schemes X Y s)
    (V : OracleVerifier s.toOracle StmtIn StmtOut inputOracles .empty) :
    Verifier (X →ₒ Y) (targetProtocol s B) (StmtIn × inputOracles.Data) StmtOut where
  verify stmt tr := OptionT.mk do
    let r := splitTranscript s B tr
    match checkedReplay s B V stmt.1 stmt.2 r.1 r.2.2 with
    | none => pure none
    | some out =>
      let ok ← checkOpenings s B r.2.1 r.2.2
      pure (if ok then some out else none)

/-- The honest terminal message of a source run: run the decision on the honest data, log its
reads, and open the distinct positions read in each slot. -/
def honestTerminal (s : Schedule) (B : Schemes X Y s)
    (V : OracleVerifier s.toOracle StmtIn StmtOut inputOracles .empty) (stmt : StmtIn)
    (data : inputOracles.Data) (tr : OracleTranscript s.toOracle) (td : Trapdoors s B) :
    Openings s B :=
  honestOpenings s B (toView s.toOracle tr) (viewMessages s.toOracle tr) td
    (messageReads (V.verifyWithLog stmt (toView s.toOracle tr)
      (data, viewMessages s.toOracle tr)).2)

/-- The compiled reduction. The prover runs the source prover, commits to each oracle message,
and ends with the honest terminal message. The verifier is `BCS.verifier`. The input oracle data
is part of the compiled statement. -/
def reduction (s : Schedule) (B : Schemes X Y s)
    (R : OracleReduction s.toOracle StmtIn inputOracles WitIn StmtOut .empty WitOut) :
    Reduction (X →ₒ Y) (targetProtocol s B) (StmtIn × inputOracles.Data) WitIn StmtOut
      WitOut where
  prover stmt wit := compileProver s B (fun tr td out =>
    pure (honestTerminal s B R.verifier stmt.1 stmt.2 tr td, out.1.1, out.2))
    (R.prover stmt.1 stmt.2 wit)
  verifier := verifier s B R.verifier

end Transform

end BCS

end Interactive
