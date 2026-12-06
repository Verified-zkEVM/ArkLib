/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import ArkLib.Interactive.Security.RoundByRound.Prefix
public import VCVio.OracleComp.QueryTracking.RandomOracle.FreshQuery

/-!
# The state-restoration experiment

State restoration models what a prover can do once the challenges come from a hash function, as
in the Fiat–Shamir transform. The prover can query the hash at any partial transcript. It can
therefore rewind the verifier to an earlier round and try a new message. The papers' theorem is
that round-by-round knowledge soundness with error `ε` per round gives knowledge soundness against
such a prover with error `(Q + k) · ε`, for `Q` hash queries and `k` rounds
(`StateRestoration/KnowledgeSoundness.lean`). This file defines the experiment.

## The game

* **Protocol.** A fixed-round oracle protocol (`protocol rounds`): each round is an oracle
  message followed by a challenge, and the shape never depends on a message or a challenge.
* **Challenges.** Every challenge is the answer of one cached random oracle at a salted key. A key
  holds the input and every prover message and salt up to its round, but no earlier challenge.
* **Adversary.** It queries the oracle adaptively, then selects an input, the messages and salts,
  and an output witness. Completion reads the challenges of that selection from the same oracle.
* **Verdict.** The verifier's decision has no ambient oracle, and its oracle queries are answered
  from the input data and the transcript's messages. Its verdict is therefore a value of the
  completed transcript (`verdict`, `closedVerdict`), and the game returns it
  (`verificationGame_eq`, `closedVerificationGame_eq`).

The game agrees with an ordinary run: `OracleVerifier.run` with the prover that sends the selected
messages (`scriptedProver`) and challenges answered from the completed transcript
(`recordedAnswers`) returns the game's transcript and verdict (`run_scriptedProver`,
`closedVerificationGame_eval_run`).

Each key determines a receiver cursor (`keySpine`) and the prefix of moves reaching it
(`keyHistory`), read from an answer table. Changing the answer at the key itself does not change
that prefix (`keyHistory_update`).

## References

The game is the salted state-restoration game of [ChiesaYogev2024] (Definition 23.2.1) and of WARP
(Definitions B.1 and B.2). The knowledge event follows the straight-line knowledge experiment of
[ChiesaYogev2024] (Definition 23.2.3), with extraction walking backwards from the adversary's
output witness as in WARP's Construction B.5. The bound `(Q + rounds.length) * error` corresponds
to [ChiesaYogev2024] Theorem 31.3.1 and WARP's Theorem B.4. The game uses one cached dependent
table in place of the papers' per-round random functions. The port record
(`docs/design/interaction-layer/state-restoration-disposition.md`) gives the detailed
correspondence.

* [Chiesa, A., and Yogev, E., *Building Cryptographic Proofs from Hash Functions*][ChiesaYogev2024]
* [Bünz, B., Chiesa, A., Fenzi, G., and Wang, W., *Linear time accumulation
    schemes*][BCFW25]
-/

@[expose] public section

namespace Interactive.StateRestoration

open Interaction
open PFunctor FreeM Interaction.TwoParty.Lens OracleComp OracleSpec Oracle

/-- One round: an oracle message with its query interface, then a uniform public challenge. -/
structure Round where
  /-- The prover's oracle message. -/
  Message : Type
  /-- The verifier's public challenge. -/
  Challenge : Type
  /-- The query interface of the oracle message. -/
  interface : OracleInterface Message
  /-- The uniform sampler of the challenge alphabet. -/
  sampleChallenge : SampleableType Challenge

attribute [instance] Round.sampleChallenge

/-- The protocol: each round is an oracle message followed by its public challenge. -/
def protocol : List Round → OracleProtocol
  | [] => .pure ⟨⟩
  | round :: rounds => .liftBind (.oracle round.Message round.interface)
      (fun _ => .liftBind (.challenge round.Challenge) (fun _ => protocol rounds))

/-- Salted keys encode their round by their depth, and retain each message and salt through that
round. No verifier challenge is part of a key. -/
@[reducible] def Key (Input Salt : Type) : List Round → Type
  | [] => Empty
  | round :: rounds => (Input × round.Message × Salt) ⊕
      (round.Message × Salt × Key Input Salt rounds)

namespace Key

variable {Input Salt : Type}

/-- The first-round key for this input, prover message and salt. -/
@[match_pattern, reducible] def here {round : Round} {rounds : List Round}
    (z : Input) (message : round.Message) (salt : Salt) : Key Input Salt (round :: rounds) :=
  Sum.inl ⟨z, message, salt⟩

/-- A later-round key, retaining this first prover message and salt. -/
@[match_pattern, reducible] def later {round : Round} {rounds : List Round}
    (message : round.Message) (salt : Salt) (key : Key Input Salt rounds) :
    Key Input Salt (round :: rounds) := Sum.inr ⟨message, salt, key⟩

/-- The input recorded in a key. -/
def input : {rounds : List Round} → Key Input Salt rounds → Input
  | [], key => nomatch key
  | _ :: _, .inl (z, _, _) => z
  | _ :: _, .inr (_, _, key) => key.input

/-- The challenge alphabet of the key's round. -/
@[reducible] def Challenge : {rounds : List Round} → Key Input Salt rounds → Type
  | [], key => nomatch key
  | round :: _, .inl _ => round.Challenge
  | _ :: _, .inr (_, _, key) => key.Challenge

/-- The rounds after the key's round. -/
@[reducible] def remaining : {rounds : List Round} → Key Input Salt rounds → List Round
  | [], key => nomatch key
  | _ :: rounds, .inl _ => rounds
  | _ :: _, .inr (_, _, key) => key.remaining

/-- A key's challenge alphabet has its round's uniform sampler. -/
instance instSampleableType {rounds : List Round} (key : Key Input Salt rounds) :
    SampleableType key.Challenge := by
  induction rounds with
  | nil => exact key.elim
  | cons round rounds ih =>
      cases key with
      | inl _ => exact round.sampleChallenge
      | inr data => exact ih data.2.2

end Key

/-- A complete answer table of the restoration oracle. -/
abbrev Table (Input Salt : Type) (rounds : List Round) :=
  (key : Key Input Salt rounds) → key.Challenge

/-- The prover messages and salts selected by a restoration adversary. -/
def Messages (Salt : Type) : List Round → Type
  | [] => PUnit
  | round :: rounds => round.Message × Salt × Messages Salt rounds

/-- The restoration oracle answers each salted key with a challenge of its round. -/
abbrev oracleSpec (Input Salt : Type) (rounds : List Round) :
    OracleSpec (Key Input Salt rounds) :=
  OracleSpec.ofFn Key.Challenge

variable {Input Salt W : Type}

/-- Route a key of the remaining rounds through the retained first message and salt. -/
@[simps]
def prependQuery {round : Round} {rounds : List Round} (message : round.Message) (salt : Salt) :
    QueryImpl (oracleSpec Input Salt rounds)
      (OracleComp (oracleSpec Input Salt (round :: rounds))) where
  toFun key := liftM ((oracleSpec Input Salt (round :: rounds)).query (Key.later message salt key))

/-- Complete the selected messages to a transcript, reading every challenge from the oracle. -/
def complete : (rounds : List Round) → Input → Messages Salt rounds →
    OracleComp (oracleSpec Input Salt rounds) (Generic.Transcript oracleRoles (protocol rounds))
  | [], _, _ => pure ⟨⟩
  | round :: rounds, z, (message, salt, messages) => do
      let challenge ← liftM ((oracleSpec Input Salt (round :: rounds)).query
        (Key.here z message salt))
      let tr ← simulateQ (prependQuery message salt) (complete rounds z messages)
      pure ⟨message, ⟨challenge, tr⟩⟩

/-- Completion makes one query per round. -/
theorem complete_queryBound (rounds : List Round) (z : Input) (messages : Messages Salt rounds) :
    IsTotalQueryBound (complete rounds z messages) rounds.length := by
  induction rounds with
  | nil => trivial
  | cons round rounds ih =>
      rcases messages with ⟨message, salt, messages⟩
      simp only [complete, List.length_cons, isTotalQueryBound_query_bind_iff, Nat.add_sub_cancel]
      refine ⟨by omega, fun challenge => ?_⟩
      have h := (ih messages).simulateQ_of_step_le (step := 1)
        (fun key => show IsTotalQueryBound
          (prependQuery (Input := Input) (rounds := rounds) message salt key) 1 from by
            change IsTotalQueryBound
              (liftM ((oracleSpec Input Salt (round :: rounds)).query
                (Key.later message salt key)) >>= pure) 1
            exact ⟨by omega, fun _ => trivial⟩)
      have hb := isTotalQueryBound_bind h (fun tr => show IsTotalQueryBound
        (pure (⟨message, ⟨challenge, tr⟩⟩ : Generic.Transcript oracleRoles (protocol (round ::
          rounds))) :
          OracleComp (oracleSpec Input Salt (round :: rounds)) _) 0 from trivial)
      simp only [Nat.mul_one, Nat.add_zero] at hb
      exact hb

/-- The transcript completed from a complete answer table. -/
def completedPath : (rounds : List Round) → Input → Messages Salt rounds →
    Table Input Salt rounds → Generic.Transcript oracleRoles (protocol rounds)
  | [], _, _, _ => ⟨⟩
  | _ :: rounds, z, (message, salt, messages), table =>
      ⟨message, ⟨table (Key.here z message salt),
        completedPath rounds z messages (fun q => table (Key.later message salt q))⟩⟩

/-- The keys completion queries, in order. -/
def completionKeys : (rounds : List Round) → Input → Messages Salt rounds →
    List (Key Input Salt rounds)
  | [], _, _ => []
  | _ :: rounds, z, (message, salt, messages) =>
      Key.here z message salt :: (completionKeys rounds z messages).map (Key.later message salt)

/-- Completion against a complete answer table returns the completed path. -/
theorem complete_eval (rounds : List Round) (z : Input) (messages : Messages Salt rounds)
    (table : Table Input Salt rounds) :
    evalWithAnswerFn (QueryImpl.ofFn table) (complete rounds z messages) =
      completedPath rounds z messages table := by
  induction rounds with
  | nil => rfl
  | cons round rounds ih =>
      rcases messages with ⟨message, salt, messages⟩
      simp only [complete, evalWithAnswerFn_bind, evalWithAnswerFn_liftM_query,
        QueryImpl.ofFn_apply, evalWithAnswerFn_simulateQ, prependQuery, completedPath]
      exact congrArg (fun tr => (⟨message, ⟨table (Key.here z message salt), tr⟩⟩ :
          Generic.Transcript oracleRoles (protocol (round :: rounds))))
        (ih messages (fun q => table (Key.later message salt q)))

/-- The keys of completion's query log against a table are `completionKeys`. -/
theorem complete_log_keys (rounds : List Round) (z : Input) (messages : Messages Salt rounds)
    (table : Table Input Salt rounds) :
    (tableQueryLog (complete rounds z messages) table).map Sigma.fst =
      completionKeys rounds z messages := by
  induction rounds with
  | nil => exact congrArg (List.map Sigma.fst) (tableQueryLog_pure _ table)
  | cons round rounds ih =>
      rcases messages with ⟨message, salt, messages⟩
      simp only [complete, tableQueryLog_bind, tableQueryLog_simulateQ, prependQuery,
        evalWithAnswerFn_liftM_query, QueryImpl.ofFn_apply, tableQueryLog_query,
        List.singleton_append, List.map_cons, ← List.map_eq_flatMap, completionKeys]
      erw [tableQueryLog_pure, List.append_nil]
      congr 1
      simpa only [List.flatMap_singleton, List.map_map, Function.comp_def] using
        congrArg (List.map (Key.later message salt))
          (ih messages (fun q => table (Key.later message salt q)))

/-- Every key completion queries records the selected input. -/
theorem completionKeys_input (rounds : List Round) (z : Input) (messages : Messages Salt rounds)
    (key : Key Input Salt rounds) (hkey : key ∈ completionKeys rounds z messages) :
    key.input = z := by
  induction rounds with
  | nil => exact key.elim
  | cons round rounds ih =>
      rcases messages with ⟨message, salt, messages⟩
      rcases List.mem_cons.mp hkey with h | h
      · subst key; rfl
      · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp h
        exact ih messages q hq

/-- Run the adaptive adversary, then complete its selection with the same oracle. -/
def restoredExecution (rounds : List Round)
    (adversary : OracleComp (oracleSpec Input Salt rounds) (Input × Messages Salt rounds × W)) :
    OracleComp (oracleSpec Input Salt rounds)
      (Input × Generic.Transcript oracleRoles (protocol rounds) × W) := do
  let (z, messages, witness) ← adversary
  let tr ← complete rounds z messages
  pure (z, tr, witness)

/-- The adversary's `Q` queries and completion together make at most `Q + rounds.length`. -/
theorem restoredExecution_queryBound (rounds : List Round)
    (adversary : OracleComp (oracleSpec Input Salt rounds) (Input × Messages Salt rounds × W))
    (Q : ℕ) (bounded : IsTotalQueryBound adversary Q) :
    IsTotalQueryBound (restoredExecution rounds adversary) (Q + rounds.length) := by
  apply isTotalQueryBound_bind bounded
  rintro ⟨z, messages, witness⟩
  have h := isTotalQueryBound_bind (complete_queryBound rounds z messages)
    (fun tr => show IsTotalQueryBound
      (pure (z, tr, witness) : OracleComp (oracleSpec Input Salt rounds) _) 0 from trivial)
  simpa only [Nat.add_zero] using h

/-- Against a table, the restored execution returns the adversary's selection, completed. -/
theorem restoredExecution_eval (rounds : List Round)
    (adversary : OracleComp (oracleSpec Input Salt rounds) (Input × Messages Salt rounds × W))
    (table : Table Input Salt rounds) :
    evalWithAnswerFn (QueryImpl.ofFn table) (restoredExecution rounds adversary) =
      let r := evalWithAnswerFn (QueryImpl.ofFn table) adversary
      (r.1, completedPath rounds r.1 r.2.1 table, r.2.2) := by
  simp only [restoredExecution, evalWithAnswerFn_bind, evalWithAnswerFn_pure, complete_eval]

/-! ### Keys as receiver prefixes -/

/-- The receiver cursor at the challenge of a key's round. -/
def keySpine : {rounds : List Round} → (key : Key Input Salt rounds) →
    Cursor.Spine (protocol rounds)
      (.liftBind (OraclePos.challenge key.Challenge) (fun _ => protocol key.remaining))
  | [], key => nomatch key
  | _ :: _, .inl _ => .down ⟨⟩ (.root _)
  | _ :: _, .inr (_, _, key) => .down ⟨⟩ (.down ⟨⟩ (keySpine key))

/-- The full moves reaching a key's challenge: the key's messages and the table's answers at the
key's strict ancestors. -/
def keyHistory : {rounds : List Round} → (key : Key Input Salt rounds) →
    Table Input Salt rounds → PartialTranscriptAt oracleRoles (keySpine key)
  | [], key, _ => nomatch key
  | _ :: _, .inl (_, message, _), _ => ⟨⟨message, rfl⟩, ⟨⟩⟩
  | _ :: _, .inr (message, salt, key), table =>
      ⟨⟨message, rfl⟩, ⟨⟨table (Key.here key.input message salt), rfl⟩,
        keyHistory key (fun q => table (Key.later message salt q))⟩⟩

/-- Changing the answer at a key leaves the prefix reaching that key unchanged. -/
theorem keyHistory_update : {rounds : List Round} → [DecidableEq (Key Input Salt rounds)] →
    (key : Key Input Salt rounds) → (table : Table Input Salt rounds) → (value : key.Challenge) →
    keyHistory key (Function.update table key value) = keyHistory key table
  | [], _, key, _, _ => key.elim
  | _ :: _, _, .inl _, _, _ => rfl
  | round :: rounds, _, .inr (message, salt, key), table, value => by
    let : DecidableEq (Key Input Salt rounds) := Classical.decEq _
    have hhere : Function.update table (Key.later message salt key) value
        (Key.here key.input message salt) = table (Key.here key.input message salt) :=
      Function.update_of_ne (by simp [Key.here, Key.later]) _ _
    have htable : (fun q => Function.update table (Key.later message salt key) value
          (Key.later message salt q)) =
        Function.update (fun q => table (Key.later message salt q)) key value := by
      funext q
      by_cases hq : q = key
      · subst q
        simp
      · simp [Function.update_of_ne hq, Function.update_of_ne
          (show Key.later message salt q ≠ Key.later message salt key by
            simpa [Key.later] using hq)]
    change (⟨⟨message, rfl⟩, ⟨⟨Function.update table (Key.later message salt key) value
        (Key.here key.input message salt), rfl⟩,
        keyHistory key (fun q => Function.update table (Key.later message salt key) value
          (Key.later message salt q))⟩⟩ :
        PartialTranscriptAt oracleRoles (keySpine (rounds := round :: rounds)
          (Key.later message salt key))) =
      ⟨⟨message, rfl⟩, ⟨⟨table (Key.here key.input message salt), rfl⟩,
        keyHistory key (fun q => table (Key.later message salt q))⟩⟩
    rw [hhere, htable, keyHistory_update key]

/-! ### Uniform challenges -/

/-- Every challenge node of the protocol has its round's uniform sampler. -/
@[instance_reducible]
def sampleableChallenge : (rounds : List Round) →
    (c : ChallengeNode oracleRoles (protocol rounds)) →
      SampleableType (challengeSpec oracleRoles (protocol rounds) c)
  | [], ⟨n, _⟩ => n.elim
  | _ :: _, ⟨.inl _, h⟩ => nomatch h
  | round :: _, ⟨.inr ⟨_, .inl _⟩, _⟩ => round.sampleChallenge
  | _ :: rounds, ⟨.inr ⟨_, .inr ⟨_, n⟩⟩, h⟩ => sampleableChallenge rounds ⟨n, h⟩

/-- The uniform challenge implementation of the protocol. -/
def uniformDraw (rounds : List Round) :
    QueryImpl (challengeSpec oracleRoles (protocol rounds)) ProbComp :=
  @challengeQueryImpl _ oracleRoles (protocol rounds) (sampleableChallenge rounds)

/-- The same local error at every challenge node. -/
def uniformEps (rounds : List Round) (error : ENNReal) :
    ChallengeNode oracleRoles (protocol rounds) → ENNReal := fun _ => error

/-- The challenge node of a key's round. -/
def keyNode {rounds : List Round} (key : Key Input Salt rounds) :
    ChallengeNode oracleRoles (protocol rounds) :=
  spineChallenge oracleRoles (keySpine key) rfl

/-- At a key's cursor the uniform draw samples the key's challenge alphabet uniformly. -/
theorem sampleAt_keySpine : {rounds : List Round} → (key : Key Input Salt rounds) →
    sampleAt oracleRoles (uniformDraw rounds) (keySpine key) rfl = ($ᵗ key.Challenge)
  | [], key => key.elim
  | _ :: _, .inl _ => LawfulFunctor.id_map _
  | _ :: _, .inr (_, _, key) => sampleAt_keySpine key

/-! ### The verifier on the completed transcript -/

section Outcome

variable {protocol : OracleProtocol} {I : Type} {StmtIn : Type} {A : I → Type}
  {StmtOut : Path protocol → Type} {Oᵢ : ∀ i, OracleInterface (A i)}
  {outputOracles : Path protocol → OracleBundle}

/-- The decision of a verifier with no ambient oracle on a completed transcript. Bundle queries
are answered from the input data and the transcript's oracle messages. -/
def verdict (V : OracleVerifier []ₒ protocol StmtIn StmtOut (.ofIndexed A Oᵢ) outputOracles)
    (stmt : StmtIn × (∀ i, A i)) (tr : Generic.Transcript oracleRoles protocol) : Option
      (StmtOut tr.path) :=
  evalWithAnswerFn ⟨fun q => PEmpty.elim q⟩
    (V.decideWith stmt.1 tr.path (toView _ tr)
      (stmt.2, oracleMessages _ tr))

/-- The accepted statement with the output oracle data computed from the same transcript. -/
def closedVerdict (V : OracleVerifier []ₒ protocol StmtIn StmtOut (.ofIndexed A Oᵢ) outputOracles)
    (stmt : StmtIn × (∀ i, A i)) (tr : Generic.Transcript oracleRoles protocol) :
    Option (StmtOut tr.path ×
      ((outputOracles tr.path).Data)) :=
  (verdict V stmt tr).map fun t =>
    (t, (V.outputMap stmt.1 tr.path (toView _ tr)).f
      (stmt.2, oracleMessages _ tr))

end Outcome

section Verifier

variable {rounds : List Round} {I StmtIn : Type} {A : I → Type}
  {StmtOut : Path (protocol rounds) → Type} {Oᵢ : ∀ i, OracleInterface (A i)}
  {outputOracles : Path (protocol rounds) → OracleBundle}

/-- The state-restoration game: the adversary queries the oracle and selects a statement, messages
and salts and an output witness; completion reads the challenges from the same oracle; the
verifier decides on the completed transcript. -/
def verificationGame (V : OracleVerifier []ₒ (protocol rounds) StmtIn StmtOut (.ofIndexed A Oᵢ)
    outputOracles)
    (adversary : OracleComp (oracleSpec (StmtIn × (∀ i, A i)) Salt rounds)
      ((StmtIn × (∀ i, A i)) × Messages Salt rounds × W)) :
    OracleComp (oracleSpec (StmtIn × (∀ i, A i)) Salt rounds)
      ((StmtIn × (∀ i, A i)) × (tr : Generic.Transcript oracleRoles (protocol rounds)) ×
        Option (StmtOut tr.path) × W) := do
  let (stmt, messages, witness) ← adversary
  let tr ← complete rounds stmt messages
  pure ⟨stmt, tr, verdict V stmt tr, witness⟩

/-- The game with the output oracle data of the accepted statement. -/
def closedVerificationGame (V : OracleVerifier []ₒ (protocol rounds) StmtIn StmtOut (.ofIndexed A
    Oᵢ) outputOracles)
    (adversary : OracleComp (oracleSpec (StmtIn × (∀ i, A i)) Salt rounds)
      ((StmtIn × (∀ i, A i)) × Messages Salt rounds × W)) :
    OracleComp (oracleSpec (StmtIn × (∀ i, A i)) Salt rounds)
      ((StmtIn × (∀ i, A i)) × (tr : Generic.Transcript oracleRoles (protocol rounds)) ×
        Option (OracleVerifier.Output StmtOut outputOracles tr.path) × W) :=
  do
  let (stmt, messages, witness) ← adversary
  let tr ← complete rounds stmt messages
  pure ⟨stmt, tr, closedVerdict V stmt tr, witness⟩

/-- The game returns the verifier's verdict on the restored execution. -/
theorem verificationGame_eq (V : OracleVerifier []ₒ (protocol rounds) StmtIn StmtOut (.ofIndexed A
    Oᵢ) outputOracles)
    (adversary : OracleComp (oracleSpec (StmtIn × (∀ i, A i)) Salt rounds)
      ((StmtIn × (∀ i, A i)) × Messages Salt rounds × W)) :
    verificationGame V adversary =
      (fun r => (⟨r.1, r.2.1, verdict V r.1 r.2.1, r.2.2⟩ :
        (StmtIn × (∀ i, A i)) × (tr : Generic.Transcript oracleRoles (protocol rounds)) ×
          Option (StmtOut tr.path) × W)) <$>
        restoredExecution rounds adversary := by
  simp only [verificationGame, restoredExecution, _root_.map_bind, LawfulApplicative.map_pure]

/-- The closed game returns the verifier's closed verdict on the restored execution. -/
theorem closedVerificationGame_eq
    (V : OracleVerifier []ₒ (protocol rounds) StmtIn StmtOut (.ofIndexed A Oᵢ) outputOracles)
    (adversary : OracleComp (oracleSpec (StmtIn × (∀ i, A i)) Salt rounds)
      ((StmtIn × (∀ i, A i)) × Messages Salt rounds × W)) :
    closedVerificationGame V adversary =
      (fun r => (⟨r.1, r.2.1, closedVerdict V r.1 r.2.1, r.2.2⟩ :
        (StmtIn × (∀ i, A i)) × (tr : Generic.Transcript oracleRoles (protocol rounds)) ×
          Option (OracleVerifier.Output StmtOut outputOracles tr.path) × W)) <$>
        restoredExecution rounds adversary := by
  simp only [closedVerificationGame, restoredExecution, _root_.map_bind, LawfulApplicative.map_pure]

/-- Against a complete table, the plain game completes the adversary's selected transcript. -/
theorem verificationGame_eval
    (V : OracleVerifier []ₒ (protocol rounds) StmtIn StmtOut (.ofIndexed A Oᵢ) outputOracles)
    (adversary : OracleComp (oracleSpec (StmtIn × (∀ i, A i)) Salt rounds)
      ((StmtIn × (∀ i, A i)) × Messages Salt rounds × W))
    (table : Table (StmtIn × (∀ i, A i)) Salt rounds) :
    evalWithAnswerFn (QueryImpl.ofFn table) (verificationGame V adversary) =
      let selection := evalWithAnswerFn (QueryImpl.ofFn table) adversary
      let tr := completedPath rounds selection.1 selection.2.1 table
      ⟨selection.1, tr, verdict V selection.1 tr, selection.2.2⟩ := by
  rw [verificationGame_eq, evalWithAnswerFn_map, restoredExecution_eval]

/-- Against a complete table, the closed game keeps the dependent claim at the completed path. -/
theorem closedVerificationGame_eval
    (V : OracleVerifier []ₒ (protocol rounds) StmtIn StmtOut (.ofIndexed A Oᵢ) outputOracles)
    (adversary : OracleComp (oracleSpec (StmtIn × (∀ i, A i)) Salt rounds)
      ((StmtIn × (∀ i, A i)) × Messages Salt rounds × W))
    (table : Table (StmtIn × (∀ i, A i)) Salt rounds) :
    evalWithAnswerFn (QueryImpl.ofFn table) (closedVerificationGame V adversary) =
      let selection := evalWithAnswerFn (QueryImpl.ofFn table) adversary
      let tr := completedPath rounds selection.1 selection.2.1 table
      ⟨selection.1, tr, closedVerdict V selection.1 tr, selection.2.2⟩ := by
  rw [closedVerificationGame_eq, evalWithAnswerFn_map, restoredExecution_eval]

end Verifier

/-! ### Running the scripted prover against recorded challenges

The game evaluates the verifier's verdict on a completed transcript; it runs no parties. The
correspondence below runs the parties through `OracleVerifier.run`: the prover sends the selected
messages, and every challenge query is answered from a recorded transcript. When that transcript
carries the selected messages, the run returns it together with the closed verdict
(`run_scriptedProver`). Instantiated with the transcript completed against an answer table, the
run returns the game's transcript and verdict (`closedVerificationGame_eval_run`). -/

section Replay

/-- The prover that sends the selected messages and makes no query. Salts are not sent. -/
def scriptedProver {ι : Type} {ambient : OracleSpec ι} :
    (rounds : List Round) → Messages Salt rounds →
      Generic.Prover oracleRoles ambient (protocol rounds) (fun _ => PUnit)
  | [], _ => (pure ⟨⟩ : OracleComp ambient PUnit)
  | _ :: rounds, (message, _, messages) =>
      pure ⟨message, pure fun _ => scriptedProver rounds messages⟩

/-- Each challenge node is answered with the recorded challenge of the node's round. The protocol
shape does not depend on moves, so the round is the node's depth. -/
def recordedChallenges : (rounds : List Round) → Generic.Transcript oracleRoles (protocol rounds) →
    QueryImpl (challengeSpec oracleRoles (protocol rounds)) Id
  | [], _ => ⟨fun | ⟨n, _⟩ => n.elim⟩
  | _ :: rounds, ⟨_, ⟨c, tr⟩⟩ => ⟨fun
    | ⟨.inl _, h⟩ => nomatch h
    | ⟨.inr ⟨_, .inl _⟩, _⟩ => c
    | ⟨.inr ⟨_, .inr ⟨_, n⟩⟩, h⟩ => recordedChallenges rounds tr ⟨n, h⟩⟩

/-- The answers of a run without ambient oracle: every challenge is read from the recorded
transcript. -/
@[simps]
def recordedAnswers (rounds : List Round) (tr : Generic.Transcript oracleRoles (protocol rounds)) :
    QueryImpl (([]ₒ : OracleSpec.{0, 0} PEmpty) + challengeSpec oracleRoles (protocol rounds))
      Id where
  toFun
  | .inl q => PEmpty.elim q
  | .inr c => recordedChallenges rounds tr c

/-- A transcript carries the selected messages. -/
def MatchesMessages : (rounds : List Round) → Messages Salt rounds →
    Generic.Transcript oracleRoles (protocol rounds) → Prop
  | [], _, _ => True
  | _ :: rounds, (message, _, messages), ⟨sent, ⟨_, tr⟩⟩ =>
      message = sent ∧ MatchesMessages rounds messages tr

/-- The transcript completed from a selection carries its messages. -/
theorem completedPath_matchesMessages : (rounds : List Round) → (z : Input) →
    (messages : Messages Salt rounds) → (table : Table Input Salt rounds) →
    MatchesMessages rounds messages (completedPath rounds z messages table)
  | [], _, _, _ => trivial
  | _ :: rounds, z, (_, _, messages), _ =>
      ⟨rfl, completedPath_matchesMessages rounds z messages _⟩

/-- Every transcript in the open completion program's support carries the selected messages.
The statement requires no consistent answer table. -/
theorem complete_support_matches (rounds : List Round) (z : Input)
    (messages : Messages Salt rounds) (tr : Generic.Transcript oracleRoles (protocol rounds))
    (supported : tr ∈ support (complete rounds z messages)) :
    MatchesMessages rounds messages tr := by
  induction rounds with
  | nil => trivial
  | cons round rounds ih =>
      rcases messages with ⟨message, salt, messages⟩
      simp only [complete] at supported
      obtain ⟨challenge, _, hs⟩ := OracleComp.mem_support_bind_peel _ _ supported
      obtain ⟨tail, htail, hpure⟩ := OracleComp.mem_support_bind_peel _ _ hs
      have same := OracleComp.eq_of_mem_support_pure _ hpure
      subst tr
      exact ⟨rfl, ih messages tail (support_simulateQ_subset _ _ htail)⟩

/-- Interpreting the scripted prover's first move leaves a pure send of its first message. -/
private theorem simulate_scriptedProver_cons {ι κ : Type} {ambient : OracleSpec ι}
    {spec : OracleSpec κ} (impl : QueryImpl ambient (OracleComp spec)) (round : Round)
    (rounds : List Round) (message : round.Message) (salt : Salt)
    (messages : Messages Salt rounds) :
    Generic.Prover.simulate impl (scriptedProver (ambient := ambient) (round :: rounds)
      (message, salt, messages)) =
      (pure ⟨message, pure fun _ => Generic.Prover.simulate impl
        (scriptedProver (ambient := ambient) rounds messages)⟩ : OracleComp spec _) := rfl

/-- Interpreting the scripted prover's moves leaves it the scripted prover. -/
theorem simulate_scriptedProver {ι κ : Type} {ambient : OracleSpec ι} {spec : OracleSpec κ}
    (impl : QueryImpl ambient (OracleComp spec)) : (rounds : List Round) →
    (messages : Messages Salt rounds) →
    Generic.Prover.simulate impl (scriptedProver (ambient := ambient) rounds messages) =
      scriptedProver rounds messages
  | [], _ => rfl
  | round :: rounds, (message, salt, messages) => by
    rw [simulate_scriptedProver_cons]
    exact congrArg (fun next : Generic.Prover oracleRoles spec (protocol rounds) (fun _ => PUnit) =>
      (pure ⟨message, pure fun _ => next⟩ : OracleComp spec
        ((_ : round.Message) × OracleComp spec (round.Challenge →
          Generic.Prover oracleRoles spec (protocol rounds) (fun _ => PUnit)))))
      (simulate_scriptedProver impl rounds messages)

/-- The runner at a challenge node: the focal party's receive step, then the counterpart draw. -/
private theorem run_challengeNode {m : Type → Type} [Monad m] [LawfulMonad m] (C : Type)
    (rest : OraclePoly.B (OraclePos.challenge C) → OracleProtocol)
    {OutP OutC : Generic.Transcript oracleRoles (.liftBind (OraclePos.challenge C) rest) → Type}
    (p : Focal oracleRoles m (.liftBind (OraclePos.challenge C) rest) OutP)
    (c : Counterpart oracleRoles m (.liftBind (OraclePos.challenge C) rest) OutC) :
    TwoParty.Lens.run (l := oracleRoles) (.liftBind (OraclePos.challenge C) rest) p c = (do
      let f ← (p : m ((x : Move oracleRoles (OraclePos.challenge C)) →
        Focal oracleRoles m (rest (oracleRoles.toFunB _ x)) (fun tr => OutP ⟨x, tr⟩)))
      let v ← (c : m ((x : Move oracleRoles (OraclePos.challenge C)) ×
        Counterpart oracleRoles m (rest (oracleRoles.toFunB _ x)) (fun tr => OutC ⟨x, tr⟩)))
      let r ← TwoParty.Lens.run (l := oracleRoles) (rest (oracleRoles.toFunB _ v.1)) (f v.1) v.2
      pure (⟨⟨v.1, r.1⟩, r.2.1, r.2.2⟩ : (tr : Generic.Transcript oracleRoles
        (.liftBind (OraclePos.challenge C) rest)) × OutP tr × OutC tr)) := by
  rw [run_node]
  rfl

/-- One round of the scripted run: the prover sends its message, the sampler draws at the first
challenge node, and the run continues on the remaining rounds with the shifted draws. -/
private theorem evalWithAnswerFn_run_scriptedProver_cons {κ : Type} {spec : OracleSpec κ}
    (answers : QueryImpl spec Id) (round : Round) (rounds : List Round)
    (message : round.Message) (salt : Salt) (messages : Messages Salt rounds)
    (draw : (c : ChallengeNode oracleRoles (protocol (round :: rounds))) →
      OracleComp spec (challengeSpec oracleRoles (protocol (round :: rounds)) c)) :
    evalWithAnswerFn answers (Interaction.TwoParty.Lens.run (protocol (round :: rounds))
      (scriptedProver (ambient := spec) (round :: rounds) (message, salt, messages))
      (sampler oracleRoles (protocol (round :: rounds)) draw)) =
      let x := evalWithAnswerFn answers
        (draw ⟨.inr ⟨oracleRoles.toFunB (.oracle round.Message round.interface) message, .inl ⟨⟩⟩,
          rfl⟩)
      let r := evalWithAnswerFn answers (Interaction.TwoParty.Lens.run (protocol rounds)
        (scriptedProver (ambient := spec) rounds messages)
        (sampler oracleRoles (protocol rounds) (fun c =>
          draw ⟨.inr ⟨oracleRoles.toFunB (.oracle round.Message round.interface) message,
            .inr ⟨oracleRoles.toFunB (.challenge round.Challenge) x, c.val⟩⟩, c.property⟩)))
      ⟨⟨message, ⟨x, r.1⟩⟩, r.2⟩ := by
  refine (congrArg (evalWithAnswerFn answers)
    (run_node (l := oracleRoles) (.oracle round.Message round.interface) _ _ _)).trans ?_
  change evalWithAnswerFn answers (step .sender _ _ _ _) = _
  simp only [step, Schedule.seq]
  have prover : scriptedProver (ambient := spec) (round :: rounds) (message, salt, messages) =
      pure ⟨message, pure fun _ => scriptedProver rounds messages⟩ := rfl
  have afterMessage : sampler oracleRoles (protocol (round :: rounds)) draw =
      pure (fun x => sampler oracleRoles
        (FreeM.liftBind (OraclePos.challenge round.Challenge) fun _ => protocol rounds :
          OracleProtocol)
        (fun c => draw ⟨.inr ⟨oracleRoles.toFunB (.oracle round.Message round.interface) x,
          c.val⟩, c.property⟩)) := rfl
  rw [prover, afterMessage]
  change evalWithAnswerFn answers (do
      let x ← TwoParty.Lens.run (l := oracleRoles) (OutP := fun _ => PUnit) (OutC := fun _ => PUnit)
        (FreeM.liftBind (OraclePos.challenge round.Challenge) fun _ => protocol rounds :
          OracleProtocol)
        (pure fun _ => scriptedProver (ambient := spec) rounds messages)
        (sampler oracleRoles
          (FreeM.liftBind (OraclePos.challenge round.Challenge) fun _ => protocol rounds :
            OracleProtocol)
          (fun c => draw ⟨.inr ⟨oracleRoles.toFunB (.oracle round.Message round.interface) message,
            c.val⟩, c.property⟩))
      pure (⟨⟨message, x.1⟩, x.2.1, x.2.2⟩ :
        (_ : Generic.Transcript oracleRoles (protocol (round :: rounds))) × PUnit × PUnit)) = _
  have atChallenge : sampler oracleRoles
      (FreeM.liftBind (OraclePos.challenge round.Challenge) fun _ => protocol rounds :
        OracleProtocol)
      (fun c => draw ⟨.inr ⟨oracleRoles.toFunB (.oracle round.Message round.interface) message,
        c.val⟩, c.property⟩) =
      (fun x => ⟨x, sampler oracleRoles (protocol rounds) (fun c =>
        draw ⟨.inr ⟨oracleRoles.toFunB (.oracle round.Message round.interface) message,
          .inr ⟨oracleRoles.toFunB (.challenge round.Challenge) x, c.val⟩⟩, c.property⟩)⟩) <$>
        draw ⟨.inr ⟨oracleRoles.toFunB (.oracle round.Message round.interface) message, .inl ⟨⟩⟩,
          rfl⟩ :=
    Functor.map_map _ _ _
  rw [run_challengeNode, atChallenge]
  simp only [evalWithAnswerFn_bind]
  erw [evalWithAnswerFn_map]
  rfl

/-- The scripted prover against draws whose answers are the recorded challenges of a transcript
carrying its messages returns that transcript. -/
theorem evalWithAnswerFn_run_scriptedProver {κ : Type} {spec : OracleSpec κ}
    (answers : QueryImpl spec Id) :
    (rounds : List Round) → (messages : Messages Salt rounds) →
    (tr : Generic.Transcript oracleRoles (protocol rounds)) → MatchesMessages rounds messages tr →
    (draw : (c : ChallengeNode oracleRoles (protocol rounds)) →
      OracleComp spec (challengeSpec oracleRoles (protocol rounds) c)) →
    (∀ c, evalWithAnswerFn answers (draw c) = recordedChallenges rounds tr c) →
    evalWithAnswerFn answers (Interaction.TwoParty.Lens.run (protocol rounds)
      (scriptedProver (ambient := spec) rounds messages)
      (sampler oracleRoles (protocol rounds) draw)) = ⟨tr, ⟨⟩, ⟨⟩⟩
  | [], _, ⟨⟩, _, _, _ => rfl
  | round :: rounds, (message, salt, messages), ⟨_, ⟨_, tr⟩⟩, ⟨rfl, carried⟩, draw, answered => by
    rw [evalWithAnswerFn_run_scriptedProver_cons]
    dsimp only
    rw [answered]
    erw [evalWithAnswerFn_run_scriptedProver answers rounds messages tr carried _
      (fun _ => answered _)]
    rfl

section Verifier

variable {rounds : List Round} {I : Type} {StmtIn : Type} {A : I → Type}
  {StmtOut : Path (protocol rounds) → Type} {Oᵢ : ∀ i, OracleInterface (A i)}
  {outputOracles : Path (protocol rounds) → OracleBundle}

/-- Running `V` against the scripted prover, with every challenge read from a transcript that
carries the prover's messages, returns that transcript and the closed verdict on it. -/
theorem run_scriptedProver (V : OracleVerifier []ₒ (protocol rounds) StmtIn StmtOut (.ofIndexed A
    Oᵢ) outputOracles)
    (stmt : StmtIn × (∀ i, A i)) (messages : Messages Salt rounds)
    (tr : Generic.Transcript oracleRoles (protocol rounds)) (carried : MatchesMessages rounds
      messages tr) :
    evalWithAnswerFn (recordedAnswers rounds tr)
      (V.run stmt.1 stmt.2 (scriptedProver rounds messages)) =
      ⟨tr, ⟨⟩, closedVerdict V stmt tr⟩ := by
  simp only [OracleVerifier.run_eq, evalWithAnswerFn_bind, simulate_scriptedProver]
  rw [evalWithAnswerFn_run_scriptedProver (recordedAnswers rounds tr) rounds messages tr carried _
    (fun _ => rfl)]
  simp only [evalWithAnswerFn_simulateQ, evalWithAnswerFn_pure, closedVerdict,
    verdict, OracleVerifier.decideWith]
  congr 4
  ext q : 1
  rcases q with q | q
  · exact q.elim
  · rfl

end Verifier

section Verifier

variable {rounds : List Round} {I StmtIn : Type} {A : I → Type}
  {StmtOut : Path (protocol rounds) → Type} {Oᵢ : ∀ i, OracleInterface (A i)}
  {outputOracles : Path (protocol rounds) → OracleBundle}

/-- Every supported completion can be replayed by `V` and the scripted prover with its recorded
challenges, returning the completed transcript and its closed verdict. -/
theorem run_scriptedProver_of_mem_support
    (V : OracleVerifier []ₒ (protocol rounds) StmtIn StmtOut (.ofIndexed A Oᵢ) outputOracles)
    (stmt : StmtIn × (∀ i, A i)) (messages : Messages Salt rounds)
    (tr : Generic.Transcript oracleRoles (protocol rounds))
    (supported : tr ∈ support (complete rounds stmt messages)) :
    evalWithAnswerFn (recordedAnswers rounds tr)
      (V.run stmt.1 stmt.2 (scriptedProver rounds messages)) =
      ⟨tr, ⟨⟩, closedVerdict V stmt tr⟩ :=
  run_scriptedProver V stmt messages tr (complete_support_matches rounds stmt messages tr supported)

/-- Against every answer table, running the scripted prover of the adversary's selection, every
challenge read from the game's completed transcript, returns the closed game's transcript and
verdict. -/
theorem closedVerificationGame_eval_run
    (V : OracleVerifier []ₒ (protocol rounds) StmtIn StmtOut (.ofIndexed A Oᵢ) outputOracles)
    (adversary : OracleComp (oracleSpec (StmtIn × (∀ i, A i)) Salt rounds)
      ((StmtIn × (∀ i, A i)) × Messages Salt rounds × W))
    (table : Table (StmtIn × (∀ i, A i)) Salt rounds) :
    let selection := evalWithAnswerFn (QueryImpl.ofFn table) adversary
    let game := evalWithAnswerFn (QueryImpl.ofFn table) (closedVerificationGame V adversary)
    evalWithAnswerFn (recordedAnswers rounds game.2.1)
      (V.run selection.1.1 selection.1.2 (scriptedProver rounds selection.2.1)) =
      ⟨game.2.1, ⟨⟩, game.2.2.1⟩ := by
  dsimp only
  rw [closedVerificationGame_eval]
  exact run_scriptedProver V _ _ _ (completedPath_matchesMessages rounds _ _ table)

/-- Against every answer table, running `V` against the scripted prover of the adversary's
selection, with every challenge read from the game's completed transcript, returns the
transcript and the verdict of `verificationGame`. -/
theorem verificationGame_eval_run
    (V : OracleVerifier []ₒ (protocol rounds) StmtIn StmtOut (.ofIndexed A Oᵢ) outputOracles)
    (adversary : OracleComp (oracleSpec (StmtIn × (∀ i, A i)) Salt rounds)
      ((StmtIn × (∀ i, A i)) × Messages Salt rounds × W))
    (table : Table (StmtIn × (∀ i, A i)) Salt rounds) :
    let selection := evalWithAnswerFn (QueryImpl.ofFn table) adversary
    let game := evalWithAnswerFn (QueryImpl.ofFn table) (verificationGame V adversary)
    let run := evalWithAnswerFn (recordedAnswers rounds game.2.1)
      (V.run selection.1.1 selection.1.2 (scriptedProver rounds selection.2.1))
    (⟨run.1, run.2.2.map Prod.fst⟩ :
      (tr : Generic.Transcript oracleRoles (protocol rounds)) ×
        Option (StmtOut tr.path)) = ⟨game.2.1, game.2.2.1⟩ := by
  dsimp only
  rw [verificationGame_eval]
  rw [run_scriptedProver V _ _ _ (completedPath_matchesMessages rounds _ _ table)]
  simp [closedVerdict, Option.map_map, Function.comp_def]

end Verifier

end Replay

end Interactive.StateRestoration
