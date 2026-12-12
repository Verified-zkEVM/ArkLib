/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/

import ArkLib.Interactive.Security.StateRestoration.KnowledgeSoundness
import ArkLibTest.Interactive.Oracle
import ArkLibTest.Interactive.Support
import VCVio.OracleComp.Constructions.SampleableType.Measure

/-! A one-round state-restoration client: the prover sends an oracle in `Fin 8`, the verifier draws
a `Bool`. On challenge `true` the verifier reads the sent oracle message and returns it as the
claim, with the message as its output oracle; on `false` it rejects. The input domain is `Nat`. -/

open PFunctor PFunctor.FreeM Interactive Interaction Interaction.TwoParty.Lens
  OracleComp OracleSpec
open Interactive.StateRestoration
open Interactive.OracleTests (emptyFamily)

namespace Interactive.StateRestorationTests

/-- A sent `Fin 8` answers its single query with itself. -/
@[instance_reducible] def messageInterface : OracleInterface (Fin 8) where
  Query := Unit
  spec := fun _ => Fin 8
  answer m _ := m

/-- One round: a `Fin 8` oracle message, then a uniform `Bool` challenge. -/
def round : Round where
  Message := Fin 8
  Challenge := Bool
  interface := messageInterface
  sampleChallenge := inferInstance

/-- The protocol has the single round `round`. -/
def rounds : List Round := [round]

/-- The output is one `Fin 8` oracle. -/
@[instance_reducible] def outputFamily : OracleBundle :=
  OracleBundle.ofIndexed (fun _ : PUnit => Fin 8) fun _ => messageInterface

/-- The input statement: a number with no input oracles. -/
abbrev Stmt : Type := Nat × (∀ i : PEmpty.{1}, (PEmpty.elim i : Type))

/-- The statement `z` with no input oracles. -/
def stmt (z : Nat) : Stmt := (z, fun i => PEmpty.elim i)

/-- Statements are equal when their numbers are; there are no input oracles. -/
instance : DecidableEq Stmt := fun a b =>
  decidable_of_iff (a.1 = b.1) ⟨fun h => Prod.ext h (funext fun i => i.elim), congrArg Prod.fst⟩

/-- Keys have decidable equality: a key is a first-round triple, and no later round exists. -/
instance : DecidableEq (Key Stmt Unit rounds) :=
  inferInstanceAs (DecidableEq ((Stmt × Fin 8 × Unit) ⊕ (Fin 8 × Unit × Empty)))

/-- On challenge `true` read the oracle message and return it, on `false` reject. The output
oracle is the sent message. -/
def verifier : OracleVerifier (protocolSpec rounds) Nat (Fin 8)
    emptyFamily
    outputFamily where
  verify _ v := by
    rcases v with ⟨⟨⟩, ⟨challenge, ⟨⟩⟩⟩
    change OptionT (OracleComp (pathBundle emptyFamily (protocolSpec rounds)
      ⟨⟨⟩, ⟨⟨⟩, ⟨⟩⟩⟩).spec) (Fin 8)
    exact if (show Bool from challenge) then
      pathLift emptyFamily (protocol := protocolSpec rounds) ⟨⟨⟩, ⟨⟨⟩, ⟨⟩⟩⟩ (.inl ())
    else failure
  outputMap _ v := by
    rcases v with ⟨⟨⟩, ⟨_, ⟨⟩⟩⟩
    change OracleMap (pathBundle emptyFamily (protocolSpec rounds) ⟨⟨⟩, ⟨⟨⟩, ⟨⟩⟩⟩) outputFamily
    exact
      { f := fun x _ => x.2.1
        impl := ⟨fun q => liftM ((pathBundle emptyFamily (protocolSpec rounds)
          ⟨⟨⟩, ⟨⟨⟩, ⟨⟩⟩⟩).spec.query (.inr (.inl q.2)))⟩
        law := fun _ _ => rfl }

/-- The transcript with message `m` and challenge `c`. -/
def path (m : Fin 8) (c : Bool) : OracleTranscript (protocolSpec rounds) := ⟨m, ⟨c, ⟨⟩⟩⟩

/-- The selected message 7 with salt `()`. -/
def messages : Messages Unit rounds := ⟨(7 : Fin 8), (), PUnit.unit⟩

/-- The adversary selects input 0, message 7, salt `()` and witness 6 without querying. -/
def adversary : OracleComp (oracleSpec Stmt Unit rounds) (Stmt × Messages Unit rounds × Nat) :=
  pure ⟨stmt 0, messages, 6⟩

/-- The single first-round key of the adversary's selection. -/
def key : Key Stmt Unit rounds := Key.here (stmt 0) (7 : Fin 8) ()

-- Row 7 (StateRestoration L150, uniformVerifier_fresh): the game's challenge draw at a key's
-- receiver prefix is the uniform sample of that round's alphabet.
example : sampleAt oracleRoles (uniformDraw rounds) (keySpine key) rfl = ($ᵗ Bool) :=
  sampleAt_keySpine key

-- Row 13 (StateRestoration L215, oracleObservation_true).
/-- On `true` the closed verdict returns the message as the claim and as its output oracle. -/
theorem oracleObservation_true (z : Nat) (m : Fin 8) :
    closedVerdict verifier (stmt z) (path m true) = some (m, fun _ => m) := rfl

-- Row 14 (StateRestoration L219, oracleObservation_false).
/-- On `false` the closed verdict is `none`. -/
theorem oracleObservation_false (z : Nat) (m : Fin 8) :
    closedVerdict verifier (stmt z) (path m false) = none := rfl

-- Row 17 (StateRestoration L258): the `false` branch returns no claim in the fixed `Option`
-- output, so no output relation can hold there.
example (z : Nat) (m : Fin 8) (rel : Fin 8 × (Unit → Fin 8) → Prop) :
    ¬ ∃ claim, closedVerdict verifier (stmt z) (path m false) = some claim ∧
      rel claim := by
  rw [oracleObservation_false]
  simp

/-- Against any answer table, the game completes the adversary's selection with the table's
challenge, and the verifier decides on that path. This checks completion; `scriptedRun_eq` below
runs the parties. -/
theorem game_eval (table : Table Stmt Unit rounds) :
    evalWithAnswerFn (QueryImpl.ofFn table) (closedVerificationGame verifier adversary) =
      ⟨stmt 0, path 7 (table key), closedVerdict verifier (stmt 0) (path 7 (table key)),
        6⟩ := by
  rfl

/-- The game's output against the constant table `c`, as plain numbers. -/
def gameResult (c : Bool) : Nat × Bool × Option (Nat × Nat) × Nat :=
  let table : Table Stmt Unit rounds
    | .inl _ => c
    | .inr (_, _, key) => key.elim
  let r := evalWithAnswerFn (QueryImpl.ofFn table) (closedVerificationGame verifier adversary)
  (r.1.1, r.2.1.2.1, r.2.2.1.map (fun claim => ((claim.1 : Nat), (claim.2 ⟨⟩ : Nat))), r.2.2.2)

-- The game on challenge `true`, a completion check beside row 10.
/-- info: (0, true, some (7, 7), 6) -/
#guard_msgs in
#eval gameResult true

-- The game on challenge `false`, a completion check beside row 11.
/-- info: (0, false, none, 6) -/
#guard_msgs in
#eval gameResult false

/-! ### Running the parties

The scripted prover sends the selected message through `OracleVerifier.run`; each challenge query
is answered from the recorded transcript. -/

/-- On every challenge `c`, running the scripted prover of the selection with the verifier, the
challenge read from `path 7 c`, returns that transcript and the closed verdict on it. -/
theorem scriptedRun_eq (c : Bool) :
    evalWithAnswerFn (recordedAnswers rounds (path 7 c))
      (verifier.run 0 (stmt 0).2 (scriptedProver rounds messages)) =
      ⟨path 7 c, ⟨⟩, closedVerdict verifier (stmt 0) (path 7 c)⟩ :=
  run_scriptedProver verifier (stmt 0) messages (path 7 c) ⟨rfl, trivial⟩

/-- The sent message, the challenge and the closed claim of the run on challenge `c`, as plain
numbers. -/
def constantOracleReplayResult (c : Bool) : Nat × Bool × Option (Nat × Nat) :=
  let r := evalWithAnswerFn (recordedAnswers rounds (path 7 c))
    (verifier.run 0 (stmt 0).2 (scriptedProver rounds messages))
  ((show Fin 8 from r.1.1 : Nat), (show Bool from r.1.2.1),
    r.2.2.map (fun claim => ((claim.1 : Nat), (claim.2 ⟨⟩ : Nat))))

-- The rejecting oracle verifier is a separate replay from the plain verifier.
/-- On every challenge the run sends message 7 and records the challenge; it returns claim 7 with
output oracle 7 on `true` and rejects on `false`. -/
theorem constantOracleReplayResult_eq (c : Bool) :
    constantOracleReplayResult c = (7, c, if c then some (7, 7) else none) := by
  unfold constantOracleReplayResult
  rw [scriptedRun_eq]
  cases c <;> rfl

-- The oracle verifier accepts on the true challenge.
/-- info: (7, true, some (7, 7)) -/
#guard_msgs in
#eval constantOracleReplayResult true

-- The oracle verifier rejects on the false challenge.
/-- info: (7, false, none) -/
#guard_msgs in
#eval constantOracleReplayResult false

/-- The plain verifier always reads and returns the sent oracle message, on either challenge. -/
def constantPlainVerifier : OracleVerifier (protocolSpec rounds) Nat (Fin 8) emptyFamily
    outputFamily where
  verify _ v := by
    rcases v with ⟨⟨⟩, ⟨_, ⟨⟩⟩⟩
    change OptionT (OracleComp (pathBundle emptyFamily (protocolSpec rounds)
      ⟨⟨⟩, ⟨⟨⟩, ⟨⟩⟩⟩).spec) (Fin 8)
    exact liftM (pathLift emptyFamily (protocol := protocolSpec rounds)
      ⟨⟨⟩, ⟨⟨⟩, ⟨⟩⟩⟩ (.inl ()))
  outputMap := verifier.outputMap

/-- Replaying the plain verifier returns the oracle message for every challenge. -/
theorem constantPlainScriptedRun_eq (c : Bool) :
    evalWithAnswerFn (recordedAnswers rounds (path 7 c))
      (constantPlainVerifier.run 0 (stmt 0).2 (scriptedProver rounds messages)) =
      ⟨path 7 c, ⟨⟩, some (7, fun _ => 7)⟩ := by
  exact (run_scriptedProver constantPlainVerifier (stmt 0) messages (path 7 c) ⟨rfl,
    trivial⟩).trans rfl

/-- The message, challenge and returned value of the plain replay. The replay equation
certifies that the returned verdict contains a value on both challenges. -/
def constantReplayResult (c : Bool) : OracleComp []ₒ (Nat × Bool × Nat) :=
  let r := evalWithAnswerFn (recordedAnswers rounds (path 7 c))
    (constantPlainVerifier.run 0 (stmt 0).2 (scriptedProver rounds messages))
  have accepted : r.2.2.isSome := by
    dsimp only [r]
    rw [constantPlainScriptedRun_eq]
    trivial
  pure ((show Fin 8 from r.1.1).val, (show Bool from r.1.2.1), (r.2.2.get accepted).1.val)

-- Row 9 (StateRestoration L175): the plain replay returns the oracle message on both challenges.
/-- Both challenges return the selected message and the value 7. -/
theorem constantReplayResult_eq (c : Bool) : constantReplayResult c = pure (7, c, 7) := by
  unfold constantReplayResult
  simp only [constantPlainScriptedRun_eq]
  rfl

-- Row 10 (StateRestoration L182): the plain replay on true.
/-- info: (7, true, 7) -/
#guard_msgs in
#eval evalWithAnswerFn ⟨fun q : PEmpty.{1} => q.elim⟩ (constantReplayResult true)

-- Row 11 (StateRestoration L183): the plain replay on false.
/-- info: (7, false, 7) -/
#guard_msgs in
#eval evalWithAnswerFn ⟨fun q : PEmpty.{1} => q.elim⟩ (constantReplayResult false)

/-- Against every answer table, the run with the challenge of the game's transcript returns the
game's transcript and verdict: the game's challenge is the table's answer at `key`. -/
theorem gameRun_eq (table : Table Stmt Unit rounds) :
    evalWithAnswerFn (recordedAnswers rounds (path 7 (table key)))
      (verifier.run 0 (stmt 0).2 (scriptedProver rounds messages)) =
      ⟨path 7 (table key), ⟨⟩,
        closedVerdict verifier (stmt 0) (path 7 (table key))⟩ := by
  exact closedVerificationGame_eval_run verifier adversary table

-- Row 18 (StateRestoration L264): the closed verdict on the `true` branch.
/-- info: some (7, 7) -/
#guard_msgs in
#eval (closedVerdict verifier (stmt 0) (path 7 true)).map
  (fun claim => ((claim.1 : Nat), (claim.2 ⟨⟩ : Nat)))

-- Row 19 (StateRestoration L266): the closed verdict on the `false` branch.
/-- info: none -/
#guard_msgs in
#eval (closedVerdict verifier (stmt 0) (path 7 false)).map
  (fun claim => ((claim.1 : Nat), (claim.2 ⟨⟩ : Nat)))

/-- The adversary's private coin selects one of two selections. -/
def coinAdversary (coin : Bool) :
    OracleComp (oracleSpec Stmt Unit rounds) (Stmt × Messages Unit rounds × Nat) :=
  if coin then adversary else pure ⟨stmt 0, ⟨(3 : Fin 8), (), PUnit.unit⟩, 2⟩

-- Row 21 (StateRestoration L291): coins that fail give the game probability 0.
example : Pr{let _result ← ((failure : OptionT ProbComp Bool) >>= fun coin => OptionT.lift
    ((StatefulOracle.cached _).experiment
      (closedVerificationGame verifier (coinAdversary coin)).liftCompRight))}[
      True] = 0 := by
  simp [failure_bind]

/-! ### The knowledge state function -/

/-- The input relation: the witness is at most the input number. -/
def Rin (z : Stmt) (w : Nat) : Prop := w ≤ z.1

/-- A valid output: the challenge is `true` and the witness is at most the sent message. -/
def valid (_ : Stmt) (tr : OracleTranscript (protocolSpec rounds)) (w : Nat) : Prop :=
  (show Bool from tr.2.1) = true ∧ w ≤ (show Fin 8 from tr.1).val

/-- Before any move a witness is at most the input; after the message no witness is known; after
the challenge `c` a witness is known when `c` is `true` and it is at most the message. Extraction
adds the message at the message step and copies the witness otherwise. -/
def knowledge : KnowledgeStateFunction oracleRoles (protocolSpec rounds) Stmt
    (fun _ _ => Nat) (fun _ => Nat) Rin valid where
  Witness _ {_} _ _ := Nat
  toFun z {_} pathPrefix history w := match pathPrefix, history with
    | .root _, _ => w ≤ z.1
    | .down _ (.root _), _ => False
    | .down _ (.down _ _), history =>
      (show Bool from history.2.1.1) = true ∧ w ≤ (show Fin 8 from history.1.1).val
  extractRoot _ w := some w
  extractStep _ {_ _} pathPrefix _ x w := by
    cases pathPrefix with
    | root => exact w + (show Fin 8 from x).val
    | down _ tail =>
      cases tail with
      | root => exact w
      | down _ tail => cases tail
  extractLeaf _ _ _ w := w
  emptyTranscript _ _ h := ⟨_, rfl, h⟩
  proverMove pathPrefix _ _ h x w hw := by
    cases pathPrefix with
    | root => exact hw.elim
    | down _ tail =>
      cases tail with
      | root => cases h
      | down _ tail => cases tail
  fullTranscript pathPrefix history _ _ hvalid := by
    cases pathPrefix with
    | down _ tail =>
      cases tail with
      | down _ tail =>
        cases tail
        rcases history with ⟨⟨m, ⟨⟩⟩, ⟨⟨c, ⟨⟩⟩, ⟨⟩⟩⟩
        exact hvalid

-- Row 1 (StateRestoration L87, emptyTranscript_iff).
/-- The empty-transcript condition identifies the state with the input relation. -/
theorem emptyTranscript_iff (z : Stmt) (w : Nat) : knowledge.toFun z (.root _) ⟨⟩ w ↔ Rin z w :=
    Iff.rfl

-- Row 2 (StateRestoration L89, fullTranscript_iff).
/-- The leaf state on the leaf witness is the valid-output relation, on every transcript. -/
theorem fullTranscript_iff (z : Stmt) (tr : OracleTranscript (protocolSpec rounds)) (w : Nat) :
    knowledge.toFun z (completeSpine oracleRoles tr) (completeMoves oracleRoles tr)
      (knowledge.leafWitness z tr w) ↔ valid z tr w := by
  rcases tr with ⟨m, ⟨c, ⟨⟩⟩⟩
  rfl

-- Row 3 (StateRestoration L96, preserving).
/-- The prover-move condition at the message, the only prover move. No witness is known after the
message, so
preservation is vacuous there. -/
theorem preserving (z : Stmt) (m : Fin 8) (w : Nat) :
    ¬ knowledge.toFun z (.down ⟨⟩ (.root _)) ⟨⟨m, rfl⟩, ⟨⟩⟩ w := id

/-- The receiver cursor at the challenge, below message `m`. -/
abbrev challengeSpine : Cursor.Spine (protocolSpec rounds)
    (.liftBind (OraclePos.challenge Bool) (fun _ => protocolSpec [])) :=
  .down ⟨⟩ (.root _)

-- Row 4 (StateRestoration L105, badChallenge_iff).
/-- Below every message the bad challenges are exactly `true`. -/
theorem badChallenge_iff (z : Stmt) (m : Fin 8) (c : Bool) :
    c ∈ knowledge.badChallenge challengeSpine ⟨⟨m, rfl⟩, ⟨⟩⟩ z ↔ c = true := by
  constructor
  · rintro ⟨_, _, known, _⟩
    exact known
  · intro isTrue
    exact ⟨(0 : Nat), id, isTrue, Nat.zero_le _⟩

/-- The uniform `Bool` is `true` with probability `1/2`. -/
theorem uniform_true : 𝒟[($ᵗ Bool : ProbComp Bool)] {true} = 1 / 2 := by
  rw [SampleableType.evalDist_uniformSample_singleton, one_div]
  simp

-- Row 5 (StateRestoration L113, bounded).
/-- The state function is locally bounded by `1/2` at the uniform draw, hence round-by-round
knowledge sound. -/
theorem bounded :
    knowledge.LocallyBoundedOfNodes (uniformDraw rounds) (uniformEps rounds (1 / 2)) := by
  intro z a next pathPrefix h history
  cases pathPrefix with
  | root => cases h
  | down _ tail =>
    cases tail with
    | root =>
      rcases history with ⟨⟨m, ⟨⟩⟩, ⟨⟩⟩
      have hsample : sampleAt oracleRoles (uniformDraw rounds) challengeSpine rfl = ($ᵗ Bool) :=
        sampleAt_keySpine (Key.here (Salt := Unit) z m ())
      have half : Pr{let challenge ← sampleAt oracleRoles (uniformDraw rounds) challengeSpine rfl}[
          challenge ∈ knowledge.badChallenge challengeSpine ⟨⟨m, rfl⟩, ⟨⟩⟩ z] = 1 / 2 := by
        rw [prEvent_congr _ _ _ (badChallenge_iff z m), hsample,
          SampleableType.prEvent_uniformSample_eq_singleton, Fintype.card_bool,
          Nat.cast_ofNat, one_div]
      change Pr{let challenge ← sampleAt oracleRoles (uniformDraw rounds) challengeSpine rfl}[
        challenge ∈ knowledge.badChallenge challengeSpine ⟨⟨m, rfl⟩, ⟨⟩⟩ z] ≤ 1 / 2
      exact half.le
    | down _ tail => cases tail

example : rbrKnowledgeSoundnessOfNodes oracleRoles (protocolSpec rounds)
    Rin valid (uniformDraw rounds) (uniformEps rounds (1 / 2)) :=
  ⟨knowledge, bounded⟩

-- Row 6 (StateRestoration L146): extraction along the path from output witness 6 is `6 + 7`.
example (c : Bool) : knowledge.extractAlong (stmt 0) (path 7 c) 6 = some 13 := rfl

-- Row 12 (StateRestoration L184): the extracted input witness.
/-- info: some 13 -/
#guard_msgs in
#eval knowledge.extractAlong (stmt 0) (path 7 true) 6

-- The bad-key lemma on the adversary's selection: extraction fails on the `true` branch from
-- input 0, and the bad key is the selection's first-round key.
example (table : Table Stmt Unit rounds) (htrue : table key = true) :
    ∃ k ∈ completionKeys rounds (stmt 0) messages,
      BadChallengeOnCompletion knowledge (stmt 0) messages
        table 6 k := by
  apply exists_badChallenge_of_extraction_failure knowledge (stmt 0) messages table 6
  · exact ⟨htrue, show 6 ≤ 7 by omega⟩
  · change ¬ (6 + 7 ≤ 0)
    omega

/-- The plain output relation: the witness is at most the accepted statement. -/
def Rout (_ : Stmt) (_ : OracleTranscript (protocolSpec rounds)) (t : Fin 8) (w : Nat) : Prop :=
  w ≤ t.val

/-- An accepted statement related to the witness is a valid output. -/
theorem fullTranscript_of_accepted (z : Stmt) (tr : OracleTranscript (protocolSpec rounds))
    (t : Fin 8)
    (w : Nat) (accepted : verdict verifier z tr = some t) (related : Rout z tr t w) :
    valid z tr w := by
  rcases tr with ⟨m, ⟨c, ⟨⟩⟩⟩
  cases c
  · cases accepted
  · cases accepted
    exact ⟨rfl, related⟩

-- Row 8 (StateRestoration L156, actual_game_bound).
/-- The plain game has knowledge error at most `1/2` for an adversary without queries. -/
theorem actual_game_bound :
    Pr{let result ← ((StatefulOracle.cached _).experiment
      (verificationGame verifier adversary).liftCompRight)}[
      (∃ t, result.2.2.1 = some t ∧ Rout result.1 result.2.1 t result.2.2.2) ∧
      ∀ wit ∈
        knowledge.extractAlong result.1 result.2.1 result.2.2.2, ¬ Rin result.1 wit] ≤ 1 / 2 := by
  have general := stateRestoration_knowledge_soundness verifier Rout knowledge (fun _ _ w => w)
    fullTranscript_of_accepted (1 / 2) bounded adversary 0 trivial
  simpa [rounds] using general

/-- The oracle output relation: the witness is at most the output oracle's data. -/
def oracleRout (_ : Stmt) (_ : OracleTranscript (protocolSpec rounds))
    (claim : Fin 8 × (Unit → Fin 8)) (w : Nat) : Prop :=
  w ≤ (claim.2 ⟨⟩).val

-- Row 15 (StateRestoration L223, fullTranscript_closedAccepted_iff).
/-- The leaf state on the leaf witness is an accepted closed claim related to the witness. -/
theorem fullTranscript_closedAccepted_iff (z : Stmt) (tr : OracleTranscript
    (protocolSpec rounds)) (w : Nat) :
    knowledge.toFun z (completeSpine oracleRoles tr) (completeMoves oracleRoles tr)
      (knowledge.leafWitness z tr w) ↔
      ∃ claim, closedVerdict verifier z tr = some claim ∧ oracleRout z tr claim w := by
  rcases tr with ⟨m, ⟨c, ⟨⟩⟩⟩
  cases c
  · change (false = true ∧ _) ↔ ∃ claim, none = some claim ∧ _
    simp
  · change (true = true ∧ w ≤ m.val) ↔ ∃ claim, some (m, fun _ => m) = some claim ∧ _
    simp [oracleRout]

/-- An accepted closed claim related to the witness is a valid output. -/
theorem fullTranscript_of_closedAccepted (z : Stmt) (tr : OracleTranscript (protocolSpec rounds))
    (claim : Fin 8 × (Unit → Fin 8)) (w : Nat)
    (accepted : closedVerdict verifier z tr = some claim)
    (related : oracleRout z tr claim w) : valid z tr w :=
  (fullTranscript_iff z tr w).mp ((fullTranscript_closedAccepted_iff z tr w).mpr ⟨claim, accepted,
    related⟩)

-- Row 16 (StateRestoration L245, actual_oracle_game_bound).
/-- The closed game has knowledge error at most `1/2`. -/
theorem actual_oracle_game_bound :
    Pr{let result ← ((StatefulOracle.cached _).experiment
        (closedVerificationGame verifier adversary).liftCompRight)}[
      (∃ claim, result.2.2.1 = some claim ∧ oracleRout result.1 result.2.1 claim
        result.2.2.2) ∧
      ∀ wit ∈
        knowledge.extractAlong result.1 result.2.1 result.2.2.2, ¬ Rin result.1 wit] ≤ 1 / 2 := by
  have general := stateRestoration_oracle_knowledge_soundness verifier oracleRout knowledge
    (fun _ _ w => w) fullTranscript_of_closedAccepted (1 / 2) bounded adversary 0 trivial
  simpa [rounds] using general

-- Row 20 (StateRestoration L274, actual_coin_oracle_game_bound).
/-- The same bound with uniform private coins choosing between two adversaries. -/
theorem actual_coin_oracle_game_bound :
    Pr{let result ← ((OptionT.lift ($ᵗ Bool) : OptionT ProbComp Bool) >>= fun coin =>
      OptionT.lift ((StatefulOracle.cached _).experiment
        (closedVerificationGame verifier (coinAdversary coin)).liftCompRight))}[
      (∃ claim, result.2.2.1 = some claim ∧ oracleRout result.1 result.2.1 claim
        result.2.2.2) ∧
      ∀ wit ∈
        knowledge.extractAlong result.1 result.2.1 result.2.2.2, ¬ Rin result.1 wit] ≤ 1 / 2 := by
  have general := stateRestoration_oracle_knowledge_soundness_privateCoins verifier oracleRout
    knowledge (fun _ _ w => w) fullTranscript_of_closedAccepted (1 / 2) bounded
    (OptionT.lift ($ᵗ Bool) : OptionT ProbComp Bool) coinAdversary 0
    (fun coin => by cases coin <;> trivial)
  simpa [rounds] using general

-- The plain private-coins form.
example :
    Pr{let result ← ((OptionT.lift ($ᵗ Bool) : OptionT ProbComp Bool) >>= fun coin =>
      OptionT.lift ((StatefulOracle.cached _).experiment
          (verificationGame verifier (coinAdversary coin)).liftCompRight))}[
      (∃ t, result.2.2.1 = some t ∧ Rout result.1 result.2.1 t result.2.2.2) ∧
      ∀ wit ∈
        knowledge.extractAlong result.1 result.2.1 result.2.2.2, ¬ Rin result.1 wit] ≤ 1 / 2 := by
  have general := stateRestoration_knowledge_soundness_privateCoins verifier Rout knowledge
    (fun _ _ w => w) fullTranscript_of_accepted (1 / 2) bounded (OptionT.lift ($ᵗ Bool) :
      OptionT ProbComp Bool)
    coinAdversary 0 (fun coin => by cases coin <;> trivial)
  simpa [rounds] using general

/-! ### A transcript-indexed output witness

The output witness of `knowledgeFin` has type `Fin (m + 1)` for the sent message `m`, so every
output witness is at most the message by its type. The adversary still outputs a number, and
`clampOut` reads it at the completed transcript. -/

/-- The output witness family: an index bounded by the sent message. -/
abbrev FinOut (tr : OracleTranscript (protocolSpec rounds)) : Type :=
  Fin ((show Fin 8 from tr.1).val + 1)

/-- A valid indexed output: the challenge is `true`. The bound is in the type. -/
def validFin (_ : Stmt) (tr : OracleTranscript (protocolSpec rounds)) (_ : FinOut tr) : Prop :=
  (show Bool from tr.2.1) = true

/-- The state function `knowledge` with the indexed output witness; the leaf map forgets the
bound. -/
def knowledgeFin : KnowledgeStateFunction oracleRoles (protocolSpec rounds) Stmt
    (fun _ => FinOut) (fun _ => Nat) Rin validFin where
  Witness := knowledge.Witness
  toFun := knowledge.toFun
  extractRoot := knowledge.extractRoot
  extractStep := knowledge.extractStep
  extractLeaf _ _ _ w := w.val
  emptyTranscript := knowledge.emptyTranscript
  proverMove := knowledge.proverMove
  fullTranscript pathPrefix history z w hvalid :=
    knowledge.fullTranscript pathPrefix history z w.val ⟨hvalid, Nat.lt_succ_iff.mp w.isLt⟩

/-- `knowledgeFin` has the same bad challenges as `knowledge`, so the same local bound. -/
theorem boundedFin :
    knowledgeFin.LocallyBoundedOfNodes (uniformDraw rounds) (uniformEps rounds (1 / 2)) :=
  bounded

/-- Reads a number as an index bounded by the sent message, clamping it to the message. -/
def clampOut (_ : Stmt) (tr : OracleTranscript (protocolSpec rounds)) (n : Nat) : FinOut tr :=
  ⟨min n (show Fin 8 from tr.1).val, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩

-- Extraction along the path from the indexed output witness 6 below message 7 is `6 + 7`.
example (c : Bool) :
    knowledgeFin.extractAlong (stmt 0) (path 7 c) ⟨6, Nat.lt_succ_of_le (show 6 ≤ 7 by decide)⟩ =
      some 13 := rfl

-- The bad-key lemma with an output witness typed at the completed transcript.
example (table : Table Stmt Unit rounds) (htrue : table key = true) :
    ∃ k ∈ completionKeys rounds (stmt 0) messages,
      BadChallengeOnCompletion knowledgeFin (stmt 0) messages table
        ⟨6, Nat.lt_succ_of_le (show 6 ≤ 7 by decide)⟩ k := by
  apply exists_badChallenge_of_extraction_failure knowledgeFin (stmt 0) messages table
    ⟨6, Nat.lt_succ_of_le (show 6 ≤ 7 by decide)⟩ htrue
  change ¬ (6 + 7 ≤ 0)
  omega

/-- Every accepted statement related to a number is a valid indexed output of the clamped
number. -/
theorem fullTranscript_of_accepted_fin (z : Stmt) (tr : OracleTranscript (protocolSpec rounds))
    (t : Fin 8)
    (w : Nat) (accepted : verdict verifier z tr = some t) (related : Rout z tr t w) :
    validFin z tr (clampOut z tr w) :=
  (fullTranscript_of_accepted z tr t w accepted related).1

-- The plain game bound with the indexed output witness, read from the adversary's number.
example :
    Pr{let result ← ((StatefulOracle.cached _).experiment
      (verificationGame verifier adversary).liftCompRight)}[
      (∃ t, result.2.2.1 = some t ∧ Rout result.1 result.2.1 t result.2.2.2) ∧
      ∀ wit ∈
          knowledgeFin.extractAlong result.1 result.2.1
            (clampOut result.1 result.2.1 result.2.2.2),
        ¬ Rin result.1 wit] ≤ 1 / 2 := by
  have general := stateRestoration_knowledge_soundness verifier Rout knowledgeFin clampOut
    fullTranscript_of_accepted_fin (1 / 2) boundedFin adversary 0 trivial
  simpa [rounds] using general

/-! ### Statement-indexed witness carriers -/

/-- The witness includes an index bounded by the input statement. -/
abbrev IndexedWitness (z : Stmt) : Type := Nat × Fin (z.1 + 1)

/-- The indexed input relation bounds the numeric part of the witness. -/
def indexedRin (z : Stmt) (w : IndexedWitness z) : Prop := Rin z w.1

/-- The indexed output relation checks the same numeric witness on the completed transcript. -/
def indexedValid (z : Stmt) (tr : OracleTranscript (protocolSpec rounds))
    (w : IndexedWitness z) : Prop := valid z tr w.1

/-- Backward extraction retains the statement-indexed component through every cursor. -/
def indexedKnowledge : KnowledgeStateFunction oracleRoles (protocolSpec rounds) Stmt
    (fun z _ => IndexedWitness z) IndexedWitness indexedRin indexedValid where
  Witness z {_} _ _ := IndexedWitness z
  toFun z {_} pathPrefix history w := knowledge.toFun z pathPrefix history w.1
  extractRoot _ w := some w
  extractStep z {_ _} pathPrefix history x w := (knowledge.extractStep z pathPrefix history x w.1,
    w.2)
  extractLeaf _ _ _ w := w
  emptyTranscript _ _ h := ⟨_, rfl, h⟩
  proverMove pathPrefix history z h x w hw := knowledge.proverMove pathPrefix history z h x w.1 hw
  fullTranscript pathPrefix history z w hv := knowledge.fullTranscript pathPrefix history z w.1 hv

/-- The statement-indexed state function has the same bad-challenge events. -/
theorem indexedBadChallenge_eq (z : Stmt) {a : OraclePos}
    {next : OraclePoly.B a → OracleProtocolSpec}
    (pathPrefix : Cursor.Spine (protocolSpec rounds) (.liftBind a next))
    (history : PartialTranscriptAt oracleRoles pathPrefix) :
    indexedKnowledge.badChallenge pathPrefix history z = knowledge.badChallenge pathPrefix history
      z := by
  ext x
  constructor
  · rintro ⟨w, hbefore, hafter⟩
    exact ⟨w.1, hbefore, hafter⟩
  · rintro ⟨w, hbefore, hafter⟩
    exact ⟨(w, ⟨0, Nat.zero_lt_succ _⟩), hbefore, hafter⟩

/-- Statement-indexed extraction has the same uniform local error. -/
theorem indexedBounded :
    indexedKnowledge.LocallyBoundedOfNodes (uniformDraw rounds) (uniformEps rounds (1 / 2)) := by
  intro z a next pathPrefix h history
  simpa only [indexedBadChallenge_eq] using bounded z a next pathPrefix h history

/-- Reading the adversary's number retains a well-typed statement index. -/
def indexedReadOut (z : Stmt) (_ : OracleTranscript (protocolSpec rounds))
    (w : Nat) : IndexedWitness z := (w, ⟨0, Nat.zero_lt_succ _⟩)

/-- The accepted verdict provides a valid statement-indexed output witness. -/
theorem fullTranscript_of_accepted_indexed (z : Stmt) (tr : OracleTranscript
    (protocolSpec rounds)) (t : Fin 8)
    (w : Nat) (accepted : verdict verifier z tr = some t) (related : Rout z tr t w) :
    indexedValid z tr (indexedReadOut z tr w) := fullTranscript_of_accepted z tr t w accepted
      related

/-- The restoration bound returns witnesses in the selected statement's own carrier. -/
theorem indexed_game_bound :
    Pr{let result ← ((StatefulOracle.cached _).experiment
      (verificationGame verifier adversary).liftCompRight)}[
      (∃ t, result.2.2.1 = some t ∧ Rout result.1 result.2.1 t result.2.2.2) ∧
      ∀ wit ∈
          indexedKnowledge.extractAlong result.1 result.2.1
            (indexedReadOut result.1 result.2.1 result.2.2.2),
        ¬ indexedRin result.1 wit] ≤ 1 / 2 := by
  have general := stateRestoration_knowledge_soundness verifier Rout indexedKnowledge
    indexedReadOut fullTranscript_of_accepted_indexed (1 / 2) indexedBounded adversary 0 trivial
  simpa [rounds] using general

/-- Indexed extraction preserves the input-dependent index while adding the message. -/
example (z : Stmt) (c : Bool) (i : Fin (z.1 + 1)) :
    indexedKnowledge.extractAlong z (path 7 c) (6, i) = some (13, i) := rfl

/-! ### Public selection of output carriers

The prover's first message, a Boolean, selects the carrier of the output statement: `Fin 8` after
`true`, `Fin 9` after `false`. Output statement types and output oracle bundles are plain types
since the PR that made verifier outputs plain, so a tag carries the selection. The output
statement is a pair `⟨b, v⟩` with `v : SelectedValue b`. The varying output oracle holds a tagged
value of the same type. The runs and games below test the same behaviour as before, and the
replays check that each tag equals the authored Boolean. The type-level statement that the output
types follow the path has no plain counterpart and is gone. -/

/-- An authored Boolean selects the output carrier before the original oracle round. -/
abbrev selectedProtocolSpec : OracleProtocolSpec :=
  .liftBind (.message Bool) fun _ => protocolSpec rounds

/-- The selected finite carrier has eight or nine elements. -/
def SelectedValue : Bool → Type
  | true => Fin 8
  | false => Fin 9

/-- The output statement: the authored Boolean, tagging a value in the carrier it selects. -/
abbrev SelectedOutput : Type := (b : Bool) × SelectedValue b

/-- Read the numerical value without changing either selected carrier. -/
def selectedValue : SelectedOutput → Nat
  | ⟨true, x⟩ => x.val
  | ⟨false, x⟩ => x.val

/-- The same oracle message belongs to either finite carrier, as in the frozen verifier. -/
def selectedMessage : (b : Bool) → Fin 8 → SelectedValue b
  | true, x => x
  | false, x => ⟨x.val, Nat.lt_trans x.isLt (by decide : 8 < 9)⟩

/-- A value in the nine-element carrier answers its unit query with itself. -/
@[instance_reducible] def wideInterface : OracleInterface (Fin 9) where
  Query := Unit
  spec := fun _ => Fin 9
  answer m _ := m

/-- Answer the unit query on a tagged value with the interface of its carrier:
`messageInterface` after `true`, `wideInterface` after `false`. The answer keeps the tag. -/
def varyingAnswer : SelectedOutput → SelectedOutput
  | ⟨true, x⟩ => ⟨true, messageInterface.answer x ()⟩
  | ⟨false, x⟩ => ⟨false, wideInterface.answer x ()⟩

/-- The varying output oracle holds a tagged value and answers through the interface of its tag,
so it covers both carriers. -/
@[instance_reducible] def varyingInterface : OracleInterface SelectedOutput where
  Query := Unit
  spec := fun _ => SelectedOutput
  answer x _ := varyingAnswer x

/-- The varying output oracle bundle: one tagged oracle. -/
@[instance_reducible] def varyingFamily : OracleBundle :=
  OracleBundle.ofIndexed (fun _ : PUnit => SelectedOutput) fun _ => varyingInterface

/-- Read the original oracle message and return it in the selected carrier, tagged with `b`. -/
def readSelected (b : Bool) (path : Path (protocolSpec rounds)) :
    OptionT (OracleComp (pathBundle emptyFamily (protocolSpec rounds) path).spec)
      SelectedOutput := by
  rcases path with ⟨⟨⟩, ⟨⟨⟩, ⟨⟩⟩⟩
  exact do
    let m ← pathLift emptyFamily (protocol := protocolSpec rounds)
      ⟨⟨⟩, ⟨⟨⟩, ⟨⟩⟩⟩ (.inl ())
    pure ⟨b, selectedMessage b m⟩

/-- The varying output oracle answers from the actual sent oracle message, tagged with `b`. -/
def varyingMap (b : Bool) (path : Path (protocolSpec rounds)) :
    OracleMap (pathBundle emptyFamily (protocolSpec rounds) path) varyingFamily := by
  rcases path with ⟨⟨⟩, ⟨⟨⟩, ⟨⟩⟩⟩
  cases b
  · exact
      { f := fun x _ => ⟨false, selectedMessage false x.2.1⟩
        impl := ⟨fun _ => do
          let m ← (OracleMap.snd emptyFamily (oracleMessageBundle (protocolSpec rounds)
            ⟨⟨⟩, ⟨⟨⟩, ⟨⟩⟩⟩)).impl (.inl ())
          pure ⟨false, selectedMessage false m⟩⟩
        law := fun _ _ => rfl }
  · exact
      { f := fun x _ => ⟨true, x.2.1⟩
        impl := ⟨fun _ => do
          let m ← (OracleMap.snd emptyFamily (oracleMessageBundle (protocolSpec rounds)
            ⟨⟨⟩, ⟨⟨⟩, ⟨⟩⟩⟩)).impl (.inl ())
          pure ⟨true, selectedMessage true m⟩⟩
        law := fun _ _ => rfl }

/-- Frozen output-oracle data is routed unchanged from the sent oracle message. -/
def selectedMap (_b : Bool) (path : Path (protocolSpec rounds)) :
    OracleMap (pathBundle emptyFamily (protocolSpec rounds) path) outputFamily := by
  rcases path with ⟨⟨⟩, ⟨⟨⟩, ⟨⟩⟩⟩
  exact
    { f := fun x _ => x.2.1
      impl := ⟨fun q => liftM ((pathBundle emptyFamily (protocolSpec rounds)
        ⟨⟨⟩, ⟨⟨⟩, ⟨⟩⟩⟩).spec.query (.inr (.inl q.2)))⟩
      law := fun _ _ => rfl }

/-- The suffix of the plain verifier at a fixed authored selector. -/
def plainSuffixVerifier (b : Bool) : OracleVerifier (protocolSpec rounds) Nat
    SelectedOutput emptyFamily outputFamily where
  verify _ v := readSelected b v.path
  outputMap _ v := selectedMap b v.path

/-- The suffix of the rejecting verifier at a fixed authored selector. -/
def oracleSuffixVerifier (b : Bool) : OracleVerifier (protocolSpec rounds) Nat
    SelectedOutput emptyFamily outputFamily where
  verify _ v := if (show Bool from v.2.1) then readSelected b v.path else failure
  outputMap _ v := selectedMap b v.path

/-- The plain verifier has an authored statement carrier and the original output oracle. -/
def plainVerifier : OracleVerifier selectedProtocolSpec Nat
    SelectedOutput emptyFamily outputFamily where
  verify _ v := readSelected v.path.1 v.path.2
  outputMap _ v := selectedMap v.path.1 v.path.2

/-- The oracle verifier rejects false challenges independently of the authored branch. -/
def selectedVerifier : OracleVerifier selectedProtocolSpec Nat
    SelectedOutput emptyFamily outputFamily where
  verify _ v := if (show Bool from v.2.2.1) then readSelected v.path.1 v.path.2 else failure
  outputMap _ v := selectedMap v.path.1 v.path.2

/-- The full transcript retains both the authored selector and the independent challenge. -/
def selectedPath (b : Bool) (m : Fin 8) (c : Bool) : OracleTranscript selectedProtocolSpec :=
  ⟨b, path m c⟩

/-- The prover authors the selector and then sends the original selected message. -/
def selectedProver (b : Bool) : OracleProverStrategy []ₒ selectedProtocolSpec (fun _ => PUnit) :=
  pure ⟨b, scriptedProver rounds messages⟩

/-- Replay the recorded challenge after the authored selector. -/
def selectedAnswers (c : Bool) : QueryImpl ([]ₒ + challengeSpec oracleRoles selectedProtocolSpec)
    Id where
  toFun
  | .inl q => q.elim
  | .inr ⟨.inl _, h⟩ => nomatch h
  | .inr ⟨.inr ⟨_, n⟩, h⟩ => recordedChallenges rounds (path 7 c) ⟨n, h⟩

/-- Every selector and challenge returns the sent oracle message in its exact selected carrier. -/
theorem plainScriptedRun_eq (b c : Bool) :
    evalWithAnswerFn (selectedAnswers c) (plainVerifier.run 0 (stmt 0).2 (selectedProver b)) =
      ⟨selectedPath b 7 c, ⟨⟩, some (⟨b, selectedMessage b 7⟩, fun _ => (7 : Fin 8))⟩ := by
  cases b <;> cases c <;> kernel_rfl

/-- Replaying the rejecting verifier preserves its tagged claim on true and rejects false. -/
theorem selectedScriptedRun_eq (b c : Bool) :
    evalWithAnswerFn (selectedAnswers c) (selectedVerifier.run 0 (stmt 0).2 (selectedProver b)) =
      ⟨selectedPath b 7 c, ⟨⟩,
        if c then some (⟨b, selectedMessage b 7⟩, fun _ => (7 : Fin 8)) else none⟩ := by
  cases b <;> cases c <;> kernel_rfl

/-- The result type of a selected party run. -/
abbrev SelectedRunResult := Outcome oracleRoles selectedProtocolSpec (fun _ => Unit)
  (OracleVerifier.Output SelectedOutput outputFamily)

/-- The plain replay keeps the frozen message and challenge values. It reads the output value
only when its tag is the authored Boolean of the run. -/
def replayResult (b c : Bool) : OracleComp []ₒ (Nat × Bool × Nat) :=
  let summarize (r : SelectedRunResult) : Nat × Bool × Nat :=
    ((show Fin 8 from r.1.2.1).val, (show Bool from r.1.2.2.1),
      (r.2.2.bind fun claim =>
        if claim.1.1 = r.1.1 then some (selectedValue claim.1) else none).getD 0)
  pure (summarize (evalWithAnswerFn (selectedAnswers c)
    (plainVerifier.run 0 (stmt 0).2 (selectedProver b))))

/-- Both independently selected carriers return the value seven on both challenges. -/
theorem replayResult_eq (b c : Bool) : replayResult b c = pure (7, c, 7) := by
  unfold replayResult
  simp only [plainScriptedRun_eq]
  cases b <;> rfl

/-- Decode an already computed run, reading its actual returned output-oracle value. A claim
whose tag is not the authored Boolean of the run reads as `none`. -/
def selectedRunSummary (r : SelectedRunResult) : Nat × Bool × Option (Nat × Nat) :=
  ((show Fin 8 from r.1.2.1).val, (show Bool from r.1.2.2.1),
    r.2.2.bind (fun claim => if claim.1.1 = r.1.1 then
      some (selectedValue claim.1, (claim.2 ⟨⟩).val) else none))

/-- The rejecting replay returns the same numerical statement and output-oracle value. -/
def oracleReplayResult (b c : Bool) : Nat × Bool × Option (Nat × Nat) :=
  selectedRunSummary (evalWithAnswerFn (selectedAnswers c)
    (selectedVerifier.run 0 (stmt 0).2 (selectedProver b)))

/-- Rejection depends on the challenge while carrier selection remains prover-authored. -/
theorem oracleReplayResult_eq (b c : Bool) :
    oracleReplayResult b c = (7, c, if c then some (7, 7) else none) := by
  unfold oracleReplayResult
  erw [selectedScriptedRun_eq]
  cases b <;> cases c <;> rfl

/-- info: (7, true, 7) -/
#guard_msgs in
#eval evalWithAnswerFn ⟨fun q : PEmpty.{1} => q.elim⟩ (replayResult true true)

/-- info: (7, false, 7) -/
#guard_msgs in
#eval evalWithAnswerFn ⟨fun q : PEmpty.{1} => q.elim⟩ (replayResult false false)

/-- info: (7, true, some (7, 7)) -/
#guard_msgs in
#eval oracleReplayResult false true

/-- info: (7, false, none) -/
#guard_msgs in
#eval oracleReplayResult true false

/-- The selected suffix's accepted statement and output oracle data. -/
def selectedClaim (b : Bool) (m : Fin 8) : SelectedOutput × (Unit → Fin 8) :=
  (⟨b, selectedMessage b m⟩, fun _ => m)

/-- The full selected verdict and the suffix game use exactly the same accepted claim. -/
theorem selectedVerdict (b c : Bool) (z : Stmt) (m : Fin 8) :
    closedVerdict selectedVerifier z (selectedPath b m c) =
      if (show Bool from c) then some (selectedClaim b m) else none := by
  cases b <;> cases c <;> rfl

/-- Removing the authored prefix preserves the exact plain verdict. -/
theorem plainVerdict_prepend (b : Bool) (z : Stmt)
    (tr : OracleTranscript (protocolSpec rounds)) :
    verdict plainVerifier z ⟨b, tr⟩ =
      verdict (plainSuffixVerifier b) z tr := by
  cases b <;> kernel_rfl

/-- Removing the authored prefix preserves the exact closed verdict. -/
theorem oracleVerdict_prepend (b : Bool) (z : Stmt)
    (tr : OracleTranscript (protocolSpec rounds)) :
    closedVerdict selectedVerifier z ⟨b, tr⟩ =
      closedVerdict (oracleSuffixVerifier b) z tr := by
  cases b <;> kernel_rfl

/-- The closed relation reads the output oracle without encoding its selected carrier. -/
def selectedRelation (_b : Bool) (_ : Stmt) (_ : OracleTranscript (protocolSpec rounds))
    (claim : SelectedOutput × (Unit → Fin 8)) (w : Nat) : Prop :=
  w ≤ (claim.2 ⟨⟩).val

/-- The original leaf-state equivalence holds in both authored finite carriers. -/
theorem fullTranscript_selectedClosedAccepted_iff (b : Bool) (z : Stmt)
    (tr : OracleTranscript (protocolSpec rounds)) (w : Nat) :
    knowledge.toFun z (completeSpine oracleRoles tr) (completeMoves oracleRoles tr)
      (knowledge.leafWitness z tr w) ↔
      ∃ claim, closedVerdict (oracleSuffixVerifier b) z tr = some claim ∧
        selectedRelation b z tr claim w := by
  erw [fullTranscript_iff]
  rcases tr with ⟨m, ⟨c, ⟨⟩⟩⟩
  have obs : closedVerdict (oracleSuffixVerifier b) z (path m c) =
      if (show Bool from c) then some (selectedClaim b m) else none := by
    cases b <;> cases c <;> rfl
  erw [obs]
  cases b <;> cases c <;>
    simp [valid, selectedRelation, selectedClaim, selectedMessage]

/-- An accepted selected claim satisfies the original leaf knowledge state. -/
theorem fullTranscript_of_selectedClosedAccepted (b : Bool) (z : Stmt)
    (tr : OracleTranscript (protocolSpec rounds))
    (claim : SelectedOutput × (Unit → Fin 8)) (w : Nat)
    (accepted : closedVerdict (oracleSuffixVerifier b) z tr = some claim)
    (related : selectedRelation b z tr claim w) : valid z tr w :=
  (fullTranscript_iff z tr w).mp ((fullTranscript_selectedClosedAccepted_iff b z tr w).mpr ⟨claim,
    accepted, related⟩)

/-- A restoration game with the authored selector retained in the returned public transcript. -/
def selectedClosedGame (b : Bool)
    (adv : OracleComp (oracleSpec Stmt Unit rounds) (Stmt × Messages Unit rounds × Nat)) :
    OracleComp (oracleSpec Stmt Unit rounds)
      (Stmt × OracleTranscript selectedProtocolSpec × Option (SelectedOutput × (Unit → Fin 8)) ×
        Nat) :=
  (fun r => ⟨r.1, ⟨b, r.2.1⟩,
    closedVerdict selectedVerifier r.1 ⟨b, r.2.1⟩, r.2.2⟩) <$>
    restoredExecution rounds adv

/-- Every bounded adaptive adversary retains the original one-round knowledge-error bound. -/
theorem selectedGame_bound (b : Bool)
    (adv : OracleComp (oracleSpec Stmt Unit rounds) (Stmt × Messages Unit rounds × Nat))
    (Q : Nat) (hQ : IsTotalQueryBound adv Q) :
    Pr{let r ← ((StatefulOracle.cached _).experiment (selectedClosedGame b adv).liftCompRight)}[
      (∃ claim, r.2.2.1 = some claim ∧
        r.2.2.2 ≤ (claim.2 ⟨⟩).val) ∧
      ∀ wit ∈ knowledge.extractAlong r.1 r.2.1.2 r.2.2.2, ¬ Rin r.1 wit] ≤
      (Q + rounds.length) * (1 / 2) := by
  have h := stateRestoration_oracle_knowledge_soundness (oracleSuffixVerifier b)
    (selectedRelation b) knowledge (fun _ _ w => w) (fullTranscript_of_selectedClosedAccepted b)
      (1 / 2) bounded adv Q hQ
  erw [closedVerificationGame_eq, liftCompRight, liftComp_map,
    StatefulOracle.experiment_map, prEvent_map] at h
  erw [selectedClosedGame, liftCompRight, liftComp_map, StatefulOracle.experiment_map, prEvent_map]
  simp only [selectedRelation] at h
  apply le_trans (le_of_eq ?_) h
  congr 1

/-- The full selected verdict agrees with the game for every possible table. -/
theorem selectedGame_eval (b : Bool) (table : Table Stmt Unit rounds) :
    evalWithAnswerFn (QueryImpl.ofFn table) (selectedClosedGame b adversary) =
      ⟨stmt 0, selectedPath b 7 (table key),
        closedVerdict selectedVerifier (stmt 0) (selectedPath b 7 (table key)), 6⟩ := by
  erw [selectedClosedGame, evalWithAnswerFn_map, restoredExecution_eval]
  rfl

/-- The selected-output game returns the same verdict as replaying the real parties. -/
theorem selectedGame_eval_run (b : Bool) (table : Table Stmt Unit rounds) :
    let game := evalWithAnswerFn (QueryImpl.ofFn table) (selectedClosedGame b adversary)
    evalWithAnswerFn (selectedAnswers (table key))
      (selectedVerifier.run 0 (stmt 0).2 (selectedProver b)) =
        ⟨game.2.1, ⟨⟩, game.2.2.1⟩ := by
  erw [selectedGame_eval, selectedVerdict]
  exact selectedScriptedRun_eq b (table key)

/-- The plain relation keeps challenge-based acceptance while its carrier is authored. -/
def selectedPlainRelation (_b : Bool) (_ : Stmt) (tr : OracleTranscript (protocolSpec rounds))
    (out : SelectedOutput) (w : Nat) : Prop :=
  (show Bool from tr.2.1) = true ∧ w ≤ selectedValue out

/-- The always-returning plain verifier satisfies the original leaf-state relation. -/
theorem fullTranscript_of_selectedAccepted (b : Bool) (z : Stmt)
    (tr : OracleTranscript (protocolSpec rounds)) (out : SelectedOutput) (w : Nat)
    (accepted : verdict (plainSuffixVerifier b) z tr = some out)
    (related : selectedPlainRelation b z tr out w) : valid z tr w := by
  rcases tr with ⟨m, ⟨c, ⟨⟩⟩⟩
  cases b <;> cases accepted <;> exact related

/-- The plain restoration game returns the full path and the always-returning verdict. -/
def selectedPlainGame (b : Bool)
    (adv : OracleComp (oracleSpec Stmt Unit rounds) (Stmt × Messages Unit rounds × Nat)) :
    OracleComp (oracleSpec Stmt Unit rounds)
      (Stmt × OracleTranscript selectedProtocolSpec × Option SelectedOutput × Nat) :=
  (fun r => ⟨r.1, ⟨b, r.2.1⟩, verdict plainVerifier r.1 ⟨b, r.2.1⟩, r.2.2⟩) <$>
    restoredExecution rounds adv

/-- The frozen plain-game bound holds in each selected output carrier. -/
theorem selected_actual_game_bound (b : Bool) :
    Pr{let r ← ((StatefulOracle.cached _).experiment
      (selectedPlainGame b adversary).liftCompRight)}[
      (∃ out, r.2.2.1 = some out ∧ (show Bool from r.2.1.2.2.1) = true ∧
        r.2.2.2 ≤ selectedValue out) ∧
      ∀ wit ∈ knowledge.extractAlong r.1 r.2.1.2 r.2.2.2, ¬ Rin r.1 wit] ≤ 1 / 2 := by
  let experiment : ProbComp (Stmt × OracleTranscript (protocolSpec rounds) × Nat) :=
    ((StatefulOracle.cached _).experiment (restoredExecution rounds adversary).liftCompRight)
  let bad : Stmt × OracleTranscript (protocolSpec rounds) × Nat → Prop := fun r =>
    valid r.1 r.2.1 r.2.2 ∧
      ∀ wit ∈ knowledge.extractAlong r.1 r.2.1 r.2.2, ¬ Rin r.1 wit
  have h : Pr{let r ← experiment}[bad r] ≤ ((0 : Nat) + rounds.length) * (1 / 2 : ENNReal) :=
    restoredExecution_knowledge_soundness knowledge (1 / 2) bounded
      (fun _ _ w => w) adversary 0 trivial
  have coefficient : ((0 : Nat) + rounds.length) * (1 / 2 : ENNReal) = 1 / 2 := by
    norm_num [rounds]
  have h0 : Pr{let r ← experiment}[bad r] ≤ 1 / 2 := h.trans_eq coefficient
  erw [selectedPlainGame, liftCompRight, liftComp_map, StatefulOracle.experiment_map, prEvent_map]
  refine le_trans (prEvent_mono experiment _ bad ?_) h0
  rintro ⟨z, tr, w⟩ ⟨⟨out, accepted, hc, related⟩, failure⟩
  have accepted' : verdict (plainSuffixVerifier b) z tr = some out :=
    (plainVerdict_prepend b z tr).symm.trans accepted
  exact ⟨fullTranscript_of_selectedAccepted b z tr out w accepted' ⟨hc, related⟩, failure⟩

/-- The plain frozen output-state equivalence holds at every authored branch and transcript. -/
theorem fullTranscript_selectedAccepted_iff (b : Bool) (z : Stmt)
    (tr : OracleTranscript (protocolSpec rounds)) (w : Nat) :
    knowledge.toFun z (completeSpine oracleRoles tr) (completeMoves oracleRoles tr)
      (knowledge.leafWitness z tr w) ↔
      ∃ out, verdict (plainSuffixVerifier b) z tr = some out ∧
        selectedPlainRelation b z tr out w := by
  erw [fullTranscript_iff]
  rcases tr with ⟨m, ⟨c, ⟨⟩⟩⟩
  have obs : verdict (plainSuffixVerifier b) z (path m c) =
      some ⟨b, selectedMessage b m⟩ := by cases b <;> rfl
  erw [obs]
  cases b <;> constructor
  · intro h
    exact ⟨_, rfl, h⟩
  · rintro ⟨out, h, related⟩
    cases h
    exact related
  · intro h
    exact ⟨_, rfl, h⟩
  · rintro ⟨out, h, related⟩
    cases h
    exact related

/-- Each selected protocol draws the original uniform challenge after its authored prefix. -/
def selectedDraw : QueryImpl (challengeSpec oracleRoles selectedProtocolSpec) ProbComp where
  toFun
  | ⟨.inl _, h⟩ => nomatch h
  | ⟨.inr ⟨_, n⟩, h⟩ => uniformDraw rounds ⟨n, h⟩

/-- The prover authors its selector and oracle message before receiving the sampled challenge. -/
def selectedProbProver (b : Bool) (m : Fin 8) :
    Focal oracleRoles ProbComp selectedProtocolSpec (fun _ => Unit) :=
  pure ⟨b, pure ⟨m, pure fun _ => pure ⟨⟩⟩⟩

/-- The full interaction's challenge marginal is uniform for every input, selector and message. -/
theorem selected_fresh (_z : Nat) (b : Bool) (m : Fin 8) :
    (fun r => (show Bool from r.1.2.2.1)) <$>
      Interaction.TwoParty.Lens.run selectedProtocolSpec (selectedProbProver b m)
        (sampler oracleRoles selectedProtocolSpec selectedDraw) = ($ᵗ Bool) := by
  change (fun c : Bool => c) <$> ($ᵗ Bool) = ($ᵗ Bool)
  exact LawfulFunctor.id_map _

/-- The frozen zero-query closed-game row holds in both authored branches. -/
theorem selected_actual_oracle_game_bound (b : Bool) :
    Pr{let r ← ((StatefulOracle.cached _).experiment
      (selectedClosedGame b adversary).liftCompRight)}[
      (∃ claim, r.2.2.1 = some claim ∧
        r.2.2.2 ≤ (claim.2 ⟨⟩).val) ∧
      ∀ wit ∈ knowledge.extractAlong r.1 r.2.1.2 r.2.2.2, ¬ Rin r.1 wit] ≤ 1 / 2 := by
  simpa [rounds] using selectedGame_bound b adversary 0 trivial

/-- Both uniformly coin-selected adversaries retain the selected-output bound. -/
theorem selected_actual_coin_game_bound (b : Bool) :
    Pr{let r ← ((OptionT.lift ($ᵗ Bool) : OptionT ProbComp Bool) >>= fun coin =>
      OptionT.lift ((StatefulOracle.cached _).experiment
          (selectedClosedGame b (coinAdversary coin)).liftCompRight))}[
      (∃ claim, r.2.2.1 = some claim ∧
        r.2.2.2 ≤ (claim.2 ⟨⟩).val) ∧
      ∀ wit ∈ knowledge.extractAlong r.1 r.2.1.2 r.2.2.2, ¬ Rin r.1 wit] ≤ 1 / 2 := by
  apply prEvent_bind_le_of_forall_le
  intro coin
  erw [OptionT.prEvent_lift]
  apply le_trans (selectedGame_bound b (coinAdversary coin) 0 (by cases coin <;> trivial))
  simp [rounds]

/-- Failed private coins give zero mass for the selected-output game as well. -/
example (b : Bool) :
    Pr{let _r ← ((failure : OptionT ProbComp Bool) >>= fun coin => OptionT.lift
      ((StatefulOracle.cached _).experiment
        (selectedClosedGame b (coinAdversary coin)).liftCompRight))}[True] =
    0 := by
  simp [failure_bind]

/-- Additional coverage: the tag of the output oracle, and so the carrier and interface it answers
through, follow the public path. -/
def varyingVerifier : OracleVerifier selectedProtocolSpec Nat SelectedOutput
    emptyFamily varyingFamily where
  verify _ v := readSelected v.path.1 v.path.2
  outputMap _ v := varyingMap v.path.1 v.path.2

/-- Both path-selected tags answer with the original message's numerical value. -/
example (b c : Bool) (z : Stmt) (m : Fin 8) :
    closedVerdict varyingVerifier z (selectedPath b m c) =
      some (⟨b, selectedMessage b m⟩, fun _ => ⟨b, selectedMessage b m⟩) := by
  cases b <;> rfl

/-- A full restoration game whose returned output oracle has the tag of the path of the protocol
spec. -/
def varyingGame (b : Bool) : OracleComp (oracleSpec Stmt Unit rounds)
    (Stmt × OracleTranscript selectedProtocolSpec ×
      Option (SelectedOutput × (Unit → SelectedOutput)) × Nat) :=
  (fun r => ⟨r.1, ⟨b, r.2.1⟩, closedVerdict varyingVerifier r.1 ⟨b, r.2.1⟩,
    r.2.2⟩) <$> restoredExecution rounds adversary

/-- The varying-family game retains every table's challenge and the original message seven. -/
example (b : Bool) (table : Table Stmt Unit rounds) :
    evalWithAnswerFn (QueryImpl.ofFn table) (varyingGame b) =
      ⟨stmt 0, selectedPath b 7 (table key),
        some (⟨b, selectedMessage b 7⟩, fun _ => ⟨b, selectedMessage b 7⟩), 6⟩ := by
  erw [varyingGame, evalWithAnswerFn_map, restoredExecution_eval]
  cases b <;> rfl

/-- Rejection on false has no related claim in either authored output carrier. -/
example (b : Bool) (z : Stmt) (m : Fin 8)
    (relation : SelectedOutput × (Unit → Fin 8) → Prop) :
    ¬ ∃ claim, closedVerdict selectedVerifier z (selectedPath b m false) = some claim ∧
      relation claim := by
  erw [selectedVerdict]
  simp

end Interactive.StateRestorationTests

section GeneralMoves

universe uA

variable {P : PFunctor.{uA, 0}} {roles : PFunctor.Lens P rolePoly0}
  {StmtIn : Type} {WitIn : StmtIn → Type} {a : P.A} {next : P.B a → FreeM P Unit}
  {W : StmtIn → Generic.Transcript roles (.liftBind a next) → Type}
  {relIn : (stmt : StmtIn) → WitIn stmt → Prop}
  {valid : (stmt : StmtIn) → (tr : Generic.Transcript roles (.liftBind a next)) → W stmt tr → Prop}

/-- The shared first-move lemma applies to any move functor through an ordinary import. -/
example (F : KnowledgeStateFunction roles (.liftBind a next)
    StmtIn W WitIn relIn valid) (stmt : StmtIn) (x : Move roles a)
    (tr : Generic.Transcript roles (next (roles.toFunB a x))) (w : W stmt ⟨x, tr⟩) :
    F.BadChallengeAlong stmt ⟨x, tr⟩ w ↔
      (let after := (F.child x).extractFrom stmt (.root _) ⟨⟩ tr
        (cast (congrArg (fun tr => W stmt ⟨x, tr⟩)
          (PartialTranscriptAt.completeWith_root roles tr).symm) w)
      owner roles a = .receiver ∧
        ¬ F.toFun stmt (.root _) ⟨⟩ (F.extractStep stmt (.root _) ⟨⟩ x after) ∧
        (F.child x).toFun stmt (.root _) ⟨⟩ after) ∨
      (F.child x).BadChallengeAlong stmt tr w :=
  F.badChallengeAlong_liftBind stmt x tr w

end GeneralMoves

run_cmd do
  for decl in [``Interactive.StateRestoration.complete_support_matches,
      ``Interactive.StateRestoration.run_scriptedProver_of_mem_support,
      ``Interactive.StateRestorationTests.plainScriptedRun_eq,
      ``Interactive.StateRestorationTests.selectedScriptedRun_eq,
      ``Interactive.StateRestorationTests.replayResult_eq,
      ``Interactive.StateRestorationTests.oracleReplayResult_eq,
      ``Interactive.StateRestorationTests.fullTranscript_selectedClosedAccepted_iff,
      ``Interactive.StateRestorationTests.fullTranscript_selectedAccepted_iff,
      ``Interactive.StateRestorationTests.selected_fresh,
      ``Interactive.StateRestorationTests.selectedGame_bound,
      ``Interactive.StateRestorationTests.selected_actual_game_bound,
      ``Interactive.StateRestorationTests.selected_actual_oracle_game_bound,
      ``Interactive.StateRestorationTests.selected_actual_coin_game_bound,
      ``Interactive.StateRestorationTests.selectedGame_eval_run] do
    for ax in ← Lean.collectAxioms decl do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax} in {decl}"
