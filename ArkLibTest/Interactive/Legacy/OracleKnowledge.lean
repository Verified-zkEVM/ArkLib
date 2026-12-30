/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
import ArkLib.Interactive.Legacy.OracleKnowledge
import ArkLibTest.Interactive.Support

/-! Acceptance examples for the straight-line knowledge-soundness transfer of embedded legacy
oracle verifiers. The legacy shared oracle is the empty spec `[]ₒ`, the only one the bridges
accept. The decision reads the input oracle and a message through its oracle interface. The
extractor adds `1000` times the length of both shared-oracle logs to the output witness, so its
witness records that both logs are empty. -/

open PFunctor PFunctor.FreeM OracleComp OracleSpec Interactive Interaction Interaction.TwoParty.Lens
  _root_.ProtocolSpec Interactive.TestFixtures

namespace Interactive.Legacy.OracleKnowledgeTests

/-- A message, a challenge, then a second message. -/
def twoWay : _root_.ProtocolSpec 3 := ⟨!v[.P_to_V, .V_to_P, .P_to_V], !v[Nat, Bool, Nat]⟩

instance twoWayOracles : ∀ i, OracleInterface (twoWay.Message i) :=
  fun _ => OracleInterface.instDefault

/-- One input oracle statement. -/
abbrev InStmt : Unit → Type := fun _ => Nat

instance : ∀ i, OracleInterface (InStmt i) := fun _ => OracleInterface.instDefault

/-- Two forwarded output oracles: the input oracle (`true`) and the first message (`false`). -/
abbrev OutCopy : Bool → Type := fun _ => Nat

instance : ∀ i, OracleInterface (OutCopy i) := fun _ => OracleInterface.instDefault

/-- The legacy decision's oracles: the empty shared oracle, the input oracle and the messages. -/
abbrev DecisionSpec := emptySpec0 + ([InStmt]ₒ + [twoWay.Message]ₒ)

/-- The legacy decision: query the input oracle and the last message, and accept with their sum
plus the statement when the challenge is `true`. -/
def decide (stmt : Nat) (ch : twoWay.Challenges) : OptionT (OracleComp DecisionSpec) Nat := do
  let a ← OptionT.lift (query (spec := DecisionSpec) (.inr (.inl ⟨(), ()⟩)))
  let b ← OptionT.lift (query (spec := DecisionSpec) (.inr (.inr ⟨⟨2, rfl⟩, ()⟩)))
  bif (show Bool from ch ⟨1, rfl⟩)
    then pure (stmt + (show Nat from a) + (show Nat from b))
    else failure

/-- The legacy oracle verifier; its output oracles forward the input oracle and the first
message. -/
def copyVerifier : _root_.OracleVerifier emptySpec0 Nat InStmt Nat OutCopy twoWay where
  verify := decide
  outputOracle := .inl {
    embed := ⟨fun b => bif b then .inl () else .inr ⟨0, rfl⟩, by
      intro a b h; cases a <;> cases b <;> simp_all⟩
    hEq := fun b => by cases b <;> rfl
    outputInterface_heq := fun b => by cases b <;> rfl }

/-- A legacy oracle prover that sends its starting value as the first message. -/
def copyProver : _root_.OracleProver emptySpec0 Nat InStmt Nat Nat OutCopy Nat twoWay where
  PrvState _ := Nat
  input sw := sw.1.1 + (show Nat from sw.1.2 ()) + sw.2
  sendMessage
    | ⟨0, _⟩ => fun st => pure (st, st + 1)
    | ⟨1, h⟩ => nomatch h
    | ⟨2, _⟩ => fun st => pure (st * 10, st)
  receiveChallenge
    | ⟨0, h⟩ => nomatch h
    | ⟨1, _⟩ => fun st => pure (fun b => bif (show Bool from b) then st else 0)
    | ⟨2, h⟩ => nomatch h
  output st := pure ((st, fun b => bif b then st else st + 1), st + 100)

/-- A legacy straight-line extractor that reads the output witness and both shared-oracle logs:
the output witness plus `1000` times the number of entries in the two logs. -/
def logExtractor :
    _root_.Extractor.Straightline emptySpec0 (Nat × ∀ i, InStmt i) Nat Nat twoWay :=
  fun _ witOut _ proveLog verifyLog =>
    pure (witOut + 1000 * (proveLog.length + verifyLog.length))

/-- The input oracle holds `5`. -/
def five : ∀ i, InStmt i := fun _ => (5 : Nat)

/-! ### The transfers -/

example [∀ i, SampleableType (twoWay.Challenge i)] (world : StatefulOracle unifSpec emptySpec0)
    (relIn : Set ((Nat × ∀ i, InStmt i) × Nat)) (relOut : Set ((Nat × ∀ i, OutCopy i) × Nat))
    (ε : NNReal) :
    let oracle : StatefulOracle unifSpec _ :=
      .ofStateless (oracleChallengeImpl (_root_.ProtocolSpec.challengeQueryImpl (pSpec := twoWay)))
    (embedOracleVerifier copyVerifier).nonAdaptiveKnowledgeSoundnessWithExtractor oracle relIn
      relOut (knowledgeOutputDecoderOn (oracleProtocol twoWay))
      (liftOracleExtractor logExtractor.withCoins) ε ↔
      (copyVerifier.toVerifier.liftOracles
        (targetSpec := unifSpec + emptySpec0)).knowledgeSoundnessWith
        world.init world.withImports.impl
        relIn relOut (combinedExtractor logExtractor.withCoins) ε :=
  oracleNonAdaptiveKnowledgeSoundnessWithExtractor_iff world copyVerifier relIn relOut
    logExtractor.withCoins ε

example [∀ i, SampleableType (twoWay.Challenge i)] (world : StatefulOracle unifSpec emptySpec0)
    (relIn : Set ((Nat × ∀ i, InStmt i) × Nat)) (relOut : Set ((Nat × ∀ i, OutCopy i) × Nat))
    (ε : NNReal) :
    let oracle : StatefulOracle unifSpec _ :=
      .ofStateless (oracleChallengeImpl (_root_.ProtocolSpec.challengeQueryImpl (pSpec := twoWay)))
    (embedOracleVerifier copyVerifier).nonAdaptiveKnowledgeSoundness oracle relIn
      relOut (knowledgeOutputDecoderOn (oracleProtocol twoWay)) ε ↔
      ∃ E : _root_.Extractor.StraightlineWithCoins emptySpec0 (Nat × ∀ i, InStmt i) Nat Nat
          twoWay,
        (copyVerifier.toVerifier.liftOracles
          (targetSpec := unifSpec + emptySpec0)).knowledgeSoundnessWith
          world.init world.withImports.impl
          relIn relOut (combinedExtractor E) ε :=
  oracleNonAdaptiveKnowledgeSoundness_iff world copyVerifier relIn relOut ε

/-- The lifted extractor reads the decoded transcript: lowering it gives back the legacy
extractor's results. -/
example : liftOracleExtractor (lowerOracleExtractor (liftOracleExtractor logExtractor.withCoins)) =
    liftOracleExtractor (pSpec := twoWay) logExtractor.withCoins :=
  liftOracleExtractor_lowerOracleExtractor _

/-! ### Concrete extraction games

Statement `2`, input oracle `5`, witness `3`: the prover starts at `10`, sends `10`, then `110`,
and outputs statement `11` and witness `111`. The decision queries the input oracle and the last
message, and accepts with `2 + 5 + 110 = 117`; its output oracles are `5` and `10`. Both
shared-oracle logs are empty, so the extractor returns the output witness `111`. -/

/-- Constant legacy challenges. -/
def constChallenge (b : Bool) : (i : twoWay.ChallengeIdx) → twoWay.Challenge i
  | ⟨⟨0, _⟩, h⟩ => nomatch h
  | ⟨⟨1, _⟩, _⟩ => show Bool from b
  | ⟨⟨2, _⟩, h⟩ => nomatch h

/-- Constant challenges, on the oracle tree. -/
def oracleAnswers (b : Bool) :
    QueryImpl (challengeSpec oracleRoles (oracleProtocol twoWay)) Id := ⟨fun c =>
  (oracleChallengeMove 0 3 (Nat.zero_add 3) c).symm
    (constChallenge b (oracleChallengeRound 0 3 (Nat.zero_add 3) c))⟩

/-- Constant challenges, for the legacy challenge oracle. -/
def legacyAnswers (b : Bool) : QueryImpl (emptySpec0 + [twoWay.Challenge]ₒ) Id :=
  QueryImpl.add QueryImpl.empty ⟨fun q => constChallenge b q.1⟩

/-- The verdict, the verifier's output oracles, and the extracted witness of an oracle
extraction game. -/
def gameOutputs (z : Outcome oracleRoles (oracleProtocol twoWay)
    (fun _ => (Nat × (∀ i, OutCopy i)) × Nat) (Nat × (∀ i, OutCopy i)) × Option Nat) :
    Option (Nat × Nat × Nat) × Option Nat :=
  (z.1.2.2.map fun t => (t.1, t.2 true, t.2 false), z.2)

/-- The same outputs, read off the legacy knowledge program. -/
def legacyOutputs
    (r : Option ((Nat × ∀ i, InStmt i) × Option Nat × (Nat × ∀ i, OutCopy i) × Nat)) :
    Option (Option Nat × Nat × Nat × Nat × Nat) :=
  r.map fun x => (x.2.1, x.2.2.1.1, x.2.2.1.2 true, x.2.2.1.2 false, x.2.2.2)

/-- The embedded legacy prover, read as a prover with private coins that it never uses. -/
abbrev coinProver : OracleProverStrategy unifSpec (oracleProtocol twoWay)
    (fun _ => (Nat × (∀ i, OutCopy i)) × Nat) :=
  Generic.ProverStrategy.simulate (QueryImpl.empty (m := OracleComp unifSpec))
    (embedOracleProver copyProver 2 five 3)

/-- The oracle extraction game: the extractor sees two empty logs. -/
example : gameOutputs (simulateQ (withFixtureCoins (oracleAnswers true))
    ((embedOracleVerifier copyVerifier).extractionGame Interactive.Extractor.OutputReader.ofPair
      (liftOracleExtractor logExtractor.withCoins) (2, five) coinProver)) =
    (some (117, 5, 10), some 111) := by
  decide

/-- A rejected run extracts nothing. -/
example : gameOutputs (simulateQ (withFixtureCoins (oracleAnswers false))
    ((embedOracleVerifier copyVerifier).extractionGame Interactive.Extractor.OutputReader.ofPair
      (liftOracleExtractor logExtractor.withCoins) (2, five) coinProver)) =
    (none, none) := by
  decide

/-- The legacy knowledge program computes the same witness and outputs. -/
example : legacyOutputs (simulateQ (legacyAnswers true)
    (ambientLogged (copyProver.run (2, five) 3) >>=
      knowledgeTail [twoWay.Challenge]ₒ copyVerifier.toVerifier logExtractor (2, five))) =
    some (some 111, 117, 5, 10, 111) := by
  decide

example : legacyOutputs (simulateQ (legacyAnswers false)
    (ambientLogged (copyProver.run (2, five) 3) >>=
      knowledgeTail [twoWay.Challenge]ₒ copyVerifier.toVerifier logExtractor (2, five))) =
    none := by
  decide

end Interactive.Legacy.OracleKnowledgeTests
