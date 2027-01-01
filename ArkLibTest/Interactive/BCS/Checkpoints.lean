/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/

import ArkLib.Interactive.BCS.Reduction

/-!
# Interactive openings and publication checkpoints

## Main definitions

* `delegate` plays two batches and delegates the selected one to the extraction game.
* `record` runs a compiled prover whose first commitment the source never reads.
* `projected` runs the chooser and source prover and retains the compiled record.

## Implementation notes

The oracle indices identify each caller. Only the verifier asks for index 9. Fixing the
challenger's bit separately from the prover's local draws makes a misplaced draw observable.

## References

* [Chiesa, A., and Yogev, E., *Building Cryptographic Proofs from Hash Functions*][ChiesaYogev2024],
  Lemma 24.3.2.

Parts of this file were produced with Claude (Anthropic) and Codex (OpenAI).
-/

namespace Interactive.BCS.Tests.Cuts

open Interaction PFunctor FreeM Interaction.TwoParty.Lens OracleComp OracleSpec
open FunctionalCommitment

/-- The query index records the origin of a call. -/
abbrev calls : OracleSpec ℕ := ℕ →ₒ Bool

/-- Return a single bit. -/
abbrev bit : OracleInterface Bool where
  Query := Unit
  spec := Unit →ₒ Bool
  answer x _ := x

/-- Log one query from the prover. -/
def ask (i : ℕ) : OracleComp (unifSpec + calls) Bool :=
  QueryImpl.id' (unifSpec + calls) (.inr i)

/-- Answer the challenge by echoing the bit. -/
abbrev echo : FunctionalCommitment calls Bool bit where
  PP := Unit
  Cm := Bool
  Aux := Unit
  setup := pure ()
  commit _ d := pure (d, ())
  openProtocolSpec _ := .challenge Bool (.message Bool fun _ => .done)
  prover _ _ _ _ _ _ := pure fun b => pure ⟨b, pure ⟨⟩⟩
  verifier _ := ⟨fun stmt tr => OptionT.mk do
    let _ ← QueryImpl.id' calls 9
    return if BEq.beq (α := Bool) tr.1 tr.2.1 && BEq.beq (α := Bool) stmt.2.1 stmt.2.2
      then some ⟨⟩ else none⟩

/-- The challenger sends a bit chosen by the test. -/
def fixed (b : Bool) : echo.ChallengeSampler :=
  fun _ => ⟨fun | ⟨.inl _, _⟩ => (pure b : ProbComp Bool)⟩

/-- Both oracle messages use the same opening protocol. -/
abbrev pairSpec : OracleProtocolSpec := .oracle Bool bit (.oracle Bool bit .done)

/-- One delegation target. -/
abbrev target : OracleScheme calls := ⟨Bool, bit, echo, (), inferInstanceAs (DecidableEq Unit)⟩

/-- Both oracle nodes use the same commitment scheme. The test can select either node. -/
abbrev schemes : Schemes calls pairSpec := (target.scheme, target.scheme, ⟨⟩)

/-- The prover opens a single position in each batch. -/
abbrev requests : Claims schemes ⟨(), (), ⟨⟩⟩ :=
  (⟨[()], fun _ => true⟩, ⟨[()], fun _ => true⟩, ())

/-- The second response combines the first response and the local challenge. -/
def replies : OpeningStrategy calls (openings schemes _ requests) :=
  pure fun b => pure ⟨b, pure fun c => pure ⟨(b : Bool) ^^ c, do
    let _ ← ask (if (b : Bool) ^^ c then 8 else 7)
    pure ⟨⟩⟩⟩

/-- Select exactly one oracle node. -/
def select (second : Bool) : NodeSelection schemes target
  | .inl _ => if second then none else some ⟨rfl⟩
  | .inr (.inl _) => if second then some ⟨rfl⟩ else none
  | .inr (.inr i) => nomatch i

/-- Publish a commitment and submit the selected batch. If the test selects the second
batch, run the first batch locally. -/
def delegate (second : Bool) : echo.sequentialBatch.OnlineAdversary := fun _ => do
  let _ ← QueryImpl.id' (unifSpec + calls + (Bool →ₒ Unit)) (.inr true)
  liftCompLeft (selectBatch target schemes (select second) _ requests
    ⟨fun
      | ⟨.inl _, _⟩ => (pure true : ProbComp Bool)
      | ⟨.inr ⟨_, .inr ⟨_, .inl _⟩⟩, _⟩ => (pure false : ProbComp Bool)⟩ replies)

/-- Interpret private draws and ambient calls deterministically. -/
def responses : QueryImpl (unifSpec + calls) Id where
  toFun
  | .inl n => (0 : Fin (n+1))
  | .inr _ => true

/-- Observe acceptance, the prover's final query, and the additional verifier query. -/
def observe (second b : Bool) : List Bool × List ℕ × List ℕ :=
  let (z, log) := simulateQ responses (echo.sequentialBatch.onlineExtractionGame
    (echo.sequentialBatchSampler (fixed b)) (delegate second)).withQueryLog
  (z.openings.map (·.accepted), z.finalLog.map (·.1), log.snd.map (·.1))

/--
info: [([true], [7], [7, 9]), ([true], [8], [8, 9]), ([false], [8], [8, 9]), ([false], [7], [7, 9])]
-/
#guard_msgs in
#eval [false, true].flatMap fun second => [false, true].map (observe second)

/-- Check equality without an opening message and make the verifier's query observable. -/
abbrev silent : FunctionalCommitment calls Bool bit where
  PP := Unit
  Cm := Bool
  Aux := Unit
  setup := pure ()
  commit _ d := pure (d, ())
  openProtocolSpec _ := .done
  prover _ _ _ _ _ _ := pure ⟨⟩
  verifier _ := ⟨fun stmt _ => OptionT.mk do
    let _ ← QueryImpl.id' calls 9
    return if BEq.beq (α := Bool) stmt.2.1 stmt.2.2 then some ⟨⟩ else none⟩

/-- A single source challenge separates the commitments. -/
abbrev source : OracleProtocolSpec :=
  .oracle Bool bit (.challenge Bool (.oracle Bool bit .done))

/-- Both oracle messages use silent openings. -/
abbrev layout : Schemes calls source :=
  (⟨silent, (), inferInstanceAs (DecidableEq Unit)⟩,
   ⟨silent, (), inferInstanceAs (DecidableEq Unit)⟩, ⟨⟩)

/-- The verifier never queries the first oracle message. -/
def decision : OracleVerifier source Unit Bool .empty .empty where
  verify _ v := match v with
    | ⟨(), ⟨_, ⟨(), ⟨⟩⟩⟩⟩ =>
      let spec := (pathBundle .empty source ⟨(), (), (), ⟨⟩⟩).spec
      OptionT.mk do
        let a ← (liftM (spec.query (.inr (.inr (.inl ())))) : OracleComp spec Bool)
        return some a
  outputMap _ _ := OracleMap.toEmpty _

/-- Empty batch followed by a singleton. -/
abbrev claims : Claims layout ⟨(), (), (), ⟨⟩⟩ :=
  (⟨[], Fin.elim0⟩, ⟨[()], fun _ => true⟩, ())

/-- The chooser and each stage of the prover issue distinct queries. -/
def player (oversize : Bool) :
    AdaptiveProver calls (Unit × OracleBundle.empty.Data) (protocol layout) (fun _ => Unit) where
  State := Unit
  choose := do
    let _ ← ask 0
    return (((), ()), ())
  prover _ _ := do
    let a ← ask 1
    return ⟨a, do
      let _ ← ask 2
      return fun _ => do
        let b ← ask 3
        let leaf := do
          let _ ← ask 4
          pure ()
        let extra : Claims layout ⟨(), (), (), ⟨⟩⟩ :=
          (⟨[], Fin.elim0⟩, ⟨[(), ()], fun _ => true⟩, ())
        return ⟨b, if oversize then pure ⟨extra, leaf⟩ else pure ⟨claims, leaf⟩⟩⟩

/-- No batch produces a second challenge. -/
theorem no_more (c : Claims layout ⟨(), (), (), ⟨⟩⟩) :
    openings layout _ c = .done := by
  have stop (qs : List bit.Query) : Batch.protocol silent qs = .done := by
    induction qs with
    | nil => rfl
    | cons _ _ ih => exact ih
  change (Batch.protocol silent c.1.1).append
    (fun _ => (Batch.protocol silent c.2.1.1).append fun _ => ProtocolSpec.done) = _
  rw [stop, stop]
  rfl

/-- Answer the unique challenge and all world calls. -/
def handle : QueryImpl (unifSpec + (calls + challengeSpec plainRoles (protocol layout))) Id where
  toFun
  | .inl n => (0 : Fin (n+1))
  | .inr (.inl _) => true
  | .inr (.inr ⟨.inr ⟨_, .inl _⟩, _⟩) => (true : Bool)
  | .inr (.inr ⟨.inr ⟨_, .inr ⟨_, .inr ⟨_, .inr ⟨c, i⟩⟩⟩⟩, _⟩) => by
    exact False.elim ((show IsEmpty (Node (openings layout _ c)) by
      rw [no_more]
      exact inferInstanceAs (IsEmpty PEmpty)).false i)

/-- Assemble the same trace as the security experiment and retain the verifier log too. -/
def record : Trace calls (protocol layout) (fun _ => Unit) (Unit × OracleBundle.empty.Data) Bool ×
    QueryLog calls :=
  let ((x, st), log) := simulateQ responses (player false).choose.withQueryLog
  let (obs, seg, vlog) := simulateQ handle
    ((verifier layout decision).runWithProverLogSegments x ((player false).prover x st))
  (⟨x, log.snd, obs, seg⟩, vlog)

/-- info: (some true, [[0, 1], [0, 1, 2, 3], [0, 1, 2, 3, 4], [9]]) -/
#guard_msgs in
#eval (record.1.obs.2.2, [record.1.cut 0, record.1.cut 1,
  record.1.initial ++ record.1.segments.concat, record.2].map fun l => l.map (·.1))

/-- Change the extracted first bit exactly when the leaf query enters the log. -/
def budgets : Budgets layout
  | .inl _ => ⟨⟨fun _ _ log => log.any fun e => (e.1 : ℕ) == 4⟩, 0, 1⟩
  | .inr (.inl _) => ⟨⟨fun _ cm _ => cm⟩, 1, 1⟩
  | .inr (.inr i) => nomatch i

/-- Reconstruct the first bit from either the online cuts or the final log. -/
def first (online : Bool) : Bool :=
  let z := record.1
  let logs := if online then z.cut else fun _ => z.initial ++ z.segments.concat
  (extractTranscript layout budgets.extractors z.obs.1 logs).1

/-- info: (false, true) -/
#guard_msgs in
#eval (first true, first false)

-- Drift alone can cause an accepted extraction failure on an unread oracle message.
example : AcceptedExtractionFailure layout budgets (fun i => i = .inl ()) record.1 := by
  refine ⟨rfl, Or.inl ⟨rfl, Or.inr ?_⟩⟩
  change first true ≠ first false
  decide

local instance sourceSampleable (c : ChallengeNode oracleRoles source) :
    SampleableType (challengeSpec oracleRoles source c) := by
  rcases c with ⟨_ | ⟨_, _ | ⟨_, _ | ⟨_, i⟩⟩⟩, h⟩
  · contradiction
  · exact inferInstanceAs (SampleableType Bool)
  · contradiction
  · exact i.elim

local instance (c : ChallengeNode plainRoles (protocol layout)) :
    SampleableType (challengeSpec plainRoles (protocol layout) c) :=
  protocolSampleable layout sourceSampleable (fun
    | .inl _ => fun _ i => i.val.elim
    | .inr (.inl _) => fun _ i => i.val.elim
    | .inr (.inr i) => nomatch i) c

/-- Each extractor recognizes precisely the queries up to its own publication. -/
private def atSend : Extractors layout
  | .inl _ => ⟨fun _ _ log => log.map (·.1) == [0, 1]⟩
  | .inr (.inl _) => ⟨fun _ _ log => log.map (·.1) == [0, 1, 2, 3]⟩
  | .inr (.inr i) => nomatch i

private def world : StatefulOracle unifSpec calls :=
  ⟨Unit, pure (), ⟨fun _ st => pure (false, st)⟩⟩

private def withCoins {α : Type} (p : ProbComp α) : α :=
  simulateQ (r := Id) (⟨fun n => (0 : Fin (n + 1))⟩ : QueryImpl unifSpec Id) p

/-- The world supplies `false` for both commitments. Both extracted messages should be `true`. -/
private def projected (challenge : Bool) :
    Bool × Bool × Record (Unit × OracleBundle.empty.Data) (protocol layout) (fun _ => Unit) :=
  let (input, state) := withCoins (choose layout world (player false))
  let ⟨a, more⟩ := withCoins (reductionProver layout world atSend (player false) input state)
  let ⟨b, leaf⟩ := withCoins ((withCoins more) challenge)
  (a, b, withCoins leaf)

-- Check the saved input, full transcript (including claims and openings) and prover output.
example (challenge : Bool) : projected challenge =
    (true, true, ((), ()), ⟨⟨false, challenge, false, claims, ⟨⟩⟩, ()⟩) := rfl

/-- info: (true, true, false, true, false) -/
#guard_msgs in
#eval show Bool × Bool × Bool × Bool × Bool from
  let (a, b, _, ⟨⟨r, c, s, _, _⟩, _⟩) := projected true
  (a, b, r, c, s)

/-- Delegate the second commitment to the actual online game. -/
def submitted (oversize : Bool) : List (List ℕ) × List Bool × List ℕ :=
  let b := oracleScheme layout (.inr (.inl ()))
  let mark : NodeSelection layout b := fun
    | .inl _ => none
    | .inr (.inl _) => some ⟨rfl⟩
    | .inr (.inr i) => nomatch i
  let sampler : silent.ChallengeSampler := fun _ => ⟨fun i => i.val.elim⟩
  let z := simulateQ responses (silent.sequentialBatch.onlineExtractionGame
    (silent.sequentialBatchSampler sampler) (adversary layout decision (player oversize) b mark))
  (z.checkpoints.map (fun pt => pt.log.map (·.1)), z.openings.map (·.accepted),
    z.finalLog.map (·.1))

-- A duplicate in the second batch prevents submission without suppressing the leaf query.
/-- info: [([[0, 1, 2, 3]], [true], [0, 1, 2, 3, 4]), ([[0, 1, 2, 3]], [], [0, 1, 2, 3, 4])] -/
#guard_msgs in
#eval [submitted false, submitted true]

end Interactive.BCS.Tests.Cuts
