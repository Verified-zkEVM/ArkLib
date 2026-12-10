/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/

import ArkLib.Interactive.Oracle.Cost
import ArkLibTest.Interactive.Oracle.HiddenSendRun
import ArkLibTest.Interactive.Oracle.RoutedAccess
import ArkLibTest.Interactive.Oracle.HiddenBitAccess
import VCVio.OracleComp.QueryTracking.CostModel.Simulation
import ArkLibTest.Interactive.Support

/-! Weighted query cost of routed decisions and query counts of logged runs. A cost bound of a
decision transfers through its route with VCVio's `WorstCaseCostBound.simulateQ` once every routed
query is bounded by its source charge. Query profiles are `QueryLog.countQ`, additive over
appended logs. -/

open PFunctor PFunctor.FreeM Interactive Interaction Interaction.TwoParty.Lens
  OracleComp OracleSpec

/-! ## The doubled export: `RoutedAccess.lean`

The prefix exports twice its message, reading the prefix oracle twice. The suffix decision reads
the export and its own oracle. -/

namespace Interactive.QueryCostTests
open Interactive.RoutedAccessTests

/-- Raw charges on the composed bundle: 1 for the prefix oracle, 3 for the suffix oracle. -/
def rawCost : CostModel rawBundle.spec Nat := ⟨fun q => match q with
  | .inl ⟨i, _⟩ => i.elim
  | .inr (.inl _) => 1
  | .inr (.inr _) => 3⟩

/-- Source charges on the suffix bundle: 2 for the export, 3 for the suffix's own oracle. -/
def sourceCost : CostModel suffixBundle.spec Nat := ⟨fun q => match q with
  | .inl _ => 2
  | .inr _ => 3⟩

-- QueryBounds 1, restated: the route is `suffixRoute` of `OracleVerifier.append`. Each routed
-- query costs at most its source charge. The export expands to two prefix-oracle queries of cost
-- 1, and the fresh query is the suffix-oracle query of cost 3.
/-- Routing each suffix query costs at most its assigned source charge. -/
theorem route_cost (v : ViewTranscript combined) (q : suffixBundle.spec.Domain) :
    WorstCaseCostBound ((route v).impl q) rawCost (sourceCost.queryCost q) := by
  rcases q with ⟨⟨⟩, q⟩ | (q | i)
  · cases q
    change WorstCaseCostBound (do
      let left : Nat ← liftM (rawBundle.spec.query prefixSlot)
      let right : Nat ← liftM (rawBundle.spec.query prefixSlot)
      pure (left + right)) rawCost 2
    refine WorstCaseCostBound.bind (A := 1) (B := 1)
      (worstCaseCostBound_query _ rawCost) fun _ => ?_
    refine WorstCaseCostBound.bind (A := 1) (B := 0)
      (worstCaseCostBound_query _ rawCost) fun _ => ?_
    exact (worstCaseCostBound_pure _ _ _).mpr le_rfl
  · cases q
    exact worstCaseCostBound_query suffixSlot rawCost
  · exact i.elim

-- QueryBounds 2, restated: the suffix decision program, over the suffix bundle, has weighted cost
-- at most 5.
/-- The suffix decision has weighted query cost at most five. -/
theorem program_cost : WorstCaseCostBound suffixProgram sourceCost 5 := by
  refine WorstCaseCostBound.bind (A := 2) (B := 3)
    (worstCaseCostBound_query (.inl ⟨(), ()⟩) sourceCost) fun _ => ?_
  refine WorstCaseCostBound.bind (A := 3) (B := 0)
    (worstCaseCostBound_query (.inr (.inl ())) sourceCost) fun _ => ?_
  exact (worstCaseCostBound_pure _ _ _).mpr le_rfl

-- QueryBounds 3, restated: the routed suffix decision has raw cost at most 5.
/-- The routed suffix decision has weighted query cost at most five. -/
theorem routed_cost (v : ViewTranscript combined) :
    WorstCaseCostBound (routedSuffix v) rawCost 5 :=
  program_cost.simulateQ (route v).impl (route_cost v)

/-- The routed program is available at the produced decision entry and costs at most five. -/
theorem routed_available_and_cost (a b : Nat) (v : ViewTranscript combined) :
    AllQueriesSatisfy (routedSuffix v) (rawAvailable a b) ∧
      WorstCaseCostBound (routedSuffix v) rawCost 5 :=
  ⟨routed_available a b v, routed_cost v⟩

example (v : ViewTranscript combined) :
    ∃ program : OracleComp rawBundle.spec Nat,
      program = routedSuffix v ∧ WorstCaseCostBound program rawCost 5 :=
  ⟨routedSuffix v, rfl, routed_cost v⟩

/-- The routed export query reads the prefix oracle twice. -/
theorem route_export (v : ViewTranscript combined) :
    (route v).impl (.inl ⟨(), ()⟩) = (do
      let left : Nat ← liftM (rawBundle.spec.query prefixSlot)
      let right : Nat ← liftM (rawBundle.spec.query prefixSlot)
      pure (left + right) : OracleComp rawBundle.spec Nat) := rfl

/-- The routed fresh query is the suffix-oracle query. -/
theorem route_fresh (v : ViewTranscript combined) :
    (route v).impl (.inr (.inl ())) =
      (liftM (rawBundle.spec.query suffixSlot) : OracleComp rawBundle.spec Nat) := rfl

/-- The routed suffix decision reads the prefix oracle twice, then the suffix oracle. -/
theorem routedSuffix_eq (v : ViewTranscript combined) : routedSuffix v = (do
    let left : Nat ← liftM (rawBundle.spec.query prefixSlot)
    let right : Nat ← liftM (rawBundle.spec.query prefixSlot)
    let fresh : Nat ← liftM (rawBundle.spec.query suffixSlot)
    pure (left + right + fresh)) := by
  kernel_rfl

-- QueryBounds 17: the routed suffix decision has a completed path of raw cost 5. Since the
-- shared prefix oracle is charged twice, 4 is not a bound.
example (v : ViewTranscript combined) : ¬ WorstCaseCostBound (routedSuffix v) rawCost 4 := by
  intro certificate
  have last := mem_support_costDist_query_bind suffixSlot
    (fun fresh : Nat => pure (0 + 0 + fresh)) (0 : Nat) rawCost (0, 1)
    (by rw [costDist_pure, mem_support_pure_iff])
  have middle := mem_support_costDist_query_bind prefixSlot (fun right : Nat => do
      let fresh : Nat ← liftM (rawBundle.spec.query suffixSlot)
      pure (0 + right + fresh)) (0 : Nat) rawCost _ last
  have member := mem_support_costDist_query_bind prefixSlot (fun left : Nat => do
      let right : Nat ← liftM (rawBundle.spec.query prefixSlot)
      let fresh : Nat ← liftM (rawBundle.spec.query suffixSlot)
      pure (left + right + fresh)) (0 : Nat) rawCost _ middle
  rw [routedSuffix_eq] at certificate
  exact absurd ((worstCaseCostBound_iff_support_bound _ _ _).1 certificate _ member) (by decide)

end Interactive.QueryCostTests

/-! ## The hidden-bit composition: `HiddenBitAccess.lean`

In the charged runtime history a reveal, by request or by challenge, costs 3 and a dummy request
1. Each input or export query costs 2, and the runtime's import, one coin, costs 1. -/

namespace Interactive.QueryCostTests
open Interactive.HiddenBitFixture Interactive.HiddenBitAccessTests

/-- Charges on the prefix bundle: 2 per input query. -/
def inputCost : CostModel firstBundle.spec Nat := ⟨fun _ => 2⟩

/-- The runtime's import charge. -/
def importCost : CostModel coinSpec Nat := ⟨fun _ => 1⟩

/-- Suffix charges: 2 per export query. -/
def suffixCost (path : Path bitSecond) : CostModel (pathBundle bits bitSecond path).spec Nat :=
  ⟨fun _ => 2⟩

/-- Raw charges on the composed bundle: 2 per input query. -/
def bitRawCost (path : Path bitCombined) : CostModel (pathBundle bits bitCombined path).spec Nat :=
  ⟨fun _ => 2⟩

-- RuntimeQueryBounds 1, cost part, restated: the export, a map over the prefix bundle, costs at
-- most 2.
example : WorstCaseCostBound (exportMap.impl ⟨(), ()⟩) inputCost 2 :=
  worstCaseCostBound_query (spec := firstBundle.spec) (.inl ⟨(), ()⟩) inputCost

-- RuntimeQueryBounds 6, restated: the old-layer reveal request of the suffix decision is now the
-- public reveal challenge, which the decision reads from its view. On every suffix view, the
-- suffix decision costs at most 2: the export query.
/-- Every suffix decision has weighted query cost at most two. -/
theorem suffix_budget (v : ViewTranscript bitSecond) :
    WorstCaseCostBound (bitSuffix.verify () v).run (suffixCost v.path) 2 := by
  rcases v with ⟨guess, revealed, ⟨⟩⟩
  rw [suffix_verify]
  refine WorstCaseCostBound.bind (A := 2) (B := 0)
    (worstCaseCostBound_query (.inl ⟨(), ()⟩) (suffixCost _)) fun _ => ?_
  exact (worstCaseCostBound_pure _ _ _).mpr le_rfl

-- RuntimeQueryBounds 7, restated: the route is `suffixRoute`. On every composed view, the routed
-- suffix decision costs at most 2.
/-- Routing preserves the suffix decision's weighted cost bound of two. -/
theorem routed_suffix_budget (v : ViewTranscript bitCombined) :
    WorstCaseCostBound (routedSuffix v) (bitRawCost v.path) 2 := by
  rcases v with ⟨⟨⟩, guess, revealed, ⟨⟩⟩
  refine OracleMap.worstCaseCost_simulateQ
    (In := pathBundle bits bitCombined (combinedView guess revealed).path)
    (Out := secondBundle guess)
    (OracleVerifier.suffixRoute bitPrefix () (combinedView guess revealed))
    (suffix_budget
      (Generic.Transcript.split bitFirst (fun _ => bitSecond) (combinedView guess revealed)).2) ?_
  rintro (⟨i, q⟩ | i)
  · cases i
    cases q
    exact worstCaseCostBound_query
      (spec := (pathBundle bits bitCombined (combinedView guess revealed).path).spec)
      (.inl ⟨(), ()⟩) _
  · exact i.elim

-- RuntimeQueryBounds 11: the runtime setup samples the hidden bit once.
/-- Runtime setup makes exactly one coin query and costs at most one. -/
theorem setup_budget : WorstCaseCostBound bitRuntime.init importCost 1 :=
  WorstCaseCostBound.bind (A := 1) (B := 0) (worstCaseCostBound_query () importCost)
    fun _ => (worstCaseCostBound_pure _ _ _).mpr le_rfl

/-- The runtime history of the composed run with the guess prover, split by
`OracleVerifier.run_append`. The guess prover makes no request, and the charged history is the
`Unit` challenge and the reveal challenge. -/
theorem guess_history (guess : Bool) (secret : Nat) :
    (fun result => (result.state, result.trace, bitCharge result.trace)) <$>
      bitRuntime.run (bitVerifier.run () falseData (guessProver guess secret)) =
    (fun hidden => ((hidden, 0),
      ([⟨challengeEntry, ()⟩, ⟨revealEntry guess, hidden⟩] : QueryLog bitFull), 3))
      <$> (coinSpec.query () : OracleComp coinSpec Bool) := by
  unfold bitVerifier
  rw [OracleVerifier.run_append]
  kernel_rfl

-- RuntimeQueryBounds 15, restated: the whole runtime execution of the composed run makes one
-- import query, for every guess and secret. The proof reflects the cost through the observed
-- history, as in the old-layer row.
/-- The composed runtime execution makes at most one import query. -/
theorem import_budget (guess : Bool) (secret : Nat) :
    WorstCaseCostBound (bitRuntime.run (bitVerifier.run () falseData (guessProver guess secret)))
      importCost 1 := by
  refine (worstCaseCostBound_map_iff _
    (fun result => (result.state, result.trace, bitCharge result.trace)) importCost 1).mp ?_
  rw [guess_history]
  exact (worstCaseCostBound_map_iff _ _ importCost 1).mpr (worstCaseCostBound_query () importCost)

/-- The fixed guessing prover has the certified export, source and routed cost bounds and one
import query. The same run has the charged runtime history and success probability one half. -/
theorem fixed_resource_bounds (guess : Bool) (secret : Nat) :
    ((bitPrefix.verify () firstView).run = (do
        let _ : Bool ← liftM (firstBundle.spec.query (.inl ⟨(), ()⟩))
        pure (some ())) ∧
      exportMap = OracleMap.fst _ _ ∧
      AllQueriesSatisfy (exportMap.impl ⟨(), ()⟩) (fun q => q = .inl ⟨(), ()⟩) ∧
      WorstCaseCostBound (exportMap.impl ⟨(), ()⟩) inputCost 2) ∧
    (∀ (v : ViewTranscript bitCombined),
      AllQueriesSatisfy (routedSuffix v) (rawAllowed v.path) ∧
      WorstCaseCostBound (routedSuffix v) (bitRawCost v.path) 2) ∧
    WorstCaseCostBound (bitRuntime.run (bitVerifier.run () falseData (guessProver guess secret)))
      importCost 1 ∧
    ((fun result => (result.state, result.trace, bitCharge result.trace)) <$>
      bitRuntime.run (bitVerifier.run () falseData (guessProver guess secret)) =
      (fun hidden => ((hidden, 0),
        ([⟨challengeEntry, ()⟩, ⟨revealEntry guess, hidden⟩] : QueryLog bitFull), 3))
        <$> (coinSpec.query () : OracleComp coinSpec Bool)) ∧
    Pr{let result ← bitRuntime.run (bitVerifier.run () falseData (guessProver guess secret))}[
      (answers result.output).map (fun pair => pair.1 = pair.2) = some True] ≤
      (2 : ENNReal)⁻¹ := by
  refine ⟨?_, ?_, import_budget guess secret, guess_history guess secret,
    (guess_success guess secret).le⟩
  · exact ⟨rfl, rfl, export_access,
      worstCaseCostBound_query (spec := firstBundle.spec) (.inl ⟨(), ()⟩) inputCost⟩
  · intro v
    exact ⟨routed_suffix_access v, routed_suffix_budget v⟩

/-- The query-informed prover has chronological runtime charge six and success one. Its reveal
request precedes the reveal challenge. -/
theorem informed_cost_does_not_give_half (secret : Nat) :
    ((fun result => (result.state, result.trace, bitCharge result.trace)) <$>
      bitRuntime.run (bitVerifier.run () falseData (informedProver secret)) =
      (fun hidden => ((hidden, 1),
        ([⟨challengeEntry, ()⟩, ⟨.inl true, hidden⟩, ⟨revealEntry hidden, hidden⟩] :
          QueryLog bitFull), 6)) <$> (coinSpec.query () : OracleComp coinSpec Bool)) ∧
    Pr{let result ← bitRuntime.run (bitVerifier.run () falseData (informedProver secret))}[
      (answers result.output).map (fun pair => pair.1 = pair.2) = some True] = 1 := by
  refine ⟨?_, informed_success secret⟩
  unfold bitVerifier
  rw [OracleVerifier.run_append]
  kernel_rfl

end Interactive.QueryCostTests

/-! ## Query profiles: `HiddenSendRun.lean` -/

namespace Interactive.QueryCostTests
open Interactive.HiddenSendRunTests

/-- Record each prover request with its answer, the tag itself, in a query log; answer the
challenge with `bit`. -/
def requestLogger (bit : Bool) :
    QueryImpl (unifSpec + challengeSpec oracleRoles phased) (StateM (QueryLog unifSpec)) where
  toFun
  | .inl n => do modify (· ++ [⟨n, Fin.last n⟩]); pure (Fin.last n)
  | .inr ⟨.inl _, h⟩ => nomatch h
  | .inr ⟨.inr ⟨_, .inl _⟩, _⟩ => pure bit
  | .inr ⟨.inr ⟨_, .inr ⟨_, .inl _⟩⟩, h⟩ => nomatch h
  | .inr ⟨.inr ⟨_, .inr ⟨_, .inr ⟨_, n⟩⟩⟩, _⟩ => n.elim

/-- The prover's request log of the run. -/
def proverLog (payload hidden : Nat) (bit : Bool) : QueryLog unifSpec :=
  ((simulateQ (requestLogger bit) ((verifier true).run () noData (prover payload hidden))).run
    []).2

-- PhasedRun 3, restated: per-move profiles are removed, and the query profile is
-- `QueryLog.countQ`. For every oracle message, private output and challenge, the prover's request
-- log is the two requests 9 followed by the requests 1, 4 and 5. Request 9 therefore counts twice:
-- `2 + 0` over the two segments.
/-- The prover log contains the two requests 9 followed by its three other requests. -/
theorem proverLog_eq (payload hidden : Nat) (bit : Bool) :
    proverLog payload hidden bit =
      [⟨9, Fin.last 9⟩, ⟨9, Fin.last 9⟩] ++
        [⟨1, Fin.last 1⟩, ⟨4, Fin.last 4⟩, ⟨5, Fin.last 5⟩] := by
  kernel_rfl

example (payload hidden : Nat) (bit : Bool) :
    (proverLog payload hidden bit).countQ (· = 9) = 2 := by
  rw [proverLog_eq, QueryLog.countQ_append]
  rfl

end Interactive.QueryCostTests
