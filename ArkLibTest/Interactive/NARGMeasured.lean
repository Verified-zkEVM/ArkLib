/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: XC0R
-/
import ArkLib.Interactive.NonInteractive.MeasuredSecurity

/-! Tests for the query count of the adaptive NARG program and the cost of a measured extractor.

An adversary draws one private coin and makes one world query. Its program is within query budget
one and not within budget zero. Every outcome of its logged program has one counted entry in its
public log, so the bound of `NARG.nargProgram_countedQueries_le` is attained.

A verifier that rejects every proof, with an extractor that always fails, is knowledge sound with
error zero for an empty input relation. A program realizes the extractor: it makes one operation
of price one for each counted entry of the prover's log and returns no witness. Its cost is the
number of counted queries, which meets the budget `n` at `n` counted queries. On the public log of
an outcome of the adversary, `NARG.Verifier.knowledgeSoundnessWithResources.charge_le` bounds its
cost by `1`. The path that the program's answers pick on that log costs exactly `1`.

Doubling every price (`NARG.Verifier.knowledgeSoundnessWithResources.mapCost` along
`AddMonoidHom.mulLeft 2`) gives the measured form with the budget `2 * n`. On the same log,
`charge_le` bounds the cost of the doubled program by `2`, and the path that its answers pick
costs exactly `2`.

Parts of this file were produced with Claude (Anthropic). -/

namespace Interactive.Tests.NARGMeasured

open PFunctor FreeM OracleSpec OracleComp MeasureTheory

/-! ### The query count is attained -/

private abbrev worldSpec : OracleSpec Unit := fun _ => Bool

/-- The adversary draws a coin to choose the statement, and sends the answer of one world query as
its proof. -/
private def adversary :
    AdaptiveProver worldSpec Bool (ProtocolSpec.narg Bool) (fun _ => Unit) where
  State := Unit
  choose := do
    let coin : Fin 2 ← liftM ((unifSpec + worldSpec).query (.inl 1))
    return (coin == 1, ())
  prover _ _ := do
    let bit : Bool ← liftM ((unifSpec + worldSpec).query (.inr ()))
    return ⟨bit, pure ()⟩

private theorem adversary_bound :
    IsQueryBoundP adversary.nargProgram (fun q => q.isRight) 1 := by
  simp [AdaptiveProver.nargProgram, adversary]

example : ¬ IsQueryBoundP adversary.nargProgram (fun q => q.isRight) 0 := by
  simp [AdaptiveProver.nargProgram, adversary]

example {z : (Bool × (_ : Bool) × Unit) × QueryLog (unifSpec + worldSpec)}
    (hz : z ∈ support adversary.nargProgram.withQueryLog) :
    NARG.countedQueries (fun q => q.isRight) z.2.publicQueries ≤ 1 :=
  NARG.nargProgram_countedQueries_le adversary_bound hz

/-- The logged program records the coin and then the world query. -/
private theorem adversary_withQueryLog : adversary.nargProgram.withQueryLog =
    (liftM ((unifSpec + worldSpec).query (.inl 1)) : OracleComp _ (Fin 2)) >>= fun coin =>
      (liftM ((unifSpec + worldSpec).query (.inr ())) : OracleComp _ Bool) >>= fun bit =>
        pure ((coin == 1, ⟨bit, ()⟩), [⟨.inl 1, coin⟩, ⟨.inr (), bit⟩]) :=
  rfl

/-- Every outcome logs the coin and the world query, and only the world query is counted. -/
example {z : (Bool × (_ : Bool) × Unit) × QueryLog (unifSpec + worldSpec)}
    (hz : z ∈ support adversary.nargProgram.withQueryLog) :
    NARG.countedQueries (fun q => q.isRight) z.2.publicQueries = 1 ∧ z.2.length = 2 := by
  rw [adversary_withQueryLog] at hz
  simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hz
  obtain ⟨coin, -, bit, -, rfl⟩ := hz
  exact ⟨rfl, rfl⟩

/-- The log of the outcome with coin `1` and world answer `true`. -/
private abbrev outcomeLog : QueryLog (unifSpec + worldSpec) :=
  [⟨.inl 1, (1 : Fin 2)⟩, ⟨.inr (), true⟩]

/-- The outcome with coin `1` and world answer `true` is possible. -/
private theorem outcome_mem_support :
    ((true, ⟨true, ()⟩), outcomeLog) ∈ support adversary.nargProgram.withQueryLog := by
  rw [adversary_withQueryLog]
  simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff]
  exact ⟨1, by simp, true, by simp, rfl⟩

/-- The outcome with coin `1` and world answer `true` is possible and has one counted entry. -/
example : ∃ z ∈ support adversary.nargProgram.withQueryLog,
    NARG.countedQueries (fun q => q.isRight) z.2.publicQueries = 1 :=
  ⟨_, outcome_mem_support, rfl⟩

/-! ### The cost bound of a rejecting verifier -/

private abbrev counts (q : ℕ ⊕ Unit) : Prop := q.isRight

private abbrev input : Set (Bool × Unit) := ∅

private abbrev output : Set (Unit × Unit) := Set.univ

private def world : StatefulOracle unifSpec worldSpec := .ofStateless ⟨fun _ => pure true⟩

private def verifier : NARG.Verifier worldSpec Bool Bool Unit where
  verify _ _ := failure

private def decoder (_ : Bool) :
    Extractor.OutputDecoder (roles := plainRoles) (protocol := ProtocolSpec.narg Bool)
      (ProverOut := fun _ => Unit) (WitOut := fun _ => Unit) Unit Unit where
  claim _ _ := some ()
  witness _ _ _ := some ()
  convert _ _ := id

private def extract :
    Extractor.StraightLine worldSpec (ProtocolSpec.narg Bool) Bool Unit (fun _ => Unit) :=
  fun _ _ _ _ _ => failure

/-- `n` operations, each with the single answer `()`, then the result `none`. -/
private def readEach : ℕ → FreeM ⟨Unit, fun _ => Unit⟩ (Option Unit)
  | 0 => pure none
  | n + 1 => .liftBind () fun _ => readEach n

/-- At price one per operation, every path of `readEach n` costs exactly `n`. -/
private theorem charge_readEach : (n : ℕ) → (p : Path (readEach n)) →
    Path.charge (fun _ => (1 : ℕ)) (readEach n) p = n
  | 0, _ => rfl
  | n + 1, p => by
    change 1 + Path.charge _ (readEach n) p.2 = n + 1
    rw [charge_readEach n p.2, Nat.add_comm]

/-- Every path of `readEach n` returns no witness. -/
private theorem output_readEach : (n : ℕ) → (p : Path (readEach n)) →
    FreeM.output (readEach n) p = none
  | 0, _ => rfl
  | n + 1, p => output_readEach n p.2

/-- The program views the number of counted entries of the prover's log and makes one operation of
price one for each of them. -/
private def readProgram :
    MeasuredProgram (Unit × QueryLog worldSpec × QueryLog worldSpec) (Option Unit) ℕ where
  View := ℕ
  view x := NARG.countedQueries counts x.2.1
  Op := Unit
  spec _ _ := Unit
  program := readEach
  answer _ _ := ()
  cost _ := 1

private theorem readProgram_run (x : Unit × QueryLog worldSpec × QueryLog worldSpec) :
    readProgram.run x = none :=
  (MeasuredProgram.run_eq_output _ _).trans (output_readEach _ _)

private def program :
    Extractor.StraightLine.LogProgram worldSpec (ProtocolSpec.narg Bool) Bool Unit
      (fun _ => Unit) ℕ :=
  fun _ _ => readProgram

private abbrev RunOutcome := Outcome plainRoles (ProtocolSpec.narg Bool) (fun _ => Unit) Unit

/-- The verifier rejects on every run. -/
private theorem verdict_eq_none {stmt : Bool}
    {p : ProverStrategy (unifSpec + worldSpec) (ProtocolSpec.narg Bool) (fun _ => Unit)}
    {obs : RunOutcome} (h : obs ∈ support (verifier.runWithCoins stmt p)) : obs.2.2 = none := by
  simp only [Verifier.runWithCoins, mem_support_bind_iff, support_pure,
    Set.mem_singleton_iff] at h
  obtain ⟨⟨tr, out, _⟩, -, verdict, hv, rfl⟩ := h
  have hv' := support_simulateQ_subset _ _ hv
  simpa [verifier] using hv'

private theorem observation_adaptiveExtractionGame
    (adv : AdaptiveProver worldSpec Bool (ProtocolSpec.narg Bool) (fun _ => Unit)) :
    ExtractionInterface.observation <$>
      verifier.adaptiveExtractionGame (fun stmt => (decoder stmt).reader) extract adv =
      verifier.adaptiveRun adv := by
  unfold Verifier.adaptiveExtractionGame Verifier.adaptiveRun
  rw [_root_.map_bind]
  conv_rhs =>
    arg 1
    rw [← OracleComp.fst_map_withWorldQueryLog (simulateQ QueryImpl.proverWithCoins adv.choose)]
  rw [bind_map_left]
  refine bind_congr fun ⟨⟨stmt, state⟩, _⟩ => ?_
  simp only [Functor.map_map, extractionGame, Verifier.liftWorld_self, _root_.map_bind]
  rw [← verifier.runWithLog_fst, Functor.map_map, map_eq_bind_pure_comp]
  refine bind_congr fun ⟨obs, _, _⟩ => ?_
  rcases obs with ⟨tr, out, verdict⟩
  cases verdict <;> rfl

/-- The rejecting verifier is knowledge sound with error zero, with the failing extractor realized
by `readProgram`, at the budget `n` for `n` counted queries. -/
private theorem knowledgeSoundnessWithResources :
    verifier.knowledgeSoundnessWithResources world counts input output decoder extract
      (fun _ => 0) program (fun n _ => n) := by
  refine ⟨fun Q => ?_, fun _ _ _ _ _ => ?_, fun _ _ _ p => (charge_readEach _ p).le⟩
  · rintro ⟨adv, _⟩
    let _ : MeasurableSpace (Bool × RunOutcome) := ⊤
    let _ : MeasurableSpace (Bool × RunOutcome × Option Unit) := ⊤
    let oracle := world.prod (.fresh (challengeSpec plainRoles (ProtocolSpec.narg Bool)))
    let game := verifier.adaptiveExtractionGame (fun stmt => (decoder stmt).reader) extract adv
    change @MeasureTheory.Measure.map _ _ ⊤ ⊤ ExtractionInterface.observation
          𝒟[oracle.experiment game] =
        𝒟[oracle.experiment (verifier.adaptiveRun adv)] ∧
      (0 : ENNReal) ≤ 0 ∧
      𝒟[oracle.experiment game] {z | (decoder z.1).judgement.valid output z.2.1 ∧
        ∀ wit ∈ z.2.2, (z.1, wit) ∉ input} ≤ 0
    refine ⟨?_, le_rfl, ?_⟩
    · rw [← evalDist_map _ measurable_from_top,
        ← StatefulOracle.experiment_map, observation_adaptiveExtractionGame]
    · apply le_of_eq
      refine evalDist.apply_eq_zero_of_disjoint_support (oracle.experiment game)
        MeasurableSpace.measurableSet_top ?_
      intro z hz
      have hgame := oracle.support_experiment_subset game hz
      unfold game Verifier.adaptiveExtractionGame at hgame
      obtain ⟨⟨⟨stmt, state⟩, log⟩, -, htagged⟩ := mem_support_bind_peel _ _ hgame
      obtain ⟨result, hresult, rfl⟩ := mem_support_map_peel (Prod.mk stmt) _ htagged
      rintro ⟨⟨t, ht, -⟩, -⟩
      have hrun := (mem_support_extractionGame verifier (decoder stmt).reader
        (fun x tr out proveLog verifyLog => extract x tr out (log ++ proveLog) verifyLog)
        stmt (adv.prover stmt state) (h := hresult)).1
      change result.1.2.2 = some t at ht
      rw [verdict_eq_none hrun] at ht
      cases ht
  · change _ = pure (readProgram.run _)
    rw [readProgram_run]
    rfl

/-- Take the adversary's outcome with coin `1` and world answer `true`. On its public log, every
completed path of the program costs at most `1`, the adversary's query budget. -/
example (verifyLog : QueryLog worldSpec) :
    let M := program true ⟨true, ()⟩
    ∀ p : Path (M.program (M.view ((), outcomeLog.publicQueries, verifyLog))),
      Path.charge M.cost _ p ≤ 1 :=
  NARG.Verifier.knowledgeSoundnessWithResources.charge_le knowledgeSoundnessWithResources
    (fun _ => monotone_id) adversary_bound outcome_mem_support () verifyLog

/-- On the same input, the path that the program's answers pick costs exactly `1`, so the bound of
`charge_le` is attained. -/
example (verifyLog : QueryLog worldSpec) :
    let M := program true ⟨true, ()⟩
    let v := M.view ((), outcomeLog.publicQueries, verifyLog)
    Path.charge M.cost (M.program v) (Path.ofHandler (M.answer v) _) = 1 :=
  rfl

/-! ### A change of cost model -/

/-- Doubling every price of the program gives the measured form with the budget `2 * n` at `n`
counted queries, for the same extractor. -/
private theorem knowledgeSoundnessWithResources_mapCost_mulLeft :
    verifier.knowledgeSoundnessWithResources world counts input output decoder extract
      (fun _ => 0) (fun stmt tr => (program stmt tr).mapCost (AddMonoidHom.mulLeft 2))
      (fun n _ => 2 * n) :=
  NARG.Verifier.knowledgeSoundnessWithResources.mapCost knowledgeSoundnessWithResources
    (AddMonoidHom.mulLeft 2) fun _ _ h => Nat.mul_le_mul_left 2 h

/-- Take the public log of the adversary's outcome. Every completed path of the doubled program
costs at most `2` there, the mapped budget at the adversary's query budget `1`. -/
example (verifyLog : QueryLog worldSpec) :
    let M := (program true ⟨true, ()⟩).mapCost (AddMonoidHom.mulLeft (2 : ℕ))
    ∀ p : Path (M.program (M.view ((), outcomeLog.publicQueries, verifyLog))),
      Path.charge M.cost _ p ≤ 2 :=
  NARG.Verifier.knowledgeSoundnessWithResources.charge_le
    knowledgeSoundnessWithResources_mapCost_mulLeft
    (fun _ _ _ h => Nat.mul_le_mul_left 2 h) adversary_bound outcome_mem_support () verifyLog

/-- On the same input, the path that the doubled program's answers pick costs exactly `2`, so the
mapped budget `2 * n` is attained at `n = 1`. -/
example (verifyLog : QueryLog worldSpec) :
    let M := (program true ⟨true, ()⟩).mapCost (AddMonoidHom.mulLeft (2 : ℕ))
    let v := M.view ((), outcomeLog.publicQueries, verifyLog)
    Path.charge M.cost (M.program v) (Path.ofHandler (M.answer v) _) = 2 :=
  rfl

/-- info: 'Interactive.NARG.nargProgram_countedQueries_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NARG.nargProgram_countedQueries_le

/-- info: 'Interactive.NARG.Verifier.knowledgeSoundnessWithResources.charge_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NARG.Verifier.knowledgeSoundnessWithResources.charge_le

/-- info: 'Interactive.NARG.Verifier.knowledgeSoundnessWithResources.mapCost' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NARG.Verifier.knowledgeSoundnessWithResources.mapCost

end Interactive.Tests.NARGMeasured
