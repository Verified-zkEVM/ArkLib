/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import ArkLib.Interactive.Security.StateRestoration.Notions
public import PolyFun.PFunctor.Free.Cost.Sized

/-!
# State-restoration knowledge soundness with a measured extractor

`Verifier.srKnowledgeSoundnessWith` (`Notions`) bounds the probability of failed extraction for a
named extractor and places no bound on its cost. This file adds the measured form
`Verifier.srKnowledgeSoundnessWithResources`. It fixes one extractor `E` for every query budget,
names a measured program that `E` runs, and bounds the program's cost by a budget that may depend
on the prover's query budget and on the input statement.

## The program

At each input statement, selected path and completed view, `SRExtractor.Program` gives a
measured program (`PFunctor.FreeM.MeasuredProgram`). Its input is the converted output witness, the
prover's public log and the verifier's log. `SRExtractor.RealizedBy E program` says that `E`
returns the run of the program as a pure computation. Such an extractor draws no coins and makes
no queries. It may read both logs, and the program may charge that reading.

## The budget

The budget `budget : ℕ → StmtIn → ω` takes a number of counted prover queries and the input
statement. The cost contract is PolyFun's sized contract `MeasuredProgram.CostWithin`: on every
input, every completed path of the program costs at most `budget n stmt`, where `n` is the number
of entries of the prover's public log that the counting predicate selects
(`SRExtractor.countedQueries`). A prover within query budget `Q` leaves at most `Q` such entries
in every outcome of the game (`srGame_countedQueries_le`). For a budget monotone in its first
argument, the program therefore costs at most `budget Q stmt` on every input that the game passes
to the extractor of such a prover (`Verifier.srKnowledgeSoundnessWithResources.charge_le`).

The cost type `ω` is a parameter. Operation counts use `Kind → ℕ`. For a monotone additive map
`φ`, a change of cost model maps the program's prices with `MeasuredProgram.mapCost φ` and the
budget by `φ` (`Verifier.srKnowledgeSoundnessWithResources.mapCost`).

## What is not charged

The program follows the accounting of `PFunctor.FreeM.MeasuredProgram`: only its declared
operations are charged. The following are free:

* the selection of the program from the statement, the path and the view;
* the program's view of its input, the answers to its operations and the code between them;
* the game's conversion of the prover's payload (`witness` and `readWitness`).

A cost bound is evidence only for a named program with a reviewed instruction set: every
extractor that ignores the logs and returns a pure value has a program with no operations and
cost zero (`PFunctor.FreeM.MeasuredProgram.ofFun`).

## Main definitions

* `SRExtractor.Program`: a measured program for each statement, path and view.
* `SRExtractor.RealizedBy`: the extractor returns the run of the program.
* `SRExtractor.countedQueries`: the number of counted entries of a prover's public log.
* `Verifier.srKnowledgeSoundnessWithResources`: one extractor for every query budget, realized by a
  measured program whose cost is within the budget at the number of counted prover queries.

## Main statements

* `Verifier.srKnowledgeSoundnessWithResources.knowledgeSoundnessWith` and
  `Verifier.srKnowledgeSoundnessWithResources.knowledgeSoundness`: forget the cost.
* `Verifier.srKnowledgeSoundnessWithResources.mono`: a larger error and budget.
* `Verifier.srKnowledgeSoundnessWithResources.mapCost`: prices and budget mapped along a monotone
  additive map.
* `srGame_countedQueries_le`: a prover within query budget `Q` leaves at most `Q` counted entries
  in its public log.
* `Verifier.srKnowledgeSoundnessWithResources.charge_le`: on the game's inputs, a monotone budget
  at `Q` bounds the cost.

## References

* [Chiesa, A., and Yogev, E., *Building Cryptographic Proofs from Hash Functions*][ChiesaYogev2024]
-/

@[expose] public section

namespace OracleComp

open OracleSpec

/-- A computation that makes at most `n` queries selected by `p` on every path leaves at most `n`
such entries in its query log. -/
theorem countQ_le_of_mem_support_withQueryLog {ι : Type} {spec : OracleSpec.{0, 0} ι} {α : Type}
    {oa : OracleComp spec α} {p : ι → Prop} [DecidablePred p] {n : ℕ}
    (hbound : IsQueryBoundP oa p n) {z : α × QueryLog spec} (hz : z ∈ support oa.withQueryLog) :
    z.2.countQ p ≤ n := by
  change z ∈ support (simulateQ loggingOracle oa).run at hz
  induction oa using OracleComp.inductionOn generalizing n z with
  | pure x =>
    simp only [simulateQ_pure] at hz
    obtain rfl := (mem_support_pure_iff _ _).mp hz
    simp [QueryLog.countQ]
  | query_bind t mx ih =>
    rw [isQueryBoundP_query_bind_iff] at hbound
    obtain ⟨hpos, hrest⟩ := hbound
    rw [run_simulateQ_loggingOracle_query_bind, support_bind] at hz
    simp only [Set.mem_iUnion, support_map] at hz
    obtain ⟨u, _, z', hz', rfl⟩ := hz
    have hz'' := ih u (hrest u) hz'
    rw [QueryLog.countQ_cons]
    by_cases ht : p t
    · simp only [ht, ite_true, not_true_eq_false, false_or] at hz'' hpos ⊢
      omega
    · simpa only [ht, ite_false] using hz''

end OracleComp

namespace OracleSpec.QueryLog

/-- The right portion of a log has at most as many entries selected by a predicate as the whole
log has entries selected by its extension to the sum. -/
theorem countQ_snd_le {ι₁ ι₂ : Type} {spec₁ : OracleSpec ι₁} {spec₂ : OracleSpec ι₂}
    (log : QueryLog (spec₁ + spec₂)) (p : ι₁ ⊕ ι₂ → Prop) [DecidablePred p] :
    QueryLog.countQ (QueryLog.snd log) (fun q => p (.inr q)) ≤ QueryLog.countQ log p := by
  induction log with
  | nil => simp [QueryLog.snd, QueryLog.countQ]
  | cons e log ih =>
    obtain ⟨t | t, u⟩ := e
    · have hs : QueryLog.snd (⟨.inl t, u⟩ :: log : QueryLog (spec₁ + spec₂)) =
          QueryLog.snd log := rfl
      rw [hs, countQ_cons]
      split_ifs <;> omega
    · have hs : QueryLog.snd (⟨.inr t, u⟩ :: log : QueryLog (spec₁ + spec₂)) =
          ⟨t, u⟩ :: QueryLog.snd log := rfl
      rw [hs, countQ_cons, countQ_cons]
      split_ifs <;> omega

end OracleSpec.QueryLog

namespace Interactive

open PFunctor FreeM OracleSpec OracleComp
open scoped ENNReal

section Program

variable {ι : Type} (ambient : OracleSpec ι) (StmtIn : Type) (protocol : ProtocolSpec)
  (WitIn : Type) (WitOut : StmtIn → Path protocol → Type)

/-- The input of an SR extractor program at the statement `stmt` and the path `path`: the
converted output witness, the prover's public log and the verifier's log. -/
abbrev SRExtractor.ProgramInput (stmt : StmtIn) (path : Path protocol) : Type :=
  WitOut stmt path × QueryLog (ambient + keyedChallengeSpec StmtIn protocol) × QueryLog ambient

/-- A measured program for an SR extractor: for each input statement, selected path and completed
view, a program from the converted output witness and both logs to an optional input witness. The
selection of the program from the statement, path and view is not charged. -/
abbrev SRExtractor.Program (ω : Type) : Type 1 :=
  (stmt : StmtIn) → (path : Path protocol) → TranscriptAt plainRoles protocol path →
    MeasuredProgram (SRExtractor.ProgramInput ambient StmtIn protocol WitOut stmt path)
      (Option WitIn) ω

variable {ambient StmtIn protocol WitIn WitOut}

/-- The extractor `E` returns, as a pure computation, the run of `program stmt path view` on the
converted output witness and both logs. Such an extractor draws no coins and makes no queries. -/
def SRExtractor.RealizedBy {ω : Type} (E : SRExtractor ambient StmtIn protocol WitIn WitOut)
    (program : SRExtractor.Program ambient StmtIn protocol WitIn WitOut ω) : Prop :=
  ∀ stmt path view out (proverLog : QueryLog (ambient + keyedChallengeSpec StmtIn protocol))
    (verifierLog : QueryLog ambient),
    (E.extract stmt path view out proverLog verifierLog).run =
      pure ((program stmt path view).run (out, proverLog, verifierLog))

/-- The number of entries of a prover's public log that the counting predicate `counts` selects.
The prover's coins do not appear in its public log. -/
def SRExtractor.countedQueries
    (counts : ℕ ⊕ (ι ⊕ (StmtIn × ChallengeNode plainRoles protocol)) → Prop)
    [DecidablePred counts] (log : QueryLog (ambient + keyedChallengeSpec StmtIn protocol)) : ℕ :=
  log.countQ fun q => counts (.inr q)

end Program

variable {ι StmtIn : Type} {ambient : OracleSpec ι} {protocol : ProtocolSpec} {StmtOut : Type}
  {Out WitOut : StmtIn → Path protocol → Type} {WitIn DecodedWit : Type}

/-- A prover that makes at most `Q` counted queries on every path leaves at most `Q` counted
entries in the public log of every outcome of the game. -/
theorem srGame_countedQueries_le (V : Verifier ambient protocol StmtIn StmtOut)
    {counts : ℕ ⊕ (ι ⊕ (StmtIn × ChallengeNode plainRoles protocol)) → Prop}
    [DecidablePred counts] {Q : ℕ} {adv : SRProver ambient StmtIn protocol Out}
    (hadv : IsQueryBoundP adv counts Q) {obs : SROutcome ambient StmtIn protocol Out StmtOut}
    (hobs : obs ∈ support (srGame V adv)) :
    SRExtractor.countedQueries counts obs.adversaryLog ≤ Q := by
  erw [srGame, mem_support_bind_iff] at hobs
  obtain ⟨⟨⟨stmt, path, out⟩, queries⟩, hz, hobs⟩ := hobs
  erw [mem_support_bind_iff] at hobs
  obtain ⟨view, -, hobs⟩ := hobs
  erw [mem_support_bind_iff] at hobs
  obtain ⟨⟨verdict, verifyLog⟩, -, hobs⟩ := hobs
  obtain rfl := (mem_support_pure_iff _ _).mp hobs
  exact (QueryLog.countQ_snd_le queries counts).trans
    (countQ_le_of_mem_support_withQueryLog hadv hz)

variable [DecidableEq StmtIn] [DecidableEq (ChallengeNode plainRoles protocol)]
  [∀ q, SampleableType (challengeSpec plainRoles protocol q)]
  (V : Verifier ambient protocol StmtIn StmtOut) (world : StatefulOracle unifSpec ambient)
  (counts : ℕ ⊕ (ι ⊕ (StmtIn × ChallengeNode plainRoles protocol)) → Prop) [DecidablePred counts]

/-- **State-restoration knowledge soundness with a measured extractor.** One extractor `E` works
for every query budget `Q` with error `error Q`, as in `Verifier.srKnowledgeSoundnessWith`. It
returns the run of the named program `program` (`SRExtractor.RealizedBy`). On every input, every
completed path of `program stmt path view` costs at most `budget n stmt`, where `n` is the number
of counted entries of the prover's public log (`SRExtractor.countedQueries`).

The budget may depend on the query budget, through `n`, and on the input statement. It covers the
declared operations of the program and nothing else; the module docstring lists what is free. -/
def Verifier.srKnowledgeSoundnessWithResources {ω : Type} [Add ω] [Zero ω] [LE ω]
    (inputRelation : Set (StmtIn × WitIn)) (outputRelation : Set (StmtOut × DecodedWit))
    (statement : (obs : SROutcome ambient StmtIn protocol Out StmtOut) → Option StmtOut)
    (witness : ∀ stmt path, TranscriptAt plainRoles protocol path → StmtOut →
      Out stmt path → Option DecodedWit)
    (readWitness : ∀ stmt path, StmtOut → DecodedWit → WitOut stmt path)
    (E : SRExtractor ambient StmtIn protocol WitIn WitOut) (error : ℕ → ℝ≥0∞)
    (program : SRExtractor.Program ambient StmtIn protocol WitIn WitOut ω)
    (budget : ℕ → StmtIn → ω) : Prop :=
  (∀ queryBound, V.srKnowledgeSoundnessWith world counts inputRelation outputRelation statement
    witness readWitness E queryBound (error queryBound)) ∧
  E.RealizedBy program ∧
  ∀ stmt path view, (program stmt path view).CostWithin
    (fun x => SRExtractor.countedQueries counts x.2.1) (fun n => budget n stmt)

namespace Verifier.srKnowledgeSoundnessWithResources

variable {V world counts} {ω : Type} {inputRelation : Set (StmtIn × WitIn)}
  {outputRelation : Set (StmtOut × DecodedWit)}
  {statement : (obs : SROutcome ambient StmtIn protocol Out StmtOut) → Option StmtOut}
  {witness : ∀ stmt path, TranscriptAt plainRoles protocol path → StmtOut →
    Out stmt path → Option DecodedWit}
  {readWitness : ∀ stmt path, StmtOut → DecodedWit → WitOut stmt path}
  {E : SRExtractor ambient StmtIn protocol WitIn WitOut} {error error' : ℕ → ℝ≥0∞}
  {program : SRExtractor.Program ambient StmtIn protocol WitIn WitOut ω}
  {budget budget' : ℕ → StmtIn → ω}

/-- Forgetting the cost leaves state-restoration knowledge soundness for the same extractor at
each query budget. -/
theorem knowledgeSoundnessWith [Add ω] [Zero ω] [LE ω]
    (h : V.srKnowledgeSoundnessWithResources world counts inputRelation outputRelation statement
      witness readWitness E error program budget) (queryBound : ℕ) :
    V.srKnowledgeSoundnessWith world counts inputRelation outputRelation statement witness
      readWitness E queryBound (error queryBound) :=
  h.1 queryBound

/-- Forgetting the extractor and its cost leaves state-restoration knowledge soundness at each
query budget. -/
theorem knowledgeSoundness [Add ω] [Zero ω] [LE ω]
    (h : V.srKnowledgeSoundnessWithResources world counts inputRelation outputRelation statement
      witness readWitness E error program budget) (queryBound : ℕ) :
    V.srKnowledgeSoundness world counts inputRelation outputRelation statement witness
      readWitness queryBound (error queryBound) :=
  ⟨E, h.1 queryBound⟩

/-- One extractor works at every query budget. -/
theorem exists_forall_knowledgeSoundnessWith [Add ω] [Zero ω] [LE ω]
    (h : V.srKnowledgeSoundnessWithResources world counts inputRelation outputRelation statement
      witness readWitness E error program budget) :
    ∃ E : SRExtractor ambient StmtIn protocol WitIn WitOut, ∀ queryBound,
      V.srKnowledgeSoundnessWith world counts inputRelation outputRelation statement witness
        readWitness E queryBound (error queryBound) :=
  ⟨E, h.1⟩

/-- The same extractor and program meet a larger error and a larger budget. -/
theorem mono [Add ω] [Zero ω] [Preorder ω]
    (h : V.srKnowledgeSoundnessWithResources world counts inputRelation outputRelation statement
      witness readWitness E error program budget)
    (herror : ∀ queryBound, error queryBound ≤ error' queryBound)
    (hbudget : ∀ n stmt, budget n stmt ≤ budget' n stmt) :
    V.srKnowledgeSoundnessWithResources world counts inputRelation outputRelation statement
      witness readWitness E error' program budget' :=
  ⟨fun queryBound => V.srKnowledgeSoundnessWith_mono world counts (h.1 queryBound) le_rfl
      (herror queryBound),
    h.2.1, fun stmt path view => (h.2.2 stmt path view).mono fun n => hbudget n stmt⟩

/-- **Change of cost model.** Map every price of the program and the budget by a monotone additive
map `φ`. The same extractor, with the same error, then meets the measured form at `ω'`. For
example, the sum over a finite set of kinds of per-kind counts (a function from kinds to `ℕ`) gives
a form at `ℕ`. If `φ` sends the cost of a kind to zero, the mapped form does not count the
operations of that kind. -/
theorem mapCost [AddMonoid ω] [Preorder ω] {ω' : Type} [AddMonoid ω'] [Preorder ω']
    (h : V.srKnowledgeSoundnessWithResources world counts inputRelation outputRelation statement
      witness readWitness E error program budget)
    (φ : ω →+ ω') (hφ : Monotone φ) :
    V.srKnowledgeSoundnessWithResources world counts inputRelation outputRelation statement
      witness readWitness E error (fun stmt path view => (program stmt path view).mapCost φ)
      (fun n stmt => φ (budget n stmt)) :=
  ⟨h.1, h.2.1, fun stmt path view => (h.2.2 stmt path view).mapCost φ hφ⟩

/-- **The cost at a query budget.** Let the budget be monotone in the number of counted queries.
For a prover within query budget `Q` and every outcome `obs` of its game, every completed path of
the program at `obs` costs at most `budget Q obs.stmt`, on every converted output witness. -/
theorem charge_le [Add ω] [Zero ω] [Preorder ω]
    (h : V.srKnowledgeSoundnessWithResources world counts inputRelation outputRelation statement
      witness readWitness E error program budget)
    (hmono : ∀ stmt, Monotone fun n => budget n stmt) {Q : ℕ}
    {adv : SRProver ambient StmtIn protocol Out} (hadv : IsQueryBoundP adv counts Q)
    {obs : SROutcome ambient StmtIn protocol Out StmtOut} (hobs : obs ∈ support (srGame V adv))
    (out : WitOut obs.stmt obs.path) :
    let M := program obs.stmt obs.path obs.view
    ∀ p : Path (M.program (M.view (out, obs.adversaryLog, obs.verifierLog))),
      Path.charge M.cost _ p ≤ budget Q obs.stmt := fun p =>
  (h.2.2 obs.stmt obs.path obs.view _ p).trans
    (hmono obs.stmt (srGame_countedQueries_le V hadv hobs))

end Verifier.srKnowledgeSoundnessWithResources

end Interactive
