/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import ArkLib.Interactive.NonInteractive.Security
public import PolyFun.PFunctor.Free.Cost.Sized
import ArkLib.ToVCVio.QueryBound

/-!
# Knowledge soundness of non-interactive reductions with a measured extractor

`NARG.Verifier.knowledgeSoundnessWithExtractor` (`Security`) bounds the probability of failed
extraction for a named straight-line extractor and places no bound on its cost. This file adds the
measured form `NARG.Verifier.knowledgeSoundnessWithResources`. It fixes one extractor `E` for every
query budget, names a measured program that `E` runs, and bounds the program's cost by a budget that
may depend on the number of the prover's counted queries and on the statement.

## The program

`Extractor.StraightLine.LogProgram` gives, at each statement and transcript, a measured program
(`PFunctor.FreeM.MeasuredProgram`) from the output witness, the prover's log and the verifier's
log to an optional input witness. `Extractor.StraightLine.RealizedByLogProgram E program` says that
`E` returns the run of the program as a pure computation. Such an extractor draws no coins and
makes no queries. The program may read both logs and charge that reading.
`Security/MeasuredKnowledgeSoundness` has the non-adaptive interactive form
(`Verifier.nonAdaptiveKnowledgeSoundnessWithResources`), whose program reads the output witness
only.

## The budget

The budget `budget : ℕ → StmtIn → ω` takes a number of counted prover queries and the input
statement. The cost contract is PolyFun's sized contract `MeasuredProgram.CostWithin`: on every
input, every completed path of the program costs at most `budget n stmt`, where `n` is the number
of entries of the prover's log that the counting predicate selects (`NARG.countedQueries`). A
prover within query budget `Q` leaves at most `Q` such entries in the public log of every outcome
of its program (`NARG.nargProgram_countedQueries_le`). The adaptive game passes that log to the
extractor. Let the budget be monotone in its first argument. Then the program costs at most
`budget Q stmt` on every input that the game passes to the extractor of such a prover
(`NARG.Verifier.knowledgeSoundnessWithResources.charge_le`).

## What is not charged

As in `PFunctor.FreeM.MeasuredProgram`, the view of the input, the answers to the program's
operations, the code between them and the selection of the program from the statement and
transcript are free. A cost bound is evidence only for a named program with stated prices.

## Main definitions

* `Extractor.StraightLine.LogProgram`, `Extractor.StraightLine.RealizedByLogProgram`.
* `NARG.countedQueries`: the number of counted entries of the prover's log.
* `NARG.Verifier.knowledgeSoundnessWithResources`: one extractor for every query budget, realized
  by a measured program within the budget at the number of counted prover queries.

## Main statements

* `NARG.Verifier.knowledgeSoundnessWithResources.knowledgeSoundnessWithExtractor`,
  `NARG.Verifier.knowledgeSoundnessWithResources.knowledgeSoundness`: forget the cost.
* `NARG.Verifier.knowledgeSoundnessWithResources.mono`: a larger error and budget.
* `NARG.Verifier.knowledgeSoundnessWithResources.mapCost`: prices and budget mapped along a
  monotone additive map.
* `NARG.nargProgram_countedQueries_le`: a prover within query budget `Q` leaves at most `Q` counted
  entries in its public log.
* `NARG.Verifier.knowledgeSoundnessWithResources.charge_le`: on the inputs from a prover within
  query budget `Q`, a monotone budget at `Q` bounds the cost.
-/

@[expose] public section

namespace Interactive

open PFunctor FreeM OracleComp OracleSpec
open scoped ENNReal

/-- A measured program for a straight-line extractor that reads the logs: for each statement and
transcript, a program from the output witness, the prover's log and the verifier's log to an
optional input witness. The selection of the program from the statement and transcript is not
charged. -/
abbrev Extractor.StraightLine.LogProgram {ι : Type} (ambient : OracleSpec.{0, 0} ι)
    (protocol : ProtocolSpec) (StmtIn WitIn : Type) (WitOut : Transcript protocol → Type)
    (ω : Type) : Type 1 :=
  (stmt : StmtIn) → (tr : Transcript protocol) →
    MeasuredProgram (WitOut tr × QueryLog ambient × QueryLog ambient) (Option WitIn) ω

/-- The straight-line extractor `E` returns, as a pure computation, the run of
`program stmt tr` on the output witness and both logs. Such an extractor draws no coins and makes
no queries. -/
def Extractor.StraightLine.RealizedByLogProgram {ι : Type} {ambient : OracleSpec ι}
    {protocol : ProtocolSpec} {StmtIn WitIn : Type} {WitOut : Transcript protocol → Type}
    {ω : Type} (E : Extractor.StraightLine ambient protocol StmtIn WitIn WitOut)
    (program : Extractor.StraightLine.LogProgram ambient protocol StmtIn WitIn WitOut ω) : Prop :=
  ∀ stmt tr out (proveLog verifyLog : QueryLog ambient),
    (E stmt tr out proveLog verifyLog).run = pure ((program stmt tr).run (out, proveLog, verifyLog))

variable {ι StmtIn ProofType : Type} {ambient : OracleSpec ι}
  {ProverOut : Transcript (ProtocolSpec.narg ProofType) → Type}

namespace NARG

/-- The number of entries of a prover's log that the counting predicate `counts` selects. The
prover's coins do not appear in its log. -/
def countedQueries (counts : ℕ ⊕ ι → Prop) [DecidablePred counts] (log : QueryLog ambient) : ℕ :=
  log.countQ fun q => counts (.inr q)

/-- Let a prover make at most `Q` counted queries on every path. Then the public part of the log
of every outcome of its program has at most `Q` counted entries. `NARG.extractionProgram`
passes this public log to the extractor, and `NARG.adaptiveExtractionGame_eq` identifies the game
of `NARG.Verifier.knowledgeSoundnessWithExtractor` with that program, its queries routed through
`QueryImpl.proverWithCoins`. -/
theorem nargProgram_countedQueries_le {counts : ℕ ⊕ ι → Prop} [DecidablePred counts] {Q : ℕ}
    {adv : AdaptiveProver ambient StmtIn (ProtocolSpec.narg ProofType) ProverOut}
    (hadv : IsQueryBoundP adv.nargProgram counts Q)
    {z : (StmtIn × (proof : ProofType) × ProverOut ⟨proof, ()⟩) × QueryLog (unifSpec + ambient)}
    (hz : z ∈ support adv.nargProgram.withQueryLog) :
    countedQueries counts z.2.publicQueries ≤ Q :=
  (QueryLog.countQ_snd_le z.2 counts).trans (countQ_le_of_mem_support_withQueryLog hadv hz)

namespace Verifier

variable {StmtOut : Type}
  (V : NARG.Verifier ambient StmtIn ProofType StmtOut) (world : StatefulOracle unifSpec ambient)
  (counts : ℕ ⊕ ι → Prop) [DecidablePred counts]
  {WitIn DecodedWit : Type} (inputRelation : Set (StmtIn × WitIn))
  (outputRelation : Set (StmtOut × DecodedWit))
  {WitOut : Transcript (ProtocolSpec.narg ProofType) → Type}

/-- **Knowledge soundness with a measured extractor.** One straight-line extractor `E` works for
every query budget `Q` with error `error Q`, as in `NARG.Verifier.knowledgeSoundnessWithExtractor`.
It returns the run of the named program `program` (`Extractor.StraightLine.RealizedByLogProgram`).
On every input, every completed path of `program stmt tr` costs at most `budget n stmt`, where `n`
is the number of counted entries of the prover's log (`NARG.countedQueries`).

The budget covers the declared operations of the program and nothing else. -/
def knowledgeSoundnessWithResources {ω : Type} [Add ω] [Zero ω] [LE ω]
    (decoder : StmtIn → Extractor.OutputDecoder (roles := plainRoles) (ProverOut := ProverOut)
      (WitOut := WitOut) StmtOut DecodedWit)
    (E : Extractor.StraightLine ambient (ProtocolSpec.narg ProofType) StmtIn WitIn WitOut)
    (error : ℕ → ℝ≥0∞)
    (program : Extractor.StraightLine.LogProgram ambient (ProtocolSpec.narg ProofType) StmtIn
      WitIn WitOut ω)
    (budget : ℕ → StmtIn → ω) : Prop :=
  (∀ queryBound, V.knowledgeSoundnessWithExtractor world counts inputRelation outputRelation
    queryBound decoder E (error queryBound)) ∧
  E.RealizedByLogProgram program ∧
  ∀ stmt tr, (program stmt tr).CostWithin (fun x => countedQueries counts x.2.1)
    (fun n => budget n stmt)

namespace knowledgeSoundnessWithResources

variable {V world counts inputRelation outputRelation} {ω : Type}
  {decoder : StmtIn → Extractor.OutputDecoder (roles := plainRoles) (ProverOut := ProverOut)
    (WitOut := WitOut) StmtOut DecodedWit}
  {E : Extractor.StraightLine ambient (ProtocolSpec.narg ProofType) StmtIn WitIn WitOut}
  {error error' : ℕ → ℝ≥0∞}
  {program : Extractor.StraightLine.LogProgram ambient (ProtocolSpec.narg ProofType) StmtIn
    WitIn WitOut ω}
  {budget budget' : ℕ → StmtIn → ω}

/-- Forgetting the cost leaves knowledge soundness for the same extractor at each query budget. -/
theorem knowledgeSoundnessWithExtractor [Add ω] [Zero ω] [LE ω]
    (h : V.knowledgeSoundnessWithResources world counts inputRelation outputRelation decoder E
      error program budget) (queryBound : ℕ) :
    V.knowledgeSoundnessWithExtractor world counts inputRelation outputRelation queryBound decoder E
      (error queryBound) :=
  h.1 queryBound

/-- Forgetting the cost leaves knowledge soundness with one extractor for every query budget. -/
theorem knowledgeSoundness [Add ω] [Zero ω] [LE ω]
    (h : V.knowledgeSoundnessWithResources world counts inputRelation outputRelation decoder E
      error program budget) :
    V.knowledgeSoundness world counts inputRelation outputRelation decoder error :=
  ⟨E, h.1⟩

/-- The same extractor and program meet a larger error and a larger budget. -/
theorem mono [Add ω] [Zero ω] [Preorder ω]
    (h : V.knowledgeSoundnessWithResources world counts inputRelation outputRelation decoder E
      error program budget)
    (herror : ∀ queryBound, error queryBound ≤ error' queryBound)
    (hbudget : ∀ n stmt, budget n stmt ≤ budget' n stmt) :
    V.knowledgeSoundnessWithResources world counts inputRelation outputRelation decoder E
      error' program budget' :=
  ⟨fun queryBound adv => ⟨(h.1 queryBound adv).1, (h.1 queryBound adv).2.1,
      (h.1 queryBound adv).2.2.trans (herror queryBound)⟩,
    h.2.1, fun stmt tr => (h.2.2 stmt tr).mono fun n => hbudget n stmt⟩

/-- **Change of cost model.** Map every price of the program and the budget by a monotone additive
map `φ`. The same extractor, with the same error, then meets the measured form at `ω'`. For
example, the sum over a finite set of kinds of per-kind counts (a function from kinds to `ℕ`) gives
a form at `ℕ`. If `φ` sends the cost of a kind to zero, the mapped form does not count the
operations of that kind. -/
theorem mapCost [AddMonoid ω] [Preorder ω] {ω' : Type} [AddMonoid ω'] [Preorder ω']
    (h : V.knowledgeSoundnessWithResources world counts inputRelation outputRelation decoder E
      error program budget)
    (φ : ω →+ ω') (hφ : Monotone φ) :
    V.knowledgeSoundnessWithResources world counts inputRelation outputRelation decoder E
      error (fun stmt tr => (program stmt tr).mapCost φ) (fun n stmt => φ (budget n stmt)) :=
  ⟨h.1, h.2.1, fun stmt tr => (h.2.2 stmt tr).mapCost φ hφ⟩

/-- **The cost at a query budget.** Let the budget be monotone in the number of counted queries.
Take a prover within query budget `Q` and an outcome of its logged program with statement `stmt`,
proof `proof` and log `log`. Run the program at that statement and transcript on the public part
of the log, with any output witness and any verifier log. Every completed path then costs at most
`budget Q stmt`. -/
theorem charge_le [Add ω] [Zero ω] [Preorder ω]
    (h : V.knowledgeSoundnessWithResources world counts inputRelation outputRelation decoder E
      error program budget)
    (hmono : ∀ stmt, Monotone fun n => budget n stmt) {Q : ℕ}
    {adv : AdaptiveProver ambient StmtIn (ProtocolSpec.narg ProofType) ProverOut}
    (hadv : IsQueryBoundP adv.nargProgram counts Q) {stmt : StmtIn} {proof : ProofType}
    {proverOut : ProverOut ⟨proof, ()⟩} {log : QueryLog (unifSpec + ambient)}
    (hz : ((stmt, ⟨proof, proverOut⟩), log) ∈ support adv.nargProgram.withQueryLog)
    (out : WitOut ⟨proof, ()⟩) (verifyLog : QueryLog ambient) :
    let M := program stmt ⟨proof, ()⟩
    ∀ p : Path (M.program (M.view (out, log.publicQueries, verifyLog))),
      Path.charge M.cost _ p ≤ budget Q stmt := fun p =>
  (h.2.2 stmt ⟨proof, ()⟩ _ p).trans (hmono stmt (nargProgram_countedQueries_le hadv hz))

end knowledgeSoundnessWithResources

end Verifier

end NARG

end Interactive
