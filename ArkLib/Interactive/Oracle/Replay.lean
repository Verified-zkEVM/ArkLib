/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks, Quang Dao
-/
module

public import ArkLib.Interactive.Oracle.Verifier
public import ArkLib.ToVCVio.Replay

/-!
# Replaying an oracle verifier's decision

The verifier in [ChiesaYogev2024, §24] reads the input directly and receives partial answers
for the oracle messages. A missing answer stops the computation, even if a full oracle would
have led to acceptance. Accordingly, `verifyWith_eq_of_replay_eq_some` transfers a completed
decision to any consistent oracle in one direction.

For completeness, `replayWithLog_eq_verifyWithLog` needs coverage only on the actual path of
the full decision. It recovers the entire log, so `checkedReplay` can check a condition on the
ordered message reads. All results concern the decision alone and allow arbitrary output oracles.

## References

* [Chiesa, A., and Yogev, E., *Building Cryptographic Proofs from Hash Functions*][ChiesaYogev2024]

Parts of this file were produced with Claude (Anthropic) and Codex (OpenAI).
-/

@[expose] public section

namespace Interactive.OracleVerifier

open Interaction PFunctor FreeM Interaction.TwoParty.Lens OracleComp OracleSpec

variable {protocol : OracleProtocolSpec} {inputOracles outputOracles : OracleBundle}
  {StmtIn StmtOut : Type}

/-- Project a decision log onto its message queries. This drops input reads and preserves
the order and multiplicity needed to reconstruct an adaptive execution. -/
def messageReads {path : Path protocol}
    (log : QueryLog (pathBundle inputOracles protocol path).spec) :
    List (oracleMessageBundle protocol path).Query :=
  (log.map Sigma.fst).filterMap Sum.getRight?

/-- Answer input queries from the given data and delegate message reads to a partial handler.
Only the latter can fail. -/
def replayAnswers {path : Path protocol} (data : inputOracles.Data)
    (answers : QueryImpl (oracleMessageBundle protocol path).spec Option) :
    QueryImpl (pathBundle inputOracles protocol path).spec Option :=
  ⟨fun
    | .inl query => some (inputOracles.answer data query)
    | .inr query => answers query⟩

variable (V : OracleVerifier protocol StmtIn StmtOut inputOracles outputOracles)
  (stmt : StmtIn) (v : ViewTranscript protocol) (data : inputOracles.Data)
  (answers : QueryImpl (oracleMessageBundle protocol v.path).spec Option)
  (check : List (oracleMessageBundle protocol v.path).Query → Bool)

/-- Run the decision with partial message answers. A missing answer gives `none`, a completed
rejection gives `some none`, and acceptance with output `t` gives `some (some t)`. -/
def replay : Option (Option StmtOut) :=
  simulateQ (replayAnswers data answers) (V.verify stmt v).run

/-- Return the accepted output only if the actual message reads pass `check`. For example,
the caller can reject submissions that answer positions outside the read set. -/
def checkedReplay : Option StmtOut :=
  (OracleComp.checkedReplay (replayAnswers data answers) (fun log => check (messageReads log))
    (V.verify stmt v).run).join

/-- A checked acceptance supplies a log witnessing both acceptance and the check on precisely
the message reads of that execution. -/
theorem checkedReplay_eq_some_iff (out : StmtOut) :
    V.checkedReplay stmt v data answers check = some out ↔
      ∃ log, simulateQ (replayAnswers data answers) (V.verify stmt v).run.withQueryLog =
        some (some out, log) ∧ check (messageReads log) = true := by
  unfold checkedReplay
  rw [← OracleComp.checkedReplay_eq_some_iff (replayAnswers data answers)
    (fun log => check (messageReads log)) (V.verify stmt v).run (some out)]
  cases OracleComp.checkedReplay (replayAnswers data answers) (fun log => check (messageReads log))
    (V.verify stmt v).run <;> simp

variable (messages : (oracleMessageBundle protocol v.path).Data)

/-- A completed replay determines the decision on every message bundle consistent with the
supplied answers. The verifier may choose later reads from earlier answers. -/
theorem verifyWith_eq_of_replay_eq_some {result : Option StmtOut}
    (hrun : V.replay stmt v data answers = some result)
    (hagree : ∀ query value, answers query = some value →
      (oracleMessageBundle protocol v.path).answer messages query = value) :
    V.verifyWith stmt v (data, messages) = result := by
  refine simulateQ_eq_of_simulateQ_eq_some _ _ ?_ _ result hrun
  rintro (query | query) value h
  · exact Option.some.inj h
  · exact hagree query value h

/-- Checked acceptance transfers to any consistent message bundle. The check need not hold
for any other log. -/
theorem verifyWith_eq_of_checkedReplay_eq_some {out : StmtOut}
    (hrun : V.checkedReplay stmt v data answers check = some out)
    (hagree : ∀ query value, answers query = some value →
      (oracleMessageBundle protocol v.path).answer messages query = value) :
    V.verifyWith stmt v (data, messages) = some out := by
  refine V.verifyWith_eq_of_replay_eq_some stmt v data answers messages ?_ hagree
  exact simulateQ_eq_of_checkedReplay_eq_some _ (fun log => check (messageReads log)) _
    ((OracleComp.checkedReplay_eq_some_iff _ _ _ _).mpr
      ((V.checkedReplay_eq_some_iff stmt v data answers check out).mp hrun))

variable (hcovers : ∀ query ∈ messageReads (V.verifyWithLog stmt v (data, messages)).2,
  answers query = some ((oracleMessageBundle protocol v.path).answer messages query))

include hcovers

/-- Covering the message reads of the full decision suffices to recover both its verdict and
its exact log. Answers at positions outside this path are unrestricted. -/
theorem replayWithLog_eq_verifyWithLog :
    simulateQ (replayAnswers data answers) (V.verify stmt v).run.withQueryLog =
      some (V.verifyWithLog stmt v (data, messages)) := by
  refine simulateQ_withQueryLog_eq_some_of_log _ _ _ ?_
  rintro ⟨query | query, value⟩ he
  · rfl
  · exact hcovers query
      (List.mem_filterMap.mpr ⟨.inr query, List.mem_map.mpr ⟨_, he, rfl⟩, rfl⟩)

/-- On answers covering the full run, plain replay completes with the same decision, including
when the verifier rejects. -/
theorem replay_eq_verifyWith :
    V.replay stmt v data answers = some (V.verifyWith stmt v (data, messages)) := by
  rw [replay, simulateQ_eq_map_fst_withQueryLog,
    V.replayWithLog_eq_verifyWithLog stmt v data answers messages hcovers,
    ← V.fst_verifyWithLog stmt v (data, messages)]
  rfl

/-- If the actual reads pass the check and their answers are present, checked replay returns
the original verdict without requiring answers to any other query. -/
theorem checkedReplay_eq_verifyWith
    (hcheck : check (messageReads (V.verifyWithLog stmt v (data, messages)).2) = true) :
    V.checkedReplay stmt v data answers check = V.verifyWith stmt v (data, messages) := by
  unfold checkedReplay OracleComp.checkedReplay
  rw [V.replayWithLog_eq_verifyWithLog stmt v data answers messages hcovers]
  simp [hcheck, fst_verifyWithLog]

end Interactive.OracleVerifier
