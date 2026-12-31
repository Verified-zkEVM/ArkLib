/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks, Quang Dao
-/
module

public import VCVio.OracleComp.QueryTracking.LoggingOracle.Core
public import VCVio.OracleComp.QueryTracking.RandomOracle.CachePartial
public import VCVio.OracleComp.SimSemantics.SimulateQ.Support

/-!
# Replaying oracle computations from partial answers

A partial answer function can determine a computation without answering every possible query.
For example, an adaptive verifier may choose its second query from the answer to its first.
Only the queries on the resulting path have to be present.

* `simulateQ_eq_of_simulateQ_eq_some` transfers a successful replay to every total extension.
* `simulateQ_withQueryLog_eq_some_of_log` recovers a total run and its log from answers on
  that path alone.
* `checkedReplay_eq_some_iff` exposes the log that passed a caller-supplied check. This lets
  a verifier compare the submitted domain with the observed queries [ChiesaYogev2024, §24].

## References

* [Chiesa, A., and Yogev, E., *Building Cryptographic Proofs from Hash Functions*][ChiesaYogev2024]

Parts of this file were produced with Claude (Anthropic) and Codex (OpenAI).
-/

@[expose] public section

namespace OracleComp

open OracleSpec

variable {κ : Type} {E : OracleSpec.{0, 0} κ} {α : Type}

/-- If partial answers `g` replay the program `oa` to the result `r`, then every total answer
function `f` that extends `g` runs `oa` to `r`. The program may choose each query from earlier
answers. -/
theorem simulateQ_eq_of_simulateQ_eq_some (g : QueryImpl E Option) (f : QueryImpl E Id)
    (hfg : ∀ q u, g q = some u → f q = u) (oa : OracleComp E α) :
    ∀ r, simulateQ g oa = some r → (simulateQ f oa : Id α) = r := fun _ h =>
  QueryCache.evalWithAnswerFn_eq_of_agreesWithFn (cache := QueryCache.ofFn fun q => g q)
    (fun q u hq => hfg q u hq) oa h

/-- If the partial answers `g` agree with the total answers `f` on every query of the run of `oa`
under `f`, then `g` replays `oa` to the result of that run. -/
theorem simulateQ_withQueryLog_eq_some_of_log (g : QueryImpl E Option) (f : QueryImpl E Id)
    (oa : OracleComp E α) :
    (∀ e ∈ ((simulateQ f.withLogging oa).run : α × QueryLog E).2, g e.1 = some (f e.1)) →
    simulateQ g oa.withQueryLog =
      some ((simulateQ f.withLogging oa).run : α × QueryLog E) := by
  induction oa using OracleComp.inductionOn with
  | pure x => intro _; rfl
  | query_bind t k ih =>
      intro h
      have hrun : ((simulateQ f.withLogging (liftM (E.query t) >>= k)).run : α × QueryLog E) =
          (((simulateQ f.withLogging (k (f t))).run : α × QueryLog E).1,
            ⟨t, f t⟩ :: ((simulateQ f.withLogging (k (f t))).run : α × QueryLog E).2) := by
        simp [simulateQ_bind, QueryImpl.withLogging]
        rfl
      rw [hrun] at h ⊢
      have h0 := h ⟨t, f t⟩ (by simp)
      have hk := ih (f t) (fun e he => h e (by simp [he]))
      rw [withQueryLog, ← OracleSpec.loggingOracle, run_simulateQ_loggingOracle_query_bind,
        simulateQ_bind, simulateQ_spec_query]
      dsimp only at h0
      rw [h0]
      simp only [Option.bind_eq_bind, Option.bind_some, simulateQ_map]
      rw [withQueryLog, ← OracleSpec.loggingOracle] at hk
      rw [hk]
      rfl

/-- Every successful partial execution gives an outcome of the original program. -/
theorem mem_support_of_simulateQ_eq_some (g : QueryImpl E Option) (oa : OracleComp E α)
    {r : α} (h : simulateQ g oa = some r) : r ∈ support oa := by
  apply support_simulateQ_subset g oa
  rw [h, MonadAttach.Option.support_some]
  exact Set.mem_singleton r

/-- Replay with partial answers and keep the result only when the recorded queries and answers
pass `check`. The check sees repeated queries in execution order. -/
def checkedReplay (g : QueryImpl E Option) (check : QueryLog E → Bool) (oa : OracleComp E α) :
    Option α := do
  let (result, log) ← simulateQ g oa.withQueryLog
  if check log then some result else none

/-- A successful checked replay certifies both a complete execution and an accepted log.
Clients can use the same log to account for the queries they checked. -/
theorem checkedReplay_eq_some_iff (g : QueryImpl E Option) (check : QueryLog E → Bool)
    (oa : OracleComp E α) (result : α) :
    checkedReplay g check oa = some result ↔
      ∃ log, simulateQ g oa.withQueryLog = some (result, log) ∧ check log = true := by
  unfold checkedReplay
  cases simulateQ g oa.withQueryLog with
  | none => simp
  | some pair =>
    obtain ⟨value, log⟩ := pair
    cases h : check log <;> simp [h]

/-- Dropping the log of a partial execution recovers the same partial computation, including
failure on a missing answer. -/
theorem simulateQ_eq_map_fst_withQueryLog (g : QueryImpl E Option) (oa : OracleComp E α) :
    simulateQ g oa = Prod.fst <$> simulateQ g oa.withQueryLog := by
  rw [← simulateQ_map, withQueryLog, ← OracleSpec.loggingOracle,
    loggingOracle.fst_map_run_simulateQ]

/-- Once checked replay succeeds, the underlying program returns the certified result even
when run without logging. -/
theorem simulateQ_eq_of_checkedReplay_eq_some (g : QueryImpl E Option)
    (check : QueryLog E → Bool) (oa : OracleComp E α) {result : α}
    (h : checkedReplay g check oa = some result) : simulateQ g oa = some result := by
  obtain ⟨log, hlog, _⟩ := (checkedReplay_eq_some_iff g check oa result).mp h
  rw [simulateQ_eq_map_fst_withQueryLog, hlog]
  rfl

end OracleComp
