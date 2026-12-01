/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ArkLib Contributors
-/
module

public import ArkLib.Interactive.Security.Model
public import VCVio.OracleComp.QueryTracking.QueryBound.Basic

/-! # Bad answers in a query cache -/

@[expose] public section

namespace Interactive.StatefulOracle

open OracleComp OracleSpec

open scoped ENNReal

variable {ι D α : Type} {ambient : OracleSpec ι} {keyed : OracleSpec D}
  [DecidableEq D]

private def hasBadAnswer (bad : (key : D) → keyed key → Prop)
    (cache : keyed.QueryCache) : Prop :=
  ∃ key answer, cache key = some answer ∧ bad key answer

private theorem hasBadAnswer_cacheQuery_iff
    {bad : (key : D) → keyed key → Prop} {cache : keyed.QueryCache}
    (hgood : ¬ hasBadAnswer bad cache) (key : D) (answer : keyed key) :
    hasBadAnswer bad (cache.cacheQuery key answer) ↔ bad key answer := by
  constructor
  · rintro ⟨other, value, hget, hbad⟩
    by_cases hkey : other = key
    · subst other
      rw [QueryCache.cacheQuery_self] at hget
      cases hget
      exact hbad
    · rw [QueryCache.cacheQuery_of_ne _ _ hkey] at hget
      exact False.elim (hgood ⟨other, value, hget, hbad⟩)
  · exact fun h => ⟨key, answer, QueryCache.cacheQuery_self _ _ _, h⟩

variable [∀ key, SampleableType (keyed key)]

private theorem prEvent_runStage_le_badAnswer
    (world : StatefulOracle ambient)
    (bad : (key : D) → keyed key → Prop) (ε : D → ℝ≥0∞)
    (hbad : ∀ key, Pr{let x ← ($ᵗ keyed key : ProbComp (keyed key))}[bad key x] ≤ ε key)
    {counts : ℕ ⊕ (ι ⊕ D) → Prop} [DecidablePred counts]
    (hcounts : ∀ key, counts (.inr (.inr key)))
    (program : OracleComp (unifSpec + (ambient + keyed)) α) (Q : ℕ)
    (hQ : IsQueryBoundP program counts Q)
    (st : world.State) (cache : keyed.QueryCache) (hgood : ¬ hasBadAnswer bad cache) :
    Pr{let z ← ((world.prod (.cached keyed)).runStage program).run (st, cache)}[
      hasBadAnswer bad z.2.2] ≤ Q * (⨆ key, ε key) := by
  induction program using OracleComp.inductionOn generalizing Q st cache with
  | pure a =>
    change Pr{let z ← (pure (a, st, cache) : ProbComp _)}[hasBadAnswer bad z.2.2] ≤ _
    simp [hgood]
  | query_bind q next ih =>
    rw [isQueryBoundP_query_bind_iff] at hQ
    simp only [runStage, simulateQ_bind, simulateQ_spec_query]
    have tail_le (x : (unifSpec + (ambient + keyed)) q) (st' : world.State)
        (cache' : keyed.QueryCache) (hgood' : ¬ hasBadAnswer bad cache') :
        Pr{let z ← ((world.prod (.cached keyed)).runStage (next x)).run (st', cache')}[
          hasBadAnswer bad z.2.2] ≤ (if counts q then Q - 1 else Q : ℕ) * (⨆ key, ε key) :=
      ih x _ (hQ.2 x) st' cache' hgood'
    have htailQ : (if counts q then Q - 1 else Q : ℕ) ≤ Q := by split <;> omega
    have hcost : (if counts q then Q - 1 else Q : ℕ) * (⨆ key, ε key) ≤
        Q * (⨆ key, ε key) := by
      gcongr
    rcases q with n | q | key
    · change Pr{let z ← ((fun x : Fin (n + 1) => (x, st, cache)) <$>
          (liftM (unifSpec.query n) : ProbComp _)) >>= fun x =>
          ((world.prod (.cached keyed)).runStage (next x.1)).run x.2}[
          hasBadAnswer bad z.2.2] ≤ _
      rw [bind_map_left]
      exact prEvent_bind_le_of_forall_le _ _ _ fun x =>
        (tail_le x st cache hgood).trans hcost
    · change Pr{let z ← ((fun x : ambient q × world.State => (x.1, x.2, cache)) <$>
          (world.impl q).run st) >>= fun x =>
          ((world.prod (.cached keyed)).runStage (next x.1)).run x.2}[
          hasBadAnswer bad z.2.2] ≤ _
      rw [bind_map_left]
      exact prEvent_bind_le_of_forall_le _ _ _ fun x =>
        (tail_le x.1 x.2 cache hgood).trans hcost
    · change Pr{let z ← ((fun x : keyed key × keyed.QueryCache => (x.1, st, x.2)) <$>
          (keyed.randomOracle key).run cache) >>= fun x =>
          ((world.prod (.cached keyed)).runStage (next x.1)).run x.2}[
          hasBadAnswer bad z.2.2] ≤ _
      rw [bind_map_left, randomOracle.run_eq]
      cases hit : cache key with
      | some x =>
        rw [pure_bind]
        exact (tail_le x st cache hgood).trans hcost
      | none =>
        rw [bind_assoc]
        simp only [pure_bind]
        have hfresh := prEvent_bind_le_prEvent_add ($ᵗ keyed key : ProbComp (keyed key))
          (fun x => ((world.prod (.cached keyed)).runStage (next x)).run
            (st, cache.cacheQuery key x))
          (bad key) (fun z => hasBadAnswer bad z.2.2) fun x hx =>
            tail_le x st (cache.cacheQuery key x)
              (fun hb => hx ((hasBadAnswer_cacheQuery_iff hgood key x).mp hb))
        refine hfresh.trans ((add_le_add ((hbad key).trans (le_iSup ε key)) le_rfl).trans ?_)
        have hpos : 0 < Q := hQ.1.resolve_left (not_not_intro (hcounts key))
        have hcast : Q = (Q - 1) + 1 := by omega
        simp only [hcounts key, ite_true]
        conv_rhs => rw [hcast]
        rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_comm]

/-- Bound the probability that the final cache contains a bad answer by `Q * ⨆ key, ε key`.
The program makes at most `Q` keyed queries and starts with an empty cache.
The error `ε key` bounds the probability of a bad uniform answer at that key. -/
theorem prEvent_finalCache_hasBadAnswer_le
    (world : StatefulOracle ambient)
    (bad : (key : D) → keyed key → Prop) (ε : D → ℝ≥0∞)
    (hbad : ∀ key, Pr{let x ← ($ᵗ keyed key : ProbComp (keyed key))}[bad key x] ≤ ε key)
    {counts : ℕ ⊕ (ι ⊕ D) → Prop} [DecidablePred counts]
    (hcounts : ∀ key, counts (.inr (.inr key)))
    (program : OracleComp (unifSpec + (ambient + keyed)) α) (Q : ℕ)
    (hQ : IsQueryBoundP program counts Q) :
    Pr{let z ← do
      let st ← (world.prod (.cached keyed)).init
      ((world.prod (.cached keyed)).runStage program).run st}[
        ∃ key answer, (show keyed.QueryCache from z.2.2) key = some answer ∧ bad key answer] ≤
      Q * (⨆ key, ε key) := by
  have h := prEvent_bind_le_of_forall_le world.init
    (fun st => ((world.prod (.cached keyed)).runStage program).run (st, (∅ : keyed.QueryCache)))
    (fun z => hasBadAnswer bad z.2.2) fun st =>
      prEvent_runStage_le_badAnswer world bad ε hbad hcounts program Q hQ st ∅
        (by simp [hasBadAnswer])
  simpa only [prod, cached, prEvent_norm, hasBadAnswer] using h

end Interactive.StatefulOracle
