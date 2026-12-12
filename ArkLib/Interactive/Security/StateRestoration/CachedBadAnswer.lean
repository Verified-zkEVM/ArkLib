/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao, Chung Thai Nguyen, Yuxi Zheng, Michele Orrù
-/
module

public import ArkLib.Interactive.Security.StateRestoration.CachedBound
public import VCVio.OracleComp.QueryTracking.RandomOracle.FreshAnswer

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
    (world : StatefulOracle unifSpec ambient)
    (bad : (key : D) → keyed key → Prop) (ε : D → ℝ≥0∞)
    (hbad : ∀ key, Pr{let x ← ($ᵗ keyed key : ProbComp (keyed key))}[bad key x] ≤ ε key)
    {counts : ℕ ⊕ (ι ⊕ D) → Prop} [DecidablePred counts]
    (hcounts : ∀ key, counts (.inr (.inr key)))
    (program : OracleComp (unifSpec + (ambient + keyed)) α) (Q : ℕ)
    (hQ : IsQueryBoundP program counts Q)
    (st : world.State) :
    Pr{let z ← ((simulateQ (world.prod (.cached keyed)).withImports.impl program).run
      (st, (∅ : keyed.QueryCache)))}[
      hasBadAnswer bad z.2.2] ≤ Q * (⨆ key, ε key) := by
  let cap := min (⨆ key, ε key) 1
  have hcap : cap ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right _ _)
  have hfresh (key : D) (cache : keyed.QueryCache) (hgood : ¬ hasBadAnswer bad cache) :
      Pr{let x ← ($ᵗ keyed key : ProbComp (keyed key))}[
        hasBadAnswer bad (cache.cacheQuery key x)] ≤ cap := by
    refine le_min ?_ (prEvent_le_one _)
    exact (prEvent_mono_of_support _ _ _ fun x _ hx =>
      (hasBadAnswer_cacheQuery_iff hgood key x).mp hx).trans
      ((hbad key).trans (le_iSup ε key))
  have h := prEvent_run_le_of_fresh_bound_of_isQueryBoundP (hasBadAnswer bad)
    (by simp [hasBadAnswer]) cap hcap (fun key cache hgood _ => hfresh key cache hgood)
    (inlineWorld world program st) (isQueryBoundP_inlineWorld world program st hcounts hQ)
  erw [← run_inlineWorld world (.cached keyed) program st (∅ : keyed.QueryCache), prEvent_map]
  exact h.trans (mul_le_mul_right (min_le_left _ _) _)

/-- Bound the probability that the final cache contains a bad answer by `Q * ⨆ key, ε key`.
The program makes at most `Q` keyed queries and starts with an empty cache.
The error `ε key` bounds the probability of a bad uniform answer at that key. -/
theorem prEvent_finalCache_hasBadAnswer_le
    (world : StatefulOracle unifSpec ambient)
    (bad : (key : D) → keyed key → Prop) (ε : D → ℝ≥0∞)
    (hbad : ∀ key, Pr{let x ← ($ᵗ keyed key : ProbComp (keyed key))}[bad key x] ≤ ε key)
    {counts : ℕ ⊕ (ι ⊕ D) → Prop} [DecidablePred counts]
    (hcounts : ∀ key, counts (.inr (.inr key)))
    (program : OracleComp (unifSpec + (ambient + keyed)) α) (Q : ℕ)
    (hQ : IsQueryBoundP program counts Q) :
    Pr{let z ← do
      let st ← (world.prod (.cached keyed)).init
      (simulateQ (world.prod (.cached keyed)).withImports.impl program).run st}[
        ∃ key answer, (show keyed.QueryCache from z.2.2) key = some answer ∧ bad key answer] ≤
      Q * (⨆ key, ε key) := by
  have h := prEvent_bind_le_of_forall_le world.init
    (fun st => (simulateQ (world.prod (.cached keyed)).withImports.impl program).run
      (st, (∅ : keyed.QueryCache)))
    (fun z => hasBadAnswer bad z.2.2) fun st =>
      prEvent_runStage_le_badAnswer world bad ε hbad hcounts program Q hQ st
  simpa only [StatefulOracle.prod, StatefulOracle.cached, prEvent_norm, hasBadAnswer] using h

end Interactive.StatefulOracle
