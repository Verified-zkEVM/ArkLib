/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import ArkLib.ToVCVio.RandomOracleLowerBound

/-!
# Comparing two checks that follow the same lazy random oracle run

Two games can run the same adversary and then decide the outcome by different hash queries. If
one winning event implies the other whenever both games read the same hash table, then the same
inequality holds between their probabilities in the lazy random oracle model.

## Main statements

* `OracleComp.prEvent_romImpl_bind_le_of_forall_tables` proves this inequality.

## Implementation notes

The proof runs both checks one after the other in the same world. Under lazy sampling the second
check sees the answers that the first has sampled, so neither changes the distribution of the
other's outcome.

## References

* VCVio, `VCVio.OracleComp.QueryTracking.RandomOracle.Simulation`

Parts of this file were produced with Claude (Anthropic) and Codex (OpenAI).
-/

@[expose] public section

open OracleSpec

namespace OracleComp

variable {ι X Y Z : Type} {ambient : OracleSpec.{0, 0} ι} [DecidableEq ι]
  [∀ q, SampleableType (ambient q)]

/-- Suppose that under each fixed hash table `table` the programs `first x` and `second x` return
`f table x` and `g table x`, and that the event `P` for `f table x` implies the event `Q` for
`g table x`. Then after any common prefix and from any cache, the lazy random oracle gives `P`
at most the probability of `Q`. -/
theorem prEvent_romImpl_bind_le_of_forall_tables (common : OracleComp (unifSpec + ambient) X)
    (first : X → OracleComp (unifSpec + ambient) Y) (second : X → OracleComp (unifSpec + ambient) Z)
    (f : QueryImpl ambient Id → X → Y) (g : QueryImpl ambient Id → X → Z)
    (hf : ∀ table x, simulateQ (unifFwdAnswerImpl table) (first x) = pure (f table x))
    (hg : ∀ table x, simulateQ (unifFwdAnswerImpl table) (second x) = pure (g table x))
    (P : Y → Prop) (Q : Z → Prop) (h : ∀ table x, P (f table x) → Q (g table x))
    (cache : ambient.QueryCache) :
    Pr{let y ← (simulateQ ambient.romImpl (common >>= first)).run' cache}[P y] ≤
      Pr{let z ← (simulateQ ambient.romImpl (common >>= second)).run' cache}[Q z] := by
  let both : OracleComp (unifSpec + ambient) (Y × Z) := do
    let x ← common
    let y ← first x
    let z ← second x
    return (y, z)
  have left : (simulateQ ambient.romImpl (common >>= first)).run' cache =ᵈ
      (simulateQ ambient.romImpl (Prod.fst <$> both)).run' cache := by
    refine evalDistEq_romImpl_of_forall_tables _ _ cache fun table _ => ?_
    simp only [both, map_bind, simulateQ_bind, hf, hg, LawfulMonad.pure_bind,
      LawfulApplicative.map_pure, simulateQ_pure]
    exact .refl _
  have right : (simulateQ ambient.romImpl (Prod.snd <$> both)).run' cache =ᵈ
      (simulateQ ambient.romImpl (common >>= second)).run' cache := by
    refine evalDistEq_romImpl_of_forall_tables _ _ cache fun table _ => ?_
    simp only [both, map_bind, simulateQ_bind, hf, hg, LawfulMonad.pure_bind,
      LawfulApplicative.map_pure, simulateQ_pure]
    exact .refl _
  rw [left.prEvent_eq, ← right.prEvent_eq]
  rw [simulateQ_map, simulateQ_map, StateT.run'_map', StateT.run'_map', prEvent_map, prEvent_map]
  refine prEvent_mono_of_support _ _ _ fun z hz hP => ?_
  rw [StateT.run'_eq, support_map] at hz
  obtain ⟨⟨z, cache'⟩, hz, rfl⟩ := hz
  obtain ⟨table, _, hz⟩ :=
    (exists_agreesWithFn_mem_support_simulateQ_unifFwdAnswerImpl_iff both cache z).2 ⟨_, hz⟩
  simp only [both, simulateQ_bind, hf, hg, LawfulMonad.pure_bind, simulateQ_pure,
    mem_support_bind_iff, mem_support_pure_iff] at hz
  obtain ⟨x, _, rfl⟩ := hz
  exact h table x hP

end OracleComp
