/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen, Yuxi Zheng, Michele Orrù
-/
module

public import VCVio.OracleComp.EvalDist.DiscreteTVDistBind

/-!
# Event comparisons for the logged hybrids

A total computation gives complementary events total mass one. This lets a
one-sided bound valid for every event control the distance of the full distributions.

## Main results

* `ofReal_discreteTVDist_le_of_prEvent_le`: the distance bound from event probabilities.
* `ofReal_discreteTVDist_le_of_common_good`: the bound from a common subdistribution.
-/

@[expose] public section

namespace Interactive.DuplexSponge.KeyLemma

open MeasureTheory OracleComp
open scoped ENNReal

/-- For total computations, a uniform one-sided event bound also bounds the discrepancy in the
other direction, by applying the same bound to the complement of each event. -/
theorem ofReal_discreteTVDist_le_of_prEvent_le {α : Type} (mx my : ProbComp α) (ε : ℝ≥0∞)
    (h : ∀ P : α → Prop, Pr{let x ← mx}[P x] ≤ Pr{let y ← my}[P y] + ε) :
    ENNReal.ofReal (discreteTVDist mx my) ≤ ε := by
  let : MeasurableSpace α := ⊤
  rw [ofReal_discreteTVDist_eq]
  change (𝒟[mx]).statEDist 𝒟[my] ≤ ε
  unfold Measure.statEDist
  refine iSup_le fun ⟨s, hs⟩ => ?_
  have hx := prEvent_add_prEvent_not_eq_prEvent_true mx (· ∈ s)
  have hy := prEvent_add_prEvent_not_eq_prEvent_true my (· ∈ s)
  rw [OracleComp.prEvent_true_eq_one] at hx hy
  have hc := h (· ∉ s)
  have hr : Pr{let y ← my}[y ∈ s] ≤ Pr{let x ← mx}[x ∈ s] + ε := by
    refine ENNReal.le_of_add_le_add_right
      (prEvent_ne_top ((· ∉ s) <$> mx)) ?_
    calc
      Pr{let y ← my}[y ∈ s] + Pr{let x ← mx}[x ∉ s]
          ≤ Pr{let y ← my}[y ∈ s] + (Pr{let y ← my}[y ∉ s] + ε) := add_le_add le_rfl hc
      _ = (Pr{let y ← my}[y ∈ s] + Pr{let y ← my}[y ∉ s]) + ε := (add_assoc _ _ _).symm
      _ = 1 + ε := by rw [hy]
      _ = (Pr{let x ← mx}[x ∈ s] + ε) + Pr{let x ← mx}[x ∉ s] := by rw [add_right_comm, hx]
  rw [ENNReal.absDiff_le_iff]
  change 𝒟[mx] s ≤ 𝒟[my] s + ε ∧ 𝒟[my] s ≤ 𝒟[mx] s + ε
  have hm := prEvent_eq_evalDist mx (· ∈ s) measurable_from_top
  have hn := prEvent_eq_evalDist my (· ∈ s) measurable_from_top
  change Pr{let x ← mx}[x ∈ s] = 𝒟[mx] s at hm
  change Pr{let y ← my}[y ∈ s] = 𝒟[my] s at hn
  rw [← hm, ← hn]
  exact ⟨h (· ∈ s), hr⟩

/-- Two games that both contain the same good subdistribution differ by at most its missing mass. -/
theorem ofReal_discreteTVDist_le_of_common_good {α β : Type} (left right : ProbComp α)
    (joint : ProbComp β) (outcome : β → α) (bad : β → Prop)
    (hl : ∀ P : α → Prop, Pr{let z ← joint}[P (outcome z) ∧ ¬bad z] ≤ Pr{let x ← left}[P x])
    (hr : ∀ P : α → Prop, Pr{let z ← joint}[P (outcome z) ∧ ¬bad z] ≤ Pr{let x ← right}[P x]) :
    ENNReal.ofReal (discreteTVDist left right) ≤ Pr{let z ← joint}[bad z] := by
  apply ofReal_discreteTVDist_le_of_prEvent_le
  intro P
  have hpart := prEvent_eq_prEvent_and_add_prEvent_and_not joint (fun z => ¬bad z) (P ∘ outcome)
  have hmass := prEvent_add_prEvent_not_eq_prEvent_true joint bad
  have hm := prEvent_add_prEvent_not_eq_prEvent_true left P
  rw [OracleComp.prEvent_true_eq_one] at hmass hm
  simp only [Function.comp_apply, @and_comm (¬bad _) _] at hpart
  refine ENNReal.le_of_add_le_add_right
    (prEvent_ne_top ((fun z => ¬P (outcome z) ∧ ¬bad z) <$> joint)) ?_
  calc
    Pr{let x ← left}[P x] + Pr{let z ← joint}[¬P (outcome z) ∧ ¬bad z]
        ≤ Pr{let x ← left}[P x] + Pr{let x ← left}[¬P x] := add_le_add le_rfl (hl (fun x => ¬P x))
    _ = 1 := hm
    _ = Pr{let z ← joint}[P (outcome z) ∧ ¬bad z] + Pr{let z ← joint}[bad z] +
          Pr{let z ← joint}[¬P (outcome z) ∧ ¬bad z] := by
        rw [add_right_comm, ← hpart, add_comm, hmass]
    _ ≤ (Pr{let x ← right}[P x] + Pr{let z ← joint}[bad z]) +
          Pr{let z ← joint}[¬P (outcome z) ∧ ¬bad z] :=
        add_le_add (add_le_add (hr P) le_rfl) le_rfl

end Interactive.DuplexSponge.KeyLemma
