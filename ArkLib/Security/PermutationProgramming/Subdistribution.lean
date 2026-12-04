/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen, Yuxi Zheng, Michele Orrù
-/
module

public import VCVio.EvalDist.DiscreteTVDist
public import VCVio.EvalDist.FiniteSupport
public import VCVio.EvalDist.Monad.Branch
public import VCVio.OracleComp.EvalDist.Measure
public import VCVio.OracleComp.ProbComp.Basic
public import VCVio.OracleComp.SimSemantics.StateT.Measure
import ToCslib.MeasureTheory.Measure.Option
import VCVio.EvalDist.ProbabilityBounds

/-!
# Subdistribution comparison for permutation programming

An optional probabilistic computation represents a subdistribution on its successful outputs.
Its total run records failure as `none`, with mass equal to one minus the successful mass.
Two games that dominate a common subdistribution pointwise are within its failure mass in
total variation. The pointwise bounds compose through oracle computations.

## Main definitions

* `OracleComp.Subdistribution.gate` keeps accepted answers and their updated state.

## Main results

* `OracleComp.Subdistribution.discreteTVDist_le_failure_of_common` bounds the distance
  between the full run laws by the common computation's failure probability.
* `OracleComp.Subdistribution.probOutput_run_eq_of_good` lifts good-state step equalities to
  good-state output equalities for an adaptive oracle computation.
The generic gate accepts an arbitrary proposition on each answer, so deciding that event
requires classical choice; this is a proof-level subdistribution view.

-/

@[expose] public section

/-! ## Laws of optional runs -/

section

open MeasureTheory OracleComp

universe v

namespace OracleComp.Subdistribution

/-- Binding a continuation cannot increase the successful mass of a computation. -/
theorem prEvent_true_bind_le {m : Type → Type v} [Monad m] [LawfulMonad m]
    [EvalDistSemantics m] [LawfulEvalDistSemantics m] {α β : Type} (mx : m α) (f : α → m β) :
    Pr{let _ ← mx >>= f}[True] ≤ Pr{let _ ← mx}[True] := by
  simpa only [bind_pure_comp, prEvent_map] using
    (prEvent_bind_mono_of_forall_le mx f (fun _ => pure ()) (fun _ => True) (fun _ => True)
      (fun _ => by simp))

end OracleComp.Subdistribution

namespace OptionT

variable {α : Type}

private theorem evalDist_run_eq_withFailure [MeasurableSpace α]
    (mx : OptionT ProbComp α) : 𝒟[mx.run] = (𝒟[mx]).withFailure := by
  rw [OptionT.evalDist_eq_dropNone, Measure.withFailure_dropNone]

/-- The failure mass of an optional computation over `ProbComp` is one minus its successful
mass. -/
theorem prEvent_run_eq_none (mx : OptionT ProbComp α) :
    Pr{let o ← mx.run}[o = none] = 1 - Pr{let _ ← mx}[True] := by
  let : MeasurableSpace α := ⊤
  rw [prEvent_eq_evalDist_singleton, evalDist_run_eq_withFailure, Measure.withFailure_apply_none,
    prEvent_true_eq_evalDist_apply_univ]

/-- The full run law of an optional computation over `ProbComp` is determined by its
successful-output law. -/
theorem evalDist_run_eq_of_evalDistEq {mx my : OptionT ProbComp α} (h : mx =ᵈ my) :
    (letI : MeasurableSpace (Option α) := ⊤; 𝒟[mx.run] = 𝒟[my.run]) := by
  let : MeasurableSpace α := ⊤
  have hrun : 𝒟[mx.run] = 𝒟[my.run] := by
    rw [evalDist_run_eq_withFailure, evalDist_run_eq_withFailure, h.evalDist_eq]
  have hspace : (inferInstance : MeasurableSpace (Option α)) = ⊤ :=
    top_unique fun _ _ => MeasurableSet.of_discrete
  exact congrArg (fun m : MeasurableSpace (Option α) =>
    letI := m
    𝒟[mx.run] = 𝒟[my.run]) hspace |>.mp hrun

/-- Lifting two total computations into the optional monad does not change their total
variation distance, failure being an outcome that neither lift reaches. -/
theorem discreteTVDist_run_liftM (mx my : ProbComp α) :
    discreteTVDist (liftM mx : OptionT ProbComp α).run (liftM my : OptionT ProbComp α).run =
      discreteTVDist mx my := by
  have hrun (mz : ProbComp α) : (liftM mz : OptionT ProbComp α).run = some <$> mz := by
    change (OptionT.lift mz).run = _
    rw [OptionT.run_lift, bind_pure_comp]
  rw [hrun, hrun]
  refine le_antisymm (discreteTVDist.map_le mx my some) ?_
  by_cases hα : Nonempty α
  · have hg (mz : ProbComp α) :
        (fun o => o.getD (Classical.choice hα)) <$> some <$> mz = mz := by
      rw [Functor.map_map]
      exact id_map' mz
    calc
      _ = discreteTVDist ((fun o => o.getD (Classical.choice hα)) <$> some <$> mx)
          ((fun o => o.getD (Classical.choice hα)) <$> some <$> my) := by rw [hg, hg]
      _ ≤ _ := discreteTVDist.map_le _ _ _
  · have : IsEmpty α := not_nonempty_iff.mp hα
    rw [discreteTVDist.eq_zero_of_evalDistEq
      (evalDistEq_iff_evalDist_eq.mpr (Subsingleton.elim _ _))]
    exact discreteTVDist.nonneg _ _

end OptionT

end

/-! ## Common subdistributions and oracle simulation -/

section

open OracleComp OracleSpec MeasureTheory
open scoped ENNReal

namespace OracleComp.Subdistribution

variable {α : Type}

/-- Draw an answer, kill rejected draws, and retain the answer with its deterministic state. -/
noncomputable def gate {σ : Type} (p : ProbComp α) (accept : α → Prop) (next : α → σ) :
    OptionT ProbComp (α × σ) := by
  classical
  exact do
    let a ← (liftM p : OptionT ProbComp α)
    if accept a then pure (a, next a) else failure

/-- An always-accepting gate retains the draw and its deterministic state without failure. -/
theorem gate_true {σ : Type} (p : ProbComp α) (next : α → σ) :
    gate p (fun _ => True) next =
      (liftM ((fun a => (a, next a)) <$> p) : OptionT ProbComp (α × σ)) := by
  simp [gate, liftM_map]

/-- Exact joint answer/state mass of a guarded draw. -/
theorem gate_apply {σ : Type} [DecidableEq σ] (p : ProbComp α) (accept : α → Prop)
    [DecidablePred accept] (next : α → σ) (a : α) (s : σ) :
    Pr{let z ← gate p accept next}[z = (a, s)] =
      if accept a ∧ next a = s then Pr{let x ← p}[x = a] else 0 := by
  classical
  let : MeasurableSpace α := ⊤
  let : MeasurableSpace (α × σ) := ⊤
  rw [prEvent_eq_evalDist_singleton, prEvent_eq_evalDist_singleton, gate,
    OptionT.evalDist_bind_of_discrete, Measure.bind_apply (measurableSet_singleton _)
      Measurable.of_discrete.aemeasurable]
  calc
    _ = ∫⁻ x, Set.indicator {a} (fun _ => if accept a ∧ next a = s then 1 else 0) x
          ∂𝒟[(liftM p : OptionT ProbComp α)] := by
      refine lintegral_congr fun x => ?_
      by_cases hx : x = a
      · subst hx
        by_cases h : accept x <;> by_cases hs : next x = s <;> simp [h, hs]
      · by_cases h : accept x <;> simp [h, hx]
    _ = _ := by
      rw [lintegral_indicator_const (measurableSet_singleton a),
        show (liftM p : OptionT ProbComp α) = OptionT.lift p from rfl, OptionT.evalDist_lift]
      split_ifs <;> simp

/-- Answer-mass domination lifts to the complete answer and deterministic updated state. -/
theorem gate_le {σ : Type} (p q : ProbComp α) (accept : α → Prop) [DecidablePred accept]
    (next : α → σ)
    (h : ∀ a, (if accept a then Pr{let x ← p}[x = a] else 0) ≤ Pr{let x ← q}[x = a])
    (z : α × σ) :
    Pr{let y ← gate p accept next}[y = z] ≤
      Pr{let y ← gate q (fun _ => True) next}[y = z] := by
  classical
  rw [gate_apply, gate_apply]
  by_cases hs : next z.1 = z.2
  · simpa [hs] using h z.1
  · simp [hs]

/-- A surviving guarded draw records exactly the deterministic state associated to its answer. -/
theorem gate_state_of_mem_support {σ : Type} (p : ProbComp α) (accept : α → Prop)
    (next : α → σ) (z : α × σ) (hz : z ∈ support (gate p accept next)) :
    next z.1 = z.2 := by
  classical
  have hz' : some z ∈ support (gate p accept next).run := hz
  simp only [gate, OptionT.run_bind, OptionT.run_monadLift, monadLift_self, Option.elimM_map,
    Option.elim_some, MonadAttach.support_bind, MonadAttach.mem_support, Set.mem_iUnion,
    exists_prop] at hz'
  obtain ⟨a, _, ha⟩ := hz'
  split_ifs at ha
  · simp only [OptionT.run_pure, MonadAttach.canReturn_pure_iff, Option.some.injEq] at ha
    rw [ha]
  · simp at ha

private theorem map_evalDist_le_run [MeasurableSpace α] (mx : OptionT ProbComp α) :
    (𝒟[mx]).map some ≤ 𝒟[mx.run] := by
  rw [OptionT.evalDist_eq_dropNone]
  refine Measure.le_iff.mpr fun s hs => ?_
  rw [Measure.map_apply Option.measurable_some hs,
    Measure.dropNone_apply _ (Option.measurable_some hs)]
  exact measure_mono (Set.image_preimage_subset _ _)

/-- If `common` is dominated by `p` and `q` at every successful output, then
`TV(p.run, q.run) ≤ Pr[common.run = none] = 1 − mass(common)`. Here `mass(common)`
is its probability of success. The two run laws retain `none` as an outcome. -/
theorem discreteTVDist_le_failure_of_common (p q common : OptionT ProbComp α)
    (hp : ∀ x, Pr{let y ← common}[y = x] ≤ Pr{let y ← p}[y = x])
    (hq : ∀ x, Pr{let y ← common}[y = x] ≤ Pr{let y ← q}[y = x]) :
    discreteTVDist p.run q.run ≤ (Pr{let o ← common.run}[o = none]).toReal := by
  let : MeasurableSpace α := ⊤
  have hle (mx : OptionT ProbComp α) (hmx : ∀ x,
      Pr{let y ← common}[y = x] ≤ Pr{let y ← mx}[y = x]) :
      (𝒟[common]).map some ≤ 𝒟[mx.run] :=
    (Measure.map_mono (evalDist_le_of_prEvent_eq_le _ _
      (OptionT.support_finite_of_run _ (support_finite _)) hmx)
      Option.measurable_some).trans (map_evalDist_le_run mx)
  have h := Measure.statEDist_le_one_sub_of_le (hle p hp) (hle q hq)
  rw [Measure.map_apply Option.measurable_some MeasurableSet.univ, Set.preimage_univ,
    ← prEvent_true_eq_evalDist_apply_univ, ← OptionT.prEvent_run_eq_none] at h
  rw [discreteTVDist.eq_measureTVDist]
  exact ENNReal.toReal_mono (prEvent_le_one _ |>.trans_lt ENNReal.one_lt_top).ne h

/-- One-step pointwise domination is preserved by arbitrary adaptive stateful computations. -/
theorem probOutput_simulateQ_run_le
    {ι σ : Type} {source : OracleSpec ι}
    (left right : QueryImpl source (StateT σ (OptionT ProbComp)))
    (hstep : ∀ q s a s',
      Pr{let z ← (left q).run s}[z = (a, s')] ≤ Pr{let z ← (right q).run s}[z = (a, s')])
    (oa : OracleComp source α) (s : σ) (output : α × σ) :
    Pr{let z ← (simulateQ left oa).run s}[z = output] ≤
      Pr{let z ← (simulateQ right oa).run s}[z = output] := by
  let : MeasurableSpace (α × σ) := ⊤
  rw [prEvent_eq_evalDist_singleton, prEvent_eq_evalDist_singleton]
  refine Measure.le_iff'.mp (evalDist_simulateQ_run_le_of_discrete left right
    (fun q t => evalDist_le_of_prEvent_eq_le _ _
      (OptionT.support_finite_of_run _ (support_finite _)) fun z => hstep q t z.1 z.2) oa s) _

/-- Pointwise domination of both a prefix and its continuation gives domination of their bind. -/
theorem bind_le {β : Type} (p q : OptionT ProbComp α) (f g : α → OptionT ProbComp β)
    (hp : ∀ a, Pr{let x ← p}[x = a] ≤ Pr{let x ← q}[x = a])
    (hf : ∀ a b, Pr{let y ← f a}[y = b] ≤ Pr{let y ← g a}[y = b]) (b : β) :
    Pr{let y ← p >>= f}[y = b] ≤ Pr{let y ← q >>= g}[y = b] := by
  let : MeasurableSpace β := ⊤
  rw [prEvent_eq_evalDist_singleton, prEvent_eq_evalDist_singleton]
  exact Measure.le_iff'.mp (evalDist_bind_le_of_le
    (evalDist_le_of_prEvent_eq_le p q (OptionT.support_finite_of_run _ (support_finite _)) hp)
    fun a => evalDist_le_of_prEvent_eq_le _ _
      (OptionT.support_finite_of_run _ (support_finite _)) (hf a)) _

/-- Equal good-output step masses give equal good-output run masses. Only the unrestricted
handler's bad-state monotonicity is required; the other handler may discard mass. -/
theorem probOutput_run_eq_of_good {ι σ : Type} {source : OracleSpec ι}
    (left right : QueryImpl source (StateT σ (OptionT ProbComp))) (good : σ → Prop)
    (hstep : ∀ q s a s', good s' →
      Pr{let z ← (left q).run s}[z = (a, s')] = Pr{let z ← (right q).run s}[z = (a, s')])
    (hmono : ∀ q s, ¬good s → ∀ z ∈ support ((right q).run s), ¬good z.2)
    (oa : OracleComp source α) (s : σ) (z : α × σ) (hz : good z.2) :
    Pr{let y ← (simulateQ left oa).run s}[y = z] =
      Pr{let y ← (simulateQ right oa).run s}[y = z] := by
  let : MeasurableSpace (α × σ) := ⊤
  have h := congrArg (fun μ : Measure (α × σ) => μ {z})
    (evalDist_simulateQ_run_restrict_eq_of_good left right good
      (fun q t => evalDist_restrict_eq_of_prEvent_eq_eq _ _
        (OptionT.support_finite_of_run _ (support_finite _))
        (OptionT.support_finite_of_run _ (support_finite _))
        (fun y : source.Range q × σ => good y.2) fun y hy => hstep q t y.1 y.2 hy)
      hmono oa s)
  simp only [Measure.restrict_apply (measurableSet_singleton z)] at h
  rw [show ({z} : Set (α × σ)) ∩ {y | good y.2} = {z} from
    Set.inter_eq_left.mpr (Set.singleton_subset_iff.mpr hz)] at h
  rwa [prEvent_eq_evalDist_singleton, prEvent_eq_evalDist_singleton]

end OracleComp.Subdistribution
