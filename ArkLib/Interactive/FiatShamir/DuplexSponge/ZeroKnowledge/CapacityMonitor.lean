/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen, Yuxi Zheng, Michele Orrù
-/
module

public import VCVio.OracleComp.QueryTracking.QueryBound
public import VCVio.OracleComp.Constructions.RandomPermutation.Conditioning
public import VCVio.EvalDist.EvalDistEq
public import VCVio.OracleComp.Constructions.SampleableType.Measure
public import VCVio.EvalDist.MeasureTVDist.Bind
public import VCVio.EvalDist.FiniteSupport
public import VCVio.EvalDist.ProbabilityBounds
public import ArkLib.Security.PermutationProgramming.PermutationTrace

/-!
# Honest capacity monitor

The capacity monitor of the honest phase, and its agreement with the conditional permutation
trace on normal answers.
-/

@[expose] public section

/-!
## Honest-phase capacity collisions after an adaptive public prefix

The monitor starts clear after the public prefix. Normal queries use the conditional
permutation; programmed targets are independent uniform states. Repeated normal queries
reuse their recorded answers. Only honest exposures spend the current budget.
-/

namespace Interactive.DuplexSponge.CapacityMonitor

open OracleComp MeasureTheory PermutationConditioning

variable {α : Type}

/-- Repair a sample outside a predicate using an independent sample satisfying it, retaining
information to reverse the repair. -/
private def repairSubtypeEquiv (P : α → Prop) [DecidablePred P] :
    α × Subtype P ≃ Subtype P × α where
  toFun := fun z => if h : P z.1 then (⟨z.1, h⟩, z.2.val) else (z.2, z.1)
  invFun := fun z => if h : P z.2 then (z.1.val, ⟨z.2, h⟩) else (z.2, z.1)
  left_inv := by
    rintro ⟨a, b⟩
    by_cases ha : P a <;> simp [ha, b.property]
  right_inv := by
    rintro ⟨b, a⟩
    by_cases ha : P a <;> simp [ha, b.property]

/-- Keeping a uniform sample when it satisfies `P`, otherwise resampling uniformly on `P`,
has exactly the uniform law on `P`. The repair bijection proves the law without counting. -/
private theorem evalDist_repair_subtype [SampleableType α]
    (P : α → Prop) [DecidablePred P] [SampleableType (Subtype P)] :
    (letI : MeasurableSpace (Subtype P) := ⊤;
      𝒟[($ᵗ α : ProbComp α) >>= fun a =>
        if h : P a then (pure ⟨a, h⟩ : ProbComp (Subtype P)) else $ᵗ (Subtype P)]
        = 𝒟[$ᵗ (Subtype P)]) := by
  let : MeasurableSpace (Subtype P) := ⊤
  calc
    _ = 𝒟[(do
        let a ← $ᵗ α
        let b ← $ᵗ (Subtype P)
        pure (repairSubtypeEquiv P (a, b)).1 : ProbComp (Subtype P))] := by
      refine evalDist_bind_congr _ _ _ fun a => ?_
      by_cases ha : P a
      · simp only [repairSubtypeEquiv, Equiv.coe_fn_mk, dite_eq_left ha]
        exact (OracleComp.evalDist_bind_const ($ᵗ (Subtype P) : ProbComp _)
          (pure ⟨a, ha⟩ : ProbComp (Subtype P))).symm
      · simp [repairSubtypeEquiv, ha]
    _ = _ := by
      refine evalDistEq_iff_evalDist_eq.mp (.of_forall_prEvent_eq fun Q => ?_)
      simp only [prEvent_norm]
      rw [SampleableType.prEvent_uniformSample_pair_of_bijective
        (g := fun a b => repairSubtypeEquiv P (a, b)) (repairSubtypeEquiv P).bijective
        (fun z => Q z.1)]
      exact SampleableType.prEvent_uniformSample_fst Q

/-- Restricting a uniform sample cannot increase an event containing every rejected value.
The repair coupling proves this directly, without subtracting cardinalities. -/
private theorem prEvent_uniformSubtype_le_of_contains_complement [SampleableType α]
    (R : α → Prop) [SampleableType (Subtype R)]
    (T : α → Prop) (hT : ∀ a, ¬ R a → T a) :
    Pr{let y ← $ᵗ (Subtype R)}[T y.val] ≤ Pr{let a ← $ᵗ α}[T a] := by
  classical
  let : MeasurableSpace (Subtype R) := ⊤
  have hrepair := (evalDistEq_iff_evalDist_eq.mpr (evalDist_repair_subtype R)).prEvent_eq
    (fun y : Subtype R => T y.val)
  rw [← hrepair]
  have hbound := prEvent_bind_mono_of_forall_le ($ᵗ α)
    (fun a => if h : R a then (pure ⟨a, h⟩ : ProbComp (Subtype R)) else $ᵗ (Subtype R))
    (fun a => (pure a : ProbComp α)) (fun y => T y.val) T (by
      intro a
      by_cases ha : R a
      · simp [ha]
      · simp [ha, hT a ha])
  simpa only [bind_pure] using hbound

variable {State Rate Capacity : Type} [Fintype State] [DecidableEq State]
  [Finite Rate] [Fintype Capacity] [Nonempty Rate]

omit [Fintype State] [DecidableEq State] in
/-- Every capacity has the same number of rate realizations under a uniform full-state draw. -/
private theorem probEvent_uniform_capacity_eq [SampleableType State]
    (split : State ≃ Rate × Capacity) (exposed : Finset Capacity) :
    Pr{let y ← $ᵗ State}[(split y).2 ∈ exposed] =
      (exposed.card : ENNReal) / Fintype.card Capacity := by
  classical
  let _ := Fintype.ofFinite Rate
  let _ := Fintype.ofEquiv (Rate × Capacity) split.symm
  have he : {s : State // (split s).2 ∈ exposed} ≃ Rate × ↥exposed :=
    { toFun := fun s => ((split s.val).1, ⟨(split s.val).2, s.property⟩)
      invFun := fun z => ⟨split.symm (z.1, z.2.val), by simp⟩
      left_inv := fun s => by apply Subtype.ext; simp
      right_inv := fun z => by simp }
  have hcard : Fintype.card State = Fintype.card Rate * Fintype.card Capacity := by
    simpa using Fintype.card_congr split
  rw [SampleableType.prEvent_uniformSample, ← Fintype.card_subtype,
    Fintype.card_congr he, Fintype.card_prod, Fintype.card_coe, hcard]
  have hR : (Fintype.card Rate : ENNReal) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp only [Nat.cast_mul, ENNReal.mul_div_mul_left _ _ hR (ENNReal.natCast_ne_top _)]

/-- Sum conditional failure probabilities along an adaptive chooser. A counted query
exposes at most one edge; auxiliary queries preserve the exposure count. -/
theorem adaptiveFailure_le {ι σ α : Type} {spec : OracleSpec ι}
    (handler : QueryImpl spec (StateT σ ProbComp)) (counts : ι → Prop) [DecidablePred counts]
    (edges : σ → Nat) (forest : σ → Prop) (card : Nat)
    (hstep : ∀ s, forest s → ∀ q,
      Pr{let z ← (handler q).run s}[¬ forest z.2] ≤
        ((if counts q then 2 * edges s + 1 else 0 : Nat) : ENNReal) / card)
    (hgrowth : ∀ s q z, z ∈ support ((handler q).run s) →
      edges z.2 ≤ edges s + (if counts q then 1 else 0))
    (program : OracleComp spec α) (s : σ) (budget : Nat)
    (hforest : forest s) (hbudget : IsQueryBoundP program counts budget) :
    Pr{let z ← (simulateQ handler program).run s}[¬ forest z.2] ≤
      ((budget * (2 * edges s + budget) : Nat) : ENNReal) / card := by
  induction program using OracleComp.inductionOn generalizing s budget with
  | pure a => simp [hforest]
  | query_bind q f ih =>
    rw [simulateQ_bind, simulateQ_spec_query, StateT.run_bind]
    have hb := (isQueryBoundP_query_bind_iff (p := counts) q f budget).mp hbudget
    by_cases hq : counts q
    · simp only [hq, not_true_eq_false, false_or, ite_true] at hb
      obtain ⟨hpos, htail⟩ := hb
      obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hpos)
      have hh := prEvent_bind_le_prEvent_add_of_support
        ((handler q).run s) (fun z => (simulateQ handler (f z.1)).run z.2)
        (fun z => ¬ forest z.2) (fun z => ¬ forest z.2)
        (ε := ((n * (2 * (edges s + 1) + n) : Nat) : ENNReal) / card) (by
          intro z hz hzgood
          have hg := hgrowth s q z hz
          simp only [hq, ite_true] at hg
          refine (ih z.1 z.2 n (Classical.not_not.mp hzgood) (by simpa using htail z.1)).trans ?_
          apply ENNReal.div_le_div_right
          exact_mod_cast (Nat.mul_le_mul_left n
            (Nat.add_le_add_right (Nat.mul_le_mul_left 2 hg) n)))
      refine hh.trans ((add_le_add (hstep s hforest q) le_rfl).trans_eq ?_)
      simp only [hq, ite_true, div_eq_mul_inv, ← add_mul, ← Nat.cast_add]
      congr 2
      simp only [Nat.succ_eq_add_one]
      ring
    · simp only [hq, not_false_eq_true, true_or, ite_false, true_and] at hb
      have hh := prEvent_bind_le_prEvent_add_of_support
        ((handler q).run s) (fun z => (simulateQ handler (f z.1)).run z.2)
        (fun z => ¬ forest z.2) (fun z => ¬ forest z.2)
        (ε := ((budget * (2 * edges s + budget) : Nat) : ENNReal) / card) (by
          intro z hz hzgood
          have hg := hgrowth s q z hz
          simp only [hq, ite_false, Nat.add_zero] at hg
          refine (ih z.1 z.2 budget (Classical.not_not.mp hzgood) (hb z.1)).trans ?_
          apply ENNReal.div_le_div_right
          exact_mod_cast (Nat.mul_le_mul_left budget
            (Nat.add_le_add_right (Nat.mul_le_mul_left 2 hg) budget)))
      have hzero : Pr{let z ← (handler q).run s}[¬ forest z.2] = 0 :=
        nonpos_iff_eq_zero.mp (by simpa [hq] using hstep s hforest q)
      simpa only [hzero, zero_add] using hh

/-- The original permutation observations and the programmer's independent target edges.
Compatibility is required only of the original observations. -/
structure History (S : Type) where
  original : List (S × S)
  compatible : Nonempty (Extensions original)
  programmed : List (S × S)

/-- All exposed endpoints, including programmed targets. -/
def History.edges {S : Type} (h : History S) := h.original ++ h.programmed

/-- One passive honest exposure. A normal call queries the original permutation; a program
draws an independent target. The input is known before either draw. -/
inductive Kind where
  | normal
  | program
  deriving DecidableEq

/-- Capacities forbidden to a new answer: either endpoint of any prior edge, or the current
query input. -/
def forbidden {S C : Type} [DecidableEq C] (capacity : S → C)
    (trace : List (S × S)) (input : S) : Finset C :=
  insert (capacity input)
    ((trace.map (capacity ∘ Prod.fst) ++ trace.map (capacity ∘ Prod.snd)).toFinset)

private theorem forbidden_card_le {S C : Type} [DecidableEq C] (capacity : S → C)
    (trace : List (S × S)) (input : S) :
    (forbidden capacity trace input).card ≤ 2 * trace.length + 1 := by
  refine (Finset.card_insert_le ..).trans (Nat.add_le_add_right ?_ 1)
  exact (List.toFinset_card_le _).trans_eq (by simp [two_mul])

variable {S R C : Type} [Fintype S] [DecidableEq S] [SampleableType S]

/-- Answer one honest call and retain every exposed edge for counting subsequent capacities. A proof
device, noncomputable through `uniformExtensions` and classical decidability. -/
noncomputable def step (h : History S) (kind : Kind) (input : S) : ProbComp (S × History S) :=
  match kind with
  | .normal => (fun p : Extensions h.original =>
      (p.val input, ⟨(input, p.val input) :: h.original, ⟨⟨p.val, by
        intro e he
        rcases List.mem_cons.mp he with rfl | he
        · rfl
        · exact p.property e he⟩⟩, h.programmed⟩)) <$> uniformExtensions h.original h.compatible
  | .program => (fun y => (y, { h with programmed := (input, y) :: h.programmed })) <$> ($ᵗ S)

/-- Replayed original edges incur no cost. Every programmed target, and every new original
answer, is tested against the exposed capacities. -/
def Hit [DecidableEq C] (capacity : S → C) (h : History S) (kind : Kind) (input y : S) : Prop :=
  (kind = .program ∨ (input, y) ∉ h.original) ∧ capacity y ∈ forbidden capacity h.edges input

private theorem prEvent_step_hit_le [Finite R] [Nonempty R] [Fintype C] [DecidableEq C]
    (split : S ≃ R × C) (h : History S) (kind : Kind) (input : S) :
    Pr{let z ← step h kind input}[Hit (fun s => (split s).2) h kind input z.1] ≤
      ((2 * h.edges.length + 1 : Nat) : ENNReal) / Fintype.card C := by
  classical
  let cap := fun s => (split s).2
  let seen := forbidden cap h.edges input
  have cardBound : (seen.card : ENNReal) / Fintype.card C ≤ _ :=
    ENNReal.div_le_div_right (Nat.cast_le.mpr (forbidden_card_le cap h.edges input)) _
  cases kind with
  | program =>
    rw [step, prEvent_map]
    exact (prEvent_mono _ _ _ (fun _ hh => hh.2)).trans
      ((probEvent_uniform_capacity_eq split seen).le.trans cardBound)
  | normal =>
    rw [step, prEvent_map]
    by_cases fresh : ∀ e ∈ h.original, input ≠ e.1
    · let x : UnusedInputs h.original := ⟨input, fresh⟩
      let _ := unusedOutputs_nonempty h.original x h.compatible
      let _ := SampleableType.ofFintype (UnusedOutputs h.original)
      let : MeasurableSpace (UnusedOutputs h.original) := ⊤
      have he := (evalDistEq_iff_evalDist_eq.mpr
        (map_answer_uniformExtensions h.original x h.compatible)).prEvent_eq
        (fun y => cap y.val ∈ seen)
      rw [prEvent_map] at he
      refine (prEvent_mono _ _ _ (fun _ hh => hh.2)).trans (he.le.trans ?_)
      refine (prEvent_uniformSubtype_le_of_contains_complement
        (fun y => ∀ e ∈ h.original, y ≠ e.2) (fun y => cap y ∈ seen) ?_).trans
          ((probEvent_uniform_capacity_eq split seen).le.trans cardBound)
      intro y hy
      push Not at hy
      obtain ⟨e, he, rfl⟩ := hy
      apply Finset.mem_insert_of_mem
      simp only [List.mem_toFinset, List.mem_append, List.mem_map, Function.comp_apply]
      exact .inr ⟨e, List.mem_append_left _ he, rfl⟩
    · push Not at fresh
      obtain ⟨e, he, rfl⟩ := fresh
      apply (prEvent_eq_zero_of_forall_mem_support _ _ ?_).trans_le zero_le
      rintro p _ ⟨hh, _⟩
      have hval := p.property e he
      exact hh.elim (by decide) (fun hm => hm (by simpa [hval] using he))

/-- The first summand carries auxiliary queries. Each query in the second summand consumes
one of the fixed honest permutation or programming calls. -/
abbrev HonestSpec {ι : Type} (aux : OracleSpec ι) (S : Type) :=
  aux + OracleSpec.ofFn (fun _ : Kind × S => S)

/-- Preserve auxiliary effects while checking fresh answers on honest calls. A proof device,
noncomputable through `step`. -/
noncomputable def monitor {ι σ : Type} {aux : OracleSpec ι} [DecidableEq C]
    (auxImpl : QueryImpl aux (StateT σ ProbComp)) (cap : S → C) :
    QueryImpl (HonestSpec aux S) (StateT (σ × History S × Bool) ProbComp) := by
  classical
  exact ⟨fun q => match q with
    | .inl a => StateT.mk fun (s, h, hit) =>
        (fun z => (z.1, z.2, h, hit)) <$> (auxImpl a).run s
    | .inr (kind, x) => StateT.mk fun (s, h, hit) =>
        (fun z => (z.1, s, z.2, hit || decide (Hit cap h kind x z.1))) <$> step h kind x⟩

/-- Run the honest hybrid with its original-permutation observations and programmed targets. A proof
device, noncomputable through `step`. -/
noncomputable def handler {ι σ : Type} {aux : OracleSpec ι}
    (auxImpl : QueryImpl aux (StateT σ ProbComp)) :
    QueryImpl (HonestSpec aux S) (StateT (σ × History S) ProbComp) where
  toFun
  | .inl a => StateT.mk fun (s, h) => (fun z => (z.1, z.2, h)) <$> (auxImpl a).run s
  | .inr (kind, x) => StateT.mk fun (s, h) => (fun z => (z.1, s, z.2)) <$> step h kind x

/-- Erasing the passive flag gives exactly the honest mixed execution, with its complete
result, auxiliary state, and updated history. -/
theorem monitor_forget {ι σ α : Type} {aux : OracleSpec ι} [DecidableEq C]
    (auxImpl : QueryImpl aux (StateT σ ProbComp)) (cap : S → C)
    (program : OracleComp (HonestSpec aux S) α) (s : σ) (h : History S) (flag : Bool) :
    (fun z => (z.1, z.2.1, z.2.2.1)) <$> (simulateQ (monitor auxImpl cap) program).run
      (s, h, flag) = (simulateQ (handler auxImpl) program).run (s, h) := by
  induction program using OracleComp.inductionOn generalizing s h flag with
  | pure a => simp
  | query_bind q f ih =>
    rw [simulateQ_bind, simulateQ_bind, simulateQ_spec_query, simulateQ_spec_query,
      StateT.run_bind, StateT.run_bind, map_bind]
    rcases q with q | ⟨kind, x⟩ <;>
      simp only [monitor, handler, StateT.run_mk, bind_map_left] <;>
      exact bind_congr fun z => ih _ _ _ _

/-- Starting a clean monitor *after* a prefix with at most `Q` exposed edges, the next
`H` honest calls hit a forbidden capacity with probability at most `H(2Q + H)/|C|`.
The prefix may contain repeated edges, shared capacities, self-loops, or cycles. -/
theorem honestPhase_hit_le {ι σ α : Type} {aux : OracleSpec ι}
    [Finite R] [Nonempty R] [Fintype C] [DecidableEq C] (split : S ≃ R × C)
    (auxImpl : QueryImpl aux (StateT σ ProbComp))
    (program : OracleComp (HonestSpec aux S) α) (s : σ) (h : History S) (Q H : Nat)
    (hprefix : h.edges.length ≤ Q) (hHonest : program.IsQueryBoundP (fun q => q.isRight = true) H) :
    Pr{let z ← ((simulateQ (monitor auxImpl (fun x => (split x).2)) program).run
        (s, h, false))}[z.2.2.2 = true] ≤
      ((H * (2 * Q + H) : Nat) : ENNReal) / Fintype.card C := by
  classical
  let cap := fun x => (split x).2
  let length := fun state : σ × History S × Bool => state.2.1.edges.length
  let clear := fun state : σ × History S × Bool => state.2.2 ≠ true
  have bound := adaptiveFailure_le (monitor auxImpl cap) (fun q => q.isRight = true)
    length clear (Fintype.card C) (by
      rintro ⟨s, h, hit⟩ hclear q
      have he : hit = false := by simpa [clear] using hclear
      subst hit
      rcases q with a | ⟨kind, x⟩
      · simp [monitor, clear]
      · simpa [monitor, clear, length] using prEvent_step_hit_le split h kind x)
    (by
      rintro ⟨s, h, hit⟩ q z hz
      rcases q with a | ⟨kind, x⟩
      · obtain ⟨v, _, rfl⟩ := (by simpa only [monitor, StateT.run_mk, support_map,
          Set.mem_image] using hz)
        simp [length]
      · obtain ⟨v, hv, rfl⟩ := (by simpa only [monitor, StateT.run_mk, support_map,
          Set.mem_image] using hz)
        cases kind <;> obtain ⟨r, _, rfl⟩ := (by simpa only [step, support_map,
          Set.mem_image] using hv) <;> simp [length, History.edges] <;> omega)
    program (s, h, false) H (by simp [clear]) hHonest
  refine (by simpa [clear, length, cap] using bound :
    Pr{let z ← ((simulateQ (monitor auxImpl (fun x => (split x).2)) program).run
      (s, h, false))}[z.2.2.2 = true] ≤
      ((H * (2 * h.edges.length + H) : Nat) : ENNReal) / Fintype.card C).trans ?_
  apply ENNReal.div_le_div_right
  exact_mod_cast (Nat.mul_le_mul_left H (Nat.add_le_add_right (Nat.mul_le_mul_left 2 hprefix) H))

end Interactive.DuplexSponge.CapacityMonitor

/-!
## Conditional permutation trace and honest capacity monitor

The exact eager/lazy permutation trace and the sharp honest-only capacity monitor
use the same conditional normal-answer law.
-/

namespace Interactive.DuplexSponge.CapacityMonitor

open OracleComp PermutationConditioning

variable {S : Type} [Fintype S] [DecidableEq S] [SampleableType S]

/-- Add the separate programmer-target history to a conditional permutation trace. -/
def toHistory (trace : RandomPermutation.Trace S) (programmed : List (S × S)) :
    CapacityMonitor.History S :=
  ⟨trace.edges, trace.compatible, programmed⟩

/-- A normal honest exposure uses exactly the eager/lazy trace's conditional answer law. -/
theorem lazy_normal_eq_step (h : CapacityMonitor.History S) (input : S) :
    (fun z => (z.1, toHistory z.2 h.programmed)) <$>
      (PermutationTrace.lazyImpl (.inl input)).run
        ⟨h.original, h.compatible⟩ =
      CapacityMonitor.step h .normal input := by
  simp only [PermutationTrace.lazyImpl, StateT.run_mk,
    PermutationTrace.sampleExtensions, CapacityMonitor.step, toHistory,
    Functor.map_map]
  rfl

end Interactive.DuplexSponge.CapacityMonitor
