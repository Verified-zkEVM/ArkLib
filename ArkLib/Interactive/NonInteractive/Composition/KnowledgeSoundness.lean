/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Onyeka Obi
-/
module

public import ArkLib.Interactive.NonInteractive.Composition.KnowledgeHelpers
import VCVio.OracleComp.SimSemantics.StateT.RestrictedProjection

/-!
# Sequential knowledge soundness of non-interactive reductions

The composed verifier `Verifier.seq V₁ V₂` checks the first proof with `V₁` and feeds the accepted
intermediate statement to `V₂`. Suppose `V₁` has knowledge soundness error `ε₁` at query budget
`Q + B + C + K`, and `V₂` has proof knowledge soundness error `ε₂` at query budget `Q + B`. Then
the sequential straight-line extractor `Verifier.seqExtractor` achieves proof knowledge soundness
error `ε₁ + ε₂` at query budget `Q`.

## Main statements

* `Verifier.knowledgeSoundness_seq`: sequential composition of proof knowledge soundness. It
  assumes replaying `V₁` after `V₂` preserves the verdict and query-log length, `D₁` admits a
  prover output for each middle witness, and `E₂` makes no ambient queries and spends at most `K`
  counted queries.
-/

@[expose] public section

namespace Interactive.NARG

open PFunctor FreeM OracleSpec OracleComp MeasureTheory
open scoped ENNReal

variable {ι StmtIn M P₁ P₂ WitIn WitMid : Type} {ambient : OracleSpec ι}

variable (V₁ : Verifier ambient StmtIn P₁ M)
  (V₂ : Verifier ambient M P₂ Unit)
  (inputRelation : Set (StmtIn × WitIn)) (middleRelation : Set (M × WitMid))

/-- Stage form of `pr_stage_le` for a run from a given state. -/
private theorem pr_run_stage_le {α : Type} (world : StatefulOracle unifSpec ambient)
    (st : world.withImports.State) (p : OracleComp (unifSpec + ambient) α)
    (f g : α → OracleComp (unifSpec + ambient) Prop)
    (h : ∀ x st', (x, st') ∈ support (world.withImports.impl.runState st p) →
      Pr{let b ← world.withImports.impl.run st' (f x)}[b] ≤
        Pr{let b ← world.withImports.impl.run st' (g x)}[b]) :
    Pr{let b ← world.withImports.impl.run st (p >>= f)}[b] ≤
      Pr{let b ← world.withImports.impl.run st (p >>= g)}[b] := by
  have hb : ∀ k : α → OracleComp (unifSpec + ambient) Prop,
      world.withImports.impl.run st (p >>= k) =
        world.withImports.impl.runState st p >>= fun z ↦
          world.withImports.impl.run z.2 (k z.1) := fun k ↦ by
    simp only [QueryImpl.Stateful.runState, QueryImpl.Stateful.run, simulateQ_bind,
      StateT.run'_eq, StateT.run_bind, _root_.map_bind]
  rw [hb f, hb g]
  simpa only [LawfulFunctor.id_map] using prEvent_bind_mono_of_forall_le_of_support
    (world.withImports.impl.runState st p) _ _ id id fun z hz ↦ by
      simpa only [LawfulFunctor.id_map] using h z.1 z.2 hz

/-- A run of `pure False` has probability zero. -/
private theorem pr_run_pure_false (world : StatefulOracle unifSpec ambient)
    (st : world.withImports.State) :
    Pr{let b ← world.withImports.impl.run st (pure False :
      OracleComp (unifSpec + ambient) Prop)}[b] = 0 := by
  simp [QueryImpl.Stateful.run_pure]

/-- A run of `pure P` is monotone in the proposition `P`. -/
private theorem pr_run_pure_mono (world : StatefulOracle unifSpec ambient)
    (st : world.withImports.State) {P R : Prop} (h : P → R) :
    Pr{let b ← world.withImports.impl.run st (pure P :
      OracleComp (unifSpec + ambient) Prop)}[b] ≤
    Pr{let b ← world.withImports.impl.run st (pure R :
      OracleComp (unifSpec + ambient) Prop)}[b] := by
  by_cases hP : P
  · exact le_of_eq (by rw [eq_true hP, eq_true (h hP)])
  · rw [eq_false hP, pr_run_pure_false]
    simp

/-- The instrumented extractor after the replay of `V₁`: the run of `E₂`, then the run of `E₁`.
`m` and `l` are the verdict and the log of the replay. -/
private def seqTailI
    {ProverOut₁ WitOut₁ : Transcript (Protocol.narg P₁) → Type}
    (D₁ : StmtIn → Extractor.OutputDecoder (roles := plainRoles) (ProverOut := ProverOut₁)
      (WitOut := WitOut₁) M WitMid)
    (E₁ : Extractor.StraightLine ambient (Protocol.narg P₁) StmtIn WitIn WitOut₁)
    (E₂ : Extractor.StraightLine ambient (Protocol.narg P₂) M WitMid (fun _tr ↦ Unit))
    (stmt : StmtIn) (p₁ : P₁) (p₂ : P₂) (pl vl : QueryLog ambient) (m : M)
    (l : QueryLog ambient) : OracleComp (unifSpec + ambient)
      (Option (M × Option (WitMid × Option WitIn))) :=
  (E₂ m ⟨p₂, ()⟩ () (pl ++ vl.take l.length) (vl.drop l.length)).run >>= fun w ↦
    (w.elim (pure none) fun w₂ ↦ (fun x ↦ some (w₂, x)) <$>
      (E₁ stmt ⟨p₁, ()⟩ ((D₁ stmt).convert ⟨p₁, ()⟩ m w₂) (pl ++ vl) l).run) >>=
    fun (x : Option (WitMid × Option WitIn)) ↦ pure (some (m, x))

/-- Unfold the run of `Verifier.seqExtractorI` into the logged replay of `V₁` followed by
`seqTailI`. -/
private theorem seqExtractorI_run
    {ProverOut₁ WitOut₁ : Transcript (Protocol.narg P₁) → Type}
    (D₁ : StmtIn → Extractor.OutputDecoder (roles := plainRoles) (ProverOut := ProverOut₁)
      (WitOut := WitOut₁) M WitMid)
    (E₁ : Extractor.StraightLine ambient (Protocol.narg P₁) StmtIn WitIn WitOut₁)
    (E₂ : Extractor.StraightLine ambient (Protocol.narg P₂) M WitMid (fun _tr ↦ Unit))
    (stmt : StmtIn) (pf : P₁ × P₂) (pl vl : QueryLog ambient) :
    (Verifier.seqExtractorI V₁ D₁ E₁ E₂ stmt ⟨pf, ()⟩ () pl vl).run =
      (simulateQ (QueryImpl.ofLift ambient (OracleComp (unifSpec + ambient))).withLogging
        (V₁.verify stmt ⟨pf.1, ()⟩).run).run >>=
      fun r ↦ r.1.elim (pure none) fun m ↦
        seqTailI D₁ E₁ E₂ stmt pf.1 pf.2 pl vl m r.2 := by
  simp only [Verifier.seqExtractorI, seqTailI, optionT_run_lift_bind, optionT_run_mk_bind,
    OptionT.run_pure]

/-- Stage bound against a computation `q` that makes no ambient queries. Since `q` does not
depend on the world state, a bound after each result of `p` lifts to `p >>= f`. -/
private theorem pr_run_bind_le_of_ni {α β : Type} (world : StatefulOracle unifSpec ambient)
    (st : world.withImports.State) (p : OracleComp (unifSpec + ambient) α)
    (f : α → OracleComp (unifSpec + ambient) Prop) (q : OracleComp (unifSpec + ambient) β)
    (k : β → Prop) (hq : IsQueryBoundP q (fun i ↦ i.isRight) 0)
    (h : ∀ x st', (x, st') ∈ support (world.withImports.impl.runState st p) →
      Pr{let b ← world.withImports.impl.run st' (f x)}[b] ≤
        Pr{let b ← world.withImports.impl.run st' (k <$> q)}[b]) :
    Pr{let b ← world.withImports.impl.run st (p >>= f)}[b] ≤
      Pr{let b ← world.withImports.impl.run st (k <$> q)}[b] := by
  have hb : ∀ g : α → OracleComp (unifSpec + ambient) Prop,
      world.withImports.impl.run st (p >>= g) =
        world.withImports.impl.runState st p >>= fun z ↦
          world.withImports.impl.run z.2 (g z.1) := fun g ↦ by
    simp only [QueryImpl.Stateful.runState, QueryImpl.Stateful.run, simulateQ_bind,
      StateT.run'_eq, StateT.run_bind, _root_.map_bind]
  have hqs : q.AllQueriesSatisfy (fun t ↦ ¬ t.isRight = true) :=
    (isQueryBoundP_zero_iff q _).1 ((isQueryBoundP_congr_pred fun t ↦ not_not.symm).1 hq)
  have hproj : ∀ s₀ : world.withImports.State,
      (Prod.map id (fun _s₁ : world.withImports.State ↦ ()) <$>
        (simulateQ world.withImports.impl q).run s₀) =ᵈ
      (simulateQ (⟨fun t ↦ StateT.mk fun _u : Unit ↦
          Prod.map id (fun _s₁ : world.withImports.State ↦ ()) <$>
            (world.withImports.impl t).run st⟩ :
        QueryImpl (unifSpec + ambient) (StateT Unit ProbComp)) q).run () := fun s₀ ↦ by
    refine OracleComp.AllQueriesSatisfy.evalDist_map_run hqs world.withImports.impl _
      (fun _s₁ ↦ ()) (fun _s₁ ↦ True) (fun _t _ht _s₁ _hs _z _hz ↦ trivial) ?_ s₀ trivial
    intro t ht s₁ _hs
    rcases t with i | j
    · have he : ∀ s₂ : world.withImports.State,
          Prod.map id (fun _s₃ : world.withImports.State ↦ ()) <$>
            ((unifSpec.passthrough + world.impl) (Sum.inl i)).run s₂ =
          Prod.map id (fun _s₃ : world.withImports.State ↦ ()) <$>
            ((unifSpec.passthrough + world.impl) (Sum.inl i)).run st := fun s₂ ↦ by
        simp [QueryImpl.passthrough_add, QueryImpl.add_apply_inl, QueryImpl.liftTarget_apply]
      exact EvalDistEq.of_forall_prEvent_eq fun e ↦
        congrArg (fun y ↦ prEvent (e <$> y)) (he s₁)
    · exact absurd rfl ht
  have hrun : ∀ s₀ : world.withImports.State,
      world.withImports.impl.run s₀ (k <$> q) =
        (fun z : β × Unit ↦ k z.1) <$>
          (Prod.map id (fun _s₁ : world.withImports.State ↦ ()) <$>
            (simulateQ world.withImports.impl q).run s₀) := fun s₀ ↦ by
    simp only [QueryImpl.Stateful.run, simulateQ_map, StateT.run'_eq, StateT.run_map,
      Functor.map_map, Prod.map_fst, id_eq]
  have hpr : ∀ s₀ : world.withImports.State,
      Pr{let b ← world.withImports.impl.run s₀ (k <$> q)}[b] =
        Pr{let b ← world.withImports.impl.run st (k <$> q)}[b] := fun s₀ ↦ by
    rw [hrun s₀, hrun st]
    simpa only [LawfulFunctor.id_map] using
      (((hproj s₀).trans (hproj st).symm).map (fun z : β × Unit ↦ k z.1)).prEvent_eq id
  rw [hb f]
  simpa only [LawfulFunctor.id_map] using prEvent_bind_le_of_forall_le_of_support
    (world.withImports.impl.runState st p) _ id fun z hz ↦ by
      have hz' := h z.1 z.2 hz
      rw [hpr z.2] at hz'
      simpa only [LawfulFunctor.id_map] using hz'

/-- A computation `q` with no ambient queries does not read or modify the world state. Its run
from `s₀` has the same distribution as its run from `st` with final state `s₀`. -/
private theorem runState_eqd_of_ni {β : Type} (world : StatefulOracle unifSpec ambient)
    (st s₀ : world.withImports.State) (q : OracleComp (unifSpec + ambient) β)
    (hq : IsQueryBoundP q (fun i ↦ i.isRight) 0) :
    (simulateQ world.withImports.impl q).run s₀ =ᵈ
      (Prod.map id (fun _s₁ : world.withImports.State ↦ s₀) <$>
        (simulateQ world.withImports.impl q).run st) := by
  have hqs : q.AllQueriesSatisfy (fun t ↦ ¬ t.isRight = true) :=
    (isQueryBoundP_zero_iff q _).1 ((isQueryBoundP_congr_pred fun t ↦ not_not.symm).1 hq)
  have hA : (Prod.map id id <$> (simulateQ world.withImports.impl q).run s₀) =ᵈ
      (simulateQ (⟨fun t ↦ StateT.mk fun s₁ : world.withImports.State ↦
          Prod.map id (fun _s₃ : world.withImports.State ↦ s₁) <$>
            (world.withImports.impl t).run st⟩ :
        QueryImpl (unifSpec + ambient) (StateT world.withImports.State ProbComp)) q).run s₀ := by
    refine OracleComp.AllQueriesSatisfy.evalDist_map_run hqs world.withImports.impl _
      id (fun _s₁ ↦ True) (fun _t _ht _s₁ _hs _z _hz ↦ trivial) ?_ s₀ trivial
    intro t ht s₁ _hs
    rcases t with i | j
    · have he : ∀ s₂ : world.withImports.State,
          Prod.map id id <$> ((unifSpec.passthrough + world.impl) (Sum.inl i)).run s₂ =
          Prod.map id (fun _s₃ : world.withImports.State ↦ s₂) <$>
            ((unifSpec.passthrough + world.impl) (Sum.inl i)).run st := fun s₂ ↦ by
        simp [QueryImpl.passthrough_add, QueryImpl.add_apply_inl, QueryImpl.liftTarget_apply]
      exact EvalDistEq.of_forall_prEvent_eq fun e ↦
        congrArg (fun y ↦ prEvent (e <$> y)) (he s₁)
    · exact absurd rfl ht
  have hB : (Prod.map id (fun _s₁ : world.withImports.State ↦ s₀) <$>
        (simulateQ world.withImports.impl q).run st) =ᵈ
      (simulateQ (⟨fun t ↦ StateT.mk fun s₁ : world.withImports.State ↦
          Prod.map id (fun _s₃ : world.withImports.State ↦ s₁) <$>
            (world.withImports.impl t).run st⟩ :
        QueryImpl (unifSpec + ambient) (StateT world.withImports.State ProbComp)) q).run s₀ := by
    refine OracleComp.AllQueriesSatisfy.evalDist_map_run hqs world.withImports.impl _
      (fun _s₁ ↦ s₀) (fun _s₁ ↦ True) (fun _t _ht _s₁ _hs _z _hz ↦ trivial) ?_ st trivial
    intro t ht s₁ _hs
    rcases t with i | j
    · have he : ∀ s₂ : world.withImports.State,
          Prod.map id (fun _s₃ : world.withImports.State ↦ s₀) <$>
            ((unifSpec.passthrough + world.impl) (Sum.inl i)).run s₂ =
          Prod.map id (fun _s₃ : world.withImports.State ↦ s₀) <$>
            ((unifSpec.passthrough + world.impl) (Sum.inl i)).run st := fun s₂ ↦ by
        simp [QueryImpl.passthrough_add, QueryImpl.add_apply_inl, QueryImpl.liftTarget_apply]
      exact EvalDistEq.of_forall_prEvent_eq fun e ↦
        congrArg (fun y ↦ prEvent (e <$> y)) (he s₁)
    · exact absurd rfl ht
  simpa only [Prod.map_id, LawfulFunctor.id_map] using hA.trans hB.symm

/-- Two computations with the same output distribution preserve equality of distributions under
a common continuation. -/
private theorem eqd_bind_congr_left {α β : Type} {mx my : ProbComp α} (h : mx =ᵈ my)
    (g : α → ProbComp β) : (mx >>= g) =ᵈ (my >>= g) := h.bind_left g

/-- A computation `q` with no ambient queries commutes past a preceding computation `p`. -/
private theorem pr_run_bind_swap_of_ni {α β : Type} (world : StatefulOracle unifSpec ambient)
    (st : world.withImports.State) (p : OracleComp (unifSpec + ambient) α)
    (q : OracleComp (unifSpec + ambient) β)
    (f : α → β → OracleComp (unifSpec + ambient) Prop)
    (hq : IsQueryBoundP q (fun i ↦ i.isRight) 0) :
    Pr{let b ← world.withImports.impl.run st (p >>= fun a ↦ q >>= fun c ↦ f a c)}[b] =
      Pr{let b ← world.withImports.impl.run st (q >>= fun c ↦ p >>= fun a ↦ f a c)}[b] := by
  have hb : ∀ (γ : Type) (s : world.withImports.State)
      (r : OracleComp (unifSpec + ambient) γ) (g : γ → OracleComp (unifSpec + ambient) Prop),
      world.withImports.impl.run s (r >>= g) =
        (simulateQ world.withImports.impl r).run s >>= fun z ↦
          world.withImports.impl.run z.2 (g z.1) := fun _γ s r g ↦ by
    simp only [QueryImpl.Stateful.run, simulateQ_bind, StateT.run'_eq, StateT.run_bind,
      _root_.map_bind]
  have hL : world.withImports.impl.run st (p >>= fun a ↦ q >>= fun c ↦ f a c) =ᵈ
      ((simulateQ world.withImports.impl p).run st >>= fun z ↦
        (simulateQ world.withImports.impl q).run st >>= fun y ↦
          world.withImports.impl.run z.2 (f z.1 y.1)) := by
    rw [hb α st p]
    refine OracleComp.EvalDistEq.bind_congr_of_support _ fun z _hz ↦ ?_
    rw [hb β z.2 q]
    simpa only [_root_.bind_map_left, Prod.map_fst, Prod.map_snd, id_eq] using
      eqd_bind_congr_left (runState_eqd_of_ni world st z.2 q hq)
        (fun y ↦ world.withImports.impl.run y.2 (f z.1 y.1))
  have hR : world.withImports.impl.run st (q >>= fun c ↦ p >>= fun a ↦ f a c) =ᵈ
      ((simulateQ world.withImports.impl q).run st >>= fun y ↦
        (simulateQ world.withImports.impl p).run st >>= fun z ↦
          world.withImports.impl.run z.2 (f z.1 y.1)) := by
    rw [hb β st q]
    simpa only [_root_.bind_map_left, Prod.map_fst, Prod.map_snd, id_eq, hb α st p] using
      eqd_bind_congr_left (runState_eqd_of_ni world st st q hq)
        (fun y ↦ world.withImports.impl.run y.2 (p >>= fun a ↦ f a y.1))
  have hS := OracleComp.EvalDistEq.bind_bind_swap
    ((simulateQ world.withImports.impl p).run st) ((simulateQ world.withImports.impl q).run st)
    (fun z y ↦ world.withImports.impl.run z.2 (f z.1 y.1))
  simpa only [LawfulFunctor.id_map] using ((hL.trans hS).trans hR.symm).prEvent_eq id

/-- Logging queries of `E₂` preserves the zero ambient-query bound. -/
private theorem e2_withQueryLog_ni
    (E₂ : Extractor.StraightLine ambient (Protocol.narg P₂) M WitMid (fun _tr ↦ Unit))
    (hni : ∀ m tr out pl vl, IsQueryBoundP (E₂ m tr out pl vl).run (fun i ↦ i.isRight) 0) :
    ∀ m tr out pl vl,
      IsQueryBoundP (E₂ m tr out pl vl).run.withQueryLog (fun i ↦ i.isRight) 0 :=
  fun m tr out pl vl ↦ (isQueryBoundP_withQueryLog_iff _ _ _).mpr (hni m tr out pl vl)

/-- Pointwise comparison for `event₂` after the replay of `V₁`, given the replay log length
`hl`. -/
private theorem l2_after_replay_le
    (world : StatefulOracle unifSpec ambient)
    {ProverOut₁ WitOut₁ : Transcript (Protocol.narg P₁) → Type}
    (D₁ : StmtIn → Extractor.OutputDecoder (roles := plainRoles) (ProverOut := ProverOut₁)
      (WitOut := WitOut₁) M WitMid)
    (E₁ : Extractor.StraightLine ambient (Protocol.narg P₁) StmtIn WitIn WitOut₁)
    (E₂ : Extractor.StraightLine ambient (Protocol.narg P₂) M WitMid (fun _tr ↦ Unit))
    (stmt : StmtIn) (p₁ : P₁) (p₂ : P₂) (m : M) (u : Unit) (pl vl₁ vl₂ l : QueryLog ambient)
    (hl : l.length = vl₁.length) (st : world.withImports.State) :
    Pr{let b ← world.withImports.impl.run st ((fun o ↦
        event₂ middleRelation (O := Unit) (stmt, (), o)) <$>
        seqTailI D₁ E₁ E₂ stmt p₁ p₂ pl (vl₁ ++ vl₂) m l)}[b] ≤
      Pr{let b ← world.withImports.impl.run st ((fun w ↦
          ksBad middleRelation Verifier.proofOutput (proofDecoder P₂)
            (m, ⟨⟨p₂, ()⟩, (), some u⟩, w)) <$>
          (E₂ m ⟨p₂, ()⟩ () (pl ++ vl₁) vl₂).run)}[b] := by
  have hb : ∀ (α : Type) (s₀ : world.withImports.State)
      (q : OracleComp (unifSpec + ambient) α) (g : α → OracleComp (unifSpec + ambient) Prop),
      world.withImports.impl.run s₀ (q >>= g) =
        world.withImports.impl.runState s₀ q >>= fun z ↦
          world.withImports.impl.run z.2 (g z.1) := fun _α s₀ q g ↦ by
    simp only [QueryImpl.Stateful.runState, QueryImpl.Stateful.run, simulateQ_bind,
      StateT.run'_eq, StateT.run_bind, _root_.map_bind]
  have hpure : ∀ (c : Prop) (s₀ s₁ : world.withImports.State),
      Pr{let b ← world.withImports.impl.run s₀ (pure c :
        OracleComp (unifSpec + ambient) Prop)}[b] =
      Pr{let b ← world.withImports.impl.run s₁ (pure c :
        OracleComp (unifSpec + ambient) Prop)}[b] := fun _c _s₀ _s₁ ↦ by
    simp only [QueryImpl.Stateful.run_pure]
  have hmono : ∀ (c d : Prop) (s₀ s₁ : world.withImports.State), (c → d) →
      Pr{let b ← world.withImports.impl.run s₀ (pure c :
        OracleComp (unifSpec + ambient) Prop)}[b] ≤
      Pr{let b ← world.withImports.impl.run s₁ (pure d :
        OracleComp (unifSpec + ambient) Prop)}[b] := fun c d s₀ s₁ hcd ↦ by
    by_cases hc : c
    · obtain rfl : c = True := eq_true hc
      obtain rfl : d = True := eq_true (hcd trivial)
      exact (hpure True s₀ s₁).le
    · obtain rfl : c = False := eq_false hc
      exact (pr_run_pure_false world s₀).le.trans zero_le
  have hconst : ∀ (α : Type) (s₀ : world.withImports.State)
      (q : OracleComp (unifSpec + ambient) α) (ev : α → Prop) (d : Prop), (∀ a, ev a → d) →
      Pr{let b ← world.withImports.impl.run s₀ (q >>= fun a ↦ pure (ev a))}[b] ≤
        Pr{let b ← world.withImports.impl.run s₀ (pure d :
          OracleComp (unifSpec + ambient) Prop)}[b] := fun α s₀ q ev d himp ↦ by
    rw [hb α s₀ q fun a ↦ pure (ev a)]
    simpa only [LawfulFunctor.id_map] using prEvent_bind_le_of_forall_le_of_support
      (world.withImports.impl.runState s₀ q) _ id fun z _hz ↦ by
        simpa only [LawfulFunctor.id_map] using hmono (ev z.1) d z.2 s₀ (himp z.1)
  have htake : (vl₁ ++ vl₂).take l.length = vl₁ := List.take_left' hl.symm
  have hdrop : (vl₁ ++ vl₂).drop l.length = vl₂ := List.drop_left' hl.symm
  rw [seqTailI, htake, hdrop, _root_.map_bind, ← LawfulMonad.bind_pure_comp
    (fun w ↦ ksBad middleRelation Verifier.proofOutput (proofDecoder P₂)
      (m, ⟨⟨p₂, ()⟩, (), some u⟩, w))
    (E₂ m ⟨p₂, ()⟩ () (pl ++ vl₁) vl₂).run]
  refine pr_run_stage_le world st _ _ _ fun w st' _hw ↦ ?_
  cases w with
  | none =>
    simp only [Option.elim_none, LawfulMonad.pure_bind, LawfulApplicative.map_pure]
    refine hmono _ _ st' st' ?_
    intro _he
    refine And.intro ?_ ?_
    · exact Exists.intro u (Exists.intro rfl (Exists.intro () (And.intro rfl trivial)))
    · intro wit hwit
      exact (Option.not_mem_none wit hwit).elim
  | some w₂ =>
    simp only [Option.elim_some, _root_.bind_map_left, _root_.map_bind,
      LawfulApplicative.map_pure]
    refine hconst _ st' _ _ _ ?_
    intro a he
    refine And.intro ?_ ?_
    · exact Exists.intro u (Exists.intro rfl (Exists.intro () (And.intro rfl trivial)))
    · intro wit hwit hrel
      obtain ⟨y, hy, hu⟩ := he
      cases hy
      obtain rfl : w₂ = wit := Option.some.inj hwit
      exact hu (w₂, a) rfl hrel

/-- The reader on an outcome with the output of `enc` gives the converted witness. -/
private theorem reader_eq_some_convert
    {ProverOut₁ WitOut₁ : Transcript (Protocol.narg P₁) → Type}
    (D₁ : StmtIn → Extractor.OutputDecoder (roles := plainRoles) (ProverOut := ProverOut₁)
      (WitOut := WitOut₁) M WitMid)
    (enc : ∀ (_stmt : StmtIn) (tr : Transcript (Protocol.narg P₁)), M → WitMid → ProverOut₁ tr)
    (henc' : ∀ (stmt : StmtIn) (tr : Transcript (Protocol.narg P₁)) (m : M) (w : WitMid),
      (D₁ stmt).witness ⟨tr, enc stmt tr m w, some m⟩ m rfl = some w)
    (stmt : StmtIn) (tr : Transcript (Protocol.narg P₁)) (m : M) (w : WitMid) :
    (D₁ stmt).reader ⟨tr, enc stmt tr m w, some m⟩ m rfl = some ((D₁ stmt).convert tr m w) :=
  congrArg (Option.map ((D₁ stmt).convert tr m)) (henc' stmt tr m w)

/-- Extraction game of `V₁` after `seqAdv₁` chooses `(stmt, s)` with public log `pl`. -/
private def l1Game
    {ProverOut₁ WitOut₁ : Transcript (Protocol.narg P₁) → Type}
    (D₁ : StmtIn → Extractor.OutputDecoder (roles := plainRoles) (ProverOut := ProverOut₁)
      (WitOut := WitOut₁) M WitMid)
    (E₁ : Extractor.StraightLine ambient (Protocol.narg P₁) StmtIn WitIn WitOut₁)
    (stmt : StmtIn) (s : (p : P₁) × ProverOut₁ ⟨p, ()⟩) (pl : QueryLog ambient) :
    OracleComp (unifSpec + ambient) Prop :=
  liftComp (V₁.verify stmt ⟨s.1, ()⟩).run.withQueryLog (unifSpec + ambient) >>=
  fun g ↦ (fun wit ↦ ksBad inputRelation middleRelation D₁
    (stmt, ⟨⟨s.1, ()⟩, s.2, g.1⟩, wit)) <$>
    (match g.1 with
      | none => pure none
      | some t => ((D₁ stmt).reader ⟨⟨s.1, ()⟩, s.2, some t⟩ t rfl).elim (pure none)
        fun out ↦ (E₁ stmt ⟨s.1, ()⟩ out pl g.2).run)

/-- Continuation of the instrumented game for `event₁` after `l2Pre`. -/
private def l1Left
    {ProverOut₁ WitOut₁ : Transcript (Protocol.narg P₁) → Type}
    (D₁ : StmtIn → Extractor.OutputDecoder (roles := plainRoles) (ProverOut := ProverOut₁)
      (WitOut := WitOut₁) M WitMid)
    (E₁ : Extractor.StraightLine ambient (Protocol.narg P₁) StmtIn WitIn WitOut₁)
    (E₂ : Extractor.StraightLine ambient (Protocol.narg P₂) M WitMid (fun _tr ↦ Unit))
    (stmt : StmtIn) (pf : P₁ × P₂) (log : QueryLog (unifSpec + ambient)) (v₁ : Option M)
    (vl₁ : QueryLog ambient) : OracleComp (unifSpec + ambient) Prop :=
  v₁.elim (pure False) fun m ↦
    liftComp (V₂.verify m ⟨pf.2, ()⟩).run.withQueryLog (unifSpec + ambient) >>=
    fun d ↦ d.1.elim (pure False) fun _u ↦
      (fun o ↦ event₁ inputRelation middleRelation (O := Unit) (stmt, (), o)) <$>
        (Verifier.seqExtractorI V₁ D₁ E₁ E₂ stmt ⟨pf, ()⟩ ()
          log.publicQueries (vl₁ ++ d.2)).run

/-- Continuation of the `seqAdv₁` extraction game after `l2Pre`, logging `E₂` so the public
log carries all queries of `seqAdv₁`. -/
private def l1Right
    {ProverOut₁ WitOut₁ : Transcript (Protocol.narg P₁) → Type}
    (D₁ : StmtIn → Extractor.OutputDecoder (roles := plainRoles) (ProverOut := ProverOut₁)
      (WitOut := WitOut₁) M WitMid)
    (E₁ : Extractor.StraightLine ambient (Protocol.narg P₁) StmtIn WitIn WitOut₁)
    (E₂ : Extractor.StraightLine ambient (Protocol.narg P₂) M WitMid (fun _tr ↦ Unit))
    (enc : ∀ (_stmt : StmtIn) (tr : Transcript (Protocol.narg P₁)), M → WitMid → ProverOut₁ tr)
    (p₀ : P₁) (o₀ : ProverOut₁ ⟨p₀, ()⟩)
    (stmt : StmtIn) (pf : P₁ × P₂) (log : QueryLog (unifSpec + ambient)) (v₁ : Option M)
    (vl₁ : QueryLog ambient) : OracleComp (unifSpec + ambient) Prop :=
  v₁.elim (l1Game V₁ inputRelation middleRelation D₁ E₁ stmt ⟨p₀, o₀⟩ (log.publicQueries ++ vl₁))
    fun m ↦
      liftComp (V₂.verify m ⟨pf.2, ()⟩).run.withQueryLog (unifSpec + ambient) >>=
      fun d ↦ d.1.elim
        (l1Game V₁ inputRelation middleRelation D₁ E₁ stmt ⟨p₀, o₀⟩
          (log.publicQueries ++ (vl₁ ++ d.2)))
        fun _u ↦ (E₂ m ⟨pf.2, ()⟩ () (log.publicQueries ++ vl₁) d.2).run.withQueryLog >>=
          fun e ↦ l1Game V₁ inputRelation middleRelation D₁ E₁ stmt
            (e.1.elim ⟨p₀, o₀⟩ fun w ↦ ⟨pf.1, enc stmt ⟨pf.1, ()⟩ m w⟩)
            (log.publicQueries ++ (vl₁ ++ d.2) ++ e.2.publicQueries)

/-- Rewrite the `event₁` instrumented game as `l2Pre` followed by `l1Left`. -/
private theorem event₁_seqGameI_eq
    {ProverOut₁ WitOut₁ : Transcript (Protocol.narg P₁) → Type}
    (D₁ : StmtIn → Extractor.OutputDecoder (roles := plainRoles) (ProverOut := ProverOut₁)
      (WitOut := WitOut₁) M WitMid)
    (E₁ : Extractor.StraightLine ambient (Protocol.narg P₁) StmtIn WitIn WitOut₁)
    (E₂ : Extractor.StraightLine ambient (Protocol.narg P₂) M WitMid (fun _tr ↦ Unit))
    (adv : AdaptiveProver ambient StmtIn (Protocol.narg (P₁ × P₂)) (fun _tr ↦ Unit)) :
    event₁ inputRelation middleRelation <$> seqGameI V₁ V₂ D₁ E₁ E₂ adv =
      l2Pre V₁ adv >>= fun x ↦ l1Left V₁ V₂ inputRelation middleRelation D₁ E₁ E₂
        x.1.1.1 x.1.1.2.1 x.1.2 x.2.1 x.2.2 :=
  map_bind_eq_bind_pair_bind fun p ↦
    map_bind_of_eq_bind_map (seq_verify_withQueryLog V₁ V₂ p.1.1 p.1.2.1) fun a ↦
      match a with
      | (none, _vl₁) =>
        map_bind_of_eq_pure (liftComp_withQueryLog_pure none)
          (map_pure_bind_pure_of_eq (event₁_none inputRelation middleRelation p.1.1 _))
      | (some _m, _vl₁) =>
        map_bind_of_map fun d ↦
          match d with
          | (none, _vl₂) =>
            map_pure_bind_pure_of_eq (event₁_none inputRelation middleRelation p.1.1 _)
          | (some _u, _vl₂) => map_bind_pure_eq_map_of_eq rfl fun _o ↦ rfl

/-- Rewrite the `seqAdv₁` extraction game as `l2Pre` followed by `l1Right`. -/
private theorem ksBad_seqAdv₁_eq
    {ProverOut₁ WitOut₁ : Transcript (Protocol.narg P₁) → Type}
    (D₁ : StmtIn → Extractor.OutputDecoder (roles := plainRoles) (ProverOut := ProverOut₁)
      (WitOut := WitOut₁) M WitMid)
    (E₁ : Extractor.StraightLine ambient (Protocol.narg P₁) StmtIn WitIn WitOut₁)
    (E₂ : Extractor.StraightLine ambient (Protocol.narg P₂) M WitMid (fun _tr ↦ Unit))
    (enc : ∀ (_stmt : StmtIn) (tr : Transcript (Protocol.narg P₁)), M → WitMid → ProverOut₁ tr)
    (p₀ : P₁) (o₀ : ProverOut₁ ⟨p₀, ()⟩)
    (adv : AdaptiveProver ambient StmtIn (Protocol.narg (P₁ × P₂)) (fun _tr ↦ Unit)) :
    ksBad inputRelation middleRelation D₁ <$>
      extractionProgram V₁ (fun stmt ↦ (D₁ stmt).reader) E₁
        (seqAdv₁ V₁ V₂ E₂ enc p₀ o₀ adv) =
      l2Pre V₁ adv >>= fun x ↦ l1Right V₁ V₂ inputRelation middleRelation D₁ E₁ E₂ enc p₀ o₀
        x.1.1.1 x.1.1.2.1 x.1.2 x.2.1 x.2.2 := by
  refine Eq.trans ?_ (seqAdv₁_nargProgram_withQueryLog V₁ V₂ E₂ enc p₀ o₀ adv
    (l1Game V₁ inputRelation middleRelation D₁ E₁))
  exact map_bind_of_map fun r ↦
    match r with
    | (_z, _log) =>
      map_bind_of_map fun g ↦
        match g with
        | (none, _vl) => map_bind_pure_eq_map_of_eq rfl fun _w ↦ rfl
        | (some _t, _vl) => map_bind_pure_eq_map_of_eq rfl fun _w ↦ rfl

/-- If `mx` makes zero queries to `ambient`, then every logged run of `mx` has an empty public
query log. -/
private theorem publicQueries_eq_nil_of_ni {α : Type} (mx : OracleComp (unifSpec + ambient) α)
    (hmx : IsQueryBoundP mx (fun i ↦ i.isRight) 0) (z : α × QueryLog (unifSpec + ambient))
    (hz : z ∈ support mx.withQueryLog) : z.2.publicQueries = [] := by
  have hqs : mx.AllQueriesSatisfy (fun t ↦ ¬ t.isRight = true) :=
    (isQueryBoundP_zero_iff mx _).1 ((isQueryBoundP_congr_pred fun t ↦ not_not.symm).1 hmx)
  have hlog := holds_of_mem_log_of_mem_support_run_simulateQ hqs hz
  refine List.filterMap_eq_nil_iff.mpr ?_
  rintro ⟨i, u⟩ he
  cases i with
  | inl _t => rfl
  | inr _t => exact (hlog _ he rfl).elim

/-- A logged replay through `QueryImpl.ofLift` equals the lift of `q.withQueryLog`. -/
private theorem ofLift_withLogging_run_eq {α : Type} (q : OracleComp ambient α) :
    (simulateQ (QueryImpl.ofLift ambient (OracleComp (unifSpec + ambient))).withLogging
      q).run = liftComp q.withQueryLog (unifSpec + ambient) := by
  change _ = simulateQ (QueryImpl.ofLift ambient (OracleComp (unifSpec + ambient)))
    q.withQueryLog
  induction q using OracleComp.inductionOn with
  | pure _x => rfl
  | query_bind _t _next ih =>
    simp [ih, withQueryLog_bind, withQueryLog_query, Functor.map_map]
    rfl

section

variable (world : StatefulOracle unifSpec ambient)
  (counts : ℕ ⊕ ι → Prop) [DecidablePred counts] (Q B C K : ℕ) (ε₁ ε₂ : ℝ≥0∞)
  {ProverOut₁ WitOut₁ : Transcript (Protocol.narg P₁) → Type}
  (D₁ : StmtIn → Extractor.OutputDecoder (roles := plainRoles) (ProverOut := ProverOut₁)
    (WitOut := WitOut₁) M WitMid)
  (E₁ : Extractor.StraightLine ambient (Protocol.narg P₁) StmtIn WitIn WitOut₁)
  (h₁ : Verifier.knowledgeSoundnessWith V₁ world counts inputRelation middleRelation
    (Q + B + C + K) D₁ E₁ ε₁)
  (E₂ : Extractor.StraightLine ambient (Protocol.narg P₂) M WitMid (fun _tr ↦ Unit))
  (h₂ : Verifier.proofKnowledgeSoundnessWith V₂ world counts middleRelation (Q + B) E₂ ε₂)
  (hreplay : ∀ stmt p p₂ m log,
    ∀ st st', ((some m, log), st') ∈ support ((simulateQ world.impl
      (simulateQ (QueryImpl.id' ambient).withLogging
        (V₁.verify stmt ⟨p, ()⟩).run).run).run st) →
    ∀ st'', (some (), st'') ∈ support ((simulateQ world.impl
      (V₂.verify m ⟨p₂, ()⟩).run).run st') →
    ∀ r st''', (r, st''') ∈ support ((simulateQ world.impl
      (simulateQ (QueryImpl.id' ambient).withLogging
        (V₁.verify stmt ⟨p, ()⟩).run).run).run st'') →
    r.1 = some m ∧ r.2.length = log.length)
  (henc : ∀ stmt tr (m : M) (w : WitMid),
    ∃ o, (D₁ stmt).witness ⟨tr, o, some m⟩ m rfl = some w)
  (hni : ∀ m tr out pl vl, IsQueryBoundP (E₂ m tr out pl vl).run (fun i ↦ i.isRight) 0)
  (hcostE : ∀ m tr out pl vl, IsQueryBoundP (E₂ m tr out pl vl).run counts K)
  (hcost : ∀ stmt p, IsQueryBoundP (liftComp
    (V₁.verify stmt ⟨p, ()⟩).run (unifSpec + ambient)) counts B)
  (hcost₂ : ∀ stmt p, IsQueryBoundP (liftComp
    (V₂.verify stmt ⟨p, ()⟩).run (unifSpec + ambient)) counts C)

section
include hreplay

/-- On the support of the replay of `V₁`, the verdict is `some m` and the query log has length
`vl₁.length`. -/
private theorem l2_replay_support
    (adv : AdaptiveProver ambient StmtIn (Protocol.narg (P₁ × P₂)) (fun _tr ↦ Unit)) :
    ∀ z log m vl₁ st, (((z, log), (some m, vl₁)), st) ∈
        support (world.experimentWithState (l2Pre V₁ adv)) →
      ∀ u vl₂ st', ((some u, vl₂), st') ∈ support (world.withImports.impl.runState st
          (liftComp (V₂.verify m ⟨z.2.1.2, ()⟩).run.withQueryLog (unifSpec + ambient))) →
        ∀ o l st'', ((o, l), st'') ∈ support (world.withImports.impl.runState st'
            (simulateQ (QueryImpl.ofLift ambient (OracleComp (unifSpec + ambient))).withLogging
              (V₁.verify z.1 ⟨z.2.1.1, ()⟩).run).run) →
          o = some m ∧ l.length = vl₁.length := by
  intro z log m vl₁ st hx u vl₂ st' hv₂ o l st'' hr
  have herase : ∀ (α : Type) (q : OracleComp ambient α) (a : α) (l' : QueryLog ambient)
      (s s' : world.State), ((a, l'), s') ∈ support ((simulateQ world.impl
        q.withQueryLog).run s) → (a, s') ∈ support ((simulateQ world.impl q).run s) := by
    intro _α q a l' s s' hq
    rw [← loggingOracle.fst_map_run_simulateQ q, simulateQ_map, StateT.run_map,
      _root_.support_map]
    exact ⟨((a, l'), s'), hq, rfl⟩
  have hrep : ∀ (q : OracleComp ambient (Option M)),
      (simulateQ (QueryImpl.ofLift ambient (OracleComp (unifSpec + ambient))).withLogging
        q).run = liftComp q.withQueryLog (unifSpec + ambient) := by
    intro q
    change _ = simulateQ (QueryImpl.ofLift ambient (OracleComp (unifSpec + ambient)))
      q.withQueryLog
    induction q using OracleComp.inductionOn with
    | pure _x => rfl
    | query_bind _t _next ih =>
      simp [ih, withQueryLog_bind, withQueryLog_query, Functor.map_map]
      rfl
  rw [StatefulOracle.experimentWithState, mem_support_bind_iff] at hx
  obtain ⟨init, -, hx⟩ := hx
  rw [l2Pre, QueryImpl.Stateful.runState_bind, mem_support_bind_iff] at hx
  obtain ⟨⟨x, before⟩, -, hx⟩ := hx
  simp only [simulateQ_map, StateT.run_map] at hx
  obtain ⟨⟨⟨v, vl⟩, st₂⟩, hd, heq⟩ := mem_support_map_peel _ _ hx
  simp only [Prod.mk.injEq] at heq
  obtain ⟨⟨rfl, rfl, rfl⟩, rfl⟩ := heq
  change _ ∈ support ((simulateQ (unifSpec.passthrough + world.impl)
    (liftComp _ _)).run before) at hd
  simp only [QueryImpl.passthrough_add, QueryImpl.simulateQ_add_liftComp_right] at hd
  change _ ∈ support ((simulateQ (unifSpec.passthrough + world.impl)
    (liftComp _ _)).run _) at hv₂
  simp only [QueryImpl.passthrough_add, QueryImpl.simulateQ_add_liftComp_right] at hv₂
  rw [hrep] at hr
  change _ ∈ support ((simulateQ (unifSpec.passthrough + world.impl)
    (liftComp _ _)).run _) at hr
  simp only [QueryImpl.passthrough_add, QueryImpl.simulateQ_add_liftComp_right] at hr
  exact hreplay z.1 z.2.1.1 z.2.1.2 m _ before _ hd _ (herase _ _ _ _ _ _ hv₂) (o, l) _ hr

end

section
include hreplay hni

/-- Inner stage for `event₂`: after accepting runs of `V₁` and `V₂`, the instrumented extractor
probability is at most the `E₂` probability. -/
private theorem l2_inner_le
    (adv : AdaptiveProver ambient StmtIn (Protocol.narg (P₁ × P₂)) (fun _tr ↦ Unit)) :
    ∀ z log m vl₁ st, (((z, log), (some m, vl₁)), st) ∈
        support (world.experimentWithState (l2Pre V₁ adv)) →
      ∀ u vl₂ st', ((some u, vl₂), st') ∈ support (world.withImports.impl.runState st
          (liftComp (V₂.verify m ⟨z.2.1.2, ()⟩).run.withQueryLog (unifSpec + ambient))) →
        Pr{let b ← world.withImports.impl.run st' ((fun o ↦
            event₂ middleRelation (O := Unit) (z.1, (), o)) <$>
            (Verifier.seqExtractorI V₁ D₁ E₁ E₂ z.1 ⟨z.2.1, ()⟩ ()
              log.publicQueries (vl₁ ++ vl₂)).run)}[b] ≤
          Pr{let b ← world.withImports.impl.run st' ((fun w ↦
              ksBad middleRelation Verifier.proofOutput (proofDecoder P₂)
                (m, ⟨⟨z.2.1.2, ()⟩, (), some u⟩, w)) <$>
              (E₂ m ⟨z.2.1.2, ()⟩ () (log.publicQueries ++ vl₁) vl₂).run)}[b] := by
  intro z log m vl₁ st hx u vl₂ st' hd
  rw [seqExtractorI_run, _root_.map_bind]
  refine pr_run_bind_le_of_ni world st' _ _ _ _
    (hni m ⟨z.2.1.2, ()⟩ () (log.publicQueries ++ vl₁) vl₂) ?_
  rintro ⟨o, l⟩ st'' hr
  obtain ⟨rfl, hl⟩ := l2_replay_support V₁ V₂ world hreplay adv z log m vl₁ st hx u vl₂ st' hd
    o l st'' hr
  exact l2_after_replay_le middleRelation world D₁ E₁ E₂ z.1 z.2.1.1 z.2.1.2 m u
    log.publicQueries vl₁ vl₂ l hl st''

/-- Pointwise continuation bound for `event₂` after `l2Pre`. -/
private theorem l2_tail_le
    (m₀ : M) (adv : AdaptiveProver ambient StmtIn (Protocol.narg (P₁ × P₂)) (fun _tr ↦ Unit)) :
    ∀ x st, (x, st) ∈ support (world.experimentWithState (l2Pre V₁ adv)) →
      Pr{let b ← world.withImports.impl.run st (l2Left V₁ V₂ middleRelation D₁ E₁ E₂
        x.1.1.1 x.1.1.2.1 x.1.2 x.2.1 x.2.2)}[b] ≤
        Pr{let b ← world.withImports.impl.run st (l2Right V₂ middleRelation E₂ m₀
          x.1.1.2.1.2 x.1.2 x.2.1 x.2.2)}[b] := by
  rintro ⟨⟨z, log⟩, v₁, vl₁⟩ st hx
  cases v₁ with
  | none => exact (pr_run_pure_false world st).le.trans zero_le
  | some m =>
    refine pr_run_stage_le world st _ _ _ fun d st' hd ↦ ?_
    rcases d with ⟨v₂, vl₂⟩
    cases v₂ with
    | none => exact (pr_run_pure_false world st').le.trans zero_le
    | some u =>
      exact l2_inner_le V₁ V₂ middleRelation world D₁ E₁ E₂ hreplay hni adv
        z log m vl₁ st hx u vl₂ st' hd

/-- Bound the `event₂` probability of `seqGameI` by the extraction failure probability of
`seqAdv₂`. -/
private theorem seq_event₂_le_adv₂
    (m₀ : M) (adv : AdaptiveProver ambient StmtIn (Protocol.narg (P₁ × P₂)) (fun _tr ↦ Unit)) :
    Pr{let b ← world.experiment (event₂ middleRelation <$>
      seqGameI V₁ V₂ D₁ E₁ E₂ adv)}[b] ≤
      Pr{let b ← world.experiment (ksBad middleRelation Verifier.proofOutput (proofDecoder P₂) <$>
        extractionProgram V₂ (fun stmt ↦ (proofDecoder P₂ stmt).reader) E₂
          (seqAdv₂ V₁ m₀ adv))}[b] := by
  rw [event₂_seqGameI_eq V₁ V₂ middleRelation D₁ E₁ E₂ adv,
    ksBad_seqAdv₂_eq V₁ V₂ middleRelation E₂ m₀ adv]
  exact pr_stage_le world _ _ _
    (l2_tail_le V₁ V₂ middleRelation world D₁ E₁ E₂ hreplay hni m₀ adv)

end

section
include h₂ hreplay hni hcost

/-- Bound the `event₂` probability of `seqGameI` by `ε₂` using `seqAdv₂` with fallback `m₀`. -/
theorem Verifier.seq_event₂_le
    (m₀ : M) (adv : AdaptiveProver ambient StmtIn (Protocol.narg (P₁ × P₂)) (fun _tr ↦ Unit))
    (hadv : IsQueryBoundP adv.nargProgram counts Q) :
    Pr{let b ← world.experiment (event₂ middleRelation <$>
      seqGameI V₁ V₂ D₁ E₁ E₂ adv)}[b] ≤ ε₂ :=
  (seq_event₂_le_adv₂ V₁ V₂ middleRelation world D₁ E₁ E₂ hreplay hni m₀ adv).trans
    ((Verifier.knowledgeSoundnessWith_iff_programs middleRelation V₂ world counts
      Verifier.proofOutput (Q + B) (proofDecoder P₂) E₂ ε₂).mp h₂ (seqAdv₂ V₁ m₀ adv)
      (seqAdv₂_bound V₁ counts Q B hcost m₀ adv hadv))

end

section
include hreplay hni

/-- Inner stage for `event₁`. After accepting runs of `V₁` and `V₂`, the `event₁` probability
of the instrumented extractor is at most `l1Game` after the logged run of `E₂`. -/
private theorem l1_inner_le
    (enc : ∀ (_stmt : StmtIn) (tr : Transcript (Protocol.narg P₁)), M → WitMid → ProverOut₁ tr)
    (henc' : ∀ (stmt : StmtIn) (tr : Transcript (Protocol.narg P₁)) (m : M) (w : WitMid),
      (D₁ stmt).witness ⟨tr, enc stmt tr m w, some m⟩ m rfl = some w)
    (p₀ : P₁) (o₀ : ProverOut₁ ⟨p₀, ()⟩)
    (adv : AdaptiveProver ambient StmtIn (Protocol.narg (P₁ × P₂)) (fun _tr ↦ Unit)) :
    ∀ z log m vl₁ st, (((z, log), (some m, vl₁)), st) ∈
        support (world.experimentWithState (l2Pre V₁ adv)) →
      ∀ u vl₂ st', ((some u, vl₂), st') ∈ support (world.withImports.impl.runState st
          (liftComp (V₂.verify m ⟨z.2.1.2, ()⟩).run.withQueryLog (unifSpec + ambient))) →
        Pr{let b ← world.withImports.impl.run st' ((fun o ↦
            event₁ inputRelation middleRelation (O := Unit) (z.1, (), o)) <$>
            (Verifier.seqExtractorI V₁ D₁ E₁ E₂ z.1 ⟨z.2.1, ()⟩ ()
              log.publicQueries (vl₁ ++ vl₂)).run)}[b] ≤
          Pr{let b ← world.withImports.impl.run st' ((E₂ m ⟨z.2.1.2, ()⟩ ()
              (log.publicQueries ++ vl₁) vl₂).run.withQueryLog >>= fun e ↦
              l1Game V₁ inputRelation middleRelation D₁ E₁ z.1
                (e.1.elim ⟨p₀, o₀⟩ fun w ↦ ⟨z.2.1.1, enc z.1 ⟨z.2.1.1, ()⟩ m w⟩)
                (log.publicQueries ++ (vl₁ ++ vl₂) ++ e.2.publicQueries))}[b] := by
  intro z log m vl₁ st hx u vl₂ st' hd
  rw [seqExtractorI_run, _root_.map_bind]
  have hR := l2_replay_support V₁ V₂ world hreplay adv z log m vl₁ st hx u vl₂ st' hd
  refine le_trans (pr_run_stage_le world st' _ _ (fun (r : Option M × QueryLog ambient) ↦
    (E₂ m ⟨z.2.1.2, ()⟩ () (log.publicQueries ++ vl₁) vl₂).run >>= fun w ↦
      (fun o ↦ r.1 = some m ∧ event₁ inputRelation middleRelation (O := Unit) (z.1, (), o)) <$>
        ((w.elim (pure none) fun w₂ ↦ (fun x ↦ some (w₂, x)) <$>
          (E₁ z.1 ⟨z.2.1.1, ()⟩ ((D₁ z.1).convert ⟨z.2.1.1, ()⟩ m w₂)
            (log.publicQueries ++ (vl₁ ++ vl₂)) r.2).run) >>=
          fun x ↦ pure (some (m, x)))) ?_) ?_
  · rintro ⟨o, l⟩ st'' hr
    obtain ⟨rfl, hl⟩ := hR o l st'' hr
    simp only [Option.elim_some, seqTailI, List.take_left' hl.symm, List.drop_left' hl.symm,
      _root_.map_bind, true_and, le_refl]
  · refine (pr_run_bind_swap_of_ni world st' _ _ _
      (hni m ⟨z.2.1.2, ()⟩ () (log.publicQueries ++ vl₁) vl₂)).trans_le ?_
    have hE : (E₂ m ⟨z.2.1.2, ()⟩ () (log.publicQueries ++ vl₁) vl₂).run =
        Prod.fst <$> (E₂ m ⟨z.2.1.2, ()⟩ () (log.publicQueries ++ vl₁) vl₂).run.withQueryLog :=
      (loggingOracle.fst_map_run_simulateQ _).symm
    conv_lhs => rw [hE, bind_map_left]
    refine pr_run_stage_le world st' _ _ _ ?_
    rintro ⟨w, l₂⟩ st'' he
    have hl₂ : l₂.publicQueries = [] := publicQueries_eq_nil_of_ni _
      (hni m ⟨z.2.1.2, ()⟩ () (log.publicQueries ++ vl₁) vl₂) (w, l₂)
      (OracleComp.mem_support_of_mem_support_simulateQ_run _ _ _ he)
    simp only [hl₂, List.append_nil]
    cases w with
    | none =>
      simp only [map_eq_pure_bind, bind_assoc]
      refine le_trans (pr_run_bind_le_of_ni world st'' _ _ (pure ()) (fun _u ↦ False)
        (isQueryBoundP_pure _ _ _) ?_) ?_
      · intro _x st''' _hx
        simp only [LawfulApplicative.map_pure]
        refine pr_run_pure_mono world st''' (fun hF ↦ ?_)
        obtain ⟨y, hy, u, hu, _hrest⟩ := hF.2
        cases hy
        cases hu
      · simp only [LawfulApplicative.map_pure]
        simp
    | some w₂ =>
      simp only [l1Game, Option.elim_some]
      rw [ofLift_withLogging_run_eq]
      refine pr_run_stage_le world st'' _ _ _ ?_
      rintro ⟨r₁, r₂⟩ st''' _hr
      cases r₁ with
      | none =>
        simp only [map_eq_pure_bind, bind_assoc]
        refine le_trans (pr_run_bind_le_of_ni world st''' _ _ (pure ()) (fun _u ↦ False)
          (isQueryBoundP_pure _ _ _) ?_) ?_
        · intro _x st'''' _hx
          simp only [LawfulApplicative.map_pure]
          exact pr_run_pure_mono world st'''' (fun hF ↦ nomatch hF.1)
        · simp only [LawfulApplicative.map_pure]
          simp
      | some t =>
        by_cases ht : t = m
        · subst t
          dsimp only
          rw [reader_eq_some_convert (D₁ := D₁) (enc := enc) (henc' := henc'), Option.elim_some]
          simp only [map_eq_pure_bind, bind_assoc]
          refine pr_run_stage_le world st''' _ _ _ ?_
          intro _x st'''' _hx
          refine pr_run_pure_mono world st'''' (fun hF ↦ ?_)
          obtain ⟨y, hy, u, hu, hrel, hwit⟩ := hF.2
          cases hy
          cases hu
          exact ⟨⟨m, rfl, w₂, henc' z.1 _ m w₂, hrel⟩, hwit⟩
        · simp only [map_eq_pure_bind, bind_assoc]
          refine le_trans (pr_run_bind_le_of_ni world st''' _ _ (pure ()) (fun _u ↦ False)
            (isQueryBoundP_pure _ _ _) ?_) ?_
          · intro _x st'''' _hx
            simp only [LawfulApplicative.map_pure]
            exact pr_run_pure_mono world st'''' (fun hF ↦ (ht (Option.some.inj hF.1)).elim)
          · simp only [LawfulApplicative.map_pure]
            simp

/-- Pointwise continuation bound for `event₁` after `l2Pre`. -/
private theorem l1_tail_le
    (enc : ∀ (_stmt : StmtIn) (tr : Transcript (Protocol.narg P₁)), M → WitMid → ProverOut₁ tr)
    (henc' : ∀ (stmt : StmtIn) (tr : Transcript (Protocol.narg P₁)) (m : M) (w : WitMid),
      (D₁ stmt).witness ⟨tr, enc stmt tr m w, some m⟩ m rfl = some w)
    (p₀ : P₁) (o₀ : ProverOut₁ ⟨p₀, ()⟩)
    (adv : AdaptiveProver ambient StmtIn (Protocol.narg (P₁ × P₂)) (fun _tr ↦ Unit)) :
    ∀ x st, (x, st) ∈ support (world.experimentWithState (l2Pre V₁ adv)) →
      Pr{let b ← world.withImports.impl.run st (l1Left V₁ V₂ inputRelation middleRelation D₁ E₁ E₂
        x.1.1.1 x.1.1.2.1 x.1.2 x.2.1 x.2.2)}[b] ≤
        Pr{let b ← world.withImports.impl.run st (l1Right V₁ V₂ inputRelation middleRelation
          D₁ E₁ E₂ enc p₀ o₀ x.1.1.1 x.1.1.2.1 x.1.2 x.2.1 x.2.2)}[b] := by
  rintro ⟨⟨z, log⟩, v₁, vl₁⟩ st hx
  cases v₁ with
  | none => exact (pr_run_pure_false world st).le.trans zero_le
  | some m =>
    refine pr_run_stage_le world st _ _ _ fun d st' hd ↦ ?_
    rcases d with ⟨v₂, vl₂⟩
    cases v₂ with
    | none => exact (pr_run_pure_false world st').le.trans zero_le
    | some u =>
      exact l1_inner_le V₁ V₂ inputRelation middleRelation world D₁ E₁ E₂ hreplay hni enc henc'
        p₀ o₀ adv z log m vl₁ st hx u vl₂ st' hd

/-- Bound the `event₁` probability of `seqGameI` by the extraction failure probability of
`seqAdv₁`, given a witness encoder `enc` validated by `henc'`. -/
private theorem seq_event₁_le_adv₁
    (enc : ∀ (_stmt : StmtIn) (tr : Transcript (Protocol.narg P₁)), M → WitMid → ProverOut₁ tr)
    (henc' : ∀ (stmt : StmtIn) (tr : Transcript (Protocol.narg P₁)) (m : M) (w : WitMid),
      (D₁ stmt).witness ⟨tr, enc stmt tr m w, some m⟩ m rfl = some w)
    (p₀ : P₁) (o₀ : ProverOut₁ ⟨p₀, ()⟩)
    (adv : AdaptiveProver ambient StmtIn (Protocol.narg (P₁ × P₂)) (fun _tr ↦ Unit)) :
    Pr{let b ← world.experiment (event₁ inputRelation middleRelation <$>
      seqGameI V₁ V₂ D₁ E₁ E₂ adv)}[b] ≤
      Pr{let b ← world.experiment (ksBad inputRelation middleRelation D₁ <$>
        extractionProgram V₁ (fun stmt ↦ (D₁ stmt).reader) E₁
          (seqAdv₁ V₁ V₂ E₂ enc p₀ o₀ adv))}[b] := by
  rw [event₁_seqGameI_eq V₁ V₂ inputRelation middleRelation D₁ E₁ E₂ adv,
    ksBad_seqAdv₁_eq V₁ V₂ inputRelation middleRelation D₁ E₁ E₂ enc p₀ o₀ adv]
  exact pr_stage_le world _ _ _
    (l1_tail_le V₁ V₂ inputRelation middleRelation world D₁ E₁ E₂ hreplay hni enc henc' p₀ o₀ adv)

end

section
include h₁ hreplay henc hni hcostE hcost hcost₂

/-- Bound the `event₁` probability of `seqGameI` by `ε₁` using `seqAdv₁` with fallback
`(p₀, o₀)`. -/
theorem Verifier.seq_event₁_le
    (p₀ : P₁) (o₀ : ProverOut₁ ⟨p₀, ()⟩)
    (adv : AdaptiveProver ambient StmtIn (Protocol.narg (P₁ × P₂)) (fun _tr ↦ Unit))
    (hadv : IsQueryBoundP adv.nargProgram counts Q) :
    Pr{let b ← world.experiment (event₁ inputRelation middleRelation <$>
      seqGameI V₁ V₂ D₁ E₁ E₂ adv)}[b] ≤ ε₁ :=
  (seq_event₁_le_adv₁ V₁ V₂ inputRelation middleRelation world D₁ E₁ E₂ hreplay hni
    (fun stmt tr m w ↦ Classical.choose (henc stmt tr m w))
    (fun stmt tr m w ↦ Classical.choose_spec (henc stmt tr m w)) p₀ o₀ adv).trans
    ((Verifier.knowledgeSoundnessWith_iff_programs inputRelation V₁ world counts
      middleRelation (Q + B + C + K) D₁ E₁ ε₁).mp h₁
      (seqAdv₁ V₁ V₂ E₂ (fun stmt tr m w ↦ Classical.choose (henc stmt tr m w))
        p₀ o₀ adv)
      (seqAdv₁_bound V₁ V₂ counts Q B C K E₂ hcostE hcost hcost₂
        (fun stmt tr m w ↦ Classical.choose (henc stmt tr m w)) p₀ o₀ adv hadv))

end

section
include hreplay

/-- Union bound: the extraction failure probability of `seqGame` is at most the sum of the
`event₁` and `event₂` probabilities of `seqGameI`. -/
theorem Verifier.seq_bad_le_events
    (adv : AdaptiveProver ambient StmtIn (Protocol.narg (P₁ × P₂)) (fun _tr ↦ Unit)) :
    Pr{let b ← world.experiment
        (ksBad inputRelation Verifier.proofOutput (proofDecoder (P₁ × P₂)) <$>
          seqGame V₁ V₂ D₁ E₁ E₂ adv)}[b] ≤
      Pr{let b ← world.experiment (event₁ inputRelation middleRelation <$>
        seqGameI V₁ V₂ D₁ E₁ E₂ adv)}[b] +
      Pr{let b ← world.experiment (event₂ middleRelation <$>
        seqGameI V₁ V₂ D₁ E₁ E₂ adv)}[b] := by
  rw [← seqGameI_proj, Functor.map_map]
  calc _ ≤ Pr{let b ← world.experiment ((fun z ↦
          event₁ inputRelation middleRelation z ∨ event₂ middleRelation z) <$>
            seqGameI V₁ V₂ D₁ E₁ E₂ adv)}[b] := by
        have hdecomp : ∀ (P : (StmtIn ×
              Outcome plainRoles (Protocol.narg (P₁ × P₂)) (fun _tr ↦ Unit) Unit ×
              Option (M × Option (WitMid × Option WitIn))) → Prop),
            (∀ stmt pf, P (stmt, ⟨⟨pf, ()⟩, (), none⟩, none) = False) →
            P <$> seqGameI V₁ V₂ D₁ E₁ E₂ adv =
              l2Pre V₁ adv >>= fun x ↦
                x.2.1.elim (pure False) fun m ↦
                  liftComp (V₂.verify m ⟨x.1.1.2.1.2, ()⟩).run.withQueryLog
                    (unifSpec + ambient) >>=
                  fun d ↦ d.1.elim (pure False) fun u ↦
                    (fun o ↦ P (x.1.1.1, ⟨⟨x.1.1.2.1, ()⟩, (), some u⟩, o)) <$>
                      (Verifier.seqExtractorI V₁ D₁ E₁ E₂
                        x.1.1.1 ⟨x.1.1.2.1, ()⟩ () x.1.2.publicQueries (x.2.2 ++ d.2)).run := by
          intro P hP
          exact map_bind_eq_bind_pair_bind fun p ↦
            map_bind_of_eq_bind_map (seq_verify_withQueryLog V₁ V₂ p.1.1 p.1.2.1) fun a ↦
              match a with
              | (none, _vl₁) =>
                map_bind_of_eq_pure (liftComp_withQueryLog_pure none)
                  (map_pure_bind_pure_of_eq (hP p.1.1 p.1.2.1))
              | (some _m, _vl₁) =>
                map_bind_of_map fun d ↦
                  match d with
                  | (none, _vl₂) => map_pure_bind_pure_of_eq (hP p.1.1 p.1.2.1)
                  | (some _u, _vl₂) => map_bind_pure_eq_map_of_eq rfl fun _o ↦ rfl
        rw [hdecomp (fun a ↦ ksBad inputRelation Verifier.proofOutput
              (proofDecoder (P₁ × P₂)) (projI a))
            (fun _stmt _pf ↦ eq_false fun h ↦ by
              dsimp only [projI, ksBad] at h
              obtain ⟨_t, ht, _⟩ := h.1
              change none = some _t at ht
              cases ht),
          hdecomp (fun z ↦ event₁ inputRelation middleRelation z ∨ event₂ middleRelation z)
            (fun _stmt _pf ↦ eq_false fun h ↦ by
              dsimp only at h
              rw [event₁_none, event₂_none] at h
              exact h.elim id id)]
        refine pr_stage_le world (l2Pre V₁ adv) _ _ ?_
        rintro ⟨⟨z, log⟩, v₁, vl₁⟩ st hx
        cases v₁ with
        | none => exact le_refl _
        | some m =>
          refine pr_run_stage_le world st _ _ _ ?_
          rintro ⟨v₂, vl₂⟩ st' hd
          cases v₂ with
          | none => exact le_refl _
          | some u =>
            simp only [seqExtractorI_run, _root_.map_bind]
            refine pr_run_stage_le world st' _ _ _ ?_
            rintro ⟨o, l⟩ st'' hr
            obtain ⟨rfl, _hl⟩ := l2_replay_support V₁ V₂ world hreplay adv z log m vl₁ st hx
              u vl₂ st' hd o l st'' hr
            simp only [Option.elim_some, seqTailI, _root_.map_bind, LawfulApplicative.map_pure]
            refine pr_run_stage_le world st'' _ _ _ fun _w st₃ _hw ↦ ?_
            refine pr_run_stage_le world st₃ _ _ _ fun x st₄ _hx₄ ↦ ?_
            refine pr_run_pure_mono world st₄ fun hbad ↦ ?_
            dsimp only [projI, ksBad] at hbad
            obtain ⟨_hval, hwit⟩ := hbad
            cases x with
            | none =>
              exact Or.inr ⟨(m, none), rfl, fun w hw ↦ (Option.not_mem_none w hw).elim⟩
            | some p =>
              by_cases hm : (m, p.1) ∈ middleRelation
              · exact Or.inl ⟨(m, some p), rfl, p, rfl, hm, hwit⟩
              · exact Or.inr ⟨(m, some p), rfl, fun w hw ↦ by
                  obtain rfl : p = w := Option.some.inj hw
                  exact hm⟩
    _ ≤ _ := by
        simp only [StatefulOracle.experiment_map]
        exact prEvent_or_le _ (event₁ inputRelation middleRelation) (event₂ middleRelation)

end

end

/-- Proof knowledge soundness composes sequentially for non-interactive reductions. It assumes
replaying `V₁` after `V₂` preserves the verdict and query-log length, `D₁` admits a prover output
for every middle witness, and `E₂` makes no ambient queries and spends at most `K` counted
queries. -/
theorem Verifier.knowledgeSoundness_seq
    (world : StatefulOracle unifSpec ambient)
    (counts : ℕ ⊕ ι → Prop) [DecidablePred counts] (Q B C K : ℕ) (ε₁ ε₂ : ℝ≥0∞)
    {ProverOut₁ WitOut₁ : Transcript (Protocol.narg P₁) → Type}
    (D₁ : StmtIn → Extractor.OutputDecoder (roles := plainRoles) (ProverOut := ProverOut₁)
      (WitOut := WitOut₁) M WitMid)
    (E₁ : Extractor.StraightLine ambient (Protocol.narg P₁) StmtIn WitIn WitOut₁)
    (h₁ : Verifier.knowledgeSoundnessWith V₁ world counts inputRelation middleRelation
      (Q + B + C + K) D₁ E₁ ε₁)
    (E₂ : Extractor.StraightLine ambient (Protocol.narg P₂) M WitMid (fun _tr ↦ Unit))
    (h₂ : Verifier.proofKnowledgeSoundnessWith V₂ world counts middleRelation (Q + B) E₂ ε₂)
    (hreplay : ∀ stmt p p₂ m log,
      ∀ st st', ((some m, log), st') ∈ support ((simulateQ world.impl
        (simulateQ (QueryImpl.id' ambient).withLogging
          (V₁.verify stmt ⟨p, ()⟩).run).run).run st) →
      ∀ st'', (some (), st'') ∈ support ((simulateQ world.impl
        (V₂.verify m ⟨p₂, ()⟩).run).run st') →
      ∀ r st''', (r, st''') ∈ support ((simulateQ world.impl
        (simulateQ (QueryImpl.id' ambient).withLogging
          (V₁.verify stmt ⟨p, ()⟩).run).run).run st'') →
      r.1 = some m ∧ r.2.length = log.length)
    (henc : ∀ stmt tr (m : M) (w : WitMid),
      ∃ o, (D₁ stmt).witness ⟨tr, o, some m⟩ m rfl = some w)
    (hni : ∀ m tr out pl vl, IsQueryBoundP (E₂ m tr out pl vl).run (fun i ↦ i.isRight) 0)
    (hcostE : ∀ m tr out pl vl, IsQueryBoundP (E₂ m tr out pl vl).run counts K)
    (hcost : ∀ stmt p, IsQueryBoundP (liftComp
      (V₁.verify stmt ⟨p, ()⟩).run (unifSpec + ambient)) counts B)
    (hcost₂ : ∀ stmt p, IsQueryBoundP (liftComp
      (V₂.verify stmt ⟨p, ()⟩).run (unifSpec + ambient)) counts C) :
    Verifier.proofKnowledgeSoundnessWith (Verifier.seq V₁ V₂) world counts inputRelation Q
      (Verifier.seqExtractor V₁ D₁ E₁ E₂) (ε₁ + ε₂) := by
  refine (Verifier.knowledgeSoundnessWith_iff_programs inputRelation (Verifier.seq V₁ V₂) world
    counts Verifier.proofOutput Q (proofDecoder (P₁ × P₂))
    (Verifier.seqExtractor V₁ D₁ E₁ E₂) (ε₁ + ε₂)).mpr fun adv hadv ↦ ?_
  refine (Verifier.seq_bad_le_events V₁ V₂ inputRelation middleRelation world D₁ E₁ E₂ hreplay
    adv).trans (add_le_add ?_ ?_)
  · by_cases hP₁ : ∃ p : P₁, Nonempty (ProverOut₁ ⟨p, ()⟩)
    · obtain ⟨p₀, ⟨o₀⟩⟩ := hP₁
      exact Verifier.seq_event₁_le V₁ V₂ inputRelation middleRelation world counts Q B C K ε₁ D₁
        E₁ h₁ E₂ hreplay henc hni hcostE hcost hcost₂ p₀ o₀ adv hadv
    · simp only [StatefulOracle.experiment_map]
      calc _ = 0 := by
            refine prEvent_eq_zero_of_forall_not _ (event₁ inputRelation middleRelation)
              fun z h ↦ ?_
            obtain ⟨y, _hy, u, _hu, _hrel, _hwit⟩ := h
            obtain ⟨o, _ho⟩ := henc z.1 ⟨z.2.1.1.1.1, ()⟩ y.1 u.1
            exact hP₁ ⟨z.2.1.1.1.1, ⟨o⟩⟩
        _ ≤ ε₁ := by simp
  · by_cases hM : Nonempty M
    · obtain ⟨m₀⟩ := hM
      exact Verifier.seq_event₂_le V₁ V₂ middleRelation world counts Q B ε₂ D₁ E₁ E₂ h₂
        hreplay hni hcost m₀ adv hadv
    · simp only [StatefulOracle.experiment_map]
      calc _ = 0 := by
            refine prEvent_eq_zero_of_forall_not _ (event₂ middleRelation) fun _z h ↦ ?_
            obtain ⟨y, _hy, _hu⟩ := h
            exact hM ⟨y.1⟩
        _ ≤ ε₂ := by simp

end Interactive.NARG
