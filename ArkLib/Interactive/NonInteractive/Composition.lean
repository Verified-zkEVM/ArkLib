/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ArkLib Contributors
-/
module

public import ArkLib.Interactive.NonInteractive.Logged
public import ArkLib.Interactive.Security.Composition.Experiment

/-!
# Sequential composition of non-interactive reductions

The prover sends both proofs in one message. The verifier checks the first proof and uses its
accepted statement as the input to the second decision.
-/

@[expose] public section

namespace Interactive.NARG

open PFunctor FreeM OracleSpec OracleComp Oracle MeasureTheory
open scoped ENNReal

variable {ι StmtIn M P₁ P₂ : Type} {ambient : OracleSpec ι} {StmtOut : P₂ → Type}
  {WitIn : StmtIn → Type} {U : M → Type}
  {ProverOut₁ : Transcript plainRoles (Protocol.narg P₁) → Type}
  {ProverOut₂ : Transcript plainRoles (Protocol.narg P₂) → Type}

/-- Check both proofs in order. A rejection from either verifier rejects the pair. -/
def Verifier.seq (V₁ : Verifier ambient StmtIn P₁ (fun _ => M)) (V₂ : Verifier ambient M P₂
    StmtOut) :
    Verifier ambient StmtIn (P₁ × P₂) (fun p => StmtOut p.2) where
  decide stmt path _ := do
    let a := (Protocol.narg.pathEquiv path).1
    let b := (Protocol.narg.pathEquiv path).2
    let middle ← V₁.decide stmt ⟨a, ()⟩ (toPlainView (Protocol.narg P₁) ⟨a, ()⟩)
    V₂.decide middle ⟨b, ()⟩ (toPlainView (Protocol.narg P₂) ⟨b, ()⟩)

/-- Compose two reductions into a single proof pair. The prover obtains the middle statement
and witness by applying `middle` to the first prover's output. The verifier uses the first
decision's accepted statement to check the second proof. -/
def Reduction.seq (R₁ : Reduction ambient StmtIn WitIn P₁ (fun _ => M) ProverOut₁)
    (middle : ∀ tr, ProverOut₁ tr → (m : M) × U m) (R₂ : Reduction ambient M U P₂ StmtOut
      ProverOut₂) :
    Reduction ambient StmtIn WitIn (P₁ × P₂) (fun p => StmtOut p.2) (fun tr => ProverOut₂ ⟨tr.1.2,
      ()⟩) where
  prover stmt wit := do
    let ⟨a, finish⟩ ← R₁.prover stmt wit
    let ⟨m, u⟩ := middle ⟨a, ()⟩ (← finish)
    let ⟨b, out⟩ ← R₂.prover m u
    return ⟨(a, b), out⟩
  verifier := Verifier.seq R₁.verifier R₂.verifier

private def checkProof {P : Type} {StmtOut : P → Type} (V : Verifier ambient StmtIn P StmtOut)
    (stmt : StmtIn) (p : P) : OracleComp (unifSpec + ambient) (Option (StmtOut p)) :=
  liftComp (V.decide stmt ⟨p, ()⟩ (toPlainView (Protocol.narg P) ⟨p, ()⟩)).run (unifSpec + ambient)

private def badVerdict {P : Type} {StmtOut : P → Type} (inputRelation : PromiseRelation StmtIn)
    (outputRelation : PromiseRelation.Family P StmtOut) (x : StmtIn × P) (v : Option
      (StmtOut x.2)) :=
  inputRelation.admissible x.1 ∧ ¬ inputRelation.language x.1 ∧ ∃ t, v = some t ∧ (outputRelation
    x.2).language t

private def trial {P : Type} {StmtOut : P → Type} (V : Verifier ambient StmtIn P StmtOut)
    (inputRelation : PromiseRelation StmtIn) (outputRelation : PromiseRelation.Family P StmtOut)
    (a : OracleComp (unifSpec + ambient) (StmtIn × P)) : OracleComp (unifSpec + ambient) Prop := do
  let x ← a
  badVerdict inputRelation outputRelation x <$> checkProof V x.1 x.2

private def messages {P : Type} {ProverOut : Transcript plainRoles (Protocol.narg P) → Type}
    (a : AdaptiveProver ambient StmtIn (Protocol.narg P) ProverOut) :=
  (fun z => (z.1, z.2.1)) <$> a.nargProgram

private theorem trial_probability {P : Type} {StmtOut : P → Type} (V : Verifier ambient StmtIn P
    StmtOut)
    (world : StatefulOracle unifSpec ambient) (inputRelation : PromiseRelation StmtIn)
    (outputRelation : PromiseRelation.Family P StmtOut)
    {ProverOut : Transcript plainRoles (Protocol.narg P) → Type}
    (a : AdaptiveProver ambient StmtIn (Protocol.narg P) ProverOut) :
    letI : MeasurableSpace StmtIn := ⊤
    letI : MeasurableSpace (Outcome plainRoles (Protocol.narg P) ProverOut
      (fun path => StmtOut (Protocol.narg.pathEquiv path))) := ⊤
    𝒟[(world.prod (.fresh _)).experiment (V.adaptiveRun a)]
      {z | badVerdict inputRelation outputRelation (z.1, z.2.1.1) z.2.2.2} =
      Pr{let b ← world.experiment (trial V inputRelation outputRelation (messages a))}[b] := by
  let Outcome := Outcome plainRoles (Protocol.narg P) ProverOut (fun path => StmtOut
    (Protocol.narg.pathEquiv path))
  let : MeasurableSpace StmtIn := ⊤
  let : MeasurableSpace Outcome := ⊤
  let bad (z : StmtIn × Outcome) := badVerdict inputRelation outputRelation (z.1, z.2.1.1) z.2.2.2
  have hm : MeasurableSet {z | bad z} :=
    (measurable_fst (MeasurableSet.of_discrete (s := {s | inputRelation.admissible s}))).inter
      ((measurable_fst (MeasurableSet.of_discrete (s := {s | ¬ inputRelation.language s}))).inter
        (measurable_snd (MeasurableSet.of_discrete
          (s := {o : Outcome | ∃ t, o.2.2 = some t ∧ (outputRelation o.1.1).language t}))))
  rw [← prEvent_eq_evalDist _ bad (measurableSet_setOfPred.mp hm)]
  refine (prEvent_map _ bad id).symm.trans ?_
  apply congrArg (fun p : ProbComp Prop => Pr{let b ← p}[b])
  rw [LawfulFunctor.id_map, NARG.adaptiveRun_eq,
    Protocol.narg.experiment_prod world (.fresh _) PUnit.unit rfl, ← StatefulOracle.experiment_map]
  apply congrArg
  rw [_root_.map_bind, trial, messages, bind_map_left]
  apply bind_congr
  rintro ⟨stmt, p, out⟩
  simp only [map_eq_pure_bind, bind_assoc, LawfulMonad.pure_bind]
  rfl

private def ofMessages {P : Type} (a : OracleComp (unifSpec + ambient) (StmtIn × P)) :
    AdaptiveProver ambient StmtIn (Protocol.narg P) (fun _ => Unit) where
  State := P
  choose := a
  prover _ p := pure ⟨p, pure ()⟩

private theorem messages_ofMessages {P : Type} (a : OracleComp (unifSpec + ambient) (StmtIn × P)) :
    messages (ofMessages a) = a := by
  unfold messages AdaptiveProver.nargProgram ofMessages
  rw [_root_.map_bind]
  conv_rhs => rw [← _root_.bind_pure a]
  apply bind_congr
  rintro ⟨stmt, p⟩
  rfl

private theorem soundness_iff_trials {P : Type} {StmtOut : P → Type} (V : Verifier ambient StmtIn P
    StmtOut)
    (world : StatefulOracle unifSpec ambient) (counts : ℕ ⊕ ι → Prop) [DecidablePred counts]
    (inputRelation : PromiseRelation StmtIn) (outputRelation : PromiseRelation.Family P StmtOut)
      (Q : ℕ)
      (ε : ℝ≥0∞) :
    Verifier.soundness V world counts inputRelation outputRelation Q ε ↔
      ∀ a, IsQueryBoundP a counts Q →
        Pr{let b ← world.experiment (trial V inputRelation outputRelation a)}[b] ≤ ε := by
  constructor
  · intro h a ha
    have heq := messages_ofMessages a
    have hb : IsQueryBoundP (ofMessages a).nargProgram counts Q :=
      (isQueryBoundP_map_iff _ _ _).mp
        (heq.symm ▸ ha : IsQueryBoundP (messages (ofMessages a)) counts Q)
    rw [← heq, ← trial_probability]
    exact h _ ⟨_, hb⟩
  · intro h ProverOut a
    exact (trial_probability V world inputRelation outputRelation a.val).le.trans
      (h _ ((isQueryBoundP_map_iff _ _ _).mpr a.property))

/-- The verifier has soundness error zero at every query budget if, on every admissible false
input and every proof, each accepted statement in the decision's oracle support is false. -/
theorem Verifier.soundness_of_decide {P : Type} {StmtOut : P → Type} (V : Verifier ambient StmtIn P
    StmtOut)
    (world : StatefulOracle unifSpec ambient) (counts : ℕ ⊕ ι → Prop) [DecidablePred counts]
    (inputRelation : PromiseRelation StmtIn) (outputRelation : PromiseRelation.Family P StmtOut)
      (Q : ℕ)
    (h : ∀ stmt p t, inputRelation.admissible stmt → ¬ inputRelation.language stmt →
      some t ∈ support (V.decide stmt ⟨p, ()⟩ (toPlainView (Protocol.narg P) ⟨p, ()⟩)).run →
      ¬ (outputRelation p).language t) : Verifier.soundness V world counts inputRelation
        outputRelation Q 0 := by
  apply (soundness_iff_trials ..).mpr
  intro a _
  suffices zero : Pr{let b ← world.experiment (trial V inputRelation outputRelation a)}[id b]
    = 0 from
    (show prEvent _ = 0 by simpa only [LawfulFunctor.id_map] using zero).le
  apply prEvent_eq_zero_of_forall_mem_support
  intro b hb
  have hp := StatefulOracle.support_experiment_subset _ _ hb
  rw [trial, mem_support_bind_iff] at hp
  obtain ⟨x, _, hp⟩ := hp
  rw [_root_.support_map] at hp
  obtain ⟨v, hv, rfl⟩ := hp
  rintro ⟨ha, hf, t, rfl, ht⟩
  exact h x.1 x.2 t ha hf ((mem_support_liftComp_iff _ _).mp hv) ht

variable (V₁ : Verifier ambient StmtIn P₁ (fun _ => M)) (V₂ : Verifier ambient M P₂ StmtOut)
  (inputRelation : PromiseRelation StmtIn) (middle : PromiseRelation M) (outputRelation :
    PromiseRelation.Family P₂ StmtOut)

private def runFirst (a : OracleComp (unifSpec + ambient) (StmtIn × P₁ × P₂)) := do
  let x ← a
  let v ← checkProof V₁ x.1 x.2.1
  pure (x, v)

private def suffix (x : (StmtIn × P₁ × P₂) × Option M) : OracleComp (unifSpec + ambient) Prop :=
  match x.2 with
  | none => pure False
  | some m => badVerdict inputRelation (fun p : P₁ × P₂ => outputRelation p.2) x.1 <$>
      checkProof V₂ m x.1.2.2

private theorem seq_trial_eq (a : OracleComp (unifSpec + ambient) (StmtIn × P₁ × P₂)) :
    trial (Verifier.seq V₁ V₂) inputRelation (fun p => outputRelation p.2) a =
      runFirst V₁ a >>= suffix V₂ inputRelation outputRelation := by
  unfold trial runFirst
  rw [bind_assoc]
  apply bind_congr
  rintro ⟨stmt, p, q⟩
  change (badVerdict inputRelation _ _ <$> liftComp (_ >>= _) _) = _
  erw [liftComp_bind, _root_.map_bind, bind_assoc]
  apply bind_congr
  rintro (_ | m)
  · change badVerdict inputRelation (fun p : P₁ × P₂ => outputRelation p.2) (stmt, p, q) <$>
        (pure none : OracleComp (unifSpec + ambient) _) = pure False
    rw [LawfulApplicative.map_pure]
    simp [badVerdict]
  · rfl

private theorem pr_split {α : Type} (world : StatefulOracle unifSpec ambient)
    (p : OracleComp (unifSpec + ambient) α)
    (f g k : α → OracleComp (unifSpec + ambient) Prop)
    (h : ∀ x st, (x, st) ∈ support (world.experimentWithState p) →
      Pr{let b ← world.withImports.impl.run st (f x)}[b] ≤
        Pr{let b ← world.withImports.impl.run st (g x)}[b] +
        Pr{let b ← world.withImports.impl.run st (k x)}[b]) :
    Pr{let b ← world.experiment (p >>= f)}[b] ≤
      Pr{let b ← world.experiment (p >>= g)}[b] + Pr{let b ← world.experiment (p >>= k)}[b] :=
  world.prEvent_experiment_bind_le_add p f g k h

private theorem pr_stage_pure (world : StatefulOracle unifSpec ambient) (st : world.State)
    (b : Prop) :
    world.withImports.impl.run st (pure b) = pure b :=
  QueryImpl.Stateful.run_pure _ _ _

private theorem seq_of_fallback (world : StatefulOracle unifSpec ambient)
    (counts : ℕ ⊕ ι → Prop) [DecidablePred counts] (Q B : ℕ) (ε₁ ε₂ : ℝ≥0∞) (fallback : M)
    (h₁ : Verifier.soundness V₁ world counts inputRelation (.const middle P₁) Q ε₁)
    (h₂ : Verifier.soundness V₂ world counts middle outputRelation (Q + B) ε₂)
    (hadm : ∀ stmt p m, inputRelation.admissible stmt →
      ∀ st st', (some m, st') ∈ support ((simulateQ world.impl
        (V₁.decide stmt ⟨p, ()⟩ (toPlainView (Protocol.narg P₁) ⟨p, ()⟩)).run).run st) →
      middle.admissible m)
    (hcost : ∀ stmt p, IsQueryBoundP (liftComp
      (V₁.decide stmt ⟨p, ()⟩ (toPlainView (Protocol.narg P₁) ⟨p, ()⟩)).run
      (unifSpec + ambient)) counts B) :
    Verifier.soundness (Verifier.seq V₁ V₂) world counts inputRelation (fun p => outputRelation
      p.2) Q
      (ε₁ + ε₂) := by
  classical
  apply (soundness_iff_trials ..).mpr
  intro a ha
  let proj (x : StmtIn × P₁ × P₂) := (x.1, x.2.1)
  let next (z : (StmtIn × P₁ × P₂) × Option M) := (z.2.getD fallback, z.1.2.2)
  let first (z : (StmtIn × P₁ × P₂) × Option M) : OracleComp (unifSpec + ambient) Prop :=
    pure (badVerdict inputRelation (.const middle P₁) (proj z.1) z.2)
  let second (z : (StmtIn × P₁ × P₂) × Option M) :=
    badVerdict middle outputRelation (next z) <$> checkProof V₂ (next z).1 (next z).2
  have hfirst := (soundness_iff_trials ..).mp h₁ (proj <$> a)
    ((isQueryBoundP_map_iff ..).mpr ha)
  have hb : IsQueryBoundP (runFirst V₁ a) counts (Q + B) := by
    apply isQueryBoundP_bind ha
    intro x _
    change IsQueryBoundP (checkProof V₁ x.1 x.2.1 >>= fun v => pure (x, v)) counts B
    rw [← map_eq_pure_bind, isQueryBoundP_map_iff]
    exact hcost _ _
  have hsecond := (soundness_iff_trials ..).mp h₂ (next <$> runFirst V₁ a)
    ((isQueryBoundP_map_iff ..).mpr hb)
  have eq₁ : trial V₁ inputRelation (.const middle P₁) (proj <$> a) = runFirst V₁ a >>= first := by
    simp only [trial, runFirst, first, proj, bind_assoc, LawfulMonad.pure_bind,
      map_eq_pure_bind]
  rw [eq₁] at hfirst
  change Pr{let b ← world.experiment ((next <$> runFirst V₁ a) >>= _)}[b] ≤ ε₂ at hsecond
  rw [bind_map_left] at hsecond
  rw [seq_trial_eq]
  refine (pr_split world (runFirst V₁ a) _ first second ?_).trans (add_le_add hfirst hsecond)
  rintro ⟨⟨stmt, p, q⟩, v⟩ st hv
  cases v with
  | none =>
    simp only [suffix, QueryImpl.Stateful.run_pure, prEvent_pure_prop, ite_false, zero_le]
  | some m =>
    rw [StatefulOracle.experimentWithState, mem_support_bind_iff] at hv
    obtain ⟨init, _, hv⟩ := hv
    rw [runFirst, QueryImpl.Stateful.runState_bind, mem_support_bind_iff] at hv
    obtain ⟨⟨x, before⟩, _, hv⟩ := hv
    change _ ∈ support (world.withImports.impl.runState before (_ >>= _)) at hv
    rw [QueryImpl.Stateful.runState_bind, mem_support_bind_iff] at hv
    obtain ⟨⟨v, after⟩, hdecision, hv⟩ := hv
    change _ ∈ support (pure ((x, v), after) : ProbComp _) at hv
    rw [mem_support_pure_iff] at hv
    cases hv
    rw [checkProof] at hdecision
    change _ ∈ support ((simulateQ (unifSpec.passthrough + world.impl) (liftComp _ _)).run before)
      at hdecision
    simp only [QueryImpl.passthrough_add, QueryImpl.simulateQ_add_liftComp_right] at hdecision
    by_cases hf : inputRelation.admissible stmt ∧ ¬ inputRelation.language stmt
    · by_cases ht : middle.language m
      · have hb₁ : badVerdict inputRelation (.const middle P₁) (stmt, p) (some m) :=
          ⟨hf.1, hf.2, m, rfl, ht⟩
        exact (prEvent_le_one _).trans (le_add_of_le_left (by
          change 1 ≤ prEvent (world.withImports.impl.run st (pure (badVerdict inputRelation
            (.const middle P₁) (stmt, p) (some m))))
          rw [pr_stage_pure, prEvent_pure_prop]
          simp [hb₁]))
      · have admissible := hadm stmt p m hf.1 before st hdecision
        apply le_add_of_le_right
        simp only [suffix, second, next, Option.getD_some, QueryImpl.Stateful.run,
          simulateQ_map, StateT.run'_map']
        exact prEvent_mono _ _ _ fun _ h => ⟨admissible, ht, h.2.2⟩
    · simp only [suffix, QueryImpl.Stateful.run, simulateQ_map, StateT.run'_map']
      exact (prEvent_eq_zero_of_forall_not _ _ fun _ h => hf ⟨h.1, h.2.1⟩).le.trans zero_le

/-- The soundness errors add when the first output relation and the second input promise are
compatible. On admissible inputs, every accepted middle statement must satisfy the second
input promise. This condition uses the first decision interpreted from each shared world state.
The adversary for the second verifier spends at most `Q` queries on the two proofs and at most
`B` on the first decision. -/
theorem Verifier.soundness_seq_of_admissible (world : StatefulOracle unifSpec ambient)
    (counts : ℕ ⊕ ι → Prop) [DecidablePred counts] (Q B : ℕ) (ε₁ ε₂ : ℝ≥0∞)
    (h₁ : Verifier.soundness V₁ world counts inputRelation (.const middle P₁) Q ε₁)
    (h₂ : Verifier.soundness V₂ world counts middle outputRelation (Q + B) ε₂)
    (hadm : ∀ stmt p m, inputRelation.admissible stmt →
      ∀ st st', (some m, st') ∈ support ((simulateQ world.impl
        (V₁.decide stmt ⟨p, ()⟩ (toPlainView (Protocol.narg P₁) ⟨p, ()⟩)).run).run st) →
      middle.admissible m)
    (hcost : ∀ stmt p, IsQueryBoundP (liftComp
      (V₁.decide stmt ⟨p, ()⟩ (toPlainView (Protocol.narg P₁) ⟨p, ()⟩)).run
      (unifSpec + ambient)) counts B) :
    Verifier.soundness (Verifier.seq V₁ V₂) world counts inputRelation (fun p => outputRelation
      p.2) Q
      (ε₁ + ε₂) := by
  classical
  by_cases hm : Nonempty M
  · exact seq_of_fallback V₁ V₂ inputRelation middle outputRelation world counts Q B ε₁ ε₂
      (Classical.choice hm) h₁ h₂ hadm hcost
  · have hz := Verifier.soundness_of_decide (Verifier.seq V₁ V₂) world counts inputRelation
        (fun p : P₁ × P₂ => outputRelation p.2) Q (by
          intro stmt p t _ _ ht
          change some t ∈ support (_ >>= _) at ht
          erw [mem_support_bind_iff] at ht
          obtain ⟨(_ | m), _, ht⟩ := ht
          · change some t ∈ support (pure none : OracleComp ambient _) at ht
            rw [mem_support_pure_iff] at ht
            cases ht
          · exact (hm ⟨m⟩).elim)
    intro ProverOut adv
    exact (hz ProverOut adv).trans zero_le

end Interactive.NARG
