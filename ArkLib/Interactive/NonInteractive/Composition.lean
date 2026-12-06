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
  {ProverOut₁ : Generic.Transcript plainRoles (Protocol.narg P₁) → Type}
  {ProverOut₂ : Generic.Transcript plainRoles (Protocol.narg P₂) → Type}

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

private def badVerdict {P : Type} {StmtOut : P → Type} (inputLanguage : Set StmtIn)
    (outputLanguage : (proof : P) → Set (StmtOut proof)) (x : StmtIn × P) (v : Option
      (StmtOut x.2)) :=
  x.1 ∉ inputLanguage ∧ ∃ t, v = some t ∧ t ∈ outputLanguage x.2

private def trial {P : Type} {StmtOut : P → Type} (V : Verifier ambient StmtIn P StmtOut)
    (inputLanguage : Set StmtIn) (outputLanguage : (proof : P) → Set (StmtOut proof))
    (a : OracleComp (unifSpec + ambient) (StmtIn × P)) : OracleComp (unifSpec + ambient) Prop := do
  let x ← a
  badVerdict inputLanguage outputLanguage x <$> checkProof V x.1 x.2

private def messages {P : Type} {ProverOut : Generic.Transcript plainRoles (Protocol.narg P) → Type}
    (a : AdaptiveProver ambient StmtIn (Protocol.narg P) ProverOut) :=
  (fun z => (z.1, z.2.1)) <$> a.nargProgram

private theorem trial_probability {P : Type} {StmtOut : P → Type} (V : Verifier ambient StmtIn P
    StmtOut)
    (world : StatefulOracle unifSpec ambient) (inputLanguage : Set StmtIn)
    (outputLanguage : (proof : P) → Set (StmtOut proof))
    {ProverOut : Generic.Transcript plainRoles (Protocol.narg P) → Type}
    (a : AdaptiveProver ambient StmtIn (Protocol.narg P) ProverOut) :
    letI : MeasurableSpace StmtIn := ⊤
    letI : MeasurableSpace (Outcome plainRoles (Protocol.narg P) ProverOut
      (fun path => StmtOut (Protocol.narg.pathEquiv path))) := ⊤
    𝒟[(world.prod (.fresh _)).experiment (V.adaptiveRun a)]
      {(stmt, ⟨transcript, _, decision⟩) : StmtIn × Outcome plainRoles (Protocol.narg P)
          ProverOut (fun path => StmtOut (Protocol.narg.pathEquiv path)) |
        badVerdict inputLanguage outputLanguage (stmt, transcript.1) decision} =
      Pr{let b ← world.experiment (trial V inputLanguage outputLanguage (messages a))}[b] := by
  let Outcome := Outcome plainRoles (Protocol.narg P) ProverOut (fun path => StmtOut
    (Protocol.narg.pathEquiv path))
  let : MeasurableSpace StmtIn := ⊤
  let : MeasurableSpace Outcome := ⊤
  let bad (z : StmtIn × Outcome) := badVerdict inputLanguage outputLanguage (z.1, z.2.1.1) z.2.2.2
  have hm : MeasurableSet {z | bad z} :=
    (measurable_fst (MeasurableSet.of_discrete (s := {s | s ∉ inputLanguage}))).inter
      (measurable_snd (MeasurableSet.of_discrete
        (s := {o : Outcome | ∃ t, o.2.2 = some t ∧ t ∈ outputLanguage o.1.1})))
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
    (inputLanguage : Set StmtIn) (outputLanguage : (proof : P) → Set (StmtOut proof))
      (Q : ℕ)
      (ε : ℝ≥0∞) :
    Verifier.soundness V world counts inputLanguage outputLanguage Q ε ↔
      ∀ a, IsQueryBoundP a counts Q →
        Pr{let b ← world.experiment (trial V inputLanguage outputLanguage a)}[b] ≤ ε := by
  constructor
  · intro h a ha
    have heq := messages_ofMessages a
    have hb : IsQueryBoundP (ofMessages a).nargProgram counts Q :=
      (isQueryBoundP_map_iff _ _ _).mp
        (heq.symm ▸ ha : IsQueryBoundP (messages (ofMessages a)) counts Q)
    rw [← heq, ← trial_probability]
    exact h _ ⟨_, hb⟩
  · intro h ProverOut a
    exact (trial_probability V world inputLanguage outputLanguage a.val).le.trans
      (h _ ((isQueryBoundP_map_iff _ _ _).mpr a.property))

/-- The verifier has soundness error zero at every query budget if, for every statement outside
the input language and every proof, each accepted statement in the decision's oracle support
lies outside the output language. -/
theorem Verifier.soundness_of_decide {P : Type} {StmtOut : P → Type} (V : Verifier ambient StmtIn P
    StmtOut)
    (world : StatefulOracle unifSpec ambient) (counts : ℕ ⊕ ι → Prop) [DecidablePred counts]
    (inputLanguage : Set StmtIn) (outputLanguage : (proof : P) → Set (StmtOut proof))
      (Q : ℕ)
    (h : ∀ stmt ∉ inputLanguage, ∀ p t,
      some t ∈ support (V.decide stmt ⟨p, ()⟩ (toPlainView (Protocol.narg P) ⟨p, ()⟩)).run →
      t ∉ outputLanguage p) : Verifier.soundness V world counts inputLanguage
        outputLanguage Q 0 := by
  apply (soundness_iff_trials ..).mpr
  intro a _
  suffices zero : Pr{let b ← world.experiment (trial V inputLanguage outputLanguage a)}[id b]
    = 0 from
    (show prEvent _ = 0 by simpa only [LawfulFunctor.id_map] using zero).le
  apply prEvent_eq_zero_of_forall_mem_support
  intro b hb
  have hp := StatefulOracle.support_experiment_subset _ _ hb
  rw [trial, mem_support_bind_iff] at hp
  obtain ⟨x, _, hp⟩ := hp
  rw [_root_.support_map] at hp
  obtain ⟨v, hv, rfl⟩ := hp
  rintro ⟨hf, t, rfl, ht⟩
  exact h x.1 hf x.2 t ((mem_support_liftComp_iff _ _).mp hv) ht

variable (V₁ : Verifier ambient StmtIn P₁ (fun _ => M)) (V₂ : Verifier ambient M P₂ StmtOut)
  (inputLanguage : Set StmtIn) (middleLanguage : Set M)
  (outputLanguage : (proof : P₂) → Set (StmtOut proof))

private def runFirst (a : OracleComp (unifSpec + ambient) (StmtIn × P₁ × P₂)) := do
  let x ← a
  let v ← checkProof V₁ x.1 x.2.1
  pure (x, v)

private def suffix (x : (StmtIn × P₁ × P₂) × Option M) : OracleComp (unifSpec + ambient) Prop :=
  match x.2 with
  | none => pure False
  | some m => badVerdict inputLanguage (fun p : P₁ × P₂ => outputLanguage p.2) x.1 <$>
      checkProof V₂ m x.1.2.2

private theorem seq_trial_eq (a : OracleComp (unifSpec + ambient) (StmtIn × P₁ × P₂)) :
    trial (Verifier.seq V₁ V₂) inputLanguage (fun p => outputLanguage p.2) a =
      runFirst V₁ a >>= suffix V₂ inputLanguage outputLanguage := by
  unfold trial runFirst
  rw [bind_assoc]
  apply bind_congr
  rintro ⟨stmt, p, q⟩
  change (badVerdict inputLanguage _ _ <$> liftComp (_ >>= _) _) = _
  erw [liftComp_bind, _root_.map_bind, bind_assoc]
  apply bind_congr
  rintro (_ | m)
  · change badVerdict inputLanguage (fun p : P₁ × P₂ => outputLanguage p.2) (stmt, p, q) <$>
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
    (h₁ : Verifier.soundness V₁ world counts inputLanguage (fun _ => middleLanguage) Q ε₁)
    (h₂ : Verifier.soundness V₂ world counts middleLanguage outputLanguage (Q + B) ε₂)
    (hcost : ∀ stmt p, IsQueryBoundP (liftComp
      (V₁.decide stmt ⟨p, ()⟩ (toPlainView (Protocol.narg P₁) ⟨p, ()⟩)).run
      (unifSpec + ambient)) counts B) :
    Verifier.soundness (Verifier.seq V₁ V₂) world counts inputLanguage (fun p => outputLanguage
      p.2) Q
      (ε₁ + ε₂) := by
  classical
  apply (soundness_iff_trials ..).mpr
  intro a ha
  let proj (x : StmtIn × P₁ × P₂) := (x.1, x.2.1)
  let next (z : (StmtIn × P₁ × P₂) × Option M) := (z.2.getD fallback, z.1.2.2)
  let first (z : (StmtIn × P₁ × P₂) × Option M) : OracleComp (unifSpec + ambient) Prop :=
    pure (badVerdict inputLanguage (fun _ => middleLanguage) (proj z.1) z.2)
  let second (z : (StmtIn × P₁ × P₂) × Option M) :=
    badVerdict middleLanguage outputLanguage (next z) <$> checkProof V₂ (next z).1 (next z).2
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
  have eq₁ : trial V₁ inputLanguage (fun _ => middleLanguage) (proj <$> a) = runFirst V₁ a >>=
    first := by
    simp only [trial, runFirst, first, proj, bind_assoc, LawfulMonad.pure_bind,
      map_eq_pure_bind]
  rw [eq₁] at hfirst
  change Pr{let b ← world.experiment ((next <$> runFirst V₁ a) >>= _)}[b] ≤ ε₂ at hsecond
  rw [bind_map_left] at hsecond
  rw [seq_trial_eq]
  refine (pr_split world (runFirst V₁ a) _ first second ?_).trans (add_le_add hfirst hsecond)
  rintro ⟨⟨stmt, p, q⟩, v⟩ st _
  cases v with
  | none =>
    simp only [suffix, QueryImpl.Stateful.run_pure, prEvent_pure_prop, ite_false, zero_le]
  | some m =>
    by_cases hf : stmt ∉ inputLanguage
    · by_cases ht : m ∈ middleLanguage
      · have hb₁ : badVerdict inputLanguage (fun _ => middleLanguage) (stmt, p) (some m) :=
          ⟨hf, m, rfl, ht⟩
        exact (prEvent_le_one _).trans (le_add_of_le_left (by
          change 1 ≤ prEvent (world.withImports.impl.run st (pure (badVerdict inputLanguage
            (fun _ => middleLanguage) (stmt, p) (some m))))
          rw [pr_stage_pure, prEvent_pure_prop]
          simp [hb₁]))
      · apply le_add_of_le_right
        simp only [suffix, second, next, Option.getD_some, QueryImpl.Stateful.run,
          simulateQ_map, StateT.run'_map']
        exact prEvent_mono _ _ _ fun _ h => ⟨ht, h.2⟩
    · simp only [suffix, QueryImpl.Stateful.run, simulateQ_map, StateT.run'_map']
      exact (prEvent_eq_zero_of_forall_not _ _ fun _ h => hf h.1).le.trans zero_le

/-- Sequential composition adds the soundness errors. The first bound applies when the
intermediate statement is in the middle language, and the second applies when it is outside.
The adversary for the second verifier spends at most `Q` queries on the two proofs and at most
`B` on the first decision. -/
theorem Verifier.soundness_seq (world : StatefulOracle unifSpec ambient)
    (counts : ℕ ⊕ ι → Prop) [DecidablePred counts] (Q B : ℕ) (ε₁ ε₂ : ℝ≥0∞)
    (h₁ : Verifier.soundness V₁ world counts inputLanguage (fun _ => middleLanguage) Q ε₁)
    (h₂ : Verifier.soundness V₂ world counts middleLanguage outputLanguage (Q + B) ε₂)
    (hcost : ∀ stmt p, IsQueryBoundP (liftComp
      (V₁.decide stmt ⟨p, ()⟩ (toPlainView (Protocol.narg P₁) ⟨p, ()⟩)).run
      (unifSpec + ambient)) counts B) :
    Verifier.soundness (Verifier.seq V₁ V₂) world counts inputLanguage (fun p => outputLanguage
      p.2) Q
      (ε₁ + ε₂) := by
  classical
  by_cases hm : Nonempty M
  · exact seq_of_fallback V₁ V₂ inputLanguage middleLanguage outputLanguage world counts Q B ε₁ ε₂
      (Classical.choice hm) h₁ h₂ hcost
  · have hz := Verifier.soundness_of_decide (Verifier.seq V₁ V₂) world counts inputLanguage
        (fun p : P₁ × P₂ => outputLanguage p.2) Q (by
          intro stmt _ p t ht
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
