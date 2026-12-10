/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Onyeka Obi
-/
module

public import ArkLib.Interactive.NonInteractive.Composition

/-!
# Helpers for sequential knowledge soundness of non-interactive reductions

This file defines the sequential straight-line extractor `Verifier.seqExtractor`, the component
adversaries `seqAdv₁` and `seqAdv₂`, the instrumented extraction game `seqGameI`, and the program
equivalences and query-budget bounds used to prove sequential knowledge soundness in
`ArkLib.Interactive.NonInteractive.Composition.KnowledgeSoundness`.
-/

@[expose] public section

namespace Interactive.NARG

open PFunctor FreeM OracleSpec OracleComp MeasureTheory
open scoped ENNReal

variable {ι StmtIn M P₁ P₂ WitIn WitMid : Type} {ambient : OracleSpec ι}

variable (V₁ : Verifier ambient StmtIn P₁ M)
  (V₂ : Verifier ambient M P₂ Unit)

/-- The sequential straight-line extractor. It replays `V₁` with logging to split the
verifier query log and run `E₂` and `E₁` in sequence. -/
def Verifier.seqExtractor
    {ProverOut₁ WitOut₁ : Transcript (Protocol.narg P₁) → Type}
    (D₁ : StmtIn → Extractor.OutputDecoder (roles := plainRoles) (ProverOut := ProverOut₁)
      (WitOut := WitOut₁) M WitMid)
    (E₁ : Extractor.StraightLine ambient (Protocol.narg P₁) StmtIn WitIn WitOut₁)
    (E₂ : Extractor.StraightLine ambient (Protocol.narg P₂) M WitMid (fun _tr ↦ Unit)) :
    Extractor.StraightLine ambient (Protocol.narg (P₁ × P₂)) StmtIn WitIn
      (fun _tr ↦ Unit) :=
  fun stmt tr _out pl vl ↦ do
    let r ← OptionT.lift (simulateQ
      (QueryImpl.ofLift ambient (OracleComp (unifSpec + ambient))).withLogging
      (V₁.verify stmt ⟨tr.1.1, ()⟩).run).run
    let m ← OptionT.mk (pure r.1)
    let w ← E₂ m ⟨tr.1.2, ()⟩ () (pl ++ vl.take r.2.length) (vl.drop r.2.length)
    E₁ stmt ⟨tr.1.1, ()⟩ ((D₁ stmt).convert ⟨tr.1.1, ()⟩ m w) (pl ++ vl) r.2

/-- Check a single proof under `unifSpec + ambient`. -/
def checkProofS {P StmtOut : Type} (V : Verifier ambient StmtIn P StmtOut)
    (stmt : StmtIn) (p : P) : OracleComp (unifSpec + ambient) (Option StmtOut) :=
  liftComp (V.verify stmt ⟨p, ()⟩).run (unifSpec + ambient)

/-- Run a composite proof generator and check the first proof. -/
def runFirstS (a : OracleComp (unifSpec + ambient) (StmtIn × P₁ × P₂)) :
    OracleComp (unifSpec + ambient) ((StmtIn × P₁ × P₂) × Option M) := do
  let x ← a
  let v ← checkProofS V₁ x.1 x.2.1
  pure (x, v)

/-- The constant unit decoder used by `Verifier.proofKnowledgeSoundnessWith`. -/
def proofDecoder (P : Type) : StmtIn → Extractor.OutputDecoder (roles := plainRoles)
    (ProverOut := fun _tr : Transcript (Protocol.narg P) ↦ Unit)
    (WitOut := fun _tr ↦ Unit) Unit Unit :=
  fun _s ↦ ⟨fun _tr _o ↦ some (), fun _obs _t _h ↦ some (), fun _tr _t _w ↦ ()⟩

/-- Adversary for `V₂`: run the composite prover, then `V₁`, returning `m₀` when `V₁`
rejects. -/
def seqAdv₂ (m₀ : M)
    (adv : AdaptiveProver ambient StmtIn (Protocol.narg (P₁ × P₂)) (fun _tr ↦ Unit)) :
    AdaptiveProver ambient M (Protocol.narg P₂) (fun _tr ↦ Unit) where
  State := P₂
  choose := (fun z ↦ (z.2.getD m₀, z.1.2.2)) <$>
    runFirstS V₁ ((fun z ↦ (z.1, z.2.1)) <$> adv.nargProgram)
  prover _m p := pure ⟨p, pure ()⟩

/-- Adversary for `V₁`: run the composite prover, `V₁`, `V₂`, and `E₂` with their logs.
`enc` produces a prover output for the witness from `E₂`, and `(p₀, o₀)` is the fallback. -/
def seqAdv₁ {ProverOut₁ : Transcript (Protocol.narg P₁) → Type}
    (E₂ : Extractor.StraightLine ambient (Protocol.narg P₂) M WitMid (fun _tr ↦ Unit))
    (enc : ∀ (_stmt : StmtIn) (tr : Transcript (Protocol.narg P₁)), M → WitMid → ProverOut₁ tr)
    (p₀ : P₁) (o₀ : ProverOut₁ ⟨p₀, ()⟩)
    (adv : AdaptiveProver ambient StmtIn (Protocol.narg (P₁ × P₂)) (fun _tr ↦ Unit)) :
    AdaptiveProver ambient StmtIn (Protocol.narg P₁) ProverOut₁ where
  State := (p : P₁) × ProverOut₁ ⟨p, ()⟩
  choose := do
    let (z, log) ← adv.nargProgram.withQueryLog
    let (v₁, vl₁) ← liftComp (V₁.verify z.1 ⟨z.2.1.1, ()⟩).run.withQueryLog (unifSpec + ambient)
    v₁.elim (pure (z.1, ⟨p₀, o₀⟩)) fun m ↦ do
      let (v₂, vl₂) ← liftComp (V₂.verify m ⟨z.2.1.2, ()⟩).run.withQueryLog (unifSpec + ambient)
      if v₂.isSome then do
        let w ← (E₂ m ⟨z.2.1.2, ()⟩ () (log.publicQueries ++ vl₁) vl₂).run
        pure (z.1, w.elim ⟨p₀, o₀⟩ fun w ↦ ⟨z.2.1.1, enc z.1 ⟨z.2.1.1, ()⟩ m w⟩)
      else pure (z.1, ⟨p₀, o₀⟩)
  prover _stmt s := pure ⟨s.1, pure s.2⟩

/-- The instrumented sequential extractor. It gives the middle statement `m` of the replay, the
witness `w` of `E₂` and the result of `E₁`. -/
def Verifier.seqExtractorI
    {ProverOut₁ WitOut₁ : Transcript (Protocol.narg P₁) → Type}
    (D₁ : StmtIn → Extractor.OutputDecoder (roles := plainRoles) (ProverOut := ProverOut₁)
      (WitOut := WitOut₁) M WitMid)
    (E₁ : Extractor.StraightLine ambient (Protocol.narg P₁) StmtIn WitIn WitOut₁)
    (E₂ : Extractor.StraightLine ambient (Protocol.narg P₂) M WitMid (fun _tr ↦ Unit)) :
    Extractor.StraightLine ambient (Protocol.narg (P₁ × P₂)) StmtIn
      (M × Option (WitMid × Option WitIn)) (fun _tr ↦ Unit) :=
  fun stmt tr _out pl vl ↦ do
    let r ← OptionT.lift (simulateQ
      (QueryImpl.ofLift ambient (OracleComp (unifSpec + ambient))).withLogging
      (V₁.verify stmt ⟨tr.1.1, ()⟩).run).run
    let m ← OptionT.mk (pure r.1)
    let w ← OptionT.lift
      (E₂ m ⟨tr.1.2, ()⟩ () (pl ++ vl.take r.2.length) (vl.drop r.2.length)).run
    let x : Option (WitMid × Option WitIn) ←
      OptionT.lift (w.elim (pure none) fun w ↦ (fun x ↦ some (w, x)) <$>
        (E₁ stmt ⟨tr.1.1, ()⟩ ((D₁ stmt).convert ⟨tr.1.1, ()⟩ m w) (pl ++ vl) r.2).run)
    pure (m, x)

/-- Remove the instrumented part of a game result. -/
def projI {O : Type}
    (z : StmtIn × O × Option (M × Option (WitMid × Option WitIn))) :
    StmtIn × O × Option WitIn :=
  (z.1, z.2.1, z.2.2.bind fun y ↦ y.2.bind Prod.snd)

/-- The bad event of `knowledgeSoundnessWith` on a result of `extractionProgram`. -/
def ksBad {P StmtOut DecodedWit : Type}
    {ProverOut WitOut : Transcript (Protocol.narg P) → Type}
    (inputRelation : Set (StmtIn × WitIn)) (outputRelation : Set (StmtOut × DecodedWit))
    (D : StmtIn → Extractor.OutputDecoder (roles := plainRoles) (ProverOut := ProverOut)
      (WitOut := WitOut) StmtOut DecodedWit)
    (z : StmtIn × Outcome plainRoles (Protocol.narg P) ProverOut StmtOut × Option WitIn) :
    Prop :=
  ((D z.1).judgement).valid outputRelation z.2.1 ∧
    ∀ wit ∈ z.2.2, (z.1, wit) ∉ inputRelation

/-- Event of the `h₂` side: `E₂` gives no valid witness for the accepted middle statement `m`. -/
def event₂ {O : Type} (middleRelation : Set (M × WitMid))
    (z : StmtIn × O × Option (M × Option (WitMid × Option WitIn))) :
    Prop :=
  ∃ y ∈ z.2.2, ∀ u ∈ y.2, (y.1, u.1) ∉ middleRelation

/-- Event of the `h₁` side: the witness of `E₂` is valid for `m` and `E₁` gives no valid
witness for the input statement. -/
def event₁ {O : Type} (inputRelation : Set (StmtIn × WitIn))
    (middleRelation : Set (M × WitMid))
    (z : StmtIn × O × Option (M × Option (WitMid × Option WitIn))) :
    Prop :=
  ∃ y ∈ z.2.2, ∃ u ∈ y.2, (y.1, u.1) ∈ middleRelation ∧
    ∀ wit ∈ u.2, (z.1, wit) ∉ inputRelation

/-- The composite game as a plain program (`Logged.lean`: `adaptiveExtractionGame_eq`). -/
def seqGame
    {ProverOut₁ WitOut₁ : Transcript (Protocol.narg P₁) → Type}
    (D₁ : StmtIn → Extractor.OutputDecoder (roles := plainRoles) (ProverOut := ProverOut₁)
      (WitOut := WitOut₁) M WitMid)
    (E₁ : Extractor.StraightLine ambient (Protocol.narg P₁) StmtIn WitIn WitOut₁)
    (E₂ : Extractor.StraightLine ambient (Protocol.narg P₂) M WitMid (fun _tr ↦ Unit))
    (adv : AdaptiveProver ambient StmtIn (Protocol.narg (P₁ × P₂)) (fun _tr ↦ Unit)) :=
  extractionProgram (Verifier.seq V₁ V₂) (fun stmt ↦ (proofDecoder (P₁ × P₂) stmt).reader)
    (Verifier.seqExtractor V₁ D₁ E₁ E₂) adv

/-- The instrumented composite game: `seqGame` with `Verifier.seqExtractorI`. -/
def seqGameI
    {ProverOut₁ WitOut₁ : Transcript (Protocol.narg P₁) → Type}
    (D₁ : StmtIn → Extractor.OutputDecoder (roles := plainRoles) (ProverOut := ProverOut₁)
      (WitOut := WitOut₁) M WitMid)
    (E₁ : Extractor.StraightLine ambient (Protocol.narg P₁) StmtIn WitIn WitOut₁)
    (E₂ : Extractor.StraightLine ambient (Protocol.narg P₂) M WitMid (fun _tr ↦ Unit))
    (adv : AdaptiveProver ambient StmtIn (Protocol.narg (P₁ × P₂)) (fun _tr ↦ Unit)) :=
  extractionProgram (Verifier.seq V₁ V₂) (fun stmt ↦ (proofDecoder (P₁ × P₂) stmt).reader)
    (Verifier.seqExtractorI V₁ D₁ E₁ E₂) adv

/-- The probability of the extraction failure set in the adaptive experiment equals the
probability of `ksBad` in `extractionProgram`. -/
theorem ksBad_mass {P StmtOut DecodedWit : Type}
    {ProverOut WitOut : Transcript (Protocol.narg P) → Type}
    (inputRelation : Set (StmtIn × WitIn))
    (V : Verifier ambient StmtIn P StmtOut) (world : StatefulOracle unifSpec ambient)
    (outputRelation : Set (StmtOut × DecodedWit))
    (D : StmtIn → Extractor.OutputDecoder (roles := plainRoles) (ProverOut := ProverOut)
      (WitOut := WitOut) StmtOut DecodedWit)
    (E : Extractor.StraightLine ambient (Protocol.narg P) StmtIn WitIn WitOut)
    (adv : AdaptiveProver ambient StmtIn (Protocol.narg P) ProverOut) :
    letI : MeasurableSpace
      (StmtIn × Outcome plainRoles (Protocol.narg P) ProverOut StmtOut × Option WitIn) := ⊤
    𝒟[(world.prod (.fresh _)).experiment
      (V.adaptiveExtractionGame (fun stmt ↦ (D stmt).reader) E adv)]
        {z | ksBad inputRelation outputRelation D z} =
      Pr{let b ← world.experiment (ksBad inputRelation outputRelation D <$>
        extractionProgram V (fun stmt ↦ (D stmt).reader) E adv)}[b] := by
  let : MeasurableSpace
    (StmtIn × Outcome plainRoles (Protocol.narg P) ProverOut StmtOut × Option WitIn) := ⊤
  have hm : MeasurableSet {z | ksBad inputRelation outputRelation D z} :=
    MeasurableSpace.measurableSet_top
  rw [← prEvent_eq_evalDist _ (ksBad inputRelation outputRelation D)
    (measurableSet_setOfPred.mp hm)]
  refine (prEvent_map _ (ksBad inputRelation outputRelation D) id).symm.trans ?_
  apply congrArg (fun p : ProbComp Prop ↦ Pr{let b ← p}[b])
  rw [LawfulFunctor.id_map, NARG.adaptiveExtractionGame_eq,
    Protocol.narg.experiment_prod world (.fresh _) PUnit.unit rfl]
  exact (StatefulOracle.experiment_map world _ _).symm

/-- The observation of the extraction program is the logged run with a discarded extractor
tail. Helper for part (a) of `knowledgeSoundnessWith`. -/
theorem extractionProgram_observation {P StmtOut DecodedWit : Type}
    {ProverOut WitOut : Transcript (Protocol.narg P) → Type}
    (V : Verifier ambient StmtIn P StmtOut)
    (D : StmtIn → Extractor.OutputDecoder (roles := plainRoles) (ProverOut := ProverOut)
      (WitOut := WitOut) StmtOut DecodedWit)
    (E : Extractor.StraightLine ambient (Protocol.narg P) StmtIn WitIn WitOut)
    (adv : AdaptiveProver ambient StmtIn (Protocol.narg P) ProverOut) :
    ExtractionInterface.observation <$>
    extractionProgram V (fun stmt ↦ (D stmt).reader) E adv =
    ((do
      let (z, log) ← adv.nargProgram.withQueryLog
      let tr : Transcript (Protocol.narg P) := ⟨z.2.1, ()⟩
      let (verdict, decision) ← liftComp (V.verify z.1 tr).run.withQueryLog (unifSpec + ambient)
      pure ((z.1, (⟨tr, z.2.2, verdict⟩ : Outcome plainRoles (Protocol.narg P) ProverOut
        StmtOut)), log, decision)) :
      OracleComp (unifSpec + ambient) _) >>= fun y ↦
      (fun _wit ↦ y.1) <$> ((match h : y.1.2.2.2 with
        | none => pure none
        | some t => ((D y.1.1).reader y.1.2 t h).elim (pure none) fun out ↦
            (E y.1.1 y.1.2.1 out y.2.1.publicQueries y.2.2).run) :
        OracleComp (unifSpec + ambient) (Option WitIn)) := by
  unfold extractionProgram
  rw [_root_.map_bind, bind_assoc]
  refine bind_congr fun y ↦ ?_
  rcases y with ⟨⟨stmt, pf, pout⟩, log⟩
  dsimp only
  rw [_root_.map_bind, bind_assoc]
  refine bind_congr fun w ↦ ?_
  rcases w with ⟨verdict, decision⟩
  dsimp only
  cases verdict <;>
    (simp only [LawfulMonad.pure_bind, LawfulApplicative.map_pure,
      LawfulMonad.bind_pure_comp, Functor.map_map]; rfl)

/-- The observation of the adaptive extraction experiment has the distribution of the adaptive
run. This is part (a) of `knowledgeSoundnessWith`. -/
theorem Verifier.adaptiveExtractionGame_observation {P StmtOut DecodedWit : Type}
    {ProverOut WitOut : Transcript (Protocol.narg P) → Type}
    (V : Verifier ambient StmtIn P StmtOut) (world : StatefulOracle unifSpec ambient)
    (D : StmtIn → Extractor.OutputDecoder (roles := plainRoles) (ProverOut := ProverOut)
      (WitOut := WitOut) StmtOut DecodedWit)
    (E : Extractor.StraightLine ambient (Protocol.narg P) StmtIn WitIn WitOut)
    (adv : AdaptiveProver ambient StmtIn (Protocol.narg P) ProverOut) :
    letI : MeasurableSpace (StmtIn × Outcome plainRoles (Protocol.narg P) ProverOut StmtOut) := ⊤
    letI : MeasurableSpace
      (StmtIn × Outcome plainRoles (Protocol.narg P) ProverOut StmtOut × Option WitIn) := ⊤
    @Measure.map _ _ ⊤ ⊤ ExtractionInterface.observation
      𝒟[(world.prod (.fresh _)).experiment
        (V.adaptiveExtractionGame (fun stmt ↦ (D stmt).reader) E adv)] =
      𝒟[(world.prod (.fresh _)).experiment (V.adaptiveRun adv)] := by
  let : MeasurableSpace (StmtIn × Outcome plainRoles (Protocol.narg P) ProverOut StmtOut) := ⊤
  let : MeasurableSpace
    (StmtIn × Outcome plainRoles (Protocol.narg P) ProverOut StmtOut × Option WitIn) := ⊤
  rw [← evalDist_map _ measurable_from_top,
    NARG.adaptiveExtractionGame_eq, NARG.adaptiveRun_eq,
    Protocol.narg.experiment_prod world (.fresh _) PUnit.unit rfl,
    Protocol.narg.experiment_prod world (.fresh _) PUnit.unit rfl]
  refine EvalDistEq.evalDist_eq ?_
  simp only [StatefulOracle.experiment, StatefulOracle.runGame, _root_.map_bind]
  refine EvalDistEq.bind_right (m := ProbComp) _ fun st ↦ ?_
  have hgame := extractionProgram_observation V D E adv
  have hmap : ∀ H : QueryImpl (unifSpec + ambient) (StateT world.State ProbComp),
      ExtractionInterface.observation <$>
        (simulateQ H (extractionProgram V (fun stmt ↦ (D stmt).reader) E adv)).run' st =
        (simulateQ H (ExtractionInterface.observation <$>
          extractionProgram V (fun stmt ↦ (D stmt).reader) E adv)).run' st := by
    intro H
    simp only [simulateQ_map, StateT.run'_eq, StateT.run_map, Functor.map_map]
  rw [hmap, hgame]
  refine (run'_bind_map_const _ _ _ _ st).trans ?_
  have hrun : Prod.fst <$> ((do
        let (z, log) ← adv.nargProgram.withQueryLog
        let tr : Transcript (Protocol.narg P) := ⟨z.2.1, ()⟩
        let (verdict, decision) ← liftComp (V.verify z.1 tr).run.withQueryLog (unifSpec + ambient)
        pure ((z.1, (⟨tr, z.2.2, verdict⟩ : Outcome plainRoles (Protocol.narg P) ProverOut
          StmtOut)), log, decision)) :
        OracleComp (unifSpec + ambient) _) =
      ((do
        let (stmt, ⟨pf, pout⟩) ← adv.nargProgram
        let tr : Transcript (Protocol.narg P) := ⟨pf, ()⟩
        let v ← liftComp (V.verify stmt tr).run (unifSpec + ambient)
        pure (stmt, (⟨tr, pout, v⟩ : Outcome plainRoles (Protocol.narg P) ProverOut StmtOut))) :
        OracleComp (unifSpec + ambient) _) := by
    rw [_root_.map_bind]
    conv_rhs => rw [← loggingOracle.fst_map_run_simulateQ adv.nargProgram]
    rw [bind_map_left]
    refine bind_congr fun y ↦ ?_
    rcases y with ⟨⟨stmt, pf, pout⟩, log⟩
    dsimp only
    rw [_root_.map_bind]
    conv_rhs =>
      rw [← loggingOracle.fst_map_run_simulateQ (V.verify stmt _).run, liftComp_map]
    rw [bind_map_left]
    refine bind_congr fun w ↦ ?_
    rcases w with ⟨verdict, decision⟩
    dsimp only
    exact LawfulApplicative.map_pure _ _
  rw [hrun]

/-- `Verifier.knowledgeSoundnessWith` holds if and only if every query-bounded adaptive prover
has `ksBad` probability at most `ε` in `extractionProgram`. -/
theorem Verifier.knowledgeSoundnessWith_iff_programs {P StmtOut DecodedWit : Type}
    {ProverOut WitOut : Transcript (Protocol.narg P) → Type}
    (inputRelation : Set (StmtIn × WitIn))
    (V : Verifier ambient StmtIn P StmtOut) (world : StatefulOracle unifSpec ambient)
    (counts : ℕ ⊕ ι → Prop) [DecidablePred counts]
    (outputRelation : Set (StmtOut × DecodedWit)) (Q : ℕ)
    (D : StmtIn → Extractor.OutputDecoder (roles := plainRoles) (ProverOut := ProverOut)
      (WitOut := WitOut) StmtOut DecodedWit)
    (E : Extractor.StraightLine ambient (Protocol.narg P) StmtIn WitIn WitOut)
    (ε : ℝ≥0∞) :
    Verifier.knowledgeSoundnessWith V world counts inputRelation outputRelation Q D E ε ↔
      ∀ adv : AdaptiveProver ambient StmtIn (Protocol.narg P) ProverOut,
        IsQueryBoundP adv.nargProgram counts Q →
        Pr{let b ← world.experiment (ksBad inputRelation outputRelation D <$>
          extractionProgram V (fun stmt ↦ (D stmt).reader) E adv)}[b] ≤ ε := by
  constructor
  · intro h adv hb
    obtain ⟨_, _, bound⟩ := h ⟨adv, hb⟩
    exact (ksBad_mass inputRelation V world outputRelation D E adv).ge.trans bound
  · intro h adv
    exact ⟨Verifier.adaptiveExtractionGame_observation V world D E adv.val, le_rfl,
      (ksBad_mass inputRelation V world outputRelation D E adv.val).le.trans
        (h adv.val adv.property)⟩

/-- A map of `pure a` is `pure b` when the function sends `a` to `b`. -/
theorem map_pure_of_eq {ι₁ α β : Type} {spec : OracleSpec ι₁} {F : α → β} {a : α} {b : β}
    (h : F a = b) : F <$> (pure a : OracleComp spec α) = pure b :=
  Eq.trans (LawfulApplicative.map_pure F a)
    (congrArg (fun (z : β) ↦ (pure z : OracleComp spec β)) h)

/-- A map of a bind is a bind when the map of each continuation is known. -/
theorem map_bind_of_map {ι₁ α β γ : Type} {spec : OracleSpec ι₁} {G : β → γ}
    {x : OracleComp spec α} {f : α → OracleComp spec β} {g : α → OracleComp spec γ}
    (h : ∀ a, G <$> f a = g a) : G <$> (x >>= f) = x >>= g :=
  Eq.trans (_root_.map_bind G x f) (_root_.bind_congr h)

/-- A map of a bind with a pure continuation moves to the first computation. -/
theorem map_bind_pure_of_map {ι₁ α β γ δ : Type} {spec : OracleSpec ι₁} {G : γ → δ}
    {k : α → γ} {k' : β → δ} {x : OracleComp spec α} {x' : OracleComp spec β}
    (F : α → β) (hk : ∀ a, G (k a) = k' (F a)) (hx : F <$> x = x') :
    G <$> (x >>= fun a ↦ pure (k a)) = x' >>= fun b ↦ pure (k' b) :=
  Eq.trans
    (map_bind_of_map (fun a ↦ map_pure_of_eq (hk a)) :
      G <$> (x >>= fun a ↦ pure (k a)) = x >>= fun a ↦ pure (k' (F a)))
    (Eq.trans (Eq.symm (_root_.bind_map_left F x fun b ↦ pure (k' b)))
      (congrArg (fun (y : OracleComp spec β) ↦ y >>= fun b ↦ pure (k' b)) hx))

/-- A map goes through `Option.elim` with default `pure none`. -/
theorem map_optionElim_of_map {ι₁ α β γ : Type} {spec : OracleSpec ι₁}
    {F : Option β → Option γ} {k : α → OracleComp spec (Option β)}
    {k' : α → OracleComp spec (Option γ)} {o : Option α}
    (hF : F none = none) (hk : ∀ a, F <$> k a = k' a) :
    F <$> o.elim (pure none) k = o.elim (pure none) k' :=
  Option.rec
    (motive := fun (o' : Option α) ↦ F <$> o'.elim (pure none) k = o'.elim (pure none) k')
    (map_pure_of_eq hF) hk o

/-- A map that removes the pair tag gives back the plain `Option.elim`. -/
theorem map_optionElim_pair {ι₁ α β : Type} {spec : OracleSpec ι₁}
    {G : Option (α × Option β) → Option β} {e : α → OracleComp spec (Option β)}
    {ow : Option α} (hn : G none = none)
    (hs : ∀ (w : α) (x : Option β), G (some (w, x)) = x) :
    G <$> (ow.elim (pure none) fun w ↦ (fun (x : Option β) ↦ some (w, x)) <$> e w) =
      ow.elim (pure none) e :=
  map_optionElim_of_map hn fun w ↦
    Eq.trans
      (Eq.trans (Eq.symm (LawfulFunctor.comp_map (fun (x : Option β) ↦ some (w, x)) G (e w)))
        (congrArg (fun (g : Option β → Option β) ↦ g <$> e w)
          (funext fun x ↦ hs w x : (G ∘ fun (x : Option β) ↦ some (w, x)) = id)))
      (LawfulFunctor.id_map (e w))

/-- The run of a bind that starts with a lift. -/
theorem optionT_run_lift_bind {ι₁ α β : Type} {spec : OracleSpec ι₁}
    (x : OracleComp spec α) (f : α → OptionT (OracleComp spec) β) :
    (OptionT.lift x >>= f).run = x >>= fun a ↦ (f a).run :=
  Eq.trans (OptionT.run_bind f)
    (Eq.trans
      (LawfulMonad.bind_assoc x (fun a ↦ pure (some a))
        fun o ↦ o.elim (pure none) fun b ↦ (f b).run)
      (_root_.bind_congr fun a ↦ LawfulMonad.pure_bind (some a) _))

/-- The run of a bind that starts with a pure option. -/
theorem optionT_run_mk_bind {ι₁ α β : Type} {spec : OracleSpec ι₁}
    (o : Option α) (f : α → OptionT (OracleComp spec) β) :
    (OptionT.mk (pure o : OracleComp spec (Option α)) >>= f).run =
      o.elim (pure none) fun a ↦ (f a).run :=
  Eq.trans (OptionT.run_bind f)
    (LawfulMonad.pure_bind o fun a ↦ a.elim (pure none) fun b ↦ (f b).run)

/-- Map congruence under a lift step. -/
theorem map_run_lift_bind {ι₁ α γ δ : Type} {spec : OracleSpec ι₁}
    {F : Option γ → Option δ} {x : OracleComp spec α}
    {f : α → OptionT (OracleComp spec) γ} {g : α → OptionT (OracleComp spec) δ}
    (h : ∀ a, F <$> (f a).run = (g a).run) :
    F <$> (OptionT.lift x >>= f).run = (OptionT.lift x >>= g).run :=
  Eq.trans
    (Eq.trans
      (congrArg (fun (y : OracleComp spec (Option γ)) ↦ F <$> y) (optionT_run_lift_bind x f))
      (map_bind_of_map h))
    (Eq.symm (optionT_run_lift_bind x g))

/-- Map congruence under a pure-option step. -/
theorem map_run_mk_bind {ι₁ α γ δ : Type} {spec : OracleSpec ι₁}
    {F : Option γ → Option δ} {o : Option α}
    {f : α → OptionT (OracleComp spec) γ} {g : α → OptionT (OracleComp spec) δ}
    (hF : F none = none) (h : ∀ a, F <$> (f a).run = (g a).run) :
    F <$> (OptionT.mk (pure o : OracleComp spec (Option α)) >>= f).run =
      (OptionT.mk (pure o : OracleComp spec (Option α)) >>= g).run :=
  Eq.trans
    (Eq.trans
      (congrArg (fun (y : OracleComp spec (Option γ)) ↦ F <$> y) (optionT_run_mk_bind o f))
      (map_optionElim_of_map hF h))
    (Eq.symm (optionT_run_mk_bind o g))

/-- A lifted run on the left agrees with a plain bind on the right. -/
theorem map_run_lift_run_bind {ι₁ α γ δ : Type} {spec : OracleSpec ι₁}
    {F : Option γ → Option δ} {y : OptionT (OracleComp spec) α}
    {f : Option α → OptionT (OracleComp spec) γ} {g : α → OptionT (OracleComp spec) δ}
    (h : ∀ ow, F <$> (f ow).run = ow.elim (pure none) fun w ↦ (g w).run) :
    F <$> (OptionT.lift y.run >>= f).run = (y >>= g).run :=
  Eq.trans
    (Eq.trans
      (congrArg (fun (z : OracleComp spec (Option γ)) ↦ F <$> z)
        (optionT_run_lift_bind y.run f))
      (map_bind_of_map h))
    (Eq.symm (OptionT.run_bind g))

/-- The last instrumented step: the map removes the pair tag. -/
theorem map_run_lift_pair {ι₁ α β γ : Type} {spec : OracleSpec ι₁}
    {F : Option γ → Option β} {c : Option (α × Option β) → γ}
    {e : α → OptionT (OracleComp spec) β} {ow : Option α}
    (hn : F (some (c none)) = none)
    (hs : ∀ (w : α) (x : Option β), F (some (c (some (w, x)))) = x) :
    F <$> (OptionT.lift
        (ow.elim (pure none) fun w ↦ (fun (x : Option β) ↦ some (w, x)) <$> (e w).run) >>=
      fun x ↦ (pure (c x) : OptionT (OracleComp spec) γ)).run =
      ow.elim (pure none) fun w ↦ (e w).run :=
  Eq.trans
    (congrArg (fun (y : OracleComp spec (Option γ)) ↦ F <$> y)
      (optionT_run_lift_bind _ fun x ↦ (pure (c x) : OptionT (OracleComp spec) γ)))
    (Eq.trans
      (map_bind_of_map
        (g := fun x ↦ (pure (F (some (c x))) : OracleComp spec (Option β))) fun x ↦
          Eq.trans
            (congrArg (fun (y : OracleComp spec (Option γ)) ↦ F <$> y)
              (OptionT.run_pure (c x)))
            (LawfulApplicative.map_pure F (some (c x))))
      (Eq.trans (LawfulMonad.bind_pure_comp (fun x ↦ F (some (c x))) _)
        (map_optionElim_pair (G := fun x ↦ F (some (c x))) hn hs)))

/-- The instrumented game projects to the composite game. -/
theorem seqGameI_proj
    {ProverOut₁ WitOut₁ : Transcript (Protocol.narg P₁) → Type}
    (D₁ : StmtIn → Extractor.OutputDecoder (roles := plainRoles) (ProverOut := ProverOut₁)
      (WitOut := WitOut₁) M WitMid)
    (E₁ : Extractor.StraightLine ambient (Protocol.narg P₁) StmtIn WitIn WitOut₁)
    (E₂ : Extractor.StraightLine ambient (Protocol.narg P₂) M WitMid (fun _tr ↦ Unit))
    (adv : AdaptiveProver ambient StmtIn (Protocol.narg (P₁ × P₂)) (fun _tr ↦ Unit)) :
    projI <$> seqGameI V₁ V₂ D₁ E₁ E₂ adv = seqGame V₁ V₂ D₁ E₁ E₂ adv :=
  map_bind_of_map fun _p ↦ map_bind_of_map fun q ↦
    match q with
    | (none, _decision) =>
      map_bind_pure_of_map (fun o ↦ o.bind fun y ↦ y.2.bind Prod.snd) (fun _a ↦ rfl)
        (map_pure_of_eq rfl)
    | (some _t, _decision) =>
      map_bind_pure_of_map (fun o ↦ o.bind fun y ↦ y.2.bind Prod.snd) (fun _a ↦ rfl)
        (map_optionElim_of_map rfl fun _out ↦
          map_run_lift_bind fun _r ↦ map_run_mk_bind rfl fun _mid ↦
            map_run_lift_run_bind fun _ow ↦ map_run_lift_pair rfl fun _w _x ↦ rfl)

/-- Query-budget bound for `seqAdv₂`. -/
theorem seqAdv₂_bound (counts : ℕ ⊕ ι → Prop) [DecidablePred counts] (Q B : ℕ)
    (hcost : ∀ stmt p, IsQueryBoundP (liftComp (V₁.verify stmt ⟨p, ()⟩).run
      (unifSpec + ambient)) counts B)
    (m₀ : M) (adv : AdaptiveProver ambient StmtIn (Protocol.narg (P₁ × P₂)) (fun _tr ↦ Unit))
    (hadv : IsQueryBoundP adv.nargProgram counts Q) :
    IsQueryBoundP (seqAdv₂ V₁ m₀ adv).nargProgram counts (Q + B) :=
  isQueryBoundP_bind_le (n := Q + B) (m := 0)
    ((isQueryBoundP_map_iff _ _ _).mpr
      (isQueryBoundP_bind ((isQueryBoundP_map_iff _ _ _).mpr hadv)
        (fun x _hx ↦ isQueryBoundP_bind_le (n := B) (m := 0) (hcost x.1 x.2.1)
          (fun _v _hv ↦ isQueryBoundP_pure _ _ _) (Nat.le_of_eq (Nat.add_zero _)))))
    (fun _x _hx ↦ isQueryBoundP_pure _ _ _)
    (Nat.le_of_eq (Nat.add_zero _))

/-- A logged computation lifted on the right preserves the query bound of the lifted run. -/
theorem isQueryBoundP_liftComp_withQueryLog_right {ι₁ ι₂ α : Type}
    {a : OracleSpec ι₁} {b : OracleSpec ι₂} {p : OracleComp b α}
    {q : ι₁ ⊕ ι₂ → Prop} [DecidablePred q] {n : ℕ}
    (h : IsQueryBoundP (liftComp p (a + b)) q n) :
    IsQueryBoundP (liftComp p.withQueryLog (a + b)) q n :=
  (isQueryBoundP_map_iff _ _ _).mp
    (Eq.mp
      (congrArg (fun (c : OracleComp (a + b) (α × QueryLog (a + b))) ↦ IsQueryBoundP c q n)
        (withQueryLog_liftComp_right p))
      ((isQueryBoundP_withQueryLog_iff _ _ _).mpr h))

/-- A query bound on both branches of `Option.elim` bounds the result. -/
theorem isQueryBoundP_optionElim {ι₁ α β : Type} {spec : OracleSpec ι₁}
    {q : ι₁ → Prop} [DecidablePred q] {n : ℕ} {o : Option α}
    {a : OracleComp spec β} {f : α → OracleComp spec β}
    (ha : IsQueryBoundP a q n) (hf : ∀ m, IsQueryBoundP (f m) q n) :
    IsQueryBoundP (o.elim a f) q n :=
  Option.rec (motive := fun (o' : Option α) ↦ IsQueryBoundP (o'.elim a f) q n) ha hf o

/-- A query bound on both branches of `if` bounds the result. -/
theorem isQueryBoundP_ite_of {ι₁ β : Type} {spec : OracleSpec ι₁}
    {q : ι₁ → Prop} [DecidablePred q] {n : ℕ} {c : Prop} [Decidable c]
    {a b : OracleComp spec β}
    (ha : IsQueryBoundP a q n) (hb : IsQueryBoundP b q n) :
    IsQueryBoundP (if c then a else b) q n :=
  dite c
    (fun hc ↦ Eq.mpr
      (congrArg (fun (x : OracleComp spec β) ↦ IsQueryBoundP x q n) (ite_eq_left hc)) ha)
    (fun hc ↦ Eq.mpr
      (congrArg (fun (x : OracleComp spec β) ↦ IsQueryBoundP x q n) (ite_eq_right hc)) hb)

/-- Query-budget bound for `seqAdv₁`. -/
theorem seqAdv₁_bound (counts : ℕ ⊕ ι → Prop) [DecidablePred counts] (Q B C K : ℕ)
    {ProverOut₁ : Transcript (Protocol.narg P₁) → Type}
    (E₂ : Extractor.StraightLine ambient (Protocol.narg P₂) M WitMid (fun _tr ↦ Unit))
    (hcostE : ∀ m tr out pl vl, IsQueryBoundP (E₂ m tr out pl vl).run counts K)
    (hcost : ∀ stmt p, IsQueryBoundP (liftComp (V₁.verify stmt ⟨p, ()⟩).run
      (unifSpec + ambient)) counts B)
    (hcost₂ : ∀ stmt p, IsQueryBoundP (liftComp (V₂.verify stmt ⟨p, ()⟩).run
      (unifSpec + ambient)) counts C)
    (enc : ∀ (_stmt : StmtIn) (tr : Transcript (Protocol.narg P₁)), M → WitMid → ProverOut₁ tr)
    (p₀ : P₁) (o₀ : ProverOut₁ ⟨p₀, ()⟩)
    (adv : AdaptiveProver ambient StmtIn (Protocol.narg (P₁ × P₂)) (fun _tr ↦ Unit))
    (hadv : IsQueryBoundP adv.nargProgram counts Q) :
    IsQueryBoundP (seqAdv₁ V₁ V₂ E₂ enc p₀ o₀ adv).nargProgram counts (Q + B + C + K) :=
  isQueryBoundP_bind_le (n := Q + B + C + K) (m := 0)
    (isQueryBoundP_bind_le (n := Q) (m := B + (C + K))
      ((isQueryBoundP_withQueryLog_iff _ _ _).mpr hadv)
      (fun _x _hx ↦ isQueryBoundP_bind_le (n := B) (m := C + K)
        (isQueryBoundP_liftComp_withQueryLog_right (hcost _ _))
        (fun _y _hy ↦ isQueryBoundP_optionElim (isQueryBoundP_pure _ _ _)
          (fun _m ↦ isQueryBoundP_bind_le (n := C) (m := K)
            (isQueryBoundP_liftComp_withQueryLog_right (hcost₂ _ _))
            (fun _u _hu ↦ isQueryBoundP_ite_of
              (isQueryBoundP_bind_le (n := K) (m := 0) (hcostE _ _ _ _ _)
                (fun _w _hw ↦ isQueryBoundP_pure _ _ _) (Nat.le_of_eq (Nat.add_zero _)))
              (isQueryBoundP_pure _ _ _))
            (Nat.le_refl _)))
        (Nat.le_refl _))
      (Nat.le_of_eq
        ((Nat.add_assoc Q B (C + K)).symm.trans (Nat.add_assoc (Q + B) C K).symm)))
    (fun _x _hx ↦ isQueryBoundP_pure _ _ _)
    (Nat.le_of_eq (Nat.add_zero _))

/-- A probability bound on every reachable continuation lifts to the experiment bind. -/
theorem pr_stage_le {α : Type} (world : StatefulOracle unifSpec ambient)
    (p : OracleComp (unifSpec + ambient) α)
    (f g : α → OracleComp (unifSpec + ambient) Prop)
    (h : ∀ x st, (x, st) ∈ support (world.experimentWithState p) →
      Pr{let b ← world.withImports.impl.run st (f x)}[b] ≤
        Pr{let b ← world.withImports.impl.run st (g x)}[b]) :
    Pr{let b ← world.experiment (p >>= f)}[b] ≤
      Pr{let b ← world.experiment (p >>= g)}[b] := by
  simp only [StatefulOracle.experiment_bind]
  simpa only [LawfulFunctor.id_map] using prEvent_bind_mono_of_forall_le_of_support
    (world.experimentWithState p) _ _ id id fun z hz ↦ by
      simpa only [LawfulFunctor.id_map] using h z.1 z.2 hz

/-- Common prefix of the sequential extraction games: run the composite prover with its log,
then `V₁` with its log, returning `((z, log), (v₁, vl₁))`. -/
def l2Pre (adv : AdaptiveProver ambient StmtIn (Protocol.narg (P₁ × P₂)) (fun _tr ↦ Unit)) :=
  adv.nargProgram.withQueryLog >>= fun x ↦
    (fun v ↦ (x, v)) <$>
      liftComp (V₁.verify x.1.1 ⟨x.1.2.1.1, ()⟩).run.withQueryLog (unifSpec + ambient)

/-- Continuation of the instrumented game for `event₂` after `l2Pre`. Rejection of `V₁` or
`V₂` yields `False`. -/
def l2Left (middleRelation : Set (M × WitMid))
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
      (fun o ↦ event₂ middleRelation (O := Unit) (stmt, (), o)) <$>
        (Verifier.seqExtractorI V₁ D₁ E₁ E₂ stmt ⟨pf, ()⟩ ()
          log.publicQueries (vl₁ ++ d.2)).run

/-- Continuation of the `seqAdv₂` extraction game after `l2Pre`, using `m₀` when `V₁`
rejects. -/
def l2Right (middleRelation : Set (M × WitMid))
    (E₂ : Extractor.StraightLine ambient (Protocol.narg P₂) M WitMid (fun _tr ↦ Unit))
    (m₀ : M) (p₂ : P₂) (log : QueryLog (unifSpec + ambient)) (v₁ : Option M)
    (vl₁ : QueryLog ambient) : OracleComp (unifSpec + ambient) Prop :=
  liftComp (V₂.verify (v₁.getD m₀) ⟨p₂, ()⟩).run.withQueryLog (unifSpec + ambient) >>=
  fun d ↦ (fun w ↦ ksBad middleRelation Verifier.proofOutput (proofDecoder P₂)
    (v₁.getD m₀, ⟨⟨p₂, ()⟩, (), d.1⟩, w)) <$>
    (d.1.elim (pure none) fun _u ↦
      (E₂ (v₁.getD m₀) ⟨p₂, ()⟩ () (log.publicQueries ++ vl₁) d.2).run)

/-- A map of a bind against a paired first stage and a tail on the pair. -/
theorem map_bind_eq_bind_pair_bind {ι₁ α β γ δ : Type} {spec : OracleSpec ι₁} {G : γ → δ}
    {x : OracleComp spec α} {f : α → OracleComp spec γ} {d : α → OracleComp spec β}
    {l : α × β → OracleComp spec δ}
    (h : ∀ a, G <$> f a = d a >>= fun v ↦ l (a, v)) :
    G <$> (x >>= f) = (x >>= fun a ↦ (fun v ↦ (a, v)) <$> d a) >>= l :=
  Eq.trans (map_bind_of_map h)
    (Eq.symm (Eq.trans
      (LawfulMonad.bind_assoc x (fun a ↦ (fun v ↦ (a, v)) <$> d a) l)
      (_root_.bind_congr fun a ↦ _root_.bind_map_left (fun v ↦ (a, v)) (d a) l)))

/-- A map of a bind when the first computation is a bind of maps. -/
theorem map_bind_of_eq_bind_map {ι₁ α β γ δ σ : Type} {spec : OracleSpec ι₁} {G : γ → δ}
    {y : OracleComp spec β} {x : OracleComp spec α} {e : α → OracleComp spec σ}
    {c : α → σ → β} {f : β → OracleComp spec γ} {g : α → OracleComp spec δ}
    (hy : y = x >>= fun a ↦ c a <$> e a)
    (h : ∀ a, G <$> (e a >>= fun b ↦ f (c a b)) = g a) :
    G <$> (y >>= f) = x >>= g :=
  Eq.trans
    (congrArg (fun (t : OracleComp spec β) ↦ G <$> (t >>= f)) hy)
    (Eq.trans
      (congrArg (fun (t : OracleComp spec γ) ↦ G <$> t)
        (Eq.trans (LawfulMonad.bind_assoc x (fun a ↦ c a <$> e a) f)
          (_root_.bind_congr fun a ↦ _root_.bind_map_left (c a) (e a) f)))
      (map_bind_of_map h))

/-- A map of a bind when the first computation is `pure a`. -/
theorem map_bind_of_eq_pure {ι₁ α β γ : Type} {spec : OracleSpec ι₁} {G : β → γ}
    {x : OracleComp spec α} {f : α → OracleComp spec β} {y : OracleComp spec γ} {a : α}
    (hx : x = pure a) (h : G <$> f a = y) : G <$> (x >>= f) = y :=
  Eq.trans (congrArg (fun (t : OracleComp spec α) ↦ G <$> (t >>= f)) hx)
    (Eq.trans (congrArg (fun (t : OracleComp spec β) ↦ G <$> t) (LawfulMonad.pure_bind a f)) h)

/-- A map of `pure a >>= fun b ↦ pure (k b)` is `pure c` when `G (k a) = c`. -/
theorem map_pure_bind_pure_of_eq {ι₁ α β γ : Type} {spec : OracleSpec ι₁} {G : β → γ} {a : α}
    {k : α → β} {c : γ} (h : G (k a) = c) :
    G <$> ((pure a : OracleComp spec α) >>= fun b ↦ pure (k b)) = pure c :=
  map_bind_of_eq_pure rfl (map_pure_of_eq h)

/-- A map of a bind with a pure continuation is one map. -/
theorem map_bind_pure_eq_map_of_eq {ι₁ α β γ : Type} {spec : OracleSpec ι₁} {G : β → γ}
    {G' : α → γ} {x x' : OracleComp spec α} {k : α → β}
    (hx : x = x') (hk : ∀ a, G (k a) = G' a) :
    G <$> (x >>= fun a ↦ pure (k a)) = G' <$> x' :=
  Eq.trans
    (congrArg (fun (t : OracleComp spec β) ↦ G <$> t) (LawfulMonad.bind_pure_comp k x))
    (Eq.trans (Eq.symm (LawfulFunctor.comp_map k G x))
      (Eq.trans (congrArg (fun (g : α → γ) ↦ g <$> x) (funext hk : (G ∘ k) = G'))
        (congrArg (fun (t : OracleComp spec α) ↦ G' <$> t) hx)))

/-- `event₂` is false when the extractor gives no result. -/
theorem event₂_none {O : Type} (middleRelation : Set (M × WitMid)) (stmt : StmtIn) (o : O) :
    event₂ (WitIn := WitIn) middleRelation (stmt, o, none) = False :=
  eq_false fun h ↦ h.elim fun y hy ↦ Option.not_mem_none y hy.1

/-- `event₁` is false when the second part of the result is `none`. -/
theorem event₁_none {O : Type} (inputRelation : Set (StmtIn × WitIn))
    (middleRelation : Set (M × WitMid)) (stmt : StmtIn) (o : O) :
    event₁ inputRelation middleRelation (stmt, o, none) = False :=
  eq_false fun h ↦ h.elim fun y hy ↦ Option.not_mem_none y hy.1

/-- The lifted log of `pure a` is `pure (a, [])`. -/
theorem liftComp_withQueryLog_pure {α : Type} (a : α) :
    liftComp (pure a : OracleComp ambient α).withQueryLog (unifSpec + ambient) = pure (a, []) :=
  rfl

/-- The lifted log of a bind: the first log, then the second log. -/
theorem liftComp_withQueryLog_bind {α β : Type} (mx : OracleComp ambient α)
    (my : α → OracleComp ambient β) :
    liftComp (mx >>= my).withQueryLog (unifSpec + ambient) =
      liftComp mx.withQueryLog (unifSpec + ambient) >>= fun a ↦
        Prod.map id (a.2 ++ ·) <$> liftComp (my a.1).withQueryLog (unifSpec + ambient) :=
  Eq.trans
    (congrArg (fun (t : OracleComp ambient (β × QueryLog ambient)) ↦
      liftComp t (unifSpec + ambient)) (withQueryLog_bind mx my))
    (Eq.trans (liftComp_bind _ _ _) (_root_.bind_congr fun _a ↦ liftComp_map _ _ _))

/-- The logged decision of `Verifier.seq`: `V₁` with its log, then `V₂` with its log. -/
theorem seq_verify_withQueryLog (stmt : StmtIn) (pf : P₁ × P₂) :
    liftComp ((Verifier.seq V₁ V₂).verify stmt ⟨pf, ()⟩).run.withQueryLog
        (unifSpec + ambient) =
      liftComp (V₁.verify stmt ⟨pf.1, ()⟩).run.withQueryLog (unifSpec + ambient) >>=
      fun a ↦ Prod.map id (a.2 ++ ·) <$>
        liftComp (a.1.elim (pure none) fun m ↦
          (V₂.verify m ⟨pf.2, ()⟩).run).withQueryLog (unifSpec + ambient) :=
  Eq.trans
    (congrArg (fun (t : OracleComp ambient (Option Unit)) ↦
      liftComp t.withQueryLog (unifSpec + ambient)) (OptionT.run_bind _))
    (liftComp_withQueryLog_bind _ _)

/-- Rewrite the `event₂` instrumented game as `l2Pre` followed by `l2Left`. -/
theorem event₂_seqGameI_eq (middleRelation : Set (M × WitMid))
    {ProverOut₁ WitOut₁ : Transcript (Protocol.narg P₁) → Type}
    (D₁ : StmtIn → Extractor.OutputDecoder (roles := plainRoles) (ProverOut := ProverOut₁)
      (WitOut := WitOut₁) M WitMid)
    (E₁ : Extractor.StraightLine ambient (Protocol.narg P₁) StmtIn WitIn WitOut₁)
    (E₂ : Extractor.StraightLine ambient (Protocol.narg P₂) M WitMid (fun _tr ↦ Unit))
    (adv : AdaptiveProver ambient StmtIn (Protocol.narg (P₁ × P₂)) (fun _tr ↦ Unit)) :
    event₂ middleRelation <$> seqGameI V₁ V₂ D₁ E₁ E₂ adv =
      l2Pre V₁ adv >>= fun x ↦ l2Left V₁ V₂ middleRelation D₁ E₁ E₂
        x.1.1.1 x.1.1.2.1 x.1.2 x.2.1 x.2.2 :=
  map_bind_eq_bind_pair_bind fun p ↦
    map_bind_of_eq_bind_map (seq_verify_withQueryLog V₁ V₂ p.1.1 p.1.2.1) fun a ↦
      match a with
      | (none, _vl₁) =>
        map_bind_of_eq_pure (liftComp_withQueryLog_pure none)
          (map_pure_bind_pure_of_eq (event₂_none (WitIn := WitIn) middleRelation p.1.1 _))
      | (some _m, _vl₁) =>
        map_bind_of_map fun d ↦
          match d with
          | (none, _vl₂) =>
            map_pure_bind_pure_of_eq (event₂_none (WitIn := WitIn) middleRelation p.1.1 _)
          | (some _u, _vl₂) => map_bind_pure_eq_map_of_eq rfl fun _o ↦ rfl

/-- A map of a bind when the first computation is two stages with a pure result. -/
theorem map_bind_of_eq_bind_bind_pure {ι₁ α β γ δ σ : Type} {spec : OracleSpec ι₁} {G : γ → δ}
    {y : OracleComp spec β} {x : OracleComp spec α} {e : α → OracleComp spec σ}
    {c : α → σ → β} {f : β → OracleComp spec γ} {l : α × σ → OracleComp spec δ}
    (hy : y = x >>= fun a ↦ e a >>= fun b ↦ pure (c a b))
    (h : ∀ a b, G <$> f (c a b) = l (a, b)) :
    G <$> (y >>= f) = (x >>= fun a ↦ (fun v ↦ (a, v)) <$> e a) >>= l :=
  Eq.trans
    (congrArg (fun (t : OracleComp spec β) ↦ G <$> (t >>= f)) hy)
    (Eq.trans
      (congrArg (fun (t : OracleComp spec γ) ↦ G <$> t)
        (LawfulMonad.bind_assoc x (fun a ↦ e a >>= fun b ↦ pure (c a b)) f))
      (map_bind_eq_bind_pair_bind fun a ↦
        Eq.trans
          (congrArg (fun (t : OracleComp spec γ) ↦ G <$> t)
            (Eq.trans (LawfulMonad.bind_assoc (e a) (fun b ↦ pure (c a b)) f)
              (_root_.bind_congr fun b ↦ LawfulMonad.pure_bind (c a b) f)))
          (map_bind_of_map fun b ↦ h a b)))

/-- The log of a program, then a lifted program, then a pure result. The log of the lifted
program moves to the right summand. -/
theorem withQueryLog_bind_liftComp_pure {ι₁ ι₂ α β γ : Type} {a : OracleSpec ι₁}
    {b : OracleSpec ι₂} (np : OracleComp (a + b) α) (c : α → OracleComp b β) (k : α → β → γ) :
    (np >>= fun z ↦ liftComp (c z) (a + b) >>= fun v ↦ pure (k z v)).withQueryLog =
      np.withQueryLog >>= fun p ↦ liftComp (c p.1).withQueryLog (a + b) >>= fun v ↦
        pure (k p.1 v.1,
          p.2 ++ (QueryLog.inr (spec₁ := a) v.2 ++ ([] : QueryLog (a + b)))) := by
  simp only [withQueryLog_bind, withQueryLog_pure, withQueryLog_liftComp_right,
    LawfulApplicative.map_pure, _root_.map_bind, _root_.bind_map_left, Prod.map_apply, id_eq]

/-- The public log of a log with a moved `ambient` log at its end. -/
theorem publicQueries_append_inr (log : QueryLog (unifSpec + ambient)) (l : QueryLog ambient) :
    (log ++ (QueryLog.inr (spec₁ := unifSpec) l ++
      ([] : QueryLog (unifSpec + ambient)))).publicQueries = log.publicQueries ++ l :=
  Eq.trans
    (QueryLog.snd_append log
      (QueryLog.inr (spec₁ := unifSpec) l ++ ([] : QueryLog (unifSpec + ambient))))
    (congrArg (fun (t : QueryLog ambient) ↦ log.publicQueries ++ t)
      (Eq.trans
        (QueryLog.snd_append (QueryLog.inr (spec₁ := unifSpec) l)
          ([] : QueryLog (unifSpec + ambient)))
        (Eq.trans (List.append_nil _) (QueryLog.snd_inr (spec₁ := unifSpec) l))))

/-- A second log of a logged run is a copy of the first log. -/
theorem withQueryLog_withQueryLog {ι₁ : Type} {spec : OracleSpec.{0, 0} ι₁} {α : Type}
    (mx : OracleComp spec α) :
    mx.withQueryLog.withQueryLog =
      (fun (p : α × QueryLog spec) ↦ (p, p.2)) <$> mx.withQueryLog := by
  induction mx using OracleComp.inductionOn with
  | pure _x => simp only [withQueryLog_pure, LawfulApplicative.map_pure]
  | query_bind _t _k ih =>
    simp only [withQueryLog_bind, withQueryLog_query, withQueryLog_pure, ih,
      _root_.map_eq_pure_bind, LawfulMonad.bind_assoc, LawfulMonad.pure_bind,
      Prod.map_apply, Prod.map_snd, id_eq, List.append_nil]

/-- Expand `(seqAdv₁ ...).nargProgram` into the logged prover, verifier, and `E₂` stages. -/
theorem seqAdv₁_nargProgram {ProverOut₁ : Transcript (Protocol.narg P₁) → Type}
    (E₂ : Extractor.StraightLine ambient (Protocol.narg P₂) M WitMid (fun _tr ↦ Unit))
    (enc : ∀ (_stmt : StmtIn) (tr : Transcript (Protocol.narg P₁)), M → WitMid → ProverOut₁ tr)
    (p₀ : P₁) (o₀ : ProverOut₁ ⟨p₀, ()⟩)
    (adv : AdaptiveProver ambient StmtIn (Protocol.narg (P₁ × P₂)) (fun _tr ↦ Unit)) :
    (seqAdv₁ V₁ V₂ E₂ enc p₀ o₀ adv).nargProgram =
      adv.nargProgram.withQueryLog >>= fun p ↦
        liftComp (V₁.verify p.1.1 ⟨p.1.2.1.1, ()⟩).run.withQueryLog
          (unifSpec + ambient) >>= fun v ↦
        v.1.elim (pure (p.1.1, ⟨p₀, o₀⟩)) fun m ↦
          liftComp (V₂.verify m ⟨p.1.2.1.2, ()⟩).run.withQueryLog
            (unifSpec + ambient) >>= fun d ↦
          if d.1.isSome then
            (E₂ m ⟨p.1.2.1.2, ()⟩ () (p.2.publicQueries ++ v.2) d.2).run >>= fun w ↦
              pure (p.1.1, w.elim ⟨p₀, o₀⟩ fun wit ↦
                ⟨p.1.2.1.1, enc p.1.1 ⟨p.1.2.1.1, ()⟩ m wit⟩)
          else pure (p.1.1, ⟨p₀, o₀⟩) := by
  simp [AdaptiveProver.nargProgram, seqAdv₁]

/-- The log of a lifted logged run: the log of the run, moved to the right summand. -/
theorem withQueryLog_liftComp_withQueryLog {ι₁ ι₂ α : Type} {a : OracleSpec.{0, 0} ι₁}
    {b : OracleSpec.{0, 0} ι₂} (c : OracleComp b α) :
    (liftComp c.withQueryLog (a + b)).withQueryLog =
      (fun (v : α × QueryLog b) ↦ (v, QueryLog.inr (spec₁ := a) v.2)) <$>
        liftComp c.withQueryLog (a + b) := by
  simp only [withQueryLog_liftComp_right, withQueryLog_withQueryLog, liftComp_map,
    Functor.map_map]

/-- The public log of two logs in sequence. -/
theorem publicQueries_append_eq (l₁ l₂ : QueryLog (unifSpec + ambient)) :
    (l₁ ++ l₂).publicQueries = l₁.publicQueries ++ l₂.publicQueries :=
  QueryLog.snd_append l₁ l₂

/-- The public log of a moved `ambient` log. -/
theorem publicQueries_inr_eq (l : QueryLog ambient) :
    (QueryLog.inr (spec₁ := unifSpec) l).publicQueries = l :=
  QueryLog.snd_inr (spec₁ := unifSpec) l

/-- Rewrite `(seqAdv₁ ...).nargProgram.withQueryLog >>= G` starting from `l2Pre`. -/
theorem seqAdv₁_nargProgram_withQueryLog {β : Type}
    {ProverOut₁ : Transcript (Protocol.narg P₁) → Type}
    (E₂ : Extractor.StraightLine ambient (Protocol.narg P₂) M WitMid (fun _tr ↦ Unit))
    (enc : ∀ (_stmt : StmtIn) (tr : Transcript (Protocol.narg P₁)), M → WitMid → ProverOut₁ tr)
    (p₀ : P₁) (o₀ : ProverOut₁ ⟨p₀, ()⟩)
    (adv : AdaptiveProver ambient StmtIn (Protocol.narg (P₁ × P₂)) (fun _tr ↦ Unit))
    (G : StmtIn → ((p : P₁) × ProverOut₁ ⟨p, ()⟩) → QueryLog ambient →
      OracleComp (unifSpec + ambient) β) :
    ((seqAdv₁ V₁ V₂ E₂ enc p₀ o₀ adv).nargProgram.withQueryLog >>= fun r ↦
        G r.1.1 r.1.2 r.2.publicQueries) =
      l2Pre V₁ adv >>= fun x ↦
        x.2.1.elim (G x.1.1.1 ⟨p₀, o₀⟩ (x.1.2.publicQueries ++ x.2.2)) fun m ↦
          liftComp (V₂.verify m ⟨x.1.1.2.1.2, ()⟩).run.withQueryLog
            (unifSpec + ambient) >>=
          fun d ↦ d.1.elim
            (G x.1.1.1 ⟨p₀, o₀⟩ (x.1.2.publicQueries ++ (x.2.2 ++ d.2)))
            fun _u ↦
              (E₂ m ⟨x.1.1.2.1.2, ()⟩ () (x.1.2.publicQueries ++ x.2.2)
                d.2).run.withQueryLog >>=
              fun e ↦ G x.1.1.1
                (e.1.elim ⟨p₀, o₀⟩ fun w ↦ ⟨x.1.1.2.1.1, enc x.1.1.1 ⟨x.1.1.2.1.1, ()⟩ m w⟩)
                (x.1.2.publicQueries ++ (x.2.2 ++ d.2) ++ e.2.publicQueries) := by
  have hnil : ∀ l : QueryLog (unifSpec + ambient),
      l ++ ([] : QueryLog (unifSpec + ambient)) = l := List.append_nil
  have hassoc : ∀ l₁ l₂ l₃ : QueryLog ambient, l₁ ++ l₂ ++ l₃ = l₁ ++ (l₂ ++ l₃) :=
    List.append_assoc
  rw [seqAdv₁_nargProgram]
  unfold l2Pre
  simp only [withQueryLog_bind, withQueryLog_withQueryLog, withQueryLog_liftComp_withQueryLog,
    _root_.map_eq_pure_bind, LawfulMonad.bind_assoc, LawfulMonad.pure_bind, Prod.map_fst,
    Prod.map_snd, id_eq]
  refine _root_.bind_congr fun p ↦ _root_.bind_congr fun v ↦ ?_
  rcases v with ⟨v₁, vl⟩
  cases v₁ with
  | none =>
    simp only [Option.elim_none, withQueryLog_pure, LawfulMonad.pure_bind]
    simp only [publicQueries_append_eq, publicQueries_inr_eq, hnil]
  | some m =>
    simp only [Option.elim_some, withQueryLog_bind, withQueryLog_liftComp_withQueryLog,
      _root_.map_eq_pure_bind, LawfulMonad.bind_assoc, LawfulMonad.pure_bind, Prod.map_fst,
      Prod.map_snd, id_eq]
    refine _root_.bind_congr fun d ↦ ?_
    rcases d with ⟨v₂, dl⟩
    cases v₂ with
    | none =>
      simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, Option.elim_none,
        withQueryLog_pure, LawfulMonad.pure_bind]
      simp only [publicQueries_append_eq, publicQueries_inr_eq, hnil]
    | some u =>
      cases u
      simp only [Option.isSome_some, ↓reduceIte, Option.elim_some, withQueryLog_bind,
        withQueryLog_pure, _root_.map_eq_pure_bind, LawfulMonad.bind_assoc,
        LawfulMonad.pure_bind, Prod.map_fst, Prod.map_snd, id_eq]
      simp only [publicQueries_append_eq, publicQueries_inr_eq, hnil, hassoc]

/-- Expand `(seqAdv₂ ...).nargProgram` into the composite prover and first verifier. -/
theorem seqAdv₂_nargProgram (m₀ : M)
    (adv : AdaptiveProver ambient StmtIn (Protocol.narg (P₁ × P₂)) (fun _tr ↦ Unit)) :
    (seqAdv₂ V₁ m₀ adv).nargProgram =
      adv.nargProgram >>= fun z ↦ checkProofS V₁ z.1 z.2.1.1 >>= fun v ↦
        pure (v.getD m₀, ⟨z.2.1.2, ()⟩) := by
  simp [AdaptiveProver.nargProgram, seqAdv₂, runFirstS]

/-- Rewrite `(seqAdv₂ ...).nargProgram.withQueryLog` in terms of `l2Pre`. -/
theorem seqAdv₂_nargProgram_withQueryLog (m₀ : M)
    (adv : AdaptiveProver ambient StmtIn (Protocol.narg (P₁ × P₂)) (fun _tr ↦ Unit)) :
    (seqAdv₂ V₁ m₀ adv).nargProgram.withQueryLog =
      adv.nargProgram.withQueryLog >>= fun p ↦
        liftComp (V₁.verify p.1.1 ⟨p.1.2.1.1, ()⟩).run.withQueryLog
          (unifSpec + ambient) >>= fun v ↦
        pure ((v.1.getD m₀, ⟨p.1.2.1.2, ()⟩),
          p.2 ++ (QueryLog.inr (spec₁ := unifSpec) v.2 ++
            ([] : QueryLog (unifSpec + ambient)))) :=
  Eq.trans
    (congrArg OracleComp.withQueryLog (seqAdv₂_nargProgram V₁ m₀ adv))
    (withQueryLog_bind_liftComp_pure adv.nargProgram
      (fun z ↦ (V₁.verify z.1 ⟨z.2.1.1, ()⟩).run)
      (fun z v ↦ ((v.getD m₀, ⟨z.2.1.2, ()⟩) : M × (_proof : P₂) × Unit)))

/-- Rewrite the `seqAdv₂` extraction game as `l2Pre` followed by `l2Right`. -/
theorem ksBad_seqAdv₂_eq (middleRelation : Set (M × WitMid))
    (E₂ : Extractor.StraightLine ambient (Protocol.narg P₂) M WitMid (fun _tr ↦ Unit))
    (m₀ : M) (adv : AdaptiveProver ambient StmtIn (Protocol.narg (P₁ × P₂)) (fun _tr ↦ Unit)) :
    ksBad middleRelation Verifier.proofOutput (proofDecoder P₂) <$>
      extractionProgram V₂ (fun stmt ↦ (proofDecoder P₂ stmt).reader) E₂ (seqAdv₂ V₁ m₀ adv) =
      l2Pre V₁ adv >>= fun x ↦ l2Right V₂ middleRelation E₂ m₀ x.1.1.2.1.2 x.1.2 x.2.1 x.2.2 :=
  map_bind_of_eq_bind_bind_pure (seqAdv₂_nargProgram_withQueryLog V₁ m₀ adv) fun p v ↦
    map_bind_of_map fun d ↦
      match d with
      | (none, _vl₂) => map_bind_pure_eq_map_of_eq rfl fun _w ↦ rfl
      | (some _u, vl₂) =>
        map_bind_pure_eq_map_of_eq
          (congrArg (fun (t : QueryLog ambient) ↦
            (E₂ (v.1.getD m₀) ⟨p.1.2.1.2, ()⟩ () t vl₂).run)
            (publicQueries_append_inr p.2 v.2))
          fun _w ↦ rfl

end Interactive.NARG
