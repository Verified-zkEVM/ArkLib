/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ArkLib Contributors
-/
module

public import ArkLib.Interactive.Prototype.WitnessContext.NonInteractive
public import ArkLib.Interactive.Prototype.WitnessContext.RoundByRound
public import ArkLib.Interactive.FiatShamir.KnowledgeSoundness
public import ArkLib.Interactive.FiatShamir.Completeness
public import ArkLib.Interactive.LiftContext

/-! # Fiat–Shamir with direct output witnesses -/

@[expose] public section

namespace Interactive.WitnessContext.FiatShamir

open PFunctor FreeM Oracle OracleSpec OracleComp Interaction.TwoParty.Lens MeasureTheory
open scoped ENNReal

variable {ι X A : Type} {ambient : OracleSpec ι} {s : Protocol} {T : Path s → Type}
  [DecidableEq X] [DecidableEq (ChallengeNode plainRoles s)]
  [∀ q, SampleableType (challengeSpec plainRoles s q)]
  (V : Verifier ambient s X T) (world : StatefulOracle unifSpec ambient)
  (counts : ℕ ⊕ (ι ⊕ (X × ChallengeNode plainRoles s)) → Prop) [DecidablePred counts]
  (rin : X → A → Prop) (O : CtxRelation (Path s) T)

local notation "World" => ambient + keyedChallengeSpec X s
local notation "FS" => Protocol.narg (Path s)
local notation "W" => Submitted (NARG.atPath O)
local notation "Ext" => Extractor.StraightLine World FS (fun _ : X => A) W

/-- The compiled game and state restoration agree for a fixed extractor and budget. -/
theorem knowledgeSoundnessWith_iff_sr (Q : ℕ) (E : Ext) (ε : ℝ≥0∞) :
    NARG.knowledgeSoundnessWith rin (world.prod (.cached _)) V.fiatShamir counts O Q E ε ↔
      srKnowledgeSoundnessWith O V world counts rin E.toSR Q ε := by
  refine (NARG.knowledgeSoundnessWith_iff rin _ V.fiatShamir counts O Q E ε).trans ?_
  refine Iff.trans ?_ (srKnowledgeSoundnessWith_iff O V world counts rin E.toSR Q ε).symm
  exact V.fiatShamir_knowledgeSoundness_iff_sr (outputRelation := O.toFamily)
    (ProverOut := W) (WitOut := W) world counts Q (Relation.ofRel rin)
    (fun _ => directDecoder (NARG.atPath O)) E ε

/-- One extractor achieves the same error at all budgets on either side of Fiat–Shamir. -/
theorem knowledgeSoundness_iff_sr (error : ℕ → ℝ≥0∞) :
    NARG.knowledgeSoundness rin (world.prod (.cached _)) V.fiatShamir counts O error ↔
      ∃ E : SRExtractor ambient X s (fun _ => A) (SRSubmitted O),
        ∀ Q, srKnowledgeSoundnessWith O V world counts rin E Q (error Q) := by
  constructor
  · rintro ⟨E, h⟩
    exact ⟨E.toSR, fun Q => (knowledgeSoundnessWith_iff_sr V world counts rin O Q E _).mp (h Q)⟩
  · rintro ⟨E, h⟩
    refine ⟨E.toNARG, fun Q => (knowledgeSoundnessWith_iff_sr V world counts rin O Q _ _).mpr ?_⟩
    have he : (E.toNARG (WitOut := W)).toSR = E := SRExtractor.toSR_toNARG (WitOut := W) E
    exact he.symm ▸ h Q

/-- The compiled verifier inherits the uniform round-by-round error bound. -/
theorem knowledgeSoundness_of_rbr [Nonempty world.State]
    {ε : ChallengeNode plainRoles s → ℝ≥0∞} {k : ℕ} {e : ℝ≥0∞}
    (h : V.rbrKnowledgeSoundnessOfNodes world.impl rin
      (fun _ tr t w => O.rel tr.path t w) (challengeQueryImpl plainRoles s) ε)
    (hcounts : ∀ key, counts (.inr (.inr key))) (hε : ∀ c, ε c ≤ e)
    (hcount : ∀ p, (challengeNodesOn plainRoles s p).card ≤ k) :
    NARG.knowledgeSoundness rin (world.prod (.cached _)) V.fiatShamir counts O
      (fun Q => (Q + k : ℕ) * e) := by
  obtain ⟨E, hE⟩ := V.fiatShamir_knowledgeSoundness_of_rbrKnowledgeSoundness world counts
    (inputRelation := Relation.ofRel rin) (outputRelation := O.toFamily)
    (fun _ => directDecoder (NARG.atPath O)) h
    (fun _ _ w => some w) (fun _ _ _ w _ hw => ⟨w, rfl, hw⟩) hcounts hε hcount
  exact ⟨E, fun Q => (NARG.knowledgeSoundnessWith_iff ..).mpr (hE Q)⟩

omit [DecidableEq X] [DecidableEq (ChallengeNode plainRoles s)]
  [∀ q, SampleableType (challengeSpec plainRoles s q)] in
/-- Translating a compiled prover into its SR program preserves the query budget. -/
theorem budget_toSR_iff (adv : AdaptiveProver World X FS W) (Q : ℕ) :
    IsQueryBoundP adv.toSR counts Q ↔ IsQueryBoundP adv.nargProgram counts Q :=
  adv.isQueryBoundP_toSR_iff counts Q

omit [DecidableEq X] [DecidableEq (ChallengeNode plainRoles s)]
  [∀ q, SampleableType (challengeSpec plainRoles s q)] in
/-- Sending the SR path as a proof preserves the query budget. -/
theorem budget_toNARG_iff (adv : SRProver ambient X s (SRSubmitted O)) (Q : ℕ) :
    IsQueryBoundP (adv.toNARG (ProverOut := W) (fun _ _ w => w)).nargProgram counts Q ↔
      IsQueryBoundP adv counts Q :=
  adv.isQueryBoundP_toNARG_iff counts Q _

/-- Project the SR outcome to the compiled path, leaving input and extraction result intact. -/
theorem experiment_extraction (E : Ext) (adv : AdaptiveProver World X FS W) :
    ((world.prod (.cached _)).prod (.fresh _)).experiment
      (V.fiatShamir.adaptiveExtractionGame (fun _ => fun obs _ _ => some obs.2.1) E adv) =
      (fun z : (_ : X) × SROutcome ambient X s (SRSubmitted O) T × Option A =>
        (⟨z.1, SROutcome.nargOutcome z.2.1, z.2.2⟩ :
          (_ : X) × Outcome plainRoles FS W
            (fun p => T (Protocol.narg.pathEquiv p)) × Option A)) <$>
        (world.prod (.cached _)).experiment (srExtractionGame O V E.toSR adv.toSR) :=
  V.experiment_fiatShamir_extraction (outputRelation := O.toFamily) world
    (fun _ => directDecoder (NARG.atPath O)) E adv

/-- The compiled prover casts its source claim and witness along the public path equality. -/
def honestOutput (tr : Transcript plainRoles FS)
    (out : Interactive.FiatShamir.ProverOutput (HonestOut O) tr.path) :
    HonestOut (NARG.atPath O) tr :=
  cast (congrArg (fun p => Option (T p) × O.Witness p) out.1.2) out.2

/-- Compile the reduction with its honest claim and witness as its only prover output. -/
def reduction (R : Reduction ambient s X (fun _ => A) T (HonestOut O)) :
    Reduction World FS X (fun _ => A) (fun p => T (Protocol.narg.pathEquiv p))
      (HonestOut (NARG.atPath O)) where
  prover x w := Strategy.mapOutput (honestOutput O) (R.fiatShamir.prover x w)
  verifier := R.verifier.fiatShamir

omit [DecidableEq X] [DecidableEq (ChallengeNode plainRoles s)]
  [∀ q, SampleableType (challengeSpec plainRoles s q)] in
private theorem runOutcome_reduction (R : Reduction ambient s X (fun _ => A) T (HonestOut O))
    (x : X) (w : A) :
    (reduction O R).runOutcome x w =
      (fun obs => ⟨obs.1, honestOutput O obs.1 obs.2.1, obs.2.2⟩) <$>
        R.fiatShamir.runOutcome x w := by
  rw [Reduction.runOutcome, Reduction.runOutcome, reduction, Verifier.runWithCoins,
    Verifier.runWithCoins, Prover.simulate_mapOutput, run_mapOutput_focal, bind_map_left,
    _root_.map_bind]
  apply bind_congr
  rintro ⟨tr, output, ⟨⟩⟩
  simp only [_root_.map_bind, LawfulApplicative.map_pure]
  rfl

/-- Projecting the compiled prover output preserves the source completeness error. -/
theorem completeness (R : Reduction ambient s X (fun _ => A) T (HonestOut O)) (ε : ℝ≥0∞)
    (h : Plain.completeness rin O R (world.prod (.fresh _)) ε) :
    Plain.completeness rin (NARG.atPath O) (reduction O R)
      ((world.prod (.cached _)).prod (.fresh _)) ε := by
  intro x w hw
  let : MeasurableSpace (Outcome plainRoles s (HonestOut O) T) := ⊤
  let : MeasurableSpace (Outcome plainRoles FS (HonestOut (NARG.atPath O))
    (fun p => T (Protocol.narg.pathEquiv p))) := ⊤
  rw [runOutcome_reduction, StatefulOracle.experiment_map, R.experiment_fiatShamir world,
    Functor.map_map, evalDist_map _ Measurable.of_discrete,
    Measure.map_apply Measurable.of_discrete MeasurableSpace.measurableSet_top]
  exact h x w hw

end Interactive.WitnessContext.FiatShamir
