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

/-!
# Fiat–Shamir with direct output witnesses

The Fiat–Shamir compiler sends the public shape path of the interactive protocol as a single
proof, so the compiled output relation is the same indexed relation read at that path
(`NARG.atPath`). The prover's witness is the same on both sides of the compiler.
-/

@[expose] public section

namespace Interactive.WitnessContext.FiatShamir

open PFunctor FreeM Oracle OracleSpec OracleComp Interaction.TwoParty.Lens MeasureTheory
open scoped ENNReal

variable {ι StmtIn WitIn : Type} {ambient : OracleSpec ι} {protocol : Protocol}
  {StmtOut : Path protocol → Type}
  [DecidableEq StmtIn] [DecidableEq (ChallengeNode plainRoles protocol)]
  [∀ node, SampleableType (challengeSpec plainRoles protocol node)]
  (V : Verifier ambient protocol StmtIn StmtOut) (world : StatefulOracle unifSpec ambient)
  (counts : ℕ ⊕ (ι ⊕ (StmtIn × ChallengeNode plainRoles protocol)) → Prop)
  [DecidablePred counts]
  (inputRelation : StmtIn → WitIn → Prop)
  (outputRelation : IndexedRelation (Path protocol) StmtOut)

/-- The ambient oracle together with the random oracle that answers challenges. -/
local notation "World" => ambient + keyedChallengeSpec StmtIn protocol
/-- The compiled protocol: one message carrying the shape path. -/
local notation "CompiledProtocol" => Protocol.narg (Path protocol)
/-- The compiled prover's witness: the original witness at the sent path. -/
local notation "CompiledWitness" => Submitted (NARG.atPath outputRelation)
local notation "CompiledExtractor" =>
  Extractor.StraightLine World CompiledProtocol (fun _ : StmtIn => WitIn) CompiledWitness

/-- For a given extractor and query bound, knowledge soundness of the compiled argument is
equivalent to state-restoration knowledge soundness of the interactive verifier. -/
theorem knowledgeSoundnessWith_iff_sr (queryBound : ℕ) (E : CompiledExtractor) (ε : ℝ≥0∞) :
    NARG.knowledgeSoundnessWith inputRelation (world.prod (.cached _)) V.fiatShamir counts
        outputRelation queryBound E ε ↔
      srKnowledgeSoundnessWith outputRelation V world counts inputRelation E.toSR queryBound ε := by
  refine (NARG.knowledgeSoundnessWith_iff inputRelation _ V.fiatShamir counts outputRelation
    queryBound E ε).trans ?_
  refine Iff.trans ?_ (srKnowledgeSoundnessWith_iff outputRelation V world counts inputRelation
    E.toSR queryBound ε).symm
  exact V.fiatShamir_knowledgeSoundness_iff_sr (outputRelation := outputRelation.toFamily)
    (ProverOut := CompiledWitness) (WitOut := CompiledWitness) world counts queryBound
    (Relation.ofRel inputRelation) (fun _ => directDecoder (NARG.atPath outputRelation)) E ε

/-- The compiled argument is knowledge sound with error `error queryBound` at every query bound
exactly when one state-restoration extractor achieves the same errors for the interactive
verifier. -/
theorem knowledgeSoundness_iff_sr (error : ℕ → ℝ≥0∞) :
    NARG.knowledgeSoundness inputRelation (world.prod (.cached _)) V.fiatShamir counts
        outputRelation error ↔
      ∃ E : SRExtractor ambient StmtIn protocol (fun _ => WitIn) (SRSubmitted outputRelation),
        ∀ queryBound, srKnowledgeSoundnessWith outputRelation V world counts inputRelation E
          queryBound (error queryBound) := by
  constructor
  · rintro ⟨E, h⟩
    exact ⟨E.toSR, fun queryBound => (knowledgeSoundnessWith_iff_sr V world counts inputRelation
      outputRelation queryBound E _).mp (h queryBound)⟩
  · rintro ⟨E, h⟩
    refine ⟨E.toNARG, fun queryBound => (knowledgeSoundnessWith_iff_sr V world counts
      inputRelation outputRelation queryBound _ _).mpr ?_⟩
    have hroundTrip : (E.toNARG (WitOut := CompiledWitness)).toSR = E :=
      SRExtractor.toSR_toNARG (WitOut := CompiledWitness) E
    exact hroundTrip.symm ▸ h queryBound

/-- If the interactive verifier is round-by-round knowledge sound with every round error at most
`maxRoundError`, and every path has at most `maxChallenges` challenges, then the compiled argument
is knowledge sound with error `(queryBound + maxChallenges) * maxRoundError`. -/
theorem knowledgeSoundness_of_rbr [Nonempty world.State]
    {roundError : ChallengeNode plainRoles protocol → ℝ≥0∞} {maxChallenges : ℕ}
    {maxRoundError : ℝ≥0∞}
    (h : V.rbrKnowledgeSoundnessOfNodes world.impl inputRelation
      (fun _ transcript stmtOut wit => outputRelation.rel transcript.path stmtOut wit)
      (challengeQueryImpl plainRoles protocol) roundError)
    (hcounts : ∀ key, counts (.inr (.inr key)))
    (hroundError : ∀ node, roundError node ≤ maxRoundError)
    (hchallenges : ∀ path, (challengeNodesOn plainRoles protocol path).card ≤ maxChallenges) :
    NARG.knowledgeSoundness inputRelation (world.prod (.cached _)) V.fiatShamir counts
      outputRelation (fun queryBound => (queryBound + maxChallenges : ℕ) * maxRoundError) := by
  obtain ⟨E, hE⟩ := V.fiatShamir_knowledgeSoundness_of_rbrKnowledgeSoundness world counts
    (inputRelation := Relation.ofRel inputRelation) (outputRelation := outputRelation.toFamily)
    (fun _ => directDecoder (NARG.atPath outputRelation)) h
    (fun _ _ wit => some wit) (fun _ _ _ wit _ hwit => ⟨wit, rfl, hwit⟩) hcounts hroundError
    hchallenges
  exact ⟨E, fun queryBound => (NARG.knowledgeSoundnessWith_iff ..).mpr (hE queryBound)⟩

omit [DecidableEq StmtIn] [DecidableEq (ChallengeNode plainRoles protocol)]
  [∀ node, SampleableType (challengeSpec plainRoles protocol node)] in
/-- A compiled prover and its state-restoration program make the same counted queries. -/
theorem budget_toSR_iff (adv : AdaptiveProver World StmtIn CompiledProtocol CompiledWitness)
    (queryBound : ℕ) :
    IsQueryBoundP adv.toSR counts queryBound ↔ IsQueryBoundP adv.nargProgram counts queryBound :=
  adv.isQueryBoundP_toSR_iff counts queryBound

omit [DecidableEq StmtIn] [DecidableEq (ChallengeNode plainRoles protocol)]
  [∀ node, SampleableType (challengeSpec plainRoles protocol node)] in
/-- A state-restoration prover and the compiled prover that sends its path make the same counted
queries. -/
theorem budget_toNARG_iff (adv : SRProver ambient StmtIn protocol (SRSubmitted outputRelation))
    (queryBound : ℕ) :
    IsQueryBoundP (adv.toNARG (ProverOut := CompiledWitness) (fun _ _ wit => wit)).nargProgram
        counts queryBound ↔
      IsQueryBoundP adv counts queryBound :=
  adv.isQueryBoundP_toNARG_iff counts queryBound _

/-- The compiled extraction experiment is the state-restoration extraction experiment, with the
state-restoration outcome mapped to the compiled outcome. The input statement and the extraction
result are unchanged. -/
theorem experiment_extraction (E : CompiledExtractor)
    (adv : AdaptiveProver World StmtIn CompiledProtocol CompiledWitness) :
    ((world.prod (.cached _)).prod (.fresh _)).experiment
        (adaptiveExtractionExperiment V.fiatShamir E adv) =
      (fun z => (z.1.stmt, SROutcome.nargOutcome z.1, z.2)) <$>
        (world.prod (.cached _)).experiment
          (srExtractionExperiment outputRelation V E.toSR adv.toSR) := by
  have h : ((world.prod (.cached _)).prod (.fresh _)).experiment
        (V.fiatShamir.adaptiveExtractionGame (WitIn := fun _ : StmtIn => WitIn)
          (fun _ => (directDecoder (NARG.atPath outputRelation)).reader) E adv) =
      (fun z => ⟨z.1, SROutcome.nargOutcome z.2.1, z.2.2⟩) <$>
        (world.prod (.cached _)).experiment
          (Interactive.srExtractionGame V (outputRelation := outputRelation.toFamily)
            (fun _ _ _ _ wit => some wit) (fun _ _ _ wit => wit) E.toSR adv.toSR) :=
    V.experiment_fiatShamir_extraction (outputRelation := outputRelation.toFamily) world
      (fun _ => directDecoder (NARG.atPath outputRelation)) E adv
  have hsr : (world.prod (.cached _)).experiment
        (Interactive.srExtractionGame V (outputRelation := outputRelation.toFamily)
          (fun _ _ _ _ wit => some wit) (fun _ _ _ wit => wit) E.toSR adv.toSR) =
      (fun z => ⟨z.1.stmt, z.1, z.2⟩) <$> (world.prod (.cached _)).experiment
        (srExtractionExperiment outputRelation V E.toSR adv.toSR) :=
    (congrArg _ (srExtractionGame_eq outputRelation V E.toSR adv.toSR)).trans
      (StatefulOracle.experiment_map ..)
  rw [hsr, adaptiveExtractionGame_eq, StatefulOracle.experiment_map, Functor.map_map] at h
  refine Eq.trans ?_ ((congrArg (fun mx => (fun z => (z.1, z.2.1, z.2.2)) <$> mx) h).trans ?_)
  · rw [Functor.map_map]
    exact (id_map _).symm
  · rw [Functor.map_map]

/-- Cast the honest prover's expected statement and witness from the interactive path to the
path sent as the proof. -/
def honestOutput (transcript : Transcript plainRoles CompiledProtocol)
    (out : Interactive.FiatShamir.ProverOutput (HonestOut outputRelation) transcript.path) :
    HonestOut (NARG.atPath outputRelation) transcript :=
  cast (congrArg (fun path => Option (StmtOut path) × outputRelation.Witness path) out.1.2) out.2

/-- The Fiat–Shamir compilation of a reduction whose honest prover outputs its expected statement
and its witness. -/
def compiledReduction
    (reduction : Reduction ambient protocol StmtIn (fun _ => WitIn) StmtOut
      (HonestOut outputRelation)) :
    Reduction World CompiledProtocol StmtIn (fun _ => WitIn)
      (fun path => StmtOut (Protocol.narg.pathEquiv path))
      (HonestOut (NARG.atPath outputRelation)) where
  prover stmt wit :=
    Strategy.mapOutput (honestOutput outputRelation) (reduction.fiatShamir.prover stmt wit)
  verifier := reduction.verifier.fiatShamir

omit [DecidableEq StmtIn] [DecidableEq (ChallengeNode plainRoles protocol)]
  [∀ node, SampleableType (challengeSpec plainRoles protocol node)] in
private theorem runOutcome_compiledReduction
    (reduction : Reduction ambient protocol StmtIn (fun _ => WitIn) StmtOut
      (HonestOut outputRelation))
    (stmt : StmtIn) (wit : WitIn) :
    (compiledReduction outputRelation reduction).runOutcome stmt wit =
      (fun outcome => ⟨outcome.1, honestOutput outputRelation outcome.1 outcome.2.1,
        outcome.2.2⟩) <$> reduction.fiatShamir.runOutcome stmt wit := by
  rw [Reduction.runOutcome, Reduction.runOutcome, compiledReduction, Verifier.runWithCoins,
    Verifier.runWithCoins, Prover.simulate_mapOutput, run_mapOutput_focal, bind_map_left,
    _root_.map_bind]
  apply bind_congr
  rintro ⟨transcript, output, ⟨⟩⟩
  simp only [_root_.map_bind, LawfulApplicative.map_pure]
  rfl

/-- Fiat–Shamir compilation preserves completeness with the same error. -/
theorem completeness
    (reduction : Reduction ambient protocol StmtIn (fun _ => WitIn) StmtOut
      (HonestOut outputRelation))
    (ε : ℝ≥0∞)
    (h : Plain.completeness inputRelation outputRelation reduction (world.prod (.fresh _)) ε) :
    Plain.completeness inputRelation (NARG.atPath outputRelation)
      (compiledReduction outputRelation reduction)
      ((world.prod (.cached _)).prod (.fresh _)) ε := by
  intro stmt wit hrel
  rw [runOutcome_compiledReduction, StatefulOracle.experiment_map,
    reduction.experiment_fiatShamir world, Functor.map_map, prEvent_map]
  exact h stmt wit hrel

end Interactive.WitnessContext.FiatShamir
