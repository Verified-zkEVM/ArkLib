/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ArkLib Contributors
-/
module

public import ArkLib.Interactive.Prototype.WitnessContext.Security
public import ArkLib.Interactive.Security.StateRestoration.Notions

/-! # State restoration with direct witnesses -/

@[expose] public section

namespace Interactive.WitnessContext

open PFunctor FreeM Oracle OracleSpec OracleComp MeasureTheory
open scoped ENNReal

variable {ι X A : Type} {ambient : OracleSpec ι} {s : Protocol} {T : Path s → Type}
  (O : CtxRelation (Path s) T)

/-- The prover chooses a path and submits its witness before completion. -/
abbrev SRSubmitted (_ : X) (p : Path s) := O.Witness p

/-- The SR verdict and the submitted witness satisfy the output relation. -/
def srValid (obs : SROutcome ambient X s (SRSubmitted O) T) : Prop :=
  ∃ t, obs.verdict = some t ∧ O.rel obs.path t obs.proverOut

/-- Run state restoration and extract from the witness submitted before completion. -/
def srExtractionGame (V : Verifier ambient s X T)
    (E : SRExtractor ambient X s (fun _ => A) (SRSubmitted O))
    (adv : SRProver ambient X s (SRSubmitted O)) :=
  Interactive.srExtractionGame V (outputRelation := O.toFamily)
    (fun _ _ _ _ w => some w) (fun _ _ _ w => w) E adv

variable [DecidableEq X] [DecidableEq (ChallengeNode plainRoles s)]
  [∀ q, SampleableType (challengeSpec plainRoles s q)]
  (V : Verifier ambient s X T) (world : StatefulOracle unifSpec ambient)
  (counts : ℕ ⊕ (ι ⊕ (X × ChallengeNode plainRoles s)) → Prop) [DecidablePred counts]
  (rin : X → A → Prop)

/-- Knowledge soundness against bounded SR provers that return their witness directly. -/
abbrev srKnowledgeSoundnessWith
    (E : SRExtractor ambient X s (fun _ => A) (SRSubmitted O)) (Q : ℕ) (ε : ℝ≥0∞) : Prop :=
  let : MeasurableSpace X := ⊤
  let : MeasurableSpace A := ⊤
  let : MeasurableSpace (SROutcome ambient X s (SRSubmitted O) T) := ⊤
  let M := V.srModel world counts (Out := SRSubmitted O) Q
  let I := V.srExtractionInterface world counts Q (outputRelation := O.toFamily)
    (fun _ _ _ _ (w : O.Witness _) => some w) (fun _ _ _ w => w)
  knowledgeSoundnessWith rin M I (srValid O) E ε

/-- The SR game agrees with the existing game at the direct witness read. -/
theorem srKnowledgeSoundnessWith_iff
    (E : SRExtractor ambient X s (fun _ => A) (SRSubmitted O)) (Q : ℕ) (ε : ℝ≥0∞) :
    srKnowledgeSoundnessWith O V world counts rin E Q ε ↔
      V.srKnowledgeSoundnessWith world counts (Relation.ofRel rin) O.toFamily SROutcome.verdict
        (fun _ _ _ _ w => some w) (fun _ _ _ w => w) E Q ε := by
  let : MeasurableSpace X := ⊤
  let : MeasurableSpace A := ⊤
  let : MeasurableSpace (SROutcome ambient X s (SRSubmitted O) T) := ⊤
  apply knowledgeSoundnessWith_iff
  intro obs
  simp [SROutcome.outputJudgement, OutputJudgement.valid, srValid]

end Interactive.WitnessContext
