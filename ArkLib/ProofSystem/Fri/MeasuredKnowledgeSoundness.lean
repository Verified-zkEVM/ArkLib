/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import ArkLib.Interactive.Choreo.Extraction
public import ArkLib.ProofSystem.Fri.MeasuredKnowledge
public import ArkLib.ProofSystem.Fri.Soundness

/-!
# Knowledge soundness of FRI with a measured extractor

This module proves that the verifier of `fri` is non-adaptively knowledge sound with a straight-line
extractor whose cost is bounded
(`OracleVerifier.nonAdaptiveKnowledgeSoundnessWithResources`). Every challenge is drawn uniformly.
The extractor is the straight-line extractor of the measured knowledge state function
`friMeasuredKnowledgeStateFunction` (`MeasuredKnowledge.lean`). On every input and transcript it
returns the run of a named program over the arithmetic instruction set, and every execution path
of that program costs at most `extractCostBound n s d d`, for each kind of instruction.

The error is the largest sum of the errors `friRbrError` along a path of `friProtocolSpec`, and
the corollary `fri_nonAdaptiveKnowledgeSoundnessWithResources_le` bounds it in closed form by
`∑ j, foldingError j + ENNReal.ofReal (1 - min θ δ) ^ l`, the error of `fri_nonAdaptiveSoundness`.

The proof applies
`OracleVerifier.nonAdaptiveKnowledgeSoundnessWithResources_of_rbrKnowledgeSoundnessUsing` to the
measured state function, its local bound `locallyBounded_friKnowledgeStateFunction` and its stage
bounds `budgetAtMost_friMeasuredStages`.

## Main definitions

* `Fri.friStraightLineMeasured`: the measured knowledge state function of `fri` with the output
  witness `Unit` and the output relation `Set.univ`.
* `Fri.friStraightLineExtractor`: its straight-line extractor. It ignores the output witness.
* `Fri.friStraightLineProgram`: the measured program over the arithmetic instruction set that
  realizes the extractor: its run returns what the extractor returns.

## Main statements

* `Fri.run_friStraightLineProgram`: the program returns the extraction of
  `friKnowledgeStateFunction` along the transcript.
* `Fri.fri_nonAdaptiveKnowledgeSoundnessWithResources`: the verifier of `fri` is non-adaptively
  knowledge sound with the extractor `friStraightLineExtractor`, the error given by the sums of
  `friRbrError` along the paths, the program `friStraightLineProgram` and the budget
  `extractCostBound n s d d`.
* `Fri.fri_nonAdaptiveKnowledgeSoundnessWithResources_le`: the same with the closed-form error
  `∑ j, foldingError j + ENNReal.ofReal (1 - min θ δ) ^ l`.

## Implementation notes

* **Output witness.** FRI's extractor ignores the output witness. Its state function and stage
  programs therefore accept witnesses of any type and any set of output pairs.
* **What the budget charges.** The budget is the leaf bound
  `extractCostBound n s d d`, plus the step bound `0` once per move, plus the root bound `0`
  (`budgetAtMost_friMeasuredStages`). It does not depend on the input or the transcript. It counts
  the declared instructions of `extractProgram` in the guarded leaf of the query round, under the
  accounting of `ExtractionCost.lean` and `MeasuredKnowledge.lean`. It does not charge what
  `Security/MeasuredKnowledgeSoundness.lean` excludes, among them the selection of the stage
  programs from the input and the transcript, and the degree guard of the leaf.
* **The radii.** The radii `θ` and `δ` enter the relations of the state function, and the
  extractor and the program take them as arguments. They do not enter the computation, and the
  extractor runs with any value of them (`ArkLibTest/ProofSystem/Fri/Knowledge.lean`).
* **Computability.** The extractor and its program are computable. The errors `friRbrError` and
  `foldingError` are not, and they enter only the statement.

## References

* [Bünz, B., Chiesa, A., Fenzi, G., Wang, W., *Linear-Time Accumulation Schemes*, ePrint
  2025/753][BCFW25]
* [Chiesa, A., and Yogev, E., *Building Cryptographic Proofs from Hash Functions*][ChiesaYogev2024]
-/

@[expose] public section

namespace Fri

open Interactive Interactive.Choreo Interaction Domain CompPoly OracleComp
open PFunctor FreeM
open scoped ENNReal

variable {F : Type} [Field F] [DecidableEq F]
variable {n k : ℕ} (ω : SmoothCosetFftDomain n F) (s : Fin (k + 1) → ℕ+)
  (hs : ∑ j, (s j : ℕ) ≤ n) (d : ℕ+) (l : ℕ) (θ δ : ℝ)

/-! ### The extractor and its program -/

/-- **The measured knowledge state function of `fri` for straight-line extraction**:
`friMeasuredKnowledgeStateFunction` with the output witness `Unit` and the output relation
`Set.univ`. -/
abbrev friStraightLineMeasured :
    MeasuredKnowledgeStateFunction ArithmeticCostKind oracleRoles (friProtocolSpec F n k l)
      ((Fin 0 → F) × (historySlot F 0).bundle.Data) (fun _ _ => Unit) (fun _ => CPolynomial F)
      (fun x p => (x, p) ∈ proximityRelation ω s d δ)
      (fun stmt tr _ => (oracleVerifier (fri ω s hs d l)).validAcceptance stmt tr Set.univ) :=
  friMeasuredKnowledgeStateFunction ω s hs d l θ δ (WitOut := Unit) Set.univ

/-- FRI ignores the output witness. Its measured stages therefore apply to any output relation. -/
def friMeasuredForOutput {DecodedWit : Type}
    (outputRelation :
      Set (OracleVerifier.Output (FinalStatement F k) (historySlot F k).bundle × DecodedWit)) :
    MeasuredKnowledgeStateFunction ArithmeticCostKind oracleRoles (friProtocolSpec F n k l)
      ((Fin 0 → F) × (historySlot F 0).bundle.Data) (fun _ _ => DecodedWit)
      (fun _ => CPolynomial F) (fun x p => (x, p) ∈ proximityRelation ω s d δ)
      (fun stmt tr w => (oracleVerifier (fri ω s hs d l)).validAcceptance stmt tr
        (outputLanguageForWitness outputRelation w)) :=
  let M := friStraightLineMeasured ω s hs d l θ δ
  let S := M.stages.comap (W' := fun _ _ => DecodedWit) (WitIn' := fun _ => CPolynomial F)
    (validOutput' := fun stmt tr w => (oracleVerifier (fri ω s hs d l)).validAcceptance
      stmt tr (outputLanguageForWitness outputRelation w))
    id (fun _ w => w) (fun _ _ _ => ()) fun _ _ _ ⟨t, ht, _⟩ => ⟨t, ht, trivial⟩
  ⟨_, S.weakenInput (relIn' := fun x p => (x, p) ∈ proximityRelation ω s d δ)
    fun _ _ ⟨_, hv, rfl⟩ => hv⟩

/-- The straight-line extractor ignores the output witness and returns the polynomial that
the guarded leaf computes from the final statement and the committed words. -/
def friStraightLineExtractor {DecodedWit : Type} :
    Extractor.OracleStraightLine (friProtocolSpec F n k l)
      ((Fin 0 → F) × (historySlot F 0).bundle.Data) (CPolynomial F) DecodedWit :=
  (friMeasuredForOutput ω s hs d l θ δ (DecodedWit := DecodedWit)
    Set.univ).oracleStraightLineExtractor

/-- The straight-line program runs the measured stages of FRI along the transcript. -/
def friStraightLineProgram {DecodedWit : Type} :
    Extractor.StraightLineProgram oracleRoles (friProtocolSpec F n k l)
      ((Fin 0 → F) × (historySlot F 0).bundle.Data) (CPolynomial F) DecodedWit ArithmeticCost :=
  fun stmt tr => ((friMeasuredForOutput ω s hs d l θ δ (DecodedWit := DecodedWit)
    Set.univ).straightLineProgram stmt tr).program

/-- The program of the straight-line extractor of `fri` returns the extraction of
`friKnowledgeStateFunction` along the transcript. -/
theorem run_friStraightLineProgram {DecodedWit : Type}
    (stmt : (Fin 0 → F) × (historySlot F 0).bundle.Data)
    (tr : OracleTranscript (friProtocolSpec F n k l)) (out : DecodedWit) :
    (friStraightLineProgram ω s hs d l θ δ (DecodedWit := DecodedWit) stmt tr).run out =
      (friKnowledgeStateFunction ω s hs d l θ δ (WitOut := Unit) Set.univ).extractAlong
        stmt tr () := by
  rw [friStraightLineProgram, MeasuredKnowledgeStateFunction.run_straightLineProgram]
  unfold friMeasuredForOutput
  rw [KnowledgeStateFunction.extractAlong_weakenInput, KnowledgeStateFunction.extractAlong_comap]
  have h (z : Option (CPolynomial F)) : z.map (fun p => p) = z := by cases z <;> rfl
  exact h _

/-! ### Knowledge soundness -/

variable [SampleableType F]

/-- **Knowledge soundness of FRI with a measured extractor.** The verifier of `fri`, with every
challenge drawn uniformly, is non-adaptively knowledge sound from `proximityRelation` to any output
relation, for every output decoder `D`, with the straight-line extractor
`friStraightLineExtractor`. The error is the largest sum of the errors `friRbrError` along a path
of `friProtocolSpec`. The extractor returns the run of `friStraightLineProgram`, and every
execution path of that program costs at most `extractCostBound n s d d`, for each kind of
arithmetic instruction. No hypothesis on `θ` or `δ` is needed.

The proof applies
`OracleVerifier.nonAdaptiveKnowledgeSoundnessWithResources_of_rbrKnowledgeSoundnessUsing` to
`friMeasuredForOutput`, which is locally bounded with the errors `friRbrError`
(`locallyBounded_friKnowledgeStateFunction`) and has stage bounds `0`, `0` and
`extractCostBound n s d d` (`budgetAtMost_friMeasuredStages`). -/
theorem fri_nonAdaptiveKnowledgeSoundnessWithResources
    {ProverOut : OracleTranscript (friProtocolSpec F n k l) → Type} {DecodedWit : Type}
    (outputRelation :
      Set (OracleVerifier.Output (FinalStatement F k) (historySlot F k).bundle × DecodedWit))
    (D : Extractor.OutputDecoder (roles := oracleRoles) (ProverOut := ProverOut)
      (OracleVerifier.Output (FinalStatement F k) (historySlot F k).bundle)
      DecodedWit) :
    (oracleVerifier (fri ω s hs d l)).nonAdaptiveKnowledgeSoundnessWithResources
      (.ofStateless ⟨uniformDraw (friProtocolSpec F n k l)⟩)
      (proximityRelation ω s d δ) outputRelation D
      (friStraightLineExtractor ω s hs d l θ δ)
      (⨆ path : Path (friProtocolSpec F n k l),
        ∑ c ∈ challengeNodesOn oracleRoles (friProtocolSpec F n k l) path,
          friRbrError ω s d l θ δ c)
      (friStraightLineProgram ω s hs d l θ δ) (fun _ _ => extractCostBound n s d d) := by
  have h (R : Set (OracleVerifier.Output (FinalStatement F k) (historySlot F k).bundle ×
      DecodedWit)) :=
    OracleVerifier.nonAdaptiveKnowledgeSoundnessWithResources_of_rbrKnowledgeSoundnessUsing
      (V := oracleVerifier (fri ω s hs d l))
      (inputRelation := proximityRelation ω s d δ) (outputRelation := R)
      (friMeasuredForOutput ω s hs d l θ δ R)
      (locallyBounded_friKnowledgeStateFunction ω s hs d l θ δ (WitOut := Unit) Set.univ)
      (KnowledgeStateFunction.MeasuredStages.BudgetAtMost.weakenInput
        (KnowledgeStateFunction.MeasuredStages.BudgetAtMost.comap
          (budgetAtMost_friMeasuredStages ω s hs d l θ δ (WitOut := Unit) Set.univ))) D
  -- The named program uses the universal relation. Its stages ignore the output witness.
  refine ⟨(h outputRelation).1, (h Set.univ).2.1, fun x tr => ?_⟩
  exact ((h Set.univ).2.2 x tr).mono (by simp)

/-- **Knowledge soundness of FRI with a measured extractor, closed-form error.** The statement of
`fri_nonAdaptiveKnowledgeSoundnessWithResources` holds with the error
`∑ j, foldingError j + ENNReal.ofReal (1 - min θ δ) ^ l`, the error of `fri_nonAdaptiveSoundness`,
with the same extractor, program and budget. The bound is `sum_challengeNodesOn_friRbrError_le`. -/
theorem fri_nonAdaptiveKnowledgeSoundnessWithResources_le
    {ProverOut : OracleTranscript (friProtocolSpec F n k l) → Type} {DecodedWit : Type}
    (outputRelation :
      Set (OracleVerifier.Output (FinalStatement F k) (historySlot F k).bundle × DecodedWit))
    (D : Extractor.OutputDecoder (roles := oracleRoles) (ProverOut := ProverOut)
      (OracleVerifier.Output (FinalStatement F k) (historySlot F k).bundle)
      DecodedWit) :
    (oracleVerifier (fri ω s hs d l)).nonAdaptiveKnowledgeSoundnessWithResources
      (.ofStateless ⟨uniformDraw (friProtocolSpec F n k l)⟩)
      (proximityRelation ω s d δ) outputRelation D
      (friStraightLineExtractor ω s hs d l θ δ)
      (∑ j, (foldingError (ω := ω) s d θ j : ℝ≥0∞) + ENNReal.ofReal (1 - min θ δ) ^ l)
      (friStraightLineProgram ω s hs d l θ δ) (fun _ _ => extractCostBound n s d d) :=
  (fri_nonAdaptiveKnowledgeSoundnessWithResources ω s hs d l θ δ outputRelation D).mono
    (iSup_le (sum_challengeNodesOn_friRbrError_le ω s d l θ δ)) fun _ _ => le_rfl

end Fri
