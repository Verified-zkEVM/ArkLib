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
  witness `Unit` and the output relation `True`.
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

* **Output witness.** The extractor ignores the output witness, as the extractor of
  `fri_rbrKnowledgeSoundness` does. The state function therefore takes the output witness `Unit`
  and the output relation `True`. Every output witness decodes to `()` for free, and the theorem
  holds for every output decoder and every output relation.
* **What the budget charges.** The budget is the decoding budget `0`, plus the leaf bound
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
`True`. -/
abbrev friStraightLineMeasured :
    MeasuredKnowledgeStateFunction ArithmeticCostKind oracleRoles (friProtocolSpec F n k l)
      ((Fin 0 → F) × (historySlot F 0).bundle.Data) (fun _ _ => Unit) (fun _ => CPolynomial F)
      (proximityRelation ω s d δ)
      (fun stmt tr _ => (oracleVerifier (fri ω s hs d l)).validAcceptance stmt tr
        {_out | True}) :=
  friMeasuredKnowledgeStateFunction ω s hs d l θ δ fun _ (_ : Unit) => True

/-- **The straight-line extractor of `fri`.** It decodes every output witness to `()`, and runs
the backward extraction of `friStraightLineMeasured` along the oracle transcript. On every input
and transcript, it returns the polynomial that the guarded leaf `guardedExtract` computes from the
final statement and the committed words. -/
def friStraightLineExtractor {WitOut : OracleTranscript (friProtocolSpec F n k l) → Type} :
    Extractor.OracleStraightLine (friProtocolSpec F n k l)
      ((Fin 0 → F) × (historySlot F 0).bundle.Data) (CPolynomial F) WitOut :=
  (friStraightLineMeasured ω s hs d l θ δ).oracleStraightLineExtractor
    fun _ tr (_ : WitOut tr) => some ()

/-- **The program of the straight-line extractor of `fri`** at an input and an oracle transcript.
It decodes the output witness to `()` without charge, then runs the stage programs
`friMeasuredStages` along the transcript. -/
def friStraightLineProgram {WitOut : OracleTranscript (friProtocolSpec F n k l) → Type} :
    Extractor.StraightLineProgram oracleRoles (friProtocolSpec F n k l)
      ((Fin 0 → F) × (historySlot F 0).bundle.Data) (CPolynomial F) WitOut ArithmeticCost :=
  fun stmt tr => ((friStraightLineMeasured ω s hs d l θ δ).straightLineProgram
    (decode := fun _ tr (_ : WitOut tr) => some ()) (fun _ _ => BudgetedProgram.ofFun _) stmt
    tr).program

/-- The program of the straight-line extractor of `fri` returns the extraction of
`friKnowledgeStateFunction` along the transcript. -/
theorem run_friStraightLineProgram {WitOut : OracleTranscript (friProtocolSpec F n k l) → Type}
    (stmt : (Fin 0 → F) × (historySlot F 0).bundle.Data)
    (tr : OracleTranscript (friProtocolSpec F n k l)) (out : WitOut tr) :
    (friStraightLineProgram ω s hs d l θ δ (WitOut := WitOut) stmt tr).run out =
      (friKnowledgeStateFunction ω s hs d l θ δ fun _ (_ : Unit) => True).extractAlong stmt tr
        () :=
  MeasuredKnowledgeStateFunction.run_straightLineProgram (friStraightLineMeasured ω s hs d l θ δ)
    (decode := fun _ tr (_ : WitOut tr) => some ()) (fun _ _ => BudgetedProgram.ofFun _) stmt tr
    out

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
`friStraightLineMeasured`, which is locally bounded with the errors `friRbrError`
(`locallyBounded_friKnowledgeStateFunction`) and has stage bounds `0`, `0` and
`extractCostBound n s d d` (`budgetAtMost_friMeasuredStages`). -/
theorem fri_nonAdaptiveKnowledgeSoundnessWithResources
    {ProverOut WitOut : OracleTranscript (friProtocolSpec F n k l) → Type} {DecodedWit : Type}
    (outputRelation :
      Set (OracleVerifier.Output (FinalStatement F k) (historySlot F k).bundle × DecodedWit))
    (D : Extractor.OutputDecoder (roles := oracleRoles) (ProverOut := ProverOut)
      (WitOut := WitOut) (OracleVerifier.Output (FinalStatement F k) (historySlot F k).bundle)
      DecodedWit) :
    (oracleVerifier (fri ω s hs d l)).nonAdaptiveKnowledgeSoundnessWithResources
      (.ofStateless ⟨uniformDraw (friProtocolSpec F n k l)⟩)
      {z | proximityRelation ω s d δ z.1 z.2} outputRelation D
      (friStraightLineExtractor ω s hs d l θ δ)
      (⨆ path : Path (friProtocolSpec F n k l),
        ∑ c ∈ challengeNodesOn oracleRoles (friProtocolSpec F n k l) path,
          friRbrError ω s d l θ δ c)
      (friStraightLineProgram ω s hs d l θ δ) (fun _ _ => extractCostBound n s d d) :=
  (OracleVerifier.nonAdaptiveKnowledgeSoundnessWithResources_of_rbrKnowledgeSoundnessUsing
    (V := oracleVerifier (fri ω s hs d l))
    (inputRelation := {z | proximityRelation ω s d δ z.1 z.2}) (outputRelation := outputRelation)
    (relOut := fun _ _ _ _ => True) (friStraightLineMeasured ω s hs d l θ δ)
    (locallyBounded_friKnowledgeStateFunction ω s hs d l θ δ _)
    (budgetAtMost_friMeasuredStages ω s hs d l θ δ _) D (fun _ tr (_ : WitOut tr) => some ())
    (fun _ _ => BudgetedProgram.ofFun _) fun _ _ _ _ _ _ _ _ => ⟨(), rfl, trivial⟩).mono
    fun _ _ => le_of_eq (by simp [BudgetedProgram.ofFun])

/-- **Knowledge soundness of FRI with a measured extractor, closed-form error.** The statement of
`fri_nonAdaptiveKnowledgeSoundnessWithResources` holds with the error
`∑ j, foldingError j + ENNReal.ofReal (1 - min θ δ) ^ l`, the error of `fri_nonAdaptiveSoundness`,
with the same extractor, program and budget. The bound is `sum_challengeNodesOn_friRbrError_le`. -/
theorem fri_nonAdaptiveKnowledgeSoundnessWithResources_le
    {ProverOut WitOut : OracleTranscript (friProtocolSpec F n k l) → Type} {DecodedWit : Type}
    (outputRelation :
      Set (OracleVerifier.Output (FinalStatement F k) (historySlot F k).bundle × DecodedWit))
    (D : Extractor.OutputDecoder (roles := oracleRoles) (ProverOut := ProverOut)
      (WitOut := WitOut) (OracleVerifier.Output (FinalStatement F k) (historySlot F k).bundle)
      DecodedWit) :
    (oracleVerifier (fri ω s hs d l)).nonAdaptiveKnowledgeSoundnessWithResources
      (.ofStateless ⟨uniformDraw (friProtocolSpec F n k l)⟩)
      {z | proximityRelation ω s d δ z.1 z.2} outputRelation D
      (friStraightLineExtractor ω s hs d l θ δ)
      (∑ j, (foldingError (ω := ω) s d θ j : ℝ≥0∞) + ENNReal.ofReal (1 - min θ δ) ^ l)
      (friStraightLineProgram ω s hs d l θ δ) (fun _ _ => extractCostBound n s d d) :=
  have h := fri_nonAdaptiveKnowledgeSoundnessWithResources ω s hs d l θ δ outputRelation D
  ⟨AdversaryModel.knowledgeSoundnessWithExtractor_mono h.1
      (iSup_le (sum_challengeNodesOn_friRbrError_le ω s d l θ δ)),
    h.2⟩

end Fri
