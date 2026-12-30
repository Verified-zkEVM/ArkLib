/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
import ArkLib.Interactive.Choreo.Extraction
import ArkLib.ProofSystem.Sumcheck.Loop
import ArkLibTest.Interactive.Choreo.FiatShamir

/-!
# Tests for straight-line extraction from round-by-round knowledge soundness

The first step of the toy protocol of `ArkLibTest.Interactive.Choreo.Knowledge` sends a square
root `w` of the claim as an oracle (`Choreo.attachWitness`). Its knowledge certificate
(`Choreo.attachWitnessCert`) gives an explicit knowledge state function, and this file runs the
straight-line extractor of that function on concrete outcomes.

1. The knowledge state function of the first step, and its local bound.
2. The extractor, computed: on the outcome of an accepted run over `ZMod 17` it returns the sent
   message. The extracted witness is a square root of the claim exactly when the output claim is
   in `committedLang`.
3. Non-adaptive knowledge soundness of the first step with this extractor and error `0`
   (`OracleVerifier.nonAdaptiveKnowledgeSoundnessWithExtractor_of_rbrKnowledgeSoundnessUsing`).
4. Measured extraction for the first step. Stage programs over the instruction kinds `Instr`
   count one `read` at the step, and a decoder program counts one `decode`. When decoding
   succeeds, `straightLineProgram` returns the sent message and charges both kinds within its
   budget. When a charged decoder finds no witness, it returns `none`, charges the decoding and
   runs no stage program. The measured Choreo theorem
   (`Choreo.nonAdaptiveKnowledgeSoundnessWithResources_of_locallyBounded`) gives knowledge
   soundness with error `0`, the program that the extractor runs, and that budget.
5. Non-adaptive knowledge soundness of the toy protocol from its round-by-round statement, for the
   oracle verifier (`Choreo.nonAdaptiveKnowledgeSoundness_of_rbrKnowledgeSoundness`) and for the
   plain verifier (`Verifier.nonAdaptiveKnowledgeSoundness_of_rbrKnowledgeSoundnessUsing_uniform`).
6. Non-adaptive knowledge soundness of two rounds of Sum-check over `ZMod 17`, with the positive
   error `2 / 17`.
7. The new theorems use only the standard axioms.
-/

open Interactive Interactive.Choreo Interaction OracleComp OracleSpec PFunctor
open scoped ENNReal

namespace Choreo.ExtractionTests

open Choreo.KnowledgeTests Choreo.FiatShamirTests

variable {F : Type} [CommRing F]

/-! ### 1. The knowledge state function of the first step -/

/-- The protocol of the first step: the witness oracle alone. -/
abbrev commitProtocolSpec (F : Type) : OracleProtocolSpec :=
  OracleProtocolSpec.oracle F (witInterface F) OracleProtocolSpec.done

/-- The knowledge state function of the first step, from its knowledge certificate. Before the
message a witness is a square root of the claim. After the message `w` the root witness is `w`
itself, and the output witness is `Unit`. -/
def commitKnowledge : KnowledgeStateFunction oracleRoles (commitProtocolSpec F)
    (F × OracleBundle.empty.Data) (fun _ _ => Unit) (fun _ => F) squareRel
    (fun stmt tr _ => (oracleVerifier (commitStep (F := F))).validAcceptance stmt tr
      {out | out ∈ committedLang}) :=
  RBRKnowledgeCert.toKnowledgeStateFunction squareRel _
    (attachWitnessCert (witInterface F) (L := committedLang) (fun _ _ _ h => h)
      ⟨uniformDraw (commitProtocolSpec F)⟩ 0)

/-- `commitKnowledge` is locally bounded with error `0`. The first step has no challenges. -/
theorem commitKnowledge_bounded :
    (commitKnowledge (F := F)).LocallyBounded ⟨uniformDraw (commitProtocolSpec F)⟩ 0 :=
  fun stmt _ _ pathPrefix h history =>
    (attachWitnessCert (witInterface F) (L := committedLang) (fun _ _ _ h => h)
      ⟨uniformDraw (commitProtocolSpec F)⟩ 0 stmt).tree.stateAt_challengeBound pathPrefix h history

/-! ### 2. The extractor, computed -/

/-- The output decoder of the first step: no claim, and the output witness `()` for every accepted
output. -/
def unitDecoder : Extractor.OutputDecoder (roles := oracleRoles) (protocol := commitProtocolSpec F)
    (ProverOut := fun _ => Unit) (WitOut := fun _ => Unit)
    (OracleVerifier.Output F (Committed F)) Unit where
  claim _ _ := none
  witness _ _ _ := some ()
  convert _ _ _ := ()

/-- The straight-line extractor of `commitKnowledge`, which decodes every output witness to
`()`. -/
abbrev commitExtractor :
    Extractor.OracleStraightLine (commitProtocolSpec F) (F × OracleBundle.empty.Data) F
      (fun _ => Unit) :=
  (commitKnowledge (F := F)).oracleStraightLineExtractor fun _ _ _ => some ()

/-- The transcript in which the prover sends `w`. -/
def sent (w : F) : OracleTranscript (commitProtocolSpec F) := ⟨w, ⟨⟩⟩

/-- The outcome of a run on the claim `x` in which the prover sends `w`: the verdict is the
decision of the verifier of the first step at that transcript. -/
def runOutcome (x w : F) : Outcome oracleRoles (commitProtocolSpec F) (fun _ => Unit)
    (OracleVerifier.Output F (Committed F)) :=
  ⟨sent w, (), (oracleVerifier (commitStep (F := F))).decisionOn (x, ()) (sent w)⟩

-- The verifier accepts every transcript. Its output is the claim with the sent message as the
-- witness oracle.
/-- info: some (9, 3) -/
#guard_msgs in
#eval ((oracleVerifier (commitStep (F := ZMod 17))).decisionOn (9, ()) (sent 3)).map
  fun out => (out.1, out.2.2)

-- On the claim `9` the prover sends `3`. Extraction returns `3`, a square root of `9`.
/-- info: some 3 -/
#guard_msgs in
#eval (commitKnowledge (F := ZMod 17)).extractOutcome unitDecoder (fun _ _ _ => some ()) (9, ())
  (runOutcome 9 3)

-- On the claim `9` the prover sends `5`. Extraction returns `5`, which is not a square root of
-- `9` (`5 * 5 = 8` in `ZMod 17`). The output claim fails `committedLang`. This outcome therefore
-- does not satisfy the output relation.
/-- info: some 5 -/
#guard_msgs in
#eval (commitKnowledge (F := ZMod 17)).extractOutcome unitDecoder (fun _ _ _ => some ()) (9, ())
  (runOutcome 9 5)

-- A rejected outcome gives no witness.
/-- info: none -/
#guard_msgs in
#eval (commitKnowledge (F := ZMod 17)).extractOutcome unitDecoder (fun _ _ _ => some ()) (9, ())
  ⟨sent 3, (), none⟩

/-- The extractor draws no coins: on the transcript where the prover sends `w`, it returns `w`. -/
example (x w : F) : (commitExtractor (x, ()) (sent w) ()).run = pure (some w) :=
  rfl

/-- The extracted witness is a square root of the claim exactly when the output claim of the run
is in `committedLang`. -/
example (x w : F) :
    (∀ wit ∈ (commitKnowledge (F := F)).extractOutcome unitDecoder (fun _ _ _ => some ()) (x, ())
      (runOutcome x w), squareRel (x, ()) wit) ↔ (x, ((), w)) ∈ committedLang := by
  change (∀ wit, some w = some wit → wit * wit = x) ↔ w * w = x
  exact ⟨fun h => h w rfl, fun h _ hw => Option.some.inj hw ▸ h⟩

/-! ### 3. Knowledge soundness of the first step with the computed extractor -/

/-- **Non-adaptive knowledge soundness of the first step with `commitExtractor`.** For every output
decoder `D` with decoded witness `Unit`, the verifier of the first step is non-adaptively knowledge
sound with the straight-line extractor `commitExtractor` and error `0`, from `squareRel` to the
claims in `committedLang`. -/
theorem commitStep_nonAdaptiveKnowledgeSoundnessWithExtractor
    {ProverOut : OracleTranscript (commitProtocolSpec F) → Type}
    (D : Extractor.OutputDecoder (roles := oracleRoles) (ProverOut := ProverOut)
      (WitOut := fun _ => Unit) (OracleVerifier.Output F (Committed F)) Unit) :
    (oracleVerifier (commitStep (F := F))).nonAdaptiveKnowledgeSoundnessWithExtractor
      (.ofStateless ⟨uniformDraw (commitProtocolSpec F)⟩) {z | squareRel z.1 z.2}
      {z | z.1 ∈ committedLang} D commitExtractor 0 := by
  have h := OracleVerifier.nonAdaptiveKnowledgeSoundnessWithExtractor_of_rbrKnowledgeSoundnessUsing
    (V := oracleVerifier (commitStep (F := F))) (inputRelation := {z | squareRel z.1 z.2})
    (outputRelation := {z | z.1 ∈ committedLang})
    (relOut := fun _ _ out _ => out ∈ committedLang) commitKnowledge commitKnowledge_bounded D
    (fun _ _ _ => some ()) fun _ _ _ _ _ _ _ hw => ⟨(), rfl, hw⟩
  rw [OracleVerifier.nonAdaptiveKnowledgeSoundnessWithExtractor_iff] at h ⊢
  exact AdversaryModel.knowledgeSoundnessWithExtractor_mono h
    (iSup_le fun _ => (Finset.sum_eq_zero fun _ _ => rfl).le)

/-! ### 4. Measured extraction for the first step

The extractor of the first step counts two kinds of instruction: reading the message at the step,
and decoding the output witness. Named programs for the stage maps and the decoder make the
extractor `commitExtractor` the run of a measured program, and the measured Choreo theorem bounds
its cost. The runtime tests call `straightLineProgram` itself and check which programs run: a
program that charged nothing, or that ran the stage programs after decoding failed, would fail
them. -/

/-- The instructions that the measured extractor of the first step counts. -/
inductive Instr
  /-- Read the message at a step. -/
  | read
  /-- Decode the output witness. -/
  | decode
  deriving DecidableEq, Repr

instance : Fintype Instr :=
  ⟨{.read, .decode}, fun k => by cases k <;> decide⟩

open PFunctor.FreeM (MeasuredProgram BudgetedProgram) in
/-- The budgeted program that computes `f` with one instruction of kind `k`, whose answer is `f`
at the input. -/
def instruction {A B : Type} (k : Instr) (f : A → B) : BudgetedProgram f (Instr → ℕ) where
  program :=
    { View := A
      view := id
      Op := Unit
      spec a _ := {b // b = f a}
      program _ := .liftBind () fun b => .pure b.val
      answer a _ := ⟨f a, rfl⟩
      cost _ := Pi.single k 1 }
  budget := Pi.single k 1
  realizes _ := rfl
  costAtMost _ := fun ⟨_, _⟩ => (add_zero _).le

/-- Stage programs for `commitKnowledge`: the step map reads the message with one `read`
instruction, and the root and leaf maps run without instructions. -/
def commitStages : (commitKnowledge (F := F)).MeasuredStages (Instr → ℕ) where
  root _ := .ofFun _
  step stmt _ _ pathPrefix history :=
    instruction .read ((commitKnowledge (F := F)).stageMap stmt pathPrefix history)
  leaf _ _ _ := .ofFun _

/-- The stage programs of `commitKnowledge` cost nothing at the root and the leaf and at most one
`read` at each step. -/
theorem commitStages_budgetAtMost :
    (commitStages (F := F)).BudgetAtMost 0 (Pi.single .read 1) 0 where
  root _ := le_rfl
  step := fun _ _ _ _ _ => le_rfl
  leaf _ _ _ := le_rfl

/-- `commitKnowledge` with the stage programs `commitStages`. -/
def commitMeasured : MeasuredKnowledgeStateFunction Instr oracleRoles (commitProtocolSpec F)
    (F × OracleBundle.empty.Data) (fun _ _ => Unit) (fun _ => F) squareRel
    (fun stmt tr _ => (oracleVerifier (commitStep (F := F))).validAcceptance stmt tr
      {out | out ∈ committedLang}) where
  toKnowledgeStateFunction := commitKnowledge
  stages := commitStages

/-- The program of the decoder `fun _ _ _ => some ()`, with one `decode` instruction. -/
def commitDecodeProgram (_ : F × OracleBundle.empty.Data)
    (_ : OracleTranscript (commitProtocolSpec F)) :
    PFunctor.FreeM.BudgetedProgram (fun _ : Unit => some ()) (Instr → ℕ) :=
  instruction .decode _

/-- The program that `commitExtractor` runs at a statement and transcript. -/
abbrev commitProgram :
    Extractor.StraightLineProgram oracleRoles (commitProtocolSpec F) (F × OracleBundle.empty.Data) F
      (fun _ => Unit) (Instr → ℕ) :=
  fun stmt tr => ((commitMeasured (F := F)).straightLineProgram commitDecodeProgram stmt tr).program

/-- The budget of the measured Choreo theorem for the first step: the decoding budget, plus the
leaf bound `0`, one `read` per move, and the root bound `0`. -/
def commitBudget (stmt : F × OracleBundle.empty.Data)
    (tr : OracleTranscript (commitProtocolSpec F)) :
    Instr → ℕ :=
  (commitDecodeProgram stmt tr).budget +
    (0 + (completeSpine oracleRoles tr).length • Pi.single .read 1 + 0)

/-- The charge of the execution path that the answers of a measured program pick on an input. -/
def runCost {A B : Type} (M : PFunctor.FreeM.MeasuredProgram A B (Instr → ℕ)) (a : A) :
    Instr → ℕ :=
  FreeM.Path.charge M.cost (M.program (M.view a))
    (FreeM.Path.ofHandler (M.answer (M.view a)) (M.program (M.view a)))

/-- A decoder program that spends one `decode` instruction and finds no witness. -/
def failingDecodeProgram (_ : F × OracleBundle.empty.Data)
    (_ : OracleTranscript (commitProtocolSpec F)) :
    PFunctor.FreeM.BudgetedProgram (fun _ : Unit => (none : Option Unit)) (Instr → ℕ) :=
  instruction .decode _

/-- The program of `commitMeasured` with the failing decoder `failingDecodeProgram`. -/
abbrev failingProgram :
    Extractor.StraightLineProgram oracleRoles (commitProtocolSpec F) (F × OracleBundle.empty.Data) F
      (fun _ => Unit) (Instr → ℕ) :=
  fun stmt tr =>
    ((commitMeasured (F := F)).straightLineProgram failingDecodeProgram stmt tr).program

/-- When decoding succeeds on the transcript where the prover sends `w`, `straightLineProgram`
returns `w`, charges at least one `decode` and at least one `read` instruction, and fits
`commitBudget`. -/
def decodeSucceeds [DecidableEq F] (stmt : F × OracleBundle.empty.Data) (w : F) : Bool :=
  let cost := runCost (commitProgram stmt (sent w)) ()
  decide ((commitProgram stmt (sent w)).run () = some w) && decide (0 < cost .decode) &&
    decide (0 < cost .read) && decide (∀ k, cost k ≤ commitBudget stmt (sent w) k)

/-- When the decoder spends its instruction and returns `none`, `straightLineProgram` returns
`none`, charges the same `decode` instructions as a successful decoder, and runs no stage
program: it charges no `read` instruction. -/
def decodeFails (stmt : F × OracleBundle.empty.Data) (w : F) : Bool :=
  let cost := runCost (failingProgram stmt (sent w)) ()
  decide ((failingProgram stmt (sent w)).run () = none) &&
    decide (cost .decode = (runCost (commitProgram stmt (sent w)) ()) .decode) &&
    decide (cost .read = 0)

-- The prover sends `3` on the claim `9` over `ZMod 17`. With the decoder of `commitKnowledge`,
-- both the decoder and the stage program charge an instruction.
/-- info: true -/
#guard_msgs in
#eval decodeSucceeds (F := ZMod 17) (9, ()) 3

-- With a charged decoder that finds no witness, the stage programs do not run.
/-- info: true -/
#guard_msgs in
#eval decodeFails (F := ZMod 17) (9, ()) 3

-- On every transcript of the first step over `ZMod 17`, the program returns what
-- `commitKnowledge.extractAlong` returns.
/-- info: true -/
#guard_msgs in
#eval (List.finRange 17).all fun i =>
  decide ((commitProgram (F := ZMod 17) (9, ()) (sent ((i : ℕ) : ZMod 17))).run () =
    (commitKnowledge (F := ZMod 17)).extractAlong (9, ()) (sent ((i : ℕ) : ZMod 17)) ())

/-- **Knowledge soundness of the first step with a measured extractor.** For every output decoder
`D` with decoded witness `Unit`, the verifier of the first step is non-adaptively knowledge sound
with the extractor `commitExtractor` and error `0`, from `squareRel` to the claims in
`committedLang`. The extractor returns the run of `commitProgram`, and every execution path of
that program costs at most `commitBudget`. -/
theorem commitStep_nonAdaptiveKnowledgeSoundnessWithResources
    {ProverOut : OracleTranscript (commitProtocolSpec F) → Type}
    (D : Extractor.OutputDecoder (roles := oracleRoles) (ProverOut := ProverOut)
      (WitOut := fun _ => Unit) (OracleVerifier.Output F (Committed F)) Unit) :
    (oracleVerifier (commitStep (F := F))).nonAdaptiveKnowledgeSoundnessWithResources
      (.ofStateless ⟨uniformDraw (commitProtocolSpec F)⟩) {z | squareRel z.1 z.2}
      {z | z.1 ∈ committedLang} D commitExtractor 0 commitProgram commitBudget := by
  have h := nonAdaptiveKnowledgeSoundnessWithResources_of_locallyBounded (k := 0) (e := 0)
    (inputRelation := {z | squareRel z.1 z.2}) (outputRelation := {z | z.1 ∈ committedLang})
    (relOut := fun _ _ out _ => out ∈ committedLang) _ D commitMeasured commitKnowledge_bounded
    commitStages_budgetAtMost (fun _ _ _ => some ()) commitDecodeProgram
    (fun _ _ _ _ _ _ _ hw => ⟨(), rfl, hw⟩) (fun _ => le_rfl) fun ⟨b, path⟩ =>
      (card_challengeNodesOn_sender (roles := oracleRoles) (a := OraclePos.oracle F _)
        (next := fun _ => OracleProtocolSpec.done) rfl b path).le
  rw [zero_nsmul] at h
  exact h

/-! ### 5. Knowledge soundness of the toy protocol -/

variable [SampleableType F]

/-- **Non-adaptive knowledge soundness of the toy protocol.** For every output decoder `D` with
decoded witness `Unit`, the verifier of the toy protocol is non-adaptively knowledge sound with
every challenge drawn uniformly, with error `0`, from `squareRel` to the claims in `outLang`. -/
theorem toy_nonAdaptiveKnowledgeSoundness
    {ProverOut : OracleTranscript (toyProtocolSpec F) → Type}
    (D : Extractor.OutputDecoder (roles := oracleRoles) (ProverOut := ProverOut)
      (WitOut := fun _ => Unit) (OracleVerifier.Output (F × F) (Committed F)) Unit) :
    (oracleVerifier (toy (F := F))).nonAdaptiveKnowledgeSoundness
      (.ofStateless ⟨uniformDraw (toyProtocolSpec F)⟩) {z | squareRel z.1 z.2} {z | z.1 ∈ outLang} D
      0 :=
  AdversaryModel.knowledgeSoundness_mono
    (nonAdaptiveKnowledgeSoundness_of_rbrKnowledgeSoundness (W := fun _ _ => Unit)
      (relOut := fun _ _ out _ => out ∈ outLang) _ D toy_rbrKnowledgeSoundness_uniform
      (fun _ _ _ => some ()) (fun _ _ _ _ _ _ _ hw => ⟨(), rfl, hw⟩) toy_error_le
      toy_card_challengeNodesOn)
    (by simp)

/-- **Non-adaptive knowledge soundness of the plain toy verifier.** For every world `world` for the
empty spec and every output decoder `D` with decoded witness `Unit`, the plain verifier of the toy
protocol is non-adaptively knowledge sound against `world`, with challenges drawn by
`challengeQueryImpl plainRoles (toyProtocolSpec F).toPlain` and error `0`. -/
theorem toy_toPlain_nonAdaptiveKnowledgeSoundness
    (world : StatefulOracle unifSpec ([]ₒ : OracleSpec PEmpty.{1})) [Nonempty world.State]
    {ProverOut : Transcript (toyProtocolSpec F).toPlain → Type}
    (D : Extractor.OutputDecoder (roles := plainRoles) (ProverOut := ProverOut)
      (WitOut := fun _ => Unit) (OracleVerifier.Output (F × F) (Committed F)) Unit) :
    (oracleVerifier (toy (F := F))).toPlain.nonAdaptiveKnowledgeSoundness
      (world.prod (.ofStateless (challengeQueryImpl plainRoles (toyProtocolSpec F).toPlain)))
      {z | squareRel z.1 z.2} {z | z.1 ∈ outLang} D 0 :=
  AdversaryModel.knowledgeSoundness_mono
    (Verifier.nonAdaptiveKnowledgeSoundness_of_rbrKnowledgeSoundnessUsing_uniform (k := 1) (e := 0)
      (toPlain_rbrKnowledgeSoundness (W := fun _ _ => Unit)
        (relOut := fun _ _ out _ => out ∈ outLang) _ world toy_rbrKnowledgeSoundness_uniform)
      D (fun _ _ _ => some ()) (fun _ _ _ _ _ _ _ hw => ⟨(), rfl, hw⟩)
      (fun c => toy_error_le c.erase)
      (fun path => (OracleProtocolSpec.card_challengeNodesOn_pathOfPlain _ path).trans_le
        (toy_card_challengeNodesOn _)))
    (by simp)

/-! ### 6. Sum-check

Two rounds of plain Sum-check over `ZMod 17`, with degree bound `1` and domain `{0, 1}`. The
loop is round-by-round knowledge sound with error `1 / 17` at each challenge
(`Sumcheck.Summand.sumcheck_rbrKnowledgeSoundness`), and every path meets two
challenges. The challenges of `ZMod 17` are drawn through `ZMod.finEquiv 17`. -/

section Sumcheck

open Sumcheck

local instance : Fact (Nat.Prime 17) := ⟨by decide⟩

/-- The challenges of `ZMod 17` are drawn uniformly from `Fin 17` and mapped by `ZMod.finEquiv`. -/
local instance : SampleableType (ZMod 17) := SampleableType.ofEquiv (ZMod.finEquiv 17).toEquiv

/-- **Non-adaptive knowledge soundness of two rounds of Sum-check.** For every output decoder `D`
with decoded witness `Unit`, the verifier of two rounds of plain Sum-check over `ZMod 17` is
non-adaptively knowledge sound with every challenge drawn uniformly, with error `2 / 17`. The input
relation is the Sum-check language with `2` variables left, and the output relation is the final
language. -/
theorem sumcheck_nonAdaptiveKnowledgeSoundness
    {ProverOut : OracleTranscript sumcheckTwo → Type}
    (D : Extractor.OutputDecoder (roles := oracleRoles) (ProverOut := ProverOut)
      (WitOut := fun _ => Unit)
      (OracleVerifier.Output (ZMod 17 × Unit) ((oracleSummand (ZMod 17) 1).Oracle 0)) Unit) :
    (oracleVerifier ((oracleSummand (ZMod 17) 1).sumcheck ![0, 1] 2)).nonAdaptiveKnowledgeSoundness
      (.ofStateless ⟨uniformDraw sumcheckTwo⟩)
      {z : _ × Unit | z.1 ∈ (oracleSummand (ZMod 17) 1).language ![0, 1] 2}
      {z : _ × Unit | z.1 ∈ (oracleSummand (ZMod 17) 1).language ![0, 1] 0} D (2 / 17) := by
  refine AdversaryModel.knowledgeSoundness_mono
    (nonAdaptiveKnowledgeSoundness_of_rbrKnowledgeSoundness (p := sumcheckTwo)
      (W := fun _ _ => Unit)
      (relOut := fun _ _ out _ => out ∈ (oracleSummand (ZMod 17) 1).language ![0, 1] 0)
      (k := 2) (e := 1 / 17) _ D
      ((oracleSummand (ZMod 17) 1).sumcheck_rbrKnowledgeSoundness ![0, 1] 2)
      (fun _ _ _ => some ()) (fun _ _ _ _ _ _ _ hw => ⟨(), rfl, hw⟩)
      (fun c => (sumcheckRbrError_le (ZMod 17) 1 2 c).trans_eq ?_) ?_) ?_
  · simp [ZMod.card]
  · refine fun path => (card_challengeNodesOn_repeatDownProtocolSpec_le 2 OracleProtocolSpec.done
      (fun _ => 1) 0 (fun _ path => ?_) (fun _ => le_rfl) path).trans_eq rfl
    rcases path with ⟨_, _, ⟨⟩⟩
    rw [card_challengeNodesOn_sender (h := rfl), card_challengeNodesOn_receiver (h := rfl),
      challengeNodesOn_pure, Finset.card_empty]
  · rw [nsmul_eq_mul, mul_one_div]
    norm_num

end Sumcheck

/-! ### 7. Axioms -/

/--
info: 'Choreo.ExtractionTests.commitStep_nonAdaptiveKnowledgeSoundnessWithExtractor'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms commitStep_nonAdaptiveKnowledgeSoundnessWithExtractor

/--
info: 'Choreo.ExtractionTests.commitStep_nonAdaptiveKnowledgeSoundnessWithResources' depends on
axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms commitStep_nonAdaptiveKnowledgeSoundnessWithResources

/--
info: 'Choreo.ExtractionTests.toy_nonAdaptiveKnowledgeSoundness' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms toy_nonAdaptiveKnowledgeSoundness

/--
info: 'Choreo.ExtractionTests.toy_toPlain_nonAdaptiveKnowledgeSoundness' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms toy_toPlain_nonAdaptiveKnowledgeSoundness

/--
info: 'Choreo.ExtractionTests.sumcheck_nonAdaptiveKnowledgeSoundness' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms sumcheck_nonAdaptiveKnowledgeSoundness

run_cmd do
  for decl in [``Interactive.KnowledgeStateFunction.escapeAlong_of_badChallengeAlong,
    ``Interactive.KnowledgeStateFunction.prEvent_badSeen_flip_le,
    ``Interactive.KnowledgeStateFunction.escapeAlong_of_extractOutcome,
    ``Interactive.AdversaryModel.knowledgeSoundnessWithExtractor_mono,
    ``Interactive.AdversaryModel.knowledgeSoundness_mono,
    ``Interactive.Verifier.prEvent_experiment_le_of_escape,
    ``Interactive.Verifier.nonAdaptiveKnowledgeSoundnessWithExtractor_of_rbrKnowledgeSoundnessUsing,
    ``Interactive.Verifier.nonAdaptiveKnowledgeSoundness_of_rbrKnowledgeSoundnessUsing,
    ``Interactive.Verifier.nonAdaptiveKnowledgeSoundness_of_rbrKnowledgeSoundnessUsing_uniform,
    ``Interactive.OracleVerifier.nonAdaptiveKnowledgeSoundness_of_rbrKnowledgeSoundnessUsing,
    ``OracleVerifier.nonAdaptiveKnowledgeSoundness_of_rbrKnowledgeSoundnessUsing_uniform,
    ``Interactive.Choreo.nonAdaptiveKnowledgeSoundness_of_rbrKnowledgeSoundness,
    ``Verifier.nonAdaptiveKnowledgeSoundnessWithResources.nonAdaptiveKnowledgeSoundness,
    ``Interactive.Verifier.nonAdaptiveKnowledgeSoundnessWithResources.mono,
    ``Interactive.Verifier.nonAdaptiveKnowledgeSoundnessWithResources.mapCost,
    ``OracleVerifier.nonAdaptiveKnowledgeSoundnessWithResources.nonAdaptiveKnowledgeSoundness,
    ``Interactive.OracleVerifier.nonAdaptiveKnowledgeSoundnessWithResources.mono,
    ``Interactive.OracleVerifier.nonAdaptiveKnowledgeSoundnessWithResources.mapCost,
    ``PFunctor.FreeM.MeasuredProgram.run_optionBind,
    ``PFunctor.FreeM.MeasuredProgram.Realizes.optionBind,
    ``PFunctor.FreeM.MeasuredProgram.CostAtMost.optionBind,
    ``Interactive.MeasuredKnowledgeStateFunction.run_straightLineProgram,
    ``Interactive.MeasuredKnowledgeStateFunction.straightLineProgram_costAtMost,
    ``Interactive.MeasuredKnowledgeStateFunction.straightLineExtractor_realizedBy,
    ``Interactive.MeasuredKnowledgeStateFunction.oracleStraightLineExtractor_realizedBy,
    ``Interactive.Verifier.nonAdaptiveKnowledgeSoundnessWithResources_of_rbrKnowledgeSoundnessUsing,
    ``Verifier.nonAdaptiveKnowledgeSoundnessWithResources_of_rbrKnowledgeSoundnessUsing_uniform,
    ``OracleVerifier.nonAdaptiveKnowledgeSoundnessWithResources_of_rbrKnowledgeSoundnessUsing,
    ``Interactive.Choreo.nonAdaptiveKnowledgeSoundnessWithResources_of_locallyBounded,
    ``Choreo.ExtractionTests.commitStages_budgetAtMost,
    ``Choreo.ExtractionTests.commitKnowledge_bounded] do
    for ax in ← Lean.collectAxioms decl do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax} in {decl}"

end Choreo.ExtractionTests

namespace Interactive.OracleVerifier

-- Checked here because the qualified names alone are longer than the line limit.
run_cmd do
  for decl in [``nonAdaptiveKnowledgeSoundnessWithResources_of_rbrKnowledgeSoundnessUsing_uniform,
      ``nonAdaptiveKnowledgeSoundnessWithExtractor_of_rbrKnowledgeSoundnessUsing,
      ``nonAdaptiveKnowledgeSoundnessWithResources.nonAdaptiveKnowledgeSoundnessWithExtractor] do
    for ax in ← Lean.collectAxioms decl do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax} in {decl}"

end Interactive.OracleVerifier

namespace Interactive.Verifier

-- Checked here because the qualified name alone is longer than the line limit.
run_cmd do
  for ax in ← Lean.collectAxioms
      ``nonAdaptiveKnowledgeSoundnessWithResources.nonAdaptiveKnowledgeSoundnessWithExtractor do
    unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"

end Interactive.Verifier
