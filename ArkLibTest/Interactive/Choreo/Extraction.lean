/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
import ArkLib.Interactive.Choreo.Extraction
import ArkLib.Interactive.Security.UniformKnowledgeSoundness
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
   (`OracleVerifier.nonAdaptiveKnowledgeSoundnessWithExtractor_of_rbrKnowledgeSoundness_le`).
4. Measured extraction for the first step. The program charges one `read` for the message.
   Separate runtime checks compose that program with a charged decoder and verify that a
   failed decoding skips extraction. The measured Choreo theorem
   (`Choreo.nonAdaptiveKnowledgeSoundnessWithResources_of_locallyBounded`) gives knowledge
   soundness with error `0` and bounds the cost of the extractor.
5. One extraction program for every input. A fixed program reads the message once, at price one,
   and computes the extractor on every statement, transcript and decoded witness. The first step
   therefore meets the uniform contract
   (`OracleVerifier.nonAdaptiveKnowledgeSoundnessWithUniformResources`) with error `0` and budget
   `1`. When `F` has two distinct elements, no program within budget `0` computes the extractor, so
   no access interface and program meet the uniform contract with budget `0`.
6. Non-adaptive knowledge soundness of the toy protocol from its round-by-round statement, for the
   oracle verifier (`Choreo.nonAdaptiveKnowledgeSoundness_of_rbrKnowledgeSoundness`) and for the
   plain verifier (`Verifier.nonAdaptiveKnowledgeSoundness_of_rbrKnowledgeSoundnessUsing_uniform`).
7. Non-adaptive knowledge soundness of two rounds of Sum-check over `ZMod 17`, with the positive
   error `2 / 17`.
8. The new theorems use only the standard axioms.

Section 5 was produced with Claude Code (Anthropic).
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

/-- The output decoder of the first step: `Extractor.OutputDecoder.unit`, which makes no claim and
decodes `()` from every accepted output. -/
abbrev unitDecoder : Extractor.OutputDecoder (roles := oracleRoles)
    (protocol := commitProtocolSpec F) (ProverOut := fun _ => Unit)
    (OracleVerifier.Output F (Committed F)) Unit :=
  Extractor.OutputDecoder.unit

/-- The straight-line extractor of `commitKnowledge` uses the unit witness. -/
abbrev commitExtractor :
    Extractor.OracleStraightLine (commitProtocolSpec F) (F × OracleBundle.empty.Data) F
      Unit :=
  (commitKnowledge (F := F)).oracleStraightLineExtractor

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
#eval (commitKnowledge (F := ZMod 17)).extractOutcome unitDecoder (9, ())
  (runOutcome 9 3)

-- On the claim `9` the prover sends `5`. Extraction returns `5`, which is not a square root of
-- `9` (`5 * 5 = 8` in `ZMod 17`). The output claim fails `committedLang`. This outcome therefore
-- does not satisfy the output relation.
/-- info: some 5 -/
#guard_msgs in
#eval (commitKnowledge (F := ZMod 17)).extractOutcome unitDecoder (9, ())
  (runOutcome 9 5)

-- A rejected outcome gives no witness.
/-- info: none -/
#guard_msgs in
#eval (commitKnowledge (F := ZMod 17)).extractOutcome unitDecoder (9, ())
  ⟨sent 3, (), none⟩

/-- The extractor draws no coins: on the transcript where the prover sends `w`, it returns `w`. -/
example (x w : F) : (commitExtractor (x, ()) (sent w) ()).run = pure (some w) :=
  rfl

/-- The extracted witness is a square root of the claim exactly when the output claim of the run
is in `committedLang`. -/
example (x w : F) :
    (∀ wit ∈ (commitKnowledge (F := F)).extractOutcome unitDecoder (x, ())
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
      (OracleVerifier.Output F (Committed F)) Unit) :
    (oracleVerifier (commitStep (F := F))).nonAdaptiveKnowledgeSoundnessWithExtractor
      {z | squareRel z.1 z.2}
      committedLang.unitRelation D commitExtractor 0 :=
  OracleVerifier.nonAdaptiveKnowledgeSoundnessWithExtractor_of_rbrKnowledgeSoundness_le
    (V := oracleVerifier (commitStep (F := F))) (inputRelation := {z | squareRel z.1 z.2})
    (outputRelation := committedLang.unitRelation) commitKnowledge commitKnowledge_bounded D
    fun _ => (Finset.sum_eq_zero fun _ _ => rfl).le

/-! ### 4. Measured extraction for the first step

The extractor reads the message at the step. The measured Choreo theorem bounds its cost.
The runtime tests also compose the extractor with an independent decoder program. Successful
decoding runs the stage programs, while failed decoding skips them. -/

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
      Unit (Instr → ℕ) :=
  fun stmt tr => ((commitMeasured (F := F)).straightLineProgram stmt tr).program

/-- The extractor charges one `read` per move. -/
def commitBudget (_ : F × OracleBundle.empty.Data)
    (tr : OracleTranscript (commitProtocolSpec F)) :
    Instr → ℕ :=
  0 + (completeSpine oracleRoles tr).length • Pi.single .read 1 + 0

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

/-- The composed program runs extraction only when the separate decoder succeeds. -/
def withDecoder (stmt : F × OracleBundle.empty.Data) (tr : OracleTranscript (commitProtocolSpec F))
    {f : Unit → Option Unit} (D : FreeM.BudgetedProgram f (Instr → ℕ)) :=
  ((((commitMeasured (F := F)).straightLineProgram stmt tr).optionBind
    fun _ => Nat.zero_le _).comp D).program

/-- Successful decoding and extraction each charge one instruction. The extractor alone fits
`commitBudget`. -/
def decodeSucceeds [DecidableEq F] (stmt : F × OracleBundle.empty.Data) (w : F) : Bool :=
  let tr := sent w
  let program := withDecoder stmt tr (commitDecodeProgram stmt tr)
  let cost := runCost program ()
  let extraction := runCost (commitProgram stmt tr) ()
  decide (program.run () = some w) && decide (cost .decode = 1) && decide (cost .read = 1) &&
    decide (extraction .decode = 0) && decide (extraction .read = 1) &&
    decide (∀ k, extraction k ≤ commitBudget stmt tr k)

/-- A failed decoding costs one instruction and skips the read. -/
def decodeFails (stmt : F × OracleBundle.empty.Data) (w : F) : Bool :=
  let tr := sent w
  let program := withDecoder stmt tr (failingDecodeProgram stmt tr)
  let cost := runCost program ()
  decide (program.run () = none) && decide (cost .decode = 1) && decide (cost .read = 0)

-- The prover sends `3` on the claim `9` over `ZMod 17`. With successful decoding,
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
      (OracleVerifier.Output F (Committed F)) Unit) :
    (oracleVerifier (commitStep (F := F))).nonAdaptiveKnowledgeSoundnessWithResources
      {z | squareRel z.1 z.2}
      committedLang.unitRelation D commitExtractor 0 commitProgram commitBudget := by
  have h := nonAdaptiveKnowledgeSoundnessWithResources_of_locallyBounded (k := 0) (e := 0)
    (inputRelation := {z | squareRel z.1 z.2}) (outputRelation := committedLang.unitRelation)
    _ D commitMeasured commitKnowledge_bounded
    commitStages_budgetAtMost (fun _ => le_rfl) fun ⟨b, path⟩ =>
      (card_challengeNodesOn_sender (roles := oracleRoles) (a := OraclePos.oracle F _)
        (next := fun _ => OracleProtocolSpec.done) rfl b path).le
  rw [zero_nsmul] at h
  exact h

/-! ### 5. One extraction program for every input

The uniform contract fixes the access interface, the program and the budget before any input
arrives. The program below asks for the message once and returns it. -/

/-- The operation of the uniform extractor of the first step. -/
inductive ReadMessage
  /-- Read the message that the prover sent. -/
  | read

/-- The message of the first step. -/
def message : OracleTranscript (commitProtocolSpec F) → F
  | ⟨w, _⟩ => w

/-- Access to the input of the extractor through one operation, which returns the sent message
and costs one. -/
def readAccess :
    Extractor.Access
      (Extractor.OracleInput (commitProtocolSpec F) (F × OracleBundle.empty.Data) Unit) Unit where
  ops := ⟨ReadMessage, fun _ => F⟩
  answer x _ := message x.tr
  cost _ _ := 1
  zero_eq _ h := by
    have := congrFun h ()
    contradiction

/-- Read the message and return it as the witness. -/
def readProgram : FreeM (readAccess (F := F)).ops (Option F) :=
  some <$> FreeM.lift (P := (readAccess (F := F)).ops) .read

/-- `readProgram` gives the result of `commitExtractor` on every statement, transcript and
decoded witness. -/
theorem readProgram_realizes :
    (commitExtractor (F := F)).UniformlyRealizedBy readAccess readProgram :=
  fun _ _ _ => rfl

omit [CommRing F] in
/-- Every path through `readProgram` costs at most one. -/
theorem readProgram_costAtMost : (readAccess (F := F)).CostAtMost readProgram fun _ => 1 :=
  ((readAccess (F := F)).costAtMost_lift .read).map some

-- On the claim `9` the prover sends `3`. The program returns `3` and records one read.
/-- info: (some 3, 1) -/
#guard_msgs in
#eval
  let (result, cost) := (readAccess (F := ZMod 17)).runWithCost readProgram ⟨(9, ()), sent 3, ()⟩
  (result, cost ())

/-- **Knowledge soundness of the first step with one extraction program.** For every output
decoder `D` with decoded witness `Unit`, the verifier of the first step is non-adaptively
knowledge sound with the extractor `commitExtractor` and error `0`, from `squareRel` to the claims
in `committedLang`. The fixed program `readProgram` computes `commitExtractor` on every input, and
each of its paths makes one read at price one. -/
theorem commitStep_nonAdaptiveKnowledgeSoundnessWithUniformResources
    {ProverOut : OracleTranscript (commitProtocolSpec F) → Type}
    (D : Extractor.OutputDecoder (roles := oracleRoles) (ProverOut := ProverOut)
      (OracleVerifier.Output F (Committed F)) Unit) :
    (oracleVerifier (commitStep (F := F))).nonAdaptiveKnowledgeSoundnessWithUniformResources
      {z | squareRel z.1 z.2} committedLang.unitRelation D commitExtractor 0
      readAccess readProgram fun _ => 1 :=
  ⟨commitStep_nonAdaptiveKnowledgeSoundnessWithExtractor D, readProgram_realizes,
    readProgram_costAtMost⟩

/-- **The budget cannot be zero.** When `F` has two distinct elements, no program over any access
interface computes `commitExtractor` with every path costing `0`. A program within budget `0`
returns the same result on every input, but `commitExtractor` returns `0` on the transcript that
sends `0` and `1` on the transcript that sends `1`. -/
theorem commitExtractor_not_uniformlyRealizedBy_of_costAtMost_zero [Nontrivial F] {Kind : Type}
    (A : Extractor.Access
      (Extractor.OracleInput (commitProtocolSpec F) (F × OracleBundle.empty.Data) Unit) Kind)
    (code : FreeM A.ops (Option F)) (hcost : A.CostAtMost code 0) :
    ¬ (commitExtractor (F := F)).UniformlyRealizedBy A code := by
  intro h
  have h0 : (pure (some 0) : ProbComp (Option F)) = pure (A.run code ⟨(0, ()), sent 0, ()⟩) :=
    h (0, ()) (sent 0) ()
  have h1 : (pure (some 1) : ProbComp (Option F)) = pure (A.run code ⟨(0, ()), sent 1, ()⟩) :=
    h (0, ()) (sent 1) ()
  rw [A.run_eq_of_zero hcost ⟨(0, ()), sent 1, ()⟩ ⟨(0, ()), sent 0, ()⟩, ← h0,
    OracleComp.pure_inj] at h1
  exact zero_ne_one (Option.some.inj h1).symm

/-- **The uniform contract fails at budget zero.** When `F` has two distinct elements, no access
interface and program meet the uniform contract for `commitExtractor` with budget `0`, at any
error and for any output decoder. -/
theorem commitStep_not_nonAdaptiveKnowledgeSoundnessWithUniformResources_zero [Nontrivial F]
    {Kind : Type} {ProverOut : OracleTranscript (commitProtocolSpec F) → Type}
    (D : Extractor.OutputDecoder (roles := oracleRoles) (ProverOut := ProverOut)
      (OracleVerifier.Output F (Committed F)) Unit)
    (A : Extractor.Access
      (Extractor.OracleInput (commitProtocolSpec F) (F × OracleBundle.empty.Data) Unit) Kind)
    (code : FreeM A.ops (Option F)) (ε : ℝ≥0∞) :
    ¬ (oracleVerifier (commitStep (F := F))).nonAdaptiveKnowledgeSoundnessWithUniformResources
      {z | squareRel z.1 z.2} committedLang.unitRelation D commitExtractor ε A code 0 :=
  fun h => commitExtractor_not_uniformlyRealizedBy_of_costAtMost_zero A code h.2.2 h.2.1

/-! ### 6. Knowledge soundness of the toy protocol -/

variable [SampleableType F]

/-- **Non-adaptive knowledge soundness of the toy protocol.** For every output decoder `D` with
decoded witness `Unit`, the verifier of the toy protocol is non-adaptively knowledge sound with
every challenge drawn uniformly, with error `0`, from `squareRel` to the claims in `outLang`. -/
theorem toy_nonAdaptiveKnowledgeSoundness
    {ProverOut : OracleTranscript (toyProtocolSpec F) → Type}
    (D : Extractor.OutputDecoder (roles := oracleRoles) (ProverOut := ProverOut)
      (OracleVerifier.Output (F × F) (Committed F)) Unit) :
    (oracleVerifier (toy (F := F))).nonAdaptiveKnowledgeSoundness
      {z | squareRel z.1 z.2}
      outLang.unitRelation D 0 :=
  AdversaryModel.knowledgeSoundness_mono
    (nonAdaptiveKnowledgeSoundness_of_rbrKnowledgeSoundness _ D toy_rbrKnowledgeSoundness_uniform
      toy_error_le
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
      (OracleVerifier.Output (F × F) (Committed F)) Unit) :
    (oracleVerifier (toy (F := F))).toPlain.nonAdaptiveKnowledgeSoundness world
      {z | squareRel z.1 z.2} outLang.unitRelation D 0 :=
  AdversaryModel.knowledgeSoundness_mono
    (Verifier.nonAdaptiveKnowledgeSoundness_of_rbrKnowledgeSoundnessUsing_uniform (k := 1) (e := 0)
      (world := world) (toPlain_rbrKnowledgeSoundness _ world toy_rbrKnowledgeSoundness_uniform)
      D
      (fun c => toy_error_le c.erase)
      (fun path => (OracleProtocolSpec.card_challengeNodesOn_pathOfPlain _ path).trans_le
        (toy_card_challengeNodesOn _)))
    (by simp)

/-! ### 7. Sum-check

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
      (OracleVerifier.Output (ZMod 17 × Unit) ((oracleSummand (ZMod 17) 1).Oracle 0)) Unit) :
    (oracleVerifier ((oracleSummand (ZMod 17) 1).sumcheck ![0, 1] 2)).nonAdaptiveKnowledgeSoundness
      ((oracleSummand (ZMod 17) 1).language ![0, 1] 2).unitRelation
      ((oracleSummand (ZMod 17) 1).language ![0, 1] 0).unitRelation D (2 / 17) := by
  refine AdversaryModel.knowledgeSoundness_mono
    (nonAdaptiveKnowledgeSoundness_of_rbrKnowledgeSoundness (p := sumcheckTwo)
      (k := 2) (e := 1 / 17) _ D
      ((oracleSummand (ZMod 17) 1).sumcheck_rbrKnowledgeSoundness ![0, 1] 2)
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

/-! ### 8. Axioms -/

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
    ``Choreo.ExtractionTests.commitStep_nonAdaptiveKnowledgeSoundnessWithUniformResources,
    ``Choreo.ExtractionTests.commitExtractor_not_uniformlyRealizedBy_of_costAtMost_zero,
    ``Choreo.ExtractionTests.commitStep_not_nonAdaptiveKnowledgeSoundnessWithUniformResources_zero,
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
      ``nonAdaptiveKnowledgeSoundnessWithExtractor_of_rbrKnowledgeSoundnessUsing_le,
      ``nonAdaptiveKnowledgeSoundnessWithExtractor_of_rbrKnowledgeSoundness_le,
      ``nonAdaptiveKnowledgeSoundness_of_rbrKnowledgeSoundnessUsing_le,
      ``nonAdaptiveKnowledgeSoundness_of_rbrKnowledgeSoundness_le,
      ``nonAdaptiveSoundnessWithOracle_mono,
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
