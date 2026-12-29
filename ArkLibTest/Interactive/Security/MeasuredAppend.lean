/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
import ArkLib.Interactive.Security.Composition.MeasuredStages

/-!
# Measured extraction across an append seam

The prefix protocol has two public messages in `Fin 4` and the suffix protocol has none. Every
witness is a natural number. Extraction along `tr₁ ++ tr₂` runs the suffix root map
`w ↦ 3 * w` (or `none` at `0`), then the prefix leaf map `w ↦ w + 1`, then the prefix step map
`w ↦ 2 * w + x` at the second and at the first move `x`, then the prefix root map `some`. These
maps do not commute. The suffix root, prefix leaf and prefix step programs each run one
instruction of their own kind, and the root programs of the prefix and the leaf program of the
suffix run none.

The tests run `MeasuredStages.appendProgramAlong` on the transcript with moves `1, 2`. They check
the extracted witness, and that the run executes each of the suffix root and the prefix leaf once
and the prefix step twice. Its budget is the sum of the budgets of the two parts, which is the
charge of the run: the seam is budgeted once, although the prefix has two moves. On the output
witness `0` the suffix root returns `none`, and the run executes no prefix instruction. The stage
programs of `MeasuredStages.append` return the same witness with the same charge, but their budget
counts the seam once per prefix move.
-/

open PFunctor PFunctor.FreeM Interactive Interaction

namespace Interactive.MeasuredAppendTests

/--
info: 'Interactive.KnowledgeStateFunction.MeasuredStages.appendProgramAlong_budget' depends on
axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms KnowledgeStateFunction.MeasuredStages.appendProgramAlong_budget

/-- The instruction kinds of the stages at the seam. -/
inductive Kind
  | suffixRoot
  | prefixLeaf
  | prefixStep
  deriving DecidableEq

/-- Instruction counts by kind. -/
abbrev Cost : Type := Kind → ℕ

/-- One instruction of kind `k`, whose answer is `f` of the input. -/
def oneInstruction {Input Result : Type} (k : Kind) (f : Input → Result) :
    BudgetedProgram f Cost where
  program :=
    { View := Input
      view := id
      Op := Unit
      spec v _ := {r : Result // r = f v}
      program _ := FreeM.liftBind () fun r => FreeM.pure r.val
      answer v _ := ⟨f v, rfl⟩
      cost _ := Pi.single k 1 }
  budget := Pi.single k 1
  realizes _ := rfl
  costAtMost _ p := by
    rcases p with ⟨_, _⟩
    exact (add_zero _).le

/-- Two public messages in `Fin 4`. -/
abbrev twoMoves : ProtocolSpec :=
  .liftBind (.message (Fin 4)) fun _ => .liftBind (.message (Fin 4)) fun _ => .pure ⟨⟩

/-- The empty suffix after every prefix. -/
abbrev noMoves : Path twoMoves → ProtocolSpec := fun _ => .pure ⟨⟩

/-- The prefix state function: the leaf map adds `1`, the step map at move `x` doubles and adds
`x`, and the root map is `some`. -/
def prefixState : KnowledgeStateFunction plainRoles twoMoves Unit (fun _ _ => ℕ) (fun _ => ℕ)
    (fun _ _ => True) (fun _ _ _ => True) where
  Witness _ {_} _ _ := ℕ
  toFun _ {_} _ _ _ := True
  extractRoot _ w := some w
  extractStep _ {_ _} pathPrefix _ x w := by
    cases pathPrefix with
    | root => exact 2 * w + x.val
    | down _ tail =>
      cases tail with
      | root => exact 2 * w + x.val
      | down _ tail => cases tail
  extractLeaf _ _ _ w := w + 1
  emptyTranscript _ w _ := ⟨w, rfl, trivial⟩
  proverMove _ _ _ _ _ _ _ := trivial
  fullTranscript _ _ _ _ _ := trivial

/-- The suffix state function on the empty protocol: the root map triples a nonzero witness and
fails at `0`. -/
def suffixState : KnowledgeStateFunction plainRoles (.pure ⟨⟩ : ProtocolSpec) Unit (fun _ _ => ℕ)
    (fun _ => ℕ) (fun _ _ => True) (fun _ _ w => w ≠ 0) where
  Witness _ {_} _ _ := ℕ
  toFun _ {_} _ _ w := w ≠ 0
  extractRoot _ w := if w = 0 then none else some (3 * w)
  extractStep _ {_ _} pathPrefix _ _ _ := nomatch pathPrefix
  extractLeaf _ _ _ w := w
  emptyTranscript _ w h := ⟨3 * w, ite_eq_right h, trivial⟩
  proverMove pathPrefix _ _ _ _ _ _ := nomatch pathPrefix
  fullTranscript _ _ _ _ h := h

/-- A true suffix root state extracts a prefix output witness. -/
theorem seam : ∀ (_tr₁ : Transcript twoMoves) (stmt : Unit) (w : ℕ),
    suffixState.toFun stmt (.root _) ⟨⟩ w →
      ∃ wit, suffixState.extractRoot stmt w = some wit ∧ True :=
  fun _ _ w h => ⟨3 * w, ite_eq_right h, trivial⟩

/-- The prefix stages: one step instruction and one leaf instruction, and a free root. -/
def prefixStages : prefixState.MeasuredStages Cost where
  root _ := BudgetedProgram.ofFun _
  step _ _ _ pathPrefix history :=
    oneInstruction .prefixStep (prefixState.stageMap () pathPrefix history)
  leaf _ pathPrefix history :=
    oneInstruction .prefixLeaf (prefixState.extractLeaf () pathPrefix history)

/-- The suffix stages: one root instruction and a free leaf. -/
def suffixStages : suffixState.MeasuredStages Cost where
  root _ := oneInstruction .suffixRoot (suffixState.extractRoot ())
  step _ _ _ pathPrefix _ := nomatch pathPrefix
  leaf _ _ _ := BudgetedProgram.ofFun _

/-- The prefix transcript with the moves `1, 2`. -/
abbrev prefixTranscript : Transcript twoMoves := ⟨(1 : Fin 4), ⟨(2 : Fin 4), ⟨⟩⟩⟩

/-- The composed program along the prefix transcript followed by the empty suffix. -/
def composed :=
  KnowledgeStateFunction.MeasuredStages.appendProgramAlong (protocol₂ := noMoves)
    (W := fun _ _ => ℕ) (validOutput := fun _ _ w => w ≠ 0) (F₂ := fun _ => suffixState)
    prefixStages (fun _ => suffixStages) seam () prefixTranscript ⟨⟩

/-- The charge of the path that the deterministic answers pick on input `i`. -/
def runCharge {Input Result : Type} (M : MeasuredProgram Input Result Cost) (i : Input) : Cost :=
  Path.charge M.cost (M.program (M.view i)) (Path.ofHandler (M.answer (M.view i)) _)

/-- A cost as its counts of suffix root, prefix leaf and prefix step instructions. -/
def counts (c : Cost) : ℕ × ℕ × ℕ := (c .suffixRoot, c .prefixLeaf, c .prefixStep)

/-- The run is extraction along the composed transcript. -/
example (w : ℕ) :
    composed.program.run w =
      (KnowledgeStateFunction.append (protocol₂ := noMoves) (W := fun _ _ => ℕ)
        (validOutput := fun _ _ w => w ≠ 0) prefixState (fun _ => suffixState) seam).extractAlong ()
        (Generic.Transcript.append twoMoves noMoves prefixTranscript ⟨⟩) w :=
  (composed.realizes w).symm

/-- The budget is the sum of the budgets of the two parts. -/
example :
    composed.budget = (prefixStages.programAlong () prefixTranscript).budget +
      (suffixStages.programAlong () ⟨⟩).budget :=
  KnowledgeStateFunction.MeasuredStages.appendProgramAlong_budget _ _ _ _ _ _

-- On the output witness `5`: the suffix root gives `15`, the prefix leaf `16`, the step at the
-- second move `2 * 16 + 2 = 34` and the step at the first move `2 * 34 + 1 = 69`. The run executes
-- each of the suffix root and the prefix leaf once and the prefix step twice.
/-- info: (some 69, 1, 1, 2) -/
#guard_msgs in
#eval (composed.program.run 5, counts (runCharge composed.program 5))

-- The budget is the charge of the run on a nonzero witness: one seam and two prefix steps.
/-- info: (1, 1, 2) -/
#guard_msgs in
#eval counts composed.budget

-- On the output witness `0` the suffix root fails, and the run executes no prefix instruction.
/-- info: (none, 1, 0, 0) -/
#guard_msgs in
#eval (composed.program.run 0, counts (runCharge composed.program 0))

/-- A bound on the suffix root budget plus the prefix leaf budget. -/
abbrev seamBound : Cost := Pi.single .suffixRoot 1 + Pi.single .prefixLeaf 1

/-- The stage programs of the appended state function. -/
def stages :=
  KnowledgeStateFunction.MeasuredStages.append (protocol₂ := noMoves) (W := fun _ _ => ℕ)
    (validOutput := fun _ _ w => w ≠ 0) (F₂ := fun _ => suffixState) prefixStages
    (fun _ => suffixStages) seam seamBound fun _ _ _ => le_rfl

/-- The prefix transcript followed by the empty suffix transcript. -/
abbrev appendedTranscript := Generic.Transcript.append twoMoves noMoves prefixTranscript ⟨⟩

-- The stage programs compute the same extraction as `composed`, with the same charge.
/-- info: [true, true] -/
#guard_msgs in
#eval [5, 0].map fun w =>
  (stages.programAlong () appendedTranscript).program.run w == composed.program.run w &&
    counts (runCharge (stages.programAlong () appendedTranscript).program w) ==
      counts (runCharge composed.program w)

-- The budget of the stage programs is at least that of `composed` in every coordinate. Today it
-- is larger, since every prefix step reserves the seam; the test does not pin by how much, so that
-- a sound tightening of the stage budgets still passes.
/-- info: true -/
#guard_msgs in
#eval
  let (a₁, a₂, a₃) := counts (stages.programAlong () appendedTranscript).budget
  let (b₁, b₂, b₃) := counts composed.budget
  decide (b₁ ≤ a₁ ∧ b₂ ≤ a₂ ∧ b₃ ≤ a₃)

end Interactive.MeasuredAppendTests
