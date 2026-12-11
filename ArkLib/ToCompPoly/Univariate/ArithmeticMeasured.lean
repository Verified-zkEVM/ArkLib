/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import ArkLib.ToCompPoly.Univariate.ArithmeticCost
public import VCVio.OracleComp.QueryTracking.MeasuredProgram

/-!
# Arithmetic programs as measured programs

A program over the arithmetic instruction set `ArithmeticSpec F` is measured by
`profileArithmetic`, which runs it with the certified handler `arithmeticAnswer` and adds the unit
charges `arithmeticCost` of its instructions. PolyFun's `PFunctor.FreeM.MeasuredProgram` measures
a program by the charges of all its completed paths instead. This module connects the two.

Every answer of `ArithmeticSpec F` is the handler's answer (`eq_arithmeticAnswer`): an answer
type is either a subtype that fixes its value, or `Unit`. A program over `ArithmeticSpec F`
therefore has exactly one completed path, the one that the handler selects, and its profile is the
charge of that path (`profileArithmetic_eq_charge`). A bound on the profile of every input's
program is then a bound on every completed path.

## Main definitions

* `CompPoly.arithmeticMeasuredProgram`: a family of arithmetic programs, indexed by the input, as a
  measured program. The view is the input, the answers are `arithmeticAnswer` and the prices are
  `arithmeticCost`.
* `CompPoly.arithmeticBudgetedProgram`: a family of certified arithmetic programs for a function
  `f`, with a profile bound, as a `PFunctor.FreeM.BudgetedProgram` for `f`.

## Main statements

* `CompPoly.run_arithmeticMeasuredProgram`: the run is the result of the profile.
* `CompPoly.costAtMost_arithmeticMeasuredProgram_iff`: a budget bounds every completed path
  exactly when it bounds the profile of every input's program.

## Implementation notes

The view is the identity. The measured program therefore charges nothing outside the instructions
of the program. What the program itself leaves uncharged, such as index arithmetic and the code
between instructions, stays uncharged. Each use must say what that is.
-/

@[expose] public section

namespace CompPoly

open OracleComp OracleSpec PFunctor.FreeM

variable {F : Type} [Zero F] [Add F] [Sub F] [Mul F] [Inv F] [DecidableEq F]
variable {Input Result : Type}

/-- **An arithmetic program as a measured program.** Its view is the input, its interface is
`ArithmeticSpec F`, its answers are those of the certified handler `arithmeticAnswer`, and each
instruction costs its unit vector `arithmeticCost`. -/
def arithmeticMeasuredProgram (program : Input → OracleComp (ArithmeticSpec F) Result) :
    MeasuredProgram Input Result ArithmeticCost where
  View := Input
  view := id
  Op := ArithmeticOp F
  spec _ := ArithmeticSpec F
  program := program
  answer _ op := arithmeticAnswer op
  cost := arithmeticCost

/-- The run of `arithmeticMeasuredProgram program` on `x` is the result of the profile of
`program x`. -/
theorem run_arithmeticMeasuredProgram (program : Input → OracleComp (ArithmeticSpec F) Result)
    (x : Input) :
    (arithmeticMeasuredProgram program).run x = (profileArithmetic (program x)).1 := by
  rw [← (arithmeticMeasuredProgram program).runAdd_fst_eq_run x]
  rfl

/-- **Every path costs the profile.** A budget bounds every completed path of
`arithmeticMeasuredProgram program` exactly when it bounds the profile of `program x` for every
input `x`. -/
theorem costAtMost_arithmeticMeasuredProgram_iff
    (program : Input → OracleComp (ArithmeticSpec F) Result) (budget : ArithmeticCost) :
    (arithmeticMeasuredProgram program).CostAtMost budget ↔
      ∀ x, (profileArithmetic (program x)).2 ≤ budget := by
  refine ⟨fun h x => ?_, fun h => ?_⟩
  · exact h.runAdd_le (M := arithmeticMeasuredProgram program) x
  · exact MeasuredProgram.costAtMost_of_runAdd_le _ budget
      (fun _ op u => eq_arithmeticAnswer op u) h

/-- **A certified arithmetic program as a budgeted program.** If `program x` returns `f x`, in its
result type, and its profile is at most `budget` for every input `x`, then
`arithmeticMeasuredProgram` of the underlying values realizes `f` within `budget`. -/
def arithmeticBudgetedProgram (f : Input → Result)
    (program : (x : Input) → OracleComp (ArithmeticSpec F) {r : Result // r = f x})
    (budget : ArithmeticCost) (hbudget : ∀ x, (profileArithmetic (program x)).2 ≤ budget) :
    BudgetedProgram f ArithmeticCost where
  program := arithmeticMeasuredProgram fun x => Subtype.val <$> program x
  budget := budget
  realizes x := by
    rw [run_arithmeticMeasuredProgram, profileArithmetic_map]
    exact ((profileArithmetic (program x)).1.property).symm
  costAtMost := (costAtMost_arithmeticMeasuredProgram_iff _ budget).2 fun x => by
    rw [profileArithmetic_map]
    exact hbudget x

/-- The budget of `arithmeticBudgetedProgram` is the given budget. -/
@[simp]
theorem arithmeticBudgetedProgram_budget (f : Input → Result)
    (program : (x : Input) → OracleComp (ArithmeticSpec F) {r : Result // r = f x})
    (budget : ArithmeticCost) (hbudget : ∀ x, (profileArithmetic (program x)).2 ≤ budget) :
    (arithmeticBudgetedProgram f program budget hbudget).budget = budget :=
  rfl

end CompPoly
