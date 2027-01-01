/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/
module

public import PolyFun.PFunctor.Free.Cost.Measured
public import VCVio.OracleComp.QueryTracking.DeterminedCost
import VCVio.OracleComp.SimSemantics.SimulateQ.Option

/-!
# Fixed programs with charged access to their inputs

A program over `Extractor.Access` receives the input only through answers to operations.
The program, the types of the answers and the price list are fixed before any input is supplied.
An operation that costs zero must give the same answer on every input.

`Access.runWithCost` uses VCVio's writer to charge each request when the program makes it.
`Access.runWithCost_eq` identifies the recorded cost with the charge of the selected path.

`Access.path_eq_of_agree_of_charge_le` shows what the charge of a single run tells us. Any
other input agreeing on answers to operations affordable within that charge selects the same
path. If even one run costs zero, the result is constant on all inputs.

The choice of operations still matters. A field lookup and a request for the entire witness
can each cost one in different interfaces. The budget counts declared operations only. It
excludes the work of implementing the answers and all computation between operations.

Parts of this file were produced with Codex.
-/

@[expose] public section

namespace Interactive.Extractor

open PFunctor FreeM

/-- The information supplied by an operation and the price of asking for it. A free operation
can inspect its arguments, but the answer is independent of the input. -/
structure Access (Input Kind : Type) where
  /-- Operation names and their response types. -/
  ops : PFunctor.{0, 0}
  /-- The handler alone receives the runtime input. -/
  answer : Input → (op : ops.A) → ops.B op
  /-- Each operation has a fixed price in every coordinate. -/
  cost : ops.A → Kind → ℕ
  /-- No input information comes for free. -/
  zero_eq : ∀ op, cost op = 0 → ∀ x y, answer x op = answer y op

namespace Access

variable {Input Kind α β : Type} (A : Access Input Kind)

/-- Supply the input to the handler and execute the fixed program. -/
def run (code : FreeM A.ops α) (x : Input) : α :=
  (code.liftM fun op => (pure (A.answer x op) : Id _)).run

open OracleComp in
/-- Answer and charge each request in a single run. -/
def runWithCost (code : FreeM A.ops α) (x : Input) : α × (Kind → ℕ) :=
  (simulateQ ((QueryImpl.ofFn (spec := A.ops.B) (A.answer x)).withAddCost A.cost) code).runAdd

/-- The writer preserves the result and records the charge of the path selected by the input. -/
theorem runWithCost_eq (code : FreeM A.ops α) (x : Input) :
    A.runWithCost code x =
      (A.run code x, Path.charge A.cost code (Path.ofHandler (A.answer x) code)) := by
  rw [runWithCost, AddWriterT.runAdd, QueryImpl.run_simulateQ_withAddCost_id, output_ofHandler]
  rfl

/-- Every path through the fixed program fits `budget`, even if no input gives that sequence
of answers. -/
abbrev CostAtMost (code : FreeM A.ops α) (budget : Kind → ℕ) : Prop :=
  WorstCaseCostBound (spec := A.ops.B) code A.cost budget

/-- Package the program and handler using PolyFun's unrestricted interface. Its input view
determines only the answers. -/
def measured (code : FreeM A.ops α) : MeasuredProgram Input α (Kind → ℕ) :=
  MeasuredProgram.ofFamily (fun _ => code) A.answer A.cost

theorem measured_run (code : FreeM A.ops α) (x : Input) : (A.measured code).run x = A.run code x :=
  rfl

variable {A} {code : FreeM A.ops α} {budget : Kind → ℕ}

theorem CostAtMost.measured (h : A.CostAtMost code budget) :
    (A.measured code).CostAtMost budget :=
  fun _ => h

/-- The recorded charge of each run fits the program's budget. -/
theorem CostAtMost.runWithCost_le (h : A.CostAtMost code budget) (x : Input) :
    (A.runWithCost code x).2 ≤ budget :=
  OracleComp.worstCaseCostBound_runAdd_withAddCost_le h (QueryImpl.ofFn (A.answer x))

theorem CostAtMost.map (h : A.CostAtMost code budget) (f : α → β) :
    A.CostAtMost (f <$> code) budget :=
  (worstCaseCostBound_map_iff (spec := A.ops.B) code f A.cost budget).mpr h

variable (A)

@[simp]
theorem run_pure (a : α) (x : Input) : A.run (pure a) x = a := rfl

@[simp]
theorem run_bind (code : FreeM A.ops α) (f : α → FreeM A.ops β) (x : Input) :
    A.run (code >>= f) x = A.run (f (A.run code x)) x := by
  simp only [run, FreeM.liftM_bind]
  rfl

@[simp]
theorem run_lift (op : A.ops.A) (x : Input) : A.run (FreeM.lift op) x = A.answer x op :=
  rfl

/-- A single request costs its declared price, whatever the reply. -/
theorem costAtMost_lift (op : A.ops.A) : A.CostAtMost (FreeM.lift op) (A.cost op) :=
  worstCaseCostBound_query (spec := A.ops.B) op A.cost

@[simp]
theorem run_map (f : α → β) (code : FreeM A.ops α) (x : Input) :
    A.run (f <$> code) x = f (A.run code x) := by
  rw [← LawfulMonad.bind_pure_comp, run_bind, run_pure]

@[simp]
theorem run_ofFnM {n : ℕ} (f : Fin n → FreeM A.ops α) (x : Input) :
    A.run (Vector.ofFnM f) x = Vector.ofFn fun i => A.run (f i) x := by
  let ans := QueryImpl.ofFn (spec := A.ops.B) (A.answer x)
  change Id.run (simulateQ ans (Vector.ofFnM f)) = _
  rw [OracleComp.simulateQ_ofFnM, Vector.idRun_ofFnM]
  rfl

/-- An input agreeing with `x` on every individually affordable operation selects the same
path. Only the charge of the run on `x` needs a bound. -/
theorem path_eq_of_agree_of_charge_le (x y : Input)
    (h : Path.charge A.cost code (Path.ofHandler (A.answer x) code) ≤ budget)
    (agree : ∀ op, A.cost op ≤ budget → A.answer x op = A.answer y op) :
    Path.ofHandler (A.answer x) code = Path.ofHandler (A.answer y) code := by
  refine (Path.ofHandler_eq_of_agree_positions _ _ _ ?_).symm
  intro op hop
  apply Eq.symm
  apply agree
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hop
  rw [Path.charge_eq_traceList_charge, TraceList.charge] at h
  exact (List.le_sum_of_mem (List.mem_map.mpr ⟨i, hi, rfl⟩)).trans h

/-- The same agreement suffices for the two results to coincide. -/
theorem run_eq_of_agree_of_charge_le (x y : Input)
    (h : Path.charge A.cost code (Path.ofHandler (A.answer x) code) ≤ budget)
    (agree : ∀ op, A.cost op ≤ budget → A.answer x op = A.answer y op) :
    A.run code x = A.run code y := by
  have eq := congrArg (output code) (A.path_eq_of_agree_of_charge_le x y h agree)
  rw [output_ofHandler, output_ofHandler] at eq
  exact eq

/-- A uniform budget suffices for the comparison at any pair of inputs. -/
theorem run_eq_of_agree (h : A.CostAtMost code budget) (x y : Input)
    (agree : ∀ op, A.cost op ≤ budget → A.answer x op = A.answer y op) :
    A.run code x = A.run code y :=
  A.run_eq_of_agree_of_charge_le x y (h _) agree

/-- One run with zero recorded cost forces the same result on every input. -/
theorem run_eq_of_zero_cost (x y : Input) (h : (A.runWithCost code x).2 = 0) :
    A.run code x = A.run code y := by
  rw [runWithCost_eq] at h
  exact A.run_eq_of_agree_of_charge_le x y h.le fun op hop =>
    A.zero_eq op (nonpos_iff_eq_zero.mp hop) x y

/-- Every program that fits the zero budget gives the same result on every input. -/
theorem run_eq_of_zero (h : A.CostAtMost code 0) (x y : Input) :
    A.run code x = A.run code y :=
  A.run_eq_of_zero_cost x y (nonpos_iff_eq_zero.mp (h.runWithCost_le x))

/-! ## Local computation on the results of charged reads -/

variable (M : MeasuredProgram α β (Kind → ℕ))

/-- Combine the access operations with those of a local measured program. A local operation
carries the view on which it runs. Its answer has no further access to the input. -/
def withLocal : Access Input Kind where
  ops := A.ops + PFunctor.sigma (fun v => ⟨M.Op, M.spec v⟩)
  answer x op := by
    cases op with
    | inl a => exact A.answer x a
    | inr q => exact M.answer q.1 q.2
  cost := Sum.elim A.cost fun q => M.cost q.2
  zero_eq := by
    rintro (op | op)
    · exact A.zero_eq op
    · exact fun _ _ _ => rfl

/-- Run a fixed access program and give its result to a measured local computation. The
local program's uncharged view is a function only of what the first program returned. -/
def postprocess (code : FreeM A.ops α) : FreeM (A.withLocal M).ops β := do
  let a ← code.mapLens (Q := (A.withLocal M).ops) ⟨Sum.inl, fun _ b => b⟩
  (M.program (M.view a)).mapLens ⟨fun op => Sum.inr ⟨M.view a, op⟩, fun _ b => b⟩

theorem run_postprocess (code : FreeM A.ops α) (x : Input) :
    (A.withLocal M).run (A.postprocess M code) x = M.run (A.run code x) := by
  simp only [run, postprocess, FreeM.liftM_bind, FreeM.liftM_mapLens]
  rfl

/-- The price of a particular run splits at the actual intermediate result. -/
theorem runWithCost_postprocess (code : FreeM A.ops α) (x : Input) :
    let v := M.view (A.run code x)
    ((A.withLocal M).runWithCost (A.postprocess M code) x).2 =
      (A.runWithCost code x).2 +
        Path.charge M.cost (M.program v) (Path.ofHandler (M.answer v) (M.program v)) := by
  intro v
  simp only [runWithCost_eq, postprocess]
  erw [Path.ofHandler_bind, Path.charge_joinBind, Path.charge_pullMapLens,
    Path.pullMapLens_ofHandler, Path.charge_pullMapLens, Path.pullMapLens_ofHandler,
    output_ofHandler, FreeM.liftM_mapLens]
  rfl

/-- The two path budgets add, including for views selected by any sequence of answers. -/
theorem costAtMost_postprocess {code : FreeM A.ops α} {B : Kind → ℕ}
    (h : A.CostAtMost code budget) (hM : M.CostAtMost B) :
    (A.withLocal M).CostAtMost (A.postprocess M code) (budget + B) :=
  Path.charge_bind_mapLens_le _ _ _ _ (fun _ => rfl) (fun _ _ => rfl) h
    fun a => hM (M.view a)

end Access
end Interactive.Extractor
