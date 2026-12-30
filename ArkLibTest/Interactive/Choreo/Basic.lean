/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/

import ArkLib.Interactive.Choreo.Erase
import ArkLib.Interactive.Security.Completeness
import Mathlib.Data.ZMod.Basic

/-!
# Acceptance tests for `Choreo`

1. Plain-mode `PlainChoreo` test: `#guard_msgs` execution, `Choreo.verifier`, `Choreo.reduction`,
   unconditional plain endpoint projection (`Choreo.reduction_run_eq_jointRun`), and a check that
   the verifier does not depend on the honest prover (`Choreo.toPublic`).
2. Oracle-mode Sumcheck (`sumcheckRoundScript`): `#guard_msgs` tests over `ZMod 17` and
   `OracleReduction.completenessUsing draw` at error zero for every lossless draw.
3. Virtual oracle `linComb` and `batchedFriBatchScript` with `#guard_msgs` check over `ZMod 17`.
4. `Choreo.erase` commutation checks (both theorem-level and `#guard_msgs` over `ZMod 17`).
5. Universe, smart-constructor, `mapBundle` transport, `oracleAccepts`, and deterministic `#eval`
   execution checks. A public script written on its own (`Choreo.Public.oracleVerifier`) runs, and
   equals the verifier of a script whose honest prover is noncomputable.
6. Axiom-cleanliness guards (`Lean.collectAxioms`).
7. `VerifierComp.sumFin` on an empty domain and with passing and failing checks.
8. `for` loops in `VerifierComp`: a loop with a `let mut` counter, evaluated directly and through
   `VerifierComp.eval_forIn`, and nested loops without state evaluated by `simp`.
-/

open Interactive Choreo Interaction PFunctor FreeM Interaction.TwoParty.Lens OracleComp
open scoped ENNReal

namespace Choreo.BasicTests

/-! ### 1. Plain-mode `PlainChoreo` test -/

section PlainTest

/-- Simple 1-round plain protocol: prover sends `a : R`, verifier sends challenge `c : R`,
verifier checks `a + 1 = stmt` and outputs `a * c`. -/
def plainMulProtocolSpec (R : Type) : ProtocolSpec :=
  ProtocolSpec.message R fun _ => ProtocolSpec.challenge R ProtocolSpec.done

/-- Plain choreography checking `a + 1 = stmt` and returning `a * c`. -/
def plainMulChoreo {R : Type} [Add R] [Mul R] [One R] [DecidableEq R] (stmt : R) :
    PlainChoreo R Unit R (plainMulProtocolSpec R) :=
  .plainSendDet R (fun wit => ⟨wit, ()⟩) fun a =>
  .challenge R fun c =>
  .check "witness_plus_one" (decide (a + 1 = stmt)) <|
  .plainDone (a * c)

-- Accepting plain transcript over `ZMod 17`: `stmt = 5`, `wit = 4`, `c = 3` -> `4 * 3 = 12`.
/-- info: true -/
#guard_msgs in
#eval
  let tr : Transcript (plainMulProtocolSpec (ZMod 17)) := ⟨(4 : ZMod 17), ⟨(3 : ZMod 17), ⟨⟩⟩⟩
  let ev := (plainMulChoreo (5 : ZMod 17)).eval () tr
  ev.1.all VerifierCheck.holds && (ev.2.1 == (12 : ZMod 17))

-- Rejecting plain transcript over `ZMod 17`: `stmt = 5`, `wit = 6` -> check fails.
/-- info: true -/
#guard_msgs in
#eval
  let tr : Transcript (plainMulProtocolSpec (ZMod 17)) := ⟨(6 : ZMod 17), ⟨(3 : ZMod 17), ⟨⟩⟩⟩
  let ev := (plainMulChoreo (5 : ZMod 17)).eval () tr
  ev.1 == [⟨"witness_plus_one", false⟩]

/-- Unconditional plain-mode endpoint projection example for `plainMulChoreo`. -/
theorem plainMul_run_eq {R : Type} [Add R] [Mul R] [One R] [DecidableEq R] (stmt wit : R) :
    (Interactive.Choreo.reduction (plainMulChoreo (R := R))).run stmt wit =
      Interactive.Choreo.plainJointRun (plainMulChoreo (R := R)) stmt wit :=
  Interactive.Choreo.reduction_run_eq_jointRun (plainMulChoreo (R := R)) stmt wit

/-- The same protocol with a different honest prover: it sends `wit + wit` instead of `wit`, and
keeps a private state of type `R` instead of `Unit`. -/
def plainMulChoreo' {R : Type} [Add R] [Mul R] [One R] [DecidableEq R] (stmt : R) :
    PlainChoreo R R R (plainMulProtocolSpec R) :=
  .plainSendDet R (fun wit => ⟨wit + wit, wit⟩) fun a =>
  .challenge R fun c =>
  .check "witness_plus_one" (decide (a + 1 = stmt)) <|
  .plainDone (a * c)

/-- The verifier reads only the public part of a script: two scripts that differ only in the
honest prover have the same public part, and so the same verifier, by `rfl`. -/
example {R : Type} [Add R] [Mul R] [One R] [DecidableEq R] (stmt : R) :
    (plainMulChoreo stmt).toPublic = (plainMulChoreo' stmt).toPublic := rfl

example {R : Type} [Add R] [Mul R] [One R] [DecidableEq R] :
    Interactive.Choreo.verifier (plainMulChoreo (R := R)) =
      Interactive.Choreo.verifier (plainMulChoreo' (R := R)) := rfl

end PlainTest

/-! ### 2. Oracle-mode Sumcheck over `ZMod 17` + Perfect Completeness -/

section OracleSumcheck

/-- Concrete multivariate evaluation oracle on `Fin n → R`. -/
structure EvalFn (R : Type) (n : ℕ) where
  eval : (Fin n → R) → R

instance (R : Type) (n : ℕ) : OracleInterface (EvalFn R n) where
  Query := Fin n → R
  spec := fun _ => R
  answer f pt := f.eval pt

/-- Oracle slot for a multivariate polynomial evaluation oracle. -/
def mvSlot (R : Type) (n : ℕ) : OracleSlot where
  X := EvalFn R n
  I := inferInstance

/-- Abstract univariate evaluation carrier over `R`. -/
structure UnivCarrier (R : Type) : Type 1 where
  U : Type
  evalAt : U → R → R

@[reducible]
def UnivCarrier.toInterface {R : Type} (C : UnivCarrier R) : OracleInterface C.U where
  Query := R
  spec := fun _ => R
  answer u r := C.evalAt u r

/-- Computable univariate polynomial carrier as a coefficient vector. -/
structure PolyVec (R : Type) (deg : ℕ) where
  coeffs : Fin (deg + 1) → R

/-- Evaluate a `PolyVec` at a point `x : R`. -/
def PolyVec.eval {R : Type} [CommSemiring R] {deg : ℕ} (p : PolyVec R deg) (x : R) : R :=
  ∑ i : Fin (deg + 1), p.coeffs i * x ^ (i : ℕ)

@[reducible]
def polyVecCarrier (R : Type) [CommSemiring R] (deg : ℕ) : UnivCarrier R where
  U := PolyVec R deg
  evalAt := PolyVec.eval

/-- Degree-1 computable polynomial `c0 + (c1 - c0) * X`. -/
def PolyVec.linear {R : Type} [CommRing R] (c0 c1 : R) : PolyVec R 1 where
  coeffs := ![c0, c1 - c0]

@[simp] theorem PolyVec.linear_eval_zero {R : Type} [CommRing R] (c0 c1 : R) :
    (PolyVec.linear c0 c1).eval 0 = c0 := by
  simp [PolyVec.eval, PolyVec.linear, Fin.sum_univ_two]

@[simp] theorem PolyVec.linear_eval_one {R : Type} [CommRing R] (c0 c1 : R) :
    (PolyVec.linear c0 c1).eval 1 = c1 := by
  simp [PolyVec.eval, PolyVec.linear, Fin.sum_univ_two]

/-- Carrier-generic 1-round oracle Sumcheck choreography. -/
def sumcheckRoundScript {R : Type} [CommRing R] [DecidableEq R]
    (C : UnivCarrier R) (n : ℕ) (roundFn : EvalFn R n → List R → C.U)
    (h_f : OracleHandle (.base (mvSlot R n).bundle) (mvSlot R n))
    (stmt : R × List R) :
    Interactive.Choreo .oracle (.base (mvSlot R n).bundle) (mvSlot R n).bundle Unit Unit
      (R × List R)
      (OracleProtocolSpec.oracle C.U C.toInterface
        (OracleProtocolSpec.challenge R OracleProtocolSpec.done)) :=
  .sendOracle C.U C.toInterface (fun () f => pure (roundFn f stmt.2, ())) fun h_g =>
  .challenge R fun r =>
  .finish h_f.weaken do
    let v0 ← VerifierComp.query h_g 0
    let v1 ← VerifierComp.query h_g 1
    VerifierComp.check "sum_eq_claim" (decide (v0 + v1 = stmt.1))
    let vr ← VerifierComp.query h_g r
    pure (vr, stmt.2 ++ [r])

private def testF : EvalFn (ZMod 17) 1 := ⟨fun x => 3 + 5 * x 0⟩
private def testRoundFn (f : EvalFn (ZMod 17) 1) (_ : List (ZMod 17)) : PolyVec (ZMod 17) 1 :=
  PolyVec.linear (f.eval ![0]) (f.eval ![1])

-- Accepting `ZMod 17` Sumcheck round: `f(0) = 3`, `f(1) = 8`, sum = `11`, `g(4) = 6`.
/-- info: true -/
#guard_msgs in
#eval
  let ev := (sumcheckRoundScript (polyVecCarrier (ZMod 17) 1)
    1 testRoundFn (OracleMap.id _) (11, [])).eval
    testF ⟨testRoundFn testF [], ⟨(4 : ZMod 17), ⟨⟩⟩⟩
  ev.1.all VerifierCheck.holds && (ev.2.1.1 == (6 : ZMod 17)) && (ev.2.1.2 == [4])

-- Rejecting `ZMod 17` Sumcheck round (`12` instead of `11`):
/-- info: true -/
#guard_msgs in
#eval
  let ev := (sumcheckRoundScript (polyVecCarrier (ZMod 17) 1)
    1 testRoundFn (OracleMap.id _) (12, [])).eval
    testF ⟨testRoundFn testF [], ⟨(4 : ZMod 17), ⟨⟩⟩⟩
  ev.1 == [⟨"sum_eq_claim", false⟩]

/-- Input relation for 1-round multilinear Sumcheck: `f` is linear and sums to `stmt.1`. -/
def mlInRel (R : Type) [CommRing R] :
    Set (((R × List R) × (mvSlot R 1).bundle.Data) × Unit) :=
  {p | p.1.1.2 = [] ∧ p.1.2.eval ![0] + p.1.2.eval ![1] = p.1.1.1 ∧
    ∀ r : R, p.1.2.eval ![r] = (PolyVec.linear (p.1.2.eval ![0]) (p.1.2.eval ![1])).eval r}

/-- Output relation for 1-round multilinear Sumcheck: `f(r)` matches the reduced claim. -/
def mlOutRel (R : Type) [CommRing R] :
    Set (OracleVerifier.Output (R × List R) (mvSlot R 1).bundle × Unit) :=
  {p | ∃ r : R, p.1.1.2 = [r] ∧ p.1.2.eval ![r] = p.1.1.1}

/-- One round of oracle Sumcheck satisfies `OracleReduction.completenessUsing draw` at error
zero for every lossless draw, by `Choreo.oracleReduction_runOutcome_eq_jointRun`. -/
theorem sumcheckRound_perfectCompleteness {R : Type} [CommRing R] [DecidableEq R]
    (draw : QueryImpl (challengeSpec oracleRoles
      (OracleProtocolSpec.oracle (PolyVec R 1) (polyVecCarrier R 1).toInterface
        (OracleProtocolSpec.challenge R OracleProtocolSpec.done))) ProbComp)
    (hdraw_lossless : ∀ c,
      letI : MeasurableSpace (challengeSpec oracleRoles _ c) := ⊤
      𝒟[draw c] Set.univ = 1) :
    let roundFn : EvalFn R 1 → List R → PolyVec R 1 :=
      fun f _ => PolyVec.linear (f.eval ![0]) (f.eval ![1])
    let red := Interactive.Choreo.oracleReduction
      (sumcheckRoundScript (polyVecCarrier R 1) 1 roundFn (OracleMap.id _))
    red.completenessUsing draw (mlInRel R) (mlOutRel R) 0 := by
  intro roundFn red ⟨stmt, f⟩ ⟨⟩ hrel
  rcases hrel with ⟨hempty, hsum, hml⟩
  dsimp only at hempty hsum hml
  rw [tsub_zero]
  have hproj : red.runOutcome stmt f () =
      Interactive.Choreo.jointRun
        (sumcheckRoundScript (polyVecCarrier R 1) 1 roundFn (OracleMap.id _))
        stmt f () :=
    Interactive.Choreo.oracleReduction_runOutcome_eq_jointRun _ stmt f ()
  dsimp only [OracleReduction.completenessUsing, OracleReduction.completenessWithOracle,
    completeness]
  rw [hproj]
  let proto := OracleProtocolSpec.oracle (PolyVec R 1) (polyVecCarrier R 1).toInterface
    (OracleProtocolSpec.challenge R OracleProtocolSpec.done)
  let mkOut (r : R) :
      Outcome oracleRoles proto
        (fun _ => OracleVerifier.Output (R × List R) (mvSlot R 1).bundle × Unit)
        (OracleVerifier.Output (R × List R) (mvSlot R 1).bundle) :=
    ⟨⟨roundFn f stmt.2, ⟨r, ⟨⟩⟩⟩,
      ((((roundFn f stmt.2).eval r, stmt.2 ++ [r]), f), ()),
      some (((roundFn f stmt.2).eval r, stmt.2 ++ [r]), f)⟩
  have hjoint :
      Interactive.Choreo.jointRun
        (sumcheckRoundScript (polyVecCarrier R 1) 1 roundFn (OracleMap.id _))
        stmt f () =
      (do
        let r : R ← liftM ((unifSpec + challengeSpec oracleRoles proto).query
            (.inr ⟨.inr ⟨⟨⟩, .inl ⟨⟩⟩, rfl⟩))
        pure (mkOut r)) := by
    simp only [Interactive.Choreo.jointRun, Interactive.Choreo.jointRunAux, sumcheckRoundScript,
      Interactive.Choreo.liftUnif, Interactive.Choreo.liftChalOracle,
      Interactive.Choreo.liftChalChallenge, Interactive.Choreo.drawRootChal,
      VerifierComp.eval_monadBind, VerifierComp.eval_query, VerifierComp.eval_check,
      VerifierComp.eval_monadPure, PrefixOf.map, OracleMap.id, OracleMap.snd, OracleMap.fst,
      OracleMap.comp, Function.comp_apply, polyVecCarrier, UnivCarrier.toInterface,
      OracleInterface.answer, simulateQ_pure, simulateQ_bind, LawfulMonad.pure_bind,
      List.nil_append, List.cons_append, List.all_cons, List.all_nil, Bool.and_true,
      Bool.true_and, roundFn, PolyVec.linear_eval_zero, PolyVec.linear_eval_one, hsum,
      decide_true, ↓reduceIte, proto, mkOut]
    rfl
  rw [hjoint]
  let chalNode : ChallengeNode oracleRoles proto := ⟨.inr ⟨⟨⟩, .inl ⟨⟩⟩, rfl⟩
  let drawR : ProbComp R := draw chalNode
  have hprob :
      (StatefulOracle.ofStateless draw).experiment
        (do
          let r : R ← liftM ((unifSpec + challengeSpec oracleRoles proto).query
              (.inr chalNode))
          pure (mkOut r)) =
      mkOut <$> drawR := by
    rw [experiment_ofStateless, ← LawfulMonad.bind_pure_comp, simulateQ_bind]
    simp only [simulateQ_pure]
    congr 1
    erw [simulateQ_query]
    exact LawfulFunctor.id_map _
  rw [hprob]
  have hall : ∀ r : R, OutputJudgement.ofPair.honest (mlOutRel R) (mkOut r) := by
    intro r
    rw [OutputJudgement.ofPair_honest_iff]
    exact ⟨_, rfl, rfl, r, by simp [hempty], by dsimp only [roundFn, mkOut]; exact hml r⟩
  let _ : MeasurableSpace (Outcome oracleRoles proto
    (fun _ => OracleVerifier.Output (R × List R) (mvSlot R 1).bundle × Unit)
    (OracleVerifier.Output (R × List R) (mvSlot R 1).bundle)) := ⊤
  let _ : MeasurableSpace R := ⊤
  have hmeas :
      𝒟[mkOut <$> drawR] {obs | OutputJudgement.ofPair.honest (mlOutRel R) obs} = 1 := by
    rw [evalDist_map_of_discrete, MeasureTheory.Measure.map_apply Measurable.of_discrete
      MeasurableSet.of_discrete]
    have hpre : mkOut ⁻¹' {obs | OutputJudgement.ofPair.honest (mlOutRel R) obs} = Set.univ := by
      ext r
      simp [hall r]
    rw [hpre]
    exact hdraw_lossless chalNode
  exact le_of_eq hmeas.symm

end OracleSumcheck

/-! ### 3. Virtual Oracle (`linComb` / Batched FRI) -/

section VirtualOracle

/-- A word on domain `D` over field `F` with evaluation queries. -/
structure Word (D F : Type) where
  eval : D → F

@[reducible]
instance (D F : Type) : OracleInterface (Word D F) where
  Query := D
  spec := fun _ => F
  answer w x := w.eval x

@[reducible]
def wordSlot (D F : Type) : OracleSlot where
  X := Word D F
  I := inferInstance

/-- Sum `m` oracle-computed ring values sequentially. -/
def sumComp {ι : Type} {spec : OracleSpec.{0, 0} ι} {F : Type} [CommSemiring F] :
    (m : ℕ) → (Fin m → OracleComp spec F) → OracleComp spec F
  | 0, _ => pure 0
  | m + 1, fs => do
      let v ← fs 0
      let rest ← sumComp m (fun i => fs i.succ)
      pure (v + rest)

/-- Interpreting `sumComp` produces the finite sum of the interpreted components. -/
theorem simulateQ_sumComp {ι : Type} {spec : OracleSpec.{0, 0} ι} {F : Type} [CommSemiring F]
    (impl : QueryImpl spec Id) :
    ∀ (m : ℕ) (fs : Fin m → OracleComp spec F),
    Id.run (simulateQ impl (sumComp m fs)) = ∑ i : Fin m, Id.run (simulateQ impl (fs i))
  | 0, _ => rfl
  | m + 1, fs => by
      simp only [sumComp, simulateQ_bind, simulateQ_pure, Fin.sum_univ_succ,
        ← simulateQ_sumComp impl m]
      rfl

/-- Virtual oracle for linear combination `∑ i, γ ^ (i : ℕ) * w_i` over named handles. -/
def linComb {D F : Type} [CommSemiring F] {k : ℕ} {c : OracleScope}
    (γ : F) (hs : Fin k → OracleHandle c (wordSlot D F)) :
    OracleHandle c (wordSlot D F) where
  f data := ⟨fun x => ∑ i : Fin k, γ ^ (i : ℕ) * ((hs i).f data).eval x⟩
  impl := ⟨fun (x : D) =>
    sumComp k fun i => (fun (v : F) => γ ^ (i : ℕ) * v) <$> ((hs i).impl x : OracleComp _ F)⟩
  law data x := by
    change Id.run (simulateQ (c.bundle.answer data)
      (sumComp k fun i => (fun (v : F) => γ ^ (i : ℕ) * v) <$> ((hs i).impl x : OracleComp _ F))) =
      _
    rw [simulateQ_sumComp]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [simulateQ_map]
    exact congrArg (fun v : F => γ ^ (i : ℕ) * v) ((hs i).law data x)

/-- Batched FRI batching stage drawing `γ : F` and outputting the virtual linear combination
`linComb γ hs`. -/
def batchedFriBatchScript {D F : Type} [CommSemiring F] (k : ℕ) :
    Unit →
    Interactive.Choreo .oracle
      (.base (OracleBundle.indexed fun (_ : Fin k) => (wordSlot D F).bundle))
      (wordSlot D F).bundle Unit Unit F (OracleProtocolSpec.challenge F OracleProtocolSpec.done) :=
  fun () =>
    let hs : Fin k → OracleHandle (.base _) (wordSlot D F) :=
      fun i => OracleMap.component (fun _ => (wordSlot D F).bundle) i
    .challenge F fun γ =>
    .done γ (linComb γ hs)

private def word0 : Word (ZMod 17) (ZMod 17) := ⟨fun x => 2 + x⟩
private def word1 : Word (ZMod 17) (ZMod 17) := ⟨fun x => 3 + 4 * x⟩
private def friInData :
    (OracleBundle.indexed fun (_ : Fin 2) => (wordSlot (ZMod 17) (ZMod 17)).bundle).Data :=
  fun i => if i = 0 then word0 else word1

-- `γ = 5`, `x = 2`: `w₀(2) + 5 * w₁(2) = 4 + 5 * 11 = 59 ≡ 8 (mod 17)`.
/-- info: true -/
#guard_msgs in
#eval
  let p := OracleProtocolSpec.challenge (ZMod 17) OracleProtocolSpec.done
  let tr : OracleTranscript p := ⟨(5 : ZMod 17), ⟨⟩⟩
  let v : ViewTranscript p := ⟨(5 : ZMod 17), ⟨⟩⟩
  let ev := (batchedFriBatchScript (D := ZMod 17) (F := ZMod 17) 2 ()).eval friInData tr
  let B := OracleBundle.indexed fun (_ : Fin 2) => (wordSlot (ZMod 17) (ZMod 17)).bundle
  let qAns : ZMod 17 := Id.run (simulateQ ((pathBundle B p v.path).answer (friInData, ()))
    (((Interactive.Choreo.oracleVerifier
      (batchedFriBatchScript (D := ZMod 17) (F := ZMod 17) 2)).outputMap
      () v).impl (2 : ZMod 17)))
  ev.1.isEmpty && (ev.2.1 == (5 : ZMod 17)) && (ev.2.2.eval 2 == (8 : ZMod 17)) &&
    (qAns == (8 : ZMod 17))

end VirtualOracle

/-! ### 4. `Choreo.erase` commutation checks -/

section EraseCheck

/-- Verifier erasure commutation instantiated on `sumcheckRoundScript`. -/
theorem sumcheckRound_erase_verifier_eq {R : Type} [CommRing R] [DecidableEq R]
    (C : UnivCarrier R) (n : ℕ) (roundFn : EvalFn R n → List R → C.U) :
    (Interactive.Choreo.oracleVerifier
        (sumcheckRoundScript C n roundFn (OracleMap.id _))).toPlain =
      Interactive.Choreo.verifier
        (Interactive.Choreo.erase (sumcheckRoundScript C n roundFn (OracleMap.id _))) :=
  Interactive.Choreo.toPlain_oracleVerifier_eq_verifier_erase _

/-- Prover erasure commutation instantiated on `sumcheckRoundScript`. -/
theorem sumcheckRound_erase_prover_eq {R : Type} [CommRing R] [DecidableEq R]
    (C : UnivCarrier R) (n : ℕ) (roundFn : EvalFn R n → List R → C.U)
    (stmt : R × List R) (inData : (mvSlot R n).bundle.Data) :
    Interactive.Choreo.prover
        (Interactive.Choreo.erase (sumcheckRoundScript C n roundFn (OracleMap.id _)))
        (stmt, inData) () =
      OracleProtocolSpec.classicalProverToPlain _
        (Interactive.Choreo.oracleProver
          (sumcheckRoundScript C n roundFn (OracleMap.id _)) stmt inData ()) :=
  Interactive.Choreo.prover_erase _ stmt inData ()

-- Executable `#guard_msgs` comparing `(oracleVerifier s).toPlain` with `verifier (erase s)`:
/-- info: true -/
#guard_msgs in
#eval
  let s := sumcheckRoundScript (polyVecCarrier (ZMod 17) 1) 1 testRoundFn (OracleMap.id _)
  let tr : Transcript (OracleProtocolSpec.oracle (PolyVec (ZMod 17) 1)
      (polyVecCarrier (ZMod 17) 1).toInterface
      (OracleProtocolSpec.challenge (ZMod 17) OracleProtocolSpec.done)).toPlain :=
    ⟨testRoundFn testF [], ⟨(4 : ZMod 17), ⟨⟩⟩⟩
  let v1 := (Interactive.Choreo.oracleVerifier s).toPlain.verify ((11, []), testF) tr
  let v2 := (Interactive.Choreo.verifier (Interactive.Choreo.erase s)).verify ((11, []), testF) tr
  let vBad1 := (Interactive.Choreo.oracleVerifier s).toPlain.verify ((12, []), testF) tr
  let vBad2 :=
    (Interactive.Choreo.verifier (Interactive.Choreo.erase s)).verify ((12, []), testF) tr
  let proj (r : Option ((ZMod 17 × List (ZMod 17)) × EvalFn (ZMod 17) 1)) :=
    r.map fun o => (o.1, o.2.eval ![0], o.2.eval ![1])
  let r1 := proj (Id.run (simulateQ QueryImpl.empty v1.run))
  let r2 := proj (Id.run (simulateQ QueryImpl.empty v2.run))
  let rBad1 := proj (Id.run (simulateQ QueryImpl.empty vBad1.run))
  let rBad2 := proj (Id.run (simulateQ QueryImpl.empty vBad2.run))
  (r1 == r2) && (rBad1 == rBad2) &&
    (r1 == some ((6, [4]), testF.eval ![0], testF.eval ![1])) && (rBad1 == none)

end EraseCheck

/-! ### 5. Universe, smart-constructor, transport, and execution checks -/

section CoverageTests

example : Interactive.Choreo.Mode.Tree .plain = ProtocolSpec := rfl
example : Interactive.Choreo.Mode.Tree .oracle = OracleProtocolSpec := rfl

example (c : OracleScope) (α : Type) : Type 1 := VerifierComp c α
example (m : Interactive.Choreo.Mode) (c : OracleScope) (Out : OracleBundle)
    (P Q StmtOut : Type) (p : m.Tree) : Type 1 :=
  Interactive.Choreo m c Out P Q StmtOut p
example (P Q StmtOut : Type) (p : ProtocolSpec) : Type 1 :=
  Interactive.PlainChoreo P Q StmtOut p

/-- Indexed bundle pairing `mvSlot (ZMod 17) 1` at index `0` with `OracleBundle.empty` at `1`. -/
@[reducible] def pairBundle : Fin 2 → OracleBundle
  | 0 => (mvSlot (ZMod 17) 1).bundle
  | 1 => OracleBundle.empty

/-- info: true -/
#guard_msgs in
#eval
  let B := (mvSlot (ZMod 17) 1).bundle
  let toE := Interactive.OracleMap.toEmpty B
  let tup := Interactive.OracleMap.tuple (B := B) (F := pairBundle) fun
    | 0 => OracleMap.id B
    | 1 => toE
  let c0 := Interactive.OracleMap.component pairBundle (0 : Fin 2)
  let c1 := Interactive.OracleMap.component pairBundle (1 : Fin 2)
  let q0Ans : ZMod 17 := Id.run (simulateQ (B.answer testF) ((c0.comp tup).impl ![0]))
  ((c1.f (tup.f testF) : Unit) == ()) && ((c0.f (tup.f testF)).eval ![0] == testF.eval ![0]) &&
    (q0Ans == testF.eval ![0])

/-- Deterministic coin handler returning `min 3 n` in `Fin (n + 1)`. -/
def detUnifImpl : QueryImpl unifSpec Id where
  toFun n := pure ⟨min 3 n, Nat.lt_succ_of_le (Nat.min_le_right 3 n)⟩

/-- Plain protocol tree for `plainCoinScript`. -/
abbrev plainCoinTree : ProtocolSpec :=
  ProtocolSpec.message ℕ fun _ =>
    ProtocolSpec.challenge ℕ
      (ProtocolSpec.message ℕ fun _ => ProtocolSpec.done)

/-- Plain-mode script exercising `plainProverUpdate`, `plainSend`, `sendDet`, `.verifierRun`,
`.check`, and `.challenge`. -/
def plainCoinScript (expected : ℕ) :
    Interactive.PlainChoreo ℕ ℕ ℕ plainCoinTree :=
  Interactive.Choreo.plainProverUpdate (fun p => do
      let r : Fin 5 ← liftM (unifSpec.query 4)
      pure (p + r.val)) <|
    Interactive.Choreo.plainSend ℕ (fun p => do
      let c : Fin 3 ← liftM (unifSpec.query 2)
      pure ⟨p + c.val, p + c.val⟩) fun a =>
      .verifierRun (.check "msg_nonneg" (a ≥ expected) >>= fun _ => .pure (a + 1)) fun b =>
        .challenge ℕ fun ch =>
          .check "chal_ok" (ch == 7) <|
            Interactive.Choreo.sendDet ℕ (fun p _ => ⟨p + ch, p + b⟩) fun z =>
              Interactive.Choreo.plainDone (z + b)

/-- Challenge handler returning `7` for the plain coin script. -/
def plainCoinChallenges :
    QueryImpl (challengeSpec plainRoles plainCoinTree) Id where
  toFun
  | ⟨.inl _, h⟩ => nomatch h
  | ⟨.inr ⟨_, .inl _⟩, _⟩ => pure (7 : ℕ)
  | ⟨.inr ⟨_, .inr ⟨_, .inl _⟩⟩, h⟩ => nomatch h
  | ⟨.inr ⟨_, .inr ⟨_, .inr ⟨_, n⟩⟩⟩, _⟩ => n.elim

/-- `Reduction.run` equals `plainJointRun` on `plainCoinScript`. -/
theorem plainCoinScript_run_eq (expected : ℕ) (stmt : Unit) (wit : ℕ) :
    (Interactive.Choreo.reduction (fun (_ : Unit) => plainCoinScript expected)).run stmt wit =
      Interactive.Choreo.plainJointRun
        (fun (_ : Unit) => plainCoinScript expected) stmt wit :=
  Interactive.Choreo.reduction_run_eq_jointRun _ stmt wit

/-- info: true -/
#guard_msgs in
#eval
  let handler : QueryImpl
      (unifSpec + (([]ₒ : OracleSpec PEmpty.{1}) +
        challengeSpec plainRoles plainCoinTree)) Id :=
    detUnifImpl + ((⟨fun q => q.elim⟩ : QueryImpl ([]ₒ : OracleSpec PEmpty.{1}) Id) +
      plainCoinChallenges)
  let projRun (r : Option (Transcript plainCoinTree × (ℕ × ℕ) × ℕ)) :
      Option ((ℕ × ℕ × ℕ) × (ℕ × ℕ) × ℕ) :=
    r.map fun x => (((x.1.1 : ℕ), (x.1.2.1 : ℕ), (x.1.2.2.1 : ℕ)), x.2)
  let rRun := projRun (Id.run (simulateQ handler
    ((Interactive.Choreo.reduction (fun (_ : Unit) => plainCoinScript 5)).run () 2).run))
  let rJoint := projRun (Id.run (simulateQ handler
    (Interactive.Choreo.plainJointRun (fun (_ : Unit) => plainCoinScript 5) () 2).run))
  let rReject := projRun (Id.run (simulateQ handler
    ((Interactive.Choreo.reduction (fun (_ : Unit) => plainCoinScript 10)).run () 2).run))
  (rRun == rJoint) && (rRun == some ((7, 7, 14), (22, 15), 22)) && (rReject == none)

/-- Output oracle bundle for `richOracleScript`. -/
abbrev richOutBundle : OracleBundle :=
  OracleBundle.of (PolyVec (ZMod 17) 1) (polyVecCarrier (ZMod 17) 1).toInterface

/-- Oracle protocol tree for `richOracleScript`. -/
abbrev richOracleTree : OracleProtocolSpec :=
  OracleProtocolSpec.oracle (PolyVec (ZMod 17) 1) (polyVecCarrier (ZMod 17) 1).toInterface
    (OracleProtocolSpec.message (ZMod 17) fun _ =>
      OracleProtocolSpec.challenge (ZMod 17) OracleProtocolSpec.done)

/-- Oracle script exercising `.sendOracle`, `sendDet`, `.challenge`, and `.finish`. -/
def sendOracleSmoke (stmt : ZMod 17) :
    Interactive.Choreo .oracle (.base (mvSlot (ZMod 17) 1).bundle)
      richOutBundle Unit Unit (ZMod 17) richOracleTree :=
  .sendOracle (PolyVec (ZMod 17) 1) (polyVecCarrier (ZMod 17) 1).toInterface
    (fun () inFn => pure (testRoundFn inFn [], ())) fun hOut =>
    Interactive.Choreo.sendDet (ZMod 17) (fun () _ => ⟨stmt, ()⟩) fun claimed =>
      .challenge (ZMod 17) fun r =>
        .finish hOut.weaken
          (VerifierComp.pure (claimed + r))

/-- Oracle-mode script exercising `sendOracleDet`, oracle-mode `.send`, `.proverUpdate`, mid-script
`.verifierRun`, oracle-mode `.check`, `.challenge`, and `.finish`. -/
def richOracleScript (threshold : ℕ) (stmt : ZMod 17) :
    Interactive.Choreo .oracle (.base (mvSlot (ZMod 17) 1).bundle)
      richOutBundle ℕ (ℕ × ZMod 17) (ZMod 17) richOracleTree :=
  letI := (polyVecCarrier (ZMod 17) 1).toInterface
  Interactive.Choreo.sendOracleDet (PolyVec (ZMod 17) 1)
    (fun p inFn => (testRoundFn inFn [], p + 1)) fun hOut =>
    .proverUpdate (fun p _ => do
        let r : Fin 5 ← liftM (unifSpec.query 4)
        pure (p + r.val)) <|
      .verifierRun (do
          let v0 : ZMod 17 ← VerifierComp.query hOut (0 : ZMod 17)
          let v1 : ZMod 17 ← VerifierComp.query hOut (1 : ZMod 17)
          VerifierComp.check "sum_eq" (v0 + v1 == stmt)
          VerifierComp.pure (v0 + v1)) fun sumVal =>
        Interactive.Choreo.sendDet (ZMod 17) (fun p _ => ⟨sumVal, (p, sumVal)⟩) fun claimed =>
          .check "bound_ok" (claimed.val ≤ threshold) <|
            .challenge (ZMod 17) fun r =>
              .finish hOut.weaken
                (VerifierComp.check "final_ok" (sumVal == claimed) >>= fun _ =>
                  VerifierComp.pure (claimed + r))

/-- Deterministic challenge handler for `richOracleScript`. -/
def richOracleChallenges :
    QueryImpl (challengeSpec oracleRoles richOracleTree) Id where
  toFun
  | ⟨.inl _, h⟩ => nomatch h
  | ⟨.inr ⟨_, .inl _⟩, h⟩ => nomatch h
  | ⟨.inr ⟨_, .inr ⟨_, .inl _⟩⟩, _⟩ => pure (6 : ZMod 17)
  | ⟨.inr ⟨_, .inr ⟨_, .inr ⟨_, n⟩⟩⟩, _⟩ => n.elim

/-- `OracleVerifier.Accepts` certificate for `richOracleScript`. -/
def richOracleAccepts (threshold : ℕ) :
    (Interactive.Choreo.oracleVerifier (richOracleScript threshold)).Accepts :=
  Interactive.Choreo.oracleAccepts (richOracleScript threshold)

/-- `eval_mapBundle` specialized to `richOracleScript` over an extended oracle scope. -/
theorem richOracleMapBundle_eval (threshold : ℕ) (stmt : ZMod 17)
    (c' : OracleScope)
    (m : OracleMap c'.bundle (mvSlot (ZMod 17) 1).bundle)
    (d' : c'.bundle.Data)
    (tr : OracleTranscript richOracleTree) :
    ((richOracleScript threshold stmt).mapBundle (c' := c') m).eval d' tr =
      (richOracleScript threshold stmt).eval (m.f d') tr :=
  Interactive.Choreo.eval_mapBundle (richOracleScript threshold stmt) (c' := c') m d' tr

/-- info: true -/
#guard_msgs in
#eval
  let s := richOracleScript 16
  let handler : QueryImpl (unifSpec + challengeSpec oracleRoles richOracleTree) Id :=
    detUnifImpl + richOracleChallenges
  let oRed := Id.run (simulateQ handler
    ((Interactive.Choreo.oracleReduction s).runOutcome (11 : ZMod 17) testF 2))
  let oJoint := Id.run (simulateQ handler (Interactive.Choreo.jointRun s (11 : ZMod 17) testF 2))
  let oBad := Id.run (simulateQ handler
    ((Interactive.Choreo.oracleReduction (richOracleScript 5)).runOutcome (11 : ZMod 17) testF 2))
  let extCtx : OracleScope :=
    .extend (.base (mvSlot (ZMod 17) 1).bundle) richOutBundle
  let m : OracleMap extCtx.bundle (mvSlot (ZMod 17) 1).bundle :=
    OracleMap.fst (mvSlot (ZMod 17) 1).bundle richOutBundle
  let extData : extCtx.bundle.Data := (testF, testRoundFn testF [])
  let evMapped := ((s 11).mapBundle (c' := extCtx) m).eval extData oRed.1
  let evDirect := (s 11).eval (m.f extData) oRed.1
  let evSmoke := (sendOracleSmoke 11).eval testF oRed.1
  let acceptOut := (richOracleAccepts 16).out 11 (toView _ oRed.1)
    (testF, viewMessages _ oRed.1)
  ((oRed.2.1.1.1 : ZMod 17) == (0 : ZMod 17)) &&
    (oRed.2.1.2 == (6, (11 : ZMod 17))) &&
    (oRed.2.2.map (Prod.fst : ZMod 17 × PolyVec (ZMod 17) 1 → ZMod 17) == some (0 : ZMod 17)) &&
    (oJoint.2.2.map (Prod.fst : ZMod 17 × PolyVec (ZMod 17) 1 → ZMod 17) == some (0 : ZMod 17)) &&
    (oRed.2.1.1.2.eval 0 == oJoint.2.1.1.2.eval 0) &&
    (oBad.2.2.isNone) &&
    (evMapped.1 == evDirect.1) && (evMapped.2.1 == evDirect.2.1) &&
    (evSmoke.2.1 == (0 : ZMod 17)) &&
    (acceptOut == (0 : ZMod 17))

end CoverageTests

/-! ### 5b. A public script on its own -/

section PublicTest

/-- The protocol of `evalPublic`: one oracle message, a function `EvalFn (ZMod 17) 1`. -/
abbrev evalTree : OracleProtocolSpec :=
  OracleProtocolSpec.oracle (EvalFn (ZMod 17) 1) inferInstance OracleProtocolSpec.done

/-- The verifier's final step: query the oracle message at `![0]`, check that the answer is the
statement, and output the answer. -/
def evalBody (stmt : ZMod 17)
    (h : OracleHandle (.extend (.base .empty) (OracleBundle.of (EvalFn (ZMod 17) 1) inferInstance))
      ⟨EvalFn (ZMod 17) 1, inferInstance⟩) :
    VerifierComp (.extend (.base .empty) (OracleBundle.of (EvalFn (ZMod 17) 1) inferInstance))
      (ZMod 17) := do
  let v : ZMod 17 ← VerifierComp.query h ![0]
  VerifierComp.check "eval_eq_stmt" (v == stmt)
  pure v

/-- A public script written directly, with no prover: the prover sends a function `f`, and the
verifier accepts when `f ![0]` is the statement. -/
def evalPublic (stmt : ZMod 17) :
    Choreo.Public .oracle (.base .empty) .empty (ZMod 17) evalTree :=
  .sendOracle (EvalFn (ZMod 17) 1) inferInstance fun h =>
    .finish (OracleMap.toEmpty _) (evalBody stmt h)

-- The standalone public verifier runs: it accepts the function `x ↦ x 0 + 3` for the statement
-- `3`, with output `3`, and rejects it for the statement `4`.
/-- info: true -/
#guard_msgs in
#eval
  let V := Choreo.Public.oracleVerifier evalPublic
  let tr : OracleTranscript evalTree := ⟨(⟨fun x => x 0 + 3⟩ : EvalFn (ZMod 17) 1), ⟨⟩⟩
  ((V.decisionOn ((3 : ZMod 17), ()) tr).map Prod.fst == some (3 : ZMod 17)) &&
    (V.decisionOn ((4 : ZMod 17), ()) tr).isNone

/-- A full script with the public part `evalPublic` whose honest prover is noncomputable: it
sends a function chosen by `Classical.choice`. -/
noncomputable def evalChoreo (stmt : ZMod 17) :
    Interactive.Choreo .oracle (.base .empty) .empty Unit Unit (ZMod 17) evalTree :=
  .sendOracle (EvalFn (ZMod 17) 1) inferInstance
    (fun () _ => pure (Classical.choice ⟨(⟨fun _ => stmt⟩ : EvalFn (ZMod 17) 1)⟩, ()))
    fun h => .finish (OracleMap.toEmpty _) (evalBody stmt h)

/-- The public part of the noncomputable script is `evalPublic`. -/
example (stmt : ZMod 17) : (evalChoreo stmt).toPublic = evalPublic stmt := rfl

/-- The verifier of the noncomputable script is the standalone public verifier, which runs
above. -/
example :
    Interactive.Choreo.oracleVerifier evalChoreo = Choreo.Public.oracleVerifier evalPublic := rfl

end PublicTest

/-! ### 7. `VerifierComp.sumFin` -/

section SumFinTests

variable {c : OracleScope} (d : c.bundle.Data)

/-- The name of summand `i`'s check. -/
def summandName : Fin 3 → String
  | 0 => "summand_0"
  | 1 => "summand_1"
  | 2 => "summand_2"

/-- Summand `i` makes a check named after `i` that holds unless `i = 1`, and returns `i`. -/
def checkedSummand (i : Fin 3) : VerifierComp c ℕ := do
  VerifierComp.check (summandName i) (i.val != 1)
  pure i.val

-- An empty sum makes no checks and evaluates to `0`.
example : (VerifierComp.sumFin (c := c) (R := ℕ) 0 Fin.elim0).eval d = ([], 0) := rfl

-- The summands' checks appear once each, in index order, failing ones included, and the value
-- is the sum `0 + 1 + 2`. The check names differ, so a fold in the wrong order fails.
example : (VerifierComp.sumFin 3 checkedSummand).eval d =
    ([⟨"summand_0", true⟩, ⟨"summand_1", false⟩, ⟨"summand_2", true⟩], 3) := rfl

end SumFinTests

/-! ### 8. `for` loops -/

section ForLoopTests

variable {c : OracleScope} (d : c.bundle.Data)

/-- A loop with a mutable counter. Each iteration checks that the counter is below `3`, then adds
`x` to it. The program returns the counter. Since each check reads the counter, the checks show
whether the state reaches each iteration in list order. -/
def countBelowThree (l : List ℕ) : VerifierComp c ℕ := do
  let mut acc := 0
  for x in l do
    VerifierComp.check "below_three" (decide (acc < 3))
    acc := acc + x
  return acc

/-- The scope with no oracles, whose data is `()`, for running the loops on concrete data. -/
abbrev noOracles : OracleScope := .base OracleBundle.empty

-- On `[2, 1, 1]` the counter is `0`, `2` and `3` before the three iterations. The third check
-- therefore fails, and the counter ends at `4`. A loop that dropped the state would give other
-- checks, and so would the order `[1, 1, 2]`, whose checks all hold (next example). The order
-- `[1, 2, 1]` gives the same checks and counter as `[2, 1, 1]`. These examples therefore do not
-- pin the order of the iterations. The symbolic examples below do.
example : VerifierComp.eval (c := noOracles) () (countBelowThree [2, 1, 1]) =
    ([⟨"below_three", true⟩, ⟨"below_three", true⟩, ⟨"below_three", false⟩], 4) := by
  decide

-- On `[1, 1, 2]` the counter is `0`, `1` and `2` before the three iterations. Every check
-- therefore holds.
example : VerifierComp.eval (c := noOracles) () (countBelowThree [1, 1, 2]) =
    ([⟨"below_three", true⟩, ⟨"below_three", true⟩, ⟨"below_three", true⟩], 4) := by
  decide

-- `eval_forIn` predicts the same result. After rewriting the loop with it, the right-hand side is
-- a fold over the iterations, which computes to the checks and the counter above. `simp`
-- discharges the hypothesis that the body never stops the loop.
example : VerifierComp.eval (c := noOracles) () (countBelowThree [2, 1, 1]) =
    ([⟨"below_three", true⟩, ⟨"below_three", true⟩, ⟨"below_three", false⟩], 4) := by
  simp only [countBelowThree, VerifierComp.eval_monadBind]
  rw [VerifierComp.eval_forIn _ _ _ _ (by simp)]
  decide

/-- Two nested loops without state, as in FRI's query phase: for each pair `(x, y)`, check that
`x < y` and that `x + y` is even. -/
def checkPairs (l m : List ℕ) : VerifierComp c Unit := do
  for x in l do
    for y in m do
      VerifierComp.check "lt" (decide (x < y))
      VerifierComp.check "even" (decide (2 ∣ x + y))

-- On any lists, the checks are those of the pairs in the order of the loops. `simp` proves this
-- with the loop lemmas.
example (l m : List ℕ) : (checkPairs l m).eval d =
    (l.flatMap fun x => m.flatMap fun y => [⟨"lt", decide (x < y)⟩, ⟨"even", decide (2 ∣ x + y)⟩],
      ()) := by
  simp [checkPairs]

-- A concrete instance of the nested loops: the pairs `(0, 1)`, `(0, 2)`, `(1, 1)`, `(1, 2)`.
example : VerifierComp.eval (c := noOracles) () (checkPairs [0, 1] [1, 2]) =
    ([⟨"lt", true⟩, ⟨"even", false⟩, ⟨"lt", true⟩, ⟨"even", true⟩,
      ⟨"lt", false⟩, ⟨"even", true⟩, ⟨"lt", true⟩, ⟨"even", false⟩], ()) := by
  decide

/-- A loop whose body branches on its element, with a mutable claim, as a Basefold-style claim
loop does. Each iteration reads a value with the arbitrary program `read`. For a block `0` it
checks that the value equals the claim and adds the value to the claim. For any other block it
checks that the value differs from the claim and multiplies the claim by the value. -/
def conditionalClaim (read : ℕ → VerifierComp c ℕ) (l : List ℕ) : VerifierComp c ℕ := do
  let mut claim := 0
  for block in l do
    let v ← read block
    if block = 0 then
      VerifierComp.check "zero" (decide (v = claim))
      claim := claim + v
    else
      VerifierComp.check "nonzero" (decide (v ≠ claim))
      claim := claim * v
  return claim

/-- One iteration of `conditionalClaim`, written in ordinary Lean on the checks so far and the
claim. It adds the checks of the read, then the check of the branch, and updates the claim. -/
def conditionalClaimStep (read : ℕ → VerifierComp c ℕ) (r : List VerifierCheck × ℕ)
    (block : ℕ) : List VerifierCheck × ℕ :=
  if block = 0 then
    (r.1 ++ ((read block).eval d).1 ++ [⟨"zero", decide (((read block).eval d).2 = r.2)⟩],
      r.2 + ((read block).eval d).2)
  else
    (r.1 ++ ((read block).eval d).1 ++ [⟨"nonzero", decide (((read block).eval d).2 ≠ r.2)⟩],
      r.2 * ((read block).eval d).2)

-- On any list and any reads, the loop makes the checks of `conditionalClaimStep` in list order
-- and returns the last claim. `simp [conditionalClaim]` alone leaves the loop unevaluated. Lean
-- elaborates the `if` to a separate `ForInStep.yield` under each branch. `simp` cannot discharge
-- the hypothesis of `eval_forIn` that the body never stops the loop. The proof therefore rewrites
-- with `eval_forIn` by hand and proves its hypothesis by cases on the condition. It then compares
-- the two folds pointwise with `List.foldl_ext` and the same case split.
example (read : ℕ → VerifierComp c ℕ) (l : List ℕ) :
    (conditionalClaim read l).eval d = l.foldl (conditionalClaimStep d read) ([], 0) := by
  simp only [conditionalClaim, VerifierComp.eval_monadBind]
  rw [VerifierComp.eval_forIn _ _ _ _ fun block _ _ => by by_cases h : block = 0 <;> simp [h]]
  simp only [VerifierComp.eval_monadPure, List.append_nil, Prod.mk.eta]
  exact List.foldl_ext _ _ _ fun r block _ => by
    by_cases h : block = 0 <;> simp [h, conditionalClaimStep]

-- A concrete instance: the reads return the block plus one, and the claim goes `0`, `1`, `2`,
-- `3`. The two checks of block `0` fail, since the reads `1` differ from the claims `0` and `2`.
-- The check of block `1` holds, since the read `2` differs from the claim `1`.
example : VerifierComp.eval (c := noOracles) ()
    (conditionalClaim (fun b => pure (b + 1)) [0, 1, 0]) =
      ([⟨"zero", false⟩, ⟨"nonzero", true⟩, ⟨"zero", false⟩], 3) := by
  decide

end ForLoopTests

end Choreo.BasicTests

/-! ### 6. Axiom checks -/

run_cmd do
  for decl in [``Interactive.Choreo.VerifierComp.simulate_run,
      ``Interactive.Choreo.VerifierComp.simulate_value,
      ``Interactive.Choreo.VerifierComp.eval_forIn,
      ``Interactive.Choreo.VerifierComp.eval_forIn_unit,
      ``Interactive.Choreo.VerifierComp.eval_foldlM,
      ``Interactive.Choreo.VerifierComp.eval_foldlM_unit,
      ``Interactive.Choreo.eval_mapBundle,
      ``Interactive.Choreo.verifier_verify_eq_some_iff,
      ``Interactive.Choreo.verifier_validAcceptance_iff,
      ``Interactive.Choreo.oracleVerifier_verifyWith_eq,
      ``Interactive.Choreo.oracleVerifier_decisionOn_eq,
      ``Interactive.Choreo.oracleVerifier_verifyWith_eq_some_iff,
      ``Interactive.Choreo.oracleVerifier_validAcceptance_iff,
      ``Interactive.Choreo.oracleReduction_runOutcome_eq_jointRun,
      ``Interactive.Choreo.reduction_runOutcome_eq_jointRun,
      ``Interactive.Choreo.reduction_run_eq_jointRun,
      ``Interactive.Choreo.toPlain_oracleVerifier_eq_verifier_erase,
      ``Interactive.Choreo.prover_erase,
      ``Choreo.BasicTests.sumcheckRound_perfectCompleteness,
      ``Choreo.BasicTests.plainCoinScript_run_eq,
      ``Choreo.BasicTests.richOracleAccepts,
      ``Choreo.BasicTests.richOracleMapBundle_eval] do
    for ax in ← Lean.collectAxioms decl do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax} in {decl}"
