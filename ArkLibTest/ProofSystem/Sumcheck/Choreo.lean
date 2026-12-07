/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/

import ArkLib.ProofSystem.Sumcheck.Choreo
import Mathlib.FieldTheory.Finite.Basic

/-!
# Acceptance tests for relative Sumcheck via `Choreo`

1. Computable multi-round relative Sumcheck over `ZMod 17` (`#guard_msgs in #eval` execution with
   `evalFnFamily`, `polyVecCarrier`, `sumcheckRoundBoolChoreo`, and `sumcheckIteratedChain`), plus
   oracle-interface refinement between `PolyVec` and `R⦃≤ deg⦄[X]`.
2. Completeness (`ε = 0`), RBR soundness (`deg / |R|`), and classical soundness (`n * deg / |R|`)
   of `sumcheckIteratedChain` instantiated over `ZMod 17`.
3. Axiom-cleanliness guards (`Lean.collectAxioms`).
-/

open scoped ENNReal NNReal
open Polynomial MvPolynomial PFunctor FreeM Interactive Interaction Interaction.TwoParty.Lens
  OracleComp OracleSpec Sumcheck.Choreo
open Interactive.Choreo (VerifierCheck)

namespace Sumcheck.ChoreoTests

/-! ### 1. Computable `ZMod 17` multi-round relative Sumcheck -/

section ComputableZMod17

/-- Degree-1 computable polynomial `c0 + (c1 - c0) * X`. -/
def linearPoly {R : Type} [CommRing R] (c0 c1 : R) : PolyVec R 1 where
  coeffs := ![c0, c1 - c0]

/-- Computable round polynomial over the Boolean hypercube `{0, 1}^k` for `EvalFn`, linearly
interpolating the evaluations at `0` and `1` (honest when the input `EvalFn` is multilinear). -/
def boolEvalRoundFn {R : Type} [CommRing R] :
    {k : ℕ} → EvalFn R (k + 1) → PolyVec R 1
  | 0, f => linearPoly (f.eval ![0]) (f.eval ![1])
  | k + 1, f =>
      let s0 := ∑ x : Fin (k + 1) → Fin 2, f.eval (Fin.cons 0 fun i => ((x i : ℕ) : R))
      let s1 := ∑ x : Fin (k + 1) → Fin 2, f.eval (Fin.cons 1 fun i => ((x i : ℕ) : R))
      linearPoly s0 s1

private def poly2 : EvalFn (ZMod 17) 2 := ⟨fun x => 1 + 2 * x 0 + 3 * x 1⟩

-- `∑_{x ∈ {0, 1}^2} (1 + 2*x0 + 3*x1) = 1 + 4 + 3 + 6 = 14`.
-- Round 1 (`k = 1`, `r0 = 2`): `g0(0) = 5`, `g0(1) = 9`, sum = `14`, `g0(2) = 13`.
-- `f1 := fixFirst poly2 2` has `f1(x) = 5 + 3*x0`.
-- Round 2 (`k = 0`, `r1 = 3`): `g1(0) = 5`, `g1(1) = 8`, sum = `13`, `g1(3) = 14`,
-- `f0(Fin.elim0) = 1 + 2*2 + 3*3 = 14`.
/-- info: true -/
#guard_msgs in
#eval
  let s1 := sumcheckRoundBoolChoreo (evalFnFamily (ZMod 17)) (polyVecCarrier (ZMod 17) 1) 1
    (fun f => boolEvalRoundFn f) 14
  let ev1 := s1.eval poly2 ⟨boolEvalRoundFn poly2, ⟨(2 : ZMod 17), ⟨⟩⟩⟩
  let s0 := sumcheckRoundBoolChoreo (evalFnFamily (ZMod 17)) (polyVecCarrier (ZMod 17) 1) 0
    (fun f => boolEvalRoundFn f) ev1.2.1
  let ev0 := s0.eval ev1.2.2 ⟨boolEvalRoundFn ev1.2.2, ⟨(3 : ZMod 17), ⟨⟩⟩⟩
  ev1.1.all VerifierCheck.holds && ev0.1.all VerifierCheck.holds &&
    (ev0.2.1 == (14 : ZMod 17)) && (ev0.2.2.eval Fin.elim0 == (14 : ZMod 17))

-- Rejecting case (`15` instead of `14`):
/-- info: true -/
#guard_msgs in
#eval
  let s1 := sumcheckRoundBoolChoreo (evalFnFamily (ZMod 17)) (polyVecCarrier (ZMod 17) 1) 1
    (fun f => boolEvalRoundFn f) 15
  let ev1 := s1.eval poly2 ⟨boolEvalRoundFn poly2, ⟨(2 : ZMod 17), ⟨⟩⟩⟩
  ev1.1 == [⟨"sum_eq_claim", false⟩]

-- Both directions of the `PolyVec` / Mathlib oracle refinement execute cleanly on `2 + 3X` at
-- `4` over `ZMod 17`, returning `14`:
/-- info: true -/
#guard_msgs in
#eval
  let pv : PolyVec (ZMod 17) 1 := ⟨![2, 3]⟩
  let pMath : (ZMod 17)⦃≤ 1⦄[X] := (polyVecToPolyMap (ZMod 17) 1).f pv
  let pvBack : PolyVec (ZMod 17) 1 := (polyToPolyVecMap (ZMod 17) 1).f pMath
  let fwdQueried : ZMod 17 :=
    Id.run (simulateQ ((OracleBundle.of (PolyVec (ZMod 17) 1)
      (polyVecCarrier (ZMod 17) 1).toInterface).answer pv)
      ((polyVecToPolyMap (ZMod 17) 1).impl (4 : ZMod 17)))
  let bwdQueried : ZMod 17 :=
    Id.run (simulateQ ((OracleBundle.of ((ZMod 17)⦃≤ (1 : ℕ)⦄[X]) inferInstance).answer pMath)
      ((polyToPolyVecMap (ZMod 17) 1).impl (4 : ZMod 17)))
  (pv.eval 4 == 14) && (pvBack.coeffs 0 == 2) && (pvBack.coeffs 1 == 3) &&
    (fwdQueried == 14) && (bwdQueried == 14)

-- `mvPolyToEvalFnMap.impl` executes cleanly on a forwarded 2-variable evaluation query:
/-- info: true -/
#guard_msgs in
#eval
  let mathQueryImpl :
      QueryImpl ((mvPolyFamily (ZMod 17) 2).slot 2).bundle.spec Id :=
    ⟨fun x => poly2.eval x⟩
  let val : ZMod 17 :=
    Id.run (simulateQ mathQueryImpl ((mvPolyToEvalFnMap (ZMod 17) 2 2).impl ![2, 3]))
  val == (14 : ZMod 17)

private def evalDraw (R : Type) [CommSemiring R] [SampleableType R] (deg : ℕ) :
    (c : ChallengeNode oracleRoles (sumcheckRoundProto R (polyVecCarrier R deg))) →
    ProbComp (challengeSpec oracleRoles (sumcheckRoundProto R (polyVecCarrier R deg)) c)
  | ⟨.inl ⟨⟩, h⟩ => nomatch h
  | ⟨.inr ⟨_, .inl ⟨⟩⟩, _⟩ => ($ᵗ R)
  | ⟨.inr ⟨_, .inr ⟨⟨⟩, n⟩⟩, _⟩ => n.elim

private def detUnif : QueryImpl unifSpec Id where
  toFun n := pure ⟨0, Nat.zero_lt_succ n⟩

private def fixedRoundChallengeImpl {R : Type} (C : UniPolyCarrier R) (r : R) :
    (c : ChallengeNode oracleRoles (sumcheckRoundProto R C)) →
      Id (challengeSpec oracleRoles (sumcheckRoundProto R C) c)
  | ⟨.inl ⟨⟩, h⟩ => nomatch h
  | ⟨.inr ⟨_, .inl ⟨⟩⟩, _⟩ => pure r
  | ⟨.inr ⟨_, .inr ⟨⟨⟩, n⟩⟩, _⟩ => n.elim

private def twoRoundChallengeImpl (r0 r1 : ZMod 17) :
    QueryImpl (challengeSpec oracleRoles
      (sumcheckIteratedChain (evalFnFamily (ZMod 17)) (polyVecCarrier (ZMod 17) 1)
        ![(0 : ZMod 17), 1] (evalDraw (ZMod 17) 1) 2).chain.protocol)
      Id where
  toFun :=
    combineDraw oracleRoles (sumcheckRoundProto (ZMod 17) (polyVecCarrier (ZMod 17) 1)) _
      (fixedRoundChallengeImpl (polyVecCarrier (ZMod 17) 1) r0)
      (fun _ =>
        combineDraw oracleRoles (sumcheckRoundProto (ZMod 17) (polyVecCarrier (ZMod 17) 1)) _
          (fixedRoundChallengeImpl (polyVecCarrier (ZMod 17) 1) r1)
          (fun _ c => nomatch c.val))

private noncomputable def noncompBoolRoundFn (f : EvalFn (ZMod 17) 2) : PolyVec (ZMod 17) 1 :=
  Classical.choose
    (⟨boolEvalRoundFn f, rfl⟩ : ∃ g : PolyVec (ZMod 17) 1, g = boolEvalRoundFn f)

/-- Even when `roundFn` is `noncomputable` (`Classical.choose`), the projected choreography
verifier equals the executable `sumcheckRoundVerifier` (`sumcheckRoundVerifier_eq`), which lets
callers compile and run the verifier without `dependsOnNoncomputable`. -/
theorem noncompRoundFn_verifier_eq :
    Choreo.oracleVerifier (sumcheckRoundChoreo (evalFnFamily (ZMod 17))
        (polyVecCarrier (ZMod 17) 1) ![(0 : ZMod 17), 1] 1 noncompBoolRoundFn) =
      sumcheckRoundVerifier (evalFnFamily (ZMod 17)) (polyVecCarrier (ZMod 17) 1)
        ![(0 : ZMod 17), 1] 1 :=
  sumcheckRoundVerifier_eq _ _ _ _ _

-- End-to-end `#guard_msgs` running `sumcheckIteratedProversFor` and
-- `OracleReduction.runOutcome` through `sumcheckIteratedChain` for `n = 2`, plus `decisionOn`
-- (and `sumcheckRoundVerifier` independent of `noncompBoolRoundFn`).
-- Uses challenges `(2, 4)` so the final evaluation is `0 ≠ 14` (distinct from the initial scalar)
-- and confirms `decisionOn` rejects a bad second round after an honest first message.
/-- info: true -/
#guard_msgs in
#eval
  let chain := sumcheckIteratedChain (evalFnFamily (ZMod 17)) (polyVecCarrier (ZMod 17) 1)
    ![(0 : ZMod 17), 1] (evalDraw (ZMod 17) 1) 2
  let provers := sumcheckIteratedProversFor (evalFnFamily (ZMod 17)) (polyVecCarrier (ZMod 17) 1)
    ![(0 : ZMod 17), 1] (fun f => boolEvalRoundFn f) (evalDraw (ZMod 17) 1)
    (fun _ => Set.univ) 2
  let handler : QueryImpl (unifSpec + challengeSpec oracleRoles chain.chain.protocol) Id :=
    detUnif + twoRoundChallengeImpl 2 4
  let outcome := Id.run (simulateQ handler
    ((provers.reduction chain.compatibility).runOutcome (14 : ZMod 17) poly2 ()))
  let g0 := boolEvalRoundFn poly2
  let g1 := boolEvalRoundFn ((evalFnFamily (ZMod 17)).fixFirst poly2 2)
  let tr : OracleTranscript chain.chain.protocol :=
    ⟨g0, ⟨(2 : ZMod 17), ⟨g1, ⟨(4 : ZMod 17), ⟨⟩⟩⟩⟩⟩
  let dec := chain.verifier.decisionOn (14, poly2) tr
  let v1 := sumcheckRoundVerifier (evalFnFamily (ZMod 17)) (polyVecCarrier (ZMod 17) 1)
    ![(0 : ZMod 17), 1] 1
  let dec1 := v1.decisionOn (14, poly2) ⟨g0, ⟨(2 : ZMod 17), ⟨⟩⟩⟩
  let badRound2Tr : OracleTranscript chain.chain.protocol :=
    ⟨g0, ⟨(2 : ZMod 17), ⟨⟨![0, 0]⟩, ⟨(4 : ZMod 17), ⟨⟩⟩⟩⟩⟩
  let provOk := match outcome.2.2 with
    | none => false
    | some (outStmt, outFn) =>
        (outStmt == (0 : ZMod 17)) && (outFn.eval Fin.elim0 == 0) &&
          (outcome.2.1.1.1 == (0 : ZMod 17)) &&
          (outcome.2.1.1.2.eval Fin.elim0 == 0) &&
          (outcome.1.1.coeffs 0 == g0.coeffs 0) &&
          (outcome.1.1.coeffs 1 == g0.coeffs 1) &&
          (outcome.1.2.2.1.coeffs 0 == g1.coeffs 0) &&
          (outcome.1.2.2.1.coeffs 1 == g1.coeffs 1)
  let decOk := match dec, dec1 with
    | some (outStmt, outFn), some (s1, f1) =>
        (outStmt == (0 : ZMod 17)) && (outFn.eval Fin.elim0 == 0) &&
          (s1 == g0.eval 2) && (f1.eval ![4] == 0)
    | _, _ => false
  provOk && decOk && (chain.verifier.decisionOn (14, poly2) badRound2Tr |>.isNone)

-- Statement-free `consFree` output-routing check: querying the final virtual oracle at
-- `Fin.elim0` makes 1 underlying query to `poly2` and 0 queries to the round messages, even when
-- those messages hold distinct constants `0` and `1` (which `decisionOn` rejects).
/-- info: true -/
#guard_msgs in
#eval
  let chain := sumcheckIteratedChain (evalFnFamily (ZMod 17)) (polyVecCarrier (ZMod 17) 1)
    ![(0 : ZMod 17), 1] (evalDraw (ZMod 17) 1) 2
  let msg0 : PolyVec (ZMod 17) 1 := ⟨![0, 0]⟩
  let msg1 : PolyVec (ZMod 17) 1 := ⟨![1, 0]⟩
  let badTr : OracleTranscript chain.chain.protocol :=
    ⟨msg0, ⟨(2 : ZMod 17), ⟨msg1, ⟨(3 : ZMod 17), ⟨⟩⟩⟩⟩⟩
  let v := toView chain.chain.protocol badTr
  let fullData : (pathBundle (evalFnFamily (ZMod 17) |>.slot 2).bundle
      chain.chain.protocol v.path).Data :=
    (poly2, viewMessages chain.chain.protocol badTr)
  let baseImpl := (pathBundle (evalFnFamily (ZMod 17) |>.slot 2).bundle
      chain.chain.protocol v.path).answer fullData
  let countingImpl :
      QueryImpl (pathBundle (evalFnFamily (ZMod 17) |>.slot 2).bundle
        chain.chain.protocol v.path).spec (StateT (ℕ × ℕ) Id) :=
    ⟨fun q => do
      match q with
      | .inl _ => modify fun s => (s.1 + 1, s.2)
      | .inr _ => modify fun s => (s.1, s.2 + 1)
      pure (baseImpl q)⟩
  let ((val : ZMod 17), (inCount, msgCount)) := (simulateQ countingImpl
    ((chain.verifier.outputMap (14 : ZMod 17) v).impl Fin.elim0)).run (0, 0)
  (val == (14 : ZMod 17)) && (inCount == 1) && (msgCount == 0) &&
    (chain.verifier.decisionOn (14, poly2) badTr |>.isNone)

end ComputableZMod17

/-! ### 2. `ZMod 17` security specializations -/

section ZMod17Security

private instance : Fact (Nat.Prime 17) := ⟨by decide⟩

private def uniformMathDraw (deg : ℕ) :
    (c : ChallengeNode oracleRoles
      (sumcheckRoundProto (ZMod 17) (mathlibUniPolyCarrier (ZMod 17) deg))) →
    ProbComp (challengeSpec oracleRoles
      (sumcheckRoundProto (ZMod 17) (mathlibUniPolyCarrier (ZMod 17) deg)) c)
  | ⟨.inl ⟨⟩, h⟩ => nomatch h
  | ⟨.inr ⟨_, .inl ⟨⟩⟩, _⟩ => ($ᵗ ZMod 17)
  | ⟨.inr ⟨_, .inr ⟨⟨⟩, n⟩⟩, _⟩ => n.elim

/-- `n`-round completeness (`ε = 0`) of `sumcheckIteratedChain` over `ZMod 17`. -/
theorem zmod17_completeness (deg n : ℕ)
    (challenges : QueryImpl (challengeSpec oracleRoles
      (sumcheckIteratedChain (mvPolyFamily (ZMod 17) deg) (mathlibUniPolyCarrier (ZMod 17) deg)
        ![(0 : ZMod 17), 1] (uniformMathDraw deg) n).chain.protocol) ProbComp) :
    ((sumcheckIteratedProvers ![(0 : ZMod 17), 1] (uniformMathDraw deg) n).reduction
        (sumcheckIteratedChain (mvPolyFamily (ZMod 17) deg) (mathlibUniPolyCarrier (ZMod 17) deg)
          ![(0 : ZMod 17), 1] (uniformMathDraw deg) n).compatibility).completeness
      (.ofStateless challenges)
      {q | q.1 ∈ sumcheckLang (deg := deg) ![(0 : ZMod 17), 1] n}
      {q | q.1 ∈ sumcheckLang (deg := deg) ![(0 : ZMod 17), 1] (n - Fin.last n)} 0 :=
  sumcheckIteratedChain_completeness ![(0 : ZMod 17), 1] (uniformMathDraw deg) n challenges

/-- `n`-round RBR soundness of `sumcheckIteratedChain` over `ZMod 17`. -/
theorem zmod17_rbrSoundness (deg n : ℕ) :
    (sumcheckIteratedChain (mvPolyFamily (ZMod 17) deg) (mathlibUniPolyCarrier (ZMod 17) deg)
        ![(0 : ZMod 17), 1] (uniformMathDraw deg) n).verifier.rbrSoundness
      (sumcheckLang (deg := deg) ![(0 : ZMod 17), 1] n)
      (sumcheckLang (deg := deg) ![(0 : ZMod 17), 1] (n - Fin.last n))
      ⟨(sumcheckIteratedChain (mvPolyFamily (ZMod 17) deg) (mathlibUniPolyCarrier (ZMod 17) deg)
        ![(0 : ZMod 17), 1] (uniformMathDraw deg) n).chain.draw⟩
      (sumcheckIteratedRbrStages ![(0 : ZMod 17), 1] (uniformMathDraw deg)
        (fun _ => rfl) n).error :=
  sumcheckIteratedChain_rbrSoundness ![(0 : ZMod 17), 1] (uniformMathDraw deg) (fun _ => rfl) n

/-- Uniform constant-bound (`deg / 17` per challenge) `n`-round RBR soundness over `ZMod 17`. -/
theorem zmod17_rbrSoundness_uniform (deg n : ℕ) :
    (sumcheckIteratedChain (mvPolyFamily (ZMod 17) deg) (mathlibUniPolyCarrier (ZMod 17) deg)
        ![(0 : ZMod 17), 1] (uniformMathDraw deg) n).verifier.rbrSoundness
      (sumcheckLang (deg := deg) ![(0 : ZMod 17), 1] n)
      (sumcheckLang (deg := deg) ![(0 : ZMod 17), 1] (n - Fin.last n))
      ⟨(sumcheckIteratedChain (mvPolyFamily (ZMod 17) deg) (mathlibUniPolyCarrier (ZMod 17) deg)
        ![(0 : ZMod 17), 1] (uniformMathDraw deg) n).chain.draw⟩
      (fun _ => (((deg : ℝ≥0) / Fintype.card (ZMod 17) : ℝ≥0) : ℝ≥0∞)) :=
  sumcheckIteratedChain_rbrSoundness_uniform ![(0 : ZMod 17), 1] (uniformMathDraw deg)
    (fun _ => rfl) n

/-- Full `n`-round classical soundness (`n * deg / 17`) of `sumcheckIteratedChain` over
`ZMod 17`. -/
theorem zmod17_soundness (deg n : ℕ) :
    (sumcheckIteratedChain (mvPolyFamily (ZMod 17) deg) (mathlibUniPolyCarrier (ZMod 17) deg)
        ![(0 : ZMod 17), 1] (uniformMathDraw deg) n).verifier.soundness
      (.ofStateless ⟨(sumcheckIteratedChain (mvPolyFamily (ZMod 17) deg)
        (mathlibUniPolyCarrier (ZMod 17) deg) ![(0 : ZMod 17), 1]
        (uniformMathDraw deg) n).chain.draw⟩)
      (sumcheckLang (deg := deg) ![(0 : ZMod 17), 1] n)
      (sumcheckLang (deg := deg) ![(0 : ZMod 17), 1] (n - Fin.last n))
      ((((n * deg : ℕ) : ℝ≥0) / Fintype.card (ZMod 17) : ℝ≥0) : ℝ≥0∞) :=
  sumcheckIteratedChain_soundness ![(0 : ZMod 17), 1] (uniformMathDraw deg) (fun _ => rfl) n

private def doubleMathDraw (deg : ℕ) :
    (c : ChallengeNode oracleRoles
      (sumcheckRoundProto (ZMod 17) (mathlibUniPolyCarrier (ZMod 17) deg))) →
    ProbComp (challengeSpec oracleRoles
      (sumcheckRoundProto (ZMod 17) (mathlibUniPolyCarrier (ZMod 17) deg)) c)
  | ⟨.inl ⟨⟩, h⟩ => nomatch h
  | ⟨.inr ⟨_, .inl ⟨⟩⟩, _⟩ => do let _ ← ($ᵗ ZMod 17); ($ᵗ ZMod 17)
  | ⟨.inr ⟨_, .inr ⟨⟨⟩, n⟩⟩, _⟩ => n.elim

private theorem doubleMathDraw_hdraw (deg : ℕ) :
    IsUniformRoundDraw (mathlibUniPolyCarrier (ZMod 17) deg) (doubleMathDraw deg) :=
  fun _ => prEvent_bind_eq_of_forall_eq ($ᵗ ZMod 17)
    (prEvent_eq_one_of_forall_mem_support _ _ fun _ _ => trivial)
    _ _ (fun _ => rfl)

/-- Uniform RBR soundness (`deg / 17`) also holds when the challenge sampler draws twice and
returns the second sample. -/
theorem zmod17_doubleDraw_rbrSoundness_uniform (deg n : ℕ) :
    (sumcheckIteratedChain (mvPolyFamily (ZMod 17) deg) (mathlibUniPolyCarrier (ZMod 17) deg)
        ![(0 : ZMod 17), 1] (doubleMathDraw deg) n).verifier.rbrSoundness
      (sumcheckLang (deg := deg) ![(0 : ZMod 17), 1] n)
      (sumcheckLang (deg := deg) ![(0 : ZMod 17), 1] (n - Fin.last n))
      ⟨(sumcheckIteratedChain (mvPolyFamily (ZMod 17) deg) (mathlibUniPolyCarrier (ZMod 17) deg)
        ![(0 : ZMod 17), 1] (doubleMathDraw deg) n).chain.draw⟩
      (fun _ => (((deg : ℝ≥0) / Fintype.card (ZMod 17) : ℝ≥0) : ℝ≥0∞)) :=
  sumcheckIteratedChain_rbrSoundness_uniform ![(0 : ZMod 17), 1] (doubleMathDraw deg)
    (doubleMathDraw_hdraw deg) n

/-- Symbolic-`n` endpoint check: `evalAtZero`, `zeroEndpointMap`, and
`mem_sumcheckLang_sub_finLast_iff` resolve `n - Fin.last n = 0` without caller arithmetic. -/
theorem zmod17_symbolic_endpoint {d deg : ℕ} (D : Fin d → ZMod 17) (n : ℕ) (stmt : ZMod 17)
    (p : ((mvPolyFamily (ZMod 17) deg).slot (n - Fin.last n)).bundle.Data) :
    (stmt, p) ∈ sumcheckLang (deg := deg) D (n - Fin.last n) ↔
      (((mvPolyFamily (ZMod 17) deg).zeroEndpointMap n).f p).1.eval Fin.elim0 = stmt :=
  mem_sumcheckLang_sub_finLast_iff D n stmt p

/-- Symbolic-`n` endpoint evaluation on computable `EvalFn`. -/
def evalFnAtSymbolicEndpoint {R : Type} (n : ℕ)
    (out : ((evalFnFamily R).slot (n - Fin.last n)).bundle.Data) : R :=
  (evalFnFamily R).evalAtZero out

end ZMod17Security

end Sumcheck.ChoreoTests

/-! ### 3. Axiom checks -/

run_cmd do
  for decl in [``Sumcheck.Choreo.PolyVec.toPoly_eval,
      ``Sumcheck.Choreo.PolyVec.toPoly_ofPoly,
      ``Sumcheck.Choreo.PolyVec.ofPoly_toPoly,
      ``Sumcheck.Choreo.eval_verifierSumFin,
      ``Sumcheck.Choreo.eval_sumcheckRoundChoreo,
      ``Sumcheck.Choreo.sumcheckRoundVerifier_eq,
      ``Sumcheck.Choreo.sum_relRoundPoly,
      ``Sumcheck.Choreo.eval_relRoundPoly,
      ``Sumcheck.Choreo.sumcheckRound_completeness,
      ``Sumcheck.Choreo.sumcheckRound_rbrSoundness,
      ``Sumcheck.Choreo.mem_sumcheckLang_sub_finLast_iff,
      ``Sumcheck.Choreo.sumcheckIteratedChain_chain_eq,
      ``Sumcheck.Choreo.sumcheckIteratedChain_completeness,
      ``Sumcheck.Choreo.sumcheckIteratedChain_rbrSoundness,
      ``Sumcheck.Choreo.sumcheckIteratedChain_error_le,
      ``Sumcheck.Choreo.sumcheckIteratedChain_rbrSoundness_uniform,
      ``Sumcheck.Choreo.sumcheckIteratedChain_soundness,
      ``Sumcheck.ChoreoTests.zmod17_completeness,
      ``Sumcheck.ChoreoTests.zmod17_rbrSoundness,
      ``Sumcheck.ChoreoTests.zmod17_rbrSoundness_uniform,
      ``Sumcheck.ChoreoTests.zmod17_doubleDraw_rbrSoundness_uniform,
      ``Sumcheck.ChoreoTests.noncompRoundFn_verifier_eq,
      ``Sumcheck.ChoreoTests.zmod17_symbolic_endpoint,
      ``Sumcheck.ChoreoTests.zmod17_soundness] do
    for ax in ← Lean.collectAxioms decl do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax} in {decl}"
