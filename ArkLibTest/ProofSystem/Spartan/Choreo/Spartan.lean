/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
import ArkLib.ProofSystem.Spartan.Choreo.Security
import ArkLibTest.ProofSystem.Spartan.Choreo.FirstSumcheck

/-!
# Spartan as one protocol block, on four constraints

These checks run `Spartan.spartan` over `ZMod 17` on the instance of
`ArkLibTest/ProofSystem/Spartan/Choreo/FirstSumcheck.lean`: four constraints, `ℓ_m = ℓ_n = 2`,
`ℓ_w = 1`, the public input `x = (2, 6)`, the satisfying witness `w = (3, 9)` and the witness
`(3, 8)`, which fails rows `0`, `2` and `3`. The challenges are fixed: `τ = (3, 5)`, the row
challenges `2` and `7`, the coefficients `ρ = (2, 3, 5)` and the column challenges `4` and `7`.

* **The honest run.** With the satisfying witness, the verifier makes six checks, in the order of
  the paper: `"sum"` twice for the first Sum-check, `"row values"`, `"sum"` twice for the second
  Sum-check and `"final"`. All of them hold, and the verifier accepts.
* **The failing witness.** With the witness `(3, 8)`, the honest prover's first round message
  sums to `∑_y eq(τ, y) G(y) = 16` over the cube, not to the claimed `0`. The first `"sum"` check
  fails and the verifier rejects. A separate check shows that the witness violates R1CS for the
  matrices of the instance.
* **The extractor.** `Spartan.spartanExtract` returns `(3, 9)` on the honest run and `(3, 8)` on
  the run with the failing witness: two different oracle payloads give two different
  extractions.
* **The expansion.** `rfl` checks the expansion of `spartan` into `Choreo.bind` of the stages.
* **The security theorems** are instantiated at this instance, and `#print axioms` shows that the
  knowledge soundness theorem and the extractor theorem rest on the standard axioms only.
-/

namespace Spartan.SpartanTest

open scoped ENNReal NNReal
open CPoly Interactive Interaction OracleComp OracleSpec Sumcheck.Relative
  Sumcheck.Relative.Summand
open Spartan.FirstSumcheckTest (F pp M x good bad)

/-- The uniform sampler of `ZMod 17`, the one of `Fin 17`. -/
instance : SampleableType F := inferInstanceAs (SampleableType (Fin 17))

/-! ### Challenge handlers -/

/-- The handler of a node that sends the oracle `X` and then stops. It has no challenge. -/
def oracleNoChallenge {X : Type} {I : OracleInterface X}
    (c : ChallengeNode oracleRoles (OracleProtocol.oracle X I OracleProtocol.done)) :
    Id (challengeSpec oracleRoles (OracleProtocol.oracle X I OracleProtocol.done) c) :=
  match c with
  | ⟨.inl ⟨⟩, h⟩ => nomatch h
  | ⟨.inr ⟨_, n⟩, _⟩ => n.elim

/-- The handler of a node that sends the message `X` and then stops. It has no challenge. -/
def messageNoChallenge {X : Type}
    (c : ChallengeNode oracleRoles (OracleProtocol.message X fun _ => OracleProtocol.done)) :
    Id (challengeSpec oracleRoles (OracleProtocol.message X fun _ => OracleProtocol.done) c) :=
  match c with
  | ⟨.inl ⟨⟩, h⟩ => nomatch h
  | ⟨.inr ⟨_, n⟩, _⟩ => n.elim

/-- The handler of one challenge `C`, which answers `a`. -/
def challengeAnswer {C : Type} (a : C)
    (c : ChallengeNode oracleRoles (OracleProtocol.challenge C OracleProtocol.done)) :
    Id (challengeSpec oracleRoles (OracleProtocol.challenge C OracleProtocol.done) c) :=
  match c with
  | ⟨.inl _, _⟩ => pure a
  | ⟨.inr ⟨_, c⟩, _⟩ => nomatch c

/-- The handler of one Sum-check round with degree bound `deg`, which answers `r`. -/
def roundChallenge {deg : ℕ} (r : F) (c : ChallengeNode oracleRoles (roundProtocol F deg)) :
    Id (challengeSpec oracleRoles (roundProtocol F deg) c) :=
  match c with
  | ⟨.inl ⟨⟩, h⟩ => nomatch h
  | ⟨.inr ⟨_, .inl ⟨⟩⟩, _⟩ => pure r
  | ⟨.inr ⟨_, .inr ⟨⟨⟩, n⟩⟩, _⟩ => n.elim

/-- The handler of two Sum-check rounds with degree bound `deg`, which answers `r₁` and then
`r₂`. -/
def sumcheckChallenges (deg : ℕ) (r₁ r₂ : F) :
    (c : ChallengeNode oracleRoles (sumcheckProtocol F deg 2)) →
      Id (challengeSpec oracleRoles (sumcheckProtocol F deg 2) c) :=
  combineDraw oracleRoles (roundProtocol F deg) _ (roundChallenge r₁) fun _ =>
    combineDraw oracleRoles (roundProtocol F deg) _ (roundChallenge r₂) fun _ c => nomatch c.val

/-- The handler of the whole of Spartan: no challenge for the witness, `τ = (3, 5)`, the row
challenges `2` and `7`, no challenge for the row values, `ρ = (2, 3, 5)`, and the column
challenges `4` and `7`. -/
def challenges : QueryImpl (challengeSpec oracleRoles (spartanProtocol F pp)) Id where
  toFun :=
    combineDraw oracleRoles
      (OracleProtocol.oracle (R1CS.Witness F pp.toSizeR1CS) (witnessInterface F pp)
        OracleProtocol.done) _ oracleNoChallenge fun _ =>
    combineDraw oracleRoles (zeroCheckProtocol F 2) _ (challengeAnswer ![3, 5]) fun _ =>
    combineDraw oracleRoles (sumcheckProtocol F (2 + 1) 2) _ (sumcheckChallenges (2 + 1) 2 7)
      fun _ =>
    combineDraw oracleRoles (rowValuesProtocol F) _ messageNoChallenge fun _ =>
    combineDraw oracleRoles (batchProtocol F) _ (challengeAnswer (matrixValues 2 3 5)) fun _ =>
    combineDraw oracleRoles (checkedSumcheckProtocol F 2 2) _
      (combineDraw oracleRoles (sumcheckProtocol F 2 2) _ (sumcheckChallenges 2 4 7)
        fun _ c => c.val.elim)
      fun _ c => c.val.elim

/-- The public coins, which the honest prover never reads. -/
def coins : QueryImpl unifSpec Id where
  toFun n := pure ⟨0, Nat.zero_lt_succ n⟩

/-- Run the honest prover of Spartan with the witness `w` against its verifier, on the public
input `x` and the tables of the matrices `M`. -/
def run (w : R1CS.Witness F pp.toSizeR1CS) :
    Outcome oracleRoles (spartanProtocol F pp)
      (fun _ => OracleVerifier.Output Unit OracleBundle.empty × Unit)
      (OracleVerifier.Output Unit OracleBundle.empty) :=
  simulateQ (coins + challenges)
    ((Choreo.oracleReduction (spartan F pp)).runOutcome x (encodeMatrices M) w)

/-- The checks of the verifier on the transcript of the run with the witness `w`, as pairs of
name and verdict. -/
def checks (w : R1CS.Witness F pp.toSizeR1CS) : List (String × Bool) :=
  ((spartan F pp x).eval (encodeMatrices M) (run w).1).1.map fun c => (c.name, c.holds)

/-! ### The honest run and the failing witness -/

-- With the satisfying witness, the verifier makes the six checks of the paper, in order, and all
-- of them hold. The verifier accepts.
/-- info: true -/
#guard_msgs in
#eval checks good == [("sum", true), ("sum", true), ("row values", true), ("sum", true),
    ("sum", true), ("final", true)] && (run good).2.2.isSome

-- With the witness `(3, 8)`, the first `"sum"` check fails, and the verifier rejects.
/-- info: true -/
#guard_msgs in
#eval (checks bad).head? == some ("sum", false) && (run bad).2.2.isNone

/-- The witness `(3, 8)` violates R1CS for the matrices of the instance. -/
example : ¬ r1csRelation F pp (x, encodeMatrices M) bad := by
  rw [r1csRelation_encodeMatrices]
  decide

/-- The satisfying witness is in the input relation. -/
example : r1csRelation F pp (x, encodeMatrices M) good := by
  rw [r1csRelation_encodeMatrices]
  decide

/-! ### The extractor -/

-- The extractor reads the witness table from the first message of each run. The two runs send
-- different tables, `(3, 9)` and `(3, 8)`, and the extractor returns them.
/-- info: ([3, 9], [3, 8]) -/
#guard_msgs in
#eval (List.ofFn (spartanExtract (run good).1 : Fin 2 → F),
  List.ofFn (spartanExtract (run bad).1 : Fin 2 → F))

-- The two extractions are the two sent witnesses, and they differ.
/-- info: true -/
#guard_msgs in
#eval decide (spartanExtract (run good).1 = good ∧ spartanExtract (run bad).1 = bad ∧
  spartanExtract (run good).1 ≠ spartanExtract (run bad).1)

/-! ### The expansion -/

example : spartan F pp = fun x =>
    (Choreo.attachWitness (witnessInterface F pp) x).bind (spartanAfterWitness F pp) :=
  rfl

example : spartanAfterWitness F pp = fun x =>
    ((residualSummand F pp).zeroCheckRound 2 Unit x).bind fun c =>
      ((residualSummand F pp).eqWeighted.sumcheck ![0, 1] 2 Unit c).bind fun c =>
        (rowValues F pp c).bind fun c =>
          (batch F pp c).bind
            ((batchedSummand F pp).checkedSumcheck ![0, 1] (batchedFinalEval F pp) 2) :=
  rfl

/-! ### The security theorems -/

example : Choreo.PerfectlyComplete (spartan F pp) {q | r1csRelation F pp q.1 q.2} Set.univ :=
  spartan_perfectlyComplete F pp

example : ∃ E : KnowledgeStateFunction oracleRoles (spartanProtocol F pp)
      (R1CS.Statement F pp.toSizeR1CS × (matrixOracle F pp pp.ℓ_m).Data) (fun _ _ => Unit)
      (fun _ => R1CS.Witness F pp.toSizeR1CS) (r1csRelation F pp)
      (fun stmt tr _ => (Choreo.oracleVerifier (spartan F pp)).validAcceptance stmt tr
        {out | out ∈ Set.univ}),
    E.LocallyBoundedOfNodes ⟨Choreo.uniformDraw (spartanProtocol F pp)⟩ (spartanError F pp) ∧
    ∀ stmt tr, E.extractAlong stmt tr () = some (spartanExtract tr) :=
  spartan_extractAlong F pp

example : (Choreo.oracleVerifier (spartan F pp)).rbrKnowledgeSoundnessOfNodes (r1csRelation F pp)
    (fun _ _ out (_ : Unit) => out ∈ Set.univ) ⟨Choreo.uniformDraw (spartanProtocol F pp)⟩
    (spartanError F pp) :=
  spartan_rbrKnowledgeSoundness F pp

example : (Choreo.oracleVerifier (spartan F pp)).soundness
    (.ofStateless ⟨Choreo.uniformDraw (spartanProtocol F pp)⟩)
    {q | ∃ w, r1csRelation F pp q w} Set.univ
    (((4 * pp.ℓ_m + 2 * pp.ℓ_n + 1 : ℝ≥0) / Fintype.card F : ℝ≥0) : ℝ≥0∞) :=
  spartan_soundness F pp

/-- At this instance the soundness error is `(4 · 2 + 2 · 2 + 1) / 17 = 13 / 17`. -/
example : (4 * pp.ℓ_m + 2 * pp.ℓ_n + 1 : ℝ≥0) / Fintype.card F = 13 / 17 := by
  rw [ZMod.card]
  norm_num

/-- info: 'Spartan.spartan_rbrKnowledgeSoundness' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms spartan_rbrKnowledgeSoundness

/-- info: 'Spartan.spartan_extractAlong' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms spartan_extractAlong

end Spartan.SpartanTest
