/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
import ArkLib.ProofSystem.Spartan.Security
import ArkLibTest.ProofSystem.Spartan.FirstSumcheck

/-!
# Spartan as one protocol block, on four constraints

These checks run `Spartan.spartan` over `ZMod 17` on the instance of
`ArkLibTest/ProofSystem/Spartan/FirstSumcheck.lean`: four constraints, `ℓ_m = ℓ_n = 2`,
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
  extractions. The straight-line extractor `Spartan.spartanStraightLineExtractor` returns the
  same tables. `unitDecoder` is an output decoder that returns an output witness on every
  accepted run.
* **The expansion.** `rfl` checks the expansion of `spartan` into `Choreo.bind` of the stages.
* **The security theorems.** The examples instantiate the security theorems at this instance.
  Both knowledge soundness examples use the error `13 / 17`, which is below `1`.
  A check with `Lean.collectAxioms` confirms that the round-by-round knowledge soundness theorem,
  the extractor theorem and both knowledge soundness theorems use no axiom beyond `propext`,
  `Classical.choice` and `Quot.sound`.
-/

namespace Spartan.SpartanTest

open scoped ENNReal NNReal
open CPoly Interactive Interaction OracleComp OracleSpec Sumcheck
  Sumcheck.Summand
open Spartan.FirstSumcheckTest (F pp M x good bad)

/-- The uniform sampler of `ZMod 17`, the one of `Fin 17`. -/
instance : SampleableType F := inferInstanceAs (SampleableType (Fin 17))

/-! ### Challenge handlers -/

/-- The handler of a node that sends the oracle `X` and then stops. It has no challenge. -/
def oracleNoChallenge {X : Type} {I : OracleInterface X}
    (c : ChallengeNode oracleRoles (OracleProtocolSpec.oracle X I OracleProtocolSpec.done)) :
    Id (challengeSpec oracleRoles (OracleProtocolSpec.oracle X I OracleProtocolSpec.done) c) :=
  match c with
  | ⟨.inl ⟨⟩, h⟩ => nomatch h
  | ⟨.inr ⟨_, n⟩, _⟩ => n.elim

/-- The handler of a node that sends the message `X` and then stops. It has no challenge. -/
def messageNoChallenge {X : Type}
    (c : ChallengeNode oracleRoles (OracleProtocolSpec.message X fun _ =>
      OracleProtocolSpec.done)) :
    Id (challengeSpec oracleRoles
      (OracleProtocolSpec.message X fun _ => OracleProtocolSpec.done) c) :=
  match c with
  | ⟨.inl ⟨⟩, h⟩ => nomatch h
  | ⟨.inr ⟨_, n⟩, _⟩ => n.elim

/-- The handler of one challenge `C`, which answers `a`. -/
def challengeAnswer {C : Type} (a : C)
    (c : ChallengeNode oracleRoles (OracleProtocolSpec.challenge C OracleProtocolSpec.done)) :
    Id (challengeSpec oracleRoles (OracleProtocolSpec.challenge C OracleProtocolSpec.done) c) :=
  match c with
  | ⟨.inl _, _⟩ => pure a
  | ⟨.inr ⟨_, c⟩, _⟩ => nomatch c

/-- The handler of one Sum-check round with degree bound `deg`, which answers `r`. -/
def roundChallenge {deg : ℕ} (r : F) (c : ChallengeNode oracleRoles (roundProtocolSpec F deg)) :
    Id (challengeSpec oracleRoles (roundProtocolSpec F deg) c) :=
  match c with
  | ⟨.inl ⟨⟩, h⟩ => nomatch h
  | ⟨.inr ⟨_, .inl ⟨⟩⟩, _⟩ => pure r
  | ⟨.inr ⟨_, .inr ⟨⟨⟩, n⟩⟩, _⟩ => n.elim

/-- The handler of two Sum-check rounds with degree bound `deg`, which answers `r₁` and then
`r₂`. -/
def sumcheckChallenges (deg : ℕ) (r₁ r₂ : F) :
    (c : ChallengeNode oracleRoles (sumcheckProtocolSpec F deg 2)) →
      Id (challengeSpec oracleRoles (sumcheckProtocolSpec F deg 2) c) :=
  combineDraw oracleRoles (roundProtocolSpec F deg) _ (roundChallenge r₁) fun _ =>
    combineDraw oracleRoles (roundProtocolSpec F deg) _ (roundChallenge r₂) fun _ c => nomatch c.val

/-- The handler of the whole of Spartan: no challenge for the witness, `τ = (3, 5)`, the row
challenges `2` and `7`, no challenge for the row values, `ρ = (2, 3, 5)`, and the column
challenges `4` and `7`. -/
def challenges : QueryImpl (challengeSpec oracleRoles (spartanProtocolSpec F pp)) Id where
  toFun :=
    combineDraw oracleRoles
      (OracleProtocolSpec.oracle (R1CS.Witness F pp.toSizeR1CS) (witnessInterface F pp)
        OracleProtocolSpec.done) _ oracleNoChallenge fun _ =>
    combineDraw oracleRoles (eqPointProtocolSpec F 2) _ (challengeAnswer ![3, 5]) fun _ =>
    combineDraw oracleRoles (sumcheckProtocolSpec F (2 + 1) 2) _ (sumcheckChallenges (2 + 1) 2 7)
      fun _ =>
    combineDraw oracleRoles (rowValuesProtocolSpec F) _ messageNoChallenge fun _ =>
    combineDraw oracleRoles (batchProtocolSpec F) _ (challengeAnswer (matrixValues 2 3 5)) fun _ =>
    combineDraw oracleRoles (checkedSumcheckProtocolSpec F 2 2) _
      (combineDraw oracleRoles (sumcheckProtocolSpec F 2 2) _ (sumcheckChallenges 2 4 7)
        fun _ c => c.val.elim)
      fun _ c => c.val.elim

/-- The public coins, which the honest prover never reads. -/
def coins : QueryImpl unifSpec Id where
  toFun n := pure ⟨0, Nat.zero_lt_succ n⟩

/-- Run the honest prover of Spartan with the witness `w` against its verifier, on the public
input `x` and the tables of the matrices `M`. -/
def run (w : R1CS.Witness F pp.toSizeR1CS) :
    Outcome oracleRoles (spartanProtocolSpec F pp)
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
example : ((x, encodeMatrices M), bad) ∉ r1csRelation F pp := by
  rw [r1csRelation_encodeMatrices]
  decide

/-- The satisfying witness is in the input relation. -/
example : ((x, encodeMatrices M), good) ∈ r1csRelation F pp := by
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

/-- The output of the honest prover: its output claim and the output witness `()`. -/
abbrev ProverOut : OracleTranscript (spartanProtocolSpec F pp) → Type :=
  fun _ => OracleVerifier.Output Unit OracleBundle.empty × Unit

/-- **A total output decoder.** It reads the prover's claim from its output, returns the output
witness `()` on every accepted run, and passes `()` to the extractor. With this decoder the game
calls the extractor on every accepting run. -/
def unitDecoder : Extractor.OutputDecoder (roles := oracleRoles)
    (protocol := spartanProtocolSpec F pp)
    (ProverOut := ProverOut)
    (OracleVerifier.Output Unit OracleBundle.empty) Unit :=
  { Extractor.OutputDecoder.unit (roles := oracleRoles) (protocol := spartanProtocolSpec F pp)
      (ProverOut := ProverOut) (StmtOut := OracleVerifier.Output Unit OracleBundle.empty) with
    claim := fun _ out => some out.1 }

/-- Run the straight-line extractor of Spartan on the instance and the transcript of the run
with the witness `w`. It draws no coins, and the handler `coins` is never asked. -/
def straightLineExtract (w : R1CS.Witness F pp.toSizeR1CS) : Option (List F) :=
  (simulateQ coins (spartanStraightLineExtractor F pp (DecodedWit := Unit)
    (x, encodeMatrices M) (run w).1 ()).run).map fun z => List.ofFn (z : Fin 2 → F)

-- The straight-line extractor returns the table of the first message on both runs: `(3, 9)` on
-- the honest run and `(3, 8)` on the run with the failing witness.
/-- info: (some [3, 9], some [3, 8]) -/
#guard_msgs in
#eval (straightLineExtract good, straightLineExtract bad)

/-! ### The expansion -/

example : spartan F pp = fun x =>
    (Choreo.attachWitness (witnessInterface F pp) x).bind (spartanAfterWitness F pp) :=
  rfl

example : spartanAfterWitness F pp = fun x =>
    ((residualSummand F pp).drawEqPoint 2 Unit x).bind fun c =>
      ((residualSummand F pp).eqWeighted.sumcheck ![0, 1] 2 Unit c).bind fun c =>
        (rowValues F pp c).bind fun c =>
          (batch F pp c).bind
            ((batchedSummand F pp).checkedSumcheck ![0, 1] (batchedFinalEval F pp) 2) :=
  rfl

/-! ### The security theorems -/

example : Choreo.PerfectlyComplete (spartan F pp) (r1csRelation F pp) Set.univ :=
  spartan_perfectlyComplete F pp

example : ∃ E : (Choreo.oracleVerifier (spartan F pp)).KnowledgeStateFunction
      (WitOut := Unit) (r1csRelation F pp) Set.univ,
    E.LocallyBounded ⟨Choreo.uniformDraw (spartanProtocolSpec F pp)⟩ (spartanError F pp) ∧
    ∀ stmt tr, E.extractAlong stmt tr () = some (spartanExtract tr) :=
  spartan_extractAlong F pp

example : (Choreo.oracleVerifier (spartan F pp)).rbrKnowledgeSoundness
    (WitOut := Unit) (r1csRelation F pp) Set.univ (spartanError F pp) :=
  spartan_rbrKnowledgeSoundness F pp

example : (Choreo.oracleVerifier (spartan F pp)).nonAdaptiveSoundness
    (.ofStateless ⟨Choreo.uniformDraw (spartanProtocolSpec F pp)⟩)
    (r1csRelation F pp).language Set.univ
    (((4 * pp.ℓ_m + 2 * pp.ℓ_n + 1 : ℝ≥0) / Fintype.card F : ℝ≥0) : ℝ≥0∞) :=
  spartan_nonAdaptiveSoundness F pp

/-- At this instance the soundness error is `(4 · 2 + 2 · 2 + 1) / 17 = 13 / 17`. -/
theorem error_eq :
    (((4 * pp.ℓ_m + 2 * pp.ℓ_n + 1 : ℝ≥0) / Fintype.card F : ℝ≥0) : ℝ≥0∞) = 13 / 17 := by
  rw [ZMod.card, ENNReal.coe_div (by norm_num)]
  norm_num

/-- The error `13 / 17` is below `1`. -/
example : (13 / 17 : ℝ≥0∞) < 1 := by
  rw [ENNReal.div_lt_iff (by norm_num) (by norm_num)]
  norm_num

/-- **Knowledge soundness at this instance**, with the total decoder `unitDecoder`, the
straight-line extractor and error `13 / 17`. The runs in which the verifier accepts and the
first-message table fails R1CS for the instance have probability at most `13 / 17`. -/
example : (Choreo.oracleVerifier (spartan F pp)).nonAdaptiveKnowledgeSoundnessWithExtractor
    (.ofStateless ⟨Choreo.uniformDraw (spartanProtocolSpec F pp)⟩)
    (r1csRelation F pp) Set.univ unitDecoder (spartanStraightLineExtractor F pp)
    (13 / 17) := by
  rw [← error_eq]
  exact spartan_nonAdaptiveKnowledgeSoundnessWithExtractor F pp unitDecoder

/-- The unit decoder gives the same error bound without requiring a prover claim. -/
example : (Choreo.oracleVerifier (spartan F pp)).nonAdaptiveKnowledgeSoundness
    (.ofStateless ⟨Choreo.uniformDraw (spartanProtocolSpec F pp)⟩)
    (r1csRelation F pp) Set.univ (Extractor.OutputDecoder.unit (ProverOut := ProverOut))
    (13 / 17) := by
  rw [← error_eq]
  exact spartan_nonAdaptiveKnowledgeSoundness F pp

-- The security theorems rest on the standard axioms only. The check accepts any subset of them.
run_cmd do
  for decl in [``Spartan.spartan_rbrKnowledgeSoundness, ``Spartan.spartan_extractAlong,
      ``Spartan.spartan_nonAdaptiveKnowledgeSoundness,
      ``Spartan.spartan_nonAdaptiveKnowledgeSoundnessWithExtractor] do
    for ax in ← Lean.collectAxioms decl do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax} in {decl}"

end Spartan.SpartanTest
