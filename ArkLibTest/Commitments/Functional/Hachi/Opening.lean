/-
Copyright (c) 2024-2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pablo Martín Vinuelas, Quang Dao
-/
import ArkLib.Commitments.Functional.Hachi.Params
import ArkLib.Commitments.Functional.Hachi.Concrete
import ArkLib.Commitments.FunctionalCommitment.FixedChallenges

/-!
# The native nonrecursive Hachi opening at toy parameters

These checks run the composed plain script `hachiOpening` at the toy parameters of
`scripts/HachiRuntime.lean` (`q = 7`, `α = 0`, `b = bZero = 3`, `τ = 1`, `M + 1 = 4`, `m₁ = 3`)
and check that the verifier accepts the honest opening and rejects a wrong claim. They also
instantiate the completeness theorems at these parameters and at the `ℓ = 30` profile, and check
that every link's completeness theorem depends only on the standard axioms.
-/

-- `DecidableEq K.TCom` and `BEq K.TCom` resolve only when the projection `K.TCom` reduces past
-- `nonrecursiveLiftCom`, which needs default transparency. As in `scripts/HachiRuntime.lean`.
set_option backward.isDefEq.respectTransparency false

namespace HachiOpeningTest

open OracleSpec OracleComp CompPoly ArkLib.Lattices Interactive
open ArkLib.Lattices.Ajtai ArkLib.Lattices.Ajtai.InnerOuter
open ArkLib.Lattices.CyclotomicModulus

/-! ## Toy parameters -/

abbrev Q : ℕ := 7
instance : Fact (Nat.Prime Q) := ⟨by decide⟩
abbrev A : ℕ := 0
abbrev Rng := Rq 𝓜(Q, A)
abbrev Fld := ZMod Q
abbrev B : ℕ := 3
abbrev Dg : ℕ := Nat.clog B Q
abbrev IR : ℕ := 1
abbrev OR : ℕ := 1
abbrev DR : ℕ := 1
abbrev Mm : ℕ := 0
abbrev Rr : ℕ := 0
abbrev MM : ℕ := 3
abbrev M1 : ℕ := 3
abbrev W : ℕ := 1
abbrev Tau : ℕ := 1
abbrev ZB : ℕ := 1
abbrev Mu : ℕ := rlinCols IR Dg Dg Tau Mm Rr
abbrev Nn : ℕ := rlinRows IR OR DR

/-- The honest range parameters `b = bZero = 3`, `γ = 2`. -/
def P : HonestRangeParams Q where
  b := B; γ := 2; bZero := 3
  hb := by decide
  hbq := by decide
  hbγ := by decide
  hγZero := by decide
  hbZero := by decide
  hbZeroq := by decide
  hbZeroγ := by decide

theorem hcapToy : ZB ≤ balancedDigitCapacity P.b Tau := by
  norm_num [ZB, balancedDigitCapacity, digitOnesValue, P, B, Tau]

theorem hzbToy : 2 ^ Rr * W * (P.b / 2) ≤ ZB := by
  norm_num [ZB, Rr, W, P, B]

theorem hdToy : 0 < 𝓜(Q, A).φ.natDegree := by simp

/-- `δ = ⌈log₃ 7⌉ = 2`. -/
theorem clog_three_seven : Nat.clog 3 7 = 2 := by
  have hb : (1 : ℕ) < 3 := by norm_num
  have h1 : Nat.clog 3 7 ≤ 2 := (Nat.clog_le_iff_le_pow hb).mpr (by norm_num)
  have h2 : ¬ Nat.clog 3 7 ≤ 1 := fun h =>
    absurd ((Nat.clog_le_iff_le_pow hb).mp h) (by norm_num)
  omega

/-- The sum-check cube covers the digit-committed table: `16 ≤ 2⁴`. -/
theorem cubeCoversTable :
    (Mu + Nn * rhoDigitCount Q P.bZero) * 𝓜(Q, A).φ.natDegree ≤ 2 ^ (MM + 1) := by
  have hd : 𝓜(Q, A).φ.natDegree = 1 := by simp
  simp [Mu, Nn, rlinCols, rlinRows, rhoDigitCount, Dg, P, IR, OR, DR, clog_three_seven, hd, MM]

/-- The zero-check's row cube covers the five `R^lin` rows. -/
theorem rowsCoverRlin : Nn ≤ 2 ^ M1 := by
  simp [Nn, rlinRows, IR, OR, DR, M1]

def rr (a b : ℕ) : Rng := Rq.mk _ (CPolynomial.ofArray #[(a : ZMod Q), (b : ZMod Q)])

def pp : Hachi.PublicParamsD 𝓜(Q, A) IR (2 ^ Mm) Dg OR (2 ^ Rr) Dg DR where
  innerMatrix := fun _ j => rr (j.val + 1) (j.val + 2)
  outerMatrix := fun _ j => rr (j.val + 2) 1
  dMatrix := fun _ j => rr 1 (j.val + 1)

def dMat : Ajtai.Simple.PublicParams 𝓜(Q, A) DR (Mu + Nn * rhoDigitCount Q P.bZero) :=
  fun _ j => rr (j.val + 1) (j.val * 2 + 1)

abbrev K : LiftCom (LiftedWitness 𝓜(Q, A) Mu Nn) (liftShort 𝓜(Q, A) P.γ P.bZero) :=
  nonrecursiveLiftCom (α := A) (innerRows := IR) (outerRows := OR) (dRows := DR)
    (m := Mm) (r := Rr) P dMat

def toyPoly : CMlPolynomial Rng (Rr + Mm) :=
  CMlPolynomial.mk _ (Vector.ofFn (fun i : Fin (2 ^ (Rr + Mm)) => rr (i.val + 1) 1))

def cd := commit (α := A) B (by decide) pp toyPoly

def query : Vector Rng (Rr + Mm) := #v[]

def stmtIn : CommitInputStatement Q A OR Mm Rr :=
  (cd.1, ⟨query, CMlPolynomial.eval toyPoly query⟩)

def stmtWrong : CommitInputStatement Q A OR Mm Rr :=
  (cd.1, ⟨query, CMlPolynomial.eval toyPoly query + 1⟩)

def witIn : CommitInputWitness B Q A IR Mm Rr := (toyPoly, cd.2)

/-! ## Fixed challenges -/

theorem l1Norm_zero_toy : Rq.l1Norm 𝓜(Q, A) 0 = 0 := by
  simp only [Rq.l1Norm, Rq.zero_val]
  refine Finset.sum_eq_zero (fun x _ => ?_)
  rw [CPolynomial.coeff_zero]
  simp

instance : Inhabited (ShortChallenge 𝓜(Q, A) W) := ⟨⟨0, by rw [l1Norm_zero_toy]; omega⟩⟩

/-- Field challenges are fixed to `3`: at `0` the zero-check's combinations collapse. -/
local instance (priority := high) instInhabitedFld : Inhabited Fld := ⟨3⟩

abbrev openingSpec : ProtocolSpec :=
  hachiOpeningProtocolSpec Fld 𝓜(Q, A) DR W Rr K.TCom MM M1 P.bZero Mu Nn

open FunctionalCommitment in
instance instFixedOpening : HasFixedChallenges openingSpec :=
  letI : HasFixedChallenges (quadEvalSpec 𝓜(Q, A) DR W Rr) := inferInstance
  letI : HasFixedChallenges (RingSwitching.Lift.liftSpec K.TCom Fld) := inferInstance
  letI : HasFixedChallenges (nestedZeroCheckProtocolSpec Fld (MM + 1) M1) := inferInstance
  letI : HasFixedChallenges (nestedSumcheckProtocolSpec Fld P.bZero MM) := inferInstance
  letI hE : HasFixedChallenges (endPieceProtocolSpec (LiftedWitness 𝓜(Q, A) Mu Nn)) :=
    inferInstance
  HasFixedChallenges.append _ _ (h₂ := fun _ =>
  HasFixedChallenges.append _ _ (h₂ := fun _ =>
  HasFixedChallenges.append _ _ (h₂ := fun _ =>
  HasFixedChallenges.append _ _ (h₂ := fun _ =>
  HasFixedChallenges.append _ _ (h₂ := fun _ =>
  HasFixedChallenges.append _ _ (h₂ := fun _ =>
  HasFixedChallenges.append _ _ (h₂ := fun _ =>
  HasFixedChallenges.append _ _ (h₂ := fun _ => hE))))))))

/-! ## The composed opening -/

def opening : Choreo.PlainScript (CommitInputStatement Q A OR Mm Rr) Unit openingSpec
    (CommitInputWitness P.b Q A IR Mm Rr) Unit :=
  hachiOpening (F := Fld) (ω := W) (M := MM) (m₁ := M1)
    (α := A) (innerRows := IR) (outerRows := OR) (dRows := DR) (m := Mm) (r := Rr)
    (τ := Tau) (zBound := ZB)
    P pp hcapToy K hdToy (RingHom.id (ZMod Q))

def unifIdImpl : QueryImpl unifSpec Id where
  toFun n := Fin.last n

/-- The verifier's verdict on a joint run with the honest witness. -/
def verdictOn (stmt : CommitInputStatement Q A OR Mm Rr) : Option (Unit × Unit) :=
  (Id.run (simulateQ (unifIdImpl + FunctionalCommitment.fixedChallengeImpl openingSpec)
    (Choreo.jointRun opening stmt () witIn))).2.2

-- The verifier accepts the honest opening.
/-- info: true -/
#guard_msgs in
#eval (verdictOn stmtIn).isSome

-- The verifier rejects the claim `f(x) + 1`.
/-- info: true -/
#guard_msgs in
#eval (verdictOn stmtWrong).isNone

/-- The honest toy statement is in the input relation of `hachiOpening_perfectlyComplete`. -/
theorem honest_mem_relCommitInput :
    ((stmtIn, ()), witIn) ∈ plainRel (relCommitInput P.b P.hb pp) :=
  ⟨rfl, rfl⟩

/-- **Completeness at the toy parameters.** Every hypothesis of `hachiOpening_perfectlyComplete`
is discharged by the facts above. -/
example : Choreo.PerfectlyComplete opening (plainRel (relCommitInput P.b P.hb pp)) Set.univ :=
  hachiOpening_perfectlyComplete P pp hcapToy hzbToy K hdToy (RingHom.id (ZMod Q))
    cubeCoversTable (by decide)

/-! ## Completeness at the `ℓ = 30` profile -/

open HachiParams in
/-- The native `QuadEval` link at the `ℓ = 30` profile, at `βSq = betaSq` and `κ = 2ω`. -/
example {innerRows outerRows dRows : ℕ}
    (pp : Hachi.PublicParamsD 𝓜(hachiQ, hachiAlpha) innerRows (2 ^ hachiM) hachiDelta outerRows
      (2 ^ hachiR) hachiDelta dRows) :
    Choreo.PerfectlyComplete
      (quadEval (ω := hachiOmega) 𝓜(hachiQ, hachiAlpha) pp
        (balancedZmodDigitDecomposition hachiB hachiDelta one_lt_hachiB q_le_sixteen_pow_delta)
        (boundedBalancedZmodDigitDecomposition hachiB hachiTau honestZBound
          honestZBound_le_capacity))
      (plainRel (relInMsgShort 𝓜(hachiQ, hachiAlpha) pp (hachiB : ZMod hachiQ)
        betaSq params.γ (2 * hachiOmega) (hachiB / 2)))
      (plainRel (relOut (zDigits := hachiTau) 𝓜(hachiQ, hachiAlpha) pp (hachiB : ZMod hachiQ)
        hachiOmega params.γ)) :=
  quadEval_perfectlyComplete_atProfile pp

open HachiParams in
/-- The native `QuadEval` link at the `ℓ = 30` profile in the paper-exact reading: the honest
output lies in `paperRelOut`, whose range checks use the box `S₁₆ = [-8, 7]`. -/
example {innerRows outerRows dRows : ℕ}
    (pp : Hachi.PublicParamsD 𝓜(hachiQ, hachiAlpha) innerRows (2 ^ hachiM) hachiDelta outerRows
      (2 ^ hachiR) hachiDelta dRows) :
    Choreo.PerfectlyComplete
      (quadEval (ω := hachiOmega) 𝓜(hachiQ, hachiAlpha) pp
        (balancedZmodDigitDecomposition hachiB hachiDelta one_lt_hachiB q_le_sixteen_pow_delta)
        (boundedBalancedZmodDigitDecomposition hachiB hachiTau honestZBound
          honestZBound_le_capacity))
      (plainRel (relInBoxMsgShort 𝓜(hachiQ, hachiAlpha) pp (hachiB : ZMod hachiQ)
        betaSq params.γ (2 * hachiOmega) hachiB (hachiB / 2)))
      (plainRel (paperRelOut (zDigits := hachiTau) 𝓜(hachiQ, hachiAlpha) pp
        (hachiB : ZMod hachiQ) hachiOmega hachiB)) :=
  quadEval_perfectlyComplete_atProfile_paperRelOut pp

/-! ## Axioms of the link theorems -/

/--
info: 'ArkLib.Lattices.Ajtai.InnerOuter.commitInput_perfectlyComplete' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms commitInput_perfectlyComplete

/--
info: 'ArkLib.Lattices.Ajtai.InnerOuter.quadEvalBridge_perfectlyComplete' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms quadEvalBridge_perfectlyComplete

/--
info: 'ArkLib.Lattices.Ajtai.InnerOuter.quadEval_perfectlyComplete' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms quadEval_perfectlyComplete

/--
info:
'ArkLib.Lattices.Ajtai.InnerOuter.quadEvalBridge_perfectlyComplete_msgShort'
depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms quadEvalBridge_perfectlyComplete_msgShort

/--
info: 'ArkLib.Lattices.Ajtai.InnerOuter.quadEval_perfectlyComplete_paperRelOut' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms quadEval_perfectlyComplete_paperRelOut

/--
info:
'ArkLib.Lattices.Ajtai.InnerOuter.quadEval_perfectlyComplete_boundedBalancedDigits_paperRelOut'
depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms quadEval_perfectlyComplete_boundedBalancedDigits_paperRelOut

/--
info: 'ArkLib.Lattices.Ajtai.InnerOuter.rlin_perfectlyComplete' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms rlin_perfectlyComplete

/--
info: 'RingSwitching.Lift.lift_perfectlyComplete' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms RingSwitching.Lift.lift_perfectlyComplete

/--
info: 'ArkLib.Lattices.Ajtai.InnerOuter.cyclotomicLift_perfectlyComplete' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms cyclotomicLift_perfectlyComplete

/--
info: 'ArkLib.Lattices.Ajtai.InnerOuter.batchingBridge_perfectlyComplete' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms batchingBridge_perfectlyComplete

/--
info: 'ArkLib.Lattices.Ajtai.InnerOuter.nestedZeroCheck_perfectlyComplete' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms nestedZeroCheck_perfectlyComplete

/--
info: 'ArkLib.Lattices.Ajtai.InnerOuter.sumcheckBridge_perfectlyComplete' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms sumcheckBridge_perfectlyComplete

/--
info: 'ArkLib.Lattices.Ajtai.InnerOuter.sumcheckRound_perfectlyComplete' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms sumcheckRound_perfectlyComplete

/--
info: 'ArkLib.Lattices.Ajtai.InnerOuter.finalEval_perfectlyComplete' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms finalEval_perfectlyComplete

/--
info: 'ArkLib.Lattices.Ajtai.InnerOuter.nestedSumcheck_perfectlyComplete' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms nestedSumcheck_perfectlyComplete

/--
info: 'ArkLib.Lattices.Ajtai.InnerOuter.endPieceReveal_perfectlyComplete' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms endPieceReveal_perfectlyComplete

/--
info: 'ArkLib.Lattices.Ajtai.InnerOuter.hachiOpening_perfectlyComplete' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms hachiOpening_perfectlyComplete

/--
info: 'ArkLib.Lattices.Ajtai.InnerOuter.hachiCommitment_fixedOracleCorrectness' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms hachiCommitment_fixedOracleCorrectness

/--
info: 'ArkLib.Lattices.Ajtai.InnerOuter.hachiCommitment_correctness' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms hachiCommitment_correctness

/--
info: 'ArkLib.Lattices.Ajtai.InnerOuter.hachiCommitmentConcrete_fixedOracleCorrectness'
depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms hachiCommitmentConcrete_fixedOracleCorrectness

end HachiOpeningTest
