/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
import ArkLib.ProofSystem.Sumcheck.TableValues
import CompPoly.Fields.Binary.Tower.Concrete.Basis
import Mathlib.Algebra.Field.ZMod

/-!
# The table Sum-check with its final values check

These checks exercise `Sumcheck.TableFormula.finalValues` and `Sumcheck.TableFormula.sumcheck`
from `ArkLib.ProofSystem.Sumcheck.TableValues`.

* **The honest run.** Over `ZMod 7`, the product of the tables `[1, 2, 3, 4]` and `[2, 0, 1, 5]`
  has the weighted sum `4`. The honest prover, with the challenges `3` and `5`, makes the
  verifier accept. The output point is `(5, 3)` when the highest coordinate is bound first, and
  `(3, 5)` when the lowest one is. The output values are those of the tables at the point.
* **A false claim.** The claim `5` is rejected, for both orders.
* **No variable.** With `n = 0`, the whole protocol is the last message.
* **Characteristic two.** Over `GF(4)` with the nodes `0, 1, α`, the weighted sum is `0`, and the
  honest run accepts it and rejects `1`.
* **The final check is necessary.** At the final point, the check rejects a claim that differs
  from the summand and `finalValuesUnchecked` accepts it. The unchecked step is not knowledge
  sound for any error, from the module's theorem `final_unchecked_no_security`.

## Main definitions

* `loopChallenges`, `tableChallenges`: the challenge handlers of the rounds and of the whole
  protocol, which answer two given challenges.
* `runSumcheck`, `runFinal`, `runFinalUnchecked`: the honest runs of the whole protocol, of the
  last message and of the last message without the check.

## Main results

* The `#eval` checks of the runs.
* `final_unchecked_no_security_T₇`: the module's theorem on the instance.
* The module's theorems on the instance, with the degree bound as a hypothesis.

## References

* `ArkLib.ProofSystem.Sumcheck.TableValues`: the module under test.
* `ArkLibTest.ProofSystem.Sumcheck.TableFormula`: the instances and the checks of the claims.
-/

namespace Sumcheck.TableValuesTest

open scoped ENNReal NNReal
open CompPoly CMlPolynomialEval Interactive Interaction OracleComp OracleSpec Sumcheck
  TableFormula ConcreteBinaryTower
open Sumcheck.Impl.Representation (Message evaluate)

/-- The test field `ZMod 7`. -/
abbrev F := ZMod 7

/-- `7` is prime, which gives `ZMod 7` its field structure. -/
instance : Fact (Nat.Prime 7) := ⟨by decide⟩

/-! ### The challenge handlers -/

/-- The challenge handler of one round with the codec `C`, which answers `r`. -/
def roundChallenge {K : Type} [Field K] {d : ℕ} (C : Codec K d) (r : K)
    (c : ChallengeNode oracleRoles C.roundProtocolSpec) :
    Id (challengeSpec oracleRoles C.roundProtocolSpec c) :=
  match c with
  | ⟨.inl ⟨⟩, h⟩ => nomatch h
  | ⟨.inr ⟨_, .inl ⟨⟩⟩, _⟩ => pure r
  | ⟨.inr ⟨_, .inr ⟨⟨⟩, n⟩⟩, _⟩ => n.elim

/-- The challenge handler of the two rounds, which answers `r₀` and then `r₁`. -/
def loopChallenges {K : Type} [Field K] {d : ℕ} (C : Codec K d) (r₀ r₁ : K) :
    QueryImpl (challengeSpec oracleRoles (C.sumcheckProtocolSpec 2)) Id where
  toFun := combineDraw oracleRoles C.roundProtocolSpec _ (roundChallenge C r₀) fun _ =>
    combineDraw oracleRoles C.roundProtocolSpec _ (roundChallenge C r₁) fun _ c => nomatch c.val

/-- The last message has no challenge. -/
def noChallenge {K : Type} {m : ℕ} (c : ChallengeNode oracleRoles (valuesProtocolSpec K m)) :
    Id (challengeSpec oracleRoles (valuesProtocolSpec K m) c) :=
  match c with
  | ⟨.inl ⟨⟩, h⟩ => nomatch h
  | ⟨.inr ⟨_, n⟩, _⟩ => n.elim

/-- The challenge handler of the whole protocol with two rounds. -/
def tableChallenges {K : Type} [Field K] {d : ℕ} (m : ℕ) (C : Codec K d) (r₀ r₁ : K) :
    QueryImpl (challengeSpec oracleRoles (tableProtocolSpec C 2 m)) Id where
  toFun := combineDraw oracleRoles (C.sumcheckProtocolSpec 2) (fun _ => valuesProtocolSpec K m)
    (loopChallenges C r₀ r₁).toFun fun _ => noChallenge

/-- The challenge handler of the whole protocol with no round. -/
def noRoundChallenges {K : Type} [Field K] {d : ℕ} (m : ℕ) (C : Codec K d) :
    QueryImpl (challengeSpec oracleRoles (tableProtocolSpec C 0 m)) Id where
  toFun := combineDraw oracleRoles (C.sumcheckProtocolSpec 0) (fun _ => valuesProtocolSpec K m)
    (fun c => c.val.elim) fun _ => noChallenge

/-- The public coins, which the honest prover never reads. -/
def coins : QueryImpl unifSpec Id where
  toFun n := pure ⟨0, Nat.zero_lt_succ n⟩

/-! ### The instances -/

/-- The first table, `[1, 2, 3, 4]`. -/
def tab₀ : CMlPolynomialEval F 2 := #v[1, 2, 3, 4]

/-- The second table, `[2, 0, 1, 5]`. -/
def tab₁ : CMlPolynomialEval F 2 := #v[2, 0, 1, 5]

/-- **The product of two tables over `ZMod 7`**, with no public statement and no side data. -/
def T₇ : TableFormula F Unit OracleBundle.empty Unit 2 2 where
  tables _ _ _ i := if i = 0 then tab₀ else tab₁
  formula _ _ v := v[0] * v[1]

/-- The nodes `0, 1, 2` of `ZMod 7`. -/
def ν₇ : Fin 3 → F := ![0, 1, 2]

/-- The codec of the round messages: the coefficients. -/
abbrev C₇ : Codec F 2 := Codec.coeffs

/-- The side condition, which always holds. -/
abbrev triv {X W : Type} {In : OracleBundle} : X → In.Data → W → Prop := fun _ _ _ => True

/-- **Run the honest prover of the whole protocol** on the claim `t`, with the challenges `r₀` and
`r₁`. The point of the input statement is not read. -/
def runSumcheck (ord : BindOrder) (t r₀ r₁ : F) :=
  simulateQ (coins + (⟨(tableChallenges 2 C₇ r₀ r₁).toFun⟩ :
      QueryImpl (challengeSpec oracleRoles (tableProtocolSpec C₇ 2 2)) Id))
    ((Choreo.oracleReduction (T₇.sumcheck ord unitWeights ν₇ triv C₇)).runOutcome
      (t, ((), #v[0, 0])) () ())

-- The honest prover, with the claim `4` and the challenges `3` and `5`, is accepted. With the
-- highest coordinate bound first, the output point is `(5, 3)`, and the values are those of
-- the tables there.
/-- info: true -/
#guard_msgs in
#eval match (runSumcheck .highFirst 4 3 5).2.2 with
  | some (((), (z, v)), _) =>
    z == #v[5, 3] && v == T₇.values () () () #v[5, 3] &&
      T₇.formula () z v == T₇.summand () () () #v[5, 3]
  | none => false

-- With the lowest coordinate bound first, the output point is `(3, 5)`.
/-- info: true -/
#guard_msgs in
#eval match (runSumcheck .lowFirst 4 3 5).2.2 with
  | some (((), (z, v)), _) => z == #v[3, 5] && v == T₇.values () () () #v[3, 5]
  | none => false

-- The two orders read different values of the asymmetric tables.
/-- info: true -/
#guard_msgs in
#eval T₇.values () () () #v[5, 3] != T₇.values () () () #v[3, 5]

-- The false claim `5` is rejected by the first round, for both orders.
/-- info: true -/
#guard_msgs in
#eval (runSumcheck .highFirst 5 3 5).2.2.isNone && (runSumcheck .lowFirst 5 3 5).2.2.isNone

-- Over every claim and every pair of challenges, the verifier accepts exactly the true claim.
/-- info: true -/
#guard_msgs in
#eval [BindOrder.highFirst, .lowFirst].all fun ord =>
  (List.range 7).all fun t =>
    (List.range 7).all fun r₀ =>
      ((runSumcheck ord t r₀ 5).2.2.isSome == (t == 4))

/-! ### The last message alone -/

/-- **Run the last message** on the claim `t` at the point `z`. -/
def runFinal (t : F) (z : Vector F 2) :=
  simulateQ (coins + (⟨noChallenge⟩ :
      QueryImpl (challengeSpec oracleRoles (valuesProtocolSpec F 2)) Id))
    ((Choreo.oracleReduction T₇.finalValues).runOutcome (t, ((), z)) () ())

/-- **Run the last message without the check** on the claim `t` at the point `z`. -/
def runFinalUnchecked (t : F) (z : Vector F 2) :=
  simulateQ (coins + (⟨noChallenge⟩ :
      QueryImpl (challengeSpec oracleRoles (valuesProtocolSpec F 2)) Id))
    ((Choreo.oracleReduction T₇.finalValuesUnchecked).runOutcome (t, ((), z)) () ())

/-- The true final claim at the point `(5, 3)`: the summand there. -/
def tTrue : F := T₇.summand () () () #v[5, 3]

-- The last message accepts the true claim and rejects a false one.
/-- info: true -/
#guard_msgs in
#eval (runFinal tTrue #v[5, 3]).2.2.isSome && (runFinal (tTrue + 1) #v[5, 3]).2.2.isNone

-- **The final check is necessary.** Without it, the step accepts the false claim `tTrue + 1`,
-- and outputs the same point and values, which are the true ones of the tables. The false claim
-- is not the summand at the point, so no prover state puts it in the relation before the step.
/-- info: true -/
#guard_msgs in
#eval match (runFinalUnchecked (tTrue + 1) #v[5, 3]).2.2 with
  | some (((), (z, v)), _) =>
    z == #v[5, 3] && v == T₇.values () () () #v[5, 3] &&
      T₇.formula () z v != tTrue + 1
  | none => false

/-- The step with the check and the step without it have the same output on the true claim. -/
example : tTrue = T₇.summand () () () #v[5, 3] := rfl

/-- **Without the final check, the last message has no security at any error**, on this instance.
No prover state puts the claim `tTrue + 1` in the relation with no variable left, and the
side condition holds, so the unchecked step is not round-by-round knowledge sound for any sampler
and any error. -/
theorem final_unchecked_no_security_T₇
    (draw : QueryImpl (challengeSpec oracleRoles (valuesProtocolSpec F 2)) ProbComp)
    (ε : ChallengeNode oracleRoles (valuesProtocolSpec F 2) → ℝ≥0∞) :
    ¬ (Choreo.oracleVerifier T₇.finalValuesUnchecked).rbrKnowledgeSoundnessOfNodes
      (fun c (w : Unit) => (c, w) ∈ (T₇.family .highFirst unitWeights ν₇ triv).rel 0)
      (fun _ _ o (w : Unit) => (o, w) ∈ T₇.relOut triv) draw ε :=
  T₇.final_unchecked_no_security triv .highFirst unitWeights ν₇ (tTrue + 1) () #v[5, 3] ()
    (fun _ h => by
      have h : tTrue + 1 = tTrue := ((T₇.mem_rel_zero .highFirst unitWeights ν₇ triv _).mp h).2
      exact absurd h (by simp)) () trivial

/-! ### No variable -/

/-- **A table formula with no variable**: one table with the single entry `3`, and the summand
`v² + 1`. -/
def T₀ : TableFormula F Unit OracleBundle.empty Unit 0 1 where
  tables _ _ _ _ := #v[3]
  formula _ _ v := v[0] * v[0] + 1

/-- The codec of the round messages with no round. -/
abbrev C₀ : Codec F 1 := Codec.coeffs

/-- Run the honest prover of the whole protocol on the claim `t`, with no round. -/
def runNoRound (t : F) :=
  simulateQ (coins + (⟨(noRoundChallenges 1 C₀).toFun⟩ :
      QueryImpl (challengeSpec oracleRoles (tableProtocolSpec C₀ 0 1)) Id))
    ((Choreo.oracleReduction (T₀.sumcheck .highFirst unitWeights ![0, 1] triv C₀)).runOutcome
      (t, ((), #v[])) () ())

-- With no variable, the whole protocol is the last message: it accepts the claim `3`, the
-- summand `3² + 1 = 3`, and outputs the empty point and the value `3` of the table. It rejects
-- every other claim.
/-- info: true -/
#guard_msgs in
#eval
  (match (runNoRound 3).2.2 with
    | some (((), (z, v)), _) => z == #v[] && v == #v[3]
    | none => false) &&
  (List.range 7).all fun t => (runNoRound t).2.2.isSome == (t == 3)

/-! ### Characteristic two -/

/-- The field with four elements, as the first level of the binary tower. -/
abbrev GF4 := ConcreteBTField 1

/-- The generator `α` of `GF(4)`, with `α² = α + 1`. -/
abbrev α : GF4 := Z 1

/-- **The square of a table over `GF(4)`**, with the table `[1, α, α + 1, 0]`. -/
def T₄ : TableFormula GF4 Unit OracleBundle.empty Unit 2 1 where
  tables _ _ _ _ := #v[1, α, α + 1, 0]
  formula _ _ v := v[0] * v[0]

/-- The nodes `0, 1, α` of `GF(4)`. -/
def ν₄ : Fin 3 → GF4 := ![0, 1, α]

/-- The codec of the round messages over `GF(4)`. -/
abbrev C₄ : Codec GF4 2 := Codec.coeffs

/-- Run the honest prover of the whole protocol over `GF(4)` on the claim `t`, with the
challenges `α` and `α + 1`. -/
def runGf4 (ord : BindOrder) (t : GF4) :=
  simulateQ (coins + (⟨(tableChallenges 1 C₄ α (α + 1)).toFun⟩ :
      QueryImpl (challengeSpec oracleRoles (tableProtocolSpec C₄ 2 1)) Id))
    ((Choreo.oracleReduction (T₄.sumcheck ord unitWeights ν₄ triv C₄)).runOutcome
      (t, ((), #v[0, 0])) () ())

-- The weighted sum is `0`. The honest run accepts it, and rejects `1`, for both orders.
/-- info: true -/
#guard_msgs in
#eval [BindOrder.highFirst, .lowFirst].all fun ord =>
  (runGf4 ord 0).2.2.isSome && (runGf4 ord 1).2.2.isNone && (runGf4 ord α).2.2.isNone

-- The output point is `(α + 1, α)` for `highFirst` and `(α, α + 1)` for `lowFirst`.
/-- info: true -/
#guard_msgs in
#eval
  (match (runGf4 .highFirst 0).2.2 with
    | some (((), (z, _)), _) => z == #v[α + 1, α]
    | none => false) &&
  (match (runGf4 .lowFirst 0).2.2 with
    | some (((), (z, _)), _) => z == #v[α, α + 1]
    | none => false)

/-! ### The theorems of the module, applied -/

/-- **Completeness of the whole protocol on the product instance**, from the degree bound, for
both orders. -/
example (hV : ∀ x o w, IndividualDegreeLE (T₇.summand x o w) 2) (ord : BindOrder) :
    Choreo.PerfectlyComplete (T₇.sumcheck ord unitWeights ν₇ triv C₇)
      (T₇.relIn unitWeights triv) (T₇.relOut triv) :=
  T₇.sumcheck_perfectlyComplete ord unitWeights ν₇ triv C₇ hV (by decide)
    fun _ _ _ => Codec.coeffs_lawful _

/-- **Knowledge soundness of the whole protocol on the product instance**, with the prover state
a subsingleton, from the degree bound. -/
example (hV : ∀ x o w, IndividualDegreeLE (T₇.summand x o w) 2) (ord : BindOrder) :
    (Choreo.oracleVerifier (T₇.sumcheck ord unitWeights ν₇ triv C₇)).rbrKnowledgeSoundnessOfNodes
      (fun c (w : Unit) => (c, w) ∈ T₇.relIn unitWeights triv)
      (fun _ _ o (w : Unit) => (o, w) ∈ T₇.relOut triv)
      ⟨Choreo.uniformDraw (tableProtocolSpec C₇ 2 2)⟩ (tableRbrError C₇) :=
  T₇.sumcheck_rbrKnowledgeSoundness ord unitWeights ν₇ triv C₇ hV (by decide)

/-- **The extractor of the whole protocol keeps the prover state**: with no state to carry, it
returns the unit. -/
example (stmt : (F × (Unit × Vector F 2)) × OracleBundle.empty.Data)
    (tr : OracleTranscript (tableProtocolSpec C₇ 2 2)) :
    (T₇.sumcheckKnowledgeStateFunction .highFirst unitWeights ν₇ triv C₇).extractAlong stmt tr
      () = some () :=
  T₇.sumcheckKnowledgeStateFunction_extractAlong .highFirst unitWeights ν₇ triv C₇ stmt tr ()

/-! ### Axioms of the checked theorems -/

/--
info: 'Sumcheck.TableFormula.eval_finalValues' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Sumcheck.TableFormula.eval_finalValues

/--
info: 'Sumcheck.TableFormula.eval_finalValuesUnchecked' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Sumcheck.TableFormula.eval_finalValuesUnchecked

/--
info: 'Sumcheck.TableFormula.sumcheck_perfectlyComplete' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Sumcheck.TableFormula.sumcheck_perfectlyComplete

/--
info: 'Sumcheck.TableFormula.sumcheck_rbrKnowledgeSoundness' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Sumcheck.TableFormula.sumcheck_rbrKnowledgeSoundness

/--
info: 'Sumcheck.TableFormula.final_unchecked_no_security' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Sumcheck.TableFormula.final_unchecked_no_security

/--
info: 'Sumcheck.TableValuesTest.final_unchecked_no_security_T₇' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Sumcheck.TableValuesTest.final_unchecked_no_security_T₇

/--
info: 'Sumcheck.TableFormula.finalValues_perfectlyComplete' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Sumcheck.TableFormula.finalValues_perfectlyComplete

/--
info: 'Sumcheck.TableFormula.finalValues_rbrKnowledgeSoundness' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Sumcheck.TableFormula.finalValues_rbrKnowledgeSoundness

/--
info: 'Sumcheck.TableFormula.finalValues_knowledgeStateFunction_extractAlong' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Sumcheck.TableFormula.finalValues_knowledgeStateFunction_extractAlong

/--
info: 'Sumcheck.TableFormula.sumcheck_completeness' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Sumcheck.TableFormula.sumcheck_completeness

/--
info: 'Sumcheck.TableFormula.sumcheckKnowledgeStateFunction_extractAlong' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Sumcheck.TableFormula.sumcheckKnowledgeStateFunction_extractAlong

/--
info: 'Sumcheck.TableFormula.sumcheckKnowledgeStateFunction_locallyBounded' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Sumcheck.TableFormula.sumcheckKnowledgeStateFunction_locallyBounded

/--
info: 'Sumcheck.TableFormula.tableRbrError_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Sumcheck.TableFormula.tableRbrError_le

/--
info: 'Sumcheck.TableFormula.sum_challengeNodesOn_tableRbrError_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Sumcheck.TableFormula.sum_challengeNodesOn_tableRbrError_le

end Sumcheck.TableValuesTest
