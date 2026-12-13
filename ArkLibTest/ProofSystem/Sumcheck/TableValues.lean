/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
import ArkLib.ProofSystem.Sumcheck.TableValues
import ArkLibTest.ProofSystem.Sumcheck.TableFormula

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
* **The composed theorems, closed.** On the one-variable table `[0, 1]`, the degree bound is
  proved (`affine_degree`), and completeness and knowledge soundness of the whole protocol apply
  with no hypothesis left, so the hypotheses of the composed theorems are satisfiable.
* **A custom output.** On the table with no variable, the last message with the output map that
  returns the values is complete for the relation that requires them to be the entries of the
  constant table.
* **Characteristic two.** Over `GF(4)` with the nodes `0, 1, α`, the weighted sum is `0`, and the
  honest run accepts it and rejects `1`.
* **Equality weights.** With the weights of the point `(2, 3)`, the weighted sum of the same
  product is `3`. The verifier accepts the target `3` and rejects every other target, in both
  orders, and the output point and values are those of the unit weights.
* **A challenge-dependent invariant.** On the one-variable zero table of `TableFormulaTest`, the
  invariant `invR` is false before the challenge and says that the challenge was `0` after it.
  `sumcheckWith`, with the output `(point, values)`, accepts every challenge, but its output is in
  the output relation only for the challenge `0`. The module's soundness theorem applies, with the
  soundness of the family from `TableFormulaTest`.
* **The final check is necessary.** At the final point, the check rejects a claim that differs
  from the summand and `finalValuesUnchecked` accepts it. The unchecked step is not knowledge
  sound for any error, from the module's theorem `final_unchecked_no_security`.

## Main definitions

* `loopChallenges`, `tableChallenges`: the challenge handlers of the rounds and of the whole
  protocol, which answer two given challenges.
* `runSumcheck`, `runFinal`, `runFinalUnchecked`: the honest runs of the whole protocol with given
  weights, of the last message and of the last message without the check.
* `wtEq`: the equality weights of the point `(2, 3)`.
* `affine`, `affine_degree`: the one-variable table `[0, 1]` and the proof of its degree bound.
* `oneRoundChallenges`, `runInv`: the challenge handler and the honest run of `sumcheckWith` with
  one round, on the zero table with the invariant `invR`.
* `out₁`, `relOut₁`: the output map and the output relation of that run.

## Main results

* The `#eval` checks of the runs.
* `final_unchecked_no_security_T₇`: the module's theorem on the instance.
* `hreflect₁`: the output relation `relOut₁` satisfies the hypothesis of `final_reflect_inv`.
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

open Sumcheck.TableFormulaTest (F T₇ ν₇ T₀ GF4 α T₄ ν₄)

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

/-- The codec of the round messages: the coefficients. -/
abbrev C₇ : Codec F 2 := Codec.coeffs

/-- The side condition, which always holds. -/
abbrev triv {X W : Type} {In : OracleBundle} : X → In.Data → W → Prop := fun _ _ _ => True

/-- **Run the honest prover of the whole protocol** with the weights `wt` on the claim `t`, with
the challenges `r₀` and `r₁`. The input point is unused. -/
def runSumcheck (ord : BindOrder) (wt : CoordWeights F Unit 2) (t r₀ r₁ : F) :=
  simulateQ (coins + (⟨(tableChallenges 2 C₇ r₀ r₁).toFun⟩ :
      QueryImpl (challengeSpec oracleRoles (tableProtocolSpec C₇ 2 2)) Id))
    ((Choreo.oracleReduction (T₇.sumcheck ord wt ν₇ triv C₇)).runOutcome
      (t, ((), #v[0, 0])) () ())

-- The honest prover, with the claim `4` and the challenges `3` and `5`, is accepted. With the
-- highest coordinate bound first, the output point is `(5, 3)`, and the values are those of
-- the tables there.
/-- info: true -/
#guard_msgs in
#eval match (runSumcheck .highFirst unitWeights 4 3 5).2.2 with
  | some (((), (z, v)), _) =>
    z == #v[5, 3] && v == T₇.values () () () #v[5, 3] &&
      T₇.formula () z v == T₇.summand () () () #v[5, 3]
  | none => false

-- With the lowest coordinate bound first, the output point is `(3, 5)`.
/-- info: true -/
#guard_msgs in
#eval match (runSumcheck .lowFirst unitWeights 4 3 5).2.2 with
  | some (((), (z, v)), _) => z == #v[3, 5] && v == T₇.values () () () #v[3, 5]
  | none => false

-- The two orders read different values of the asymmetric tables.
/-- info: true -/
#guard_msgs in
#eval T₇.values () () () #v[5, 3] != T₇.values () () () #v[3, 5]

-- The false claim `5` is rejected by the first round, for both orders.
/-- info: true -/
#guard_msgs in
#eval (runSumcheck .highFirst unitWeights 5 3 5).2.2.isNone &&
  (runSumcheck .lowFirst unitWeights 5 3 5).2.2.isNone

-- Over every claim and every pair of challenges, the verifier accepts exactly the true claim.
/-- info: true -/
#guard_msgs in
#eval [BindOrder.highFirst, .lowFirst].all fun ord =>
  (List.range 7).all fun t =>
    (List.range 7).all fun r₀ =>
      (List.range 7).all fun r₁ =>
        ((runSumcheck ord unitWeights t r₀ r₁).2.2.isSome == (t == 4))

/-! ### Equality weights -/

/-- **The equality weights of the point `(2, 3)`**: the weights `(1 - 2, 2)` and `(1 - 3, 3)` of the
two coordinates. -/
def wtEq : CoordWeights F Unit 2 := eqWeights fun _ => #v[2, 3]

-- The weighted sum of the product, against the equality weights of `(2, 3)`, is `3`. The honest
-- run accepts the target `3` and rejects the target `4`, in both orders.
/-- info: true -/
#guard_msgs in
#eval [BindOrder.highFirst, .lowFirst].all fun ord =>
  (runSumcheck ord wtEq 3 3 5).2.2.isSome && (runSumcheck ord wtEq 4 3 5).2.2.isNone

-- Over every target and every pair of challenges, the verifier accepts exactly the target `3`.
/-- info: true -/
#guard_msgs in
#eval [BindOrder.highFirst, .lowFirst].all fun ord =>
  (List.range 7).all fun t =>
    (List.range 7).all fun r₀ =>
      (List.range 7).all fun r₁ =>
        ((runSumcheck ord wtEq t r₀ r₁).2.2.isSome == (t == 3))

-- The output point and values are those of the plain run, in both orders: the weights change the
-- claim and not the point.
/-- info: true -/
#guard_msgs in
#eval
  (match (runSumcheck .highFirst wtEq 3 3 5).2.2 with
    | some (((), (z, v)), _) => z == #v[5, 3] && v == T₇.values () () () #v[5, 3]
    | none => false) &&
  (match (runSumcheck .lowFirst wtEq 3 3 5).2.2 with
    | some (((), (z, v)), _) => z == #v[3, 5] && v == T₇.values () () () #v[3, 5]
    | none => false)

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

-- On the true claim, the step with the check and the step without it accept, and output the same
-- point and the same values, which are the values of the tables at the point.
/-- info: true -/
#guard_msgs in
#eval match (runFinal tTrue #v[5, 3]).2.2, (runFinalUnchecked tTrue #v[5, 3]).2.2 with
  | some (((), (z, v)), _), some (((), (z', v')), _) =>
    z == #v[5, 3] && z == z' && v == v' && v == T₇.values () () () #v[5, 3]
  | _, _ => false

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

/-- **Completeness of the last message with a custom output**, on the table with no variable. The
output map returns just the values, and the output relation requires them to equal the entries
`[3]` of the constant table. The invariant is `True`. -/
example :
    Choreo.PerfectlyComplete (T₀.finalValuesWith fun _ v => v)
      ((T₀.familyInv .highFirst unitWeights ![0, 1] fun _ _ _ _ => True).rel 0)
      {p : (Vector F 1 × OracleBundle.empty.Data) × Unit | p.1.1 = #v[3]} :=
  T₀.finalValuesWith_perfectlyComplete .highFirst unitWeights ![0, 1] _ _ _ fun _ _ _ _ => rfl

/-! ### Characteristic two -/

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

/-! ### A challenge-dependent invariant -/

/-- The codec of the round message with one variable. -/
abbrev C₁ : Codec F 1 := Codec.coeffs

/-- The challenge handler of the whole protocol with one round, which answers `r`. -/
def oneRoundChallenges {K : Type} [Field K] {d : ℕ} (m : ℕ) (C : Codec K d) (r : K) :
    QueryImpl (challengeSpec oracleRoles (tableProtocolSpec C 1 m)) Id where
  toFun := combineDraw oracleRoles (C.sumcheckProtocolSpec 1) (fun _ => valuesProtocolSpec K m)
    (combineDraw oracleRoles C.roundProtocolSpec _ (roundChallenge C r) fun _ c => nomatch c.val)
    fun _ => noChallenge

/-- **The output of the last message**: the point and the values. -/
def out₁ : F × (Unit × Vector F 1) → Vector F 1 → Vector F 1 × Vector F 1 :=
  fun s v => (s.2.2, v)

/-- **The output relation**: the point is `0`, as the invariant `invR` says, and the values are
those of the zero table at the point. -/
def relOut₁ : Set (((Vector F 1 × Vector F 1) × OracleBundle.empty.Data) × Unit) :=
  {p | p.1.1.1[0] = 0 ∧ TableFormulaTest.T₁.values () p.1.2 p.2 p.1.1.1 = p.1.1.2}

/-- **The output relation reflects the terminal invariant**: an output in `relOut₁` carries the true
values and the invariant `invR` at the point, which is the hypothesis of `final_reflect_inv`. -/
theorem hreflect₁ : ∀ (s : F × (Unit × Vector F 1)) (o : OracleBundle.empty.Data) (w : Unit)
    (v : Vector F 1), ((out₁ s v, o), w) ∈ relOut₁ →
      TableFormulaTest.T₁.values s.2.1 o w s.2.2 = v ∧ TableFormulaTest.invR 0 s.2 o w :=
  fun _ _ _ _ h => ⟨h.2, h.1⟩

/-- **Run the honest prover of `sumcheckWith`** on the zero table with the invariant `invR`, with
the target `0` and the challenge `r`. -/
def runInv (r : F) :=
  simulateQ (coins + (⟨(oneRoundChallenges 1 C₁ r).toFun⟩ :
      QueryImpl (challengeSpec oracleRoles (tableProtocolSpec C₁ 1 1)) Id))
    ((Choreo.oracleReduction
      (TableFormulaTest.T₁.sumcheckWith .highFirst unitWeights TableFormulaTest.ν₁
        TableFormulaTest.invR C₁ out₁)).runOutcome (0, ((), #v[0])) () ())

-- The verifier accepts every challenge, and outputs the point `(r)` and the value `0`. The check
-- on the point is the invariant, which only the challenge `0` meets.
/-- info: true -/
#guard_msgs in
#eval (List.range 7).all fun r =>
  match (runInv r).2.2 with
  | some ((z, v), _) => z == #v[(r : F)] && v == #v[0] && ((z[0] == 0) == (r == 0))
  | none => false

-- Extraction keeps the prover state whether or not the challenge restores the invariant.
/-- info: true -/
#guard_msgs in
#eval (List.range 7).all fun r =>
  let ks := TableFormulaTest.T₁.sumcheckWithKnowledgeStateFunction .highFirst unitWeights
    TableFormulaTest.ν₁ TableFormulaTest.invR C₁ out₁ relOut₁ hreflect₁
  ks.extractAlong ((0, ((), #v[0])), ()) (runInv r).1 () == some ()

/-- The output of the challenge `0` is in the output relation. -/
example : (((#v[(0 : F)], #v[(0 : F)]), ()), ()) ∈ relOut₁ := ⟨rfl, rfl⟩

/-- The output of the challenge `1` is not in the output relation, although the values are the
true ones of the table at the point. -/
example : (((#v[(1 : F)], #v[(0 : F)]), ()), ()) ∉ relOut₁ := fun h => by
  have h := h.1
  revert h
  decide

/-- **Knowledge soundness of `sumcheckWith` on the zero table**, from the degree bound. The
invariant `invR` reads the challenge, so no fixed side condition expresses it, and the family is
sound by `TableFormulaTest.Φ₁_sound`. -/
example (hV : ∀ x o w, IndividualDegreeLE (TableFormulaTest.T₁.summand x o w) 1) :
    (Choreo.oracleVerifier (TableFormulaTest.T₁.sumcheckWith .highFirst unitWeights
      TableFormulaTest.ν₁ TableFormulaTest.invR C₁ out₁)).rbrKnowledgeSoundnessOfNodes
      (fun c (w : Unit) => (c, w) ∈ TableFormulaTest.T₁.relInInv unitWeights TableFormulaTest.invR)
      (fun _ _ o (w : Unit) => (o, w) ∈ relOut₁)
      ⟨Choreo.uniformDraw (tableProtocolSpec C₁ 1 1)⟩ (tableRbrError C₁) :=
  TableFormulaTest.T₁.sumcheckWith_rbrKnowledgeSoundness .highFirst unitWeights
    TableFormulaTest.ν₁ TableFormulaTest.invR C₁ out₁ relOut₁ hreflect₁ hV (by decide)
    TableFormulaTest.Φ₁_sound

/-- **Knowledge soundness of the last message with the output map `out₁`**, for the same
invariant. -/
example :
    (Choreo.oracleVerifier (TableFormulaTest.T₁.finalValuesWith out₁)).rbrKnowledgeSoundnessOfNodes
      (fun c (w : Unit) => (c, w) ∈
        (TableFormulaTest.T₁.familyInv .highFirst unitWeights TableFormulaTest.ν₁
          TableFormulaTest.invR).rel 0)
      (fun _ _ o (w : Unit) => (o, w) ∈ relOut₁)
      ⟨Choreo.uniformDraw (valuesProtocolSpec F 1)⟩ (fun _ => 0) :=
  TableFormulaTest.T₁.finalValuesWith_rbrKnowledgeSoundness .highFirst unitWeights
    TableFormulaTest.ν₁ TableFormulaTest.invR out₁ relOut₁ hreflect₁ _ _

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

/-! ### A closed instance of the composed theorems -/

/-- **An affine table on one variable**: the table `[0, 1]` over `ZMod 7`, with the summand equal
to the value. The weighted sum is `1`. -/
def affine : TableFormula F Unit OracleBundle.empty Unit 1 1 where
  tables _ _ _ _ := #v[0, 1]
  formula _ _ v := v[0]

/-- **The degree hypothesis holds on the affine table**: its summand has degree at most `1` in the
only coordinate. This discharges the degree hypothesis of the composed theorems, which the runs
never consult. -/
theorem affine_degree : ∀ x o w, IndividualDegreeLE (affine.summand x o w) 1 := by
  intro x o w k z hk
  obtain rfl : k = 0 := by omega
  refine ⟨Polynomial.X, by simp, ?_⟩
  intro a
  rw [Polynomial.eval_X]
  change evalMle (n := 1) (#v[0, 1] : CMlPolynomialEval F 1) (z.set 0 a hk) = a
  rw [evalMle_succ (n := 0), evalMle_zero, evalMleLayer_get]
  change (1 - (z.set 0 a hk)[0]) * 0 + (z.set 0 a hk)[0] * 1 = a
  simp

/-- The input with the target `1` and the initial point `#v[0]` is in the input relation: the
side condition holds and `1` is the weighted sum. -/
example : (((1, ((), #v[0])), ()), ()) ∈ affine.relIn unitWeights triv :=
  ⟨trivial, by decide⟩

/-- **Completeness of the whole protocol on the affine table**, with no hypothesis left: the
degree bound is proved by `affine_degree`, and the nodes `0, 1` are injective. -/
example : Choreo.PerfectlyComplete (affine.sumcheck .lowFirst unitWeights TableFormulaTest.ν₁
      triv C₁) (affine.relIn unitWeights triv) (affine.relOut triv) :=
  affine.sumcheck_perfectlyComplete .lowFirst unitWeights TableFormulaTest.ν₁ triv C₁
    affine_degree (by decide) fun _ _ _ => Codec.coeffs_lawful _

/-- **Knowledge soundness of the whole protocol on the affine table**, with no hypothesis left,
at the error of one challenge. -/
example :
    (Choreo.oracleVerifier (affine.sumcheck .lowFirst unitWeights TableFormulaTest.ν₁ triv
      C₁)).rbrKnowledgeSoundnessOfNodes
      (fun c (w : Unit) => (c, w) ∈ affine.relIn unitWeights triv)
      (fun _ _ o (w : Unit) => (o, w) ∈ affine.relOut triv)
      ⟨Choreo.uniformDraw (tableProtocolSpec C₁ 1 1)⟩ (tableRbrError C₁) :=
  affine.sumcheck_rbrKnowledgeSoundness .lowFirst unitWeights TableFormulaTest.ν₁ triv C₁
    affine_degree (by decide)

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
info: 'Sumcheck.TableFormula.finalValuesKnowledgeStateFunction_extractAlong' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Sumcheck.TableFormula.finalValuesKnowledgeStateFunction_extractAlong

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

/--
info: 'Sumcheck.TableFormula.finalValuesWith_rbrKnowledgeSoundness' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Sumcheck.TableFormula.finalValuesWith_rbrKnowledgeSoundness

/--
info: 'Sumcheck.TableFormula.sumcheckWith_rbrKnowledgeSoundness' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Sumcheck.TableFormula.sumcheckWith_rbrKnowledgeSoundness

/--
info: 'Sumcheck.TableValuesTest.hreflect₁' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Sumcheck.TableValuesTest.hreflect₁

/--
info: 'Sumcheck.TableFormula.final_reflect_inv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Sumcheck.TableFormula.final_reflect_inv

/--
info: 'Sumcheck.TableFormula.finalValuesWithKnowledgeStateFunction_extractAlong' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Sumcheck.TableFormula.finalValuesWithKnowledgeStateFunction_extractAlong

/--
info: 'Sumcheck.TableFormula.sumcheckWithKnowledgeStateFunction_extractAlong' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Sumcheck.TableFormula.sumcheckWithKnowledgeStateFunction_extractAlong

/--
info: 'Sumcheck.TableFormula.finalValuesWith_perfectlyComplete' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Sumcheck.TableFormula.finalValuesWith_perfectlyComplete

/--
info: 'Sumcheck.TableFormula.finalValuesWithKnowledgeStateFunction_locallyBounded'
depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Sumcheck.TableFormula.finalValuesWithKnowledgeStateFunction_locallyBounded

/--
info: 'Sumcheck.TableFormula.sumcheckWithKnowledgeStateFunction_locallyBounded' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Sumcheck.TableFormula.sumcheckWithKnowledgeStateFunction_locallyBounded

/--
info: 'Sumcheck.TableValuesTest.affine_degree' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Sumcheck.TableValuesTest.affine_degree

end Sumcheck.TableValuesTest
