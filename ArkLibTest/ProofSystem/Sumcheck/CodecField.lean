/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
import ArkLib.ProofSystem.Sumcheck.CodecField
import CompPoly.Fields.Binary.Tower.Concrete.Basis
import Mathlib.Algebra.Field.ZMod

/-!
# Field codecs: division by an arbitrary weight

These checks exercise `Sumcheck.Codec.divCoeff` from `ArkLib.ProofSystem.Sumcheck.CodecField`,
the codec that omits one coefficient and recovers it by dividing by the rule's weight on it.

* **A nonzero weight other than `1`.** Over `ZMod 7` the Boolean rule puts weight `2` on `c₀`.
  The cubic `3 + 5X + X² + 4X³` has claim `g(0) + g(1) = 3 + 13 = 2`, and `divCoeff 0` recovers
  `c₀ = (2 − 10) / 2 = 3`, where `omitCoeff 0` would produce `6`. Gruen's rule at `α = 3` puts
  weight `3` on `c₁`, and `divCoeff 1` recovers `c₁ = 5`.
* **Characteristic two.** In `GF(4)`, Gruen's rule at the generator `α` puts weight `α` on `c₁`,
  which is neither `0` nor `1`, and `divCoeff 1` recovers `c₁`. Over `ZMod 2` the Boolean rule
  puts weight `2 = 0` on `c₀`, so `divCoeff 0` is not lawful and does not determine the rule.
* **A zero weight.** The round with the check rejects a claim that differs from the sent
  coefficients against their weights, and it passes a claim that equals that sum, whatever the
  omitted coefficient was. Without the check, the honest message takes a false claim into the
  next relation at every challenge. The unchecked draw therefore needs error at least one.

## Main definitions

* `gZ7`, `gGF4`, `gZ2`: the round polynomials of the three fields.
* `Φ₂`: a one-round family over `ZMod 2` with the Boolean domain.
* `uncheckedDraw` and `uncheckedRound`: the round of `Φ₂` with the check removed, in `protocol`
  notation.
* `runChecked` and `runUnchecked`: the honest prover against the checked and the unchecked
  verifier.

## Main results

* `uncheckedDraw_not_sound`: no knowledge soundness of the unchecked draw below error one.
* The examples check the Boolean and Gruen rules over `ZMod 7`, Gruen's rule over `GF(4)`, and the
  Boolean rule at zero weight over `ZMod 2`.

## References

* `ArkLib.ProofSystem.Sumcheck.CodecField`: the module under test, with the codec `divCoeff`, the
  zero-weight cases and the rounds with `divCoeff`.
* `ArkLib.ProofSystem.Sumcheck.InvariantRound`: the round with an invariant that the zero-weight
  family `Φ₂` instantiates.
-/

namespace Sumcheck.CodecFieldTest

open scoped ENNReal NNReal Interactive.Choreo.ProtocolNotation
open CPoly Interactive Interaction OracleComp OracleSpec Sumcheck ConcreteBinaryTower
open Sumcheck.Impl.Representation (Message evaluate)

/-! ### Division by a nonzero weight over `ZMod 7` -/

section ModSeven

/-- `7` is prime, which gives `ZMod 7` its field structure. -/
instance : Fact (Nat.Prime 7) := ⟨by decide⟩

/-- The round polynomial `3 + 5X + X² + 4X³`. -/
def gZ7 : Message (ZMod 7) 3 := Message.ofFn ![3, 5, 1, 4]

/-- The Boolean rule over `ZMod 7`. -/
abbrev bool7 : Rule (ZMod 7) 2 := Rule.grid ![0, 1]

-- The weight of the Boolean rule on `c₀` is `2`, and `divCoeff 0` sends `(5, 1, 4)`.
/-- info: true -/
#guard_msgs in
#eval bool7.coeffWeight (0 : Fin 4) == 2 &&
  (Codec.divCoeff 0 : Codec (ZMod 7) 3).encode gZ7 0 == 5 &&
  (Codec.divCoeff 0 : Codec (ZMod 7) 3).encode gZ7 1 == 1 &&
  (Codec.divCoeff 0 : Codec (ZMod 7) 3).encode gZ7 2 == 4

-- At the claim `2`, the verifier recovers `c₀ = (2 − (5 + 1 + 4)) / 2 = 3`, the round trip. The
-- codec `omitCoeff 0` divides by `1` instead and gets `2 − 10 = 6`.
/-- info: true -/
#guard_msgs in
#eval
  let h := (Codec.divCoeff 0 : Codec (ZMod 7) 3).decode bool7 2
    ((Codec.divCoeff 0 : Codec (ZMod 7) 3).encode gZ7)
  let h' := (Codec.omitCoeff 0 : Codec (ZMod 7) 3).decode bool7 2
    ((Codec.omitCoeff 0 : Codec (ZMod 7) 3).encode gZ7)
  (List.range 4).all (fun j => h.val.coeff j == gZ7.val.coeff j) && h'.val.coeff 0 == 6

-- Gruen's rule at `α = 3` has weight `3` on `c₁`. The claim is
-- `(1 − 3) g(0) + 3 g(1) = −6 + 18 = 5`, and `divCoeff 1` recovers `c₁ = 5`.
/-- info: true -/
#guard_msgs in
#eval
  let ρ : Rule (ZMod 7) 2 := Rule.gruen 3
  let h := (Codec.divCoeff 1 : Codec (ZMod 7) 3).decode ρ 5
    ((Codec.divCoeff 1 : Codec (ZMod 7) 3).encode gZ7)
  ρ.coeffWeight (1 : Fin 4) == 3 && ρ.apply gZ7 == 5 && h.val.coeff 1 == 5 &&
    (List.range 4).all (fun j => h.val.coeff j == gZ7.val.coeff j)

/-- **`divCoeff 0` is lawful for the Boolean rule over `ZMod 7`**, since `2 ≠ 0`. -/
example : (Codec.divCoeff 0 : Codec (ZMod 7) 3).Lawful bool7 :=
  (Codec.divCoeff_lawful_boolean_iff 0).mpr (Or.inr (by decide))

/-- The weight of Gruen's rule at `3` over `ZMod 7` on `c₁` is `3`. -/
theorem gruen7_weight : (Rule.gruen (3 : ZMod 7)).coeffWeight (1 : Fin 4) = 3 :=
  Rule.coeffWeight_gruen_of_ne_zero _ (by decide)

/-- **`divCoeff 1` determines Gruen's rule at `3` over `ZMod 7`**, since the weight `3 ≠ 0`. -/
example : (Codec.divCoeff 1 : Codec (ZMod 7) 3).Determines (Rule.gruen 3) :=
  (Codec.divCoeff_determines_iff 1 _).mpr (by rw [gruen7_weight]; decide)

end ModSeven

/-! ### Division by `α` in `GF(4)` -/

section Gf4

/-- The field with four elements, as the first level of the binary tower. -/
abbrev GF4 := ConcreteBTField 1

/-- The generator `α` of `GF(4)`, with `α² = α + 1`. -/
abbrev α : GF4 := Z 1

/-- The round polynomial `1 + αX + (α + 1)X²` over `GF(4)`. -/
def gGF4 : Message GF4 2 := Message.ofFn ![1, α, α + 1]

-- The field is of characteristic two, `α² = α + 1`, and `α ≠ 0, 1`.
/-- info: true -/
#guard_msgs in
#eval α * α == α + 1 && (1 : GF4) + 1 == 0 && α ≠ 0 && α ≠ 1

/-- Gruen's rule at `α` over `GF(4)`: weight `1` on `c₀` and `α` on `c₁` and `c₂`. -/
abbrev gruenα : Rule GF4 2 := Rule.gruen α

-- `divCoeff 1` recovers `c₁ = α` from the claim by dividing by the weight `α`, which is neither
-- `0` nor `1`: the decoded polynomial is `g`, and `omitCoeff 1` does not recover it.
/-- info: true -/
#guard_msgs in
#eval
  let C : Codec GF4 2 := Codec.divCoeff 1
  let h := C.decode gruenα (gruenα.apply gGF4) (C.encode gGF4)
  let h' := (Codec.omitCoeff 1 : Codec GF4 2).decode gruenα (gruenα.apply gGF4)
    ((Codec.omitCoeff 1 : Codec GF4 2).encode gGF4)
  gruenα.coeffWeight (1 : Fin 3) == α &&
    (List.range 3).all (fun j => h.val.coeff j == gGF4.val.coeff j) && h'.val.coeff 1 != α

/-- **`divCoeff 1` is lawful for Gruen's rule at `α` over `GF(4)`**: the weight is `α ≠ 0`. -/
example : (Codec.divCoeff 1 : Codec GF4 2).Lawful gruenα :=
  (Codec.divCoeff_lawful_gruen_iff α 1).mpr (Or.inr (by decide))

/-- The weight of Gruen's rule at `α` over `GF(4)` on `c₁` is `α`. -/
theorem gruenα_weight : gruenα.coeffWeight (1 : Fin 3) = α :=
  Rule.coeffWeight_gruen_of_ne_zero _ (by decide)

/-- **`divCoeff 1` determines Gruen's rule at `α` over `GF(4)`**. -/
example : (Codec.divCoeff 1 : Codec GF4 2).Determines gruenα :=
  (Codec.divCoeff_determines_iff 1 _).mpr (by rw [gruenα_weight]; decide)

end Gf4

/-! ### A zero weight over `ZMod 2` -/

section ZeroWeight

/-- The round polynomial `X` over `ZMod 2`. -/
def gZ2 : Message (ZMod 2) 1 := Message.ofFn ![0, 1]

/-- The Boolean rule over `ZMod 2`. -/
abbrev bool2 : Rule (ZMod 2) 2 := Rule.grid ![0, 1]

-- The weight on `c₀` is `2 = 0`, and `divCoeff 0` sends `c₁ = 1`. It divides by `0`, so it
-- decodes `c₀ = 0` at every claim, and the decoded polynomial `X` sums to `1` whatever the claim.
/-- info: true -/
#guard_msgs in
#eval
  let C : Codec (ZMod 2) 1 := Codec.divCoeff 0
  bool2.coeffWeight (0 : Fin 2) == 0 &&
    (List.range 2).all fun t =>
      let h := C.decode bool2 (t : ZMod 2) (C.encode gZ2)
      h.val.coeff 0 == 0 && h.val.coeff 1 == 1 && bool2.apply h == 1

/-- The weight of the Boolean rule over `ZMod 2` on `c₀` is `2 = 0`. -/
theorem bool2_weight : bool2.coeffWeight (0 : Fin 2) = 0 := by
  rw [Rule.coeffWeight_boolean_zero]
  decide

/-- **`divCoeff 0` is not lawful for the Boolean rule over `ZMod 2`**: the weight on `c₀` is `0`. -/
example : ¬ (Codec.divCoeff 0 : Codec (ZMod 2) 1).Lawful bool2 :=
  Codec.divCoeff_not_lawful_of_eq_zero 0 _ bool2_weight

/-- **`divCoeff 0` does not determine the Boolean rule over `ZMod 2`**: a decoder with the check
removed accepts a polynomial that does not sum to the claim. -/
example : ¬ (Codec.divCoeff 0 : Codec (ZMod 2) 1).Determines bool2 :=
  Codec.divCoeff_not_determines_of_eq_zero 0 _ bool2_weight

/-- Over `ZMod 2`, `divCoeff j` for the Boolean rule is lawful exactly when `j ≠ 0`. -/
example (j : Fin 2) : (Codec.divCoeff j : Codec (ZMod 2) 1).Lawful bool2 ↔ j ≠ 0 := by
  rw [Codec.divCoeff_lawful_boolean_iff]
  simp [show (2 : ZMod 2) = 0 by decide]

/-! #### The checked round and the unchecked round -/

/-- A one-round family over `ZMod 2`: the statement lists the challenges, the claim at one
variable is `1`, the honest polynomial is `X`, and the domain is `{0, 1}`. -/
def Φ₂ : InvariantFamily (ZMod 2) (fun _ => List (ZMod 2)) OracleBundle.empty Unit 1 where
  claim k x _ _ := match k with | 0 => x.headD 0 | _ + 1 => 1
  poly _ _ _ _ := gZ2
  domain _ _ := WeightedDomain.plain
  fix _ r x := r :: x
  inv _ _ _ _ := True

/-- The codec of the zero weight. -/
abbrev C₂ : Codec (ZMod 2) 1 := Codec.divCoeff 0

/-- `Φ₂` is consistent for one round: the honest polynomial `X` sums to `1` over `{0, 1}` and
evaluates to the challenge. -/
theorem Φ₂_consistent : Φ₂.Consistent 1 := by
  constructor
  · intro k hk x o w
    obtain rfl : k = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hk)
    simp [Φ₂, WeightedDomain.sum_plain, gZ2, Impl.Representation.evaluate_ofFn, Fin.sum_univ_two]
  · intro k hk x o w r
    obtain rfl : k = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hk)
    simp [Φ₂, gZ2, Impl.Representation.evaluate_ofFn, Fin.sum_univ_two]

-- The check of the verifier: the honest message `![1]` passes at the true claim `1` and fails at
-- the false claim `0`, since the decoded polynomial `X` sums to `1`.
/-- info: true -/
#guard_msgs in
#eval Φ₂.passes C₂ 0 (((1, []), C₂.encode gZ2)) &&
  !Φ₂.passes C₂ 0 (((0, []), C₂.encode gZ2))

-- The check does not detect every wrong claim. The message `![0]` decodes to `0`, the decoder
-- drops the omitted coefficient at weight `0`, and the decoded polynomial sums to the false
-- claim `0`, while the true claim is `1`. The same message fails at the claim `1`.
/-- info: true -/
#guard_msgs in
#eval Φ₂.passes C₂ 0 (((0, []), ![0])) && !Φ₂.passes C₂ 0 (((1, []), ![0]))

/-- The draw of a round of `Φ₂` with the check removed. -/
def uncheckedDraw :
    Choreo.OracleScript (InvariantFamily.MidStmt (fun _ => List (ZMod 2)) C₂ 0) OracleBundle.empty
      (ZMod 2 × List (ZMod 2)) OracleBundle.empty
      (OracleProtocolSpec.challenge (ZMod 2) OracleProtocolSpec.done) Unit Unit :=
  protocol
    input s
    run Choreo.sampleChallenge (ZMod 2) (fun _ => true) (Φ₂.advance C₂ 0)

/-- The round of `Φ₂` with the check removed: the message of `Φ₂.round`, then `uncheckedDraw`. -/
def uncheckedRound :
    Choreo.OracleScript (ZMod 2 × List (ZMod 2)) OracleBundle.empty (ZMod 2 × List (ZMod 2))
      OracleBundle.empty C₂.roundProtocolSpec Unit Unit :=
  protocol
    input s
    run Φ₂.sendMsg C₂ 0
    run uncheckedDraw

/-- The challenge handler of one round, which answers `r`. -/
def roundChallenge (r : ZMod 2) (c : ChallengeNode oracleRoles C₂.roundProtocolSpec) :
    Id (challengeSpec oracleRoles C₂.roundProtocolSpec c) :=
  match c with
  | ⟨.inl ⟨⟩, h⟩ => nomatch h
  | ⟨.inr ⟨_, .inl ⟨⟩⟩, _⟩ => pure r
  | ⟨.inr ⟨_, .inr ⟨⟨⟩, n⟩⟩, _⟩ => n.elim

/-- The public coins, which the honest prover never reads. -/
def coins : QueryImpl unifSpec Id where
  toFun n := pure ⟨0, Nat.zero_lt_succ n⟩

/-- Run the honest prover of the checked round of `Φ₂` on the claim `t`, with challenge `r`. -/
def runChecked (t r : ZMod 2) :=
  simulateQ (coins + (⟨roundChallenge r⟩ :
      QueryImpl (challengeSpec oracleRoles C₂.roundProtocolSpec) Id))
    ((Choreo.oracleReduction (Φ₂.round C₂ 0)).runOutcome (t, []) () ())

/-- Run the honest prover of the unchecked round on the claim `t`, with challenge `r`. -/
def runUnchecked (t r : ZMod 2) :=
  simulateQ (coins + (⟨roundChallenge r⟩ :
      QueryImpl (challengeSpec oracleRoles C₂.roundProtocolSpec) Id))
    ((Choreo.oracleReduction uncheckedRound).runOutcome (t, []) () ())

-- The checked round accepts the true claim `1` and outputs the claim `r` about `[r]`.
/-- info: true -/
#guard_msgs in
#eval match (runChecked 1 1).2.2 with
  | some ((claim, stmt), _) => claim == 1 && stmt == [1]
  | none => false

-- With the honest message `![1]`, the checked round rejects the false claim `0`.
/-- info: true -/
#guard_msgs in
#eval (runChecked 0 1).2.2.isNone

-- The unchecked round accepts the false claim `0` and outputs the claim `1`, which is the true
-- claim `r = 1` about `[1]`: the false claim has reached the next relation.
/-- info: true -/
#guard_msgs in
#eval match (runUnchecked 0 1).2.2 with
  | some ((claim, stmt), _) => claim == Φ₂.claim 0 stmt () () && stmt == [1]
  | none => false

/-- **The unchecked draw is not knowledge sound below error one.** The false claim `0` has no
witness in the relation of the message, it passes the unchecked draw, and every challenge carries
it into the next relation. -/
theorem uncheckedDraw_not_sound
    {draw : QueryImpl (challengeSpec oracleRoles
      (OracleProtocolSpec.challenge (ZMod 2) OracleProtocolSpec.done)) ProbComp}
    {ε : ChallengeNode oracleRoles
      (OracleProtocolSpec.challenge (ZMod 2) OracleProtocolSpec.done) → ℝ≥0∞}
    (hsound : (Choreo.oracleVerifier uncheckedDraw).rbrKnowledgeSoundnessOfNodes
      (fun c (w : Unit) => (c, w) ∈ Φ₂.relMid C₂ 0) (fun _ _ o (w : Unit) => (o, w) ∈ Φ₂.rel 0)
      draw ε) :
    1 ≤ ε ⟨.inl ⟨⟩, rfl⟩ := by
  refine Choreo.sampleChallenge_one_le (check := fun _ => true) (f := Φ₂.advance C₂ 0)
    hsound ((0, []), ![1]) () ?_ rfl ?_
  · intro w h
    exact zero_ne_one (α := ZMod 2) h.1.2
  · intro r
    refine ⟨(), trivial, ?_⟩
    change evaluate (ZMod 2) 1 (C₂.decode (Φ₂.domain 0 []).toRule 0 ![1]) r = r
    have hw : (Φ₂.domain 0 []).toRule.coeffWeight (0 : Fin 2) = 0 := by
      rw [WeightedDomain.toRule_coeffWeight]
      change (1 : ZMod 2) * 0 ^ 0 + (1 * 1 ^ 0 + 0) = 0
      decide
    rw [Codec.divCoeff_decode, hw, div_zero, Impl.Representation.evaluate_ofFn,
      Fin.sum_univ_two]
    simp

/-- Even at weight zero, transport preserves zero error for the always-true relations.
The underlying prover state and the witnesses can both have more than one value. -/
example (Φ : InvariantFamily (ZMod 2) (fun _ => List (ZMod 2)) OracleBundle.empty Bool 1) :
    (Choreo.oracleVerifier (Φ.round C₂ 0)).rbrKnowledgeSoundnessOfNodes
      (fun _ (_ : Bool) => True) (fun _ _ _ (_ : Bool) => True)
      ⟨Choreo.uniformDraw C₂.roundProtocolSpec⟩ (fun _ => 0) := by
  apply Φ.round_divCoeff_rbrKnowledgeSoundness_transport 0 0
  refine RBRKnowledgeCert.oracleVerifier_rbrKnowledgeSoundnessOfNodes _ _ _ _ _ fun _ => ?_
  refine .ofTree <| .messageKeep fun _ => .oracleChallenge (fun _ => Bool)
    (fun _ _ => True) (fun _ => id) ?_ fun _ => .done id fun _ _ => trivial
  exact le_of_eq (prEvent_eq_zero_of_forall_not _ _ fun _ ⟨_, h, _⟩ => h trivial)

end ZeroWeight

/-! ### Axioms of the main theorems -/

/--
info: 'Sumcheck.CodecFieldTest.uncheckedDraw_not_sound' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Sumcheck.CodecFieldTest.uncheckedDraw_not_sound

/--
info: 'Sumcheck.Codec.divCoeff_decode_encode' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Sumcheck.Codec.divCoeff_decode_encode

/--
info: 'Sumcheck.Codec.divCoeff_lawful_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Sumcheck.Codec.divCoeff_lawful_iff

/--
info: 'Sumcheck.Codec.divCoeff_determines_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Sumcheck.Codec.divCoeff_determines_iff

/--
info: 'Sumcheck.Codec.divCoeff_not_determines_of_eq_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Sumcheck.Codec.divCoeff_not_determines_of_eq_zero

/--
info: 'Sumcheck.Summand.check_roundWith_divCoeff_of_eq_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Sumcheck.Summand.check_roundWith_divCoeff_of_eq_zero

/--
info: 'Sumcheck.InvariantFamily.round_divCoeff_perfectlyComplete' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Sumcheck.InvariantFamily.round_divCoeff_perfectlyComplete

/--
info: 'Sumcheck.InvariantFamily.round_divCoeff_rbrKnowledgeSoundness' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Sumcheck.InvariantFamily.round_divCoeff_rbrKnowledgeSoundness

/--
info: 'Sumcheck.Codec.divCoeff_decode_coeff_self' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Sumcheck.Codec.divCoeff_decode_coeff_self

/--
info: 'Sumcheck.Codec.divCoeff_lawful_boolean_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Sumcheck.Codec.divCoeff_lawful_boolean_iff

/--
info: 'Sumcheck.Codec.divCoeff_lawful_gruen_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Sumcheck.Codec.divCoeff_lawful_gruen_iff

/--
info: 'Sumcheck.Summand.roundWith_divCoeff_perfectlyComplete' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Sumcheck.Summand.roundWith_divCoeff_perfectlyComplete

/--
info: 'Sumcheck.Summand.roundWith_divCoeff_rbrSoundness' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Sumcheck.Summand.roundWith_divCoeff_rbrSoundness

/--
info: 'Sumcheck.WeightedSummand.roundWith_divCoeff_perfectlyComplete' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Sumcheck.WeightedSummand.roundWith_divCoeff_perfectlyComplete

/--
info: 'Sumcheck.WeightedSummand.roundWith_divCoeff_rbrSoundness' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Sumcheck.WeightedSummand.roundWith_divCoeff_rbrSoundness

/--
info: 'Sumcheck.InvariantFamily.round_divCoeff_rbrKnowledgeSoundness_transport' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Sumcheck.InvariantFamily.round_divCoeff_rbrKnowledgeSoundness_transport

end Sumcheck.CodecFieldTest
