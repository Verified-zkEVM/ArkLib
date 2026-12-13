/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
import ArkLib.ProofSystem.Whir.FoldRule.Scalar
import ArkLib.ProofSystem.Whir.FoldRule.Affine
import Mathlib.Algebra.Field.ZMod

/-! Small-field checks of `ArkLib.ProofSystem.Whir.FoldRule` and its instances in
`ArkLib.ProofSystem.Whir.FoldRule.Scalar` and `ArkLib.ProofSystem.Whir.FoldRule.Affine`, over
`ZMod 17` and `ZMod 29`.

For each rule the checks run the column fold, the message fold and the claim update on concrete
inputs. They test the completeness identity on an honest claim, and they test that a false claim
or a dishonest round message is rejected for most challenges. -/

namespace WhirFoldRuleTest

open Whir

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {ι : Type} [Fintype ι] {c : ℕ}

/-! ## Generic checkers -/

/-- The column identity of `FoldRule.Complete` at one pre-challenge, challenge and message. -/
def columnOk (R : FoldRule F ι c) (E : ProductEncoding F c ι) (top : ι → F) (j : ℕ)
    (pre : R.PreChal) (ch : R.Chal) (m : Fin (2 ^ (j + c + 1)) → F) : Bool :=
  decide (∀ x, R.foldColumn pre ch (E.dom x)
      (E.toLaneCode.levelWord (j + 1) (asLevel j m) x) =
    E.toLaneCode.levelWord j (R.foldMessage pre ch m) x + top x • R.foldHigh pre ch m)

/-- The claim identity of `FoldRule.Complete`: the honest updated claim holds on the folded
message. -/
def claimOk (R : FoldRule F ι c) (j : ℕ) (pre : R.PreChal) (ch : R.Chal)
    (cl : LinearClaim F (j + c + 1)) (m : Fin (2 ^ (j + c + 1)) → F) : Bool :=
  decide ((R.updateClaim pre ch (R.honestMsg pre cl.weight m) cl).Holds (R.foldMessage pre ch m))

/-- The number of challenges for which the updated claim with round message `msg` holds on the
folded message. -/
def survivors (R : FoldRule F ι c) (j : ℕ) (pre : R.PreChal)
    (cl : LinearClaim F (j + c + 1)) (m : Fin (2 ^ (j + c + 1)) → F) (msg : R.Msg) : ℕ :=
  (Finset.univ.filter fun ch : R.Chal =>
    (R.updateClaim pre ch msg cl).Holds (R.foldMessage pre ch m)).card

/-! ## `ZMod 17` -/

private instance : Fact (Nat.Prime 17) := ⟨by decide⟩

/-- The field of the first checks. -/
abbrev F17 := ZMod 17

/-- A six-point domain `{1, …, 6}`. -/
def dom17 : Fin 6 ↪ F17 := ⟨fun i => (i.val : F17) + 1, by decide⟩

/-- The monomial encoding of messages of length `2 ^ 2` on `dom17`. -/
def E17 : ProductEncoding F17 2 (Fin 6) := ProductEncoding.powMonomial dom17 2

/-- The value `x ^ 4` of the first overflow basis polynomial. -/
def top17 : Fin 6 → F17 := fun x => dom17 x ^ 2 ^ 2

/-- A message of `2 ^ 4` entries: two lane bits for a fold of one lane bit remaining, and two
message bits. -/
def m17 : Fin (2 ^ 4) → F17 := fun i => ((i.val * i.val + 3 * i.val + 5 : ℕ) : F17)

/-- A claim that holds on `m17`: the multilinear value at a point. -/
def cl17 : LinearClaim F17 4 :=
  ⟨EvaluableWeight.eq ![2, 3, 5, 7], (EvaluableWeight.eq ![2, 3, 5, 7]).inner m17⟩

/-- A false claim on `m17`: the value is off by one. -/
def bad17 : LinearClaim F17 4 := ⟨cl17.weight, cl17.value + 1⟩

/-- The shift of the monomial basis on two message bits. -/
def X17 : XShift F17 2 := XShift.pow F17 2

-- The shift moves entry `w` to entry `w + 1` and sends the last entry to the overflow.
/-- info: (![0, 1, 2, 3], 4) -/
#guard_msgs in
#eval ((X17.low ![1, 2, 3, 4] : Fin 4 → F17), X17.high ![1, 2, 3, 4])

-- The shift matches the monomial encoding: `x * enc m x = enc (low m) x + x ^ 4 * high m`.
/-- info: true -/
#guard_msgs in
#eval decide (∀ x : Fin 6, ∀ m ∈ [![1, 2, 3, 4], ![5, 0, 9, 16], ![0, 0, 0, 1]],
    dom17 x * E17.toLaneCode.enc m x = E17.toLaneCode.enc (X17.low m) x + top17 x * X17.high m)

/-! ### Scalar fold -/

/-- The scalar fold on `ZMod 17`. -/
abbrev sc17 : FoldRule F17 (Fin 6) 2 := scalar F17 (Fin 6) 2

-- The scalar fold by `3` combines lane `2 u` and lane `2 u + 1` with weights `1 - 3 = -2` and
-- `3`: `-2 * 1 + 3 * 2 = 4` and `-2 * 3 + 3 * 4 = 6`.
/-- info: ![4, 6] -/
#guard_msgs in
#eval sc17.foldColumn (j := 1) PUnit.unit (3 : F17) 1 ![1, 2, 3, 4]

/-- info: true -/
#guard_msgs in
#eval columnOk sc17 E17 top17 1 PUnit.unit (3 : F17) m17

/-- info: true -/
#guard_msgs in
#eval columnOk sc17 E17 top17 1 PUnit.unit (11 : F17) m17

-- The honest claim is carried to the folded message.
/-- info: true -/
#guard_msgs in
#eval claimOk sc17 1 PUnit.unit (3 : F17) cl17 m17

-- A false claim with the honest message for the true claim is rejected at this challenge.
/-- info: false -/
#guard_msgs in
#eval claimOk sc17 1 PUnit.unit (3 : F17) bad17 m17

-- The claim-root bound: the false claim `bad17` with its honest round message survives one of the
-- `17` challenges, and the true claim `cl17` with a dishonest round message survives none. Both
-- counts are at most `2`, the degree of the claim polynomial.
/-- info: (1, 0) -/
#guard_msgs in
#eval ((survivors sc17 1 PUnit.unit bad17 m17
    (sc17.honestMsg PUnit.unit bad17.weight m17),
  survivors sc17 1 PUnit.unit cl17 m17
    (let h := sc17.honestMsg PUnit.unit cl17.weight m17
     (h.1 + 1, h.2 - 1))))

/-! ### Deployed affine fold -/

/-- The deployed affine fold on `ZMod 17`. -/
abbrev aff17 : FoldRule F17 (Fin 6) 2 := affine F17 (Fin 6) 2 X17

-- Lane `u` is `G + (α + β z) F` with `α + β z = 3 + 5 = 8`: `2 + 8 * 1 = 10` and
-- `4 + 8 * 3 = 28 = 11`.
/-- info: ![10, 11] -/
#guard_msgs in
#eval aff17.foldColumn (j := 1) PUnit.unit ((3, 5) : F17 × F17) 1 ![1, 2, 3, 4]

/-- info: true -/
#guard_msgs in
#eval columnOk aff17 E17 top17 1 PUnit.unit ((3, 5) : F17 × F17) m17

/-- info: true -/
#guard_msgs in
#eval columnOk aff17 E17 top17 1 PUnit.unit ((9, 0) : F17 × F17) m17

/-- info: true -/
#guard_msgs in
#eval claimOk aff17 1 PUnit.unit ((3, 5) : F17 × F17) cl17 m17

/-- info: false -/
#guard_msgs in
#eval claimOk aff17 1 PUnit.unit ((3, 5) : F17 × F17) bad17 m17

-- Out of the `289` challenges, the false claim survives `17` and the dishonest message `33`,
-- both at most `2 * 17`.
/-- info: (17, 33) -/
#guard_msgs in
#eval ((survivors aff17 1 PUnit.unit bad17 m17 (aff17.honestMsg PUnit.unit bad17.weight m17),
  survivors aff17 1 PUnit.unit cl17 m17
    (let h := aff17.honestMsg PUnit.unit cl17.weight m17 ; { h with c₁ := h.c₁ + 1 })))

/-! ### Equal-degree affine fold -/

/-- The equal-degree affine fold on `ZMod 17`. -/
abbrev eq17 : FoldRule F17 (Fin 6) 2 := equalDegree F17 (Fin 6) 2 X17

-- Lane `u` is `G + 8 (F + 7 G)`: `2 + 8 * (1 + 14) = 122 = 3` and
-- `4 + 8 * (3 + 28) = 252 = 14`.
/-- info: ![3, 14] -/
#guard_msgs in
#eval eq17.foldColumn (j := 1) (7 : F17) ((3, 5) : F17 × F17) 1 ![1, 2, 3, 4]

/-- info: true -/
#guard_msgs in
#eval columnOk eq17 E17 top17 1 (7 : F17) ((3, 5) : F17 × F17) m17

/-- info: true -/
#guard_msgs in
#eval claimOk eq17 1 (7 : F17) ((3, 5) : F17 × F17) cl17 m17

/-- info: false -/
#guard_msgs in
#eval claimOk eq17 1 (7 : F17) ((3, 5) : F17 × F17) bad17 m17

-- At `θ = 7`, out of the `289` challenges, both survive `17`, at most `2 * 17`.
/-- info: (17, 17) -/
#guard_msgs in
#eval ((survivors eq17 1 (7 : F17) bad17 m17 (eq17.honestMsg (7 : F17) bad17.weight m17),
  survivors eq17 1 (7 : F17) cl17 m17
    (let h := eq17.honestMsg (7 : F17) cl17.weight m17 ; { h with u₀ := h.u₀ + 1 })))

-- With `θ = 0` the equal-degree fold is the deployed fold.
/-- info: true -/
#guard_msgs in
#eval decide (∀ ch : F17 × F17,
    eq17.foldMessage (0 : F17) ch m17 = aff17.foldMessage PUnit.unit ch m17 ∧
    (eq17.updateClaim (0 : F17) ch (eq17.honestMsg (0 : F17) cl17.weight m17) cl17).value =
      (aff17.updateClaim PUnit.unit ch (aff17.honestMsg PUnit.unit cl17.weight m17) cl17).value)

/-! ## `ZMod 29`, with one message bit and two lane bits left after the round -/

private instance : Fact (Nat.Prime 29) := ⟨by decide⟩

/-- The field of the second checks. -/
abbrev F29 := ZMod 29

/-- A five-point domain `{2, …, 6}`. -/
def dom29 : Fin 5 ↪ F29 := ⟨fun i => (i.val : F29) + 2, by decide⟩

/-- The monomial encoding of messages of length `2 ^ 1` on `dom29`. -/
def E29 : ProductEncoding F29 1 (Fin 5) := ProductEncoding.powMonomial dom29 1

/-- The value `x ^ 2` of the first overflow basis polynomial. -/
def top29 : Fin 5 → F29 := fun x => dom29 x ^ 2 ^ 1

/-- A message of `2 ^ 4` entries: three lane bits, of which one is folded, and one message bit. -/
def m29 : Fin (2 ^ 4) → F29 := fun i => ((7 * i.val * i.val + 2 * i.val + 11 : ℕ) : F29)

/-- A claim that holds on `m29`. -/
def cl29 : LinearClaim F29 (2 + 1 + 1) :=
  ⟨EvaluableWeight.eq ![4, 1, 9, 20], (EvaluableWeight.eq ![4, 1, 9, 20]).inner m29⟩

/-- A false claim on `m29`. -/
def bad29 : LinearClaim F29 (2 + 1 + 1) := ⟨cl29.weight, cl29.value + 3⟩

/-- The shift of the monomial basis on one message bit. -/
def X29 : XShift F29 1 := XShift.pow F29 1

/-- The scalar fold on `ZMod 29`. -/
abbrev sc29 : FoldRule F29 (Fin 5) 1 := scalar F29 (Fin 5) 1

/-- The deployed affine fold on `ZMod 29`. -/
abbrev aff29 : FoldRule F29 (Fin 5) 1 := affine F29 (Fin 5) 1 X29

/-- The equal-degree affine fold on `ZMod 29`. -/
abbrev eq29 : FoldRule F29 (Fin 5) 1 := equalDegree F29 (Fin 5) 1 X29

-- The shift matches the monomial encoding: `x * enc m x = enc (low m) x + x ^ 2 * high m`.
/-- info: true -/
#guard_msgs in
#eval decide (∀ x : Fin 5, ∀ m ∈ [![1, 2], ![5, 28], ![0, 1]],
    dom29 x * E29.toLaneCode.enc m x = E29.toLaneCode.enc (X29.low m) x + top29 x * X29.high m)

/-- info: (true, true, true) -/
#guard_msgs in
#eval (columnOk sc29 E29 top29 2 PUnit.unit (13 : F29) m29,
  columnOk aff29 E29 top29 2 PUnit.unit ((13, 6) : F29 × F29) m29,
  columnOk eq29 E29 top29 2 (4 : F29) ((13, 6) : F29 × F29) m29)

-- The honest claim is carried to the folded message by all three rules.
/-- info: (true, true, true) -/
#guard_msgs in
#eval (claimOk sc29 2 PUnit.unit (13 : F29) cl29 m29,
  claimOk aff29 2 PUnit.unit ((13, 6) : F29 × F29) cl29 m29,
  claimOk eq29 2 (4 : F29) ((13, 6) : F29 × F29) cl29 m29)

-- The false claim is rejected by all three rules at this challenge.
/-- info: (false, false, false) -/
#guard_msgs in
#eval (claimOk sc29 2 PUnit.unit (13 : F29) bad29 m29,
  claimOk aff29 2 PUnit.unit ((13, 6) : F29 × F29) bad29 m29,
  claimOk eq29 2 (4 : F29) ((13, 6) : F29 × F29) bad29 m29)

-- The false claim with its honest round message survives few challenges: `1` of `29` for the
-- scalar fold, at most `2`, and `29` of `29 ^ 2` for each affine fold, at most `2 * 29`.
/-- info: (1, 29, 29) -/
#guard_msgs in
#eval (survivors sc29 2 PUnit.unit bad29 m29 (sc29.honestMsg PUnit.unit bad29.weight m29),
  survivors aff29 2 PUnit.unit bad29 m29 (aff29.honestMsg PUnit.unit bad29.weight m29),
  survivors eq29 2 (4 : F29) bad29 m29 (eq29.honestMsg (4 : F29) bad29.weight m29))

/-! ## The laws, instantiated

The proofs of the laws are open. These checks fix the statements: each law has the expected type
at the concrete fields and encodings above. -/

example (E : ProductEncoding F17 2 (Fin 6)) (top : Fin 6 → F17) :
    sc17.Lawful E top (fun j d A => interleavedScalarMcaError E.dom (2 ^ j) d A 0) :=
  scalar_lawful E top

example : aff17.Lawful E17 top17
    (fun j d A => ReedSolomon.interleavedAffineMcaError dom17 (2 ^ j) d A 1) :=
  affine_lawful X17 E17 top17 (XShift.pow_spec dom17)

example : eq17.Lawful E17 top17
    (fun j d A => ReedSolomon.interleavedEqualDegreeMcaError dom17 (2 ^ j) d A 1) :=
  equalDegree_lawful X17 E17 top17 (XShift.pow_spec dom17)

-- The claim-root bound of the deployed affine fold at the third round of `ZMod 29`.
example : aff29.ClaimRootBound 2 := affine_claimRootBound X29 2

-- The equal-degree error is at most the affine error plus the Johnson list term.
example (hJ : Fintype.card (Fin 6) * 3 < (6 - 1) ^ 2) :
    eq17.McaBound dom17 1 3 6
      (ReedSolomon.interleavedAffineMcaError dom17 (2 ^ 1) 3 6 1 +
        ENNReal.ofReal
          (((⌊(Fintype.card (Fin 6) : ℝ) * ((6 : ℝ) - 1 - 3) /
            (((6 : ℝ) - 1) ^ 2 - Fintype.card (Fin 6) * 3)⌋₊ : ℕ) : ℝ) /
              Fintype.card F17)) :=
  equalDegree_mcaBound_of_affine X17 dom17 1 3 6 hJ

end WhirFoldRuleTest
