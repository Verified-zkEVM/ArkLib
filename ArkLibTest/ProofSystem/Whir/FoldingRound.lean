/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
import ArkLib.ProofSystem.Whir.FoldingRound.Scalar
import ArkLib.ProofSystem.Whir.FoldingRound.Affine
import Mathlib.Algebra.Field.ZMod

/-!
# Tests of the WHIR folding rounds

Small-field checks of the folding round interface and its three instances, over `ZMod 17` and
`ZMod 29`.

For each folding round the checks run the column fold, the message fold and the claim update on
concrete inputs. They test the completeness identity with headroom and on an honest claim, and
they test that a false claim or a dishonest round message is rejected for most challenges. Two
affine rounds on row polynomials are compared with the polynomial fold computed by hand. Two
small examples over `ZMod 17` distinguish the exceptional challenges of the three folding rounds.
For the scalar fold, the checks also fold a column and a message by a history of challenges and
confirm the bit order: the oldest challenge folds the lowest bit.

## Main checks

* `columnOk`: the `column` identity of `FoldingRound.Complete` at one challenge, with its
  hypotheses.
* `headroomOk`: the `headroom` bound of `FoldingRound.Complete` at one challenge, with its
  hypotheses.
* `claimOk`: the `claim` identity of `FoldingRound.Complete`: the honest updated claim holds.
* `survivors`: the number of challenges that a false claim or a dishonest message survives.

## References

* `ArkLib.ProofSystem.Whir.FoldingRound`: the interface and its security properties.
* `ArkLib.ProofSystem.Whir.FoldingRound.Scalar`: the scalar folding round.
* `ArkLib.ProofSystem.Whir.FoldingRound.Affine`: the deployed and equal-degree affine folding
  rounds.
-/

namespace WhirFoldingRoundTest

open Whir

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {ι : Type} [Fintype ι] {c : ℕ}

/-! ## Generic checkers -/

/-- `RowsSupportLT` is decidable on finite messages. -/
instance (k D : ℕ) (m : Fin (2 ^ (k + c)) → F) : Decidable (RowsSupportLT k D m) :=
  inferInstanceAs (Decidable (∀ u w, D ≤ w.val → rows k m u w = 0))

/-- The hypotheses of the `column` and `headroom` properties of `FoldingRound.Complete` hold at the
row bound `D`: the fold has room for `growth` more coefficients and every row of `m` is below
`D`. -/
def hypOk (R : FoldingRound F ι c) (j : ℕ) (m : Fin (2 ^ (j + c + 1)) → F) (D : ℕ) : Bool :=
  decide (D + R.growth ≤ 2 ^ c) && decide (RowsSupportLT (j + 1) D (castMessageBits j m))

/-- The `column` identity of `FoldingRound.Complete` at one pre-challenge, challenge, message and
row bound. The check also requires the hypotheses. -/
def columnOk (R : FoldingRound F ι c) (E : ProductEncoding F c ι) (j : ℕ)
    (pre : R.PreChal) (ch : R.Chal) (m : Fin (2 ^ (j + c + 1)) → F) (D : ℕ) : Bool :=
  hypOk R j m D && decide (∀ x, R.foldColumn pre ch (E.dom x)
      (E.toEvaluableCode.interleavedWord (j + 1) (castMessageBits j m) x) =
    E.toEvaluableCode.interleavedWord j (R.foldMessage pre ch m) x)

/-- The `room` bound of `FoldingRound.Complete` at one pre-challenge, challenge, message and row
bound. The check also requires the hypotheses. -/
def headroomOk (R : FoldingRound F ι c) (j : ℕ)
    (pre : R.PreChal) (ch : R.Chal) (m : Fin (2 ^ (j + c + 1)) → F) (D : ℕ) : Bool :=
  hypOk R j m D && decide (RowsSupportLT j (D + R.growth) (R.foldMessage pre ch m))

/-- The claim identity of `FoldingRound.Complete`: the honest updated claim holds on the folded
message. -/
def claimOk (R : FoldingRound F ι c) (j : ℕ) (pre : R.PreChal) (ch : R.Chal)
    (cl : LinearClaim F (j + c + 1)) (m : Fin (2 ^ (j + c + 1)) → F) : Bool :=
  decide ((R.updateClaim pre ch (R.honestMsg pre cl.weight m) cl).Holds (R.foldMessage pre ch m))

/-- The number of challenges for which the updated claim with round message `msg` holds on the
folded message. -/
def survivors (R : FoldingRound F ι c) (j : ℕ) (pre : R.PreChal)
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
def E17 : ProductEncoding F17 2 (Fin 6) := ProductEncoding.monomial dom17 2

/-- A message of `2 ^ 4` entries: two row bits for a fold of one row bit remaining, and two
message bits. -/
def m17 : Fin (2 ^ 4) → F17 := fun i => ((i.val * i.val + 3 * i.val + 5 : ℕ) : F17)

/-- The message `m17` with its rows cut to degree below `2`, which leaves room for an affine fold
at `c = 2`: the entries at message index `2` and above, that is, at indices `≥ 8`, are zero. -/
def m17' : Fin (2 ^ 4) → F17 := fun i => if i.val < 8 then m17 i else 0

/-- A claim that holds on `m17`: the multilinear value at a point. -/
def cl17 : LinearClaim F17 4 :=
  ⟨EvaluableWeight.eq ![2, 3, 5, 7], (EvaluableWeight.eq ![2, 3, 5, 7]).inner m17⟩

/-- A false claim on `m17`: the value is off by one. -/
def bad17 : LinearClaim F17 4 := ⟨cl17.weight, cl17.value + 1⟩

/-- The shift of the monomial basis on two message bits. -/
def X17 : MulX F17 2 := MulX.monomial F17 2

-- The shift moves entry `w` to entry `w + 1` and drops the last entry.
/-- info: ![0, 1, 2, 3] -/
#guard_msgs in
#eval (X17.mulX ![1, 2, 3, 4] : Fin 4 → F17)

-- `MulX.Spec` at `c = 2`: for a message below `D`, the shifted message is below `D + 1`, and
-- `x * enc m x = enc (mulX m) x`.
/-- info: true -/
#guard_msgs in
#eval decide (∀ x : Fin 6, ∀ Dm ∈ [((3 : ℕ), (![1, 2, 3, 0] : Fin 4 → F17)),
      (2, ![5, 9, 0, 0]), (1, ![0, 0, 0, 0]), (0, ![0, 0, 0, 0])],
    (∀ w : Fin 4, Dm.1 + 1 ≤ w.val → X17.mulX Dm.2 w = 0) ∧
      dom17 x * E17.toEvaluableCode.enc Dm.2 x = E17.toEvaluableCode.enc (X17.mulX Dm.2) x)

/-! ### Scalar fold -/

/-- The scalar fold on `ZMod 17`. -/
abbrev sc17 : FoldingRound F17 (Fin 6) 2 := FoldingRound.scalar F17 (Fin 6) 2

-- The scalar fold by `3` combines row `2 u` and row `2 u + 1` with weights `1 - 3 = -2` and
-- `3`: `-2 * 1 + 3 * 2 = 4` and `-2 * 3 + 3 * 4 = 6`.
/-- info: ![4, 6] -/
#guard_msgs in
#eval sc17.foldColumn (j := 1) PUnit.unit (3 : F17) 1 ![1, 2, 3, 4]

/-- info: true -/
#guard_msgs in
#eval columnOk sc17 E17 1 PUnit.unit (3 : F17) m17 4

/-- The history of two scalar rounds with the challenges `a` and then `b`. -/
def hist17 (a b : F17) : List (sc17.PreChal × sc17.Chal) := [(PUnit.unit, a), (PUnit.unit, b)]

-- The bit order: the oldest challenge folds the lowest bit. With Boolean challenges, oldest
-- first, the fold of a column reads the entry whose bit `i` is challenge `i`: the history
-- `1, 0` reads entry `1`, and the history `0, 1` reads entry `2`.
/-- info: (11, 12) -/
#guard_msgs in
#eval (sc17.foldList 0 (hist17 1 0) (n := 2) ![10, 11, 12, 13],
  sc17.foldList 0 (hist17 0 1) (n := 2) ![10, 11, 12, 13])

-- On messages, the same histories give rows `1` and `2`, and the history `3, 11` gives the rows
-- combined by the multilinear weights at `(3, 11)`.
/-- info: (true, true, true) -/
#guard_msgs in
#eval (decide (sc17.foldMsgs (hist17 1 0) (k := 2) m17 = rows 2 m17 1),
  decide (sc17.foldMsgs (hist17 0 1) (k := 2) m17 = rows 2 m17 2),
  decide (sc17.foldMsgs (hist17 3 11) (k := 2) m17 = foldRows ![3, 11] m17))

-- The history `0, 1` reads row `2`, not row `1`, so the check above can fail.
/-- info: false -/
#guard_msgs in
#eval decide (sc17.foldMsgs (hist17 0 1) (k := 2) m17 = rows 2 m17 1)

/-- info: true -/
#guard_msgs in
#eval columnOk sc17 E17 1 PUnit.unit (11 : F17) m17 4

/-- info: true -/
#guard_msgs in
#eval headroomOk sc17 1 PUnit.unit (3 : F17) m17 4

-- Even rows of degree below `2` stay below `2` under the scalar fold.
/-- info: true -/
#guard_msgs in
#eval headroomOk sc17 1 PUnit.unit (3 : F17) m17' 2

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
abbrev aff17 : FoldingRound F17 (Fin 6) 2 := FoldingRound.affine F17 (Fin 6) 2 X17

-- Row `u` is `G + (α + β z) F` with `α + β z = 3 + 5 = 8`: `2 + 8 * 1 = 10` and
-- `4 + 8 * 3 = 28 = 11`.
/-- info: ![10, 11] -/
#guard_msgs in
#eval aff17.foldColumn (j := 1) PUnit.unit ((3, 5) : F17 × F17) 1 ![1, 2, 3, 4]

/-- info: true -/
#guard_msgs in
#eval columnOk aff17 E17 1 PUnit.unit ((3, 5) : F17 × F17) m17' 2

/-- info: true -/
#guard_msgs in
#eval columnOk aff17 E17 1 PUnit.unit ((9, 0) : F17 × F17) m17' 2

-- The fold raises the row bound from `2` to `3`.
/-- info: true -/
#guard_msgs in
#eval headroomOk aff17 1 PUnit.unit ((3, 5) : F17 × F17) m17' 2

-- Without headroom the hypotheses fail: rows of `m17` are not below `2`.
/-- info: false -/
#guard_msgs in
#eval hypOk aff17 1 m17 2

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
    (let h := aff17.honestMsg PUnit.unit cl17.weight m17; { h with c₁ := h.c₁ + 1 })))

/-! ### Equal-degree affine fold -/

/-- The equal-degree affine fold on `ZMod 17`. -/
abbrev eq17 : FoldingRound F17 (Fin 6) 2 := FoldingRound.equalDegreeAffine F17 (Fin 6) 2 X17

-- Row `u` is `G + 8 (F + 7 G)`: `2 + 8 * (1 + 14) = 122 = 3` and
-- `4 + 8 * (3 + 28) = 252 = 14`.
/-- info: ![3, 14] -/
#guard_msgs in
#eval eq17.foldColumn (j := 1) (7 : F17) ((3, 5) : F17 × F17) 1 ![1, 2, 3, 4]

/-- info: true -/
#guard_msgs in
#eval columnOk eq17 E17 1 (7 : F17) ((3, 5) : F17 × F17) m17' 2

/-- info: true -/
#guard_msgs in
#eval headroomOk eq17 1 (7 : F17) ((3, 5) : F17 × F17) m17' 2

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
    (let h := eq17.honestMsg (7 : F17) cl17.weight m17; { h with u₀ := h.u₀ + 1 })))

-- With `θ = 0` the equal-degree fold is the deployed fold.
/-- info: true -/
#guard_msgs in
#eval decide (∀ ch : F17 × F17,
    eq17.foldMessage (0 : F17) ch m17 = aff17.foldMessage PUnit.unit ch m17 ∧
    (eq17.updateClaim (0 : F17) ch (eq17.honestMsg (0 : F17) cl17.weight m17) cl17).value =
      (aff17.updateClaim PUnit.unit ch (aff17.honestMsg PUnit.unit cl17.weight m17) cl17).value)

/-! ## `ZMod 29`, with one message bit and two row bits left after the round -/

private instance : Fact (Nat.Prime 29) := ⟨by decide⟩

/-- The field of the second checks. -/
abbrev F29 := ZMod 29

/-- A five-point domain `{2, …, 6}`. -/
def dom29 : Fin 5 ↪ F29 := ⟨fun i => (i.val : F29) + 2, by decide⟩

/-- The monomial encoding of messages of length `2 ^ 1` on `dom29`. -/
def E29 : ProductEncoding F29 1 (Fin 5) := ProductEncoding.monomial dom29 1

/-- A message of `2 ^ 4` entries: three row bits, of which one is folded, and one message bit. -/
def m29 : Fin (2 ^ 4) → F29 := fun i => ((7 * i.val * i.val + 2 * i.val + 11 : ℕ) : F29)

/-- The message `m29` with constant rows: the entries at indices `≥ 8` are zero. -/
def m29' : Fin (2 ^ 4) → F29 := fun i => if i.val < 8 then m29 i else 0

/-- A claim that holds on `m29`. -/
def cl29 : LinearClaim F29 (2 + 1 + 1) :=
  ⟨EvaluableWeight.eq ![4, 1, 9, 20], (EvaluableWeight.eq ![4, 1, 9, 20]).inner m29⟩

/-- A false claim on `m29`. -/
def bad29 : LinearClaim F29 (2 + 1 + 1) := ⟨cl29.weight, cl29.value + 3⟩

/-- The shift of the monomial basis on one message bit. -/
def X29 : MulX F29 1 := MulX.monomial F29 1

/-- The scalar fold on `ZMod 29`. -/
abbrev sc29 : FoldingRound F29 (Fin 5) 1 := FoldingRound.scalar F29 (Fin 5) 1

/-- The deployed affine fold on `ZMod 29`. -/
abbrev aff29 : FoldingRound F29 (Fin 5) 1 := FoldingRound.affine F29 (Fin 5) 1 X29

/-- The equal-degree affine fold on `ZMod 29`. -/
abbrev eq29 : FoldingRound F29 (Fin 5) 1 := FoldingRound.equalDegreeAffine F29 (Fin 5) 1 X29

-- `MulX.Spec` at `c = 1`: constant messages shift to messages below `2`.
/-- info: true -/
#guard_msgs in
#eval decide (∀ x : Fin 5, ∀ Dm ∈ [((1 : ℕ), (![5, 0] : Fin 2 → F29)), (0, ![0, 0])],
    (∀ w : Fin 2, Dm.1 + 1 ≤ w.val → X29.mulX Dm.2 w = 0) ∧
      dom29 x * E29.toEvaluableCode.enc Dm.2 x = E29.toEvaluableCode.enc (X29.mulX Dm.2) x)

-- The scalar fold takes the full message, and the affine folds take constant rows.
/-- info: (true, true, true) -/
#guard_msgs in
#eval (columnOk sc29 E29 2 PUnit.unit (13 : F29) m29 2,
  columnOk aff29 E29 2 PUnit.unit ((13, 6) : F29 × F29) m29' 1,
  columnOk eq29 E29 2 (4 : F29) ((13, 6) : F29 × F29) m29' 1)

/-- info: (true, true, true) -/
#guard_msgs in
#eval (headroomOk sc29 2 PUnit.unit (13 : F29) m29 2,
  headroomOk aff29 2 PUnit.unit ((13, 6) : F29 × F29) m29' 1,
  headroomOk eq29 2 (4 : F29) ((13, 6) : F29 × F29) m29' 1)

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

/-! ## Two affine rounds against the polynomial fold

Four rows `L₀, …, L₃` of degree below `2` fold in two rounds to one row, with `c = 3` message
bits, so that the folds have room: `2 + 2 ≤ 8`. The first round uses `(α₁, β₁) = (3, 5)` and
gives the rows `L₁ + (α₁ + β₁ X) L₀` and `L₃ + (α₁ + β₁ X) L₂`. The second round uses
`(α₂, β₂) = (7, 2)`. The polynomial fold is
`L₃ + (α₁ + β₁ X) L₂ + (α₂ + β₂ X) (L₁ + (α₁ + β₁ X) L₀)`. -/

/-- The monomial encoding of messages of length `2 ^ 3` on `dom17`. -/
def E17₃ : ProductEncoding F17 3 (Fin 6) := ProductEncoding.monomial dom17 3

/-- The deployed affine fold on `ZMod 17` with `c = 3`. -/
abbrev aff17₃ : FoldingRound F17 (Fin 6) 3 :=
  FoldingRound.affine F17 (Fin 6) 3 (MulX.monomial F17 3)

/-- The coefficients of the four rows `L₀ = 1 + 2 X`, `L₁ = 3 + X`, `L₂ = 2` and
`L₃ = 5 + 4 X`. -/
def rowCoeffs : List (List F17) := [[1, 2], [3, 1], [2], [5, 4]]

/-- The message of four rows of eight coefficients: entry `u + 4 w` is coefficient `w` of
row `u`. -/
def m17₂ : Fin (2 ^ (1 + 3 + 1)) → F17 := fun i =>
  ((rowCoeffs.getD (i.val % 4) []).getD (i.val / 4) 0)

/-- The message after the two rounds. -/
def folded17 : Fin (2 ^ (0 + 3)) → F17 :=
  aff17₃.foldMessage (j := 0) PUnit.unit ((7, 2) : F17 × F17)
    (aff17₃.foldMessage (j := 1) PUnit.unit ((3, 5) : F17 × F17) m17₂)

-- The polynomial fold by hand. `L₁ + (3 + 5 X) L₀ = 3 + X + (3 + 5 X)(1 + 2 X) = 6 + 12 X + 10 X²`
-- and `L₃ + (3 + 5 X) L₂ = 5 + 4 X + (3 + 5 X) 2 = 11 + 14 X`. The second round gives
-- `11 + 14 X + (7 + 2 X)(6 + 12 X + 10 X²) = 53 + 110 X + 94 X² + 20 X³`, which is
-- `2 + 8 X + 9 X² + 3 X³` modulo `17`.
/-- info: [2, 8, 9, 3, 0, 0, 0, 0] -/
#guard_msgs in
#eval List.ofFn fun i => (folded17 i).val

-- The two folds raise the row bound from `2` to `4`, and the evaluations at the domain match
-- the polynomial fold at every point.
/-- info: true -/
#guard_msgs in
#eval decide (RowsSupportLT 2 2 (castMessageBits 1 m17₂) ∧ RowsSupportLT 0 4 folded17 ∧ ∀ x : Fin 6,
  E17₃.toEvaluableCode.enc folded17 x =
    E17₃.toEvaluableCode.enc (rows 2 m17₂ 3) x +
      (3 + 5 * dom17 x) * E17₃.toEvaluableCode.enc (rows 2 m17₂ 2) x +
      (7 + 2 * dom17 x) * (E17₃.toEvaluableCode.enc (rows 2 m17₂ 1) x +
        (3 + 5 * dom17 x) * E17₃.toEvaluableCode.enc (rows 2 m17₂ 0) x))

/-! ## Witness rows at a single pair

One pair over `ZMod 17` on the domain `{0, 1, 2}`, with the even row zero and the odd row `X`.
The runtime checks evaluate the fold maps. The examples below them check the exceptional
challenge predicates on the same inputs. -/

/-- The domain `{0, 1, 2}` of `ZMod 17`. -/
def dom3 : Fin 3 ↪ F17 := ⟨fun i => (i.val : F17), by decide⟩

/-- The monomial encoding of messages of length `2 ^ 2` on `dom3`. -/
def E3 : ProductEncoding F17 2 (Fin 3) := ProductEncoding.monomial dom3 2

/-- The received word of one pair: even row `0`, odd row `X`. -/
def f3 : Fin (2 ^ (0 + 1)) → Fin 3 → F17 := fun v x => if v.val = 0 then 0 else dom3 x

/-- The scalar fold on `ZMod 17` over the domain `dom3`. -/
abbrev sc3 : FoldingRound F17 (Fin 3) 2 := FoldingRound.scalar F17 (Fin 3) 2

/-- The deployed affine fold on `ZMod 17` over the domain `dom3`. -/
abbrev aff3 : FoldingRound F17 (Fin 3) 2 := FoldingRound.affine F17 (Fin 3) 2 (MulX.monomial F17 2)

/-- The equal-degree affine fold on `ZMod 17` over the domain `dom3`. -/
abbrev eq3 : FoldingRound F17 (Fin 3) 2 :=
  FoldingRound.equalDegreeAffine F17 (Fin 3) 2 (MulX.monomial F17 2)

-- Scalar fold at `d = 0`, `r = 0`, `A = 3`: the folded word is zero at all three positions, so
-- the zero polynomial agrees with it on `A = 3` positions.
/-- info: true -/
#guard_msgs in
#eval decide (∀ x : Fin 3,
  sc3.foldColumn (j := 0) PUnit.unit (0 : F17) (dom3 x) (fun v => f3 v x) 0 = 0)

-- But no constant, the only polynomials of degree at most `0`, matches the odd row `X` at all
-- three positions. So the row recovery of `NonExceptionalWitnessLift` fails here, and the challenge
-- `r = 0` has to be exceptional.
/-- info: true -/
#guard_msgs in
#eval decide (∀ b : F17, ¬ ∀ x : Fin 3, b = dom3 x)

/-- The message of the witness rows `(0, X)` at `c = 2`: entry `u + 2 w` is coefficient `w` of
row `u`. -/
def m3 : Fin (2 ^ (0 + 2 + 1)) → F17 := fun i => if i.val = 3 then 1 else 0

-- Deployed fold at `d = 1`, `θ = α = β = 0`: the witness rows `(0, X)` fold to `X`, and the
-- column of their interleaved word is the received word, so the loss is zero.
/-- info: true -/
#guard_msgs in
#eval columnOk aff3 E3 0 PUnit.unit ((0, 0) : F17 × F17) m3 2

/-- info: true -/
#guard_msgs in
#eval decide (∀ x : Fin 3, aff3.foldColumn (j := 0) PUnit.unit ((0, 0) : F17 × F17) (dom3 x)
    (E3.toEvaluableCode.interleavedWord (0 + 1) (castMessageBits 0 m3) x) 0 = dom3 x ∧
  E3.toEvaluableCode.interleavedWord (0 + 1) (castMessageBits 0 m3) x = fun v => f3 v x)

-- The equal-degree fold at `θ = α = β = 0` needs two constants as witness rows, and its fold
-- of two constants `(a, b)` is the constant `b`, which cannot be `X` at all three positions.
/-- info: true -/
#guard_msgs in
#eval decide (∀ a b : F17, ¬ ∀ x : Fin 3,
  eq3.foldColumn (j := 0) (0 : F17) ((0, 0) : F17 × F17) (dom3 x) ![a, b] 0 = dom3 x)

open Polynomial ReedSolomon Finset

-- No degree-zero second witness can agree with the odd row on the whole domain.
example : sc3.exceptional (j := 0) dom3 0 3 f3 (PUnit.unit, (0 : F17)) := by
  let g : Fin 1 → Fin 3 → F17 := fun _ i => dom3 i
  change ∃ P, IsInterleavedScalarExceptional dom3 (Fin.evens f3)
    (fun u i => Fin.odds f3 u i - Fin.evens f3 u i) 0 3 0 0 P
  have hg : (fun u i => Fin.odds f3 u i - Fin.evens f3 u i) = g := by
    funext u i
    fin_cases u
    change dom3 i - 0 = dom3 i
    rw [sub_zero]
  rw [hg]
  have hs : interleavedAgreementSet dom3 (Fin.evens f3) g 0 0 (fun _ => 0) = univ := by
    ext i
    simp [Fin.evens, f3]
  refine ⟨fun _ => 0, fun _ => by simp, by simp [hs], ?_⟩
  intro U V _ hV hw
  have hv (i : Fin 3) : (V 0).eval (dom3 i) = dom3 i := by
    by_contra hn
    apply (Nat.not_lt_of_ge hw.2)
    exact card_pos.mpr ⟨i, mem_filter.mpr ⟨by simp [hs], 0, Or.inr hn⟩⟩
  have hd : (V 0).degree ≤ 0 := by simpa using hV 0
  have he : dom3 0 = dom3 1 := by
    rw [← hv 0, ← hv 1, eq_C_of_degree_le_zero hd, eval_C, eval_C]
  exact (by decide : (0 : Fin 3) ≠ 1) (dom3.injective he)

-- At zero multiplier the deployed rule can use the zero even row for every candidate.
example : ¬ aff3.exceptional (j := 0) dom3 1 3 f3 (PUnit.unit, ((0, 0) : F17 × F17)) := by
  rintro ⟨P, hP⟩
  have h := (isInterleavedAffineExceptional_one_iff dom3 (Fin.odds f3) (Fin.evens f3)
    1 3 1 0 0 P).mp hP
  have he : Fin.evens f3 0 = fun i => (0 : F17[X]).eval (dom3 i) := by
    funext i
    rw [eval_zero]
    rfl
  rw [he] at h
  exact not_isAffineExceptional_of_eval _ 0 (by simp) 0 0 _ h

-- The same multiplier forces the equal-degree rule's odd witness to equal X.
example : eq3.exceptional (j := 0) dom3 1 3 f3 ((0, 0, 0) : F17 × F17 × F17) := by
  have hs : interleavedEqualDegreeAgreementSet dom3 (Fin.evens f3) (Fin.odds f3)
      0 0 0 (fun _ => X) = univ := by
    ext i
    simp [equalDegreeWord, Fin.odds, f3]
  refine ⟨fun _ => X, fun _ => by simp, by simp [hs], ?_⟩
  intro U V _ hV he
  have hx : X = V 0 := by simpa [affineMultiplier] using he 0
  have hd := hV 0
  rw [← hx] at hd
  simp at hd

-- At degree zero the deployed rule requires a zero even row and allows a constant odd row.
example : aff3.RowDegreeBound (j := 0) 0 0 0 ∧ ¬ aff3.RowDegreeBound (j := 0) 0 0 1 ∧
    aff3.RowDegreeBound (j := 0) 0 1 1 ∧ ¬ eq3.RowDegreeBound (j := 0) 0 1 1 := by
  simp [FoldingRound.RowDegreeBound, aff3, FoldingRound.affine, eq3, FoldingRound.equalDegreeAffine]

-- The challenge spaces are inhabited even for a generic rule.
example {K : Type} [Field K] (R : FoldingRound K ι c) : Nonempty (R.PreChal × R.Chal) :=
  inferInstance

-- Only the challenge spaces need to be finite for this bound.
example {K : Type} [Field K] (R : FoldingRound K ι c) (dom : ι ↪ K) (j d A : ℕ)
    (ε ε' : ENNReal) (h : R.McaBound dom j d A ε) (hle : ε ≤ ε') :
    R.McaBound dom j d A ε' := h.mono R hle

/-! ## The security properties, instantiated

These checks instantiate each property at the concrete fields and encodings above. -/

example (E : ProductEncoding F17 2 (Fin 6)) :
    sc17.SecurityProperties E (fun j d A => interleavedScalarMcaError E.dom (2 ^ j) d A 0) :=
  FoldingRound.scalar_securityProperties E

-- Two pairs share the same scalar error bound as one pair.
example : sc17.McaBound dom17 1 3 6 (scalarMcaError dom17 3 6 0) :=
  FoldingRound.scalar_mcaBound_scalarMcaError dom17 1 3 6

example : aff17.SecurityProperties E17
    (fun j d A => ReedSolomon.interleavedAffineMcaError dom17 (2 ^ j) d A 1) :=
  FoldingRound.affine_securityProperties X17 E17 (MulX.monomial_spec dom17)

example : eq17.SecurityProperties E17
    (fun j d A => ReedSolomon.interleavedEqualDegreeMcaError dom17 (2 ^ j) d A 1) :=
  FoldingRound.equalDegreeAffine_securityProperties X17 E17 (MulX.monomial_spec dom17)

-- The claim-root bound of the deployed affine fold at the third round of `ZMod 29`.
example : aff29.ClaimSoundness 2 := FoldingRound.affine_claimSoundness X29 2

-- The equal-degree error is at most the affine error plus the Johnson list term.
example (hJ : Fintype.card (Fin 6) * 3 < (6 - 1) ^ 2) :
    eq17.McaBound dom17 1 3 6
      (ReedSolomon.interleavedAffineMcaError dom17 (2 ^ 1) 3 6 1 +
        ENNReal.ofReal
          (((⌊(Fintype.card (Fin 6) : ℝ) * ((6 : ℝ) - 1 - 3) /
            (((6 : ℝ) - 1) ^ 2 - Fintype.card (Fin 6) * 3)⌋₊ : ℕ) : ℝ) /
              Fintype.card F17)) :=
  FoldingRound.equalDegreeAffine_mcaBound_of_affine X17 dom17 1 3 6 hJ

-- The decoder accepts the converted wire pair over a field in any universe.
example {K : Type*} [Field K] [DecidableEq K] (σ r a b : K) :
    Sumcheck.Impl.Representation.evaluate K 2
        ((Sumcheck.Codec.omitCoeff (1 : Fin 3)).decode (Sumcheck.Rule.grid ![(0 : K), 1]) σ
          (scalarMsgEquivOmitCoeffOne σ (a, b))) r = scalarFoldValue σ r a b :=
  scalarFoldValue_eq_omitCoeff_one σ r a b

end WhirFoldingRoundTest

/-! ## Axiom checks -/

/--
info: 'Whir.ofRows_rows' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Whir.ofRows_rows

/--
info: 'Whir.rows_ofRows' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Whir.rows_ofRows

/--
info: 'Whir.FoldingRound.McaBound.mono' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Whir.FoldingRound.McaBound.mono

/--
info: 'Whir.interleavedScalarMcaError_one' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Whir.interleavedScalarMcaError_one

/--
info: 'Whir.FoldingRound.consistent_interleavedWord' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Whir.FoldingRound.consistent_interleavedWord

/--
info: 'Whir.scalarMsgEquivOmitCoeffOne' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Whir.scalarMsgEquivOmitCoeffOne

/--
info: 'Whir.scalarFoldValue_eq_omitCoeff_one' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Whir.scalarFoldValue_eq_omitCoeff_one

/--
info: 'Whir.FoldingRound.scalar_foldList' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Whir.FoldingRound.scalar_foldList

/--
info: 'Whir.FoldingRound.scalar_foldMsgs' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Whir.FoldingRound.scalar_foldMsgs

/--
info: 'Whir.FoldingRound.scalar_consistent_interleavedWord' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Whir.FoldingRound.scalar_consistent_interleavedWord

/--
info: 'Whir.FoldingRound.scalar_foldList_bitsOf' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Whir.FoldingRound.scalar_foldList_bitsOf

/--
info: 'Whir.FoldingRound.scalar_foldMsgs_bitsOf' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Whir.FoldingRound.scalar_foldMsgs_bitsOf

/--
info: 'Whir.FoldingRound.scalar_complete' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Whir.FoldingRound.scalar_complete

/--
info: 'Whir.FoldingRound.scalar_claimSoundness' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Whir.FoldingRound.scalar_claimSoundness

/--
info: 'Whir.FoldingRound.scalar_mcaBound' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Whir.FoldingRound.scalar_mcaBound

/--
info: 'Whir.FoldingRound.scalar_nonExceptionalWitnessLift' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Whir.FoldingRound.scalar_nonExceptionalWitnessLift

/--
info: 'Whir.interleavedScalarMcaError_le_scalarMcaError' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Whir.interleavedScalarMcaError_le_scalarMcaError

/--
info: 'Whir.FoldingRound.scalar_mcaBound_scalarMcaError' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Whir.FoldingRound.scalar_mcaBound_scalarMcaError

/--
info: 'Whir.FoldingRound.scalar_securityProperties' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Whir.FoldingRound.scalar_securityProperties

/--
info: 'Whir.MulX.monomial_spec' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Whir.MulX.monomial_spec

/--
info: 'Whir.FoldingRound.affine_complete' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Whir.FoldingRound.affine_complete

/--
info: 'Whir.FoldingRound.affine_claimSoundness' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Whir.FoldingRound.affine_claimSoundness

/--
info: 'Whir.FoldingRound.affine_mcaBound' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Whir.FoldingRound.affine_mcaBound

/--
info: 'Whir.FoldingRound.affine_nonExceptionalWitnessLift' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Whir.FoldingRound.affine_nonExceptionalWitnessLift

/--
info: 'Whir.FoldingRound.affine_securityProperties' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Whir.FoldingRound.affine_securityProperties

/--
info: 'Whir.FoldingRound.equalDegreeAffine_complete' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Whir.FoldingRound.equalDegreeAffine_complete

/--
info: 'Whir.FoldingRound.equalDegreeAffine_claimSoundness' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Whir.FoldingRound.equalDegreeAffine_claimSoundness

/--
info: 'Whir.FoldingRound.equalDegreeAffine_mcaBound' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Whir.FoldingRound.equalDegreeAffine_mcaBound

/--
info: 'Whir.FoldingRound.equalDegreeAffine_nonExceptionalWitnessLift' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Whir.FoldingRound.equalDegreeAffine_nonExceptionalWitnessLift

/--
info: 'Whir.FoldingRound.equalDegreeAffine_securityProperties' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Whir.FoldingRound.equalDegreeAffine_securityProperties

/--
info: 'Whir.FoldingRound.equalDegreeAffine_mcaBound_of_affine' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Whir.FoldingRound.equalDegreeAffine_mcaBound_of_affine
