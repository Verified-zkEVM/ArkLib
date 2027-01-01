/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/
import ArkLib.ToCompPoly.Univariate.ArithmeticConvolutionTrace
import ArkLib.ToCompPoly.Univariate.ArithmeticInterpolationBound
import ArkLib.ToCompPoly.Univariate.ArithmeticInterpolationCost
import ArkLib.ToCompPoly.Univariate.ArithmeticEvaluation

/-!
# Measured polynomial arithmetic trust checks

These classic clients guard the literal arithmetic erasure and the exact or bounded profiles
of raw convolution, trimming, power-sum evaluation, and cached interpolation. They also check the
coefficient windows of raw multiplication and the compiler rewrite that selects the loop.

Parts of this file were produced with Codex.
-/

/--
info: 'CompPoly.profileArithmetic_fst' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms CompPoly.profileArithmetic_fst

/--
info: 'CompPoly.Arithmetic.profileArithmetic_mulRaw' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms CompPoly.Arithmetic.profileArithmetic_mulRaw

/--
info: 'CompPoly.Arithmetic.mulRawFast_eq_entrySums' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms CompPoly.Arithmetic.mulRawFast_eq_entrySums

/--
info: 'CompPoly.Arithmetic.runLog_mulRaw' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms CompPoly.Arithmetic.runLog_mulRaw

/-! ### Operation order of raw multiplication

Both definitions use the same ordered windows for arrays of any size. Check one padded
product by spelling out its middle coefficient and the operations that produce it.
The meta check also pins the compiler rewrite to `mulRawFast`. -/

namespace MulRawTrace
open CompPoly CompPoly.Arithmetic OracleComp

variable {R : Type} [Semiring R] (a b c : R)

-- An empty right factor leaves two empty rows. Each costs one tick before the final tick.
example [Sub R] [Inv R] [DecidableEq R] :
    (runLog arithmeticAnswer (mulRaw #[] #[a, b, c])).map Sigma.fst = [.metadata] ∧
    (runLog arithmeticAnswer (mulRaw #[a, b, c] #[])).map Sigma.fst =
      [.metadata, .metadata, .metadata] := by
  rw [runLog_mulRaw, runLog_mulRaw]
  exact ⟨rfl, rfl⟩

example : CPolynomial.Raw.mulRawFast #[a, 0] #[b, c] =
    #[0 + a * b, 0 + a * c + 0 * b, 0 + 0 * c] := rfl

-- The first row uses six requests. The second adds the second product to the first sum,
-- even though that product vanishes. The two reads identify the factors without ambiguity.
example [Sub R] [Inv R] [DecidableEq R] :
    (((runLog arithmeticAnswer (mulRaw #[a, 0] #[b, c])).map Sigma.fst).drop 6).take 11 =
      [.metadata, .metadata, .coefficientRead #[a, 0] 0, .coefficientRead #[b, c] 1,
       .mul a c, .add 0 (a * c),
       .metadata, .coefficientRead #[a, 0] 1, .coefficientRead #[b, c] 0,
       .mul 0 b, .add (0 + a * c) (0 * b)] := by
  rw [runLog_mulRaw]
  rfl

open Lean in
run_meta do
  let env ← getEnv
  let target ← Compiler.CSimp.replaceConstant env (mkConst ``CPolynomial.Raw.mulRaw [Level.zero])
  let fast := ``CPolynomial.Raw.mulRawFast
  unless target.isConstOf fast && (Compiler.getImplementedBy? env fast).isNone &&
      !isExtern env fast do
    throwError "Expected the compiler to rewrite `Raw.mulRaw` to the Lean body of `Raw.mulRawFast`."

end MulRawTrace

/--
info: 'CompPoly.Arithmetic.profileArithmetic_trimRaw_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms CompPoly.Arithmetic.profileArithmetic_trimRaw_le

/--
info: 'CompPoly.Arithmetic.profileArithmetic_evalRaw' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms CompPoly.Arithmetic.profileArithmetic_evalRaw

/--
info: 'CompPoly.Arithmetic.profileArithmetic_interpolate_inv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms CompPoly.Arithmetic.profileArithmetic_interpolate_inv

/--
info: 'CompPoly.Arithmetic.profileArithmetic_interpolate_nodeRead' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms CompPoly.Arithmetic.profileArithmetic_interpolate_nodeRead

/--
info: 'CompPoly.Arithmetic.profileArithmetic_interpolate_valueRead' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms CompPoly.Arithmetic.profileArithmetic_interpolate_valueRead

/--
info: 'CompPoly.Arithmetic.profileArithmetic_interpolate_cubic_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms CompPoly.Arithmetic.profileArithmetic_interpolate_cubic_le

/--
info: 'CompPoly.Arithmetic.profileArithmetic_interpolate_add_sub_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms CompPoly.Arithmetic.profileArithmetic_interpolate_add_sub_le
