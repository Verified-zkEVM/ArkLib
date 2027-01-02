/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen
-/

import ArkLib.ProofSystem.Binius.Binius64.Encoding

/-!
# Interleaved encoding controls

Two independent affine polynomials distinguish the lane index from the domain
index. Evaluations at the four domain points also exercise a nonzero twiddle.
The cubic fixture distinguishes the two coefficient bits.

Parts of this file were produced with Antigravity, Claude, and Codex.
-/

namespace Binius.Binius64.Encoding

private def symbol (n : Nat) : Ghash :=
  BF128Ghash.ofBitVec (BitVec.ofNat 128 n)

private def twoLanes : Array Ghash :=
  #[symbol 1, symbol 2, symbol 3, symbol 4]

private def expected : Array Ghash :=
  (Array.range 4).flatMap fun index =>
    let point := gaoMateerPoint 2 index
    #[symbol 1 + point * symbol 3, symbol 2 + point * symbol 4]

private def cubicCoefficients : Array Ghash :=
  #[symbol 1, symbol 2, symbol 4, symbol 8]

private def cubicEvaluations : Array Ghash :=
  (Array.range 8).map fun index =>
    let x := gaoMateerPoint 3 index
    let w := x * x + x
    symbol 1 + symbol 2 * x + symbol 4 * w + symbol 8 * (x * w)

/-- info: (true, true) -/
#guard_msgs in
#eval (encodeInterleaved 1 1 1 twoLanes == some expected,
  (encodeInterleaved 1 1 1 #[symbol 1]).isNone)

/-- info: true -/
#guard_msgs in
#eval encodeInterleaved 2 1 0 cubicCoefficients == some cubicEvaluations

/--
info: 'Binius.Binius64.Encoding.getD_encodeInterleaved_eq_eval' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms getD_encodeInterleaved_eq_eval

end Binius.Binius64.Encoding
