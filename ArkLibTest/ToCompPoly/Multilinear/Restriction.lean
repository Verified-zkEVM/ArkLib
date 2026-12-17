/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
import ArkLib.ToCompPoly.Multilinear.Restriction
import Mathlib.Algebra.Field.ZMod

/-!
# Multilinear table restriction tests

Executable checks and axiom guards for `ArkLib.ToCompPoly.Multilinear.Restriction`:
one-variable (`bindTop`, `bindBot`) and multi-variable (`restrictTop`, `restrictBot`) table
folding over `ZMod 7`.
-/

namespace CompPoly.CMlPolynomialEval.RestrictionTest

open CompPoly CMlPolynomialEval

private instance : Fact (Nat.Prime 7) := ⟨by decide⟩

/-- A two-variable table `[1, 2, 3, 4]` over `ZMod 7`. -/
def tab2 : CMlPolynomialEval (ZMod 7) 2 := #v[1, 2, 3, 4]

/-- A three-variable table `[1, 2, 3, 4, 5, 6, 0, 2]` over `ZMod 7`. -/
def tab3 : CMlPolynomialEval (ZMod 7) 3 := #v[1, 2, 3, 4, 5, 6, 0, 2]

-- Binding the top coordinate of `[1, 2, 3, 4]` at `5` gives `(1 - 5) [1, 2] + 5 [3, 4] = [4, 5]`.
-- Binding the bottom coordinate at `5` gives `[6, 1]` and matches `evalMleLayer`.
/-- info: true -/
#guard_msgs in
#eval bindTop (n := 1) tab2 5 == #v[4, 5] &&
  bindBot (n := 1) tab2 5 == #v[6, 1] &&
  bindBot (n := 1) tab2 5 == evalMleLayer tab2 5

-- Evaluating the one-variable restrictions agrees with evaluating the original table.
/-- info: true -/
#guard_msgs in
#eval evalMle (bindTop (n := 1) tab2 5) #v[2] == evalMle tab2 #v[2, 5] &&
  evalMle (bindBot (n := 1) tab2 5) #v[2] == evalMle tab2 #v[5, 2]

-- Restricting two coordinates from the top (`c = #[5, 3]` binds top to `5`, then next to `3`)
-- or from the bottom (`c = #[3, 5]` binds lowest to `3`, then next to `5`).
/-- info: true -/
#guard_msgs in
#eval evalMle (restrictTop (k := 1) 2 tab3 #v[5, 3]) #v[2] == evalMle tab3 #v[2, 3, 5] &&
  evalMle (restrictBot (k := 1) 2 tab3 #v[3, 5]) #v[2] == evalMle tab3 #v[3, 5, 2]

/--
info: 'CompPoly.CMlPolynomialEval.evalMle_bindTop' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms CompPoly.CMlPolynomialEval.evalMle_bindTop

/--
info: 'CompPoly.CMlPolynomialEval.evalMle_bindBot' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms CompPoly.CMlPolynomialEval.evalMle_bindBot

/--
info: 'CompPoly.CMlPolynomialEval.evalMle_restrictTop' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms CompPoly.CMlPolynomialEval.evalMle_restrictTop

/--
info: 'CompPoly.CMlPolynomialEval.evalMle_restrictBot' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms CompPoly.CMlPolynomialEval.evalMle_restrictBot

end CompPoly.CMlPolynomialEval.RestrictionTest
