/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
import ArkLib.ProofSystem.Sumcheck.Message.Quadratic
import Mathlib.Data.ZMod.Basic

/-!
# Compressed quadratic message tests
-/

namespace Sumcheck.QuadraticTest

-- Changing the claim from 4 to 5 changes the linear coefficient from zero to one.
/-- info: (5, 1) -/
#guard_msgs in
#eval (quadraticEval (R := ZMod 7) 4 (1, 2) 3, quadraticEval (R := ZMod 7) 5 (1, 2) 3)

example {R : Type} [CommRing R] (c : R) (m : R × R) :
    (quadratic c m).val.eval 0 + (quadratic c m).val.eval 1 = c :=
  eval_zero_add_eval_one_quadratic c m

end Sumcheck.QuadraticTest
