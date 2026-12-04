/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen, Yuxi Zheng, Michele Orrù
-/

import ArkLib.Security.PermutationProgramming.KilledProgramming

/-!
# Executable permutation table operations

The bookkeeping used by the DSFS permutation proof remains computable even though its
probability distributions and ideal permutation samplers are mathematical views.
-/

namespace DuplexPermutationComputabilityTest

open OracleComp.PermutationProgramming.KilledProgramming

def recordedEdges : List (Bool × Bool) :=
  let empty : Tables Bool := ⟨[], []⟩
  let normal := empty.recordNormal (.inl true) false
  (normal.recordProgram false true).combined

example : recordedEdges = [(true, false), (false, true)] := by decide

#eval recordedEdges

end DuplexPermutationComputabilityTest
