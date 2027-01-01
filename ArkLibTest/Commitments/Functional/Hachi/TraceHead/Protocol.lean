/-
Copyright (c) 2024-2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks, Quang Dao
-/
import ArkLib.Commitments.Functional.Hachi.TraceHead.Protocol
import ArkLib.Commitments.Functional.Hachi.QuadEval.Bridge

/-!
# The native trace head's computable check at `q = 5`, `d = 2`, `k = 1`

At `α = 1`, `κ = 0` the group `H` is `{id, σ₋₁}` and its fixed subring is the constants, so
`Tr_H(a + bX) = 2a`. For the packed point `x = 1` the packed monomial vector is `1 + X`, whose
conjugate is `1 - X`, and `Tr_H(Y·(1 - X)) = 2(a + b)` for `Y = a + bX`. The check
`Tr_H(Y·σ₋₁(ψ(x))) = (d/k)·v` therefore accepts exactly when `a + b = v`. The `#eval` checks
below run `checkComp` on both sides of that condition. The fixed-subring elements are built as
subtypes of constants, so no arithmetic of the (noncomputable) fixed subring is evaluated.
-/

open CompPoly ArkLib.Lattices.CyclotomicModulus
open ArkLib.Lattices.Hachi ArkLib.Lattices.Hachi.TraceHead
open ArkLib.Lattices.Ajtai.InnerOuter Interactive

namespace HachiTraceHeadProtocolTest

instance : Fact (Nat.Prime 5) := ⟨by decide⟩

abbrev A := Rq (powTwoCyclotomic (R := ZMod 5) 1)
abbrev B : Type := ↥(fixedSubring (R := ZMod 5) 1 (2 ^ 0))

theorem hk : 2 * 2 ^ 0 ∣ 2 ^ 1 := by decide

/-- The constant `n` as an element of the fixed subring. -/
def const (n : ℕ) : B := ⟨(n : A), natCast_mem _ n⟩

/-- `a + bX` in `R_5[X]/(X² + 1)`. -/
def rr (a b : ℕ) : A := Rq.mk _ (CPolynomial.ofArray #[(a : ZMod 5), (b : ZMod 5)])

/-- A statement with packed point `x = 1` and claimed value `v`. -/
def stmt (v : ℕ) : Statement 5 1 0 1 1 1 1 1 0 0 where
  u := fun _ => 0
  xl := #v[]
  xh := #v[]
  xp := #v[const 1]
  value := const v

-- `Y = 1 + 2X` has `a + b = 3`, so the check accepts the value `3`.
/-- info: true -/
#guard_msgs in
#eval checkComp 1 0 hk (stmt 3) (rr 1 2)

-- The same `Y` does not match the value `4`.
/-- info: true -/
#guard_msgs in
#eval !checkComp 1 0 hk (stmt 4) (rr 1 2)

-- `Y = 2 + 2X` has `a + b = 4`, so the check rejects the value `3`.
/-- info: true -/
#guard_msgs in
#eval !checkComp 1 0 hk (stmt 3) (rr 2 2)

-- The `X`-coefficient of `Y` enters the check: `Y = 0 + 3X` also has `a + b = 3`.
/-- info: true -/
#guard_msgs in
#eval checkComp 1 0 hk (stmt 3) (rr 0 3)

/-- **Completeness of the trace head at these parameters**, from the valid scalar claims to the
valid ring claims. -/
example (pp : PublicParamsD (powTwoCyclotomic (R := ZMod 5) 1) 1 (2 ^ 0) 1 1 (2 ^ 0) 1 1)
    (base : ZMod 5) (βSq γ bound : ℕ) :
    Choreo.PerfectlyComplete (traceHead 1 0 hk base)
      (plainRel (relScalarEval 1 0 hk (by decide) pp base βSq γ bound))
      (plainRel (relPolyEval (powTwoCyclotomic (R := ZMod 5) 1) pp base βSq γ bound)) :=
  traceHead_perfectlyComplete 1 0 hk (by decide) pp base βSq γ bound

/-- **The trace head composes with the bridge into `QuadEval`.** The trace head's output relation
`relPolyEval` is exactly the input relation of the unrestricted bridge theorem, so the two
completeness theorems compose, from the valid scalar claims to `QuadEval`'s input relation
`relIn`. -/
example (pp : PublicParamsD (powTwoCyclotomic (R := ZMod 5) 1) 1 (2 ^ 0) 1 1 (2 ^ 0) 1 1)
    (base : ZMod 5) (βSq γ bound : ℕ) :=
  Choreo.PerfectlyComplete.bind (traceHead_perfectlyComplete 1 0 hk (by decide) pp base βSq γ bound)
    (quadEvalBridge_perfectlyComplete (powTwoCyclotomic (R := ZMod 5) 1) pp base βSq γ bound)

end HachiTraceHeadProtocolTest
