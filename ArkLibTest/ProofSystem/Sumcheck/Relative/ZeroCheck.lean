/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
import ArkLib.ProofSystem.Sumcheck.Relative.ZeroCheck
import Mathlib.Algebra.Field.ZMod

/-!
# The zero-check reduction on two variables

These checks run the honest provers of `Sumcheck.Relative.Summand.zeroCheckChain` against its
verifier over `ZMod 17`, for plain Sum-check with degree bound `2` (`oracleSummand F 2`), with two
variables. The zero-check round draws the point `τ`, and the two Sum-check rounds draw the
challenges `r = (2, 7)`.

* `g = x₀ (1 - x₀) + x₁ (x₁ - 1)` vanishes on the cube `{0, 1}²` and is not zero. With
  `τ = (3, 5)` the chain accepts. The final scalar is
  `eq(τ, r) = (3 · 2 + (1 - 3)(1 - 2)) · (5 · 7 + (1 - 5)(1 - 7)) = 8 · 59 = 8 · 8 = 13`, the
  final oracle holds `g(2, 7) = 2 - 4 + 49 - 7 = 40 = 6`, and the final claim is `13 · 6 = 10`.
* `h = x₀ x₁` is nonzero at the one cube point `(1, 1)`, where it is `1`. The Sum-check claim of
  the zero-check round is `∑ y, eq(τ, y) h(y) = eq(τ, (1, 1)) = τ₀ τ₁`. With `τ = (3, 5)` this is
  `15`, not the target `0`, and the chain rejects. With the root `τ = (0, 5)` it is `0`: this is
  the bad event of the zero-check round, and the chain accepts a false input claim. The final
  scalar is then `eq((0, 5), (2, 7)) = (0 · 2 + 1 · (1 - 2)) · 8 = -8 = 9`, and the final claim is
  `9 · h(2, 7) = 9 · 14 = 126 = 7`.

The view of the accepting run on `g` gives back the point `τ = (3, 5)` and the challenges
`r = (2, 7)` (`zeroCheckPoint`, `zeroCheckChallenges`). At these values the output scalar is
`eq(τ, r) = 13` and the output oracle is `G.fixOracles r` of `g`, which holds `g(2, 7) = 6`, as
`output_zeroCheckChain_of_verifyWith_eq_some` states.

The values are computed by hand in `ZMod 17`. The last checks instantiate completeness and
soundness. With `k = 2` and `degG = 2`, the soundness error `k / |F| + k · (degG + 1) / |F|` is
`2 / 17 + 2 · 3 / 17 = 8 / 17`.
-/

namespace Sumcheck.RelativeZeroCheckTest

open scoped ENNReal NNReal
open CPoly Interactive Interaction OracleComp OracleSpec Sumcheck.Relative
  Sumcheck.Relative.Summand

/-- The test field `ZMod 17`. -/
abbrev F := ZMod 17

/-- `17` is prime, which gives `ZMod 17` its field structure. -/
instance : Fact (Nat.Prime 17) := ⟨by decide⟩

/-- The Boolean domain `{0, 1}`. -/
def D : Fin 2 → F := ![0, 1]

/-- Plain Sum-check over `F` with degree bound `2`: the oracle holds the summand. -/
abbrev G : Summand F 2 := oracleSummand F 2

/-- `g = x₀ (1 - x₀) + x₁ (x₁ - 1)`, which vanishes on `{0, 1}²` and is not zero. -/
def g : Input F 2 2 :=
  ⟨CMvPolynomial.X 0 * (1 - CMvPolynomial.X 0) + CMvPolynomial.X 1 * (CMvPolynomial.X 1 - 1),
    by decide +kernel⟩

/-- `h = x₀ x₁`, which is `1` at `(1, 1)` and `0` at the other points of `{0, 1}²`. -/
def h : Input F 2 2 :=
  ⟨CMvPolynomial.X 0 * CMvPolynomial.X 1, by decide +kernel⟩

/-- The challenge handler of the zero-check round, which answers `τ`. -/
def tauChallenge (τ : Fin 2 → F) (c : ChallengeNode oracleRoles (zeroCheckProtocol F 2)) :
    Id (challengeSpec oracleRoles (zeroCheckProtocol F 2) c) :=
  match c with
  | ⟨.inl _, _⟩ => pure τ
  | ⟨.inr ⟨_, c⟩, _⟩ => nomatch c

/-- The challenge handler of one Sum-check round over `G.eqWeighted`, with degree bound `3`,
which answers `r`. -/
def roundChallenge (r : F) (c : ChallengeNode oracleRoles (roundProtocol F 3)) :
    Id (challengeSpec oracleRoles (roundProtocol F 3) c) :=
  match c with
  | ⟨.inl ⟨⟩, h⟩ => nomatch h
  | ⟨.inr ⟨_, .inl ⟨⟩⟩, _⟩ => pure r
  | ⟨.inr ⟨_, .inr ⟨⟨⟩, n⟩⟩, _⟩ => n.elim

/-- The challenge handler of the zero-check chain, which answers `τ`, then `2` and then `7`. -/
def challenges (τ : Fin 2 → F) :
    QueryImpl (challengeSpec oracleRoles (G.zeroCheckChain 2).chain.protocol) Id where
  toFun := combineDraw oracleRoles (zeroCheckProtocol F 2) _ (tauChallenge τ) fun _ =>
    combineDraw oracleRoles (roundProtocol F 3) _ (roundChallenge 2) fun _ =>
      combineDraw oracleRoles (roundProtocol F 3) _ (roundChallenge 7) fun _ c => nomatch c.val

/-- The public coins, which the honest prover never reads. -/
def coins : QueryImpl unifSpec Id where
  toFun n := pure ⟨0, Nat.zero_lt_succ n⟩

/-- Run the honest provers of the zero-check chain against its verifier on the claim about the
oracle polynomial `p`, with the point `τ` and the challenges `2` and `7`. -/
def run (p : Input F 2 2) (τ : Fin 2 → F) :=
  simulateQ (coins + challenges τ)
    (((G.zeroCheckProvers ⊤ 2).reduction (G.zeroCheckChain 2).compatibility).runOutcome () p ())

/-! ### A summand that vanishes on the cube -/

-- `g` vanishes at the four points of the cube and is `6` at `(2, 7)`.
/-- info: true -/
#guard_msgs in
#eval (List.all [![0, 0], ![1, 0], ![0, 1], ![1, 1]] fun y : Fin 2 → F => g.val.eval y == 0) &&
  g.val.eval ![2, 7] == 6

-- The chain accepts. The final scalar is `eq(τ, (2, 7)) = 13`, the final oracle holds
-- `g(2, 7) = 6`, and the final claim is `13 · 6 = 10`.
/-- info: true -/
#guard_msgs in
#eval
  match (run g ![3, 5]).2.2 with
  | some ((claim, ((), c, _)), final) =>
    c == 13 && c == (CMvPolynomial.eqPolynomial (![3, 5] : Fin 2 → F)).eval ![2, 7] &&
      final.val.eval Fin.elim0 == 6 && claim == 10 && claim == c * g.val.eval ![2, 7]
  | none => false

-- The view of the accepting run gives the point `τ = (3, 5)` (`zeroCheckPoint`) and the
-- challenges `r = (2, 7)` (`zeroCheckChallenges`). At these values the run's output statement is
-- `(G.fixStmts r (), eq(τ, r), _)` with `eq(τ, r) = 13`, and its output oracle is
-- `G.fixOracles r` of `g`, which holds `g(2, 7) = 6`.
/-- info: true -/
#guard_msgs in
#eval
  let run := run g ![3, 5]
  let v := toView _ run.1
  let τ := G.zeroCheckPoint 2 v
  let r := G.zeroCheckChallenges 2 v
  List.ofFn τ == [3, 5] && List.ofFn r == [2, 7] &&
    match run.2.2 with
    | some ((_, ((), c, _)), final) =>
      c == 13 && c == (CMvPolynomial.eqPolynomial τ).eval r &&
        final.val.eval Fin.elim0 == 6 && ((G.fixOracles r).f g).val.eval Fin.elim0 == 6
    | none => false

/-! ### A summand that is nonzero at one point of the cube -/

-- The Sum-check claim `∑ y, eq(τ, y) h(y) = τ₀ τ₁` is `15` for `τ = (3, 5)` and `0` for the root
-- `τ = (0, 5)`.
/-- info: true -/
#guard_msgs in
#eval
  let sum (τ : Fin 2 → F) : F := ∑ y : Fin 2 → Fin 2,
    (CMvPolynomial.eqPolynomial τ).eval (D ∘ y) * h.val.eval (D ∘ y)
  sum ![3, 5] == 15 && sum ![0, 5] == 0

-- With `τ = (3, 5)` the chain rejects.
/-- info: true -/
#guard_msgs in
#eval (run h ![3, 5]).2.2.isNone

-- With the root `τ = (0, 5)` the chain accepts the false input claim. The final scalar is
-- `eq((0, 5), (2, 7)) = 9`, and the final claim `9 · h(2, 7) = 7` is true.
/-- info: true -/
#guard_msgs in
#eval
  match (run h ![0, 5]).2.2 with
  | some ((claim, ((), c, _)), final) =>
    c == 9 && final.val.eval Fin.elim0 == 14 && claim == 7
  | none => false

/-! ### The output of the chain -/

/-- **The output scalar of the zero-check chain over `G`.** On every accepted run, the output
scalar is `eq(τ, r)` for the point `τ` and the challenges `r` of the view, and the output oracle
is `G.fixOracles r` of the input oracle (`output_zeroCheckChain_of_verifyWith_eq_some`). -/
example {v : ViewTranscript (G.zeroCheckChain 2).chain.protocol}
    {data : (pathBundle (G.Oracle 2) (G.zeroCheckChain 2).chain.protocol v.path).Data}
    {out : F × G.eqWeighted.Stmt 0}
    (h : (G.zeroCheckChain 2).verifier.verifyWith () v data = some out) :
    out.2.2.1 = (CMvPolynomial.eqPolynomial (G.zeroCheckPoint 2 v)).eval
        (G.zeroCheckChallenges 2 v) ∧
      ((G.zeroCheckChain 2).verifier.outputMap () v).f data =
        (G.fixOracles (G.zeroCheckChallenges 2 v)).f data.1 :=
  ⟨congrArg (fun o => o.1.2.2.1) (G.output_zeroCheckChain_of_verifyWith_eq_some h),
    G.outputData_zeroCheckChain 2 () v data⟩

/-! ### Security -/

/-- Perfect completeness of the zero-check chain over `G`, with no prover state. -/
example (chs : QueryImpl (challengeSpec oracleRoles (G.zeroCheckChain 2).chain.protocol)
    ProbComp) :
    ((G.zeroCheckProvers ⊤ 2).reduction (G.zeroCheckChain 2).compatibility).completeness
      (.ofStateless chs) (G.zeroCheckRelation ⊤ 2)
      (G.eqWeighted.relation ![0, 1] (fun k x o w => (⊤ : (k : ℕ) → G.Stmt k →
        (G.Oracle k).Data → Unit → Prop) k x.1 o w) 0) 0 :=
  G.zeroCheckChain_completeness IsFixInvariant.top 2 chs

/-- **Soundness of the zero-check chain over `G`** with error `2 / 17 + 2 · 3 / 17 = 8 / 17`. -/
theorem zeroCheckChain_soundness_eight_div :
    (G.zeroCheckChain 2).verifier.soundness (.ofStateless ⟨(G.zeroCheckChain 2).chain.draw⟩)
      (G.zeroCheckLanguage 2) (G.eqWeighted.language ![0, 1] 0) ((8 / 17 : ℝ≥0) : ℝ≥0∞) := by
  have h := G.zeroCheckChain_soundness 2
  rwa [ZMod.card, ← ENNReal.coe_natCast, ← ENNReal.coe_mul, ← ENNReal.coe_add,
    show ((2 : ℕ) : ℝ≥0) / ((17 : ℕ) : ℝ≥0) + ((2 : ℕ) : ℝ≥0) * (((2 + 1 : ℕ) : ℝ≥0) /
      ((17 : ℕ) : ℝ≥0)) = 8 / 17 by norm_num] at h

end Sumcheck.RelativeZeroCheckTest
