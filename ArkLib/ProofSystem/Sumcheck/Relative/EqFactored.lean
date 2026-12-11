/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import ArkLib.ProofSystem.Sumcheck.Relative.Weighted
public import ArkLib.ProofSystem.Sumcheck.Relative.FinalEval

/-!
# The Gruen summand

A zero-check reduces the claim that `G` vanishes on the cube `{0, 1}^k` to the Sum-check claim
`∑ y ∈ {0, 1}^k, eq(τ, y) G(y) = 0` for a random point `τ`. Today's zero-check runs Sum-check over
`G.eqWeighted`, whose summand is the product `eq(τ, ·) · G`: its round polynomials have degree
`degG + 1`, and each round costs `(degG + 1) / |R|`.

Gruen's form keeps the factor `eq(τ, ·)` out of the round polynomial. Since
`eq(τ, y) = ∏ j, (τⱼ yⱼ + (1 − τⱼ)(1 − yⱼ))`, the eq factor is a product of one weight per
variable: `1 − τⱼ` at `yⱼ = 0` and `τⱼ` at `yⱼ = 1`. `G.eqFactored` is the weighted summand
(`WeightedSummand`) with the summand `G`, the grid `![0, 1]` and these weights. In a round on the
claim `(t, (g, τ))`, the prover sends

`h(X) = ∑ y ∈ {0, 1}^{k}, eq(τ_{≥1}, y) G(X, y)`,

of degree `degG`. The verifier checks Gruen's rule `(1 − τ₀) h(0) + τ₀ h(1) = t`
(`Rule.gruen`, `rule_eqFactored`), and the next target is `h(r)`. Each round costs `degG / |R|`.

The statement of `G.eqFactored` with `k` variables left is a pair `(g, τ)` of a statement of `G`
and the remaining coordinates `τ : Fin k → R`. Unlike `G.eqWeighted`, it holds no scalar: the eq
factor `τ₀ r + (1 − τ₀)(1 − r)` of a fixed variable leaves the claim, because the next target is
`h(r)` and not that factor times `h(r)`. With no variables left the claim states `G(r) = t`
(`mem_eqFactored_language_zero`), and the final check is that of `G`
(`Summand.FinalEval.eqFactored`).

The two summands state the same claims: `((t, (g, τ)), o)` is a true claim about `G.eqFactored`
exactly when `((t, (g, 1, τ)), o)` is a true claim about `G.eqWeighted` over the grid `![0, 1]`
(`mem_eqFactored_language_iff_eqWeighted`, `eqFactored_language`).

Gruen's rule puts weight `1` on the constant coefficient (`Rule.coeffWeight_gruen_zero`). The
codec `Codec.omitCoeff 0`, which sends every coefficient but `c₀`, is therefore lawful for it and
determines it (`Codec.omitCoeff_zero_lawful_gruen`, `Codec.omitCoeff_zero_determines_gruen`): the
verifier recovers `c₀ = t − α (c₁ + ⋯ + c_deg)` (`Codec.omitCoeff_zero_decode_gruen_coeff_zero`).
This is the round of Binius64's MLE-check and of leanVM's eq rounds.

## Main definitions

* `Sumcheck.Relative.Summand.eqFactored`: the Gruen summand of `G`.
* `Sumcheck.Relative.Summand.FinalEval.eqFactored`: the final check of the Gruen summand, the
  program of `G`.

## Main results

* `Sumcheck.Relative.Summand.mem_eqFactored_language`: a claim about `G.eqFactored` states
  `∑ y, (∏ j, wⱼ(yⱼ)) G(y) = t` with `wⱼ = ![1 − τⱼ, τⱼ]`.
* `Sumcheck.Relative.Summand.mem_eqFactored_language_iff_eqWeighted`,
  `Sumcheck.Relative.Summand.eqFactored_language`: the language of `G.eqFactored` is that of
  `G.eqWeighted` with scalar `1`.
* `Sumcheck.Relative.Summand.mem_eqFactored_language_zero`: the final claim states `G(r) = t`.
* `Sumcheck.Relative.Summand.eqFactored_fixStmts`,
  `Sumcheck.Relative.Summand.fixOracles_eqFactored`: after every variable is fixed, the statement
  and the oracles are those of `G`.
* `Sumcheck.Relative.Summand.rule_eqFactored`: the rule of a round is Gruen's rule at `τ₀`.
* `Sumcheck.Relative.Codec.omitCoeff_zero_lawful_gruen`,
  `Sumcheck.Relative.Codec.omitCoeff_zero_determines_gruen`,
  `Sumcheck.Relative.Summand.eqFactored_omitCoeff_zero_lawful`: `omitCoeff 0` is lawful for every
  round of the Gruen summand and determines its rule.

## Notes

The weighted form is Gruen's (*Some Improvements for the PIOP for ZeroCheck*, 2024), applied to
the round polynomial of each round.
-/

@[expose] public section

namespace Sumcheck.Relative

open CPoly Interactive
open Sumcheck.Impl.Representation (Message evaluate)

/-! ### The codec `omitCoeff 0` on Gruen's rule -/

namespace Codec

variable {R : Type} [CommRing R] [DecidableEq R] {deg : ℕ}

/-- **`omitCoeff 0` is lawful for Gruen's rule**: the rule puts weight `1` on the constant
coefficient (`Rule.coeffWeight_gruen_zero`, `omitCoeff_lawful_iff`). -/
theorem omitCoeff_zero_lawful_gruen (α : R) : (omitCoeff 0 : Codec R deg).Lawful (Rule.gruen α) :=
  (omitCoeff_lawful_iff 0 _).mpr (Rule.coeffWeight_gruen_zero α)

/-- **`omitCoeff 0` determines Gruen's rule**: every decoded polynomial satisfies the rule at the
claim, and a verifier that skips the check accepts the same transcripts
(`omitCoeff_determines_iff`). -/
theorem omitCoeff_zero_determines_gruen (α : R) :
    (omitCoeff 0 : Codec R deg).Determines (Rule.gruen α) :=
  (omitCoeff_determines_iff 0 _).mpr (Rule.coeffWeight_gruen_zero α)

/-- **The constant coefficient that `omitCoeff 0` recovers under Gruen's rule**: from the claim
`t` and the sent coefficients `c₁, …, c_deg`, it is `c₀ = t − α (c₁ + ⋯ + c_deg)`. -/
theorem omitCoeff_zero_decode_gruen_coeff_zero (α t : R) (msg : Fin deg → R) :
    ((omitCoeff 0 : Codec R deg).decode (Rule.gruen α) t msg).val.coeff 0 =
      t - α * ∑ i, msg i := by
  have h := omitCoeff_decode_coeff_self (0 : Fin (deg + 1)) (Rule.gruen α) t msg
  rw [Fin.val_zero] at h
  rw [h, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Fin.succAbove_zero, Rule.coeffWeight_gruen_of_ne_zero α (Fin.succ_ne_zero i), mul_comm]

end Codec

namespace Summand

variable {R : Type} [CommRing R] [DecidableEq R] {degG : ℕ} (G : Summand R degG)

/-! ### The Gruen summand -/

/-- **The Gruen summand of `G`**: the weighted summand that sums `eq(τ, y) G(y)` over the cube
with the eq factor as its weights. The statement with `k` variables left is a pair `(g, τ)` of a
statement `g` of `G` and the remaining coordinates `τ : Fin k → R`, and the oracles are those of
`G`. The summand is `G.poly g o`, with degree at most `degG` in each variable. The grid is
`![0, 1]`, and the variable `j` has the weights `1 − τⱼ` at `0` and `τⱼ` at `1`. Fixing the first
variable to `r` fixes it in `G` and drops `τ₀`. The tail-weight law holds by definition, since
`Fin.tail τ j = τ j.succ`. A claim `((t, (g, τ)), o)` states `∑ y, eq(τ, y) G(y) = t` over the
cube (`mem_eqFactored_language_iff_eqWeighted`). -/
def eqFactored : WeightedSummand R degG 2 where
  Stmt k := G.Stmt k × (Fin k → R)
  Oracle := G.Oracle
  poly x o := G.poly x.1 o
  fixStmt r x := (G.fixStmt r x.1, Fin.tail x.2)
  fixOracle := G.fixOracle
  poly_fix r x o := G.poly_fix r x.1 o
  grid := ![0, 1]
  weight x j := ![1 - x.2 j, x.2 j]
  weight_fixStmt _ _ _ := rfl

/-- The grid of the Gruen summand is `![0, 1]`. -/
@[simp]
theorem eqFactored_grid : G.eqFactored.grid = ![0, 1] :=
  rfl

/-- The weights of the variable `j` at the statement `(g, τ)` are `1 − τⱼ` at `0` and `τⱼ`
at `1`. -/
@[simp]
theorem eqFactored_weight {k : ℕ} (g : G.Stmt k) (τ : Fin k → R) (j : Fin k) :
    G.eqFactored.weight (g, τ) j = ![1 - τ j, τ j] :=
  rfl

/-- Fixing the first variable of a statement `(g, τ)` of the Gruen summand to `r` fixes it in `g`
and drops `τ₀`. -/
@[simp]
theorem eqFactored_fixStmt {k : ℕ} (r : R) (g : G.Stmt (k + 1)) (τ : Fin (k + 1) → R) :
    G.eqFactored.fixStmt r (g, τ) = (G.fixStmt r g, Fin.tail τ) :=
  rfl

/-- **The statement of the Gruen summand after every variable is fixed** is the statement of `G`
after every variable is fixed, with no coordinates left. -/
theorem eqFactored_fixStmts {k : ℕ} (r : Fin k → R) (g : G.Stmt k) (τ : Fin k → R) :
    G.eqFactored.fixStmts r (g, τ) = (G.fixStmts r g, Fin.elim0) := by
  induction k with
  | zero => exact congrArg (fun τ' => (G.fixStmts r g, τ')) (Subsingleton.elim _ _)
  | succ k ih => exact ih (Fin.tail r) (G.fixStmt (r 0) g) (Fin.tail τ)

/-- Fixing every variable of the oracles of the Gruen summand fixes them in the oracles of `G`. -/
@[simp]
theorem fixOracles_eqFactored {k : ℕ} (r : Fin k → R) :
    G.eqFactored.fixOracles r = G.fixOracles r := by
  induction k with
  | zero => rfl
  | succ k ih =>
    exact congrArg (fun m => OracleMap.comp m (G.fixOracle (r 0))) (ih (Fin.tail r))

/-- **The claims about the Gruen summand.** A claim `((t, (g, τ)), o)` holds exactly when
`∑ y : Fin k → Fin 2, (∏ j, ![1 − τⱼ, τⱼ] (y j)) · G(![0, 1] ∘ y) = t`, with `G = G.poly g o`. -/
theorem mem_eqFactored_language {k : ℕ} (t : R) (g : G.Stmt k) (τ : Fin k → R)
    (o : (G.Oracle k).Data) :
    ((t, (g, τ)), o) ∈ G.eqFactored.language k ↔
      ∑ y : Fin k → Fin 2, (∏ j, ![1 - τ j, τ j] (y j)) *
        (G.poly g o).val.eval ((![0, 1] : Fin 2 → R) ∘ y) = t :=
  Iff.rfl

omit [DecidableEq R] in
/-- The weight `![1 − a, a] b` of a point `b` of the grid `![0, 1]` is the Boolean `eq` factor
`a · b + (1 − a)(1 − b)`. -/
private theorem eqFactor_apply (a : R) (b : Fin 2) :
    (![1 - a, a] : Fin 2 → R) b =
      a * (![0, 1] : Fin 2 → R) b + (1 - a) * (1 - (![0, 1] : Fin 2 → R) b) := by
  fin_cases b <;> simp

/-- **The Gruen summand states the claims of `eqWeighted` with scalar `1`.** A claim
`((t, (g, τ)), o)` about `G.eqFactored` holds exactly when the claim `((t, (g, 1, τ)), o)` about
`G.eqWeighted` over the grid `![0, 1]` does: both state `∑ y, eq(τ, y) G(y) = t` over the cube
(`mem_eqWeighted_language`). -/
theorem mem_eqFactored_language_iff_eqWeighted {k : ℕ} (t : R) (g : G.Stmt k) (τ : Fin k → R)
    (o : (G.Oracle k).Data) :
    ((t, (g, τ)), o) ∈ G.eqFactored.language k ↔
      ((t, (g, 1, τ)), o) ∈ G.eqWeighted.language ![0, 1] k := by
  rw [mem_eqFactored_language, mem_eqWeighted_language, one_mul]
  simp only [eqFactor_apply]

/-- **The language of the Gruen summand is the language of `eqWeighted` with scalar `1`**: it is
the preimage of `G.eqWeighted.language ![0, 1] k` under the map that inserts the scalar `1` into
the statement, `(t, (g, τ)) ↦ (t, (g, 1, τ))`. -/
theorem eqFactored_language (k : ℕ) :
    G.eqFactored.language k =
      (fun q : (R × (G.Stmt k × (Fin k → R))) × (G.Oracle k).Data =>
        (((q.1.1, (q.1.2.1, (1 : R), q.1.2.2)) : R × G.eqWeighted.Stmt k), q.2)) ⁻¹'
        G.eqWeighted.language ![0, 1] k := by
  ext ⟨⟨t, g, τ⟩, o⟩
  exact G.mem_eqFactored_language_iff_eqWeighted t g τ o

/-- **The final claim of the Gruen summand states `G(r) = t`.** With no variables left, a claim
`((t, (g, τ)), o)` holds exactly when the constant summand `G.poly g o` is `t`. After the rounds
of Sum-check with challenges `r`, the statement is `G.fixStmts r g` and the oracle data is
`(G.fixOracles r).f o` (`eqFactored_fixStmts`, `fixOracles_eqFactored`), whose constant summand
is `G` at `r`. -/
theorem mem_eqFactored_language_zero (t : R) (g : G.Stmt 0) (τ : Fin 0 → R)
    (o : (G.Oracle 0).Data) :
    ((t, (g, τ)), o) ∈ G.eqFactored.language 0 ↔ (G.poly g o).val.eval Fin.elim0 = t := by
  rw [WeightedSummand.language_zero]
  exact G.eqFactored.toSummand.mem_language_zero ![0, 1] t (g, τ) o

/-- **Invariants of the Gruen summand.** If fixing a variable keeps the invariant `inv` of `G`,
it keeps the invariant of `G.eqFactored` that asks `inv` of the statement of `G` and the oracle
data. -/
theorem IsFixInvariant.eqFactored {W : Type}
    {inv : (k : ℕ) → G.Stmt k → (G.Oracle k).Data → W → Prop} (h : G.IsFixInvariant inv) :
    G.eqFactored.IsFixInvariant fun k x o w => inv k x.1 o w :=
  fun r x o w hw => h r x.1 o w hw

/-! ### The rule of a round -/

/-- **The rule of a round of the Gruen summand is Gruen's rule at `τ₀`**: on the statement
`(g, τ)`, the round checks `(1 − τ₀) h(0) + τ₀ h(1) = t`. -/
theorem rule_eqFactored {k : ℕ} (x : G.eqFactored.Stmt (k + 1)) :
    G.eqFactored.rule x = Rule.gruen (x.2 0) := by
  change Rule.mk (fun i => Node.pt ((![0, 1] : Fin 2 → R) i)) ![1 - x.2 0, x.2 0] =
    Rule.mk ![.pt 0, .pt 1] ![1 - x.2 0, x.2 0]
  congr 1
  funext i
  fin_cases i <;> rfl

/-- **`omitCoeff 0` is lawful for every round of the Gruen summand**: the rule of each round is
Gruen's rule (`rule_eqFactored`), which puts weight `1` on the constant coefficient. The weighted
round and loop on `G.eqFactored` with `omitCoeff 0` are therefore perfectly complete. -/
theorem eqFactored_omitCoeff_zero_lawful {k : ℕ} (x : G.eqFactored.Stmt (k + 1)) :
    (Codec.omitCoeff 0 : Codec R degG).Lawful (G.eqFactored.rule x) := by
  rw [rule_eqFactored]
  exact Codec.omitCoeff_zero_lawful_gruen _

/-- **`omitCoeff 0` determines the rule of every round of the Gruen summand.** The check of a
weighted round on `G.eqFactored` with `omitCoeff 0` therefore always passes
(`WeightedSummand.check_roundWith_of_determines`). -/
theorem eqFactored_omitCoeff_zero_determines {k : ℕ} (x : G.eqFactored.Stmt (k + 1)) :
    (Codec.omitCoeff 0 : Codec R degG).Determines (G.eqFactored.rule x) := by
  rw [rule_eqFactored]
  exact Codec.omitCoeff_zero_determines_gruen _

/-! ### The final check -/

namespace FinalEval

variable {G}

/-- **The program of the Gruen summand.** The summand and the oracles of `G.eqFactored` are those
of `G`, and the program is that of `G` on the statement of `G`. It decides the final claim
`G(r) = t` (`mem_eqFactored_language_zero`). -/
def eqFactored (E : G.FinalEval) : G.eqFactored.toSummand.FinalEval where
  eval x := E.eval x.1
  eval_eq x o := E.eval_eq x.1 o

end FinalEval

end Summand

end Sumcheck.Relative
