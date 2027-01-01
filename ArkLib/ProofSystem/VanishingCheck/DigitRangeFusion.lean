/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nico Arqueros
-/
module

public import ArkLib.Interactive.Choreo.CompletenessError
public import ArkLib.ProofSystem.VanishingCheck.DigitRangeReduction

/-!
# The fused relation Sum-check for the digit range claim

This file formalizes the fused relation Sum-check of [DBKVBGLZT26, §7.4, (125)] for a public
row and target that the caller supplies. One cubic Sum-check over the committed table `w`
checks three claims at once:

* the relation term: `row m w = V`, the dot product of the public row `m` with `w`;
* the range tree's last claim `(r, s_claim)`: `s_claim` is the value `s̃(r)` of the multilinear
  extension `s̃` of the paired table `s(x) = w(x)(w(x) + 1)` (`paired ∘ w`);
* the binary test of Remark 6.2. The fused step checks `maskedPaired I w r = 0` at the supplied
  point `r`. In `combined`, the last range stage draws `r` at random, making this a test that
  every digit on `I` is −1 or 0.

Its output is one evaluation claim about `w`.

## The protocol

`fused m I V` runs four steps. The multilinear extensions of `w` and `m` are `w̃` and `m̃`.
`eq_I(r, ·)` is the multilinear extension of `x ↦ eq(r, x)` set to zero outside `I` (`eqOn`).
It is not the product of `eq(r, ·)` with the multilinear extension of the indicator of `I`.

```text
1. binary  If I is nonempty, the verifier draws ζ. Otherwise ζ = 0 and no challenge is drawn.
2. gamma   The verifier draws γ. The claimed sum is t₀ = V + γ·s_claim.
3. rounds  k rounds of Sum-check on the summand of (125),
             P(X) = w̃(X)·m̃(X) + (γ·eq(r, X) + ζ·eq_I(r, X))·w̃(X)·(w̃(X) + 1).
           In round i the prover sends the constant, quadratic and cubic coefficients of
             gᵢ(X) = ∑ over x ∈ {0,1}^(k-i) of P(u₁, …, uᵢ₋₁, X, x).
           The verifier recovers the linear coefficient from gᵢ(0) + gᵢ(1) = tᵢ₋₁,
           draws uᵢ and sets tᵢ = gᵢ(uᵢ).
4. finish  The prover sends v = w̃(u). The verifier checks
             v·m̃(u) + (γ·eq(r, u) + ζ·eq_I(r, u))·v·(v + 1) = t_k
           and outputs the claim (u, v) about w.
```

The two draws are independent and may coincide. Each variable of `P` has degree at most
three, and the rounds fix the variables in order, first to last. Since the verifier derives the
linear coefficient from the claimed sum, the sum check of each round always passes
(`Sumcheck.Summand.check_roundWith_of_determines`). Only step 4 can reject a transcript of
`fused`. It checks the summand using the reported `v` and leaves `w̃(u) = v` for the next
protocol to verify.

`sum_polynomial` computes the Boolean sum of `P`: it is
`row m w + ζ * maskedPaired I w r + γ * s̃(r)`. Here `maskedPaired I w r` is the value at `r`
of the multilinear extension of the paired table after it is set to zero outside `I`. On a true
input the middle term is zero and `s̃(r) = s_claim`, so the claimed sum of step 2 is correct.

| Lean | [DBKVBGLZT26] |
| --- | --- |
| `m`, `row m w` | `m_τ1` on the cube, the relation term `∑ₓ w(x) m_τ1(x)` |
| `V` | `V_α,τ1` |
| `I` | `I_bin` |
| `Mix.r`, `Mix.ζ`, `Mix.γ` | `r_virt`, `ζ_bin`, `γ` |
| `paired ∘ w` | the table `s(x) = w(x)(w(x) + 1)` |
| `c.2` for the incoming claim `c : Claim F k` | `s_claim`, the claimed value of `s̃(r_virt)` |
| `eqOn I r` | `eq_I_bin(r_virt, ·)` |
| `polynomial` | the summand of (125) |
| `point`, the reported value `v` | `r₂`, `v_W` |

## Results

* `perfectlyComplete`, `exists_rbrSoundness` and `nonAdaptiveSoundness` state completeness and
  soundness of `fused` in ArkLib's standard notions. The input language `input` asks for the
  row equation, `maskedPaired I w r = 0` at the incoming point `r` only, and a true range
  claim. The soundness numerator is `3k + 1`, plus one for nonempty support (`numerator`).
* `input_of_sums` separates the two coefficients. Certified sums at two distinct values of `γ`,
  for each of two values of `ζ` (distinct when `I` is nonempty), give the input.
* `binary_of_vanishes` proves the interpolation step of Lemma 10.37(ii). Suppose each internal
  node of a supplied nested challenge tree has at least two children and the sibling challenges
  are pairwise distinct. If `maskedPaired I w` vanishes at every leaf, every digit on `I` is −1
  or 0.
* `combined` runs the range tree and then `fused` on the same table. For any fixed table
  outside `combinedInput`, `combined_nonAdaptiveSoundness` bounds the probability of passing
  the checks and leaving a true evaluation claim. If a binary digit fails, the last range stage
  already supplies the random point needed to test `maskedPaired`, as in the proof of
  Lemma 10.42 (p. 98). Its cost of one per coordinate fits in the range budget. Otherwise the
  range and row bound applies. `combined_perfectlyComplete` states completeness.

These are ordinary soundness statements: no theorem in this file extracts a witness. The
soundness proof uses `sampleTree` to track the masked paired table. Its error bound uses
noncomputable division on `ℝ≥0∞`. The prover and verifier run without constructing this tree.

## Scope

The relation term enters only through the fixed row `m` and target `V`. These parts of
[DBKVBGLZT26] are not formalized:

* deriving `m` and `V` from the Figure 5 rows at `α` and `τ₁` by (123) on the quotient-lift
  route or (124) on the quotient-free route, and proving the batching bound for that layout. On
  the quotient-free route, `RingSwitching.Residue.prEvent_batch_eq_zero_le_of_mixed` already gives
  (122) for a supplied table of residuals with fixed slots;
* evaluating `m̃(u)` and `eq_I(r, u)` succinctly (§7.5 and Remark 6.2). The verifier here
  constructs the multilinear extensions from the full Boolean tables and evaluates the
  resulting polynomials at `u`;
* the Euclidean route, which merges (93) into the same Sum-check, and the scan `σ_S` of (126)
  or its offload (Section 9);
* extracting a witness and opening the final claim against a commitment.

## References

* [Dao, Q., Bodaghi, O., Khajehpour, A., Vitto, G., Badakhshan, M., Georghiades, M.,
  Liu, F., Zhang, J., and Thaler, J., *Akita: A High-Performance Lattice-Based
  Polynomial Commitment Scheme*][DBKVBGLZT26], Remark 6.2, §7.4 (125), Lemma 10.37(ii)
  and the binary constraint in the proof of Lemma 10.42 (p. 98).

Parts of this file were produced with OpenAI Codex.
-/

@[expose] public section

namespace VanishingCheck.DigitRange.Fusion

open CPoly Interactive Sumcheck Interaction OracleComp PFunctor FreeM CoreDefinitions
open scoped ENNReal NNReal Interactive.Choreo.ProtocolNotation
open Reduction (table Prefix Bound Keeps)
attribute [local instance] Reduction.appendChallenges

/-- Boolean indices for a table with `k` coordinates. -/
abbrev Cube (k : ℕ) := Fin k → Fin 2

/-- The mixing data of (125): the range tree's last point and the coefficients of the binary
term and of the range claim. -/
structure Mix (F : Type) (k : ℕ) where
  /-- The range tree's last point, `r_virt` in [DBKVBGLZT26]. -/
  r : Fin k → F
  /-- The coefficient `ζ_bin` of the binary term, zero for empty support. -/
  ζ : F
  /-- The coefficient of the range claim. -/
  γ : F

variable {F : Type} [Field F] [DecidableEq F] {k n : ℕ}
variable (m : Cube k → F) (I : Finset (Cube k))

/-- The relation term of (125): the dot product of the public row `m` with the table `w`. -/
def row (w : Cube k → F) : F := ∑ x, w x * m x

/-- `eq_I(r, ·)`: the multilinear extension of the equality weights `x ↦ eq(r, x)` after
setting them to zero outside `I` (Remark 6.2). -/
def eqOn (r : Fin k → F) : CMvPolynomial k F :=
  CMvPolynomial.MLE fun x ↦ if x ∈ I then
    (CMvPolynomial.eqPolynomial r).eval (x : Fin k → F) else 0

/-- The value at `r` of the multilinear extension of the paired table `paired ∘ w` after
setting it to zero outside `I`. -/
def maskedPaired (w : Cube k → F) (r : Fin k → F) : F :=
  (CMvPolynomial.MLE fun x ↦ if x ∈ I then paired (w x) else 0).eval r

/-- The masked paired table vanishes everywhere exactly when every digit on `I` is −1 or 0. -/
theorem maskedPaired_eq_zero_iff (w : Cube k → F) :
    (∀ r, maskedPaired I w r = 0) ↔ ∀ x ∈ I, w x = -1 ∨ w x = 0 := by
  constructor
  · intro h x hx
    have he := h (x : Fin k → F)
    rw [maskedPaired, CMvPolynomial.eval_MLE_boolean, ite_eq_left hx, paired, mul_eq_zero] at he
    exact he.elim Or.inr (fun hz ↦ Or.inl (eq_neg_of_add_eq_zero_left hz))
  · intro h r
    have hz : (fun x ↦ if x ∈ I then paired (w x) else 0) = fun _ ↦ 0 := by
      funext x
      by_cases hx : x ∈ I
      · rcases h x hx with e | e <;> simp [paired, e]
      · simp [hx]
    rw [maskedPaired, hz, eval_equiv, CMvPolynomial.fromCMvPolynomial_MLE, MvPolynomial.MLE_eval]
    simp

/-- The weight `γ·eq(r, ·) + ζ·eq_I(r, ·)` of the quadratic term `w̃·(w̃ + 1)` in (125). -/
def weight (c : Mix F k) : CMvPolynomial k F :=
  CMvPolynomial.C c.γ * CMvPolynomial.eqPolynomial c.r +
    CMvPolynomial.C c.ζ * eqOn I c.r

/-- The summand `w̃·m̃ + weight·w̃·(w̃ + 1)` of (125), where `w̃` and `m̃` are the multilinear
extensions of `w` and `m`. Each variable has degree at most three. -/
def polynomial (c : Mix F k) (w : Cube k → F) : Input F 3 k :=
  let W := CMvPolynomial.MLE w
  ⟨W * CMvPolynomial.MLE m + weight I c * (W * (W + CMvPolynomial.C 1)), fun i ↦ by
    have hw : W.degreeOf i ≤ 1 := CMvPolynomial.degreeOf_MLE_le _ _
    have hv : (weight I c).degreeOf i ≤ 1 := by
      refine (degreeOf_add_le i _ _).trans (max_le ?_ ?_)
      · refine (degreeOf_mul_le i _ _).trans ?_
        rw [degreeOf_C, zero_add]
        exact CMvPolynomial.degreeOf_eqPolynomial_le _ _
      · refine (degreeOf_mul_le i _ _).trans ?_
        rw [degreeOf_C, zero_add]
        exact CMvPolynomial.degreeOf_MLE_le _ _
    refine (degreeOf_add_le i _ _).trans (max_le ?_ ?_)
    · exact (degreeOf_mul_le i _ _).trans
        ((Nat.add_le_add hw (CMvPolynomial.degreeOf_MLE_le _ _)).trans (by decide))
    · refine (degreeOf_mul_le i _ _).trans (Nat.add_le_add (d := 2) hv ?_)
      refine (degreeOf_mul_le i _ _).trans (Nat.add_le_add (d := 1) hw ?_)
      refine (degreeOf_add_le i _ _).trans (max_le hw ?_)
      rw [degreeOf_C]
      decide⟩

/-- The summand at the final point `u`, computed from public data and the reported value
`v = w̃(u)`. The verifier checks it against the last claimed sum. -/
def finalValue (c : Mix F k) (u : Fin k → F) (v : F) : F :=
  v * (CMvPolynomial.MLE m).eval u + (weight I c).eval u * paired v

/-- The honest witness evaluation gives exactly the final summand. -/
theorem eval_polynomial (c : Mix F k) (w : Cube k → F) (u : Fin k → F) :
    (polynomial m I c w).val.eval u = finalValue m I c u ((CMvPolynomial.MLE w).eval u) := by
  simp only [polynomial, finalValue, paired, CMvPolynomial.eval_add, CMvPolynomial.eval_mul,
    CMvPolynomial.eval_C]

/-- On the cube, `eq_I(r, ·)` is the equality weight on `I` and zero elsewhere. -/
theorem eval_eqOn (r : Fin k → F) (x : Cube k) :
    (eqOn I r).eval (x : Fin k → F) =
      if x ∈ I then MvPolynomial.eqTilde (x : Fin k → F) r else 0 := by
  rw [eqOn, CMvPolynomial.eval_MLE_boolean, eval_equiv,
    CMvPolynomial.fromCMvPolynomial_eqPolynomial, MvPolynomial.eqPolynomial_symm]
  rfl

/-- The Boolean sum of the summand is the relation term plus the binary term and the range
claim term, each with its coefficient. The last term uses the multilinear extension of the
paired table. -/
theorem sum_polynomial (c : Mix F k) (w : Cube k → F) :
    ∑ x : Cube k, (polynomial m I c w).val.eval (x : Fin k → F) =
      row m w + c.ζ * maskedPaired I w c.r + c.γ * (CMvPolynomial.MLE (paired ∘ w)).eval c.r := by
  have eqv (x : Cube k) : (CMvPolynomial.eqPolynomial c.r).eval (x : Fin k → F) =
      MvPolynomial.eqTilde (x : Fin k → F) c.r := by
    rw [eval_equiv, CMvPolynomial.fromCMvPolynomial_eqPolynomial,
      MvPolynomial.eqPolynomial_symm]
    rfl
  simp only [eval_polynomial, finalValue, CMvPolynomial.eval_MLE_boolean, weight,
    CMvPolynomial.eval_add, CMvPolynomial.eval_mul, CMvPolynomial.eval_C, eval_eqOn, eqv]
  unfold row maskedPaired
  rw [eval_equiv, CMvPolynomial.fromCMvPolynomial_MLE, MvPolynomial.MLE_eval,
    eval_equiv, CMvPolynomial.fromCMvPolynomial_MLE, MvPolynomial.MLE_eval,
    Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  simp only [Function.comp_apply]
  split <;> ring
open MvPolynomial in
/-- Suppose each internal node has at least two children and the sibling challenges are pairwise
distinct. If `maskedPaired I w` vanishes at every leaf, every digit on `I` is −1 or 0. -/
theorem binary_of_vanishes (w : Cube k → F) {arity : Fin k → ℕ} (ha : ∀ i, 2 ≤ arity i)
    (tree : NestedEvaluationTree F k arity)
    (hd : tree.IsDistinct) (hv : tree.Vanishes (maskedPaired I w)) :
    ∀ x ∈ I, w x = -1 ∨ w x = 0 := by
  let v := fun x ↦ if x ∈ I then paired (w x) else 0
  have he : maskedPaired I w = fun r ↦ eval (r ∘ id) (MLE v) := by
    funext r
    rw [maskedPaired, eval_equiv, CMvPolynomial.fromCMvPolynomial_MLE]
    rfl
  rw [he] at hv
  have hz := NestedEvaluationTree.eq_zero_of_vanishes_comp (m := 0)
    (fun i ↦ lt_of_lt_of_le (by decide : 0 < 2) (ha i)) tree (MLE v) id
    (fun i ↦ (Nat.zero_add i.val).symm)
    (fun i ↦ lt_of_lt_of_le (Nat.lt_succ_of_le (MLE_degreeOf v i)) (ha i)) hd hv
  apply (maskedPaired_eq_zero_iff I w).mp
  rw [he, hz]
  simp

variable (V : F)

/-- An evaluation point and a claimed value. The input concerns the paired table and the
output concerns the original table. -/
abbrev Claim (F : Type) (k : ℕ) := (Fin k → F) × F

/-- The input language of `fused`: the row equation holds, the masked paired table vanishes at
the incoming point, and the range claim is true. Only the incoming point is tested. `combined`
makes this test sound for the binary constraint, because the range tree draws that point at
random. -/
def input : Set (Claim F k × (table F k).Data) :=
  {p | row m p.2 = V ∧ maskedPaired I p.2 p.1.1 = 0 ∧ p ∈ Reduction.output F k}

/-- The reported scalar is the value of the original multilinear witness at the outgoing
point. -/
def output (F : Type) [Field F] [DecidableEq F] (k : ℕ) :
    Set (Claim F k × (table F k).Data) :=
  {p | (CMvPolynomial.MLE p.2).eval p.1.1 = p.1.2}

/-- A true range output, a valid row and binary digits on the support suffice to start fusion.
-/
theorem input_of_range {m : Cube k → F} {I : Finset (Cube k)} {V : F}
    {w : Cube k → F} {c : Claim F k} (hr : row m w = V)
    (hb : ∀ x ∈ I, w x = -1 ∨ w x = 0) (hs : (c, w) ∈ Reduction.output F k) :
    (c, w) ∈ input m I V :=
  ⟨hr, (maskedPaired_eq_zero_iff I w).mpr hb c.1, hs⟩

/-- The summand of the rounds. A statement with `n` variables left holds the mixing data and
the challenges fixed so far. Its polynomial is `polynomial` with those challenges substituted for
the first variables. The oracle stays the original table. -/
def summand : Summand F 3 where
  Stmt n := Mix F k × Prefix F k n
  Oracle _ := table F k
  poly x w := x.2.restrict (polynomial m I x.1 w)
  fixStmt r x := (x.1, .snoc x.2 r)
  fixOracle _ := OracleMap.id _
  poly_fix _ _ _ := rfl

/-- The state of the rounds with `n` variables left: the claimed sum, the mixing data and the
challenges fixed so far. It is the claim type of the generic Sum-check over `summand`. -/
abbrev State (F : Type) (k n : ℕ) := F × Mix F k × Prefix F k n

/-- The claimed sum of a state. -/
abbrev State.target (x : State F k n) : F := x.1

/-- The mixing data of a state. -/
abbrev State.mix (x : State F k n) : Mix F k := x.2.1

/-- The challenges a state has fixed so far. -/
abbrev State.fixed (x : State F k n) : Prefix F k n := x.2.2

/-- The final evaluation point `u`: all challenges, in draw order. -/
def point (x : State F k 0) : Fin k → F := x.fixed.point Fin.elim0

/-- The state before the rounds for the range claim `(r, s_claim)`: claimed sum
`V + γ * s_claim`, mixing data `(r, ζ, γ)` and no fixed challenges. -/
def start (V : F) (c : Claim F k) (ζ γ : F) : State F k k :=
  (V + γ * c.2, ⟨c.1, ζ, γ⟩, .empty)

private def lang (n : ℕ) : Set (State F k n × (table F k).Data) :=
  (summand m I).language ![0, 1] n

omit [DecidableEq F] in
private theorem grid (x : Cube k) :
    (![0, 1] : Fin 2 → F) ∘ x = fun i ↦ ((x i : ℕ) : F) := by
  funext i
  rw [Function.comp_apply]
  generalize x i = b
  fin_cases b <;> simp

private theorem mem_start (c : Claim F k) (ζ γ : F) (w : Cube k → F) :
    (start V c ζ γ, w) ∈ lang m I k ↔
      row m w + ζ * maskedPaired I w c.1 + γ * (CMvPolynomial.MLE (paired ∘ w)).eval c.1 =
        V + γ * c.2 := by
  change ∑ x : Cube k, (polynomial m I ⟨c.1, ζ, γ⟩ w).val.eval (![0, 1] ∘ x) = _ ↔ _
  simp only [grid, sum_polynomial, start]

private theorem mem_end (x : State F k 0) (w : Cube k → F) :
    (x, w) ∈ lang m I 0 ↔
      finalValue m I x.mix (point x) ((CMvPolynomial.MLE w).eval (point x)) = x.target := by
  refine ((summand m I).mem_language_zero ![0, 1] x.1 x.2 w).trans ?_
  change (x.2.2.restrict (polynomial m I x.2.1 w)).val.eval Fin.elim0 = x.1 ↔ _
  rw [Prefix.eval_restrict, eval_polynomial]
  rfl

/-- Step 3: the `k` Sum-check rounds over `summand`. In each round the prover sends the
constant, quadratic and cubic coefficients of the round polynomial (`Codec.omitCoeff 1`). The
verifier recovers the linear coefficient from the claimed sum over `{0, 1}`, draws the next
challenge and takes the round polynomial's value there as the new claimed sum. The rounds fix
the variables first to last. They leave the final claim to `finish`. -/
def rounds : Choreo.OracleScript (State F k k) (table F k) (State F k 0) (table F k)
    ((Codec.omitCoeff 1 : Codec F 3).sumcheckProtocolSpec k) :=
  (summand m I).sumcheckWith ![0, 1] (.omitCoeff 1) k

private theorem rounds_complete :
    Choreo.PerfectlyComplete (rounds m I) (lang m I k).unitRelation
      (lang m I 0).unitRelation := by
  have law : (Codec.omitCoeff 1 : Codec F 3).Lawful (Rule.grid ![0, 1]) :=
    (Codec.omitCoeff_lawful_iff ..).mpr (Rule.coeffWeight_boolean_of_ne_zero (by decide))
  have h := (summand m I).sumcheckWith_perfectlyComplete ![0, 1] (.omitCoeff 1) law k
    (W := Unit) ⊤ Summand.IsFixInvariant.top
  rw [Summand.relation_top, Summand.relation_top] at h
  exact h

private theorem rounds_bound [Fintype F] [SampleableType F] :
    Bound F (rounds m I) (lang m I k) (lang m I 0) (k * 3) 3 := by
  let C := (Codec.omitCoeff 1 : Codec F 3)
  refine ⟨C.sumcheckRbrError k, (summand m I).sumcheckWith_rbrSoundness ![0, 1] C k,
    fun c ↦ (C.sumcheckRbrError_le k c).trans_eq ?_,
    fun path ↦ (C.sum_challengeNodesOn_sumcheckRbrError_le k path).trans_eq ?_⟩
  · rw [ENNReal.coe_div (by simp), ENNReal.coe_natCast, ENNReal.coe_natCast]
  rw [ENNReal.coe_div (by simp), ENNReal.coe_natCast, ENNReal.coe_natCast,
    Nat.cast_mul, div_eq_mul_inv, div_eq_mul_inv, mul_assoc]

/-- Step 4: the prover sends `v`, the value of `w̃` at the final point `u`. The verifier checks
that `finalValue` at `u` equals the claimed sum and outputs the claim `(u, v)` about `w`. -/
def finish : Choreo.OracleScript (State F k 0) (table F k) (Claim F k) (table F k)
    (OracleProtocolSpec.message F fun _ ↦ OracleProtocolSpec.done) :=
  Choreo.sendChecked F
    (fun x w _ ↦ (CMvPolynomial.MLE w).eval (point x))
    (fun x v ↦ decide (finalValue m I x.mix (point x) v = x.target))
    (fun x v ↦ (point x, v))

private theorem finish_complete :
    Choreo.PerfectlyComplete (finish m I) (lang m I 0).unitRelation
      (output F k).unitRelation := by
  apply Choreo.sendChecked_perfectlyComplete
  exact fun x w _ h ↦ ⟨decide_eq_true ((mem_end m I x w).mp h), rfl⟩

private theorem finish_bound [Fintype F] :
    Bound F (finish m I) (lang m I 0) (output F k) 0 0 := by
  apply Bound.send
  intro x w v hc hv
  change (CMvPolynomial.MLE w).eval (point x) = v at hv
  subst v
  exact (mem_end m I x w).mpr (of_decide_eq_true hc)

/-- Decode the three coefficients in each message. The output records the final target,
the original mixing challenges and the verifier's evaluation point in draw order. -/
theorem rounds_state (c : Mix F k) (a : F) (w : Cube k → F)
    (tr : OracleTranscript ((Codec.omitCoeff 1 : Codec F 3).sumcheckProtocolSpec k)) :
    let x : State F k k := (a, c, .empty)
    let s := ((rounds m I x).eval w tr).2.1
    let τ := (Codec.omitCoeff 1 : Codec F 3).decodeTranscript ![0, 1] k a tr
    (s.target, s.mix, point s) =
      (sumcheckTarget F 3 k a τ, c, sumcheckChallenges F 3 k τ) := by
  intro x s τ
  let S := summand m I
  have h : ∀ {n : ℕ} (p : Prefix F k n) (r : Fin n → F),
      let v : Mix F k × Prefix F k 0 := S.fixStmts r (c, p)
      (v.1, v.2.point Fin.elim0) = (c, p.point r) := by
    intro n p r
    induction n with
    | zero => exact congrArg (fun u ↦ (c, p.point u)) (Subsingleton.elim _ _)
    | succ n ih =>
      refine (ih (.snoc p (r 0)) (Fin.tail r)).trans ?_
      rw [Prefix.point, Fin.cons_self_tail]
  let read := fun v : Mix F k × Prefix F k 0 ↦ (v.1, v.2.point Fin.elim0)
  refine (congrArg (fun out ↦ (out.2.1.1, read out.2.1.2))
    (S.eval_sumcheckWith ![0, 1] (.omitCoeff 1) k Unit x w tr)).trans ?_
  exact Prod.ext (S.eval_sumcheck_target ![0, 1] k Unit x w τ)
    ((congrArg read (S.eval_sumcheck_stmt ![0, 1] k Unit x w τ)).trans (h .empty _))

section Challenge

variable {X Y : Type} {B : OracleBundle} {L : Set (X × B.Data)} {M : Set (Y × B.Data)}

omit [Field F] [DecidableEq F] in
private theorem draw_bound [Fintype F] [SampleableType F] {f : X → F → Y}
    (h : ∀ x w a b, (f x a, w) ∈ M → (f x b, w) ∈ M → a ≠ b → (x, w) ∈ L) :
    Bound F (Choreo.sampleChallenge F (fun _ ↦ true) f) L M 1 1 := by
  refine Bound.of_unit (e := fun _ ↦ ((1 : ℕ) : ℝ≥0∞) / (Nat.card F : ℝ≥0∞)) ?_ ?_ ?_
  · apply Choreo.sampleChallenge_rbrKnowledgeSoundness
    intro x w _
    apply Choreo.card_sampleBadChallenge_le_of_unit
    intro hx
    refine Finite.card_le_one_iff_subsingleton.mpr ⟨fun a b ↦ Subtype.ext ?_⟩
    exact by_contra fun hab ↦ hx (h x w a b a.property b.property hab)
  · intro c
    rw [Nat.card_eq_fintype_card]
  · rintro ⟨_, ⟨⟩⟩
    rw [sum_challengeNodesOn_receiver (h := rfl), challengeNodesOn_pure, Finset.sum_empty,
      add_zero, Nat.card_eq_fintype_card]

omit [DecidableEq F] in
private theorem separate {x y u v a b : F} (ha : x + a * y = u + a * v)
    (hb : x + b * y = u + b * v) (hne : a ≠ b) : x = u ∧ y = v := by
  have h : (a - b) * (y - v) = 0 := by linear_combination ha - hb
  have hy := sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr hne))
  rw [hy] at ha
  exact ⟨add_right_cancel ha, hy⟩

end Challenge

/-- Two certified Boolean sums at distinct values of `γ` recover the range claim for each fixed
`ζ`. Two such branches recover the row equation and the binary term at this point. When the
support is empty one branch suffices. -/
theorem input_of_sums (w : Cube k → F) (c : Claim F k) (z₁ z₂ : F)
    (hz : I.Nonempty → z₁ ≠ z₂)
    (h : ∀ z, z = z₁ ∨ z = z₂ → ∃ a b : F, a ≠ b ∧
      ∀ g, g = a ∨ g = b →
        (start V c z g, w) ∈ (summand m I).language ![0, 1] k) :
    (c, w) ∈ input m I V := by
  have branch (z : F) (h' : z = z₁ ∨ z = z₂) :
      row m w + z * maskedPaired I w c.1 = V + z * 0 ∧ (c, w) ∈ Reduction.output F k := by
    obtain ⟨a, b, hab, hg⟩ := h z h'
    rw [mul_zero, add_zero]
    exact separate ((mem_start m I V c z a w).mp (hg a (Or.inl rfl)))
      ((mem_start m I V c z b w).mp (hg b (Or.inr rfl))) hab
  obtain ⟨ha, hs⟩ := branch z₁ (Or.inl rfl)
  by_cases hi : I.Nonempty
  · obtain ⟨hr, he⟩ := separate ha (branch z₂ (Or.inr rfl)).1 (hz hi)
    exact ⟨hr, he, hs⟩
  have he := (maskedPaired_eq_zero_iff I w).mpr
    (by simp [Finset.not_nonempty_iff_eq_empty.mp hi]) c.1
  exact ⟨by simpa [he] using ha, he, hs⟩

private def middle : Set ((Claim F k × F) × (table F k).Data) :=
  {p | row m p.2 + p.1.2 * maskedPaired I p.2 p.1.1.1 = V ∧ (p.1.1, p.2) ∈ Reduction.output F k}

/-- Step 2: draw `γ`, independently of `ζ`, and form the claimed sum `V + γ * s_claim`. -/
def gamma (V : F) (k : ℕ) :
    Choreo.OracleScript (Claim F k × F) (table F k) (State F k k) (table F k)
      (OracleProtocolSpec.challenge F OracleProtocolSpec.done) :=
  Choreo.sampleChallenge F (fun _ ↦ true) fun p γ ↦ start V p.1 p.2 γ

private theorem gamma_complete :
    Choreo.PerfectlyComplete (gamma V k) (middle m I V).unitRelation
      (lang m I k).unitRelation := by
  apply Choreo.sampleChallenge_perfectlyComplete
  intro p w _ h
  refine ⟨rfl, fun a ↦ (mem_start m I V p.1 p.2 a w).mpr ?_⟩
  exact congrArg₂ (· + ·) h.1 (congrArg (a * ·) h.2)

private theorem gamma_bound [Fintype F] [SampleableType F] :
    Bound F (gamma V k) (middle m I V) (lang m I k) 1 1 := by
  apply draw_bound
  intro p w a b ha hb hab
  exact separate ((mem_start m I V p.1 p.2 a w).mp ha) ((mem_start m I V p.1 p.2 b w).mp hb) hab

/-- The binary coefficient costs one challenge exactly when the flag is true. -/
def binaryProtocolSpec (F : Type) : Bool → OracleProtocolSpec
  | false => OracleProtocolSpec.done
  | true => OracleProtocolSpec.challenge F OracleProtocolSpec.done

/-- The optional binary challenge uses the uniform field sampler. -/
instance uniformBinary (F : Type) [SampleableType F] :
    (b : Bool) → Choreo.HasUniformChallenges (binaryProtocolSpec F b)
  | false => Choreo.HasUniformChallenges.done
  | true => Choreo.HasUniformChallenges.challenge F OracleProtocolSpec.done

/-- Step 1: draw `ζ` when the flag is true. Otherwise use `ζ = 0` without a challenge. `fused`
sets the flag to `I.Nonempty`. -/
def binary (F : Type) [Field F] (k : ℕ) : (b : Bool) →
    Choreo.OracleScript (Claim F k) (table F k) (Claim F k × F) (table F k)
      (binaryProtocolSpec F b)
  | false =>
    protocol
      input c, oracles o
      output (c, (0 : F)), oracles o
  | true => Choreo.sampleChallenge F (fun _ ↦ true) fun c z ↦ (c, z)

private theorem binary_complete (b : Bool) :
    Choreo.PerfectlyComplete (binary F k b) (input m I V).unitRelation
      (middle m I V).unitRelation := by
  have hn : ∀ c w, (c, w) ∈ input m I V → ∀ ζ, ((c, ζ), w) ∈ middle m I V := by
    intro c w h ζ
    exact ⟨by rw [h.2.1, mul_zero, add_zero, h.1], h.2.2⟩
  cases b with
  | false =>
    intro stmt w h obs ho
    simp only [binary, Choreo.jointRun, Choreo.withInputOracles] at ho
    erw [Choreo.jointRunAux_finish, support_pure, Set.mem_singleton_iff] at ho
    subst ho
    exact ⟨rfl, hn _ _ h 0⟩
  | true =>
    apply Choreo.sampleChallenge_perfectlyComplete
    exact fun c w _ h ↦ ⟨rfl, hn c w h⟩

private theorem binary_bound [Fintype F] [SampleableType F] (b : Bool) (hb : b = false → I = ∅)
    {L : Set (Claim F k × (table F k).Data)} (hl : input m I V ⊆ L) :
    Bound F (binary F k b) L (middle m I V) b.toNat b.toNat := by
  cases b with
  | false =>
    refine ⟨fun _ ↦ 0, ?_, fun _ ↦ bot_le, fun _ ↦ by simp⟩
    refine RBRSoundnessTree.oracleVerifier_rbrSoundnessUsing _ _ _ _ _ fun ⟨c, w⟩ hx ↦ ?_
    refine .done fun _ hacc ↦ hx (hl ?_)
    have h : ((c, 0), w) ∈ middle m I V :=
      ((Choreo.oracleVerifier_validAcceptance_iff _ c w _ _).mp hacc).2
    have hi := hb rfl
    exact ⟨by simpa using h.1, (maskedPaired_eq_zero_iff I w).mpr (by simp [hi]) _, h.2⟩
  | true =>
    apply draw_bound
    intro c w a b ha hb' hab
    have h (z : F) (hz : ((c, z), w) ∈ middle m I V) :
        row m w + z * maskedPaired I w c.1 = V + z * 0 := by
      rw [mul_zero, add_zero]
      exact hz.1
    obtain ⟨hr, he⟩ := separate (h a ha) (h b hb') hab
    exact hl ⟨hr, he, ha.2⟩

/-- The messages of `fused`: the optional `ζ`, then `γ`, the `k` cubic rounds and the reported
value `v`. -/
def fusedProtocolSpec (F : Type) [Field F] [DecidableEq F] (I : Finset (Cube k)) :
    OracleProtocolSpec :=
  FreeM.append (binaryProtocolSpec F (decide I.Nonempty)) fun _ ↦
    FreeM.append (OracleProtocolSpec.challenge F OracleProtocolSpec.done) fun _ ↦
      FreeM.append ((Codec.omitCoeff 1 : Codec F 3).sumcheckProtocolSpec k) fun _ ↦
        OracleProtocolSpec.message F fun _ ↦ OracleProtocolSpec.done

/-- The fused protocol uses fresh uniform challenges. -/
instance uniformFused [SampleableType F] :
    Choreo.HasUniformChallenges (fusedProtocolSpec F I) :=
  @Choreo.HasUniformChallenges.append _ _ inferInstance fun _ ↦
    @Choreo.HasUniformChallenges.append _ _ inferInstance fun _ ↦
      @Choreo.HasUniformChallenges.append _ _ inferInstance fun _ ↦ inferInstance

/-- The fused relation Sum-check (125), steps 1–4 of the module doc. It reduces the row
equation, the binary term at `r` and the range claim to one evaluation claim about `w`. -/
def fused : Choreo.OracleScript (Claim F k) (table F k) (Claim F k) (table F k)
    (fusedProtocolSpec F I) :=
  protocol
    input c
    run binary F k (decide I.Nonempty)
    run gamma V k
    run rounds m I
    run finish m I

/-- Every honest run on a true input passes all checks and leaves a true witness evaluation.
-/
theorem perfectlyComplete :
    Choreo.PerfectlyComplete (fused m I V) (input m I V).unitRelation
      (output F k).unitRelation :=
  (binary_complete m I V (decide I.Nonempty)).bind ((gamma_complete m I V).bind
    ((rounds_complete m I).bind (finish_complete m I)))

/-- Charge three per cubic round and one per mixing challenge, including the optional draw. -/
def numerator (I : Finset (Cube k)) : ℕ := 3 * k + 1 + (decide I.Nonempty).toNat

private theorem fused_bound [Fintype F] [SampleableType F]
    {L : Set (Claim F k × (table F k).Data)} (hl : input m I V ⊆ L) :
    Bound F (fused m I V) L (output F k) (numerator I) 3 := by
  have h := (binary_bound m I V (decide I.Nonempty) (by simp) hl).bind
    ((gamma_bound m I V).bind ((rounds_bound m I).bind (finish_bound m I)))
  have hm : max (decide I.Nonempty).toNat (max 1 (max 3 0)) = 3 := by
    cases decide I.Nonempty <;> rfl
  rw [hm, show (decide I.Nonempty).toNat + (1 + (k * 3 + 0)) = numerator I from
    by unfold numerator; omega] at h
  exact h

/-- Round-by-round soundness for `fused`. Each challenge costs at most three over the field
size, and the sum along any path is at most `numerator I` over the field size. -/
theorem exists_rbrSoundness [Fintype F] [SampleableType F] :
    ∃ e, (Choreo.oracleVerifier (fused m I V)).rbrSoundness (input m I V) (output F k) e ∧
      (∀ c, e c ≤ ((3 : ℕ) : ℝ≥0∞) / Fintype.card F) ∧
      ∀ path, ∑ c ∈ challengeNodesOn oracleRoles (fusedProtocolSpec F I) path, e c ≤
        (numerator I : ℝ≥0∞) / Fintype.card F :=
  fused_bound m I V (Set.Subset.refl _)

omit [Field F] [DecidableEq F] in
/-- A `Bound` gives ordinary soundness with the path numerator over the field size. -/
private theorem nonAdaptiveSoundness_of_bound {X Y : Type} {B : OracleBundle}
    {p : OracleProtocolSpec} [Choreo.HasUniformChallenges p] [Fintype F]
    {s : Choreo.OracleScript X B Y B p} {L : Set (X × B.Data)} {M : Set (Y × B.Data)}
    {a j : ℕ} (hs : Bound F s L M a j) :
    (Choreo.oracleVerifier s).nonAdaptiveSoundness L M ((a : ℝ≥0∞) / Fintype.card F) := by
  obtain ⟨e, he, _, hp⟩ := hs
  exact Choreo.nonAdaptiveSoundness_of_rbrSoundnessUsing_le he hp

/-- Ordinary soundness for a claim and table fixed before the first challenge. For a false input
and any prover, the verifier passes every check with a true witness evaluation with probability
at most `numerator I / |F|`. -/
theorem nonAdaptiveSoundness [Fintype F] [SampleableType F] :
    (Choreo.oracleVerifier (fused m I V)).nonAdaptiveSoundness (input m I V) (output F k)
      ((numerator I : ℝ≥0∞) / Fintype.card F) :=
  nonAdaptiveSoundness_of_bound (fused_bound m I V (Set.Subset.refl _))

private theorem rounds_keeps : Keeps (rounds m I) := by
  intro x w tr
  let S := summand m I
  have h : ∀ {n : ℕ} (r : Fin n → F), (S.fixOracles r).f w = w := by
    intro n r
    induction n with
    | zero => rfl
    | succ n ih => exact ih (Fin.tail r)
  refine (congrArg (fun out ↦ out.2.2)
    (S.eval_sumcheckWith ![0, 1] (.omitCoeff 1) k Unit x w tr)).trans ?_
  exact (S.eval_sumcheck_data ![0, 1] k Unit x w _).trans (h _)

/-- Every fused transcript preserves the original table, even on rejection. -/
theorem keeps : Keeps (fused m I V) := by
  have hb : ∀ b, Keeps (binary F k b) := by
    rintro (_ | _) <;> exact fun _ _ _ ↦ rfl
  have hg : Keeps (gamma V k) := fun _ _ _ ↦ rfl
  have hf : Keeps (finish m I) := fun _ _ _ ↦ rfl
  exact (hb _).bind (hg.bind ((rounds_keeps m I).bind hf))

/-- Valid acceptance requires both the verifier checks and the truth of the reported
evaluation on the original table. -/
theorem validAcceptance_iff (c : Claim F k) (w : Cube k → F)
    (tr : OracleTranscript (fusedProtocolSpec F I)) :
    (Choreo.oracleVerifier (fused m I V)).validAcceptance (c, w) tr (output F k) ↔
      let res := (fused m I V c).eval w tr
      (∀ chk ∈ res.1, chk.holds = true) ∧
        (CMvPolynomial.MLE w).eval res.2.1.1 = res.2.1.2 := by
  refine (Choreo.oracleVerifier_validAcceptance_iff (fused m I V) c w tr _).trans ?_
  rw [keeps m I V c w tr]
  rfl

section Support

variable [Fintype F] [SampleableType F] {d : ℕ}

private def splitAt (v : Cube (n + 1) → F) (r : F) (x : Cube n) : F :=
  (1 - r) * v (Fin.cons 0 x) + r * v (Fin.cons 1 x)

omit [DecidableEq F] in
private theorem split_bound (v : Cube (n + 1) → F) (hv : v ≠ 0) :
    Pr{let r ← $ᵗ F}[splitAt v r = 0] ≤ ((1 : ℕ) : ℝ≥0∞) / Fintype.card F := by
  classical
  apply (SampleableType.prEvent_uniformSample_le_div_iff _ (c := 1)).mpr
  apply Finset.card_le_one.mpr
  intro a ha b hb
  by_contra h
  apply hv
  funext x
  let l := v (Fin.cons 0 (Fin.tail x))
  let u := v (Fin.cons 1 (Fin.tail x))
  have hz (r : F) (hr : splitAt v r = 0) : l + r * (u - l) = 0 + r * 0 := by
    have he : (1 - r) * l + r * u = 0 := congrFun hr (Fin.tail x)
    linear_combination he
  obtain ⟨hl, he⟩ := separate
    (hz a (Finset.mem_filter.mp ha).2) (hz b (Finset.mem_filter.mp hb).2) h
  have hu := (sub_eq_zero.mp he).trans hl
  have hx : v (Fin.cons (x 0) (Fin.tail x)) = 0 := by
    generalize x 0 = i
    fin_cases i
    · exact hl
    · exact hu
  rw [Fin.cons_self_tail] at hx
  exact hx

/-- A prover message leaves the tracked table unchanged. Each field challenge
folds it along one axis. A nonzero table can become zero for at most one draw. -/
private noncomputable def sampleTree (C : Codec F d) (S : WeightedSummand F d 2) (n : ℕ)
    (c : F × S.Stmt n) (v : Cube n → F) :
    RBRSoundnessTree oracleRoles (C.sumcheckProtocolSpec n) (v = 0)
      (fun tr ↦ (CMvPolynomial.MLE v).eval (sumcheckChallenges F d n
        (S.decodeTranscript C n c tr)) = 0)
      ⟨Choreo.uniformDraw (C.sumcheckProtocolSpec n)⟩
      (fun _ ↦ ((1 : ℕ) : ℝ≥0∞) / Fintype.card F) := by
  induction n with
  | zero =>
    refine .done fun hv he ↦ hv ?_
    funext x
    have hx : sumcheckChallenges F d 0 (S.decodeTranscript C 0 c ⟨⟩) = (x : Fin 0 → F) :=
      Subsingleton.elim _ _
    rw [hx, CMvPolynomial.eval_MLE_boolean] at he
    exact he
  | succ n ih =>
    refine .messageKeep fun msg ↦ .oracleChallenge (fun r ↦ splitAt v r = 0)
      (fun hv ↦ ?_) fun r ↦ ?_
    · exact split_bound v hv
    let g := C.decode (S.rule c.2) c.1 msg
    let c' := (Sumcheck.Impl.Representation.evaluate F d g r, S.fixStmt r c.2)
    refine RBRSoundnessTree.weaken (fun h ↦ h) (fun tr he ↦ ?_) (ih c' (splitAt v r))
    unfold splitAt
    rw [← CMvPolynomial.partialEvalFirst_MLE, CMvPolynomial.partialEvalFirst_eval]
    exact he

omit [DecidableEq F] [SampleableType F] in
private theorem path_le (C : Codec F d) (n : ℕ) (path : Path (C.sumcheckProtocolSpec n)) :
    ∑ _ ∈ challengeNodesOn oracleRoles (C.sumcheckProtocolSpec n) path,
      ((1 : ℕ) : ℝ≥0∞) / Fintype.card F ≤ (n : ℝ≥0∞) / Fintype.card F := by
  induction n with
  | zero => rcases path with ⟨⟩; simp
  | succ n ih =>
    change Path (OracleProtocolSpec.message C.Msg fun _ ↦
      OracleProtocolSpec.challenge F (C.sumcheckProtocolSpec n)) at path
    change ∑ _ ∈ challengeNodesOn oracleRoles (OracleProtocolSpec.message C.Msg fun _ ↦
      OracleProtocolSpec.challenge F (C.sumcheckProtocolSpec n)) path, _ ≤ _
    rcases path with ⟨_, _, rest⟩
    rw [sum_challengeNodesOn_sender (h := rfl), sum_challengeNodesOn_receiver (h := rfl),
      Nat.cast_succ n, add_comm (n : ℝ≥0∞), ENNReal.add_div]
    exact add_le_add (by simp) (ih rest)

omit [Field F] [DecidableEq F] [Fintype F] [SampleableType F] in
private theorem empty_prefix (p : Prefix F k k) : p = .empty := by
  have h : ∀ {i : ℕ}, Prefix F k i → i ≤ k := by
    intro i p
    induction p with
    | empty => exact le_rfl
    | snoc _ _ ih => omega
  cases p with
  | empty => rfl
  | snoc p _ => have := h p; omega

private def supported (F : Type) [Field F] {X : Type} : Set (X × (table F k).Data) :=
  {p | ∀ x ∈ I, p.2 x = -1 ∨ p.2 x = 0}

private def tested : Set (Claim F k × (table F k).Data) :=
  {p | maskedPaired I p.2 p.1.1 = 0}

private theorem last_rounds {l : ℕ} (d : ℕ) (u : Fin l → ℕ) :
    Bound F (Reduction.rounds F k d .leaf u) (supported I F)
      {p | maskedPaired I p.2 (Reduction.point p.1) = 0} k 1 := by
  let C := (Codec.omitCoeff 0 : Codec F d)
  refine ⟨fun _ ↦ ((1 : ℕ) : ℝ≥0∞) / Fintype.card F, ?_, fun _ ↦ le_rfl, path_le C k⟩
  refine RBRSoundnessTree.oracleVerifier_rbrSoundnessUsing _ _ _ _ _ ?_
  rintro ⟨⟨z, ⟨a, p⟩, τ⟩, w⟩ hw
  rw [empty_prefix p] at *
  let c : Reduction.Claim F k l k := (z, ((a, .empty), τ))
  let v := fun x ↦ if x ∈ I then paired (w x) else 0
  have hv : v ≠ 0 := by
    intro h
    refine hw ((maskedPaired_eq_zero_iff I w).mp fun r ↦ ?_)
    change (CMvPolynomial.MLE v).eval r = 0
    rw [h, eval_equiv, CMvPolynomial.fromCMvPolynomial_MLE, MvPolynomial.MLE_eval]
    simp
  let S := (Reduction.level F k d .leaf u).eqFactored
  refine RBRSoundnessTree.weaken (fun _ ↦ hv) (fun tr ha ↦ ?_) (sampleTree C S k c v)
  have ht := ((Choreo.oracleVerifier_validAcceptance_iff _ c w tr _).mp ha).2
  let out := (Reduction.rounds F k d .leaf u c).eval w tr
  change maskedPaired I out.2.2 (Reduction.point out.2.1) = 0 at ht
  have he : Reduction.point out.2.1 = sumcheckChallenges F d k (S.decodeTranscript C k c tr) :=
    congrArg Prod.snd (Reduction.rounds_state F k d .leaf u a τ z w tr)
  rw [← he]
  have hr : out.2.2 = w := Reduction.rounds_keeps d .leaf u F k c w tr
  rw [hr] at ht
  exact ht

omit [DecidableEq F] [SampleableType F] in
private theorem skip {X Y : Type} {p : OracleProtocolSpec} [Choreo.HasUniformChallenges p]
    {s : Choreo.OracleScript X (table F k) Y (table F k) p} (hs : Keeps s) :
    Bound F s (supported I F) (supported I F) 0 0 := by
  refine ⟨fun _ ↦ 0, ?_, fun _ ↦ bot_le, fun _ ↦ by simp⟩
  rw [Choreo.rbrSoundness_iff_uniformDraw, OracleVerifier.rbrSoundnessUsing_iff]
  refine ⟨{toFun := fun _ _ x ↦ x ∈ supported I F
           emptyTranscript := fun _ h ↦ h
           proverMove := fun _ _ _ _ h _ ↦ h
           fullTranscript := ?_}, ?_⟩
  · intro spine hist x hx ha
    have ho := ((Choreo.oracleVerifier_validAcceptance_iff s x.1 x.2 _ _).mp ha).2
    rw [hs] at ho
    exact hx ho
  · intro x hx a next spine howner hist
    simp [hx]

/-- Only the rounds just before the last scalar report contribute to this bound. -/
private theorem through_levels {l : ℕ} (h d : ℕ) (u : Fin l → ℕ) :
    Bound F (fun c ↦ (Reduction.rounds F k d (Reduction.below h) u c).bind
      (Reduction.suffix F k h d u)) (supported I F) (tested I) k 1 := by
  induction h generalizing l d with
  | zero =>
    have hf : Bound F (Reduction.finish F k d u)
        {p | maskedPaired I p.2 (Reduction.point p.1) = 0} (tested I) 0 0 := by
      apply Bound.send
      exact fun _ _ _ _ h ↦ h
    exact (last_rounds I d u).bind hf
  | succ h ih =>
    let t := Reduction.below h
    let a := childStarts d (.quaternary t) u
    have hr : Keeps (Reduction.report F k d t u) := fun _ _ _ ↦ rfl
    have hb : Keeps (Reduction.batch F k (l * d)) := fun _ _ _ ↦ rfl
    have hm := (skip I (Reduction.rounds_keeps d (.quaternary t) u F k)).bind
      ((skip I hr).bind ((skip I hb).bind (ih 4 a)))
    simp only [Nat.zero_add, max_eq_right (Nat.zero_le _)] at hm
    exact hm

private theorem binary_from_range (b : Base) :
    Bound F (Reduction.reduction F k b) (supported I F) (tested I) k 1 := by
  have hd : Keeps (Reduction.draw F k) := fun _ _ _ ↦ rfl
  have h := (skip I hd).bind (through_levels I (Reduction.height b) b.rootArity
    (fun _ : Fin 1 ↦ 0))
  rw [Nat.zero_add, max_eq_right (Nat.zero_le _)] at h
  exact h

end Support

omit [Field F] [DecidableEq F] in
/-- Carry a property of the fixed oracle data through a reduction at no extra cost. -/
private theorem preserve {X Y : Type} {B : OracleBundle} {p : OracleProtocolSpec}
    [Choreo.HasUniformChallenges p] [Fintype F] {s : Choreo.OracleScript X B Y B p}
    {L : Set (X × B.Data)} {M : Set (Y × B.Data)} {a j : ℕ}
    (hs : Bound F s L M a j) (hk : Keeps s) (P : B.Data → Prop) :
    Bound F s {x | x ∈ L ∧ P x.2} {y | y ∈ M ∧ P y.2} a j := by
  obtain ⟨e, he, hc, hp⟩ := hs
  refine ⟨e, ?_, hc, hp⟩
  rw [Choreo.rbrSoundness_iff_uniformDraw, OracleVerifier.rbrSoundnessUsing_iff] at he ⊢
  obtain ⟨S, hS⟩ := he
  refine ⟨{toFun := fun spine hist x ↦ S.toFun spine hist x ∧ P x.2
           emptyTranscript := fun x hx ↦ ⟨S.emptyTranscript x hx.1, hx.2⟩
           proverMove := ?_
           fullTranscript := ?_}, ?_⟩
  · intro a next spine hist x howner hfalse msg htrue
    exact S.proverMove spine hist x howner (fun h ↦ hfalse ⟨h, htrue.2⟩) msg htrue.1
  · intro spine hist x hfalse ha
    obtain ⟨checks, hout, hP⟩ := (Choreo.oracleVerifier_validAcceptance_iff s x.1 x.2 _ _).mp ha
    rw [hk] at hP
    exact S.fullTranscript spine hist x (fun h ↦ hfalse ⟨h, hP⟩)
      ((Choreo.oracleVerifier_validAcceptance_iff s x.1 x.2 _ _).mpr ⟨checks, hout⟩)
  · intro x hx a next spine howner hist
    by_cases hP : P x.2
    · simp only [hP, and_true]
      exact hS x (fun h ↦ hx ⟨h, hP⟩) a next spine howner hist
    · simp [hP]

/-- Append the fused protocol to the digit range tree for base `b`. -/
def combinedProtocolSpec (F : Type) [Field F] [DecidableEq F] (I : Finset (Cube k)) (b : Base) :
    OracleProtocolSpec :=
  FreeM.append (Reduction.reductionProtocolSpec F k b) fun _ ↦ fusedProtocolSpec F I

/-- Both parts of the combined protocol use fresh uniform challenges. -/
instance uniformCombined [Fintype F] [SampleableType F] (b : Base) :
    Choreo.HasUniformChallenges (combinedProtocolSpec F I b) :=
  @Choreo.HasUniformChallenges.append _ _ inferInstance fun _ ↦ inferInstance

/-- Use the last range point and scalar as the input of the fused protocol. -/
def combined (b : Base) : Choreo.OracleScript Unit (table F k) (Claim F k) (table F k)
    (combinedProtocolSpec F I b) :=
  protocol
    input x
    run Reduction.reduction F k b
    run fused m I V

/-- Every digit is balanced, the public row holds and each selected digit is −1 or 0. -/
def combinedInput (b : Base) : Set (Unit × (table F k).Data) :=
  {p | p ∈ Reduction.input F k b ∧ row m p.2 = V ∧ ∀ x ∈ I, p.2 x = -1 ∨ p.2 x = 0}

/-- The honest prover passes both protocols and leaves a true evaluation on every valid table.
-/
theorem combined_perfectlyComplete (b : Base) :
    Choreo.PerfectlyComplete (combined m I V b) (combinedInput m I V b).unitRelation
      (output F k).unitRelation := by
  have h : Choreo.PerfectlyComplete (Reduction.reduction F k b)
      (combinedInput m I V b).unitRelation (input m I V).unitRelation := by
    rintro ⟨⟨⟩, w⟩ ⟨⟩ ⟨hw, hr, hb⟩ obs ho
    obtain ⟨ha, hs⟩ := Reduction.perfectlyComplete F k b ((), w) () hw obs ho
    have he : obs.2.1.1.2 = w :=
      (congrArg Prod.snd (Choreo.jointRunAux_claim_eq_evalClaim
        (Reduction.reduction F k b ()) () w true obs ho)).trans (Reduction.eval_table F k b w obs.1)
    exact ⟨ha, input_of_range (he.symm ▸ hr) (he.symm ▸ hb) hs⟩
  exact h.bind (perfectlyComplete m I V)

/-- The two protocols preserve the original table for every transcript. -/
theorem combined_keeps (b : Base) : Keeps (combined m I V b) := by
  have h : Keeps (Reduction.reduction F k b) := fun _ ↦ Reduction.eval_table F k b
  exact h.bind (keeps m I V)

private theorem range_row_bound (b : Base) [Fintype F] [SampleableType F] :
    Bound F (combined m I V b) {p | p ∈ Reduction.input F k b ∧ row m p.2 = V}
      (output F k)
      (Reduction.numerator k b + numerator I) (max (max k (Reduction.maxDegree b)) 3) := by
  have h : Bound F (Reduction.reduction F k b) (Reduction.input F k b) (Reduction.output F k)
      (Reduction.numerator k b) (max k (Reduction.maxDegree b)) :=
    Reduction.exists_rbrSoundness F k b
  have hk : Keeps (Reduction.reduction F k b) := fun _ ↦ Reduction.eval_table F k b
  exact (preserve h hk (fun w ↦ row m w = V)).bind
    (fused_bound m I V fun _ hp ↦ ⟨hp.2.2, hp.1⟩)

private theorem support_bound (b : Base) [Fintype F] [SampleableType F] :
    Bound F (combined m I V b) (supported I F) (output F k) (k + numerator I) 3 := by
  exact (binary_from_range I b).bind (fused_bound m I V fun _ hp ↦ hp.2.1)

/-- Ordinary soundness for a table fixed before the first challenge. For a table that violates
a digit, row or binary constraint and any prover, the verifier passes both protocols with a true
witness evaluation with probability at most the sum of the range and fusion numerators over the
field size. The binary test reuses the last range point, so the proof splits on whether the
binary constraint holds. Each case has a round-by-round bound, the private `range_row_bound` and
`support_bound`, but neither covers all of `combinedInput`, so this file states no public
round-by-round bound for `combined`. -/
theorem combined_nonAdaptiveSoundness (b : Base) [Fintype F] [SampleableType F] :
    (Choreo.oracleVerifier (combined m I V b)).nonAdaptiveSoundness (combinedInput m I V b)
      (output F k) (((Reduction.numerator k b + numerator I : ℕ) : ℝ≥0∞) / Fintype.card F) := by
  refine (OracleVerifier.nonAdaptiveSoundness_iff _ _ _ _ _).mpr ?_
  intro P x hx prover
  obtain ⟨⟨⟩, w⟩ := x
  by_cases hb : ((), w) ∈ supported I F
  · exact (OracleVerifier.nonAdaptiveSoundness_iff _ _ _ _ _).mp
      (nonAdaptiveSoundness_of_bound (range_row_bound m I V b)) P ((), w)
      (fun hw ↦ hx ⟨hw.1, hw.2, hb⟩) prover
  have hk : k + numerator I ≤ Reduction.numerator k b + numerator I := by
    unfold Reduction.numerator
    omega
  exact ((OracleVerifier.nonAdaptiveSoundness_iff _ _ _ _ _).mp
    (nonAdaptiveSoundness_of_bound (support_bound m I V b)) P ((), w) hb prover).trans
    (ENNReal.div_le_div_right (Nat.cast_le.mpr hk) _)

end VanishingCheck.DigitRange.Fusion
