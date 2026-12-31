/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nico Arqueros
-/
module

public import ArkLib.Interactive.Choreo.CompletenessError
public import ArkLib.ProofSystem.VanishingCheck.DigitRangeReduction

/-!
# Fusing a row and the digit range claim

The range tree ends with a claim about the paired table `x ↦ w x * (w x + 1)`.
One cubic Sum-check combines that claim with a public row equation and a binary
constraint on selected digits. Its output is one evaluation claim about `w`.
The caller supplies the row weights `m`, the target `V` and the binary support `I`.
The verifier computes the public weights by multilinear extension (MLE).

* `sum_polynomial` splits the Boolean sum into the row, the binary residual and
  the paired evaluation. Masking the equality table before interpolation keeps
  the individual degree at most three.
* `fused` takes the point and scalar from the range tree. It draws the binary
  coefficient only for nonempty support, then draws a fresh coefficient for
  the paired evaluation. The draws may coincide. Each round sends the constant,
  quadratic and cubic coefficients. The input tests the masked residual at
  just the incoming point. `input_of_sums` separates the two coefficients from
  certified sums at this point.
* `combined` runs the range tree and `fused` on the same table. For any fixed
  table outside `combinedInput`, `combined_nonAdaptiveSoundness` bounds the probability
  of passing the checks and leaving a true evaluation claim. If a binary digit
  fails, the last range stage already supplies the random point needed to test
  the masked residual. Its cost of one per coordinate fits in the range budget.
  Otherwise we use the range and row bound.
* `binary_of_vanishes` proves interpolation for a supplied nested challenge tree.
* `perfectlyComplete`, `exists_rbrSoundness` and `nonAdaptiveSoundness` state completeness
  and soundness of `fused` in ArkLib's standard notions, and `combined_perfectlyComplete`
  and `combined_nonAdaptiveSoundness` do so for `combined`. These are ordinary soundness
  statements: no theorem in this file extracts a witness. Constructing the tree,
  extracting a witness, deriving the public row, fusing norm checks and opening
  the final claim against a commitment are outside this file.

The soundness proof uses `sampleTree` to track the masked residual. Its error
bound uses noncomputable division on `ℝ≥0∞`. The prover and verifier run
without constructing this tree.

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

/-- The incoming range point and the two coefficients of the paired term. -/
structure Mix (F : Type) (k : ℕ) where
  /-- Last point of the range tree. -/
  r : Fin k → F
  /-- Coefficient of the masked residual, zero for empty support. -/
  ζ : F
  /-- Coefficient of the paired evaluation. -/
  γ : F

variable {F : Type} [Field F] [DecidableEq F] {k n : ℕ}
variable (m : Cube k → F) (I : Finset (Cube k))

/-- Dot product of the public row `m` with the digit table `w`. -/
def row (w : Cube k → F) : F := ∑ x, w x * m x

/-- Interpolate the equality weights after setting them to zero outside `I`. -/
def restricted (r : Fin k → F) : CMvPolynomial k F :=
  CMvPolynomial.MLE fun x ↦ if x ∈ I then
    (CMvPolynomial.eqPolynomial r).eval (x : Fin k → F) else 0

/-- Value at `r` of the multilinear extension of the paired digits masked to `I`. -/
def residual (w : Cube k → F) (r : Fin k → F) : F :=
  (CMvPolynomial.MLE fun x ↦ if x ∈ I then paired (w x) else 0).eval r

/-- The masked residual vanishes everywhere exactly when every selected digit is −1 or 0. -/
theorem residual_eq_zero_iff (w : Cube k → F) :
    (∀ r, residual I w r = 0) ↔ ∀ x ∈ I, w x = -1 ∨ w x = 0 := by
  constructor
  · intro h x hx
    have he := h (x : Fin k → F)
    rw [residual, CMvPolynomial.eval_MLE_boolean, ite_eq_left hx, paired, mul_eq_zero] at he
    exact he.elim Or.inr (fun hz ↦ Or.inl (eq_neg_of_add_eq_zero_left hz))
  · intro h r
    have hz : (fun x ↦ if x ∈ I then paired (w x) else 0) = fun _ ↦ 0 := by
      funext x
      by_cases hx : x ∈ I
      · rcases h x hx with e | e <;> simp [paired, e]
      · simp [hx]
    rw [residual, hz, eval_equiv, CMvPolynomial.fromCMvPolynomial_MLE, MvPolynomial.MLE_eval]
    simp

/-- Combine the full and restricted equality polynomials at the same range point. -/
def weight (c : Mix F k) : CMvPolynomial k F :=
  CMvPolynomial.C c.γ * CMvPolynomial.eqPolynomial c.r +
    CMvPolynomial.C c.ζ * restricted I c.r

/-- Multiply the multilinear witness by the row and add the weighted quadratic term. Each
variable has degree at most three. -/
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

/-- The verifier evaluates the last summand from public data and the reported witness value
`v`. -/
def finalValue (c : Mix F k) (u : Fin k → F) (v : F) : F :=
  v * (CMvPolynomial.MLE m).eval u + (weight I c).eval u * paired v

/-- The honest witness evaluation gives exactly the final summand. -/
theorem eval_polynomial (c : Mix F k) (w : Cube k → F) (u : Fin k → F) :
    (polynomial m I c w).val.eval u = finalValue m I c u ((CMvPolynomial.MLE w).eval u) := by
  simp only [polynomial, finalValue, paired, CMvPolynomial.eval_add, CMvPolynomial.eval_mul,
    CMvPolynomial.eval_C]

/-- On the cube, the restricted weight is the equality weight on `I` and zero elsewhere. -/
theorem eval_restricted (r : Fin k → F) (x : Cube k) :
    (restricted I r).eval (x : Fin k → F) =
      if x ∈ I then MvPolynomial.eqTilde (x : Fin k → F) r else 0 := by
  rw [restricted, CMvPolynomial.eval_MLE_boolean, eval_equiv,
    CMvPolynomial.fromCMvPolynomial_eqPolynomial, MvPolynomial.eqPolynomial_symm]
  rfl

/-- The Boolean sum is the public row value plus the two weighted residual terms. The last
term uses the multilinear extension of the paired table. -/
theorem sum_polynomial (c : Mix F k) (w : Cube k → F) :
    ∑ x : Cube k, (polynomial m I c w).val.eval (x : Fin k → F) =
      row m w + c.ζ * residual I w c.r + c.γ * (CMvPolynomial.MLE (paired ∘ w)).eval c.r := by
  have eqv (x : Cube k) : (CMvPolynomial.eqPolynomial c.r).eval (x : Fin k → F) =
      MvPolynomial.eqTilde (x : Fin k → F) c.r := by
    rw [eval_equiv, CMvPolynomial.fromCMvPolynomial_eqPolynomial,
      MvPolynomial.eqPolynomial_symm]
    rfl
  simp only [eval_polynomial, finalValue, CMvPolynomial.eval_MLE_boolean, weight,
    CMvPolynomial.eval_add, CMvPolynomial.eval_mul, CMvPolynomial.eval_C, eval_restricted, eqv]
  unfold row residual
  rw [eval_equiv, CMvPolynomial.fromCMvPolynomial_MLE, MvPolynomial.MLE_eval,
    eval_equiv, CMvPolynomial.fromCMvPolynomial_MLE, MvPolynomial.MLE_eval,
    Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  simp only [Function.comp_apply]
  split <;> ring
open MvPolynomial in
/-- Suppose every node has at least two distinct challenges. Vanishing of the masked
residual at every leaf forces each digit on the support to be binary. -/
theorem binary_of_vanishes (w : Cube k → F) {arity : Fin k → ℕ} (ha : ∀ i, 2 ≤ arity i)
    (tree : NestedEvaluationTree F k arity)
    (hd : tree.IsDistinct) (hv : tree.Vanishes (residual I w)) :
    ∀ x ∈ I, w x = -1 ∨ w x = 0 := by
  let v := fun x ↦ if x ∈ I then paired (w x) else 0
  have he : residual I w = fun r ↦ eval (r ∘ id) (MLE v) := by
    funext r
    rw [residual, eval_equiv, CMvPolynomial.fromCMvPolynomial_MLE]
    rfl
  rw [he] at hv
  have hz := NestedEvaluationTree.eq_zero_of_vanishes_comp (m := 0)
    (fun i ↦ lt_of_lt_of_le (by decide : 0 < 2) (ha i)) tree (MLE v) id
    (fun i ↦ (Nat.zero_add i.val).symm)
    (fun i ↦ lt_of_lt_of_le (Nat.lt_succ_of_le (MLE_degreeOf v i)) (ha i)) hd hv
  apply (residual_eq_zero_iff I w).mp
  rw [he, hz]
  simp

variable (V : F)

/-- An evaluation point and a claimed value. The input concerns the paired table and the
output concerns the original table. -/
abbrev Claim (F : Type) (k : ℕ) := (Fin k → F) × F

/-- The row holds, the masked residual vanishes at the incoming point and the paired
evaluation is correct. -/
def input : Set (Claim F k × (table F k).Data) :=
  {p | row m p.2 = V ∧ residual I p.2 p.1.1 = 0 ∧ p ∈ Reduction.output F k}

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
  ⟨hr, (residual_eq_zero_iff I w).mpr hb c.1, hs⟩

/-- Fix each challenge in the public prefix while keeping the table available to the prover. -/
def summand : Summand F 3 where
  Stmt n := Mix F k × Prefix F k n
  Oracle _ := table F k
  poly x w := x.2.restrict (polynomial m I x.1 w)
  fixStmt r x := (x.1, .snoc x.2 r)
  fixOracle _ := OracleMap.id _
  poly_fix _ _ _ := rfl

/-- The current target, the mixing data and the prefix with `n` variables left. -/
abbrev State (F : Type) (k n : ℕ) := F × Mix F k × Prefix F k n

/-- The evaluation point after all rounds. -/
def point (x : State F k 0) : Fin k → F := x.2.2.point Fin.elim0

/-- Start with the row target plus the incoming claim scaled by the fresh challenge. -/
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
      row m w + ζ * residual I w c.1 + γ * (CMvPolynomial.MLE (paired ∘ w)).eval c.1 =
        V + γ * c.2 := by
  change ∑ x : Cube k, (polynomial m I ⟨c.1, ζ, γ⟩ w).val.eval (![0, 1] ∘ x) = _ ↔ _
  simp only [grid, sum_polynomial, start]

private theorem mem_end (x : State F k 0) (w : Cube k → F) :
    (x, w) ∈ lang m I 0 ↔
      finalValue m I x.2.1 (point x) ((CMvPolynomial.MLE w).eval (point x)) = x.1 := by
  refine ((summand m I).mem_language_zero ![0, 1] x.1 x.2 w).trans ?_
  change (x.2.2.restrict (polynomial m I x.2.1 w)).val.eval Fin.elim0 = x.1 ↔ _
  rw [Prefix.eval_restrict, eval_polynomial]
  rfl

/-- Run the Boolean cubic Sum-check with the linear coefficient omitted. -/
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

/-- Check the last summand and pass on one claimed evaluation of the original table. -/
def finish : Choreo.OracleScript (State F k 0) (table F k) (Claim F k) (table F k)
    (OracleProtocolSpec.message F fun _ ↦ OracleProtocolSpec.done) :=
  Choreo.sendChecked F
    (fun x w _ ↦ (CMvPolynomial.MLE w).eval (point x))
    (fun x v ↦ decide (finalValue m I x.2.1 (point x) v = x.1))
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
    (s.1, s.2.1, point s) = (sumcheckTarget F 3 k a τ, c, sumcheckChallenges F 3 k τ) := by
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

/-- Two certified Boolean sums at distinct paired coefficients recover the paired claim
for each fixed binary coefficient. Two such branches recover the row and the binary
residual at this point. When the support is empty one branch suffices. -/
theorem input_of_sums (w : Cube k → F) (c : Claim F k) (z₁ z₂ : F)
    (hz : I.Nonempty → z₁ ≠ z₂)
    (h : ∀ z, z = z₁ ∨ z = z₂ → ∃ a b : F, a ≠ b ∧
      ∀ g, g = a ∨ g = b →
        (start V c z g, w) ∈ (summand m I).language ![0, 1] k) :
    (c, w) ∈ input m I V := by
  have branch (z : F) (h' : z = z₁ ∨ z = z₂) :
      row m w + z * residual I w c.1 = V + z * 0 ∧ (c, w) ∈ Reduction.output F k := by
    obtain ⟨a, b, hab, hg⟩ := h z h'
    rw [mul_zero, add_zero]
    exact separate ((mem_start m I V c z a w).mp (hg a (Or.inl rfl)))
      ((mem_start m I V c z b w).mp (hg b (Or.inr rfl))) hab
  obtain ⟨ha, hs⟩ := branch z₁ (Or.inl rfl)
  by_cases hi : I.Nonempty
  · obtain ⟨hr, he⟩ := separate ha (branch z₂ (Or.inr rfl)).1 (hz hi)
    exact ⟨hr, he, hs⟩
  have he := (residual_eq_zero_iff I w).mpr (by simp [Finset.not_nonempty_iff_eq_empty.mp hi]) c.1
  exact ⟨by simpa [he] using ha, he, hs⟩

private def middle : Set ((Claim F k × F) × (table F k).Data) :=
  {p | row m p.2 + p.1.2 * residual I p.2 p.1.1.1 = V ∧ (p.1.1, p.2) ∈ Reduction.output F k}

/-- Draw the coefficient of the paired evaluation independently of the binary coefficient. -/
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

/-- Draw the binary coefficient when requested. Otherwise use zero without consuming a
challenge. -/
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
    exact ⟨by simpa using h.1, (residual_eq_zero_iff I w).mpr (by simp [hi]) _, h.2⟩
  | true =>
    apply draw_bound
    intro c w a b ha hb' hab
    have h (z : F) (hz : ((c, z), w) ∈ middle m I V) :
        row m w + z * residual I w c.1 = V + z * 0 := by
      rw [mul_zero, add_zero]
      exact hz.1
    obtain ⟨hr, he⟩ := separate (h a ha) (h b hb') hab
    exact hl ⟨hr, he, ha.2⟩

/-- An optional binary challenge, a paired challenge, the cubic rounds and a final scalar. -/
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

/-- Reduce the public row, masked residual and paired evaluation to one witness evaluation. -/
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

/-- A prover message leaves the residual table unchanged. Each field challenge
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
  {p | residual I p.2 p.1.1 = 0}

private theorem last_rounds {l : ℕ} (d : ℕ) (u : Fin l → ℕ) :
    Bound F (Reduction.rounds F k d .leaf u) (supported I F)
      {p | residual I p.2 (Reduction.point p.1) = 0} k 1 := by
  let C := (Codec.omitCoeff 0 : Codec F d)
  refine ⟨fun _ ↦ ((1 : ℕ) : ℝ≥0∞) / Fintype.card F, ?_, fun _ ↦ le_rfl, path_le C k⟩
  refine RBRSoundnessTree.oracleVerifier_rbrSoundnessUsing _ _ _ _ _ ?_
  rintro ⟨⟨z, ⟨a, p⟩, τ⟩, w⟩ hw
  rw [empty_prefix p] at *
  let c : Reduction.Claim F k l k := (z, ((a, .empty), τ))
  let v := fun x ↦ if x ∈ I then paired (w x) else 0
  have hv : v ≠ 0 := by
    intro h
    refine hw ((residual_eq_zero_iff I w).mp fun r ↦ ?_)
    change (CMvPolynomial.MLE v).eval r = 0
    rw [h, eval_equiv, CMvPolynomial.fromCMvPolynomial_MLE, MvPolynomial.MLE_eval]
    simp
  let S := (Reduction.level F k d .leaf u).eqFactored
  refine RBRSoundnessTree.weaken (fun _ ↦ hv) (fun tr ha ↦ ?_) (sampleTree C S k c v)
  have ht := ((Choreo.oracleVerifier_validAcceptance_iff _ c w tr _).mp ha).2
  let out := (Reduction.rounds F k d .leaf u c).eval w tr
  change residual I out.2.2 (Reduction.point out.2.1) = 0 at ht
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
        {p | residual I p.2 (Reduction.point p.1) = 0} (tested I) 0 0 := by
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
