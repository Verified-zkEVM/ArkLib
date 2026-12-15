/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import ArkLib.ProofSystem.Whir.Protocol.Level
import VCVio.OracleComp.Constructions.SampleableType.Measure

/-!
# Splitting the joint agreement error of a WHIR fold

An equal-degree affine round first samples a field element, then receives the prover's
message, then samples a pair of field elements. Its agreement certificate bounds the
exceptional fraction of triples. The exceptional fraction of pairs for a fixed first
element can be one.

## Main definitions

* `Whir.FoldingRound.McaEstimate` accepts a fixed-pre-challenge bound, or a joint
  bound with a positive cutoff on the conditional exceptional rate.
* `Whir.splitRoundBadEvents` marks pre-challenges above that cutoff. The prover may
  choose a message after seeing the pre-challenge.
* `Whir.splitLoopError` assigns the two charges to the corresponding challenge nodes.

## Main statements

* `Whir.prob_marked_le` bounds the marked fraction by the joint error divided by the
  cutoff. A fixed-pre-challenge certificate incurs no charge at this node.
* `Whir.prob_unmarked_le` bounds the remaining error by the conditional exceptional
  rate bound plus the claim error.

## Implementation notes

* **The cutoff costs half the security bits.** With a joint bound `ε` and a cutoff `δ`, the
  pre-challenge costs `ε / δ` and the challenge costs `δ` plus the claim error. Since
  `ε / δ + δ ≥ 2 √ε`, even the best cutoff `δ = √ε` charges `2 √ε` per round: a joint bound
  `ε = 2 ^ (-100)` costs at least `2 ^ (-49)`. For the equal-degree fold, `main` has a split
  with no square root:
  `ReedSolomon.IsInterleavedEqualDegreeExceptional.isInterleavedAffineExceptional_or_exists`
  and `ReedSolomon.card_badInterleavedEqualDegreeChallenges_mul_le`. Because `StageErrors` fixes
  the pre-challenge charge at `foldErr j / δ`, it cannot express that split yet.

## References

* [Arnon, G., Chiesa, A., Fenzi, G., and Yogev, E., *WHIR: Reed–Solomon Proximity Testing
    with Super-Fast Verification*][ACFY24]
-/

@[expose] public section

namespace Whir

open Interactive Interactive.Choreo OracleComp Finset
open scoped ENNReal

/-- Probability bounds for a level or a closing stage. The search uses none of them. -/
structure StageErrors where
  /-- The mutual correlated agreement error of round `j`. -/
  foldErr : ℕ → ℝ≥0∞
  /-- The position sampler's miss probability bound. -/
  missErr : ℝ≥0∞
  /-- A joint certificate uses `some δ`, a fixed-pre-challenge certificate uses `none`. -/
  cutoff : ℕ → Option ℝ≥0∞ := fun _ => none

/-- The pre-challenge is marked when the exceptional fraction exceeds its cutoff. -/
def StageErrors.mark (e : StageErrors) (j : ℕ) (rate : ℝ≥0∞) : Prop :=
  match e.cutoff j with
  | none => False
  | some δ => δ < rate

/-- The charge at the pre-challenge of round `j`. -/
noncomputable def StageErrors.pre (e : StageErrors) (j : ℕ) : ℝ≥0∞ :=
  match e.cutoff j with
  | none => 0
  | some δ => e.foldErr j / δ

/-- The exceptional fraction allowed at an unmarked pre-challenge. -/
def StageErrors.main (e : StageErrors) (j : ℕ) : ℝ≥0∞ :=
  (e.cutoff j).getD (e.foldErr j)

section Agreement

variable {F ι : Type} [Field F] {c : ℕ} (R : FoldingRound F ι c)

/-- A fixed-pre-challenge bound, or a joint bound with a positive cutoff. -/
def FoldingRound.McaEstimate (dom : ι ↪ F) (j d A : ℕ) (e : StageErrors) : Prop :=
  match e.cutoff j with
  | none => R.McaBoundAt dom j d A (e.foldErr j)
  | some δ => 0 < δ ∧ R.McaBound dom j d A (e.foldErr j)

open Classical in
/-- The fraction of exceptional challenges for the fixed pre-challenge `pre`. -/
noncomputable def FoldingRound.exceptionRate (dom : ι ↪ F) {j : ℕ} (d A : ℕ)
    (f : Fin (2 ^ (j + 1)) → ι → F) (pre : R.PreChal) : ℝ≥0∞ :=
  ((univ.filter fun ch => R.exceptional dom d A f (pre, ch)).card : ℝ≥0∞) /
    Fintype.card R.Chal

open Classical in
/-- A joint bound controls the fraction of first coordinates with a large fiber. -/
private theorem marked_fraction_le {X Y : Type} [Fintype X] [Fintype Y] [Nonempty X]
    (P : X × Y → Prop) {δ ε : ℝ≥0∞} (hδ : 0 < δ)
    (h : ((univ.filter P).card : ℝ≥0∞) / Fintype.card (X × Y) ≤ ε) :
    ((univ.filter fun x : X => δ <
      ((univ.filter fun y : Y => P (x, y)).card : ℝ≥0∞) / Fintype.card Y).card : ℝ≥0∞) /
        Fintype.card X ≤ ε / δ := by
  by_cases ht : δ = ⊤
  · simp [ht]
  let s := univ.filter fun x : X => δ <
    ((univ.filter fun y : Y => P (x, y)).card : ℝ≥0∞) / Fintype.card Y
  have hc : (univ.filter P).card =
      ∑ x : X, (univ.filter fun y : Y => P (x, y)).card := by
    simp only [card_filter, Fintype.sum_prod_type]
  rw [ENNReal.le_div_iff_mul_le (.inl hδ.ne') (.inl ht), ← ENNReal.mul_div_right_comm]
  refine le_trans ?_ h
  rw [hc, Fintype.card_prod, Nat.cast_mul, div_eq_mul_inv _ (_ * _),
    ENNReal.mul_inv (by simp) (by simp), mul_comm (Fintype.card X : ℝ≥0∞)⁻¹,
    ← mul_assoc, ← div_eq_mul_inv, ← div_eq_mul_inv]
  refine ENNReal.div_le_div_right ?_ _
  rw [Nat.cast_sum, ENNReal.sum_div]
  calc
    (s.card : ℝ≥0∞) * δ = ∑ _ ∈ s, δ := by rw [sum_const, nsmul_eq_mul]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ s) (by intros; exact zero_le)
      |>.trans' (sum_le_sum fun x hx => (mem_filter.mp hx).2.le)

/-- The chance that a pre-challenge is marked is at most `e.pre j`. -/
theorem prob_marked_le [SampleableType R.PreChal] {dom : ι ↪ F} {j d A : ℕ}
    {e : StageErrors} (hmca : R.McaEstimate dom j d A e)
    (f : Fin (2 ^ (j + 1)) → ι → F) :
    Pr{let pre ← $ᵗ R.PreChal}[e.mark j (R.exceptionRate dom d A f pre)] ≤ e.pre j := by
  classical
  unfold FoldingRound.McaEstimate at hmca
  unfold StageErrors.mark StageErrors.pre
  cases h : e.cutoff j with
  | none => exact (prEvent_false _).le
  | some δ =>
    rw [h] at hmca
    rw [SampleableType.prEvent_uniformSample]
    exact marked_fraction_le (R.exceptional dom d A f) hmca.1 (hmca.2 f)

end Agreement

section Events

variable {F ι : Type} [Field F] [Fintype F] [DecidableEq F] [Fintype ι] {c : ℕ}
  {B : OracleBundle} (R : FoldingRound F ι c) (E : ProductEncoding F c ι) (j d A : ℕ)
  (word : FoldStmt R (j + 1 + c) × B.Data → ι → Fin (2 ^ (j + 1)) → F)

/-- The rate of exceptions at the pre-challenge of the current word. -/
noncomputable def foldRate (x : FoldStmt R (j + 1 + c) × B.Data) (pre : R.PreChal) : ℝ≥0∞ :=
  R.exceptionRate E.dom d A (fun v y => word x y v) pre

/-- Mark large conditional rates at the pre-challenge and test the remaining challenges
only on unmarked prefixes. -/
def splitRoundBadEvents (mark : ℕ → ℝ≥0∞ → Prop) (x : FoldStmt R (j + 1 + c) × B.Data) :
    BadEventTree oracleRoles (foldRoundSpec R) :=
  .oracleChallenge (fun pre => mark j (foldRate R E j d A word x pre)) fun pre =>
    .message fun msg =>
      .oracleChallenge (fun ch => ¬ mark j (foldRate R E j d A word x pre) ∧
        foldChalBad R E j d A word x pre msg ch) fun _ => .done

/-- The split event covers every bad challenge of the original round. -/
theorem splitRoundBadEvents_occurs (mark : ℕ → ℝ≥0∞ → Prop)
    (x : FoldStmt R (j + 1 + c) × B.Data) (tr : OracleTranscript (foldRoundSpec R))
    (h : (foldRoundBadEvents R E j d A word x).Occurs tr) :
    (splitRoundBadEvents R E j d A word mark x).Occurs tr := by
  obtain ⟨pre, msg, ch, ⟨⟩⟩ := tr
  by_cases hp : mark j (foldRate R E j d A word x pre)
  · exact Or.inl hp
  · exact Or.inr (Or.inl ⟨hp, (h.resolve_left id).resolve_right id⟩)

/-- On unmarked prefixes the exceptional probability plus the claim error bounds the
probability of a bad challenge, for any message sent after the pre-challenge. -/
theorem prob_unmarked_le [SampleableType R.Chal] {e : StageErrors}
    (hmca : R.McaEstimate E.dom j d A e)
    (hclaim : R.ClaimSoundness j) (x : FoldStmt R (j + 1 + c) × B.Data) {L : ℕ}
    (hL : (candidates E.toEvaluableCode (j + 1) (A - R.loss) (word x)).card ≤ L)
    (pre : R.PreChal) (msg : R.Msg) :
    Pr{let ch ← $ᵗ R.Chal}[¬ e.mark j (foldRate R E j d A word x pre) ∧
      foldChalBad R E j d A word x pre msg ch] ≤ foldChalError R (e.main j) L := by
  classical
  by_cases hp : e.mark j (foldRate R E j d A word x pre)
  · exact (prEvent_mono _ _ (fun _ => False) fun _ h => h.1 hp).trans
      ((prEvent_false _).le.trans zero_le)
  refine (prEvent_and_le_right _ _ _).trans ?_
  unfold foldChalBad foldChalError
  refine (prEvent_or_le _ _ _).trans (add_le_add ?_ ?_)
  · rw [SampleableType.prEvent_uniformSample]
    unfold FoldingRound.McaEstimate at hmca
    unfold StageErrors.mark at hp
    unfold StageErrors.main
    cases h : e.cutoff j with
    | none =>
      rw [h] at hmca
      exact hmca pre (fun v y => word x y v)
    | some δ =>
      rw [h] at hp
      exact le_of_not_gt hp
  · rw [mul_div_assoc]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hL) zero_le)
    refine prEvent_exists_finset_le_card_mul _ _ _ fun m _ => ?_
    let cl := x.1.claim.cast (Nat.add_right_comm j 1 c)
    let m' := castMsg (Nat.add_right_comm j 1 c) m
    by_cases h : cl.Holds m' ∧ msg = R.honestMsg pre cl.weight m'
    · exact (prEvent_mono _ _ (fun _ => False) fun _ he => he.1 h).trans
        ((prEvent_false _).le.trans zero_le)
    · refine (prEvent_and_le_right _ _ _).trans ?_
      rw [SampleableType.prEvent_uniformSample]
      convert hclaim pre cl m' msg h using 1
      congr! 4

/-- The two errors of a fold, in the order of the challenges. -/
noncomputable def splitRoundError (e : StageErrors) (L : ℕ → ℕ) (i : ℕ) :
    ChallengeNode oracleRoles (foldRoundSpec R) → ℝ≥0∞ :=
  fun nd => if nd.1 matches .inl _ then e.pre i else foldChalError R (e.main i) (L i)

/-- The total charge of round `i` on every transcript. -/
noncomputable def splitRoundSum (e : StageErrors) (L : ℕ → ℕ) (i : ℕ) : ℝ≥0∞ :=
  e.pre i + foldChalError R (e.main i) (L i)

/-- The per-node charges of the descending folding loop. -/
noncomputable def splitLoopError (k : ℕ) (e : StageErrors) (L : ℕ → ℕ) :
    ChallengeNode oracleRoles (foldLoopSpec R k) → ℝ≥0∞ :=
  repeatDownNodes (M := fun _ => ℝ≥0∞) k OracleProtocolSpec.done
    (fun j => splitRoundError R e L j) fun _ => 0

end Events

end Whir
