/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import ArkLib.ProofSystem.Whir.FoldingRound
public import ArkLib.ProofSystem.Sumcheck.Codec
public import
  ArkLib.Data.CodingTheory.ReedSolomon.MutualCorrelatedAgreement.AffineCombiner.Interleaved
import ArkLib.Data.CodingTheory.ReedSolomon.MutualCorrelatedAgreement.FullAgreement
import ArkLib.Data.Polynomial.CoefficientAgreement

/-!
# The scalar folding round

The scalar fold fixes the lowest row bit to a challenge `r`: row `u` of the folded word is
`(1 - r) f_{2u} + r f_{2u+1}`. On columns it is `Whir.partialEvalLow r`. On messages it is the
same map, since the row bits are the lowest bits. The folded word stays in the code, so the
scalar fold needs no headroom: `growth` is zero.

A linear claim `⟨W, m⟩ = σ` splits over the two rows. Write `W_a` for the weight with lowest
variable `a`, and `m_b` for the row `b` of the message. Then `σ = ⟨W₀, m₀⟩ + ⟨W₁, m₁⟩`. The
folded claim is `⟨W_r, m_r⟩`, where `W_r = (1 - r) W₀ + r W₁` and `m_r = (1 - r) m₀ + r m₁`.
It is a quadratic in `r` with coefficients `a = ⟨W₀, m₀⟩`, `b = ⟨W₀, m₁⟩ + ⟨W₁, m₀⟩` and
`σ - a = ⟨W₁, m₁⟩`:
`(1 - r)² a + r (1 - r) b + r² (σ - a)`.
WHIR sends the pair `(a, b)`. In the monomial basis the round polynomial is
`a + (b - 2a) X + (σ - b) X²`. The Boolean Sum-check codec `Codec.omitCoeff 1` of D21 sends
the constant and quadratic coefficients `(a, σ - b)`. For the codec design, see
`docs/design/interaction-rebuild/D21-sumcheck-codecs.md`.

Folding by a history of challenges `α`, oldest first, is folding by `α` in the data layer:
`foldList` is `Whir.foldColumn α` and `foldMsgs` is `Whir.foldRows α`. The consistency of the
interleaved word then follows from `EvaluableCode.foldColumn_interleavedWord`, for every message
and every evaluable code. Challenge `i` of the history folds row bit `i`, the bit of weight `2 ^ i`,
so the oldest challenge folds the lowest bit.

The mutual correlated agreement of the scalar fold is the one of ACFY24 for the interleaved
Reed–Solomon code: at loss zero, if the folded word agrees with a degree-`d` polynomial tuple on
`A` positions at a non-exceptional challenge, then both row tuples agree with polynomial tuples
on those positions. At an exceptional challenge the implication can fail. For one pair over
`ZMod 17` on the domain `{0, 1, 2}` with even row zero, odd row `X`, `d = 0`, `A = 3` and
`r = 0`, the folded word is zero, but no constant agrees with the odd row everywhere.

## Main definitions

* `Whir.scalarFoldValue`: the claim value after a scalar fold.
* `Whir.scalarMsgEquivOmitCoeffOne` maps WHIR wire pairs `(a, b)` bijectively to
  `omitCoeff 1` messages `(a, σ - b)` for each claim `σ`.
* `Whir.IsInterleavedScalarExceptional`: an exceptional challenge of the interleaved scalar
  combiner, in the style of the affine combiner's exceptional predicate.
* `Whir.interleavedScalarMcaError`: the worst-case probability of an exceptional scalar challenge.
* `Whir.FoldingRound.scalar`: the scalar folding round.

## Main statements

* `Whir.scalarFoldValue_eq_omitCoeff_one` shows that evaluating the polynomial decoded from
  `(a, σ - b)` at the challenge gives the scalar fold value for `(a, b)`.
* `Whir.FoldingRound.scalar_complete`: the completeness identity, with headroom and claims.
* `Whir.FoldingRound.scalar_claimSoundness`: the claim-root bound at degree two.
* `Whir.FoldingRound.scalar_mcaBound`: the mutual-correlated-agreement bound with the interleaved
  scalar error.
* `Whir.interleavedScalarMcaError_le_scalarMcaError`: the interleaved scalar error at any number of
  rows is at most the scalar error of the affine combiner module.
* `Whir.FoldingRound.scalar_mcaBound_scalarMcaError`: the mutual-correlated-agreement bound with
  the scalar error of the affine combiner module, for every round.
* `Whir.FoldingRound.scalar_nonExceptionalWitnessLift`: soundness of the non-exceptional
  challenges, with loss zero.
* `Whir.FoldingRound.scalar_securityProperties`: the security properties together.
* `Whir.interleavedScalarMcaError_one`: one row is the scalar error of the affine combiner module.
* `Whir.FoldingRound.scalar_foldList` and `Whir.FoldingRound.scalar_foldMsgs`: folding by a
  history of challenges is `Whir.foldColumn` on columns and `Whir.foldRows` on messages.
* `Whir.FoldingRound.scalar_consistent_interleavedWord`: the interleaved word of every message is
  consistent with the folded message, under every evaluable code.
* `Whir.FoldingRound.scalar_foldList_bitsOf` and `Whir.FoldingRound.scalar_foldMsgs_bitsOf`: the
  bit order. With the bits of `u` as challenges, oldest first, the fold of a column is its entry
  at `u`, and the fold of a message is its row `u`.

## References

* [Arnon, G., Chiesa, A., Fenzi, G., and Yogev, E., *WHIR: Reed–Solomon Proximity Testing
    with Super-Fast Verification*][ACFY24]
* [Chiesa, A., Weissenberg, G., Yogev, E., and Zheng, K. Z.,
    *Affine combiners for Reed–Solomon proximity gaps*][CWYZ26]
-/

@[expose] public section

namespace Whir

open scoped BigOperators ENNReal
open Finset Polynomial ReedSolomon

universe u

variable {F : Type u} [Field F] {ι : Type*} {c : ℕ}

/-- The claim value after a scalar fold by `r`, from the claim value `σ` and the round message
`(a, b)`: `(1 - r)² a + r (1 - r) b + r² (σ - a)`. -/
def scalarFoldValue (σ r a b : F) : F :=
  (1 - r) ^ 2 * a + r * (1 - r) * b + r ^ 2 * (σ - a)

section OmitCoeff

open Sumcheck Sumcheck.Impl.Representation

/-- For a fixed claim `σ`, the WHIR wire pair `(a, b)` corresponds bijectively to the
`omitCoeff 1` message `![a, σ - b]`. The inverse sends `![a, c]` to `(a, σ - c)`. -/
def scalarMsgEquivOmitCoeffOne (σ : F) : F × F ≃ (Fin 2 → F) :=
  (Equiv.prodCongr (Equiv.refl F) (Equiv.subLeft σ)).trans (finTwoArrowEquiv F).symm

/-- At every challenge `r`, the polynomial that D21's Boolean `omitCoeff 1` decoder reads from
`![a, σ - b]` evaluates to the scalar fold value for the WHIR wire pair `(a, b)`.
`scalarMsgEquivOmitCoeffOne` gives the bijection between these message formats. -/
theorem scalarFoldValue_eq_omitCoeff_one [DecidableEq F] (σ r a b : F) :
    evaluate F 2
        ((Codec.omitCoeff (1 : Fin 3)).decode (Rule.grid ![(0 : F), 1]) σ ![a, σ - b]) r =
      scalarFoldValue σ r a b := by
  have e0 (x : F) : Fin.insertNth (α := fun _ : Fin 3 => F) 1 x ![a, σ - b] 0 = a := rfl
  have e1 (x : F) : Fin.insertNth (α := fun _ : Fin 3 => F) 1 x ![a, σ - b] 1 = x := by
    simp
  have e2 (x : F) : Fin.insertNth (α := fun _ : Fin 3 => F) 1 x ![a, σ - b] 2 = σ - b := rfl
  rw [Codec.omitCoeff_decode, evaluate_ofFn, Fin.sum_univ_three, e0, e1, e2]
  simp [Rule.coeffWeight_grid, Fin.sum_univ_two, scalarFoldValue, Fin.succAbove]
  ring

end OmitCoeff

/-- The challenge `α` is exceptional for the interleaved scalar combiner at loss `s` because of
`P`.

Every row of `P` has degree at most `d`, and at least `A` positions are shared agreements with
the rows `f r + α g r`. Consider witness tuples `F₀`, `G₀` of degree at most `d` with
`P r = F₀ r + α G₀ r` in every row. No such tuples lose at most `s` shared agreements. -/
def IsInterleavedScalarExceptional [DecidableEq F] [Fintype ι] {t : ℕ} (domain : ι ↪ F)
    (f g : Fin t → ι → F) (d A s : ℕ) (α : F) (P : Fin t → F[X]) : Prop :=
  (∀ r, (P r).degree ≤ d) ∧ A ≤ #(interleavedAgreementSet domain f g α 0 P) ∧
    ∀ F₀ G₀ : Fin t → F[X], (∀ r, (F₀ r).degree ≤ d) → (∀ r, (G₀ r).degree ≤ d) →
      ¬ IsInterleavedLossWitness domain f g s α 0 P F₀ G₀

open Classical in
/-- The worst-case probability, over row tuples `(f, g)`, that a uniform scalar challenge has an
exceptional tuple, at `t` rows, output degree `d`, threshold `A` and loss `s`. -/
noncomputable def interleavedScalarMcaError [Fintype F] [DecidableEq F] [Fintype ι]
    (domain : ι ↪ F) (t d A s : ℕ) : ℝ≥0∞ :=
  ⨆ w : (Fin t → ι → F) × (Fin t → ι → F),
    ENNReal.ofReal
      ((#{α : F | ∃ P, IsInterleavedScalarExceptional domain w.1 w.2 d A s α P} : ℝ) /
        (Fintype.card F : ℝ))

/-- A single row is exceptional exactly when its scalar combiner is exceptional. -/
private theorem scalar_exceptional_one_iff [DecidableEq F] [Fintype ι] (dom : ι ↪ F)
    (f g : Fin 1 → ι → F) (d A s : ℕ) (r : F) (P : Fin 1 → F[X]) :
    IsInterleavedScalarExceptional dom f g d A s r P ↔
      IsScalarExceptional dom (f 0) (g 0) d A s r (P 0) := by
  have hm : affineMultiplier r 0 = C r := by simp [affineMultiplier]
  simp only [IsInterleavedScalarExceptional, IsScalarExceptional, IsInterleavedLossWitness,
    IsLossWitness, interleavedAgreementSet_one, interleavedAgreementLoss_one,
    Fin.forall_fin_one, hm]
  refine and_congr_right fun _ => and_congr_right fun _ => ⟨?_, ?_⟩
  · exact fun h U V => h (fun _ => U) (fun _ => V)
  · exact fun h U V => h (U 0) (V 0)

/-- One row is the scalar combiner of the affine combiner module. -/
theorem interleavedScalarMcaError_one [Fintype F] [DecidableEq F] [Fintype ι]
    (domain : ι ↪ F) (d A s : ℕ) :
    interleavedScalarMcaError domain 1 d A s = scalarMcaError domain d A s := by
  classical
  unfold interleavedScalarMcaError scalarMcaError
  refine (Equiv.prodCongr (Equiv.funUnique (Fin 1) (ι → F))
    (Equiv.funUnique (Fin 1) (ι → F))).iSup_congr fun w => ?_
  congr 3
  refine (congrArg Finset.card (Finset.filter_congr fun r _ => ?_)).symm
  have h := scalar_exceptional_one_iff domain w.1 w.2 d A s r
  exact ⟨fun ⟨P, hP⟩ => ⟨P 0, (h P).mp hP⟩, fun ⟨P, hP⟩ => ⟨fun _ => P, (h _).mpr hP⟩⟩

/-- The scalar folding round. The challenge is `r : F`, the round message is the pair `(a, b)` of
`scalarFoldValue`, and there is no pre-challenge. The fold pairs row `2 u` with row `2 u + 1`
and its exceptional challenges are those of the interleaved scalar combiner on the rows
`f_{2u}` and `f_{2u+1} - f_{2u}`, at loss zero. -/
def FoldingRound.scalar (F : Type u) [Field F] [Fintype F] [DecidableEq F] (ι : Type*)
    [Fintype ι] (c : ℕ) :
    FoldingRound F ι c where
  PreChal := PUnit
  Chal := F
  Msg := F × F
  foldColumn := fun _ r _ col => partialEvalLow r col
  foldMessage := fun _ r m => partialEvalLow r m
  honestMsg := fun _ W m => (partialInner W 0 0 m, partialInner W 0 1 m + partialInner W 1 0 m)
  updateClaim := fun _ r msg cl =>
    ⟨cl.weight.partialEvalLow r, scalarFoldValue cl.value r msg.1 msg.2⟩
  claimDegree := 2
  growth := 0
  loss := 0
  rowDegreeStrict := fun _ => false
  exceptional := fun dom d A f ch =>
    ∃ P, IsInterleavedScalarExceptional dom (Fin.evens f)
      (fun u i => Fin.odds f u i - Fin.evens f u i) d A 0 ch.2 P

/-- The true value of the restricted claim is the honest quadratic at the challenge. -/
private theorem scalar_inner {n : ℕ} (W : EvaluableWeight F (n + 1))
    (m : Fin (2 ^ (n + 1)) → F) (r : F) :
    (W.partialEvalLow r).inner (partialEvalLow r m) =
      scalarFoldValue (W.inner m) r (partialInner W 0 0 m)
        (partialInner W 0 1 m + partialInner W 1 0 m) := by
  rw [inner_split_low, inner_partialEvalLow]
  have hr : partialEvalLow r m = (1 - r) • partialEvalLow 0 m + r • partialEvalLow 1 m := by
    simp [partialEvalLow_pair]
  rw [hr, EvaluableWeight.inner_add_right, EvaluableWeight.inner_add_right]
  simp only [scalarFoldValue, partialInner, EvaluableWeight.inner_smul_right]
  ring

/-- The coefficients of the scalar claim determine its value and both round scalars. -/
private theorem scalar_count [Fintype F] [DecidableEq F] (σ τ a b x y : F)
    (h : ¬ (σ = τ ∧ (x, y) = (a, b))) :
    #{r : F | scalarFoldValue σ r a b = scalarFoldValue τ r x y} ≤ 2 := by
  have hne : ![a, b - 2 * a, σ - b] ≠ ![x, y - 2 * x, τ - y] := by
    intro he
    have ha : a = x := congrFun he 0
    have hb : b - 2 * a = y - 2 * x := congrFun he 1
    have hs : σ - b = τ - y := congrFun he 2
    subst x
    have : b = y := sub_left_injective hb
    subst y
    exact h ⟨sub_left_injective hs, rfl⟩
  refine le_trans (card_le_card ?_) (card_quadratic_eq_le _ _ hne)
  intro r hr
  have he := (mem_filter.mp hr).2
  refine mem_filter.mpr ⟨mem_univ _, ?_⟩
  change a + r * (b - 2 * a + r * (σ - b)) = x + r * (y - 2 * x + r * (τ - y))
  unfold scalarFoldValue at he
  linear_combination he

variable [Fintype F] [DecidableEq F] [Fintype ι]

/-- Completeness of the scalar fold: columns of the honest interleaved word fold to the
interleaved word of the folded message, the rows stay below the same bound, and the honest
claim update holds on the folded message. The first part is
`EvaluableCode.foldColumn_interleavedWord` for one row bit. -/
theorem FoldingRound.scalar_complete (E : ProductEncoding F c ι) (j : ℕ) :
    (scalar F ι c).Complete E j := by
  constructor <;> dsimp only [scalar]
  · intro _ r m _ _ _ x
    funext u
    change partialEvalLow r (E.toEvaluableCode.interleavedWord (j + 1) (castMessageBits j m) x) u =
      E.toEvaluableCode.enc (rows j (partialEvalLow r m) u) x
    rw [rows_partialEvalLow, map_add, map_smul, map_smul]
    rfl
  · intro _ r m D _ hm u w hw
    rw [rows_partialEvalLow]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Fin.evens, Fin.odds]
    erw [hm _ w hw, hm _ w hw]
    simp
  · intro _ r cl m h
    change (cl.weight.partialEvalLow r).inner (partialEvalLow r m) = _
    rw [scalar_inner, show cl.weight.inner m = cl.value from h]

/-- The claim-root bound of the scalar fold: a false claim, or a dishonest round message, survives
a uniform challenge with probability at most `2 / |F|`. -/
theorem FoldingRound.scalar_claimSoundness (j : ℕ) : (scalar F ι c).ClaimSoundness j := by
  unfold FoldingRound.ClaimSoundness
  dsimp only [scalar]
  intro _ cl m msg h
  apply ENNReal.div_le_div_right
  apply Nat.cast_le.mpr
  refine le_of_eq_of_le (congrArg Finset.card ?_) (scalar_count (cl.weight.inner m) cl.value
    (partialInner cl.weight 0 0 m) (partialInner cl.weight 0 1 m + partialInner cl.weight 1 0 m)
    msg.1 msg.2 h)
  congr 1
  funext r
  apply propext
  rw [← scalar_inner]
  rfl

/-- The mutual-correlated-agreement bound of the scalar fold, with the error of the interleaved
scalar combiner at `2 ^ j` rows and loss zero. For the error of the affine combiner module, use
`FoldingRound.scalar_mcaBound_scalarMcaError`. Any other proved bound on this error gives a bound
on the fold through `FoldingRound.McaBound.mono`. -/
theorem FoldingRound.scalar_mcaBound (dom : ι ↪ F) (j d A : ℕ) :
    (scalar F ι c).McaBound dom j d A (interleavedScalarMcaError dom (2 ^ j) d A 0) := by
  classical
  intro f
  let g : Fin (2 ^ j) → ι → F := fun u i => Fin.odds f u i - Fin.evens f u i
  refine le_iSup_of_le (Fin.evens f, g) ?_
  let p := fun r => ∃ P, IsInterleavedScalarExceptional dom (Fin.evens f) g d A 0 r P
  change (#{ch : PUnit.{u + 1} × F | p ch.2} : ℝ≥0∞) / Fintype.card (PUnit.{u + 1} × F) ≤
    ENNReal.ofReal ((#{r : F | p r} : ℝ) / Fintype.card F)
  rw [card_filter_punit p, ENNReal.ofReal_div_of_pos (by positivity)]
  simp

/-- Soundness of the non-exceptional challenges of the scalar fold, with loss zero: a tuple close
to the folded word is the fold of a row tuple that agrees with the received word on the same
positions. -/
theorem FoldingRound.scalar_nonExceptionalWitnessLift (dom : ι ↪ F) (j d A : ℕ) :
    (scalar F ι c).NonExceptionalWitnessLift dom j d A := by
  intro f ch P hn hd ha
  change PUnit.{u + 1} × F at ch
  let g : Fin (2 ^ j) → ι → F := fun u i => Fin.odds f u i - Fin.evens f u i
  have hc (v : Fin (2 ^ (j + 1)) → F) (u : Fin (2 ^ j)) (z : F) :
      (scalar F ι c).foldColumn ch.1 ch.2 z v u =
        Fin.evens v u + (ch.2 + 0 * z) * (Fin.odds v u - Fin.evens v u) := by
    change (1 - ch.2) * Fin.evens v u + ch.2 * Fin.odds v u = _
    ring
  have hs : (univ.filter fun x => ∀ u, (P u).eval (dom x) =
      (scalar F ι c).foldColumn ch.1 ch.2 (dom x) (fun v => f v x) u) =
      interleavedAgreementSet dom (Fin.evens f) g ch.2 0 P := by
    ext x
    simp only [mem_filter, mem_univ, true_and, mem_interleavedAgreementSet, hc]
    rfl
  rw [hs] at ha ⊢
  have hw : ¬ ∀ U V : Fin (2 ^ j) → F[X], (∀ u, (U u).degree ≤ d) →
      (∀ u, (V u).degree ≤ d) →
        ¬ IsInterleavedLossWitness dom (Fin.evens f) g 0 ch.2 0 P U V :=
    fun h => hn ⟨P, hd, ha, h⟩
  push Not at hw
  obtain ⟨U, V, hU, hV, he, hl⟩ := hw
  refine ⟨Fin.interleave U (U + V), (scalar F ι c).rowDegreeBound_interleave
    (fun u => by simpa [scalar] using hU u)
    (fun u => by simpa [scalar] using
      (degree_add_le _ _).trans (max_le (hU u) (hV u))), ?_, ?_⟩
  · intro x u
    rw [hc, he, eval_add, eval_mul, eval_affineMultiplier]
    change _ = (Fin.evens (Fin.interleave U (U + V)) u).eval (dom x) + _ *
      ((Fin.odds (Fin.interleave U (U + V)) u).eval (dom x) -
        (Fin.evens (Fin.interleave U (U + V)) u).eval (dom x))
    rw [Fin.evens_interleave, Fin.odds_interleave]
    simp [eval_add]
  · refine le_trans (card_le_card ?_) hl
    intro x hx
    obtain ⟨hx, hbad⟩ := mem_filter.mp hx
    refine mem_filter.mpr ⟨hx, ?_⟩
    obtain ⟨u, hu | hu⟩ := mismatch_interleave U (U + V) f x (dom x) hbad
    · exact ⟨u, Or.inl hu⟩
    · refine ⟨u, or_iff_not_imp_left.mpr fun h hv => hu ?_⟩
      rw [Pi.add_apply, eval_add, not_not.mp h, hv]
      simp [g]

omit [Fintype F] in
/-- On the shared agreement set of an exceptional tuple, the second input has no
interleaved Reed-Solomon extension. -/
private theorem scalar_projection_bad {t d A : ℕ} {dom : ι ↪ F} {f g : Fin t → ι → F}
    {α : F} {P : Fin t → F[X]} (h : IsInterleavedScalarExceptional dom f g d A 0 α P) :
    Code.IsProjectionBad (fun x : F => ![1, x]) (code dom (d + 1) ^⋈ Fin t) A α
      ![fun i r => f r i, fun i r => g r i] := by
  let T := interleavedAgreementSet dom f g α 0 P
  obtain ⟨hd, ha, hbad⟩ := h
  have he (i) (hi : i ∈ T) (r) : (P r).eval (dom i) = f r i + α * g r i := by
    simpa using (mem_interleavedAgreementSet _ _ _ _ _ _ _).mp hi r
  refine ⟨T, ha, ?_, 1, ?_⟩
  · apply (Code.projectedCodeSubmod_moduleInterleavedCode_iff F F (Fin t) ι _ _ T).mpr
    intro r
    apply (projectedWord_mem_code_iff_exists_polynomial dom (d + 1) _ T).mpr
    refine ⟨P r, degree_lt_succ_iff.mpr (hd r), fun i hi => ?_⟩
    erw [Code.InterleavedWord.getRowWord_apply]
    simp [Fin.sum_univ_two, he i hi r]
  · intro hg
    have hrow := (Code.projectedCodeSubmod_moduleInterleavedCode_iff F F (Fin t) ι _ _ T).mp hg
    choose V hV hv using fun r =>
      (projectedWord_mem_code_iff_exists_polynomial dom (d + 1) (g r) T).mp (hrow r)
    have hdeg (r) := degree_lt_succ_iff.mp (hV r)
    apply hbad (fun r => P r - C α * V r) V _ hdeg
    · refine ⟨fun r => by simp [affineMultiplier], ?_⟩
      apply Nat.le_zero.mpr
      rw [card_eq_zero]
      apply filter_eq_empty_iff.mpr
      intro i hi
      rintro ⟨r, hr⟩
      simp [he i hi r, hv r i hi] at hr
    · intro r
      have hm : (C α * V r).degree ≤ (V r).degree := by
        simpa only [smul_eq_C_mul] using degree_smul_le α (V r)
      exact (degree_sub_le _ _).trans (max_le (hd r) (hm.trans (hdeg r)))

omit [Fintype F] in
/-- A failed projection for the scalar line gives an exceptional polynomial at loss zero.
The line is written explicitly so the field and domain can inhabit arbitrary universes. -/
private theorem scalar_exceptional_of_projection_bad {d A : ℕ} {dom : ι ↪ F}
    {α : F} {V : Fin 2 → ι → F}
    (h : Code.IsProjectionBad (fun x : F => ![1, x]) (code dom (d + 1)) A α V) :
    ∃ P, IsScalarExceptional dom (V 0) (V 1) d A 0 α P := by
  obtain ⟨T, ht, hc, j, hj⟩ := h
  obtain ⟨P, hd, he⟩ := (projectedWord_mem_code_iff_exists_polynomial dom (d + 1) _ T).mp hc
  have hs : T ⊆ polynomialAgreementSet dom (combinedWord dom (V 0) (V 1) (C α)) P := by
    intro i hi
    rw [mem_polynomialAgreementSet, combinedWord_C]
    simpa [Fin.sum_univ_two] using he i hi
  refine ⟨P, degree_lt_succ_iff.mp hd, ht.trans (card_le_card hs), ?_⟩
  intro U W hU hW hw
  have hmatch (i) (hi : i ∈ T) : U.eval (dom i) = V 0 i ∧ W.eval (dom i) = V 1 i := by
    by_contra hn
    exact (Nat.not_lt_of_ge hw.2) (card_pos.mpr ⟨i, mem_filter.mpr ⟨hs hi, not_and_or.mp hn⟩⟩)
  apply hj
  rw [projectedWord_mem_code_iff_exists_polynomial]
  fin_cases j
  · exact ⟨U, degree_lt_succ_iff.mpr hU, fun i hi => (hmatch i hi).1⟩
  · exact ⟨W, degree_lt_succ_iff.mpr hW, fun i hi => (hmatch i hi).2⟩

/-- The interleaved scalar error at any number of rows is at most the scalar error of the affine
combiner module. -/
theorem interleavedScalarMcaError_le_scalarMcaError (domain : ι ↪ F) (t d A : ℕ) :
    interleavedScalarMcaError domain t d A 0 ≤ scalarMcaError domain d A 0 := by
  classical
  refine iSup_le fun w => ?_
  let s := univ.filter fun α => ∃ P, IsInterleavedScalarExceptional domain w.1 w.2 d A 0 α P
  have hs : (s.card : ℕ∞) ≤ ENat.card F := by
    rw [ENat.card_eq_coe_fintype_card]
    exact Nat.cast_le.mpr (card_le_univ s)
  obtain ⟨V, hV⟩ := Code.exists_forall_isProjectionBad_of_interleaved (fun x : F => ![1, x])
    (code domain (d + 1)) A ![fun i r => w.1 r i, fun i r => w.2 r i] s hs (by
      intro α hα
      obtain ⟨P, hP⟩ := (mem_filter.mp hα).2
      exact scalar_projection_bad hP)
  refine le_trans ?_ (le_scalarMcaError domain d A 0 (V 0) (V 1))
  apply ENNReal.ofReal_le_ofReal
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Nat.cast_le.mpr
  exact card_le_card fun α hα =>
    mem_filter.mpr ⟨mem_univ _, scalar_exceptional_of_projection_bad (hV α hα)⟩

/-- The mutual-correlated-agreement bound of the scalar fold, with the scalar error of the affine
combiner module, for every round. -/
theorem FoldingRound.scalar_mcaBound_scalarMcaError (dom : ι ↪ F) (j d A : ℕ) :
    (scalar F ι c).McaBound dom j d A (scalarMcaError dom d A 0) := by
  exact (scalar_mcaBound dom j d A).mono _
    (interleavedScalarMcaError_le_scalarMcaError dom (2 ^ j) d A)

/-- The security properties of the scalar folding round. -/
theorem FoldingRound.scalar_securityProperties (E : ProductEncoding F c ι) :
    (scalar F ι c).SecurityProperties E
      (fun j d A => interleavedScalarMcaError E.dom (2 ^ j) d A 0) :=
  ⟨scalar_complete E, scalar_claimSoundness, fun j d A => scalar_mcaBound E.dom j d A,
    fun j d A => scalar_nonExceptionalWitnessLift E.dom j d A⟩

/-! ### Folding by a history of challenges -/

/-- **The scalar fold of a column by a history is `Whir.foldColumn`.** Take the challenges `α`
as a history with trivial pre-challenges, oldest first. Folding a column by the history gives
the column folded by `α` in the data layer, its multilinear extension at `α`. -/
theorem FoldingRound.scalar_foldList {k : ℕ} (z : F) (α : Fin k → F) (col : Fin (2 ^ k) → F) :
    (scalar F ι c).foldList z (List.ofFn fun i => (PUnit.unit, α i)) col =
      Whir.foldColumn α col := by
  induction k with
  | zero => simp [FoldingRound.foldList, Whir.foldColumn, tableEval, eqKernel]
  | succ k ih =>
    rw [List.ofFn_succ, FoldingRound.foldList]
    refine (ih (Fin.tail α) (partialEvalLow (α 0) col)).trans ?_
    exact (tableEval_partialEvalLow (α 0) col (Fin.tail α)).trans
      (congrArg (tableEval col) (Fin.cons_self_tail α))

/-- **The scalar fold of a message by a history is `Whir.foldRows`.** Take the challenges `α`
as a history with trivial pre-challenges, oldest first. Folding a message with `k` row bits by
the history gives its rows combined by the multilinear weights at `α`. -/
theorem FoldingRound.scalar_foldMsgs {k : ℕ} (α : Fin k → F) (m : Fin (2 ^ (k + c)) → F) :
    (scalar F ι c).foldMsgs (List.ofFn fun i => (PUnit.unit, α i)) m = Whir.foldRows α m := by
  induction k with
  | zero =>
    funext w
    have hα : α = bitsOf ⟨0, Nat.two_pow_pos 0⟩ := funext fun i => i.elim0
    change _ = tableEval (fun u => rows 0 m u w) α
    rw [hα, tableEval_bitsOf]
    simp [FoldingRound.foldMsgs, rows]
  | succ k ih =>
    rw [List.ofFn_succ, FoldingRound.foldMsgs, foldRows_succ]
    exact ih (Fin.tail α) (partialEvalLow (α 0) (m ∘ Fin.cast (two_pow_succ_add_comm k c)))

/-- **The scalar case of `FoldingRound.consistent_interleavedWord`**, from the identity
`EvaluableCode.foldColumn_interleavedWord` of the data layer. For the scalar fold, the interleaved
word of every message is consistent with the folded message, under every evaluable code and every
field value of the positions. Unlike the general case, it needs no row bound. -/
theorem FoldingRound.scalar_consistent_interleavedWord {k : ℕ} (dom : ι → F)
    (C : EvaluableCode F c ι) (α : Fin k → F) (m : Fin (2 ^ (k + c)) → F) :
    (scalar F ι c).Consistent dom C (List.ofFn fun i => (PUnit.unit, α i))
      (C.interleavedWord k m)
      ((scalar F ι c).foldMsgs (List.ofFn fun i => (PUnit.unit, α i)) m) := by
  intro x
  rw [scalar_foldList, scalar_foldMsgs, EvaluableCode.foldColumn_interleavedWord]

/-- **The bit order of the scalar fold on columns: the oldest challenge folds the lowest bit.**
If challenge `i` of the history, counted from the oldest, is bit `i` of the index `u`, the bit of
weight `2 ^ i`, then the fold of a column is its entry at `u`. -/
theorem FoldingRound.scalar_foldList_bitsOf {k : ℕ} (z : F) (u : Fin (2 ^ k))
    (col : Fin (2 ^ k) → F) :
    (scalar F ι c).foldList z (List.ofFn fun i => (PUnit.unit, bitsOf (F := F) u i)) col =
      col u := by
  rw [scalar_foldList, Whir.foldColumn, tableEval_bitsOf]

/-- **The bit order of the scalar fold on messages: the oldest challenge folds the lowest row
bit.** If challenge `i` of the history, counted from the oldest, is bit `i` of the row index `u`,
then the fold of a message with `k` row bits is its row `u`. -/
theorem FoldingRound.scalar_foldMsgs_bitsOf {k : ℕ} (u : Fin (2 ^ k))
    (m : Fin (2 ^ (k + c)) → F) :
    (scalar F ι c).foldMsgs (List.ofFn fun i => (PUnit.unit, bitsOf (F := F) u i)) m =
      rows k m u := by
  rw [scalar_foldMsgs]
  funext w
  exact tableEval_bitsOf (fun v => rows k m v w) u

end Whir
