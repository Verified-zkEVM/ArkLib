/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tom Wambsgans, scaraven, Quang Dao

Derived-source notice:
Copyright (c) 2026 leanEthereum
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tom Wambsgans, scaraven
Modified for ArkLib: use low row bits, arbitrary fields and a pre-challenge `θ`.
Source: https://github.com/leanEthereum/leanVM/tree/273ee9794677b73d2051d8882ae478e30afbd937
formal/lean_vm/LeanVM/Protocol/Whir/Sound/Tuple.lean
formal/lean_vm/LeanVM/Protocol/Whir/Sound/FoldRound.lean
formal/lean_vm/LeanVM/Protocol/ToArkLib/Whir/AffineCombinerLemma43.lean
-/
module

public import ArkLib.ProofSystem.Whir.FoldingRound
public import
  ArkLib.Data.CodingTheory.ReedSolomon.MutualCorrelatedAgreement.AffineCombiner.FoldingRound
import ArkLib.Data.Polynomial.CoefficientAgreement
import ArkLib.ToMathlib.Finset.AffineZeros

/-!
# The two affine folding rounds with headroom

An affine fold combines the row pair `(F, G) = (f_{2u}, f_{2u+1})` into the row
`G + (α + β X) F` of the folded word. It can raise the maximum input degree by at most one, so
the rows need headroom: a level whose committed messages have `c₀` message bits works with row
messages of `c ≥ c₀` bits, and the folds of the level act exactly on those messages. The entries
at indices `≥ 2 ^ c₀` are the overflow coefficients, which the commit stage sends. For
`MulX.monomial` and other shifts proved to implement multiplication by `X` in the chosen basis, the
fold drops no coefficient while the rows stay below `2 ^ c - 1` (`Whir.RowsSupportLT`). For a level
that starts with `2 ^ c₀` coefficients per row, `k` affine rounds fit when `2 ^ c₀ + k ≤ 2 ^ c`, so
choose the working width `c` at least that large. The prover also sends the claim correction.

Both folding rounds use the same polynomial arithmetic, packaged as `Whir.MulX`: multiplication
by `X` on a row message of `2 ^ c` coefficients. `MulX.Spec` constrains it only on messages with
headroom, that is, messages whose top coefficient is zero, and does not by itself fix the
coefficients of the product. The monomial shift `MulX.monomial` implements multiplication by `X` and
drops the top entry. Other bases, such as the novel basis of leanVM with its `mulXA`
formula, supply their own `MulX` with a proof of `MulX.Spec`.

## The deployed affine fold

This is the fold of the leanVM verifier, from the affine combiner of CWYZ26 (Theorem 1.1). The
verifier draws no pre-challenge. The prover sends `(u₀, w, c₀, c₁)` and the verifier draws
`(α, β)`. Write `Λ_a` for the claim weight with lowest variable `a`. For the honest rows
`(F, G)` the message is `u₀ = Λ₀ G`, `w = Λ₁ F - Λ₀ F`, `c₀ = Λ₀ (X F)` and `c₁ = Λ₁ (X F)`.
The folded claim has the weight `Λ_α` and the value
`u₀ + α (σ - u₀) + α² w + β c₀ + α β (c₁ - c₀)`.
This is leanVM's `foldClaim`. In characteristic two, where `-` is `+`, they agree.
Its exceptional challenges are those of the interleaved affine combiner, and its error is
`ReedSolomon.interleavedAffineMcaError` at loss one.

## The equal-degree affine fold

This is the equal-degree combiner of CWYZ26 (Theorem 5.1 and Theorem 5.2). The verifier draws
`θ`, the prover sends the round message, and the verifier draws `(α, β)`. The row `F` is replaced
by `F + θ G`, so the folded row is `G + (α + β X)(F + θ G)`, which keeps both witnesses at degree
below `d` while the output has degree at most `d`. The round message has the same four scalars,
computed from the rows `(F + θ G, G)`. The folded claim is the deployed one with `σ` replaced by
`σ + θ u₀`, since `Λ₀ (F + θ G) + Λ₁ G = σ + θ u₀`. Its exceptional challenges are those of the
interleaved equal-degree combiner, and its error is `ReedSolomon.interleavedEqualDegreeMcaError`
at loss one. The choice `θ = 0` recovers the deployed fold and its claim computations. The
equal-degree rule still requires both witnesses to have degree below `d`. For example, take one
pair over `ZMod 17` on `{0, 1, 2}` with even row zero, odd row `X`, `d = 1`, `A = 3` and
`θ = α = β = 0`. The deployed rule accepts the witness rows `(0, X)` with zero loss. The
equal-degree rule needs two constants, which cannot produce the folded word `X`.

## Main definitions

* `Whir.MulX`: multiplication by `X` on row messages.
* `Whir.MulX.Spec`: the shift matches the encoding on messages with room to grow.
* `Whir.MulX.monomial`: the shift of the monomial basis `X ^ w`.
* `Whir.AffineMsg`: the round message `(u₀, w, c₀, c₁)`.
* `Whir.affineFoldValue`: the claim value after an affine fold.
* `Whir.FoldingRound.affine`: the deployed affine folding round.
* `Whir.FoldingRound.equalDegreeAffine`: the equal-degree affine folding round.

## Main statements

* `Whir.FoldingRound.affine_securityProperties` and
  `Whir.FoldingRound.equalDegreeAffine_securityProperties`: the security properties of each
  folding round, for a shift that matches the encoding (`Whir.MulX.Spec`).
* `Whir.FoldingRound.equalDegreeAffine_mcaBound_of_affine`: the equal-degree error is at most the
  affine error plus the Johnson list term of CWYZ26.
* `Whir.MulX.monomial_spec`: `MulX.monomial` matches the monomial encoding.

## References

* [Chiesa, A., Weissenberg, G., Yogev, E., and Zheng, K. Z.,
    *Affine combiners for Reed–Solomon proximity gaps*][CWYZ26]
* [Arnon, G., Chiesa, A., Fenzi, G., and Yogev, E., *WHIR: Reed–Solomon Proximity Testing
    with Super-Fast Verification*][ACFY24]
-/

@[expose] public section

namespace Whir

open scoped BigOperators ENNReal
open Finset Polynomial ReedSolomon

universe u

variable {F : Type u} [Field F] {ι : Type*} {c : ℕ}

/-! ## Multiplication by `X` -/

/-- Multiplication by `X` on a row message of `2 ^ c` coefficients. On messages with a zero top
coefficient, `MulX.Spec` bounds the output support and requires the shifted encoding to equal
the input encoding times the domain point. These conditions alone need not determine the shifted
coefficients. It imposes no condition on the image of the top basis vector. -/
structure MulX (F : Type u) [Field F] (c : ℕ) where
  /-- Multiplication by `X` on row messages. -/
  mulX : (Fin (2 ^ c) → F) →ₗ[F] (Fin (2 ^ c) → F)

/-- The shift `X` matches the product encoding `E`: a message supported on its first `D < 2 ^ c`
coefficients is sent to a message supported on its first `D + 1` coefficients, and multiplying the
message polynomial by `X` at position `x` gives the encoding of the shifted message. -/
def MulX.Spec (X : MulX F c) (E : ProductEncoding F c ι) : Prop :=
  ∀ (D : ℕ) (m : Fin (2 ^ c) → F), D < 2 ^ c → (∀ w : Fin (2 ^ c), D ≤ w.val → m w = 0) →
    (∀ w : Fin (2 ^ c), D + 1 ≤ w.val → X.mulX m w = 0) ∧
      ∀ x, E.dom x * E.toEvaluableCode.enc m x = E.toEvaluableCode.enc (X.mulX m) x

/-- The shift of the monomial basis: `X · X ^ w = X ^ (w + 1)`. It moves entry `w` to entry
`w + 1` and drops the top entry, so it truncates a message that has no headroom. -/
def MulX.monomial (F : Type u) [Field F] (c : ℕ) : MulX F c where
  mulX :=
    { toFun := fun m w => if h : w.val = 0 then 0 else m ⟨w.val - 1, by have := w.isLt; omega⟩
      map_add' := fun m m' => by
        funext w
        simp only [Pi.add_apply]
        split_ifs <;> simp
      map_smul' := fun a m => by
        funext w
        simp only [Pi.smul_apply, RingHom.id_apply]
        split_ifs <;> simp }

/-- Shifting coefficients with a zero top entry multiplies their value by the argument. -/
private theorem eval_shift (n : ℕ) (m v : Fin n → F) (z : F)
    (ht : ∀ i, i.val + 1 = n → m i = 0)
    (hv : ∀ i, v i = if h : i.val = 0 then 0 else m ⟨i.val - 1, by omega⟩) :
    z * (∑ i, m i * z ^ i.val) = ∑ i, v i * z ^ i.val := by
  cases n with
  | zero => simp
  | succ n =>
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_succ (fun i => v i * z ^ i.val),
      ht (Fin.last n) rfl, hv 0]
    rw [zero_mul, add_zero, dite_eq_left (by rfl), zero_mul, zero_add, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [hv i.succ, dite_eq_right (by simp)]
    change z * (m i.castSucc * z ^ i.val) = m i.castSucc * z ^ (i.val + 1)
    rw [pow_succ]
    ring

/-- The shift `MulX.monomial` matches the monomial encoding. -/
theorem MulX.monomial_spec (dom : ι ↪ F) :
    (MulX.monomial F c).Spec (ProductEncoding.monomial dom c) := by
  intro D m hD hm
  constructor
  · intro w hw
    change (if h : w.val = 0 then 0 else m ⟨w.val - 1, by omega⟩) = 0
    rw [dite_eq_right (by omega)]
    exact hm _ (by simp only; omega)
  · intro x
    rw [ProductEncoding.monomial_enc_apply, ProductEncoding.monomial_enc_apply]
    exact eval_shift _ m _ (dom x) (fun i hi => hm i (by omega)) (fun _ => rfl)

/-- The shift applied to every row of a message with `j` row bits and `c` message bits. -/
def MulX.mapRows (X : MulX F c) (j : ℕ) (m : Fin (2 ^ (j + c)) → F) : Fin (2 ^ (j + c)) → F :=
  ofRows j fun u => X.mulX (rows j m u)

/-! ## The round message and the claim value -/

/-- The round message of an affine fold: `u₀`, `w`, `c₀`, `c₁` of the module docstring. -/
structure AffineMsg (F : Type u) where
  /-- The weight half `Λ₀` against the row `G`. -/
  u₀ : F
  /-- The difference `Λ₁ F - Λ₀ F` of the weight halves against the row `F`. -/
  w : F
  /-- The weight half `Λ₀` against `X F`. -/
  c₀ : F
  /-- The weight half `Λ₁` against `X F`. -/
  c₁ : F

/-- The claim value after an affine fold by `(α, β)`, from the claim value `σ` and the round
message: `u₀ + α (σ - u₀) + α² w + β c₀ + α β (c₁ - c₀)`. -/
def affineFoldValue (σ α β : F) (msg : AffineMsg F) : F :=
  msg.u₀ + α * (σ - msg.u₀) + α ^ 2 * msg.w + β * msg.c₀ + α * β * (msg.c₁ - msg.c₀)

/-- The even row of the equal-degree fold: row `F + θ G` of the message. -/
def mixedEven {j : ℕ} (θ : F) (m : Fin (2 ^ (j + c + 1)) → F) : Fin (2 ^ (j + c)) → F :=
  partialEvalLow 0 m + θ • partialEvalLow 1 m

/-- The folded message: `G + (α + β X)(F + θ G)` row by row, with `X` acting through
`MulX.mulX`. -/
def affineFoldMessage (X : MulX F c) {j : ℕ} (θ α β : F) (m : Fin (2 ^ (j + c + 1)) → F) :
    Fin (2 ^ (j + c)) → F :=
  partialEvalLow 1 m + α • mixedEven θ m + β • X.mapRows j (mixedEven θ m)

/-- The honest round message of an affine fold with pre-challenge `θ`, for the claim weight `W`
and the message `m`. -/
def affineHonestMsg (X : MulX F c) {j : ℕ} (θ : F) (W : EvaluableWeight F (j + c + 1))
    (m : Fin (2 ^ (j + c + 1)) → F) : AffineMsg F where
  u₀ := (W.partialEvalLow 0).inner (partialEvalLow 1 m)
  w := (W.partialEvalLow 1).inner (mixedEven θ m) - (W.partialEvalLow 0).inner (mixedEven θ m)
  c₀ := (W.partialEvalLow 0).inner (X.mapRows j (mixedEven θ m))
  c₁ := (W.partialEvalLow 1).inner (X.mapRows j (mixedEven θ m))

/-- The claim after an affine fold with pre-challenge `θ` and challenge `(α, β)`: the weight is
fixed at `α` in its lowest variable and the value is `affineFoldValue (σ + θ u₀) α β`. -/
def affineUpdateClaim {j : ℕ} (θ α β : F) (msg : AffineMsg F) (cl : LinearClaim F (j + c + 1)) :
    LinearClaim F (j + c) :=
  ⟨cl.weight.partialEvalLow α, affineFoldValue (cl.value + θ * msg.u₀) α β msg⟩

/-- The fold of one column of `2 ^ (j + 1)` row values at the position with field value `z`:
row `u` is `G + (α + β z)(F + θ G)` for `F = f_{2u}` and `G = f_{2u+1}`. -/
def affineFoldColumn {j : ℕ} (θ α β z : F) (col : Fin (2 ^ (j + 1)) → F) : Fin (2 ^ j) → F :=
  fun u => Fin.odds col u + (α + β * z) * (Fin.evens col u + θ * Fin.odds col u)

/-- The mixed even row and the odd row both retain the input support bound. -/
private theorem affine_support {j D : ℕ} (θ : F) {m : Fin (2 ^ (j + c + 1)) → F}
    (hm : RowsSupportLT (j + 1) D (castMessageBits j m)) (u : Fin (2 ^ j)) (w : Fin (2 ^ c))
    (hw : D ≤ w.val) :
    rows j (mixedEven θ m) u w = 0 ∧ rows j (partialEvalLow 1 m) u w = 0 := by
  have he : rows j (mixedEven θ m) u =
      rows j (partialEvalLow 0 m) u + θ • rows j (partialEvalLow 1 m) u := rfl
  rw [he, rows_partialEvalLow, rows_partialEvalLow]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Fin.evens, Fin.odds]
  erw [hm _ w hw, hm _ w hw]
  simp

/-- The shift and the affine combination act separately on each row. -/
private theorem affine_lane (X : MulX F c) {j : ℕ} (θ α β : F)
    (m : Fin (2 ^ (j + c + 1)) → F) (u : Fin (2 ^ j)) :
    rows j (affineFoldMessage X θ α β m) u =
      rows j (partialEvalLow 1 m) u + α • rows j (mixedEven θ m) u +
        β • X.mulX (rows j (mixedEven θ m) u) := by
  change _ + β • rows j (X.mapRows j (mixedEven θ m)) u = _
  rw [MulX.mapRows, rows_ofRows]
  rfl

/-- The encoding of a folded row is the affine combination at the domain point. -/
private theorem affine_column (X : MulX F c) (E : ProductEncoding F c ι) (hX : X.Spec E)
    {j D : ℕ} (θ α β : F) (m : Fin (2 ^ (j + c + 1)) → F) (hD : D + 1 ≤ 2 ^ c)
    (hm : RowsSupportLT (j + 1) D (castMessageBits j m)) (x : ι) :
    affineFoldColumn θ α β (E.dom x)
        (E.toEvaluableCode.interleavedWord (j + 1) (castMessageBits j m) x) =
      E.toEvaluableCode.interleavedWord j (affineFoldMessage X θ α β m) x := by
  funext u
  have hs := (hX D (rows j (mixedEven θ m) u) hD
    (fun w hw => (affine_support θ hm u w hw).1)).2 x
  have he : rows j (mixedEven θ m) u =
      rows j (partialEvalLow 0 m) u + θ • rows j (partialEvalLow 1 m) u := rfl
  unfold EvaluableCode.interleavedWord
  rw [affine_lane, map_add, map_add, map_smul, map_smul, Pi.add_apply, Pi.smul_apply, ← hs,
    he, map_add, map_smul, rows_partialEvalLow, rows_partialEvalLow]
  simp only [sub_self, sub_zero, zero_smul, one_smul, add_zero, zero_add, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul]
  unfold affineFoldColumn Fin.odds Fin.evens
  ring

/-- An affine fold consumes at most one coefficient of headroom. -/
private theorem affine_headroom (X : MulX F c) (E : ProductEncoding F c ι) (hX : X.Spec E)
    {j D : ℕ} (θ α β : F) (m : Fin (2 ^ (j + c + 1)) → F) (hD : D + 1 ≤ 2 ^ c)
    (hm : RowsSupportLT (j + 1) D (castMessageBits j m)) :
    RowsSupportLT j (D + 1) (affineFoldMessage X θ α β m) := by
  intro u w hw
  have hs := (hX D (rows j (mixedEven θ m) u) hD
    (fun i hi => (affine_support θ hm u i hi).1)).1 w hw
  obtain ⟨he, ho⟩ := affine_support θ hm u w (by omega)
  rw [affine_lane]
  simp [he, ho, hs]

/-- The affine update with the true claim and honest scalars gives the folded inner product. -/
private theorem affine_inner (X : MulX F c) {j : ℕ} (θ α β : F)
    (W : EvaluableWeight F (j + c + 1)) (m : Fin (2 ^ (j + c + 1)) → F) :
    (W.partialEvalLow α).inner (affineFoldMessage X θ α β m) =
      affineFoldValue (W.inner m + θ * (affineHonestMsg X θ W m).u₀) α β
        (affineHonestMsg X θ W m) := by
  rw [inner_split_low, inner_partialEvalLow]
  simp only [affineFoldValue, affineHonestMsg, affineFoldMessage, partialInner, mixedEven,
    EvaluableWeight.inner_add_right, EvaluableWeight.inner_smul_right]
  ring

/-- A true claim remains true after an honest affine fold at any pre-challenge. -/
private theorem affine_claim (X : MulX F c) {j : ℕ} (θ α β : F)
    (cl : LinearClaim F (j + c + 1)) (m : Fin (2 ^ (j + c + 1)) → F) (h : cl.Holds m) :
    (affineUpdateClaim θ α β (affineHonestMsg X θ cl.weight m) cl).Holds
      (affineFoldMessage X θ α β m) := by
  unfold LinearClaim.Holds at *
  simp only [affineUpdateClaim, affine_inner, h]

/-- If the coefficient of the second challenge is a nonzero affine polynomial, at most
`2 * |F|` challenge pairs solve the equation. -/
private theorem affine_graph_count [Fintype F] [DecidableEq F] (a b : F) (p : F → F)
    (h : a ≠ 0 ∨ b ≠ 0) :
    #{t : F × F | p t.1 + t.2 * (a + t.1 * b) = 0} ≤ 2 * Fintype.card F := by
  let S := univ.filter fun t : F × F => a + t.1 * b + t.2 * 0 = 0
  let T := univ.image fun x : F => (x, -p x / (a + x * b))
  have hs : S.card ≤ Fintype.card F :=
    card_filter_add_mul_add_mul_eq_zero_le (h.imp_right Or.inl)
  have ht : T.card ≤ Fintype.card F := card_image_le.trans_eq card_univ
  rw [two_mul]
  refine le_trans (card_le_card ?_) ((card_union_le S T).trans (Nat.add_le_add hs ht))
  intro t ht
  apply mem_union.mpr
  by_cases hz : a + t.1 * b = 0
  · exact Or.inl (mem_filter.mpr ⟨mem_univ _, by simp [hz]⟩)
  · refine Or.inr (mem_image.mpr ⟨t.1, mem_univ _, Prod.ext rfl ?_⟩)
    exact (div_eq_iff hz).mpr (neg_eq_of_add_eq_zero_right (mem_filter.mp ht).2)

/-- Two different affine transcripts give the same value on at most `2 * |F|` challenges. -/
private theorem affine_count [Fintype F] [DecidableEq F] (θ σ τ : F) (U V : AffineMsg F)
    (h : ¬ (σ = τ ∧ V = U)) :
    #{t : F × F | affineFoldValue (σ + θ * U.u₀) t.1 t.2 U =
      affineFoldValue (τ + θ * V.u₀) t.1 t.2 V} ≤ 2 * Fintype.card F := by
  let a := U.c₀ - V.c₀
  let b := (U.c₁ - U.c₀) - (V.c₁ - V.c₀)
  by_cases hc : a ≠ 0 ∨ b ≠ 0
  · let p := fun x => affineFoldValue (σ + θ * U.u₀) x 0 U -
      affineFoldValue (τ + θ * V.u₀) x 0 V
    refine le_trans (card_le_card ?_) (affine_graph_count a b p hc)
    intro t ht
    have he := (mem_filter.mp ht).2
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    unfold p a b
    unfold affineFoldValue at *
    linear_combination he
  push Not at hc
  have h₀ : U.c₀ = V.c₀ := sub_eq_zero.mp hc.1
  have h₁ : U.c₁ = V.c₁ := by
    have hd : U.c₁ - U.c₀ = V.c₁ - V.c₀ := sub_eq_zero.mp hc.2
    rw [h₀] at hd
    exact sub_left_injective hd
  let q := fun (s : F) (M : AffineMsg F) => ![M.u₀, s + θ * M.u₀ - M.u₀, M.w]
  have hne : q σ U ≠ q τ V := by
    intro he
    have hu : U.u₀ = V.u₀ := congrFun he 0
    have hv : σ + θ * U.u₀ - U.u₀ = τ + θ * V.u₀ - V.u₀ := congrFun he 1
    have hw : U.w = V.w := congrFun he 2
    rw [hu] at hv
    refine h ⟨add_right_cancel (sub_left_injective hv), ?_⟩
    cases U
    cases V
    symm
    congr
  have hq := card_quadratic_eq_le _ _ hne
  refine le_trans (card_le_card ?_) ((card_product _ univ).le.trans
    (Nat.mul_le_mul hq (card_univ (α := F)).le))
  intro t ht
  have he := (mem_filter.mp ht).2
  refine mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _, ?_⟩, mem_univ _⟩
  change U.u₀ + t.1 * (σ + θ * U.u₀ - U.u₀ + t.1 * U.w) =
    V.u₀ + t.1 * (τ + θ * V.u₀ - V.u₀ + t.1 * V.w)
  unfold affineFoldValue at he
  rw [h₀, h₁] at he
  linear_combination he

open Classical in
/-- At each pre-challenge the fraction of surviving false affine claims is at most `2 / |F|`. -/
private theorem affine_survival [Fintype F] (X : MulX F c) {j : ℕ} (θ : F)
    (cl : LinearClaim F (j + c + 1)) (m : Fin (2 ^ (j + c + 1)) → F) (msg : AffineMsg F)
    (h : ¬ (cl.Holds m ∧ msg = affineHonestMsg X θ cl.weight m)) :
    (#{t : F × F | (affineUpdateClaim θ t.1 t.2 msg cl).Holds
      (affineFoldMessage X θ t.1 t.2 m)} : ℝ≥0∞) / Fintype.card (F × F) ≤
        (2 : ℕ) / (Fintype.card F : ℝ≥0∞) := by
  classical
  have hc := affine_count θ (cl.weight.inner m) cl.value (affineHonestMsg X θ cl.weight m) msg h
  rw [Fintype.card_prod, Nat.cast_mul]
  refine le_trans ?_ (ENNReal.mul_div_mul_right _ _ (by positivity)
    (ENNReal.natCast_ne_top (Fintype.card F))).le
  apply ENNReal.div_le_div_right
  rw [← Nat.cast_mul]
  apply Nat.cast_le.mpr
  refine le_of_eq_of_le (congrArg Finset.card ?_) hc
  congr 1
  funext t
  apply propext
  rw [← affine_inner]
  rfl

/-! ## The deployed affine fold -/

/-- The deployed affine folding round. There is no pre-challenge, the challenge is `(α, β)`, and the
round message is `(u₀, w, c₀, c₁)`. Row `u` of the folded word is `G + (α + β x) F` for
`F = f_{2u}` and `G = f_{2u+1}`. -/
def FoldingRound.affine (F : Type u) [Field F] [Fintype F] [DecidableEq F] (ι : Type*)
    [Fintype ι] (c : ℕ) (X : MulX F c) : FoldingRound F ι c where
  PreChal := PUnit
  Chal := F × F
  Msg := AffineMsg F
  foldColumn := fun _ ch z col => affineFoldColumn 0 ch.1 ch.2 z col
  foldMessage := fun _ ch m => affineFoldMessage X 0 ch.1 ch.2 m
  honestMsg := fun _ W m => affineHonestMsg X 0 W m
  updateClaim := fun _ ch msg cl => affineUpdateClaim 0 ch.1 ch.2 msg cl
  claimDegree := 2
  growth := 1
  loss := 1
  rowDegreeStrict := fun b => !b
  exceptional := fun dom d A f ch =>
    ∃ P, IsInterleavedAffineExceptional dom (Fin.odds f) (Fin.evens f) d A 1 ch.2.1 ch.2.2 P

section AffineLaws

variable [Fintype F] [DecidableEq F] [Fintype ι]

/-- Completeness of the deployed affine fold, for a shift that matches the encoding. -/
theorem FoldingRound.affine_complete (X : MulX F c) (E : ProductEncoding F c ι)
    (hX : X.Spec E) (j : ℕ) : (affine F ι c X).Complete E j := by
  constructor
  · intro θ ch m D hD hm x
    exact affine_column X E hX 0 ch.1 ch.2 m hD hm x
  · intro θ ch m D hD hm
    exact affine_headroom X E hX 0 ch.1 ch.2 m hD hm
  · intro θ ch cl m h
    exact affine_claim X 0 ch.1 ch.2 cl m h

/-- The claim-root bound of the deployed affine fold: a false claim, or a dishonest round
message, survives a uniform challenge `(α, β)` with probability at most `2 / |F|`. -/
theorem FoldingRound.affine_claimSoundness (X : MulX F c) (j : ℕ) :
    (affine F ι c X).ClaimSoundness j := by
  exact fun _ cl m msg h => affine_survival X 0 cl m msg h

/-- The mutual-correlated-agreement bound of the deployed affine fold, with the error of the
interleaved affine combiner at `2 ^ j` rows and loss one. Any proved bound on that error, such as
`ReedSolomon.interleavedAffineMcaError_le_integerAffineCount`, gives a bound on the fold through
`FoldingRound.McaBound.mono`. -/
theorem FoldingRound.affine_mcaBound (X : MulX F c) (dom : ι ↪ F) (j d A : ℕ) :
    (affine F ι c X).McaBound dom j d A (interleavedAffineMcaError dom (2 ^ j) d A 1) := by
  classical
  intro f
  let p := fun ch : F × F => ∃ P, IsInterleavedAffineExceptional dom
    (Fin.odds f) (Fin.evens f) d A 1 ch.1 ch.2 P
  refine le_trans ?_ (le_interleavedAffineMcaError dom d A 1 (Fin.odds f) (Fin.evens f))
  change (#{ch : PUnit.{u + 1} × F × F | p ch.2} : ℝ≥0∞) /
    Fintype.card (PUnit.{u + 1} × F × F) ≤ _
  rw [card_filter_punit p, ENNReal.ofReal_div_of_pos (by positivity)]
  rw [ENNReal.ofReal_pow (by positivity)]
  simp [Fintype.card_prod, pow_two, p]

/-- Soundness of the non-exceptional challenges of the deployed affine fold, with loss one. -/
theorem FoldingRound.affine_nonExceptionalWitnessLift (X : MulX F c) (dom : ι ↪ F) (j d A : ℕ) :
    (affine F ι c X).NonExceptionalWitnessLift dom j d A := by
  intro f ch P hn hd ha
  change PUnit.{u + 1} × F × F at ch
  have hs : (univ.filter fun x => ∀ u, (P u).eval (dom x) =
      (affine F ι c X).foldColumn ch.1 ch.2 (dom x) (fun v => f v x) u) =
      interleavedAgreementSet dom (Fin.odds f) (Fin.evens f) ch.2.1 ch.2.2 P := by
    ext x
    rw [mem_filter, mem_interleavedAgreementSet]
    simp only [mem_univ, true_and, affine, affineFoldColumn, zero_mul, add_zero]
    rfl
  rw [hs] at ha ⊢
  have hw : ¬ ∀ U V : Fin (2 ^ j) → F[X], (∀ u, (U u).degree ≤ d) →
      (∀ u, (V u).degree < d) → ¬ IsInterleavedLossWitness dom (Fin.odds f)
        (Fin.evens f) 1 ch.2.1 ch.2.2 P U V := fun h => hn ⟨P, hd, ha, h⟩
  push Not at hw
  obtain ⟨U, V, hU, hV, he, hl⟩ := hw
  refine ⟨Fin.interleave V U, (affine F ι c X).rowDegreeBound_interleave
    (fun u => by simpa [affine] using hV u) (fun u => by simpa [affine] using hU u), ?_, ?_⟩
  · intro x u
    change _ = (Fin.odds (Fin.interleave V U) u).eval (dom x) + (ch.2.1 + ch.2.2 * dom x) *
      ((Fin.evens (Fin.interleave V U) u).eval (dom x) +
        0 * (Fin.odds (Fin.interleave V U) u).eval (dom x))
    rw [he, eval_add, eval_mul, eval_affineMultiplier, Fin.odds_interleave,
      Fin.evens_interleave, zero_mul, add_zero]
  · refine le_trans (card_le_card ?_) hl
    intro x hx
    obtain ⟨hx, hbad⟩ := mem_filter.mp hx
    obtain ⟨u, hu⟩ := mismatch_interleave V U f x (dom x) hbad
    exact mem_filter.mpr ⟨hx, u, hu.symm⟩

/-- The security properties of the deployed affine folding round. -/
theorem FoldingRound.affine_securityProperties (X : MulX F c) (E : ProductEncoding F c ι)
    (hX : X.Spec E) :
    (affine F ι c X).SecurityProperties E
      (fun j d A => interleavedAffineMcaError E.dom (2 ^ j) d A 1) :=
  ⟨affine_complete X E hX, affine_claimSoundness X, fun j d A => affine_mcaBound X E.dom j d A,
    fun j d A => affine_nonExceptionalWitnessLift X E.dom j d A⟩

end AffineLaws

/-! ## The equal-degree affine fold -/

/-- The equal-degree affine folding round. The pre-challenge is `θ`, the challenge is `(α, β)`, and
the round message is `(u₀, w, c₀, c₁)` computed from the rows `(F + θ G, G)`. Row `u` of the
folded word is `G + (α + β x)(F + θ G)` for `F = f_{2u}` and `G = f_{2u+1}`. -/
def FoldingRound.equalDegreeAffine (F : Type u) [Field F] [Fintype F] [DecidableEq F]
    (ι : Type*) [Fintype ι] (c : ℕ) (X : MulX F c) : FoldingRound F ι c where
  PreChal := F
  Chal := F × F
  Msg := AffineMsg F
  foldColumn := fun θ ch z col => affineFoldColumn θ ch.1 ch.2 z col
  foldMessage := fun θ ch m => affineFoldMessage X θ ch.1 ch.2 m
  honestMsg := fun θ W m => affineHonestMsg X θ W m
  updateClaim := fun θ ch msg cl => affineUpdateClaim θ ch.1 ch.2 msg cl
  claimDegree := 2
  growth := 1
  loss := 1
  rowDegreeStrict := fun _ => true
  exceptional := fun dom d A f ch =>
    ∃ P, IsInterleavedEqualDegreeExceptional dom (Fin.evens f) (Fin.odds f) d A 1 ch.1 ch.2.1
      ch.2.2 P

section EqualDegreeLaws

variable [Fintype F] [DecidableEq F] [Fintype ι]

/-- Completeness of the equal-degree affine fold, for a shift that matches the encoding. -/
theorem FoldingRound.equalDegreeAffine_complete (X : MulX F c) (E : ProductEncoding F c ι)
    (hX : X.Spec E) (j : ℕ) : (equalDegreeAffine F ι c X).Complete E j := by
  constructor
  · intro θ ch m D hD hm x
    exact affine_column X E hX θ ch.1 ch.2 m hD hm x
  · intro θ ch m D hD hm
    exact affine_headroom X E hX θ ch.1 ch.2 m hD hm
  · intro θ ch cl m h
    exact affine_claim X θ ch.1 ch.2 cl m h

/-- The claim-root bound of the equal-degree affine fold: for every `θ`, a false claim, or a
dishonest round message, survives a uniform challenge `(α, β)` with probability at most
`2 / |F|`. -/
theorem FoldingRound.equalDegreeAffine_claimSoundness (X : MulX F c) (j : ℕ) :
    (equalDegreeAffine F ι c X).ClaimSoundness j := by
  exact fun θ cl m msg h => affine_survival X θ cl m msg h

/-- The mutual-correlated-agreement bound of the equal-degree affine fold, with the error of the
interleaved equal-degree combiner at `2 ^ j` rows and loss one. -/
theorem FoldingRound.equalDegreeAffine_mcaBound (X : MulX F c) (dom : ι ↪ F) (j d A : ℕ) :
    (equalDegreeAffine F ι c X).McaBound dom j d A
      (interleavedEqualDegreeMcaError dom (2 ^ j) d A 1) := by
  intro f
  refine le_trans ?_ (le_interleavedEqualDegreeMcaError dom d A 1 (Fin.evens f) (Fin.odds f))
  rw [ENNReal.ofReal_div_of_pos (by positivity)]
  rw [ENNReal.ofReal_pow (by positivity)]
  change (_ : ℝ≥0∞) / Fintype.card (F × F × F) ≤ _
  simp only [Fintype.card_prod, Nat.cast_mul, ENNReal.ofReal_natCast, pow_succ, pow_zero,
    one_mul, mul_assoc]
  exact le_rfl

/-- Soundness of the non-exceptional challenges of the equal-degree affine fold, with loss
one. -/
theorem FoldingRound.equalDegreeAffine_nonExceptionalWitnessLift (X : MulX F c) (dom : ι ↪ F)
    (j d A : ℕ) :
    (equalDegreeAffine F ι c X).NonExceptionalWitnessLift dom j d A := by
  intro f ch P hn hd ha
  change F × F × F at ch
  have hs : (univ.filter fun x => ∀ u, (P u).eval (dom x) =
      (equalDegreeAffine F ι c X).foldColumn ch.1 ch.2 (dom x) (fun v => f v x) u) =
      interleavedEqualDegreeAgreementSet dom (Fin.evens f) (Fin.odds f) ch.1 ch.2.1 ch.2.2 P := by
    ext x
    rw [mem_filter, mem_interleavedEqualDegreeAgreementSet, and_iff_right (mem_univ _)]
    rfl
  rw [hs] at ha ⊢
  have hw : ¬ ∀ U V : Fin (2 ^ j) → F[X], (∀ u, (U u).degree < d) →
      (∀ u, (V u).degree < d) →
      (∀ u, P u = V u + affineMultiplier ch.2.1 ch.2.2 * (U u + C ch.1 * V u)) →
      1 < #(interleavedEqualDegreeAgreementLoss dom (Fin.evens f) (Fin.odds f)
        ch.1 ch.2.1 ch.2.2 P U V) := fun h => hn ⟨P, hd, ha, h⟩
  push Not at hw
  obtain ⟨U, V, hU, hV, he, hl⟩ := hw
  refine ⟨Fin.interleave U V, (equalDegreeAffine F ι c X).rowDegreeBound_interleave
    (fun u => by simpa [equalDegreeAffine] using hU u)
    (fun u => by simpa [equalDegreeAffine] using hV u),
    ?_, ?_⟩
  · intro x u
    change _ = (Fin.odds (Fin.interleave U V) u).eval (dom x) + (ch.2.1 + ch.2.2 * dom x) *
      ((Fin.evens (Fin.interleave U V) u).eval (dom x) +
        ch.1 * (Fin.odds (Fin.interleave U V) u).eval (dom x))
    rw [he, eval_add, eval_mul, eval_affineMultiplier, Fin.odds_interleave,
      Fin.evens_interleave, eval_add, eval_mul, eval_C]
  · refine le_trans (card_le_card ?_) hl
    intro x hx
    obtain ⟨hx, hbad⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨hx, mismatch_interleave U V f x (dom x) hbad⟩

/-- The security properties of the equal-degree affine folding round. -/
theorem FoldingRound.equalDegreeAffine_securityProperties (X : MulX F c)
    (E : ProductEncoding F c ι) (hX : X.Spec E) :
    (equalDegreeAffine F ι c X).SecurityProperties E
      (fun j d A => interleavedEqualDegreeMcaError E.dom (2 ^ j) d A 1) :=
  ⟨equalDegreeAffine_complete X E hX, equalDegreeAffine_claimSoundness X,
    fun j d A => equalDegreeAffine_mcaBound X E.dom j d A,
    fun j d A => equalDegreeAffine_nonExceptionalWitnessLift X E.dom j d A⟩

/-- The equal-degree fold has the error of the affine fold plus a Johnson list term. For domain
size `n` and field size `q`, assume `n d < (A - 1)²` in ℕ. The equal-degree error is at most the
affine error plus `⌊n (A - 1 - d) / ((A - 1)² - n d)⌋₊ / q`. Compute the quotient inside the floor
in ℝ and take its floor in ℕ. -/
theorem FoldingRound.equalDegreeAffine_mcaBound_of_affine (X : MulX F c) (dom : ι ↪ F) (j d A : ℕ)
    (hJ : Fintype.card ι * d < (A - 1) ^ 2) :
    (equalDegreeAffine F ι c X).McaBound dom j d A
      (interleavedAffineMcaError dom (2 ^ j) d A 1 +
        ENNReal.ofReal
          (((⌊(Fintype.card ι : ℝ) * ((A : ℝ) - 1 - d) /
            (((A : ℝ) - 1) ^ 2 - Fintype.card ι * d)⌋₊ : ℕ) : ℝ) / Fintype.card F)) :=
  (equalDegreeAffine_mcaBound X dom j d A).mono _
    (interleavedEqualDegreeMcaError_le_interleavedAffineMcaError_add dom (2 ^ j) hJ)

end EqualDegreeLaws

end Whir
