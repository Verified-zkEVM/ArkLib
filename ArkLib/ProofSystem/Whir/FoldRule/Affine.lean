/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import ArkLib.Data.Fin.Tuple.EvenOdd
public import ArkLib.ProofSystem.Whir.FoldRule
public import
  ArkLib.Data.CodingTheory.ReedSolomon.MutualCorrelatedAgreement.AffineCombiner.FoldingRound

/-!
# The two affine fold rules with headroom

An affine fold combines the lane pair `(F, G) = (f_{2u}, f_{2u+1})` into the lane
`G + (α + β X) F` of the folded word. It raises the degree by one, so the lanes need headroom:
a level whose committed messages have `c₀` message bits works with lane messages of `c ≥ c₀` bits,
and the folds of the level act exactly on those messages. The entries at indices `≥ 2 ^ c₀` are
the overflow coefficients, which the commit stage sends. The fold never drops a coefficient while
the lanes stay below `2 ^ c - 1` (`Whir.LanesBelow`). The prover also sends the claim correction.

Both rules use the same polynomial arithmetic, packaged as `Whir.XShift`: multiplication by `X`
on a lane message of `2 ^ c` coefficients, which drops the top entry. Other bases, such as the
novel basis of leanVM with its `mulXA` formula, supply their own `XShift` with a proof of
`XShift.Spec`.

## The deployed affine fold

This is the fold of the leanVM verifier, from the affine combiner of CWYZ26 (Theorem 1.1). The
verifier draws no pre-challenge. The prover sends `(u₀, w, c₀, c₁)` and the verifier draws
`(α, β)`. Write `Λ_a` for the claim weight with lowest variable `a`. For the honest lanes
`(F, G)` the message is `u₀ = Λ₀ G`, `w = Λ₁ F - Λ₀ F`, `c₀ = Λ₀ (X F)` and `c₁ = Λ₁ (X F)`.
The folded claim has the weight `Λ_α` and the value
`u₀ + α (σ - u₀) + α² w + β c₀ + α β (c₁ - c₀)`.
This is leanVM's `foldClaim`. In characteristic two, where `-` is `+`, they agree.
Its exceptional challenges are those of the interleaved affine combiner, and its error is
`ReedSolomon.interleavedAffineMcaError` at loss one.

## The equal-degree affine fold

This is the equal-degree combiner of CWYZ26 (Theorem 5.1 and Theorem 5.2). The verifier draws
`θ`, the prover sends the round message, and the verifier draws `(α, β)`. The lane `F` is replaced
by `F + θ G`, so the folded lane is `G + (α + β X)(F + θ G)`, which keeps both witnesses at degree
below `d` while the output has degree at most `d`. The round message has the same four scalars,
computed from the lanes `(F + θ G, G)`. The folded claim is the deployed one with `σ` replaced by
`σ + θ u₀`, since `Λ₀ (F + θ G) + Λ₁ G = σ + θ u₀`. Its exceptional challenges are those of the
interleaved equal-degree combiner, and its error is `ReedSolomon.interleavedEqualDegreeMcaError`
at loss one. The choice `θ = 0` recovers the deployed fold.

## Main definitions

* `Whir.XShift`: multiplication by `X` on lane messages.
* `Whir.XShift.Spec`: the shift matches the encoding on messages with room to grow.
* `Whir.XShift.pow`: the shift of the monomial basis `X ^ w`.
* `Whir.AffineMsg`: the round message `(u₀, w, c₀, c₁)`.
* `Whir.affineFoldValue`: the claim value after an affine fold.
* `Whir.affine`: the deployed affine fold rule.
* `Whir.equalDegree`: the equal-degree affine fold rule.

## Main statements

* `Whir.affine_lawful` and `Whir.equalDegree_lawful`: the laws of each rule, for a
  shift that matches the encoding (`Whir.XShift.Spec`).
* `Whir.equalDegree_mcaBound_of_affine`: the equal-degree error is at most the affine error plus
  the Johnson list term of CWYZ26.
* `Whir.XShift.pow_spec`: `XShift.pow` matches the monomial encoding.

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

/-- Multiplication by `X` on a lane message of `2 ^ c` coefficients. The product of a message
below `2 ^ c - 1` is again a message of `2 ^ c` coefficients. Above that, the map drops the top
entry. -/
structure XShift (F : Type u) [Field F] (c : ℕ) where
  /-- Multiplication by `X` on lane messages. -/
  mulX : (Fin (2 ^ c) → F) →ₗ[F] (Fin (2 ^ c) → F)

/-- The shift `X` matches the product encoding `E`: a message supported on its first `D < 2 ^ c`
coefficients is sent to a message supported on its first `D + 1` coefficients, and multiplying the
message polynomial by `X` at position `x` gives the encoding of the shifted message. -/
def XShift.Spec (X : XShift F c) (E : ProductEncoding F c ι) : Prop :=
  ∀ (D : ℕ) (m : Fin (2 ^ c) → F), D < 2 ^ c → (∀ w : Fin (2 ^ c), D ≤ w.val → m w = 0) →
    (∀ w : Fin (2 ^ c), D + 1 ≤ w.val → X.mulX m w = 0) ∧
      ∀ x, E.dom x * E.toLaneCode.enc m x = E.toLaneCode.enc (X.mulX m) x

/-- The shift of the monomial basis: `X · X ^ w = X ^ (w + 1)`. It moves entry `w` to entry
`w + 1` and drops the top entry. -/
def XShift.pow (F : Type u) [Field F] (c : ℕ) : XShift F c where
  mulX :=
    { toFun := fun m w => if h : w.val = 0 then 0 else m ⟨w.val - 1, by have := w.2; omega⟩
      map_add' := fun m m' => by
        funext w
        simp only [Pi.add_apply]
        split_ifs <;> simp
      map_smul' := fun a m => by
        funext w
        simp only [Pi.smul_apply, RingHom.id_apply]
        split_ifs <;> simp }

/-- The shift `XShift.pow` matches the monomial encoding. -/
theorem XShift.pow_spec (dom : ι ↪ F) :
    (XShift.pow F c).Spec (ProductEncoding.powMonomial dom c) := by
  sorry

/-- The shift applied to every lane of a message with `j` lane bits and `c` message bits. -/
def XShift.laneMul (X : XShift F c) (j : ℕ) (m : Fin (2 ^ (j + c)) → F) : Fin (2 ^ (j + c)) → F :=
  unlanes j fun u => X.mulX (lanes j m u)

/-! ## The round message and the claim value -/

/-- The round message of an affine fold: `u₀`, `w`, `c₀`, `c₁` of the module docstring. -/
structure AffineMsg (F : Type u) where
  /-- The weight half `Λ₀` against the lane `G`. -/
  u₀ : F
  /-- The difference `Λ₁ F - Λ₀ F` of the weight halves against the lane `F`. -/
  w : F
  /-- The weight half `Λ₀` against `X F`. -/
  c₀ : F
  /-- The weight half `Λ₁` against `X F`. -/
  c₁ : F

/-- The claim value after an affine fold by `(α, β)`, from the claim value `σ` and the round
message: `u₀ + α (σ - u₀) + α² w + β c₀ + α β (c₁ - c₀)`. -/
def affineFoldValue (σ α β : F) (msg : AffineMsg F) : F :=
  msg.u₀ + α * (σ - msg.u₀) + α ^ 2 * msg.w + β * msg.c₀ + α * β * (msg.c₁ - msg.c₀)

/-- The even lane of the equal-degree fold: lane `F + θ G` of the message. -/
def foldedEven {j : ℕ} (θ : F) (m : Fin (2 ^ (j + c + 1)) → F) : Fin (2 ^ (j + c)) → F :=
  restrictLow 0 m + θ • restrictLow 1 m

/-- The folded message: `G + (α + β X)(F + θ G)` lane by lane, with `X` acting through
`XShift.mulX`. -/
def affineFoldMessage (X : XShift F c) {j : ℕ} (θ α β : F) (m : Fin (2 ^ (j + c + 1)) → F) :
    Fin (2 ^ (j + c)) → F :=
  restrictLow 1 m + α • foldedEven θ m + β • X.laneMul j (foldedEven θ m)

/-- The honest round message of an affine fold with pre-challenge `θ`, for the claim weight `W`
and the message `m`. -/
def affineHonestMsg (X : XShift F c) {j : ℕ} (θ : F) (W : EvaluableWeight F (j + c + 1))
    (m : Fin (2 ^ (j + c + 1)) → F) : AffineMsg F where
  u₀ := (W.restrictLow 0).inner (restrictLow 1 m)
  w := (W.restrictLow 1).inner (foldedEven θ m) - (W.restrictLow 0).inner (foldedEven θ m)
  c₀ := (W.restrictLow 0).inner (X.laneMul j (foldedEven θ m))
  c₁ := (W.restrictLow 1).inner (X.laneMul j (foldedEven θ m))

/-- The claim after an affine fold with pre-challenge `θ` and challenge `(α, β)`: the weight is
fixed at `α` in its lowest variable and the value is `affineFoldValue (σ + θ u₀) α β`. -/
def affineUpdateClaim {j : ℕ} (θ α β : F) (msg : AffineMsg F) (cl : LinearClaim F (j + c + 1)) :
    LinearClaim F (j + c) :=
  ⟨cl.weight.restrictLow α, affineFoldValue (cl.value + θ * msg.u₀) α β msg⟩

/-- The fold of one column of `2 ^ (j + 1)` lane values at the position with field value `z`:
lane `u` is `G + (α + β z)(F + θ G)` for `F = f_{2u}` and `G = f_{2u+1}`. -/
def affineFoldColumn {j : ℕ} (θ α β z : F) (col : Fin (2 ^ (j + 1)) → F) : Fin (2 ^ j) → F :=
  fun u => Fin.odds col u + (α + β * z) * (Fin.evens col u + θ * Fin.odds col u)

/-! ## The deployed affine fold -/

/-- The deployed affine fold rule. There is no pre-challenge, the challenge is `(α, β)`, and the
round message is `(u₀, w, c₀, c₁)`. Lane `u` of the folded word is `G + (α + β x) F` for
`F = f_{2u}` and `G = f_{2u+1}`. -/
def affine (F : Type u) [Field F] [Fintype F] [DecidableEq F] (ι : Type*) [Fintype ι] (c : ℕ)
    (X : XShift F c) : FoldRule F ι c where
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
  exceptional := fun dom d A f ch =>
    ∃ P, IsInterleavedAffineExceptional dom (Fin.odds f) (Fin.evens f) d A 1 ch.2.1 ch.2.2 P

section AffineLaws

variable [Fintype F] [DecidableEq F] [Fintype ι]

/-- Completeness of the deployed affine fold, for a shift that matches the encoding. -/
theorem affine_complete (X : XShift F c) (E : ProductEncoding F c ι)
    (hX : X.Spec E) (j : ℕ) : (affine F ι c X).Complete E j := by
  sorry

/-- The claim-root bound of the deployed affine fold: a false claim, or a dishonest round
message, survives a uniform challenge `(α, β)` with probability at most `2 / |F|`. -/
theorem affine_claimRootBound (X : XShift F c) (j : ℕ) : (affine F ι c X).ClaimRootBound j := by
  sorry

/-- The mutual-correlated-agreement bound of the deployed affine fold, with the error of the
interleaved affine combiner at `2 ^ j` rows and loss one. Any proved bound on that error, such as
`ReedSolomon.interleavedAffineMcaError_le_integerAffineCount`, gives a bound on the fold through
`FoldRule.McaBound.mono`. -/
theorem affine_mcaBound (X : XShift F c) (dom : ι ↪ F) (j d A : ℕ) :
    (affine F ι c X).McaBound dom j d A (interleavedAffineMcaError dom (2 ^ j) d A 1) := by
  sorry

/-- Soundness of the non-exceptional challenges of the deployed affine fold, with loss one. -/
theorem affine_exceptionalSound (X : XShift F c) (dom : ι ↪ F) (j d A : ℕ) :
    (affine F ι c X).ExceptionalSound dom j d A := by
  sorry

/-- The laws of the deployed affine fold. -/
theorem affine_lawful (X : XShift F c) (E : ProductEncoding F c ι) (hX : X.Spec E) :
    (affine F ι c X).Lawful E (fun j d A => interleavedAffineMcaError E.dom (2 ^ j) d A 1) :=
  ⟨affine_complete X E hX, affine_claimRootBound X, fun j d A => affine_mcaBound X E.dom j d A,
    fun j d A => affine_exceptionalSound X E.dom j d A⟩

end AffineLaws

/-! ## The equal-degree affine fold -/

/-- The equal-degree affine fold rule. The pre-challenge is `θ`, the challenge is `(α, β)`, and the
round message is `(u₀, w, c₀, c₁)` computed from the lanes `(F + θ G, G)`. Lane `u` of the folded
word is `G + (α + β x)(F + θ G)` for `F = f_{2u}` and `G = f_{2u+1}`. -/
def equalDegree (F : Type u) [Field F] [Fintype F] [DecidableEq F] (ι : Type*) [Fintype ι]
    (c : ℕ) (X : XShift F c) : FoldRule F ι c where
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
  exceptional := fun dom d A f ch =>
    ∃ P, IsInterleavedEqualDegreeExceptional dom (Fin.evens f) (Fin.odds f) d A 1 ch.1 ch.2.1
      ch.2.2 P

section EqualDegreeLaws

variable [Fintype F] [DecidableEq F] [Fintype ι]

/-- Completeness of the equal-degree affine fold, for a shift that matches the encoding. -/
theorem equalDegree_complete (X : XShift F c) (E : ProductEncoding F c ι)
    (hX : X.Spec E) (j : ℕ) : (equalDegree F ι c X).Complete E j := by
  sorry

/-- The claim-root bound of the equal-degree affine fold: for every `θ`, a false claim, or a
dishonest round message, survives a uniform challenge `(α, β)` with probability at most
`2 / |F|`. -/
theorem equalDegree_claimRootBound (X : XShift F c) (j : ℕ) :
    (equalDegree F ι c X).ClaimRootBound j := by
  sorry

/-- The mutual-correlated-agreement bound of the equal-degree affine fold, with the error of the
interleaved equal-degree combiner at `2 ^ j` rows and loss one. -/
theorem equalDegree_mcaBound (X : XShift F c) (dom : ι ↪ F) (j d A : ℕ) :
    (equalDegree F ι c X).McaBound dom j d A
      (interleavedEqualDegreeMcaError dom (2 ^ j) d A 1) := by
  sorry

/-- Soundness of the non-exceptional challenges of the equal-degree affine fold, with loss
one. -/
theorem equalDegree_exceptionalSound (X : XShift F c) (dom : ι ↪ F) (j d A : ℕ) :
    (equalDegree F ι c X).ExceptionalSound dom j d A := by
  sorry

/-- The laws of the equal-degree affine fold. -/
theorem equalDegree_lawful (X : XShift F c) (E : ProductEncoding F c ι) (hX : X.Spec E) :
    (equalDegree F ι c X).Lawful E
      (fun j d A => interleavedEqualDegreeMcaError E.dom (2 ^ j) d A 1) :=
  ⟨equalDegree_complete X E hX, equalDegree_claimRootBound X,
    fun j d A => equalDegree_mcaBound X E.dom j d A,
    fun j d A => equalDegree_exceptionalSound X E.dom j d A⟩

/-- The equal-degree fold has the error of the affine fold plus the Johnson list term
`⌊n (A - 1 - d) / ((A - 1)² - n d)⌋ / q`, when `n d < (A - 1)²`, for the domain size `n` and the
field size `q`. -/
theorem equalDegree_mcaBound_of_affine (X : XShift F c) (dom : ι ↪ F) (j d A : ℕ)
    (hJ : Fintype.card ι * d < (A - 1) ^ 2) :
    (equalDegree F ι c X).McaBound dom j d A
      (interleavedAffineMcaError dom (2 ^ j) d A 1 +
        ENNReal.ofReal
          (((⌊(Fintype.card ι : ℝ) * ((A : ℝ) - 1 - d) /
            (((A : ℝ) - 1) ^ 2 - Fintype.card ι * d)⌋₊ : ℕ) : ℝ) / Fintype.card F)) :=
  (equalDegree_mcaBound X dom j d A).mono _
    (interleavedEqualDegreeMcaError_le_interleavedAffineMcaError_add dom (2 ^ j) hJ)

end EqualDegreeLaws

end Whir
