/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Julian Sutherland
-/
module

public import ArkLib.ProofSystem.Sumcheck.Impl.SpecAgreement
public import ArkLib.ProofSystem.Whir.Spec.Transition
public import ArkLib.ToCompPoly.Multivariate.Eq
public import CompPoly.Multivariate.Rename

/-!
# WHIR: computable carriers

The WHIR scripts compute on CompPoly's polynomials. This file defines the carriers of the
statement, the witness and the messages, the operations of the honest prover and of the verifier
on them, and the lemmas that relate each operation to the operation of the specification on Mathlib
polynomials.

## Carriers

- `CWeightPolynomial F m degZ degX` is a `CMvPolynomial (m + 1) F` with the degree bounds of a
  weight polynomial. `CStatement` pairs it with a target.
- `CMultilinear F m` is a `CMvPolynomial m F` of individual degree at most `1`. It carries the
  witness `f̂` and the final message.
- `CRoundMessage F d` is the coefficient representation of a sumcheck round polynomial.

`CWeightPolynomial`, `CStatement` and `CMultilinear` map to the Mathlib types by `toSpec`, which
is surjective for each: every weight polynomial, statement and multilinear polynomial of the
specification is the denotation of a carrier. A round message maps by
`Sumcheck.Impl.Representation.toMessage`. `mk?` builds a carrier from a bare polynomial by
checking the degree bounds.

## Operations

`CWeightPolynomial.fold`, `CMultilinear.fixPrefix`, `CMultilinear.compose`, `roundMessageC`,
`CMultilinear.evalPow`, `CMultilinear.encode`, `cNextStatement` and `cFinalCheck` are the
computable counterparts of `WeightPolynomial.fold`, `MvPolynomial.fixPrefix`,
`Witness.composePolynomials`, `Sumcheck.Spec.SingleRound.projectedRoundPolynomial`, evaluation
under `LinearMvExtension.powAlgHom`, `encode`, `nextStatement` and `finalCheck`. The honest prover
recomputes `ŵ(f̂(X), X)` in each sumcheck round and enumerates the Boolean suffix. The operations
make no running-time claim.

## References

* [Arnon, G., Chiesa, A., Fenzi, G., and Yogev, E., *WHIR: Reed–Solomon Proximity Testing
    with Super-Fast Verification*][ACFY24]
-/

@[expose]
public section

namespace Whir

namespace Spec

open MvPolynomial CPoly

variable {F : Type} [Field F] [DecidableEq F]
  {logOrder numVars degZ degX : ℕ}

/-! ### Operations on CompPoly data -/

/-- `ŵ(f̂(X), X)`: the polynomial `f` substituted for the variable `Z` of `w`. -/
def cCompose {m : ℕ} (f : CMvPolynomial m F) (w : CMvPolynomial (m + 1) F) : CMvPolynomial m F :=
  CMvPolynomial.bind₁ (Fin.cases f CMvPolynomial.X) w

/-- `ŵ(Z, α, X)`: the first `k` variables `X` of `w` fixed to the challenges `α`. -/
def cFoldWeight {n k : ℕ} (w : CMvPolynomial (n + 1) F) (α : Fin k → F) :
    CMvPolynomial (n - k + 1) F :=
  CMvPolynomial.bind₁
    (Fin.cases (CMvPolynomial.X 0) (fun (x : Fin n) => if h : x.val < k
      then CMvPolynomial.C (α ⟨x.val, h⟩)
      else CMvPolynomial.X (Fin.mk (x.val - k + 1) (by omega)))) w

/-- The weight polynomial after a code switch: `ŵ + Z · ∑ᵢ γ^(i+1) · eq(zsᵢ, X)`. -/
def cNextWeight {m t : ℕ} (w : CMvPolynomial (m + 1) F) (γ : F) (zs : Fin (t + 1) → Fin m → F) :
    CMvPolynomial (m + 1) F :=
  w + CMvPolynomial.X 0 * ∑ i : Fin (t + 1), CMvPolynomial.C (γ ^ (i.val + 1)) *
    CMvPolynomial.rename Fin.succ (CMvPolynomial.eqPolynomial (zs i))

/-- `f̂(α, X)`: the first `k` variables of `f` fixed to the challenges `α`. -/
def cFixPrefixPoly {m : ℕ} (k : Fin (m + 1)) (f : CMvPolynomial m F) (α : Fin k → F) :
    CMvPolynomial (m - k) F :=
  CMvPolynomial.bind₁ (fun j : Fin m => if hj : j.val < k.val then CMvPolynomial.C (α ⟨j.val, hj⟩)
    else CMvPolynomial.X ⟨j.val - k, by omega⟩) f

/-- The weighted sum `∑_b ŵ(f̂(b), b)` over the Boolean hypercube. -/
def cWeightSum {m : ℕ} (f : CMvPolynomial m F) (w : CMvPolynomial (m + 1) F) : F :=
  ∑ b : Fin m → Fin 2,
    w.eval (Fin.cases (f.eval fun i => ((b i : ℕ) : F)) fun i => ((b i : ℕ) : F))

/-! ### Bridge lemmas on bare `CMvPolynomial`s -/

omit [DecidableEq F] in
/-- The degree of a computable polynomial in a variable is the degree of its denotation. -/
theorem degreeOf_eq {n : ℕ} (q : CMvPolynomial n F) (j : Fin n) :
    q.degreeOf j = MvPolynomial.degreeOf j (fromCMvPolynomial q) :=
  congrFun (CPoly.degreeOf_equiv (S := F) (p := q)) j

/-- `cCompose` denotes the substitution of `f̂` for the variable `Z`. -/
theorem fromCMvPolynomial_cCompose {m : ℕ} (f : CMvPolynomial m F)
    (w : CMvPolynomial (m + 1) F) :
    fromCMvPolynomial (cCompose f w) =
      (fromCMvPolynomial w).eval₂ MvPolynomial.C
        (Fin.cases (fromCMvPolynomial f) MvPolynomial.X) := by
  unfold cCompose
  rw [CPoly.CMvPolynomial.fromCMvPolynomial_bind₁]
  refine congrArg (fun g => MvPolynomial.eval₂ MvPolynomial.C g (fromCMvPolynomial w))
    (funext fun i => ?_)
  refine Fin.cases ?_ (fun x => ?_) i
  · simp only [Fin.cases_zero]
  · simp only [Fin.cases_succ]
    exact CPoly.CMvPolynomial.fromCMvPolynomial_X x

/-- `cFoldWeight` denotes `Utils.foldWeight`. -/
theorem fromCMvPolynomial_cFoldWeight {n k : ℕ} (w : CMvPolynomial (n + 1) F) (α : Fin k → F) :
    fromCMvPolynomial (cFoldWeight w α) = Utils.foldWeight (fromCMvPolynomial w) α := by
  unfold cFoldWeight Utils.foldWeight
  rw [CPoly.CMvPolynomial.fromCMvPolynomial_bind₁]
  refine congrArg (fun g => MvPolynomial.eval₂ MvPolynomial.C g (fromCMvPolynomial w))
    (funext fun i => ?_)
  refine Fin.cases ?_ (fun x => ?_) i
  · simp only [Fin.cases_zero]
    exact CPoly.CMvPolynomial.fromCMvPolynomial_X 0
  · simp only [Fin.cases_succ]
    split_ifs with h
    · exact CPoly.CMvPolynomial.fromCMvPolynomial_C _
    · exact CPoly.CMvPolynomial.fromCMvPolynomial_X _

/-- `cNextWeight` denotes the weight polynomial of `nextStatement`. -/
theorem fromCMvPolynomial_cNextWeight {m t : ℕ} (w : CMvPolynomial (m + 1) F) (γ : F)
    (zs : Fin (t + 1) → Fin m → F) :
    fromCMvPolynomial (cNextWeight w γ zs) =
      fromCMvPolynomial w + MvPolynomial.X 0 * ∑ i : Fin (t + 1),
        MvPolynomial.C γ ^ (i.val + 1) *
          MvPolynomial.rename Fin.succ (MvPolynomial.eqPolynomial (zs i)) := by
  unfold cNextWeight
  rw [CPoly.map_add, CPoly.map_mul, CPoly.CMvPolynomial.fromCMvPolynomial_X,
    CPoly.CMvPolynomial.fromCMvPolynomial_sum]
  congr 2
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [CPoly.map_mul, CPoly.CMvPolynomial.fromCMvPolynomial_C, CPoly.fromCMvPolynomial_rename,
    CPoly.CMvPolynomial.fromCMvPolynomial_eqPolynomial, MvPolynomial.C_pow]

/-- `cFixPrefixPoly` denotes `MvPolynomial.fixFirstVariablesOfMQP`. -/
theorem fromCMvPolynomial_cFixPrefixPoly {m : ℕ} (k : Fin (m + 1)) (f : CMvPolynomial m F)
    (α : Fin k → F) :
    fromCMvPolynomial (cFixPrefixPoly k f α) =
      MvPolynomial.fixFirstVariablesOfMQP m k (fromCMvPolynomial f) α := by
  unfold cFixPrefixPoly
  rw [CPoly.CMvPolynomial.fromCMvPolynomial_bind₁, MvPolynomial.fixFirstVariablesOfMQP_eq_aeval,
    MvPolynomial.aeval_def, MvPolynomial.algebraMap_eq]
  refine congrArg (fun g => MvPolynomial.eval₂ MvPolynomial.C g (fromCMvPolynomial f))
    (funext fun j => ?_)
  unfold MvPolynomial.fixFirstVariablesSubst
  split_ifs with h
  · exact CPoly.CMvPolynomial.fromCMvPolynomial_C _
  · exact CPoly.CMvPolynomial.fromCMvPolynomial_X _

omit [DecidableEq F] in
/-- `cWeightSum` is the sum of `ReedSolomon.weightConstraint` on the denotations. -/
theorem cWeightSum_eq {m : ℕ} (f : CMvPolynomial m F) (w : CMvPolynomial (m + 1) F) :
    cWeightSum f w = ∑ b : Fin m → Fin 2,
      (fromCMvPolynomial w).eval (ReedSolomon.toWeightAssignment (fromCMvPolynomial f) b) := by
  unfold cWeightSum
  refine Finset.sum_congr rfl fun b _ => ?_
  simp only [CPoly.eval_equiv]
  rfl

omit [DecidableEq F] in
/-- Evaluation at `pow(z, m)` is the evaluation of the univariate image under `powAlgHom`. -/
theorem eval_powPoint_eq {m : ℕ} (f : CMvPolynomial m F) (z : F) :
    f.eval (powPoint m z) = (LinearMvExtension.powAlgHom (fromCMvPolynomial f)).eval z := by
  rw [LinearMvExtension.eval_powAlgHom, CPoly.eval_equiv]
  rfl

/-- Fixing a prefix of the variables `X` keeps the degree bounds of a weight polynomial. -/
theorem cFoldWeight_degreeOf_le {n k : ℕ} {w : CMvPolynomial (n + 1) F}
    (hw : w.degreeOf 0 ≤ degZ ∧ ∀ i : Fin n, w.degreeOf i.succ ≤ degX) (α : Fin k → F) :
    (cFoldWeight w α).degreeOf 0 ≤ degZ ∧
      ∀ i : Fin (n - k), (cFoldWeight w α).degreeOf i.succ ≤ degX := by
  simp only [degreeOf_eq, fromCMvPolynomial_cFoldWeight] at hw ⊢
  exact Utils.foldWeight_degreeOf_le hw α

/-- The weight polynomial after a code switch keeps the degree bounds. -/
theorem cNextWeight_degreeOf_le [NeZero degZ] [NeZero degX] {m t : ℕ}
    {w : CMvPolynomial (m + 1) F}
    (hw : w.degreeOf 0 ≤ degZ ∧ ∀ i : Fin m, w.degreeOf i.succ ≤ degX) (γ : F)
    (zs : Fin (t + 1) → Fin m → F) :
    (cNextWeight w γ zs).degreeOf 0 ≤ degZ ∧
      ∀ i : Fin m, (cNextWeight w γ zs).degreeOf i.succ ≤ degX := by
  simp only [degreeOf_eq, fromCMvPolynomial_cNextWeight] at hw ⊢
  exact Utils.whirWeightPolynomial_mem_restrictDegree hw zs γ

/-- `ŵ(f̂(X), X)` has individual degree at most `degZ + degX` when `f̂` is multilinear. -/
theorem cCompose_degreeOf_le {m : ℕ} {f : CMvPolynomial m F} {w : CMvPolynomial (m + 1) F}
    (hf : ∀ j, f.degreeOf j ≤ 1)
    (hw : w.degreeOf 0 ≤ degZ ∧ ∀ i : Fin m, w.degreeOf i.succ ≤ degX) :
    ∀ j, (cCompose f w).degreeOf j ≤ degZ + degX := by
  simp only [degreeOf_eq, fromCMvPolynomial_cCompose] at hf hw ⊢
  exact (MvPolynomial.mem_restrictDegree_iff_degreeOf_le _ _).mp
    (Utils.composePolynomials_degree
      ⟨_, (MvPolynomial.mem_restrictDegree_iff_degreeOf_le _ _).mpr hf⟩ ⟨_, hw⟩)

/-- Fixing a prefix of the variables of a multilinear polynomial keeps it multilinear. -/
theorem cFixPrefixPoly_degreeOf_le {m : ℕ} (k : Fin (m + 1)) {f : CMvPolynomial m F}
    (hf : ∀ j, f.degreeOf j ≤ 1) (α : Fin k → F) :
    ∀ j, (cFixPrefixPoly k f α).degreeOf j ≤ 1 := by
  simp only [degreeOf_eq, fromCMvPolynomial_cFixPrefixPoly] at hf ⊢
  exact (MvPolynomial.mem_restrictDegree_iff_degreeOf_le _ _).mp
    (MvPolynomial.fixFirstVariablesOfMQP_degreeLE m k
      ((MvPolynomial.mem_restrictDegree_iff_degreeOf_le _ _).mpr hf))

/-! ### Carriers and their denotations -/

/-- A weight polynomial `ŵ(Z, X)` as a computable polynomial with its degree bounds. -/
abbrev CWeightPolynomial (F : Type) [Field F] (m degZ degX : ℕ) : Type :=
  {w : CMvPolynomial (m + 1) F // w.degreeOf 0 ≤ degZ ∧ ∀ i : Fin m, w.degreeOf i.succ ≤ degX}

/-- A WHIR statement on a computable weight polynomial: the claim `∑_b ŵ(f̂(b), b) = target`. -/
structure CStatement (F : Type) [Field F] (m degZ degX : ℕ) where
  /-- The claimed value `σ` of the weighted sum. -/
  target : F
  /-- The weight polynomial `ŵ(Z, X)`. -/
  weightPolynomial : CWeightPolynomial F m degZ degX

/-- A computable multilinear polynomial: the witness `f̂` and the final message. -/
abbrev CMultilinear (F : Type) [Field F] (m : ℕ) : Type :=
  {p : CMvPolynomial m F // ∀ j, p.degreeOf j ≤ 1}

variable (F) in
/-- A computable WHIR statement after `k` sumcheck rounds, with their challenges. -/
abbrev CSumcheckStatement (numVars degZ degX k : ℕ) : Type :=
  CStatement F numVars degZ degX × (Fin k → F)

/-- The Mathlib weight polynomial that a computable weight polynomial denotes. -/
def CWeightPolynomial.toSpec {m : ℕ} (w : CWeightPolynomial F m degZ degX) :
    WeightPolynomial F m degZ degX :=
  ⟨fromCMvPolynomial w.val, by simpa only [degreeOf_eq] using w.property⟩

/-- The WHIR statement that a computable statement denotes. -/
def CStatement.toSpec {m : ℕ} (s : CStatement F m degZ degX) : Statement F m degZ degX :=
  ⟨s.target, s.weightPolynomial.toSpec⟩

/-- The Mathlib multilinear polynomial that a computable multilinear polynomial denotes. -/
def CMultilinear.toSpec {m : ℕ} (p : CMultilinear F m) : F⦃≤ 1⦄[X Fin m] :=
  Sumcheck.Impl.Computable.toRestrictDegree p.val p.property

/-- The final checks on carriers: `f̂(pow(zₗ)) = valsₗ` and `∑_b ŵ(f̂(b), b) = σ`. -/
def cFinalCheck {t m : ℕ} (domain : Domain.SmoothCosetFftDomain logOrder F)
    (w : CWeightPolynomial F m degZ degX) (target : F) (f : CMultilinear F m)
    (rs : Fin t → Fin (2 ^ logOrder)) (vals : Fin t → F) : Prop :=
  (∀ ℓ, f.val.eval (powPoint m (domain (rs ℓ))) = vals ℓ) ∧
    cWeightSum f.val w.val = target

omit [DecidableEq F] in
/-- `cFinalCheck` holds exactly when `finalCheck` holds on the denotations. -/
theorem cFinalCheck_iff {t m : ℕ} (domain : Domain.SmoothCosetFftDomain logOrder F)
    (w : CWeightPolynomial F m degZ degX) (target : F) (f : CMultilinear F m)
    (rs : Fin t → Fin (2 ^ logOrder)) (vals : Fin t → F) :
    cFinalCheck domain w target f rs vals ↔
      finalCheck domain w.toSpec target f.toSpec rs vals := by
  unfold cFinalCheck finalCheck ReedSolomon.weightConstraint
  simp only [eval_powPoint_eq, cWeightSum_eq]
  rfl

omit [DecidableEq F] in
/-- The evaluations of `f̂` at the powers of the domain points are the encoding of `f̂`. -/
theorem cEncode_eq {m : ℕ} (domain : Domain.SmoothCosetFftDomain logOrder F)
    (f : CMultilinear F m) :
    (fun i => f.val.eval (powPoint m (domain i))) = encode domain f.toSpec := by
  funext i
  rw [eval_powPoint_eq]
  rfl

/-! ### Packaged operations on the carriers and their bridges -/

/-- A computable sumcheck round polynomial of degree at most `d`. -/
abbrev CRoundMessage (F : Type) [Field F] (d : ℕ) : Type :=
  Sumcheck.Impl.Representation.Message F d

/-- The WHIR witness that a computable multilinear polynomial denotes. -/
def CMultilinear.toWitness {m : ℕ} (p : CMultilinear F m) : Witness F m :=
  ⟨p.toSpec⟩

/-- `ŵ(Z, α, X)` with its degree bounds. -/
def CWeightPolynomial.fold {k : ℕ} (w : CWeightPolynomial F numVars degZ degX)
    (α : Fin k → F) : CWeightPolynomial F (numVars - k) degZ degX :=
  ⟨cFoldWeight w.val α, cFoldWeight_degreeOf_le w.property α⟩

/-- `CWeightPolynomial.fold` denotes `WeightPolynomial.fold`. -/
theorem CWeightPolynomial.toSpec_fold {k : ℕ} (w : CWeightPolynomial F numVars degZ degX)
    (α : Fin k → F) : (w.fold α).toSpec = w.toSpec.fold α :=
  Subtype.ext (fromCMvPolynomial_cFoldWeight w.val α)

/-- `f̂(α, X)` as a multilinear polynomial in the remaining variables. -/
def CMultilinear.fixPrefix {m : ℕ} (k : Fin (m + 1)) (f : CMultilinear F m) (α : Fin k → F) :
    CMultilinear F (m - k) :=
  ⟨cFixPrefixPoly k f.val α, cFixPrefixPoly_degreeOf_le k f.property α⟩

/-- `CMultilinear.fixPrefix` denotes `MvPolynomial.fixPrefix`. -/
theorem CMultilinear.toSpec_fixPrefix {m : ℕ} (k : Fin (m + 1)) (f : CMultilinear F m)
    (α : Fin k → F) : (f.fixPrefix k α).toSpec = MvPolynomial.fixPrefix _ k f.toSpec α :=
  Subtype.ext (fromCMvPolynomial_cFixPrefixPoly k f.val α)

/-- `ŵ(f̂(X), X)` with its degree bound: the polynomial that the sumcheck sums. -/
def CMultilinear.compose {m : ℕ} (f : CMultilinear F m) (w : CWeightPolynomial F m degZ degX) :
    {p : CMvPolynomial m F // ∀ j, p.degreeOf j ≤ degZ + degX} :=
  ⟨cCompose f.val w.val, cCompose_degreeOf_le f.property w.property⟩

/-- `CMultilinear.compose` denotes `Witness.composePolynomials`. -/
theorem CMultilinear.toRestrictDegree_compose {m : ℕ} (f : CMultilinear F m)
    (w : CWeightPolynomial F m degZ degX) :
    Sumcheck.Impl.Computable.toRestrictDegree (f.compose w).val (f.compose w).property =
      Witness.composePolynomials f.toSpec w.toSpec :=
  Subtype.ext (fromCMvPolynomial_cCompose f.val w.val)

/-- The honest message of sumcheck round `j`: the round polynomial of `ŵ(f̂(X), X)` after the
challenges `α`, summed over the Boolean suffix. -/
def roundMessageC {k : Fin (numVars + 1)} (j : Fin k) (α : Fin j → F)
    (f : CMultilinear F numVars) (w : CWeightPolynomial F numVars degZ degX) :
    CRoundMessage F (degZ + degX) :=
  Sumcheck.Impl.Computable.indexedMessage (n := numVars) (⇑(booleanDomain F))
    (j.castLE (by omega)) α (f.compose w).val (f.compose w).property

/-- `roundMessageC` denotes the projected round polynomial of the specification. -/
theorem toMessage_roundMessageC {k : Fin (numVars + 1)} (j : Fin k) (α : Fin j → F)
    (f : CMultilinear F numVars) (w : CWeightPolynomial F numVars degZ degX) :
    Sumcheck.Impl.Representation.toMessage F (degZ + degX) (roundMessageC j α f w) =
      Sumcheck.Spec.SingleRound.projectedRoundPolynomial F numVars (degZ + degX)
        (booleanDomain F) (j.castLE (by omega)) α
        (Witness.composePolynomials f.toSpec w.toSpec) := by
  unfold roundMessageC
  rw [Sumcheck.Impl.Computable.toMessage_indexedMessage, CMultilinear.toRestrictDegree_compose]

/-- `f̂(pow(z, m))`: the value at `z` of the univariate polynomial that `f̂` encodes. -/
def CMultilinear.evalPow {m : ℕ} (f : CMultilinear F m) (z : F) : F :=
  f.val.eval (powPoint m z)

omit [DecidableEq F] in
/-- `CMultilinear.evalPow` is the evaluation of the image of `f̂` under `powAlgHom`. -/
theorem CMultilinear.evalPow_eq {m : ℕ} (f : CMultilinear F m) (z : F) :
    f.evalPow z = (LinearMvExtension.powAlgHom f.toSpec.val).eval z :=
  eval_powPoint_eq f.val z

/-- The encoding of `f̂` on `L`, computed point by point. -/
def CMultilinear.encode {m : ℕ} (domain : Domain.SmoothCosetFftDomain logOrder F)
    (f : CMultilinear F m) : Fin (2 ^ logOrder) → F :=
  fun i => f.evalPow (domain i)

omit [DecidableEq F] in
/-- `CMultilinear.encode` is the Reed–Solomon encoding of the denotation. -/
theorem CMultilinear.encode_eq {m : ℕ} (domain : Domain.SmoothCosetFftDomain logOrder F)
    (f : CMultilinear F m) : f.encode domain = Whir.Spec.encode domain f.toSpec :=
  cEncode_eq domain f

/-- The statement after a code switch, on carriers: `ŵ + Z · ∑ⱼ γ^(j+1) · eq(zⱼ, X)` with target
`σ + γ · y₀ + ∑ⱼ γ^(j+2) · valsⱼ`. -/
def cNextStatement [NeZero degZ] [NeZero degX]
    (domain : Domain.SmoothCosetFftDomain logOrder F) {t m : ℕ}
    (weight : CWeightPolynomial F m degZ degX) (target z0 y0 : F)
    (shiftPoints : Fin t → Fin (2 ^ logOrder)) (γ : F) (vals : Fin t → F) :
    CStatement F m degZ degX where
  target := target + γ * y0 + ∑ j : Fin t, γ ^ (j.val + 2) * vals j
  weightPolynomial :=
    ⟨cNextWeight weight.val γ
        (fun i => powPoint m ((Fin.cases z0 (domain ∘ shiftPoints) : Fin (t + 1) → F) i)),
      cNextWeight_degreeOf_le weight.property γ _⟩

/-- `cNextStatement` denotes `nextStatement`. -/
theorem toSpec_cNextStatement [NeZero degZ] [NeZero degX]
    (domain : Domain.SmoothCosetFftDomain logOrder F) {t m : ℕ}
    (weight : CWeightPolynomial F m degZ degX) (target z0 y0 : F)
    (shiftPoints : Fin t → Fin (2 ^ logOrder)) (γ : F) (vals : Fin t → F) :
    (cNextStatement domain weight target z0 y0 shiftPoints γ vals).toSpec =
      nextStatement domain weight.toSpec target z0 y0 shiftPoints γ vals := by
  unfold cNextStatement nextStatement CStatement.toSpec
  exact congrArg (Statement.mk _) (Subtype.ext (fromCMvPolynomial_cNextWeight _ _ _))

/-- The final checks on carriers are decidable by evaluation. -/
instance {t m : ℕ} (domain : Domain.SmoothCosetFftDomain logOrder F)
    (w : CWeightPolynomial F m degZ degX) (target : F) (f : CMultilinear F m)
    (rs : Fin t → Fin (2 ^ logOrder)) (vals : Fin t → F) :
    Decidable (cFinalCheck domain w target f rs vals) := by
  unfold cFinalCheck
  infer_instance

/-- A computable weight polynomial from a bare polynomial, when the degree bounds hold. -/
def CWeightPolynomial.mk? {m : ℕ} (w : CMvPolynomial (m + 1) F) :
    Option (CWeightPolynomial F m degZ degX) :=
  if h : w.degreeOf 0 ≤ degZ ∧ ∀ i : Fin m, w.degreeOf i.succ ≤ degX then some ⟨w, h⟩ else none

/-- A computable multilinear polynomial from a bare polynomial, when it is multilinear. -/
def CMultilinear.mk? {m : ℕ} (p : CMvPolynomial m F) : Option (CMultilinear F m) :=
  if h : ∀ j, p.degreeOf j ≤ 1 then some ⟨p, h⟩ else none

omit [DecidableEq F] in
/-- Every weight polynomial is the denotation of a computable weight polynomial. -/
theorem CWeightPolynomial.toSpec_surjective {m : ℕ} :
    Function.Surjective (CWeightPolynomial.toSpec (F := F) (m := m) (degZ := degZ)
      (degX := degX)) := fun w ↦
  ⟨⟨toCMvPolynomial w.val, by
      simpa only [degreeOf_eq, fromCMvPolynomial_toCMvPolynomial] using w.property⟩,
    Subtype.ext fromCMvPolynomial_toCMvPolynomial⟩

omit [DecidableEq F] in
/-- Every WHIR statement is the denotation of a computable statement. -/
theorem CStatement.toSpec_surjective {m : ℕ} :
    Function.Surjective (CStatement.toSpec (F := F) (m := m) (degZ := degZ) (degX := degX)) :=
  fun s ↦ by
    obtain ⟨w, hw⟩ := CWeightPolynomial.toSpec_surjective s.weightPolynomial
    exact ⟨⟨s.target, w⟩, by simp [CStatement.toSpec, hw]⟩

omit [DecidableEq F] in
/-- Every multilinear polynomial is the denotation of a computable multilinear polynomial. -/
theorem CMultilinear.toSpec_surjective {m : ℕ} :
    Function.Surjective (CMultilinear.toSpec (F := F) (m := m)) := fun p ↦
  ⟨⟨toCMvPolynomial p.val, by
      simpa only [degreeOf_eq, fromCMvPolynomial_toCMvPolynomial] using
        (MvPolynomial.mem_restrictDegree_iff_degreeOf_le _ _).mp p.property⟩,
    Subtype.ext fromCMvPolynomial_toCMvPolynomial⟩

end Spec

end Whir

end
