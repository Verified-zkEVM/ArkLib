/-
Copyright (c) 2024-2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tobias Rothmann, Pablo Martín Vinuelas, Quang Dao
-/
module

public import ArkLib.Commitments.Functional.Hachi.RingSwitch.ComputableWitness
public import ArkLib.Commitments.Functional.Hachi.RingSwitch.RlinRelations
public import ArkLib.Commitments.Functional.Hachi.Script
public import ArkLib.ProofSystem.RingSwitching.Lift.Protocol

/-!
# Hachi's lift as a native script

Hachi [NOZ26, §4.3, Figure 4] switches its `R^lin` claim over `R_q` to a claim over an extension
field `F` by the quotient-evaluation lift of [HMZ25]. This file instantiates the generic native
`RingSwitching.Lift.lift` script at the cyclotomic presentation of `R_q`, with the computable honest
lifted witness `honestLiftWitnessC`, and proves that it is perfectly complete.

## Main definitions

* `cyclotomicLift`: the generic `Lift.lift` script at Hachi's commitment and honest witness.

## Main statements

* `cyclotomicLift_perfectlyComplete_of_zShort`: perfect completeness into `relLift` from any input
  relation whose members solve the linear system, satisfy the side condition and are short.
* `cyclotomicLift_perfectlyComplete`: perfect completeness from the honest seam `relRlinImage`,
  with only the digit-radius bound `⌊bDig/2⌋ ≤ γ`.

## Implementation notes

* The honest lifted witness `honestLiftWitnessC` is computable and equals the generic
  `Lift.honestWitness` at the cyclotomic presentation (`honestLiftWitnessC_eq_honestWitness`).
  The script therefore runs, and completeness follows from the generic
  `Lift.lift_perfectlyComplete_of_honestWitness`.
* The quotient half of `liftShort` holds for every quotient, since the commitment carries the
  quotient's digits (`rhoDigitsShort_of_half_le`). A digit base `bDig ≤ 1` gives no digits, and
  the condition holds vacuously.

## References

* [Huang, M.-Y. M., Mao, X., and Zhang, J., *Sublinear Proofs over Polynomial Rings*][HMZ25]
* [Nguyen, N. K., O'Rourke, G., and Zhang, J., *Hachi: Efficient Lattice-Based Multilinear
    Polynomial Commitments over Extension Fields*][NOZ26]
-/

@[expose] public section

namespace ArkLib.Lattices.Ajtai.InnerOuter

open CompPoly ArkLib.Lattices.CyclotomicModulus
open WeakBinding
open OracleComp Interactive RingSwitching

variable {q : ℕ} [NeZero q] [Fact (Nat.Prime q)] [BEq (ZMod q)] [LawfulBEq (ZMod q)]
  (Φ : CyclotomicModulus (ZMod q)) [IsCyclotomic Φ]

section Lift

variable {n μ : ℕ} {F : Type} (bound bDig : ℕ)

/-- **Hachi's lift as a native script.** The prover commits to the computable
honest lifted witness `honestLiftWitnessC`, the verifier draws `α ∈ F`, and the output statement is
`(s, t, α)`. It is the generic `Lift.lift` at Hachi's commitment `K`. -/
def cyclotomicLift (K : LiftCom (LiftedWitness Φ μ n) (liftShort Φ bound bDig))
    (hd : 0 < Φ.φ.natDegree) :
    Choreo.PlainScript (RlinStatement Φ n μ) (LiftStatement Φ K.TCom F n μ)
      (Lift.liftSpec K.TCom F) (ArkLib.Lattices.PolyVec (Rq Φ) μ) (LiftedWitness Φ μ n) :=
  Lift.lift K (honestLiftWitnessC Φ hd)

variable [Field F]

omit [NeZero q] in
/-- **Perfect completeness of Hachi's lift from a short input.** Let every member `(s, z)` of
`relIn` solve the linear system `M z = y`, satisfy `bound ≤ s.bound` and have `‖z‖∞ ≤ bound`.
Under the digit-radius bound `⌊bDig/2⌋ ≤ bound`, every honest run of `cyclotomicLift` accepts,
and its output lies in `relLift`. -/
theorem cyclotomicLift_perfectlyComplete_of_zShort (hdig : bDig / 2 ≤ bound)
    (K : LiftCom (LiftedWitness Φ μ n) (liftShort Φ bound bDig)) (φF : ZMod q →+* F)
    (hd : 0 < Φ.φ.natDegree)
    (relIn : Set (RlinStatement Φ n μ × ArkLib.Lattices.PolyVec (Rq Φ) μ))
    (hrow : ∀ s z, (s, z) ∈ relIn → s.M *ᵥ z = s.yvec)
    (hside : ∀ s z, (s, z) ∈ relIn → bound ≤ s.bound)
    (hzShort : ∀ s z, (s, z) ∈ relIn → vecLInftyNorm Φ z ≤ bound) :
    Choreo.PerfectlyComplete (cyclotomicLift (F := F) Φ bound bDig K hd) (plainRel relIn)
      (plainRel (relLift Φ bound bDig K φF)) := by
  have := isPresentation_cyclotomic Φ hd
  have hDigits : ∀ ρ : Fin n → CPolynomial (ZMod q), RhoDigitsShort Φ bound bDig ρ := by
    intro ρ
    by_cases hb : 1 < bDig
    · exact rhoDigitsShort_of_half_le Φ hb hdig ρ
    · intro i u
      have hu := u.isLt
      simp only [rhoDigitCount, Nat.clog_of_left_le_one (by omega : bDig ≤ 1)] at hu
      omega
  exact Lift.lift_perfectlyComplete_of_honestWitness K (cyclotomicPresentation Φ) φF
    (fun s : RlinStatement Φ n μ => s.M) (fun s : RlinStatement Φ n μ => s.yvec)
    (fun s : RlinStatement Φ n μ => bound ≤ s.bound)
    (cyclotomicPresentation_modulus_natDegree Φ) (honestLiftWitnessC Φ hd)
    (honestLiftWitnessC_eq_honestWitness Φ hd) relIn hrow hside
    (fun s z hIn => ⟨hzShort s z hIn, hDigits _⟩)

end Lift

section HonestSeam

variable {innerRows messageDigits outerRows innerDigits dRows zDigits m r : Nat}
variable {F : Type} [Field F]

omit [NeZero q] in
/-- **Perfect completeness of Hachi's lift on the honest seam.** From `relRlinImage`, every honest
run of `cyclotomicLift` at the bound `γ` accepts and lands in `relLift`, under the digit-radius
bound `⌊bDig/2⌋ ≤ γ` alone. The three premises of
`cyclotomicLift_perfectlyComplete_of_zShort` are read off the seam
(`matVecMul_eq_of_mem_relRlinImage`, `bound_eq_of_mem_relRlinImage`,
`vecLInftyNorm_le_of_mem_relRlinImage`). -/
theorem cyclotomicLift_perfectlyComplete {γ bDig : ℕ} (hdig : bDig / 2 ≤ γ)
    (K : LiftCom
      (LiftedWitness Φ (rlinCols innerRows messageDigits innerDigits zDigits m r)
        (rlinRows innerRows outerRows dRows))
      (liftShort Φ γ bDig))
    (φF : ZMod q →+* F) (hd : 0 < Φ.φ.natDegree)
    (pp : Hachi.PublicParamsD Φ innerRows (2 ^ m) messageDigits outerRows (2 ^ r) innerDigits
      dRows) (base : ZMod q) (ω : ℕ) :
    Choreo.PerfectlyComplete (cyclotomicLift (F := F) Φ γ bDig K hd)
      (plainRel (relRlinImage (zDigits := zDigits) Φ pp base ω γ))
      (plainRel (relLift Φ γ bDig K φF)) := by
  have h1 : ∀ s z, (s, z) ∈ relRlinImage (zDigits := zDigits) Φ pp base ω γ →
      s.M *ᵥ z = s.yvec :=
    fun s z h => matVecMul_eq_of_mem_relRlinImage (zDigits := zDigits) Φ pp base ω γ s z h
  have h2 : ∀ s z, (s, z) ∈ relRlinImage (zDigits := zDigits) Φ pp base ω γ → γ ≤ s.bound :=
    fun s z h =>
      le_of_eq (bound_eq_of_mem_relRlinImage (zDigits := zDigits) Φ pp base ω γ s z h).symm
  have h3 : ∀ s z, (s, z) ∈ relRlinImage (zDigits := zDigits) Φ pp base ω γ →
      vecLInftyNorm Φ z ≤ γ :=
    fun s z h => vecLInftyNorm_le_of_mem_relRlinImage (zDigits := zDigits) Φ pp base ω γ s z h
  exact cyclotomicLift_perfectlyComplete_of_zShort Φ γ bDig hdig K φF hd _ h1 h2 h3

end HonestSeam

end ArkLib.Lattices.Ajtai.InnerOuter
