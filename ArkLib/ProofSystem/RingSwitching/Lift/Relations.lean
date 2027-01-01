/-
Copyright (c) 2024-2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tobias Rothmann, Quang Dao
-/
module

public import ArkLib.ProofSystem.RingSwitching.Lift.Presentation
public import ArkLib.Security.CoordinateWise.BindingCommitment

/-!
# `Lift`: witnesses, relations and the honest lifted witness

This file holds the parts of the `Lift` switch that do not depend on a protocol layer. The switch
moves a linear claim `M z = y` over the quotient ring `S = R[X]/(φ)` into a field `F`: the prover
commits to the **lifted witness** `(z, ρ)`, with one quotient polynomial per row, and the output
relation checks every lifted row identity at the verifier's challenge `α ∈ F`.

The legacy protocol object, its coordinate-wise special-soundness certificate and its
completeness theorems are in `Lift/Reduction.lean`, which imports this file.

## Main definitions

* `LiftedWitness`: the witness `z` together with the per-row quotients `ρ`.
* `relLin`: the input relation, the linear system `M z = y` plus admissibility of `z`.
* `Presentation.RowPassesAt`, `checkAt`: the lifted row identity at a challenge point.
* `relOut`: the anchored output relation, from the committed-scalar relation
  `CommittedScalar.rel`.
* `honestWitness`: the honest lifted witness, with quotients obtained by division.

## Main statements

* `checkAt_iff`: `checkAt` unfolds to its row conditions and the side condition.
* `checkAt_honestWitness`: at a valid statement, the honest lifted witness passes the check at
  every challenge.
* `recover`: a short opening passing the check at `2d` pairwise-distinct challenges satisfies
  `relLin` ([NOZ26] Lemma 9).

## Implementation notes

`honestWitness` is `noncomputable`, as it was in `Lift/Reduction.lean`: its quotients are Mathlib
polynomials obtained by division.

## References

* [Huang, M.-Y. M., Mao, X., and Zhang, J., *Sublinear Proofs over Polynomial Rings*][HMZ25]
* [Nguyen, N. K., O'Rourke, G., and Zhang, J., *Hachi: Efficient Lattice-Based Multilinear
    Polynomial Commitments over Extension Fields*][NOZ26]
-/

@[expose] public section

namespace RingSwitching.Lift

open CoordinateWise
open ArkLib.Lattices CompPoly

/-- The lifted witness of `Lift`: the `S`-witness `z` of the linear
relation and one **computable** quotient polynomial per row, degree-bounded by the presentation
degree (`d − 1`; honest quotients satisfy the tighter `d − 2`). The degree `d` is a plain
parameter so that instances can state it against their own degree expression.

`ρ` carries `CPolynomial` data and the bound speaks about its `toPoly` semantics, uniformly
with the `IsPresentation` laws — which is what makes concrete lifted witnesses constructible at
all (no Mathlib `Polynomial` value compiles). -/
structure LiftedWitness (R : Type) [Semiring R] (S : Type) (d μ n : ℕ) where
  /-- The witness `z ∈ S^μ` of the linear relation. -/
  z : Fin μ → S
  /-- Per-row quotient polynomials, computable. -/
  ρ : Fin n → CPolynomial R
  /-- Degree bound on the quotients (semantic form). -/
  hρ : ∀ i, (ρ i).toPoly.natDegree ≤ d - 1

/-- The all-zero lifted witness. -/
instance {R : Type} [Semiring R] {S : Type} [Zero S] {d μ n : ℕ} :
    Nonempty (LiftedWitness R S d μ n) :=
  ⟨⟨fun _ => 0, fun _ => 0, fun _ => by
    rw [CPolynomial.toPoly_zero, Polynomial.natDegree_zero]; exact Nat.zero_le _⟩⟩

variable {R S : Type} [CommRing R] [CommRing S]
variable {n μ d : ℕ} {F : Type} {Stmt : Type}

/-- The input relation of the switch: the linear relation `M z = y` read off the statement,
together with the instance's admissibility predicate on witnesses. -/
def relLin (getM : Stmt → PolyMatrix S n μ) (getY : Stmt → PolyVec S n)
    (zOk : Stmt → PolyVec S μ → Prop) : Set (Stmt × PolyVec S μ) :=
  { ⟨stmtIn, witIn⟩ | getM stmtIn *ᵥ witIn = getY stmtIn ∧ zOk stmtIn witIn }

/-- The lifted equation for row `i` holds at `a` with quotient `ρ`. -/
def Presentation.RowPassesAt {R S F : Type*} [CommRing R] [CommRing S] [CommSemiring F]
    (P : Presentation R S) (φ : R →+* F) (a : F) (M : PolyMatrix S n μ)
    (z : PolyVec S μ) (y : PolyVec S n) (i : Fin n) (ρ : Polynomial R) : Prop :=
  evalAt φ a (P.rowSum M z i) =
    evalAt φ a (P.rep (y i)).toPoly + evalAt φ a P.modulus.toPoly * evalAt φ a ρ

section CheckAt

variable [CommSemiring F]

/-- The challenge-local predicate of the switch: every lifted row identity holds at the
challenge point `a`, plus the instance's statement-side condition (Hachi: compatibility of
the global norm parameter with the public bound). -/
def checkAt (P : Presentation R S) (φF : R →+* F)
    (getM : Stmt → PolyMatrix S n μ) (getY : Stmt → PolyVec S n)
    (sideCond : Stmt → Prop)
    (s : Stmt) (a : F) (w : LiftedWitness R S d μ n) : Prop :=
  (∀ i, evalAt φF a (P.rowSum (getM s) w.z i) =
      evalAt φF a ((P.rep (getY s i)).toPoly) +
        evalAt φF a (P.modulus.toPoly) * evalAt φF a ((w.ρ i).toPoly)) ∧
    sideCond s

/-- The local check requires each row to pass and the statement to meet its side condition.
`checkAt` keeps the row equation explicit so callers can rewrite its evaluations directly. -/
theorem checkAt_iff {P : Presentation R S} {φF : R →+* F}
    {getM : Stmt → PolyMatrix S n μ} {getY : Stmt → PolyVec S n}
    {sideCond : Stmt → Prop} {s : Stmt} {a : F} {w : LiftedWitness R S d μ n} :
    checkAt P φF getM getY sideCond s a w ↔
      (∀ i, P.RowPassesAt φF a (getM s) w.z (getY s) i (w.ρ i).toPoly) ∧ sideCond s :=
  Iff.rfl

end CheckAt

variable [Field F]
variable (P : Presentation R S) (φF : R →+* F)
variable (getM : Stmt → PolyMatrix S n μ) (getY : Stmt → PolyVec S n)
variable (zOk : Stmt → PolyVec S μ → Prop) (sideCond : Stmt → Prop)
variable {wShort : LiftedWitness R S d μ n → Prop}
variable (K : BindingCommitment (LiftedWitness R S d μ n) wShort)

/-- The anchored output relation of the switch, from the committed-scalar shell:
commitment consistency, `checkAt`, and admissibility of the opening. -/
def relOut : Set (CommittedScalar.Statement Stmt K.TCom F × LiftedWitness R S d μ n) :=
  CommittedScalar.rel K (checkAt P φF getM getY sideCond)

/-! ### The honest lifted witness and recovery -/

/-- **The honest lifted witness** of a quotient-evaluation switch: the `R^lin` witness `z` together
with the per-row honest quotients `ρᵢ := (rowSumᵢ − rep yᵢ) /ₘ φ` (`Presentation.quotient`).

This is the honest prover's `computeW`, and it is total: the degree field is discharged by the
*unconditional* `Presentation.natDegree_quotient_le`, so no validity of the input statement is
needed to build the witness — validity is what makes it satisfy `checkAt`
(`checkAt_honestWitness`). `noncomputable` as stated: the quotients are Mathlib polynomials
obtained by division (`Presentation.quotient`), repackaged as canonical coefficient arrays by
`Polynomial.toImpl`; an executable prover restates the division over `CPolynomial` (e.g. Hachi's
`honestLiftWitnessC`) and transfers by an agreement lemma. -/
noncomputable def honestWitness [IsPresentation P] (hd : P.modulus.toPoly.natDegree = d)
    (s : Stmt) (z : PolyVec S μ) : LiftedWitness R S d μ n where
  z := z
  ρ := fun i => ⟨(P.quotient (getM s) z (getY s) i).toImpl,
    CPolynomial.Raw.isCanonical_toImpl _⟩
  hρ := fun i => by
    rw [CPolynomial.toPoly_mk_toImpl]
    have h := P.natDegree_quotient_le (getM s) z (getY s) i
    omega

/-- **The honest opening passes the local check at every challenge.** At a valid statement
(`getM s *ᵥ z = getY s`) the honest quotients turn each row into an exact `R[X]` identity
(`Presentation.rowSum_eq_of_mulVec_eq`), and `evalAt φF a` is a ring homomorphism, so the identity
survives evaluation at *any* point `a`.

Quantifying over all `a` is what makes the completeness error of a quotient-evaluation switch
exactly `0`: the honest prover has nothing to fear from the challenge. The `sideCond` conjunct is
statement-level and is passed straight through. -/
theorem checkAt_honestWitness [IsPresentation P] (hd : P.modulus.toPoly.natDegree = d)
    (s : Stmt) (z : PolyVec S μ) (hz : getM s *ᵥ z = getY s) (hside : sideCond s) (a : F) :
    checkAt P φF getM getY sideCond s a (honestWitness P getM getY hd s z) := by
  refine ⟨fun i => ?_, hside⟩
  rw [show (honestWitness P getM getY hd s z).z = z from rfl,
    show ((honestWitness P getM getY hd s z).ρ i).toPoly
      = P.quotient (getM s) z (getY s) i from CPolynomial.toPoly_mk_toImpl _,
    P.rowSum_eq_of_mulVec_eq (congrFun hz i), map_add, map_mul]

/-- **The generic recovery theorem** (the [NOZ26] Lemma 9 obligation, discharged once): a
short opening passing the local check at `2d` pairwise-distinct challenges recovers the
input relation. The linear part is the presentation's interpolation engine per row; the
admissibility part is the instance's `short_zOk` implication. -/
theorem recover [IsPresentation P] (hφF : Function.Injective φF)
    (hd : P.modulus.toPoly.natDegree = d)
    (short_zOk : ∀ (s : Stmt) (w : LiftedWitness R S d μ n),
      wShort w → sideCond s → zOk s w.z)
    (s : Stmt) (w : LiftedWitness R S d μ n) (fam : Fin (2 * d) → F)
    (hinj : Function.Injective fam)
    (hcheck : ∀ j, checkAt P φF getM getY sideCond s (fam j) w)
    (hshort : wShort w) : (s, w.z) ∈ relLin getM getY zOk := by
  have hpos : 0 < d := hd ▸ P.natDegree_modulus_pos
  have hside : sideCond s := (hcheck ⟨0, by omega⟩).2
  refine ⟨?_, short_zOk s w hshort hside⟩
  funext i
  exact P.mulVec_eq_of_evalAt_rowSum hφF hd (w.hρ i) hinj (fun j => (hcheck j).1 i)

end RingSwitching.Lift
