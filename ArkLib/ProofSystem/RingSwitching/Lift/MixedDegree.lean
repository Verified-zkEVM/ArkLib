/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nico Arqueros
-/
module

public import ArkLib.ProofSystem.RingSwitching.Lift.Reduction
public import VCVio.OracleComp.Constructions.SampleableType.Measure

/-!
# A shared evaluation point for quotient lifts of different degrees

Each row has its own ring presentation and width. All rows use one coefficient ring and
one map into the evaluation field. Fixing a quotient for each row before choosing the point
gives the simultaneous check of [DBKVBGLZT26], §7.3, equation (116). One false row bounds
the number of common passing points, regardless of how many other rows share the point.
`card_checkAt_le_of_mulVec_ne` applies this bound to the local check of a fixed lifted witness.

`RingRow.honestQuotient` uses `Presentation.quotient`, whose Mathlib polynomial operations
are noncomputable. See [the paper page](../../../../docs/kb/papers/DBKVBGLZT26.md)
for the scope of Lemma 7.1.

## References

* [Dao, Q., Bodaghi, O., Khajehpour, A., Vitto, G., Badakhshan, M., Georghiades, M.,
  Liu, F., Zhang, J., and Thaler, J., *Akita: A High-Performance Lattice-Based Polynomial
  Commitment Scheme*][DBKVBGLZT26]

Parts of this file were produced with OpenAI Codex.
-/

@[expose] public section

open ArkLib.Lattices Polynomial

namespace RingSwitching.Lift

/-- One row of a matrix equation over a presented ring, with the witness and target fixed. -/
structure RingRow (R : Type*) [CommRing R] where
  S : Type*
  [ring : CommRing S]
  P : Presentation R S
  [laws : IsPresentation P]
  n : ℕ
  width : ℕ
  M : PolyMatrix S n width
  z : PolyVec S width
  y : PolyVec S n
  i : Fin n

namespace RingRow

attribute [local instance] ring laws

variable {R F ι : Type*} [CommRing R] [Field F]

/-- The degree of the row's modulus. -/
def degree (r : RingRow R) : ℕ := r.P.modulus.natDegree

/-- The original equation in the presented ring. -/
def Holds (r : RingRow R) : Prop := (r.M *ᵥ r.z) r.i = r.y r.i

/-- The quotient obtained by dividing the lifted discrepancy by the modulus. -/
noncomputable def honestQuotient (r : RingRow R) : Polynomial R :=
  r.P.quotient r.M r.z r.y r.i

/-- Every lifted equation holds at the same point with the given quotient family. -/
def Passes (rows : ι → RingRow R) (ρ : ι → Polynomial R) (φ : R →+* F) (a : F) : Prop :=
  ∀ j, let r := rows j
       evalAt φ a (r.P.rowSum r.M r.z r.i) =
         evalAt φ a (r.P.rep (r.y r.i)).toPoly + evalAt φ a r.P.modulus.toPoly * evalAt φ a (ρ j)

variable {rows : ι → RingRow R} {ρ : ι → Polynomial R} {φ : R →+* F}

/-- The honest quotient fits the degree bound even when the row is false. -/
theorem natDegree_honestQuotient_lt (r : RingRow R) : r.honestQuotient.natDegree < r.degree := by
  classical
  unfold honestQuotient degree
  rw [CompPoly.CPolynomial.natDegree_toPoly]
  have := r.P.natDegree_quotient_le r.M r.z r.y r.i
  have := r.P.natDegree_modulus_pos
  omega

/-- If every row holds, the honest quotients pass simultaneously at every point. -/
theorem passes_honestQuotient (h : ∀ j, (rows j).Holds) (φ : R →+* F) (a : F) :
    Passes rows (fun j ↦ (rows j).honestQuotient) φ a := by
  intro j
  dsimp [honestQuotient]
  rw [(rows j).P.rowSum_eq_of_mulVec_eq (h j), map_add, map_mul]

variable {s : Finset F}

/-- A false row of modulus degree $d$ limits the common passing set to $2d-1$ points. -/
theorem card_le_of_not_holds (hφ : Function.Injective φ)
    {j : ι} (hρ : (ρ j).natDegree < (rows j).degree)
    (hs : ∀ a ∈ s, Passes rows ρ φ a) (hj : ¬ (rows j).Holds) :
    s.card ≤ 2 * (rows j).degree - 1 := by
  classical
  by_contra! h
  obtain ⟨t, ht, hcard⟩ := Finset.exists_subset_card_eq
    (s := s) (n := 2 * (rows j).degree) (by omega)
  let e := (Finset.equivFinOfCardEq hcard).symm
  exact hj ((rows j).P.mulVec_eq_of_evalAt_rowSum hφ (d := (rows j).degree)
    (CompPoly.CPolynomial.natDegree_toPoly _).symm
    (Nat.le_sub_one_of_lt hρ) (Subtype.val_injective.comp e.injective)
    (fun k ↦ hs (e k) (ht (e k).property) j))

/-- If all modulus degrees are at most $D$ and one row fails, at most $2D-1$ points pass. -/
theorem card_le_of_exists_not_holds (hφ : Function.Injective φ)
    (hρ : ∀ j, (ρ j).natDegree < (rows j).degree)
    (hs : ∀ a ∈ s, Passes rows ρ φ a) (h : ∃ j, ¬ (rows j).Holds)
    {D : ℕ} (hD : ∀ j, (rows j).degree ≤ D) : s.card ≤ 2 * D - 1 := by
  obtain ⟨j, hj⟩ := h
  exact (card_le_of_not_holds hφ (hρ j) hs hj).trans (Nat.sub_le_sub_right
    (Nat.mul_le_mul_left 2 (hD j)) 1)

/-- Under uniform sampling from a finite field, any set of passing points has probability
at most $(2D-1)/|F|$ if a row fails and all modulus degrees are at most $D$. -/
theorem ratio_le_of_exists_not_holds [Fintype F] (hφ : Function.Injective φ)
    (hρ : ∀ j, (ρ j).natDegree < (rows j).degree)
    (hs : ∀ a ∈ s, Passes rows ρ φ a) (h : ∃ j, ¬ (rows j).Holds)
    {D : ℕ} (hD : ∀ j, (rows j).degree ≤ D) :
    (s.card : ℚ) / Fintype.card F ≤ ((2 * D - 1 : ℕ) : ℚ) / Fintype.card F :=
  div_le_div_of_nonneg_right (Nat.cast_le.mpr
    (card_le_of_exists_not_holds hφ hρ hs h hD)) (Nat.cast_nonneg _)

open scoped ProbabilityTheory

/-- For a uniformly sampled point, a false row bounds the probability that every row passes
by $(2D-1)/|F|$, where $D$ bounds all modulus degrees. -/
theorem prEvent_passes_le_of_exists_not_holds {F : Type} [Field F] [Fintype F]
    [SampleableType F] {φ : R →+* F} (hφ : Function.Injective φ)
    (hρ : ∀ j, (ρ j).natDegree < (rows j).degree) (h : ∃ j, ¬ (rows j).Holds)
    {D : ℕ} (hD : ∀ j, (rows j).degree ≤ D) :
    Pr{let a ← $ᵗ F}[Passes rows ρ φ a] ≤ ((2 * D - 1 : ℕ) : ENNReal) / Fintype.card F := by
  classical
  rw [SampleableType.prEvent_uniformSample_le_div_iff]
  exact card_le_of_exists_not_holds hφ hρ (fun _ ha ↦ (Finset.mem_filter.mp ha).2) h hD

end RingRow

variable {R S F Stmt : Type} [CommRing R] [CommRing S] [Field F] {d μ n : ℕ}

/-- Row `i` of the linear claim tested by `checkAt` for the opening `w`. -/
def LiftedWitness.row (w : LiftedWitness R S d μ n) (P : Presentation R S) [IsPresentation P]
    (getM : Stmt → PolyMatrix S n μ) (getY : Stmt → PolyVec S n) (s : Stmt) (i : Fin n) :
    RingRow R where
  S := S
  P := P
  n := n
  width := μ
  M := getM s
  z := w.z
  y := getY s
  i := i

/-- If a fixed opening fails the linear equation, at most $2d-1$ distinct challenges
pass `checkAt`. The opening itself supplies the quotient degree bounds. -/
theorem card_checkAt_le_of_mulVec_ne {P : Presentation R S} [IsPresentation P]
    {φ : R →+* F} {getM : Stmt → PolyMatrix S n μ} {getY : Stmt → PolyVec S n}
    {sideCond : Stmt → Prop} {s : Stmt} {w : LiftedWitness R S d μ n} {t : Finset F}
    (hφ : Function.Injective φ) (hd : P.modulus.toPoly.natDegree = d)
    (ht : ∀ a ∈ t, checkAt P φ getM getY sideCond s a w)
    (hne : getM s *ᵥ w.z ≠ getY s) : t.card ≤ 2 * d - 1 := by
  classical
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
  let rows := w.row P getM getY s
  have hdeg : (rows i).degree = d := (CompPoly.CPolynomial.natDegree_toPoly _).trans hd
  rw [← hdeg]
  refine RingRow.card_le_of_not_holds (rows := rows) (ρ := fun j ↦ (w.ρ j).toPoly)
    (j := i) hφ ?_ (fun a ha ↦ (ht a ha).1) hi
  rw [hdeg]
  have := P.natDegree_modulus_pos
  have := w.hρ i
  omega

end RingSwitching.Lift
