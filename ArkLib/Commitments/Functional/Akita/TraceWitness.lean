/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nico Arqueros
-/
module

public import ArkLib.Commitments.Functional.Akita.TraceLift

/-!
# Extending the main fold table by its quotient digits

The main prefix in (75) supplies every input to the unlifted fold. The quotient
segments in (76) follow it without overlap. `Instance.atTable_eq` and
`Plan.holds_iff_of_samePrefix` show that changing the suffix preserves those inputs
and the scalar equation. `Plan.exists_complete` supplies an extension that passes
all row challenges. The construction works over the field. It does not prove that
the scheduled number of balanced digits suffices for the honest quotients.

## References

* [Dao, Q., Bodaghi, O., Khajehpour, A., Vitto, G., Badakhshan, M., Georghiades, M.,
  Liu, F., Zhang, J., and Thaler, J., *Akita: A High-Performance Lattice-Based
  Polynomial Commitment Scheme*][DBKVBGLZT26], §§5.5, 7.2–7.4 and Appendix L.2.

Parts of this file were produced with OpenAI Codex.
-/

@[expose] public section

namespace Akita.TraceFold

open ArkLib.Lattices ArkLib.Lattices.CyclotomicModulus
open RingSwitching.Lift RingSwitching.Lift.Batching
open VanishingCheck.DigitRange.Fusion (Cube)

variable {q : ℕ} [Fact (Nat.Prime q)] {k s : ℕ} {p : Shape} {E : Type} [Field E]

private theorem packed_lt {a b m n : ℕ} (ha : a < m) (hb : b < n) : a * n + b < m * n := by
  have h := Nat.mul_le_mul_right n ha
  rw [Nat.succ_mul] at h
  exact lt_of_lt_of_le (Nat.add_lt_add_left hb _) h

private theorem cell_zero {i : ℕ} {x : Cube k} (hi : i < (finFunctionFinEquiv x).val) :
    cell q k i x = 0 := ite_eq_right (ne_of_gt hi)

private theorem recompose_zero (enc : Encoding) {start i n a d j : ℕ} {x : Cube k}
    (hi : i < n) (hd : d ≤ a) (hj : j < 2 ^ a)
    (hx : start + n * 2 ^ (a - d) * enc.depth.val * 2 ^ d ≤ (finFunctionFinEquiv x).val) :
    recompose q k start (2 ^ d) (2 ^ (a - d)) enc i j x = 0 := by
  have hp : 0 < 2 ^ d := by positivity
  have hdiv : j / 2 ^ d < 2 ^ (a - d) := by
    rw [Nat.div_lt_iff_lt_mul hp, ← pow_add, Nat.sub_add_cancel hd]
    exact hj
  apply Finset.sum_eq_zero
  intro u _
  rw [cell_zero (lt_of_lt_of_le ?_ hx), mul_zero]
  rw [Nat.add_assoc]
  exact Nat.add_lt_add_left (packed_lt (packed_lt (packed_lt hi hdiv) u.isLt)
    (Nat.mod_lt j hp)) _

private def InPrefix (p : Shape) {e : ℕ} (v : Column q k e) : Prop :=
  ∀ j x, p.quotientStart ≤ (finFunctionFinEquiv x).val → v j x = 0

private theorem response_prefix (j : Fin p.mA) :
    InPrefix p (responseRead (q := q) (k := k) p j) := by
  intro l t ht
  have hl := l.isLt.trans_eq (powTwoCyclotomic_natDegree (R := ZMod q) p.a)
  have h : p.partialStart ≤ p.quotientStart :=
    (Nat.le_add_right _ _).trans (Nat.le_add_right _ _)
  have he := recompose_zero (q := q) p.response j.isLt (le_refl p.a) hl (x := t) (start := 0)
  simpa only [Nat.sub_self, pow_zero, Nat.mul_one, Nat.zero_add, responseRead] using
    he (by simpa only [Nat.sub_self, pow_zero, Nat.mul_one, Nat.zero_add, Shape.partialStart] using
      h.trans ht)

private theorem partial_prefix (i : Fin p.blocks.val) :
    InPrefix p (partialRead (q := q) (k := k) p i) := by
  intro l t ht
  exact recompose_zero p.opening i.isLt p.opening_le
    (l.isLt.trans_eq (powTwoCyclotomic_natDegree (R := ZMod q) p.a))
    ((Nat.le_add_right p.innerStart _).trans ht)

private theorem inner_prefix (r : Fin p.nA.val) (i : Fin p.blocks.val) :
    InPrefix p (innerRead (q := q) (k := k) p r i) := by
  intro l t ht
  apply recompose_zero p.opening (packed_lt i.isLt r.isLt) p.outer_le
    (l.isLt.trans_eq (powTwoCyclotomic_natDegree (R := ZMod q) p.a))
  simpa only [Shape.quotientStart, Shape.perBlock, Nat.mul_assoc] using ht

private theorem opening_prefix (j : Fin p.mD) :
    InPrefix p (openingRead (q := q) (k := k) p j) := by
  intro l t ht
  apply cell_zero
  rw [Nat.add_assoc]
  have hl := l.isLt.trans_eq (powTwoCyclotomic_natDegree (R := ZMod q) p.d)
  exact lt_of_lt_of_le (Nat.add_lt_add_left (packed_lt j.isLt hl) p.partialStart)
    ((Nat.le_add_right p.innerStart _).trans ht)

private theorem outer_prefix (s : Fin p.slices) (j : Fin p.mB) :
    InPrefix p (outerRead (q := q) (k := k) p s j) := by
  unfold outerRead
  dsimp only
  split
  · rename_i hi
    intro l t ht
    have hm : StrictMono (boundary p) := strictMono_nat_of_lt_succ (boundary_lt p)
    have h := hi.trans_le ((hm.monotone s.isLt).trans_eq (boundary_end p))
    have hl := l.isLt.trans_eq (powTwoCyclotomic_natDegree (R := ZMod q) p.b)
    have hp : 0 < p.perBlock := by unfold Shape.perBlock; positivity
    apply cell_zero
    rw [Nat.add_assoc]
    exact lt_of_lt_of_le (Nat.add_lt_add_left
      (packed_lt (packed_lt h (Nat.mod_lt j.val hp)) hl) p.innerStart) ht
  · exact fun _ _ _ ↦ rfl

private def UsesPrefix (p : Shape) (r : Equation q k) : Prop :=
  ∀ j, InPrefix p (r.columns j)

private theorem equations_prefix (x : Instance q p) :
    ∀ i, UsesPrefix p (x.equations (k := k) i) := by
  simp only [Shape.ringCount, Instance.equations, Fin.forall_fin_add, Fin.append_left,
    Fin.append_right]
  simp only [UsesPrefix, Equation.balance, Equation.linear, Fin.forall_fin_add, Fin.append_left,
    Fin.append_right, response_prefix, partial_prefix,
    inner_prefix, outer_prefix, opening_prefix, implies_true, and_self]

variable {w w' : Cube k → ZMod q}

/-- Two tables agree on the response, partial and inner-image segments. -/
def SamePrefix (p : Shape) (w w' : Cube k → ZMod q) : Prop :=
  ∀ t, (finFunctionFinEquiv t).val < p.quotientStart → w t = w' t

private theorem read_eq {e : ℕ} {v : Column q k e}
    (h : SamePrefix p w w') (hv : InPrefix p v) : read v w = read v w' := by
  have hd (j) : dotProduct w (v j) = dotProduct w' (v j) := by
    apply Finset.sum_congr rfl
    intro t _
    by_cases ht : (finFunctionFinEquiv t).val < p.quotientStart
    · rw [h t ht]
    · rw [hv j t (le_of_not_gt ht), mul_zero, mul_zero]
  simp only [read, readRq, hd]

/-- Replacing the suffix preserves all native ring equations, including their inputs. -/
theorem Instance.atTable_eq (x : Instance q p) (h : SamePrefix p w w') (i : Fin p.ringCount) :
    (x.equations i).atTable w = (x.equations i).atTable w' := by
  have hz := funext fun j ↦ read_eq h (equations_prefix x i j)
  unfold Equation.atTable
  rw [hz]

namespace Plan

variable (P : Plan q p E k s)

/-- The unlifted fold is independent of the quotient segments and trailing padding. -/
theorem holds_iff_of_samePrefix (φ : ZMod q →+* E) (h : SamePrefix p w w') :
    P.Holds φ w ↔ P.Holds φ w' := by
  simp only [Holds, ← Instance.equations_iff, P.inst.atTable_eq h, Opening.Holds,
    fun i ↦ read_eq h (partial_prefix i)]

private abbrev Site (p : Shape) (Q : Fin p.ringCount → Encoding) :=
  (i : Fin p.ringCount) × Fin (Q i).depth.val × Fin (2 ^ p.exponent i)

private def address (z : Site p P.quotient) : Cube k :=
  finFunctionFinEquiv.symm ⟨_, P.quotient_lt z.1 z.2.1 z.2.2⟩

private theorem address_val (z : Site p P.quotient) :
    (finFunctionFinEquiv (P.address z)).val =
      p.quotientOffset P.quotient z.1.val + z.2.1.val * 2 ^ p.exponent z.1 + z.2.2.val := by
  rw [address, Equiv.apply_symm_apply]

private theorem address_lt {z z' : Site p P.quotient} (h : z.1 < z'.1) :
    (finFunctionFinEquiv (P.address z)).val < (finFunctionFinEquiv (P.address z')).val := by
  have ho := p.quotientOffset_mono P.quotient (show z.1.val + 1 ≤ z'.1.val from h)
  rw [Shape.quotientOffset_succ] at ho
  rw [address_val, address_val, Nat.add_assoc]
  have hlt := Nat.add_lt_add_left (packed_lt z.2.1.isLt z.2.2.isLt)
    (p.quotientOffset P.quotient z.1.val)
  exact (hlt.trans_le ho).trans_le ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))

private theorem address_injective : Function.Injective P.address := by
  intro z z' he
  have hi : z.1 = z'.1 := by
    rcases lt_trichotomy z.1 z'.1 with h | h | h
    · exact False.elim ((P.address_lt h).ne (congrArg (fun x ↦ (finFunctionFinEquiv x).val) he))
    · exact h
    · exact False.elim ((P.address_lt h).ne
        (congrArg (fun x ↦ (finFunctionFinEquiv x).val) he.symm))
  rcases z with ⟨i, u, j⟩
  rcases z' with ⟨i', u', j'⟩
  change i = i' at hi
  subst i'
  have ha := congrArg (fun x ↦ (finFunctionFinEquiv x).val) he
  simp only [address_val, Nat.add_assoc, Nat.add_left_cancel_iff] at ha
  have hu : u = u' := by
    rcases lt_trichotomy u u' with h | h | h
    · exact False.elim ((packed_lt h j.isLt).not_ge (ha.symm ▸ Nat.le_add_right _ j'.val))
    · exact h
    · exact False.elim ((packed_lt h j'.isLt).not_ge (ha ▸ Nat.le_add_right _ j.val))
  subst u'
  rw [Nat.add_left_cancel_iff] at ha
  rw [Fin.ext ha]

/-- Any main prefix extends to a field table with honest quotients. Put the coefficient
in the lowest digit and zero the higher digits. This shows that the addresses suffice.
It gives no bound on those digits for the subsequent range check. -/
theorem exists_honest (w : Cube k → ZMod q) :
    ∃ w', SamePrefix p w w' ∧ P.Honest w' := by
  let val := fun z : Site p P.quotient ↦
    if z.2.1.val = 0 then ((P.inst.equations z.1).atTable w).honestQuotient.coeff z.2.2.val
    else 0
  let w' := Function.extend P.address val w
  have h : SamePrefix p w w' := by
    intro t ht
    refine (Function.extend_apply' val w t ?_).symm
    rintro ⟨z, rfl⟩
    rw [address_val] at ht
    unfold Shape.quotientOffset at ht
    omega
  refine ⟨w', h, ?_⟩
  intro i
  rw [← P.inst.atTable_eq h i]
  refine decode_eq ?_ ?_
  · let r := (P.inst.equations i).atTable w
    change r.honestQuotient.natDegree < r.degree
    rw [RingRow.degree, CompPoly.CPolynomial.natDegree_toPoly]
    exact (r.P.natDegree_quotient_le r.M r.z r.y r.i).trans_lt
      (Nat.sub_lt r.P.natDegree_modulus_pos (by decide))
  intro j
  have hj : j.val < 2 ^ p.exponent i := by
    rw [← P.inst.equations_exponent (k := k) i]
    exact j.isLt.trans_eq (powTwoCyclotomic_natDegree _)
  let t := fun u : Fin (P.quotient i).depth.val ↦
    (⟨i, u, ⟨j.val, hj⟩⟩ : Site p P.quotient)
  have hd (u) :
      w' ⬝ᵥ cell q k (p.quotientOffset P.quotient i.val + u.val * 2 ^ p.exponent i + j.val) =
        val (t u) := by
    rw [cell_apply w' ⟨_, P.quotient_lt i u ⟨j.val, hj⟩⟩]
    exact P.address_injective.extend_apply val w (t u)
  have hs (u : Fin (P.quotient i).depth.val) :
      (∑ x, w' x * (((P.quotient i).base : ZMod q) ^ u.val *
        cell q k (p.quotientOffset P.quotient i.val + u.val * 2 ^ p.exponent i + j.val) x)) =
        ((P.quotient i).base : ZMod q) ^ u.val * val (t u) := by
    rw [← hd]
    simp only [dotProduct, Finset.mul_sum, mul_left_comm]
  simp only [dotProduct, Instance.quotientRead, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [hs]
  let z : Fin (P.quotient i).depth.val := ⟨0, (P.quotient i).depth.pos⟩
  rw [Finset.sum_eq_single_of_mem z (Finset.mem_univ _)]
  · simp [val, t, z]
  · intro u _ hu
    have hn : u.val ≠ 0 := fun he ↦ hu (Fin.ext he)
    simp only [val, t, ite_eq_right hn, mul_zero]

/-- A true unlifted fold extends to one field table passing every batch, chosen
before either challenge. The digit alphabet is a separate requirement. -/
theorem exists_complete (φ : ZMod q →+* E) (h : P.Holds φ w) :
    ∃ w', SamePrefix p w w' ∧ P.Honest w' ∧ ∀ a τ,
      (batch (P.rows φ a) τ).residual (φ ∘ w') = 0 := by
  obtain ⟨w', hp, hq⟩ := P.exists_honest w
  have hr := P.rows_complete φ ((P.holds_iff_of_samePrefix φ hp).mp h) hq
  exact ⟨w', hp, hq, fun a τ ↦ sub_eq_zero.mpr (row_batch _ τ (hr a))⟩
end Plan
end Akita.TraceFold
