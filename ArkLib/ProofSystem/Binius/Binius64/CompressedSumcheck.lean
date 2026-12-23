/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen
-/
module

public import ArkLib.ProofSystem.RingSwitching.Packing.ProductSumcheck.Table
public import ArkLib.ProofSystem.Sumcheck.Codec
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Tactic.Ring
import Mathlib.Data.Fin.Rev

/-!
# Compressed quadratic sumcheck messages

The Binius64 opening sends the constant and linear coefficients of each product-sumcheck
round. The verifier recovers the quadratic coefficient from the running claim, then evaluates
the recovered polynomial at the round challenge.

## Relation to `ArkLib.ProofSystem.Sumcheck.Codec`

This is the Boolean-grid degree-two specialization of `Sumcheck.Codec.omitCoeff 2`
(`ArkLib/ProofSystem/Sumcheck/Codec.lean`). On the Boolean grid `{0, 1}`, the rule puts
weight `1` on the quadratic coefficient, so omitting it is lawful and determines the rule.
`RoundMessage` retains the two-field representation matching the Binius64 wire format, and
`RoundMessage.evaluate_eq_omitCoeff` proves that its evaluation agrees with decoding under
`Sumcheck.Codec.omitCoeff 2`.

## Main definitions

* `Binius.Binius64.CompressedSumcheck.RoundMessage`: the degree-zero and degree-one
  coefficients sent in a round.
* `Binius.Binius64.CompressedSumcheck.RoundMessage.toCodec`: view as a message of
  `Sumcheck.Codec.omitCoeff 2`.
* `Binius.Binius64.CompressedSumcheck.compress`, `honestMessage`, `honestRounds`,
  `finalClaim`: truncation, honest message generation, and running-claim updates.

## Main statements

* `Binius.Binius64.CompressedSumcheck.RoundMessage.evaluate_eq_omitCoeff`: evaluation of
  the reconstructed message agrees with `Sumcheck.Codec.omitCoeff 2` on the Boolean grid.
* `Binius.Binius64.CompressedSumcheck.evaluate_compress`: compression preserves evaluation
  when the full degree-two polynomial satisfies the sumcheck identity.

## References

* [Diamond, B. E., and Posen, J., *Polylogarithmic Proofs for Multilinears over
  Binary Towers*][DP24]
* Binius64, `crates/ip/src/sumcheck/common.rs` and `crates/iop/src/basefold/opening.rs`.

Parts of this file were produced with Codex, Antigravity, and Claude.
-/

@[expose] public section

section

namespace Binius.Binius64.CompressedSumcheck

open RingSwitching.Packing.ProductSumcheck

/-- The coefficients of degree zero and one of a quadratic sumcheck message. -/
structure RoundMessage (F : Type) where
  constant : F
  linear : F
  deriving Repr, BEq

variable {F : Type} [CommRing F]

/-- Recover the unique quadratic coefficient that makes the evaluations at zero and one
sum to the running claim. -/
def RoundMessage.quadratic (msg : RoundMessage F) (claim : F) : F :=
  claim - msg.constant - (msg.constant + msg.linear)

/-- Evaluate the reconstructed round polynomial at the verifier's challenge. -/
def RoundMessage.evaluate (msg : RoundMessage F) (claim challenge : F) : F :=
  msg.constant + challenge * (msg.linear + challenge * msg.quadratic claim)

/-- View the two sent coefficients as a message of `Sumcheck.Codec.omitCoeff 2`. -/
def RoundMessage.toCodec (msg : RoundMessage F) : Fin 2 → F :=
  ![msg.constant, msg.linear]

/-- Evaluating a reconstructed `RoundMessage` agrees with decoding `Sumcheck.Codec.omitCoeff 2`
against the Boolean grid rule `![0, 1]`. -/
theorem RoundMessage.evaluate_eq_omitCoeff [DecidableEq F] (msg : RoundMessage F)
    (claim challenge : F) :
    msg.evaluate claim challenge =
      Sumcheck.Impl.Representation.evaluate F 2
        ((Sumcheck.Codec.omitCoeff (R := F) (deg := 2) 2).decode
          (Sumcheck.Rule.grid (![0, 1] : Fin 2 → F)) claim msg.toCodec) challenge := by
  rw [Sumcheck.Codec.omitCoeff_decode, Sumcheck.Impl.Representation.evaluate_ofFn,
    Fin.sum_univ_three, Fin.sum_univ_two]
  have h0 : (Fin.last 2 : Fin 3).succAbove 0 = 0 := by decide
  have h1 : (Fin.last 2 : Fin 3).succAbove 1 = 1 := by decide
  have hw0 : (Sumcheck.Rule.grid (![0, 1] : Fin 2 → F)).coeffWeight (0 : Fin 3) = 2 :=
    Sumcheck.Rule.coeffWeight_boolean_zero
  have hw1 : (Sumcheck.Rule.grid (![0, 1] : Fin 2 → F)).coeffWeight (1 : Fin 3) = 1 :=
    Sumcheck.Rule.coeffWeight_boolean_of_ne_zero (by decide)
  change msg.evaluate claim challenge =
    Fin.insertNth (α := fun _ => F) (Fin.last 2)
      (claim - (msg.toCodec 0 * (Sumcheck.Rule.grid (![0, 1] : Fin 2 → F)).coeffWeight
          ((Fin.last 2 : Fin 3).succAbove 0) +
        msg.toCodec 1 * (Sumcheck.Rule.grid (![0, 1] : Fin 2 → F)).coeffWeight
          ((Fin.last 2 : Fin 3).succAbove 1))) msg.toCodec 0 * challenge ^ 0 +
      Fin.insertNth (α := fun _ => F) (Fin.last 2) _ msg.toCodec 1 * challenge ^ 1 +
      Fin.insertNth (α := fun _ => F) (Fin.last 2) _ msg.toCodec (Fin.last 2) * challenge ^ 2
  simp only [Fin.insertNth_apply_same, h0, h1, hw0, hw1, RoundMessage.toCodec,
    Matrix.cons_val_zero, Matrix.cons_val_one, RoundMessage.evaluate, RoundMessage.quadratic,
    pow_zero, pow_one, mul_one]
  rw [show (0 : Fin 3) = (Fin.last 2).succAbove 0 from h0.symm,
    show (1 : Fin 3) = (Fin.last 2).succAbove 1 from h1.symm,
    Fin.insertNth_apply_succAbove, Fin.insertNth_apply_succAbove]
  have h0' : (2 : Fin 3).succAbove 0 = 0 := by decide
  have h1' : (2 : Fin 3).succAbove 1 = 1 := by decide
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, h0', h1', hw0, hw1]
  ring

/-- The reconstructed polynomial satisfies the sumcheck identity for every message. -/
theorem RoundMessage.evaluate_zero_add_evaluate_one (msg : RoundMessage F) (claim : F) :
    msg.evaluate claim 0 + msg.evaluate claim 1 = claim := by
  simp [RoundMessage.evaluate, RoundMessage.quadratic]
  ring

/-- If the full polynomial satisfies the sumcheck identity, reconstruction preserves its
quadratic coefficient. -/
theorem RoundMessage.quadratic_eq_of_claim (msg : RoundMessage F) (claim coeff : F)
    (h : claim = msg.constant + (msg.constant + msg.linear + coeff)) :
    msg.quadratic claim = coeff := by
  rw [h]
  simp [RoundMessage.quadratic]

/-- Send the first two coefficients of a degree-bounded polynomial. -/
def compress (full : Sumcheck.Impl.Representation.Message F 2) : RoundMessage F :=
  ⟨full.val.coeff 0, full.val.coeff 1⟩

/-- Compression preserves evaluation on polynomials that satisfy the sumcheck identity. -/
theorem evaluate_compress [BEq F] [LawfulBEq F]
    (full : Sumcheck.Impl.Representation.Message F 2) (claim challenge : F)
    (h : full.val.toPoly.eval 0 + full.val.toPoly.eval 1 = claim) :
    (compress full).evaluate claim challenge = full.val.toPoly.eval challenge := by
  have hdeg : full.val.toPoly.degree ≤ 2 := by
    rw [← CompPoly.CPolynomial.degree_toPoly]
    exact full.property
  have hnat : full.val.toPoly.natDegree < 3 :=
    Nat.lt_succ_of_le (Polynomial.natDegree_le_of_degree_le hdeg)
  have eval (x : F) : full.val.toPoly.eval x =
      full.val.coeff 0 + x * (full.val.coeff 1 + x * full.val.coeff 2) := by
    rw [Polynomial.eval_eq_sum_range' hnat]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
      CompPoly.CPolynomial.coeff_toPoly, pow_zero, mul_one, pow_one]
    ring
  have hclaim : claim = (compress full).constant +
      ((compress full).constant + (compress full).linear + full.val.coeff 2) := by
    rw [← h, eval, eval]
    simp [compress, add_assoc]
  rw [eval, RoundMessage.evaluate, RoundMessage.quadratic_eq_of_claim _ _ _ hclaim]
  rfl

/-- The honest Binius64 message: truncate the quadratic product-sumcheck polynomial. -/
def honestMessage [BEq F] [LawfulBEq F] {n : ℕ} (i : Fin n)
    (a p : (Fin n → Fin 2) → F) (r : Fin i → F) :
    RoundMessage F :=
  compress (Computable.roundMessage i a p r)

/-- Generate all round messages, using only the earlier challenges for each message. -/
def honestRounds [BEq F] [LawfulBEq F] {n : ℕ} (a p : (Fin n → Fin 2) → F)
    (challenges : Array F) : Array (RoundMessage F) :=
  Array.ofFn fun i : Fin n => honestMessage i a p (fun j => challenges[j.val]?.getD 0)

/-- Compute the running claim after a sequence of challenge responses. -/
def finalClaim (target : F) (rounds : List (RoundMessage F × F)) : F :=
  rounds.foldl (fun claim (msg, challenge) => msg.evaluate claim challenge) target

end Binius.Binius64.CompressedSumcheck

end

/-! ### Coordinate order in Binius64 sumcheck

Reversing the variables lets the low-to-high product sumcheck process the high-to-low
challenge order used by Binius64. This leaves the initial product sum unchanged and
reverses only the coordinates of the final evaluation point.
-/

section

namespace Binius.Binius64.CompressedSumcheck

open MvPolynomial
open RingSwitching.Packing.ProductSumcheck.Computable (evalTable evalTable_eq)
open scoped BigOperators

variable {F : Type} [CommRing F] {n : ℕ}

private theorem eqTilde_comp_perm (e : Equiv.Perm (Fin n)) (x y : Fin n → F) :
    eqTilde (x ∘ e) (y ∘ e) = eqTilde x y := by
  simpa only [eqTilde_eq_prod, Function.comp_apply] using
    Equiv.prod_comp e (fun i => x i * y i + (1 - x i) * (1 - y i))

/-- Permuting a Boolean table's coordinates permutes its multilinear evaluation point. -/
theorem evalTable_comp_perm (e : Equiv.Perm (Fin n)) (table : (Fin n → Fin 2) → F)
    (r : Fin n → F) :
    evalTable (fun b => table (b ∘ e)) r = evalTable table (r ∘ e) := by
  simp only [evalTable_eq, MLE_eval]
  let reindex := Equiv.arrowCongr e.symm (Equiv.refl (Fin 2))
  rw [← reindex.sum_comp (fun b => eqTilde (b : Fin n → F) (r ∘ e) * table b)]
  apply Finset.sum_congr rfl
  intro b _
  change eqTilde (b : Fin n → F) r * table (b ∘ e) =
    eqTilde ((b ∘ e : Fin n → Fin 2) : Fin n → F) (r ∘ e) * table (b ∘ e)
  rw [show ((b ∘ e : Fin n → Fin 2) : Fin n → F) = (b : Fin n → F) ∘ e from rfl,
    eqTilde_comp_perm]

/-- The product sum on the Boolean cube is invariant under a coordinate permutation. -/
theorem sum_product_comp_perm (e : Equiv.Perm (Fin n)) (a p : (Fin n → Fin 2) → F) :
    (∑ b : Fin n → Fin 2, a (b ∘ e) * p (b ∘ e)) = ∑ b : Fin n → Fin 2, a b * p b :=
  (Equiv.arrowCongr e.symm (Equiv.refl (Fin 2))).sum_comp (fun b => a b * p b)

/-- The high-to-low table order reverses the evaluation point. -/
theorem evalTable_comp_rev (table : (Fin n → Fin 2) → F) (r : Fin n → F) :
    evalTable (fun b => table (b ∘ Fin.rev)) r = evalTable table (r ∘ Fin.rev) :=
  evalTable_comp_perm Fin.revPerm table r

/-- The high-to-low table order leaves the initial product sum unchanged. -/
theorem sum_product_comp_rev (a p : (Fin n → Fin 2) → F) :
    (∑ b : Fin n → Fin 2, a (b ∘ Fin.rev) * p (b ∘ Fin.rev)) = ∑ b : Fin n → Fin 2, a b * p b :=
  sum_product_comp_perm Fin.revPerm a p

end Binius.Binius64.CompressedSumcheck

end
