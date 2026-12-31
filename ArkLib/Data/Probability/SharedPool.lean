/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: pdezk
-/
module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.List.Lemmas
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Tactic.Ring

/-!
# Sampling several values from a shared pool

Each of the `t` blocks is an independent uniform index into a list of decoded values.
The scan skips `none` and takes the first `w` hits. Different indices can give the same hit.
For a nonempty list `a`, divide tape counts by `a.length ^ t` to obtain probabilities.
We count failures and reads, then derive the joint distribution given success within `t` blocks.

Lemma 10.1 of [DBKVBGLZT26] gives each coordinate a separate draw limit.
The implementation shares one pool per fold group when filtering by operator norm.

## References

* [Dao, Q., Bodaghi, O., Khajehpour, A., Vitto, G., Badakhshan, M., Georghiades, M., Liu, F.,
    Zhang, J., and Thaler, J., *Akita: A High-Performance Lattice-Based Polynomial Commitment
    Scheme*][DBKVBGLZT26]
-/

@[expose] public section

namespace Probability.SharedPool

variable {α : Type*}

/-- The scan succeeds as soon as it has collected the requested number of values. -/
def scan : ℕ → List (Option α) → Option (List α)
  | 0, _ => some []
  | _ + 1, [] => none
  | w + 1, none :: rest => scan (w + 1) rest
  | w + 1, some v :: rest => (scan w rest).map (v :: ·)

/-- Batch specification of the prefix returned by the scan. -/
def drawVectors (w : ℕ) (xs : List (Option α)) : Option (List α) :=
  let ys := xs.filterMap id
  if w ≤ ys.length then some (ys.take w) else none

/-- Scanning returns the same ordered prefix as filtering all blocks first. -/
theorem scan_eq_drawVectors (w : ℕ) (xs : List (Option α)) :
    scan w xs = drawVectors w xs := by
  induction xs generalizing w with
  | nil => cases w <;> simp [scan, drawVectors]
  | cons x xs ih => cases w <;> cases x <;> simp [scan, ih, drawVectors]

/-- The scan fails exactly when the tape contains fewer than `w` hits. -/
theorem scan_eq_none_iff (w : ℕ) (xs : List (Option α)) :
    scan w xs = none ↔ (xs.filterMap id).length < w := by
  simp [scan_eq_drawVectors, drawVectors]

/-- Number of tapes of length `t` with too few hits, given `u` hit labels and `v` miss labels. -/
def shortfall (t u v : ℕ) : ℕ → ℕ
  | 0 => 0
  | w + 1 => shortfall t u v w + Nat.choose t w * u ^ w * v ^ (t - w)

private theorem shortfall_zero (u v w : ℕ) : shortfall 0 u v (w + 1) = 1 := by
  induction w with
  | zero => simp [shortfall]
  | succ w ih => simp [shortfall.eq_2 0 u v (w + 1), ih, Nat.choose_zero_succ]

/-- Partition the words by whether the first block passes. -/
private theorem shortfall_step (t u v w : ℕ) :
    shortfall (t + 1) u v (w + 1) = u * shortfall t u v w + v * shortfall t u v (w + 1) := by
  induction w with
  | zero => simp [shortfall, Nat.choose_zero_right, pow_succ, Nat.mul_comm]
  | succ w ih =>
    rw [shortfall, ih, shortfall.eq_2 t u v (w + 1), shortfall.eq_2 t u v w, Nat.choose_succ_succ,
      Nat.succ_sub_succ, pow_succ u]
    by_cases h : w + 1 ≤ t
    · rw [show t - w = t - (w + 1) + 1 by omega, pow_succ v]
      ring
    · rw [Nat.choose_eq_zero_of_lt (by omega : t < w + 1)]
      ring

private theorem weighted_step {a b c d x y : ℕ} (sum : a + b = c + d)
    (move : c ≤ a) (mono : x ≤ y) : a * x + b * y ≤ c * x + d * y := by
  obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le move
  have hd : d = b + e := by omega
  rw [he, hd, Nat.add_mul, Nat.add_mul]
  have := Nat.mul_le_mul_left e mono
  omega

/-- For positive `M` and `u + v`, a lower bound `u / (u + v)` on the hit rate `A / M`
gives an upper bound on the probability of failure. -/
theorem shortfall_le_of_rate_le (t w A M u v : ℕ) (h : A ≤ M) (hp : M * u ≤ (u + v) * A) :
    (u + v) ^ t * shortfall t A (M - A) w ≤ M ^ t * shortfall t u v w := by
  induction t generalizing w with
  | zero => cases w <;> simp [shortfall_zero, shortfall.eq_1]
  | succ t ih =>
    cases w with
    | zero => simp [shortfall]
    | succ w =>
      let lhs k := (u + v) ^ t * shortfall t A (M - A) k
      let rhs k := M ^ t * shortfall t u v k
      rw [shortfall_step, shortfall_step, pow_succ, pow_succ]
      calc
        _ = (u + v) * A * lhs w + (u + v) * (M - A) * lhs (w + 1) := by unfold lhs; ring
        _ ≤ (u + v) * A * rhs w + (u + v) * (M - A) * rhs (w + 1) :=
          Nat.add_le_add (Nat.mul_le_mul_left _ (ih w)) (Nat.mul_le_mul_left _ (ih (w + 1)))
        _ ≤ M * u * rhs w + M * v * rhs (w + 1) := by
          apply weighted_step _ hp (Nat.mul_le_mul_left _ (Nat.le_add_right _ _))
          rw [← Nat.mul_add, Nat.add_sub_of_le h]; ring
        _ = _ := by unfold rhs; ring

/-- Sum of the failure probabilities at prefix lengths below `t`, scaled by `(u + v) ^ t`. -/
def probes (u v w : ℕ) : ℕ → ℕ
  | 0 => 0
  | t + 1 => (u + v) * (probes u v w t + shortfall t u v w)

private theorem probes_zero (u v t : ℕ) : probes u v 0 t = 0 := by
  induction t with
  | zero => rfl
  | succ t ih => simp [probes, ih, shortfall]

/-- Read the first block and continue with one fewer request on a hit. -/
private theorem probes_step (u v t w : ℕ) :
    probes u v (w + 1) (t + 1) =
      (u + v) ^ (t + 1) + (u * probes u v w t + v * probes u v (w + 1) t) := by
  induction t with
  | zero => simp [probes, shortfall_zero]
  | succ t ih =>
    conv_lhs => rw [probes, ih, shortfall_step]
    rw [probes, probes, pow_succ _ (t + 1)]
    ring

private theorem probes_le (u v w t : ℕ) :
    u * probes u v w t ≤ w * (u + v) ^ (t + 1) := by
  induction t generalizing w with
  | zero => simp [probes]
  | succ t ih =>
    cases w with
    | zero => simp [probes_zero]
    | succ w =>
      rw [probes_step, Nat.mul_add, Nat.mul_add, Nat.mul_left_comm u v]
      have h := Nat.add_le_add (Nat.mul_le_mul_left u (ih w))
        (Nat.mul_le_mul_left v (ih (w + 1)))
      exact (Nat.add_le_add_left h _).trans_eq (by rw [pow_succ _ (t + 1)]; ring)

/-- Sum `f` over all tapes of the given length. Each index represents one raw block. -/
def mass (alphabet : List (Option α)) : ℕ → (List (Option α) → ℕ) → ℕ
  | 0, f => f []
  | t + 1, f => (alphabet.map fun x ↦ mass alphabet t (fun xs ↦ f (x :: xs))).sum

/-- The recursive sum counts each tape of indices once, including tapes with the same values. -/
theorem mass_eq_sum (a : List (Option α)) (t : ℕ) (f : List (Option α) → ℕ) :
    mass a t f = ∑ ω : Fin t → Fin a.length, f (List.ofFn (a.get ∘ ω)) := by
  induction t generalizing f with
  | zero => simp [mass]
  | succ t ih =>
    rw [mass, ← Fin.sum_univ_fun_getElem, ← (Fin.consEquiv (n := t) fun _ ↦ Fin a.length).sum_comp,
      Fintype.sum_prod_type]
    simp only [ih, List.ofFn_succ, Function.comp_apply, Fin.consEquiv, Equiv.coe_fn_mk,
      Fin.cons_zero, Fin.cons_succ]
    rfl

/-- Number of accepted blocks, including repeated values. -/
def hits (xs : List (Option α)) := (xs.filterMap id).length

/-- Number of rejected blocks. -/
def misses (xs : List (Option α)) := xs.countP Option.isNone

private theorem sum_blocks (a : List (Option α)) (f : Option α → ℕ) :
    (a.map f).sum = ((a.filterMap id).map fun z ↦ f (some z)).sum + misses a * f none := by
  induction a with
  | nil => simp [misses]
  | cons x a ih =>
    rw [List.map_cons, List.sum_cons, ih]
    cases x <;> simp [misses] <;> ring

theorem hits_add_misses (xs : List (Option α)) : hits xs + misses xs = xs.length := by
  simpa [hits] using (sum_blocks xs (fun _ ↦ 1)).symm

theorem mass_constant (a : List (Option α)) (n c : ℕ) :
    mass a n (fun _ ↦ c) = a.length ^ n * c := by
  simp [mass_eq_sum]

/-- Indicator that the tape contains too few hits to fill the request. -/
def fail (w : ℕ) (xs : List (Option α)) : ℕ :=
  if hits xs < w then 1 else 0

/-- Split the sum by the first block when only its acceptance matters. -/
private theorem split_mass (a : List (Option α)) (t : ℕ)
    (f : List (Option α) → ℕ) (g : Bool → List (Option α) → ℕ)
    (step : ∀ x xs, f (x :: xs) = g x.isSome xs) :
    mass a (t + 1) f = hits a * mass a t (g true) + misses a * mass a t (g false) := by
  rw [mass, sum_blocks]
  simp [step, hits]

theorem fail_eq_one_iff (w : ℕ) (xs : List (Option α)) :
    fail w xs = 1 ↔ scan w xs = none := by
  simp [scan_eq_none_iff, fail, hits]

/-- Count tapes of length `t` with fewer than `w` hits. -/
theorem mass_fail (a : List (Option α)) (t w : ℕ) :
    mass a t (fail w) = shortfall t (hits a) (misses a) w := by
  induction t generalizing w with
  | zero =>
    cases w with
    | zero => rfl
    | succ w => rw [shortfall_zero, mass]; simp [fail, hits]
  | succ t ih =>
    cases w with
    | zero => simp [mass_eq_sum, fail, shortfall]
    | succ w =>
      rw [split_mass a t _ (fun b ↦ fail (if b then w else w + 1))
        (by intro x xs; cases x <;> simp [fail, hits])]
      simp [ih, shortfall_step]

/-- Count a read after each proper prefix that contains fewer than `w` hits. -/
def reads (w : ℕ) (xs : List (Option α)) : ℕ :=
  ((List.range xs.length).map fun j ↦ fail w (xs.take j)).sum

theorem reads_zero (xs : List (Option α)) : reads 0 xs = 0 := by
  simp [reads, fail]

theorem reads_cons (w : ℕ) (x : Option α) (xs : List (Option α)) :
    reads (w + 1) (x :: xs) = 1 + reads (if x.isSome then w else w + 1) xs := by
  cases x <;> simp [reads, List.range_succ_eq_map, fail, hits, Function.comp_def]

theorem reads_le_length (w : ℕ) (xs : List (Option α)) : reads w xs ≤ xs.length := by
  simpa [reads, fail, List.sum_map_ite (fun j ↦ hits (xs.take j) < w) (fun _ ↦ 1) (fun _ ↦ 0)]
    using List.length_filter_le (fun j ↦ decide (hits (xs.take j) < w)) (List.range xs.length)

/-- Total reads over all tapes equal the sum of prefix failure counts scaled to length `t`. -/
theorem mass_reads (a : List (Option α)) (t w : ℕ) :
    mass a t (reads w) = probes (hits a) (misses a) w t := by
  induction t generalizing w with
  | zero => rfl
  | succ t ih =>
    cases w with
    | zero => simp [mass_eq_sum, reads_zero, probes_zero]
    | succ w =>
      have cost (k : ℕ) : mass a t (fun xs ↦ 1 + reads k xs) =
          a.length ^ t + probes (hits a) (misses a) k t := by
        rw [← ih, mass_eq_sum, mass_eq_sum]
        simp [Finset.sum_add_distrib]
      rw [split_mass a t _ (fun b xs ↦ 1 + reads (if b then w else w + 1) xs) (reads_cons w)]
      simp [cost, probes_step, pow_succ, ← hits_add_misses a]
      ring

/-- For positive hit rate `p`, the mean number of reads is at most `w / p`.
The inequality with denominators cleared also covers an empty alphabet and zero hit rate. -/
theorem hits_mul_mass_reads_le (a : List (Option α)) (t w : ℕ) :
    hits a * mass a t (reads w) ≤ w * a.length ^ (t + 1) := by
  rw [mass_reads, ← hits_add_misses a]
  exact probes_le ..

variable [DecidableEq α]

/-- Indicator of a particular ordered output, allowing repeated entries. -/
def returns (ys : List α) (xs : List (Option α)) : ℕ :=
  if scan ys.length xs = some ys then 1 else 0

private theorem first_hit (a : List (Option α)) (t : ℕ) (y : α) (ys : List α) :
    mass a (t + 1) (returns (y :: ys)) =
      (a.filterMap id).count y * mass a t (returns ys) +
        misses a * mass a t (returns (y :: ys)) := by
  have hit (z : α) : (fun xs ↦ returns (y :: ys) (some z :: xs)) =
      (if z = y then returns ys else fun _ ↦ 0) := by
    funext xs
    by_cases h : z = y <;> simp [returns, scan, Option.map_eq_some_iff, h]
  rw [mass, sum_blocks, List.sum_map_eq_nsmul_single y]
  · rw [hit, ite_eq_left rfl, smul_eq_mul]
    rfl
  · intro z hz _
    rw [hit, ite_eq_right hz, mass_constant, Nat.mul_zero]

/-- Multiplicity of an ordered tuple among independent draws from the hit entries. -/
def tupleMultiplicity (a : List (Option α)) (ys : List α) : ℕ :=
  (ys.map fun y ↦ (a.filterMap id).count y).prod

/-- On success the output has the product law of the hits, even with unequal multiplicities.
The counting identity holds even when no tape succeeds. -/
theorem mass_returns (a : List (Option α)) (t : ℕ) (ys : List α) :
    mass a t (returns ys) * hits a ^ ys.length +
        shortfall t (hits a) (misses a) ys.length * tupleMultiplicity a ys =
      a.length ^ t * tupleMultiplicity a ys := by
  induction t generalizing ys with
  | zero =>
    cases ys with
    | nil => rfl
    | cons y ys => simp [mass, returns, scan, shortfall_zero]
  | succ t ih =>
    cases ys with
    | nil => simp [mass_eq_sum, returns, scan, tupleMultiplicity, shortfall]
    | cons y ys =>
      have step : tupleMultiplicity a (y :: ys) =
          (a.filterMap id).count y * tupleMultiplicity a ys := by simp [tupleMultiplicity]
      rw [first_hit, step, List.length_cons, shortfall_step, pow_succ]
      have full := ih (y :: ys)
      rw [step, List.length_cons, pow_succ] at full
      rw [pow_succ a.length]
      have eq := congrArg₂ (· + ·)
        (congrArg ((a.filterMap id).count y * hits a * ·) (ih ys))
        (congrArg (misses a * ·) full)
      rw [← hits_add_misses a] at eq ⊢
      ring_nf at eq ⊢
      exact eq

/-- Equal label counts give each supported tuple the same share of successful tapes.
The identity also holds when every tape fails. -/
theorem uniform_of_success (a : List (Option α)) (t : ℕ) (ys : List α)
    {m : ℕ} (balanced : ∀ y ∈ a.filterMap id, (a.filterMap id).count y = m)
    (supported : ∀ y ∈ ys, y ∈ a.filterMap id) :
    mass a t (returns ys) * (a.filterMap id).dedup.length ^ ys.length +
      mass a t (fail ys.length) = a.length ^ t := by
  have prod : tupleMultiplicity a ys = m ^ ys.length := by
    rw [tupleMultiplicity, List.map_congr_left (g := fun _ ↦ m)
      (fun y h ↦ balanced y (supported y h)), List.map_const', List.prod_replicate]
  have n : hits a = (a.filterMap id).dedup.length * m := by
    have h := List.sum_map_count_dedup_eq_length (a.filterMap id)
    rw [List.map_congr_left (g := fun _ ↦ m)
      (fun y h ↦ balanced y (List.mem_dedup.mp h)), List.map_const', List.sum_replicate,
      smul_eq_mul] at h
    exact h.symm
  have eq := mass_returns a t ys
  rw [← mass_fail, prod, n, mul_pow, ← Nat.mul_assoc, ← Nat.add_mul] at eq
  have pos : 0 < m ^ ys.length := by
    rw [← prod, tupleMultiplicity]
    exact Nat.pos_of_ne_zero (List.prod_ne_zero (by simpa [List.count_eq_zero] using supported))
  exact Nat.eq_of_mul_eq_mul_right pos eq

/-- Suppose every represented value has the same multiplicity and success has positive probability.
Given success within `t` blocks, each supported tuple of the requested length is equally likely. -/
theorem conditional_uniform (a : List (Option α)) (t : ℕ) (ys : List α)
    {m : ℕ} (balanced : ∀ y ∈ a.filterMap id, (a.filterMap id).count y = m)
    (supported : ∀ y ∈ ys, y ∈ a.filterMap id)
    (success : mass a t (fail ys.length) < a.length ^ t) :
    (mass a t (returns ys) : ℚ) / ↑(a.length ^ t - mass a t (fail ys.length)) =
      1 / ((a.filterMap id).dedup.length : ℚ) ^ ys.length := by
  have eq := Nat.eq_sub_of_add_eq (uniform_of_success a t ys balanced supported)
  have pos := Nat.sub_pos_of_lt success
  rw [← eq] at pos ⊢
  have tuples := Nat.pos_of_mul_pos_left pos
  apply (div_eq_div_iff (by exact_mod_cast pos.ne') (by exact_mod_cast tuples.ne')).mpr
  rw [one_mul, Nat.cast_mul, Nat.cast_pow]

end Probability.SharedPool
