/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import ArkLib.ProofSystem.Whir.Protocol.Level
public import ArkLib.ProofSystem.Whir.Security.Commit

/-!
# WHIR levels with overflow

The input code has `2 ^ n` coefficients per row. The prover extends the rows to `2 ^ p`
before the folds. In direct mode, the first challenge belongs to the first fold. In
randomized mode, a verifier challenge batches the input claim with a zero constraint for
every new coordinate. The low commitment and the clear high coefficients cover the supported prefix
of the folded row. The remaining entries are implicit zeros.

No instance uses overflow levels yet: the ACFY24 and binary-affine instances have no growth. They
are meant for an affine fold with positive growth, and only the randomized mode has a security
theorem for such a fold (see `PaddingMode.direct`).

The verifier samples the low part out of domain, then samples positions of the old word.
It subtracts the contribution of the high part from the folded claim and the column values.
A singleton position challenge implements fixed reads. As in an ordinary level, the batch
mode specifies a padded schedule, an exact schedule or a family indexed by the claim count.

## Main definitions

* `Whir.EvaluableWeight.zeroExtend` and `Whir.EvaluableWeight.restrictLow` preserve fast evaluation.
* `Whir.EvaluableWeight.coordinate` selects one padding entry.
* `Whir.LinearClaim.correct` subtracts the contribution of the high coefficients.
* `Whir.readOnlyRound` fixes the history type after splitting the commitment.
* `Whir.OverflowSpec`, `Whir.overflowStep`: a split commitment.

## Main statements

* `Whir.overflowStep_perfectlyComplete`: completeness of the transition.
* `Whir.LinearClaim.correct_iff` relates correction to restoring the high coefficients.
* `Whir.LinearClaim.correct_extend` shows that implicit zeros do not affect correction.
* `Whir.LinearClaim.correct_self` recovers the original claim at equal widths.
* `Whir.extendZero_interleavedWord`: padding preserves the encoded columns.

## References

* [Arnon, G., Chiesa, A., Fenzi, G., and Yogev, E., *WHIR: Reed–Solomon Proximity Testing
    with Super-Fast Verification*][ACFY24]
-/

@[expose] public section

namespace Whir

open Interactive Interactive.Choreo OracleComp PFunctor
open scoped Interactive.Choreo.ProtocolNotation ENNReal

/-! ## Working buffers -/

section Width

variable {F : Type} [Field F] {ι : Type} {a b n p D : ℕ}

/-- Increasing the row width preserves space for the same number of interleaved rows. -/
theorem width_le_of_le (k : ℕ) (h : n ≤ p) : 2 ^ (k + n) ≤ 2 ^ (k + p) :=
  Nat.pow_le_pow_right Nat.zero_lt_two (Nat.add_le_add_left h k)

/-- Copy the coefficients to a working buffer and fill the remaining entries with zero. The
definition needs no bound: when `b < a` it keeps the first `b` coefficients. -/
def extendZero (v : Fin a → F) (i : Fin b) : F :=
  if hi : i.val < a then v ⟨i.val, hi⟩ else 0

/-- The committed entries are unchanged by zero extension. -/
@[simp]
theorem extendZero_castLE (h : a ≤ b) (v : Fin a → F) (i : Fin a) :
    extendZero v (Fin.castLE h i) = v i := by
  exact dite_eq_left i.isLt

/-- Restriction and zero extension recover any vector supported on the first `a` entries. -/
theorem extendZero_restrict (h : a ≤ b) (v : Fin b → F)
    (hv : ∀ i : Fin b, a ≤ i.val → v i = 0) :
    extendZero (v ∘ Fin.castLE h) = v := by
  funext i
  unfold extendZero
  split
  · rfl
  · exact (hv i (by omega)).symm

/-- Only the unpadded entries contribute to the inner product. -/
theorem extendZero_sum (h : a ≤ b) (v : Fin a → F) (w : Fin b → F) :
    ∑ i, w i * extendZero v i = ∑ i, w (Fin.castLE h i) * v i := by
  symm
  refine Fintype.sum_of_injective _ (Fin.castLE_injective h) _ _ ?_ ?_
  · intro i hi
    have hn : ¬ i.val < a := fun hlt => hi ⟨⟨i.val, hlt⟩, rfl⟩
    simp [extendZero, hn]
  · intro i
    rw [extendZero_castLE]

/-- Zero extension multiplies the weight by the indicator that every new bit is zero. -/
def EvaluableWeight.zeroExtend (h : n ≤ p) (W : EvaluableWeight F n) : EvaluableWeight F p where
  table := extendZero W.table
  eval r :=
    let x := r ∘ Fin.cast (Nat.add_sub_of_le h)
    eqKernel (bitsOf 0) (fun i : Fin (p - n) => x (Fin.natAdd n i)) *
      W.eval (fun i => x (Fin.castAdd (p - n) i))
  eval_eq := by
    intro r
    suffices ∀ d (e : n + d = p),
        eqKernel (bitsOf 0) (fun i : Fin d => r (Fin.cast e (Fin.natAdd n i))) *
          W.eval (fun i => r (Fin.cast e (Fin.castAdd d i))) =
            tableEval (extendZero W.table) r from this _ (Nat.add_sub_of_le h)
    intro d e
    subst p
    simp only [Fin.cast_refl, W.eval_eq]
    let a := fun i : Fin n => r (Fin.castAdd d i)
    let b := fun i : Fin d => r (Fin.natAdd n i)
    have hr : Fin.append a b = r := by
      funext i
      refine Fin.addCases ?_ ?_ i
      · intro j; exact Fin.append_left ..
      · intro j; exact Fin.append_right ..
    conv => rhs; rw [← hr, ← tableEval_foldRows]
    have hf : foldRows a (extendZero (b := 2 ^ (n + d)) W.table) =
        fun i : Fin (2 ^ d) => if i = 0 then tableEval W.table a else 0 := by
      funext i
      by_cases hi : i = 0
      · subst i
        simp [foldRows, rows, extendZero]
      · have hpos : 1 ≤ i.val := Nat.one_le_iff_ne_zero.mpr (fun e => hi (Fin.ext e))
        have hn (j : Fin (2 ^ n)) : ¬ j.val + 2 ^ n * i.val < 2 ^ n := by
          have := Nat.mul_le_mul_left (2 ^ n) hpos
          omega
        simp [foldRows, rows, extendZero, hn, hi, tableEval]
    rw [hf]
    simp [tableEval, a, b]

/-- Restrict to the low entries by setting every higher input bit to zero. -/
def EvaluableWeight.restrictLow (h : n ≤ p) (W : EvaluableWeight F p) : EvaluableWeight F n where
  table := W.table ∘ Fin.castLE (Nat.pow_le_pow_right Nat.zero_lt_two h)
  eval r := W.eval (Fin.append r (bitsOf (n := p - n) 0) ∘ Fin.cast (Nat.add_sub_of_le h).symm)
  eval_eq := by
    intro r
    suffices ∀ d (e : n + d = p),
        W.eval (Fin.append r (bitsOf (n := d) 0) ∘ Fin.cast e.symm) =
          tableEval (W.table ∘ Fin.castLE (Nat.pow_le_pow_right Nat.zero_lt_two h)) r from
      this _ (Nat.add_sub_of_le h)
    intro d e
    subst p
    simp only [Fin.cast_refl, Function.comp_id, W.eval_eq, ← tableEval_foldRows,
      tableEval_bitsOf, foldRows, rows, Fin.val_zero, mul_zero, add_zero]
    rfl

/-- An individual padding constraint uses a single equality kernel. -/
def EvaluableWeight.coordinate (i : Fin (2 ^ n)) : EvaluableWeight F n where
  table j := if j = i then 1 else 0
  eval r := eqKernel (bitsOf i) r
  eval_eq r := by simp [tableEval]

/-- Remove the high coefficients from a claim and keep the evaluator for the low part. -/
def LinearClaim.correct (size : 2 ^ n + a ≤ 2 ^ p) (high : Fin a → F)
    (cl : LinearClaim F p) : LinearClaim F n :=
  ⟨cl.weight.restrictLow ((Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
      ((Nat.le_add_right _ _).trans size)),
    cl.value - ∑ i, cl.weight.eval (bitsOf (Fin.castLE size (Fin.natAdd (2 ^ n) i))) * high i⟩

/-- The corrected claim holds precisely when the restored message satisfies the original. -/
theorem LinearClaim.correct_iff (size : 2 ^ n + a ≤ 2 ^ p) (high : Fin a → F)
    (cl : LinearClaim F p) (w : Fin (2 ^ n) → F) :
    (cl.correct size high).Holds w ↔ cl.Holds (extendZero (Fin.append w high)) := by
  unfold Holds EvaluableWeight.inner
  rw [extendZero_sum size, Fin.sum_univ_add]
  simp only [correct, EvaluableWeight.restrictLow, Function.comp_apply, cl.weight.eval_eq,
    tableEval_bitsOf, Fin.append_left, Fin.append_right, eq_sub_iff_add_eq]
  rfl

/-- Summing over a zero-extended high part gives the same claim as summing over sent entries. -/
theorem LinearClaim.correct_extend (size : 2 ^ n + b ≤ 2 ^ p) (h : a ≤ b) (high : Fin a → F)
    (cl : LinearClaim F p) :
    cl.correct size (extendZero high) =
      cl.correct ((Nat.add_le_add_left h _).trans size) high := by
  unfold correct
  rw [extendZero_sum h]
  rfl

/-- At equal widths there is no high entry and correction leaves the claim unchanged. -/
theorem LinearClaim.correct_self (size : 2 ^ n + a ≤ 2 ^ n) (high : Fin a → F)
    (cl : LinearClaim F n) : cl.correct size high = cl := by
  have ha : a = 0 := by omega
  subst a
  have hw : cl.weight.restrictLow (le_refl n) = cl.weight := by
    apply EvaluableWeight.ext
    · rfl
    · funext r
      rw [EvaluableWeight.eval_eq, cl.weight.eval_eq]
      rfl
  simp [correct, hw]

/-- Extending the interleaved table by zeros extends each row by zeros. -/
theorem rows_extendZero (k : ℕ) (m : Fin (2 ^ (k + n)) → F) (u : Fin (2 ^ k)) :
    rows k (extendZero (b := 2 ^ (k + p)) m) u = extendZero (rows k m u) := by
  funext w
  by_cases hw : w.val < 2 ^ n
  · have ht := row_index_lt u (⟨w.val, hw⟩ : Fin (2 ^ n))
    simp only [rows, extendZero, dite_eq_left hw, dite_eq_left ht]
  · have ht : ¬ u.val + 2 ^ k * w.val < 2 ^ (k + n) := by
      rw [pow_add, not_lt]
      exact (Nat.mul_le_mul_left _ (le_of_not_gt hw)).trans (Nat.le_add_left _ _)
    simp only [rows, extendZero, dite_eq_right hw, dite_eq_right ht]

/-- A row support bound on a committed message also holds in the working buffer. -/
theorem extendZero_support {k : ℕ} (m : Fin (2 ^ (k + n)) → F) (hm : RowsSupportLT k D m) :
    RowsSupportLT k D (extendZero (b := 2 ^ (k + p)) m) := by
  intro u w hw
  rw [rows_extendZero]
  unfold extendZero
  split
  · exact hm u _ hw
  · rfl

/-- Row encodings compatible with zero extension give the same interleaved oracle. -/
theorem extendZero_interleavedWord (C : EvaluableCode F n ι) (W : EvaluableCode F p ι)
    (hc : ∀ u, W.enc (extendZero u) = C.enc u) (k : ℕ) (m : Fin (2 ^ (k + n)) → F) :
    W.interleavedWord k (extendZero m) = C.interleavedWord k m := by
  funext x u
  unfold EvaluableCode.interleavedWord
  rw [rows_extendZero, hc]

/-- The monomial encoding is unchanged when its coefficient table gains trailing zeros. -/
theorem extendZero_monomial (h : n ≤ p) (dom : ι ↪ F) (m : Fin (2 ^ n) → F) :
    (ProductEncoding.monomial dom p).toEvaluableCode.enc (extendZero m) =
      (ProductEncoding.monomial dom n).toEvaluableCode.enc m := by
  funext x
  rw [ProductEncoding.monomial_enc_apply, ProductEncoding.monomial_enc_apply]
  simp_rw [mul_comm _ (dom x ^ _)]
  exact extendZero_sum (Nat.pow_le_pow_right Nat.zero_lt_two h) m fun i => dom x ^ i.val

/-- After the last fold, the single row's support is the support of the coefficient table. -/
theorem support_zero_rows (m : Fin (2 ^ p) → F)
    (hm : RowsSupportLT 0 D (castMsg (Nat.zero_add _).symm m)) :
    ∀ i : Fin (2 ^ p), D ≤ i.val → m i = 0 := by
  intro i hi
  have h := hm 0 i hi
  simp only [rows, castMsg, Fin.val_zero, pow_zero, one_mul, zero_add] at h
  exact h

/-- Trimming supported interleaved rows and padding again preserves the message. -/
theorem extendZero_rows_restrict (h : n ≤ p) (k : ℕ) (v : Fin (2 ^ (k + p)) → F)
    (hv : RowsSupportLT k (2 ^ n) v) :
    extendZero (v ∘ Fin.castLE (width_le_of_le k h)) = v := by
  apply extendZero_restrict
  intro i hi
  have hp : 0 < 2 ^ k := by positivity
  have lt : i.val < 2 ^ k * 2 ^ p := lt_of_lt_of_eq i.isLt (pow_add _ _ _)
  rw [pow_add] at hi
  let u : Fin (2 ^ k) := ⟨i.val % 2 ^ k, Nat.mod_lt _ hp⟩
  let w : Fin (2 ^ p) := ⟨i.val / 2 ^ k, (Nat.div_lt_iff_lt_mul hp).mpr (by
    rw [Nat.mul_comm]; exact lt)⟩
  have hw : 2 ^ n ≤ w.val := (Nat.le_div_iff_mul_le hp).mpr (by rw [Nat.mul_comm]; exact hi)
  have he : (⟨u.val + 2 ^ k * w.val, row_index_lt u w⟩ : Fin (2 ^ (k + p))) = i :=
    Fin.ext (Nat.mod_add_div _ _)
  exact he ▸ (show v ⟨_, row_index_lt u w⟩ = 0 from hv u w hw)

/-- Padding the supported prefix of the last row gives a supported working message. -/
theorem extendZero_last (v : Fin a → F) :
    RowsSupportLT 0 a (castMsg (Nat.zero_add _).symm (extendZero (b := 2 ^ p) v)) := by
  intro u i hi
  simp [rows, castMsg, extendZero, not_lt.mpr hi]

end Width

/-! ## Overflow commitments -/

section Overflow

variable {F : Type} [Field F] {ι ι' : Type} {n k k' c' ℓ : ℕ}
  {C₀ : EvaluableCode F n ι} {C' : EvaluableCode F c' ι'}

/-- Direct folding restricts the backward search. Randomized folding checks padding first. -/
inductive PaddingMode
  /-- Start immediately with the zero-extended input claim. The verifier does not check the
  padding, so `OverflowSecurity.lift` asks for `SupportedLift` at partial width. The affine folds
  can fail it (see `CloseSpec.ℓ` and `ArkLibTest.ProofSystem.Whir.Protocol.Overflow`); use
  `randomized` with an affine fold. -/
  | direct
  /-- Batch the input claim with the zero constraints on the padding. -/
  | randomized
  deriving DecidableEq

/-- An overflow level works in rows of size `2 ^ p` and transmits exactly `ℓ` coefficients
beyond the new message. The old commitment only uses the first `2 ^ n` entries per row. -/
structure OverflowSpec (F : Type) [Field F] {ι ι' : Type} (k k' ℓ : ℕ) {n c' : ℕ}
    (C₀ : EvaluableCode F n ι) (C' : EvaluableCode F c' ι') : Type 1 where
  /-- How the verifier enforces the original support. -/
  padding : PaddingMode := .randomized
  /-- Bits per working row. -/
  p : ℕ
  /-- Old rows fit before folding. -/
  width : n ≤ p
  /-- The low part and all transmitted high entries fit after folding. -/
  size : 2 ^ (k' + c') + ℓ ≤ 2 ^ p
  /-- The folding round on working rows. -/
  R : FoldingRound F ι p
  /-- The encoding of working rows. -/
  E : ProductEncoding F p ι
  /-- Challenge type for sampling the low message. -/
  OodChal : Type
  /-- Index type for the answers. -/
  OodIdx : Type
  /-- The sampler on the low message. -/
  ood : OutOfDomainSample F (k' + c') OodChal OodIdx
  /-- Order of answers to each draw. -/
  oodIdx : List OodIdx
  /-- Sampling mode for the low message. -/
  oodMode : OodMode
  /-- Challenge type for sampling the old word. Use `Unit` for fixed reads. -/
  PosChal : Type
  /-- The sampler for the old word. -/
  sampler : PositionSampler ι PosChal
  /-- Query order for each draw. -/
  order : PositionOrder sampler
  /-- Whether the prover announces the corrected symbols. -/
  replyMode : ReplyMode
  /-- The batching seed type. -/
  BatchChal : Type
  /-- Schedule for the folded claim, sample answers and corrected columns. -/
  batchMode : BatchMode F BatchChal
  /-- Finite out-of-domain challenge space. -/
  [finiteOod : Fintype OodChal]
  /-- Finite set of answer indices. -/
  [finiteIdx : Fintype OodIdx]
  /-- Finite position challenge space. -/
  [finitePos : Fintype PosChal]
  /-- Finite seed space. -/
  [finiteBatch : Fintype BatchChal]

attribute [instance] OverflowSpec.finiteBatch OverflowSpec.finiteOod OverflowSpec.finiteIdx
  OverflowSpec.finitePos

variable (L : OverflowSpec F k k' ℓ C₀ C')

/-- Pad the committed message before folding. The row bits are the low bits of each index. -/
def OverflowSpec.pad (m : Fin (2 ^ (k + n)) → F) : Fin (2 ^ (k + L.p)) → F :=
  extendZero m

/-- Restrict an extracted message to the committed width. -/
def OverflowSpec.trim (v : Fin (2 ^ (k + L.p)) → F) : Fin (2 ^ (k + n)) → F :=
  v ∘ Fin.castLE (width_le_of_le k L.width)

/-- Index of an entry of the working message outside the original rows. -/
def OverflowSpec.extra (i : Fin (2 ^ (k + L.p) - 2 ^ (k + n))) : Fin (2 ^ (k + L.p)) :=
  ⟨2 ^ (k + n) + i.val, by omega⟩

/-- Enforce zero padding even for a dishonest prover. The first claim uses the zero-extended
input weight. The remaining claims each check one coordinate of the working message. -/
def OverflowSpec.padClaims (cl : LinearClaim F (k + n)) :
    Fin (2 ^ (k + L.p) - 2 ^ (k + n) + 1) → LinearClaim F (k + L.p) :=
  Fin.cons ⟨cl.weight.zeroExtend (Nat.add_le_add_left L.width k), cl.value⟩ fun i =>
    ⟨.coordinate (L.extra i), 0⟩

/-- Batch the original claim and the padding constraints before any fold challenge. -/
def OverflowSpec.padBatch :=
  BatchSchedule.power F (2 ^ (k + L.p) - 2 ^ (k + n) + 1)

/-- Satisfying the padding constraints is equivalent to being the extension of a witness. -/
theorem OverflowSpec.padClaims_iff (cl : LinearClaim F (k + n))
    (v : Fin (2 ^ (k + L.p)) → F) :
    (∀ i, (L.padClaims cl i).Holds v) ↔ cl.Holds (L.trim v) ∧ L.pad (L.trim v) = v := by
  simp only [Fin.forall_fin_succ, padClaims, Fin.cons_zero, Fin.cons_succ,
    LinearClaim.Holds, EvaluableWeight.inner, EvaluableWeight.zeroExtend,
    EvaluableWeight.coordinate]
  have he : ∑ i, extendZero cl.weight.table i * v i =
      ∑ i, cl.weight.table i * L.trim v i := by
    simp only [mul_comm _ (v _), trim, Function.comp_apply]
    rw [extendZero_sum]
  rw [he]
  simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  refine and_congr_right fun _ => ⟨fun h => extendZero_restrict _ _ ?_, fun h i => ?_⟩
  · intro i hi
    exact (show L.extra ⟨i.val - 2 ^ (k + n), by omega⟩ = i from
      Fin.ext (Nat.add_sub_of_le hi)) ▸ h ⟨i.val - 2 ^ (k + n), by omega⟩
  · have hi := congrFun h (L.extra i)
    simpa [pad, extendZero, extra] using hi.symm

/-- The prefix transmitted by the split commitment, including the clear high coefficients. -/
def OverflowSpec.buffer (m : Fin (2 ^ L.p) → F) : Fin (2 ^ (k' + c') + ℓ) → F :=
  m ∘ Fin.castLE L.size

/-- Restore the working message from the low witness, clear coefficients and implicit zeros. -/
def OverflowSpec.rejoin (w : Fin (2 ^ (k' + c')) → F) (high : Fin ℓ → F) : Fin (2 ^ L.p) → F :=
  extendZero (Fin.append w high)

/-- The split commitment recovers any folded message supported on the transmitted prefix. -/
theorem OverflowSpec.rejoin_buffer (m : Fin (2 ^ L.p) → F)
    (hm : ∀ i : Fin (2 ^ L.p), 2 ^ (k' + c') + ℓ ≤ i.val → m i = 0) :
    L.rejoin (lowPart (L.buffer m)) (highPart (L.buffer m)) = m := by
  rw [rejoin, append_lowPart_highPart]
  exact extendZero_restrict _ _ hm

/-- Subtract the clear coefficients' contribution and restrict the weight to the low indices. -/
def OverflowSpec.correct (high : Fin ℓ → F) (cl : LinearClaim F L.p) : LinearClaim F (k' + c') :=
  cl.correct L.size high

/-- A corrected claim holds on the low witness exactly when the original holds on the buffer. -/
theorem OverflowSpec.correct_iff (high : Fin ℓ → F) (cl : LinearClaim F L.p)
    (w : Fin (2 ^ (k' + c')) → F) :
    (L.correct high cl).Holds w ↔ cl.Holds (L.rejoin w high) :=
  cl.correct_iff L.size high w

/-- The restriction of the working code to the low part. -/
def OverflowSpec.lowCode : EvaluableCode F (k' + c') ι :=
  ⟨fun y => (L.E.toEvaluableCode.colWeight y).restrictLow
    ((Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp ((Nat.le_add_right _ _).trans L.size))⟩

/-- The corrected value at one position of the old word. -/
def OverflowSpec.value (fs : FoldStmt L.R L.p) (high : Fin ℓ → F)
    (y : ι) (col : Fin (2 ^ k) → F) : F :=
  (L.correct high ⟨L.E.toEvaluableCode.colWeight y, L.R.foldList (L.E.dom y) fs.history col⟩).value

/-- Checking a corrected symbol checks the whole folded column after rejoining. -/
theorem OverflowSpec.value_iff (fs : FoldStmt L.R L.p) (high : Fin ℓ → F)
    (w : Fin (2 ^ (k' + c')) → F) (y : ι) (col : Fin (2 ^ k) → F) :
    L.lowCode.enc w y = L.value fs high y col ↔
      L.E.toEvaluableCode.enc (L.rejoin w high) y = L.R.foldList (L.E.dom y) fs.history col :=
  L.correct_iff high ⟨L.E.toEvaluableCode.colWeight y, _⟩ w

/-- Claims for all sampled columns, in query order. -/
def OverflowSpec.claims (fs : FoldStmt L.R L.p) (high : Fin ℓ → F) (pos : List ι)
    (cols : Fin pos.length → Fin (2 ^ k) → F) : List (LinearClaim F (k' + c')) :=
  List.ofFn fun i => ⟨L.lowCode.colWeight (pos.get i), L.value fs high (pos.get i) (cols i)⟩

/-- All corrected read claims hold exactly when the sampled symbols agree. -/
theorem OverflowSpec.claims_iff (fs : FoldStmt L.R L.p) (high : Fin ℓ → F) (pos : List ι)
    (f : ι → Fin (2 ^ k) → F) (w : Fin (2 ^ (k' + c')) → F) :
    AllHold (L.claims fs high pos (f ∘ pos.get)) w ↔
      ∀ y ∈ pos, L.lowCode.enc w y = L.value fs high y (f y) := by
  simp only [claims, AllHold, List.mem_ofFn, forall_exists_index, forall_apply_eq_imp_iff]
  exact ⟨fun h y hy => by obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hy; exact h i,
    fun h i => h _ (List.get_mem _ _)⟩

/-- Pad the witness and pass the claim and oracle through unchanged. The next stage,
`prepareFold`, extends the claim or batches it with the padding constraints. -/
def overflowPad : OracleScript (LinearClaim F (k + n)) (wordSlot F ι k).bundle
    (LinearClaim F (k + n)) (wordSlot F ι k).bundle OracleProtocolSpec.done
    (Fin (2 ^ (k + n)) → F) (Fin (2 ^ (k + L.p)) → F) :=
  protocol
    input cl, oracles o, witness m
    output cl, oracles o, witness L.pad m

/-- Restrict the folded witness to the supported prefix before splitting the commitment. -/
def overflowBuffer : OracleScript (FoldStmt L.R L.p) (wordSlot F ι k).bundle (FoldStmt L.R L.p)
    (wordSlot F ι k).bundle OracleProtocolSpec.done
    (Fin (2 ^ L.p) → F) (Fin (2 ^ (k' + c') + ℓ) → F) :=
  protocol
    input fs, oracles o, witness w
    output fs, oracles o, witness L.buffer w

/-- The low read phase has no folding challenges. Its history stays empty. This fixed
round gives the shared read statement a unit challenge type at any low width. -/
def readOnlyRound (F ι : Type) [Field F] (c : ℕ) : FoldingRound F ι c where
  PreChal := Unit
  Chal := Unit
  Msg := Unit
  foldColumn _ _ _ := partialEvalLow 0
  foldMessage _ _ := partialEvalLow 0
  honestMsg _ _ _ := ()
  updateClaim _ _ _ cl := ⟨cl.weight.partialEvalLow 0, cl.value⟩
  claimDegree := 0
  growth := 0
  loss := 0
  rowDegreeStrict _ := false
  exceptional _ _ _ _ _ := False

/-- The sample claims start with the folded claim corrected for the transmitted high part. -/
def OverflowSpec.start (fs : FoldStmt L.R L.p) (high : Fin ℓ → F) :
    FoldStmt (readOnlyRound F ι (k' + c')) (k' + c') :=
  ⟨L.correct high fs.claim, []⟩

variable [DecidableEq F]

/-- Read the sampled old columns and compare optional replies with the corrected symbols. -/
def overflowRead (fs : FoldStmt L.R L.p) (high : Fin ℓ → F) :
    OracleScript (ReadStmt (readOnlyRound F ι (k' + c'))) (readOracles F ι ι' k k')
      (ReadStmt (readOnlyRound F ι (k' + c')))
      (readOracles F ι ι' k k') readSpec (Fin (2 ^ (k' + c')) → F) (Fin (2 ^ (k' + c')) → F) :=
  protocol
    input st, oracles o
    verifier runs cols := VerifierComp.ofFn st.positions.length fun i =>
      VerifierComp.query ((OracleMap.fst (wordSlot F ι k).bundle _).comp o) (st.positions.get i)
    verifier runs _ := checkAnnounced st.expected
      (List.ofFn fun i => L.value fs high (st.positions.get i) (cols i))
    output ⟨st.history, st.positions, st.expected,
      st.claims ++ L.claims fs high st.positions cols⟩, oracles o

/-- The read stage appends exactly the corrected claims and keeps both oracles. -/
theorem eval_overflowRead (fs : FoldStmt L.R L.p) (high : Fin ℓ → F)
    (st : ReadStmt (readOnlyRound F ι (k' + c'))) (o : (readOracles F ι ι' k k').Data) :
    (overflowRead L fs high st).eval o ⟨⟩ =
      (announcedChecks st.expected (List.ofFn fun i =>
        L.value fs high (st.positions.get i) (o.1 (st.positions.get i))),
        ⟨st.history, st.positions, st.expected,
          st.claims ++ L.claims fs high st.positions (o.1 ∘ st.positions.get)⟩, o) := by
  simp only [overflowRead, withInputOracles, Choreo.eval, VerifierComp.eval_monadBind]
  rw [VerifierComp.eval_ofFn_of_checks_eq_nil _ _ _ fun _ => rfl]
  simp only [VerifierComp.eval_query, VerifierComp.eval_monadPure, eval_checkAnnounced,
    List.nil_append, List.append_nil]
  rfl

/-- Direct mode has no padding challenge. -/
def paddingSpec (F : Type) : PaddingMode → OracleProtocolSpec
  | .direct => .done
  | .randomized => batchSeedSpec F

/-- The padding stage requires at most one field draw. -/
instance paddingSpec.hasUniformChallenges [SampleableType F] :
    (mode : PaddingMode) → HasUniformChallenges (paddingSpec F mode)
  | .direct => HasUniformChallenges.done
  | .randomized => inferInstanceAs (HasUniformChallenges (batchSeedSpec F))

/-- The claim passed to the fold loop, determined by the padding transcript. -/
def OverflowSpec.initial (cl : LinearClaim F (k + n)) :
    (mode : PaddingMode) → OracleTranscript (paddingSpec F mode) → LinearClaim F (k + L.p)
  | .direct, _ => L.padClaims cl 0
  | .randomized, t => LinearClaim.combine (L.padBatch.coeffs t.1) (L.padClaims cl)

/-- Either extend just the weight or combine it with all padding checks. -/
def prepareFold : (mode : PaddingMode) →
    OracleScript (LinearClaim F (k + n)) (wordSlot F ι k).bundle
      (LinearClaim F (k + L.p)) (wordSlot F ι k).bundle (paddingSpec F mode)
      (Fin (2 ^ (k + L.p)) → F) (Fin (2 ^ (k + L.p)) → F)
  | .direct =>
    protocol
      input cl, oracles o
      output L.padClaims cl 0, oracles o
  | .randomized =>
    protocol
      input cl
      run fun cl => batchSeed L.padBatch (L.padClaims cl)

omit [DecidableEq F] in
/-- Preparation changes only the input claim. -/
theorem eval_prepareFold (mode : PaddingMode) (cl : LinearClaim F (k + n))
    (o : (wordSlot F ι k).bundle.Data) (t : OracleTranscript (paddingSpec F mode)) :
    (prepareFold L mode cl).eval o t = ([], L.initial cl mode t, o) := by
  cases mode <;> rfl

omit [DecidableEq F] in
/-- With no padding draw, the verifier uses the zero-extended input weight. -/
private theorem prepareDirect_honest (cl : LinearClaim F (k + n))
    (o : (wordSlot F ι k).bundle.Data) (m : Fin (2 ^ (k + L.p)) → F)
    (ha : (L.padClaims cl 0).Holds m) :
    ∀ a ∈ support (jointRun (p := OracleProtocolSpec.done) (prepareFold L .direct) cl o m),
      a.2.2 = some a.2.1.1 ∧ a.2.1.1.1.Holds a.2.1.2 ∧ a.2.1.1.2 = o ∧ a.2.1.2 = m := by
  intro a h
  simp only [jointRun, prepareFold, withInputOracles, jointRunAux_finish,
    mem_support_pure_iff] at h
  subst a
  exact ⟨rfl, ha, rfl, rfl⟩

omit [DecidableEq F] in
/-- The claim presented to the first fold holds on the honest zero extension. -/
private theorem prepareFold_honest (mode : PaddingMode) (cl : LinearClaim F (k + n))
    (o : (wordSlot F ι k).bundle.Data) (m : Fin (2 ^ (k + L.p)) → F) :
    PerfectlyComplete (prepareFold L mode)
      {x | x = ((cl, o), m) ∧ ∀ i, (L.padClaims cl i).Holds m}
      {x | x.1.1.Holds x.2 ∧ x.1.2 = o ∧ x.2 = m} := by
  rintro ⟨s, f⟩ v ⟨h, ha⟩
  cases h
  cases mode with
  | randomized =>
    intro a ha'
    obtain ⟨hok, hh, _, hi⟩ := batchSeed_perfectlyComplete (O := (wordSlot F ι k).bundle)
      L.padBatch (fun _ f v => f = o ∧ v = m) (L.padClaims cl, o) m ⟨ha, rfl, rfl⟩ a ha'
    exact ⟨hok, hh, hi⟩
  | direct =>
    exact prepareDirect_honest L cl o m (ha 0)

/-- The low commitment precedes both the out-of-domain and position challenges. -/
abbrev overflowSpec : OracleProtocolSpec :=
  FreeM.append OracleProtocolSpec.done fun _ =>
  FreeM.append (paddingSpec F L.padding) fun _ =>
  FreeM.append (foldLoopSpec L.R k) fun _ =>
  FreeM.append OracleProtocolSpec.done fun _ =>
  FreeM.append (commitOverflowSpec F ι' k' ℓ) fun _ =>
  FreeM.append (oodStageSpec F L.OodChal L.oodIdx.length L.oodMode) fun _ =>
  FreeM.append (positionsSpec L.PosChal) fun _ =>
  FreeM.append (replyStageSpec F L.replyMode) fun _ =>
  FreeM.append readSpec fun _ =>
  batchStageSpec L.BatchChal

/-- Uniform sampling of all challenges of an overflow transition. -/
instance overflowSpec.hasUniformChallenges [SampleableType F] [SampleableType L.R.PreChal]
    [SampleableType L.R.Chal] [SampleableType L.BatchChal] [SampleableType L.OodChal]
    [SampleableType L.PosChal] : HasUniformChallenges (overflowSpec L) :=
  @HasUniformChallenges.append _ _ inferInstance fun _ =>
  @HasUniformChallenges.append _ _ inferInstance fun _ =>
  @HasUniformChallenges.append _ _ inferInstance fun _ =>
  @HasUniformChallenges.append _ _ inferInstance fun _ =>
  @HasUniformChallenges.append _ _ inferInstance fun _ =>
  @HasUniformChallenges.append _ _ inferInstance fun _ =>
  @HasUniformChallenges.append _ _ inferInstance fun _ =>
  @HasUniformChallenges.append _ _ inferInstance fun _ =>
  @HasUniformChallenges.append _ _ inferInstance fun _ => inferInstance

/-- Pad, fold, commit the low part, reveal the high part, sample and batch corrected claims. -/
def overflowStep : OracleScript (LinearClaim F (k + n)) (wordSlot F ι k).bundle
    (LinearClaim F (k' + c')) (wordSlot F ι' k').bundle (overflowSpec L)
    (Fin (2 ^ (k + n)) → F) (Fin (2 ^ (k' + c')) → F) :=
  protocol
    input cl
    run cl ← overflowPad L
    run cb ← prepareFold L L.padding
    run fs ← fun cb => foldLoop L.R k ⟨cb, []⟩
    run fs ← overflowBuffer L
    run pair ← commitOverflow C' k' ℓ
    run st ← fun y => oodStage L.ood L.oodIdx L.oodMode (L.start y.1 y.2)
    run sp ← positions L.order
    run rs ← replyStage L.lowCode L.replyMode
    run ss ← overflowRead L pair.1 pair.2
    run batchStage L.batchMode

/-- Honest extension preserves the old encoding, growth fits in the sent prefix, and the
next level and batching schedule have room for all low coefficients and claims. -/
structure OverflowComplete (D D' : ℕ) : Prop where
  /-- The working encoding agrees with the committed encoding on padded rows. -/
  encoding : ∀ u, L.E.toEvaluableCode.enc (extendZero u) = C₀.enc u
  /-- Completeness of each working fold. -/
  complete : ∀ j, L.R.Complete L.E j
  /-- The prover transmits every possibly nonzero coefficient. -/
  headroom : D + k * L.R.growth ≤ 2 ^ (k' + c') + ℓ
  /-- The low part of a supported folded message fits the next stage. -/
  rows : ∀ m : Fin (2 ^ L.p) → F,
    RowsSupportLT 0 (D + k * L.R.growth) (castMsg (Nat.zero_add _).symm m) →
      RowsSupportLT k' D' (lowPart (L.buffer m))
  /-- The schedule has room for every possible draw. -/
  arity : ∀ ch, L.batchMode.Fits
    (1 + L.oodMode.samples * L.oodIdx.length + (L.order.order ch).length)

omit [DecidableEq F] in
/-- Reindexing the prover's buffer preserves the statement and the oracle. -/
private theorem overflowBuffer_honest (fs : FoldStmt L.R L.p) (f : (wordSlot F ι k).bundle.Data)
    (m : Fin (2 ^ L.p) → F) :
    PerfectlyComplete (overflowBuffer L) {x | x = ((fs, f), m)}
      {x | x = ((fs, f), L.buffer m)} := by
  rintro ⟨s, o⟩ w h a ha
  cases h
  simp only [jointRun, overflowBuffer, withInputOracles, jointRunAux_proverUpdate,
    liftUnif_pure, pure_bind, jointRunAux_finish, mem_support_pure_iff] at ha
  subst a
  exact ⟨rfl, rfl⟩

omit [DecidableEq F] in
/-- The prover starts the working folds with a zero-extended message. -/
private theorem overflowPad_honest (cl : LinearClaim F (k + n)) (f : (wordSlot F ι k).bundle.Data)
    (m : Fin (2 ^ (k + n)) → F) :
    PerfectlyComplete (overflowPad L) {x | x = ((cl, f), m)}
      {x | x = ((cl, f), L.pad m)} := by
  rintro ⟨s, o⟩ w h a ha
  cases h
  simp only [jointRun, overflowPad, withInputOracles, jointRunAux_proverUpdate,
    liftUnif_pure, pure_bind, jointRunAux_finish, mem_support_pure_iff] at ha
  subst a
  exact ⟨rfl, rfl⟩

/-- Honest replies match the corrected symbols, and every queried column adds a true claim. -/
private theorem overflowRead_honest (fs : FoldStmt L.R L.p) (high : Fin ℓ → F)
    (st : ReadStmt (readOnlyRound F ι (k' + c'))) (o : (readOracles F ι ι' k k').Data)
    (w : Fin (2 ^ (k' + c')) → F)
    (hc : ∀ y, L.lowCode.enc w y = L.value fs high y (o.1 y))
    (ha : ∀ syms, st.expected = some syms → syms = st.positions.map (L.lowCode.enc w)) :
    PerfectlyComplete (overflowRead L fs high) {x | x = ((st, o), w) ∧ AllHold st.claims w}
      {x | AllHold x.1.1.claims w ∧ x.1.1.claims.length = st.claims.length + st.positions.length ∧
        x.1.2 = o ∧ x.2 = w} := by
  rintro ⟨s, d⟩ v ⟨h, hv⟩ obs ho
  cases h
  have he := eval_overflowRead L fs high st o
  have heq : (List.ofFn fun i => L.value fs high (st.positions.get i)
      (o.1 (st.positions.get i))) = st.positions.map (L.lowCode.enc w) := by
    simp_rw [← hc]
    exact List.ofFn_getElem_eq_map _ _
  have hok : AnnouncedOk st.expected (st.positions.map (L.lowCode.enc w)) := by
    cases h : st.expected with
    | none => trivial
    | some syms => exact ha _ h
  have hall : (announcedChecks st.expected (st.positions.map (L.lowCode.enc w))).all
      VerifierCheck.holds = true := by
    rw [announcedChecks_all_holds, decide_eq_true hok]
  rw [heq] at he
  simp only [overflowRead, withInputOracles, Choreo.eval, Prod.mk.injEq] at he
  simp only [jointRun, overflowRead, withInputOracles, jointRunAux_finish, mem_support_pure_iff]
    at ho
  subst obs
  rw [he.1, he.2.1]
  refine ⟨?_, (allHold_append _ _ _).mpr ⟨hv, ?_⟩, ?_, rfl, rfl⟩
  · rw [hall]
    rfl
  · exact (L.claims_iff _ _ _ _ _).mpr fun y _ => hc y
  · simp [OverflowSpec.claims]

/-- A supported working message splits and rejoins without loss. Every sample and reply then
certifies the corresponding low claim on the next committed word. -/
theorem overflowStep_perfectlyComplete {D D' : ℕ} (h : OverflowComplete L D D') :
    PerfectlyComplete (overflowStep L) (honestRel C₀ k D) (honestRel C' k' D') := by
  rintro ⟨cl, o⟩ m ⟨hc, hr, ho⟩
  refine PerfectlyComplete.bind_at (overflowPad_honest L cl o m) rfl ?_
  rintro s a v he
  cases he
  have htrim : L.trim (L.pad m) = m := by
    funext i
    exact extendZero_castLE _ _ _
  refine PerfectlyComplete.bind_at (prepareFold_honest L L.padding cl o (L.pad m))
    ⟨rfl, (L.padClaims_iff cl (L.pad m)).mpr (by rw [htrim]; exact ⟨hc, rfl⟩)⟩ ?_
  rintro cb a v ⟨hcb, rfl, rfl⟩
  refine PerfectlyComplete.bind_at
      (foldLoop_consistent_perfectlyComplete (B := (wordSlot F ι k).bundle)
    L.R L.E h.complete k D (h.headroom.trans L.size) id (fun _ _ _ => True)) (x := ⟨cb, []⟩)
    ⟨hcb, extendZero_support m hr, rfl, ?_, trivial⟩ ?_
  · exact ho.trans (extendZero_interleavedWord _ _ h.encoding k m).symm
  rintro fs f w ⟨hcl, hw, -, hf, -⟩
  have hre := L.rejoin_buffer w (fun i hi => support_zero_rows w hw i (h.headroom.trans hi))
  refine PerfectlyComplete.bind_at (overflowBuffer_honest L fs f w) rfl ?_
  rintro s a v he
  cases he
  refine PerfectlyComplete.bind_at (commitOverflow_perfectlyComplete (B := (wordSlot F ι k).bundle)
    C' k' ℓ (fun x d v => x = fs ∧ d = f ∧ v = L.buffer w)) ⟨rfl, rfl, rfl⟩ ?_
  rintro ⟨s, high⟩ ⟨a, g⟩ v ⟨buf, ⟨hs, ha, hb⟩, hg, hh, hv⟩
  dsimp only at hs ha hb hg hh hv
  subst s a buf high v
  let low := lowPart (L.buffer w)
  let hi := highPart (L.buffer w)
  refine PerfectlyComplete.bind_at
      (oodStage_perfectlyComplete (B := readOracles F ι ι' k k') L.ood L.oodIdx
    L.oodMode (L.start fs hi) (f, g) low) ⟨rfl, (L.correct_iff _ _ _).mpr ?_⟩ ?_
  · exact hre.symm ▸ hcl
  rintro st d v ⟨hhold, hlen, -, hd, hv⟩
  dsimp only at hd hv hhold hlen
  subst d v
  refine PerfectlyComplete.bind_at
      (positions_perfectlyComplete (B := readOracles F ι ι' k k') L.order
    (fun x d v => x = st ∧ d = (f, g) ∧ v = low)) ⟨rfl, rfl, rfl⟩ ?_
  rintro ⟨st', pos⟩ d v ⟨⟨hs, hd, hv⟩, ch, hpos⟩
  dsimp only at hs hd hv hpos
  subst st' d v pos
  refine PerfectlyComplete.bind_at
      (replyStage_perfectlyComplete (B := readOracles F ι ι' k k') L.lowCode L.replyMode
    st (L.order.order ch) (f, g) low) rfl ?_
  rintro rs d v ⟨heq, hpos, -, hann, hd, hv⟩
  dsimp only at hd hv heq hpos hann
  subst d v
  refine PerfectlyComplete.bind_at (overflowRead_honest L fs hi rs (f, g) low ?_ hann)
    ⟨rfl, by rw [heq]; exact hhold⟩ ?_
  · intro y
    apply (L.value_iff _ _ _ _ _).mpr
    rw [show L.rejoin low hi = w from hre]
    exact (hf y).symm
  rintro ss d v ⟨hcls, hcount, hd, hv⟩
  dsimp only at hcount hcls hd hv
  subst d v
  have ha : L.batchMode.Fits ss.claims.length := by
    rw [hcount, heq, hpos, hlen]
    exact h.arity ch
  exact batchStage_perfectlyComplete (Bo := (wordSlot F ι k).bundle)
    (R := readOnlyRound F ι (k' + c')) (k' := k') C' D' L.batchMode (ss, (f, g)) low
    ⟨hcls, ha, h.rows w hw, hg⟩

end Overflow

end Whir
