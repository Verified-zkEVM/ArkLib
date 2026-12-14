/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import ArkLib.ProofSystem.Whir.Protocol.LevelSecurity

/-!
# WHIR levels with overflow

The input code has `2 ^ n` coefficients per row. The prover extends the rows to `2 ^ p`
before the folds. A verifier challenge batches the input claim with a zero constraint for
every new coordinate, ruling out spurious witnesses in the larger code up to the batching
error. The low commitment and the clear high coefficients cover the supported prefix of
the folded row. The remaining entries are implicit zeros.

The verifier samples the low part out of domain, then samples positions of the old word.
It subtracts the contribution of the high part from the folded claim and the column values.
A singleton position challenge implements fixed reads.

## Main definitions

* `Whir.OverflowSpec`, `Whir.overflowStep`: a split commitment.
* `Whir.OverflowSecurity`, `Whir.overflowRbrError`: hypotheses and node errors.
* `Whir.overflowStepKnowledgeStateFunction`, `Whir.overflowExtract`: working-width extraction.

## Main statements

* `Whir.overflowStep_perfectlyComplete`: completeness of the transition.
* `Whir.overflowStep_rbrKnowledgeSoundness`: knowledge soundness of the transition.
* `Whir.extendZero_interleavedWord`: padding preserves the encoded columns.
* `Whir.overflowStepKnowledgeStateFunction_extractAlong`: read-back of the extracted message.
* `Whir.overflowRbrError_sum_le`: the error along any path is at most `overflowErrorSum`.

## References

* [ACFY24] Gal Arnon, Alessandro Chiesa, Giacomo Fenzi, and Eylon Yogev. *WHIR: Reed–Solomon
  Proximity Testing with Super-Fast Verification*.
-/

@[expose] public section

namespace Whir

open Interactive Interactive.Choreo OracleComp PFunctor
open scoped Interactive.Choreo.ProtocolNotation ENNReal

/-! ## Working buffers -/

section Width

variable {F : Type} [Field F] {ι : Type} {a b n p D : ℕ}

/-- Increasing the row width in bits makes room for all committed coefficients. -/
theorem pow_le_of_width (h : n ≤ p) : 2 ^ n ≤ 2 ^ p :=
  Nat.pow_le_pow_right (by decide) h

/-- Increasing the row width preserves space for the same number of interleaved rows. -/
theorem width_le_of_le (k : ℕ) (h : n ≤ p) : 2 ^ (k + n) ≤ 2 ^ (k + p) :=
  pow_le_of_width (Nat.add_le_add_left h k)

/-- Copy the coefficients to a working buffer and fill the remaining entries with zero. -/
def extendZero (_h : a ≤ b) (v : Fin a → F) (i : Fin b) : F :=
  if hi : i.val < a then v ⟨i.val, hi⟩ else 0

/-- The committed entries are unchanged by zero extension. -/
@[simp]
theorem extendZero_castLE (h : a ≤ b) (v : Fin a → F) (i : Fin a) :
    extendZero h v (Fin.castLE h i) = v i := by
  exact dite_eq_left i.isLt

/-- Restriction and zero extension recover any vector supported on the first `a` entries. -/
theorem extendZero_restrict (h : a ≤ b) (v : Fin b → F)
    (hv : ∀ i : Fin b, a ≤ i.val → v i = 0) :
    extendZero h (v ∘ Fin.castLE h) = v := by
  funext i
  unfold extendZero
  split
  · rfl
  · exact (hv i (by omega)).symm

/-- Only the unpadded entries contribute to the inner product. -/
theorem extendZero_sum (h : a ≤ b) (v : Fin a → F) (w : Fin b → F) :
    ∑ i, w i * extendZero h v i = ∑ i, w (Fin.castLE h i) * v i := by
  symm
  refine Fintype.sum_of_injective _ (Fin.castLE_injective h) _ _ ?_ ?_
  · intro i hi
    have hn : ¬ i.val < a := fun hlt => hi ⟨⟨i.val, hlt⟩, rfl⟩
    simp [extendZero, hn]
  · intro i
    rw [extendZero_castLE]

/-- Extending the interleaved table by zeros extends each row by zeros. -/
theorem rows_extendZero (h : n ≤ p) (k : ℕ) (m : Fin (2 ^ (k + n)) → F)
    (u : Fin (2 ^ k)) :
    rows k (extendZero (width_le_of_le k h) m) u = extendZero (pow_le_of_width h) (rows k m u) := by
  funext w
  by_cases hw : w.val < 2 ^ n
  · have ht := row_index_lt u (⟨w.val, hw⟩ : Fin (2 ^ n))
    simp only [rows, extendZero, dite_eq_left hw, dite_eq_left ht]
  · have ht : ¬ u.val + 2 ^ k * w.val < 2 ^ (k + n) := by
      rw [pow_add, not_lt]
      exact (Nat.mul_le_mul_left _ (le_of_not_gt hw)).trans (Nat.le_add_left _ _)
    simp only [rows, extendZero, dite_eq_right hw, dite_eq_right ht]

/-- A row support bound on a committed message also holds in the working buffer. -/
theorem extendZero_support {k : ℕ} (h : n ≤ p) (m : Fin (2 ^ (k + n)) → F)
    (hm : RowsSupportLT k D m) :
    RowsSupportLT k D (extendZero (width_le_of_le k h) m) := by
  intro u w hw
  rw [rows_extendZero h]
  unfold extendZero
  split
  · exact hm u _ hw
  · rfl

/-- Row encodings compatible with zero extension give the same interleaved oracle. -/
theorem extendZero_interleavedWord (h : n ≤ p) (C : EvaluableCode F n ι)
    (W : EvaluableCode F p ι) (hc : ∀ u, W.enc (extendZero (pow_le_of_width h) u) = C.enc u)
    (k : ℕ) (m : Fin (2 ^ (k + n)) → F) :
    W.interleavedWord k (extendZero (width_le_of_le k h) m) = C.interleavedWord k m := by
  funext x u
  unfold EvaluableCode.interleavedWord
  rw [rows_extendZero h, hc]

/-- The monomial encoding is unchanged when its coefficient table gains trailing zeros. -/
theorem extendZero_monomial (h : n ≤ p) (dom : ι ↪ F) (m : Fin (2 ^ n) → F) :
    (ProductEncoding.monomial dom p).toEvaluableCode.enc (extendZero (pow_le_of_width h) m) =
      (ProductEncoding.monomial dom n).toEvaluableCode.enc m := by
  funext x
  rw [ProductEncoding.monomial_enc_apply, ProductEncoding.monomial_enc_apply]
  simp_rw [mul_comm _ (dom x ^ _)]
  exact extendZero_sum (pow_le_of_width h) m fun i => dom x ^ i.val

/-- After the last fold, the single row's support is the support of the coefficient table. -/
theorem support_zero_rows (m : Fin (2 ^ p) → F)
    (hm : RowsSupportLT 0 D (castMsg (Nat.zero_add _).symm m)) :
    ∀ i : Fin (2 ^ p), D ≤ i.val → m i = 0 := by
  intro i hi
  have h := hm 0 i hi
  simp only [rows, castMsg, Fin.val_zero, pow_zero, one_mul, zero_add] at h
  exact h

end Width

/-! ## Overflow commitments -/

section Overflow

variable {F : Type} [Field F] {ι ι' : Type} {n k k' c' ℓ : ℕ}
  {C₀ : EvaluableCode F n ι} {C' : EvaluableCode F c' ι'}

/-- An overflow level works in rows of size `2 ^ p` and transmits exactly `ℓ` coefficients
beyond the new message. The old commitment only uses the first `2 ^ n` entries per row. -/
structure OverflowSpec (F : Type) [Field F] {ι ι' : Type} (k k' ℓ : ℕ) {n c' : ℕ}
    (C₀ : EvaluableCode F n ι) (C' : EvaluableCode F c' ι') : Type 1 where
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
  /-- The low read statement uses this round's history type with an empty history. -/
  lowR : FoldingRound F ι (k' + c')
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
  /-- Upper bound on the number of combined claims. -/
  arity : ℕ
  /-- The batching seed type. -/
  BatchChal : Type
  /-- Schedule for the folded claim, sample answers and corrected columns. -/
  batch : BatchSchedule F BatchChal arity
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
  extendZero (width_le_of_le k L.width) m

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
  Fin.cons ⟨.dense (L.pad cl.weight.table), cl.value⟩ fun i =>
    ⟨.dense (fun j => if j = L.extra i then 1 else 0), 0⟩

/-- Batch the original claim and the padding constraints before any fold challenge. -/
def OverflowSpec.padBatch :=
  BatchSchedule.power F (2 ^ (k + L.p) - 2 ^ (k + n) + 1)

/-- Satisfying the padding constraints is equivalent to being the extension of a witness. -/
theorem OverflowSpec.padClaims_iff (cl : LinearClaim F (k + n))
    (v : Fin (2 ^ (k + L.p)) → F) :
    (∀ i, (L.padClaims cl i).Holds v) ↔ cl.Holds (L.trim v) ∧ L.pad (L.trim v) = v := by
  simp only [Fin.forall_fin_succ, padClaims, Fin.cons_zero, Fin.cons_succ,
    LinearClaim.Holds, EvaluableWeight.inner, EvaluableWeight.dense]
  have he : ∑ i, L.pad cl.weight.table i * v i =
      ∑ i, cl.weight.table i * L.trim v i := by
    simp only [mul_comm _ (v _), pad, trim, Function.comp_apply]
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
  extendZero L.size (Fin.append w high)

/-- The split commitment recovers any folded message supported on the transmitted prefix. -/
theorem OverflowSpec.rejoin_buffer (m : Fin (2 ^ L.p) → F)
    (hm : ∀ i : Fin (2 ^ L.p), 2 ^ (k' + c') + ℓ ≤ i.val → m i = 0) :
    L.rejoin (lowPart (L.buffer m)) (highPart (L.buffer m)) = m := by
  rw [rejoin, append_lowPart_highPart]
  exact extendZero_restrict _ _ hm

/-- Subtract the clear coefficients' contribution and restrict the weight to the low indices. -/
def OverflowSpec.correct (high : Fin ℓ → F) (cl : LinearClaim F L.p) : LinearClaim F (k' + c') :=
  ⟨.dense (lowPart (L.buffer cl.weight.table)),
    cl.value - ∑ i, highPart (L.buffer cl.weight.table) i * high i⟩

/-- A corrected claim holds on the low witness exactly when the original holds on the buffer. -/
theorem OverflowSpec.correct_iff (high : Fin ℓ → F) (cl : LinearClaim F L.p)
    (w : Fin (2 ^ (k' + c')) → F) :
    (L.correct high cl).Holds w ↔ cl.Holds (L.rejoin w high) := by
  unfold LinearClaim.Holds EvaluableWeight.inner rejoin
  rw [extendZero_sum, Fin.sum_univ_add]
  simp only [correct, EvaluableWeight.dense, buffer, lowPart, highPart, Function.comp_apply,
    Fin.append_left, Fin.append_right, eq_sub_iff_add_eq]

/-- The restriction of the working code to the low part. -/
def OverflowSpec.lowCode : EvaluableCode F (k' + c') ι :=
  ⟨fun y => .dense (lowPart (L.buffer (L.E.toEvaluableCode.colWeight y).table))⟩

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

/-- The padded input statement and working witness before the first challenge. -/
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

/-- The sample claims start with the folded claim corrected for the transmitted high part. -/
def OverflowSpec.start (fs : FoldStmt L.R L.p) (high : Fin ℓ → F) : FoldStmt L.lowR (k' + c') :=
  ⟨L.correct high fs.claim, []⟩

variable [DecidableEq F]

/-- Read the sampled old columns and compare optional replies with the corrected symbols. -/
def overflowRead (fs : FoldStmt L.R L.p) (high : Fin ℓ → F) :
    OracleScript (ReadStmt L.lowR) (readOracles F ι ι' k k') (ReadStmt L.lowR)
      (readOracles F ι ι' k k') readSpec (Fin (2 ^ (k' + c')) → F) (Fin (2 ^ (k' + c')) → F) :=
  protocol
    input st, oracles o
    verifier runs cols := VerifierComp.ofFn st.positions.length fun i =>
      VerifierComp.query ((OracleMap.fst (wordSlot F ι k).bundle _).comp o) (st.positions.get i)
    verifier checks "expected symbols" : AnnouncedOk st.expected
      (List.ofFn fun i => L.value fs high (st.positions.get i) (cols i))
    output ⟨st.history, st.positions, st.expected,
      st.claims ++ L.claims fs high st.positions cols⟩, oracles o

/-- The read stage appends exactly the corrected claims and keeps both oracles. -/
theorem eval_overflowRead (fs : FoldStmt L.R L.p) (high : Fin ℓ → F) (st : ReadStmt L.lowR)
    (o : (readOracles F ι ι' k k').Data) :
    (overflowRead L fs high st).eval o ⟨⟩ =
      ([⟨"expected symbols", decide (AnnouncedOk st.expected (List.ofFn fun i =>
        L.value fs high (st.positions.get i) (o.1 (st.positions.get i))))⟩],
        ⟨st.history, st.positions, st.expected,
          st.claims ++ L.claims fs high st.positions (o.1 ∘ st.positions.get)⟩, o) := by
  simp only [overflowRead, withInputOracles, Choreo.eval, VerifierComp.eval_monadBind]
  rw [VerifierComp.eval_ofFn_of_checks_eq_nil _ _ _ fun _ => rfl]
  simp only [VerifierComp.eval_check, VerifierComp.eval_query, VerifierComp.eval_monadPure,
    List.nil_append, List.append_nil]
  rfl

/-- The low commitment precedes both the out-of-domain and position challenges. -/
abbrev overflowSpec : OracleProtocolSpec :=
  FreeM.append OracleProtocolSpec.done fun _ =>
  FreeM.append (batchSeedSpec F) fun _ =>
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
    run cb ← fun cl => batchSeed L.padBatch (L.padClaims cl)
    run fs ← fun cb => foldLoop L.R k ⟨cb, []⟩
    run fs ← overflowBuffer L
    run pair ← commitOverflow C' k' ℓ
    run st ← fun y => oodStage L.ood L.oodIdx L.oodMode (L.start y.1 y.2)
    run sp ← positions L.order
    run rs ← replyStage L.lowCode L.replyMode
    run ss ← overflowRead L pair.1 pair.2
    run batchStage L.batch .ofList

/-- Honest extension preserves the old encoding, growth fits in the sent prefix, and the
next level and batching schedule have room for all low coefficients and claims. -/
structure OverflowComplete (D D' : ℕ) : Prop where
  /-- The working encoding agrees with the committed encoding on padded rows. -/
  encoding : ∀ u, L.E.toEvaluableCode.enc (extendZero (pow_le_of_width L.width) u) = C₀.enc u
  /-- Completeness of each working fold. -/
  complete : ∀ j, L.R.Complete L.E j
  /-- The prover transmits every possibly nonzero coefficient. -/
  headroom : D + k * L.R.growth ≤ 2 ^ (k' + c') + ℓ
  /-- The low part of a supported folded message fits the next stage. -/
  rows : ∀ m : Fin (2 ^ L.p) → F,
    RowsSupportLT 0 (D + k * L.R.growth) (castMsg (Nat.zero_add _).symm m) →
      RowsSupportLT k' D' (lowPart (L.buffer m))
  /-- The schedule has room for every possible draw. -/
  arity : ∀ ch, 1 + L.oodMode.samples * L.oodIdx.length + (L.order.order ch).length ≤ L.arity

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
    (st : ReadStmt L.lowR) (o : (readOracles F ι ι' k k').Data)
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
  rw [heq, decide_eq_true hok] at he
  simp only [overflowRead, withInputOracles, Choreo.eval, Prod.mk.injEq] at he
  simp only [jointRun, overflowRead, withInputOracles, jointRunAux_finish, mem_support_pure_iff]
    at ho
  subst obs
  rw [he.1, he.2.1]
  refine ⟨rfl, (allHold_append _ _ _).mpr ⟨hv, ?_⟩, ?_, rfl, rfl⟩
  · exact (L.claims_iff _ _ _ _ _).mpr fun y _ => hc y
  · simp [OverflowSpec.claims]

/-- A supported working message splits and rejoins without loss. Every sample and reply then
certifies the corresponding low claim on the next committed word. -/
theorem overflowStep_perfectlyComplete {D D' : ℕ} (h : OverflowComplete L D D') :
    PerfectlyComplete (overflowStep L) (honestRel C₀ k D) (honestRel C' k' D') := by
  rintro ⟨cl, o⟩ m ⟨hc, hr, ho⟩
  refine complete_after (overflowPad_honest L cl o m) rfl ?_
  rintro s a v he
  cases he
  have htrim : L.trim (L.pad m) = m := by
    funext i
    exact extendZero_castLE _ _ _
  refine complete_after (batchSeed_perfectlyComplete (O := (wordSlot F ι k).bundle)
    L.padBatch (fun f v => f = o ∧ v = L.pad m)) (x := L.padClaims cl)
    ⟨(L.padClaims_iff cl (L.pad m)).mpr (by rw [htrim]; exact ⟨hc, rfl⟩), rfl, rfl⟩ ?_
  rintro cb a v ⟨hcb, rfl, rfl⟩
  refine complete_after (foldLoop_consistent_perfectlyComplete (B := (wordSlot F ι k).bundle)
    L.R L.E h.complete k D (h.headroom.trans L.size) id (fun _ => True)) (x := ⟨cb, []⟩)
    ⟨hcb, extendZero_support L.width m hr, rfl, ?_, trivial⟩ ?_
  · exact ho.trans (extendZero_interleavedWord L.width _ _ h.encoding k m).symm
  rintro fs f w ⟨hcl, hw, -, hf, -⟩
  have hre := L.rejoin_buffer w (fun i hi => support_zero_rows w hw i (h.headroom.trans hi))
  refine complete_after (overflowBuffer_honest L fs f w) rfl ?_
  rintro s a v he
  cases he
  refine complete_after (commitOverflow_perfectlyComplete (B := (wordSlot F ι k).bundle)
    C' k' ℓ (fun x d v => x = fs ∧ d = f ∧ v = L.buffer w)) ⟨rfl, rfl, rfl⟩ ?_
  rintro ⟨s, high⟩ ⟨a, g⟩ v ⟨buf, ⟨hs, ha, hb⟩, hg, hh, hv⟩
  dsimp only at hs ha hb hg hh hv
  subst s a buf high v
  let low := lowPart (L.buffer w)
  let hi := highPart (L.buffer w)
  refine complete_after (oodStage_counted (B := readOracles F ι ι' k k') L.ood L.oodIdx
    L.oodMode (L.start fs hi) (f, g) low) ⟨rfl, (L.correct_iff _ _ _).mpr ?_⟩ ?_
  · exact hre.symm ▸ hcl
  rintro st d v ⟨hhold, hlen, -, hd, hv⟩
  dsimp only at hd hv hhold hlen
  subst d v
  refine complete_after (positions_perfectlyComplete (B := readOracles F ι ι' k k') L.order
    (fun x d v => x = st ∧ d = (f, g) ∧ v = low)) ⟨rfl, rfl, rfl⟩ ?_
  rintro ⟨st', pos⟩ d v ⟨⟨hs, hd, hv⟩, ch, hpos, -⟩
  dsimp only at hs hd hv hpos
  subst st' d v pos
  refine complete_after (replyStage_honest (B := readOracles F ι ι' k k') L.lowCode L.replyMode
    st (L.order.order ch) (f, g) low) rfl ?_
  rintro rs d v ⟨heq, hpos, -, hann, hd, hv⟩
  dsimp only at hd hv heq hpos hann
  subst d v
  refine complete_after (overflowRead_honest L fs hi rs (f, g) low ?_ hann)
    ⟨rfl, by rw [heq]; exact hhold⟩ ?_
  · intro y
    apply (L.value_iff _ _ _ _ _).mpr
    rw [show L.rejoin low hi = w from hre]
    exact (hf y).symm
  rintro ss d v ⟨hcls, hcount, hd, hv⟩
  dsimp only at hcount hcls hd hv
  subst d v
  have ha : ss.claims.length ≤ L.arity := by rw [hcount, heq, hpos, hlen]; exact h.arity ch
  intro obs ha'
  simp only [jointRun, batchStage, jointRunAux_check, decide_eq_true ha, batchSeedOfList,
    Choreo.bind, bindPath, jointRunAux_challenge, jointRunAux_verifierRun,
    jointRunAux_mapBundle, jointRunAux_finish, withInputOracles, pure_bind, simulateQ_pure,
    mem_support_bind_iff, mem_support_pure_iff] at ha'
  obtain ⟨ρ, -, rfl⟩ := ha'
  refine ⟨rfl, ?_, h.rows w hw, hg⟩
  exact AllHold.combine_nth (cls := ss.claims.take L.arity)
    (by rw [List.take_of_length_le ha]; exact hcls) (L.batch.coeffs ρ)

end Overflow

/-! ## Security of overflow transitions -/

section Overflow

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]
  {ι ι' : Type} [Fintype ι] [DecidableEq ι] [Fintype ι']
  {n k k' c' ℓ Ain Aout : ℕ} {C₀ : EvaluableCode F n ι} {C' : EvaluableCode F c' ι'}
  (L : OverflowSpec F k k' ℓ C₀ C')

/-- Thresholds and list sizes for the working code, low commitment and sampled columns. -/
structure OverflowBounds (L : OverflowSpec F k k' ℓ C₀ C') (Ain Aout : ℕ) where
  /-- Maximum working row degree. -/
  d : ℕ
  /-- Maximum candidate count before checking padding. -/
  padList : ℕ
  /-- Per-round mutual correlated agreement errors. -/
  foldErr : ℕ → ℝ≥0∞
  /-- Per-round input list sizes. -/
  foldList : ℕ → ℕ
  /-- Maximum candidate count for the low commitment. -/
  listSize : ℕ
  /-- Miss probability at the read threshold. -/
  missErr : ℝ≥0∞

/-- The threshold at each fold of the working buffer. -/
def OverflowBounds.thr {L : OverflowSpec F k k' ℓ C₀ C'} (_P : OverflowBounds L Ain Aout)
    (j : ℕ) : ℕ := foldThr Ain k L.R.loss j

/-- Input claim on the working message, with padding constraints batched at the seed `r`. -/
def OverflowSpec.initial (cl : LinearClaim F (k + n)) (r : F) : LinearClaim F (k + L.p) :=
  LinearClaim.combine (L.padBatch.coeffs r) (L.padClaims cl)

/-- The low claim list before batching, including all the sampled and corrected columns. -/
def overflowPending (fs : FoldStmt L.R L.p) (high : Fin ℓ → F) (st : ReadStmt L.lowR)
    (f : (wordSlot F ι k).bundle.Data) (ch : L.PosChal) : ReadStmt L.lowR :=
  let pos := L.order.order ch
  ⟨[], pos, none, st.claims ++ L.claims fs high pos (f ∘ pos.get)⟩

/-- Working candidates lift through the folds. Zero evasion holds on the low claims at every
prefix, and the samples isolate the low candidate and check agreement with the old word. -/
structure OverflowSecurity (P : OverflowBounds L Ain Aout) : Prop where
  /-- A zero-extended input row has its committed encoding. -/
  encoding : ∀ u, L.E.toEvaluableCode.enc (extendZero (pow_le_of_width L.width) u) = C₀.enc u
  /-- Each old word has at most the declared number of working candidates. -/
  padList : ∀ f, (candidates L.E.toEvaluableCode k Ain f).card ≤ P.padList
  /-- The row degree bound corresponds to the full buffer. -/
  degree : P.d + 1 = 2 ^ L.p
  /-- The old domain has room for a row. -/
  card : 2 ^ L.p ≤ Fintype.card ι
  /-- Each fold preserves false claims except on its bad challenges. -/
  claimSoundness : ∀ j < k, L.R.ClaimSoundness j
  /-- Each round satisfies its agreement bound. -/
  mca : ∀ j < k, L.R.McaBoundAt L.E.dom j P.d (P.thr j) (P.foldErr j)
  /-- Outside the exceptional set a folded witness lifts. -/
  witnessLift : ∀ j < k, L.R.NonExceptionalWitnessLift L.E.dom j P.d (P.thr j)
  /-- Each row lift agrees with the encoding. -/
  rowLift : ∀ j < k, L.R.RowLiftCompat L.E j P.d
  /-- Each input candidate list respects its bound. -/
  foldList : ∀ j < k, ∀ y : FoldStmt L.R (j + 1 + L.p) × (wordSlot F ι k).bundle.Data,
    (candidates L.E.toEvaluableCode (j + 1) (P.thr (j + 1))
      (foldWord L.R L.E.dom (j + 1) y)).card ≤ P.foldList j
  /-- Every new word has at most the declared number of candidates. -/
  newList : ∀ g, (candidates C' k' Aout g).card ≤ P.listSize
  /-- With no sample the low list is already unique. -/
  unique : L.oodMode.samples = 0 → P.listSize ≤ 1
  /-- Every answer index is checked when sampling. -/
  coversIdx : 0 < L.oodMode.samples → CoversIdx L.oodIdx
  /-- Collision bound of the enabled sampler. -/
  collision : 0 < L.oodMode.samples → L.ood.CollisionBound
  /-- Below threshold, every sample lies in `good`, equivalently the sampler misses its
  complement, with probability at most `missErr`. -/
  miss : ∀ good : Finset ι, good.card < P.thr 0 →
    (L.sampler.missCount good : ℝ≥0∞) / Fintype.card L.PosChal ≤ P.missErr
  /-- A nonzero reachable vector evades the schedule only with its declared error. -/
  zeroEvading : L.batch.IsZeroEvading
  /-- Reachability concerns only candidates of the committed word on the actual prefix. -/
  reachable : ∀ (cl : LinearClaim F (k + n)) r tf high (o : (readOracles F ι ι' k k').Data)
      ts ch, ∀ m ∈ candidates C' k' Aout o.2,
    let fs := foldLoopEval L.R k ⟨L.initial cl r, []⟩ tf
    let st := ((oodStage (B := readOracles F ι ι' k k') L.ood L.oodIdx L.oodMode
      (L.start fs high)).eval o ts).2.1
    L.batch.Reachable fun i =>
      (LinearClaim.nth ((overflowPending L fs high st o.1 ch).claims.take L.arity) i).error m

variable (P : OverflowBounds L Ain Aout)

/-- The virtual old word, folded and corrected for the high coefficients. -/
def overflowVirtual (fs : FoldStmt L.R L.p) (high : Fin ℓ → F)
    (x : ReadStmt L.lowR × (readOracles F ι ι' k k').Data) (y : ι) : F :=
  L.value fs high y (x.2.1 y)

/-- The two batching events, fold events, collisions at low samples and misses at old reads. -/
def overflowBadEvents (x : LinearClaim F (k + n) × (wordSlot F ι k).bundle.Data) :
    BadEventTree oracleRoles (overflowSpec L) :=
  (BadEventTree.none OracleProtocolSpec.done).append fun _ =>
  (batchSeedBadEvents (O := (wordSlot F ι k).bundle) L.padBatch L.E.toEvaluableCode k Ain
    (fun y => y.2) (L.padClaims x.1, x.2)).append fun t =>
  let cb := L.initial x.1 t.1
  (foldLoopBadEvents L.R L.E P.d P.thr L.E.dom k (⟨cb, []⟩, x.2)).append fun tf =>
  let fs := foldLoopEval L.R k ⟨cb, []⟩ tf
  (BadEventTree.none OracleProtocolSpec.done).append fun _ =>
  (BadEventTree.none (commitOverflowSpec F ι' k' ℓ)).append fun tc =>
  let high := tc.2.1
  let o : (readOracles F ι ι' k k').Data := (x.2, tc.1)
  (oodStageBadEvents L.ood L.oodIdx C' Aout (fun y : (readOracles F ι ι' k k').Data => y.2)
    L.oodMode ([(L.start fs high).claim], o)).append fun ts =>
  let st := ((oodStage (B := readOracles F ι ι' k k') L.ood L.oodIdx L.oodMode
    (L.start fs high)).eval o ts).2.1
  (positionsBadEvents L.order C' k' Aout
    (fun y : ReadStmt L.lowR × (readOracles F ι ι' k k').Data => y.2.2) (fun y => y.1.claims)
    L.lowCode (P.thr 0) (overflowVirtual L fs high) (st, o)).append fun tp =>
  (BadEventTree.none (replyStageSpec F L.replyMode)).append fun _ =>
  (BadEventTree.none readSpec).append fun _ =>
  batchStageBadEvents L.batch C' Aout (fun y : (readOracles F ι ι' k k').Data => y.2)
    .ofList (overflowPending L fs high st x.2 tp.1, o)

/-- Restore the high coefficients and implicit zeros, undo all folds and drop the padding. -/
def overflowExtract (elems : List F)
    (x : LinearClaim F (k + n) × (wordSlot F ι k).bundle.Data)
    (tr : OracleTranscript (overflowSpec L)) (w : Fin (2 ^ (k' + c')) → F) :
    Fin (2 ^ (k + n)) → F :=
  let s := Generic.Transcript.split OracleProtocolSpec.done _ tr
  let t := Generic.Transcript.split (batchSeedSpec F) _ s.2
  let sp := Generic.Transcript.split (foldLoopSpec L.R k) _ t.2
  L.trim (foldLoopExtract L.R L.E P.thr L.E.dom elems k
    (⟨L.initial x.1 t.1.1, []⟩, x.2) sp.1 (L.rejoin w sp.2.2.1))

omit [DecidableEq ι] [Fintype ι'] in
/-- The split commitment extractor supplies the supported prefix of the working buffer. -/
theorem overflowExtract_commit (elems : List F)
    (x : LinearClaim F (k + n) × (wordSlot F ι k).bundle.Data)
    (tr : OracleTranscript (overflowSpec L)) (w : Fin (2 ^ (k' + c')) → F)
    (rel : FoldStmt L.R L.p × (wordSlot F ι k).bundle.Data →
      (Fin (2 ^ (k' + c') + ℓ) → F) → Prop) :
    let sp := Generic.Transcript.split (foldLoopSpec L.R k) _ tr.2
    let tc : OracleTranscript (commitOverflowSpec F ι' k' ℓ) := ⟨sp.2.1, sp.2.2.1, ⟨⟩⟩
    let fs := foldLoopEval L.R k ⟨L.initial x.1 tr.1, []⟩ sp.1
    ((commitOverflowKnowledgeStateFunction (B := (wordSlot F ι k).bundle) C' k' ℓ rel).extractAlong
      (fs, x.2) tc w).map (fun buf =>
        L.trim (foldLoopExtract L.R L.E P.thr L.E.dom elems k
          (⟨L.initial x.1 tr.1, []⟩, x.2) sp.1 (extendZero L.size buf))) =
      some (overflowExtract L P elems x tr w) := by
  dsimp only
  rw [commitOverflowKnowledgeStateFunction_extractAlong]
  rfl

/-- Outside the padding event, a working witness restricts to an input witness for the same
oracle and threshold. -/
theorem overflow_trim_word (hs : OverflowSecurity L P) (cl : LinearClaim F (k + n))
    (r : F) (f : (wordSlot F ι k).bundle.Data) (v : Fin (2 ^ (k + L.p)) → F)
    (hv : wordRel L.E.toEvaluableCode k Ain (L.initial cl r, f) v)
    (hb : ¬ (batchSeedBadEvents (O := (wordSlot F ι k).bundle) L.padBatch
      L.E.toEvaluableCode k Ain (fun y => y.2) (L.padClaims cl, f)).Occurs ⟨r, ⟨⟩⟩) :
    wordRel C₀ k Ain (cl, f) (L.trim v) := by
  have hall := (allHold_or_combinedBad (pending := List.ofFn (L.padClaims cl)) hv.1
    (hv.2 _ (List.mem_singleton_self _))).resolve_right (fun h => hb (.inl h))
  obtain ⟨hc, he⟩ := (L.padClaims_iff cl v).mp
    (fun i => hall _ (List.mem_ofFn.mpr ⟨i, rfl⟩))
  refine ⟨?_, by simpa [AllHold] using hc⟩
  have hm := hv.1
  rw [mem_candidates] at hm ⊢
  rw [← extendZero_interleavedWord L.width _ _ hs.encoding]
  change Ain ≤ (Finset.univ.filter fun i =>
    L.E.toEvaluableCode.interleavedWord k (L.pad (L.trim v)) i = f i).card
  rw [he]
  exact hm

/-- The padding challenge, folds, low samples, old reads and final batch each contribute
their own node errors. -/
noncomputable def overflowRbrError : ChallengeNode oracleRoles (overflowSpec L) → ℝ≥0∞ :=
  combineDraw (m := fun _ => ℝ≥0∞) oracleRoles OracleProtocolSpec.done _ (fun _ => 0) fun _ =>
  combineDraw (m := fun _ => ℝ≥0∞) oracleRoles (batchSeedSpec F) _
    (fun _ => batchError L.padBatch P.padList) fun _ =>
  combineDraw (m := fun _ => ℝ≥0∞) oracleRoles (foldLoopSpec L.R k) _
    (foldLoopError L.R k fun j => foldChalError L.R (P.foldErr j) (P.foldList j)) fun _ =>
  combineDraw (m := fun _ => ℝ≥0∞) oracleRoles OracleProtocolSpec.done _ (fun _ => 0) fun _ =>
  combineDraw (m := fun _ => ℝ≥0∞) oracleRoles (commitOverflowSpec F ι' k' ℓ) _
    (fun _ => 0) fun _ =>
  combineDraw (m := fun _ => ℝ≥0∞) oracleRoles
    (oodStageSpec F L.OodChal L.oodIdx.length L.oodMode) _
    (oodStageError L.ood L.oodIdx.length P.listSize L.oodMode) fun _ =>
  combineDraw (m := fun _ => ℝ≥0∞) oracleRoles (positionsSpec L.PosChal) _
    (fun _ => P.missErr) fun _ =>
  combineDraw (m := fun _ => ℝ≥0∞) oracleRoles (replyStageSpec F L.replyMode) _
    (fun _ => 0) fun _ =>
  combineDraw (m := fun _ => ℝ≥0∞) oracleRoles readSpec _ (fun _ => 0) fun _ =>
  combineDraw (m := fun _ => ℝ≥0∞) oracleRoles (batchSeedSpec L.BatchChal) _
    (fun _ => batchError L.batch P.listSize) fun _ _ => 0

/-- The total error budget includes both sampling errors even when the low part is smaller
than the working message. -/
noncomputable def overflowErrorSum : ℝ≥0∞ :=
  batchError L.padBatch P.padList +
    ∑ j : Fin k, foldChalError L.R (P.foldErr j) (P.foldList j) +
    oodStageErrorSum L.ood P.listSize L.oodMode + P.missErr + batchError L.batch P.listSize

omit [DecidableEq F] [Fintype ι] [DecidableEq ι] [Fintype ι'] in
/-- The sum of the errors on any path of a split commitment is at most its budget. -/
theorem overflowRbrError_sum_le (path : FreeM.Path (overflowSpec L)) :
    ∑ c ∈ challengeNodesOn oracleRoles (overflowSpec L) path, overflowRbrError L P c ≤
      overflowErrorSum L P := by
  simp only [overflowRbrError, sum_challengeNodesOn_combineDraw, Finset.sum_const_zero, zero_add,
    add_zero, overflowErrorSum, add_assoc]
  exact add_le_add (sum_singleChallenge _ _).le (add_le_add (foldLoopError_sum_le _ _ _ _)
    (add_le_add (oodStageError_sum_le _ _ _ _ _)
      (add_le_add (sum_singleChallenge _ _).le (sum_singleChallenge _ _).le)))

/-- The local bounds hold for every prefix, under any uniform implementation of the draws. -/
theorem overflowBadEvents_bounded (hs : OverflowSecurity L P)
    (x : LinearClaim F (k + n) × (wordSlot F ι k).bundle.Data)
    (u : UniformChallenges (overflowSpec L)) :
    (overflowBadEvents L P x).Bounded ⟨u.draw⟩ (overflowRbrError L P) := by
  unfold overflowBadEvents overflowRbrError
  refine boundedUniform_append (fun _ => BadEventTree.bounded_none _) (fun _ => ?_) u
  refine boundedUniform_append ?_ (fun t => ?_)
  · intro v
    obtain ⟨inst, _, rfl⟩ := uniform_next v
    exact ⟨prob_batchSeedBad_le (O := (wordSlot F ι k).bundle) L.padBatch L.E.toEvaluableCode
      k Ain (fun y => y.2) (BatchSchedule.power_isZeroEvading _) (L.padClaims x.1, x.2)
      (fun _ _ => trivial) (hs.padList _), fun _ _ => trivial⟩
  refine boundedUniform_append
    (foldLoopBadEvents_bounded L.R L.E P.d Ain L.E.dom P.foldErr P.foldList hs.mca
      hs.claimSoundness hs.foldList k le_rfl _) (fun tf => ?_)
  refine boundedUniform_append (fun _ => BadEventTree.bounded_none _) (fun _ => ?_)
  refine boundedUniform_append (fun _ => BadEventTree.bounded_none _) (fun tc => ?_)
  refine boundedUniform_append (oodStage_bounded (O := readOracles F ι ι' k k')
    L.ood L.oodIdx C' Aout (fun y => y.2) L.oodMode P.listSize hs.collision
    (fun y => hs.newList y.2) _) (fun ts => ?_)
  let fs := foldLoopEval L.R k ⟨L.initial x.1 t.1, []⟩ tf
  let o : (readOracles F ι ι' k k').Data := (x.2, tc.1)
  let st := ((oodStage (B := readOracles F ι ι' k k') L.ood L.oodIdx L.oodMode
    (L.start fs tc.2.1)).eval o ts).2.1
  refine boundedUniform_append ?_ (fun tp => ?_)
  · intro v
    obtain ⟨inst, _, rfl⟩ := uniform_next v
    exact ⟨prob_positionsBad_le (B := readOracles F ι ι' k k') (X := ReadStmt L.lowR)
      L.order C' k' Aout (fun y => y.2.2) (fun y => y.1.claims)
      L.lowCode _ (overflowVirtual L fs tc.2.1) hs.miss (st, o), fun _ _ => trivial⟩
  refine boundedUniform_append (fun _ => BadEventTree.bounded_none _) (fun _ => ?_)
  refine boundedUniform_append (fun _ => BadEventTree.bounded_none _) (fun _ v => ?_)
  rw [batchStageBadEvents]
  refine boundedUniform_append (c := fun _ => .done) ?_ (fun _ _ => trivial) v
  intro v
  obtain ⟨inst, _, rfl⟩ := uniform_next v
  let rs := overflowPending L fs tc.2.1 st x.2 tp.1
  exact ⟨prob_batchSeedOfListBad_le (O := readOracles F ι ι' k k') L.batch C' k' Aout
    (fun y => y.2.2) hs.zeroEvading (⟨rs.claims.take L.arity, List.length_take_le _ _⟩, o)
    (hs.reachable x.1 t.1 tf tc.2.1 o ts tp.1) (hs.newList _), fun _ _ => trivial⟩

omit [Fintype F] [DecidableEq F] [Fintype ι] [DecidableEq ι] [Fintype ι'] in
/-- Optional replies leave the sampled positions and pending claims unchanged. -/
private theorem overflow_reply (mode : ReplyMode) (st : ReadStmt L.lowR)
    (o : (readOracles F ι ι' k k').Data) (pos : List ι)
    (tr : OracleTranscript (replyStageSpec F mode)) :
    let y := (replyStage (B := readOracles F ι ι' k k') L.lowCode mode (st, pos)).eval o tr
    y.2.2 = o ∧ y.2.1.claims = st.claims ∧ y.2.1.positions = pos := by
  cases mode <;> exact ⟨rfl, rfl, rfl⟩

omit [DecidableEq ι] in
/-- With a good position challenge, a unique low candidate satisfying the read claims
gives agreement at the working width. -/
private theorem overflow_close (fs : FoldStmt L.R L.p) (high : Fin ℓ → F)
    (st : ReadStmt L.lowR) (o : (readOracles F ι ι' k k').Data) (ch : L.PosChal)
    (w : Fin (2 ^ (k' + c')) → F)
    (hu : ¬ MultiCandidate C' k' Aout
      (fun y : ReadStmt L.lowR × (readOracles F ι ι' k k').Data => y.2.2)
      (fun y => y.1.claims) (st, o))
    (hp : ¬ (positionsBadEvents L.order C' k' Aout
      (fun y : ReadStmt L.lowR × (readOracles F ι ι' k k').Data => y.2.2)
      (fun y => y.1.claims) L.lowCode (P.thr 0) (overflowVirtual L fs high)
      (st, o)).Occurs ⟨ch, ⟨⟩⟩)
    (hc : w ∈ candidates C' k' Aout o.2)
    (ha : AllHold (overflowPending L fs high st o.1 ch).claims w) :
    AllHold st.claims w ∧ CloseTo L.E.toEvaluableCode (P.thr 0)
      (fun y => L.R.foldList (L.E.dom y) fs.history (o.1 y)) (L.rejoin w high) := by
  obtain ⟨hs, hr⟩ := (allHold_append _ _ _).mp ha
  have h := (positions_knowledgeTerminal L.order C' k' Aout
    (fun y : ReadStmt L.lowR × (readOracles F ι ι' k k').Data => y.2.2)
    (fun y => y.1.claims) L.lowCode (P.thr 0) (overflowVirtual L fs high) (st, o)
    ⟨ch, ⟨⟩⟩ w (.inl ⟨⟨hc, hs⟩, (L.claims_iff _ _ _ _ _).mp hr⟩)).resolve_right hp
  refine ⟨hs, (h.resolve_right hu).2.trans (Finset.card_le_card ?_)⟩
  intro y hy
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    (L.value_iff _ _ _ _ _).mp (Finset.mem_filter.mp hy).2⟩

/-- An accepted low witness lifts to a committed-width input witness unless a challenge
fails the padding, folding, sampling or final batching guarantee. -/
theorem overflowStep_knowledgeTerminal (hs : OverflowSecurity L P) (elems : List F)
    (helems : ∀ a, a ∈ elems) (x : LinearClaim F (k + n) × (wordSlot F ι k).bundle.Data)
    (tr : OracleTranscript (overflowSpec L)) (w : Fin (2 ^ (k' + c')) → F)
    (hchk : ∀ chk ∈ ((overflowStep L x.1).eval x.2 tr).1, chk.holds = true)
    (hout : wordRel C' k' Aout ((overflowStep L x.1).eval x.2 tr).2 w) :
    wordRel C₀ k Ain x (overflowExtract L P elems x tr w) ∨
      (overflowBadEvents L P x).Occurs tr := by
  obtain ⟨⟨⟩, a, ha⟩ := split_stages tr
  subst tr
  obtain ⟨⟨r, ⟨⟩⟩, b, rfl⟩ := split_stages a
  obtain ⟨tf, c, rfl⟩ := split_stages b
  obtain ⟨⟨⟩, d, hd⟩ := split_stages c
  subst c
  obtain ⟨⟨g, high, ⟨⟩⟩, u, rfl⟩ := split_stages d
  obtain ⟨ts, z, rfl⟩ := split_stages u
  obtain ⟨⟨ch, ⟨⟩⟩, y, rfl⟩ := split_stages z
  obtain ⟨tp, a, rfl⟩ := split_stages y
  obtain ⟨⟨⟩, ⟨seed, ⟨⟩⟩, rfl⟩ := split_stages a
  refine or_iff_not_imp_right.mpr fun hb => ?_
  simp only [overflowBadEvents, good_stages, Generic.Transcript.split_append] at hb
  obtain ⟨-, hpad, hf, -, -, ho, hp, -, -, hb⟩ := hb
  let fs := foldLoopEval L.R k ⟨L.initial x.1 r, []⟩ tf
  let o : (readOracles F ι ι' k k').Data := (x.2, g)
  let st := ((oodStage (B := readOracles F ι ι' k k') L.ood L.oodIdx L.oodMode
    (L.start fs high)).eval o ts).2.1
  obtain ⟨hor, -, hm, hu⟩ := oodStage_spec (C' := C') (Aout := Aout) L.ood L.oodIdx
    (fun y : (readOracles F ι ι' k k').Data => y.2) L.oodMode hs.coversIdx
    (L.start fs high) o ts (fun h => (hs.newList g).trans (hs.unique h)) ho
  obtain ⟨hr, hcs, hps⟩ := overflow_reply L L.replyMode st o (L.order.order ch) tp
  let rs := overflowPending L fs high st x.2 ch
  have ep : (overflowPad L x.1).eval x.2 ⟨⟩ = ([], x) := rfl
  have eb : (overflowBuffer L fs).eval x.2 ⟨⟩ = ([], fs, x.2) := rfl
  simp only [overflowStep, eval_stages, Generic.Transcript.split_append, ep,
    eval_foldLoop] at hchk hout
  erw [eb, eval_commitOverflow, hor, eval_positions, hr, eval_overflowRead, hcs, hps] at hchk hout
  have hout' : wordRel C' k' Aout (LinearClaim.combine (L.batch.coeffs seed)
      (fun i => LinearClaim.nth (rs.claims.take L.arity) i), g) w := hout
  have hlen : rs.claims.length ≤ L.arity := by
    apply of_decide_eq_true
    exact hchk ⟨"batch arity", decide (rs.claims.length ≤ L.arity)⟩ (by
      simp only [List.mem_append]
      exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr List.mem_cons_self)))))))))
  have ha : AllHold rs.claims w := by
    rw [← List.take_of_length_le hlen]
    by_contra hn
    exact hb (.inl ⟨w, hout'.1, hn, hout'.2 _ (List.mem_singleton_self _)⟩)
  obtain ⟨hcl, hc⟩ := overflow_close L P fs high st o ch w hu hp hout'.1 ha
  simp only [overflowExtract, Generic.Transcript.split_append]
  refine overflow_trim_word L P hs x.1 r x.2 _ ?_ hpad
  exact foldLoop_word L.R L.E rfl L.E.dom rfl hs.degree hs.card P.thr rfl hs.rowLift
    hs.witnessLift elems helems (L.initial x.1 r, x.2) tf (L.rejoin w high)
    ((L.correct_iff _ _ _).mp (hcl _ hm)) hc hf

/-- The overflow transition's state function uses the corrected claims and full-buffer lift. -/
def overflowStepKnowledgeStateFunction (hsec : OverflowSecurity L P)
    (elems : List F) (helems : ∀ a, a ∈ elems) :
    (oracleVerifier (overflowStep L)).KnowledgeStateFunction
      (W := fun _ _ => Fin (2 ^ (k' + c')) → F) (wordRel C₀ k Ain)
      (fun _ _ => wordRel C' k' Aout) :=
  badEventsKnowledgeStateFunction (overflowStep L) (wordRel C₀ k Ain) (wordRel C' k' Aout)
    (overflowBadEvents L P) (overflowExtract L P elems)
    (overflowStep_knowledgeTerminal L P hsec elems helems)

/-- The overflow state function reads back the high coefficients and undoes the folds. -/
theorem overflowStepKnowledgeStateFunction_extractAlong (hsec : OverflowSecurity L P)
    (elems : List F) (helems : ∀ a, a ∈ elems)
    (x : LinearClaim F (k + n) × (wordSlot F ι k).bundle.Data)
    (tr : OracleTranscript (overflowSpec L)) (w : Fin (2 ^ (k' + c')) → F) :
    (overflowStepKnowledgeStateFunction L P hsec elems helems).extractAlong x tr w =
      some (overflowExtract L P elems x tr w) :=
  badEventsKnowledgeStateFunction_extractAlong (overflowStep L) _ _ _ _ _ x tr w

/-- All challenge nodes obey their local error bounds. -/
theorem overflowStepKnowledgeStateFunction_locallyBounded
    [HasUniformChallenges (overflowSpec L)] (hsec : OverflowSecurity L P) (elems : List F)
    (helems : ∀ a, a ∈ elems) :
    KnowledgeStateFunction.LocallyBoundedOfNodes
      (overflowStepKnowledgeStateFunction L P hsec elems helems)
      ⟨uniformDraw (overflowSpec L)⟩ (overflowRbrError L P) := by
  unfold overflowStepKnowledgeStateFunction
  refine locallyBoundedOfNodes_badEventsKnowledgeStateFunction _ _ _ _ _ (fun x => ?_) _
  exact overflowBadEvents_bounded L P hsec x HasUniformChallenges.uniform

/-- Round-by-round knowledge soundness for the split commitment and corrected reads. -/
theorem overflowStep_rbrKnowledgeSoundness [HasUniformChallenges (overflowSpec L)]
    (hsec : OverflowSecurity L P) :
    (oracleVerifier (overflowStep L)).rbrKnowledgeSoundnessOfNodes (wordRel C₀ k Ain)
      (fun _ _ => wordRel C' k' Aout) ⟨uniformDraw (overflowSpec L)⟩ (overflowRbrError L P) := by
  have he : ∀ a : F, a ∈ (Finset.univ : Finset F).toList := fun a => by simp
  exact (OracleVerifier.rbrKnowledgeSoundnessOfNodes_iff_exists_locallyBounded ..).mpr
    ⟨overflowStepKnowledgeStateFunction L P hsec _ he,
      overflowStepKnowledgeStateFunction_locallyBounded L P hsec _ he⟩

end Overflow

end Whir
