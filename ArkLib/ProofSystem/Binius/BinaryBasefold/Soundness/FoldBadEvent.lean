/-
Copyright (c) 2025 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen, Quang Dao
-/
module

public import ArkLib.ProofSystem.Binius.BinaryBasefold.Relations
public import ArkLib.Data.Probability.Instances

/-!
# Binary Basefold: the fresh folding bad event of one fold step

A fold step of Binary Basefold receives one challenge `r'ᵢ`. That challenge extends the prefix of
challenges received since the last committed oracle, the start of the current block. The fold
step's challenge causes a *fresh* folding bad event when the incremental folding bad event of the
current block (`IncrementalFoldingBadEvent`, `Compliance`) does not hold for the prefix and holds
for the prefix extended by `r'ᵢ`.

The main statement says that this fresh event is the only way a challenge creates a bad event: if
the incremental bad event `HasIncrementalBadEvent` holds after the challenge and the challenge did
not cause a fresh bad event, then it already held before the challenge. Completed blocks do not
change, and the current block changes only through its fresh event.

The statements are over the statements and oracle statements of `Basic` and the predicates of
`Relations`. The file imports neither the protocol specifications (`Spec.lean`) nor the legacy
oracle-reduction layer.

## Main definitions

* `CoreInteraction.foldStepBlockStart`, `CoreInteraction.foldStepBlockEnd`: the domain indices of
  the start and the end of the block of round `i`.
* `CoreInteraction.foldStepPrefixLen`, `CoreInteraction.foldStepPrefix`: the number of challenges
  received in the current block before round `i`, and those challenges.
* `CoreInteraction.FoldStepFreshBadEvent`: the fresh incremental folding bad event of the fold
  step's challenge.

## Main statements

* `CoreInteraction.foldStepPrefixLen_lt`: the prefix is shorter than a full block.
* `CoreInteraction.hasIncrementalBadEvent_of_not_foldStepFreshBadEvent`: outside the fresh event,
  the incremental bad event after the challenge implies the incremental bad event before it.

`prob_incrementalFoldingBadEvent_fresh_le` (`Soundness/Incremental.lean`) bounds the probability
of the fresh event over a uniform challenge.

## References

* [Diamond, B.E. and Posen, J., *Polylogarithmic proofs for multilinears over binary towers*][DP24]
  The fresh event is the per-challenge form of the folding bad event of Definition 4.20, used in
  the proof of Theorem 4.17.
-/

@[expose] public section

namespace Binius.BinaryBasefold.CoreInteraction
noncomputable section
open Finset AdditiveNTT Polynomial MvPolynomial
open Binius.BinaryBasefold
open scoped NNReal ProbabilityTheory

variable {r : ℕ} [NeZero r]
variable {L : Type} [Field L] [Fintype L] [DecidableEq L]
  [SampleableType L]
variable (𝔽q : Type) [Field 𝔽q] [Fintype 𝔽q] [DecidableEq 𝔽q]
  [hF₂ : Fact (Fintype.card 𝔽q = 2)]
variable [Algebra 𝔽q L]

omit [Fintype 𝔽q] in
local instance [Finite 𝔽q] : Fact (Nat.Prime (ringChar 𝔽q)) := ⟨CharP.prime_ringChar 𝔽q⟩

variable (β : Fin r → L) [hβ_lin_indep : Fact (LinearIndependent 𝔽q β)]
  [h_β₀_eq_1 : Fact (β 0 = 1)]
variable {ℓ 𝓡 ϑ : ℕ} [NeZero ℓ] [NeZero 𝓡] [NeZero ϑ]
variable {h_ℓ_add_R_rate : ℓ + 𝓡 < r}
variable [hdiv : Fact (ϑ ∣ ℓ)]
variable {Context : Type}

/-! ### The current block and its prefix of challenges -/

/-- The domain level of the oracle committed at the start of round `i`'s block. -/
@[reducible]
def foldStepBlockStart (i : Fin ℓ) : Fin r :=
  ⟨(getLastOracleDomainIndex ℓ ϑ i.castSucc).val,
    lt_r_of_lt_ℓ (h_ℓ_add_R_rate := h_ℓ_add_R_rate)
      (getLastOracleDomainIndex ℓ ϑ i.castSucc).isLt⟩

/-- The domain level at the end of round `i`'s folding block. -/
@[reducible]
def foldStepBlockEnd (i : Fin ℓ) : Fin r :=
  ⟨(foldStepBlockStart (h_ℓ_add_R_rate := h_ℓ_add_R_rate) (ϑ := ϑ) i).val + ϑ,
    lt_r_of_le_ℓ (h_ℓ_add_R_rate := h_ℓ_add_R_rate)
      (getLastOracleDomainIndex_add_ϑ_le ℓ ϑ i.castSucc)⟩

/-- The number of challenges already received in the current folding block. -/
def foldStepPrefixLen (i : Fin ℓ) : ℕ :=
  min ϑ (i.val - (getLastOracleDomainIndex ℓ ϑ i.castSucc).val)

omit [SampleableType L] [DecidableEq 𝔽q] in
/-- The current block prefix is shorter than a full block. -/
lemma foldStepPrefixLen_lt (i : Fin ℓ) : foldStepPrefixLen (ϑ := ϑ) i < ϑ := by
  unfold foldStepPrefixLen
  rw [sub_getLastOracleDomainIndex_castSucc_val]
  exact lt_of_le_of_lt (Nat.min_le_right _ _) (Nat.mod_lt _ (NeZero.pos ϑ))

/-- The challenges received since the last committed oracle. -/
def foldStepPrefix (i : Fin ℓ) (challenges : Fin i.val → L) :
    Fin (foldStepPrefixLen (ϑ := ϑ) i) → L := fun j =>
  challenges ⟨(getLastOracleDomainIndex ℓ ϑ i.castSucc).val + j.val, by
    clear h_ℓ_add_R_rate
    have hprefix := Nat.min_le_right ϑ (i.val -
      (getLastOracleDomainIndex ℓ ϑ i.castSucc).val)
    have hlast : (getLastOracleDomainIndex ℓ ϑ i.castSucc).val ≤ i.val := by
      rw [getLastOracleDomainIndex_castSucc_val]
      exact Nat.div_mul_le_self _ _
    have hj := j.isLt
    change j.val < min ϑ (i.val - (getLastOracleDomainIndex ℓ ϑ i.castSucc).val) at hj
    omega⟩

/-- The fresh incremental folding bad event of the fold step's challenge: the incremental bad event
of the last oracle block does not hold for the challenges received before and holds once the
challenge is appended. -/
@[reducible]
def FoldStepFreshBadEvent (i : Fin ℓ)
    (stmtOStmtIn : (Statement (L := L) Context i.castSucc) × (∀ j,
      OracleStatement 𝔽q β (ϑ := ϑ) (h_ℓ_add_R_rate := h_ℓ_add_R_rate) i.castSucc j))
    (r_i' : L) : Prop :=
  let stmtIdxBefore : Fin (ℓ + 1) := i.castSucc
  let challengesBefore : Fin stmtIdxBefore → L := stmtOStmtIn.1.challenges
  let j := getLastOraclePositionIndex ℓ ϑ i.castSucc
  let curOracleDomainIdx := foldStepBlockStart (h_ℓ_add_R_rate := h_ℓ_add_R_rate)
    (ϑ := ϑ) i
  let kBefore : ℕ := foldStepPrefixLen (ϑ := ϑ) i
  -- Since `kBefore < ϑ`, we have `kBefore + 1 ≤ ϑ`.
  have h_kBefore_lt : kBefore < ϑ := foldStepPrefixLen_lt i
  let destIdx := foldStepBlockEnd (h_ℓ_add_R_rate := h_ℓ_add_R_rate) (ϑ := ϑ) i
  let r_prefix : Fin kBefore → L := foldStepPrefix i challengesBefore
  let E_before :=
    Binius.BinaryBasefold.IncrementalFoldingBadEvent 𝔽q β
      (h_ℓ_add_R_rate := h_ℓ_add_R_rate)
      (block_start_idx := curOracleDomainIdx)
      (midIdx := ⟨curOracleDomainIdx.val + kBefore, by
        apply lt_r_of_le_ℓ (h_ℓ_add_R_rate := h_ℓ_add_R_rate)
        have h_add_le : curOracleDomainIdx.val + ϑ ≤ ℓ :=
          oracle_index_add_steps_le_ℓ ℓ ϑ (i := i.castSucc) (j := j)
        omega
      ⟩)
      (destIdx := destIdx) (k := kBefore)
      (h_k_le := Nat.min_le_left ϑ (stmtIdxBefore.val - curOracleDomainIdx.val))
      (h_midIdx := by simp only)
      (h_destIdx := rfl)
      (h_destIdx_le := getLastOracleDomainIndex_add_ϑ_le ℓ ϑ i.castSucc)
      (f_block_start := stmtOStmtIn.2 j)
      (r_challenges := r_prefix)
  let E_after :=
    Binius.BinaryBasefold.IncrementalFoldingBadEvent 𝔽q β
    (h_ℓ_add_R_rate := h_ℓ_add_R_rate)
    (block_start_idx := curOracleDomainIdx)
    (midIdx := ⟨curOracleDomainIdx.val + (kBefore + 1), by
      apply lt_r_of_le_ℓ (h_ℓ_add_R_rate := h_ℓ_add_R_rate)
      have h_add_le : curOracleDomainIdx.val + ϑ ≤ ℓ :=
        oracle_index_add_steps_le_ℓ ℓ ϑ (i := i.castSucc) (j := j)
      omega
    ⟩)
    (destIdx := destIdx) (k := kBefore + 1)
    (h_k_le := Nat.succ_le_of_lt h_kBefore_lt)
    (h_midIdx := by simp only)
    (h_destIdx := rfl)
    (h_destIdx_le := getLastOracleDomainIndex_add_ϑ_le ℓ ϑ i.castSucc)
    (f_block_start := stmtOStmtIn.2 j)
    (r_challenges := Fin.snoc r_prefix r_i')
  ¬ E_before ∧ E_after

/-! ### A bad event after the challenge is old or fresh -/

omit [Field L] [Fintype L] [DecidableEq L] [SampleableType L] in
private theorem fin_fun_heq_of_cast {m n : ℕ} (h : m = n)
    (f : Fin m → L) (g : Fin n → L)
    (hfg : ∀ i : Fin m, f i = g (Fin.cast h i)) :
    HEq f g := by
  subst h
  apply heq_of_eq
  funext i
  simpa using hfg i

omit [SampleableType L] [DecidableEq 𝔽q] in
/-- The challenge of round `i` does not affect an earlier block, which has already received all of
its challenges: if the incremental bad event of the block exists after the challenge, it existed
before. -/
private lemma incrementalBadEventAtBlock_castSucc_of_succ (i : Fin ℓ)
    (oStmt : ∀ j, OracleStatement 𝔽q β (ϑ := ϑ) (h_ℓ_add_R_rate := h_ℓ_add_R_rate) i.castSucc j)
    (challenges : Fin i.val → L) (r_i' : L) (j : Fin (toOutCodewordsCount ℓ ϑ i.castSucc))
    (h_old : j.val + 1 < toOutCodewordsCount ℓ ϑ i.castSucc)
    (hj : IncrementalBadEventAtBlock 𝔽q β i.succ
      (OracleFrontierIndex.mkFromStmtIdxCastSuccOfSucc i) oStmt (Fin.snoc challenges r_i') j) :
    IncrementalBadEventAtBlock 𝔽q β i.castSucc
      (OracleFrontierIndex.mkFromStmtIdx i.castSucc) oStmt challenges j := by
  unfold IncrementalBadEventAtBlock at hj ⊢
  dsimp at hj ⊢
  have h_k_full : j.val * ϑ + ϑ ≤ i.val := by
    exact oracle_block_k_next_le_i (ℓ := ℓ) (ϑ := ϑ) (i := i.castSucc) (j := j) (hj := h_old)
  have hk_after : min ϑ (i.val + 1 - j.val * ϑ) = ϑ := by
    omega
  have hk_before : min ϑ (i.val - j.val * ϑ) = ϑ := by
    omega
  let afterSlice : Fin ϑ → L := fun cId =>
    Fin.snoc (α := fun _ => L) challenges r_i'
      ⟨j.val * ϑ + cId.val, by
        have h_idx_lt : j.val * ϑ + cId.val < i.val := by
          exact lt_of_lt_of_le (Nat.add_lt_add_left cId.isLt (j.val * ϑ)) h_k_full
        exact lt_trans h_idx_lt (Nat.lt_succ_self i.val)⟩
  let beforeSlice : Fin ϑ → L := fun cId =>
    challenges
      ⟨j.val * ϑ + cId.val, by
        exact lt_of_lt_of_le (Nat.add_lt_add_left cId.isLt (j.val * ϑ)) h_k_full⟩
  have h_challenges : afterSlice = beforeSlice := by
    have h_slice :=
      getFoldingChallenges_init_succ_eq (r := r) (L := L) (𝓡 := 𝓡) (ϑ := ϑ)
        (i := i) (j := j) (challenges := Fin.snoc challenges r_i')
        (h := h_k_full)
    simp at h_slice
    exact h_slice.symm
  let blockStart : Fin r := ⟨j.val * ϑ, by
    exact lt_r_of_lt_ℓ (h_ℓ_add_R_rate := h_ℓ_add_R_rate)
      (oraclePositionToDomainIndex (ℓ := ℓ) (ϑ := ϑ) j).isLt⟩
  let blockDest : Fin r := ⟨j.val * ϑ + ϑ, by
    exact lt_r_of_le_ℓ (h_ℓ_add_R_rate := h_ℓ_add_R_rate)
      (oracle_index_add_steps_le_ℓ ℓ ϑ (i := i.castSucc) (j := j))⟩
  have hj_after_full :
      IncrementalFoldingBadEvent 𝔽q β
        (h_ℓ_add_R_rate := h_ℓ_add_R_rate)
        (block_start_idx := blockStart)
        (k := ϑ)
        (h_k_le := le_rfl)
        (midIdx := blockDest)
        (destIdx := blockDest)
        (h_midIdx := rfl)
        (h_destIdx := rfl)
        (h_destIdx_le := oracle_index_add_steps_le_ℓ ℓ ϑ (i := i.castSucc) (j := j))
        (f_block_start := oStmt j)
        (r_challenges := afterSlice) := by
    refine (incrementalFoldingBadEvent_congr 𝔽q β blockStart
      (hmid := by apply Fin.ext; dsimp [blockDest]; omega) (hk := hk_after)
      (h_k_le := Nat.min_le_left _ _) (h_k_le' := le_rfl)
      (h_midIdx := _) (h_midIdx' := _)
      (h_destIdx := _) (h_destIdx_le := _) (f := _) (rs := _) (rs' := _)
      (hrs := ?_)).mp hj
    apply fin_fun_heq_of_cast hk_after
    intro cId
    dsimp [afterSlice]
  have hj_before_full := hj_after_full
  rw [h_challenges] at hj_before_full
  refine (incrementalFoldingBadEvent_congr 𝔽q β blockStart
    (hmid := by apply Fin.ext; dsimp [blockDest]; omega) (hk := hk_before)
    (h_k_le := Nat.min_le_left _ _) (h_k_le' := le_rfl)
      (h_midIdx := _) (h_midIdx' := _)
    (h_destIdx := _) (h_destIdx_le := _) (f := _) (rs := _) (rs' := _)
    (hrs := ?_)).mpr hj_before_full
  apply fin_fun_heq_of_cast hk_before
  intro cId
  dsimp [beforeSlice]

omit [SampleableType L] in
omit [DecidableEq 𝔽q] in
/-- If the incremental bad event exists after the fold step's challenge but the challenge did not
cause a fresh bad event, it already existed before the challenge. -/
lemma hasIncrementalBadEvent_of_not_foldStepFreshBadEvent (i : Fin ℓ)
    (stmtOStmtIn : (Statement (L := L) Context i.castSucc) × (∀ j,
      OracleStatement 𝔽q β (ϑ := ϑ) (h_ℓ_add_R_rate := h_ℓ_add_R_rate) i.castSucc j))
    (r_i' : L)
    (h_bad_after : HasIncrementalBadEvent 𝔽q β i.succ
      (OracleFrontierIndex.mkFromStmtIdxCastSuccOfSucc i) stmtOStmtIn.2
      (Fin.snoc stmtOStmtIn.1.challenges r_i'))
    (h_not_fresh : ¬ FoldStepFreshBadEvent 𝔽q β (ϑ := ϑ)
      (h_ℓ_add_R_rate := h_ℓ_add_R_rate) (ℓ := ℓ) i stmtOStmtIn r_i') :
  HasIncrementalBadEvent 𝔽q β i.castSucc
      (OracleFrontierIndex.mkFromStmtIdx i.castSucc) stmtOStmtIn.2
      stmtOStmtIn.1.challenges := by
  classical
  unfold HasIncrementalBadEvent at h_bad_after ⊢
  rcases h_bad_after with ⟨j, hj⟩
  by_cases h_old : j.val + 1 < toOutCodewordsCount ℓ ϑ i.castSucc
  · exact ⟨j, incrementalBadEventAtBlock_castSucc_of_succ 𝔽q β i stmtOStmtIn.2
      stmtOStmtIn.1.challenges r_i' j h_old hj⟩
  · refine ⟨j, ?_⟩
    have hj_copy := hj
    dsimp at hj_copy ⊢
    have h_j_last : j = getLastOraclePositionIndex ℓ ϑ i.castSucc := by
      apply Fin.eq_of_val_eq
      have hj_lt : j.val < toOutCodewordsCount ℓ ϑ i.castSucc := by
        have hj_lt' := j.isLt
        simp only [OracleFrontierIndex.val_mkFromStmtIdxCastSuccOfSucc] at hj_lt'
        exact hj_lt'
      have h_val : j.val = toOutCodewordsCount ℓ ϑ i.castSucc - 1 := by
        omega
      dsimp [getLastOraclePositionIndex]
      exact h_val
    subst j
    dsimp [FoldStepFreshBadEvent] at h_not_fresh
    have h_j_val : (getLastOraclePositionIndex ℓ ϑ i.castSucc).val = i.val / ϑ :=
      getLastOraclePositionIndex_castSucc_val ℓ ϑ i
    have h_diff_lt :
        i.val - (getLastOraclePositionIndex ℓ ϑ i.castSucc).val * ϑ < ϑ := by
      rw [h_j_val, Nat.mul_comm, ← Nat.mod_eq_sub_mul_div]
      exact Nat.mod_lt i.val (Nat.pos_of_neZero ϑ)
    have h_diff_eq :
        i.val - (getLastOraclePositionIndex ℓ ϑ i.castSucc).val * ϑ = i.val % ϑ := by
      rw [h_j_val, Nat.mul_comm, ← Nat.mod_eq_sub_mul_div]
    have h_last_le :
        (getLastOraclePositionIndex ℓ ϑ i.castSucc).val * ϑ ≤ i.val := by
      rw [h_j_val, Nat.mul_comm]
      have h_div := Nat.div_mul_le_self i.val ϑ
      rw [Nat.mul_comm] at h_div
      exact h_div
    have hk_after_last :
        min ϑ (i.val + 1 - (getLastOraclePositionIndex ℓ ϑ i.castSucc).val * ϑ) =
          min ϑ (i.val - (getLastOraclePositionIndex ℓ ϑ i.castSucc).val * ϑ) + 1 := by
      rw [show i.val + 1 - (getLastOraclePositionIndex ℓ ϑ i.castSucc).val * ϑ =
          (i.val - (getLastOraclePositionIndex ℓ ϑ i.castSucc).val * ϑ) + 1 by
            omega]
      rw [h_diff_eq]
      omega
    let kBefore : ℕ := min ϑ (i.val - (getLastOraclePositionIndex ℓ ϑ i.castSucc).val * ϑ)
    let prefixSlice : Fin kBefore → L := fun cId =>
      stmtOStmtIn.1.challenges
        ⟨(getLastOraclePositionIndex ℓ ϑ i.castSucc).val * ϑ + cId.val, by
          have h_idx_lt :
              (getLastOraclePositionIndex ℓ ϑ i.castSucc).val * ϑ + cId.val < i.val := by
            omega
          exact h_idx_lt⟩
    let afterSlice : Fin (kBefore + 1) → L := fun cId =>
      Fin.snoc (α := fun _ => L) stmtOStmtIn.1.challenges r_i'
        ⟨(getLastOraclePositionIndex ℓ ϑ i.castSucc).val * ϑ + cId.val, by
          have h_cId_le : cId.val ≤ kBefore := by
            exact Nat.lt_succ_iff.mp cId.isLt
          have h_idx_le :
              (getLastOraclePositionIndex ℓ ϑ i.castSucc).val * ϑ + cId.val ≤ i.val := by
            dsimp [kBefore] at h_cId_le
            omega
          exact lt_of_le_of_lt h_idx_le (Nat.lt_succ_self i.val)⟩
    let freshSlice : Fin (kBefore + 1) → L := Fin.snoc (α := fun _ => L) prefixSlice r_i'
    have h_after_challenges : afterSlice = freshSlice := by
      funext cId
      by_cases h_lt : cId.val < kBefore
      · have h_idx_lt :
            (getLastOraclePositionIndex ℓ ϑ i.castSucc).val * ϑ + cId.val < i.val := by
          dsimp [kBefore] at h_lt
          omega
        exact (Fin.snoc_castSucc (α := fun _ => L) (p := stmtOStmtIn.1.challenges)
          (x := r_i') ⟨_, h_idx_lt⟩).trans
          (Fin.snoc_castSucc (α := fun _ => L) (p := prefixSlice) (x := r_i') ⟨cId.val, h_lt⟩).symm
      · have h_eq_last :
            cId.val = kBefore := by
          omega
        have h_idx_eq :
            (getLastOraclePositionIndex ℓ ϑ i.castSucc).val * ϑ + cId.val = i.val := by
          rw [h_eq_last]
          dsimp [kBefore]
          omega
        obtain rfl : cId = Fin.last kBefore := Fin.ext h_eq_last
        exact ((congrArg (Fin.snoc (α := fun _ => L) stmtOStmtIn.1.challenges r_i')
          (Fin.ext h_idx_eq : (_ : Fin (↑i.castSucc + 1)) = Fin.last _)).trans
          (Fin.snoc_last (α := fun _ => L) _ _)).trans
          (Fin.snoc_last (α := fun _ => L) (p := prefixSlice) r_i').symm
    let blockStart : Fin r := ⟨(getLastOraclePositionIndex ℓ ϑ i.castSucc).val * ϑ, by
      exact lt_r_of_le_ℓ (h_ℓ_add_R_rate := h_ℓ_add_R_rate)
        (Nat.le_of_lt (lt_of_le_of_lt h_last_le i.isLt))⟩
    let blockMidAfter : Fin r :=
      ⟨(getLastOraclePositionIndex ℓ ϑ i.castSucc).val * ϑ + (kBefore + 1), by
        apply lt_r_of_le_ℓ (h_ℓ_add_R_rate := h_ℓ_add_R_rate)
        dsimp [kBefore]
        omega⟩
    let blockDest : Fin r := ⟨(getLastOraclePositionIndex ℓ ϑ i.castSucc).val * ϑ + ϑ, by
      exact lt_r_of_le_ℓ (h_ℓ_add_R_rate := h_ℓ_add_R_rate)
        (oracle_index_add_steps_le_ℓ ℓ ϑ (i := i.castSucc)
          (j := getLastOraclePositionIndex ℓ ϑ i.castSucc))⟩
    have h_after_last_afterSlice :
        IncrementalFoldingBadEvent 𝔽q β
          (h_ℓ_add_R_rate := h_ℓ_add_R_rate)
          (block_start_idx := blockStart)
          (k := kBefore + 1)
          (h_k_le := by
            dsimp [kBefore]
            omega)
          (midIdx := blockMidAfter)
          (destIdx := blockDest)
          (h_midIdx := rfl)
          (h_destIdx := rfl)
          (h_destIdx_le := oracle_index_add_steps_le_ℓ ℓ ϑ (i := i.castSucc)
            (j := getLastOraclePositionIndex ℓ ϑ i.castSucc))
          (f_block_start := stmtOStmtIn.2 (getLastOraclePositionIndex ℓ ϑ i.castSucc))
          (r_challenges := afterSlice) := by
      refine (incrementalFoldingBadEvent_congr 𝔽q β blockStart
        (hmid := by apply Fin.ext; dsimp [blockStart, blockMidAfter, kBefore]; omega)
        (hk := hk_after_last) (h_k_le := Nat.min_le_left _ _)
        (h_k_le' := by omega) (h_midIdx := _)
        (h_midIdx' := _) (h_destIdx := _) (h_destIdx_le := _) (f := _)
        (rs := _) (rs' := _) (hrs := ?_)).mp hj_copy
      apply fin_fun_heq_of_cast hk_after_last
      intro cId
      dsimp [afterSlice]
    have h_after_last' := h_after_last_afterSlice
    rw [h_after_challenges] at h_after_last'
    by_contra h_before_false
    exact h_not_fresh ⟨h_before_false, h_after_last'⟩

end
end Binius.BinaryBasefold.CoreInteraction
