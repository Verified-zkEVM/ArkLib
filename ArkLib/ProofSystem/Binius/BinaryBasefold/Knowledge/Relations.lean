/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen, Quang Dao, Alexander Hicks
-/
module

public import ArkLib.ProofSystem.Binius.BinaryBasefold.Basic
public import ArkLib.ProofSystem.Binius.BinaryBasefold.Bridge
public import ArkLib.ProofSystem.Binius.BinaryBasefold.Compliance

/-!
# The relations of round-by-round knowledge soundness of Binary Basefold

This file states the relations between the pieces of Binary Basefold on the interaction layer
([DP24], Construction 4.12) for its round-by-round knowledge soundness. Numbered references are to
the May 2026 revision of [DP24] (ePrint 2024/504). The plan is in
`docs/design/interaction-rebuild/D18-binary-basefold.md`, sections 7.1 and 7.2.

The relations follow the legacy `KnowledgeInvariant`: a folding bad event has happened, or the
claim and the committed words are those of the witness `t`. Before round `j` of block `b`, on the
claim `s`, the challenges `r'` and the words `w = (f⁽⁰⁾, f⁽ϑ⁾, …, f⁽ϑᵇ⁾)`, the relation is

  `Bad ∨ (s = honestClaim r t r' ∧ Close f⁽⁰⁾ t ∧ Consistent)`.

* `Bad` (`HasFoldingBadEvent`) is the legacy `IncrementalFoldingBadEvent` of some block: of a
  completed block `c < b` with all its `ϑ` challenges, or of block `b` with its first `j`
  challenges.
* `Close f⁽⁰⁾ t` (`CloseToCommitment`) says that `f⁽⁰⁾`, restricted to `S⁽⁰⁾`, is within the
  unique-decoding radius of the commitment `encode β t`. It is the legacy
  `FirstOracleWitnessConsistent` (`closeToCommitment_iff_firstOracleWitnessConsistent`).
* `Consistent` (`FoldingConsistent`) is the legacy `IsCompliant` of each completed block: word `c`
  is compliant with word `c + 1` for the challenges of block `c`. Word `c` is fiberwise close to
  the code, word `c + 1` is within unique-decoding distance of the code, and folding the decoded
  codeword of word `c` by the challenges gives the decoded codeword of word `c + 1`.

The legacy predicates live on CompPoly's domains `sDomain 𝔽q β' hrate i`. The relations read the
new words `L → L` there by restriction, through the bridge
(`ArkLib.ProofSystem.Binius.BinaryBasefold.Bridge`).

## Main definitions

* `challengeSlice r' a m`: the challenges `r'_a, …, r'_{a+m-1}`.
* `BlockBadEvent c f rc`, `BlockCompliant c f g rc`: the legacy folding bad event and compliance
  of block `c`.
* `HasFoldingBadEvent b j r' w`, `FoldingConsistent b j r' w`: some block has a bad event, and
  every completed block is compliant, before round `j` of block `b`.
* `CloseToCommitment β f t`: `f` is within the unique-decoding radius of `encode β t` on `S⁽⁰⁾`.
* `knowledgeRel β`: the input relation of Binary Basefold, `s = t(r)` and `Close f⁽⁰⁾ t`.
* `roundKnowledgeRel β r b j`: the relation before round `j` of block `b`.
* `finalKnowledgeRel r`: the relation after the final value `c`, with witness `Unit`.

## Main statements

* `closeToCommitment_iff_firstOracleWitnessConsistent`: `Close` is the legacy
  `FirstOracleWitnessConsistent`.
* `closeToCommitment_unique`: a word is close to the commitment of at most one `t`.
* `roundKnowledgeRel_zero_iff`: the relation before round `0` of block `0` is `knowledgeRel`.
* `hasFoldingBadEvent_snoc_iff`, `foldingConsistent_snoc_iff`: how `Bad` and `Consistent` change
  at a challenge inside block `b`.

## Implementation notes

* **Section variables.** The relations take the legacy domain data as section variables: a field
  `𝔽q` with two elements, `β' : Fin d → L` linearly independent over `𝔽q` with `β' 0 = 1`,
  `[NeZero R]`, and the strict rate bound `hrate : ϑ * (k + 1) + R < d` (D18, section 7.3). The
  statements that compare with the protocol also take `hbasis : ∀ j : Fin d, β j = β' j`.
* **Per-block predicates.** The legacy `HasIncrementalBadEvent` and `OracleFoldingConsistent`
  quantify over the oracle positions of the legacy statement. Here the words form a history
  `Fin (b + 1) → L → L`, and the relations apply the block-local legacy predicates
  `IncrementalFoldingBadEvent` and `IsCompliant` to each block. The content is the same.
* **Out-of-range blocks.** `BlockBadEvent c` and `BlockCompliant c` assert `c ≤ k` and build the
  legacy indices from it. For `c > k` both are false. Every use has `c ≤ k`.
* **Statements as projections.** The relations read the statement `((s, r'), w)` by projections,
  as `claimLanguage` does, so that a relation on a pair unfolds without a `match`.

## References

* [Diamond, B. E. and Posen, J., *Polylogarithmic Proofs for Multilinears over Binary Towers*][DP24]
-/

@[expose] public section

namespace Binius.BinaryBasefold

open AdditiveNTT
open Sumcheck (Input)

/-! ### Challenges and indices -/

section Indices

/-- The end `ϑ * c + ϑ` of block `c` is at most the start `ϑ * b` of a later block `b > c`. -/
theorem blockEnd_le_of_lt {ϑ c b : ℕ} (h : c < b) : ϑ * c + ϑ ≤ ϑ * b := by
  rw [← Nat.mul_add_one]
  exact Nat.mul_le_mul_left ϑ h

/-- The end `ϑ * c + ϑ` of block `c ≤ k` is at most `ℓ = ϑ * (k + 1)`. -/
theorem blockEnd_le {ϑ c k : ℕ} (h : c ≤ k) : ϑ * c + ϑ ≤ ϑ * (k + 1) :=
  blockEnd_le_of_lt (Nat.lt_add_one_of_le h)

variable {L : Type}

/-- **The challenges `r'_a, …, r'_{a+m-1}`** of the challenges `r'` drawn so far. The challenges
of block `c` are the slice from `a = ϑ * c`. -/
def challengeSlice {n : ℕ} (r' : Fin n → L) (a m : ℕ) (h : a + m ≤ n) : Fin m → L :=
  fun i => r' ⟨a + i, by omega⟩

/-- A slice that ends before the last challenge does not see it. -/
@[simp]
theorem challengeSlice_snoc_of_le {n : ℕ} (r' : Fin n → L) (y : L) (a m : ℕ) (h : a + m ≤ n)
    (h' : a + m ≤ n + 1) :
    challengeSlice (Fin.snoc r' y : Fin (n + 1) → L) a m h' = challengeSlice r' a m h := by
  funext i
  exact Fin.snoc_castSucc (α := fun _ => L) (p := r') (x := y) ⟨a + i, by omega⟩

/-- A slice that ends at the last challenge `y` is the shorter slice with `y` appended. -/
theorem challengeSlice_snoc_last {n : ℕ} (r' : Fin n → L) (y : L) (a m : ℕ) (h : a + m = n)
    (h' : a + (m + 1) ≤ n + 1) :
    challengeSlice (Fin.snoc r' y : Fin (n + 1) → L) a (m + 1) h' =
      Fin.snoc (challengeSlice r' a m h.le) y := by
  funext i
  induction i using Fin.lastCases with
  | last =>
    rw [Fin.snoc_last, challengeSlice]
    convert Fin.snoc_last (α := fun _ => L) (p := r') (x := y) using 2
    exact Fin.ext (by simp only [Fin.val_last]; omega)
  | cast i =>
    rw [Fin.snoc_castSucc]
    exact Fin.snoc_castSucc (α := fun _ => L) (p := r') (x := y) ⟨a + i, by omega⟩

end Indices

variable {L : Type} [Field L] [Fintype L] [DecidableEq L]
variable (𝔽q : Type) [Field 𝔽q] [Fintype 𝔽q] [Fact (Fintype.card 𝔽q = 2)] [Algebra 𝔽q L]
variable {d : ℕ} [NeZero d] (β' : Fin d → L) [Fact (LinearIndependent 𝔽q β')]
variable [Fact (β' 0 = 1)] {ϑ k R : ℕ} [NeZero R] (hrate : ϑ * (k + 1) + R < d)

/-! ### The predicates of a block -/

section Blocks

/-- **The folding bad event of block `c`** after its first `m ≤ ϑ` challenges `rc`, on the word
`f = f⁽ϑᶜ⁾`: the legacy `IncrementalFoldingBadEvent` of the block from `S⁽ϑᶜ⁾` to `S⁽ϑᶜ⁺ϑ⁾`, on
the restriction of `f` to `S⁽ϑᶜ⁾`. With `m = ϑ` it is the legacy `FoldingBadEvent` of the block.
It is false for `c > k`. -/
def BlockBadEvent (c : ℕ) {m : ℕ} (f : L → L) (rc : Fin m → L) : Prop :=
  ∃ (hc : c ≤ k) (hm : m ≤ ϑ),
    IncrementalFoldingBadEvent 𝔽q β' (h_ℓ_add_R_rate := hrate)
      (block_start_idx := ⟨ϑ * c, by have := blockEnd_le (ϑ := ϑ) hc; omega⟩)
      (midIdx := ⟨ϑ * c + m, by have := blockEnd_le (ϑ := ϑ) hc; omega⟩)
      (destIdx := ⟨ϑ * c + ϑ, by have := blockEnd_le (ϑ := ϑ) hc; omega⟩)
      m hm rfl rfl (blockEnd_le hc) (fun y => f y) rc

/-- **Compliance of block `c`** with the challenges `rc` of the block: the legacy `IsCompliant` of
the restrictions of `f = f⁽ϑᶜ⁾` to `S⁽ϑᶜ⁾` and of `g` to `S⁽ϑᶜ⁺ϑ⁾`. Both are within the
unique-decoding radius, `f` fiberwise, and the decoded `f` folds by `rc` to the decoded `g`. It is
false for `c > k`. -/
def BlockCompliant (c : ℕ) (f g : L → L) (rc : Fin ϑ → L) : Prop :=
  ∃ hc : c ≤ k,
    IsCompliant 𝔽q β' (h_ℓ_add_R_rate := hrate)
      ⟨ϑ * c, by have := blockEnd_le (ϑ := ϑ) hc; omega⟩
      (destIdx := ⟨ϑ * c + ϑ, by
        have := blockEnd_le (ϑ := ϑ) hc; omega⟩)
      ϑ rfl (blockEnd_le hc) (fun y => f y) (fun y => g y) rc

/-- A block has no folding bad event before its first challenge. -/
theorem not_blockBadEvent_zero (c : ℕ) (f : L → L) (rc : Fin 0 → L) :
    ¬ BlockBadEvent 𝔽q β' hrate c f rc := by
  rintro ⟨hc, hm, hbad⟩
  exact not_incrementalFoldingBadEvent_zero 𝔽q β' _ 0 rfl rfl rfl _ _ _ hbad

end Blocks

/-! ### Bad events and consistency before a round -/

section Rounds

/-- **Some block has a folding bad event** before round `j` of block `b`, on the challenges `r'`
and the words `w = (f⁽⁰⁾, f⁽ϑ⁾, …, f⁽ϑᵇ⁾)`: a completed block `c < b` with its `ϑ` challenges, or
block `b` with its first `j` challenges. It is the legacy `HasIncrementalBadEvent`. -/
def HasFoldingBadEvent (b j : ℕ) (r' : Fin (ϑ * b + j) → L) (w : Fin (b + 1) → L → L) : Prop :=
  (∃ c : Fin b, BlockBadEvent 𝔽q β' hrate c (w c.castSucc)
      (challengeSlice r' (ϑ * c) ϑ (by have := blockEnd_le_of_lt (ϑ := ϑ) c.isLt; omega))) ∨
    BlockBadEvent 𝔽q β' hrate b (w (Fin.last b)) (challengeSlice r' (ϑ * b) j le_rfl)

/-- **The completed blocks are compliant** before round `j` of block `b`: for each block `c < b`,
word `c` is compliant with word `c + 1` for the challenges of block `c`. It is the legacy
`OracleFoldingConsistent`. -/
def FoldingConsistent (b j : ℕ) (r' : Fin (ϑ * b + j) → L) (w : Fin (b + 1) → L → L) : Prop :=
  ∀ c : Fin b, BlockCompliant 𝔽q β' hrate c (w c.castSucc) (w c.succ)
    (challengeSlice r' (ϑ * c) ϑ (by have := blockEnd_le_of_lt (ϑ := ϑ) c.isLt; omega))

/-- **`Bad` after a challenge of block `b`.** After the challenge `y` of round `j`, some block has
a bad event iff a completed block had one before, or block `b` has one with `y` appended to its
challenges. -/
theorem hasFoldingBadEvent_snoc_iff {b j : ℕ} (r' : Fin (ϑ * b + j) → L) (y : L)
    (w : Fin (b + 1) → L → L) :
    HasFoldingBadEvent 𝔽q β' hrate b (j + 1) (Fin.snoc r' y) w ↔
      (∃ c : Fin b, BlockBadEvent 𝔽q β' hrate c (w c.castSucc)
        (challengeSlice r' (ϑ * c) ϑ (by have := blockEnd_le_of_lt (ϑ := ϑ) c.isLt; omega))) ∨
      BlockBadEvent 𝔽q β' hrate b (w (Fin.last b))
        (Fin.snoc (challengeSlice r' (ϑ * b) j le_rfl) y) := by
  unfold HasFoldingBadEvent
  rw [challengeSlice_snoc_last r' y (ϑ * b) j rfl]
  refine or_congr_left (exists_congr fun c => ?_)
  rw [challengeSlice_snoc_of_le r' y _ _ (by have := blockEnd_le_of_lt (ϑ := ϑ) c.isLt; omega)]

/-- **`Consistent` does not change at a challenge of block `b`**: it reads only the challenges of
the completed blocks. -/
theorem foldingConsistent_snoc_iff {b j : ℕ} (r' : Fin (ϑ * b + j) → L) (y : L)
    (w : Fin (b + 1) → L → L) :
    FoldingConsistent 𝔽q β' hrate b (j + 1) (Fin.snoc r' y) w ↔
      FoldingConsistent 𝔽q β' hrate b j r' w := by
  refine forall_congr' fun c => ?_
  rw [challengeSlice_snoc_of_le r' y _ _ (by have := blockEnd_le_of_lt (ϑ := ϑ) c.isLt; omega)]

end Rounds

/-! ### Closeness to the commitment -/

section Close

variable {ℓ : ℕ}

omit [Fintype L] [DecidableEq L] in
/-- **`t` as a legacy multilinear polynomial**: the `MvPolynomial` of the computable
polynomial `t`, of degree at most `1` in each variable. -/
noncomputable def toMultilinearPoly (t : Input L 1 ℓ) : MultilinearPoly L ℓ :=
  ⟨CPoly.fromCMvPolynomial t.val, by
    classical
    rw [MvPolynomial.mem_restrictDegree_iff_sup]
    intro i
    rw [← MvPolynomial.degreeOf_def, ← congrFun (CPoly.degreeOf_equiv (S := L) (p := t.val)) i]
    exact t.property i⟩

omit [Fintype L] [DecidableEq L] in
/-- Distinct witnesses are distinct legacy multilinear polynomials. -/
theorem toMultilinearPoly_injective :
    Function.Injective (toMultilinearPoly (L := L) (ℓ := ℓ)) := by
  classical
  exact fun _ _ h => Subtype.ext (CPoly.fromCMvPolynomial_injective (congrArg Subtype.val h))

variable (β : ℕ → L)

/-- **`f⁽⁰⁾` is close to the commitment of `t`**: restricted to `S⁽⁰⁾`, the word `f` is within
the unique-decoding radius of the commitment `encode β t`, that is
`2 · Δ(f, encode β t) < d₀` on `S⁽⁰⁾`. It is the legacy `FirstOracleWitnessConsistent`
(`closeToCommitment_iff_firstOracleWitnessConsistent`). -/
def CloseToCommitment (f : L → L) (t : Input L 1 (ϑ * (k + 1))) : Prop :=
  PairUniqueDecodingClose 𝔽q β' (h_ℓ_add_R_rate := hrate) 0 (fun y => f y) (fun y => encode β t y)

variable {β}

omit [NeZero R] in
/-- **`Close` is the legacy `FirstOracleWitnessConsistent`**, through the bridge
`encode_eq_polyToOracleFunc`. -/
theorem closeToCommitment_iff_firstOracleWitnessConsistent (hbasis : ∀ j : Fin d, β j = β' j)
    (f : L → L) (t : Input L 1 (ϑ * (k + 1))) :
    CloseToCommitment 𝔽q β' hrate β f t ↔
      FirstOracleWitnessConsistent 𝔽q β' (h_ℓ_add_R_rate := hrate) (toMultilinearPoly t)
        (fun y => f y) := by
  rw [CloseToCommitment, encode_eq_polyToOracleFunc 𝔽q hbasis hrate t]
  rfl

/-- **A word is close to the commitment of at most one `t`**, by unique decoding: the legacy
decoder `extractMlp` returns `t` for every `t` whose commitment is close
(`extractMlp_eq_some_iff_pairUniqueDecodingClose`). -/
theorem closeToCommitment_unique (hbasis : ∀ j : Fin d, β j = β' j) (hϑ : 0 < ϑ) {f : L → L}
    {t t' : Input L 1 (ϑ * (k + 1))} (ht : CloseToCommitment 𝔽q β' hrate β f t)
    (ht' : CloseToCommitment 𝔽q β' hrate β f t') : t = t' := by
  classical
  have : NeZero (ϑ * (k + 1)) := ⟨Nat.mul_ne_zero hϑ.ne' (Nat.succ_ne_zero k)⟩
  rw [closeToCommitment_iff_firstOracleWitnessConsistent 𝔽q β' hrate hbasis] at ht ht'
  have hdec := extractMlp_eq_some_iff_pairUniqueDecodingClose 𝔽q β' (h_ℓ_add_R_rate := hrate)
    (fun y => f y)
  exact toMultilinearPoly_injective
    (Option.some_injective _ (((hdec _).mpr ht).symm.trans ((hdec _).mpr ht')))

end Close

/-! ### The relations -/

section Relations

variable (β : ℕ → L)

/-- **The input relation of `basefoldTable`**: the claim is `tableInnerProduct ℓ A t`, and the
input word `w 0` is close to `encode β t`. -/
def knowledgeRelTable :
    Set (((L × (ℕ → L)) × (Fin 1 → L → L)) × Input L 1 (ϑ * (k + 1))) :=
  {(((s, A), w), t) |
    s = tableInnerProduct (ϑ * (k + 1)) A t ∧ CloseToCommitment 𝔽q β' hrate β (w 0) t}

omit [Fact (Fintype.card 𝔽q = 2)] [Fact (β' 0 = 1)] [NeZero R] in
@[simp]
theorem mem_knowledgeRelTable_iff (x : (L × (ℕ → L)) × (Fin 1 → L → L))
    (t : Input L 1 (ϑ * (k + 1))) :
    (x, t) ∈ knowledgeRelTable 𝔽q β' hrate β ↔
      x.1.1 = tableInnerProduct (ϑ * (k + 1)) x.1.2 t ∧
        CloseToCommitment 𝔽q β' hrate β (x.2 0) t :=
  Iff.rfl

/-- **The input relation of Binary Basefold** (D18, section 7.1) is the set of pairs of an
input `((s, r), w)` and a witness `t` such that `s = t(r)` and the word `w 0` is close to the
commitment of `t` (`CloseToCommitment`). The input relation of completeness, `inputRel β`,
requires the stronger condition `w 0 = encode β t`. -/
def knowledgeRel :
    Set (((L × (Fin (ϑ * (k + 1)) → L)) × (Fin 1 → L → L)) × Input L 1 (ϑ * (k + 1))) :=
  {q | q.1.1.1 = q.2.val.eval q.1.1.2 ∧ CloseToCommitment 𝔽q β' hrate β (q.1.2 0) q.2}

omit [Fact (Fintype.card 𝔽q = 2)] [Fact (β' 0 = 1)] [NeZero R] in
@[simp]
theorem mem_knowledgeRel_iff (x : (L × (Fin (ϑ * (k + 1)) → L)) × (Fin 1 → L → L))
    (t : Input L 1 (ϑ * (k + 1))) :
    (x, t) ∈ knowledgeRel 𝔽q β' hrate β ↔
      x.1.1 = t.val.eval x.1.2 ∧ CloseToCommitment 𝔽q β' hrate β (x.2 0) t :=
  Iff.rfl

/-- **The relation before round `j` of block `b` for a general multiplier table `A`**. -/
def roundKnowledgeRelTable (A : ℕ → L) (b j : ℕ) :
    Set (((L × (Fin (ϑ * b + j) → L)) × (Fin (b + 1) → L → L)) × Input L 1 (ϑ * (k + 1))) :=
  {(((s, r'), w), t) | HasFoldingBadEvent 𝔽q β' hrate b j r' w ∨
    (s = tableHonestClaim A t r' ∧ CloseToCommitment 𝔽q β' hrate β (w 0) t ∧
      FoldingConsistent 𝔽q β' hrate b j r' w)}

@[simp]
theorem mem_roundKnowledgeRelTable_iff (A : ℕ → L) (b j : ℕ)
    (x : (L × (Fin (ϑ * b + j) → L)) × (Fin (b + 1) → L → L)) (t : Input L 1 (ϑ * (k + 1))) :
    (x, t) ∈ roundKnowledgeRelTable 𝔽q β' hrate β A b j ↔
      HasFoldingBadEvent 𝔽q β' hrate b j x.1.2 x.2 ∨
        (x.1.1 = tableHonestClaim A t x.1.2 ∧ CloseToCommitment 𝔽q β' hrate β (x.2 0) t ∧
          FoldingConsistent 𝔽q β' hrate b j x.1.2 x.2) :=
  Iff.rfl

/-- **The relation before round `j` of block `b`** (D18, section 7.2) is the set of pairs of a
statement `((s, r'), w)` and a witness `t` satisfying the following condition for evaluation point
`r`, challenges `r'` and words `w = (f⁽⁰⁾, f⁽ϑ⁾, …, f⁽ϑᵇ⁾)`.

  `Bad ∨ (s = honestClaim r t r' ∧ Close f⁽⁰⁾ t ∧ Consistent)`.

`Bad` is `HasFoldingBadEvent`, `Close` is `CloseToCommitment` and `Consistent` is
`FoldingConsistent`. Before round `0` of block `0` it is `knowledgeRel`
(`roundKnowledgeRel_zero_iff`). -/
def roundKnowledgeRel (r : Fin (ϑ * (k + 1)) → L) (b j : ℕ) :
    Set (((L × (Fin (ϑ * b + j) → L)) × (Fin (b + 1) → L → L)) × Input L 1 (ϑ * (k + 1))) :=
  roundKnowledgeRelTable 𝔽q β' hrate β (eqTable r) b j

@[simp]
theorem mem_roundKnowledgeRel_iff (r : Fin (ϑ * (k + 1)) → L) (b j : ℕ)
    (x : (L × (Fin (ϑ * b + j) → L)) × (Fin (b + 1) → L → L)) (t : Input L 1 (ϑ * (k + 1))) :
    (x, t) ∈ roundKnowledgeRel 𝔽q β' hrate β r b j ↔
      HasFoldingBadEvent 𝔽q β' hrate b j x.1.2 x.2 ∨
        (x.1.1 = honestClaim r t x.1.2 ∧ CloseToCommitment 𝔽q β' hrate β (x.2 0) t ∧
          FoldingConsistent 𝔽q β' hrate b j x.1.2 x.2) :=
  Iff.rfl

/-- The set of input pairs for `basefoldTable` at the start of block zero. -/
def initialRoundKnowledgeRelTable :
    Set (((L × (ℕ → L)) × (Fin 1 → L → L)) × Input L 1 (ϑ * (k + 1))) :=
  {(((s, A), w), t) | (((s, ![]), w), t) ∈ roundKnowledgeRelTable 𝔽q β' hrate β A 0 0}

/-- The set of input pairs at the start of block zero. Read the evaluation point from the input
and keep the claim, the word and the witness, starting with an empty challenge history. -/
def initialRoundKnowledgeRel :
    Set (((L × (Fin (ϑ * (k + 1)) → L)) × (Fin 1 → L → L)) × Input L 1 (ϑ * (k + 1))) :=
  {q | (((q.1.1.1, ![]), q.1.2), q.2) ∈ roundKnowledgeRel 𝔽q β' hrate β q.1.1.2 0 0}

/-- **The language after the final value `c` for a general multiplier evaluator `evalA`**. -/
def finalKnowledgeLanguageWith (evalA : (Fin (ϑ * (k + 1)) → L) → L) :
    Set ((L × (Fin (ϑ * (k + 1)) → L) × L) × (Fin (k + 1) → L → L)) :=
  {((s', r', c), w) | HasFoldingBadEvent 𝔽q β' hrate k ϑ r' w ∨
    (s' = evalA r' * c ∧ FoldingConsistent 𝔽q β' hrate k ϑ r' w ∧
      BlockCompliant 𝔽q β' hrate k (w (Fin.last k)) (fun _ => c)
        (challengeSlice r' (ϑ * k) ϑ le_rfl))}

/-- The set of pairs of a statement in `finalKnowledgeLanguageWith` and the unit witness. -/
def finalKnowledgeRelWith (evalA : (Fin (ϑ * (k + 1)) → L) → L) :
    Set (((L × (Fin (ϑ * (k + 1)) → L) × L) × (Fin (k + 1) → L → L)) × Unit) :=
  (finalKnowledgeLanguageWith 𝔽q β' hrate evalA).unitRelation

@[simp]
theorem mem_finalKnowledgeRelWith_iff (evalA : (Fin (ϑ * (k + 1)) → L) → L)
    (x : (L × (Fin (ϑ * (k + 1)) → L) × L) × (Fin (k + 1) → L → L)) (u : Unit) :
    (x, u) ∈ finalKnowledgeRelWith 𝔽q β' hrate evalA ↔
      x ∈ finalKnowledgeLanguageWith 𝔽q β' hrate evalA :=
  Iff.rfl

/-- **The language after the final value `c`** (D18, section 7.2) consists of the final claims
`s'`, challenges `r'` of length `ℓ = ϑ(k + 1)`, values `c` and words `w = (f⁽⁰⁾, …, f⁽ϑᵏ⁾)`
that satisfy the following condition.

  `Bad ∨ (s' = eq̃(r, r') · c ∧ Consistent ∧ word k is compliant with the constant c)`.

`Bad` and `Consistent` are those of block `k` after its `ϑ` challenges, and the last conjunct is
the compliance of block `k` with the constant word `c`. Together the last two are the legacy
`FinalSumcheckOracleConsistent`. -/
def finalKnowledgeLanguage (r : Fin (ϑ * (k + 1)) → L) :
    Set ((L × (Fin (ϑ * (k + 1)) → L) × L) × (Fin (k + 1) → L → L)) :=
  finalKnowledgeLanguageWith 𝔽q β' hrate (eqTilde r)

/-- The set of pairs of a statement in `finalKnowledgeLanguage` and the unit witness. -/
def finalKnowledgeRel (r : Fin (ϑ * (k + 1)) → L) :
    Set (((L × (Fin (ϑ * (k + 1)) → L) × L) × (Fin (k + 1) → L → L)) × Unit) :=
  (finalKnowledgeLanguage 𝔽q β' hrate r).unitRelation

@[simp]
theorem mem_finalKnowledgeRel_iff (r : Fin (ϑ * (k + 1)) → L)
    (x : (L × (Fin (ϑ * (k + 1)) → L) × L) × (Fin (k + 1) → L → L)) (u : Unit) :
    (x, u) ∈ finalKnowledgeRel 𝔽q β' hrate r ↔ x ∈ finalKnowledgeLanguage 𝔽q β' hrate r :=
  Iff.rfl

/-- **The table relation before round `0` of block `0` is `knowledgeRelTable`**. -/
theorem roundKnowledgeRelTable_zero_iff (A : ℕ → L) (s : L) (r' : Fin 0 → L)
    (w : Fin 1 → L → L) (t : Input L 1 (ϑ * (k + 1))) :
    (((s, r'), w), t) ∈ roundKnowledgeRelTable 𝔽q β' hrate β A 0 0 ↔
      (((s, A), w), t) ∈ knowledgeRelTable 𝔽q β' hrate β := by
  refine (mem_roundKnowledgeRelTable_iff 𝔽q β' hrate β A 0 0 ((s, r'), w) t).trans ?_
  simp only [mem_knowledgeRelTable_iff, HasFoldingBadEvent, FoldingConsistent,
    IsEmpty.exists_iff, IsEmpty.forall_iff, false_or, and_true, tableHonestClaim_zero]
  exact or_iff_right (not_blockBadEvent_zero 𝔽q β' hrate _ _ _)

/-- **The relation before round `0` of block `0` is `knowledgeRel`** (D18, section 7.2). No
challenge has been drawn: no block has a bad event (`not_blockBadEvent_zero`), no block is
completed, and the honest claim with no challenges is `t(r)` (`honestClaim_zero`). Round `0` of a
later block is different: it can have completed blocks and folding bad events. -/
theorem roundKnowledgeRel_zero_iff (r : Fin (ϑ * (k + 1)) → L) (s : L) (r' : Fin 0 → L)
    (w : Fin 1 → L → L) (t : Input L 1 (ϑ * (k + 1))) :
    (((s, r'), w), t) ∈ roundKnowledgeRel 𝔽q β' hrate β r 0 0 ↔
      (((s, r), w), t) ∈ knowledgeRel 𝔽q β' hrate β := by
  refine (mem_roundKnowledgeRel_iff 𝔽q β' hrate β r 0 0 ((s, r'), w) t).trans ?_
  simp only [mem_knowledgeRel_iff, HasFoldingBadEvent, FoldingConsistent,
    IsEmpty.exists_iff, IsEmpty.forall_iff, false_or, and_true, honestClaim_zero]
  exact or_iff_right (not_blockBadEvent_zero 𝔽q β' hrate _ _ _)

end Relations

end Binius.BinaryBasefold
