/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen, Quang Dao
-/
module

public import ArkLib.Interactive.Choreo.Knowledge
public import ArkLib.Interactive.Security.RoundByRound.KnowledgeTree
public import ArkLib.ProofSystem.Binius.BinaryBasefold.Knowledge.Relations

/-!
# Round-by-round knowledge soundness of a Binary Basefold commitment

This file proves round-by-round knowledge soundness of the commitment at the end of a block of
Binary Basefold ([DP24], Construction 4.12, step 2, line 6). After the `ϑ` Sum-check rounds of
block `b`, the prover sends the folded word `g = f⁽ϑ⁽ᵇ⁺¹⁾⁾` as an oracle (`commitTail`), and the
history of `b + 1` words becomes the history of `b + 2`. Numbered references are to the May 2026
revision of [DP24] (ePrint 2024/504). The plan is in
`docs/design/interaction-rebuild/D18-binary-basefold.md`, section 7.4, item 2.

The relation before the commitment is `roundKnowledgeRel β r b ϑ`, after all `ϑ` rounds of block
`b`. The relation after it is `roundKnowledgeRel β r (b + 1) 0`, before the first round of block
`b + 1`, on the history with `g` appended. The two differ only in the block `b`, which is now
completed.

* **`Bad` does not change.** Before the commitment, block `b` is the current block with its `ϑ`
  challenges. After it, block `b` is a completed block with the same challenges, and block
  `b + 1` has no challenge and hence no bad event (`hasFoldingBadEvent_succ_zero_snoc_iff`).
* **`Consistent` gains block `b`.** After the commitment, the compliance of word `b` with the new
  word `g` joins the compliance of the earlier blocks (`foldingConsistent_succ_zero_snoc_iff`).

The relation after the commitment therefore implies the relation before it, for every word `g`
(`roundKnowledgeRel_succ_zero_snoc_iff`). The tree is one prover node and the end, and the
extraction is the identity on `t`. A cheating word `g` needs no separate case: when `g` is not
compliant with word `b`, no `t` satisfies the right disjunct after the commitment, and the
relation after it holds only through `Bad`, which holds before it too. The honest word is
compliant with the honest word `b` for the honest `t`, but the proof does not need this. It is
completeness, not knowledge soundness.

## Main statements

* `hasFoldingBadEvent_succ_zero_snoc_iff`, `foldingConsistent_succ_zero_snoc_iff`: `Bad` and
  `Consistent` before block `b + 1`, on the history with `g` appended, in terms of those after the
  rounds of block `b`.
* `roundKnowledgeRel_succ_zero_snoc_iff`: the relation before block `b + 1` is the relation after
  the rounds of block `b`, with the compliance of word `b` with `g` added to `Consistent`.
* `commitTail_rbrKnowledgeSoundness`: the commitment of block `b` is round-by-round knowledge
  sound from `roundKnowledgeRel β r b ϑ` to `roundKnowledgeRel β r (b + 1) 0`, with error `0`.

## References

* [Diamond, B. E. and Posen, J., *Polylogarithmic Proofs for Multilinears over Binary Towers*][DP24]
-/

@[expose] public section

namespace Binius.BinaryBasefold

open Interactive Interactive.Choreo AdditiveNTT
open Sumcheck (Input)
open Fri (historySlot)
open scoped ENNReal

variable {L : Type} [Field L] [Fintype L] [DecidableEq L]
variable (𝔽q : Type) [Field 𝔽q] [Fintype 𝔽q] [Fact (Fintype.card 𝔽q = 2)] [Algebra 𝔽q L]
variable {d : ℕ} [NeZero d] (β' : Fin d → L) [Fact (LinearIndependent 𝔽q β')]
variable [Fact (β' 0 = 1)] {ϑ k R : ℕ} [NeZero R] (hrate : ϑ * (k + 1) + R < d)

/-! ### The relations across a commitment -/

/-- **`Bad` across a commitment.** Before block `b + 1`, on the history `w` with `g` appended, some
block has a folding bad event iff some block had one after the `ϑ` rounds of block `b`. The new
block `b + 1` has no challenge yet. -/
theorem hasFoldingBadEvent_succ_zero_snoc_iff {b : ℕ} (r' : Fin (ϑ * b + ϑ) → L)
    (w : Fin (b + 1) → L → L) (g : L → L) :
    HasFoldingBadEvent 𝔽q β' hrate (b + 1) 0 r' (Fin.snoc (α := fun _ => L → L) w g) ↔
      HasFoldingBadEvent 𝔽q β' hrate b ϑ r' w := by
  unfold HasFoldingBadEvent
  rw [or_iff_left (not_blockBadEvent_zero 𝔽q β' hrate _ _ _), Fin.exists_fin_succ']
  simp only [Fin.snoc_castSucc, Fin.val_castSucc, Fin.val_last]

/-- **`Consistent` across a commitment.** Before block `b + 1`, on the history `w` with `g`
appended, the completed blocks are compliant iff they were after the `ϑ` rounds of block `b`, and
word `b` is compliant with `g` for the challenges of block `b` (`BlockCompliant`: word `b` is
fiberwise close to the code, `g` is within unique-decoding distance of the code, and folding the
decoded codeword of word `b` by the challenges gives the decoded codeword of `g`). -/
theorem foldingConsistent_succ_zero_snoc_iff {b : ℕ} (r' : Fin (ϑ * b + ϑ) → L)
    (w : Fin (b + 1) → L → L) (g : L → L) :
    FoldingConsistent 𝔽q β' hrate (b + 1) 0 r' (Fin.snoc (α := fun _ => L → L) w g) ↔
      FoldingConsistent 𝔽q β' hrate b ϑ r' w ∧
        BlockCompliant 𝔽q β' hrate b (w (Fin.last b)) g (challengeSlice r' (ϑ * b) ϑ le_rfl) := by
  unfold FoldingConsistent
  rw [Fin.forall_fin_succ']
  simp only [Fin.snoc_castSucc, Fin.val_castSucc, Fin.val_last, Fin.succ_castSucc,
    Fin.succ_last, Fin.snoc_last]

/-- **The relation across a commitment for a general multiplier table `A`**. -/
theorem roundKnowledgeRelTable_succ_zero_snoc_iff (β : ℕ → L) (A : ℕ → L) {b : ℕ}
    (s : L) (r' : Fin (ϑ * b + ϑ) → L) (w : Fin (b + 1) → L → L) (g : L → L)
    (t : Input L 1 (ϑ * (k + 1))) :
    (((s, r'), Fin.snoc (α := fun _ => L → L) w g), t) ∈
      roundKnowledgeRelTable 𝔽q β' hrate β A (b + 1) 0 ↔
      HasFoldingBadEvent 𝔽q β' hrate b ϑ r' w ∨
        (s = tableHonestClaim A t r' ∧ CloseToCommitment 𝔽q β' hrate β (w 0) t ∧
          FoldingConsistent 𝔽q β' hrate b ϑ r' w ∧
          BlockCompliant 𝔽q β' hrate b (w (Fin.last b)) g
            (challengeSlice r' (ϑ * b) ϑ le_rfl)) := by
  refine (mem_roundKnowledgeRelTable_iff 𝔽q β' hrate β A (b + 1) 0
    ((s, r'), Fin.snoc (α := fun _ => L → L) w g) t).trans ?_
  rw [hasFoldingBadEvent_succ_zero_snoc_iff, foldingConsistent_succ_zero_snoc_iff]
  rfl

/-- **The relation across a commitment.** Before block `b + 1`, on the history `w` with the new
word `g` appended, the relation is the relation after the `ϑ` rounds of block `b` with one more
conjunct in `Consistent`: word `b` is compliant with `g` for the challenges of block `b`. -/
theorem roundKnowledgeRel_succ_zero_snoc_iff (β : ℕ → L) (r : Fin (ϑ * (k + 1)) → L) {b : ℕ}
    (s : L) (r' : Fin (ϑ * b + ϑ) → L) (w : Fin (b + 1) → L → L) (g : L → L)
    (t : Input L 1 (ϑ * (k + 1))) :
    (((s, r'), Fin.snoc (α := fun _ => L → L) w g), t) ∈
      roundKnowledgeRel 𝔽q β' hrate β r (b + 1) 0 ↔
      HasFoldingBadEvent 𝔽q β' hrate b ϑ r' w ∨
        (s = honestClaim r t r' ∧ CloseToCommitment 𝔽q β' hrate β (w 0) t ∧
          FoldingConsistent 𝔽q β' hrate b ϑ r' w ∧
          BlockCompliant 𝔽q β' hrate b (w (Fin.last b)) g
            (challengeSlice r' (ϑ * b) ϑ le_rfl)) :=
  roundKnowledgeRelTable_succ_zero_snoc_iff 𝔽q β' hrate β (eqTable r) s r' w g t

/-! ### Round-by-round knowledge soundness of a commitment -/

/-- **Round-by-round knowledge soundness of a commitment for a general multiplier table `A`**. -/
theorem commitTailTable_rbrKnowledgeSoundness (β : ℕ → L) (A : ℕ → L) (b : ℕ) :
    (oracleVerifier (commitTail β (ϑ := ϑ) (k := k) b))
      |>.rbrKnowledgeSoundness (roundKnowledgeRelTable 𝔽q β' hrate β A b ϑ)
        (roundKnowledgeRelTable 𝔽q β' hrate β A (b + 1) 0)
        0 := by
  refine RBRKnowledgeCert.oracleVerifier_rbrKnowledgeSoundnessUsing _ _ _ _ _ fun x => ?_
  obtain ⟨⟨s, r'⟩, w⟩ := x
  refine .ofTree <| .oracle (fun _ => Input L 1 (ϑ * (k + 1)))
    (fun g t => (((s, r'), Fin.snoc (α := fun _ => L → L) w g), t) ∈
      roundKnowledgeRelTable 𝔽q β' hrate β A (b + 1) 0) (fun _ t => t) ?_ fun g => .done id ?_
  · intro g t ht
    rcases (roundKnowledgeRelTable_succ_zero_snoc_iff 𝔽q β' hrate β A s r' w g t).mp ht with
      hbad | ⟨hs, hclose, hcons, -⟩
    · exact .inl hbad
    · exact .inr ⟨hs, hclose, hcons⟩
  · intro t ht
    exact ((oracleVerifier_validAcceptance_iff _ _ _ _ _).mp ht).2

/-- **Round-by-round knowledge soundness of a commitment** (D18, section 7.4, item 2). The
commitment at the end of block `b` is round-by-round knowledge sound from
`roundKnowledgeRel β r b ϑ`, after the rounds of block `b`, to `roundKnowledgeRel β r (b + 1) 0`,
before the rounds of block `b + 1`, with error `0`. The extraction is the identity on the
witness `t`. -/
theorem commitTail_rbrKnowledgeSoundness (β : ℕ → L) (r : Fin (ϑ * (k + 1)) → L) (b : ℕ) :
    (oracleVerifier (commitTail β (ϑ := ϑ) (k := k) b))
      |>.rbrKnowledgeSoundness (roundKnowledgeRel 𝔽q β' hrate β r b ϑ)
        (roundKnowledgeRel 𝔽q β' hrate β r (b + 1) 0)
        0 :=
  commitTailTable_rbrKnowledgeSoundness 𝔽q β' hrate β (eqTable r) b

end Binius.BinaryBasefold
