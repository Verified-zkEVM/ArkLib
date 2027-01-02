/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen, Quang Dao
-/
module

public import ArkLib.ProofSystem.Binius.BinaryBasefold.Knowledge.Commit
public import ArkLib.ProofSystem.Binius.BinaryBasefold.Knowledge.FinalValue
public import ArkLib.ProofSystem.Binius.BinaryBasefold.Knowledge.SumcheckRound
public import ArkLib.ProofSystem.Sumcheck.Loop

/-!
# Round-by-round knowledge soundness of the blocks of Binary Basefold

This file composes the stage theorems of Binary Basefold ([DP24], Construction 4.12) into
round-by-round knowledge soundness of its blocks. Numbered references are to the May 2026 revision
of [DP24] (ePrint 2024/504). The plan is in
`docs/design/interaction-rebuild/D18-binary-basefold.md`, section 7.4 and section 7.6, item 7.

A block `b < k` runs the `ϑ` Sum-check rounds `ϑb, …, ϑb + ϑ - 1` and then commits the folded
word (`commitBlock`). The last block runs the rounds of block `k` and then sends the final value
`c` in the clear (`finalBlock`). Together the blocks are step 2 of [DP24], Construction 4.12. The
stage theorems connect the relations of
`Knowledge/Relations.lean`:

* round `j` of block `b` goes from `roundKnowledgeRel β r b j` to `roundKnowledgeRel β r b (j + 1)`
  with error `2 / |L| + 2 ^ (ℓ + R - ϑ(b + 1)) / |L|` (`sumcheckRound_rbrKnowledgeSoundness`);
* the commitment of block `b` goes from `roundKnowledgeRel β r b ϑ` to
  `roundKnowledgeRel β r (b + 1) 0` with no challenge (`commitTail_rbrKnowledgeSoundness`);
* the final value goes from `roundKnowledgeRel β r k ϑ` to `finalKnowledgeRel r` with no challenge
  (`finalTail_rbrKnowledgeSoundness`).

`Choreo.rbrKnowledgeSoundness_repeatUp` composes the rounds of a block with its tail, along
`commitBlock_eq_repeatUp` and `finalBlock_eq_repeatUp_finalTail`. Block `b` therefore takes the
relation before its first round to the relation before the first round of block `b + 1`. The last
block takes the relation before its first round to `finalKnowledgeRel r`. The same theorem
composes the `k` commitment blocks of `basefold` (`basefold_eq_repeatUp`). They come before any
tail that is knowledge sound from the relation before block `k`.

The errors are node functions built with `Choreo.repeatNodes`, as `blockError` is for plain
soundness (`BlockSoundness.lean`). The error of block `b` is its round error at each of its
`ϑ` challenges. Along a path these errors sum to `ϑ` times the round error. For the folding term,
the sum `ϑ · 2 ^ (ℓ + R - ϑ(b + 1)) / |L|` gives back the factor `ϑ` of [DP24], Proposition 4.21,
which `SumcheckRound.lean` charges to the rounds one fresh bad event at a time.

## Main definitions

* `blockKnowledgeError L ℓ R ϑ b`: the errors of block `b`, the round error
  `2 / |L| + 2 ^ (ℓ + R - ϑ(b + 1)) / |L|` at each of its `ϑ` challenges.
* `finalBlockKnowledgeError L ℓ R ϑ k`: the same for the last block `k`, whose tail is the final
  value.

## Main statements

* `commitBlock_rbrKnowledgeSoundness`: block `b ≤ k` is round-by-round knowledge sound from
  `roundKnowledgeRel β r b 0` to `roundKnowledgeRel β r (b + 1) 0`, with the errors
  `blockKnowledgeError`.
* `finalBlock_rbrKnowledgeSoundness`: the last block is round-by-round knowledge sound from
  `roundKnowledgeRel β r k 0` to `finalKnowledgeRel r`, with the errors `finalBlockKnowledgeError`.
* `repeatUp_commitBlock_rbrKnowledgeSoundness`: the loop of the `k` commitment blocks in front of a
  tail that is knowledge sound from `roundKnowledgeRel β r k 0` is knowledge sound from
  `roundKnowledgeRel β r 0 0`, which is `knowledgeRel` (`roundKnowledgeRel_zero_iff`).
* `blockKnowledgeError_le`, `finalBlockKnowledgeError_le`: the error at every challenge is at most
  the round error of the block.
* `sum_challengeNodesOn_blockKnowledgeError_le`, `sum_challengeNodesOn_finalBlockKnowledgeError_le`:
  along every path, the errors sum to at most `ϑ` times the round error.

## Implementation notes

* **The loop's type families are explicit.** The proofs pass `T`, `B`, `W` and `p` of
  `Choreo.repeatUp` to `Choreo.rbrKnowledgeSoundness_repeatUp`, as
  `commitBlock_rbrSoundness` does. Lean then elaborates the composition within the default budget.
* **Loop relations.** `Choreo.rbrKnowledgeSoundness_repeatUp` indexes the sets of claim and
  witness pairs by `ℕ`. At block `b` and round `j`, the set is `roundKnowledgeRel β r b j`.
* **The whole protocol.** `basefold` reads the evaluation point `r` from its input, and its blocks
  depend on `r`. `repeatUp_commitBlock_rbrKnowledgeSoundness` fixes `r`. The theorem for
  `basefold`, `basefold_rbrKnowledgeSoundness` in `Knowledge.lean`, puts the closing steps
  after the last block (`Knowledge/Query.lean`). `Choreo.rbrKnowledgeSoundnessUsing_comap` and
  `Choreo.rbrKnowledgeSoundnessUsing_param` then pass round-by-round knowledge soundness from each
  fixed `r` to `basefold`.

## References

* [Diamond, B. E. and Posen, J., *Polylogarithmic Proofs for Multilinears over Binary Towers*][DP24]
-/

@[expose] public section

namespace Binius.BinaryBasefold

open Interactive Interactive.Choreo
open PFunctor FreeM
open Sumcheck (Input)
open Fri (historySlot)
open scoped ENNReal

variable {L : Type} [Field L] [Fintype L]

/-! ### The errors of the blocks -/

section Errors

variable (L) in
/-- **The round-by-round knowledge errors of block `b`**: the round error
`roundKnowledgeError L ℓ R ϑ b`, that is `2 / |L| + 2 ^ (ℓ + R - ϑ(b + 1)) / |L|`, at the
challenge of each of the `ϑ` rounds, placed by `Choreo.repeatNodes`. The commitment has no
challenge. It is the knowledge counterpart of `blockError`. -/
noncomputable def blockKnowledgeError (ℓ R ϑ b : ℕ) :
    ChallengeNode oracleRoles (blockProtocolSpec L ϑ) → ℝ≥0∞ :=
  repeatNodes (M := fun _ => ℝ≥0∞) ϑ _ (fun _ => roundKnowledgeError L ℓ R ϑ b) fun _ => 0

variable (L) in
/-- **The round-by-round knowledge errors of the last block `k`**: the round error
`roundKnowledgeError L ℓ R ϑ k`, that is `2 / |L| + 2 ^ (ℓ + R - ϑ(k + 1)) / |L|`, at the
challenge of each of the `ϑ` rounds, placed by `Choreo.repeatNodes`. The final value has no
challenge. -/
noncomputable def finalBlockKnowledgeError (ℓ R ϑ k : ℕ) :
    ChallengeNode oracleRoles (finalProtocolSpec L ϑ) → ℝ≥0∞ :=
  repeatNodes (M := fun _ => ℝ≥0∞) ϑ _ (fun _ => roundKnowledgeError L ℓ R ϑ k) fun _ => 0

variable (ℓ R ϑ : ℕ)

/-- The error of block `b` at every challenge is at most the round error
`2 / |L| + 2 ^ (ℓ + R - ϑ(b + 1)) / |L|`. -/
theorem blockKnowledgeError_le (b : ℕ) (c : ChallengeNode oracleRoles (blockProtocolSpec L ϑ)) :
    blockKnowledgeError L ℓ R ϑ b c ≤
      2 / Fintype.card L + 2 ^ (ℓ + R - ϑ * (b + 1)) / Fintype.card L :=
  repeatNodes_le ϑ _ _ _ (fun _ _ => le_rfl) (fun _ => bot_le) c

/-- The error of the last block `k` at every challenge is at most the round error
`2 / |L| + 2 ^ (ℓ + R - ϑ(k + 1)) / |L|`. -/
theorem finalBlockKnowledgeError_le (k : ℕ)
    (c : ChallengeNode oracleRoles (finalProtocolSpec L ϑ)) :
    finalBlockKnowledgeError L ℓ R ϑ k c ≤
      2 / Fintype.card L + 2 ^ (ℓ + R - ϑ * (k + 1)) / Fintype.card L :=
  repeatNodes_le ϑ _ _ _ (fun _ _ => le_rfl) (fun _ => bot_le) c

/-- **The errors along a path of block `b`.** Every path meets the `ϑ` challenges of the rounds once
each, and the errors along it sum to at most `ϑ · (2 / |L| + 2 ^ (ℓ + R - ϑ(b + 1)) / |L|)`. -/
theorem sum_challengeNodesOn_blockKnowledgeError_le (b : ℕ) (path : Path (blockProtocolSpec L ϑ)) :
    ∑ c ∈ challengeNodesOn oracleRoles (blockProtocolSpec L ϑ) path,
      blockKnowledgeError L ℓ R ϑ b c ≤
      ϑ * (2 / Fintype.card L + 2 ^ (ℓ + R - ϑ * (b + 1)) / Fintype.card L) := by
  refine (sum_challengeNodesOn_repeatNodes_le ϑ _ _ _
    (fun _ => 2 / Fintype.card L + 2 ^ (ℓ + R - ϑ * (b + 1)) / Fintype.card L) 0
    (fun _ => Sumcheck.sum_challengeNodesOn_roundProtocolSpec_le L 2 _)
    (fun _ => by simp) path).trans_eq ?_
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, add_zero]

/-- **The errors along a path of the last block `k`.** Every path meets the `ϑ` challenges of the
rounds once each, and the errors along it sum to at most
`ϑ · (2 / |L| + 2 ^ (ℓ + R - ϑ(k + 1)) / |L|)`. -/
theorem sum_challengeNodesOn_finalBlockKnowledgeError_le (k : ℕ)
    (path : Path (finalProtocolSpec L ϑ)) :
    ∑ c ∈ challengeNodesOn oracleRoles (finalProtocolSpec L ϑ) path,
        finalBlockKnowledgeError L ℓ R ϑ k c ≤
      ϑ * (2 / Fintype.card L + 2 ^ (ℓ + R - ϑ * (k + 1)) / Fintype.card L) := by
  refine (sum_challengeNodesOn_repeatNodes_le ϑ _ _ _
    (fun _ => 2 / Fintype.card L + 2 ^ (ℓ + R - ϑ * (k + 1)) / Fintype.card L) 0
    (fun _ => Sumcheck.sum_challengeNodesOn_roundProtocolSpec_le L 2 _)
    (fun _ => by simp) path).trans_eq ?_
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, add_zero]

end Errors

/-! ### The blocks -/

variable [DecidableEq L] [SampleableType L]
variable (𝔽q : Type) [Field 𝔽q] [Fintype 𝔽q] [Fact (Fintype.card 𝔽q = 2)] [Algebra 𝔽q L]
variable {d : ℕ} [NeZero d] (β' : Fin d → L) [Fact (LinearIndependent 𝔽q β')]
variable [Fact (β' 0 = 1)] {ϑ k R : ℕ} [NeZero R] (hrate : ϑ * (k + 1) + R < d)
variable (β : ℕ → L)

/-- **Round-by-round knowledge soundness of block `b` for a general multiplier table `A`**. -/
theorem commitBlockTable_rbrKnowledgeSoundness (hbasis : ∀ j : Fin d, β j = β' j)
    (A : ℕ → L) {b : ℕ} (hb : b ≤ k) :
    (oracleVerifier (commitBlockTable β (ϑ := ϑ) (k := k) A b))
      |>.rbrKnowledgeSoundness (roundKnowledgeRelTable 𝔽q β' hrate β A b 0)
        (roundKnowledgeRelTable 𝔽q β' hrate β A (b + 1) 0)
        (blockKnowledgeError L (ϑ * (k + 1)) R ϑ b) := by
  rw [commitBlockTable_eq_repeatUp]
  exact rbrKnowledgeSoundness_repeatUp (T := fun j => L × (Fin (ϑ * b + j) → L))
    (B := fun _ => (historySlot L b).bundle) (W := fun _ => Input L 1 (ϑ * (k + 1)))
    (p := fun _ => roundProtocolSpec L) (Wit := fun _ => Input L 1 (ϑ * (k + 1))) ϑ
    (fun j y => sumcheckRoundTable A (ϑ * b + j) y) (commitTail β b)
    (roundKnowledgeRelTable 𝔽q β' hrate β A b)
    (fun _ => roundKnowledgeError L (ϑ * (k + 1)) R ϑ b)
    (fun j => sumcheckRoundTable_rbrKnowledgeSoundness 𝔽q β' hrate β hbasis A hb j.isLt)
    (commitTailTable_rbrKnowledgeSoundness 𝔽q β' hrate β A b)

/-- **Round-by-round knowledge soundness of block `b`** (D18, section 7.4). For `b ≤ k`, the block
`commitBlock β r b` takes the relation before its first round, `roundKnowledgeRel β r b 0`, to the
relation before the first round of block `b + 1`, `roundKnowledgeRel β r (b + 1) 0`. Its sampler
is the uniform sampler of its protocol, and its error is `2 / |L| + 2 ^ (ℓ + R - ϑ(b + 1)) / |L|`
at each of its `ϑ` challenges (`blockKnowledgeError`, `blockKnowledgeError_le`).

Round `j` goes from `roundKnowledgeRel β r b j` to `roundKnowledgeRel β r b (j + 1)`
(`sumcheckRound_rbrKnowledgeSoundness`), the commitment from `roundKnowledgeRel β r b ϑ` to
`roundKnowledgeRel β r (b + 1) 0` (`commitTail_rbrKnowledgeSoundness`), and
`Choreo.rbrKnowledgeSoundness_repeatUp` composes them along `commitBlock_eq_repeatUp`. -/
theorem commitBlock_rbrKnowledgeSoundness (hbasis : ∀ j : Fin d, β j = β' j)
    (r : Fin (ϑ * (k + 1)) → L) {b : ℕ} (hb : b ≤ k) :
    (oracleVerifier (commitBlock β r b))
      |>.rbrKnowledgeSoundness (roundKnowledgeRel 𝔽q β' hrate β r b 0)
        (roundKnowledgeRel 𝔽q β' hrate β r (b + 1) 0)
        (blockKnowledgeError L (ϑ * (k + 1)) R ϑ b) :=
  commitBlockTable_rbrKnowledgeSoundness 𝔽q β' hrate β hbasis (eqTable r) hb

/-- **Round-by-round knowledge soundness of the last block for a general multiplier table `A`**
and evaluator `evalA` agreeing with `foldCoeffs ℓ r' A 0`. -/
theorem finalBlockTable_rbrKnowledgeSoundness [NeZero ϑ] (hbasis : ∀ j : Fin d, β j = β' j)
    (A : ℕ → L) (evalA : (Fin (ϑ * (k + 1)) → L) → L)
    (heval : ∀ r', foldCoeffs (ϑ * (k + 1)) r' A 0 = evalA r') :
    (oracleVerifier (finalBlockTable β (ϑ := ϑ) (k := k) A))
      |>.rbrKnowledgeSoundness (roundKnowledgeRelTable 𝔽q β' hrate β A k 0)
        (finalKnowledgeRelWith 𝔽q β' hrate evalA)
        (finalBlockKnowledgeError L (ϑ * (k + 1)) R ϑ k) := by
  rw [finalBlockTable_eq_repeatUp_finalTail]
  exact rbrKnowledgeSoundness_repeatUp (T := fun j => L × (Fin (ϑ * k + j) → L))
    (B := fun _ => (historySlot L k).bundle) (W := fun _ => Input L 1 (ϑ * (k + 1)))
    (p := fun _ => roundProtocolSpec L) (Wit := fun _ => Input L 1 (ϑ * (k + 1))) ϑ
    (fun j y => sumcheckRoundTable A (ϑ * k + j) y) (finalTail β)
    (roundKnowledgeRelTable 𝔽q β' hrate β A k)
    (fun _ => roundKnowledgeError L (ϑ * (k + 1)) R ϑ k)
    (fun j => sumcheckRoundTable_rbrKnowledgeSoundness 𝔽q β' hrate β hbasis A le_rfl j.isLt)
    (finalTailTable_rbrKnowledgeSoundness 𝔽q β' hrate β hbasis A evalA heval)

/-- **Round-by-round knowledge soundness of the last block** (D18, section 7.4). The block
`finalBlock β r` takes the relation before its first round, `roundKnowledgeRel β r k 0`, to the
relation after the final value, `finalKnowledgeRel r`, whose witness is `Unit`. Its sampler is
the uniform sampler of its protocol, and its error is `2 / |L| + 2 ^ (ℓ + R - ϑ(k + 1)) / |L|` at
each of its `ϑ` challenges (`finalBlockKnowledgeError`, `finalBlockKnowledgeError_le`).

Round `j` goes from `roundKnowledgeRel β r k j` to `roundKnowledgeRel β r k (j + 1)`
(`sumcheckRound_rbrKnowledgeSoundness`), the final value from `roundKnowledgeRel β r k ϑ` to
`finalKnowledgeRel r` (`finalTail_rbrKnowledgeSoundness`), and
`Choreo.rbrKnowledgeSoundness_repeatUp` composes them along
`finalBlock_eq_repeatUp_finalTail`. The extractor of the final value decodes the input word. -/
theorem finalBlock_rbrKnowledgeSoundness [NeZero ϑ] (hbasis : ∀ j : Fin d, β j = β' j)
    (r : Fin (ϑ * (k + 1)) → L) :
    (oracleVerifier (finalBlock β r))
      |>.rbrKnowledgeSoundness (roundKnowledgeRel 𝔽q β' hrate β r k 0)
        (finalKnowledgeRel 𝔽q β' hrate r)
        (finalBlockKnowledgeError L (ϑ * (k + 1)) R ϑ k) :=
  finalBlockTable_rbrKnowledgeSoundness 𝔽q β' hrate β hbasis (eqTable r) (eqTilde r)
    (foldCoeffs_eqTable r)

/-- **Round-by-round knowledge soundness of the `k` commitment blocks for a general multiplier
table `A`**, in front of a tail. -/
theorem repeatUp_commitBlockTable_rbrKnowledgeSoundness (hbasis : ∀ j : Fin d, β j = β' j)
    (A : ℕ → L) {q : OracleProtocolSpec} [HasUniformChallenges q]
    {Out : OracleBundle} {Q StmtOut WitOut : Type}
    {relOut : Set (OracleVerifier.Output StmtOut Out × WitOut)}
    (tail : L × (Fin (ϑ * k) → L) →
      Choreo .oracle (.base (historySlot L k).bundle) Out (Input L 1 (ϑ * (k + 1))) Q StmtOut q)
    {εTail : ChallengeNode oracleRoles q → ℝ≥0∞}
    (htail : (oracleVerifier tail).rbrKnowledgeSoundness
      (roundKnowledgeRelTable 𝔽q β' hrate β A k 0) relOut εTail) :
    (oracleVerifier (Choreo.repeatUp (m := .oracle) (T := fun b => L × (Fin (ϑ * b) → L))
        (B := fun b => (historySlot L b).bundle) (W := fun _ => Input L 1 (ϑ * (k + 1)))
        (p := fun _ => blockProtocolSpec L ϑ) k (fun b y => commitBlockTable β A b y) tail))
      |>.rbrKnowledgeSoundness (roundKnowledgeRelTable 𝔽q β' hrate β A 0 0) relOut
        (repeatNodes (M := fun _ => ℝ≥0∞) k q
          (fun b => blockKnowledgeError L (ϑ * (k + 1)) R ϑ b) εTail) :=
  rbrKnowledgeSoundness_repeatUp (T := fun b => L × (Fin (ϑ * b) → L))
    (B := fun b => (historySlot L b).bundle) (W := fun _ => Input L 1 (ϑ * (k + 1)))
    (p := fun _ => blockProtocolSpec L ϑ) (Wit := fun _ => Input L 1 (ϑ * (k + 1))) k
    (fun b y => commitBlockTable β A b y) tail
    (fun b => roundKnowledgeRelTable 𝔽q β' hrate β A b 0)
    (fun b => blockKnowledgeError L (ϑ * (k + 1)) R ϑ b)
    (fun b => commitBlockTable_rbrKnowledgeSoundness 𝔽q β' hrate β hbasis A b.isLt.le) htail

/-- **Round-by-round knowledge soundness of the `k` commitment blocks**, in front of a tail (D18,
section 7.4). This is the loop `repeat b < k` of `basefold` (`basefold_eq_repeatUp`) for a fixed
evaluation point `r`, with any tail in place of the last block and the closing steps. Let the tail
be round-by-round knowledge sound from the relation before block `k`, `roundKnowledgeRel β r k 0`,
to `relOut`, with the uniform sampler of its protocol `q`. Then the loop is round-by-round
knowledge sound from the relation before block `0`, `roundKnowledgeRel β r 0 0`, to `relOut`, with
the uniform sampler of its protocol. Its error is `blockKnowledgeError … b` at the challenges of
block `b` and the tail's error at those of the tail. Block `b` goes from
`roundKnowledgeRel β r b 0` to `roundKnowledgeRel β r (b + 1) 0`
(`commitBlock_rbrKnowledgeSoundness`). Before block `0` the relation is `knowledgeRel`
(`roundKnowledgeRel_zero_iff`). -/
theorem repeatUp_commitBlock_rbrKnowledgeSoundness (hbasis : ∀ j : Fin d, β j = β' j)
    (r : Fin (ϑ * (k + 1)) → L) {q : OracleProtocolSpec} [HasUniformChallenges q]
    {Out : OracleBundle} {Q StmtOut WitOut : Type}
    {relOut : Set (OracleVerifier.Output StmtOut Out × WitOut)}
    (tail : L × (Fin (ϑ * k) → L) →
      Choreo .oracle (.base (historySlot L k).bundle) Out (Input L 1 (ϑ * (k + 1))) Q StmtOut q)
    {εTail : ChallengeNode oracleRoles q → ℝ≥0∞}
    (htail : (oracleVerifier tail).rbrKnowledgeSoundness
      (roundKnowledgeRel 𝔽q β' hrate β r k 0) relOut εTail) :
    (oracleVerifier (Choreo.repeatUp (m := .oracle) (T := fun b => L × (Fin (ϑ * b) → L))
        (B := fun b => (historySlot L b).bundle) (W := fun _ => Input L 1 (ϑ * (k + 1)))
        (p := fun _ => blockProtocolSpec L ϑ) k (fun b y => commitBlock β r b y) tail))
      |>.rbrKnowledgeSoundness (roundKnowledgeRel 𝔽q β' hrate β r 0 0) relOut
        (repeatNodes (M := fun _ => ℝ≥0∞) k q
          (fun b => blockKnowledgeError L (ϑ * (k + 1)) R ϑ b) εTail) :=
  repeatUp_commitBlockTable_rbrKnowledgeSoundness 𝔽q β' hrate β hbasis (eqTable r) tail htail

end Binius.BinaryBasefold
