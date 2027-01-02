/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen, Quang Dao
-/
module

public import ArkLib.Data.Probability.Instances
public import ArkLib.Interactive.Choreo.Knowledge
public import ArkLib.Interactive.Security.RoundByRound.KnowledgeTree
public import ArkLib.ProofSystem.Binius.BinaryBasefold.Knowledge.Relations
public import ArkLib.ProofSystem.Binius.BinaryBasefold.Soundness.Incremental

/-!
# Round-by-round knowledge soundness of a Sum-check round of Binary Basefold

This file proves round-by-round knowledge soundness of one Sum-check round `sumcheckRound` inside
a commitment block of Binary Basefold ([DP24], Construction 4.12), from the relation before the
round to the relation after it (`roundKnowledgeRel`). Numbered references are to the May 2026
revision of [DP24] (ePrint 2024/504). The plan is in
`docs/design/interaction-rebuild/D18-binary-basefold.md`, section 7.4, item 1.

The witness is the multilinear `t` throughout, and extraction is the identity on it. The tree has
three nodes.

1. **The message `h`.** The state after it is
   `Bad ∨ (h(0) + h(1) = s ∧ h = hᵢ ∧ Close f⁽⁰⁾ t ∧ Consistent)`, where `hᵢ` is the honest round
   polynomial of `t` (`roundStateAfterMessage`). It gives the state before the message, since
   `hᵢ(0) + hᵢ(1)` is the honest claim (`evaluate_honestMessage_zero_add_one`).
2. **The challenge `r'ᵢ`.** The state after it is the check `h(0) + h(1) = s` together with the
   relation after the round on the output `(h(r'ᵢ), (r', r'ᵢ))` (`roundStateAfterChallenge`). The
   check enters the state because a check is not a node of the tree.
3. **The end.** An accepted transcript with a valid output gives the state after the challenge.

A challenge is bad when some `t` gives the state after it and not the state before it. Outside
the fresh folding bad event of block `b` (`FreshBlockBadEvent`), such a `t` is close to `f⁽⁰⁾`, has
`h ≠ hᵢ`, and has `h(r'ᵢ) = hᵢ(r'ᵢ)` (`closeToCommitment_of_badChallenge`). Closeness determines
`t` before `r'ᵢ` is drawn (`closeToCommitment_unique`). The union over `t` therefore collapses to
one witness (VCVio's `prEvent_le_prEvent_add_prEvent_of_imp` and
`prEvent_exists_and_le_of_subsingleton`), for which Schwartz–Zippel gives `2 / |L|`. The fresh
folding bad event has probability at most `|S⁽ϑ⁽ᵇ⁺¹⁾⁾| / |L|`
(`prob_incrementalFoldingBadEvent_fresh_le`), and `|S⁽ϑ⁽ᵇ⁺¹⁾⁾| = 2 ^ (ℓ + R - ϑ(b + 1))`.

The folding estimate is that of [DP24], section 4.3. Proposition 4.21 bounds the folding bad event
of a block over all `ϑ` of its challenges together, with a factor `ϑ`. Round-by-round soundness
needs a bound at each challenge. This file therefore charges the bad event to the round at which it
first occurs, with a fixed prefix of earlier challenges. This fresh-event statement is ArkLib's
refinement of Proposition 4.21, and summing it over the `ϑ` rounds of the block gives back the
factor `ϑ`. In the far case, Lemma 4.22 gives the transfer of distance. Proposition 4.23 aggregates
the bad events of full blocks, and the rounds do not use it.

## Main definitions

* `roundKnowledgeError L ℓ R ϑ b`: the error `2 / |L| + 2 ^ (ℓ + R - ϑ(b + 1)) / |L|` at the
  challenge of a round of block `b`.
* `roundStateAfterMessage`, `roundStateAfterChallenge`: the states of the tree after the message
  and after the challenge.
* `FreshBlockBadEvent b j r' w y`: block `b` has a folding bad event after the challenge `y` of
  round `j`, and had none before.

## Main statements

* `prob_evaluate_eq_le`: two different round messages agree at a uniform point with probability
  at most `2 / |L|`.
* `prob_freshBlockBadEvent_le`: the fresh folding bad event has probability at most
  `2 ^ (ℓ + R - ϑ(b + 1)) / |L|`.
* `closeToCommitment_of_badChallenge`: outside the fresh folding bad event, a witness that makes
  the challenge bad is close to `f⁽⁰⁾` and disagrees with the message.
* `sumcheckRound_rbrKnowledgeSoundness`: round `j < ϑ` of block `b ≤ k` is round-by-round knowledge
  sound from `roundKnowledgeRel β r b j` to `roundKnowledgeRel β r b (j + 1)`, with error
  `roundKnowledgeError L ℓ R ϑ b`.

## Implementation notes

* **The tree is written by hand**, as `RBRKnowledgeTree.message`, `oracleChallenge` and `done`
  with the identity extraction. The witness type stays `Input L 1 ℓ`.
* **Uniqueness of the witness.** `closeToCommitment_unique` needs the bridge hypothesis
  `hbasis : ∀ j : Fin d, β j = β' j` and `0 < ϑ`, which `j < ϑ` gives.

## References

* [Diamond, B. E. and Posen, J., *Polylogarithmic Proofs for Multilinears over Binary Towers*][DP24]
-/

@[expose] public section

namespace Binius.BinaryBasefold

open Interactive Interactive.Choreo OracleComp AdditiveNTT
open Sumcheck (Input)
open Sumcheck.Impl.Representation (Message evaluate toMessage evaluate_eq toMessage_val)
open Fri (historySlot)
open scoped ENNReal NNReal

variable {L : Type} [Field L] [Fintype L] [DecidableEq L]

variable (L) in
/-- **The round-by-round knowledge error of a Sum-check round of block `b`**:
`2 / |L| + 2 ^ (ℓ + R - ϑ(b + 1)) / |L|`. The first term is Schwartz–Zippel for the round
polynomial, the second the fresh folding bad event of block `b`, where `2 ^ (ℓ + R - ϑ(b + 1))` is
the size of `S⁽ϑ⁽ᵇ⁺¹⁾⁾`. -/
noncomputable def roundKnowledgeError (ℓ R ϑ b : ℕ)
    (_ : ChallengeNode oracleRoles (roundProtocolSpec L)) : ℝ≥0∞ :=
  2 / Fintype.card L + 2 ^ (ℓ + R - ϑ * (b + 1)) / Fintype.card L

variable [SampleableType L]

omit [DecidableEq L] in
/-- **Schwartz–Zippel for round messages**: two different messages of degree at most `2` agree at
a uniform point of `L` with probability at most `2 / |L|`. -/
theorem prob_evaluate_eq_le {h h' : Message L 2} (hne : h ≠ h') :
    Pr{let y ← $ᵗ L}[evaluate L 2 h y = evaluate L 2 h' y] ≤ 2 / Fintype.card L := by
  classical
  have hne' : toMessage L 2 h ≠ toMessage L 2 h' := fun heq => hne <| Subtype.ext <|
    CompPoly.CPolynomial.toPoly_injective <| by
      rw [← toMessage_val, ← toMessage_val, heq]
  simp only [evaluate_eq]
  refine (Probability.prob_degreeLE_eval_eq_le hne').trans_eq ?_
  rw [ENNReal.coe_div (by simp), ENNReal.coe_natCast, ENNReal.coe_natCast, Nat.cast_ofNat]

variable (𝔽q : Type) [Field 𝔽q] [Fintype 𝔽q] [hF₂ : Fact (Fintype.card 𝔽q = 2)] [Algebra 𝔽q L]
variable {d : ℕ} [NeZero d] (β' : Fin d → L) [Fact (LinearIndependent 𝔽q β')]
variable [Fact (β' 0 = 1)] {ϑ k R : ℕ} [NeZero R] (hrate : ϑ * (k + 1) + R < d)

/-! ### The fresh folding bad event -/

/-- **The fresh folding bad event of block `b`** at the challenge `y` of round `j`, on the
challenges `r'` and the words `w`: block `b` has no folding bad event with its first `j`
challenges, and has one with `y` appended. -/
def FreshBlockBadEvent (b j : ℕ) (r' : Fin (ϑ * b + j) → L) (w : Fin (b + 1) → L → L) (y : L) :
    Prop :=
  ¬ BlockBadEvent 𝔽q β' hrate b (w (Fin.last b)) (challengeSlice r' (ϑ * b) j le_rfl) ∧
    BlockBadEvent 𝔽q β' hrate b (w (Fin.last b))
      (Fin.snoc (challengeSlice r' (ϑ * b) j le_rfl) y)

/-- **The fresh folding bad event is unlikely**: for `b ≤ k` and `j < ϑ`, it has probability at
most `2 ^ (ℓ + R - ϑ(b + 1)) / |L|` over a uniform challenge, by
`prob_incrementalFoldingBadEvent_fresh_le` and `|S⁽ϑ⁽ᵇ⁺¹⁾⁾| = 2 ^ (ℓ + R - ϑ(b + 1))`. -/
theorem prob_freshBlockBadEvent_le {b j : ℕ} (hb : b ≤ k) (hj : j < ϑ)
    (r' : Fin (ϑ * b + j) → L) (w : Fin (b + 1) → L → L) :
    Pr{let y ← $ᵗ L}[FreshBlockBadEvent 𝔽q β' hrate b j r' w y] ≤
      2 ^ (ϑ * (k + 1) + R - ϑ * (b + 1)) / Fintype.card L := by
  have hend := blockEnd_le (ϑ := ϑ) hb
  have hfresh := prob_incrementalFoldingBadEvent_fresh_le 𝔽q β' (h_ℓ_add_R_rate := hrate)
    (ϑ := ϑ) ⟨ϑ * b, by omega⟩ (midIdx_i := ⟨ϑ * b + j, by omega⟩)
    (midIdx_i_succ := ⟨ϑ * b + j + 1, by omega⟩) (destIdx := ⟨ϑ * b + ϑ, by omega⟩) j hj rfl rfl
    rfl hend (fun y => w (Fin.last b) y) (challengeSlice r' (ϑ * b) j le_rfl)
  refine (prEvent_mono _ _ _ fun y ⟨hnot, ⟨_, _, hbad⟩⟩ =>
    ⟨fun h => hnot ⟨hb, hj.le, h⟩, hbad⟩).trans (hfresh.trans_eq ?_)
  have : Fact (Nat.Prime (ringChar 𝔽q)) := ⟨CharP.prime_ringChar 𝔽q⟩
  have hR : R ≠ 0 := NeZero.ne R
  rw [sDomain_card 𝔽q β' hrate _ (by simp only; omega), hF₂.out, Nat.mul_add_one]
  push_cast
  rfl

/-! ### The states of the tree -/

variable (β : ℕ → L)

/-- **The state after the message `h`** for a general multiplier table `A`. -/
def roundStateAfterMessageTable (A : ℕ → L) (b j : ℕ)
    (x : (L × (Fin (ϑ * b + j) → L)) × (Fin (b + 1) → L → L)) (h : Message L 2)
    (t : Input L 1 (ϑ * (k + 1))) : Prop :=
  HasFoldingBadEvent 𝔽q β' hrate b j x.1.2 x.2 ∨
    (evaluate L 2 h 0 + evaluate L 2 h 1 = x.1.1 ∧ h = tableHonestMessage A t x.1.2 ∧
      CloseToCommitment 𝔽q β' hrate β (x.2 0) t ∧ FoldingConsistent 𝔽q β' hrate b j x.1.2 x.2)

/-- **The state after the challenge `y`** for a general multiplier table `A`. -/
def roundStateAfterChallengeTable (A : ℕ → L) (b j : ℕ)
    (x : (L × (Fin (ϑ * b + j) → L)) × (Fin (b + 1) → L → L)) (h : Message L 2) (y : L)
    (t : Input L 1 (ϑ * (k + 1))) : Prop :=
  evaluate L 2 h 0 + evaluate L 2 h 1 = x.1.1 ∧
    (((evaluate L 2 h y, Fin.snoc x.1.2 y), x.2), t) ∈
      roundKnowledgeRelTable 𝔽q β' hrate β A b (j + 1)

/-- **The state after the message `h`** of round `j` of block `b`, on the statement
`x = ((s, r'), w)` and the witness `t`. Either a folding bad event has happened, or four facts
hold: `h` passes the check, `h` is the honest round polynomial `hᵢ` of `t`, `f⁽⁰⁾` is close to the
commitment of `t`, and the completed blocks are compliant. -/
def roundStateAfterMessage (r : Fin (ϑ * (k + 1)) → L) (b j : ℕ)
    (x : (L × (Fin (ϑ * b + j) → L)) × (Fin (b + 1) → L → L)) (h : Message L 2)
    (t : Input L 1 (ϑ * (k + 1))) : Prop :=
  roundStateAfterMessageTable 𝔽q β' hrate β (eqTable r) b j x h t

/-- **The state after the challenge `y`** of round `j` of block `b`: the message `h` passes the
check `h(0) + h(1) = s`, and the output `((h(y), (r', y)), w)` with the witness `t` is in the
relation after the round. -/
def roundStateAfterChallenge (r : Fin (ϑ * (k + 1)) → L) (b j : ℕ)
    (x : (L × (Fin (ϑ * b + j) → L)) × (Fin (b + 1) → L → L)) (h : Message L 2) (y : L)
    (t : Input L 1 (ϑ * (k + 1))) : Prop :=
  roundStateAfterChallengeTable 𝔽q β' hrate β (eqTable r) b j x h y t

omit [SampleableType L] in
/-- **A bad challenge outside the fresh folding bad event for a general multiplier table `A`**. -/
theorem closeToCommitment_of_badChallengeTable (A : ℕ → L) {b j : ℕ}
    (x : (L × (Fin (ϑ * b + j) → L)) × (Fin (b + 1) → L → L)) (h : Message L 2) (y : L)
    (t : Input L 1 (ϑ * (k + 1)))
    (hbefore : ¬ roundStateAfterMessageTable 𝔽q β' hrate β A b j x h t)
    (hafter : roundStateAfterChallengeTable 𝔽q β' hrate β A b j x h y t)
    (hfresh : ¬ FreshBlockBadEvent 𝔽q β' hrate b j x.1.2 x.2 y) :
    CloseToCommitment 𝔽q β' hrate β (x.2 0) t ∧ h ≠ tableHonestMessage A t x.1.2 ∧
      evaluate L 2 h y = evaluate L 2 (tableHonestMessage A t x.1.2) y := by
  obtain ⟨⟨s, r'⟩, w⟩ := x
  obtain ⟨hsum, hrel⟩ := hafter
  simp only [roundStateAfterMessageTable, not_or] at hbefore
  obtain ⟨hnotBad, hnotHonest⟩ := hbefore
  rcases hrel with hbad | ⟨hy, hclose, hcons⟩
  · exfalso
    rcases (hasFoldingBadEvent_snoc_iff 𝔽q β' hrate r' y w).mp hbad with hpast | hcur
    · exact hnotBad (.inl hpast)
    · exact hfresh ⟨fun h => hnotBad (.inr h), hcur⟩
  · refine ⟨hclose, fun heq => hnotHonest ⟨hsum, heq, hclose,
      (foldingConsistent_snoc_iff 𝔽q β' hrate r' y w).mp hcons⟩, ?_⟩
    rw [evaluate_tableHonestMessage]
    exact hy

omit [SampleableType L] in
/-- **A bad challenge outside the fresh folding bad event.** Suppose the witness `t` gives the
state after the challenge `y` and not the state before it, and block `b` has no fresh folding bad
event at `y`. Then `f⁽⁰⁾` is close to the commitment of `t`, the message `h` is not the honest
round polynomial `hᵢ` of `t`, and `h(y) = hᵢ(y)`. -/
theorem closeToCommitment_of_badChallenge (r : Fin (ϑ * (k + 1)) → L) {b j : ℕ}
    (x : (L × (Fin (ϑ * b + j) → L)) × (Fin (b + 1) → L → L)) (h : Message L 2) (y : L)
    (t : Input L 1 (ϑ * (k + 1)))
    (hbefore : ¬ roundStateAfterMessage 𝔽q β' hrate β r b j x h t)
    (hafter : roundStateAfterChallenge 𝔽q β' hrate β r b j x h y t)
    (hfresh : ¬ FreshBlockBadEvent 𝔽q β' hrate b j x.1.2 x.2 y) :
    CloseToCommitment 𝔽q β' hrate β (x.2 0) t ∧ h ≠ honestMessage r t x.1.2 ∧
      evaluate L 2 h y = evaluate L 2 (honestMessage r t x.1.2) y :=
  closeToCommitment_of_badChallengeTable 𝔽q β' hrate β (eqTable r) x h y t hbefore hafter hfresh

/-! ### Round-by-round knowledge soundness of a round -/

/-- **Round-by-round knowledge soundness of a Sum-check round for a general multiplier table
`A`**. -/
theorem sumcheckRoundTable_rbrKnowledgeSoundness (hbasis : ∀ j : Fin d, β j = β' j)
    (A : ℕ → L) {b j : ℕ} (hb : b ≤ k) (hj : j < ϑ) :
    (oracleVerifier (sumcheckRoundTable (ℓ := ϑ * (k + 1)) A (ϑ * b + j)
        (B := (historySlot L b).bundle)))
      |>.rbrKnowledgeSoundness (roundKnowledgeRelTable 𝔽q β' hrate β A b j)
        (roundKnowledgeRelTable 𝔽q β' hrate β A b (j + 1))
        (roundKnowledgeError L (ϑ * (k + 1)) R ϑ b) := by
  have hi : ϑ * b + j < ϑ * (k + 1) := by have := blockEnd_le (ϑ := ϑ) hb; omega
  refine RBRKnowledgeCert.oracleVerifier_rbrKnowledgeSoundnessUsing _ _ _ _ _ fun x => ?_
  obtain ⟨⟨s, r'⟩, w⟩ := x
  refine .ofTree <| .message (fun _ => Input L 1 (ϑ * (k + 1)))
    (roundStateAfterMessageTable 𝔽q β' hrate β A b j ((s, r'), w)) (fun _ t => t) ?_ fun h =>
      .oracleChallenge (fun _ => Input L 1 (ϑ * (k + 1)))
        (roundStateAfterChallengeTable 𝔽q β' hrate β A b j ((s, r'), w) h) (fun _ t => t) ?_
        fun y => .done id ?_
  · rintro h t (hbad | ⟨hsum, rfl, hclose, hcons⟩)
    · exact .inl hbad
    · exact .inr ⟨hsum.symm.trans (evaluate_tableHonestMessage_zero_add_one A t r' hi),
        hclose, hcons⟩
  · change Pr{let y ← $ᵗ L}[∃ t,
      ¬ roundStateAfterMessageTable 𝔽q β' hrate β A b j ((s, r'), w) h t ∧
      roundStateAfterChallengeTable 𝔽q β' hrate β A b j ((s, r'), w) h y t] ≤
        roundKnowledgeError L (ϑ * (k + 1)) R ϑ b _
    have hbad := closeToCommitment_of_badChallengeTable 𝔽q β' hrate β A ((s, r'), w) h
    refine (prEvent_le_prEvent_add_prEvent_of_imp ($ᵗ L)
      (q := FreshBlockBadEvent 𝔽q β' hrate b j r' w)
      (r := fun y => ∃ t, CloseToCommitment 𝔽q β' hrate β (w 0) t ∧
        (¬ FreshBlockBadEvent 𝔽q β' hrate b j r' w y ∧
          (¬ roundStateAfterMessageTable 𝔽q β' hrate β A b j ((s, r'), w) h t ∧
            roundStateAfterChallengeTable 𝔽q β' hrate β A b j ((s, r'), w) h y t)))
      fun y ⟨t, ht⟩ hr => by_contra fun hf => hr ⟨t, (hbad y t ht.1 ht.2 hf).1, hf, ht⟩).trans
      ((add_le_add le_rfl (prEvent_exists_and_le_of_subsingleton ($ᵗ L)
        (CloseToCommitment 𝔽q β' hrate β (w 0)) _ (ε := 2 / Fintype.card L) (fun t₀ _ => ?_)
        fun _ h₁ _ h₂ => closeToCommitment_unique 𝔽q β' hrate hbasis (by omega) h₁ h₂)).trans ?_)
    · by_cases hne : h = tableHonestMessage A t₀ r'
      · exact (prEvent_eq_zero_of_forall_not _ _ fun y hy =>
          (hbad y t₀ hy.2.1 hy.2.2 hy.1).2.1 hne).trans_le bot_le
      · exact (prEvent_mono _ _ _ fun y hy => (hbad y t₀ hy.2.1 hy.2.2 hy.1).2.2).trans
          (prob_evaluate_eq_le hne)
    · exact (add_comm _ _).trans_le
        (add_le_add le_rfl (prob_freshBlockBadEvent_le 𝔽q β' hrate hb hj r' w))
  · intro t ht
    have ht := (oracleVerifier_validAcceptance_iff _ _ _ _ _).mp ht
    rw [eval_sumcheckRoundTable] at ht
    exact ⟨of_decide_eq_true (ht.1 _ List.mem_cons_self), ht.2⟩

/-- **Round-by-round knowledge soundness of a Sum-check round** (D18, section 7.4, item 1). For
`b ≤ k` and `j < ϑ`, round `j` of block `b` is round-by-round knowledge sound from
`roundKnowledgeRel β r b j` to `roundKnowledgeRel β r b (j + 1)`, with the uniform sampler and the
error `2 / |L| + 2 ^ (ℓ + R - ϑ(b + 1)) / |L|` at its challenge. The extraction is the identity on
the witness `t`. -/
theorem sumcheckRound_rbrKnowledgeSoundness (hbasis : ∀ j : Fin d, β j = β' j)
    (r : Fin (ϑ * (k + 1)) → L) {b j : ℕ} (hb : b ≤ k) (hj : j < ϑ) :
    (oracleVerifier (sumcheckRound r (ϑ * b + j) (B := (historySlot L b).bundle)))
      |>.rbrKnowledgeSoundness (roundKnowledgeRel 𝔽q β' hrate β r b j)
        (roundKnowledgeRel 𝔽q β' hrate β r b (j + 1))
        (roundKnowledgeError L (ϑ * (k + 1)) R ϑ b) :=
  sumcheckRoundTable_rbrKnowledgeSoundness 𝔽q β' hrate β hbasis (eqTable r) hb hj

end Binius.BinaryBasefold
