/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen, Quang Dao
-/
module

public import ArkLib.Interactive.Choreo.Soundness
public import ArkLib.Interactive.Security.Implications.BadEvents
public import ArkLib.ProofSystem.Binius.BinaryBasefold.Protocol
public import ArkLib.Data.Probability.Instances

/-!
# Round-by-round soundness of a Binary Basefold block

This file proves round-by-round soundness of the Sum-check part of Binary Basefold
([DP24], Construction 4.12): one round `sumcheckRound`, and one block `commitBlock` of `ϑ` rounds
with its commitment. Numbered references are to the May 2026 revision of [DP24] (ePrint 2024/504).

The languages fix a relation `G` between oracle data and multilinears, with at most one
witness `t` for each `w` (`hG`). A statement `(s, r')` is in the language when some `t` with
`(w, t) ∈ G` has the honest claim `s = honestClaim r t r'`. For a block, `G` reads the first
committed word `f⁽⁰⁾` of the history. The intended instance is unique-decoding closeness of
`f⁽⁰⁾` to the encoding of `t`, the legacy `FirstOracleWitnessConsistent`.

A round is sound by the Sum-check argument. Let `t` be the one witness of `w`, and let the claim
`s` be false for it. If the check `h(0) + h(1) = s` passes, then `h` differs from the honest round
polynomial `hᵢ` of `t`, at `0` or at `1` (`evaluate_honestMessage_zero_add_one`). The output claim
`h(r'ᵢ)` is true only if `h(r'ᵢ) = hᵢ(r'ᵢ)` (`evaluate_honestMessage`). Both have degree at most
`2`, and a uniform `r'ᵢ` makes them agree with probability at most `2 / |L|`. The commitment has
no challenge and keeps the first word. `Choreo.rbrSoundness_repeatUp` puts the rounds and
the commitment together.

The languages say nothing about the committed words after the first. The consistency of the folds
is the business of the query phase, and the plan for it is in
`docs/design/interaction-rebuild/D18-binary-basefold.md`, section 7.

## Main definitions

* `claimLanguage r G i`: the statements `(s, r')` after `i` rounds whose claim is the honest claim
  of a witness of the oracle data.
* `blockLanguage r G i b`: `claimLanguage` for a history of `b + 1` words, with `G` on the first.
* `roundBadEvents r x`: the bad event of a round at its challenge.
* `roundError L`, `blockError L ϑ`: the errors `2 / |L|` of a round and of every round of a block.

## Main statements

* `sumcheckRound_rbrSoundness`: round `i < ℓ` is round-by-round sound from `claimLanguage r G i`
  to `claimLanguage r G (i + 1)`, with error `2 / |L|`.
* `commitTail_rbrSoundness`: the commitment at the end of a block is round-by-round sound from
  `blockLanguage r G (ϑ * b + ϑ) b` to `blockLanguage r G (ϑ * (b + 1)) (b + 1)`, with no
  challenge.
* `commitBlock_rbrSoundness`: block `b ≤ k` is round-by-round sound from
  `blockLanguage r G (ϑ * b) b` to `blockLanguage r G (ϑ * (b + 1)) (b + 1)`, with error
  `2 / |L|` at each of its `ϑ` challenges.

## Implementation notes

* **Plain soundness.** The language quantifies over the witness `t` without extracting it.
  Uniqueness (`hG`) turns the union over witnesses into one event. In `Knowledge.lean`,
  `basefold_rbrKnowledgeSoundness` proves round-by-round knowledge soundness of Binary Basefold.
* **The check enters the bad event.** A `verifier checks` line is not a node of the protocol. The
  bad event of a round asks that the check passes, that the output claim is true for a witness,
  and nothing else. When the check fails, the event is empty.

## References

* [Diamond, B. E. and Posen, J., *Polylogarithmic Proofs for Multilinears over Binary Towers*][DP24]
-/

@[expose] public section

namespace Binius.BinaryBasefold

open Interactive Interactive.Choreo OracleComp
open Sumcheck (Input)
open Sumcheck.Impl.Representation (Message evaluate toMessage evaluate_eq)
open Fri (historySlot appendWord)
open scoped ENNReal NNReal

variable {L : Type} [Field L] [DecidableEq L]

/-! ### Languages and errors -/

section Languages

variable {ℓ : ℕ} {D : Type}

/-- The set of pairs of a statement `((s, r'), w)` and a witness `t` such that `(w, t) ∈ G` and
`s = tableHonestClaim A t r'`. -/
def claimWitnessRelTable (A : ℕ → L) (G : Set (D × Input L 1 ℓ)) (i : ℕ) :
    Set (((L × (Fin i → L)) × D) × Input L 1 ℓ) :=
  {(((s, r'), w), t) | (w, t) ∈ G ∧ s = tableHonestClaim A t r'}

/-- **The true claims after `i` rounds for a general multiplier table `A`**. -/
def claimLanguageTable (A : ℕ → L) (G : Set (D × Input L 1 ℓ)) (i : ℕ) :
    Set ((L × (Fin i → L)) × D) :=
  (claimWitnessRelTable A G i).language

/-- The set of pairs of a statement `((s, r'), w)` and a witness `t` such that `G` relates the
oracle data `w` to `t` and `s` is the honest claim after the challenges `r'`. -/
def claimWitnessRel (r : Fin ℓ → L) (G : Set (D × Input L 1 ℓ)) (i : ℕ) :
    Set (((L × (Fin i → L)) × D) × Input L 1 ℓ) :=
  claimWitnessRelTable (eqTable r) G i

/-- **The true claims after `i` rounds.** A statement `(s, r')` with oracle data `w` is in the
language when some `t` with `(w, t) ∈ G` has the honest claim `s = honestClaim r t r'`. -/
def claimLanguage (r : Fin ℓ → L) (G : Set (D × Input L 1 ℓ)) (i : ℕ) :
    Set ((L × (Fin i → L)) × D) :=
  claimLanguageTable (eqTable r) G i

/-- The preimage of `G` that keeps the first word of the history and the witness `t`. -/
def firstWordRel (G : Set ((L → L) × Input L 1 ℓ)) (b : ℕ) :
    Set ((Fin (b + 1) → L → L) × Input L 1 ℓ) :=
  (fun q : (Fin (b + 1) → L → L) × Input L 1 ℓ => (q.1 0, q.2)) ⁻¹' G

/-- **The true claims after `i` rounds for a general multiplier table `A` and word history**. -/
abbrev blockLanguageTable (A : ℕ → L) (G : Set ((L → L) × Input L 1 ℓ)) (i b : ℕ) :
    Set ((L × (Fin i → L)) × (Fin (b + 1) → L → L)) :=
  claimLanguageTable A (firstWordRel G b) i

/-- **The true claims after `i` rounds, for a history of `b + 1` words.** This is
`claimLanguage` with the relation `G` on the first word `f⁽⁰⁾` of the history. -/
abbrev blockLanguage (r : Fin ℓ → L) (G : Set ((L → L) × Input L 1 ℓ)) (i b : ℕ) :
    Set ((L × (Fin i → L)) × (Fin (b + 1) → L → L)) :=
  blockLanguageTable (eqTable r) G i b

/-- **The bad event of a round for a general multiplier table `A`** on `x = ((s, r'), w)`. -/
def roundBadEventsTable (A : ℕ → L) (G : Set (D × Input L 1 ℓ)) {i : ℕ}
    (x : (L × (Fin i → L)) × D) : BadEventTree oracleRoles (roundProtocolSpec L) :=
  .message fun h => .oracleChallenge (fun y =>
    evaluate L 2 h 0 + evaluate L 2 h 1 = x.1.1 ∧
      ∃ t, (x.2, t) ∈ G ∧ evaluate L 2 h y = tableHonestClaim A t (Fin.snoc x.1.2 y)) fun _ => .done

/-- **The bad event of a round** on the statement `x = ((s, r'), w)`. After the message `h`, the
challenge `r'ᵢ` is bad when the check `h(0) + h(1) = s` passes and the output claim `h(r'ᵢ)` is
the honest claim of a witness of `w` after the challenges `r'` and `r'ᵢ`. -/
def roundBadEvents (r : Fin ℓ → L) (G : Set (D × Input L 1 ℓ)) {i : ℕ}
    (x : (L × (Fin i → L)) × D) : BadEventTree oracleRoles (roundProtocolSpec L) :=
  roundBadEventsTable (eqTable r) G x

end Languages

variable [Fintype L]

variable (L) in
/-- **The round-by-round error of a Sum-check round**: `2 / |L|`, the chance that two different
polynomials of degree at most `2` agree at a uniform point of `L`. -/
noncomputable def roundError (_ : ChallengeNode oracleRoles (roundProtocolSpec L)) : ℝ≥0∞ :=
  (((2 : ℕ) : ℝ≥0) / Fintype.card L : ℝ≥0)

variable (L) in
/-- **The round-by-round errors of a block**: `2 / |L|` at the challenge of each of the `ϑ`
rounds, placed by `Choreo.repeatNodes`. The commitment has no challenge. -/
noncomputable def blockError (ϑ : ℕ) : ChallengeNode oracleRoles (blockProtocolSpec L ϑ) → ℝ≥0∞ :=
  repeatNodes (M := fun _ => ℝ≥0∞) ϑ _ (fun _ => roundError L) fun _ => 0

/-! ### One round -/

variable [SampleableType L] {ℓ : ℕ}

/-- **Round-by-round soundness of a Sum-check round for a general multiplier table `A`**. -/
theorem sumcheckRoundTable_rbrSoundness {B : OracleBundle} (A : ℕ → L)
    (G : Set (B.Data × Input L 1 ℓ)) (hG : ∀ w t t', (w, t) ∈ G → (w, t') ∈ G → t = t') {i : ℕ}
    (hi : i < ℓ) :
    (oracleVerifier (sumcheckRoundTable (ℓ := ℓ) A i (B := B))).rbrSoundness
      (claimLanguageTable A G i) (claimLanguageTable A G (i + 1)) (roundError L) := by
  refine oracleVerifier_rbrSoundnessUsing_of_badEvents _ _ _ _ _ (roundBadEventsTable A G)
    (fun x hx h => ⟨?_, fun _ _ => trivial⟩) fun x hx tr hchecks hout => ?_
  · obtain ⟨⟨s, r'⟩, w⟩ := x
    change Pr{let y ← $ᵗ L}[evaluate L 2 h 0 + evaluate L 2 h 1 = s ∧
      ∃ t, (w, t) ∈ G ∧ evaluate L 2 h y = tableHonestClaim A t (Fin.snoc r' y)] ≤
        (((2 : ℕ) : ℝ≥0) / Fintype.card L : ℝ≥0)
    by_cases hsum : evaluate L 2 h 0 + evaluate L 2 h 1 = s
    · by_cases hex : ∃ t, (w, t) ∈ G
      · obtain ⟨t, ht⟩ := hex
        have hne : evaluate L 2 h 0 + evaluate L 2 h 1 ≠
            evaluate L 2 (tableHonestMessage A t r') 0 +
              evaluate L 2 (tableHonestMessage A t r') 1 := by
          rw [hsum, evaluate_tableHonestMessage_zero_add_one A t r' hi]
          exact fun heq =>
            hx ((Set.mem_language_iff (claimWitnessRelTable A G i) _).mpr ⟨t, ht, heq⟩)
        obtain ⟨a, ha⟩ :
            ∃ a : L, evaluate L 2 h a ≠ evaluate L 2 (tableHonestMessage A t r') a := by
          by_contra! hall
          exact hne (by rw [hall 0, hall 1])
        refine (prEvent_mono _ _ _ fun y hy => ?_).trans
          (Probability.prob_agreement_of_sum_ne {a} (toMessage L 2 h)
            (toMessage L 2 (tableHonestMessage A t r')) (by simpa [← evaluate_eq] using ha))
        obtain ⟨-, t', ht', hy⟩ := hy
        rw [hG w t' t ht' ht, ← evaluate_tableHonestMessage] at hy
        rw [← evaluate_eq, ← evaluate_eq]
        exact hy
      · exact (prEvent_eq_zero_of_forall_not _ _ fun y hy =>
          hex (hy.2.elim fun t ht => ⟨t, ht.1⟩)).trans_le bot_le
    · exact (prEvent_eq_zero_of_forall_not _ _ fun y hy => hsum hy.1).trans_le bot_le
  · obtain ⟨⟨s, r'⟩, w⟩ := x
    obtain ⟨h, y, ⟨⟩⟩ := tr
    rw [eval_sumcheckRoundTable] at hchecks hout
    rw [claimLanguageTable, Set.mem_language_iff] at hout
    exact .inl ⟨of_decide_eq_true (hchecks _ List.mem_cons_self), hout⟩

/-- **Round-by-round soundness of a Sum-check round.** Let `G` tie each oracle data to at most one
multilinear `t` (`hG`). For `i < ℓ`, round `i` is round-by-round sound from `claimLanguage r G i`
to `claimLanguage r G (i + 1)`, with the uniform sampler and error `2 / |L|`. If the claim `s` is
false for the witness `t` of `w` and the check passes, the message `h` differs from the honest
round polynomial of `t` at `0` or at `1`. The output claim is true only if the two agree at the
challenge (`evaluate_honestMessage`), which has probability at most `2 / |L|`
(`Probability.prob_agreement_of_sum_ne`). -/
theorem sumcheckRound_rbrSoundness {B : OracleBundle} (r : Fin ℓ → L)
    (G : Set (B.Data × Input L 1 ℓ)) (hG : ∀ w t t', (w, t) ∈ G → (w, t') ∈ G → t = t') {i : ℕ}
    (hi : i < ℓ) :
    (oracleVerifier (sumcheckRound r i (B := B))).rbrSoundness (claimLanguage r G i)
      (claimLanguage r G (i + 1)) (roundError L) :=
  sumcheckRoundTable_rbrSoundness (eqTable r) G hG hi

/-! ### One block -/

variable (β : ℕ → L) {ϑ k : ℕ}

omit [DecidableEq L] [Fintype L] [SampleableType L] in
/-- **Round-by-round soundness of the commitment at the end of block `b` for a general multiplier
table `A`**. -/
theorem commitTailTable_rbrSoundness (A : ℕ → L)
    (G : Set ((L → L) × Input L 1 (ϑ * (k + 1)))) (b : ℕ)
    (ε : ChallengeNode oracleRoles
      (OracleProtocolSpec.oracle (L → L) OracleInterface.instFunction OracleProtocolSpec.done) →
      ℝ≥0∞) :
    (oracleVerifier (commitTail β (k := k) b)).rbrSoundness
      (blockLanguageTable A G (ϑ * b + ϑ) b) (blockLanguageTable A G (ϑ * (b + 1)) (b + 1)) ε := by
  refine oracleVerifier_rbrSoundnessUsing_of_badEvents _ _ _ _ _ (fun _ => .oracle fun _ => .done)
    (fun _ _ _ => trivial) fun x hx tr _ hout => hx ?_
  obtain ⟨⟨s, r'⟩, w⟩ := x
  obtain ⟨g, ⟨⟩⟩ := tr
  rw [blockLanguageTable, claimLanguageTable, Set.mem_language_iff] at hout ⊢
  obtain ⟨t, ht, hs⟩ := hout
  refine ⟨t, ?_, hs⟩
  change (w 0, t) ∈ G
  change (Fin.snoc (α := fun _ => L → L) w g (Fin.castSucc 0), t) ∈ G at ht
  rwa [Fin.snoc_castSucc] at ht

omit [DecidableEq L] [Fintype L] [SampleableType L] in
/-- **Round-by-round soundness of the commitment at the end of block `b`.** The prover appends a
word to the history, the first word does not change, and neither does the claim. The commitment
has no challenge: an output in `blockLanguage r G (ϑ * (b + 1)) (b + 1)` comes from an input in
`blockLanguage r G (ϑ * b + ϑ) b`. -/
theorem commitTail_rbrSoundness (r : Fin (ϑ * (k + 1)) → L)
    (G : Set ((L → L) × Input L 1 (ϑ * (k + 1)))) (b : ℕ)
    (ε : ChallengeNode oracleRoles
      (OracleProtocolSpec.oracle (L → L) OracleInterface.instFunction OracleProtocolSpec.done) →
      ℝ≥0∞) :
    (oracleVerifier (commitTail β (k := k) b)).rbrSoundness
      (blockLanguage r G (ϑ * b + ϑ) b) (blockLanguage r G (ϑ * (b + 1)) (b + 1)) ε :=
  commitTailTable_rbrSoundness β (eqTable r) G b ε

/-- **Round-by-round soundness of block `b` for a general multiplier table `A`**. -/
theorem commitBlockTable_rbrSoundness (A : ℕ → L)
    (G : Set ((L → L) × Input L 1 (ϑ * (k + 1))))
    (hG : ∀ f t t', (f, t) ∈ G → (f, t') ∈ G → t = t')
    {b : ℕ} (hb : b ≤ k) :
    (oracleVerifier (commitBlockTable β (ϑ := ϑ) (k := k) A b)).rbrSoundness
      (blockLanguageTable A G (ϑ * b) b) (blockLanguageTable A G (ϑ * (b + 1)) (b + 1))
      (blockError L ϑ) := by
  have hle : ϑ * (b + 1) ≤ ϑ * (k + 1) := Nat.mul_le_mul_left ϑ (by omega)
  rw [commitBlockTable_eq_repeatUp]
  exact rbrSoundness_repeatUp (T := fun j => L × (Fin (ϑ * b + j) → L))
    (B := fun _ => (historySlot L b).bundle) (W := fun _ => Input L 1 (ϑ * (k + 1)))
    (p := fun _ => roundProtocolSpec L) ϑ (fun j y => sumcheckRoundTable A (ϑ * b + j) y) _
    (fun j => blockLanguageTable A G (ϑ * b + j) b) (fun _ => roundError L)
    (fun j => sumcheckRoundTable_rbrSoundness (B := (historySlot L b).bundle) (i := ϑ * b + j) A
      (firstWordRel G b) (fun w t t' => hG (w 0) t t') (by
      have := j.isLt
      rw [Nat.mul_add_one] at hle
      omega))
    (commitTailTable_rbrSoundness β A G b _)

/-- **Round-by-round soundness of block `b`.** Let `G` tie each word `f⁽⁰⁾` to at most one
multilinear `t` (`hG`). For `b ≤ k`, the block `commitBlock β r b` is round-by-round sound from
`blockLanguage r G (ϑ * b) b` to `blockLanguage r G (ϑ * (b + 1)) (b + 1)`, with the uniform
sampler and the error `2 / |L|` at each of its `ϑ` challenges (`blockError`). Each round is sound
by `sumcheckRound_rbrSoundness`, the commitment by `commitTail_rbrSoundness`, and
`Choreo.rbrSoundness_repeatUp` composes them along `commitBlock_eq_repeatUp`. -/
theorem commitBlock_rbrSoundness (r : Fin (ϑ * (k + 1)) → L)
    (G : Set ((L → L) × Input L 1 (ϑ * (k + 1))))
    (hG : ∀ f t t', (f, t) ∈ G → (f, t') ∈ G → t = t')
    {b : ℕ} (hb : b ≤ k) :
    (oracleVerifier (commitBlock β r b)).rbrSoundness (blockLanguage r G (ϑ * b) b)
      (blockLanguage r G (ϑ * (b + 1)) (b + 1))
      (blockError L ϑ) :=
  commitBlockTable_rbrSoundness β (eqTable r) G hG hb

end Binius.BinaryBasefold
