/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen, Quang Dao, Alexander Hicks
-/
module

public import ArkLib.Data.Probability.Instances
public import ArkLib.Interactive.Choreo.Knowledge
public import ArkLib.Interactive.Security.Implications.BadEvents
public import ArkLib.ProofSystem.Binius.BinaryBasefold.BridgeQuery
public import ArkLib.ProofSystem.Binius.BinaryBasefold.Knowledge.FinalValue

/-!
# Round-by-round knowledge soundness of the closing steps of Binary Basefold

This file proves round-by-round knowledge soundness of the closing steps of Binary Basefold
([DP24], Construction 4.12, and Proposition 4.24 for the bound). After the last block, the verifier
checks the final claim `s' = eq̃(r, r') · c`, sends `γ` points of `B_{ℓ+R}` and runs the query
phase on the committed words (`closingSteps`, in `Protocol.lean`). The input language is
`finalKnowledgeLanguage r`. Pairing each input in this language with the witness `()` gives
`finalKnowledgeRel r`. Numbered references are to the May 2026 revision of [DP24]
(ePrint 2024/504). The plan is in
`docs/design/interaction-rebuild/D18-binary-basefold.md`, section 7.4, item 4.

Round-by-round soundness suffices because the witness is `Unit` on both sides
(`Choreo.rbrKnowledgeSoundnessUsing_of_rbrSoundnessUsing`). It comes from one bad event at the query
challenge (`ClosingBadEvent`): the claim check passes and every query check passes at every point.
Outside `finalKnowledgeLanguage r`, either the claim check fails and the event is empty, or no
block has a folding bad event and the words are not consistent with `c`. In the second case,
`prob_all_queryChecks_le` bounds the probability for one point by `1/2 + 1/(2 · 2^R)`, and the
`γ` points are independent.

`prob_all_queryChecks_le` states its hypotheses on the legacy oracles `legacyOracles w` and the
legacy statement `legacyFinalStatement r' s c`. `finalSumcheckOracleConsistent_iff` translates the
consistency hypothesis. `hasIncrementalBadEvent_legacyOracles_iff`, with the legacy
`blockBadEventExists_iff_incrementalBadEventExists_last`, translates the bad events block by block.

## Main definitions

* `closingError R γ`: the error `(1/2 + 1/(2 · 2^R))^γ` at the query challenge.
* `ClosingBadEvent`, `closingBadEvents`: the bad event at the query challenge and its tree.

## Main statements

* `hasIncrementalBadEvent_legacyOracles_iff`: the legacy incremental bad event of `legacyOracles w`
  at the final frontier is `HasFoldingBadEvent k ϑ`.
* `prob_closingBadEvent_le` bounds the probability of the bad event by `(1/2 + 1/(2 · 2^R))^γ`
  when `(x, ()) ∉ finalKnowledgeRel r`.
* `closingSteps_rbrSoundness` proves round-by-round soundness from `finalKnowledgeLanguage r`
  to `Set.univ` with error `(1/2 + 1/(2 · 2^R))^γ`.
* `closingSteps_rbrKnowledgeSoundness` proves round-by-round knowledge soundness from
  `finalKnowledgeRel r` to `Set.univ.unitRelation` with the same error.

## Implementation notes

* **The output relation.** `basefold` outputs `()` with no oracles. The output relation holds
  everywhere. The output language is `Set.univ`, as in FRI's `queryRound_rbrSoundness`, and the
  composition lemmas use `Set.univ.unitRelation`.
* **The legacy index.** The legacy statements place block `j` at `j · ϑ`, and the relations at
  `ϑ · j`. A private adapter of the legacy `incrementalFoldingBadEvent_congr` transports the legacy
  incremental bad event along equal index values.

## References

* [Diamond, B. E. and Posen, J., *Polylogarithmic Proofs for Multilinears over Binary Towers*][DP24]
-/

@[expose] public section

namespace Binius.BinaryBasefold

open Interactive Interactive.Choreo AdditiveNTT OracleComp
open Sumcheck (Input)
open Fri (historySlot)
open Binius.BinaryBasefold.QueryPhase (queryRbrKnowledgeErrorSingleRepetition)
open scoped ENNReal NNReal Interactive.Choreo.ProtocolNotation

variable {L : Type} [Field L] [Fintype L] [DecidableEq L]
variable (𝔽q : Type) [Field 𝔽q] [Fintype 𝔽q] [Fact (Fintype.card 𝔽q = 2)] [Algebra 𝔽q L]
variable {d : ℕ} [NeZero d] (β' : Fin d → L) [Fact (LinearIndependent 𝔽q β')]
variable [Fact (β' 0 = 1)] {ϑ k R : ℕ} [NeZero R] (hrate : ϑ * (k + 1) + R < d)

omit [Fintype 𝔽q] [Fact (Fintype.card 𝔽q = 2)] in
/-- The characteristic of `𝔽q` is a prime, as the legacy domains require. -/
local instance instFactPrimeRingCharQuery [Finite 𝔽q] : Fact (Nat.Prime (ringChar 𝔽q)) :=
  ⟨CharP.prime_ringChar 𝔽q⟩

/-! ### The bad events on legacy oracles -/

/-- Transports the legacy `IncrementalFoldingBadEvent` between two blocks whose starts have the
same value and whose prefixes have the same length, with words that agree pointwise and challenges
that agree entrywise. It aligns the data and applies the legacy `incrementalFoldingBadEvent_congr`.
-/
private theorem incrementalFoldingBadEvent_transport {i i' mid mid' dest dest' : Fin d}
    {m m' : ℕ} (hi : (i : ℕ) = i') (hm : m = m') (hk : m ≤ ϑ) (hk' : m' ≤ ϑ)
    (hmi : (mid : ℕ) = i + m) (hmi' : (mid' : ℕ) = i' + m') (hdi : (dest : ℕ) = i + ϑ)
    (hdi' : (dest' : ℕ) = i' + ϑ) (hle : (dest : ℕ) ≤ ϑ * (k + 1))
    (hle' : (dest' : ℕ) ≤ ϑ * (k + 1)) (f : L → L)
    (fi : sDomain 𝔽q β' hrate i → L) (fi' : sDomain 𝔽q β' hrate i' → L)
    (hf : ∀ y, fi y = f y) (hf' : ∀ y, fi' y = f y) (ch : Fin m → L) (ch' : Fin m' → L)
    (hch : ∀ (a : ℕ) (ha : a < m) (ha' : a < m'), ch ⟨a, ha⟩ = ch' ⟨a, ha'⟩) :
    IncrementalFoldingBadEvent 𝔽q β' (h_ℓ_add_R_rate := hrate) (block_start_idx := i)
        (midIdx := mid) (destIdx := dest) m hk hmi hdi hle fi ch ↔
      IncrementalFoldingBadEvent 𝔽q β' (h_ℓ_add_R_rate := hrate) (block_start_idx := i')
        (midIdx := mid') (destIdx := dest') m' hk' hmi' hdi' hle' fi' ch' := by
  obtain rfl : i = i' := Fin.ext hi
  obtain rfl : dest = dest' := Fin.ext (by omega)
  obtain rfl : fi = fi' := funext fun y => (hf y).trans (hf' y).symm
  subst hm
  exact incrementalFoldingBadEvent_congr 𝔽q β' i (Fin.ext (by omega)) rfl hk hk' hmi hmi' hdi hle
    fi ch ch' (heq_of_eq (funext fun a => hch a a.isLt a.isLt))

variable [NeZero ϑ]

/-- **The legacy bad event of oracle `j` is the bad event of block `j`.** At the final frontier,
the legacy `IncrementalBadEventAtBlock` of the oracle `j` of `legacyOracles w`, on the challenges
`r'`, is `BlockBadEvent` of block `b = j` with its `ϑ` challenges. The legacy final statement
`legacyFinalStatement r' s c` has the challenges `r'`. -/
theorem incrementalBadEventAtBlock_legacyOracles_iff (w : Fin (k + 1) → L → L)
    (r' : Fin (ϑ * (k + 1)) → L)
    (j : Fin (toOutCodewordsCount (ϑ * (k + 1)) ϑ (Fin.last (ϑ * (k + 1))))) (b : Fin (k + 1))
    (hjb : (j : ℕ) = b) :
    IncrementalBadEventAtBlock 𝔽q β' (h_ℓ_add_R_rate := hrate) (Fin.last (ϑ * (k + 1)))
        (OracleFrontierIndex.mkFromStmtIdx (Fin.last (ϑ * (k + 1)))) (legacyOracles 𝔽q hrate w)
        r' j ↔
      BlockBadEvent 𝔽q β' hrate b (w b) (challengeSlice r' (ϑ * b) ϑ (blockEnd_le b.is_le)) := by
  have hb : (b : ℕ) * ϑ + ϑ ≤ ϑ * (k + 1) := by
    rw [Nat.mul_comm]
    exact blockEnd_le b.is_le
  have hmin : min ϑ (ϑ * (k + 1) - (j : ℕ) * ϑ) = ϑ := by
    rw [hjb]
    omega
  unfold IncrementalBadEventAtBlock BlockBadEvent
  simp only
  rw [exists_prop_of_true b.is_le, exists_prop_of_true le_rfl]
  refine incrementalFoldingBadEvent_transport 𝔽q β' hrate ?_ hmin _ _ _ _ _ _ _ _ (w b) _ _
    (fun y => ?_) (fun _ => rfl) _ _ fun a _ _ => ?_
  · change (j : ℕ) * ϑ = ϑ * b
    rw [hjb, Nat.mul_comm]
  · exact congrArg (fun i => w i (y : L)) (Fin.ext hjb)
  · exact congrArg r' (Fin.ext (show (j : ℕ) * ϑ + a = ϑ * b + a by rw [hjb, Nat.mul_comm]))

/-- **The legacy bad event at the final frontier is `HasFoldingBadEvent`.** Some oracle of
`legacyOracles w` has a legacy incremental bad event on the challenges `r'` iff some block of `w`
has a folding bad event after all `ϑ · (k + 1)` challenges `r'`. The legacy final statement
`legacyFinalStatement r' s c` has the challenges `r'`. -/
theorem hasIncrementalBadEvent_legacyOracles_iff (w : Fin (k + 1) → L → L)
    (r' : Fin (ϑ * (k + 1)) → L) :
    HasIncrementalBadEvent 𝔽q β' (h_ℓ_add_R_rate := hrate) (Fin.last (ϑ * (k + 1)))
        (OracleFrontierIndex.mkFromStmtIdx (Fin.last (ϑ * (k + 1)))) (legacyOracles 𝔽q hrate w)
        r' ↔
      HasFoldingBadEvent 𝔽q β' hrate k ϑ r' w := by
  have hcount : toOutCodewordsCount (ϑ * (k + 1)) ϑ
      (OracleFrontierIndex.mkFromStmtIdx (Fin.last (ϑ * (k + 1)))).val = k + 1 :=
    toOutCodewordsCount_last_mul_succ
  have hblocks : HasFoldingBadEvent 𝔽q β' hrate k ϑ r' w ↔ ∃ b : Fin (k + 1),
      BlockBadEvent 𝔽q β' hrate b (w b) (challengeSlice r' (ϑ * b) ϑ (blockEnd_le b.is_le)) := by
    unfold HasFoldingBadEvent
    rw [Fin.exists_fin_succ']
    simp only [Fin.val_castSucc, Fin.val_last]
  rw [hblocks]
  constructor
  · rintro ⟨j, hj⟩
    exact ⟨⟨j, by omega⟩,
      (incrementalBadEventAtBlock_legacyOracles_iff 𝔽q β' hrate w r' j _ rfl).mp hj⟩
  · rintro ⟨b, hb⟩
    exact ⟨⟨b, by omega⟩,
      (incrementalBadEventAtBlock_legacyOracles_iff 𝔽q β' hrate w r' _ b rfl).mpr hb⟩

/-! ### The closing steps -/

section Closing

variable (β : ℕ → L)

variable (R) in
/-- **The error of the query challenge**: `(1/2 + 1/(2 · 2^R))^γ`, the `γ`th power of the legacy
`queryRbrKnowledgeErrorSingleRepetition` (`coe_queryRbrKnowledgeErrorSingleRepetition`). -/
noncomputable def closingError (γ : ℕ) : ℝ≥0∞ :=
  ((1 / 2 : ℝ≥0∞) + 1 / (2 * 2 ^ R)) ^ γ

omit [NeZero R] in
variable (R) in
/-- The legacy error of one query repetition is `1/2 + 1/(2 · 2^R)` in `ℝ≥0∞`. -/
theorem coe_queryRbrKnowledgeErrorSingleRepetition :
    (queryRbrKnowledgeErrorSingleRepetition (𝓡 := R) : ℝ≥0∞) = 1 / 2 + 1 / (2 * 2 ^ R) := by
  simp only [queryRbrKnowledgeErrorSingleRepetition]
  push_cast
  rfl

/-- **The bad event of the query challenge for a general multiplier evaluator `evalA`**: the claim
check `s' = evalA r' * c` passes and every query check passes at every point `v m`. -/
def ClosingBadEventWith (evalA : (Fin (ϑ * (k + 1)) → L) → L) (R γ : ℕ)
    (x : (L × (Fin (ϑ * (k + 1)) → L) × L) × (historySlot L k).bundle.Data)
    (v : Fin γ → Fin (ϑ * (k + 1) + R) → Fin 2) : Prop :=
  x.1.1 = evalA x.1.2.1 * x.1.2.2 ∧
    ∀ m, (queryChecks β (fun j => x.2 j) x.1.2.1 x.1.2.2 (v m)).all VerifierCheck.holds = true

/-- **The bad-event tree of `closingStepsWith`**: one event, `ClosingBadEventWith`, at the query
challenge. -/
def closingBadEventsWith (evalA : (Fin (ϑ * (k + 1)) → L) → L) (R γ : ℕ)
    (x : (L × (Fin (ϑ * (k + 1)) → L) × L) × (historySlot L k).bundle.Data) :
    BadEventTree oracleRoles (queryProtocolSpec (ϑ * (k + 1) + R) γ) :=
  .oracleChallenge (ClosingBadEventWith β evalA R γ x) fun _ => .done

/-- **The bad event of the query challenge**: the claim check passes, and every check of the
query phase passes at every point `v m`. -/
def ClosingBadEvent (r : Fin (ϑ * (k + 1)) → L) (R γ : ℕ)
    (x : (L × (Fin (ϑ * (k + 1)) → L) × L) × (historySlot L k).bundle.Data)
    (v : Fin γ → Fin (ϑ * (k + 1) + R) → Fin 2) : Prop :=
  ClosingBadEventWith β (eqTilde r) R γ x v

/-- **The bad-event tree of the closing steps**: one event, `ClosingBadEvent`, at the query
challenge. -/
def closingBadEvents (r : Fin (ϑ * (k + 1)) → L) (R γ : ℕ)
    (x : (L × (Fin (ϑ * (k + 1)) → L) × L) × (historySlot L k).bundle.Data) :
    BadEventTree oracleRoles (queryProtocolSpec (ϑ * (k + 1) + R) γ) :=
  closingBadEventsWith β (eqTilde r) R γ x

/-- **The bound on the query challenge for a general multiplier evaluator `evalA`**. -/
theorem prob_closingBadEventWith_le (hbasis : ∀ j : Fin d, β j = β' j)
    (evalA : (Fin (ϑ * (k + 1)) → L) → L) (γ : ℕ)
    (x : (L × (Fin (ϑ * (k + 1)) → L) × L) × (Fin (k + 1) → L → L))
    (hx : (x, ()) ∉ finalKnowledgeRelWith 𝔽q β' hrate evalA) :
    Pr{let v ← $ᵗ (Fin γ → Fin (ϑ * (k + 1) + R) → Fin 2)}[ClosingBadEventWith β evalA R γ x v] ≤
      closingError R γ := by
  classical
  obtain ⟨⟨s, r', c⟩, w⟩ := x
  by_cases hs : s = evalA r' * c
  · have hnbad : ¬ HasFoldingBadEvent 𝔽q β' hrate k ϑ r' w := fun h => hx (.inl h)
    have hone := prob_all_queryChecks_le 𝔽q hbasis hrate w r' s c
      (fun h => hx (.inr ⟨hs, (finalSumcheckOracleConsistent_iff 𝔽q β' hrate w _ (fun _ _ => rfl)
        (legacyFinalStatement r' s c) r' rfl).mp h⟩))
      (fun h => hnbad ((hasIncrementalBadEvent_legacyOracles_iff 𝔽q β' hrate w r').mp
        ((blockBadEventExists_iff_incrementalBadEventExists_last 𝔽q β' _ _).mp h)))
    let A := Finset.univ.filter fun v : Fin (ϑ * (k + 1) + R) → Fin 2 =>
      (queryChecks β w r' c v).all VerifierCheck.holds = true
    rw [prEvent_congr _ _ (fun vs => ∀ m, vs m ∈ A) fun vs => by
      simp only [ClosingBadEventWith, hs, true_and, A, Finset.mem_filter, Finset.mem_univ]]
    rw [Probability.prob_uniform_pi_mem_finset_eq, closingError,
      ← coe_queryRbrKnowledgeErrorSingleRepetition]
    refine pow_le_pow_left ?_ γ
    rw [← SampleableType.prEvent_uniformSample]
    exact hone
  · rw [prEvent_congr _ _ (fun _ => False) fun _ => by
        simp only [ClosingBadEventWith, hs, false_and],
      prEvent_const_of_not _ not_false]
    exact zero_le

/-- **The bound on the query challenge** (D18, section 7.4, item 4).
If `(x, ()) ∉ finalKnowledgeRel r`, the bad event of the query challenge has probability at most
`(1/2 + 1/(2 · 2^R))^γ`. If the claim check fails, the event is empty. Otherwise no block has a
folding bad event, and the words are not consistent with `c`. Through
`hasIncrementalBadEvent_legacyOracles_iff` and `finalSumcheckOracleConsistent_iff`, these are the
two hypotheses of `prob_all_queryChecks_le`, which bounds one point by `1/2 + 1/(2 · 2^R)`. The
`γ` points are independent (`Probability.prob_uniform_pi_mem_finset_eq`). -/
theorem prob_closingBadEvent_le (hbasis : ∀ j : Fin d, β j = β' j) (r : Fin (ϑ * (k + 1)) → L)
    (γ : ℕ) (x : (L × (Fin (ϑ * (k + 1)) → L) × L) × (Fin (k + 1) → L → L))
    (hx : (x, ()) ∉ finalKnowledgeRel 𝔽q β' hrate r) :
    Pr{let v ← $ᵗ (Fin γ → Fin (ϑ * (k + 1) + R) → Fin 2)}[ClosingBadEvent β r R γ x v] ≤
      closingError R γ :=
  prob_closingBadEventWith_le 𝔽q β' hrate β hbasis (eqTilde r) γ x hx

/-- **Round-by-round soundness of `closingStepsWith`** for a general multiplier evaluator
`evalA`. -/
theorem closingStepsWith_rbrSoundness (hbasis : ∀ j : Fin d, β j = β' j)
    (evalA : (Fin (ϑ * (k + 1)) → L) → L) (γ : ℕ) :
    (oracleVerifier (closingStepsWith β (k := k) evalA R γ)).rbrSoundness
      (finalKnowledgeLanguageWith 𝔽q β' hrate evalA) Set.univ
      (fun _ => closingError R γ) := by
  refine oracleVerifier_rbrSoundnessUsing_of_badEvents _ _ _ _ _ (closingBadEventsWith β evalA R γ)
    (fun x hx => ⟨prob_closingBadEventWith_le 𝔽q β' hrate β hbasis evalA γ x hx,
      fun _ _ => trivial⟩)
    fun x _ tr hchecks _ => ?_
  obtain ⟨⟨s, r', c⟩, w⟩ := x
  obtain ⟨v, ⟨⟩⟩ := tr
  rw [eval_closingStepsWith] at hchecks
  refine Or.inl ⟨of_decide_eq_true (hchecks _ List.mem_cons_self), fun m => ?_⟩
  rw [List.all_eq_true]
  exact fun chk hchk => hchecks _ (List.mem_cons_of_mem _
    (List.mem_flatMap.mpr ⟨m, List.mem_finRange m, hchk⟩))

/-- **Round-by-round knowledge soundness of `closingStepsWith`** for a general multiplier evaluator
`evalA`. -/
theorem closingStepsWith_rbrKnowledgeSoundness (hbasis : ∀ j : Fin d, β j = β' j)
    (evalA : (Fin (ϑ * (k + 1)) → L) → L) (γ : ℕ) :
    (oracleVerifier (closingStepsWith β (k := k) evalA R γ)).rbrKnowledgeSoundness
      (finalKnowledgeRelWith 𝔽q β' hrate evalA) Set.univ.unitRelation
      (fun _ => closingError R γ) :=
  Choreo.rbrKnowledgeSoundnessUsing_of_rbrSoundnessUsing
    (closingStepsWith_rbrSoundness 𝔽q β' hrate β hbasis evalA γ)

/-- **Round-by-round soundness of the closing steps**, from `finalKnowledgeLanguage r` to
`Set.univ`, with the uniform sampler and error `(1/2 + 1/(2 · 2^R))^γ` at the query challenge.
An accepted run passes the claim check and every query check (`eval_closingSteps`).
For inputs outside the language, `prob_closingBadEvent_le` bounds the probability of this
event (`ClosingBadEvent`). -/
theorem closingSteps_rbrSoundness (hbasis : ∀ j : Fin d, β j = β' j) (r : Fin (ϑ * (k + 1)) → L)
    (γ : ℕ) :
    (oracleVerifier (closingSteps β (k := k) r R γ)).rbrSoundness
      (finalKnowledgeLanguage 𝔽q β' hrate r) Set.univ
      (fun _ => closingError R γ) :=
  closingStepsWith_rbrSoundness 𝔽q β' hrate β hbasis (eqTilde r) γ

/-- **Round-by-round knowledge soundness of the closing steps** (D18, section 7.4, item 4). The
closing steps are round-by-round knowledge sound from `finalKnowledgeRel r`, whose witness is
`Unit`, to the output relation that holds everywhere, with the uniform sampler and the error
`(1/2 + 1/(2 · 2^R))^γ` at the query challenge. With the witness `Unit`, this is
`closingSteps_rbrSoundness` through `Choreo.rbrKnowledgeSoundnessUsing_of_rbrSoundnessUsing`. -/
theorem closingSteps_rbrKnowledgeSoundness (hbasis : ∀ j : Fin d, β j = β' j)
    (r : Fin (ϑ * (k + 1)) → L) (γ : ℕ) :
    (oracleVerifier (closingSteps β (k := k) r R γ)).rbrKnowledgeSoundness
      (finalKnowledgeRel 𝔽q β' hrate r) Set.univ.unitRelation
      (fun _ => closingError R γ) :=
  closingStepsWith_rbrKnowledgeSoundness 𝔽q β' hrate β hbasis (eqTilde r) γ

end Closing

end Binius.BinaryBasefold
