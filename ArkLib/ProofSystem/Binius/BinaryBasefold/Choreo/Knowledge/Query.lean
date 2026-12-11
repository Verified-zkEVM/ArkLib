/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import ArkLib.Data.Probability.Instances
public import ArkLib.Interactive.Choreo.Knowledge
public import ArkLib.Interactive.Security.Implications.BadEvents
public import ArkLib.ProofSystem.Binius.BinaryBasefold.Choreo.BridgeQuery
public import ArkLib.ProofSystem.Binius.BinaryBasefold.Choreo.Knowledge.FinalValue

/-!
# Round-by-round knowledge soundness of the closing steps of Binary Basefold

This file proves round-by-round knowledge soundness of the closing steps of Binary Basefold
([DP24], Construction 4.12, and Proposition 4.24 for the bound). After the last block, the verifier
checks the final claim `s' = eq̃(r, r') · c`, sends `γ` points of `B_{ℓ+R}` and runs the query
phase on the committed words (`closingSteps`). The relation before the closing steps is
`finalKnowledgeRel r`, whose witness is `Unit`. Numbered references are to the May 2026 revision of
[DP24] (ePrint 2024/504). The plan is in `docs/design/interaction-rebuild/D18-binary-basefold.md`,
section 7.4, item 4.

Round-by-round soundness suffices because the witness is `Unit` on both sides
(`Choreo.rbrKnowledgeSoundness_of_rbrSoundness`). It comes from one bad event at the query
challenge (`ClosingBadEvent`): the claim check passes and every query check passes at every point.
Outside `finalKnowledgeRel r`, either the claim check fails, and the event is empty, or no block has
a folding bad event and the words are not consistent with `c`. In the second case the bridge's
`prob_all_queryChecks_le` bounds one point by `1/2 + 1/(2 · 2^R)`, and the `γ` points are
independent.

`prob_all_queryChecks_le` states its hypotheses on the legacy oracles `legacyOracles w` and the
legacy statement `legacyFinalStatement r' s c`. `finalSumcheckOracleConsistent_iff` translates the
consistency hypothesis. `hasIncrementalBadEvent_legacyOracles_iff`, with the legacy
`blockBadEventExists_iff_incrementalBadEventExists_last`, translates the bad events block by block.

## Main definitions

* `closingSteps β r R γ`: the claim check, the query challenge and the query phase, the tail of
  `basefold` after `finalBlock`.
* `closingError R γ`: the error `(1/2 + 1/(2 · 2^R))^γ` at the query challenge.
* `ClosingBadEvent`, `closingBadEvents`: the bad event at the query challenge and its tree.

## Main statements

* `hasIncrementalBadEvent_legacyOracles_iff`: the legacy incremental bad event of `legacyOracles w`
  at the final frontier is `HasFoldingBadEvent k ϑ`.
* `basefold_eq_repeatUp_closingSteps`: `basefold_eq_repeatUp` with the closing steps named.
* `prob_closingBadEvent_le`: outside `finalKnowledgeRel r`, the bad event has probability at most
  `(1/2 + 1/(2 · 2^R))^γ`.
* `closingSteps_rbrSoundness`, `closingSteps_rbrKnowledgeSoundness`: the closing steps are
  round-by-round sound and round-by-round knowledge sound from `finalKnowledgeRel r`, with the
  error `(1/2 + 1/(2 · 2^R))^γ`.

## Implementation notes

* **The output relation.** `basefold` outputs `()` with no oracles. The output relation holds
  everywhere, and the output language is `Set.univ`, as in FRI's `queryRound_rbrSoundness`. The
  relation has the form `fun _ _ => relOut` with `relOut := fun _ _ => True` that the composition
  lemmas take.
* **`closingSteps` repeats the tail of `basefold`.** `basefold_eq_repeatUp` states the tail inline.
  `closingSteps` names it, and `basefold_eq_repeatUp_closingSteps` holds by `rfl`.
* **The legacy index.** The legacy statements place block `j` at `j · ϑ`, and the relations at
  `ϑ · j`. `incrementalFoldingBadEvent_congr_of_val` transports the legacy incremental bad event
  along equal index values.

## References

* [Diamond, B. E. and Posen, J., *Polylogarithmic Proofs for Multilinears over Binary Towers*][DP24]
-/

@[expose] public section

namespace Binius.BinaryBasefold.Choreo

open Interactive Interactive.Choreo AdditiveNTT OracleComp
open Sumcheck.Relative (Input)
open Fri.Choreo (historySlot)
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

/-- **`IncrementalFoldingBadEvent` reads only the values of its indices.** For two blocks whose
start, middle and end have the same values, with the same number of challenges, with words that
agree pointwise and challenges that agree entrywise, the legacy incremental bad events are the same
proposition. -/
theorem incrementalFoldingBadEvent_congr_of_val {i i' mid mid' dest dest' : Fin d} {m m' : ℕ}
    (hi : (i : ℕ) = i') (hmid : (mid : ℕ) = mid') (hdest : (dest : ℕ) = dest') (hm : m = m')
    (hk : m ≤ ϑ) (hk' : m' ≤ ϑ) (hmi : (mid : ℕ) = i + m) (hmi' : (mid' : ℕ) = i' + m')
    (hdi : (dest : ℕ) = i + ϑ) (hdi' : (dest' : ℕ) = i' + ϑ) (hle : (dest : ℕ) ≤ ϑ * (k + 1))
    (hle' : (dest' : ℕ) ≤ ϑ * (k + 1)) (f : L → L)
    (fi : sDomain 𝔽q β' hrate i → L) (fi' : sDomain 𝔽q β' hrate i' → L)
    (hf : ∀ y, fi y = f y) (hf' : ∀ y, fi' y = f y) (ch : Fin m → L) (ch' : Fin m' → L)
    (hch : ∀ (a : ℕ) (ha : a < m) (ha' : a < m'), ch ⟨a, ha⟩ = ch' ⟨a, ha'⟩) :
    IncrementalFoldingBadEvent 𝔽q β' (h_ℓ_add_R_rate := hrate) (block_start_idx := i)
        (midIdx := mid) (destIdx := dest) m hk hmi hdi hle fi ch ↔
      IncrementalFoldingBadEvent 𝔽q β' (h_ℓ_add_R_rate := hrate) (block_start_idx := i')
        (midIdx := mid') (destIdx := dest') m' hk' hmi' hdi' hle' fi' ch' := by
  obtain rfl : i = i' := Fin.ext hi
  obtain rfl : mid = mid' := Fin.ext hmid
  obtain rfl : dest = dest' := Fin.ext hdest
  subst hm
  obtain rfl : fi = fi' := funext fun y => (hf y).trans (hf' y).symm
  obtain rfl : ch = ch' := funext fun a => hch a a.isLt a.isLt
  rfl

variable [NeZero ϑ]

/-- **The legacy bad event of oracle `j` is the bad event of block `j`.** At the final frontier,
the legacy `IncrementalBadEventAtBlock` of the oracle `j` of `legacyOracles w`, on the challenges
of `legacyFinalStatement r' s c`, is `BlockBadEvent` of block `b = j` with its `ϑ` challenges. -/
theorem incrementalBadEventAtBlock_legacyOracles_iff (w : Fin (k + 1) → L → L)
    (r' : Fin (ϑ * (k + 1)) → L) (s c : L)
    (j : Fin (toOutCodewordsCount (ϑ * (k + 1)) ϑ (Fin.last (ϑ * (k + 1))))) (b : Fin (k + 1))
    (hjb : (j : ℕ) = b) :
    IncrementalBadEventAtBlock 𝔽q β' (h_ℓ_add_R_rate := hrate) (Fin.last (ϑ * (k + 1)))
        (OracleFrontierIndex.mkFromStmtIdx (Fin.last (ϑ * (k + 1)))) (legacyOracles 𝔽q hrate w)
        (legacyFinalStatement r' s c).challenges j ↔
      BlockBadEvent 𝔽q β' hrate b (w b) (challengeSlice r' (ϑ * b) ϑ (blockEnd_le b.is_le)) := by
  have hb : (b : ℕ) * ϑ + ϑ ≤ ϑ * (k + 1) := by
    rw [Nat.mul_comm]
    exact blockEnd_le b.is_le
  have hmin : min ϑ (ϑ * (k + 1) - (j : ℕ) * ϑ) = ϑ := by
    rw [hjb]
    omega
  unfold IncrementalBadEventAtBlock BlockBadEvent
  simp only
  constructor
  · intro h
    refine ⟨b.is_le, le_rfl, (incrementalFoldingBadEvent_congr_of_val 𝔽q β' hrate ?_ ?_ ?_ hmin
      _ _ _ _ _ _ _ _ (w b) _ _ (fun y => ?_) (fun _ => rfl) _ _ fun a _ _ => ?_).mp h⟩
    · change (j : ℕ) * ϑ = ϑ * b
      rw [hjb, Nat.mul_comm]
    · change (j : ℕ) * ϑ + min ϑ (ϑ * (k + 1) - (j : ℕ) * ϑ) = ϑ * b + ϑ
      rw [hmin, hjb, Nat.mul_comm]
    · change (j : ℕ) * ϑ + ϑ = ϑ * b + ϑ
      rw [hjb, Nat.mul_comm]
    · exact congrArg (fun i => w i (y : L)) (Fin.ext hjb)
    · exact congrArg r' (Fin.ext (show (j : ℕ) * ϑ + a = ϑ * b + a by rw [hjb, Nat.mul_comm]))
  · rintro ⟨_, _, h⟩
    refine (incrementalFoldingBadEvent_congr_of_val 𝔽q β' hrate ?_ ?_ ?_ hmin
      _ _ _ _ _ _ _ _ (w b) _ _ (fun y => ?_) (fun _ => rfl) _ _ fun a _ _ => ?_).mpr h
    · change (j : ℕ) * ϑ = ϑ * b
      rw [hjb, Nat.mul_comm]
    · change (j : ℕ) * ϑ + min ϑ (ϑ * (k + 1) - (j : ℕ) * ϑ) = ϑ * b + ϑ
      rw [hmin, hjb, Nat.mul_comm]
    · change (j : ℕ) * ϑ + ϑ = ϑ * b + ϑ
      rw [hjb, Nat.mul_comm]
    · exact congrArg (fun i => w i (y : L)) (Fin.ext hjb)
    · exact congrArg r' (Fin.ext (show (j : ℕ) * ϑ + a = ϑ * b + a by rw [hjb, Nat.mul_comm]))

/-- **The legacy bad event at the final frontier is `HasFoldingBadEvent`.** Some oracle of
`legacyOracles w` has a legacy incremental bad event on the challenges of
`legacyFinalStatement r' s c` iff some block of `w` has a folding bad event after all `ϑ · (k + 1)`
challenges `r'`. -/
theorem hasIncrementalBadEvent_legacyOracles_iff (w : Fin (k + 1) → L → L)
    (r' : Fin (ϑ * (k + 1)) → L) (s c : L) :
    HasIncrementalBadEvent 𝔽q β' (h_ℓ_add_R_rate := hrate) (Fin.last (ϑ * (k + 1)))
        (OracleFrontierIndex.mkFromStmtIdx (Fin.last (ϑ * (k + 1)))) (legacyOracles 𝔽q hrate w)
        (legacyFinalStatement r' s c).challenges ↔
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
      (incrementalBadEventAtBlock_legacyOracles_iff 𝔽q β' hrate w r' s c j _ rfl).mp hj⟩
  · rintro ⟨b, hb⟩
    exact ⟨⟨b, by omega⟩,
      (incrementalBadEventAtBlock_legacyOracles_iff 𝔽q β' hrate w r' s c _ b rfl).mpr hb⟩

/-! ### The closing steps -/

section Closing

variable (β : ℕ → L)

omit [Fintype L] [NeZero ϑ] in
/-- **The closing steps of Binary Basefold** ([DP24], Construction 4.12, the final claim check and
the query phase of step 4). After the last block, the input is the final claim `s'`, all
`ϑ · (k + 1)` challenges `r'` and the final value `c`, with the `k + 1` committed words `w`. The
verifier checks `s' = eq̃(r, r') · c`, sends `γ` points of `B_{ϑ(k+1)+R}` and runs the query phase
on the words. It is the tail of `basefold` after `finalBlock`
(`basefold_eq_repeatUp_closingSteps`). -/
def closingSteps (r : Fin (ϑ * (k + 1)) → L) (R γ : ℕ) :
    OracleScript (L × (Fin (ϑ * (k + 1)) → L) × L) (historySlot L k).bundle Unit
      OracleBundle.empty (queryProtocol (ϑ * (k + 1) + R) γ) (Input L 1 (ϑ * (k + 1)))
      (Input L 1 (ϑ * (k + 1))) :=
  protocol
    input (s', r', c), oracles w
    verifier checks "claim" : s' = eqTilde r r' * c
    verifier sends challenge v : Fin γ → Fin (ϑ * (k + 1) + R) → Fin 2
    verifier runs _ := queryPhase β w r' c v
    output ()

omit [Fintype L] [NeZero ϑ] in
/-- **The expansion of Binary Basefold with `closingSteps`**: `Choreo.repeatUp` of the blocks with
their commitments, in front of the last block followed by the closing steps. -/
theorem basefold_eq_repeatUp_closingSteps (R γ : ℕ) :
    basefold β (ϑ := ϑ) (k := k) R γ = fun (s, r) =>
      Choreo.repeatUp (m := .oracle) (T := fun b => L × (Fin (ϑ * b) → L))
        (B := fun b => (historySlot L b).bundle) (W := fun _ => Input L 1 (ϑ * (k + 1)))
        (p := fun _ => blockProtocol L ϑ) k (fun b y => commitBlock β r b y)
        (fun y => (finalBlock β r y).bind (closingSteps β (k := k) r R γ)) (s, ![]) :=
  rfl

omit [Fintype L] [NeZero ϑ] in
/-- **The checks of the closing steps**: on the query points `v`, the check `s' = eq̃(r, r') · c`,
then `queryChecks` for each point on the words `w`. -/
theorem eval_closingSteps (r : Fin (ϑ * (k + 1)) → L) (R γ : ℕ) (s' : L)
    (r' : Fin (ϑ * (k + 1)) → L) (c : L) (w : (historySlot L k).bundle.Data)
    (v : Fin γ → Fin (ϑ * (k + 1) + R) → Fin 2) :
    ((closingSteps β (k := k) r R γ (s', r', c)).eval w ⟨v, ⟨⟩⟩).1 =
      ⟨"claim", decide (s' = eqTilde r r' * c)⟩ ::
        (List.finRange γ).flatMap fun m => queryChecks β (fun j => w j) r' c (v m) :=
  eval_basefold_closing β R γ r s' r' c w v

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

/-- **The bad event of the query challenge**: the claim check passes, and every check of the
query phase passes at every point `v m`. -/
def ClosingBadEvent (r : Fin (ϑ * (k + 1)) → L) (R γ : ℕ)
    (x : (L × (Fin (ϑ * (k + 1)) → L) × L) × (historySlot L k).bundle.Data)
    (v : Fin γ → Fin (ϑ * (k + 1) + R) → Fin 2) : Prop :=
  x.1.1 = eqTilde r x.1.2.1 * x.1.2.2 ∧
    ∀ m, (queryChecks β (fun j => x.2 j) x.1.2.1 x.1.2.2 (v m)).all VerifierCheck.holds = true

/-- **The bad-event tree of the closing steps**: one event, `ClosingBadEvent`, at the query
challenge. -/
def closingBadEvents (r : Fin (ϑ * (k + 1)) → L) (R γ : ℕ)
    (x : (L × (Fin (ϑ * (k + 1)) → L) × L) × (historySlot L k).bundle.Data) :
    BadEventTree oracleRoles (queryProtocol (ϑ * (k + 1) + R) γ) :=
  .oracleChallenge (ClosingBadEvent β r R γ x) fun _ => .done

/-- **The bound on the query challenge** ([DP24], Proposition 4.24; D18, section 7.4, item 4).
Outside `finalKnowledgeRel r`, the bad event of the query challenge has probability at most
`(1/2 + 1/(2 · 2^R))^γ`. If the claim check fails, the event is empty. Otherwise no block has a
folding bad event, and the words are not consistent with `c`. Through
`hasIncrementalBadEvent_legacyOracles_iff` and `finalSumcheckOracleConsistent_iff`, these are the
two hypotheses of `prob_all_queryChecks_le`, which bounds one point by `1/2 + 1/(2 · 2^R)`. The
`γ` points are independent (`Probability.prob_uniform_pi_mem_finset_eq`). -/
theorem prob_closingBadEvent_le (hbasis : ∀ j : Fin d, β j = β' j) (r : Fin (ϑ * (k + 1)) → L)
    (γ : ℕ) (x : (L × (Fin (ϑ * (k + 1)) → L) × L) × (Fin (k + 1) → L → L))
    (hx : ¬ finalKnowledgeRel 𝔽q β' hrate r x ()) :
    Pr{let v ← $ᵗ (Fin γ → Fin (ϑ * (k + 1) + R) → Fin 2)}[ClosingBadEvent β r R γ x v] ≤
      closingError R γ := by
  classical
  obtain ⟨⟨s, r', c⟩, w⟩ := x
  by_cases hs : s = eqTilde r r' * c
  · have hnbad : ¬ HasFoldingBadEvent 𝔽q β' hrate k ϑ r' w := fun h => hx (.inl h)
    have hone := prob_all_queryChecks_le 𝔽q hbasis hrate w r' s c
      (fun h => hx (.inr ⟨hs, (finalSumcheckOracleConsistent_iff 𝔽q β' hrate w _ (fun _ _ => rfl)
        (legacyFinalStatement r' s c) r' rfl).mp h⟩))
      (fun h => hnbad ((hasIncrementalBadEvent_legacyOracles_iff 𝔽q β' hrate w r' s c).mp
        ((blockBadEventExists_iff_incrementalBadEventExists_last 𝔽q β' _ _).mp h)))
    let A := Finset.univ.filter fun v : Fin (ϑ * (k + 1) + R) → Fin 2 =>
      (queryChecks β w r' c v).all VerifierCheck.holds = true
    rw [prEvent_congr _ _ (fun vs => ∀ m, vs m ∈ A) fun vs => by
      simp only [ClosingBadEvent, hs, true_and, A, Finset.mem_filter, Finset.mem_univ]]
    rw [Probability.prob_uniform_pi_mem_finset_eq, closingError,
      ← coe_queryRbrKnowledgeErrorSingleRepetition]
    refine pow_le_pow_left' ?_ γ
    rw [← SampleableType.prEvent_uniformSample]
    exact hone
  · rw [prEvent_congr _ _ (fun _ => False) fun _ => by simp only [ClosingBadEvent, hs, false_and],
      prEvent_const_of_not _ not_false]
    exact zero_le

/-- **Round-by-round soundness of the closing steps**, from the statements and words that satisfy
`finalKnowledgeRel r` to every output, with the uniform sampler and the error
`(1/2 + 1/(2 · 2^R))^γ` at the query challenge. An accepted run passes the claim check and every
check of the query phase (`eval_closingSteps`), which is the bad event `ClosingBadEvent`, and
`prob_closingBadEvent_le` bounds it. -/
theorem closingSteps_rbrSoundness (hbasis : ∀ j : Fin d, β j = β' j) (r : Fin (ϑ * (k + 1)) → L)
    (γ : ℕ) :
    (oracleVerifier (closingSteps β (k := k) r R γ)).rbrSoundness
      {x | finalKnowledgeRel 𝔽q β' hrate r x ()} Set.univ ⟨uniformDraw _⟩
      (fun _ => closingError R γ) := by
  refine oracleVerifier_rbrSoundness_of_badEvents _ _ _ _ _ (closingBadEvents β r R γ)
    (fun x hx => ⟨prob_closingBadEvent_le 𝔽q β' hrate β hbasis r γ x hx, fun _ _ => trivial⟩)
    fun x _ tr hchecks _ => ?_
  obtain ⟨⟨s, r', c⟩, w⟩ := x
  obtain ⟨v, ⟨⟩⟩ := tr
  rw [eval_closingSteps] at hchecks
  refine Or.inl ⟨of_decide_eq_true (hchecks _ List.mem_cons_self), fun m => ?_⟩
  rw [List.all_eq_true]
  exact fun chk hchk => hchecks _ (List.mem_cons_of_mem _
    (List.mem_flatMap.mpr ⟨m, List.mem_finRange m, hchk⟩))

/-- **Round-by-round knowledge soundness of the closing steps** ([DP24], Proposition 4.24; D18,
section 7.4, item 4). The closing steps are round-by-round knowledge sound from
`finalKnowledgeRel r`, whose witness is `Unit`, to the output relation that holds everywhere,
with the uniform sampler and the error `(1/2 + 1/(2 · 2^R))^γ` at the query challenge. With the
witness `Unit`, this is `closingSteps_rbrSoundness` through
`Choreo.rbrKnowledgeSoundness_of_rbrSoundness`. -/
theorem closingSteps_rbrKnowledgeSoundness (hbasis : ∀ j : Fin d, β j = β' j)
    (r : Fin (ϑ * (k + 1)) → L) (γ : ℕ) :
    (oracleVerifier (closingSteps β (k := k) r R γ)).rbrKnowledgeSoundnessOfNodes
      (finalKnowledgeRel 𝔽q β' hrate r) (fun _ _ _ (_ : Unit) => True) ⟨uniformDraw _⟩
      (fun _ => closingError R γ) :=
  rbrKnowledgeSoundness_of_rbrSoundness (closingSteps_rbrSoundness 𝔽q β' hrate β hbasis r γ)

end Closing

end Binius.BinaryBasefold.Choreo
