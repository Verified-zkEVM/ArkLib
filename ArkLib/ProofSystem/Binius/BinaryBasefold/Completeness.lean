/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen, Quang Dao, Alexander Hicks
-/
module

public import ArkLib.Interactive.Choreo.Completeness
public import ArkLib.ProofSystem.Binius.BinaryBasefold.Domain
public import ArkLib.ProofSystem.Binius.BinaryBasefold.Protocol

/-!
# Completeness of Binary Basefold

This file proves that Binary Basefold (`Binius.BinaryBasefold.basefold`) is perfectly
complete. Suppose the claim `s = t(r)` is true and the input word is the commitment `encode β t`.
Suppose also that `L` has characteristic `2` and `Wⱼ(βⱼ) ≠ 0` for every level `j < ℓ`. Then every
honest run of the block accepts, for every choice of the challenges and the query points. The proof
uses no legacy code.

Each stage is proved perfectly complete on its own (`Choreo.PerfectlyComplete`), a statement
about the support of the honest run:

* A Sum-check round keeps the honest claim `sᵢ` (`honestClaim`) and the honest history of words.
* The commitment at the end of a block appends the honest word to the history.
* The last block ends with the claim `eq̃(r, r') · c` and the honest final value `c`.
* The closing steps pass the check `s_ℓ = eq̃(r, r') · c` and every check of the query phase.
  Folding an honest word on a fiber gives the next honest word at the point of the fiber
  (`blockFold_honestHistory`, [DP24], Lemma 4.14).

`Choreo.PerfectlyComplete.repeatUp` composes the rounds into blocks and the blocks into the
protocol, and `Choreo.PerfectlyComplete.bind` composes the last block with the closing steps.
`Choreo.PerfectlyComplete.completeness` turns the result into completeness with error `0` of the
oracle reduction of `basefold`.

## Main definitions

* `padChallenges`: the challenges padded with zeros. Every prefix of the challenges is its
  restriction.
* `honestHistory`: the honest words `f⁽⁰⁾, f⁽ϑ⁾, …, f⁽ϑᵇ⁾` after the challenges so far.
* `claimRel`: the relation of the Sum-check rounds. The claim is the honest claim, and the words
  are the honest history.
* `finalRel`: the relation after the last block. The claim is `eq̃(r, r') · c`, and `c` is the
  value of `t` folded by all the challenges.
* `inputRel`: the input relation. The claim is `s = t(r)`, and the input word is `encode β t`.

## Main results

* `sumcheckRound_perfectlyComplete`: a Sum-check round takes `claimRel` after `i` challenges to
  `claimRel` after `i + 1`.
* `commitBlock_perfectlyComplete`, `finalBlock_perfectlyComplete`: the blocks.
* `blockFold_honestHistory`, `all_queryChecks_honestHistory`: honest words pass every query check.
* `closing_perfectlyComplete`: the closing steps, from `finalRel`.
* `basefold_perfectlyComplete`: every honest run of `basefold` from `inputRel` accepts.
* `basefold_completeness`: the oracle reduction of `basefold` is complete with error `0` from
  `inputRel`, for every challenge oracle.

## Implementation notes

The relations index the honest words by prefixes of the challenges. A prefix of length `ϑ · j`
of `r' : Fin m → L` is the restriction of `padChallenges r'`, which needs no proof that
`ϑ · j ≤ m`. A new challenge leaves the shorter prefixes unchanged (`honestHistory_snoc`).

The output relation of `basefold` is `Set.univ`: the output statement is `()`, and the output
oracle bundle is empty. Completeness is the claim that the verifier accepts.

## References

* [Diamond, B. E. and Posen, J., *Polylogarithmic Proofs for Multilinears over Binary Towers*][DP24]
-/

@[expose] public section

namespace Binius.BinaryBasefold

open Interactive Interactive.Choreo OracleComp
open Sumcheck (Input)
open Sumcheck.Impl.Representation (Message evaluate)
open Fri (historySlot appendWord readWord)
open scoped Interactive.Choreo.ProtocolNotation

variable {L : Type} [Field L] [DecidableEq L]

/-! ### The honest words -/

/-- **The challenges padded with zeros**: `r'ⱼ` for `j < m`, and `0` after. The prefixes of the
challenges are its restrictions. -/
def padChallenges {m : ℕ} (r' : Fin m → L) (j : ℕ) : L :=
  if h : j < m then r' ⟨j, h⟩ else 0

omit [DecidableEq L] in
/-- Restricting the padded challenges to `Fin m` gives the challenges back. -/
theorem padChallenges_fin {m : ℕ} (r' : Fin m → L) :
    (fun j : Fin m => padChallenges r' j) = r' := by
  funext j
  simp only [padChallenges, j.isLt, ↓reduceDIte]

omit [DecidableEq L] in
/-- Appending a challenge leaves the padded challenges before it unchanged. -/
theorem padChallenges_snoc {m : ℕ} (r' : Fin m → L) (x : L) {j : ℕ} (hj : j < m) :
    padChallenges (Fin.snoc r' x : Fin (m + 1) → L) j = padChallenges r' j := by
  have hj' : j < m + 1 := by omega
  simp only [padChallenges, hj, hj', ↓reduceDIte]
  exact Fin.snoc_castSucc (α := fun _ => L) (p := r') (i := ⟨j, hj⟩) x

variable (β : ℕ → L) (ϑ : ℕ)

/-- **The honest history of `b + 1` words** after the challenges `r'`: word `j` is the honest word
`f⁽ϑʲ⁾` folded by the first `ϑ · j` challenges (`honestWord`). -/
def honestHistory {ℓ m : ℕ} (t : Input L 1 ℓ) (r' : Fin m → L) (b : ℕ) : Fin (b + 1) → L → L :=
  fun j => honestWord β t (fun i : Fin (ϑ * j) => padChallenges r' i)

omit [DecidableEq L] in
/-- A challenge after the last committed block leaves the honest history unchanged. -/
theorem honestHistory_snoc {ℓ m : ℕ} (t : Input L 1 ℓ) (r' : Fin m → L) (x : L) {b : ℕ}
    (hb : ϑ * b ≤ m) :
    honestHistory β ϑ t (Fin.snoc r' x : Fin (m + 1) → L) b = honestHistory β ϑ t r' b := by
  funext j
  simp only [honestHistory]
  congr 2
  funext i
  have := Nat.mul_le_mul_left ϑ (Nat.le_of_lt_succ j.isLt)
  exact padChallenges_snoc r' x (by omega)

omit [DecidableEq L] in
/-- Committing the honest word after block `b` extends the honest history by one word. -/
theorem snoc_honestHistory {ℓ : ℕ} (t : Input L 1 ℓ) {b : ℕ} (r' : Fin (ϑ * (b + 1)) → L) :
    Fin.snoc (α := fun _ => L → L) (honestHistory β ϑ t r' b) (honestWord β t r') =
      honestHistory β ϑ t r' (b + 1) := by
  funext j
  induction j using Fin.lastCases with
  | last =>
    rw [Fin.snoc_last]
    simp only [honestHistory, Fin.val_last, padChallenges_fin]
  | cast j => rw [Fin.snoc_castSucc]; rfl

/-! ### The relations -/

/-- **The relation of the Sum-check rounds for a general multiplier table `A`** in block `b`,
after `m` challenges. The claim is `tableHonestClaim A t r'` and the words are `honestHistory`. -/
def claimRelTable {ℓ : ℕ} (A : ℕ → L) (m b : ℕ) :
    Set (((L × (Fin m → L)) × (Fin (b + 1) → L → L)) × Input L 1 ℓ) :=
  {(((s, r'), w), t) | s = tableHonestClaim A t r' ∧ w = honestHistory β ϑ t r' b}

/-- **The relation of the Sum-check rounds** in block `b`, after `m` challenges. The claim is the
honest claim `sₘ` (`honestClaim`), and the `b + 1` words are the honest history
(`honestHistory`). -/
def claimRel {ℓ : ℕ} (r : Fin ℓ → L) (m b : ℕ) :
    Set (((L × (Fin m → L)) × (Fin (b + 1) → L → L)) × Input L 1 ℓ) :=
  claimRelTable β ϑ (eqTable r) m b

variable {β ϑ}

/-- **Perfect completeness of a Sum-check round for a general multiplier table `A`**. -/
theorem sumcheckRoundTable_perfectlyComplete {ℓ : ℕ} (A : ℕ → L) {i b : ℕ} (hi : i < ℓ)
    (hb : ϑ * b ≤ i) :
    PerfectlyComplete (sumcheckRoundTable (ℓ := ℓ) A i (B := (historySlot L b).bundle))
      (claimRelTable β ϑ A i b) (claimRelTable β ϑ A (i + 1) b) := by
  rintro ⟨⟨s, r'⟩, w⟩ t ⟨hs, hw⟩ obs hobs
  simp only [Choreo.jointRun, sumcheckRoundTable, withInputOracles] at hobs
  rw [Choreo.jointRunAux_send, Choreo.liftUnif_pure, pure_bind] at hobs
  dsimp only at hobs
  rw [Choreo.jointRunAux_check, Choreo.jointRunAux_challenge] at hobs
  simp only [Choreo.jointRunAux_finish, simulateQ_bind, simulateQ_pure, support_bind,
    support_pure, Set.mem_iUnion, Set.mem_singleton_iff, exists_prop, exists_eq_left,
    VerifierComp.eval_monadPure] at hobs
  obtain ⟨_, ⟨x, -, rfl⟩, rfl⟩ := hobs
  dsimp only [OracleMap.weaken, PrefixOf.map, OracleMap.comp, OracleMap.id, Function.comp_apply]
  simp only [evaluate_tableHonestMessage_zero_add_one A t r' hi, ← hs, decide_true, List.all_nil,
    Bool.and_true, ↓reduceIte]
  exact ⟨trivial, evaluate_tableHonestMessage A t r' x,
    by rw [hw, honestHistory_snoc β ϑ t r' x hb]⟩

/-- **Perfect completeness of a Sum-check round** `i` in block `b`, for `i < ℓ` and `ϑ · b ≤ i`.
The honest round polynomial sums to the honest claim (`evaluate_honestMessage_zero_add_one`),
and its value at the challenge is the next honest claim (`evaluate_honestMessage`). -/
theorem sumcheckRound_perfectlyComplete {ℓ : ℕ} (r : Fin ℓ → L) {i b : ℕ} (hi : i < ℓ)
    (hb : ϑ * b ≤ i) :
    PerfectlyComplete (sumcheckRound r i (B := (historySlot L b).bundle))
      (claimRel β ϑ r i b) (claimRel β ϑ r (i + 1) b) :=
  sumcheckRoundTable_perfectlyComplete (eqTable r) hi hb

variable {k : ℕ}

/-- **Perfect completeness of block `b` with its commitment for a general multiplier table `A`**. -/
theorem commitBlockTable_perfectlyComplete (A : ℕ → L) {b : ℕ} (hb : b ≤ k) :
    PerfectlyComplete (commitBlockTable β (ϑ := ϑ) (k := k) A b)
      (claimRelTable β ϑ A (ϑ * b) b) (claimRelTable β ϑ A (ϑ * (b + 1)) (b + 1)) := by
  have hle : ϑ * (b + 1) ≤ ϑ * (k + 1) := Nat.mul_le_mul_left ϑ (by omega)
  rw [commitBlockTable_eq_repeatUp]
  refine PerfectlyComplete.repeatUp (m := .oracle) (T := fun j => L × (Fin (ϑ * b + j) → L))
    (B := fun _ => (historySlot L b).bundle) (W := fun _ => Input L 1 (ϑ * (k + 1)))
    (p := fun _ => roundProtocolSpec L) ϑ (body := fun j y => sumcheckRoundTable A (ϑ * b + j) y)
    (fun j => claimRelTable β ϑ A (ϑ * b + j) b)
    (fun j => sumcheckRoundTable_perfectlyComplete A ?_ (Nat.le_add_right _ _)) ?_
  · have := j.isLt
    rw [Nat.mul_add_one] at hle
    omega
  rintro ⟨⟨s, r'⟩, w⟩ t ⟨hs, hw⟩ obs hobs
  simp only [Choreo.jointRun, commitTail, withInputOracles] at hobs
  rw [Choreo.jointRunAux_sendOracle, Choreo.liftUnif_pure, pure_bind] at hobs
  dsimp only at hobs
  simp only [Choreo.jointRunAux_finish, simulateQ_pure, support_pure, pure_bind,
    Set.mem_singleton_iff, VerifierComp.eval_monadPure] at hobs
  subst hobs
  refine ⟨rfl, hs, ?_⟩
  change Fin.snoc (α := fun _ => L → L) w (honestWord β t r') = _
  rw [hw]
  exact snoc_honestHistory β ϑ t r'

/-- **Perfect completeness of block `b` with its commitment**, for `b ≤ k`. The `ϑ` rounds keep
the honest claim (`sumcheckRound_perfectlyComplete`), and the committed word extends the honest
history (`snoc_honestHistory`). -/
theorem commitBlock_perfectlyComplete (r : Fin (ϑ * (k + 1)) → L) {b : ℕ} (hb : b ≤ k) :
    PerfectlyComplete (commitBlock β r b) (claimRel β ϑ r (ϑ * b) b)
      (claimRel β ϑ r (ϑ * (b + 1)) (b + 1)) :=
  commitBlockTable_perfectlyComplete (eqTable r) hb

variable (β ϑ) in
/-- **The relation after the last block for a general multiplier evaluator `evalA`**. -/
def finalRelWith {ℓ : ℕ} (evalA : (Fin ℓ → L) → L) (k : ℕ) :
    Set (((L × (Fin ℓ → L) × L) × (Fin (k + 1) → L → L)) × Input L 1 ℓ) :=
  {(((s', r', c), w), t) |
    s' = evalA r' * c ∧
    c = foldCoeffs ℓ r' (lagrangeCoeffs t) 0 ∧
    w = honestHistory β ϑ t r' k}

variable (β ϑ) in
/-- **The relation after the last block.** The statement is the final claim `s_ℓ`, the challenges
`r'` and the final value `c`. The claim is `eq̃(r, r') · c`, `c` is the value of `t` folded by all
the challenges, and the `k + 1` words are the honest history. -/
def finalRel {ℓ : ℕ} (r : Fin ℓ → L) (k : ℕ) :
    Set (((L × (Fin ℓ → L) × L) × (Fin (k + 1) → L → L)) × Input L 1 ℓ) :=
  finalRelWith β ϑ (eqTilde r) k

/-- **Perfect completeness of the last block for a general multiplier table `A`** and any evaluator
`evalA` agreeing with `foldCoeffs ℓ r' A 0`. -/
theorem finalBlockTable_perfectlyComplete (A : ℕ → L) (evalA : (Fin (ϑ * (k + 1)) → L) → L)
    (heval : ∀ r', foldCoeffs (ϑ * (k + 1)) r' A 0 = evalA r') :
    PerfectlyComplete (finalBlockTable β (ϑ := ϑ) (k := k) A)
      (claimRelTable β ϑ A (ϑ * k) k) (finalRelWith β ϑ evalA k) := by
  rw [finalBlockTable_eq_repeatUp_finalTail]
  refine PerfectlyComplete.repeatUp (m := .oracle) (T := fun j => L × (Fin (ϑ * k + j) → L))
    (B := fun _ => (historySlot L k).bundle) (W := fun _ => Input L 1 (ϑ * (k + 1)))
    (p := fun _ => roundProtocolSpec L) ϑ (body := fun j y => sumcheckRoundTable A (ϑ * k + j) y)
    (fun j => claimRelTable β ϑ A (ϑ * k + j) k)
    (fun j => sumcheckRoundTable_perfectlyComplete A ?_ (Nat.le_add_right _ _)) ?_
  · have := j.isLt
    rw [Nat.mul_add_one]
    omega
  rintro ⟨⟨s, r'⟩, w⟩ t ⟨hs, hw⟩ obs hobs
  simp only [Choreo.jointRun, finalTail, withInputOracles] at hobs
  rw [Choreo.jointRunAux_send, Choreo.liftUnif_pure, pure_bind] at hobs
  dsimp only at hobs
  simp only [Choreo.jointRunAux_finish, simulateQ_pure, support_pure, pure_bind,
    Set.mem_singleton_iff, VerifierComp.eval_monadPure] at hobs
  subst hobs
  refine ⟨rfl, ?_, honestWord_last β t r' 0, hw⟩
  rw [hs, honestWord_last β t r' 0, tableHonestClaim_last, heval]

/-- **Perfect completeness of the last block.** The `ϑ` rounds keep the honest claim
(`sumcheckRound_perfectlyComplete`). After all `ℓ` rounds the honest claim is `eq̃(r, r') · c`
(`honestClaim_last`) for the honest final value `c` (`honestWord_last`). -/
theorem finalBlock_perfectlyComplete (r : Fin (ϑ * (k + 1)) → L) :
    PerfectlyComplete (finalBlock β r) (claimRel β ϑ r (ϑ * k) k) (finalRel β ϑ r k) :=
  finalBlockTable_perfectlyComplete (eqTable r) (eqTilde r) (foldCoeffs_eqTable r)

/-! ### The query phase -/

variable [CharP L 2]

omit [DecidableEq L] in
/-- **The value folded from an honest word** ([DP24], Lemma 4.14): folding word `b` of the honest
history on the fiber of `v` gives the next honest word at the point of `v`. The hypotheses are
those of `iteratedFoldFiber_novelEval`: `Wⱼ(βⱼ) ≠ 0` for `j < ℓ`, and `ℓ ≤ n`. -/
theorem blockFold_honestHistory
    (hβ : ∀ j < ϑ * (k + 1), subspaceVanishing β j (β j) ≠ 0) (t : Input L 1 (ϑ * (k + 1)))
    (r' : Fin (ϑ * (k + 1)) → L) {n : ℕ} (hn : ϑ * (k + 1) ≤ n) (v : Fin n → Fin 2)
    (b : Fin (k + 1)) :
    blockFold β (honestHistory β ϑ t r' k) r' v b =
      honestWord β t (fun i : Fin (ϑ * b + ϑ) => padChallenges r' i)
        (domainPoint β (ϑ * b + ϑ) v) := by
  have hb : ϑ * b + ϑ ≤ ϑ * (k + 1) := by
    rw [← Nat.mul_add_one]
    exact Nat.mul_le_mul_left ϑ b.isLt
  have hρ : blockChallenges r' b = fun j : Fin ϑ => padChallenges r' (ϑ * b + j) := by
    funext j
    simp only [blockChallenges, padChallenges, show ϑ * (b : ℕ) + j < ϑ * (k + 1) by omega,
      ↓reduceDIte]
  simp only [blockFold, honestHistory, honestWord, hρ]
  rw [show ϑ * (k + 1) - ϑ * b = ϑ * (k + 1) - (ϑ * b + ϑ) + ϑ by omega]
  exact iteratedFoldFiber_novelEval β v (padChallenges r') (lagrangeCoeffs t) _ ϑ (ϑ * b) (by omega)
    fun j _ hj => hβ j (by omega)

/-- **Honest words pass every query check.** On the honest history and the honest final value
`c`, every check of `queryChecks` holds: the value folded from each word is the next word at the
point of `v` (`blockFold_honestHistory`, `fiberPoint_blockPos`), and the value folded from the
last word is `c` (`honestWord_last`). -/
theorem all_queryChecks_honestHistory
    (hβ : ∀ j < ϑ * (k + 1), subspaceVanishing β j (β j) ≠ 0) (t : Input L 1 (ϑ * (k + 1)))
    (r' : Fin (ϑ * (k + 1)) → L) {c : L} (hc : c = foldCoeffs (ϑ * (k + 1)) r' (lagrangeCoeffs t) 0)
    {R : ℕ} (v : Fin (ϑ * (k + 1) + R) → Fin 2) :
    (queryChecks β (honestHistory β ϑ t r' k) r' c v).all VerifierCheck.holds = true := by
  have hn : ϑ * (k + 1) ≤ ϑ * (k + 1) + R := Nat.le_add_right _ _
  simp only [queryChecks, List.all_append, List.all_map, List.all_cons, List.all_nil,
    Bool.and_true, Bool.and_eq_true, List.all_eq_true, List.mem_finRange, true_implies,
    Function.comp_apply, blockFold_honestHistory hβ t r' hn, beq_iff_eq]
  refine ⟨fun b => ?_, ?_⟩
  · have hb : ϑ * ((b : ℕ) + 1) + ϑ ≤ ϑ * (k + 1) + R := by
      rw [← Nat.mul_add_one]
      exact (Nat.mul_le_mul_left ϑ (by omega)).trans hn
    rw [fiberPoint_blockPos β hb]
    rfl
  · rw [hc]
    refine (honestWord_last β t (fun i : Fin (ϑ * (k + 1)) => padChallenges r' i) _).trans ?_
    rw [padChallenges_fin]

/-- **Perfect completeness of the closing steps for a general multiplier evaluator `evalA`**. -/
theorem closingWith_perfectlyComplete (hβ : ∀ j < ϑ * (k + 1), subspaceVanishing β j (β j) ≠ 0)
    (R γ : ℕ) (evalA : (Fin (ϑ * (k + 1)) → L) → L) :
    PerfectlyComplete (closingStepsWith β (k := k) evalA R γ)
      (finalRelWith β ϑ evalA k) Set.univ := by
  rintro ⟨⟨s', r', c⟩, w⟩ t ⟨hs, hc, hw⟩ obs hobs
  simp only [Choreo.jointRun, closingStepsWith, withInputOracles, Choreo.jointRunAux_check,
    Choreo.jointRunAux_challenge, Choreo.jointRunAux_finish, simulateQ_pure, support_bind,
    support_pure, Set.mem_iUnion, Set.mem_singleton_iff, exists_prop] at hobs
  obtain ⟨v, -, _, rfl, rfl⟩ := hobs
  refine ⟨?_, trivial⟩
  simp only [VerifierComp.eval_monadBind, eval_queryPhase, VerifierComp.eval_monadPure]
  dsimp only [PrefixOf.map, OracleMap.id, OracleMap.comp, Function.comp_apply]
  subst hw
  simp only [hs, decide_true, Bool.true_and, List.append_nil, List.all_flatMap,
    all_queryChecks_honestHistory hβ t r' hc, List.all_eq_true, implies_true, ↓reduceIte]

/-- **Perfect completeness of the closing steps** of `basefold`. On the relation after the last
block, the check `s_ℓ = eq̃(r, r') · c` passes, and so does every check of the query phase
(`eval_queryPhase`, `all_queryChecks_honestHistory`). -/
theorem closing_perfectlyComplete (hβ : ∀ j < ϑ * (k + 1), subspaceVanishing β j (β j) ≠ 0)
    (R γ : ℕ) (r : Fin (ϑ * (k + 1)) → L) :
    PerfectlyComplete
      ((protocol
        input (s', r', c), oracles w
        verifier checks "claim" : s' = eqTilde r r' * c
        verifier sends challenge v : Fin γ → Fin (ϑ * (k + 1) + R) → Fin 2
        verifier runs _ := queryPhase β w r' c v
        output () :
      OracleScript (L × (Fin (ϑ * (k + 1)) → L) × L) (historySlot L k).bundle Unit
        OracleBundle.empty (queryProtocolSpec (ϑ * (k + 1) + R) γ) (Input L 1 (ϑ * (k + 1)))
        (Input L 1 (ϑ * (k + 1)))))
      (finalRel β ϑ r k) Set.univ :=
  closingWith_perfectlyComplete hβ R γ (eqTilde r)

/-! ### Binary Basefold -/

omit [CharP L 2]

variable (β) in
/-- **The input relation of `basefoldTable`**: the claim is `tableInnerProduct ℓ A t`, and the
input word is the commitment `encode β t` of `t`. -/
def inputRelTable {ℓ : ℕ} : Set (((L × (ℕ → L)) × (Fin 1 → L → L)) × Input L 1 ℓ) :=
  {(((s, A), w), t) | s = tableInnerProduct ℓ A t ∧ w 0 = encode β t}

variable (β) in
/-- **The input relation of Binary Basefold**: the claim `s = t(r)`, and the input word is the
commitment `encode β t` of `t`. -/
def inputRel {ℓ : ℕ} : Set (((L × (Fin ℓ → L)) × (Fin 1 → L → L)) × Input L 1 ℓ) :=
  {x | x.1.1.1 = x.2.val.eval x.1.1.2 ∧ x.1.2 0 = encode β x.2}

variable [CharP L 2]

/-- **Perfect completeness of `basefoldTable`**: from a true product-sum claim
`s = tableInnerProduct ℓ A t` on the commitment `encode β t`, every honest run of `basefoldTable`
accepts. -/
theorem basefoldTable_perfectlyComplete (hβ : ∀ j < ϑ * (k + 1), subspaceVanishing β j (β j) ≠ 0)
    (R γ : ℕ) :
    PerfectlyComplete (basefoldTable β (ϑ := ϑ) (k := k) R γ) (inputRelTable β) Set.univ := by
  rintro ⟨⟨s, A⟩, w⟩ t ⟨hs, hw⟩ obs hobs
  have h := PerfectlyComplete.repeatUp (m := .oracle) (T := fun b => L × (Fin (ϑ * b) → L))
    (B := fun b => (historySlot L b).bundle) (W := fun _ => Input L 1 (ϑ * (k + 1)))
    (p := fun _ => blockProtocolSpec L ϑ) k (body := fun b y => commitBlockTable β A b y)
    (fun b => claimRelTable β ϑ A (ϑ * b) b)
    (fun b => commitBlockTable_perfectlyComplete A b.isLt.le)
    ((finalBlockTable_perfectlyComplete A (fun r' => foldCoeffs (ϑ * (k + 1)) r' A 0)
      (fun _ => rfl)).bind
      (closingWith_perfectlyComplete hβ R γ (fun r' => foldCoeffs (ϑ * (k + 1)) r' A 0)))
  refine h ((s, ![]), w) t ⟨?_, ?_⟩ obs hobs
  · exact hs
  · funext j
    rw [Fin.fin_one_eq_zero j]
    exact hw

/-- **Completeness of `basefoldTable`**: for every challenge oracle, the oracle reduction of
`basefoldTable` is complete with error `0` from `inputRelTable β`. -/
theorem basefoldTable_completeness (hβ : ∀ j < ϑ * (k + 1), subspaceVanishing β j (β j) ≠ 0)
    (R γ : ℕ)
    (oracle : StatefulOracle unifSpec
      (challengeSpec oracleRoles (basefoldProtocolSpec L ϑ k R γ))) :
    (Choreo.oracleReduction (basefoldTable β (ϑ := ϑ) (k := k) R γ)).completenessWithOracle oracle
      (inputRelTable β) Set.univ 0 :=
  (basefoldTable_perfectlyComplete hβ R γ).completeness oracle

/-- **Perfect completeness of Binary Basefold** ([DP24], Theorem 4.13, completeness part): from a
true claim `s = t(r)` on the commitment `encode β t`, every honest run of `basefold` accepts. The
hypotheses are that `L` has characteristic `2` and `Wⱼ(βⱼ) ≠ 0` for `j < ℓ`.
`Choreo.PerfectlyComplete.repeatUp` composes the blocks with their commitments
(`commitBlock_perfectlyComplete`) through the relations `claimRel β ϑ r (ϑ · b) b`. They come
before the last block (`finalBlock_perfectlyComplete`) and the closing steps
(`closing_perfectlyComplete`), which `Choreo.PerfectlyComplete.bind` composes. -/
theorem basefold_perfectlyComplete (hβ : ∀ j < ϑ * (k + 1), subspaceVanishing β j (β j) ≠ 0)
    (R γ : ℕ) :
    PerfectlyComplete (basefold β (ϑ := ϑ) (k := k) R γ) (inputRel β) Set.univ := by
  rintro ⟨⟨s, r⟩, w⟩ t ⟨hs, hw⟩ obs hobs
  have h := PerfectlyComplete.repeatUp (m := .oracle) (T := fun b => L × (Fin (ϑ * b) → L))
    (B := fun b => (historySlot L b).bundle) (W := fun _ => Input L 1 (ϑ * (k + 1)))
    (p := fun _ => blockProtocolSpec L ϑ) k (body := fun b y => commitBlock β r b y)
    (fun b => claimRel β ϑ r (ϑ * b) b)
    (fun b => commitBlock_perfectlyComplete r b.isLt.le)
    ((finalBlock_perfectlyComplete r).bind (closing_perfectlyComplete hβ R γ r))
  refine h ((s, ![]), w) t ⟨?_, ?_⟩ obs hobs
  · dsimp only at hs
    change s = honestClaim r t ![]
    rw [hs, honestClaim_zero]
  · funext j
    rw [Fin.fin_one_eq_zero j]
    exact hw

/-- **Completeness of Binary Basefold**: for every challenge oracle, the oracle reduction of
`basefold` is complete with error `0` from the input relation `inputRel β`
(`basefold_perfectlyComplete`). -/
theorem basefold_completeness (hβ : ∀ j < ϑ * (k + 1), subspaceVanishing β j (β j) ≠ 0)
    (R γ : ℕ)
    (oracle : StatefulOracle unifSpec
      (challengeSpec oracleRoles (basefoldProtocolSpec L ϑ k R γ))) :
    (Choreo.oracleReduction (basefold β (ϑ := ϑ) (k := k) R γ)).completenessWithOracle oracle
      (inputRel β) Set.univ 0 :=
  (basefold_perfectlyComplete hβ R γ).completeness oracle

end Binius.BinaryBasefold
