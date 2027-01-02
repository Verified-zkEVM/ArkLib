/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen
-/
module

public import ArkLib.ProofSystem.Binius.Binius64.LiftedMultiOpening.Fri.Batch
public import Mathlib.Algebra.BigOperators.Fin
import ArkLib.ProofSystem.Binius.Binius64.AdditiveFri.Correctness

/-!
# Correctness of the batched first fold

At a shared-domain query index, the first fold adds the weighted contraction of
one routed lane block from each input oracle. The verifier computes that sum at
its sampled indices; the honest prover computes the same sum at every index.

## Main definitions

* `oracleContribution`
* `pointwiseClaim`

## Main statements

* `firstClaimsM_eq_map_pointwiseClaim`
* `firstWord_eq_map_pointwiseClaim`
* `firstWord_conditions`
* `first_claimsM_of_firstWord`
* `pointwiseClaim_eq_sum`

## References

* [Diamond, B. E., and Posen, J., *Polylogarithmic Proofs for Multilinears over
  Binary Towers*][DP24]

Parts of this file were produced with Antigravity, Claude, and Codex.
-/

@[expose] public section

namespace Binius.Binius64.AdditiveFri.Batch

open scoped BigOperators

variable {F : Type} [CommRing F]

/-- The contribution of one input oracle to a claim at a shared-domain point. -/
def oracleContribution (config : Config) (inputs : Array (Array F))
    (challenges : Array F) (q : ℕ) (entry : OracleLayout × ℕ) : F :=
  let layout := entry.1
  let word := inputs[entry.2]?.getD #[]
  let width := 2 ^ layout.logBatchSize
  let start := layout.lowerIndex q * width
  let block := word.extract start (start + width)
  let outer := oracleWindow config challenges
  oracleWeight outer entry.2 * AdditiveFri.foldLanes block (laneChallenges config layout challenges)

/-- The sum of the input-oracle contributions at one shared-domain point. -/
def pointwiseClaim (config : Config) (inputs : Array (Array F)) (challenges : Array F)
    (q : ℕ) : F :=
  (config.oracles.zipIdx.toList.map (oracleContribution config inputs challenges q)).sum

omit [CommRing F] in
private theorem get_input_word (config : Config) (inputs : Array (Array F))
    (hInputs : inputSizesMatch config inputs = true) (entry : OracleLayout × ℕ)
    (hEntry : entry ∈ config.oracles.zipIdx) :
    ∃ word, inputs[entry.2]? = some word ∧ word.size = config.inputLength entry.1 := by
  obtain ⟨hCount, hSized⟩ := Bool.and_eq_true_iff.mp hInputs
  have hLength := beq_iff_eq.mp hCount
  obtain ⟨j, hj, rfl⟩ := Array.mem_iff_getElem.mp hEntry
  have hjOracle : j < config.oracles.size := by simpa using hj
  have hjInput : j < inputs.size := hLength.symm ▸ hjOracle
  have hjZip : j < (inputs.zip config.oracles).size := by simpa [Array.size_zip, hLength]
  have hPair : (inputs.zip config.oracles)[j] ∈ inputs.zip config.oracles :=
    Array.mem_of_getElem rfl
  have hWord := Array.all_eq_true_iff_forall_mem.mp hSized _ hPair
  refine ⟨inputs[j], ?_, ?_⟩
  · simp
  · simpa using beq_iff_eq.mp hWord

variable {m : Type → Type*} [Monad m] [LawfulMonad m]

private theorem addOracleClaimsM_eq (config : Config) (inputs : Array (Array F))
    (read : Nat → Nat → OptionT m F)
    (hRead : ∀ oracle i, read oracle i = OptionT.mk (pure (inputs[oracle]?.bind (·[i]?))))
    (hValid : config.isValid = true) (hInputs : inputSizesMatch config inputs = true)
    (challenges : Array F) (queries : Array ℕ)
    (hQueries : ∀ q ∈ queries, q < 2 ^ config.toFri.logLength)
    (entry : OracleLayout × ℕ) (hEntry : entry ∈ config.oracles.zipIdx) (previous : ℕ → F) :
    addOracleClaimsM config read challenges (oracleWindow config challenges) entry
        (queries.map fun q => (q, previous q)) =
      pure (queries.map fun q => (q, previous q + oracleContribution config inputs challenges q
        entry)) := by
  obtain ⟨word, hWord, hSize⟩ := get_input_word config inputs hInputs entry hEntry
  have hLayout : entry.1 ∈ config.oracles := by
    obtain ⟨j, hj, rfl⟩ := Array.mem_iff_getElem.mp hEntry
    rw [Array.getElem_zipIdx]
    exact Array.mem_of_getElem rfl
  have hBound := (Bool.and_eq_true_iff.mp hValid).2
  have hLift : entry.1.logLift ≤ config.toFri.logLength :=
    (of_decide_eq_true (Array.all_eq_true_iff_forall_mem.mp hBound _ hLayout)).trans
      (Nat.le_add_right _ _)
  rcases entry with ⟨layout, oracle⟩
  change word.size = config.inputLength layout at hSize
  change inputs[oracle]? = some word at hWord
  simp only [addOracleClaimsM, Array.mapM_map]
  apply AdditiveFri.Array.mapM_eq_pure_map_of_mem
  intro q hq
  let width := 2 ^ layout.logBatchSize
  let start := layout.lowerIndex q * width
  have hEnd : start + width ≤ word.size := by
    have hMax := lane_index_lt_inputLength config layout hLift (hQueries q hq)
      (lane := width - 1) (by dsimp [width]; have := Nat.two_pow_pos layout.logBatchSize; omega)
    rw [hSize]
    have hPos : 0 < width := Nat.two_pow_pos _
    change start + (width - 1) < config.inputLength layout at hMax
    omega
  have hRead' (i : ℕ) : read oracle i = OptionT.mk (pure word[i]?) := by
    rw [hRead, hWord]
    rfl
  change (do
    let block ← AdditiveFri.readBlockM read oracle start width
    pure (q, previous q +
      oracleWeight (oracleWindow config challenges) oracle *
        AdditiveFri.foldLanes block (laneChallenges config layout challenges))) = _
  rw [AdditiveFri.read_blockM_eq_extract read oracle start width word hEnd hRead']
  simp [oracleContribution, hWord, start, width]

private theorem forIn_addOracleClaimsM (config : Config) (inputs : Array (Array F))
    (read : Nat → Nat → OptionT m F)
    (hRead : ∀ oracle i, read oracle i = OptionT.mk (pure (inputs[oracle]?.bind (·[i]?))))
    (hValid : config.isValid = true) (hInputs : inputSizesMatch config inputs = true)
    (challenges : Array F) (queries : Array ℕ)
    (hQueries : ∀ q ∈ queries, q < 2 ^ config.toFri.logLength)
    (entries : List (OracleLayout × ℕ))
    (hList : ∀ entry ∈ entries, entry ∈ config.oracles.zipIdx) (previous : ℕ → F) :
    (forIn entries (queries.map fun q => (q, previous q)) fun entry claims => do
      let updated ← addOracleClaimsM config read challenges (oracleWindow config challenges)
        entry claims
      pure (.yield updated)) =
      pure (queries.map fun q => (q, previous q +
        (entries.map (oracleContribution config inputs challenges q)).sum)) := by
  induction entries generalizing previous with
  | nil => simp
  | cons entry entries ih =>
    rw [List.forIn_cons, addOracleClaimsM_eq config inputs read hRead hValid hInputs challenges
      queries hQueries entry (hList entry (by simp)) previous]
    simp only [LawfulMonad.pure_bind]
    rw [ih (fun a ha => hList a (by simp [ha]))]
    simp [add_assoc]

/-! ### First-claim pointwise correspondence -/
/-- On correctly sized inputs, the batched query loop computes the pointwise claims. -/
theorem firstClaimsM_eq_map_pointwiseClaim (config : Config) (inputs : Array (Array F))
    (read : Nat → Nat → OptionT m F)
    (hRead : ∀ oracle i, read oracle i = OptionT.mk (pure (inputs[oracle]?.bind (·[i]?))))
    (challenges : Array F) (queries : Array ℕ)
    (hValid : config.isValid = true) (hInputs : inputSizesMatch config inputs = true)
    (hChallenges : challenges.size = config.firstChallengeCount)
    (hQueries : ∀ q ∈ queries, q < 2 ^ config.toFri.logLength) :
    firstClaimsM config read challenges queries =
      pure (queries.map fun q => (q, pointwiseClaim config inputs challenges q)) := by
  have hAll : (queries.all (· < 2 ^ config.toFri.logLength)) = true :=
    Array.all_eq_true_iff_forall_mem.mpr (fun q hq => decide_eq_true (hQueries q hq))
  simp only [firstClaimsM, hValid, hChallenges, hAll, bne_self_eq_false, Bool.not_true,
    Bool.or_self, Bool.false_eq_true, ite_false]
  rw [bind_pure, ← Array.forIn_toList,
    forIn_addOracleClaimsM config inputs read hRead hValid hInputs challenges queries hQueries _
      (fun _ h => Array.mem_toList_iff.mp h)]
  simp [pointwiseClaim]

omit [Monad m] [LawfulMonad m] in
/-- The honest first word is the pointwise claim at every shared-domain index. -/
theorem firstWord_eq_map_pointwiseClaim (config : Config) (inputs : Array (Array F))
    (challenges : Array F) (hValid : config.isValid = true)
    (hInputs : inputSizesMatch config inputs = true)
    (hChallenges : challenges.size = config.firstChallengeCount) :
    firstWord config inputs challenges =
      some ((Array.range (2 ^ config.toFri.logLength)).map
        (pointwiseClaim config inputs challenges)) := by
  unfold firstWord
  simp only [hValid, hChallenges, hInputs, bne_self_eq_false, Bool.not_true, Bool.or_self,
    Bool.false_eq_true, ite_false]
  have hRun := congrArg OptionT.run
    (firstClaimsM_eq_map_pointwiseClaim (m := Id) config inputs
      (fun oracle index => inputs[oracle]?.bind (·[index]?)) (fun _ _ => rfl) challenges
      (Array.range (2 ^ config.toFri.logLength)) hValid hInputs hChallenges
      (fun q hq => Array.mem_range.mp hq))
  rw [hRun]
  change some (((Array.range (2 ^ config.toFri.logLength)).map
    fun q => (q, pointwiseClaim config inputs challenges q)).map Prod.snd) = _
  rw [Array.map_map]
  rfl

omit [Monad m] [LawfulMonad m] in
/-- A successful first fold certifies the input shape, fold schedule, and challenge count. -/
theorem firstWord_conditions (config : Config) (inputs : Array (Array F))
    (challenges first : Array F) (hFirst : firstWord config inputs challenges = some first) :
    inputSizesMatch config inputs = true ∧ config.isValid = true ∧
      challenges.size = config.firstChallengeCount := by
  have hInputs : inputSizesMatch config inputs = true := by
    cases h : inputSizesMatch config inputs
    · simp [firstWord, h] at hFirst
    · rfl
  have hValid : config.isValid = true := by
    cases h : config.isValid
    · have hNone : firstWord config inputs challenges = none := by
        simp [firstWord, h]
      rw [hNone] at hFirst
      contradiction
    · rfl
  refine ⟨hInputs, hValid, ?_⟩
  by_contra hn
  have hNone : firstWord config inputs challenges = none := by
    simp [firstWord, hn]
  rw [hNone] at hFirst
  contradiction

omit [Monad m] [LawfulMonad m] in
/-- Every accepted in-bounds read of the batched inputs agrees with the honest first word. -/
theorem first_claimsM_of_firstWord (config : Config) (inputs : Array (Array F))
    (challenges : Array F) (queries : Array ℕ) (first : Array F)
    (hFirst : firstWord config inputs challenges = some first)
    (hQueries : ∀ q ∈ queries, q < 2 ^ config.toFri.logLength) :
    ∃ claims, (firstClaimsM (m := Id) config (fun oracle index => inputs[oracle]?.bind (·[index]?))
      challenges queries).run = some claims ∧ first.size = 2 ^ config.toFri.logLength ∧
      ∀ c ∈ claims, first[c.1]? = some c.2 := by
  obtain ⟨hInputs, hValid, hChallenges⟩ :=
    firstWord_conditions config inputs challenges first hFirst
  have hPointwise := firstWord_eq_map_pointwiseClaim config inputs challenges
    hValid hInputs hChallenges
  have hFirstEq := Option.some.inj (hFirst.symm.trans hPointwise)
  refine ⟨queries.map (fun q => (q, pointwiseClaim config inputs challenges q)), ?_, ?_, ?_⟩
  · exact congrArg OptionT.run (firstClaimsM_eq_map_pointwiseClaim config inputs _
      (fun _ _ => rfl) challenges queries hValid hInputs hChallenges hQueries)
  · simp [hFirstEq]
  · intro c hc
    obtain ⟨q, hq, rfl⟩ := Array.mem_map.mp hc
    have hIn := hQueries q hq
    have hIndex : q < (Array.range (2 ^ config.toFri.logLength)).size := by simpa
    rw [hFirstEq, Array.getElem?_map, getElem?_pos _ q hIndex]
    simp

omit [Monad m] [LawfulMonad m] in
/-- The first claim is the sum over the original oracle slots in index order. -/
theorem pointwiseClaim_eq_sum (config : Config) (inputs : Array (Array F))
    (challenges : Array F) (q : ℕ) :
    pointwiseClaim config inputs challenges q =
      ∑ i : Fin config.oracles.size,
        oracleContribution config inputs challenges q (config.oracles[i.val], i.val) := by
  have hSlots : config.oracles.zipIdx.toList =
      List.ofFn (fun i : Fin config.oracles.size => (config.oracles[i.val], i.val)) := by
    apply List.ext_getElem
    · simp
    · intro i hi₁ hi₂
      simp
  rw [pointwiseClaim, hSlots, List.map_ofFn, List.sum_ofFn]
  rfl

end Binius.Binius64.AdditiveFri.Batch
