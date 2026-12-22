/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen
-/
module

public import ArkLib.Data.CodingTheory.Basic.Distance
public import ArkLib.Data.Probability.Instances
public import ArkLib.ProofSystem.Binius.Binius64.AdditiveFri.Correctness

/-!
# Query acceptance for a fixed Binius64 oracle trace

Fix the oracle trace and the folding challenges. The verifier checks one oracle at
a time; with a pure reader, this is equivalent to following each sampled index
separately through the fixed trace. When the terminal repetition test succeeds, the exact
acceptance probability is the density of passing indices raised to the query count.
With no intermediate Reed–Solomon oracles, this density is just the agreement between
the first collapsed word and the terminal word.

## Main definitions

* `reduceOneClaim`
* `querySuffixIndex`
* `checkQuery`
* `successfulQueries`
* `agreeingIndices`

## Main statements

* `reduceOneClaim_append`
* `initialClaimM_index_of_run_eq_some`
* `reduceClaimM_index_of_run_eq_some`
* `reduceOneClaim_index_of_eq_some`
* `querySuffixIndex_val`

## References

* [Diamond, B. E., and Posen, J., *Polylogarithmic Proofs for Multilinears over
  Binary Towers*][DP24]

Parts of this file were produced with Codex, Antigravity, and Claude.
-/

@[expose] public section

namespace Binius.Binius64.AdditiveFri

open OracleComp OracleSpec Probability Finset
open scoped ENNReal

private theorem list_mapM_option_comp {A B C : Type} (xs : List A)
    (f : A → Option B) (g : B → Option C) :
    (xs.mapM f >>= fun ys => ys.mapM g) = xs.mapM (fun x => f x >>= g) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases hx : f x with
    | none => simp [List.mapM_cons, hx]
    | some y =>
      cases hxs : xs.mapM f <;> cases hy : g y <;>
        simp only [List.mapM_cons, hx, hxs, hy, bind_pure_comp, Option.bind_eq_bind,
          Option.map_eq_map, Option.bind_none,
          Option.bind_some, Option.map_none, Option.map_some] at ih ⊢
      all_goals rw [← ih]
      rfl

private theorem array_mapM_option_comp {A B C : Type} (xs : Array A)
    (f : A → Option B) (g : B → Option C) :
    (xs.mapM f >>= fun ys => ys.mapM g) = xs.mapM (fun x => f x >>= g) := by
  simp only [Array.mapM_eq_mapM_toList]
  rw [← list_mapM_option_comp]
  cases h : xs.toList.mapM f <;> rfl

private theorem list_mapM_option_isSome_iff {A B : Type} (xs : List A) (f : A → Option B) :
    (xs.mapM f).isSome ↔ ∀ x ∈ xs, (f x).isSome := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    cases hx : f x <;> simp [List.mapM_cons, hx, ih, Option.isSome_bind]

private theorem array_mapM_option_isSome_iff {A B : Type} (xs : Array A) (f : A → Option B) :
    (xs.mapM f).isSome ↔ ∀ x ∈ xs, (f x).isSome := by
  simp [Array.mapM_eq_mapM_toList]

private theorem optionT_id_run_bind {A B : Type} (x : OptionT Id A) (f : A → OptionT Id B) :
    (x >>= f).run = (x.run : Option A).bind (fun a => (f a).run) := by
  cases x <;> rfl

private theorem optionT_id_run_map {A B : Type} (x : OptionT Id A) (f : A → B) :
    (f <$> x).run = (x.run : Option A).map f := by
  cases x <;> rfl

private theorem optionT_id_run_pure {A : Type} (a : A) :
    (pure a : OptionT Id A).run = (pure a : Option A) := rfl

private theorem optionT_id_run_list_mapM {A B : Type} (xs : List A)
    (f : A → OptionT Id B) : (xs.mapM f).run = xs.mapM (m := Option) (fun x => (f x).run) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.mapM_cons, optionT_id_run_bind, optionT_id_run_pure, ih,
      Option.bind_eq_bind]

private theorem optionT_id_run_array_mapM {A B : Type} (xs : Array A)
    (f : A → OptionT Id B) : (xs.mapM f).run = xs.mapM (m := Option) (fun x => (f x).run) := by
  simp only [Array.mapM_eq_mapM_toList, optionT_id_run_map, optionT_id_run_list_mapM,
    Option.map_eq_map]

variable {F : Type} [CommRing F] [DecidableEq F]

/-- Follow one claim through the scheduled Reed–Solomon oracles. -/
def reduceOneClaim (twiddle : ℕ → ℕ → F)
    (read : ℕ → ℕ → Option F) (challenges : Array F) :
    List ℕ → ℕ → ℕ → ℕ → ℕ × F → Option (ℕ × F)
  | [], _, _, _, claim => some claim
  | arity :: rest, round, consumed, logLength, claim => do
    let next ← (reduceClaimM (m := Id) twiddle read round logLength
      (challenges.extract consumed (consumed + arity)) claim).run
    reduceOneClaim twiddle read challenges rest (round + 1) (consumed + arity)
      (logLength - arity) next

/-- Split the executable query walk at an arbitrary scheduled block. -/
theorem reduceOneClaim_append (twiddle : Nat → Nat → F) (read : Nat → Nat → Option F)
    (challenges : Array F) (before after : List Nat) (round consumed logLength : Nat)
    (claim : Nat × F) :
    reduceOneClaim twiddle read challenges (before ++ after) round consumed logLength claim =
      (reduceOneClaim twiddle read challenges before round consumed logLength claim).bind
        (fun middle => reduceOneClaim twiddle read challenges after (round + before.length)
          (consumed + before.sum) (logLength - before.sum) middle) := by
  induction before generalizing round consumed logLength claim with
  | nil => simp [reduceOneClaim]
  | cons arity rest ih =>
    simp only [List.cons_append, reduceOneClaim, ih, List.length_cons, List.sum_cons,
      Option.bind_eq_bind, Option.bind_assoc, Nat.sub_sub, Nat.add_assoc,
      Nat.add_left_comm, Nat.add_comm]

omit [DecidableEq F] in
/-- An accepted initial lane opening preserves the sampled query index. -/
theorem initialClaimM_index_of_run_eq_some (read : Nat → Nat → Option F)
    (logLength : Nat) (batchChallenges : Array F) (index : Nat) (result : Nat × F)
    (h : (initialClaimM (m := Id) read logLength batchChallenges index).run = some result) :
    result.1 = index := by
  by_cases hIndex : 2 ^ logLength ≤ index
  · simp [initialClaimM, hIndex, failure_bind] at h
  · simp only [initialClaimM, hIndex, ↓reduceIte, optionT_id_run_bind] at h
    let width := 2 ^ batchChallenges.size
    let block := (readBlockM (m := Id) read 0 (index * width) width).run
    change Option.bind block (fun block => some (index, foldLanes block batchChallenges)) =
      some result at h
    cases hBlock : block with
    | none => simp [hBlock] at h
    | some symbols =>
      rw [hBlock, Option.bind_some] at h
      exact (congrArg Prod.fst (Option.some.inj h)).symm

/-- Whether or not the reader answers consistently, a successful coset check routes the
index to its quotient. -/
theorem reduceClaimM_index_of_run_eq_some (twiddle : Nat → Nat → F)
    (read : Nat → Nat → Option F) (round logLength : Nat) (foldChallenges : Array F)
    (claim result : Nat × F)
    (h : (reduceClaimM (m := Id) twiddle read round logLength foldChallenges claim).run =
      some result) :
    result.1 = claim.1 / 2 ^ foldChallenges.size := by
  rcases claim with ⟨index, value⟩
  let width := 2 ^ foldChallenges.size
  let q := index / width
  simp only [reduceClaimM, optionT_id_run_bind] at h
  cases hBlock : ((readBlockM (m := Id) read round (q * width) width).run : Option (Array F)) with
  | none =>
    dsimp only [q, width] at hBlock
    rw [hBlock] at h
    cases h
  | some block =>
    dsimp only [q, width] at hBlock
    rw [hBlock, Option.bind_some] at h
    change Option.bind block[index % width]? _ = some result at h
    cases hSym : block[index % width]? with
    | none =>
      rw [hSym] at h
      cases h
    | some sym =>
      rw [hSym, Option.bind_some] at h
      by_cases hEq : sym = value
      · have hNext : some (q, foldCoset twiddle logLength q block foldChallenges) =
          some result := by
          have hGood : ¬ (sym != value) = true := by simp [hEq]
          rw [ite_eq_right hGood] at h
          exact h
        exact (congrArg Prod.fst (Option.some.inj hNext)).symm
      · have hFail : (sym != value) = true := by simpa using hEq
        simp [hFail] at h

/-- A successful query walk discards exactly the low bits consumed by the schedule. -/
theorem reduceOneClaim_index_of_eq_some (twiddle : Nat → Nat → F)
    (read : Nat → Nat → Option F) (challenges : Array F) (arities : List Nat)
    (round consumed logLength : Nat) (claim result : Nat × F)
    (hBudget : consumed + arities.sum ≤ challenges.size)
    (h : reduceOneClaim twiddle read challenges arities round consumed logLength claim =
      some result) :
    result.1 = claim.1 / 2 ^ arities.sum := by
  induction arities generalizing round consumed logLength claim with
  | nil =>
    cases (Option.some.inj h).symm
    simp
  | cons arity rest ih =>
    let batch := challenges.extract consumed (consumed + arity)
    have hLe : consumed + arity ≤ challenges.size := by simp only [List.sum_cons] at hBudget; omega
    have hBatch : batch.size = arity := by simp [batch, Array.size_extract_of_le hLe]
    let step : Option (Nat × F) :=
      (reduceClaimM (m := Id) twiddle read round logLength batch claim).run
    change step.bind (fun mid => reduceOneClaim twiddle read challenges rest (round + 1)
      (consumed + arity) (logLength - arity) mid) = some result at h
    cases hStep : step with
    | none => simp [hStep] at h
    | some mid =>
      simp only [hStep, Option.bind_some] at h
      have hMid := reduceClaimM_index_of_run_eq_some twiddle read round logLength batch claim
        mid hStep
      rw [ih (round + 1) (consumed + arity) (logLength - arity) mid (by
        simpa only [List.sum_cons, Nat.add_assoc] using hBudget) h,
        hMid, hBatch, Nat.div_div_eq_div_mul, List.sum_cons, pow_add]

/-- Drop the first `level` low bits of a query index. -/
def querySuffixIndex {logLength level : Nat} (hLevel : level ≤ logLength)
    (index : Fin (2 ^ logLength)) : Fin (2 ^ (logLength - level)) :=
  let packed : Fin (2 ^ (logLength - level) * 2 ^ level) :=
    Fin.cast (by rw [← pow_add, Nat.sub_add_cancel hLevel]) index
  packed.divNat

/-- Underlying numeric value of a query suffix index. -/
@[simp] theorem querySuffixIndex_val {logLength level : Nat} (hLevel : level ≤ logLength)
    (index : Fin (2 ^ logLength)) :
    (querySuffixIndex hLevel index).val = index.val / 2 ^ level := rfl

/-- For a pure oracle reader, verifying committed oracles by round agrees with
following each incoming claim separately. -/
theorem reduceCommittedQueriesM_run_eq_mapM (arities : List ℕ)
    (twiddle : ℕ → ℕ → F) (read : ℕ → ℕ → Option F) (challenges : Array F)
    (round consumed logLength : ℕ) (claims : Array (ℕ × F)) :
    (reduceCommittedQueriesM (m := Id) arities twiddle read challenges round consumed logLength
      claims).run =
      claims.mapM (reduceOneClaim twiddle read challenges arities round consumed logLength) := by
  induction arities generalizing round consumed logLength claims with
  | nil =>
    change some claims = claims.mapM (m := Option) (fun x => pure (id x))
    rw [Array.mapM_pure, Array.map_id]
    rfl
  | cons arity rest ih =>
    let step := fun claim => (reduceClaimM (m := Id) twiddle read round logLength
      (challenges.extract consumed (consumed + arity)) claim).run
    simp only [reduceCommittedQueriesM, optionT_id_run_bind, optionT_id_run_array_mapM]
    simp_rw [ih]
    simpa [step, reduceOneClaim] using
      array_mapM_option_comp claims step
        (reduceOneClaim twiddle read challenges rest (round + 1) (consumed + arity)
          (logLength - arity))

/-- Check the initial claim, scheduled folds, and terminal comparison for one query index. -/
def checkQuery (config : Config) (twiddle : ℕ → ℕ → F) (read : ℕ → ℕ → Option F)
    (terminal challenges : Array F) (index : ℕ) : Option Unit := do
  let start ← (initialClaimM (m := Id) read config.logLength
    (challenges.extract 0 config.logBatchSize) index).run
  let (j, value) ← reduceOneClaim twiddle read challenges config.foldArities 1
    config.logBatchSize config.logLength start
  if terminal[j]? = some value then some () else none

omit [CommRing F] in
private theorem array_mapM_terminal_isSome_iff (terminal : Array F) (claims : Array (ℕ × F)) :
    (claims.mapM (m := Option) (fun (j, value) =>
      if terminal[j]? = some value then some () else none)).isSome ↔
        (claims.all fun (j, value) => terminal[j]? == some value) = true := by
  rw [array_mapM_option_isSome_iff, Array.all_eq_true_iff_forall_mem]
  refine forall_congr' fun ⟨j, value⟩ => ?_
  simp [apply_ite Option.isSome, beq_iff_eq]

/-- On a fixed trace with valid shapes, the pure verifier accepts precisely when
each index passes independently and the final word passes the repetition test. -/
theorem verifyQueries_eq_if_checkQueries (config : Config) (twiddle : ℕ → ℕ → F)
    (read : ℕ → ℕ → Option F) (terminal challenges : Array F) (queries : Array ℕ)
    (hConfig : config.isValid = true) (hChallenges : challenges.size = config.challengeCount)
    (hQueryCount : queries.size = config.queryCount)
    (hTerminal : terminal.size = 2 ^ config.logTerminalLength) :
    verifyQueries config twiddle read terminal challenges queries =
      if ∀ i ∈ queries, (checkQuery config twiddle read terminal challenges i).isSome then
        terminalRepetitionDecision config twiddle terminal challenges
      else none := by
  classical
  let start := fun i => (initialClaimM (m := Id) read config.logLength
    (challenges.extract 0 config.logBatchSize) i).run
  let runFolds := reduceOneClaim twiddle read challenges config.foldArities 1
    config.logBatchSize config.logLength
  let confirm := fun (c : ℕ × F) => if terminal[c.1]? = some c.2 then some () else none
  let finalCheck := fun cs => (verifyTerminalM (m := Id) config twiddle
    (pure terminal) challenges cs).run
  have hFinalCheck (cs : Array (ℕ × F)) : finalCheck cs =
      if (cs.mapM (m := Option) confirm).isSome then
        terminalRepetitionDecision config twiddle terminal challenges
      else none := by
    rw [ite_congr (propext (array_mapM_terminal_isSome_iff terminal cs))
      (fun _ => rfl) (fun _ => rfl)]
    change (verifyTerminalM (m := Id) config twiddle (pure terminal) challenges cs).run = _
    simp only [verifyTerminalM, pure_bind, hTerminal, bne_self_eq_false, Bool.false_or]
    by_cases hAll : (cs.all fun (j, value) => terminal[j]? == some value) = true
    · simp only [hAll, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      rfl
    · have hFalse := Bool.eq_false_of_not_eq_true hAll
      simp only [hFalse, Bool.not_false, Bool.false_eq_true, ↓reduceIte]
      rfl
  have hChecks :
      ((queries.mapM (m := Option) (fun i => (start i).bind runFolds)).bind
        (fun cs => cs.mapM (m := Option) confirm)).isSome ↔
      ∀ i ∈ queries, (checkQuery config twiddle read terminal challenges i).isSome := by
    have hMap := array_mapM_option_comp queries (fun i => (start i).bind runFolds) confirm
    rw [Option.bind_eq_bind] at hMap
    rw [hMap, array_mapM_option_isSome_iff]
    refine forall_congr' fun i => imp_congr_right fun _ => ?_
    change (((start i).bind runFolds).bind confirm).isSome = true ↔
      ((start i).bind fun c => (runFolds c).bind confirm).isSome = true
    rw [Option.bind_assoc]
  simp only [verifyQueries, verifyQueriesM, hConfig, Bool.not_true, hChallenges, hQueryCount,
    bne_self_eq_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte, verifyFoldedQueriesM,
    optionT_id_run_bind, optionT_id_run_array_mapM, reduceCommittedQueriesM_run_eq_mapM]
  change (queries.mapM (m := Option) start).bind (fun cs => (cs.mapM runFolds).bind finalCheck) = _
  rw [← Option.bind_assoc]
  rw [show (queries.mapM (m := Option) start).bind (fun cs => cs.mapM runFolds) =
    queries.mapM (m := Option) (fun i => (start i).bind runFolds) from
    array_mapM_option_comp _ _ _]
  simp only [← hChecks]
  cases h : queries.mapM (m := Option) (fun i => (start i).bind runFolds) with
  | none => rfl
  | some cs => exact hFinalCheck cs

/-! ### Successful queries and soundness bound -/
/-- Indices whose opening path is consistent with the fixed oracle trace. -/
def successfulQueries (config : Config) (twiddle : ℕ → ℕ → F)
    (read : ℕ → ℕ → Option F) (terminal challenges : Array F) :
    Finset (Fin (2 ^ config.logLength)) :=
  Finset.univ.filter fun i => (checkQuery config twiddle read terminal challenges i.val).isSome

/-- The verifier succeeds when every sampled index passes and the terminal word folds
to a repetition word. -/
theorem verifyQueries_eq_if_successfulQueries (config : Config) (twiddle : ℕ → ℕ → F)
    (read : ℕ → ℕ → Option F) (terminal challenges : Array F)
    (queries : Fin config.queryCount → Fin (2 ^ config.logLength))
    (hConfig : config.isValid = true) (hChallenges : challenges.size = config.challengeCount)
    (hTerminal : terminal.size = 2 ^ config.logTerminalLength) :
    verifyQueries config twiddle read terminal challenges (Array.ofFn (fun i => (queries i).val)) =
      if ∀ i, queries i ∈ successfulQueries config twiddle read terminal challenges then
        terminalRepetitionDecision config twiddle terminal challenges
      else none := by
  rw [verifyQueries_eq_if_checkQueries config twiddle read terminal challenges _ hConfig
    hChallenges (by simp) hTerminal]
  simp [successfulQueries, Array.mem_ofFn]

/-- For any valid schedule, the exact acceptance probability of the repeated pure
query test is the density of successful paths to the power of the query count, or
zero if the query-independent repetition check fails. -/
theorem prob_verifyQueries (config : Config) (twiddle : ℕ → ℕ → F)
    (read : ℕ → ℕ → Option F) (terminal challenges : Array F)
    (hConfig : config.isValid = true) (hChallenges : challenges.size = config.challengeCount)
    (hTerminal : terminal.size = 2 ^ config.logTerminalLength) :
    Pr{let qs ← $ᵗ (Fin config.queryCount → Fin (2 ^ config.logLength))}[
      (verifyQueries config twiddle read terminal challenges
        (Array.ofFn (fun i => (qs i).val))).isSome] =
      if (terminalRepetitionDecision config twiddle terminal challenges).isSome then
        (((successfulQueries config twiddle read terminal challenges).card : ℝ≥0∞) /
          (2 ^ config.logLength : ℝ≥0∞)) ^ config.queryCount
      else 0 := by
  classical
  let domain := Fin (2 ^ config.logLength)
  let sample := $ᵗ (Fin config.queryCount → domain)
  have hVerify (qs : Fin config.queryCount → domain) :=
    verifyQueries_eq_if_successfulQueries config twiddle read terminal challenges qs hConfig
      hChallenges hTerminal
  change Pr{let qs ← sample}[_] = _
  by_cases hTerm : (terminalRepetitionDecision config twiddle terminal challenges).isSome
  · rw [ite_eq_left hTerm]
    rw [prEvent_congr _ _ (fun qs => ∀ i, qs i ∈
      successfulQueries config twiddle read terminal challenges)]
    · simpa [sample, domain] using Probability.prob_uniform_pi_mem_finset_eq
        (successfulQueries config twiddle read terminal challenges) config.queryCount
    · intro qs
      rw [hVerify qs]
      split <;> simp_all
  · rw [ite_eq_right hTerm]
    rw [prEvent_congr _ _ (fun _ => False)]
    · simp
    · intro qs
      rw [hVerify qs]
      split <;> simp_all


/-- A set of rejected indices bounds the number of successful paths for any schedule. -/
theorem card_successfulQueries_le_of_rejectedIndices (config : Config)
    (twiddle : Nat → Nat → F) (read : Nat → Nat → Option F) (terminal challenges : Array F)
    (bad : Finset (Fin (2 ^ config.logLength)))
    (hReject : ∀ i ∈ bad, checkQuery config twiddle read terminal challenges i.val = none) :
    (successfulQueries config twiddle read terminal challenges).card ≤
      2 ^ config.logLength - bad.card := by
  have hSubset : successfulQueries config twiddle read terminal challenges ⊆ badᶜ := by
    intro i hi
    rw [Finset.mem_compl]
    intro hBad
    simp [successfulQueries, hReject i hBad] at hi
  simpa only [Finset.card_compl, Fintype.card_fin] using Finset.card_le_card hSubset

/-- Repeated queries accept with probability at most the complement density raised to the
query count, and with probability zero when the scheduled repetition test fails. -/
theorem prob_verifyQueries_le_of_rejectedIndices (config : Config)
    (twiddle : Nat → Nat → F) (read : Nat → Nat → Option F) (terminal challenges : Array F)
    (hConfig : config.isValid = true) (hChallenges : challenges.size = config.challengeCount)
    (hTerminal : terminal.size = 2 ^ config.logTerminalLength)
    (bad : Finset (Fin (2 ^ config.logLength)))
    (hReject : ∀ i ∈ bad, checkQuery config twiddle read terminal challenges i.val = none) :
    Pr{let qs ← $ᵗ (Fin config.queryCount → Fin (2 ^ config.logLength))}[
      (verifyQueries config twiddle read terminal challenges
        (Array.ofFn (fun i => (qs i).val))).isSome] ≤
      if (terminalRepetitionDecision config twiddle terminal challenges).isSome then
        (((2 ^ config.logLength - bad.card : Nat) : ℝ≥0∞) /
          (2 ^ config.logLength : ℝ≥0∞)) ^ config.queryCount
      else 0 := by
  rw [prob_verifyQueries config twiddle read terminal challenges hConfig hChallenges hTerminal]
  split_ifs
  · have hCard := card_successfulQueries_le_of_rejectedIndices config twiddle read terminal
      challenges bad hReject
    gcongr
  · exact le_rfl

/-- Positions where the first collapsed word and the terminal oracle agree. -/
def agreeingIndices (config : Config) (first terminal : Array F) :
    Finset (Fin (2 ^ config.logLength)) :=
  Finset.univ.filter fun index => first[index.val]? = terminal[index.val]?

/-- Read an array of symbols as a word on the ordered Reed–Solomon domain. -/
def indexedWord (config : Config) (symbols : Array F) : Fin (2 ^ config.logLength) → F :=
  fun i => symbols[i.val]?.getD 0

/-- For well-shaped words, the accepting indices are exactly the complement of the
Hamming disagreement set. This compares collapsed scalar symbols, one per domain point. -/
theorem card_agreeingIndices_add_hammingDist (config : Config) (first terminal : Array F)
    (hFirst : first.size = 2 ^ config.logLength) (hTerm : terminal.size = 2 ^ config.logLength) :
    (agreeingIndices config first terminal).card +
      hammingDist (indexedWord config first) (indexedWord config terminal) =
      2 ^ config.logLength := by
  have hAgree : (agreeingIndices config first terminal).card =
      Code.agree (indexedWord config first) (indexedWord config terminal) := by
    unfold agreeingIndices Code.agree
    congr 1
    apply Finset.filter_congr
    intro i _
    have hInFirst : i.val < first.size := hFirst.symm ▸ i.isLt
    have hInTerm : i.val < terminal.size := hTerm.symm ▸ i.isLt
    simp only [indexedWord, getElem?_pos first i.val hInFirst,
      getElem?_pos terminal i.val hInTerm, Option.getD_some, Option.some.injEq]
  rw [hAgree, Code.agree_add_hammingDist, Fintype.card_fin]

/-- With no intermediate commits, an index passes exactly when the collapsed input and
terminal words agree there. -/
theorem successfulQueries_eq_agreeingIndices_of_no_intermediate (config : Config)
    (twiddle : ℕ → ℕ → F) (read : ℕ → ℕ → Option F) (input terminal challenges : Array F)
    (hSchedule : config.foldArities = []) (hInput : input.size = 2 ^ config.logInputLength)
    (hChallenges : challenges.size = config.challengeCount)
    (hRead : ∀ i, read 0 i = input[i]?) :
    successfulQueries config twiddle read terminal challenges =
      agreeingIndices config (foldInterleaved config.logLength input
        (challenges.extract 0 config.logBatchSize)) terminal := by
  let batch := challenges.extract 0 config.logBatchSize
  let first := foldInterleaved config.logLength input batch
  have hBatch : batch.size = config.logBatchSize := by
    have hLe : config.logBatchSize ≤ challenges.size := by
      rw [hChallenges]
      exact Nat.le_add_right _ _
    simp [batch, Array.size_extract_of_le hLe]
  have hInput' : input.size = 2 ^ config.logLength * 2 ^ batch.size := by
    rw [hInput, Config.logInputLength, Nat.pow_add, hBatch]
  have hFirst : first.size = 2 ^ config.logLength := by simp [first, foldInterleaved]
  ext i
  have hInitial := initial_claimM_eq_foldInterleaved (m := Id) read config.logLength
    i.val input batch hInput' i.isLt hRead
  simp only [successfulQueries, agreeingIndices, Finset.mem_filter, Finset.mem_univ, true_and,
    checkQuery, hSchedule, reduceOneClaim]
  change ((do
      let start ← (initialClaimM (m := Id) read config.logLength batch i.val).run
      let (j, val) ← some start
      if terminal[j]? = some val then some () else none) : Option Unit).isSome = true ↔
        first[i.val]? = terminal[i.val]?
  rw [hInitial, getElem?_pos first i.val (hFirst.symm ▸ i.isLt)]
  change (if terminal[i.val]? = some first[i.val] then some () else none).isSome = true ↔ _
  simp [apply_ite Option.isSome, eq_comm]

/-- In the empty schedule, the verifier makes one comparison per sampled row and then
performs the query-independent repetition check. The two fixed word sizes and exact
challenge count are the standard shape checks for this configuration. -/
theorem verifyQueries_eq_if_agree_of_no_intermediate (config : Config)
    (twiddle : ℕ → ℕ → F)
    (read : ℕ → ℕ → Option F) (input terminal challenges : Array F)
    (queries : Fin config.queryCount → Fin (2 ^ config.logLength))
    (hSchedule : config.foldArities = [])
    (hInput : input.size = 2 ^ config.logInputLength)
    (hTerminal : terminal.size = 2 ^ config.logLength)
    (hChallenges : challenges.size = config.challengeCount)
    (hRead : ∀ i, read 0 i = input[i]?) :
    let first := foldInterleaved config.logLength input
      (challenges.extract 0 config.logBatchSize)
    verifyQueries config twiddle read terminal challenges (Array.ofFn (fun i => (queries i).val)) =
      if ∀ i, queries i ∈ agreeingIndices config first terminal then
        terminalRepetitionDecision config twiddle terminal challenges
      else none := by
  have hConfig : config.isValid = true := by simp [Config.isValid, hSchedule]
  have hTermLength : terminal.size = 2 ^ config.logTerminalLength := by
    simpa [Config.logTerminalLength, hSchedule] using hTerminal
  rw [verifyQueries_eq_if_successfulQueries config twiddle read terminal challenges queries hConfig
      hChallenges hTermLength,
    successfulQueries_eq_agreeingIndices_of_no_intermediate config twiddle read input terminal
      challenges hSchedule hInput hChallenges hRead]

/-- The exact acceptance mass for a fixed no-intermediate trace. If the terminal word
fails its repetition check, the mass is zero. Otherwise it is the agreement density
raised to the protocol's query count. -/
theorem prob_verifyQueries_no_intermediate (config : Config)
    (twiddle : ℕ → ℕ → F) (read : ℕ → ℕ → Option F) (input terminal challenges : Array F)
    (hSchedule : config.foldArities = [])
    (hInput : input.size = 2 ^ config.logInputLength)
    (hTerminal : terminal.size = 2 ^ config.logLength)
    (hChallenges : challenges.size = config.challengeCount)
    (hRead : ∀ i, read 0 i = input[i]?) :
    let first := foldInterleaved config.logLength input (challenges.extract 0 config.logBatchSize)
    Pr{let qs ← $ᵗ (Fin config.queryCount → Fin (2 ^ config.logLength))}[
      (verifyQueries config twiddle read terminal challenges
        (Array.ofFn (fun i => (qs i).val))).isSome] =
      if (terminalRepetitionDecision config twiddle terminal challenges).isSome then
        (((agreeingIndices config first terminal).card : ℝ≥0∞) /
          (2 ^ config.logLength : ℝ≥0∞)) ^ config.queryCount
      else 0 := by
  have hConfig : config.isValid = true := by simp [Config.isValid, hSchedule]
  have hTermLength : terminal.size = 2 ^ config.logTerminalLength := by
    simpa [Config.logTerminalLength, hSchedule] using hTerminal
  rw [prob_verifyQueries config twiddle read terminal challenges hConfig hChallenges hTermLength,
    successfulQueries_eq_agreeingIndices_of_no_intermediate config twiddle read input terminal
      challenges hSchedule hInput hChallenges hRead]

/-- For fixed collapsed and terminal words with at least `d` disagreements, the probability
of acceptance is at most the density of the remaining positions to the query count. This
also holds if the terminal repetition check fails. -/
theorem prob_verifyQueries_no_intermediate_le_of_hammingDist (config : Config)
    (twiddle : ℕ → ℕ → F) (read : ℕ → ℕ → Option F) (input terminal challenges : Array F)
    (hSchedule : config.foldArities = [])
    (hInput : input.size = 2 ^ config.logInputLength)
    (hTerminal : terminal.size = 2 ^ config.logLength)
    (hChallenges : challenges.size = config.challengeCount)
    (hRead : ∀ i, read 0 i = input[i]?) (d : ℕ)
    (hD : d ≤ hammingDist (indexedWord config (foldInterleaved config.logLength input
      (challenges.extract 0 config.logBatchSize))) (indexedWord config terminal)) :
    Pr{let qs ← $ᵗ (Fin config.queryCount → Fin (2 ^ config.logLength))}[
      (verifyQueries config twiddle read terminal challenges
        (Array.ofFn (fun i => (qs i).val))).isSome] ≤
      (((2 ^ config.logLength - d : ℕ) : ℝ≥0∞) / (2 ^ config.logLength : ℝ≥0∞)) ^
        config.queryCount := by
  rw [prob_verifyQueries_no_intermediate config twiddle read input terminal challenges
    hSchedule hInput hTerminal hChallenges hRead]
  split
  · let first := foldInterleaved config.logLength input (challenges.extract 0 config.logBatchSize)
    have hFirst : first.size = 2 ^ config.logLength := by simp [first, foldInterleaved]
    have hCard := card_agreeingIndices_add_hammingDist config first terminal hFirst hTerminal
    have hLe : (agreeingIndices config first terminal).card ≤ 2 ^ config.logLength - d := by
      change d ≤ hammingDist (indexedWord config first) (indexedWord config terminal) at hD
      omega
    gcongr
  · exact bot_le

/-- If the initial collapsed word is outside the strict half-distance radius of a code,
then any terminal word in that code has at least `(minimumDistance + 1) / 2` disagreements
with it. The query acceptance bound applies as soon as terminal membership is known. -/
theorem prob_verifyQueries_no_intermediate_le_of_not_close (config : Config)
    (twiddle : ℕ → ℕ → F) (read : ℕ → ℕ → Option F) (input terminal challenges : Array F)
    (hSchedule : config.foldArities = [])
    (hInput : input.size = 2 ^ config.logInputLength)
    (hTerminal : terminal.size = 2 ^ config.logLength)
    (hChallenges : challenges.size = config.challengeCount)
    (hRead : ∀ i, read 0 i = input[i]?)
    (C : Set (Fin (2 ^ config.logLength) → F)) (minimumDistance : ℕ)
    (hMem : indexedWord config terminal ∈ C)
    (hFar : ¬ 2 * Code.distFromCode (indexedWord config (foldInterleaved config.logLength input
      (challenges.extract 0 config.logBatchSize))) C < (minimumDistance : ℕ∞)) :
    Pr{let qs ← $ᵗ (Fin config.queryCount → Fin (2 ^ config.logLength))}[
      (verifyQueries config twiddle read terminal challenges
        (Array.ofFn (fun i => (qs i).val))).isSome] ≤
      (((2 ^ config.logLength - (minimumDistance + 1) / 2 : ℕ) : ℝ≥0∞) /
        (2 ^ config.logLength : ℝ≥0∞)) ^ config.queryCount := by
  let first := indexedWord config (foldInterleaved config.logLength input
    (challenges.extract 0 config.logBatchSize))
  let last := indexedWord config terminal
  have hNear : Code.distFromCode first C ≤ (hammingDist first last : ℕ∞) :=
    Code.distFromCode_le_dist_to_mem first last hMem
  have hLower : (minimumDistance : ℕ∞) ≤ 2 * (hammingDist first last : ℕ∞) := by
    calc
      _ ≤ 2 * Code.distFromCode first C := le_of_not_gt hFar
      _ ≤ _ := by gcongr
  have hLowerNat : minimumDistance ≤ 2 * hammingDist first last := by exact_mod_cast hLower
  exact prob_verifyQueries_no_intermediate_le_of_hammingDist config twiddle read input terminal
    challenges hSchedule hInput hTerminal hChallenges hRead ((minimumDistance + 1) / 2)
      (by change (minimumDistance + 1) / 2 ≤ hammingDist first last; omega)

end Binius.Binius64.AdditiveFri
