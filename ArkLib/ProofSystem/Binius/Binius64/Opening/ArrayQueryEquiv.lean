/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen
-/

module

public import ArkLib.ProofSystem.Binius.Binius64.Opening.ArrayBridge
import ArkLib.ProofSystem.Binius.Binius64.AdditiveFri.Correctness

/-!
# Query and Terminal Check Equivalence Helpers for Binius64 Opening

Internal lemmas tying `AdditiveFri`'s array-based folding, terminal repetition check, and monadic
query reduction to `Binius.BinaryBasefold.Scheduled`'s `terminalChecks`, `iteratedFoldFiber`, and
`scheduledQueryChecks` on the Gao–Mateer domain. Consumed by `Opening.ArrayEquiv`.

## Main statements

* `Binius.Binius64.Opening.foldedWordsMatch_iff_sizes`: size characterization of
  `AdditiveFri.Config.foldedWordsMatch`.
* `Binius.Binius64.Opening.terminalChecks_iff_terminalRepetitionDecision`: exact agreement between
  `Scheduled.terminalChecks` and `AdditiveFri.terminalRepetitionDecision`.
* `Binius.Binius64.Opening.blockFold_eq_getD_foldWord`: agreement between `iteratedFoldFiber` and
  `AdditiveFri.foldWord` on each committed fold block.

## References

* [DP24] Benjamin E. Diamond and Jim Posen, *Polylogarithmic Proofs for Multilinears over Binary
  Towers*, 2024.

Parts of this file were produced with Antigravity, Claude, and Codex.
-/

@[expose] public section

open Interactive Interactive.Choreo
open Binius.BinaryBasefold
open Binius.BinaryBasefold.Scheduled
open Binius.Binius64

namespace Binius.Binius64.Opening

/-! ### Array size and `OptionT` helpers -/

/-- `AdditiveFri.Config.foldedWordsMatch` holds iff `folds` has `foldArities.length + 1` entries
matching the scheduled domain sizes `2 ^ (logLength - prefixWidth j)`. -/
theorem foldedWordsMatch_iff_sizes (config : AdditiveFri.Config)
    (folds : Array (Array Ghash)) :
    config.foldedWordsMatch folds = true ↔
      folds.size = config.foldArities.length + 1 ∧
      ∀ (j : Fin (config.foldArities.length + 1)),
        (folds.getD j.val #[]).size =
          2 ^ (config.logLength - (toFoldSchedule config).prefixWidth j.val) := by
  have hscan : ∀ (arities : List ℕ) (start : ℕ) (j : ℕ) (hj : j ≤ arities.length),
      (arities.scanl (· - ·) start)[j]'(by simp; omega) =
        start - (arities.take j).sum := by
    intro arities
    induction arities with
    | nil =>
      intro start j hj
      obtain rfl : j = 0 := by simp only [List.length_nil, Nat.le_zero] at hj; exact hj
      simp
    | cons a rest ih =>
      intro start j hj
      cases j with
      | zero => simp
      | succ j =>
        simp only [List.scanl_cons, List.getElem_cons_succ, List.take_succ_cons, List.sum_cons]
        rw [ih (start - a) j (by simpa using hj), Nat.sub_sub]
  have hpref_take : ∀ j : Fin (config.foldArities.length + 1),
      (toFoldSchedule config).prefixWidth j.val = (config.foldArities.take j.val).sum := by
    intro ⟨j, hj⟩
    induction j with
    | zero => simp [FoldSchedule.prefixWidth]
    | succ j ih =>
      rw [FoldSchedule.prefixWidth, ih (by omega), FoldSchedule.blockWidth]
      have hlt : j < config.foldArities.length := by omega
      change (config.foldArities.take j).sum + config.foldArities.getD j 0 = _
      rw [List.getD_eq_getElem config.foldArities 0 hlt, List.take_succ_eq_append_getElem hlt,
        List.sum_append, List.sum_singleton]
  unfold AdditiveFri.Config.foldedWordsMatch AdditiveFri.Config.foldedLogLengths
  rw [beq_iff_eq, Array.ext_iff]
  simp only [Array.size_map, List.size_toArray, List.length_map, List.length_scanl,
    Array.getElem_map, List.getElem_toArray, List.getElem_map]
  constructor
  · rintro ⟨hsz, hget⟩
    refine ⟨hsz, fun j => ?_⟩
    have hj : j.val < folds.size := by omega
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hj, Option.getD_some,
      hget j.val hj (by omega), hscan config.foldArities config.logLength j.val (by omega),
      hpref_take j]
  · rintro ⟨hsz, hget⟩
    refine ⟨hsz, fun i hi1 hi2 => ?_⟩
    have hgi := hget ⟨i, by omega⟩
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hi1, Option.getD_some] at hgi
    rw [hgi, hscan config.foldArities config.logLength i (by omega), hpref_take ⟨i, by omega⟩]

/-- Running `Array.mapM` in `OptionT Id` equals running `Array.mapM` in `Option`. -/
theorem optionT_id_mapM_run {α β : Type} (f : α → OptionT Id β) (xs : Array α) :
    (xs.mapM f).run = xs.mapM (m := Option) (fun x => (f x).run) := by
  rw [Array.mapM_eq_mapM_toList, Array.mapM_eq_mapM_toList]
  have hlist : ∀ l : List α,
      (l.mapM f).run = l.mapM (m := Option) (fun x => (f x).run) := by
    intro l
    induction l with
    | nil => rfl
    | cons a l ih =>
      simp only [List.mapM_cons, OptionT.run_bind, OptionT.run_pure, ih]
      cases (f a).run with
      | none => rfl
      | some b =>
        cases l.mapM (m := Option) (fun x => (f x).run) <;> rfl
  change Option.map List.toArray (xs.toList.mapM f).run =
    Option.map List.toArray (xs.toList.mapM (m := Option) (fun x => (f x).run))
  rw [hlist]

/-- Pointwise characterization of `Array.mapM` in `Option`. -/
theorem arrayMapM_option_eq_some_iff {α β : Type} (f : α → Option β) (xs : Array α)
    (ys : Array β) :
    xs.mapM f = some ys ↔
      xs.size = ys.size ∧
      ∀ (i : ℕ) (h1 : i < xs.size) (h2 : i < ys.size), f xs[i] = some ys[i] := by
  have hlist : ∀ (l : List α) (r : List β),
      l.mapM f = some r ↔
        l.length = r.length ∧ ∀ (i : ℕ) (h1 : i < l.length) (h2 : i < r.length),
          f l[i] = some r[i] := by
    intro l
    induction l with
    | nil =>
      intro r; cases r <;> simp
    | cons a l ih =>
      intro r
      cases r with
      | nil =>
        simp only [List.mapM_cons, List.length_cons, List.length_nil, Nat.add_eq_zero_iff,
          one_ne_zero, and_false, false_and, iff_false]
        cases f a with
        | none => simp [Bind.bind]
        | some b' =>
          cases List.mapM f l with
          | none => simp [Bind.bind]
          | some r' => simp [Bind.bind, Pure.pure]
      | cons b r =>
        simp only [List.mapM_cons, List.length_cons, Nat.succ.injEq]
        cases hfa : f a with
        | none =>
          simp only [Bind.bind, Option.bind_none, reduceCtorEq, false_iff, not_and]
          intro _ h
          have := h 0 (Nat.zero_lt_succ _) (Nat.zero_lt_succ _)
          simp [hfa] at this
        | some b' =>
          cases hml : List.mapM f l with
          | none =>
            simp only [Bind.bind, Option.bind_some, Option.bind_none, reduceCtorEq, false_iff,
              not_and]
            intro hlen hget
            have hSome := (ih r).mpr ⟨hlen, fun i h1 h2 =>
              hget (i + 1) (Nat.succ_lt_succ h1) (Nat.succ_lt_succ h2)⟩
            rw [hml] at hSome; cases hSome
          | some r' =>
            simp only [Bind.bind, Pure.pure, Option.bind_some, Option.some.injEq, List.cons.injEq]
            constructor
            · rintro ⟨rfl, rfl⟩
              obtain ⟨hlen, hget⟩ := (ih r').mp hml
              refine ⟨hlen, fun i h1 h2 => ?_⟩
              cases i with
              | zero => simpa using hfa
              | succ i => exact hget i (Nat.lt_of_succ_lt_succ h1) (Nat.lt_of_succ_lt_succ h2)
            · rintro ⟨hlen, hget⟩
              have hb : b' = b := by
                have h0 := hget 0 (Nat.zero_lt_succ _) (Nat.zero_lt_succ _)
                simp only [List.getElem_cons_zero, hfa, Option.some.injEq] at h0; exact h0
              have hr : r' = r := by
                have hSome := (ih r).mpr ⟨hlen, fun i h1 h2 =>
                  hget (i + 1) (Nat.succ_lt_succ h1) (Nat.succ_lt_succ h2)⟩
                rw [hml, Option.some.injEq] at hSome; exact hSome
              exact ⟨hb, hr⟩
  rw [Array.mapM_eq_mapM_toList]
  change (Option.map List.toArray (xs.toList.mapM f) = some ys) ↔ _
  rw [Option.map_eq_some_iff]
  constructor
  · rintro ⟨r, hr, rfl⟩
    simpa only [Array.length_toList, Array.getElem_toList, List.size_toArray,
      List.getElem_toArray] using (hlist xs.toList r).mp hr
  · intro h
    refine ⟨ys.toList, (hlist xs.toList ys.toList).mpr ?_, Array.toArray_toList⟩
    simpa only [Array.length_toList, Array.getElem_toList] using h

/-! ### Terminal and block-fold agreement with `AdditiveFri.foldWord` -/

local instance : Fact (Fintype.card (ZMod 2) = 2) := ⟨ZMod.card 2⟩
local instance : Fact (Nat.Prime (ringChar (ZMod 2))) := ⟨by rw [ZMod.ringChar_zmod_n]; decide⟩
local instance : Fact (LinearIndependent (ZMod 2) gaoMateerBasis) :=
  ⟨linearIndependent_gaoMateerBasis⟩
local instance : Fact (gaoMateerBasis 0 = 1) := ⟨gaoMateerBasis_zero⟩

private theorem iteratedFold_congr_steps {dim invRate : ℕ}
    (hrate : dim + invRate < 128) [NeZero invRate]
    (srcIdx : Fin 128) {k₁ k₂ : ℕ} (hk : k₁ = k₂)
    (destIdx : Fin 128) (hdest₁ : destIdx.val = srcIdx.val + k₁)
    (hdest₂ : destIdx.val = srcIdx.val + k₂) (hdest_le : destIdx.val ≤ dim)
    (f : AdditiveNTT.sDomain (ZMod 2) gaoMateerBasis hrate srcIdx → Ghash)
    (arr : Array Ghash) (x : AdditiveNTT.sDomain (ZMod 2) gaoMateerBasis hrate destIdx) :
    iteratedFold (ZMod 2) gaoMateerBasis srcIdx k₁ hdest₁ hdest_le f
        (fun j : Fin k₁ => arr.getD j.val 0) x =
      iteratedFold (ZMod 2) gaoMateerBasis srcIdx k₂ hdest₂ hdest_le f
        (fun j : Fin k₂ => arr.getD j.val 0) x := by
  subst hk
  rfl

/-- Exact equivalence between `Scheduled.terminalChecks` and
`AdditiveFri.terminalRepetitionDecision`. -/
theorem terminalChecks_iff_terminalRepetitionDecision (config : AdditiveFri.Config)
    [NeZero config.logInvRate] (hValid : config.IsValid) (hDom : FitsGhash config.logLength)
    (folds : Array (Array Ghash))
    (w : Fin ((toFoldSchedule config).numBlocks + 1) → Ghash → Ghash)
    (hFoldLast : ∀ idx : Fin (2 ^ config.logTerminalLength),
      w (Fin.last (toFoldSchedule config).numBlocks)
        (gaoMateerPoint config.logTerminalLength idx.val) =
        (folds.getD config.foldArities.length #[]).getD idx.val 0)
    (challenges : Fin (toFoldSchedule config).totalRounds → Ghash) (c : Ghash) :
    (terminalChecks gaoMateerBasisFn (toFoldSchedule config) w challenges c).all
        VerifierCheck.holds = true ↔
      AdditiveFri.terminalRepetitionDecision config gaoMateerTwiddle
        (folds.getD config.foldArities.length #[]) (Array.ofFn challenges) = some c := by
  let s := toFoldSchedule config
  have hdim : s.logDimension = config.logDimension := toFoldSchedule_logDimension hValid
  have hdom : s.logDomain = config.logLength := toFoldSchedule_logDomain hValid
  have htot : s.totalRounds = config.challengeCount := toFoldSchedule_totalRounds hValid
  have hterm : s.logTerm = config.logDimension - config.foldArities.sum := rfl
  have hinv : s.logInvRate = config.logInvRate := rfl
  have hrate : s.logDimension + s.logInvRate < 128 := schedule_rate_lt_ghash hValid hDom
  have _ : Fact (Fintype.card (ZMod 2) = 2) := ⟨ZMod.card 2⟩
  have _ : Fact (Nat.Prime (ringChar (ZMod 2))) := ⟨by rw [ZMod.ringChar_zmod_n]; decide⟩
  have _ : Fact (LinearIndependent (ZMod 2) gaoMateerBasis) :=
    ⟨linearIndependent_gaoMateerBasis⟩
  have _ : Fact (gaoMateerBasis 0 = 1) := ⟨gaoMateerBasis_zero⟩
  have _ : NeZero s.logInvRate := ‹NeZero config.logInvRate›
  have hpref : s.prefixWidth s.numBlocks = config.foldArities.sum :=
    toFoldSchedule_prefixWidth_last config
  have htermLen : s.logDomain - s.prefixWidth s.numBlocks = config.logTerminalLength := by
    rw [hdom, hpref]; rfl
  let termArr := folds.getD config.foldArities.length #[]
  let chArr := Array.ofFn challenges
  let termChArr := chArr.extract (config.logBatchSize + config.foldArities.sum) chArr.size
  have hsum : config.foldArities.sum ≤ config.logDimension := by
    simp only [AdditiveFri.Config.IsValid, AdditiveFri.Config.isValid, Bool.and_eq_true,
      decide_eq_true_eq] at hValid
    exact hValid.2
  have htermChSize : termChArr.size = s.logTerm := by
    simp only [termChArr, chArr, Array.size_extract, Array.size_ofFn, Nat.min_self]
    rw [show (toFoldSchedule config).totalRounds = s.totalRounds from rfl, htot, hterm]
    unfold AdditiveFri.Config.challengeCount
    omega
  have hfoldedSize :
      (AdditiveFri.foldWord gaoMateerTwiddle config.logTerminalLength termArr termChArr).size =
        2 ^ s.logInvRate := by
    rw [AdditiveFri.size_foldWord, htermChSize, hterm, hinv]
    congr 1
    unfold AdditiveFri.Config.logTerminalLength AdditiveFri.Config.logLength
    omega
  have hpt : ∀ u : Fin (2 ^ s.logInvRate),
      iteratedFoldFiber gaoMateerBasisFn (terminalPointCoords s u) (s.prefixWidth s.numBlocks)
        (terminalChallenges s challenges)
        (fun j => w (Fin.last s.numBlocks)
          (fiberPoint gaoMateerBasisFn (terminalPointCoords s u)
            (s.prefixWidth s.numBlocks) s.logTerm j)) =
      (AdditiveFri.foldWord gaoMateerTwiddle config.logTerminalLength termArr termChArr).getD
        u.val 0 := fun u => by
    have hlt_src : s.prefixWidth s.numBlocks < 128 := by
      unfold FoldSchedule.logDimension at hrate; omega
    change iteratedFoldFiber gaoMateerBasisFn (terminalPointCoords s u)
        (s.prefixWidth s.numBlocks) (terminalChallenges s challenges)
        (fun j => (fun y => w (Fin.last s.numBlocks) y.val)
          (sDomainPoint (ZMod 2) (d := 128) gaoMateerBasisFn_eq hrate
            ⟨s.prefixWidth s.numBlocks, hlt_src⟩
            (setBlock (terminalPointCoords s u) (s.prefixWidth s.numBlocks) s.logTerm j))) = _
    rw [iteratedFoldFiber_sDomainPoint (ZMod 2) (d := 128) (β' := gaoMateerBasis)
      gaoMateerBasisFn_eq hrate (terminalPointCoords s u) s.logTerm
      ⟨s.prefixWidth s.numBlocks, hlt_src⟩
      ⟨s.logDimension, by omega⟩ rfl le_rfl
      (fun y => w (Fin.last s.numBlocks) y) (terminalChallenges s challenges)]
    rw [sDomainPoint_eq_finToSDomain hrate ⟨s.logDimension, by omega⟩
      (by have := NeZero.pos s.logInvRate; dsimp only; omega) (terminalPointCoords s u)]
    have hdiv : (⟨bitsToNat (terminalPointCoords s u) / 2 ^ s.logDimension, by
        rw [bitsToNat_terminalPointCoords_div, Nat.add_sub_cancel_left]; exact u.isLt⟩ :
        Fin (2 ^ (s.logDimension + s.logInvRate - s.logDimension))) =
      Fin.cast (congrArg (2 ^ ·) (Nat.add_sub_cancel_left s.logDimension s.logInvRate).symm) u := by
      apply Fin.ext; simp [bitsToNat_terminalPointCoords_div]
    rw [hdiv]
    have hterm_ch : terminalChallenges s challenges =
        fun j : Fin s.logTerm => termChArr.getD j.val 0 := by
      funext j
      simp only [terminalChallenges, termChArr, chArr, Array.getD_eq_getD_getElem?,
        Array.getElem?_extract, Array.getElem?_ofFn, Array.size_ofFn]
      have hj1 : j.val < s.totalRounds - (config.logBatchSize + config.foldArities.sum) := by
        have hj : j.val < config.logDimension - config.foldArities.sum := j.isLt
        rw [htot]; unfold AdditiveFri.Config.challengeCount; omega
      have hj2 : config.logBatchSize + config.foldArities.sum + j.val < s.totalRounds := by
        have hj : j.val < config.logDimension - config.foldArities.sum := j.isLt
        rw [htot]; unfold AdditiveFri.Config.challengeCount; omega
      change challenges _ =
        (if j.val < min s.totalRounds s.totalRounds -
              (config.logBatchSize + config.foldArities.sum) then
          if h : config.logBatchSize + config.foldArities.sum + j.val < s.totalRounds then
            some (challenges ⟨config.logBatchSize + config.foldArities.sum + j.val, h⟩)
          else none
        else none).getD 0
      rw [Nat.min_self, ite_eq_left hj1, dite_eq_left hj2, Option.getD_some]
      congr 1; apply Fin.ext; simp [hpref]; rfl
    rw [hterm_ch]
    rw [iteratedFold_congr_steps hrate ⟨s.prefixWidth s.numBlocks, hlt_src⟩ htermChSize.symm
      ⟨s.logDimension, by omega⟩ rfl (by rw [htermChSize]; rfl) le_rfl]
    have hfold_eq := iteratedFold_finToSDomain_eq_getD_foldWord (dim := s.logDimension)
      (invRate := s.logInvRate) hrate ⟨s.prefixWidth s.numBlocks, hlt_src⟩
      (by unfold FoldSchedule.logDimension; dsimp only; omega)
      (fun y => w (Fin.last s.numBlocks) y) termArr termChArr
      (fun idx => by
        rw [finToSDomain_val_eq_gaoMateerPoint]
        have hidx := hFoldLast (Fin.cast (congrArg (2 ^ ·) htermLen) idx)
        simpa only [Fin.val_cast, htermLen] using hidx)
      ⟨s.logDimension, by omega⟩ (by rw [htermChSize]; rfl) le_rfl
      (Fin.cast (congrArg (2 ^ ·) (Nat.add_sub_cancel_left s.logDimension s.logInvRate).symm) u)
    simpa only [Fin.val_cast, htermLen] using hfold_eq
  rw [AdditiveFri.terminalRepetitionDecision, AdditiveFri.checkRepetitionWord_eq_some_iff]
  change (terminalChecks gaoMateerBasisFn s w challenges c).all VerifierCheck.holds = true ↔ _
  rw [List.all_eq_true]
  simp only [terminalChecks, List.mem_map, List.mem_finRange, true_and, forall_exists_index,
    forall_apply_eq_imp_iff]
  have hbeq : ∀ x y : Ghash, (@BEq.beq Ghash instBEqOfDecidableEq x y = true) ↔ x = y := by
    intro x y; simp [BEq.beq]
  simp only [hbeq, hpt]
  generalize AdditiveFri.foldWord gaoMateerTwiddle config.logTerminalLength termArr termChArr = fw
    at hfoldedSize ⊢
  constructor
  · intro hAll
    have h0 : 0 < fw.size := by rw [hfoldedSize]; exact Nat.two_pow_pos _
    refine ⟨?_, ?_⟩
    · rw [Array.getElem?_eq_getElem h0, Option.some.injEq]
      have hu0 := hAll ⟨0, Nat.two_pow_pos _⟩
      rwa [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem h0, Option.getD_some] at hu0
    · intro sym hsym
      obtain ⟨i, hi, rfl⟩ := Array.mem_iff_getElem.mp hsym
      have hi' : i < 2 ^ s.logInvRate := by rwa [← hfoldedSize]
      have hui := hAll ⟨i, hi'⟩
      rwa [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hi, Option.getD_some] at hui
  · rintro ⟨_, hAll⟩ u
    have hu : u.val < fw.size := by rw [hfoldedSize]; exact u.isLt
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hu, Option.getD_some]
    exact hAll _ (Array.getElem_mem hu)

/-- Exact agreement between `Scheduled.iteratedFoldFiber` on block `b` and
`AdditiveFri.foldWord` on the committed word `folds[b]`. -/
theorem blockFold_eq_getD_foldWord (config : AdditiveFri.Config)
    [NeZero config.logInvRate] (hValid : config.IsValid) (hDom : FitsGhash config.logLength)
    (folds : Array (Array Ghash))
    (w : Fin ((toFoldSchedule config).numBlocks + 1) → Ghash → Ghash)
    (hFold : ∀ (j : Fin ((toFoldSchedule config).numBlocks + 1))
        (idx : Fin (2 ^ (config.logLength - (toFoldSchedule config).prefixWidth j.val))),
      w j (gaoMateerPoint (config.logLength - (toFoldSchedule config).prefixWidth j.val) idx.val) =
        (folds.getD j.val #[]).getD idx.val 0)
    (challenges : Fin (toFoldSchedule config).totalRounds → Ghash)
    (v : Fin (toFoldSchedule config).logDomain → Fin 2)
    (b : Fin (toFoldSchedule config).numBlocks) :
    let s := toFoldSchedule config
    let blkCh := (Array.ofFn challenges).extract (config.logBatchSize + s.prefixWidth b.val)
      (config.logBatchSize + s.prefixWidth b.val + s.blockWidth b.val)
    iteratedFoldFiber gaoMateerBasisFn v (s.prefixWidth b.val)
      (scheduledBlockChallenges s challenges b)
      (fun u => w b.castSucc (fiberPoint gaoMateerBasisFn v (s.prefixWidth b.val)
        (s.blockWidth b.val) u)) =
      (AdditiveFri.foldWord gaoMateerTwiddle (config.logLength - s.prefixWidth b.val)
        (folds.getD b.val #[]) blkCh).getD (bitsToNat v / 2 ^ s.prefixWidth (b.val + 1)) 0 := by
  let s := toFoldSchedule config
  have hdom : s.logDomain = config.logLength := toFoldSchedule_logDomain hValid
  have hlb : s.logBatchSize = config.logBatchSize := rfl
  have hrate : s.logDimension + s.logInvRate < 128 := schedule_rate_lt_ghash hValid hDom
  have _ : Fact (Fintype.card (ZMod 2) = 2) := ⟨ZMod.card 2⟩
  have _ : Fact (Nat.Prime (ringChar (ZMod 2))) := ⟨by rw [ZMod.ringChar_zmod_n]; decide⟩
  have _ : Fact (LinearIndependent (ZMod 2) gaoMateerBasis) :=
    ⟨linearIndependent_gaoMateerBasis⟩
  have _ : Fact (gaoMateerBasis 0 = 1) := ⟨gaoMateerBasis_zero⟩
  have _ : NeZero s.logInvRate := ‹NeZero config.logInvRate›
  have hsucc_le : s.prefixWidth (b.val + 1) ≤ s.logDimension :=
    s.prefixWidth_succ_le_logDimension b.isLt
  have hblk_le :
      config.logBatchSize + s.prefixWidth b.val + s.blockWidth b.val ≤ s.totalRounds := by
    dsimp [FoldSchedule.prefixWidth] at hsucc_le
    unfold FoldSchedule.totalRounds; rw [hlb]; omega
  let blkCh := (Array.ofFn challenges).extract (config.logBatchSize + s.prefixWidth b.val)
    (config.logBatchSize + s.prefixWidth b.val + s.blockWidth b.val)
  have hblk_size : blkCh.size = s.blockWidth b.val := by
    simp only [blkCh, Array.size_extract, Array.size_ofFn]
    rw [show (toFoldSchedule config).totalRounds = s.totalRounds from rfl]
    omega
  have hch : scheduledBlockChallenges s challenges b =
      fun j : Fin (s.blockWidth b.val) => blkCh.getD j.val 0 := by
    funext j
    simp only [scheduledBlockChallenges, blkCh, Array.getD_eq_getD_getElem?,
      Array.getElem?_extract, Array.getElem?_ofFn, Array.size_ofFn]
    change challenges _ =
      (if j.val < min (config.logBatchSize + s.prefixWidth b.val + s.blockWidth b.val)
          s.totalRounds - (config.logBatchSize + s.prefixWidth b.val) then
        if h : config.logBatchSize + s.prefixWidth b.val + j.val < s.totalRounds then
          some (challenges ⟨config.logBatchSize + s.prefixWidth b.val + j.val, h⟩)
        else none
      else none).getD 0
    have hj1 : j.val < min (config.logBatchSize + s.prefixWidth b.val + s.blockWidth b.val)
        s.totalRounds - (config.logBatchSize + s.prefixWidth b.val) := by
      have := j.isLt; omega
    have hj2 : config.logBatchSize + s.prefixWidth b.val + j.val < s.totalRounds := by
      have := j.isLt; omega
    rw [ite_eq_left hj1, dite_eq_left hj2, Option.getD_some]
    rfl
  have hlt_src : s.prefixWidth b.val < 128 := by
    dsimp [FoldSchedule.prefixWidth] at hsucc_le; omega
  change iteratedFoldFiber gaoMateerBasisFn v (s.prefixWidth b.val)
      (scheduledBlockChallenges s challenges b)
      (fun u => (fun y => w b.castSucc y.val)
        (sDomainPoint (ZMod 2) (d := 128) gaoMateerBasisFn_eq hrate
          ⟨s.prefixWidth b.val, hlt_src⟩
          (setBlock v (s.prefixWidth b.val) (s.blockWidth b.val) u))) =
    (AdditiveFri.foldWord gaoMateerTwiddle (config.logLength - s.prefixWidth b.val)
      (folds.getD b.val #[]) blkCh).getD (bitsToNat v / 2 ^ s.prefixWidth (b.val + 1)) 0
  rw [iteratedFoldFiber_sDomainPoint (ZMod 2) (d := 128) (β' := gaoMateerBasis)
    gaoMateerBasisFn_eq hrate v (s.blockWidth b.val)
    ⟨s.prefixWidth b.val, hlt_src⟩
    ⟨s.prefixWidth (b.val + 1), by omega⟩ rfl hsucc_le
    (fun y => w b.castSucc y) (scheduledBlockChallenges s challenges b)]
  rw [sDomainPoint_eq_finToSDomain hrate ⟨s.prefixWidth (b.val + 1), by omega⟩
    (by have := NeZero.pos s.logInvRate; dsimp only; omega) v, hch]
  rw [iteratedFold_congr_steps hrate ⟨s.prefixWidth b.val, hlt_src⟩ hblk_size.symm
    ⟨s.prefixWidth (b.val + 1), by omega⟩ rfl (by rw [hblk_size]; rfl) hsucc_le]
  have hfold_eq := iteratedFold_finToSDomain_eq_getD_foldWord (dim := s.logDimension)
    (invRate := s.logInvRate) hrate
    ⟨s.prefixWidth b.val, hlt_src⟩
    (by dsimp [FoldSchedule.prefixWidth] at hsucc_le ⊢; omega)
    (fun y => w b.castSucc y) (folds.getD b.val #[]) blkCh
    (fun idx => by
      rw [finToSDomain_val_eq_gaoMateerPoint]
      have hsub : s.logDimension + s.logInvRate - s.prefixWidth b.val =
          config.logLength - (toFoldSchedule config).prefixWidth b.castSucc.val :=
        congrArg (· - s.prefixWidth b.val) hdom
      have hidx := hFold b.castSucc (Fin.cast (congrArg (2 ^ ·) hsub) idx)
      simpa only [Fin.val_cast, Fin.val_castSucc, hsub] using hidx)
    ⟨s.prefixWidth (b.val + 1), by omega⟩ (by rw [hblk_size]; rfl) hsucc_le
    ⟨bitsToNat v / 2 ^ s.prefixWidth (b.val + 1), by
      have hv := bitsToNat_lt v
      rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← Nat.pow_add,
        Nat.sub_add_cancel (by have := NeZero.pos s.logInvRate; dsimp only; omega)]
      exact hv⟩
  simpa only [hdom] using hfold_eq

end Binius.Binius64.Opening
