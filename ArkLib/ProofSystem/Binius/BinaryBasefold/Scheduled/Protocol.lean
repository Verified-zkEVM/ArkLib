/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen, Quang Dao, Alexander Hicks
-/
module

public import ArkLib.ProofSystem.Binius.BinaryBasefold.Protocol
public import ArkLib.ProofSystem.Binius.BinaryBasefold.Scheduled.Schedule

/-!
# Generalized Binary Basefold with variable fold widths and interleaved initial words

This module writes the generalized single-oracle Binary Basefold protocol in ArkLib's `protocol`
notation (`ArkLib.Interactive.Choreo.Notation`) for an arbitrary `FoldSchedule`:

1. **Initial lane-fold block (`laneFoldBlock`):** runs `s.logBatchSize` Sum-check rounds on the
   general multiplier table `A : ℕ → L`, then commits the lane-folded level-`0` word `f⁽⁰⁾`.
2. **Variable-width commitment blocks (`scheduledCommitBlock`):** for each `b < s.numBlocks`, runs
   `s.blockWidth b` Sum-check rounds and commits the folded word `f⁽ᵇ⁺¹⁾` at FRI level
   `s.prefixWidth (b + 1)`.
3. **Terminal block (`terminalBlock`):** runs `s.logTerm` final Sum-check rounds and sends the
   final scalar `c = f⁽ℓ⁾(0, …, 0)` in the clear.
4. **Closing steps (`scheduledClosingSteps`):** checks the final claim
   `s' = foldCoeffs s.totalRounds r' A 0 * c`, checks that folding the terminal committed word
   `f⁽ᵏ⁾` on every `2 ^ s.logTerm` fiber yields the constant repetition word `c`, samples `γ`
   query points, and verifies the lane fold and every variable-width block fold.

Every definition in this file is computable.

## Main definitions

* `Binius.BinaryBasefold.Scheduled.interleavedSlot`, `scheduledHistorySlot`: oracle slots for
  the initial interleaved word and the growing history of folded words.
* `Binius.BinaryBasefold.Scheduled.scheduledProtocolSpec`: the `OracleProtocolSpec` of
  generalized Binary Basefold for `FoldSchedule`.
* `Binius.BinaryBasefold.Scheduled.laneFoldBlock`, `scheduledCommitBlock`, `terminalBlock`,
  `scheduledClosingSteps`, `scheduledBasefold`: the `protocol` blocks.
* `Binius.BinaryBasefold.Scheduled.terminalChecks`, `scheduledQueryChecks`: deterministic check
  lists matching the terminal repetition check and query phase.

## Main statements

* `Binius.BinaryBasefold.Scheduled.laneFoldBlock_eq_repeatUp`,
  `Binius.BinaryBasefold.Scheduled.scheduledCommitBlock_eq_repeatUp`,
  `Binius.BinaryBasefold.Scheduled.terminalBlock_eq_repeatUp`,
  `Binius.BinaryBasefold.Scheduled.scheduledBasefold_eq_repeatUp`: `repeatUp` expansions by `rfl`.
* `Binius.BinaryBasefold.Scheduled.eval_terminalPhase`,
  `Binius.BinaryBasefold.Scheduled.eval_scheduledQueryPhase`,
  `Binius.BinaryBasefold.Scheduled.eval_scheduledClosingSteps`: exact evaluation of the terminal
  repetition check, query phase, and closing steps.

## References

* [Diamond, B. E., and Posen, J., *Polylogarithmic Proofs for Multilinears over Binary
  Towers*][DP24], Construction 4.12.

Parts of this file were produced with Antigravity, Claude, and Codex.
-/

@[expose] public section

namespace Binius.BinaryBasefold.Scheduled

open Interactive Interactive.Choreo PFunctor
open Binius.BinaryBasefold
open Sumcheck (Input)
open Fri (wordSlot)
open scoped Interactive.Choreo.ProtocolNotation

/-! ### Oracle slots and handles -/

section Oracles

variable (L : Type)

/-- The initial interleaved input word `L → Fin (2 ^ b) → L`, queried pointwise at `x : L`
returning all `2 ^ b` lane values. -/
@[reducible]
def interleavedSlot (b : ℕ) : OracleSlot :=
  ⟨L → Fin (2 ^ b) → L, OracleInterface.instFunction⟩

/-- Oracle interface for the initial interleaved word together with `i + 1` committed folded words
`f⁽⁰⁾, …, f⁽ⁱ⁾`. A query `Sum.inl x` reads all `2 ^ b` lanes at `x`; `Sum.inr (j, x)` reads word
`j` at `x`. -/
@[reducible]
def scheduledHistoryInterface (b i : ℕ) :
    OracleInterface ((L → Fin (2 ^ b) → L) × (Fin (i + 1) → L → L)) where
  Query := L ⊕ (Fin (i + 1) × L)
  spec := fun
    | .inl _ => Fin (2 ^ b) → L
    | .inr _ => L
  answer d
    | .inl x => d.1 x
    | .inr (j, x) => d.2 j x

/-- Oracle slot for the interleaved input word paired with `i + 1` folded words. -/
@[reducible]
def scheduledHistorySlot (b i : ℕ) : OracleSlot :=
  ⟨(L → Fin (2 ^ b) → L) × (Fin (i + 1) → L → L), scheduledHistoryInterface L b i⟩

variable {L}

/-- Pair the initial interleaved word `w₀` with the first committed folded word `g = f⁽⁰⁾`. -/
def initScheduledHistory {c₀ c : OracleScope} [PrefixOf c₀ c] {b : ℕ}
    (w₀ : OracleHandle c₀ (interleavedSlot L b)) (g : OracleHandle c (wordSlot L)) :
    OracleHandle c (scheduledHistorySlot L b 0) where
  f d := ((OracleMap.weaken (c := c) w₀).f d, fun _ => g.f d)
  impl.toFun
    | .inl x => (OracleMap.weaken (c := c) w₀).impl x
    | .inr (_, x) => g.impl x
  law d q := by
    rcases q with x | ⟨j, x⟩
    · exact (OracleMap.weaken (c := c) w₀).law d x
    · exact g.law d x

/-- Append a newly committed folded word `g` to the scheduled history of `i + 1` folded words. -/
def appendScheduledWord {c₀ c : OracleScope} [PrefixOf c₀ c] {b i : ℕ}
    (h : OracleHandle c₀ (scheduledHistorySlot L b i)) (g : OracleHandle c (wordSlot L)) :
    OracleHandle c (scheduledHistorySlot L b (i + 1)) where
  f d := (((OracleMap.weaken (c := c) h).f d).1,
    Fin.snoc (α := fun _ => L → L) (((OracleMap.weaken (c := c) h).f d).2) (g.f d))
  impl.toFun
    | .inl x => (OracleMap.weaken (c := c) h).impl (.inl x)
    | .inr (j, x) =>
      if hj : (j : ℕ) < i + 1 then
        (OracleMap.weaken (c := c) h).impl (.inr (⟨j, hj⟩, x))
      else g.impl x
  law d q := by
    rcases q with x | ⟨j, x⟩
    · exact (OracleMap.weaken (c := c) h).law d (.inl x)
    · by_cases hj : (j : ℕ) < i + 1
      · refine (congrArg _ (dite_eq_left hj)).trans
          (((OracleMap.weaken (c := c) h).law d (.inr (⟨j, hj⟩, x))).trans ?_)
        change ((OracleMap.weaken (c := c) h).f d).2 ⟨j, hj⟩ x =
          Fin.snoc (α := fun _ => L → L) _ _ (Fin.castSucc ⟨j, hj⟩) x
        rw [Fin.snoc_castSucc]
      · refine (congrArg _ (dite_eq_right hj)).trans ((g.law d x).trans ?_)
        have hlast : j = Fin.last (i + 1) := Fin.ext (by rw [Fin.val_last]; have := j.isLt; omega)
        subst hlast
        change g.f d x = Fin.snoc (α := fun _ => L → L) _ _ (Fin.last (i + 1)) x
        rw [Fin.snoc_last]

/-- Query all `2 ^ b` lanes of the initial interleaved word at point `x`. -/
def readInitLanes {c₀ c : OracleScope} [PrefixOf c₀ c] {b i : ℕ}
    (h : OracleHandle c₀ (scheduledHistorySlot L b i)) (x : L) :
    VerifierComp c (Fin (2 ^ b) → L) :=
  VerifierComp.query h (.inl x)

/-- Query folded word `j` at all `m` points `pts`. -/
def readFoldedWord {c₀ c : OracleScope} [PrefixOf c₀ c] {b i m : ℕ}
    (h : OracleHandle c₀ (scheduledHistorySlot L b i)) (j : Fin (i + 1)) (pts : Fin m → L) :
    VerifierComp c (Fin m → L) :=
  VerifierComp.ofFn m fun t => VerifierComp.query h (.inr (j, pts t))

/-- `readInitLanes` evaluates with no checks and returns `d.1 x`. -/
@[simp]
theorem eval_readInitLanes {c₀ c : OracleScope} [inst : PrefixOf c₀ c] {b i : ℕ}
    (h : OracleHandle c₀ (scheduledHistorySlot L b i)) (x : L) (d : c.bundle.Data) :
    (readInitLanes h x : VerifierComp c (Fin (2 ^ b) → L)).eval d =
      ([], (h.f (inst.map.f d)).1 x) :=
  rfl

/-- `readFoldedWord` evaluates with no checks and returns `fun u => d.2 j (pts u)`. -/
@[simp]
theorem eval_readFoldedWord {c₀ c : OracleScope} [inst : PrefixOf c₀ c] {b i m : ℕ}
    (h : OracleHandle c₀ (scheduledHistorySlot L b i)) (j : Fin (i + 1)) (pts : Fin m → L)
    (d : c.bundle.Data) :
    (readFoldedWord h j pts : VerifierComp c (Fin m → L)).eval d =
      ([], fun u => (h.f (inst.map.f d)).2 j (pts u)) :=
  VerifierComp.eval_ofFn_of_checks_eq_nil d _ _ fun _ => rfl

end Oracles

/-! ### Protocol specifications -/

section Specs

variable (L : Type) [Field L]

/-- Protocol spec of `laneFoldBlock`: `s.logBatchSize` Sum-check rounds, then word `f⁽⁰⁾`. -/
abbrev laneFoldProtocolSpec (s : FoldSchedule) : OracleProtocolSpec :=
  blockProtocolSpec L s.logBatchSize

/-- Protocol spec of generalized Binary Basefold for `s : FoldSchedule`:
lane-fold block, `s.numBlocks` variable-width commitment blocks, terminal block, and queries. -/
abbrev scheduledProtocolSpec (s : FoldSchedule) : OracleProtocolSpec :=
  FreeM.append (laneFoldProtocolSpec L s) fun _ =>
    repeatProtocolSpec (fun b => blockProtocolSpec L (s.blockWidth b)) s.numBlocks
      (FreeM.append (finalProtocolSpec L s.logTerm) fun _ =>
        queryProtocolSpec s.logDomain s.queryCount)

end Specs

/-! ### Protocol blocks -/

section Protocol

variable {L : Type} [Field L] [DecidableEq L] (β : ℕ → L) (s : FoldSchedule)

/-- Tail of `laneFoldBlock`: commits the lane-folded level-`0` word `f⁽⁰⁾`. -/
def laneFoldTail :
    OracleScript (L × (Fin s.logBatchSize → L)) (interleavedSlot L s.logBatchSize).bundle
      (L × (Fin s.logBatchSize → L)) (scheduledHistorySlot L s.logBatchSize 0).bundle
      (OracleProtocolSpec.oracle (L → L) OracleInterface.instFunction OracleProtocolSpec.done)
      (Input L 1 s.totalRounds) (Input L 1 s.totalRounds) :=
  protocol
    input (claim, r'), oracles w₀, witness t
    prover sends oracle g : L → L := scheduledHonestWord β s t (i := 0) r'
    output (claim, r'), oracles initScheduledHistory w₀ g

/-- **Stage 1 (`laneFoldBlock`)**: runs `s.logBatchSize` Sum-check rounds on `A`, then commits the
lane-folded level-`0` word `f⁽⁰⁾ = scheduledHonestWord β s t r_lane`. -/
def laneFoldBlock (A : ℕ → L) :
    OracleScript (L × (Fin 0 → L)) (interleavedSlot L s.logBatchSize).bundle
      (L × (Fin s.logBatchSize → L)) (scheduledHistorySlot L s.logBatchSize 0).bundle
      (laneFoldProtocolSpec L s) (Input L 1 s.totalRounds) (Input L 1 s.totalRounds) :=
  protocol
    input x
    repeat j < s.logBatchSize from x, statement (L × (Fin j → L)),
        oracles (interleavedSlot L s.logBatchSize).bundle
      run sumcheckRoundTable (ℓ := s.totalRounds) A j
    run laneFoldTail β s

/-- `repeatUp` expansion of `laneFoldBlock`. -/
theorem laneFoldBlock_eq_repeatUp (A : ℕ → L) :
    laneFoldBlock β s A = fun x =>
      Choreo.repeatUp (m := .oracle) (T := fun j => L × (Fin j → L))
        (B := fun _ => (interleavedSlot L s.logBatchSize).bundle)
        (W := fun _ => Input L 1 s.totalRounds) (p := fun _ => roundProtocolSpec L)
        s.logBatchSize (fun j y => sumcheckRoundTable (ℓ := s.totalRounds) A j y)
        (laneFoldTail β s) x :=
  rfl

/-- Tail of `scheduledCommitBlock`: commits the folded word `f⁽ᵇ⁺¹⁾` after block `b`. -/
def scheduledCommitTail (b : ℕ) :
    OracleScript (L × (Fin (s.logBatchSize + s.prefixWidth b + s.blockWidth b) → L))
      (scheduledHistorySlot L s.logBatchSize b).bundle
      (L × (Fin (s.logBatchSize + s.prefixWidth (b + 1)) → L))
      (scheduledHistorySlot L s.logBatchSize (b + 1)).bundle
      (OracleProtocolSpec.oracle (L → L) OracleInterface.instFunction OracleProtocolSpec.done)
      (Input L 1 s.totalRounds) (Input L 1 s.totalRounds) :=
  let hcast : s.logBatchSize + s.prefixWidth (b + 1) =
      s.logBatchSize + s.prefixWidth b + s.blockWidth b :=
    (Nat.add_assoc _ _ _).symm
  protocol
    input (claim, r'), oracles h, witness t
    prover sends oracle g : L → L :=
      scheduledHonestWord β s t (i := s.prefixWidth (b + 1)) (r' ∘ Fin.cast hcast)
    output (claim, r' ∘ Fin.cast hcast), oracles appendScheduledWord h g

/-- **Stage 2 (`scheduledCommitBlock`)**: block `b` runs `s.blockWidth b` Sum-check rounds and
commits the folded word `f⁽ᵇ⁺¹⁾` at FRI depth `s.prefixWidth (b + 1)`. -/
def scheduledCommitBlock (A : ℕ → L) (b : ℕ) :
    OracleScript (L × (Fin (s.logBatchSize + s.prefixWidth b) → L))
      (scheduledHistorySlot L s.logBatchSize b).bundle
      (L × (Fin (s.logBatchSize + s.prefixWidth (b + 1)) → L))
      (scheduledHistorySlot L s.logBatchSize (b + 1)).bundle
      (blockProtocolSpec L (s.blockWidth b))
      (Input L 1 s.totalRounds) (Input L 1 s.totalRounds) :=
  protocol
    input x
    repeat j < s.blockWidth b from x,
        statement (L × (Fin (s.logBatchSize + s.prefixWidth b + j) → L)),
        oracles (scheduledHistorySlot L s.logBatchSize b).bundle
      run sumcheckRoundTable (ℓ := s.totalRounds) A (s.logBatchSize + s.prefixWidth b + j)
    run scheduledCommitTail β s b

/-- `repeatUp` expansion of `scheduledCommitBlock`. -/
theorem scheduledCommitBlock_eq_repeatUp (A : ℕ → L) (b : ℕ) :
    scheduledCommitBlock β s A b = fun x =>
      Choreo.repeatUp (m := .oracle)
        (T := fun j => L × (Fin (s.logBatchSize + s.prefixWidth b + j) → L))
        (B := fun _ => (scheduledHistorySlot L s.logBatchSize b).bundle)
        (W := fun _ => Input L 1 s.totalRounds) (p := fun _ => roundProtocolSpec L)
        (s.blockWidth b)
        (fun j y => sumcheckRoundTable (ℓ := s.totalRounds) A
          (s.logBatchSize + s.prefixWidth b + j) y)
        (scheduledCommitTail β s b) x :=
  rfl

/-- Tail of `terminalBlock`: sends the final folded scalar `c = f⁽ℓ⁾(0, …, 0)` in the clear. -/
def terminalTail :
    OracleScript (L × (Fin (s.logBatchSize + s.prefixWidth s.numBlocks + s.logTerm) → L))
      (scheduledHistorySlot L s.logBatchSize s.numBlocks).bundle
      (L × (Fin s.totalRounds → L) × L)
      (scheduledHistorySlot L s.logBatchSize s.numBlocks).bundle
      (OracleProtocolSpec.message L fun _ => OracleProtocolSpec.done)
      (Input L 1 s.totalRounds) (Input L 1 s.totalRounds) :=
  let hcast : s.totalRounds = s.logBatchSize + s.prefixWidth s.numBlocks + s.logTerm :=
    (Nat.add_assoc _ _ _).symm
  protocol
    input (claim, r'), oracles h, witness t
    prover sends c : L :=
      scheduledHonestWord β s t (i := s.logDimension) (r' ∘ Fin.cast hcast) 0
    output (claim, r' ∘ Fin.cast hcast, c), oracles h

/-- **Stage 3 (`terminalBlock`)**: runs `s.logTerm` final Sum-check rounds on the terminal word
and sends `c = f⁽ℓ⁾(0, …, 0)` in the clear. -/
def terminalBlock (A : ℕ → L) :
    OracleScript (L × (Fin (s.logBatchSize + s.prefixWidth s.numBlocks) → L))
      (scheduledHistorySlot L s.logBatchSize s.numBlocks).bundle
      (L × (Fin s.totalRounds → L) × L)
      (scheduledHistorySlot L s.logBatchSize s.numBlocks).bundle
      (finalProtocolSpec L s.logTerm)
      (Input L 1 s.totalRounds) (Input L 1 s.totalRounds) :=
  protocol
    input x
    repeat j < s.logTerm from x,
        statement (L × (Fin (s.logBatchSize + s.prefixWidth s.numBlocks + j) → L)),
        oracles (scheduledHistorySlot L s.logBatchSize s.numBlocks).bundle
      run sumcheckRoundTable (ℓ := s.totalRounds) A
        (s.logBatchSize + s.prefixWidth s.numBlocks + j)
    run terminalTail β s

/-- `repeatUp` expansion of `terminalBlock`. -/
theorem terminalBlock_eq_repeatUp (A : ℕ → L) :
    terminalBlock β s A = fun x =>
      Choreo.repeatUp (m := .oracle)
        (T := fun j => L × (Fin (s.logBatchSize + s.prefixWidth s.numBlocks + j) → L))
        (B := fun _ => (scheduledHistorySlot L s.logBatchSize s.numBlocks).bundle)
        (W := fun _ => Input L 1 s.totalRounds) (p := fun _ => roundProtocolSpec L)
        s.logTerm
        (fun j y => sumcheckRoundTable (ℓ := s.totalRounds) A
          (s.logBatchSize + s.prefixWidth s.numBlocks + j) y)
        (terminalTail β s) x :=
  rfl

/-! ### Challenge slicing, terminal repetition check, and query phase -/

/-- The `s.logBatchSize` lane challenges at the start of `r'`. -/
def laneChallenges (r' : Fin s.totalRounds → L) : Fin s.logBatchSize → L :=
  fun j => r' ⟨j.val, by unfold FoldSchedule.totalRounds; omega⟩

/-- The `s.blockWidth b` challenges for committed FRI block `b < s.numBlocks`. -/
def scheduledBlockChallenges (r' : Fin s.totalRounds → L) (b : Fin s.numBlocks) :
    Fin (s.blockWidth b) → L :=
  fun j => r' ⟨s.logBatchSize + s.prefixWidth b + j.val, by
    have hle := s.prefixWidth_succ_le_logDimension b.isLt
    dsimp only [FoldSchedule.prefixWidth] at hle
    unfold FoldSchedule.totalRounds
    omega⟩

/-- The `s.logTerm` terminal challenges at the end of `r'`. -/
def terminalChallenges (r' : Fin s.totalRounds → L) : Fin s.logTerm → L :=
  fun j => r' ⟨s.logBatchSize + s.prefixWidth s.numBlocks + j.val, by
    unfold FoldSchedule.totalRounds FoldSchedule.logDimension
    omega⟩

/-- Coordinate vector of point `u : Fin (2 ^ s.logInvRate)` in the terminal domain
`S⁽logDimension⁾`, padded with zeros below `s.logDimension`. -/
def terminalPointCoords (u : Fin (2 ^ s.logInvRate)) : Fin s.logDomain → Fin 2 :=
  fun k => if s.logDimension ≤ k.val then
    (if u.val.testBit (k.val - s.logDimension) then 1 else 0) else 0

/-- **Terminal repetition check**: reads the last committed word `f⁽ᵏ⁾` on every `2 ^ s.logTerm`
fiber over `S⁽logDimension⁾`, folds each fiber by `terminalChallenges s r'`, and checks that
every point equals `c`. -/
def terminalPhase {σ₀ σ : OracleScope} [PrefixOf σ₀ σ]
    (h : OracleHandle σ₀ (scheduledHistorySlot L s.logBatchSize s.numBlocks))
    (r' : Fin s.totalRounds → L) (c : L) : VerifierComp σ Unit := do
  for u in List.finRange (2 ^ s.logInvRate) do
    let v := terminalPointCoords s u
    let ys ← readFoldedWord h (Fin.last s.numBlocks)
      (fiberPoint β v (s.prefixWidth s.numBlocks) s.logTerm)
    let folded := iteratedFoldFiber β v (s.prefixWidth s.numBlocks)
      (terminalChallenges s r') ys
    VerifierComp.check "terminal" (folded == c)

/-- Deterministic check list of `terminalPhase` on the folded words `w`. -/
def terminalChecks (w : Fin (s.numBlocks + 1) → L → L) (r' : Fin s.totalRounds → L) (c : L) :
    List VerifierCheck :=
  (List.finRange (2 ^ s.logInvRate)).map fun u =>
    let v := terminalPointCoords s u
    let folded := iteratedFoldFiber β v (s.prefixWidth s.numBlocks) (terminalChallenges s r')
      fun idx => w (Fin.last s.numBlocks)
        (fiberPoint β v (s.prefixWidth s.numBlocks) s.logTerm idx)
    ⟨"terminal", folded == c⟩

/-- **Checks of `terminalPhase`**: one `"terminal"` check per point of `S⁽logDimension⁾`. -/
theorem eval_terminalPhase {σ₀ σ : OracleScope} [inst : PrefixOf σ₀ σ]
    (h : OracleHandle σ₀ (scheduledHistorySlot L s.logBatchSize s.numBlocks))
    (r' : Fin s.totalRounds → L) (c : L) (d : σ.bundle.Data) :
    (terminalPhase β s h r' c : VerifierComp σ Unit).eval d =
      (terminalChecks β s (h.f (inst.map.f d)).2 r' c, ()) := by
  simp only [terminalPhase, terminalChecks, bind_pure_comp, id_map', List.mem_finRange,
    VerifierComp.eval_monadBind, eval_readFoldedWord, VerifierComp.eval_map,
    VerifierComp.eval_check, List.nil_append, implies_true, VerifierComp.eval_forIn_unit,
    ← List.map_eq_flatMap]

/-- **Query phase for a variable-width interleaved schedule**: for each query point `v`, checks
that folding the `2 ^ s.logBatchSize` lanes of `w₀` at `domainPoint β 0 v` equals `f⁽⁰⁾`, and
for each block `b < s.numBlocks` checks that folding `f⁽ᵇ⁾` on its `2 ^ (s.blockWidth b)` fiber
equals `f⁽ᵇ⁺¹⁾` at `domainPoint β (s.prefixWidth (b + 1)) v`. -/
def scheduledQueryPhase {σ₀ σ : OracleScope} [PrefixOf σ₀ σ]
    (h : OracleHandle σ₀ (scheduledHistorySlot L s.logBatchSize s.numBlocks))
    (r' : Fin s.totalRounds → L) (vs : Fin s.queryCount → Fin s.logDomain → Fin 2) :
    VerifierComp σ Unit := do
  for v in List.ofFn vs do
    let lanes ← readInitLanes h (domainPoint β 0 v)
    let w0 ← readFoldedWord h 0 (fun _ : Fin 1 => domainPoint β 0 v)
    VerifierComp.check "lane" (foldLanes s.logBatchSize (laneChallenges s r') lanes == w0 0)
    for b in List.finRange s.numBlocks do
      let depth := s.prefixWidth b
      let width := s.blockWidth b
      let ys ← readFoldedWord h b.castSucc (fiberPoint β v depth width)
      let nextVal ← readFoldedWord h b.succ (fun _ : Fin 1 => domainPoint β (depth + width) v)
      let folded := iteratedFoldFiber β v depth (scheduledBlockChallenges s r' b) ys
      VerifierComp.check "consistency" (folded == nextVal 0)

/-- Deterministic check list of `scheduledQueryPhase` for one query point `v`. -/
def scheduledQueryChecks (w₀ : L → Fin (2 ^ s.logBatchSize) → L)
    (w : Fin (s.numBlocks + 1) → L → L) (r' : Fin s.totalRounds → L)
    (v : Fin s.logDomain → Fin 2) : List VerifierCheck :=
  ⟨"lane", foldLanes s.logBatchSize (laneChallenges s r') (w₀ (domainPoint β 0 v)) ==
      w 0 (domainPoint β 0 v)⟩ ::
    (List.finRange s.numBlocks).map fun (b : Fin s.numBlocks) =>
      let depth := s.prefixWidth b
      let width := s.blockWidth b
      let folded := iteratedFoldFiber β v depth (scheduledBlockChallenges s r' b)
        fun idx => w b.castSucc (fiberPoint β v depth width idx)
      ⟨"consistency", folded == w b.succ (domainPoint β (depth + width) v)⟩

/-- **Checks of `scheduledQueryPhase`**: `scheduledQueryChecks` for each query point `vs m`. -/
theorem eval_scheduledQueryPhase {σ₀ σ : OracleScope} [inst : PrefixOf σ₀ σ]
    (h : OracleHandle σ₀ (scheduledHistorySlot L s.logBatchSize s.numBlocks))
    (r' : Fin s.totalRounds → L) (vs : Fin s.queryCount → Fin s.logDomain → Fin 2)
    (d : σ.bundle.Data) :
    (scheduledQueryPhase β s h r' vs : VerifierComp σ Unit).eval d =
      ((List.finRange s.queryCount).flatMap fun m =>
        scheduledQueryChecks β s (h.f (inst.map.f d)).1 (h.f (inst.map.f d)).2 r' (vs m), ()) := by
  simp only [scheduledQueryPhase, scheduledQueryChecks, bind_pure_comp, id_map',
    List.mem_finRange, VerifierComp.eval_monadBind, eval_readInitLanes, eval_readFoldedWord,
    VerifierComp.eval_map, VerifierComp.eval_check, List.nil_append, List.cons_append,
    implies_true, VerifierComp.eval_forIn_unit, ← List.map_eq_flatMap, List.ofFn_eq_map,
    List.flatMap_map]

/-- **Stage 4 (`scheduledClosingSteps`)**: final claim check, query-point challenge, full terminal
repetition check, and variable-width query phase. -/
def scheduledClosingSteps (A : ℕ → L) :
    OracleScript (L × (Fin s.totalRounds → L) × L)
      (scheduledHistorySlot L s.logBatchSize s.numBlocks).bundle
      Unit OracleBundle.empty
      (queryProtocolSpec s.logDomain s.queryCount)
      (Input L 1 s.totalRounds) (Input L 1 s.totalRounds) :=
  protocol
    input (claim, r', c), oracles h
    verifier checks "claim" : claim = foldCoeffs s.totalRounds r' A 0 * c
    verifier sends challenge vs : Fin s.queryCount → Fin s.logDomain → Fin 2
    verifier runs _ := terminalPhase β s h r' c
    verifier runs _ := scheduledQueryPhase β s h r' vs
    output ()

/-- **Checks of `scheduledClosingSteps`**: claim check, terminal repetition checks, and query
checks at every point `vs m`. -/
theorem eval_scheduledClosingSteps (A : ℕ → L) (claim : L) (r' : Fin s.totalRounds → L) (c : L)
    (d : (scheduledHistorySlot L s.logBatchSize s.numBlocks).bundle.Data)
    (vs : Fin s.queryCount → Fin s.logDomain → Fin 2) :
    ((scheduledClosingSteps β s A (claim, r', c)).eval d ⟨vs, ⟨⟩⟩).1 =
      ⟨"claim", decide (claim = foldCoeffs s.totalRounds r' A 0 * c)⟩ ::
        (terminalChecks β s d.2 r' c ++
          (List.finRange s.queryCount).flatMap fun m =>
            scheduledQueryChecks β s d.1 d.2 r' (vs m)) := by
  simp only [scheduledClosingSteps, withInputOracles, Choreo.eval_check, List.cons.injEq, true_and]
  change (VerifierComp.eval
    (c := OracleScope.base (scheduledHistorySlot L s.logBatchSize s.numBlocks).bundle) d
    (terminalPhase β s
      (σ₀ := OracleScope.base (scheduledHistorySlot L s.logBatchSize s.numBlocks).bundle)
      (OracleMap.id (scheduledHistorySlot L s.logBatchSize s.numBlocks).bundle) r' c >>= fun _ =>
      scheduledQueryPhase β s
        (σ₀ := OracleScope.base (scheduledHistorySlot L s.logBatchSize s.numBlocks).bundle)
        (OracleMap.id (scheduledHistorySlot L s.logBatchSize s.numBlocks).bundle) r' vs >>=
        fun _ => pure ())).1 = _
  simp only [VerifierComp.eval_monadBind, eval_terminalPhase, eval_scheduledQueryPhase,
    VerifierComp.eval_monadPure, List.append_nil]
  rfl

/-- **Generalized Binary Basefold** for an arbitrary multiplier table `A : ℕ → L` and
`s : FoldSchedule` (variable per-round fold widths, interleaved initial words, and terminal
repetition check). -/
def scheduledBasefold :
    OracleScript (L × (ℕ → L)) (interleavedSlot L s.logBatchSize).bundle
      Unit OracleBundle.empty
      (scheduledProtocolSpec L s)
      (Input L 1 s.totalRounds) (Input L 1 s.totalRounds) :=
  protocol
    input (claim, A)
    run y₀ ← fun _ => laneFoldBlock β s A (claim, ![])
    repeat b < s.numBlocks from y₀,
        statement (L × (Fin (s.logBatchSize + s.prefixWidth b) → L)),
        oracles (scheduledHistorySlot L s.logBatchSize b).bundle,
        protocol (blockProtocolSpec L (s.blockWidth b))
      run scheduledCommitBlock β s A b
    run _ ← terminalBlock β s A
    run scheduledClosingSteps β s A

/-- `repeatUp` expansion of `scheduledBasefold`. -/
theorem scheduledBasefold_eq_repeatUp :
    scheduledBasefold β s = fun (claim, A) =>
      (laneFoldBlock β s A (claim, ![])).bind fun y₀ =>
        Choreo.repeatUp (m := .oracle)
          (T := fun b => L × (Fin (s.logBatchSize + s.prefixWidth b) → L))
          (B := fun b => (scheduledHistorySlot L s.logBatchSize b).bundle)
          (W := fun _ => Input L 1 s.totalRounds)
          (p := fun b => blockProtocolSpec L (s.blockWidth b))
          s.numBlocks (fun b y => scheduledCommitBlock β s A b y)
          (fun y => (terminalBlock β s A y).bind (scheduledClosingSteps β s A)) y₀ :=
  rfl

end Protocol

end Binius.BinaryBasefold.Scheduled
