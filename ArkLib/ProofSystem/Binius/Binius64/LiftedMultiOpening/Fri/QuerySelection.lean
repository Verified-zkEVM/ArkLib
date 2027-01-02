/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen
-/
module

public import ArkLib.ProofSystem.Binius.Binius64.LiftedMultiOpening.Fri.QueryCounting

/-!
# Selecting the last noncompliant FRI block

Starting at a decodable terminal word, scan the fixed trace backwards. A compliant block
gives a decodable source word and extends the compliant suffix. Otherwise it is the last
noncompliant block, and its next word and the subsequent compliant suffix are already known.

## Main definitions

* `IndexedGaoMateerWord`
* `IndexedGaoMateerWord.word`
* `IndexedGaoMateerWord.toDecodable`
* `QueryTrace`
* `LastNoncompliantBlock`

## Main statements

* `IndexedGaoMateerWord.word_finToSDomain`
* `IndexedGaoMateerWord.close_of_mem_code`
* `QueryTrace.level_eq_add_sum`
* `LastNoncompliantBlock.source_lt_dim`
* `QueryTrace.compliant_or_last_noncompliant`

## References

* [Diamond, B. E., and Posen, J., *Polylogarithmic Proofs for Multilinears over
  Binary Towers*][DP24]

Parts of this file were produced with Antigravity, Claude, and Codex.
-/

@[expose] public section

namespace Binius.Binius64.AdditiveFri

open AdditiveNTT BinaryBasefold
open scoped Binius.Binius64

local instance : Fact (Fintype.card (ZMod 2) = 2) := ⟨ZMod.card 2⟩
local instance : Fact (Nat.Prime (ringChar (ZMod 2))) := ⟨CharP.prime_ringChar _⟩
local instance : Fact (LinearIndependent (ZMod 2) gaoMateerBasis) :=
  ⟨linearIndependent_gaoMateerBasis⟩
local instance : Fact (gaoMateerBasis 0 = 1) := ⟨gaoMateerBasis_zero⟩

/-- An oracle array of the required size at one level of a Gao–Mateer domain. -/
structure IndexedGaoMateerWord (dim invRate : Nat) where
  level : Fin 128
  level_le : level.val ≤ dim
  symbols : Array Ghash
  size_eq : symbols.size = 2 ^ (dim + invRate - level.val)

variable {dim invRate : Nat} [NeZero invRate]

/-- Interpret the array as a function on the corresponding additive domain. -/
noncomputable def IndexedGaoMateerWord.word (hDomain : dim + invRate < 128)
    (oracle : IndexedGaoMateerWord dim invRate) :
    sDomain (ZMod 2) gaoMateerBasis hDomain oracle.level → Ghash :=
  let e := sDomainFinEquiv (ZMod 2) gaoMateerBasis hDomain oracle.level
    (lt_rounds_add_rate_of_le_rounds oracle.level_le)
  fun x => oracle.symbols.getD (e x).val 0

/-- The typed word recovers the array's symbol at every ordered domain index. -/
theorem IndexedGaoMateerWord.word_finToSDomain (hDomain : dim + invRate < 128)
    (oracle : IndexedGaoMateerWord dim invRate)
    (i : Fin (2 ^ (dim + invRate - oracle.level.val))) :
    oracle.word hDomain (finToSDomain (ZMod 2) gaoMateerBasis hDomain oracle.level
      (lt_rounds_add_rate_of_le_rounds oracle.level_le) i) = oracle.symbols.getD i.val 0 := by
  let e := sDomainFinEquiv (ZMod 2) gaoMateerBasis hDomain oracle.level
    (lt_rounds_add_rate_of_le_rounds oracle.level_le)
  change oracle.symbols.getD (e (e.symm i)).val 0 = _
  rw [e.apply_symm_apply]

/-- Equip an indexed oracle with its unique-decoding hypothesis. -/
noncomputable def IndexedGaoMateerWord.toDecodable (hDomain : dim + invRate < 128)
    (oracle : IndexedGaoMateerWord dim invRate)
    (hClose : UniqueDecodingClose (ZMod 2) gaoMateerBasis (h_ℓ_add_R_rate := hDomain)
      oracle.level (oracle.word hDomain)) : GaoMateerOracle hDomain :=
  ⟨oracle.level, oracle.level_le, oracle.word hDomain, hClose⟩

/-- An exact Reed–Solomon codeword is within the unique-decoding radius of its code. -/
theorem IndexedGaoMateerWord.close_of_mem_code (hDomain : dim + invRate < 128)
    (oracle : IndexedGaoMateerWord dim invRate)
    (hExact : oracle.word hDomain ∈ code (ZMod 2) gaoMateerBasis
      (h_ℓ_add_R_rate := hDomain) oracle.level) :
    UniqueDecodingClose (ZMod 2) gaoMateerBasis (h_ℓ_add_R_rate := hDomain)
      oracle.level (oracle.word hDomain) := by
  unfold UniqueDecodingClose
  rw [Code.distFromCode_of_mem _ hExact, mul_zero]
  exact_mod_cast codeDistance_pos (ZMod 2) gaoMateerBasis (h_ℓ_add_R_rate := hDomain) oracle.level

/-- The reader and challenge slices of a well-shaped fixed trace, with no folding bad event
in the indicated committed blocks. The terminal word is the endpoint, not a reader round. -/
inductive QueryTrace (hDomain : dim + invRate < 128)
    (read : Nat → Nat → Option Ghash) (challenges : Array Ghash) :
    List Nat → Nat → Nat → IndexedGaoMateerWord dim invRate →
      IndexedGaoMateerWord dim invRate → Prop
  | nil (round consumed : Nat) (word : IndexedGaoMateerWord dim invRate) :
      QueryTrace hDomain read challenges [] round consumed word word
  | cons {arity : Nat} {rest : List Nat} {round consumed : Nat}
      {source next terminal : IndexedGaoMateerWord dim invRate}
      (hArity : 0 < arity) (hBudget : consumed + arity ≤ challenges.size)
      (hLevel : next.level.val =
        source.level.val + (challenges.extract consumed (consumed + arity)).size)
      (hRead : ∀ i, read round i = source.symbols[i]?)
      (hNoBad : ¬ FoldingBadEvent (ZMod 2) gaoMateerBasis (h_ℓ_add_R_rate := hDomain)
        source.level _ hLevel next.level_le (source.word hDomain)
        (fun j => (challenges.extract consumed (consumed + arity)).getD j.val 0))
      (tail : QueryTrace hDomain read challenges rest (round + 1) (consumed + arity)
        next terminal) :
      QueryTrace hDomain read challenges (arity :: rest) round consumed source terminal

/-- The difference between the endpoint levels is the number of scheduled folds. -/
theorem QueryTrace.level_eq_add_sum (hDomain : dim + invRate < 128)
    {read : Nat → Nat → Option Ghash} {challenges : Array Ghash} {arities : List Nat}
    {round consumed : Nat} {source terminal : IndexedGaoMateerWord dim invRate}
    (trace : QueryTrace hDomain read challenges arities round consumed source terminal) :
    terminal.level.val = source.level.val + arities.sum := by
  induction trace with
  | nil => simp
  | @cons arity rest round consumed source next terminal
      hArity hBudget hLevel hRead hNoBad tail ih =>
    rw [ih, hLevel]
    simp [Array.size_extract_of_le hBudget, Nat.add_assoc]

/-- A noncompliant block followed by a compliant suffix ending at the terminal oracle. -/
structure LastNoncompliantBlock (hDomain : dim + invRate < 128)
    (read : Nat → Nat → Option Ghash) (challenges : Array Ghash) (arities : List Nat)
    (round consumed : Nat) (initial : IndexedGaoMateerWord dim invRate)
    (terminal : GaoMateerOracle hDomain) where
  before : List Nat
  arity : Nat
  after : List Nat
  schedule_eq : arities = before ++ arity :: after
  arity_pos : 0 < arity
  source : IndexedGaoMateerWord dim invRate
  source_level_eq : source.level.val = initial.level.val + before.sum
  next : GaoMateerOracle hDomain
  blockRound : Nat
  blockConsumed : Nat
  round_eq : blockRound = round + before.length
  consumed_eq : blockConsumed = consumed + before.sum
  budget : blockConsumed + arity ≤ challenges.size
  next_level_eq : next.level.val =
    source.level.val + (challenges.extract blockConsumed (blockConsumed + arity)).size
  read_source : ∀ i, read blockRound i = source.symbols[i]?
  noncompliant : ¬ IsCompliant (ZMod 2) gaoMateerBasis (h_ℓ_add_R_rate := hDomain)
    source.level _ next_level_eq next.level_le (source.word hDomain) next.word
    (fun j => (challenges.extract blockConsumed (blockConsumed + arity)).getD j.val 0)
  no_bad : ¬ FoldingBadEvent (ZMod 2) gaoMateerBasis (h_ℓ_add_R_rate := hDomain)
    source.level _ next_level_eq next.level_le (source.word hDomain)
    (fun j => (challenges.extract blockConsumed (blockConsumed + arity)).getD j.val 0)
  suffix : CompliantQueryPath hDomain read challenges after (blockRound + 1)
    (blockConsumed + arity) next terminal

/-! ### Noncompliant block bounds -/
/-- The selected block starts strictly before the last folding level. -/
theorem LastNoncompliantBlock.source_lt_dim {hDomain : dim + invRate < 128}
    {read : Nat → Nat → Option Ghash} {challenges : Array Ghash} {arities : List Nat}
    {round consumed : Nat} {initial : IndexedGaoMateerWord dim invRate}
    {terminal : GaoMateerOracle hDomain}
    (b : LastNoncompliantBlock hDomain read challenges arities round consumed initial terminal) :
    b.source.level.val < dim := by
  have hLevel := b.next_level_eq
  rw [Array.size_extract_of_le b.budget, Nat.add_sub_cancel_left] at hLevel
  have hPos := b.arity_pos
  have hLe := b.next.level_le
  omega

private theorem compliant_path_cons (hDomain : dim + invRate < 128)
    {read : Nat → Nat → Option Ghash} {challenges : Array Ghash}
    {arity : Nat} {rest : List Nat} {round consumed : Nat}
    {source next terminal : IndexedGaoMateerWord dim invRate}
    (hBudget : consumed + arity ≤ challenges.size)
    (hLevel : next.level.val = source.level.val +
      (challenges.extract consumed (consumed + arity)).size)
    (hRead : ∀ i, read round i = source.symbols[i]?)
    (hNoBad : ¬ FoldingBadEvent (ZMod 2) gaoMateerBasis (h_ℓ_add_R_rate := hDomain)
      source.level _ hLevel next.level_le (source.word hDomain)
      (fun j => (challenges.extract consumed (consumed + arity)).getD j.val 0))
    (hComp : IsCompliant (ZMod 2) gaoMateerBasis (h_ℓ_add_R_rate := hDomain)
      source.level _ hLevel next.level_le (source.word hDomain) (next.word hDomain)
      (fun j => (challenges.extract consumed (consumed + arity)).getD j.val 0))
    (hNextClose : UniqueDecodingClose (ZMod 2) gaoMateerBasis (h_ℓ_add_R_rate := hDomain)
      next.level (next.word hDomain))
    (hEndClose : UniqueDecodingClose (ZMod 2) gaoMateerBasis (h_ℓ_add_R_rate := hDomain)
      terminal.level (terminal.word hDomain))
    (hSuffix : CompliantQueryPath hDomain read challenges rest (round + 1) (consumed + arity)
      (next.toDecodable hDomain hNextClose) (terminal.toDecodable hDomain hEndClose)) :
    ∃ hSourceClose, CompliantQueryPath hDomain read challenges (arity :: rest) round consumed
      (source.toDecodable hDomain hSourceClose) (terminal.toDecodable hDomain hEndClose) := by
  have hSourceClose := uniqueDecodingClose_of_fiberwiseClose (ZMod 2) gaoMateerBasis
    source.level _ hLevel next.level_le (source.word hDomain) hComp.choose
  refine ⟨hSourceClose, ?_⟩
  apply CompliantQueryPath.cons (source := source.toDecodable hDomain hSourceClose)
    (next := next.toDecodable hDomain hNextClose)
    (terminal := terminal.toDecodable hDomain hEndClose)
    source.symbols hBudget hLevel source.size_eq (source.word_finToSDomain hDomain) hRead hComp
    hNoBad hSuffix

/-- Starting with a decodable terminal word, either every block is compliant or there
is a last noncompliant block with a decodable next word and a compliant suffix. -/
theorem QueryTrace.compliant_or_last_noncompliant (hDomain : dim + invRate < 128)
    {read : Nat → Nat → Option Ghash} {challenges : Array Ghash} {arities : List Nat}
    {round consumed : Nat} {source terminal : IndexedGaoMateerWord dim invRate}
    (trace : QueryTrace hDomain read challenges arities round consumed source terminal)
    (hClose : UniqueDecodingClose (ZMod 2) gaoMateerBasis (h_ℓ_add_R_rate := hDomain)
      terminal.level (terminal.word hDomain)) :
    (∃ hSourceClose, CompliantQueryPath hDomain read challenges arities round consumed
      (source.toDecodable hDomain hSourceClose) (terminal.toDecodable hDomain hClose)) ∨
    Nonempty (LastNoncompliantBlock hDomain read challenges arities round consumed source
      (terminal.toDecodable hDomain hClose)) := by
  induction trace with
  | nil round consumed word =>
    exact Or.inl ⟨hClose, .nil _ _ _⟩
  | @cons arity rest round consumed source next terminal
      hArity hBudget hLevel hRead hNoBad tail ih =>
    rcases ih hClose with ⟨hNextClose, hSuffix⟩ | hSelected
    · by_cases hComp : IsCompliant (ZMod 2) gaoMateerBasis (h_ℓ_add_R_rate := hDomain)
        source.level _ hLevel next.level_le (source.word hDomain) (next.word hDomain)
        (fun j => (challenges.extract consumed (consumed + arity)).getD j.val 0)
      · exact Or.inl (compliant_path_cons hDomain hBudget hLevel hRead hNoBad hComp
          hNextClose hClose hSuffix)
      · exact Or.inr ⟨{
          before := []
          arity := arity
          after := rest
          schedule_eq := rfl
          arity_pos := hArity
          source := source
          source_level_eq := by simp
          next := next.toDecodable hDomain hNextClose
          blockRound := round
          blockConsumed := consumed
          round_eq := by simp
          consumed_eq := by simp
          budget := hBudget
          next_level_eq := hLevel
          read_source := hRead
          noncompliant := hComp
          no_bad := hNoBad
          suffix := hSuffix }⟩
    · obtain ⟨b⟩ := hSelected
      refine Or.inr ⟨{
        before := arity :: b.before
        arity := b.arity
        after := b.after
        schedule_eq := by simp only [b.schedule_eq, List.cons_append]
        arity_pos := b.arity_pos
        source := b.source
        source_level_eq := ?_
        next := b.next
        blockRound := b.blockRound
        blockConsumed := b.blockConsumed
        round_eq := by rw [b.round_eq]; simp [Nat.add_comm, Nat.add_left_comm]
        consumed_eq := by rw [b.consumed_eq]; simp [Nat.add_assoc]
        budget := b.budget
        next_level_eq := b.next_level_eq
        read_source := b.read_source
        noncompliant := b.noncompliant
        no_bad := b.no_bad
        suffix := b.suffix }⟩
      rw [b.source_level_eq, hLevel]
      simp [Array.size_extract_of_le hBudget, Nat.add_assoc]

open OracleSpec OracleComp Probability
open scoped ENNReal

/-- A selected block from the level-zero trace gives the scheduled query bound. -/
theorem LastNoncompliantBlock.prob_verifyQueries_le (config : Config) [NeZero config.logInvRate]
    (hDomain : config.logDimension + config.logInvRate < 128) (hConfig : config.isValid = true)
    {read : Nat → Nat → Option Ghash} {challenges : Array Ghash}
    (hChallenges : challenges.size = config.challengeCount)
    {initial : IndexedGaoMateerWord config.logDimension config.logInvRate}
    {terminal : GaoMateerOracle hDomain}
    (selected : LastNoncompliantBlock hDomain read challenges config.foldArities 1
      config.logBatchSize initial terminal) (hInitial : initial.level.val = 0)
    (terminalArray : Array Ghash)
    (hTerminalSize : terminalArray.size = 2 ^ config.logTerminalLength)
    (hTerminalIndexed : ∀ i, terminal.word (terminal.point i) = terminalArray.getD i.val 0)
    (hTerminalNoBad : TerminalNoBad config hDomain terminal.level terminal.word challenges) :
    Pr{let qs ← $ᵗ (Fin config.queryCount → Fin (2 ^ config.logLength))}[
      (verifyQueries config gaoMateerTwiddle read terminalArray challenges
        (Array.ofFn (fun i => (qs i).val))).isSome] ≤ config.queryError := by
  have hLt := selected.source_lt_dim
  rcases selected with ⟨before, arity, after, hSchedule, hArity, source, hSourceLevel, next,
    blockRound, blockConsumed, hRound, hConsumed, hBudget, hLevel, hRead, hNoncompliant, hNoBad,
    hSuffix⟩
  subst blockRound blockConsumed
  let start : Fin config.logDimension := ⟨source.level.val, hLt⟩
  have hSource : start.val = before.sum := by simpa [start, hInitial] using hSourceLevel
  have hSize : source.symbols.size = 2 ^ (config.logLength - before.sum) := by
    rw [← hSource]
    exact source.size_eq
  exact prob_verifyQueries_le_of_noncompliant_block config hDomain hConfig read challenges
    hChallenges before after arity hSchedule hBudget start hSource (source.word hDomain)
    source.symbols terminalArray next terminal hSize (source.word_finToSDomain hDomain) hRead
    hLevel hNoncompliant hNoBad hSuffix hTerminalSize hTerminalIndexed hTerminalNoBad

end Binius.Binius64.AdditiveFri
