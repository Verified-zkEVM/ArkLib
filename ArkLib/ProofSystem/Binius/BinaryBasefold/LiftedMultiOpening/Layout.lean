/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen
-/
module

public import ArkLib.Data.CodingTheory.ProximityGenerator.ZeroEvading
public import ArkLib.ProofSystem.Binius.BinaryBasefold.Scheduled.Protocol
public import ArkLib.ProofSystem.Binius.BinaryBasefold.Scheduled.LaneSoundness
public import ArkLib.ToCompPoly.Multivariate.Eq

/-!
# Lifted multi-opening layouts, Horner relation batching, and virtual interleaving

This module defines the computable layouts, Horner relation batching, and lazy virtual-lifting
`OracleMap` for **lifted multi-opening** on top of `Binius.BinaryBasefold.Scheduled`:

1. **Flat oracle layouts (`OracleLayout`, `LiftedSchedule`):** each committed oracle carries
   `(logLift, logEarlyBatchSize, logLaterBatchSize)`. Keeping the layout flat alongside the
   opening-profile predicate `hasOpeningProfile` matches production verifier parameter structs
   directly while leaving commitment-order pre-processing (such as ZK query padding and index
   bit-reversal) cleanly outside the protocol layer.
2. **Horner relation batching (`LiftedRelation`, `combineRelations`):** folds up to `cap`
   product-sum relations across all committed oracles using powers `(1, μ, μ², …)`, connected
   explicitly to `CoreDefinitions.powerBatchGenerator`.
3. **Projection-parameterized virtual interleaving (`virtualInterleavedMap`):** a lazy
   `OracleMap` parameterized by an arbitrary domain-projection family `proj : ℕ → L → L`
   (instantiated with `iteratedQuotient β` for Binary Basefold, and reusable with `x ↦ x^(2^Δ)`
   on smooth multiplicative domains). Answering a virtual query at `x : L` performs exactly one
   local query per committed oracle at `proj layout.logLift x`, matching real-world `k >> logLift`
   verifier complexity without materializing lifted words.
4. **Generic additive-NTT striding (`novelEval_stride`):** striding novel-basis coefficients by
   `2 ^ Δ` evaluates as `novelEval β Δ (D - Δ) a (iteratedQuotient β Δ x)` over any field `L` and
   any sequence `β : ℕ → L`.

## Main definitions

* `Binius.BinaryBasefold.LiftedMultiOpening.OracleLayout`, `LiftedSchedule`: multi-oracle layout
  and schedule compiling down to `BinaryBasefold.Scheduled.FoldSchedule`.
* `Binius.BinaryBasefold.LiftedMultiOpening.iteratedQuotient`: `Δ`-step iterated quotient map
  `q⁽Δ⁻¹⁾ ∘ … ∘ q⁽⁰⁾`.
* `Binius.BinaryBasefold.LiftedMultiOpening.LiftedRelation`, `combineRelations`, `LiftedWitness`:
  multi-oracle product-sum relations, Horner batching, and local witness tables.
* `Binius.BinaryBasefold.LiftedMultiOpening.multiOracleBundle`, `virtualInterleavedWord`,
  `virtualInterleavedMap`: indexed multi-oracle bundle and lazy virtual-lifting `OracleMap`.

## Main statements

* `Binius.BinaryBasefold.LiftedMultiOpening.iteratedQuotient_domainPoint`: `iteratedQuotient β Δ`
  maps `domainPoint β 0 v` to `domainPoint β Δ v`.
* `Binius.BinaryBasefold.LiftedMultiOpening.novelEval_stride`: striding novel-basis coefficients
  by `2 ^ Δ` equals `novelEval` at level `Δ` composed with `iteratedQuotient β Δ`.
* `Binius.BinaryBasefold.LiftedMultiOpening.combineRelations_claim_eq_powerBatchGenerator`:
  Horner batching agrees with `CoreDefinitions.powerBatchGenerator`.

## Implementation notes

* **TODO (promoting domain-agnostic multi-opening helpers):** `OracleLayout`, `LiftedRelation`,
  Horner `combineRelations`, `multiOracleBundle`, and the projection-parameterized
  `virtualInterleavedMap proj` do not depend on `BinaryBasefold` or characteristic `2`. Together
  with `ArkLib.Data.CodingTheory.ReedSolomon.Lift`, they are structured so they can be promoted
  out of `Binius/BinaryBasefold/` (alongside `ArkLib.ProofSystem.Batching`) once a second
  RS-based consumer such as smooth WHIR, STIR, or multiplicative BaseFold adopts lifted
  multi-opening with `proj Δ x := x ^ (2 ^ Δ)`.

## References

* [Diamond, B. E., and Posen, J., *Polylogarithmic Proofs for Multilinears over Binary
  Towers*][DP24], Section 4.

Parts of this file were produced with Antigravity, Claude, and Codex.
-/

@[expose] public section

namespace Binius.BinaryBasefold.LiftedMultiOpening

open Interactive OracleComp CoreDefinitions
open Binius.BinaryBasefold Binius.BinaryBasefold.Scheduled
open scoped BigOperators

/-! ### Oracle layouts and lifted schedules -/

/-- Lift and interleaved-lane layout of one committed input oracle. -/
structure OracleLayout where
  /-- Logarithm of the virtual repetition factor (`Δᵢ`). -/
  logLift : ℕ
  /-- Number of within-oracle lane challenges before oracle-index rounds (`0` or `1` under
  `hasOpeningProfile`). -/
  logEarlyBatchSize : ℕ
  /-- Number of within-oracle lane challenges after oracle-index rounds. -/
  logLaterBatchSize : ℕ
  deriving DecidableEq, Repr

/-- Total log number of interleaved lanes in the committed oracle word. -/
def OracleLayout.logBatchSize (layout : OracleLayout) : ℕ :=
  layout.logEarlyBatchSize + layout.logLaterBatchSize

/-- Multi-oracle lifted folding schedule compiling down to `BinaryBasefold.Scheduled.FoldSchedule`.
The shared Reed–Solomon log-dimension is `suffixSchedule.logDimension = widths.sum + logTerm`. -/
structure LiftedSchedule where
  /-- Input oracle layouts in commitment order. -/
  oracles : List OracleLayout
  /-- Variable per-block FRI folding widths producing committed words `f⁽¹⁾, …, f⁽ᵏ⁾`. -/
  widths : List ℕ
  /-- Number of terminal folding rounds on the last committed word `f⁽ᵏ⁾`. -/
  logTerm : ℕ
  /-- Logarithm of the shared inverse Reed–Solomon rate `R ≥ 1`. -/
  logInvRate : ℕ
  /-- Number of independent query repetitions `γ`. -/
  queryCount : ℕ
  deriving DecidableEq, Repr

namespace LiftedSchedule

/-- Number of committed input oracles. -/
abbrev numOracles (cfg : LiftedSchedule) : ℕ := cfg.oracles.length

/-- Log oracle count rounded up to a power of two (`0` when `numOracles ≤ 1`). -/
def logOracleCount (cfg : LiftedSchedule) : ℕ :=
  if cfg.oracles.length ≤ 1 then 0 else (cfg.oracles.length - 1).log2 + 1

/-- Every committed oracle index fits below `2 ^ cfg.logOracleCount`. -/
theorem numOracles_le_pow (cfg : LiftedSchedule) :
    cfg.oracles.length ≤ 2 ^ cfg.logOracleCount := by
  unfold logOracleCount
  split_ifs with h
  · simpa using h
  · have hlt : cfg.oracles.length - 1 < 2 ^ ((cfg.oracles.length - 1).log2 + 1) :=
      Nat.lt_log2_self
    omega

/-- Maximum early lane width across committed oracles. -/
def maxEarly (cfg : LiftedSchedule) : ℕ :=
  cfg.oracles.foldl (fun a o => max a o.logEarlyBatchSize) 0

/-- Maximum later lane width across committed oracles. -/
def maxLater (cfg : LiftedSchedule) : ℕ :=
  cfg.oracles.foldl (fun a o => max a o.logLaterBatchSize) 0

private theorem le_foldl_max_list (l : List OracleLayout) (f : OracleLayout → ℕ) :
    ∀ (init : ℕ), init ≤ l.foldl (fun a o => max a (f o)) init ∧
      ∀ o ∈ l, f o ≤ l.foldl (fun a o => max a (f o)) init := by
  induction l with
  | nil => intro init; exact ⟨le_rfl, fun _ h => nomatch h⟩
  | cons x xs ih =>
    intro init
    have ⟨hinit, hmem⟩ := ih (max init (f x))
    refine ⟨(le_max_left _ _).trans hinit, ?_⟩
    intro o ho
    rcases List.mem_cons.mp ho with rfl | hxs
    · exact (le_max_right _ _).trans hinit
    · exact hmem o hxs

/-- Each oracle's early lane width is at most `cfg.maxEarly`. -/
theorem logEarlyBatchSize_le_maxEarly (cfg : LiftedSchedule) (i : Fin cfg.oracles.length) :
    cfg.oracles[i].logEarlyBatchSize ≤ cfg.maxEarly :=
  (le_foldl_max_list cfg.oracles OracleLayout.logEarlyBatchSize 0).2 _ (List.getElem_mem i.isLt)

/-- Each oracle's later lane width is at most `cfg.maxLater`. -/
theorem logLaterBatchSize_le_maxLater (cfg : LiftedSchedule) (i : Fin cfg.oracles.length) :
    cfg.oracles[i].logLaterBatchSize ≤ cfg.maxLater :=
  (le_foldl_max_list cfg.oracles OracleLayout.logLaterBatchSize 0).2 _ (List.getElem_mem i.isLt)

/-- Whether the schedule enables the optional 1-bit linear blinding mask head. -/
def isMasked (cfg : LiftedSchedule) : Bool := cfg.maxEarly == 1

/-- The single-oracle `FoldSchedule` executed after Horner relation batching and optional
1-bit mask folding: its interleaved initial lanes pack `(oracleIdx, laterLane)` from low to high. -/
abbrev suffixSchedule (cfg : LiftedSchedule) : FoldSchedule where
  logBatchSize := cfg.logOracleCount + cfg.maxLater
  widths := cfg.widths
  logTerm := cfg.logTerm
  logInvRate := cfg.logInvRate
  queryCount := cfg.queryCount

/-- Shared Reed–Solomon log-dimension (`suffixSchedule.logDimension`). -/
abbrev logDimension (cfg : LiftedSchedule) : ℕ := cfg.suffixSchedule.logDimension

/-- Shared initial Reed–Solomon evaluation log-domain (`logDimension + logInvRate`). -/
abbrev logDomain (cfg : LiftedSchedule) : ℕ := cfg.suffixSchedule.logDomain

/-- Total number of Sum-check / folding challenges in the shared suffix. -/
abbrev totalSuffixRounds (cfg : LiftedSchedule) : ℕ := cfg.suffixSchedule.totalRounds

/-- Local Boolean arity of one oracle (excluding the optional 1-bit blinding mask). -/
def messageLogLength (cfg : LiftedSchedule) (layout : OracleLayout) : ℕ :=
  cfg.logDimension - layout.logLift + layout.logLaterBatchSize

/-- Shared table Boolean arity across lifted oracles (`logDimension + maxLater`). -/
def xVariableCount (cfg : LiftedSchedule) : ℕ :=
  cfg.logDimension + cfg.maxLater

/-- Opening-profile invariant matching production lifted multi-opening configurations:
1. at least one input oracle, each with `logLift ≤ logDimension`;
2. every masked oracle fixes `logEarlyBatchSize = 1, logLaterBatchSize = 0`;
3. every unmasked oracle fixes `logEarlyBatchSize = 0` and uses either lifting or later lanes;
4. at least one oracle has full shared arity `xVariableCount`. -/
def hasOpeningProfile (cfg : LiftedSchedule) : Bool :=
  !cfg.oracles.isEmpty &&
    cfg.oracles.all (fun layout =>
      layout.logLift ≤ cfg.logDimension &&
      ((layout.logEarlyBatchSize == 0 &&
          (layout.logLift == 0 || layout.logLaterBatchSize == 0)) ||
        (layout.logEarlyBatchSize == 1 && layout.logLaterBatchSize == 0))) &&
    cfg.oracles.any (fun layout => cfg.messageLogLength layout == cfg.xVariableCount)

/-- Unpacked per-oracle invariants of `hasOpeningProfile`. -/
theorem opening_profile_oracle (cfg : LiftedSchedule)
    (hProfile : cfg.hasOpeningProfile = true) (i : Fin cfg.oracles.length) :
    cfg.oracles[i].logLift ≤ cfg.logDimension ∧
    ((cfg.oracles[i].logEarlyBatchSize = 0 ∧
        (cfg.oracles[i].logLift = 0 ∨ cfg.oracles[i].logLaterBatchSize = 0)) ∨
      (cfg.oracles[i].logEarlyBatchSize = 1 ∧ cfg.oracles[i].logLaterBatchSize = 0)) := by
  simp only [hasOpeningProfile, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq,
    Bool.or_eq_true, beq_iff_eq] at hProfile
  exact hProfile.1.2 _ (List.getElem_mem i.isLt)

/-- Under `hasOpeningProfile`, `cfg.maxEarly ≤ 1`. -/
theorem maxEarly_le_one (cfg : LiftedSchedule) (hProfile : cfg.hasOpeningProfile = true) :
    cfg.maxEarly ≤ 1 := by
  have hall : ∀ o ∈ cfg.oracles, o.logEarlyBatchSize ≤ 1 := by
    intro o ho
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ho
    have h := (opening_profile_oracle cfg hProfile ⟨i, hi⟩).2
    simp only [Fin.getElem_fin] at h
    rcases h with ⟨h0, _⟩ | ⟨h1, _⟩ <;> omega
  have hfold : ∀ (l : List OracleLayout) (init : ℕ), init ≤ 1 →
      (∀ o ∈ l, o.logEarlyBatchSize ≤ 1) →
      l.foldl (fun a o => max a o.logEarlyBatchSize) init ≤ 1 := by
    intro l
    induction l with
    | nil => intro init hi _; exact hi
    | cons x xs ih =>
      intro init hi hxs
      exact ih (max init x.logEarlyBatchSize)
        (max_le hi (hxs x (List.mem_cons_self ..)))
        (fun o ho => hxs o (List.mem_cons_of_mem _ ho))
  exact hfold cfg.oracles 0 (by decide) hall

/-- Under `hasOpeningProfile`, `isMasked` holds iff some oracle has `logEarlyBatchSize = 1`. -/
theorem isMasked_eq_any (cfg : LiftedSchedule) (hProfile : cfg.hasOpeningProfile = true) :
    cfg.isMasked = cfg.oracles.any (fun o => o.logEarlyBatchSize == 1) := by
  unfold isMasked
  cases hAny : cfg.oracles.any (fun o => o.logEarlyBatchSize == 1) with
  | false =>
    have h0 : cfg.maxEarly = 0 := by
      have hall : ∀ o ∈ cfg.oracles, o.logEarlyBatchSize = 0 := by
        intro o ho
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ho
        have hne : cfg.oracles[i].logEarlyBatchSize ≠ 1 := by
          intro h1
          have hmem : ∃ o ∈ cfg.oracles, (o.logEarlyBatchSize == 1) = true :=
            ⟨cfg.oracles[i], List.getElem_mem hi, beq_iff_eq.mpr h1⟩
          have htrue := List.any_eq_true.mpr hmem
          rw [hAny] at htrue; exact Bool.false_ne_true htrue
        have h := (opening_profile_oracle cfg hProfile ⟨i, hi⟩).2
        simp only [Fin.getElem_fin] at h
        rcases h with ⟨h0, _⟩ | ⟨h1, _⟩ <;> omega
      have hfold : ∀ (l : List OracleLayout) (init : ℕ), init = 0 →
          (∀ o ∈ l, o.logEarlyBatchSize = 0) →
          l.foldl (fun a o => max a o.logEarlyBatchSize) init = 0 := by
        intro l
        induction l with
        | nil => intro _ hi _; exact hi
        | cons x xs ih =>
          intro init hi hxs
          refine ih (max init x.logEarlyBatchSize) ?_
            (fun o ho => hxs o (List.mem_cons_of_mem _ ho))
          rw [hi, hxs x (List.mem_cons_self ..)]
          rfl
      exact hfold cfg.oracles 0 rfl hall
    simp [h0]
  | true =>
    obtain ⟨o, ho, h1⟩ := List.any_eq_true.mp hAny
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ho
    have hle := maxEarly_le_one cfg hProfile
    have hge := logEarlyBatchSize_le_maxEarly cfg ⟨i, hi⟩
    simp only [Fin.getElem_fin] at hge
    have h1' : cfg.oracles[i].logEarlyBatchSize = 1 := beq_iff_eq.mp h1
    have hmax : cfg.maxEarly = 1 := by omega
    simp [hmax]

end LiftedSchedule

/-! ### Iterated quotient map and generic novel-basis striding -/

section QuotientAndStride

variable {L : Type} [Field L]

/-- `Δ`-step iterated quotient map starting at level `i`: `q⁽i+Δ-1⁾ ∘ … ∘ q⁽i⁾`. -/
def iteratedQuotientFrom (β : ℕ → L) (i : ℕ) : ℕ → L → L
  | 0, x => x
  | Δ + 1, x => quotientMap β (i + Δ) (iteratedQuotientFrom β i Δ x)

/-- `Δ`-step iterated Binary Basefold quotient map `q⁽Δ⁻¹⁾ ∘ … ∘ q⁽⁰⁾`. -/
def iteratedQuotient (β : ℕ → L) (Δ : ℕ) (x : L) : L :=
  iteratedQuotientFrom β 0 Δ x

private theorem iteratedQuotientFrom_step (β : ℕ → L) (i : ℕ) :
    ∀ (Δ : ℕ) (x : L),
      iteratedQuotientFrom β (i + 1) Δ (quotientMap β i x) =
        iteratedQuotientFrom β i (Δ + 1) x
  | 0, x => by
    change quotientMap β i x = quotientMap β (i + 0) x
    rw [Nat.add_zero]
  | Δ + 1, x => by
    simp only [iteratedQuotientFrom]
    rw [iteratedQuotientFrom_step β i Δ x, show i + 1 + Δ = i + (Δ + 1) by omega]
    rfl

/-- `iteratedQuotient β Δ` drops the lowest `Δ` coordinates of `domainPoint β 0 v`. -/
theorem iteratedQuotient_domainPoint [CharP L 2] (β : ℕ → L) {n : ℕ}
    (Δ : ℕ) (hβ : ∀ j < Δ, subspaceVanishing β j (β j) ≠ 0) (v : Fin n → Fin 2) :
    iteratedQuotient β Δ (domainPoint β 0 v) = domainPoint β Δ v := by
  induction Δ with
  | zero => rfl
  | succ Δ ih =>
    simp only [iteratedQuotient, iteratedQuotientFrom, Nat.zero_add]
    rw [← iteratedQuotient, ih (fun j hj => hβ j (by omega)),
      quotientMap_domainPoint β (hβ Δ (by omega))]

/-- Striding novel-basis coefficients by `2 ^ Δ` evaluates as `novelEval` at level `Δ` composed
with `iteratedQuotient β Δ`, over any field `L` and any basis sequence `β : ℕ → L`. -/
theorem novelEval_stride (β : ℕ → L) :
    ∀ (Δ D : ℕ), Δ ≤ D → ∀ (a : ℕ → L) (x : L),
      novelEval β 0 D (fun j => if j % 2 ^ Δ = 0 then a (j / 2 ^ Δ) else 0) x =
        novelEval β Δ (D - Δ) a (iteratedQuotient β Δ x) := by
  have hgen : ∀ (Δ i D : ℕ), Δ ≤ D → ∀ (a : ℕ → L) (x : L),
      novelEval β i D (fun j => if j % 2 ^ Δ = 0 then a (j / 2 ^ Δ) else 0) x =
        novelEval β (i + Δ) (D - Δ) a (iteratedQuotientFrom β i Δ x) := by
    intro Δ
    induction Δ with
    | zero =>
      intro i D _ a x
      simp only [pow_zero, Nat.mod_one, ↓reduceIte, Nat.div_one, Nat.add_zero, Nat.sub_zero,
        iteratedQuotientFrom]
    | succ Δ ih =>
      intro i D hΔ a x
      cases D with
      | zero => omega
      | succ D =>
        simp only [novelEval]
        have hodd : novelEval β (i + 1) D
            (fun j => if (2 * j + 1) % 2 ^ (Δ + 1) = 0 then a ((2 * j + 1) / 2 ^ (Δ + 1)) else 0)
            (quotientMap β i x) = 0 := by
          have hzero : (fun j => if (2 * j + 1) % 2 ^ (Δ + 1) = 0 then
              a ((2 * j + 1) / 2 ^ (Δ + 1)) else 0) = fun _ => 0 := by
            funext j
            have hne : (2 * j + 1) % 2 ^ (Δ + 1) ≠ 0 := by
              intro hdiv
              have h2 : 2 ∣ 2 ^ (Δ + 1) := by rw [pow_succ]; exact dvd_mul_left 2 _
              have h2' : 2 ∣ 2 * j + 1 := dvd_trans h2 (Nat.dvd_of_mod_eq_zero hdiv)
              omega
            simp [hne]
          rw [hzero]
          have h0 : ∀ (k m : ℕ) (z : L), novelEval β k m (fun _ => 0) z = 0 := by
            intro k m
            induction m generalizing k with
            | zero => intro z; rfl
            | succ m ihm => intro z; simp only [novelEval, ihm, mul_zero, add_zero]
          exact h0 _ _ _
        rw [hodd, mul_zero, add_zero]
        have heven : (fun j => if (2 * j) % 2 ^ (Δ + 1) = 0 then
            a ((2 * j) / 2 ^ (Δ + 1)) else 0) =
            fun j => if j % 2 ^ Δ = 0 then a (j / 2 ^ Δ) else 0 := by
          funext j
          have hm : ((2 * j) % 2 ^ (Δ + 1) = 0) ↔ (j % 2 ^ Δ = 0) := by
            rw [pow_succ', Nat.mul_mod_mul_left, Nat.mul_eq_zero]
            simp
          have hd : (2 * j) / 2 ^ (Δ + 1) = j / 2 ^ Δ := by
            rw [pow_succ', Nat.mul_div_mul_left _ _ (by decide)]
          simp only [hm, hd]
        rw [heven, ih (i + 1) D (by omega) a (quotientMap β i x),
          iteratedQuotientFrom_step, show i + 1 + Δ = i + (Δ + 1) by omega, Nat.succ_sub_succ]
  intro Δ D hΔ a x
  simpa only [Nat.zero_add, iteratedQuotient] using hgen Δ 0 D hΔ a x

end QuotientAndStride

/-! ### Relations, Horner batching, and local witnesses -/

section RelationsAndWitnesses

variable (L : Type) (cfg : LiftedSchedule)

/-- Local Boolean-hypercube table for oracle `i` (in commitment order, excluding the optional mask
bit). -/
abbrev LocalTable (i : Fin cfg.oracles.length) : Type :=
  Fin (2 ^ cfg.messageLogLength cfg.oracles[i]) → L

/-- One product-sum relation across all committed input oracles. -/
structure LiftedRelation where
  /-- Claimed total inner product across all oracles. -/
  claim : L
  /-- Per-oracle multiplier table (zero on oracles unused by this relation). -/
  transparent : (i : Fin cfg.oracles.length) → LocalTable L cfg i

/-- Local witness family across all committed input oracles (with optional 1-bit mask tables). -/
structure LiftedWitness where
  /-- Message table of each committed oracle. -/
  message : (i : Fin cfg.oracles.length) → LocalTable L cfg i
  /-- Optional equal-length blinding mask table (present iff `logEarlyBatchSize = 1`). -/
  mask : (i : Fin cfg.oracles.length) → Option (LocalTable L cfg i)

variable {L cfg}

/-- Mask table for a masked oracle, or the message table itself for an unmasked oracle. -/
def LiftedWitness.maskOrMessage (w : LiftedWitness L cfg) (i : Fin cfg.oracles.length) :
    LocalTable L cfg i :=
  (w.mask i).getD (w.message i)

/-- Whether a `LiftedWitness` supplies mask tables on exactly the masked oracles
(`logEarlyBatchSize = 1`). -/
def LiftedWitness.matchesLayout (w : LiftedWitness L cfg) : Prop :=
  ∀ i : Fin cfg.oracles.length,
    cfg.oracles[i].logEarlyBatchSize = if (w.mask i).isSome then 1 else 0

section RingOps

variable [CommRing L]

/-- Inner product of a family of local tables against a `LiftedRelation`. -/
def relationSum (tables : (i : Fin cfg.oracles.length) → LocalTable L cfg i)
    (rel : LiftedRelation L cfg) : L :=
  ∑ i : Fin cfg.oracles.length, ∑ x, tables i x * rel.transparent i x

/-- A `LiftedRelation` holds on `w` when `rel.claim = relationSum w.message rel`. -/
def LiftedRelation.holds (rel : LiftedRelation L cfg) (w : LiftedWitness L cfg) : Prop :=
  rel.claim = relationSum w.message rel

/-- Horner relation batching: weights `relations[j]` by `μ ^ j` via right fold. -/
def combineRelations (relations : List (LiftedRelation L cfg)) (μ : L) : LiftedRelation L cfg :=
  relations.foldr (fun r rest =>
    ⟨r.claim + μ * rest.claim, fun i x => r.transparent i x + μ * rest.transparent i x⟩)
    ⟨0, fun _ _ => 0⟩

/-- Horner batching weights claim `j` by `μ ^ j`. -/
theorem combineRelations_claim (relations : List (LiftedRelation L cfg)) (μ : L) :
    (combineRelations relations μ).claim =
      ∑ j : Fin relations.length, μ ^ j.val * (relations.get j).claim := by
  induction relations with
  | nil => simp [combineRelations]
  | cons r rs ih =>
    simp only [List.length_cons]
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, List.get_cons_zero, pow_zero, one_mul]
    change r.claim + μ * (combineRelations rs μ).claim = _
    rw [ih, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [Fin.val_succ, pow_succ', mul_assoc]

/-- Horner batching weights each multiplier cell of relation `j` by `μ ^ j`. -/
theorem combineRelations_transparent (relations : List (LiftedRelation L cfg)) (μ : L)
    (i : Fin cfg.oracles.length) (x : Fin (2 ^ cfg.messageLogLength cfg.oracles[i])) :
    (combineRelations relations μ).transparent i x =
      ∑ j : Fin relations.length, μ ^ j.val * (relations.get j).transparent i x := by
  induction relations with
  | nil => simp [combineRelations]
  | cons r rs ih =>
    simp only [List.length_cons]
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, List.get_cons_zero, pow_zero, one_mul]
    change r.transparent i x + μ * (combineRelations rs μ).transparent i x = _
    rw [ih, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [Fin.val_succ, pow_succ', mul_assoc]

/-- `relationSum` distributes over Horner relation batching. -/
theorem relationSum_combineRelations
    (tables : (i : Fin cfg.oracles.length) → LocalTable L cfg i)
    (relations : List (LiftedRelation L cfg)) (μ : L) :
    relationSum tables (combineRelations relations μ) =
      ∑ j : Fin relations.length, μ ^ j.val * relationSum tables (relations.get j) := by
  simp only [relationSum, combineRelations_transparent]
  calc
    ∑ i, ∑ x, tables i x *
        ∑ j : Fin relations.length, μ ^ j.val * (relations.get j).transparent i x
      = ∑ i, ∑ j : Fin relations.length,
          μ ^ j.val * ∑ x, tables i x * (relations.get j).transparent i x := by
        refine Finset.sum_congr rfl fun i _ => ?_
        calc
          ∑ x, tables i x *
              ∑ j : Fin relations.length, μ ^ j.val * (relations.get j).transparent i x
            = ∑ x, ∑ j : Fin relations.length,
                μ ^ j.val * (tables i x * (relations.get j).transparent i x) :=
              Finset.sum_congr rfl fun x _ => by
                rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
          _ = ∑ j : Fin relations.length,
                ∑ x, μ ^ j.val * (tables i x * (relations.get j).transparent i x) :=
              Finset.sum_comm
          _ = ∑ j : Fin relations.length,
                μ ^ j.val * ∑ x, tables i x * (relations.get j).transparent i x :=
              Finset.sum_congr rfl fun j _ => (Finset.mul_sum ..).symm
    _ = ∑ j : Fin relations.length,
          ∑ i, μ ^ j.val * ∑ x, tables i x * (relations.get j).transparent i x :=
        Finset.sum_comm
    _ = ∑ j : Fin relations.length,
          μ ^ j.val * ∑ i, ∑ x, tables i x * (relations.get j).transparent i x :=
        Finset.sum_congr rfl fun j _ => (Finset.mul_sum ..).symm

end RingOps

section FieldBridge

variable [Field L]

/-- Bridge to ArkLib's `CoreDefinitions.powerBatchGenerator`: the Horner-batched claim equals the
dot product with `powerBatchGenerator L relations.length μ`. -/
theorem combineRelations_claim_eq_powerBatchGenerator (relations : List (LiftedRelation L cfg))
    (μ : L) :
    (combineRelations relations μ).claim =
      powerBatchGenerator L relations.length μ ⬝ᵥ fun j => (relations.get j).claim := by
  rw [combineRelations_claim, dotProduct]
  rfl

end FieldBridge

end RelationsAndWitnesses

/-! ### Multi-oracle bundle and projection-parameterized lazy `OracleMap` -/

section VirtualOracles

variable (L : Type) (cfg : LiftedSchedule)

/-- Indexed multi-oracle input bundle: querying `(i, y)` reads all `2 ^ bᵢ` local interleaved
lanes of oracle `i` at point `y` on its own smaller domain. -/
@[reducible]
def multiOracleBundle : OracleBundle where
  Query := (i : Fin cfg.oracles.length) × L
  Data := (i : Fin cfg.oracles.length) → L → Fin (2 ^ cfg.oracles[i].logBatchSize) → L
  spec q := Fin (2 ^ cfg.oracles[q.1].logBatchSize) → L
  answer d := ⟨fun q => d q.1 q.2⟩

variable {L cfg} [CommRing L]

/-- Combine local lane values of one oracle `i` at shared later-lane coordinate `later` and
optional 1-bit mask challenge `γ : Option L`. -/
def readVirtualOracleLane (i : Fin cfg.oracles.length) (γ : Option L) (later : ℕ)
    (vals : Fin (2 ^ cfg.oracles[i].logBatchSize) → L) : L :=
  let layout := cfg.oracles[i]
  match γ, layout.logEarlyBatchSize with
  | some g, 1 =>
    let localLater := later / 2 ^ (cfg.maxLater - layout.logLaterBatchSize)
    let base := 2 * localLater
    let v0 := if h0 : base < 2 ^ layout.logBatchSize then vals ⟨base, h0⟩ else 0
    let v1 := if h1 : base + 1 < 2 ^ layout.logBatchSize then vals ⟨base + 1, h1⟩ else 0
    (1 - g) * v0 + g * v1
  | _, _ =>
    let localLater := later / 2 ^ (cfg.maxLater - layout.logLaterBatchSize)
    let idx := 2 ^ layout.logEarlyBatchSize * localLater
    if h : idx < 2 ^ layout.logBatchSize then vals ⟨idx, h⟩ else 0

/-- Virtual interleaved word over an arbitrary domain-projection family `proj : ℕ → L → L`
(instantiated with `iteratedQuotient β` for Binary Basefold, or `fun Δ x => x ^ (2 ^ Δ)` on
smooth multiplicative domains). Lane bits run low-to-high as `(oracleIdx, laterLane)`. -/
def virtualInterleavedWord (proj : ℕ → L → L) (cfg : LiftedSchedule) (γ : Option L)
    (d : (multiOracleBundle L cfg).Data) :
    L → Fin (2 ^ cfg.suffixSchedule.logBatchSize) → L :=
  fun x lane =>
    let oracleIdx := lane.val % 2 ^ cfg.logOracleCount
    let later := lane.val / 2 ^ cfg.logOracleCount
    if h : oracleIdx < cfg.oracles.length then
      let i : Fin cfg.oracles.length := ⟨oracleIdx, h⟩
      readVirtualOracleLane (cfg := cfg) i γ later (d i (proj cfg.oracles[i].logLift x))
    else 0

/-- Query each committed oracle `i < n` once at `proj cfg.oracles[i].logLift x`, returning the
vector of all `n` local lane answers. -/
def queryAllLocalOracles (proj : ℕ → L → L) (cfg : LiftedSchedule) (x : L) :
    (n : ℕ) → (hn : n ≤ cfg.oracles.length) →
    OracleComp (multiOracleBundle L cfg).spec
      ((i : Fin n) → Fin (2 ^ (cfg.oracles[i.val]'(lt_of_lt_of_le i.isLt hn)).logBatchSize) → L)
  | 0, _ => pure fun i => i.elim0
  | n + 1, hn => do
    let prev ← queryAllLocalOracles proj cfg x n (by omega)
    let i : Fin cfg.oracles.length := ⟨n, hn⟩
    let last : Fin (2 ^ cfg.oracles[i].logBatchSize) → L ←
      liftM ((multiOracleBundle L cfg).spec.query ⟨i, proj cfg.oracles[i].logLift x⟩)
    pure fun j =>
      if h : j.val < n then prev ⟨j.val, h⟩
      else
        have hjn : j.val = n := by have := j.isLt; omega
        have heq : (⟨j.val, lt_of_lt_of_le j.isLt hn⟩ : Fin cfg.oracles.length) = i :=
          Fin.ext hjn
        fun u => last (u.cast (congrArg (fun k : Fin cfg.oracles.length =>
          2 ^ cfg.oracles[k].logBatchSize) heq))

omit [CommRing L] in
private theorem simulateQ_queryAllLocalOracles (proj : ℕ → L → L) (cfg : LiftedSchedule)
    (d : (multiOracleBundle L cfg).Data) (x : L) :
    ∀ (n : ℕ) (hn : n ≤ cfg.oracles.length),
      simulateQ ((multiOracleBundle L cfg).answer d) (queryAllLocalOracles proj cfg x n hn) =
        pure (fun (i : Fin n) =>
          d ⟨i.val, lt_of_lt_of_le i.isLt hn⟩
            (proj (cfg.oracles[i.val]'(lt_of_lt_of_le i.isLt hn)).logLift x))
  | 0, _ => by
    simp only [queryAllLocalOracles, simulateQ_pure]
    congr 1; funext i; exact i.elim0
  | n + 1, hn => by
    let i : Fin cfg.oracles.length := ⟨n, hn⟩
    have hq : simulateQ ((multiOracleBundle L cfg).answer d)
        (liftM ((multiOracleBundle L cfg).spec.query ⟨i, proj cfg.oracles[i].logLift x⟩)) =
        pure (d i (proj cfg.oracles[i].logLift x)) := rfl
    change simulateQ ((multiOracleBundle L cfg).answer d)
      (queryAllLocalOracles proj cfg x n (by omega) >>= fun prev =>
        liftM ((multiOracleBundle L cfg).spec.query ⟨i, proj cfg.oracles[i].logLift x⟩) >>=
          fun last => pure _) = _
    rw [simulateQ_bind, simulateQ_queryAllLocalOracles proj cfg d x n (by omega), pure_bind,
      simulateQ_bind, hq, pure_bind, simulateQ_pure]
    congr 1
    funext j
    by_cases h : j.val < n
    · rw [dite_eq_left h]
    · have hjn : j.val = n := by have := j.isLt; omega
      rw [dite_eq_right h]
      funext u
      cases j with
      | mk jv hj =>
        dsimp only at hjn
        subst hjn
        rfl

/-- **Lazy virtual-lifting `OracleMap`**: translates each virtual query `x : L` of
`BinaryBasefold.Scheduled` into exactly one local oracle lookup `proj layout.logLift x` per
committed oracle (`O(N)` leaf queries per repetition, matching real-world verifiers without
materializing lifted words). -/
def virtualInterleavedMap (proj : ℕ → L → L) (cfg : LiftedSchedule) (γ : Option L) :
    OracleMap (multiOracleBundle L cfg)
      (interleavedSlot L cfg.suffixSchedule.logBatchSize).bundle where
  f := virtualInterleavedWord proj cfg γ
  impl.toFun x := do
    let answers ← queryAllLocalOracles proj cfg x cfg.oracles.length le_rfl
    pure fun lane =>
      let oracleIdx := lane.val % 2 ^ cfg.logOracleCount
      let later := lane.val / 2 ^ cfg.logOracleCount
      if h : oracleIdx < cfg.oracles.length then
        readVirtualOracleLane (cfg := cfg) ⟨oracleIdx, h⟩ γ later (answers ⟨oracleIdx, h⟩)
      else 0
  law d x := by
    change simulateQ ((multiOracleBundle L cfg).answer d)
      (queryAllLocalOracles proj cfg x cfg.oracles.length le_rfl >>= _) = _
    rw [simulateQ_bind, simulateQ_queryAllLocalOracles, pure_bind, simulateQ_pure]
    rfl

end VirtualOracles

end Binius.BinaryBasefold.LiftedMultiOpening
