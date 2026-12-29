/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import ArkLib.Data.Finset.QueryCount
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Multiset.Dedup
public import Mathlib.Data.Rat.Defs
public import Mathlib.Basic.ENNReal.Inv
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Positivity

/-!
# Position samplers

After the prover commits, the WHIR verifier samples query positions in the domain `ι` of the
word it checks. A sampler turns a challenge `c : C` into the multiset of positions to read. For
each fixed set `good`, the miss bound limits the fraction of challenges for which all sampled
positions lie in `good`. For a uniform draw from a nonempty challenge space, this fraction is the
miss probability. For a fixed candidate codeword, let `good` be the positions where it agrees with
the received word. A query outside `good` exposes a disagreement with that candidate. If the
verifier batches the resulting claims, the zero-evading property of the batching schedule
bounds the chance that their errors cancel.

The sampler records its positions as a multiset, so a sampler with repeats keeps the repeats and
a deduplicated sampler does not. Membership is decidable, so the miss bound is a count of
challenges that a program can evaluate.

## Main definitions

* `Whir.PositionSampler ι C`: a map `sample : C → Multiset ι` with a query count bound and a
  miss bound.
* `Whir.PositionSampler.MissBound`: the query count bound and the miss bound of a sampler.
* `Whir.PositionSampler.missCount S good`: the number of challenges whose positions all lie in
  `good`.
* `Whir.PositionSampler.iid ι s`: `s` independent uniform positions, repeats kept.
* `Whir.PositionSampler.dedup ι s`: the same positions with repeats removed.
* `Whir.PositionSampler.subset ι s`: a uniform subset of size `s`.
* `Whir.PositionSampler.full ι`: all positions, with the trivial challenge space `Unit`.

## Main statements

* `Whir.nat_div_le_of_rat_div_le` converts a rational count bound to extended nonnegative reals.
* `Whir.PositionSampler.MissBound.miss_div_le_ofReal` bounds the miss probability below a threshold.

* `Whir.PositionSampler.iid_missBound`, `dedup_missBound`, `subset_missBound`,
  `full_missBound`: the four samplers obey their miss bounds.
* `Whir.PositionSampler.card_miss_exists_le`: for one shared challenge, at most `|L| * N`
  challenges miss for some candidate of a finite list `L`, if each candidate has at most `N`.
* `Whir.PositionSampler.iid_miss_le`: the miss fraction of `iid` is at most `(|good| / |ι|) ^ s`.
  The supporting count is exactly `|good| ^ s` of the `|ι| ^ s` challenges
  (`Finset.card_filter_forall_mem_fin`).
* `Whir.PositionSampler.dedup_miss_le`: the miss fraction of `dedup` is at most
  `(|good| / |ι|) ^ s`. Removing repeats does not change membership, so the miss count is that
  of `iid`.
* `Whir.PositionSampler.subset_miss_le`: the miss fraction of `subset` is at most
  `(|good| / |ι|) ^ s`. The supporting count is exactly `choose |good| s` of the
  `choose |ι| s` subsets.
* `Whir.PositionSampler.full_miss_le`: the miss fraction of `full` is at most `fullMiss`, which
  is `0` unless `good` is the whole domain.

## Implementation notes

The miss bound `miss` is a function of `|good|`, with the domain size fixed by the type `ι`, so
that it also covers an empty domain. The miss bounds bound fractions of the challenge space, so
they read as probabilities only when the challenge space is nonempty. For example, `subset` over a
domain of size `2` with `s = 3` has no challenges, and both the count and the ratio are zero.
A stage that draws one challenge and checks every candidate of a finite list uses the union bound
`card_miss_exists_le`, which bounds the union over the candidates from above.

## References

* [Arnon, G., Chiesa, A., Fenzi, G., and Yogev, E., *WHIR: Reed–Solomon Proximity Testing
    with Super-Fast Verification*][ACFY24]
* leanVM, `formal/lean_vm/LeanVM/Protocol/ToArkLib/Whir/Counting.lean` at commit `273ee9794`,
  the source of the query count.
-/

@[expose] public section

namespace Whir

open Finset
open scoped ENNReal

/-- A rational upper bound on the fraction of successful draws also bounds the same fraction
in the extended nonnegative reals. -/
theorem nat_div_le_of_rat_div_le {a b : ℕ} {q : ℚ} (hb : 0 < b) (h : (a : ℚ) / b ≤ q) :
    (a : ℝ≥0∞) / b ≤ ENNReal.ofReal (q : ℝ) := by
  have hr := ENNReal.ofReal_le_ofReal (Rat.cast_le (K := ℝ) |>.mpr h)
  rw [Rat.cast_div, Rat.cast_natCast, Rat.cast_natCast,
    ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_natCast,
    ENNReal.ofReal_natCast] at hr
  exact hr

/-- A position sampler on the domain `ι` with challenge space `C`. The challenge `c` selects the
multiset `sample c` of positions to read. At most `queries` positions are meant to be read, and
for every fixed set `good` of positions, the fraction of challenges whose positions all lie in
`good` is meant to be at most `miss |good|`. `PositionSampler.MissBound` states both. -/
structure PositionSampler (ι : Type*) (C : Type*) where
  /-- The positions that the challenge selects, repeats included. -/
  sample : C → Multiset ι
  /-- The bound on the number of positions read. -/
  queries : ℕ
  /-- The bound on the probability that all positions fall in a set of `g` good positions. -/
  miss : ℕ → ℚ

namespace PositionSampler

variable {ι : Type*} {C : Type*}

/-- The number of challenges whose positions all lie in `good`. -/
def missCount [Fintype C] [DecidableEq ι] (S : PositionSampler ι C) (good : Finset ι) : ℕ :=
  (univ.filter fun c : C => ∀ q ∈ S.sample c, q ∈ good).card

/-- The miss bound of a position sampler: a query count bound and the miss fraction bound. -/
structure MissBound [Fintype C] [DecidableEq ι] (S : PositionSampler ι C) : Prop where
  /-- Every challenge reads at most `queries` positions. -/
  card_sample_le : ∀ c, Multiset.card (S.sample c) ≤ S.queries
  /-- **Miss bound.** For every fixed `good`, the fraction of challenges whose positions all lie in
  `good` is at most `miss |good|`. -/
  miss_le : ∀ good : Finset ι,
    (S.missCount good : ℚ) / Fintype.card C ≤ S.miss good.card

/-- **A rational miss bound gives the hypothesis of the position stage.** Let `S` obey its miss
bound, and let `S.miss g ≤ q` for every `g < A`. Then for every set of fewer than `A` positions,
the fraction of challenges whose sampled positions all lie in that set is at most
`ENNReal.ofReal (q : ℝ)`. The samplers `iid`, `dedup`, `subset` and `full`
obey `MissBound` (`iid_missBound`, `dedup_missBound`, `subset_missBound`, `full_missBound`). -/
theorem MissBound.miss_div_le_ofReal [Fintype C] [DecidableEq ι] (S : PositionSampler ι C)
    (hS : S.MissBound) (A : ℕ) {q : ℚ}
    (hq : ∀ g, g < A → S.miss g ≤ q) :
    ∀ good : Finset ι, good.card < A →
      (S.missCount good : ℝ≥0∞) / Fintype.card C ≤ ENNReal.ofReal (q : ℝ) := by
  intro good hg
  cases isEmpty_or_nonempty C with
  | inl h => simp [missCount]
  | inr h => exact nat_div_le_of_rat_div_le (by positivity) ((hS.miss_le good).trans (hq _ hg))

/-- **Union bound over candidates.** Let `good U` be the set of positions where the candidate `U`
agrees with the word. For one shared challenge, if at most `N` challenges have all their positions
in `good U` for each member `U` of a finite list `L`, then at most `|L| * N` challenges do so for
some member. This is an upper bound on the union, not an equality, and it needs no sampler
miss bound. -/
theorem card_miss_exists_le [DecidableEq ι] [Fintype C] (S : PositionSampler ι C) {X : Type*}
    (L : Finset X) (good : X → Finset ι) {N : ℕ} (h : ∀ U ∈ L, S.missCount (good U) ≤ N) :
    (univ.filter fun c : C => ∃ U ∈ L, ∀ q ∈ S.sample c, q ∈ good U).card ≤ L.card * N := by
  exact card_filter_exists_le L (fun U c => ∀ q ∈ S.sample c, q ∈ good U) h

variable [Fintype ι] [DecidableEq ι] [Fintype C]

/-- On a finite domain one can count misses by checking every position for membership. -/
private theorem missCount_eq (S : PositionSampler ι C) (good : Finset ι) :
    S.missCount good = (univ.filter fun c => ∀ q ∈ S.sample c, q ∈ good).card := by
  exact congrArg Finset.card (filter_congr_decidable _ _ _)

/-- The density `(g / |ι|) ^ s` of a set of `g` good positions, raised to the number of
queries. -/
def densityPow (ι : Type*) [Fintype ι] (s g : ℕ) : ℚ :=
  ((g : ℚ) / Fintype.card ι) ^ s

/-! ## Independent positions with repeats -/

/-- `s` independent uniform positions with repeats: the challenge is a vector `Fin s → ι`, and
the sample is its entries. At most `s` positions are read, and a miss has probability at most
`(|good| / |ι|) ^ s` (`iid_miss_le`). -/
def iid (ι : Type*) [Fintype ι] (s : ℕ) : PositionSampler ι (Fin s → ι) where
  sample := fun c => (List.ofFn c : Multiset ι)
  queries := s
  miss := densityPow ι s

/-- **Miss bound of independent positions.** The fraction of challenges that send every query into
`good` is at most `(|good| / |ι|) ^ s`. The proof counts exactly `|good| ^ s` of the `|ι| ^ s`
challenges. -/
theorem iid_miss_le (s : ℕ) (good : Finset ι) :
    ((iid ι s).missCount good : ℚ) / Fintype.card (Fin s → ι) ≤ densityPow ι s good.card := by
  have h : (iid ι s).missCount good = good.card ^ s := by
    rw [← card_filter_forall_mem_fin good s]
    unfold missCount
    congr 1
    ext c
    simp [iid, List.mem_ofFn]
  simp [h, densityPow, div_pow]

/-- `iid` obeys the sampler miss bound. -/
theorem iid_missBound (s : ℕ) : (iid ι s).MissBound where
  card_sample_le := fun c => by simp [iid]
  miss_le := iid_miss_le s

/-! ## Independent positions without repeats -/

/-- `s` independent uniform positions with repeats removed. At most `s` distinct positions are
read, and a miss has probability at most `(|good| / |ι|) ^ s` (`dedup_miss_le`). -/
def dedup (ι : Type*) [Fintype ι] [DecidableEq ι] (s : ℕ) : PositionSampler ι (Fin s → ι) where
  sample := fun c => (List.ofFn c : Multiset ι).dedup
  queries := s
  miss := densityPow ι s

/-- **Miss bound of deduplicated positions.** The fraction of challenges whose deduplicated sample
lies in `good` is at most `(|good| / |ι|) ^ s`. Removing repeats does not change which positions
are in the sample, so the count is that of `iid`. -/
theorem dedup_miss_le (s : ℕ) (good : Finset ι) :
    ((dedup ι s).missCount good : ℚ) / Fintype.card (Fin s → ι) ≤ densityPow ι s good.card := by
  have h : (dedup ι s).missCount good = (iid ι s).missCount good := by
    unfold missCount
    congr 1
    ext c
    simp [dedup, iid]
  rw [h]
  exact iid_miss_le s good

/-- `dedup` obeys the sampler miss bound. -/
theorem dedup_missBound (s : ℕ) : (dedup ι s).MissBound where
  card_sample_le := fun c => by
    refine (Multiset.card_le_card (Multiset.dedup_le (List.ofFn c : Multiset ι))).trans ?_
    simp [dedup]
  miss_le := dedup_miss_le s

/-! ## Uniform subsets -/

/-- A uniform subset of `s` positions: the challenge is a member of `powersetCard s univ`, and the
sample is its elements. Exactly `s` distinct positions are read, and a miss has probability at
most `(|good| / |ι|) ^ s`. The challenge space is empty when `s > |ι|`. -/
def subset (ι : Type*) [Fintype ι] (s : ℕ) :
    PositionSampler ι (powersetCard s (univ : Finset ι) : Finset (Finset ι)) where
  sample := fun c => c.val.val
  queries := s
  miss := densityPow ι s

/-- Drawing only good positions is at most as likely without replacement as with replacement. -/
private theorem choose_ratio_le {g n : ℕ} (s : ℕ) (h : g ≤ n) :
    (g.choose s : ℚ) / n.choose s ≤ ((g : ℚ) / n) ^ s := by
  by_cases hs : s ≤ n
  · have hn : 0 < n ^ s := by
      cases s with
      | zero => simp
      | succ s => exact Nat.pow_pos (by omega)
    rw [div_pow, ← Nat.cast_pow, ← Nat.cast_pow,
      div_le_div_iff₀ (Nat.cast_pos.mpr (Nat.choose_pos hs)) (Nat.cast_pos.mpr hn)]
    norm_cast
    clear hs hn
    induction s with
    | zero => simp
    | succ s ih =>
      have hstep : (g - s) * n ≤ (n - s) * g := by
        rw [Nat.sub_mul, Nat.sub_mul, Nat.mul_comm n g]
        exact Nat.sub_le_sub_left (Nat.mul_le_mul_left s h) _
      apply Nat.le_of_mul_le_mul_left _ (show 0 < s + 1 from Nat.succ_pos s)
      calc
        _ = (g.choose (s + 1) * (s + 1)) * (n ^ s * n) := by rw [pow_succ]; ac_rfl
        _ = (g.choose s * n ^ s) * ((g - s) * n) := by rw [Nat.choose_succ_right_eq]; ac_rfl
        _ ≤ (g ^ s * n.choose s) * ((n - s) * g) := Nat.mul_le_mul ih hstep
        _ = (g ^ s * g) * (n.choose s * (n - s)) := by ac_rfl
        _ = (s + 1) * (g ^ (s + 1) * n.choose (s + 1)) := by
          rw [pow_succ, ← Nat.choose_succ_right_eq]
          ac_rfl
  · rw [Nat.choose_eq_zero_of_lt (lt_of_not_ge hs), Nat.cast_zero, div_zero]
    positivity

/-- **Miss bound of uniform subsets.** The fraction of subsets of size `s` that lie in `good` is at
most `(|good| / |ι|) ^ s`. The proof counts exactly `choose |good| s` of the `choose |ι| s`
subsets. -/
theorem subset_miss_le (s : ℕ) (good : Finset ι) :
    ((subset ι s).missCount good : ℚ) /
      Fintype.card (powersetCard s (univ : Finset ι) : Finset (Finset ι)) ≤
        densityPow ι s good.card := by
  have hcount : (subset ι s).missCount good = good.card.choose s := by
    rw [missCount_eq, ← card_powersetCard]
    refine card_bij (fun c _ => c.val) ?_ (fun _ _ _ _ h => Subtype.ext h) ?_
    · intro c hc
      exact mem_powersetCard.mpr
        ⟨fun _ hq => (mem_filter.mp hc).2 _ hq, (mem_powersetCard.mp c.property).2⟩
    · intro a ha
      obtain ⟨hsub, hcard⟩ := mem_powersetCard.mp ha
      refine ⟨⟨a, mem_powersetCard.mpr ⟨subset_univ _, hcard⟩⟩, ?_, rfl⟩
      exact mem_filter.mpr ⟨mem_univ _, fun _ hq => hsub hq⟩
  rw [hcount, Fintype.card_coe, card_powersetCard, card_univ]
  exact choose_ratio_le s good.card_le_univ

/-- `subset` obeys the sampler miss bound. -/
theorem subset_missBound (s : ℕ) : (subset ι s).MissBound where
  card_sample_le := fun c => (mem_powersetCard.mp c.property).2.le
  miss_le := subset_miss_le s

/-! ## Full enumeration -/

/-- The miss bound of full enumeration: zero unless `good` is the whole domain. -/
def fullMiss (ι : Type*) [Fintype ι] (g : ℕ) : ℚ :=
  if g < Fintype.card ι then 0 else 1

/-- Full enumeration: the challenge space is `Unit` and the sample is every position. It reads
`|ι|` positions, and no challenge misses a `good` set that is not the whole domain. -/
def full (ι : Type*) [Fintype ι] : PositionSampler ι Unit where
  sample := fun _ => (univ : Finset ι).val
  queries := Fintype.card ι
  miss := fullMiss ι

/-- **Miss bound of full enumeration.** The miss fraction is at most `fullMiss`: the sample is the
whole domain, so a miss happens only when `good` is the whole domain. -/
theorem full_miss_le (good : Finset ι) :
    ((full ι).missCount good : ℚ) / Fintype.card Unit ≤ fullMiss ι good.card := by
  by_cases h : good = univ
  · subst good
    simp [full, missCount, fullMiss]
  · have hlt := good.card_lt_iff_ne_univ.mpr h
    have hmiss : ¬ ∀ q ∈ (univ : Finset ι).val, q ∈ good :=
      fun hall => h (Subset.antisymm (subset_univ _) fun q hq => hall q hq)
    simp only [fullMiss, hlt, ↓reduceIte, missCount, full, hmiss, filter_false]
    simp

/-- `full` obeys the sampler miss bound. -/
theorem full_missBound : (full ι).MissBound where
  card_sample_le := fun _ => by simp [full]
  miss_le := full_miss_le

/-- Full enumeration misses a proper subset of the domain with probability zero. -/
theorem full_miss_eq_zero (good : Finset ι) (h : good ≠ univ) :
    (full ι).missCount good = 0 := by
  have hle := full_miss_le good
  simpa [fullMiss, good.card_lt_iff_ne_univ.mpr h] using hle

end PositionSampler

end Whir
