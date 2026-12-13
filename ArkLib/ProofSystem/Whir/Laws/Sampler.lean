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

/-!
# Position samplers

After the prover commits, the WHIR verifier samples query positions in the domain `ι` of the
word it checks. A sampler turns a challenge `c : C` into the multiset of positions to read. Its
*miss law* bounds, for every fixed set `good` of positions, the number of challenges whose
positions all lie in `good`. A word far from the code has a small agreement set `good` with each
candidate codeword, and the verifier rejects unless it misses the disagreement.

The sampler records its positions as a multiset, so a sampler with repeats keeps the repeats and
a deduplicated sampler does not. Membership is decidable, so the miss law is a count of
challenges that a program can evaluate.

## Main definitions

* `Whir.PositionSampler ι C`: a map `sample : C → Multiset ι` with a query count bound and a
  miss bound.
* `Whir.PositionSampler.Law`: the query count law and the miss law of a sampler.
* `Whir.PositionSampler.missCount S good`: the number of challenges whose positions all lie in
  `good`.
* `Whir.PositionSampler.iid ι s`: `s` independent uniform positions, repeats kept.
* `Whir.PositionSampler.dedup ι s`: the same positions with repeats removed.
* `Whir.PositionSampler.subset ι s`: a uniform subset of size `s`.
* `Whir.PositionSampler.full ι`: all positions, with the trivial challenge space `Unit`.

## Main statements

* `Whir.PositionSampler.iid_law`, `dedup_law`, `subset_law`, `full_law`: the four samplers obey
  their laws.
* `Whir.PositionSampler.iid_miss_le`: exactly `|good| ^ s` of the `|ι| ^ s` challenges of `iid`
  miss. The count is `Finset.card_filter_forall_mem_fin`.
* `Whir.PositionSampler.dedup_miss_le`: removing repeats does not change membership, so `dedup`
  has the same miss count.
* `Whir.PositionSampler.subset_miss_le`: `choose |good| s` of the `choose |ι| s` subsets miss,
  which is at most `(|good| / |ι|) ^ s`.
* `Whir.PositionSampler.full_miss_le`: no challenge misses unless `good` is the whole domain.

## Implementation notes

The miss bound `miss` is a function of `|good|`, with the domain size fixed by the type `ι`, so
that it also covers an empty domain. The error of a stage that repeats a sampler per candidate
is the union bound over the list of candidates (`Finset.card_filter_exists_le`).

## References

* [Arnon, G., Chiesa, A., Fenzi, G., and Yogev, E., *WHIR: Reed–Solomon Proximity Testing
    with Super-Fast Verification*][ACFY24]
* leanVM, `formal/lean_vm/LeanVM/Protocol/ToArkLib/Whir/Counting.lean` at commit `273ee9794`,
  the source of the query count.
-/

@[expose] public section

namespace Whir

open Finset

/-- A position sampler on the domain `ι` with challenge space `C`. The challenge `c` selects the
multiset `sample c` of positions to read. At most `queries` positions are meant to be read, and
for every fixed set `good` of positions, the fraction of challenges whose positions all lie in
`good` is meant to be at most `miss |good|`. `PositionSampler.Law` states both. -/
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

/-- The law of a position sampler: a query count bound and the miss law. -/
structure Law [Fintype C] [DecidableEq ι] [Fintype ι] (S : PositionSampler ι C) : Prop where
  /-- Every challenge reads at most `queries` positions. -/
  card_sample_le : ∀ c, Multiset.card (S.sample c) ≤ S.queries
  /-- **Miss law.** For every fixed `good`, the fraction of challenges whose positions all lie in
  `good` is at most `miss |good|`. -/
  miss_le : ∀ good : Finset ι,
    (S.missCount good : ℚ) / Fintype.card C ≤ S.miss good.card

variable [Fintype ι] [DecidableEq ι] [Fintype C]

/-- **Union bound over candidates.** Let `good U` be the set of positions where the candidate `U`
agrees with the word. If at most `N` challenges have all their positions in `good U`, for each
member `U` of a finite list `L`, then at most `|L| * N` challenges do so for some member. -/
theorem Law.card_miss_exists_le {S : PositionSampler ι C} (_hS : S.Law) {X : Type*}
    (L : Finset X) (good : X → Finset ι) {N : ℕ} (h : ∀ U ∈ L, S.missCount (good U) ≤ N) :
    (univ.filter fun c : C => ∃ U ∈ L, ∀ q ∈ S.sample c, q ∈ good U).card ≤ L.card * N := by
  sorry

/-- The density `(g / |ι|) ^ s` of a set of `g` good positions, raised to the number of
queries. -/
def densityPow (ι : Type*) [Fintype ι] (s g : ℕ) : ℚ :=
  ((g : ℚ) / Fintype.card ι) ^ s

/-! ## Independent positions with repeats -/

/-- `s` independent uniform positions with repeats: the challenge is a vector `Fin s → ι`, and
the sample is its entries. At most `s` positions are read, and a miss has probability
`(|good| / |ι|) ^ s`. -/
def iid (ι : Type*) [Fintype ι] (s : ℕ) : PositionSampler ι (Fin s → ι) where
  sample := fun c => (List.ofFn c : Multiset ι)
  queries := s
  miss := densityPow ι s

/-- **Miss law of independent positions.** Exactly `|good| ^ s` of the `|ι| ^ s` challenges send
every query into `good`, so the miss fraction is `(|good| / |ι|) ^ s`. -/
theorem iid_miss_le (s : ℕ) (good : Finset ι) :
    ((iid ι s).missCount good : ℚ) / Fintype.card (Fin s → ι) ≤ densityPow ι s good.card := by
  sorry

/-- `iid` obeys the sampler law. -/
theorem iid_law (s : ℕ) : (iid ι s).Law where
  card_sample_le := fun c => by simp [iid]
  miss_le := iid_miss_le s

/-! ## Independent positions without repeats -/

/-- `s` independent uniform positions with repeats removed. At most `s` distinct positions are
read, and a miss has probability `(|good| / |ι|) ^ s`. -/
def dedup (ι : Type*) [Fintype ι] [DecidableEq ι] (s : ℕ) : PositionSampler ι (Fin s → ι) where
  sample := fun c => (List.ofFn c : Multiset ι).dedup
  queries := s
  miss := densityPow ι s

/-- **Miss law of deduplicated positions.** Removing repeats does not change which positions are
in the sample, so the miss fraction is that of `iid`. -/
theorem dedup_miss_le (s : ℕ) (good : Finset ι) :
    ((dedup ι s).missCount good : ℚ) / Fintype.card (Fin s → ι) ≤ densityPow ι s good.card := by
  sorry

/-- `dedup` obeys the sampler law. -/
theorem dedup_law (s : ℕ) : (dedup ι s).Law where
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
  sample := fun c => c.1.val
  queries := s
  miss := densityPow ι s

/-- **Miss law of uniform subsets.** Exactly `choose |good| s` of the `choose |ι| s` subsets of
size `s` lie in `good`. This fraction is at most `(|good| / |ι|) ^ s`. -/
theorem subset_miss_le (s : ℕ) (good : Finset ι) :
    ((subset ι s).missCount good : ℚ) /
      Fintype.card (powersetCard s (univ : Finset ι) : Finset (Finset ι)) ≤
        densityPow ι s good.card := by
  sorry

/-- `subset` obeys the sampler law. -/
theorem subset_law (s : ℕ) : (subset ι s).Law where
  card_sample_le := fun c => (mem_powersetCard.mp c.2).2.le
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

/-- **Miss law of full enumeration.** The sample is the whole domain, so a miss happens only when
`good` is the whole domain. -/
theorem full_miss_le (good : Finset ι) :
    ((full ι).missCount good : ℚ) / Fintype.card Unit ≤ fullMiss ι good.card := by
  sorry

/-- `full` obeys the sampler law. -/
theorem full_law : (full ι).Law where
  card_sample_le := fun _ => by simp [full]
  miss_le := full_miss_le

/-- Full enumeration misses a proper subset of the domain with probability zero. -/
theorem full_miss_eq_zero (good : Finset ι) (h : good ≠ univ) :
    (full ι).missCount good = 0 := by
  sorry

end PositionSampler

end Whir
