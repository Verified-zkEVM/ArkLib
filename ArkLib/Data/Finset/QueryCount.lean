/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tom Wambsgans, scaraven, Quang Dao

Derived-source notice:
Copyright (c) 2026 leanEthereum
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tom Wambsgans, scaraven
Modified for ArkLib: namespace `Finset`, rewritten docstrings, query and union-bound counts only
Source: https://github.com/leanEthereum/leanVM/tree/273ee9794677b73d2051d8882ae478e30afbd937
formal/lean_vm/LeanVM/Protocol/ToArkLib/Whir/Counting.lean
-/
module

public import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators

/-!
# Counting query vectors and bad challenges

Two counts recur in round-by-round soundness analyses such as WHIR's.

A verifier that makes `|Q|` queries into a domain `ι` draws a map `x : Q → ι`. If a word is far
from the code, its agreement set `A ⊆ ι` with each candidate codeword is small. Exactly
`|A| ^ |Q|` of the `|ι| ^ |Q|` query maps send every query into `A`, repeated queries included.
Suppose the verifier samples uniformly with replacement from a nonempty domain `ι` and the
candidate is fixed before sampling. Then `(|A| / |ι|) ^ |Q|` is the probability that every query
lands in that candidate's agreement set. It bounds the error if this event is necessary for
acceptance. The Lean count itself needs no sampling assumptions.

A challenge is bad for a finite list `L` of candidates when it is bad for some member of `L`. If
each member has at most `N` bad challenges, at most `|L| * N` challenges are bad for the list.

## Main statements

* `Finset.card_filter_forall_mem`: exactly `|A| ^ |Q|` maps `x : Q → ι` send every point of `Q`
  into `A`.
* `Finset.card_filter_forall_mem_fin`: the same for `t` queries `x : Fin t → ι`, giving `|A| ^ t`.
* `Finset.card_filter_exists_le`: if each member of `L` has at most `N` bad challenges, at most
  `|L| * N` challenges are bad for some member.

## References

* [Arnon, G., Chiesa, A., Fenzi, G., and Yogev, E., *WHIR: Reed–Solomon Proximity Testing
    with Super-Fast Verification*][ACFY24]
* leanVM, `formal/lean_vm/LeanVM/Protocol/ToArkLib/Whir/Counting.lean` at commit `273ee9794`,
  the source of these counts.
-/

@[expose] public section

namespace Finset

/-! ## Queries -/

/-- **Query count.** Exactly `|A| ^ |Q|` maps `x : Q → ι` send every point of `Q` into `A`.
Distinct points of `Q` may be sent to the same point of `ι`. -/
theorem card_filter_forall_mem {Q ι : Type*} [Fintype Q] [DecidableEq Q] [Fintype ι]
    (A : Finset ι) [DecidablePred fun x : Q → ι ↦ ∀ q, x q ∈ A] :
    (univ.filter fun x : Q → ι ↦ ∀ q, x q ∈ A).card = A.card ^ Fintype.card Q := by
  have h : (univ.filter fun x : Q → ι ↦ ∀ q, x q ∈ A) = Fintype.piFinset fun _ ↦ A := by
    ext x
    simp
  rw [h, Fintype.card_piFinset, prod_const, card_univ]

/-- **Query count for `t` queries.** Exactly `|A| ^ t` query vectors `x : Fin t → ι` land in `A`
at every query. For `t = 0` the count is `1`: the empty query vector lands in every set. -/
theorem card_filter_forall_mem_fin {ι : Type*} [Fintype ι] (A : Finset ι)
    (t : ℕ) [DecidablePred fun x : Fin t → ι ↦ ∀ q, x q ∈ A] :
    (univ.filter fun x : Fin t → ι ↦ ∀ q, x q ∈ A).card = A.card ^ t := by
  rw [card_filter_forall_mem, Fintype.card_fin]

/-! ## Union bound -/

/-- **Union bound over a list.** Let `bad U` be the set of challenges that are bad for the
candidate `U`. If every member of the finite list `L` has at most `N` bad challenges, then at most
`|L| * N` challenges are bad for some member of `L`. -/
theorem card_filter_exists_le {X G : Type*} [Fintype G] (L : Finset X)
    (bad : X → G → Prop) [∀ U, DecidablePred (bad U)]
    [DecidablePred fun s ↦ ∃ U ∈ L, bad U s] {N : ℕ}
    (h : ∀ U ∈ L, (univ.filter (bad U)).card ≤ N) :
    (univ.filter fun s ↦ ∃ U ∈ L, bad U s).card ≤ L.card * N := by
  classical
  calc
    _ ≤ (L.biUnion fun U ↦ univ.filter (bad U)).card := by
      refine card_le_card fun s hs ↦ ?_
      obtain ⟨U, hU, hb⟩ := (mem_filter.mp hs).2
      exact mem_biUnion.mpr ⟨U, hU, mem_filter.mpr ⟨mem_univ _, hb⟩⟩
    _ ≤ L.card * N := card_biUnion_le_card_mul L _ N h

end Finset
