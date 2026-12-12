/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tom Wambsgans, scaraven, Quang Dao

Derived-source notice:
Copyright (c) 2026 leanEthereum
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tom Wambsgans, scaraven
Modified for ArkLib: set-system statements moved to namespace `Finset`, and the list hypotheses
restated for an arbitrary code with `Code.agree`.
Source: leanVM (https://github.com/leanEthereum/leanVM), commit
273ee9794677b73d2051d8882ae478e30afbd937, file
formal/lean_vm/LeanVM/Protocol/ToArkLib/Whir/Johnson.lean
-/
module

public import ArkLib.Data.CodingTheory.Basic.Distance
public import ArkLib.Data.Finset.PairwiseIntersection
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# The Johnson bound in real form

Let the ambient type have `n > 0` elements, and let `r, η ≥ 0`. Take a finite family of sets,
each with at least `(√r + η) n` elements, any two of which meet in at most `r n` elements. Then
the family has `|L|` members with

`|L| (2 η √r + η²) ≤ 1 - r`.

For `r, η > 0` this gives `|L| ≤ 1 / (2 η √r)`. The proof rounds the two thresholds to the
integers `⌈(√r + η) n⌉₊` and `⌊r n⌋₊` and applies the division-free incidence count
`Finset.card_mul_sq_sub_card_mul_le_of_inter_card_le`.

The first form holds at `r = 0`, where it reads `|L| η² ≤ 1`: sets of at least `η n` elements
that are pairwise disjoint. The second form needs `r > 0`, because `1 / 0 = 0` in Lean. No upper
bound on `η` is assumed. If `(√r + η) n > n`, no set is large enough, so the family is empty.

`Code.finset_card_le_johnson` applies the bound to codewords. If distinct codewords agree in at
most `D ≤ r n` coordinates, at most `1 / (2 η √r)` of them agree with a received word in at least
`(√r + η) n` coordinates. The alphabet and the code are arbitrary. For the exact integral bound
`⌊n (A - D) / (A² - n D)⌋` see `Code.finset_card_le_pairwiseJohnson`.

## Main statements

* `Finset.card_mul_johnson_le_of_inter_card_le`: `|L| (2 η √r + η²) ≤ 1 - r` for a nonempty
  family, with `r, η ≥ 0`.
* `Finset.card_le_johnson_of_inter_card_le`: `|L| ≤ 1 / (2 η √r)`, with `r, η > 0`.
* `Code.finset_card_le_johnson`: the same bound for a finite family of codewords.

## References

* [Joh62]
-/

@[expose] public section

namespace Finset

variable {ι β : Type*} [Fintype ι] [DecidableEq ι]

/-- **Johnson bound, real form, for a nonempty family.** Let the ambient type have `n > 0`
elements and let `r, η ≥ 0`. If every set `T b` with `b ∈ L` has at least `(√r + η) n` elements
and the sets of distinct members meet in at most `r n` elements, then
`|L| (2 η √r + η²) ≤ 1 - r`.

The statement covers `r = 0`, where it reads `|L| η² ≤ 1`. -/
theorem card_mul_johnson_le_of_inter_card_le (L : Finset β) (T : β → Finset ι) {r η : ℝ}
    (hn : 0 < Fintype.card ι) (hr : 0 ≤ r) (hη : 0 ≤ η) (hL : L.Nonempty)
    (hclose : ∀ b ∈ L, (√r + η) * Fintype.card ι ≤ (T b).card)
    (hpair : ∀ b ∈ L, ∀ b' ∈ L, b ≠ b' → ((T b ∩ T b').card : ℝ) ≤ r * Fintype.card ι) :
    (L.card : ℝ) * (2 * η * √r + η ^ 2) ≤ 1 - r := by
  sorry

/-- **Johnson bound, real form.** Let the ambient type have `n > 0` elements and let
`r, η > 0`. If every set `T b` with `b ∈ L` has at least `(√r + η) n` elements and the sets of
distinct members meet in at most `r n` elements, then `|L| ≤ 1 / (2 η √r)`.

The family may be empty. -/
theorem card_le_johnson_of_inter_card_le (L : Finset β) (T : β → Finset ι) {r η : ℝ}
    (hn : 0 < Fintype.card ι) (hr : 0 < r) (hη : 0 < η)
    (hclose : ∀ b ∈ L, (√r + η) * Fintype.card ι ≤ (T b).card)
    (hpair : ∀ b ∈ L, ∀ b' ∈ L, b ≠ b' → ((T b ∩ T b').card : ℝ) ≤ r * Fintype.card ι) :
    (L.card : ℝ) ≤ 1 / (2 * η * √r) := by
  sorry

end Finset

namespace Code

/-- **Johnson bound for a finite family of codewords.** Let the code `C` have `n > 0`
coordinates, and let distinct codewords agree in at most `D` coordinates, where `D ≤ r n` and
`r, η > 0`. If every member of `T` is a codeword that agrees with `received` in at least
`A ≥ (√r + η) n` coordinates, then `|T| ≤ 1 / (2 η √r)`.

The alphabet and the code may be infinite. -/
theorem finset_card_le_johnson {ι alphabet : Type*} [Fintype ι] [DecidableEq alphabet]
    (C : Set (ι → alphabet)) (received : ι → alphabet) (D A : ℕ) {r η : ℝ}
    (hn : 0 < Fintype.card ι) (hr : 0 < r) (hη : 0 < η)
    (hD : (D : ℝ) ≤ r * Fintype.card ι)
    (hpair : ∀ c ∈ C, ∀ c' ∈ C, c ≠ c' → agree c c' ≤ D)
    (hA : (√r + η) * Fintype.card ι ≤ A)
    (T : Finset (ι → alphabet)) (hT : ∀ c ∈ T, c ∈ C ∧ A ≤ agree c received) :
    (T.card : ℝ) ≤ 1 / (2 * η * √r) := by
  sorry

end Code
