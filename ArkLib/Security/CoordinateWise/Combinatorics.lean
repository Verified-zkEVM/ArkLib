/-
Copyright (c) 2024-2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tobias Rothmann
-/
module

public import ToMathlib.Combinatorics.CoordinateWise

/-!
  # The combinatorics of coordinate-wise special soundness

  The star families that coordinate-wise special soundness extracts from, as pure combinatorics on
  vectors with no protocol in sight.

  - `CoordEq i x y` (the relation `≡ᵢ`): `x` and `y` differ at coordinate `i` and nowhere else; it
    is VCVio's `Function.DiffersOnlyAt`.
  - `IsSpecialSoundFamily ℓ k c`: the family `c` of `ℓ (k - 1) + 1` vectors in `S^ℓ` is
    `SS(S, ℓ, k)`, a centre with `k - 1` siblings differing from it at each coordinate alone.
  - `IsBlockSpecialSoundFamily k c`: the same with a threshold `k u` and an alphabet `S u` per
    coordinate.

  The structures and the special-soundness predicates built on them are in `Homogeneous.lean`,
  `BlockStructure.lean` and `Basic.lean` under
  `ArkLib/OracleReduction/Security/CoordinateWiseSpecialSoundness/`.

  ## References

  `IsSpecialSoundFamily` renders `SS(S, ℓ, k)` from [FMN24] §2.9, used in Definitions 2.29–2.30,
  and [NOZ26] §2.3.

  * [Fenzi, G., Moghaddas, H., and Nguyen, N. K., *Lattice-Based Polynomial Commitments: Towards
      Asymptotic and Concrete Efficiency*][FMN24]
  * [Nguyen, N. K., O'Rourke, G., and Zhang, J., *Hachi: Efficient Lattice-Based Multilinear
      Polynomial Commitments over Extension Fields*][NOZ26]
-/

@[expose] public section

namespace CoordinateWise

/-! ## The combinatorial structure `SS(S, ℓ, k)`

These definitions are pure combinatorics on vectors in `S^ℓ ≃ (Fin ℓ → S)`, independent of any
protocol.
-/

variable {S : Type*}

/-- The relation `x ≡ᵢ y`: the coordinate-vectors `x` and `y` agree in every coordinate except the
  `i`-th, where they differ. For `ℓ = 1` this is just `x 0 ≠ y 0`. Coordinate `u` may have its own
  alphabet `S u`; a vector over one alphabet is the case `S u = T` for all `u`, and its call sites
  elaborate unchanged. It is VCVio's `Function.DiffersOnlyAt` at coordinates `Fin ℓ`. -/
abbrev CoordEq {ℓ : ℕ} {S : Fin ℓ → Type*} (i : Fin ℓ) (x y : (u : Fin ℓ) → S u) : Prop :=
  Function.DiffersOnlyAt i x y

/-- `≡ᵢ` is decidable over decidable alphabets: finitely many coordinates, each compared by
`DecidableEq`. This is what lets the star-center search (`CoordinateWise.SingleRound.central` /
`sib`) run rather than choose classically, hence what keeps tree extractors executable. -/
instance instDecidableCoordEq {ℓ : ℕ} {S : Fin ℓ → Type*} [∀ u, DecidableEq (S u)] (i : Fin ℓ)
    (x y : (u : Fin ℓ) → S u) : Decidable (CoordEq i x y) := by
  unfold CoordEq Function.DiffersOnlyAt; infer_instance

/-- A family of `ℓ·(k-1)+1` coordinate-vectors `c` is coordinate-wise special sound if its
vectors are pairwise distinct and it has a central index with `k-1` siblings for each coordinate.
Those siblings agree with the center off that coordinate and differ from it there.

The index type fixes the branching arity. `Function.Injective c` excludes repeated vectors;
since siblings agree off the selected coordinate, their values at that coordinate are pairwise
distinct as well. -/
def IsSpecialSoundFamily (ℓ k : ℕ) (c : Fin (ℓ * (k - 1) + 1) → (Fin ℓ → S)) : Prop :=
  Function.Injective c ∧
  ∃ e : Fin (ℓ * (k - 1) + 1),
    ∀ i : Fin ℓ, ∃ J : Finset (Fin (ℓ * (k - 1) + 1)),
      e ∉ J ∧ J.card = k - 1 ∧ ∀ j ∈ J, CoordEq i (c e) (c j)

/-- For `ℓ = 1`, coordinate-wise special soundness is ordinary `k`-special soundness: the challenge
  values are distinct, and there is a central vector together with `k - 1` siblings differing in the
  single coordinate — i.e. `k` pairwise-distinct challenge values. -/
theorem isSpecialSoundFamily_one {k : ℕ} (c : Fin (1 * (k - 1) + 1) → (Fin 1 → S)) :
    IsSpecialSoundFamily 1 k c ↔
      Function.Injective c ∧
      ∃ e, ∃ J : Finset (Fin (1 * (k - 1) + 1)),
        e ∉ J ∧ J.card = k - 1 ∧ ∀ j ∈ J, c e 0 ≠ c j 0 := by
  unfold IsSpecialSoundFamily CoordEq
  constructor
  · rintro ⟨hinj, e, h⟩
    obtain ⟨J, hJ⟩ := h 0
    exact ⟨hinj, e, J, hJ.1, hJ.2.1, fun j hj => (hJ.2.2 j hj).1⟩
  · rintro ⟨hinj, e, J, heJ, hcard, hdiff⟩
    refine ⟨hinj, e, fun i => ?_⟩
    have hi : i = 0 := Subsingleton.elim _ _
    subst hi
    refine ⟨J, heJ, hcard, fun j hj => ⟨hdiff j hj, fun j' hj' => ?_⟩⟩
    exact absurd (Subsingleton.elim _ _) hj'

/-- For a single coordinate (`ℓ = 1`), membership in the special-sound family `SS(S, 1, k)` is
  exactly injectivity of the `k` challenge vectors: a central vector together with `k-1` siblings
  differing in the unique coordinate is just `k` pairwise-distinct values. This is the cleaner
  `ℓ = 1` characterization underlying the bridge to plain `k`-special soundness. -/
theorem isSpecialSoundFamily_one_iff_injective {k : ℕ}
    (c : Fin (1 * (k - 1) + 1) → (Fin 1 → S)) :
    IsSpecialSoundFamily 1 k c ↔ Function.Injective c := by
  rw [isSpecialSoundFamily_one]
  refine ⟨fun h => h.1, fun hinj => ⟨hinj, 0, Finset.univ.erase 0,
    Finset.notMem_erase _ _, ?_, ?_⟩⟩
  · rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]; omega
  · intro j hj h0
    exact (Finset.ne_of_mem_erase hj)
      (hinj (funext fun x => by obtain rfl : x = 0 := Subsingleton.elim x 0; exact h0)).symm

/-! ### A threshold per coordinate and an alphabet per coordinate

The family below drops both restrictions of `IsSpecialSoundFamily`: coordinate `u` has its own
alphabet `S u` and its own threshold `k u`. It carries the temporary name
`IsBlockSpecialSoundFamily` while `BlockCWSSStructure` coexists with `CWSSStructure`. -/

section Block

variable {ℓ : ℕ} {S : Fin ℓ → Type*}

/-- A family of coordinate vectors is a **star** with thresholds `k` when its vectors are pairwise
distinct and it has a center with `k u - 1` siblings for every coordinate `u`. The siblings agree
with the center off `u` and differ from it at `u`.

The size `N` of the family is not fixed here. A star has at least `1 + ∑ u, (k u - 1)` members
(`IsBlockSpecialSoundFamily.card_ge`). A threshold `k u` of `0` or `1` asks for no sibling at
coordinate `u`. -/
def IsBlockSpecialSoundFamily {N : ℕ} (k : Fin ℓ → ℕ) (c : Fin N → ((u : Fin ℓ) → S u)) : Prop :=
  Function.Injective c ∧
  ∃ e : Fin N, ∀ i : Fin ℓ, ∃ J : Finset (Fin N),
    e ∉ J ∧ J.card = k i - 1 ∧ ∀ j ∈ J, CoordEq i (c e) (c j)

instance instDecidableIsBlockSpecialSoundFamily [∀ u, DecidableEq (S u)] {N : ℕ} (k : Fin ℓ → ℕ)
    (c : Fin N → ((u : Fin ℓ) → S u)) : Decidable (IsBlockSpecialSoundFamily k c) := by
  unfold IsBlockSpecialSoundFamily
  infer_instance

/-- With one alphabet and one threshold for all coordinates, the star condition is the one of
`IsSpecialSoundFamily`. -/
theorem isSpecialSoundFamily_iff_isBlockSpecialSoundFamily {T : Type*} {k : ℕ}
    (c : Fin (ℓ * (k - 1) + 1) → (Fin ℓ → T)) :
    IsSpecialSoundFamily ℓ k c ↔ IsBlockSpecialSoundFamily (S := fun _ => T) (fun _ => k) c :=
  Iff.rfl

variable {N M : ℕ} {k : Fin ℓ → ℕ} {c : Fin N → ((u : Fin ℓ) → S u)}

/-- Reindexing a star along an equivalence of index types gives a star. -/
theorem IsBlockSpecialSoundFamily.comp_equiv (h : IsBlockSpecialSoundFamily k c)
    (e : Fin M ≃ Fin N) : IsBlockSpecialSoundFamily k (c ∘ e) := by
  obtain ⟨hinj, c₀, hc⟩ := h
  refine ⟨hinj.comp e.injective, e.symm c₀, fun i => ?_⟩
  obtain ⟨J, hJ₀, hJcard, hJ⟩ := hc i
  refine ⟨J.map e.symm.toEmbedding, ?_, ?_, ?_⟩
  · simpa [Finset.mem_map_equiv] using hJ₀
  · simpa using hJcard
  · intro j hj
    rw [Finset.mem_map_equiv] at hj
    simpa using hJ (e j) (by simpa using hj)

/-- Being a star does not depend on how the index type is presented. -/
theorem isBlockSpecialSoundFamily_comp_equiv_iff (e : Fin M ≃ Fin N) :
    IsBlockSpecialSoundFamily k (c ∘ e) ↔ IsBlockSpecialSoundFamily k c := by
  refine ⟨fun h => ?_, fun h => h.comp_equiv e⟩
  simpa [Function.comp_def] using h.comp_equiv e.symm

/-- A star with thresholds `k` has at least `1 + ∑ u, (k u - 1)` members: the siblings of
different coordinates are different, and none is the center. -/
theorem IsBlockSpecialSoundFamily.card_ge (h : IsBlockSpecialSoundFamily k c) :
    ∑ u, (k u - 1) + 1 ≤ N := by
  classical
  obtain ⟨_, e, hstar⟩ := h
  choose J hJe hJcard hJ using hstar
  have hdisj : (Set.univ : Set (Fin ℓ)).PairwiseDisjoint J := by
    intro i _ i' _ hii'
    rw [Function.onFun, Finset.disjoint_left]
    intro j hj hj'
    exact (hJ i' j hj').1 ((hJ i j hj).2 i' (Ne.symm hii'))
  have hcard : (insert e (Finset.univ.biUnion J)).card = ∑ u, (k u - 1) + 1 := by
    rw [Finset.card_insert_of_notMem, Finset.card_biUnion (fun i _ i' _ hii' => hdisj trivial
      trivial hii')]
    · simp [hJcard]
    · simpa using fun i => hJe i
  calc ∑ u, (k u - 1) + 1 = (insert e (Finset.univ.biUnion J)).card := hcard.symm
    _ ≤ Fintype.card (Fin N) := Finset.card_le_univ _
    _ = N := Fintype.card_fin N

end Block

end CoordinateWise
