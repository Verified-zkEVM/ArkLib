/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks, Aleksei Voskresenskii
-/
module

public import ArkLib.Data.CodingTheory.Basic.Distance

/-!
# Erasure decoding

Fewer than `Code.minDist C` erasures leave at most one codeword consistent with the
observed word. Equivalently, a code of minimum distance `d` corrects `d - 1` erasures.

An `ErasureDecoder` takes a received word and a finite set of retained coordinates.
It returns the unique agreeing codeword when one exists and `none` otherwise.
An explicit enumeration of the code gives an executable reference implementation.

For interleaved words, the outer coordinate indexes columns and the inner coordinate
indexes rows. The interleaved decoder uses the same retained columns for every row
and propagates failure from any row.

## Main declarations

* `CodingTheory.eq_of_consistent_with_erased`
* `CodingTheory.ErasureDecoder`
* `CodingTheory.ErasureDecoder.decode_eq_some_iff_of_lt_minDist`
* `CodingTheory.ErasureDecoder.ofList`
* `CodingTheory.ErasureDecoder.interleaved`
* `CodingTheory.ErasureDecoder.interleaved_decode_eq_none_iff`

## References

* [Guruswami, V., Rudra, A., and Sudan, M., *Essential Coding Theory*][codingtheory]
* [Arnon, G., Boneh, D., and Fenzi, G., *Open Problems in List Decoding and Correlated
    Agreement*][ABF26]

Parts of this file were produced with Codex (OpenAI) and Gemini (Google).
-/

@[expose] public section

namespace CodingTheory

open Code

section

variable {ι F : Type*} [Fintype ι]

/-- Two codewords consistent with the same partially-erased word `f`, where fewer than
`minDist C` coordinates are erased, are equal: they can disagree only on erased coordinates,
so their Hamming distance is below the minimum distance. -/
theorem eq_of_consistent_with_erased [DecidableEq F] {C : Set (ι → F)}
    {f : ι → Option F} {u v : ι → F} (hu : u ∈ C) (hv : v ∈ C)
    (hfu : ∀ i, f i = some (u i) ∨ f i = none)
    (hfv : ∀ i, f i = some (v i) ∨ f i = none)
    (hcard : (Finset.univ.filter (fun i ↦ f i = none)).card < Code.minDist C) :
    u = v := by
  -- `u` and `v` agree wherever `f` is not erased.
  have hsub : disagreementCols u v ⊆ Finset.univ.filter (fun i ↦ f i = none) := by
    intro i hi
    rw [mem_disagreementCols] at hi
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    rcases hfu i with h1 | h1
    · rcases hfv i with h2 | h2
      · exact absurd (Option.some.inj (h1.symm.trans h2)) hi
      · exact h2
    · exact h1
  exact Code.eq_of_disagreementCols_subset_of_card_lt_minDist hu hv _ hsub hcard

end

variable {ι F κ : Type*}

/-- A codeword completing the received word on all retained coordinates. -/
def IsErasureCompletion (C : Set (ι → F)) (w : ι → F) (S : Finset ι)
    (u : ι → F) : Prop :=
  u ∈ C ∧ ∀ i ∈ S, u i = w i

/-- An executable erasure decoder returning exactly the unique agreeing codeword.
Missing and ambiguous completions both result in failure. -/
structure ErasureDecoder (C : Set (ι → F)) where
  /-- Decode a received word using the retained coordinates. -/
  decode : (ι → F) → Finset ι → Option (ι → F)
  /-- Successful decoding is equivalent to being the unique completion. -/
  decode_eq_some_iff (w : ι → F) (S : Finset ι) (u : ι → F) :
    decode w S = some u ↔
      IsErasureCompletion C w S u ∧ ∀ v, IsErasureCompletion C w S v → v = u

namespace ErasureDecoder

variable {C : Set (ι → F)}

/-- Below the minimum distance, every agreeing codeword is recovered. -/
theorem decode_eq_some_iff_of_lt_minDist [Fintype ι] [DecidableEq F]
    (D : ErasureDecoder C) {w u : ι → F} {S : Finset ι}
    (hcard : Fintype.card ι - S.card < Code.minDist C) :
    D.decode w S = some u ↔ IsErasureCompletion C w S u := by
  classical
  rw [D.decode_eq_some_iff]
  refine ⟨And.left, fun hu ↦ ⟨hu, fun v hv ↦ ?_⟩⟩
  let f : ι → Option F := fun i ↦ if i ∈ S then some (w i) else none
  have herased : Finset.univ.filter (fun i ↦ f i = none) = Sᶜ := by
    ext i
    by_cases hi : i ∈ S <;> simp [f, hi]
  have hcons (x : ι → F) (hx : IsErasureCompletion C w S x) (i : ι) :
      f i = some (x i) ∨ f i = none := by
    by_cases hi : i ∈ S
    · left
      simp [f, hi, hx.2 i hi]
    · right
      simp [f, hi]
  refine eq_of_consistent_with_erased hv.1 hu.1 (hcons v hv) (hcons u hu) ?_
  rw [herased, Finset.card_compl]
  exact hcard

/-- Below the minimum distance, decoding fails exactly when no codeword agrees
with the received word on the retained coordinates. -/
theorem decode_eq_none_iff_of_lt_minDist [Fintype ι] [DecidableEq F]
    (D : ErasureDecoder C) {w : ι → F} {S : Finset ι}
    (hcard : Fintype.card ι - S.card < Code.minDist C) :
    D.decode w S = none ↔ ¬ ∃ u, IsErasureCompletion C w S u := by
  constructor
  · rintro hd ⟨u, hu⟩
    have hs := (D.decode_eq_some_iff_of_lt_minDist hcard).mpr hu
    rw [hd] at hs
    cases hs
  · intro hn
    cases hd : D.decode w S with
    | none => rfl
    | some u =>
      exact (hn ⟨u, (D.decode_eq_some_iff_of_lt_minDist hcard).mp hd⟩).elim

section Enumeration

variable {α : Type*}

/-- Return the sole distinct value in a list, allowing repeated occurrences. -/
def onlyValue [DecidableEq α] : List α → Option α
  | [] => none
  | a :: l => if ∀ b ∈ l, b = a then some a else none

/-- The result of `onlyValue` characterizes the unique member of the list. -/
theorem onlyValue_eq_some_iff [DecidableEq α] (l : List α) (u : α) :
    onlyValue l = some u ↔ u ∈ l ∧ ∀ v ∈ l, v = u := by
  cases l with
  | nil => simp [onlyValue]
  | cons a l =>
    rw [onlyValue]
    split
    next ha =>
      rw [Option.some.injEq]
      constructor
      · intro e
        subst u
        exact ⟨by simp, fun v hv ↦ (List.mem_cons.mp hv).elim id (ha v)⟩
      · exact fun h ↦ h.2 a (by simp)
    next ha =>
      constructor
      · intro he
        cases he
      · intro h
        apply False.elim
        apply ha
        intro b hb
        exact (h.2 b (List.mem_cons.mpr (Or.inr hb))).trans (h.2 a (by simp)).symm

/-- An executable reference decoder for a code supplied as a complete list of
codewords. The list may contain duplicates. -/
def ofList [Fintype ι] [DecidableEq F] (words : List (ι → F))
    (hwords : ∀ u, u ∈ words ↔ u ∈ C) : ErasureDecoder C where
  decode w S :=
    onlyValue (words.filter fun u ↦ decide (∀ i ∈ S, u i = w i))
  decode_eq_some_iff w S u := by
    simp only [onlyValue_eq_some_iff, List.mem_filter, decide_eq_true_eq, hwords,
      IsErasureCompletion]

end Enumeration

section Interleaved

/-- Completion of an interleaved word is equivalent to completion of every row.
The interleaved code is written pointwise, with columns indexed by `ι`. -/
theorem isErasureCompletion_interleaved_iff {w u : ι → κ → F} {S : Finset ι} :
    IsErasureCompletion {v : ι → κ → F | ∀ k, (fun i ↦ v i k) ∈ C} w S u ↔
      ∀ k, IsErasureCompletion C (fun i ↦ w i k) S (fun i ↦ u i k) := by
  constructor
  · intro h k
    exact ⟨h.1 k, fun i hi ↦ congrFun (h.2 i hi) k⟩
  · intro h
    exact ⟨fun k ↦ (h k).1, fun i hi ↦ funext fun k ↦ (h k).2 i hi⟩

/-- Decode all rows on the same retained columns. The finite success check permits
extraction of every decoded row without supplying a default alphabet symbol. -/
def decodeRows [Fintype κ] (D : ErasureDecoder C) (w : ι → κ → F)
    (S : Finset ι) : Option (ι → κ → F) :=
  if h : ∀ k, (D.decode (fun i ↦ w i k) S).isSome = true then
    some (fun i k ↦ (D.decode (fun j ↦ w j k) S).get (h k) i)
  else none

/-- Row-by-row decoding returns a word precisely when every row decoder returns
the corresponding row of that word. -/
theorem decodeRows_eq_some_iff [Fintype κ] (D : ErasureDecoder C)
    (w : ι → κ → F) (S : Finset ι) (u : ι → κ → F) :
    D.decodeRows w S = some u ↔
      ∀ k, D.decode (fun i ↦ w i k) S = some (fun i ↦ u i k) := by
  unfold decodeRows
  split
  next h =>
    rw [Option.some.injEq]
    constructor
    · intro e
      subst u
      intro k
      exact (Option.some_get (h k)).symm
    · intro hu
      funext i k
      exact congrFun (Option.some.inj ((Option.some_get (h k)).trans (hu k))) i
  next h =>
    constructor
    · intro he
      cases he
    · intro hu
      apply False.elim
      apply h
      intro k
      simp [hu k]

/-- Row-by-row decoding fails precisely when at least one row decoder fails. -/
theorem decodeRows_eq_none_iff [Fintype κ] (D : ErasureDecoder C)
    (w : ι → κ → F) (S : Finset ι) :
    D.decodeRows w S = none ↔ ∃ k, D.decode (fun i ↦ w i k) S = none := by
  unfold decodeRows
  split
  next h =>
    constructor
    · intro he
      cases he
    · rintro ⟨k, hk⟩
      have hs := h k
      rw [hk] at hs
      cases hs
  next h =>
    refine iff_of_true rfl ?_
    by_contra hn
    apply h
    intro k
    cases hk : D.decode (fun i ↦ w i k) S with
    | none => exact (hn ⟨k, hk⟩).elim
    | some _ => rfl

/-- Lift an erasure decoder to the interleaved code consisting of words whose
every row belongs to `C`. Uniqueness of a completion is equivalent to uniqueness
of every row completion. -/
def interleaved [Fintype κ] (D : ErasureDecoder C) :
    ErasureDecoder {u : ι → κ → F | ∀ k, (fun i ↦ u i k) ∈ C} where
  decode := D.decodeRows
  decode_eq_some_iff w S u := by
    simp only [decodeRows_eq_some_iff, D.decode_eq_some_iff,
      isErasureCompletion_interleaved_iff]
    constructor
    · intro h
      refine ⟨fun k ↦ (h k).1, ?_⟩
      intro v hv
      funext i k
      exact congrFun ((h k).2 _ (hv k)) i
    · rintro ⟨hu, huniq⟩ k
      refine ⟨hu k, ?_⟩
      intro v hv
      classical
      let z : ι → κ → F := fun i j ↦ if j = k then v i else u i j
      have hz : ∀ j, IsErasureCompletion C (fun i ↦ w i j) S (fun i ↦ z i j) := by
        intro j
        by_cases hj : j = k
        · subst j
          simpa [z] using hv
        · simpa [z, hj] using hu j
      funext i
      have he := congrFun (congrFun (huniq z hz) i) k
      simpa [z] using he

/-- The interleaved decoder propagates failure from any row. -/
theorem interleaved_decode_eq_none_iff [Fintype κ] (D : ErasureDecoder C)
    (w : ι → κ → F) (S : Finset ι) :
    (D.interleaved (κ := κ)).decode w S = none ↔
      ∃ k, D.decode (fun i ↦ w i k) S = none :=
  D.decodeRows_eq_none_iff w S

/-- The minimum distance of the base code suffices for simultaneous recovery
of all rows from the same retained columns. -/
theorem interleaved_decode_eq_some_iff_of_lt_base_minDist [Fintype ι] [Fintype κ]
    [DecidableEq F] (D : ErasureDecoder C) {w u : ι → κ → F} {S : Finset ι}
    (hcard : Fintype.card ι - S.card < Code.minDist C) :
    (D.interleaved (κ := κ)).decode w S = some u ↔
      (∀ k, (fun i ↦ u i k) ∈ C) ∧ ∀ i ∈ S, u i = w i := by
  change D.decodeRows w S = some u ↔
    IsErasureCompletion {v : ι → κ → F | ∀ k, (fun i ↦ v i k) ∈ C} w S u
  rw [decodeRows_eq_some_iff, isErasureCompletion_interleaved_iff]
  exact forall_congr' fun _ ↦ D.decode_eq_some_iff_of_lt_minDist hcard

/-- The interleaved decoder satisfies the erasure-correction guarantee at the
minimum distance of the interleaved code itself. -/
theorem interleaved_decode_eq_some_iff_of_lt_minDist [Fintype ι] [Fintype κ]
    [DecidableEq F] (D : ErasureDecoder C) {w u : ι → κ → F} {S : Finset ι}
    (hcard : Fintype.card ι - S.card <
      Code.minDist {v : ι → κ → F | ∀ k, (fun i ↦ v i k) ∈ C}) :
    (D.interleaved (κ := κ)).decode w S = some u ↔
      (∀ k, (fun i ↦ u i k) ∈ C) ∧ ∀ i ∈ S, u i = w i :=
  (D.interleaved (κ := κ)).decode_eq_some_iff_of_lt_minDist
    (w := w) (u := u) hcard

end Interleaved

end ErasureDecoder

end CodingTheory
