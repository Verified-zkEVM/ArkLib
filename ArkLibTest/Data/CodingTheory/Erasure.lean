/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks, Aleksei Voskresenskii
-/
module

public import ArkLib.Data.CodingTheory.Erasure

/-!
# Erasure decoding tests

Concrete executable and formal tests for `CodingTheory.ErasureDecoder` and its row-by-row
interleaved lifting on the length-3 binary repetition code.

We verify:
* `ErasureDecoder.onlyValue` on empty, duplicated, and ambiguous lists;
* `ErasureDecoder.ofList` (including duplicate codewords) for single-row recovery from 1 or 2
  retained columns and failure on inconsistent or empty retained sets;
* `ErasureDecoder.interleaved` for simultaneous multi-row recovery when enough columns are
  retained, and propagated failure (`= none`) whenever any row fails;
* the minimum-distance recovery and uniqueness interfaces (`eq_of_consistent_with_erased`,
  `decode_eq_some_iff_of_lt_minDist`, `decode_eq_none_iff_of_lt_minDist`,
  `interleaved_decode_eq_some_iff_of_lt_base_minDist`, and
  `interleaved_decode_eq_some_iff_of_lt_minDist`).

Parts of this file were produced with Codex (OpenAI) and Gemini (Google).
-/

@[expose] public section

namespace CodingTheoryTest.Erasure

open CodingTheory

/-- The constant length-3 binary word with every coordinate equal to `b`. -/
def repWord (b : Bool) : Fin 3 → Bool :=
  fun _ ↦ b

/-- The length-3 binary repetition code. -/
def rep3Code : Set (Fin 3 → Bool) :=
  {u | u = repWord false ∨ u = repWord true}

/-- Complete enumeration of `rep3Code`. -/
def rep3Words : List (Fin 3 → Bool) :=
  [repWord false, repWord true]

/-- Membership in `rep3Words` agrees with membership in `rep3Code`. -/
theorem mem_rep3Words_iff (u : Fin 3 → Bool) : u ∈ rep3Words ↔ u ∈ rep3Code := by
  simp [rep3Words, rep3Code]

/-- Executable erasure decoder for `rep3Code` built via `ErasureDecoder.ofList`. -/
def rep3Decoder : ErasureDecoder rep3Code :=
  ErasureDecoder.ofList rep3Words mem_rep3Words_iff

/-- Enumeration of `rep3Code` with an intentional duplicate codeword. -/
def rep3WordsWithDup : List (Fin 3 → Bool) :=
  [repWord false, repWord true, repWord true]

/-- Membership in `rep3WordsWithDup` still agrees with membership in `rep3Code`. -/
theorem mem_rep3WordsWithDup_iff (u : Fin 3 → Bool) :
    u ∈ rep3WordsWithDup ↔ u ∈ rep3Code := by
  simp [rep3WordsWithDup, rep3Code]

/-- Executable erasure decoder built from a list containing duplicate codewords. -/
def rep3DupDecoder : ErasureDecoder rep3Code :=
  ErasureDecoder.ofList rep3WordsWithDup mem_rep3WordsWithDup_iff

/-- Row-by-row interleaved erasure decoder for 2 rows of `rep3Code`. -/
def rep3InterleavedDecoder :
    ErasureDecoder {u : Fin 3 → Fin 2 → Bool | ∀ k, (fun i ↦ u i k) ∈ rep3Code} :=
  rep3Decoder.interleaved (κ := Fin 2)

section OnlyValue

/-- `onlyValue` returns `none` on the empty list. -/
theorem onlyValue_nil_test :
    ErasureDecoder.onlyValue ([] : List Bool) = none :=
  rfl

/-- `onlyValue` succeeds when a list contains repeated occurrences of a single value. -/
theorem onlyValue_dup_test :
    ErasureDecoder.onlyValue [true, true] = some true := by
  rw [ErasureDecoder.onlyValue_eq_some_iff]
  simp

/-- `onlyValue` fails when a list contains two distinct values. -/
theorem onlyValue_ambiguous_test :
    ErasureDecoder.onlyValue [true, false] = none := by
  cases h : ErasureDecoder.onlyValue [true, false] with
  | none => rfl
  | some u =>
    have hu := (ErasureDecoder.onlyValue_eq_some_iff [true, false] u).mp h
    have h1 : true = u := hu.right true (by simp)
    have h2 : false = u := hu.right false (by simp)
    have heq : true = false := h1.trans h2.symm
    cases heq

end OnlyValue

section SingleRow

/-- Every codeword in `rep3Code` is constant. -/
theorem eq_repWord_of_mem_rep3Code {u : Fin 3 → Bool} (hu : u ∈ rep3Code) (i : Fin 3) :
    u = repWord (u i) := by
  rcases hu with rfl | rfl <;> rfl

/-- On any nonempty retained set containing `i₀`, a completion in `rep3Code` is uniquely
determined by `w i₀`. -/
theorem eq_repWord_of_isErasureCompletion {w u : Fin 3 → Bool} {S : Finset (Fin 3)}
    {i₀ : Fin 3} (hi₀ : i₀ ∈ S) (hu : IsErasureCompletion rep3Code w S u) :
    u = repWord (w i₀) := by
  have hconst := eq_repWord_of_mem_rep3Code hu.left i₀
  rw [hu.right i₀ hi₀] at hconst
  exact hconst

/-- Retaining any coordinate `i₀ ∈ S` on which `w` is constant recovers `repWord (w i₀)`. -/
theorem rep3Decoder_decode_eq_some {w : Fin 3 → Bool} {S : Finset (Fin 3)}
    {i₀ : Fin 3} (hi₀ : i₀ ∈ S) (hconst : ∀ i ∈ S, w i = w i₀) :
    rep3Decoder.decode w S = some (repWord (w i₀)) := by
  rw [rep3Decoder.decode_eq_some_iff]
  refine ⟨⟨?_, ?_⟩, fun v hv ↦ eq_repWord_of_isErasureCompletion hi₀ hv⟩
  · cases w i₀ with
    | false => exact Or.inl rfl
    | true => exact Or.inr rfl
  · intro i hi
    exact (hconst i hi).symm

/-- Decoding fails whenever two retained coordinates disagree. -/
theorem rep3Decoder_decode_eq_none_of_disagree {w : Fin 3 → Bool} {S : Finset (Fin 3)}
    {i₁ i₂ : Fin 3} (hi₁ : i₁ ∈ S) (hi₂ : i₂ ∈ S) (hne : w i₁ ≠ w i₂) :
    rep3Decoder.decode w S = none := by
  cases hd : rep3Decoder.decode w S with
  | none => rfl
  | some u =>
    have hu := ((rep3Decoder.decode_eq_some_iff w S u).mp hd).left
    have h1 := hu.right i₁ hi₁
    have h2 := hu.right i₂ hi₂
    have hconst := eq_repWord_of_mem_rep3Code hu.left i₁
    have hu2 : u i₂ = u i₁ := congrFun hconst i₂
    exact absurd (h1.symm.trans (hu2.symm.trans h2)) hne

/-- Decoding fails when no coordinates are retained because both codewords agree on `∅`. -/
theorem rep3Decoder_decode_empty (w : Fin 3 → Bool) :
    rep3Decoder.decode w ∅ = none := by
  cases hd : rep3Decoder.decode w ∅ with
  | none => rfl
  | some u =>
    have huniq := ((rep3Decoder.decode_eq_some_iff w ∅ u).mp hd).right
    have hfalse : repWord false = u :=
      huniq (repWord false) ⟨Or.inl rfl, fun _ hi ↦ by simp at hi⟩
    have htrue : repWord true = u :=
      huniq (repWord true) ⟨Or.inr rfl, fun _ hi ↦ by simp at hi⟩
    have heq : false = true := congrFun (hfalse.trans htrue.symm) 0
    cases heq

/-- Concrete received word equal to `true` at column `0` and `false` at columns `1` and `2`. -/
def corruptedTrue : Fin 3 → Bool :=
  fun i ↦ if i = 0 then true else false

/-- Executable single-row decoding invocation on `corruptedTrue` with column `0` retained. -/
def evalSingleRecovery : Option (Fin 3 → Bool) :=
  rep3Decoder.decode corruptedTrue {0}

/-- Retaining column `0` (2 erasures) recovers `repWord true` from `corruptedTrue`. -/
theorem rep3Decoder_recover_true_from_col0 :
    rep3Decoder.decode corruptedTrue {0} = some (repWord true) := by
  refine rep3Decoder_decode_eq_some (i₀ := 0) (by simp) ?_
  intro i hi
  simp only [Finset.mem_singleton] at hi
  subst hi
  rfl

/-- Duplicate entries in the codeword list do not change the decoded codeword. -/
theorem rep3DupDecoder_recover_true_from_col0 :
    rep3DupDecoder.decode corruptedTrue {0} = some (repWord true) := by
  rw [rep3DupDecoder.decode_eq_some_iff]
  exact (rep3Decoder.decode_eq_some_iff corruptedTrue {0} (repWord true)).mp
    rep3Decoder_recover_true_from_col0

/-- Retaining columns `1` and `2` (1 erasure) recovers `repWord false` from `corruptedTrue`. -/
theorem rep3Decoder_recover_false_from_cols12 :
    rep3Decoder.decode corruptedTrue {1, 2} = some (repWord false) := by
  refine rep3Decoder_decode_eq_some (i₀ := 1) (by simp) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl <;> rfl

/-- Retaining inconsistent columns `{0, 1}` causes decoding to fail with `none`. -/
theorem rep3Decoder_fail_inconsistent_cols01 :
    rep3Decoder.decode corruptedTrue {0, 1} = none :=
  rep3Decoder_decode_eq_none_of_disagree (i₁ := 0) (i₂ := 1)
    (by simp) (by simp) (by decide)

/-- Retaining no columns (`∅`) causes decoding to fail with `none` due to ambiguity. -/
theorem rep3Decoder_fail_empty :
    rep3Decoder.decode corruptedTrue ∅ = none :=
  rep3Decoder_decode_empty corruptedTrue

end SingleRow

section Interleaved

/-- Interleaved codeword with row `0` equal to `repWord true` and row `1` equal to
`repWord false`. -/
def interleavedTarget : Fin 3 → Fin 2 → Bool :=
  fun _ k ↦ if k = 0 then true else false

/-- Interleaved received word agreeing with `interleavedTarget` on column `0` and corrupted
in both rows on columns `1` and `2`. -/
def interleavedOkWord : Fin 3 → Fin 2 → Bool :=
  fun i k ↦ if i = 0 then (if k = 0 then true else false)
    else (if k = 0 then false else true)

/-- Interleaved received word agreeing with `interleavedTarget` on columns `0` and `2`,
with column `1` corrupted in both rows. -/
def interleavedOneErasureWord : Fin 3 → Fin 2 → Bool :=
  fun i k ↦ if i = 1 then (if k = 0 then false else true)
    else (if k = 0 then true else false)

/-- Interleaved received word where row `0` is consistent on `{0, 1}` (`true`, `true`) while
row `1` is inconsistent on `{0, 1}` (`true`, `false`). -/
def interleavedRow1FailWord : Fin 3 → Fin 2 → Bool :=
  fun i k ↦ if k = 0 then (if i = 2 then false else true)
    else (if i = 0 then true else false)

/-- Interleaved received word where row `0` is inconsistent on `{0, 1}` (`true`, `false`)
while row `1` is consistent on `{0, 1}` (`false`, `false`). -/
def interleavedRow0FailWord : Fin 3 → Fin 2 → Bool :=
  fun i k ↦ if k = 0 then (if i = 0 then true else false)
    else (if i = 2 then true else false)

/-- Executable interleaved decoding invocation for successful recovery from column `0`. -/
def evalInterleavedRecovery : Option (Fin 3 → Fin 2 → Bool) :=
  rep3InterleavedDecoder.decode interleavedOkWord {0}

/-- Executable interleaved decoding invocation for propagated failure on `{0, 1}`. -/
def evalInterleavedFailure : Option (Fin 3 → Fin 2 → Bool) :=
  rep3InterleavedDecoder.decode interleavedRow1FailWord {0, 1}

/-- Retaining column `0` (2 erasures) recovers both rows of `interleavedTarget`. -/
theorem interleaved_recover_from_col0 :
    rep3InterleavedDecoder.decode interleavedOkWord {0} = some interleavedTarget := by
  change rep3Decoder.decodeRows interleavedOkWord {0} = some interleavedTarget
  rw [ErasureDecoder.decodeRows_eq_some_iff]
  intro k
  rcases k with ⟨_ | _ | _, hk⟩
  · refine rep3Decoder_decode_eq_some (i₀ := 0) (by simp) ?_
    intro i hi
    simp only [Finset.mem_singleton] at hi
    subst hi
    rfl
  · refine rep3Decoder_decode_eq_some (i₀ := 0) (by simp) ?_
    intro i hi
    simp only [Finset.mem_singleton] at hi
    subst hi
    rfl
  · omega

/-- Retaining columns `0` and `2` (1 erasure) recovers both rows of `interleavedTarget`. -/
theorem interleaved_recover_from_cols02 :
    rep3InterleavedDecoder.decode interleavedOneErasureWord {0, 2} =
      some interleavedTarget := by
  change rep3Decoder.decodeRows interleavedOneErasureWord {0, 2} = some interleavedTarget
  rw [ErasureDecoder.decodeRows_eq_some_iff]
  intro k
  rcases k with ⟨_ | _ | _, hk⟩
  · refine rep3Decoder_decode_eq_some (i₀ := 0) (by simp) ?_
    intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl <;> rfl
  · refine rep3Decoder_decode_eq_some (i₀ := 0) (by simp) ?_
    intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl <;> rfl
  · omega

/-- In `interleavedRow1FailWord`, row `0` decodes successfully on `{0, 1}`. -/
theorem interleavedRow1FailWord_row0_succeeds :
    rep3Decoder.decode (fun i ↦ interleavedRow1FailWord i 0) {0, 1} =
      some (repWord true) := by
  refine rep3Decoder_decode_eq_some (i₀ := 0) (by simp) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl <;> rfl

/-- In `interleavedRow1FailWord`, row `1` fails to decode on `{0, 1}`. -/
theorem interleavedRow1FailWord_row1_fails :
    rep3Decoder.decode (fun i ↦ interleavedRow1FailWord i 1) {0, 1} = none :=
  rep3Decoder_decode_eq_none_of_disagree (i₁ := 0) (i₂ := 1)
    (by simp) (by simp) (by decide)

/-- Failure in row `1` propagates to `none` in the interleaved decoder even though row `0`
succeeds. -/
theorem interleaved_propagates_row1_failure :
    rep3InterleavedDecoder.decode interleavedRow1FailWord {0, 1} = none :=
  (rep3Decoder.interleaved_decode_eq_none_iff (κ := Fin 2)
    interleavedRow1FailWord {0, 1}).mpr ⟨1, interleavedRow1FailWord_row1_fails⟩

/-- In `interleavedRow0FailWord`, row `0` fails to decode on `{0, 1}`. -/
theorem interleavedRow0FailWord_row0_fails :
    rep3Decoder.decode (fun i ↦ interleavedRow0FailWord i 0) {0, 1} = none :=
  rep3Decoder_decode_eq_none_of_disagree (i₁ := 0) (i₂ := 1)
    (by simp) (by simp) (by decide)

/-- In `interleavedRow0FailWord`, row `1` decodes successfully on `{0, 1}`. -/
theorem interleavedRow0FailWord_row1_succeeds :
    rep3Decoder.decode (fun i ↦ interleavedRow0FailWord i 1) {0, 1} =
      some (repWord false) := by
  refine rep3Decoder_decode_eq_some (i₀ := 0) (by simp) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl <;> rfl

/-- Failure in row `0` propagates to `none` in the interleaved decoder even though row `1`
succeeds. -/
theorem interleaved_propagates_row0_failure :
    rep3InterleavedDecoder.decode interleavedRow0FailWord {0, 1} = none :=
  (rep3Decoder.interleaved_decode_eq_none_iff (κ := Fin 2)
    interleavedRow0FailWord {0, 1}).mpr ⟨0, interleavedRow0FailWord_row0_fails⟩

/-- Retaining no columns (`∅`) causes the interleaved decoder to fail with `none`. -/
theorem interleaved_fail_empty :
    rep3InterleavedDecoder.decode interleavedTarget ∅ = none :=
  (rep3Decoder.interleaved_decode_eq_none_iff (κ := Fin 2)
    interleavedTarget ∅).mpr ⟨0, rep3Decoder_decode_empty _⟩

end Interleaved

section DistanceInterface

/-- Partially-erased word observing `true` at column `0` and erasing columns `1` and `2`. -/
def erasedTrue : Fin 3 → Option Bool :=
  fun i ↦ if i = 0 then some true else none

/-- Any codeword in `rep3Code` consistent with `erasedTrue` equals `repWord true` when
fewer than `Code.minDist rep3Code` coordinates are erased. -/
theorem eq_repWord_true_of_consistent_with_erasedTrue {u : Fin 3 → Bool}
    (hu : u ∈ rep3Code)
    (hfu : ∀ i, erasedTrue i = some (u i) ∨ erasedTrue i = none)
    (hcard : (Finset.univ.filter (fun i ↦ erasedTrue i = none)).card <
      Code.minDist rep3Code) :
    u = repWord true := by
  refine eq_of_consistent_with_erased hu (Or.inr rfl) hfu ?_ hcard
  intro i
  rcases i with ⟨_ | _ | _ | _, hi⟩
  · exact Or.inl rfl
  · exact Or.inr rfl
  · exact Or.inr rfl
  · omega

/-- Below `Code.minDist rep3Code`, `decode_eq_some_iff_of_lt_minDist` certifies recovery of
`repWord true` from `corruptedTrue` on `{0}`. -/
theorem rep3Decoder_recover_of_lt_minDist
    (hcard : Fintype.card (Fin 3) - ({0} : Finset (Fin 3)).card < Code.minDist rep3Code) :
    rep3Decoder.decode corruptedTrue {0} = some (repWord true) := by
  rw [rep3Decoder.decode_eq_some_iff_of_lt_minDist hcard]
  refine ⟨Or.inr rfl, ?_⟩
  intro i hi
  simp only [Finset.mem_singleton] at hi
  subst hi
  rfl

/-- Below `Code.minDist rep3Code`, `decode_eq_none_iff_of_lt_minDist` certifies failure on
inconsistent retained coordinates `{0, 1}`. -/
theorem rep3Decoder_fail_of_lt_minDist
    (hcard : Fintype.card (Fin 3) - ({0, 1} : Finset (Fin 3)).card <
      Code.minDist rep3Code) :
    rep3Decoder.decode corruptedTrue {0, 1} = none := by
  rw [rep3Decoder.decode_eq_none_iff_of_lt_minDist hcard]
  rintro ⟨u, hu⟩
  have h0 := hu.right 0 (by simp)
  have h1 := hu.right 1 (by simp)
  have hconst := eq_repWord_of_mem_rep3Code hu.left 0
  have hu1 : u 1 = u 0 := congrFun hconst 1
  have heq : true = false := h0.symm.trans (hu1.symm.trans h1)
  cases heq

/-- `interleavedTarget` belongs to the 2-row interleaved `rep3Code` and agrees with
`interleavedOkWord` on column `0`. -/
theorem interleavedTarget_isCompletion_col0 :
    (∀ k : Fin 2, (fun i ↦ interleavedTarget i k) ∈ rep3Code) ∧
      ∀ i ∈ ({0} : Finset (Fin 3)), interleavedTarget i = interleavedOkWord i := by
  refine ⟨?_, ?_⟩
  · intro k
    rcases k with ⟨_ | _ | _, hk⟩
    · exact Or.inr rfl
    · exact Or.inl rfl
    · omega
  · intro i hi
    simp only [Finset.mem_singleton] at hi
    subst hi
    funext k
    rcases k with ⟨_ | _ | _, hk⟩
    · rfl
    · rfl
    · omega

/-- Below the base minimum distance, `interleaved_decode_eq_some_iff_of_lt_base_minDist`
certifies simultaneous recovery of both rows of `interleavedTarget` from `{0}`. -/
theorem interleaved_recover_of_lt_base_minDist
    (hcard : Fintype.card (Fin 3) - ({0} : Finset (Fin 3)).card < Code.minDist rep3Code) :
    rep3InterleavedDecoder.decode interleavedOkWord {0} = some interleavedTarget := by
  unfold rep3InterleavedDecoder
  rw [rep3Decoder.interleaved_decode_eq_some_iff_of_lt_base_minDist (κ := Fin 2) hcard]
  exact interleavedTarget_isCompletion_col0

/-- Below the interleaved minimum distance, `interleaved_decode_eq_some_iff_of_lt_minDist`
certifies simultaneous recovery of both rows of `interleavedTarget` from `{0}`. -/
theorem interleaved_recover_of_lt_minDist
    (hcard : Fintype.card (Fin 3) - ({0} : Finset (Fin 3)).card <
      Code.minDist {v : Fin 3 → Fin 2 → Bool | ∀ k, (fun i ↦ v i k) ∈ rep3Code}) :
    rep3InterleavedDecoder.decode interleavedOkWord {0} = some interleavedTarget := by
  unfold rep3InterleavedDecoder
  rw [rep3Decoder.interleaved_decode_eq_some_iff_of_lt_minDist (κ := Fin 2) hcard]
  exact interleavedTarget_isCompletion_col0

end DistanceInterface

end CodingTheoryTest.Erasure
