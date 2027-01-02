/-
Copyright (c) 2024-2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tobias Rothmann, Quang Dao
-/
module

public import ArkLib.Security.CoordinateWise.Combinatorics

/-!
  # Star centers of special-sound challenge families

  Protocol-free combinatorics that single-challenge-round extraction reads off a challenge tree.
  A special-sound family of challenge vectors (`IsSpecialSoundFamily`) with `2 ≤ k` has a
  *star center*: an index `e` such that, for every coordinate `i`, some other member differs from
  member `e` exactly at `i` (`CoordEq`). Over a decidable alphabet both the center and the
  per-coordinate siblings are found by bounded search (`Fin.find`), so extractors built on them stay
  executable.

  ## Main definitions

  * `CoordinateWise.SingleRound.StarAt`: `e` is a star center of the family.
  * `CoordinateWise.SingleRound.central`, `CoordinateWise.SingleRound.sib`: the least star center
    and its coordinate-`i` sibling, found by bounded search.
  * `CoordinateWise.SingleRound.collect`: `Option`-valued sequencing of a finite family, the way a
    tree extractor consumes a leaf witnessing.

  ## Main statements

  * `CoordinateWise.SingleRound.exists_starAt`: a special-sound family with `2 ≤ k` has a star
    center.
  * `CoordinateWise.SingleRound.sib_coordEq`, `CoordinateWise.SingleRound.sib_coordEq_ne`: the
    found sibling differs from the found center exactly at coordinate `i`.
  * `CoordinateWise.SingleRound.collect_eq_some`: a witnessing that answers at every index feeds
    `collect`.

  ## Implementation notes

  These declarations keep the `CoordinateWise.SingleRound` namespace of the legacy single-round
  shell (`ArkLib/OracleReduction/Security/CoordinateWiseSpecialSoundness/SingleRound.lean`), which
  now imports this file. They mention no protocol, so a native single-round extractor can use them
  without the legacy layer.

  ## References

  * [Nguyen, N. K., and Seiler, G., *Greyhound: Fast Polynomial Commitments from Lattices*][NS24]
  * [Nguyen, N. K., O'Rourke, G., and Zhang, J., *Hachi: Efficient Lattice-Based Multilinear
      Polynomial Commitments over Extension Fields*][NOZ26]
-/

@[expose] public section

namespace CoordinateWise.SingleRound

variable {C : Type}

/-! ## Star-center machinery -/

/-- `e` is a star center of the sibling family: every coordinate has a sibling differing from
`challenges e` exactly there. -/
def StarAt {ℓ K : ℕ} (challenges : Fin K → (Fin ℓ → C)) (e : Fin K) : Prop :=
  ∀ i, ∃ j, CoordEq i (challenges e) (challenges j)

/-- Being a star center is decidable over a decidable alphabet: two bounded quantifiers over
`CoordEq`, itself decidable (`instDecidableCoordEq`). -/
instance instDecidableStarAt [DecidableEq C] {ℓ K : ℕ} (challenges : Fin K → (Fin ℓ → C))
    (e : Fin K) : Decidable (StarAt challenges e) := by unfold StarAt; infer_instance

/-- The star center of the family: the least index that is one, found by search (junk `default`
if none exists). No `IsSpecialSoundFamily` hypothesis at the definition — `exists_starAt`
supplies existence. Computable: `Fin.find` is a bounded search over the decidable `StarAt`,
which is what keeps the extractors built on it executable. -/
def central [DecidableEq C] {ℓ K : ℕ} (challenges : Fin K → (Fin ℓ → C)) [Inhabited (Fin K)] :
    Fin K :=
  if h : ∃ e, StarAt challenges e then Fin.find _ h else default

/-- The coordinate-`i` sibling of the star center, found by the same bounded search. -/
def sib [DecidableEq C] {ℓ K : ℕ} (challenges : Fin K → (Fin ℓ → C)) [Inhabited (Fin K)]
    (i : Fin ℓ) : Fin K :=
  if h : ∃ j, CoordEq i (challenges (central challenges)) (challenges j) then Fin.find _ h
  else default

/-- A special-sound family has a star center (promotes the family's central index; needs
`2 ≤ k` so each coordinate's sibling set is nonempty). -/
theorem exists_starAt {ℓ k K : ℕ} (hk : 2 ≤ k) (hK : K = ℓ * (k - 1) + 1)
    (challenges : Fin K → (Fin ℓ → C))
    (hfam : IsSpecialSoundFamily ℓ k (fun j => challenges (Fin.cast hK.symm j))) :
    ∃ e, StarAt challenges e := by
  obtain ⟨_, e, he⟩ := hfam; refine ⟨Fin.cast hK.symm e, fun i => ?_⟩
  obtain ⟨J, _, hJcard, hJ⟩ := he i
  obtain ⟨j, hj⟩ : J.Nonempty := by rw [← Finset.card_pos, hJcard]; omega
  exact ⟨Fin.cast hK.symm j, hJ j hj⟩

/-- The found sibling differs from the found center exactly at coordinate `i`. -/
theorem sib_coordEq [DecidableEq C] {ℓ K : ℕ} (challenges : Fin K → (Fin ℓ → C))
    [Inhabited (Fin K)] (hstar : ∃ e, StarAt challenges e) (i : Fin ℓ) :
    CoordEq i (challenges (central challenges)) (challenges (sib challenges i)) := by
  have hc : StarAt challenges (central challenges) := by
    unfold central; rw [dite_eq_left hstar]; exact Fin.find_spec hstar
  unfold sib; rw [dite_eq_left (hc i)]; exact Fin.find_spec (hc i)

/-- Sibling-first pointwise disagreement at coordinate `i`: with a ring-valued alphabet,
`sub_ne_zero_of_ne` turns this into `challenges (sib …) i - challenges (central …) i ≠ 0` —
the nonzeroness of the extracted difference challenge `c̄ᵢ`. -/
theorem sib_coordEq_ne [DecidableEq C] {ℓ K : ℕ} (challenges : Fin K → (Fin ℓ → C))
    [Inhabited (Fin K)] (hstar : ∃ e, StarAt challenges e) (i : Fin ℓ) :
    challenges (sib challenges i) i ≠ challenges (central challenges) i :=
  (Function.DiffersOnlyAt.symm (sib_coordEq challenges hstar i)).1

/-! ## Sequencing a finite family of options -/

/-- `Option`-valued sequencing of a finite family: `some` of the pointwise values when every one of
them is present, `none` otherwise. No search, no choice, no `Fintype` — the guard is a bounded
decidable `∀` over `Fin K`. This is how the extractor consumes a leaf witnessing. -/
def collect {K : ℕ} {W : Type} (f : Fin K → Option W) : Option (Fin K → W) :=
  if h : ∀ j, (f j).isSome then some (fun j => (f j).get (h j)) else none

/-- A witnessing that answers at every branch feeds `collect`. -/
theorem collect_eq_some {K : ℕ} {W : Type} {f : Fin K → Option W} {w : Fin K → W}
    (h : ∀ j, f j = some (w j)) : collect f = some w := by
  have hs : ∀ j, (f j).isSome := fun j => by rw [h j]; rfl
  unfold collect
  rw [dite_eq_left hs]
  exact congrArg some (funext fun j =>
    Option.some.inj ((Option.some_get (hs j)).trans (h j)))

end CoordinateWise.SingleRound
