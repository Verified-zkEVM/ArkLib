/-
Copyright (c) 2024-2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tobias Rothmann
-/
module

public import ArkLib.OracleReduction.Security.CoordinateWiseSpecialSoundness.Combinatorics
public import ArkLib.OracleReduction.Security.TranscriptTree

/-!
  # The homogeneous coordinate-wise structure

  A `CWSSStructure` gives every challenge round of a protocol one alphabet `Sᵢ`, a number `ℓᵢ` of
  coordinates and one threshold `kᵢ`, with an identification of the round's challenge with
  `Sᵢ^{ℓᵢ}`. Its tree shape `CWSSStructure.toShape` branches `ℓᵢ (kᵢ - 1) + 1` times at round `i`,
  with the node predicate `IsSpecialSoundFamily`. `CWSSStructure.ofSpecialSound k` is plain
  `k`-special soundness, one coordinate per round.

  `BlockCWSSStructure` (`BlockStructure.lean`) gives every round a layout instead, and
  `CWSSStructure.toBlock` embeds this structure into it with the same shape.

  ## References

  * [Fenzi, G., Moghaddas, H., and Nguyen, N. K., *Lattice-Based Polynomial Commitments: Towards
      Asymptotic and Concrete Efficiency*][FMN24]
  * [Nguyen, N. K., O'Rourke, G., and Zhang, J., *Hachi: Efficient Lattice-Based Multilinear
      Polynomial Commitments over Extension Fields*][NOZ26]
-/

@[expose] public section

open OracleComp OracleSpec ProtocolSpec
open scoped NNReal

-- No `noncomputable section` here: everything below is `Prop`-valued or computable data, and
-- `CoordEq`'s `Decidable` instance above is the search step of the star-center machinery, so it
-- must stay computable. A section here would silently swallow a codegen failure.

/-! ## Coordinate-wise structure on a protocol -/

variable {n : ℕ}

/-- A **coordinate-wise special-soundness structure** for a protocol `pSpec`. For each challenge
  round `i` it provides:
  - the positive number `coordIndex i = ℓᵢ` of coordinates,
  - the per-coordinate alphabet `alphabet i = Sᵢ`,
  - an identification `decompose i : Challenge i ≃ Sᵢ^{ℓᵢ}` of the challenge as a coordinate-vector,
  - the non-trivial soundness parameter `soundnessParam i = kᵢ`,
  - the induced branching arity `ℓᵢ·(kᵢ-1)+1`.

  The branching arity it induces at round `i` is `arity i = ℓᵢ·(kᵢ-1)+1`. -/
structure CWSSStructure (pSpec : ProtocolSpec n) where
  /-- Number of coordinates `ℓᵢ` of the `i`-th challenge. -/
  coordIndex : pSpec.ChallengeIdx → { ell : ℕ // 0 < ell }
  /-- Per-coordinate alphabet `Sᵢ` of the `i`-th challenge. -/
  alphabet : pSpec.ChallengeIdx → Type
  /-- Identification of the `i`-th challenge as a coordinate-vector `Sᵢ^{ℓᵢ}`. -/
  decompose : (i : pSpec.ChallengeIdx) →
    pSpec.Challenge i ≃ (Fin ((coordIndex i).val) → alphabet i)
  /-- The soundness parameter `kᵢ` for the `i`-th challenge. -/
  soundnessParam : pSpec.ChallengeIdx → { k : ℕ // 2 ≤ k }
  /-- Branching arity at the `i`-th challenge. -/
  arity : pSpec.ChallengeIdx → ℕ
  /-- The branching arity is exactly `ℓᵢ·(kᵢ-1)+1`. -/
  arity_eq :
    arity = fun i => (coordIndex i).val * ((soundnessParam i).val - 1) + 1

namespace CWSSStructure

variable {pSpec : ProtocolSpec n} (D : CWSSStructure pSpec)

/-- **Every coordinate-wise structure branches at least once**: the arity `ℓᵢ·(kᵢ−1)+1` is
positive whatever `ℓᵢ` and `kᵢ` are. Consumed by `ChallengeTree.LeafPath.some` to produce a
transcript of an arbitrary structured subtree, which is what rules out a rejecting prefix in the
guarded composition. -/
theorem arity_pos (i : pSpec.ChallengeIdx) : 0 < D.arity i := by
  have h := congrFun D.arity_eq i
  omega

/-- The coordinate count `ℓᵢ` as a natural number. -/
abbrev ell (i : pSpec.ChallengeIdx) : ℕ := (D.coordIndex i).val

/-- The soundness parameter `kᵢ` as a natural number. -/
abbrev k (i : pSpec.ChallengeIdx) : ℕ := (D.soundnessParam i).val

/-- The coordinate-wise node predicate at a challenge round. -/
def nodeOk (i : pSpec.ChallengeIdx)
    (challenges : Fin (D.arity i) → pSpec.Challenge i) : Prop :=
  let hArity : D.arity i = D.ell i * (D.k i - 1) + 1 := congrFun D.arity_eq i
  CoordinateWise.IsSpecialSoundFamily (D.ell i) (D.k i)
    (fun j => D.decompose i (challenges (Fin.cast hArity.symm j)))

/-- The generic challenge-tree shape induced by a CWSS structure. -/
def toShape : ChallengeTreeShape pSpec where
  arity := D.arity
  nodeOk := D.nodeOk

/-- Every CWSS shape branches: the arity `ℓᵢ·(kᵢ-1)+1` is positive at every challenge round.

  The generic tree-soundness notion is unconditioned in the arity, but the guarded-left composition
  theorems need a suffix leaf to probe; this is what discharges their positivity hypothesis at every
  CWSS call site. -/
theorem toShape_arity_pos : ∀ i, 0 < D.toShape.arity i := fun i => by
  change 0 < D.arity i
  rw [congrFun D.arity_eq i]; omega

/-- The canonical coordinate-wise structure underlying plain `k`-special soundness: every challenge
  has a single coordinate (`ℓᵢ = 1`) over the alphabet `Challenge i`, with soundness parameters `k`.
  Used to relate `k`-special soundness to CWSS as the `ℓᵢ = 1` case.

  Marked `@[reducible]` so that instances on `pSpec.Challenge i` (e.g. `Fintype`, `SampleableType`)
  are found for `(ofSpecialSound k).alphabet i`. -/
@[reducible]
def ofSpecialSound (k : pSpec.ChallengeIdx → ℕ)
    (hk : ∀ i : pSpec.ChallengeIdx, 2 ≤ k i) : CWSSStructure pSpec where
  coordIndex := fun _ => ⟨1, Nat.zero_lt_one⟩
  alphabet := fun i => pSpec.Challenge i
  decompose := fun i => (Equiv.funUnique (Fin 1) (pSpec.Challenge i)).symm
  soundnessParam := fun i => ⟨k i, hk i⟩
  arity := fun i => 1 * (k i - 1) + 1
  arity_eq := rfl

end CWSSStructure

