/-
Copyright (c) 2027 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: František Silváši, Julian Sutherland, Ilia Vlasov, Quang Dao
-/
module

public import ArkLib.Data.CodingTheory.ProximityGap.BCIKS20.GeneratorBounds
public import ArkLib.Data.CodingTheory.ProximityGenerator.Multilinear
public import ArkLib.ProofSystem.Fri.Batched.Knowledge
public import ArkLib.ProofSystem.Fri.CloseCompleteness

/-!
# Soundness of batched FRI for concrete generators

The soundness theorems of batched FRI (`Fri.batchRound_rbrSoundness`,
`Fri.batchedFri_nonAdaptiveSoundness`) hold for every generator `G`. Their batching error is the
correlated-agreement error `caError G C δ δ` of `G` on the initial Reed–Solomon code
`C = code ω (2 ^ (∑ j, s j) * d)`. This file replaces that error by a proved bound for four
generators:

* the affine-space generator `AffineSpaceGenerator F m`, with the error `errorBound δ deg ω` of
  [BCIKS20] below the Johnson radius (`ProximityGap.caError_affineSpace_le`);
* the powers generator `univariatePowersGenerator F m`, with the error `m * errorBound δ deg ω`
  (`ProximityGap.caError_powers_le`);
* the multilinear generator `multilinearBatchGenerator F t` for `2 ^ t` words, with the error
  `t * 2 ^ n / |F|` in the unique-decoding regime (`ProximityGap.caError_multilinearBatch_le`);
* the same generator with the error `t * affineLineMcaJohnsonError` up to the 1.5-Johnson radius
  (`ProximityGap.caError_multilinearBatch_le_johnson`).

For each generator there are three statements: round-by-round soundness of the batching round,
soundness of the batching round, and soundness of batched FRI. Each is the generic statement with
the batching error bounded by `ε`, applied to the bound of the generator.

The statements about the batching round alone have the closed output language
`(closeFoldRel ω s d δ 0).language`: the combined word has relative distance at most `δ` from the
code. This language contains FRI's strict input language `proximityLanguage ω s d δ`, so the
round theorems bound the probability of producing an exact codeword even at `δ = 0`. Batched FRI
composes the strict round theorem `batchRound_rbrSoundness` with FRI's soundness.

## Main statements

* `Fri.combineWords_not_mem_closeFoldRel_language`: a seed that is not bad leaves FRI a word at
  relative distance more than `δ` from the code.
* `Fri.batchRound_rbrSoundness_of_caError_le`,
  `Fri.batchRound_nonAdaptiveSoundness_of_caError_le`,
  `Fri.batchedFri_nonAdaptiveSoundness_of_caError_le`: the soundness theorems with any upper
  bound `ε` of `caError G C δ δ` as the batching error.
* `Fri.batchRound_rbrSoundness_affineSpace`, `Fri.batchRound_nonAdaptiveSoundness_affineSpace`,
  `Fri.batchedFri_nonAdaptiveSoundness_affineSpace`: the affine-space generator.
* `Fri.batchRound_rbrSoundness_powers`, `Fri.batchRound_nonAdaptiveSoundness_powers`,
  `Fri.batchedFri_nonAdaptiveSoundness_powers`: the powers generator.
* `Fri.batchRound_rbrSoundness_multilinear`, `Fri.batchRound_nonAdaptiveSoundness_multilinear`,
  `Fri.batchedFri_nonAdaptiveSoundness_multilinear`: the multilinear generator in the
  unique-decoding regime.
* `Fri.batchRound_rbrSoundness_multilinearJohnson`,
  `Fri.batchRound_nonAdaptiveSoundness_multilinearJohnson`,
  `Fri.batchedFri_nonAdaptiveSoundness_multilinearJohnson`: the multilinear generator up to the
  1.5-Johnson radius.

## Implementation notes

The Choreo layer has no monotonicity lemma for round-by-round soundness, so
`batchRound_rbrSoundness_of_caError_le` repeats the bad-event argument of
`batchRound_rbrSoundness`, with the weaker bound and the closed output language. Soundness of
batched FRI is monotone in the error (`OracleVerifier.nonAdaptiveSoundnessWithOracle_mono`),
which gives `batchedFri_nonAdaptiveSoundness_of_caError_le` directly.

## References

* [Ben-Sasson, Carmon, Ishai, Kopparty, and Saraf, *Proximity Gaps for Reed–Solomon
  Codes*][BCIKS20]
* [Ben-Sasson, Bentov, Horesh, and Riabzev, *Fast Reed–Solomon Interactive Oracle Proofs of
  Proximity*][BBHR18FRI]
-/

@[expose] public section

namespace Fri

open Interactive Interactive.Choreo Interaction Domain CompPoly OracleComp ReedSolomon
  ProximityGap Code CoreDefinitions
open PFunctor FreeM
open scoped ENNReal NNReal ProbabilityTheory

variable {F : Type} [Field F] [DecidableEq F] {m n k : ℕ} (ω : SmoothCosetFftDomain n F)
variable (s : Fin (k + 1) → ℕ+) (hs : ∑ j, (s j : ℕ) ≤ n) (d : ℕ+) (l : ℕ)

/-! ### Any bound on the batching error -/

section generic

variable {S : Type} [SampleableType S] (G : Generator S (Fin (m + 1)) F) (θ : ℝ) (δ : ℝ≥0)

omit [SampleableType S] in
/-- **A good seed leaves FRI a word that is not close.** If the seed `x` is not bad, the history
of the combined word lies outside the language of `closeFoldRel ω s d δ 0`: no polynomial of
degree less than `2 ^ (∑ j, s j) * d` has evaluations within relative distance `δ` of the combined
word. Such a polynomial would put the combined word within `δ` of the code. -/
theorem combineWords_not_mem_closeFoldRel_language (w : Fin (m + 1) → F → F) (x : S)
    (h : ¬ BatchBad ω s d G δ w x) :
    (Fin.elim0, (combineWords (G x)).f w) ∉ (closeFoldRel ω s d δ 0).language := by
  intro hmem
  obtain ⟨p, hp⟩ := (Set.mem_language_iff _ _).mp hmem
  obtain ⟨hdist, hdeg⟩ := (mem_closeFoldRel_zero ω s d δ _ _ p).mp hp
  refine h ((relCloseToCode_iff_relCloseToCodeword_of_minDist _ δ).mpr
    ⟨_, eval_mem_initialCode ω s d p (by simpa [foldingDegree] using hdeg), ?_⟩)
  rw [sum_smul_batchStack]
  exact hdist

/-- **Round-by-round soundness of the batching round with a bound on the batching error.** If
`caError G C δ δ ≤ ε` for the initial code `C`, the batching round is round-by-round sound from
`batchedProximityLanguage` to the language of FRI's relation on close inputs,
`(closeFoldRel ω s d δ 0).language`, with error `ε`. That language holds when the combined word has
relative distance at most `δ` from the code, so it contains FRI's strict input language
`proximityLanguage ω s d δ`, and the theorem bounds the probability of producing an exact codeword
even at `δ = 0`. The seed bound is `prob_batchBad_le` followed by `hε`, and a seed that is not
bad leaves FRI a word outside the language (`combineWords_not_mem_closeFoldRel_language`).
Batched FRI composes the strict version, `batchRound_rbrSoundness`. -/
theorem batchRound_rbrSoundness_of_caError_le (ε : ℝ≥0∞)
    (hε : caError G ((code ω (2 ^ (∑ j, (s j : ℕ)) * (d : ℕ)) : Submodule F (Fin (2 ^ n) → F)) :
      Set (Fin (2 ^ n) → F)) δ δ ≤ ε) :
    (oracleVerifier (batchRound G)).rbrSoundness (batchedProximityLanguage ω s d δ)
      (closeFoldRel ω s d δ 0).language (fun _ => ε) := by
  refine oracleVerifier_rbrSoundnessUsing_of_badEvents _ _ _ _ _ (batchBadEvents ω s d G δ)
    (fun x hx => ⟨(prob_batchBad_le ω s d G δ x.2 hx).trans hε, fun _ _ => trivial⟩)
    fun x _ tr _ hout => ?_
  obtain ⟨⟨⟩, w⟩ := x
  obtain ⟨r, ⟨⟩⟩ := tr
  by_contra hocc
  exact combineWords_not_mem_closeFoldRel_language ω s d G δ w r (fun h => hocc (.inl h)) hout

omit [DecidableEq F] [SampleableType S] in
/-- The batching round has one challenge, the seed: a constant error `e` sums to at most `e`
along every path. -/
theorem sum_challengeNodesOn_batchProtocolSpec_le (e : ℝ≥0∞) (path : Path (batchProtocolSpec S)) :
    ∑ c ∈ challengeNodesOn oracleRoles (batchProtocolSpec S) path, (fun _ => e) c ≤ e := by
  rcases path with ⟨_, ⟨⟩⟩
  rw [sum_challengeNodesOn_receiver (h := rfl), challengeNodesOn_pure, Finset.sum_empty, add_zero]

/-- **Soundness of the batching round with a bound on the batching error.** If
`caError G C δ δ ≤ ε` for the initial code `C`, the verifier of the batching round, with a uniform
seed, produces a claim in the language of `closeFoldRel ω s d δ 0` (a combined word within
relative distance `δ` of the code) with probability at most `ε` when the input words are not
jointly `δ`-close to `C`. It is
`batchRound_rbrSoundness_of_caError_le` at the single challenge. -/
theorem batchRound_nonAdaptiveSoundness_of_caError_le (ε : ℝ≥0∞)
    (hε : caError G ((code ω (2 ^ (∑ j, (s j : ℕ)) * (d : ℕ)) : Submodule F (Fin (2 ^ n) → F)) :
      Set (Fin (2 ^ n) → F)) δ δ ≤ ε) :
    (oracleVerifier (batchRound G)).nonAdaptiveSoundness (batchedProximityLanguage ω s d δ)
      (closeFoldRel ω s d δ 0).language ε :=
  nonAdaptiveSoundness_of_rbrSoundnessUsing_le
    (batchRound_rbrSoundness_of_caError_le ω s d G δ ε hε)
    (sum_challengeNodesOn_batchProtocolSpec_le ε)

variable [SampleableType F]

/-- **Soundness of batched FRI with a bound on the batching error.** If `caError G C δ δ ≤ ε` for
the initial code `C`, the verifier of `batchedFri`, with every challenge drawn uniformly, accepts
input words that are not jointly `δ`-close to `C` with probability at most
`ε + ∑ j, foldingError j + ENNReal.ofReal (1 - min θ δ) ^ l`. It is
`batchedFri_nonAdaptiveSoundness` with a larger error. -/
theorem batchedFri_nonAdaptiveSoundness_of_caError_le (ε : ℝ≥0∞)
    (hε : caError G ((code ω (2 ^ (∑ j, (s j : ℕ)) * (d : ℕ)) : Submodule F (Fin (2 ^ n) → F)) :
      Set (Fin (2 ^ n) → F)) δ δ ≤ ε) :
    (oracleVerifier (batchedFri ω s hs d l G)).nonAdaptiveSoundness
      (batchedProximityLanguage ω s d δ) Set.univ
      (ε + ∑ j, (foldingError (ω := ω) s d θ j : ℝ≥0∞) +
        ENNReal.ofReal (1 - min θ (δ : ℝ)) ^ l) :=
  OracleVerifier.nonAdaptiveSoundnessWithOracle_mono
    (batchedFri_nonAdaptiveSoundness ω s hs d l G θ δ)
    (by gcongr)

end generic

/-! ### Concrete generators -/

section generators

variable [Fintype F] [SampleableType F] (θ : ℝ) (δ : ℝ≥0)

/-- The degree bound of the initial code is positive. -/
theorem initialDegree_pos : 0 < 2 ^ (∑ j, (s j : ℕ)) * (d : ℕ) :=
  Nat.mul_pos (Nat.two_pow_pos _) d.pos

/-! #### The affine-space generator -/

/-- **Round-by-round soundness of the batching round with the affine-space generator**, with the
error `errorBound δ deg ω` of BCIKS20 for `δ` below the Johnson radius `1 - √ρ`. Here
`deg = 2 ^ (∑ j, s j) * d` is the degree bound of the initial code and `ρ` its rate. -/
theorem batchRound_rbrSoundness_affineSpace
    (hδ : δ < 1 - sqrtRate (2 ^ (∑ j, (s j : ℕ)) * (d : ℕ)) (ω : Fin (2 ^ n) ↪ F)) :
    (oracleVerifier (batchRound (AffineSpaceGenerator F m))).rbrSoundness
      (batchedProximityLanguage ω s d δ) (closeFoldRel ω s d δ 0).language
      (fun _ => (errorBound δ (2 ^ (∑ j, (s j : ℕ)) * (d : ℕ)) (ω : Fin (2 ^ n) ↪ F) : ℝ≥0∞)) :=
  batchRound_rbrSoundness_of_caError_le ω s d _ δ _
    (caError_affineSpace_le m (initialDegree_pos s d) hδ)

/-- **Soundness of the batching round with the affine-space generator**, with the error
`errorBound δ deg ω` of BCIKS20 for `δ` below the Johnson radius. -/
theorem batchRound_nonAdaptiveSoundness_affineSpace
    (hδ : δ < 1 - sqrtRate (2 ^ (∑ j, (s j : ℕ)) * (d : ℕ)) (ω : Fin (2 ^ n) ↪ F)) :
    (oracleVerifier (batchRound (AffineSpaceGenerator F m))).nonAdaptiveSoundness
      (batchedProximityLanguage ω s d δ) (closeFoldRel ω s d δ 0).language
      (errorBound δ (2 ^ (∑ j, (s j : ℕ)) * (d : ℕ)) (ω : Fin (2 ^ n) ↪ F) : ℝ≥0∞) :=
  batchRound_nonAdaptiveSoundness_of_caError_le ω s d _ δ _
    (caError_affineSpace_le m (initialDegree_pos s d) hδ)

/-- **Soundness of batched FRI with the affine-space generator.** For `δ` below the Johnson
radius, the error is `errorBound δ deg ω + ∑ j, foldingError j + ENNReal.ofReal (1 - min θ δ) ^ l`,
with the batching error of BCIKS20. -/
theorem batchedFri_nonAdaptiveSoundness_affineSpace
    (hδ : δ < 1 - sqrtRate (2 ^ (∑ j, (s j : ℕ)) * (d : ℕ)) (ω : Fin (2 ^ n) ↪ F)) :
    (oracleVerifier (batchedFri ω s hs d l (AffineSpaceGenerator F m))).nonAdaptiveSoundness
      (batchedProximityLanguage ω s d δ) Set.univ
      ((errorBound δ (2 ^ (∑ j, (s j : ℕ)) * (d : ℕ)) (ω : Fin (2 ^ n) ↪ F) : ℝ≥0∞) +
        ∑ j, (foldingError (ω := ω) s d θ j : ℝ≥0∞) +
        ENNReal.ofReal (1 - min θ (δ : ℝ)) ^ l) :=
  batchedFri_nonAdaptiveSoundness_of_caError_le ω s hs d l _ θ δ _
    (caError_affineSpace_le m (initialDegree_pos s d) hδ)

/-! #### The powers generator -/

/-- **Round-by-round soundness of the batching round with the powers generator**, with the error
`m * errorBound δ deg ω` of BCIKS20 for `δ` below the Johnson radius. -/
theorem batchRound_rbrSoundness_powers
    (hδ : δ < 1 - sqrtRate (2 ^ (∑ j, (s j : ℕ)) * (d : ℕ)) (ω : Fin (2 ^ n) ↪ F)) :
    (oracleVerifier (batchRound (univariatePowersGenerator F m))).rbrSoundness
      (batchedProximityLanguage ω s d δ) (closeFoldRel ω s d δ 0).language
      (fun _ => ((m * errorBound δ (2 ^ (∑ j, (s j : ℕ)) * (d : ℕ)) (ω : Fin (2 ^ n) ↪ F) :
        ℝ≥0) : ℝ≥0∞)) :=
  batchRound_rbrSoundness_of_caError_le ω s d _ δ _
    (caError_powers_le m (initialDegree_pos s d) hδ)

/-- **Soundness of the batching round with the powers generator**, with the error
`m * errorBound δ deg ω` of BCIKS20 for `δ` below the Johnson radius. -/
theorem batchRound_nonAdaptiveSoundness_powers
    (hδ : δ < 1 - sqrtRate (2 ^ (∑ j, (s j : ℕ)) * (d : ℕ)) (ω : Fin (2 ^ n) ↪ F)) :
    (oracleVerifier (batchRound (univariatePowersGenerator F m))).nonAdaptiveSoundness
      (batchedProximityLanguage ω s d δ) (closeFoldRel ω s d δ 0).language
      ((m * errorBound δ (2 ^ (∑ j, (s j : ℕ)) * (d : ℕ)) (ω : Fin (2 ^ n) ↪ F) : ℝ≥0) :
        ℝ≥0∞) :=
  batchRound_nonAdaptiveSoundness_of_caError_le ω s d _ δ _
    (caError_powers_le m (initialDegree_pos s d) hδ)

/-- **Soundness of batched FRI with the powers generator.** For `δ` below the Johnson radius, the
error is `m * errorBound δ deg ω + ∑ j, foldingError j + ENNReal.ofReal (1 - min θ δ) ^ l`. -/
theorem batchedFri_nonAdaptiveSoundness_powers
    (hδ : δ < 1 - sqrtRate (2 ^ (∑ j, (s j : ℕ)) * (d : ℕ)) (ω : Fin (2 ^ n) ↪ F)) :
    (oracleVerifier (batchedFri ω s hs d l (univariatePowersGenerator F m))).nonAdaptiveSoundness
      (batchedProximityLanguage ω s d δ) Set.univ
      (((m * errorBound δ (2 ^ (∑ j, (s j : ℕ)) * (d : ℕ)) (ω : Fin (2 ^ n) ↪ F) : ℝ≥0) :
          ℝ≥0∞) +
        ∑ j, (foldingError (ω := ω) s d θ j : ℝ≥0∞) +
        ENNReal.ofReal (1 - min θ (δ : ℝ)) ^ l) :=
  batchedFri_nonAdaptiveSoundness_of_caError_le ω s hs d l _ θ δ _
    (caError_powers_le m (initialDegree_pos s d) hδ)

/-! #### The multilinear generator, unique decoding -/

/-- The batching error of the multilinear generator in the unique-decoding regime: for `δ` up to
the unique-decoding radius of the initial code, the error is `t * 2 ^ n / |F|`
(`caError_multilinearBatch_le`). -/
theorem caError_multilinearBatch_initialCode_le (t : ℕ)
    (hδ : δ ≤ relativeUniqueDecodingRadius
      ((code ω (2 ^ (∑ j, (s j : ℕ)) * (d : ℕ)) : Submodule F (Fin (2 ^ n) → F)) :
        Set (Fin (2 ^ n) → F))) :
    caError (multilinearBatchGenerator F t)
        ((code ω (2 ^ (∑ j, (s j : ℕ)) * (d : ℕ)) : Submodule F (Fin (2 ^ n) → F)) :
          Set (Fin (2 ^ n) → F)) δ δ ≤
      ((t * (2 ^ n / Fintype.card F) : ℝ≥0) : ℝ≥0∞) := by
  have h := caError_multilinearBatch_le (F := F) t hδ
  rw [Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat] at h
  exact h

/-- **Round-by-round soundness of the batching round with the multilinear generator** for `2 ^ t`
words, with the error `t * 2 ^ n / |F|` for `δ` up to the unique-decoding radius of the initial
code. -/
theorem batchRound_rbrSoundness_multilinear (t : ℕ)
    (hδ : δ ≤ relativeUniqueDecodingRadius
      ((code ω (2 ^ (∑ j, (s j : ℕ)) * (d : ℕ)) : Submodule F (Fin (2 ^ n) → F)) :
        Set (Fin (2 ^ n) → F))) :
    (oracleVerifier (batchRound (multilinearBatchGenerator F t))).rbrSoundness
      (batchedProximityLanguage ω s d δ) (closeFoldRel ω s d δ 0).language
      (fun _ => ((t * (2 ^ n / Fintype.card F) : ℝ≥0) : ℝ≥0∞)) :=
  batchRound_rbrSoundness_of_caError_le ω s d _ δ _
    (caError_multilinearBatch_initialCode_le ω s d δ t hδ)

/-- **Soundness of the batching round with the multilinear generator** for `2 ^ t` words, with
the error `t * 2 ^ n / |F|` for `δ` up to the unique-decoding radius of the initial code. -/
theorem batchRound_nonAdaptiveSoundness_multilinear (t : ℕ)
    (hδ : δ ≤ relativeUniqueDecodingRadius
      ((code ω (2 ^ (∑ j, (s j : ℕ)) * (d : ℕ)) : Submodule F (Fin (2 ^ n) → F)) :
        Set (Fin (2 ^ n) → F))) :
    (oracleVerifier (batchRound (multilinearBatchGenerator F t))).nonAdaptiveSoundness
      (batchedProximityLanguage ω s d δ) (closeFoldRel ω s d δ 0).language
      ((t * (2 ^ n / Fintype.card F) : ℝ≥0) : ℝ≥0∞) :=
  batchRound_nonAdaptiveSoundness_of_caError_le ω s d _ δ _
    (caError_multilinearBatch_initialCode_le ω s d δ t hδ)

/-- **Soundness of batched FRI with the multilinear generator** for `2 ^ t` words. For `δ` up to
the unique-decoding radius of the initial code, the error is
`t * 2 ^ n / |F| + ∑ j, foldingError j + ENNReal.ofReal (1 - min θ δ) ^ l`. -/
theorem batchedFri_nonAdaptiveSoundness_multilinear (t : ℕ)
    (hδ : δ ≤ relativeUniqueDecodingRadius
      ((code ω (2 ^ (∑ j, (s j : ℕ)) * (d : ℕ)) : Submodule F (Fin (2 ^ n) → F)) :
        Set (Fin (2 ^ n) → F))) :
    (oracleVerifier (batchedFri ω s hs d l (multilinearBatchGenerator F t))).nonAdaptiveSoundness
      (batchedProximityLanguage ω s d δ) Set.univ
      (((t * (2 ^ n / Fintype.card F) : ℝ≥0) : ℝ≥0∞) +
        ∑ j, (foldingError (ω := ω) s d θ j : ℝ≥0∞) +
        ENNReal.ofReal (1 - min θ (δ : ℝ)) ^ l) :=
  batchedFri_nonAdaptiveSoundness_of_caError_le ω s hs d l _ θ δ _
    (caError_multilinearBatch_initialCode_le ω s d δ t hδ)

/-! #### The multilinear generator, up to the 1.5-Johnson radius -/

section johnson

variable (t : ℕ) (δ_min η : ℝ≥0)
  (hdist : (δ_min : ℝ) = (minDist ((code ω (2 ^ (∑ j, (s j : ℕ)) * (d : ℕ)) :
    Submodule F (Fin (2 ^ n) → F)) : Set (Fin (2 ^ n) → F)) : ℝ) / 2 ^ n)
  (hη : 0 < η) (hη_lt : η < δ_min)
  (hδ : (δ : ℝ) ≤ 1 - (1 - (δ_min : ℝ) + (η : ℝ)) ^ ((1 : ℝ) / 3))

include hdist hη hη_lt hδ

/-- The batching error of the multilinear generator up to the 1.5-Johnson radius: with `δ_min`
the relative minimum distance of the initial code, `0 < η < δ_min` and
`δ ≤ 1 - (1 - δ_min + η) ^ (1 / 3)`, the error is `t * affineLineMcaJohnsonError 2 ^ n |F| δ_min η`
(`caError_multilinearBatch_le_johnson`). -/
theorem caError_multilinearBatch_initialCode_le_johnson :
    caError (multilinearBatchGenerator F t)
        ((code ω (2 ^ (∑ j, (s j : ℕ)) * (d : ℕ)) : Submodule F (Fin (2 ^ n) → F)) :
          Set (Fin (2 ^ n) → F)) δ δ ≤
      (t * affineLineMcaJohnsonError (2 ^ n) (Fintype.card F) δ_min η : ℝ≥0) := by
  have h := caError_multilinearBatch_le_johnson t
    (code (ω : Fin (2 ^ n) ↪ F) (2 ^ (∑ j, (s j : ℕ)) * (d : ℕ))) δ_min η δ
    (by rw [Fintype.card_fin]; exact_mod_cast hdist) hη hη_lt hδ
  rw [Fintype.card_fin] at h
  exact h

/-- **Round-by-round soundness of the batching round with the multilinear generator up to the
1.5-Johnson radius**, with the error `t * affineLineMcaJohnsonError 2 ^ n |F| δ_min η`. -/
theorem batchRound_rbrSoundness_multilinearJohnson :
    (oracleVerifier (batchRound (multilinearBatchGenerator F t))).rbrSoundness
      (batchedProximityLanguage ω s d δ) (closeFoldRel ω s d δ 0).language
      (fun _ => ((t * affineLineMcaJohnsonError (2 ^ n) (Fintype.card F) δ_min η : ℝ≥0) :
        ℝ≥0∞)) :=
  batchRound_rbrSoundness_of_caError_le ω s d _ δ _
    (caError_multilinearBatch_initialCode_le_johnson ω s d δ t δ_min η hdist hη hη_lt hδ)

/-- **Soundness of the batching round with the multilinear generator up to the 1.5-Johnson
radius**, with the error `t * affineLineMcaJohnsonError 2 ^ n |F| δ_min η`. -/
theorem batchRound_nonAdaptiveSoundness_multilinearJohnson :
    (oracleVerifier (batchRound (multilinearBatchGenerator F t))).nonAdaptiveSoundness
      (batchedProximityLanguage ω s d δ) (closeFoldRel ω s d δ 0).language
      ((t * affineLineMcaJohnsonError (2 ^ n) (Fintype.card F) δ_min η : ℝ≥0) : ℝ≥0∞) :=
  batchRound_nonAdaptiveSoundness_of_caError_le ω s d _ δ _
    (caError_multilinearBatch_initialCode_le_johnson ω s d δ t δ_min η hdist hη hη_lt hδ)

/-- **Soundness of batched FRI with the multilinear generator up to the 1.5-Johnson radius.** The
error is `t * affineLineMcaJohnsonError 2 ^ n |F| δ_min η + ∑ j, foldingError j +
ENNReal.ofReal (1 - min θ δ) ^ l`. -/
theorem batchedFri_nonAdaptiveSoundness_multilinearJohnson :
    (oracleVerifier (batchedFri ω s hs d l (multilinearBatchGenerator F t))).nonAdaptiveSoundness
      (batchedProximityLanguage ω s d δ) Set.univ
      (((t * affineLineMcaJohnsonError (2 ^ n) (Fintype.card F) δ_min η : ℝ≥0) : ℝ≥0∞) +
        ∑ j, (foldingError (ω := ω) s d θ j : ℝ≥0∞) +
        ENNReal.ofReal (1 - min θ (δ : ℝ)) ^ l) :=
  batchedFri_nonAdaptiveSoundness_of_caError_le ω s hs d l _ θ δ _
    (caError_multilinearBatch_initialCode_le_johnson ω s d δ t δ_min η hdist hη hη_lt hδ)

end johnson

end generators

end Fri
