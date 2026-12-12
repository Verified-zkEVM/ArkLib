/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import ArkLib.Data.CodingTheory.ProximityGap.Errors
public import ArkLib.ProofSystem.Fri.Choreo.Batched.Protocol
public import ArkLib.ProofSystem.Fri.Choreo.Soundness

/-!
# Soundness of batched FRI

The verifier of `batchedFri ω s hs d l G`, with every challenge drawn uniformly, is
round-by-round sound and sound for joint proximity to the initial Reed–Solomon code
`C = code ω (2 ^ (∑ j, s j) * d)`. An input is the `m + 1` words. It is in the language
`batchedProximityLanguage ω s d δ` when the words, read on the domain `ω`, are jointly `δ`-close to
`C`. That condition is `jointProximity C (batchStack ω w) δ`: the interleaved word has relative
distance at most `δ` from the interleaved code. The output language is `Set.univ`, as for FRI.

The batching round is round-by-round sound from `batchedProximityLanguage` to FRI's input language
`proximityLanguage ω s d δ` (`batchRound_rbrSoundness`), with one bad event at the seed.

* At the seed `x`, the event `BatchBad` is that the combined word has relative distance at most
  `δ` from `C`. The combined word is `∑ i, G x i • u i`, where `u i` are the input words on `ω`.
  If the input words are not jointly `δ`-close to `C`, a uniform seed makes the event occur with
  probability at most `caError G C δ δ` (`ProximityGap.prob_le_caError`).
* If the event does not occur, the combined word has relative distance more than `δ` from `C`.
  FRI's input, the history of the combined word, then lies outside FRI's language
  `proximityLanguage ω s d δ`, the strict `δ`-neighborhood of `C`
  (`combineWords_not_mem_proximityLanguage`). The two radii fit. The event uses the closed
  inequality `≤ δ`, and FRI's language uses the strict one. The complement of the closed event
  therefore lies inside the complement of the strict language.

`Choreo.rbrSoundness_bind` composes the batching round with `fri_rbrSoundness`. The error is
`caError G C δ δ` at the seed followed by FRI's errors (`batchedFriRbrError`). Every path meets the
seed once and then follows a path of FRI, and the soundness error is
`caError G C δ δ + ∑ j, foldingError j + ENNReal.ofReal (1 - min θ δ) ^ l`
(`Choreo.soundness_of_rbrSoundness_le`).

## Main definitions

* `Fri.Choreo.batchStack`: the input words on the domain `ω`, as a word stack.
* `Fri.Choreo.batchedProximityLanguage`: the input words jointly `δ`-close to the initial code.
* `Fri.Choreo.BatchBad`: the event at the seed.
* `Fri.Choreo.batchedFriRbrError`: the error `caError G C δ δ` at the seed and FRI's errors
  `friRbrError` after it.

## Main statements

* `Fri.Choreo.batchRound_rbrSoundness`: round-by-round soundness of the batching round, into FRI's
  input language.
* `Fri.Choreo.batchedFri_rbrSoundness`: round-by-round soundness of `batchedFri` with errors
  `batchedFriRbrError`.
* `Fri.Choreo.batchedFri_soundness`: soundness of `batchedFri` with error
  `caError G C δ δ + ∑ j, foldingError j + ENNReal.ofReal (1 - min θ δ) ^ l`.
-/

@[expose] public section

namespace Fri.Choreo

open Interactive Interactive.Choreo Interaction Domain CompPoly OracleComp ReedSolomon
  ProximityGap Code
open PFunctor FreeM
open scoped ENNReal NNReal ProbabilityTheory

variable {F : Type} [Field F] [DecidableEq F] {m n k : ℕ} (ω : SmoothCosetFftDomain n F)

/-! ### The language and the event at the seed -/

/-- **The input words on the domain `ω`**, as the rows of a word stack: row `i` is the word
`z ↦ w i (ω z)`. -/
def batchStack (w : Fin (m + 1) → F → F) : WordStack F (Fin (m + 1)) (Fin (2 ^ n)) :=
  Matrix.of fun i z => w i (ω z)

variable (s : Fin (k + 1) → ℕ+) (hs : ∑ j, (s j : ℕ) ≤ n) (d : ℕ+) (l : ℕ)

/-- **The input words jointly close to the initial code.** The `m + 1` words, read on the domain
`ω`, are jointly `δ`-close to the code of degree less than `2 ^ (∑ j, s j) * d`. That is, the
interleaved word has relative distance at most `δ` from the interleaved code (`jointProximity`).
The statement, `()`, plays no role. -/
def batchedProximityLanguage (δ : ℝ≥0) : Set (Unit × (batchInput F m).bundle.Data) :=
  {x | jointProximity
    ((code ω (2 ^ (∑ j, (s j : ℕ)) * (d : ℕ)) : Submodule F (Fin (2 ^ n) → F)) :
      Set (Fin (2 ^ n) → F)) (batchStack ω x.2) δ}

variable {S : Type} (G : CoreDefinitions.Generator S (Fin (m + 1)) F) (θ : ℝ) (δ : ℝ≥0)

/-- **The bad event at the seed.** The seed `x` is bad for the input words `w` when their
combination has relative distance at most `δ` from the code of degree less than
`2 ^ (∑ j, s j) * d`. The combination is `∑ i, G x i • batchStack ω w i`. This is the event that
`caError` bounds. -/
def BatchBad (w : Fin (m + 1) → F → F) (x : S) : Prop :=
  δᵣ(∑ i, G x i • batchStack ω w i,
    ((code ω (2 ^ (∑ j, (s j : ℕ)) * (d : ℕ)) : Submodule F (Fin (2 ^ n) → F)) :
      Set (Fin (2 ^ n) → F))) ≤ δ

omit [DecidableEq F] in
/-- The combined word on `ω` is the combination of the rows of `batchStack`. -/
theorem sum_smul_batchStack (a : Fin (m + 1) → F) (w : Fin (m + 1) → F → F) :
    ∑ i, a i • batchStack ω w i = fun z => (combineWords a).f w 0 (ω z) := by
  funext z
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, combineWords_f, batchStack,
    Matrix.of_apply]

/-- **A good seed leaves FRI a far word.** If the seed `x` is not bad, the history of the combined
word, FRI's input, lies outside `proximityLanguage ω s d δ`. A codeword at relative distance less
than `δ` from the combined word would put the combined word within `δ` of the code. -/
theorem combineWords_not_mem_proximityLanguage (w : Fin (m + 1) → F → F) (x : S)
    (h : ¬ BatchBad ω s d G δ w x) :
    ((Fin.elim0, (combineWords (G x)).f w) : (Fin 0 → F) × (historySlot F 0).bundle.Data) ∉
      proximityLanguage ω s d (δ : ℝ) := by
  rintro ⟨u, hu, hlt⟩
  refine h ((relCloseToCode_iff_relCloseToCodeword_of_minDist _ δ).mpr ⟨u, hu, ?_⟩)
  rw [sum_smul_batchStack]
  exact_mod_cast hlt.le

/-! ### The seed bound -/

variable [SampleableType S]

/-- **The seed bound.** If the input words `w` are not jointly `δ`-close to the initial code, a
uniform seed is bad with probability at most `caError G C δ δ` (`prob_le_caError`). -/
theorem prob_batchBad_le (w : Fin (m + 1) → F → F)
    (hw : ¬ jointProximity
      ((code ω (2 ^ (∑ j, (s j : ℕ)) * (d : ℕ)) : Submodule F (Fin (2 ^ n) → F)) :
        Set (Fin (2 ^ n) → F)) (batchStack ω w) δ) :
    Pr{let r ← $ᵗ S}[BatchBad ω s d G δ w r] ≤
      caError G ((code ω (2 ^ (∑ j, (s j : ℕ)) * (d : ℕ)) : Submodule F (Fin (2 ^ n) → F)) :
        Set (Fin (2 ^ n) → F)) δ δ :=
  prob_le_caError G _ (batchStack ω w) δ δ hw

/-! ### The batching round and batched FRI -/

section batchedFri

variable [SampleableType F]

/-- **The bad event of the batching round**, from the input words `x.2`: the seed `r` is bad when
`BatchBad` holds for the input words. -/
def batchBadEvents (x : Unit × (batchInput F m).bundle.Data) :
    BadEventTree oracleRoles (batchProtocolSpec S) :=
  .oracleChallenge (fun r => BatchBad ω s d G δ x.2 r) fun _ => .done

omit [SampleableType F] in
/-- **Round-by-round soundness of the batching round**, from `batchedProximityLanguage` to FRI's
input language `proximityLanguage ω s d δ`, with the uniform sampler and error `caError G C δ δ`.
Here `C` is the code of degree less than `2 ^ (∑ j, s j) * d`. The seed is bad with probability
at most `caError G C δ δ` (`prob_batchBad_le`), and a seed that is not bad leaves FRI a far word
(`combineWords_not_mem_proximityLanguage`). -/
theorem batchRound_rbrSoundness :
    (oracleVerifier (batchRound G)).rbrSoundness (batchedProximityLanguage ω s d δ)
      (proximityLanguage ω s d (δ : ℝ)) ⟨uniformDraw (batchProtocolSpec S)⟩
      (fun _ => caError G ((code ω (2 ^ (∑ j, (s j : ℕ)) * (d : ℕ)) :
        Submodule F (Fin (2 ^ n) → F)) : Set (Fin (2 ^ n) → F)) δ δ) := by
  refine oracleVerifier_rbrSoundness_of_badEvents _ _ _ _ _ (batchBadEvents ω s d G δ)
    (fun x hx => ⟨prob_batchBad_le ω s d G δ x.2 hx, fun _ _ => trivial⟩)
    fun x _ tr _ hout => ?_
  obtain ⟨⟨⟩, w⟩ := x
  obtain ⟨r, ⟨⟩⟩ := tr
  by_contra hocc
  exact combineWords_not_mem_proximityLanguage ω s d G δ w r (fun h => hocc (.inl h)) hout

/-- **The round-by-round errors of batched FRI**, at the challenge nodes of
`batchedFriProtocolSpec`: `caError G C δ δ` at the seed and FRI's errors `friRbrError` at the
challenges after it. Here `C` is the code of degree less than `2 ^ (∑ j, s j) * d`. -/
noncomputable def batchedFriRbrError :
    ChallengeNode oracleRoles (batchedFriProtocolSpec F S n k l) → ℝ≥0∞ :=
  combineDraw (m := fun _ => ℝ≥0∞) oracleRoles (batchProtocolSpec S) _
    (fun _ => caError G
      ((code ω (2 ^ (∑ j, (s j : ℕ)) * (d : ℕ)) : Submodule F (Fin (2 ^ n) → F)) :
        Set (Fin (2 ^ n) → F)) δ δ)
    fun _ => friRbrError ω s d l θ δ

/-- The errors `batchedFriRbrError` along a path of batched FRI sum to at most
`caError G C δ δ + (∑ j, foldingError j + ENNReal.ofReal (1 - min θ δ) ^ l)`. Every path meets the
seed once and then follows a path of FRI. -/
theorem sum_challengeNodesOn_batchedFriRbrError_le
    (path : Path (batchedFriProtocolSpec F S n k l)) :
    ∑ c ∈ challengeNodesOn oracleRoles (batchedFriProtocolSpec F S n k l) path,
        batchedFriRbrError ω s d l G θ δ c ≤
      caError G ((code ω (2 ^ (∑ j, (s j : ℕ)) * (d : ℕ)) : Submodule F (Fin (2 ^ n) → F)) :
          Set (Fin (2 ^ n) → F)) δ δ +
        (∑ j, (foldingError (ω := ω) s d θ j : ℝ≥0∞) +
          ENNReal.ofReal (1 - min θ (δ : ℝ)) ^ l) := by
  have hbatch : ∀ (e : ℝ≥0∞) (path : Path (batchProtocolSpec S)),
      ∑ c ∈ challengeNodesOn oracleRoles (batchProtocolSpec S) path, (fun _ => e) c ≤ e := by
    rintro e ⟨_, ⟨⟩⟩
    rw [sum_challengeNodesOn_receiver (h := rfl), challengeNodesOn_pure, Finset.sum_empty,
      add_zero]
  exact (sum_challengeNodesOn_combineDraw (batchProtocolSpec S) (fun _ => friProtocolSpec F n k l) _ _
    path).le.trans (add_le_add (hbatch _ _) (sum_challengeNodesOn_friRbrError_le ω s d l θ δ _))

/-- **Round-by-round soundness of batched FRI.** The verifier of `batchedFri`, with the uniform
sampler of its protocol, is round-by-round sound for input words that are not jointly `δ`-close to
the initial code. The error is `caError G C δ δ` at the seed and FRI's errors `friRbrError` at the
later challenges (`batchedFriRbrError`). The output language is `Set.univ`. The batching round
(`batchRound_rbrSoundness`) ends in FRI's input language `proximityLanguage`, and
`Choreo.rbrSoundness_bind` composes it with `fri_rbrSoundness`. -/
theorem batchedFri_rbrSoundness :
    (oracleVerifier (batchedFri ω s hs d l G)).rbrSoundness (batchedProximityLanguage ω s d δ)
      Set.univ ⟨uniformDraw (batchedFriProtocolSpec F S n k l)⟩
      (batchedFriRbrError ω s d l G θ δ) := by
  rw [uniformDraw_append]
  exact rbrSoundness_bind _ _ (batchRound_rbrSoundness ω s d G δ)
    (fri_rbrSoundness ω s hs d l θ δ)

/-- **Soundness of batched FRI.** Suppose the input words are not jointly `δ`-close to the initial
code `C`. Then the verifier of `batchedFri`, with every challenge drawn uniformly, accepts with
probability at most `caError G C δ δ + ∑ j, foldingError j + ENNReal.ofReal (1 - min θ δ) ^ l`.
The output language is `Set.univ`. The theorem holds for every generator `G`, radius `θ` and radius
`δ`, with no hypothesis beyond the schedule fit `hs`. The bound is `batchedFri_rbrSoundness` summed
along a path (`sum_challengeNodesOn_batchedFriRbrError_le`). -/
theorem batchedFri_soundness :
    (oracleVerifier (batchedFri ω s hs d l G)).soundness
      (.ofStateless ⟨uniformDraw (batchedFriProtocolSpec F S n k l)⟩)
      (batchedProximityLanguage ω s d δ) Set.univ
      (caError G ((code ω (2 ^ (∑ j, (s j : ℕ)) * (d : ℕ)) : Submodule F (Fin (2 ^ n) → F)) :
          Set (Fin (2 ^ n) → F)) δ δ +
        ∑ j, (foldingError (ω := ω) s d θ j : ℝ≥0∞) +
        ENNReal.ofReal (1 - min θ (δ : ℝ)) ^ l) :=
  soundness_of_rbrSoundness_le (batchedFri_rbrSoundness ω s hs d l G θ δ) fun path =>
    (sum_challengeNodesOn_batchedFriRbrError_le ω s d l G θ δ path).trans_eq
      (add_assoc _ _ _).symm

end batchedFri

end Fri.Choreo
