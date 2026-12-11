/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import ArkLib.Data.CodingTheory.ProximityGap.Errors
public import ArkLib.ProofSystem.Fri.Choreo.Batched.Chain
public import ArkLib.ProofSystem.Fri.Choreo.Soundness

/-!
# Soundness of batched FRI

The composed verifier of batched FRI, `(batchedChain ω s hs d l G).verifier`, with the seed and
the challenges drawn by the chain's samplers, is round-by-round sound and sound for joint
proximity to the initial Reed–Solomon code `C = code ω (2 ^ (∑ j, s j) * d)`. An input, the
`m + 1` words, is in the language `batchedProximityLanguage ω s d δ` when the words, read on the
domain `ω`, are jointly `δ`-close to `C`: `jointProximity C (batchStack ω w) δ`, which says that the
interleaved word has relative distance at most `δ` from the interleaved code. The output language
is `Set.univ`, as for FRI.

The proof puts one bad event in front of FRI's tree (`badEvents`) and reuses FRI's bounds.

* At the seed `x`, the event `BatchBad` is that the combined word `∑ i, G x i • u i` of the input
  words `u i` on `ω` has relative distance at most `δ` from `C`. If the input words are not jointly
  `δ`-close to `C`, a uniform seed makes it occur with probability at most `caError G C δ δ`
  (`ProximityGap.prob_le_caError`).
* If the event does not occur, the combined word has relative distance more than `δ` from `C`.
  FRI's input, the history of the combined word, then lies outside FRI's language
  `proximityLanguage ω s d δ`, the strict `δ`-neighborhood of `C`
  (`combineWords_not_mem_proximityLanguage`). FRI's tree is bounded from there
  (`badEvents_bounded`). The two radii fit: the event uses the closed inequality `≤ δ` and FRI's
  language the strict one, and the complement of the closed event lies inside the complement of
  the strict language.

`BadEventTree.bounded_cons` and `BadEventTree.occurs_cons_of_validAcceptance` compose the
batching node with FRI's tree, its bounds (`badEvents_bounded`) and its acceptance bridge
(`badEvents_occurs`). The error is `caError G C δ δ` at the seed followed by FRI's errors
(`batchedRbrError`), and every path meets the seed once, so the soundness error is
`caError G C δ δ + ∑ j, foldingError j + ENNReal.ofReal (1 - min θ δ) ^ l`.

## Main definitions

* `Fri.Choreo.batchStack`: the input words on the domain `ω`, as a word stack.
* `Fri.Choreo.batchedProximityLanguage`: the input words jointly `δ`-close to the initial code.
* `Fri.Choreo.BatchBad`: the event at the seed.
* `Fri.Choreo.batchedBadEvents`: the bad events of batched FRI.
* `Fri.Choreo.batchedRbrError`: the error `caError G C δ δ` at the seed and FRI's errors
  `rbrError` after it.

## Main statements

* `Fri.Choreo.batchedChain_rbrSoundness`: round-by-round soundness with errors `batchedRbrError`.
* `Fri.Choreo.batchedChain_soundness`: soundness with error
  `caError G C δ δ + ∑ j, foldingError j + ENNReal.ofReal (1 - min θ δ) ^ l`.

## References

* [Ben-Sasson, E., Carmon, D., Ishai, Y., Kopparty, S., and Saraf, S., *Proximity Gaps for
  Reed–Solomon Codes*][BCIKS20]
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
`ω`, are jointly `δ`-close to the code of degree less than `2 ^ (∑ j, s j) * d`: the interleaved
word has relative distance at most `δ` from the interleaved code (`jointProximity`). The
statement, `()`, plays no role. -/
def batchedProximityLanguage (δ : ℝ≥0) : Set (Unit × (batchInput F m).bundle.Data) :=
  {x | jointProximity
    ((code ω (2 ^ (∑ j, (s j : ℕ)) * (d : ℕ)) : Submodule F (Fin (2 ^ n) → F)) :
      Set (Fin (2 ^ n) → F)) (batchStack ω x.2) δ}

variable {S : Type} (G : CoreDefinitions.Generator S (Fin (m + 1)) F) (θ : ℝ) (δ : ℝ≥0)

/-- **The bad event at the seed.** The seed `x` is bad for the input words `w` when their
combination `∑ i, G x i • batchStack ω w i` has relative distance at most `δ` from the code of
degree less than `2 ^ (∑ j, s j) * d`. This is the event that `caError` bounds. -/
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

/-! ### The tree of bad events -/

/-- **The bad events of batched FRI**, from the input words `x.2`: the seed `r` is bad when
`BatchBad` holds for the input words, and after it come FRI's bad events (`badEvents`) from the
output of the batching round, the history of the combined word. -/
def batchedBadEvents [SampleableType S] [SampleableType F]
    (x : Unit × (batchInput F m).bundle.Data) :
    BadEventTree oracleRoles (batchedChain ω s hs d l G).chain.protocol :=
  (BadEventTree.oracleChallenge (fun r => BatchBad ω s d G δ x.2 r) fun _ => .done).append
    fun tr => badEvents ω s hs d l θ ((batchRound G x.1).eval x.2 tr).2

variable [SampleableType S]

/-- **The round-by-round errors of batched FRI**: `caError G C δ δ` at the seed, where `C` is the
code of degree less than `2 ^ (∑ j, s j) * d`, and FRI's errors `rbrError` at the challenges after
it. -/
noncomputable def batchedRbrError [SampleableType F] :
    ChallengeNode oracleRoles (batchedChain ω s hs d l G).chain.protocol → ℝ≥0∞ :=
  combineDraw (m := fun _ => ℝ≥0∞) oracleRoles (batchProtocol S) _
    (fun _ => caError G
      ((code ω (2 ^ (∑ j, (s j : ℕ)) * (d : ℕ)) : Submodule F (Fin (2 ^ n) → F)) :
        Set (Fin (2 ^ n) → F)) δ δ)
    fun _ => rbrError ω s hs d l θ δ

/-! ### Bounds -/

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

variable [SampleableType F]

/-- **The bounds of the batched FRI tree.** For every input outside `batchedProximityLanguage`, the
bad events `batchedBadEvents` are bounded by `batchedRbrError` under the chain's samplers. The seed
is bounded by `prob_batchBad_le`. After a seed that is not bad, FRI's input lies outside FRI's
language (`combineWords_not_mem_proximityLanguage`), and FRI's tree is bounded by
`badEvents_bounded`. -/
theorem batchedBadEvents_bounded (x : Unit × (batchInput F m).bundle.Data)
    (hx : x ∉ batchedProximityLanguage ω s d δ) :
    (batchedBadEvents ω s hs d l G θ δ x).Bounded ⟨(batchedChain ω s hs d l G).chain.draw⟩
      (batchedRbrError ω s hs d l G θ δ) := by
  obtain ⟨⟨⟩, w⟩ := x
  refine BadEventTree.bounded_cons (batchProtocol S) (Choreo.oracleVerifier (batchRound G))
    (batchDraw S) (Choreo.oracleAccepts (batchRound G)) (fun _ => chain ω s hs d l) _ _ _ _
    ⟨prob_batchBad_le ω s d G δ w hx, fun _ _ => trivial⟩ fun tr hocc => ?_
  obtain ⟨r, ⟨⟩⟩ := tr
  exact badEvents_bounded ω s hs d l θ δ _
    (combineWords_not_mem_proximityLanguage ω s d G δ w r fun h => hocc (.inl h))

/-- **The terminal obligation of the batched FRI tree.** On every transcript that the composed
verifier of batched FRI accepts, a bad event of `batchedBadEvents` occurs: the batching round
outputs the history of the combined word, and FRI's tree occurs on the rest of the transcript
(`badEvents_occurs`). -/
theorem batchedBadEvents_occurs (x : Unit × (batchInput F m).bundle.Data)
    (tr : OracleTranscript (batchedChain ω s hs d l G).chain.protocol)
    (h : (batchedChain ω s hs d l G).verifier.validAcceptance x tr Set.univ) :
    (batchedBadEvents ω s hs d l G θ δ x).Occurs tr :=
  BadEventTree.occurs_cons_of_validAcceptance (batchProtocol S)
    (Choreo.oracleVerifier (batchRound G)) (batchDraw S) (Choreo.oracleAccepts (batchRound G))
    (fun _ => chain ω s hs d l) _ _ Set.univ x
    (fun tr₁ mid hmid tr₂ hrest => .inr <| by
      obtain ⟨-, rfl⟩ := (Choreo.oracleVerifier_verifyWith_eq_some_iff _ _ _ _ _).mp hmid
      rw [(Choreo.oracleVerifier_verifyWith_eq (batchRound G) x.1 x.2 tr₁).2] at hrest
      exact badEvents_occurs ω s hs d l θ _ tr₂ hrest) tr h

/-! ### Errors -/

/-- Every path of batched FRI meets the seed once and then follows a path of FRI: the errors
`batchedRbrError` along a path sum to at most
`caError G C δ δ + (∑ j, foldingError j + ENNReal.ofReal (1 - min θ δ) ^ l)`. -/
theorem iSup_sum_batchedRbrError_le :
    ⨆ path : Path (batchedChain ω s hs d l G).chain.protocol,
        ∑ c ∈ challengeNodesOn oracleRoles (batchedChain ω s hs d l G).chain.protocol path,
          batchedRbrError ω s hs d l G θ δ c ≤
      caError G ((code ω (2 ^ (∑ j, (s j : ℕ)) * (d : ℕ)) : Submodule F (Fin (2 ^ n) → F)) :
          Set (Fin (2 ^ n) → F)) δ δ +
        (∑ j, (foldingError (ω := ω) s d θ j : ℝ≥0∞) +
          ENNReal.ofReal (1 - min θ (δ : ℝ)) ^ l) := by
  have hbatch : ∀ (e : ℝ≥0∞) (path : Path (batchProtocol S)),
      ∑ c ∈ challengeNodesOn oracleRoles (batchProtocol S) path, (fun _ => e) c ≤ e := by
    rintro e ⟨_, ⟨⟩⟩
    rw [sum_challengeNodesOn_receiver (h := rfl), challengeNodesOn_pure, Finset.sum_empty,
      add_zero]
  refine iSup_le fun path => ((sum_challengeNodesOn_combineDraw (batchProtocol S)
    (fun _ => (chain ω s hs d l).chain.protocol) _ _ path).le.trans
      (add_le_add (hbatch _ _) ?_))
  exact (le_iSup (fun path : Path (chain ω s hs d l).chain.protocol =>
    ∑ c ∈ challengeNodesOn oracleRoles (chain ω s hs d l).chain.protocol path,
      rbrError ω s hs d l θ δ c) _).trans (iSup_sum_rbrError_le ω s hs d l θ δ)

/-! ### Soundness -/

/-- **Round-by-round soundness of batched FRI.** For input words that are not jointly `δ`-close to
the initial code, the composed verifier of batched FRI, with the chain's samplers, is
round-by-round sound with error `caError G C δ δ` at the seed and FRI's errors `rbrError` at the
later challenges (`batchedRbrError`). The output language is `Set.univ`. -/
theorem batchedChain_rbrSoundness :
    (batchedChain ω s hs d l G).verifier.rbrSoundness (batchedProximityLanguage ω s d δ) Set.univ
      ⟨(batchedChain ω s hs d l G).chain.draw⟩ (batchedRbrError ω s hs d l G θ δ) :=
  OracleVerifier.rbrSoundness_of_badEvents _ _ _ _ _ (batchedBadEvents ω s hs d l G θ δ)
    (batchedBadEvents_bounded ω s hs d l G θ δ) fun x _ tr h =>
      batchedBadEvents_occurs ω s hs d l G θ δ x tr h

/-- **Soundness of batched FRI.** For input words that are not jointly `δ`-close to the initial
code `C`, the composed verifier of batched FRI, with the chain's samplers, accepts with probability
at most `caError G C δ δ + ∑ j, foldingError j + ENNReal.ofReal (1 - min θ δ) ^ l`. The output
language is `Set.univ`. The theorem holds for every generator `G`, radius `θ` and radius `δ`, with
no hypothesis beyond the schedule fit `hs`. -/
theorem batchedChain_soundness :
    (batchedChain ω s hs d l G).verifier.soundness
      (.ofStateless ⟨(batchedChain ω s hs d l G).chain.draw⟩)
      (batchedProximityLanguage ω s d δ) Set.univ
      (caError G ((code ω (2 ^ (∑ j, (s j : ℕ)) * (d : ℕ)) : Submodule F (Fin (2 ^ n) → F)) :
          Set (Fin (2 ^ n) → F)) δ δ +
        ∑ j, (foldingError (ω := ω) s d θ j : ℝ≥0∞) +
        ENNReal.ofReal (1 - min θ (δ : ℝ)) ^ l) := by
  have hs' := OracleVerifier.soundness_of_badEvents _ _ _ _ _
    (batchedBadEvents ω s hs d l G θ δ) (batchedBadEvents_bounded ω s hs d l G θ δ)
    fun x _ tr h => batchedBadEvents_occurs ω s hs d l G θ δ x tr h
  rw [OracleVerifier.soundness_iff] at hs' ⊢
  intro ProverOut stmt hlang p
  exact (hs' ProverOut stmt hlang p).trans
    ((iSup_sum_batchedRbrError_le ω s hs d l G θ δ).trans_eq (add_assoc _ _ _).symm)

/-! ### Batched FRI as one block -/

section batchedFri

/-- **The bad event of the batching round**, from the input words `x.2`: the seed `r` is bad when
`BatchBad` holds for the input words. -/
def batchBadEvents (x : Unit × (batchInput F m).bundle.Data) :
    BadEventTree oracleRoles (batchProtocol S) :=
  .oracleChallenge (fun r => BatchBad ω s d G δ x.2 r) fun _ => .done

omit [SampleableType F] in
/-- **Round-by-round soundness of the batching round**, from `batchedProximityLanguage` to FRI's
input language `proximityLanguage ω s d δ`, with the uniform sampler and error `caError G C δ δ`,
where `C` is the code of degree less than `2 ^ (∑ j, s j) * d`. The seed is bad with probability
at most `caError G C δ δ` (`prob_batchBad_le`), and a seed that is not bad leaves FRI a far word
(`combineWords_not_mem_proximityLanguage`). -/
theorem batchRound_rbrSoundness :
    (oracleVerifier (batchRound G)).rbrSoundness (batchedProximityLanguage ω s d δ)
      (proximityLanguage ω s d (δ : ℝ)) ⟨uniformDraw (batchProtocol S)⟩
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
`batchedFriProtocol`: `caError G C δ δ` at the seed, where `C` is the code of degree less than
`2 ^ (∑ j, s j) * d`, and FRI's errors `friRbrError` at the challenges after it. -/
noncomputable def batchedFriRbrError :
    ChallengeNode oracleRoles (batchedFriProtocol F S n k l) → ℝ≥0∞ :=
  combineDraw (m := fun _ => ℝ≥0∞) oracleRoles (batchProtocol S) _
    (fun _ => caError G
      ((code ω (2 ^ (∑ j, (s j : ℕ)) * (d : ℕ)) : Submodule F (Fin (2 ^ n) → F)) :
        Set (Fin (2 ^ n) → F)) δ δ)
    fun _ => friRbrError ω s d l θ δ

/-- Every path of batched FRI meets the seed once and then follows a path of FRI: the errors
`batchedFriRbrError` along a path sum to at most
`caError G C δ δ + (∑ j, foldingError j + ENNReal.ofReal (1 - min θ δ) ^ l)`. -/
theorem sum_challengeNodesOn_batchedFriRbrError_le
    (path : Path (batchedFriProtocol F S n k l)) :
    ∑ c ∈ challengeNodesOn oracleRoles (batchedFriProtocol F S n k l) path,
        batchedFriRbrError ω s d l G θ δ c ≤
      caError G ((code ω (2 ^ (∑ j, (s j : ℕ)) * (d : ℕ)) : Submodule F (Fin (2 ^ n) → F)) :
          Set (Fin (2 ^ n) → F)) δ δ +
        (∑ j, (foldingError (ω := ω) s d θ j : ℝ≥0∞) +
          ENNReal.ofReal (1 - min θ (δ : ℝ)) ^ l) := by
  have hbatch : ∀ (e : ℝ≥0∞) (path : Path (batchProtocol S)),
      ∑ c ∈ challengeNodesOn oracleRoles (batchProtocol S) path, (fun _ => e) c ≤ e := by
    rintro e ⟨_, ⟨⟩⟩
    rw [sum_challengeNodesOn_receiver (h := rfl), challengeNodesOn_pure, Finset.sum_empty,
      add_zero]
  exact (sum_challengeNodesOn_combineDraw (batchProtocol S) (fun _ => friProtocol F n k l) _ _
    path).le.trans (add_le_add (hbatch _ _) (sum_challengeNodesOn_friRbrError_le ω s d l θ δ _))

/-- **Round-by-round soundness of batched FRI.** For input words that are not jointly `δ`-close to
the initial code, the verifier of `batchedFri`, with the uniform sampler of its protocol, is
round-by-round sound with error `caError G C δ δ` at the seed and FRI's errors `friRbrError` at the
later challenges (`batchedFriRbrError`). The output language is `Set.univ`. The batching round
(`batchRound_rbrSoundness`) ends in FRI's input language `proximityLanguage`, and
`Choreo.rbrSoundness_bind` composes it with `fri_rbrSoundness`. -/
theorem batchedFri_rbrSoundness :
    (oracleVerifier (batchedFri ω s hs d l G)).rbrSoundness (batchedProximityLanguage ω s d δ)
      Set.univ ⟨uniformDraw (batchedFriProtocol F S n k l)⟩
      (batchedFriRbrError ω s d l G θ δ) := by
  rw [uniformDraw_append]
  exact rbrSoundness_bind _ _ (batchRound_rbrSoundness ω s d G δ)
    (fri_rbrSoundness ω s hs d l θ δ)

/-- **Soundness of batched FRI.** For input words that are not jointly `δ`-close to the initial
code `C`, the verifier of `batchedFri`, with every challenge drawn uniformly, accepts with
probability at most `caError G C δ δ + ∑ j, foldingError j + ENNReal.ofReal (1 - min θ δ) ^ l`.
The output language is `Set.univ`. The theorem holds for every generator `G`, radius `θ` and radius
`δ`, with no hypothesis beyond the schedule fit `hs`. The bound is `batchedFri_rbrSoundness` summed
along a path (`sum_challengeNodesOn_batchedFriRbrError_le`). -/
theorem batchedFri_soundness :
    (oracleVerifier (batchedFri ω s hs d l G)).soundness
      (.ofStateless ⟨uniformDraw (batchedFriProtocol F S n k l)⟩)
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
