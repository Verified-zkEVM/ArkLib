/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import ArkLib.ProofSystem.Fri.Batched.Soundness
public import ArkLib.ProofSystem.Fri.Knowledge

/-!
# Round-by-round knowledge soundness of batched FRI

This module proves that the verifier of `batchedFri ω s hs d l G` is round-by-round knowledge
sound, with the uniform sampler of its protocol and the errors `batchedFriRbrError` of
round-by-round soundness. Write `C` for the initial Reed–Solomon code
`code ω (2 ^ (∑ j, s j) * d)`.

* **The input relation** is `batchedProximityRelation ω s d δ`. Its witness is the honest
  prover's witness, a family `ps : Fin (m + 1) → CPolynomial F`. The relation holds at the input
  words `w` and `ps` when every `ps i` has degree less than `2 ^ (∑ j, s j) * d` and the
  interleaved stack of the words on `ω` has relative distance at most `δ` from the interleaved
  stack of the evaluations of `ps`. This is the convention of `jointProximity`. The language of
  the relation is `batchedProximityLanguage ω s d δ` (`batchedProximityLanguage_eq`).
* **The batching round** is round-by-round knowledge sound from `batchedProximityRelation` to
  FRI's input relation `proximityRelation ω s d δ`, with error `caError G C δ δ` at the seed
  (`batchRound_rbrKnowledgeSoundness`).
* **Batched FRI** is the batching round followed by FRI. `Choreo.rbrKnowledgeSoundnessUsing_bind`
  composes the batching round with `fri_rbrKnowledgeSoundness`, for every output relation, with
  the errors `batchedFriRbrError` (`batchedFri_rbrKnowledgeSoundness`).

## The bad event at the seed

The seed `r` is bad for the input `x` when `x` lies outside `batchedProximityLanguage ω s d δ` and
`BatchBad` holds at `r` (`batchKnowledgeBadEvents`). Inside the language the event is empty.
Outside it, a uniform seed makes `BatchBad` occur with probability at most `caError G C δ δ`
(`prob_batchBad_le`). The bound holds for every input (`prob_batchKnowledgeBad_le`), as knowledge
soundness requires.

## The extractor

At the end of the batching round, the extractor ignores the seed and FRI's witness for the
combined word. If the input words are in the language, it returns some witness of
`batchedProximityRelation` for them, chosen with `Classical.epsilon`. Otherwise no witness exists,
the extractor returns an arbitrary family, and the bad event at the seed covers the round. The
proof splits on the input.

* Inside the language, the chosen witness satisfies the input relation.
* Outside the language, FRI's relation at the combined word makes the seed bad. The relation
  gives a polynomial of degree less than `2 ^ (∑ j, s j) * d` at relative distance less than `δ`
  from the combined word. The combined word therefore has relative distance at most `δ` from `C`,
  and `BatchBad` holds (`batchBad_of_proximityRelation`). The strict radius of FRI's relation
  implies the closed radius of `BatchBad`.

## Main definitions

* `Fri.batchedProximityRelation`: the input relation of batched FRI.
* `Fri.batchKnowledgeBadEvents`: the bad event at the seed, for knowledge.

## Main statements

* `Fri.batchedProximityLanguage_eq`: the language of `batchedProximityRelation` is
  `batchedProximityLanguage`.
* `Fri.batchBad_of_proximityRelation`: a close polynomial for the combined word makes the
  seed bad.
* `Fri.prob_batchKnowledgeBad_le`: the seed bound for knowledge.
* `Fri.batchRound_rbrKnowledgeSoundness`: round-by-round knowledge soundness of the
  batching round.
* `Fri.batchedFri_rbrKnowledgeSoundness`: round-by-round knowledge soundness of
  `batchedFri`.

## Implementation notes

* **A noncomputable decoder.** The extractor is an object of the proof, not of the protocol, and it
  decodes the input words with `Classical.epsilon`. No computable decoder for joint proximity to
  `C` exists in ArkLib for an arbitrary field. Every protocol object (the scripts, the verifier,
  the prover and the sampler) stays computable.
* **No threshold hypothesis.** As for FRI, the theorem holds for every generator `G`, radius `θ`
  and radius `δ`.

## References

* [Ben-Sasson, E., Carmon, D., Ishai, Y., Kopparty, S., and Saraf, S., *Proximity Gaps for
  Reed–Solomon Codes*][BCIKS20]
* [Bünz, B., Chiesa, A., Fenzi, G., Wang, W., *Linear-Time Accumulation Schemes*, ePrint
  2025/753][BCFW25]
-/

@[expose] public section

namespace Fri

open Interactive Interactive.Choreo Interaction Domain CompPoly OracleComp ReedSolomon
  ProximityGap Code
open PFunctor FreeM
open scoped ENNReal NNReal ProbabilityTheory

variable {F : Type} [Field F] [DecidableEq F] {m n k : ℕ} (ω : SmoothCosetFftDomain n F)
  (s : Fin (k + 1) → ℕ+) (hs : ∑ j, (s j : ℕ) ≤ n) (d : ℕ+) (l : ℕ)

/-! ### The input relation -/

/-- **The input relation of batched FRI** is the set of pairs `(x, ps)` where the polynomials
`ps` witness that the input words `x.2` are jointly `δ`-close to the initial code.
Every `ps i` has degree less than
`2 ^ (∑ j, s j) * d`, and the interleaved stack of the words on `ω` has relative distance at most
`δ` from the interleaved stack of the evaluations of `ps` on `ω`, as in `jointProximity`. The
statement, `()`, plays no role. Its language is `batchedProximityLanguage`
(`batchedProximityLanguage_eq`). -/
def batchedProximityRelation (δ : ℝ≥0) :
    Set ((Unit × (batchInput F m).bundle.Data) × (Fin (m + 1) → CPolynomial F)) :=
  {q | (∀ i, (q.2 i).natDegree < 2 ^ (∑ j, (s j : ℕ)) * (d : ℕ)) ∧
    δᵣ(⋈|batchStack ω q.1.2, ⋈|batchStack ω fun i y => (q.2 i).eval y) ≤ δ}

@[simp]
theorem mem_batchedProximityRelation_iff (δ : ℝ≥0) (x : Unit × (batchInput F m).bundle.Data)
    (ps : Fin (m + 1) → CPolynomial F) :
    (x, ps) ∈ batchedProximityRelation ω s d δ ↔
      (∀ i, (ps i).natDegree < 2 ^ (∑ j, (s j : ℕ)) * (d : ℕ)) ∧
        δᵣ(⋈|batchStack ω x.2, ⋈|batchStack ω fun i y => (ps i).eval y) ≤ δ :=
  Iff.rfl

omit [DecidableEq F] in
/-- The evaluations on `ω` of a polynomial of degree less than `2 ^ (∑ j, s j) * d` form a
codeword of the initial code. -/
theorem eval_mem_initialCode (p : CPolynomial F)
    (hp : p.natDegree < 2 ^ (∑ j, (s j : ℕ)) * (d : ℕ)) :
    (fun z => p.eval (ω z)) ∈ code ω (2 ^ (∑ j, (s j : ℕ)) * (d : ℕ)) := by
  classical
  exact mem_code_of_polynomial_of_natDegree_lt_of_eval p.toPoly
    (by rwa [← CPolynomial.natDegree_toPoly]) fun z => CPolynomial.eval_toPoly _ _

omit [DecidableEq F] in
/-- Every codeword of the initial code is the evaluation on `ω` of a polynomial of degree less
than `2 ^ (∑ j, s j) * d`. -/
theorem exists_eval_eq_of_mem_initialCode {u : Fin (2 ^ n) → F}
    (hu : u ∈ code ω (2 ^ (∑ j, (s j : ℕ)) * (d : ℕ))) :
    ∃ p : CPolynomial F, p.natDegree < 2 ^ (∑ j, (s j : ℕ)) * (d : ℕ) ∧
      (fun z => p.eval (ω z)) = u := by
  classical
  obtain ⟨P, hP, hPu⟩ := mem_code_iff_eval_of_ne_zero.1 hu
  have hP' : (CPolynomial.ringEquiv.symm P).toPoly = P := by
    rw [← CPolynomial.ringEquiv_apply, RingEquiv.apply_symm_apply]
  refine ⟨CPolynomial.ringEquiv.symm P, by rwa [CPolynomial.natDegree_toPoly, hP'], ?_⟩
  funext z
  rw [CPolynomial.eval_toPoly, hP']
  exact hPu z

/-- **The language of the input relation** is `batchedProximityLanguage`: the input words are
jointly `δ`-close to the initial code exactly when some family of polynomials witnesses it. -/
theorem batchedProximityLanguage_eq (δ : ℝ≥0) :
    batchedProximityLanguage (m := m) ω s d δ =
      (batchedProximityRelation ω s d δ).language := by
  ext x
  rw [Set.mem_language_iff]
  change δᵣ(⋈|batchStack ω x.2, interleavedCodeSet _) ≤ δ ↔ _
  constructor
  · intro h
    obtain ⟨v, hv, hdist⟩ := (relCloseToCode_iff_relCloseToCodeword_of_minDist _ δ).1 h
    choose ps hdeg heval using fun i => exists_eval_eq_of_mem_initialCode ω s d (hv i)
    refine ⟨ps, hdeg, ?_⟩
    have hv' : (⋈|batchStack ω fun i y => (ps i).eval y) = v := by
      ext z i
      exact congrFun (heval i) z
    rwa [hv']
  · rintro ⟨ps, hdeg, hdist⟩
    exact (relCloseToCode_iff_relCloseToCodeword_of_minDist _ δ).2
      ⟨_, fun i => eval_mem_initialCode ω s d (ps i) (hdeg i), hdist⟩

/-! ### The bad event at the seed -/

variable {S : Type} (G : CoreDefinitions.Generator S (Fin (m + 1)) F) (θ : ℝ) (δ : ℝ≥0)

/-- **A close polynomial for the combined word makes the seed bad.** If FRI's input relation
`proximityRelation ω s d δ` holds for the history of the combined word with the seed `x` at some
polynomial, the seed is bad (`BatchBad`). The polynomial's evaluation is a codeword at relative
distance less than `δ` from the combined word, and `BatchBad` asks for distance at most `δ`. -/
theorem batchBad_of_proximityRelation (w : Fin (m + 1) → F → F) (x : S) (p : CPolynomial F)
    (h : ((Fin.elim0, (combineWords (G x)).f w), p) ∈ proximityRelation ω s d (δ : ℝ)) :
    BatchBad ω s d G δ w x := by
  obtain ⟨hdeg, hlt⟩ := h
  refine (relCloseToCode_iff_relCloseToCodeword_of_minDist _ δ).2
    ⟨_, eval_mem_initialCode ω s d p hdeg, ?_⟩
  rw [sum_smul_batchStack]
  exact_mod_cast hlt.le

/-- **The bad event of the batching round, for knowledge**, from the input `x`: the seed `r` is
bad when `x` lies outside `batchedProximityLanguage ω s d δ` and `BatchBad` holds at `r`. -/
def batchKnowledgeBadEvents (x : Unit × (batchInput F m).bundle.Data) :
    BadEventTree oracleRoles (batchProtocolSpec S) :=
  .oracleChallenge
    (fun r => x ∉ batchedProximityLanguage ω s d δ ∧ BatchBad ω s d G δ x.2 r) fun _ => .done

variable [SampleableType S]

/-- **The seed bound for knowledge.** For every input `x`, a uniform seed is bad for knowledge with
probability at most `caError G C δ δ`, where `C` is the initial code. Inside the language the
event is empty. Outside it, the bound is `prob_batchBad_le`. -/
theorem prob_batchKnowledgeBad_le (x : Unit × (batchInput F m).bundle.Data) :
    Pr{let r ← $ᵗ S}[x ∉ batchedProximityLanguage ω s d δ ∧ BatchBad ω s d G δ x.2 r] ≤
      caError G ((code ω (2 ^ (∑ j, (s j : ℕ)) * (d : ℕ)) : Submodule F (Fin (2 ^ n) → F)) :
        Set (Fin (2 ^ n) → F)) δ δ := by
  by_cases hx : x ∈ batchedProximityLanguage ω s d δ
  · rw [prEvent_congr _ _ (fun _ => False) fun r => by simp only [hx, not_true_eq_false,
      false_and], prEvent_const_of_not _ not_false]
    exact zero_le
  · rw [prEvent_congr _ _ (fun r => BatchBad ω s d G δ x.2 r) fun r => by
      simp only [hx, not_false_eq_true, true_and]]
    exact prob_batchBad_le ω s d G δ x.2 hx

/-! ### The batching round and batched FRI -/

/-- **Round-by-round knowledge soundness of the batching round**, from `batchedProximityRelation`
to FRI's input relation `proximityRelation ω s d δ`, with the uniform sampler and error
`caError G C δ δ`. Here `C` is the code of degree less than `2 ^ (∑ j, s j) * d`. The extractor
returns a witness of the input relation, chosen with `Classical.epsilon`, whatever the seed and
FRI's witness. Inside the language the choice is correct. Outside it, FRI's relation at the
combined word makes the seed bad (`batchBad_of_proximityRelation`), with probability at most
`caError G C δ δ` (`prob_batchKnowledgeBad_le`). -/
theorem batchRound_rbrKnowledgeSoundness :
    (oracleVerifier (batchRound G)).rbrKnowledgeSoundness
      (batchedProximityRelation ω s d δ) (proximityRelation ω s d (δ : ℝ))
      (fun _ => caError G ((code ω (2 ^ (∑ j, (s j : ℕ)) * (d : ℕ)) :
        Submodule F (Fin (2 ^ n) → F)) : Set (Fin (2 ^ n) → F)) δ δ) := by
  refine oracleVerifier_rbrKnowledgeSoundnessUsing_of_badEvents _ _ _ _ _
    (batchKnowledgeBadEvents ω s d G δ)
    (fun x _ _ => Classical.epsilon fun ps => (x, ps) ∈ batchedProximityRelation ω s d δ)
    (fun x => ⟨prob_batchKnowledgeBad_le ω s d G δ x, fun _ _ => trivial⟩)
    fun x tr p _ hout => ?_
  by_cases hx : x ∈ batchedProximityLanguage ω s d δ
  · rw [batchedProximityLanguage_eq, Set.mem_language_iff] at hx
    exact .inl (Classical.epsilon_spec hx)
  obtain ⟨⟨⟩, w⟩ := x
  obtain ⟨r, ⟨⟩⟩ := tr
  exact .inr (.inl ⟨hx, batchBad_of_proximityRelation ω s d G δ w r p hout⟩)

variable [SampleableType F]

/-- **Round-by-round knowledge soundness of batched FRI.** The verifier of `batchedFri`, with the
uniform sampler of its protocol, is round-by-round knowledge sound from `batchedProximityRelation`
to any output relation `relOut`. Its errors are `batchedFriRbrError`, those of
`batchedFri_rbrSoundness`: `caError G C δ δ` at the seed and FRI's errors `friRbrError` at the
later challenges. No hypothesis on `G`, `θ` or `δ` is needed.

The extractor is FRI's extractor (`fri_rbrKnowledgeSoundness`) on the FRI part of the transcript.
At the batching round it ignores the polynomial that FRI's extractor returns for the combined word
and decodes the input words (`batchRound_rbrKnowledgeSoundness`).
`Choreo.rbrKnowledgeSoundnessUsing_bind` composes the two rounds. -/
theorem batchedFri_rbrKnowledgeSoundness {WitOut : Type}
    (relOut : Set (OracleVerifier.Output (FinalStatement F k) (historySlot F k).bundle ×
      WitOut)) :
    (oracleVerifier (batchedFri ω s hs d l G)).rbrKnowledgeSoundness
      (batchedProximityRelation ω s d δ) relOut
      (batchedFriRbrError ω s d l G θ δ) := by
  rw [Choreo.rbrKnowledgeSoundness_iff_uniformDraw, uniformDraw_append]
  exact rbrKnowledgeSoundnessUsing_bind _ _ (batchRound_rbrKnowledgeSoundness ω s d G δ)
    (fri_rbrKnowledgeSoundness ω s hs d l θ δ relOut)

end Fri
