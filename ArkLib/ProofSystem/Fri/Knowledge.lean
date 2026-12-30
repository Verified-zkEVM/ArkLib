/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks, Quang Dao
-/
module

public import ArkLib.Interactive.Choreo.Knowledge
public import ArkLib.Interactive.Choreo.KnowledgeBadEvents
public import ArkLib.ProofSystem.Fri.Extraction

/-!
# Round-by-round knowledge soundness of FRI

This module proves that the verifier of `fri` is round-by-round knowledge sound, with the uniform
sampler of its protocol and the errors `friRbrError` of round-by-round soundness. The input
relation `proximityRelation ω s d δ` holds at a polynomial `p` when `p` has degree less than
`2 ^ (∑ j, s j) * d` and its evaluation on `ω` is `δ`-close to the input word. Its language is
`proximityLanguage ω s d δ` (`proximityLanguage_eq`).

Each round is proved knowledge sound on its own from one bad event at its challenge, with
`Choreo.oracleVerifier_rbrKnowledgeSoundnessUsing_of_badEvents`. The extractor carries the witness
back unchanged through every move except the end of the query round, where it runs the computable
extractor `extractPolynomial` on the committed words (`Extraction.lean`). The proof composes the
rounds as `fri_rbrSoundness` does.

The relations between the rounds are the soundness languages with "the input word is `δ`-close to
the code" replaced by "`p` is a close witness":

* `boundaryRelation i`: `p` is a close witness, or some fold before boundary `i` was bad;
* `finalRelation`: `p` is a close witness, or some fold was bad, or the final polynomial has
  degree at least `d`.

## Main definitions

* `Fri.ProximityWitness`, `Fri.proximityRelation`: the input relation.
* `Fri.boundaryRelation`, `Fri.boundaryRelationNat`, `Fri.finalRelation`: the
  relations between the rounds.
* `Fri.queryKnowledgeBadEvents`: the bad event of the query round. Every fold check passes
  at every query, and `finalRelation` fails at the extracted polynomial.

## Main statements

* `Fri.proximityLanguage_eq`: the language of `proximityRelation` is `proximityLanguage`.
* `Fri.prob_queryKnowledgeBad_le`: the query bound for knowledge soundness.
* `Fri.foldRound_knowledgeTerminal`, `Fri.finalFold_knowledgeTerminal`,
  `Fri.queryRound_knowledgeTerminal`: the terminal condition of each round's bad-event
  state function.
* `Fri.foldRound_rbrKnowledgeSoundness`, `Fri.finalFold_rbrKnowledgeSoundness`,
  `Fri.queryRound_rbrKnowledgeSoundness`: round-by-round knowledge soundness of each round.
* `Fri.fri_rbrKnowledgeSoundness`: round-by-round knowledge soundness of `fri`.

## Implementation notes

* **The query event.** The soundness event `QueryChecksPass` is bounded only for a far input word
  (`prob_queryChecksPass_le`). Knowledge soundness bounds the bad event for every input, and its
  query event includes the failure of `finalRelation` at the extracted polynomial. That failure
  does not depend on the queries. When it holds, `extractPolynomial_spec` shows that few positions
  pass (`card_acceptingSet_div_le`), and the bound has the soundness value.
* **No threshold hypothesis.** The theorem holds for every `θ` and `δ`. The legacy straight-line
  theorem assumes `min θ δ ≤ 1 - 2 ^ (∑ j, s j) * d / 2 ^ n`, because its extractor can fail.
  `extractPolynomial` cannot.
* **Output relation.** The extractor ignores the output witness, and the theorem holds for every
  output relation `relOut`.
* **The paper definition.** The theorem is an instance of ArkLib's unmeasured variant of BCFW25,
  Definitions 4.1 and 4.2 (`ArkLib/Interactive/Security/RoundByRound/KnowledgeSoundness.lean`,
  "Differences from the papers"). For FRI the differences are: the endpoint conditions are one-way
  through the typed root and leaf maps, and the query round's leaf state can be true on a rejected
  transcript; each `δ` gets its own state function, and the input relation uses strict distance;
  the maps carry no time bound. The query round's leaf algorithm `extractPolynomial` has an
  operation bound as a measured program (`profileArithmetic_extractProgram_le` in
  `ExtractionCost.lean`), but the state functions of this module do not carry it.
  `MeasuredKnowledge.lean` names a state function for `fri` with a guarded leaf and gives it
  stage programs within an explicit operation budget. D17, section 8.4 gives the mapping.

## References

* [Garreta, A., Mohnblatt, N., Wagner, B., *A Simplified Round-by-round Soundness Proof
  of FRI*][GMW25]
* [Bünz, B., Chiesa, A., Fenzi, G., Wang, W., *Linear-Time Accumulation Schemes*, ePrint
  2025/753][BCFW25]
-/

@[expose] public section

namespace Fri

open Interactive Interactive.Choreo Interaction Domain CompPoly OracleComp ReedSolomon
open PFunctor FreeM
open scoped ENNReal NNReal ProbabilityTheory

variable {F : Type} [Field F] [DecidableEq F]
variable {n k : ℕ} (ω : SmoothCosetFftDomain n F) (s : Fin (k + 1) → ℕ+)
  (hs : ∑ j, (s j : ℕ) ≤ n) (d : ℕ+) (l : ℕ) (θ δ : ℝ)

/-! ### The relations -/

/-- **A close polynomial for a word.** The polynomial `p` has degree less than
`2 ^ (∑ j, s j) * d`, and its evaluation on `ω` has relative distance less than `δ` from the
word `f` on `ω`. -/
def ProximityWitness (f : F → F) (p : CPolynomial F) : Prop :=
  p.natDegree < 2 ^ (∑ j, (s j : ℕ)) * (d : ℕ) ∧
    (Code.relHammingDist (fun z => f (ω z)) (fun z => p.eval (ω z)) : ℝ) < δ

/-- **The input relation of FRI** is the set of pairs `(x, p)` where `p` is a close polynomial
(`ProximityWitness`) for the input word `x.2 0`. The empty list of challenges plays no role.
Its language is `proximityLanguage` (`proximityLanguage_eq`). -/
def proximityRelation : Set (((Fin 0 → F) × (historySlot F 0).bundle.Data) × CPolynomial F) :=
  {q | ProximityWitness ω s d δ (q.1.2 0) q.2}

@[simp]
theorem mem_proximityRelation_iff (x : (Fin 0 → F) × (historySlot F 0).bundle.Data)
    (p : CPolynomial F) :
    (x, p) ∈ proximityRelation ω s d δ ↔ ProximityWitness ω s d δ (x.2 0) p :=
  Iff.rfl

/-- **The language of the input relation** is `proximityLanguage`: a word is `δ`-close to the
initial code exactly when it has a close polynomial. -/
theorem proximityLanguage_eq :
    proximityLanguage ω s d δ = (proximityRelation ω s d δ).language := by
  ext x
  rw [Set.mem_language_iff]
  constructor
  · rintro ⟨u, hu, hlt⟩
    obtain ⟨P, hP, hPu⟩ := mem_code_iff_eval_of_ne_zero.1 hu
    have hP' : (CPolynomial.ringEquiv.symm P).toPoly = P := by
      rw [← CPolynomial.ringEquiv_apply, RingEquiv.apply_symm_apply]
    refine ⟨CPolynomial.ringEquiv.symm P, by rwa [CPolynomial.natDegree_toPoly, hP'], ?_⟩
    have hword : (fun z => (CPolynomial.ringEquiv.symm P).eval (ω z)) = u := by
      funext z
      rw [CPolynomial.eval_toPoly, hP']
      exact hPu z
    rwa [hword]
  · rintro ⟨p, hp, hlt⟩
    refine ⟨fun z => p.eval (ω z), ?_, hlt⟩
    exact mem_code_of_polynomial_of_natDegree_lt_of_eval p.toPoly
      (by rwa [← CPolynomial.natDegree_toPoly]) fun z => CPolynomial.eval_toPoly _ _

/-- **The relation at boundary `i`** is the set of pairs `(x, p)` where `p` is a close polynomial
for the input word `x.2 0` or some fold `j < i` was bad for its word `x.2 j` and challenge `x.1 j`.
Here `x.1` lists the challenges and `x.2` is the history of `i + 1` words. The language is
`boundaryLanguage i`. At `i = 0` the relation is `proximityRelation` (`boundaryRelation_zero`). -/
def boundaryRelation (i : Fin (k + 1)) :
    Set (((Fin i → F) × (Fin (i + 1) → F → F)) × CPolynomial F) :=
  {q | ProximityWitness ω s d δ (q.1.2 0) q.2 ∨
    ∃ j : Fin i, FoldBad ω s d θ (Fin.castLE i.isLt.le j) (q.1.2 j.castSucc) (q.1.1 j)}

@[simp]
theorem mem_boundaryRelation_iff (i : Fin (k + 1)) (x : (Fin i → F) × (Fin (i + 1) → F → F))
    (p : CPolynomial F) :
    (x, p) ∈ boundaryRelation ω s d θ δ i ↔ ProximityWitness ω s d δ (x.2 0) p ∨
      ∃ j : Fin i, FoldBad ω s d θ (Fin.castLE i.isLt.le j) (x.2 j.castSucc) (x.1 j) :=
  Iff.rfl

/-- At boundary `0` no fold has happened, and the relation is `proximityRelation`. -/
theorem boundaryRelation_zero :
    boundaryRelation ω s d θ δ 0 = proximityRelation ω s d δ := by
  apply Set.ext
  rintro ⟨x, p⟩
  rw [mem_boundaryRelation_iff]
  exact or_iff_left fun ⟨j, _⟩ => absurd j.isLt (by simp)

/-- **The boundary relation, indexed by `ℕ`**, is the set of pairs in `boundaryRelation ω s d θ δ i`
for `i ≤ k` and the universal set thereafter. The theorem `Choreo.rbrKnowledgeSoundness_repeatUp`
indexes the relations of a loop by `ℕ`. Only the boundaries `0, …, k` occur in FRI
(`boundaryRelationNat_of_lt`). -/
def boundaryRelationNat (i : ℕ) :
    Set (((Fin i → F) × (Fin (i + 1) → F → F)) × CPolynomial F) :=
  if h : i < k + 1 then boundaryRelation ω s d θ δ ⟨i, h⟩ else Set.univ

@[simp]
theorem mem_boundaryRelationNat_iff (i : ℕ) (x : (Fin i → F) × (Fin (i + 1) → F → F))
    (p : CPolynomial F) :
    (x, p) ∈ boundaryRelationNat ω s d θ δ i ↔
      if h : i < k + 1 then (x, p) ∈ boundaryRelation ω s d θ δ ⟨i, h⟩ else True := by
  unfold boundaryRelationNat
  split_ifs <;> rfl

/-- At a boundary `i ≤ k`, the `ℕ`-indexed relation is `boundaryRelation ω s d θ δ i`. -/
theorem boundaryRelationNat_of_lt (i : ℕ) (h : i < k + 1) :
    boundaryRelationNat ω s d θ δ i = boundaryRelation ω s d θ δ ⟨i, h⟩ :=
  dite_eq_left h

/-- **The relation after the final fold** is the set of pairs `(x, p)` where `p` is close to the
input word, some fold `j ≤ k` was bad, or the final polynomial has degree at least `d`.
Here `x.1.1` lists the challenges, `x.1.2` is the final polynomial and `x.2` is the history of
`k + 1` words. The language is `finalLanguage`. -/
def finalRelation : Set ((FinalStatement F k × (Fin (k + 1) → F → F)) × CPolynomial F) :=
  {q | ProximityWitness ω s d δ (q.1.2 0) q.2 ∨
    (∃ j, FoldBad ω s d θ j (q.1.2 j) (q.1.1.1 j)) ∨ ¬ q.1.1.2.natDegree < (d : ℕ)}

@[simp]
theorem mem_finalRelation_iff (x : FinalStatement F k × (Fin (k + 1) → F → F))
    (p : CPolynomial F) :
    (x, p) ∈ finalRelation ω s d θ δ ↔ ProximityWitness ω s d δ (x.2 0) p ∨
      (∃ j, FoldBad ω s d θ j (x.2 j) (x.1.1 j)) ∨ ¬ x.1.2.natDegree < (d : ℕ) :=
  Iff.rfl

/-! ### The query bound -/

/-- **The density of the accepting positions, for knowledge.** Suppose no fold is bad, the final
polynomial has degree less than `d`, and the extracted polynomial is not a close polynomial for
the input word. Then the fold checks hold at every level at a fraction at most `1 - min θ δ` of
the positions. Otherwise `extractPolynomial_spec` makes the extracted polynomial agree with the
input word on more than a `1 - min θ δ` fraction of the domain, and it would be close. -/
theorem card_acceptingSet_div_le (w : Fin (k + 1) → F → F) (α : Fin (k + 1) → F)
    (q : CPolynomial F) (hsafe : ∀ j, ¬ FoldBad ω s d θ j (w j) (α j))
    (hq : q.natDegree < (d : ℕ))
    (hfar : ¬ ProximityWitness ω s d δ (w 0) (extractPolynomial ω s hs d w α q)) :
    ((acceptingSet ω s hs w α q).card : ℝ) / 2 ^ n ≤ 1 - min θ δ := by
  by_contra hlt
  rw [not_le] at hlt
  have hpos : (0 : ℝ) < 2 ^ n := by positivity
  have hlarge : (2 ^ n : ℝ) * (1 - θ) ≤ (acceptingSet ω s hs w α q).card := by
    rw [lt_div_iff₀ hpos] at hlt
    nlinarith [min_le_left θ δ]
  obtain ⟨hdeg, hagree⟩ := extractPolynomial_spec ω s hs d θ w α q hsafe hq hlarge
  refine hfar ⟨hdeg, ?_⟩
  have hle : (acceptingSet ω s hs w α q).card ≤
      Code.agree (fun z => (extractPolynomial ω s hs d w α q).eval (ω z)) fun z => w 0 (ω z) :=
    Finset.card_le_card fun z hz => by
      simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using hagree z hz
  have hdist := Code.relHammingDist_le_one_sub_div_of_le_agree hle
  rw [Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat] at hdist
  linarith [min_le_right θ δ]

/-- **The bad event of the query round, for knowledge**, from the statement `((α, q), w)`. The
query vector `zs` is bad when every fold check passes at every query and `finalRelation` fails at
the extracted polynomial `extractPolynomial ω s hs d w α q`. -/
def queryKnowledgeBadEvents (x : FinalStatement F k × (Fin (k + 1) → F → F)) :
    BadEventTree oracleRoles (queryProtocolSpec n l) :=
  .oracleChallenge (fun zs => (∀ m i, foldConsistent ω s hs x.2 x.1.1 x.1.2 (zs m) i = true) ∧
    (x, extractPolynomial ω s hs d x.2 x.1.1 x.1.2) ∉ finalRelation ω s d θ δ) fun _ => .done

variable [SampleableType F]

omit [SampleableType F] in
/-- **The query bound for knowledge.** For every statement, `l` independent uniform positions
make the query bad event happen with probability at most `ENNReal.ofReal (1 - min θ δ) ^ l`.
If `finalRelation` holds at the extracted polynomial, the event is empty. Otherwise
`card_acceptingSet_div_le` bounds the fraction of positions that pass. -/
theorem prob_queryKnowledgeBad_le (x : FinalStatement F k × (Fin (k + 1) → F → F)) :
    Pr{let zs ← $ᵗ (Fin l → Fin (2 ^ n))}[(∀ m i, foldConsistent ω s hs x.2 x.1.1 x.1.2 (zs m) i =
      true) ∧ (x, extractPolynomial ω s hs d x.2 x.1.1 x.1.2) ∉ finalRelation ω s d θ δ] ≤
      ENNReal.ofReal (1 - min θ δ) ^ l := by
  classical
  by_cases hrel : (x, extractPolynomial ω s hs d x.2 x.1.1 x.1.2) ∈ finalRelation ω s d θ δ
  · rw [prEvent_congr _ _ (fun _ => False) fun zs => by simp only [hrel, not_true_eq_false,
      and_false], prEvent_const_of_not _ not_false]
    exact zero_le
  · have hparts := hrel
    simp only [mem_finalRelation_iff, not_or] at hparts
    obtain ⟨hfar, hsafe, hq⟩ := hparts
    let S := acceptingSet ω s hs x.2 x.1.1 x.1.2
    rw [prEvent_congr _ _ (fun zs => ∀ m, zs m ∈ S) fun zs => by
      simp only [S, acceptingSet, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h => h.1, fun h => ⟨h, hrel⟩⟩]
    rw [Probability.prob_uniform_pi_mem_finset_eq]
    refine pow_le_pow_left ?_ l
    have h := ENNReal.ofReal_le_ofReal
      (card_acceptingSet_div_le ω s hs d θ δ x.2 x.1.1 x.1.2 (not_exists.mp hsafe)
        (not_not.mp hq) hfar)
    simpa [ENNReal.ofReal_div_of_pos, show (0 : ℝ) < 2 ^ n by positivity] using h

/-! ### The rounds -/

omit [SampleableType F] in
/-- **The terminal condition of fold round `i`.** If the output of the round satisfies
`boundaryRelation (i + 1)` at a polynomial `p`, then `p` satisfies `boundaryRelation i` at the
input, or the round's challenge is bad (`foldBadEvents`). A close polynomial after the round is
close before it, since the input word is unchanged, and a bad fold after the round is a bad fold
before it or the round's own bad challenge. -/
theorem foldRound_knowledgeTerminal (i : Fin k) (x : (Fin i → F) × (Fin (i + 1) → F → F))
    (tr : OracleTranscript (foldProtocolSpec F)) (p : CPolynomial F)
    (hout : (((foldRound s i x.1).eval x.2 tr).2, p) ∈ boundaryRelation ω s d θ δ i.succ) :
    (x, p) ∈ boundaryRelation ω s d θ δ i.castSucc ∨ (foldBadEvents ω s d θ i x).Occurs tr := by
  obtain ⟨α, w⟩ := x
  obtain ⟨β, g, ⟨⟩⟩ := tr
  change ProximityWitness ω s d δ (Fin.snoc (α := fun _ => F → F) w g 0) p ∨
    ∃ j : Fin (i + 1), FoldBad ω s d θ (Fin.castLE i.succ.isLt.le j)
      (Fin.snoc (α := fun _ => F → F) w g j.castSucc) (Fin.snoc (α := fun _ => F) α β j) at hout
  rcases hout with hclose | ⟨j, hj⟩
  · rw [show (0 : Fin (↑i + 1 + 1)) = Fin.castSucc 0 from rfl, Fin.snoc_castSucc] at hclose
    exact .inl (.inl hclose)
  · induction j using Fin.lastCases with
    | last =>
      rw [Fin.snoc_castSucc, Fin.snoc_last] at hj
      exact .inr (.inl hj)
    | cast j =>
      rw [Fin.snoc_castSucc, Fin.snoc_castSucc] at hj
      exact .inl (.inr ⟨j, hj⟩)

/-- **Round-by-round knowledge soundness of fold round `i`**, from `boundaryRelation i` to
`boundaryRelation (i + 1)`, with the uniform sampler and error `foldingError i`. The extractor
keeps the polynomial, and `foldRound_knowledgeTerminal` gives the terminal condition. -/
theorem foldRound_rbrKnowledgeSoundness (i : Fin k) :
    (oracleVerifier (foldRound s i)).rbrKnowledgeSoundness
      (boundaryRelation ω s d θ δ i.castSucc)
      (boundaryRelation ω s d θ δ i.succ)
      (fun _ => foldingError (ω := ω) s d θ i.castSucc) :=
  oracleVerifier_rbrKnowledgeSoundnessUsing_of_badEvents _ _ _ _ _ (foldBadEvents ω s d θ i)
    (fun _ _ p => p) (fun _ => ⟨prob_foldBad_le ω s d θ i.castSucc _, fun _ _ _ => trivial⟩)
    fun x tr p _ hout => foldRound_knowledgeTerminal ω s d θ δ i x tr p hout

omit [SampleableType F] in
/-- **The terminal condition of the final fold.** If the degree check passes and the output
satisfies `finalRelation` at a polynomial `p`, then `p` satisfies `boundaryRelation k` at the input,
or the round's challenge is bad (`finalBadEvents`). -/
theorem finalFold_knowledgeTerminal (x : (Fin k → F) × (Fin (k + 1) → F → F))
    (tr : OracleTranscript (finalProtocolSpec F)) (p : CPolynomial F)
    (hchecks : ∀ chk ∈ ((finalFold s d x.1).eval x.2 tr).1, chk.holds = true)
    (hout : (((finalFold s d x.1).eval x.2 tr).2, p) ∈ finalRelation ω s d θ δ) :
    (x, p) ∈ boundaryRelation ω s d θ δ (Fin.last k) ∨ (finalBadEvents ω s d θ x).Occurs tr := by
  obtain ⟨α, w⟩ := x
  obtain ⟨β, q, ⟨⟩⟩ := tr
  rw [eval_finalFold] at hchecks hout
  rcases hout with hclose | ⟨j, hj⟩ | hdeg
  · exact .inl (.inl hclose)
  · induction j using Fin.lastCases with
    | last =>
      dsimp only at hj
      rw [Fin.snoc_last] at hj
      exact .inr (.inl hj)
    | cast j =>
      dsimp only at hj
      rw [Fin.snoc_castSucc] at hj
      exact .inl (.inr ⟨j, hj⟩)
  · exact absurd (by simpa using hchecks _ List.mem_cons_self) hdeg

/-- **Round-by-round knowledge soundness of the final fold**, from `boundaryRelation k` to
`finalRelation`, with the uniform sampler and error `foldingError k`. The extractor keeps the
polynomial, and `finalFold_knowledgeTerminal` gives the terminal condition. -/
theorem finalFold_rbrKnowledgeSoundness :
    (oracleVerifier (finalFold s d)).rbrKnowledgeSoundness
      (boundaryRelation ω s d θ δ (Fin.last k)) (finalRelation ω s d θ δ)
      (fun _ => foldingError (ω := ω) s d θ (Fin.last k)) :=
  oracleVerifier_rbrKnowledgeSoundnessUsing_of_badEvents _ _ _ _ _ (finalBadEvents ω s d θ)
    (fun _ _ p => p)
    (fun _ => ⟨prob_foldBad_le ω s d θ (Fin.last k) _, fun _ _ _ => trivial⟩)
    fun x tr p hchecks hout => finalFold_knowledgeTerminal ω s d θ δ x tr p hchecks hout

omit [SampleableType F] in
/-- **The terminal condition of the query round.** If every fold check passes, then
`finalRelation` holds at the extracted polynomial `extractPolynomial`, or the query vector is bad
(`queryKnowledgeBadEvents`). -/
theorem queryRound_knowledgeTerminal (x : FinalStatement F k × (Fin (k + 1) → F → F))
    (tr : OracleTranscript (queryProtocolSpec n l))
    (hchecks : ∀ chk ∈ ((queryRound ω s hs l x.1).eval x.2 tr).1, chk.holds = true) :
    (x, extractPolynomial ω s hs d x.2 x.1.1 x.1.2) ∈ finalRelation ω s d θ δ ∨
      (queryKnowledgeBadEvents ω s hs d l θ δ x).Occurs tr := by
  by_cases hrel : (x, extractPolynomial ω s hs d x.2 x.1.1 x.1.2) ∈ finalRelation ω s d θ δ
  · exact .inl hrel
  obtain ⟨⟨α, q⟩, w⟩ := x
  obtain ⟨zs, ⟨⟩⟩ := tr
  rw [eval_queryRound] at hchecks
  refine .inr (.inl ⟨fun m i => ?_, hrel⟩)
  simpa using hchecks _ (List.mem_flatMap.mpr ⟨m, List.mem_finRange m,
    List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩⟩)

omit [SampleableType F] in
/-- **Round-by-round knowledge soundness of the query round**, from `finalRelation` to any output
relation `relOut`, with the uniform sampler and error `ENNReal.ofReal (1 - min θ δ) ^ l`. This is
the step at which the extractor does real work: at the end of the transcript it returns
`extractPolynomial` of the statement, whatever the output witness. If every fold check passes and
`finalRelation` fails at the extracted polynomial, the query vector is bad
(`queryKnowledgeBadEvents`, bounded by `prob_queryKnowledgeBad_le`). -/
theorem queryRound_rbrKnowledgeSoundness {WitOut : Type}
    (relOut : Set (OracleVerifier.Output (FinalStatement F k) (historySlot F k).bundle ×
      WitOut)) :
    (oracleVerifier (queryRound ω s hs l)).rbrKnowledgeSoundness
      (finalRelation ω s d θ δ) relOut
      (fun _ => ENNReal.ofReal (1 - min θ δ) ^ l) :=
  oracleVerifier_rbrKnowledgeSoundnessUsing_of_badEvents _ _ _ _ _
    (queryKnowledgeBadEvents ω s hs d l θ δ)
    (fun x _ _ => extractPolynomial ω s hs d x.2 x.1.1 x.1.2)
    (fun x => ⟨prob_queryKnowledgeBad_le ω s hs d l θ δ x, fun _ _ => trivial⟩)
    fun x tr _ hchecks _ => queryRound_knowledgeTerminal ω s hs d l θ δ x tr hchecks

/-! ### The whole protocol -/

/-- **Round-by-round knowledge soundness of FRI.** The verifier of `fri`, with the uniform sampler
of its protocol, is round-by-round knowledge sound from `proximityRelation` to any output relation
`relOut`. Its errors are `friRbrError`, those of `fri_rbrSoundness`: `foldingError j` at the
challenge of fold `j` and `ENNReal.ofReal (1 - min θ δ) ^ l` at the query vector. No hypothesis
on `θ` or `δ` is needed.

The extractor returns `extractPolynomial` of the final statement at the end of the transcript,
and carries that polynomial back unchanged to the root. The rounds are knowledge sound one by
one, through the relations `boundaryRelation i`, then `finalRelation`, then `relOut`:
`foldRound_rbrKnowledgeSoundness`, `finalFold_rbrKnowledgeSoundness` and
`queryRound_rbrKnowledgeSoundness`. `Choreo.rbrKnowledgeSoundnessUsing_bind` composes the final fold
and the query round, and `Choreo.rbrKnowledgeSoundness_repeatUp` puts the fold rounds in
front. -/
theorem fri_rbrKnowledgeSoundness {WitOut : Type}
    (relOut : Set (OracleVerifier.Output (FinalStatement F k) (historySlot F k).bundle ×
      WitOut)) :
    (oracleVerifier (fri ω s hs d l)).rbrKnowledgeSoundness (proximityRelation ω s d δ)
      relOut (friRbrError ω s d l θ δ) := by
  have h := rbrKnowledgeSoundness_repeatUp (T := fun i => Fin i → F)
    (B := fun i => (historySlot F i).bundle) (W := fun _ => CPolynomial F)
    (p := fun _ => foldProtocolSpec F) (Wit := fun _ => CPolynomial F) (outputRelation := relOut) k
    (fun i x => foldRound s i x) (fun x => (finalFold s d x).bind fun y => queryRound ω s hs l y)
    (boundaryRelationNat ω s d θ δ)
    (fun i _ => foldingError (ω := ω) s d θ i.castSucc)
    (εTail := finalQueryError ω s d l θ δ)
    (fun i => by
      rw [boundaryRelationNat_of_lt ω s d θ δ i (by omega),
        boundaryRelationNat_of_lt ω s d θ δ (i + 1) (by omega)]
      exact foldRound_rbrKnowledgeSoundness ω s d θ δ i)
    (by
      rw [boundaryRelationNat_of_lt ω s d θ δ k (by omega),
        Choreo.rbrKnowledgeSoundness_iff_uniformDraw,
        uniformDraw_append]
      exact rbrKnowledgeSoundnessUsing_bind _ _ (finalFold_rbrKnowledgeSoundness ω s d θ δ)
        (queryRound_rbrKnowledgeSoundness ω s hs d l θ δ relOut))
  rw [boundaryRelationNat_of_lt ω s d θ δ 0 (by omega)] at h
  rw [← boundaryRelation_zero ω s d θ δ]
  exact h

end Fri
