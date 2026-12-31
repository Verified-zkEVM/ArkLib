/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import ArkLib.Interactive.Choreo.Knowledge
public import ArkLib.Interactive.Choreo.KnowledgeBadEvents
public import ArkLib.ProofSystem.Whir.Security.Candidates
public import ArkLib.ProofSystem.Whir.Security.Sample
public import ArkLib.ProofSystem.Whir.Stage.Read

/-!
# Round-by-round knowledge of the WHIR position stage

At the level boundary, the security proof tracks candidates for the new word and the virtual old
word obtained by folding the old word with the loop challenges. The verifier draws a challenge `ch`
and appends `O.order ch` to the statement. The message `m` of the next level is *close* to the old
word when its encoding under the old code agrees with the virtual old word on at least `A`
positions. A position of the sample at which the encoding of a far candidate disagrees exposes that
candidate.

The stage passes the statement through and adds the positions, so the output relation asks, for a
candidate `m`, that its encoding agrees with the virtual old word on every sampled position. If the
candidate is the only one and is far from the old word, the sample must miss every position at
which the candidate disagrees, and that is the bad event of the challenge. The announcement stage
`reply` draws no challenge, and it passes any relation through.

Write `n = k' + c'` for the message bits of the next level. The new word has `k'` row bits and the
code `C' : EvaluableCode F c' ι'`, with threshold `A'`. The old code `C₀ : EvaluableCode F n ι` is
at zero rows, the virtual old word is `vword`, and its threshold is `A`.

## Main definitions

* `Whir.CloseTo C₀ A v m`: the encoding of `m` under `C₀` agrees with `v` on at least `A`
  positions.
* `Whir.positionsInRel`, `Whir.positionsOutRel`: the input and output relations of `positions`.
* `Whir.positionsChalBad`, `Whir.positionsBadEvents`: the bad event at the challenge of the stage.
* `Whir.positionsKnowledgeStateFunction`: the named bad-event state function of `positions`.
* `Whir.replyKnowledgeStateFunction`: the state function of `reply`, with no bad event.

## Main statements

* `Whir.closeTo_iff_mem_candidates`: closeness is membership in the candidates at zero rows.
* `Whir.positionsInRel_eq_oodOutRel`: for pending claims as the statement, the input relation is
  `oodOutRel` with `keep := CloseTo`.
* `Whir.positions_knowledgeTerminal`: a valid output witness gives a valid input witness, or a bad
  event.
* `Whir.prob_positionsBad_le`: the bad event has probability at most `ε` when, for every set of
  fewer than `A` positions, the fraction of challenges whose sampled positions all lie in that set
  is at most `ε`.
* `Whir.positions_rbrKnowledgeSoundness`: round-by-round knowledge soundness of `positions`.
* `Whir.reply_rbrKnowledgeSoundness`: round-by-round knowledge soundness of `reply`, with error
  `0`.

## Implementation notes

* **Ambiguity before the draw.** Only `positionsInRel` admits `MultiCandidate`. The preceding
  sample excludes two candidates except on a collision. With no samples, the level requires
  a list bound of one. The output witness must itself be a candidate in either case.
* **Closeness.** `CloseTo` counts the agreements of `C₀.enc m` with the virtual word directly. The
  candidates of the old code at zero rows live on `Fin (2 ^ (0 + n))`, and `0 + n` is not `n` for
  a variable `n`, so `m ∈ candidates C₀ 0 A _` needs a cast of the message
  (`closeTo_iff_mem_candidates`). The count has no cast, and the cast form is the bridge lemma.
* **Accessors.** The new word `gword`, the pending claims `claims` and the virtual old word
  `vword` are read from the statement and the oracle data `X × B.Data`. The stage passes the
  statement through, so the output reads the same accessors at `(out.1.1, out.2)`, and no
  compatibility hypothesis is needed.
* **The bad event is not a union.** The event asks for a *unique* far candidate, so it names one
  message and bounds one miss probability. The sampler enters through
  `hmiss : ∀ good, good.card < A → missCount good / |C| ≤ ε`. The candidate has fewer than `A`
  agreements with the virtual word, so its agreement set is such a `good`.
* **The miss probability `ε`.** In [ACFY24] `δ` is a distance and the threshold is
  `A = ⌈(1 - δ) |ι|⌉`. For the sampler `iid t`, `iid_missBound` and `miss_div_le_ofReal` give
  `ε = ((A - 1) / |ι|) ^ t`, which is at most `(1 - δ) ^ t`.
* **The extractor is the identity.** The stage keeps the prover's message.
* **No challenge in `reply`.** Its state function has no bad event, and every error is `0`.

## References

* [Arnon, G., Chiesa, A., Fenzi, G., and Yogev, E., *WHIR: Reed–Solomon Proximity Testing
    with Super-Fast Verification*][ACFY24]
* [Bünz, B., Chiesa, A., Fenzi, G., Wang, W., *Linear-Time Accumulation Schemes*, ePrint
  2025/753][BCFW25]
-/

@[expose] public section

namespace Whir

open Interactive Interactive.Choreo OracleComp Finset
open scoped ENNReal

variable {F : Type} [Field F] {ι ι' : Type} {c' : ℕ} {X : Type} {B : OracleBundle}

/-! ## Closeness to the old word -/

section Closeness

variable [DecidableEq F] [Fintype ι]

/-- **Closeness to a word.** The encoding of `m` under the code `C₀` agrees with the word `v` on at
least `A` positions. At the boundary between two levels `v` is the virtual old word, and the
message of the next level is close to it when it is a candidate for the old word at zero rows. -/
def CloseTo {n : ℕ} (C₀ : EvaluableCode F n ι) (A : ℕ) (v : ι → F) (m : Fin (2 ^ n) → F) :
    Prop :=
  A ≤ Code.agree (C₀.enc m) v

/-- **Closeness is membership in the candidates at zero rows.** The word `v` has one row, so it is
`fun p _ => v p`. The candidates of `C₀` at zero rows are messages on `0 + n` bits, and the message
is cast along `0 + n = n`. -/
theorem closeTo_iff_mem_candidates [Fintype F] {n : ℕ} (C₀ : EvaluableCode F n ι) (A : ℕ)
    (v : ι → F)
    (m : Fin (2 ^ n) → F) :
    CloseTo C₀ A v m ↔ castMsg (Nat.zero_add n).symm m ∈ candidates C₀ 0 A (fun p _ => v p) := by
  have hrow (u : Fin (2 ^ 0)) : rows 0 (castMsg (Nat.zero_add n).symm m) u = m := by
    funext i
    unfold rows castMsg
    apply congrArg m
    apply Fin.ext
    simp
  rw [mem_candidates, CloseTo, Code.agree]
  have heq (p : ι) : C₀.interleavedWord 0 (castMsg (Nat.zero_add n).symm m) p =
      (fun _ => v p) ↔ C₀.enc m p = v p := by
    simp only [EvaluableCode.interleavedWord, hrow, funext_iff]
    exact ⟨fun h => h 0, fun h _ => h⟩
  simp_rw [heq]

end Closeness

/-! ## The relations of the position stage -/

section Relations

variable [Fintype F] [DecidableEq F] [Fintype ι] [Fintype ι']

variable (C' : EvaluableCode F c' ι') (k' A' : ℕ) (gword : X × B.Data → ι' → Fin (2 ^ k') → F)
  (claims : X × B.Data → List (LinearClaim F (k' + c'))) (C₀ : EvaluableCode F (k' + c') ι)
  (A : ℕ) (vword : X × B.Data → ι → F)

/-- The set of input pairs for the position draw. Either the message is a candidate
for the new word, satisfies every pending claim and is close to the virtual old word at
threshold `A`, or two distinct candidates satisfy every pending claim (`MultiCandidate`). -/
def positionsInRel : Set ((X × B.Data) × (Fin (2 ^ (k' + c')) → F)) :=
  {q | (q ∈ CandidateRel C' k' A' gword claims ∧ CloseTo C₀ A (vword q.1) q.2) ∨
    MultiCandidate C' k' A' gword claims q.1}

@[simp]
theorem mem_positionsInRel_iff (x : X × B.Data) (m : Fin (2 ^ (k' + c')) → F) :
    (x, m) ∈ positionsInRel C' k' A' gword claims C₀ A vword ↔
      ((x, m) ∈ CandidateRel C' k' A' gword claims ∧ CloseTo C₀ A (vword x) m) ∨
        MultiCandidate C' k' A' gword claims x :=
  Iff.rfl

/-- The set of output pairs whose message satisfies the pending claims, belongs to
the candidate list and agrees with the virtual word at every sampled position. -/
def positionsOutRel : Set (((X × List ι) × B.Data) × (Fin (2 ^ (k' + c')) → F)) :=
  {q | ((q.1.1.1, q.1.2), q.2) ∈ CandidateRel C' k' A' gword claims ∧
    ∀ p ∈ q.1.1.2, C₀.enc q.2 p = vword (q.1.1.1, q.1.2) p}

omit [Fintype ι] in
@[simp]
theorem mem_positionsOutRel_iff (x : (X × List ι) × B.Data) (m : Fin (2 ^ (k' + c')) → F) :
    (x, m) ∈ positionsOutRel C' k' A' gword claims C₀ vword ↔
      ((x.1.1, x.2), m) ∈ CandidateRel C' k' A' gword claims ∧
        ∀ p ∈ x.1.2, C₀.enc m p = vword (x.1.1, x.2) p :=
  Iff.rfl

/-- **The input relation of `positions` is `oodOutRel` with `keep := CloseTo`.** When the statement
is the list of pending claims and the words are read from the oracle data, the input relation of the
position stage is the output relation of an out-of-domain sample that preserves closeness. The two
sides unfold to the same disjunction. -/
theorem positionsInRel_eq_oodOutRel (word : B.Data → ι' → Fin (2 ^ k') → F)
    (vword' : B.Data → ι → F) :
    positionsInRel (X := List (LinearClaim F (k' + c'))) C' k' A' (fun y => word y.2)
        (fun y => y.1) C₀ A (fun y => vword' y.2) =
      oodOutRel C' k' A' word (fun o m => CloseTo C₀ A (vword' o) m) :=
  rfl

end Relations

/-! ## The bad event of the position stage -/

section BadEvents

variable [Fintype F] [DecidableEq F] [Fintype ι] [Fintype ι'] {C : Type}
  {S : PositionSampler ι C} (O : PositionOrder S)
  (C' : EvaluableCode F c' ι') (k' A' : ℕ) (gword : X × B.Data → ι' → Fin (2 ^ k') → F)
  (claims : X × B.Data → List (LinearClaim F (k' + c'))) (C₀ : EvaluableCode F (k' + c') ι)
  (A : ℕ) (vword : X × B.Data → ι → F)

/-- **The bad challenges of `positions`**, at the input `x`. The challenge `ch` is bad when some
message `m'` is the only candidate that satisfies the pending claims, `m'` is not close to the
virtual old word, and the encoding of `m'` agrees with the virtual old word on every position of
`O.order ch`. The sample then misses every position at which `m'` is exposed. -/
def positionsChalBad (x : X × B.Data) (ch : C) : Prop :=
  ∃ m', (x, m') ∈ UniqueCandidateRel C' k' A' gword claims ∧
    ¬ CloseTo C₀ A (vword x) m' ∧ ∀ p ∈ O.order ch, C₀.enc m' p = vword x p

/-- **The bad events of `positions`.** The only node is the challenge of the sampler. -/
def positionsBadEvents (x : X × B.Data) : BadEventTree oracleRoles (positionsSpec C) :=
  .oracleChallenge (positionsChalBad O C' k' A' gword claims C₀ A vword x) fun _ => .done

end BadEvents

/-! ## The state function of the position stage -/

section StateFunction

variable [Fintype F] [DecidableEq F] [Fintype ι] [Fintype ι'] {C : Type}
  {S : PositionSampler ι C} (O : PositionOrder S)
  (C' : EvaluableCode F c' ι') (k' A' : ℕ) (gword : X × B.Data → ι' → Fin (2 ^ k') → F)
  (claims : X × B.Data → List (LinearClaim F (k' + c'))) (C₀ : EvaluableCode F (k' + c') ι)
  (A : ℕ) (vword : X × B.Data → ι → F)

/-- **The terminal condition of `positions`.** A candidate that agrees on the sample is close,
has a second candidate satisfying the pending claims, or witnesses a miss. -/
theorem positions_knowledgeTerminal (x : X × B.Data)
    (tr : OracleTranscript (positionsSpec C)) (w : Fin (2 ^ (k' + c')) → F)
    (hout : (((positions (B := B) (W := Fin (2 ^ (k' + c')) → F) O x.1).eval x.2 tr).2, w) ∈
      positionsOutRel C' k' A' gword claims C₀ vword) :
    (x, w) ∈ positionsInRel C' k' A' gword claims C₀ A vword ∨
      (positionsBadEvents O C' k' A' gword claims C₀ A vword x).Occurs tr := by
  obtain ⟨ch, ⟨⟩⟩ := tr
  rw [eval_positions] at hout
  obtain ⟨hw, hagree⟩ := hout
  by_cases hclose : CloseTo C₀ A (vword x) w
  · exact Or.inl (Or.inl ⟨hw, hclose⟩)
  by_cases hmulti : MultiCandidate C' k' A' gword claims x
  · exact Or.inl (Or.inr hmulti)
  refine Or.inr (Or.inl ⟨w, ⟨hw, ?_⟩, hclose, hagree⟩)
  exact fun m hm => by_contra fun hne => hmulti ⟨m, w, hne, hm, hw⟩

/-- **The state function of `positions`**, from `positionsInRel` to `positionsOutRel`: the
bad-event state function of `positionsBadEvents`, whose leaf is the identity. -/
def positionsKnowledgeStateFunction :
    (oracleVerifier
      (positions (X := X) (B := B) (W := Fin (2 ^ (k' + c')) → F) O)).KnowledgeStateFunction
      (positionsInRel C' k' A' gword claims C₀ A vword)
      (positionsOutRel C' k' A' gword claims C₀ vword) :=
  badEventsKnowledgeStateFunction
    (positions (X := X) (B := B) (W := Fin (2 ^ (k' + c')) → F) O)
    (positionsInRel C' k' A' gword claims C₀ A vword)
    (positionsOutRel C' k' A' gword claims C₀ vword)
    (positionsBadEvents O C' k' A' gword claims C₀ A vword) (fun _ _ w => w)
    fun x tr w _ hout =>
      positions_knowledgeTerminal O C' k' A' gword claims C₀ A vword x tr w hout

/-- **The extractor of `positions` is the identity**: along every transcript it returns the output
witness. -/
theorem positionsKnowledgeStateFunction_extractAlong (x : X × B.Data)
    (tr : OracleTranscript (positionsSpec C)) (w : Fin (2 ^ (k' + c')) → F) :
    (positionsKnowledgeStateFunction O C' k' A' gword claims C₀ A vword).extractAlong x tr w =
      some w :=
  Choreo.badEventsKnowledgeStateFunction_extractAlong _ _ _ _ _ _ x tr w

variable [DecidableEq ι] [Fintype C] [SampleableType C]

/-- **The bound at the challenge of `positions`.** Suppose that for every set of fewer than `A`
positions, the fraction of challenges whose sampled positions all lie in that set is at most `ε`
(`hmiss`). Then for every input, a uniform challenge is bad with probability at most `ε`. A far
candidate agrees with the virtual old word on fewer than `A` positions, and the bad event says that
every sampled position is among them. -/
theorem prob_positionsBad_le {ε : ℝ≥0∞}
    (hmiss : ∀ good : Finset ι, good.card < A → (S.missCount good : ℝ≥0∞) / Fintype.card C ≤ ε)
    (x : X × B.Data) :
    Pr{let ch ← $ᵗ C}[positionsChalBad O C' k' A' gword claims C₀ A vword x ch] ≤ ε := by
  classical
  by_cases h : ∃ ch, positionsChalBad O C' k' A' gword claims C₀ A vword x ch
  · obtain ⟨_, m, ⟨_, huniq⟩, hfar, _⟩ := h
    let good := univ.filter fun p => C₀.enc m p = vword x p
    refine le_trans ?_ (hmiss good (lt_of_not_ge hfar))
    refine (prEvent_mono _ _ (fun ch => ∀ p ∈ S.sample ch, p ∈ good) ?_).trans ?_
    · rintro ch ⟨m', ⟨hm', _⟩, _, hagree⟩ p hp
      obtain rfl := huniq m' hm'
      rw [← O.sample_eq] at hp
      exact mem_filter.mpr ⟨mem_univ _, hagree p hp⟩
    · rw [SampleableType.prEvent_uniformSample]
      apply le_of_eq
      unfold PositionSampler.missCount
      congr! 4
  · exact (prEvent_mono _ _ (fun _ => False) fun ch hb => h ⟨ch, hb⟩).trans
      ((prEvent_false _).le.trans zero_le)

/-- **The state function of `positions` is locally bounded**, with the uniform sampler and the
error `ε` at the challenge. -/
theorem positionsKnowledgeStateFunction_locallyBounded {ε : ℝ≥0∞}
    (hmiss : ∀ good : Finset ι, good.card < A → (S.missCount good : ℝ≥0∞) / Fintype.card C ≤ ε) :
    KnowledgeStateFunction.LocallyBounded
      (positionsKnowledgeStateFunction O C' k' A' gword claims C₀ A vword)
      ⟨uniformDraw (positionsSpec C)⟩ (fun _ => ε) :=
  locallyBounded_badEventsKnowledgeStateFunction
    (positions (X := X) (B := B) (W := Fin (2 ^ (k' + c')) → F) O) _ _
    (positionsBadEvents O C' k' A' gword claims C₀ A vword) _
    (fun x => ⟨prob_positionsBad_le O C' k' A' gword claims C₀ A vword hmiss x,
      fun _ _ => trivial⟩)
    fun x tr w _ hout => positions_knowledgeTerminal O C' k' A' gword claims C₀ A vword x tr w hout

/-- **Round-by-round knowledge soundness of `positions`**, from `positionsInRel` to
`positionsOutRel`, with the uniform sampler and the error `ε` at the challenge. The hypothesis
`hmiss` says that, for every set of fewer than `A` positions, the fraction of challenges whose
sampled positions all lie in that set is at most `ε`. The extractor is the identity. -/
theorem positions_rbrKnowledgeSoundness {ε : ℝ≥0∞}
    (hmiss : ∀ good : Finset ι, good.card < A → (S.missCount good : ℝ≥0∞) / Fintype.card C ≤ ε) :
    (oracleVerifier
      (positions (X := X) (B := B) (W := Fin (2 ^ (k' + c')) → F) O)).rbrKnowledgeSoundness
      (positionsInRel C' k' A' gword claims C₀ A vword)
      (positionsOutRel C' k' A' gword claims C₀ vword)
      (fun _ => ε) :=
  oracleVerifier_rbrKnowledgeSoundnessUsing_of_badEvents _ _ _ _ _
    (positionsBadEvents O C' k' A' gword claims C₀ A vword) (fun _ _ w => w)
    (fun x => ⟨prob_positionsBad_le O C' k' A' gword claims C₀ A vword hmiss x,
      fun _ _ => trivial⟩)
    fun x tr w _ hout => positions_knowledgeTerminal O C' k' A' gword claims C₀ A vword x tr w hout

end StateFunction

/-! ## The reply stage -/

section Reply

variable {c : ℕ} (C₀ : EvaluableCode F c ι)
  (rel : Set ((List ι × B.Data) × (Fin (2 ^ c) → F)))

/-- A reply pair belongs to `replyOutRel rel` exactly when its positions, oracle data and
witness belong to `rel`, whatever the announced symbols. -/
def replyOutRel : Set (((List ι × List F) × B.Data) × (Fin (2 ^ c) → F)) :=
  (fun q => ((q.1.1.1, q.1.2), q.2)) ⁻¹' rel

/-- **The state function of `reply`**: the bad-event state function with no bad event. The input
relation is `rel`. The output relation `replyOutRel rel` tests
the positions and the oracle data of the output. The announced symbols `out.1.2` are dropped. The
extractor is the identity. -/
def replyKnowledgeStateFunction :
    (oracleVerifier (reply (B := B) C₀)).KnowledgeStateFunction
      rel (replyOutRel rel) :=
  badEventsKnowledgeStateFunction (reply (B := B) C₀)
    rel
    (replyOutRel rel) (fun _ => .message fun _ => .done) (fun _ _ w => w)
    (fun _ _ _ _ h => Or.inl h)

/-- **The extractor of `reply` is the identity**: along every transcript it returns the output
witness. -/
theorem replyKnowledgeStateFunction_extractAlong (x : List ι × B.Data)
    (tr : OracleTranscript (replySpec F)) (w : Fin (2 ^ c) → F) :
    (replyKnowledgeStateFunction C₀ rel).extractAlong x tr w = some w :=
  Choreo.badEventsKnowledgeStateFunction_extractAlong _ _ _ _ _ _ x tr w

/-- **The state function of `reply` is locally bounded**, with the uniform sampler and error `0`.
The stage has no challenge. -/
theorem replyKnowledgeStateFunction_locallyBounded :
    KnowledgeStateFunction.LocallyBounded (replyKnowledgeStateFunction C₀ rel)
      ⟨uniformDraw (replySpec F)⟩ (fun _ => 0) :=
  locallyBounded_badEventsKnowledgeStateFunction (reply (B := B) C₀) rel _
    (fun _ => .message fun _ => .done) _ (fun _ _ => trivial) fun _ _ _ _ h => Or.inl h

/-- **Round-by-round knowledge soundness of `reply`**, from any relation `rel` on the positions to
the relation that forgets the announced symbols, with the uniform sampler and error `0`. The stage
has no challenge and no check, and the extractor is the identity. -/
theorem reply_rbrKnowledgeSoundness :
    (oracleVerifier (reply (B := B) C₀)).rbrKnowledgeSoundness rel
      (replyOutRel rel) (fun _ => 0) :=
  (OracleVerifier.rbrKnowledgeSoundnessUsing_iff_exists_locallyBounded ..).mpr
    ⟨replyKnowledgeStateFunction C₀ rel,
      replyKnowledgeStateFunction_locallyBounded C₀ rel⟩

end Reply

end Whir
