/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import ArkLib.Interactive.Choreo.Knowledge
public import ArkLib.Interactive.Choreo.KnowledgeBadEvents
public import ArkLib.ProofSystem.Whir.Security.Candidates
public import ArkLib.ProofSystem.Whir.Stage.Sample

/-!
# Round-by-round knowledge of the out-of-domain samples of WHIR

Outside a collision, at most one candidate survives an out-of-domain sample. The verifier draws
a challenge `z`, the prover announces the answers at `z`, and the answers become pending claims.
Two distinct candidates both satisfy the new claims only if they agree on all the weights at `z`
(`AgreeOnWeights`), and a collision bound (`OutOfDomainSample.CollisionBound`) makes that rare.

This module proves round-by-round knowledge soundness of the three sampling stages `oodStep`,
`oodBlock` and `oodSeq` (`Stage/Sample.lean`). The bad event is a collision at the challenge of
a step or block. In a sequence, only the first step needs this event. The extractor is the
identity, since the stages keep the prover's message.

The word is read from the oracle data by an accessor `word : B.Data → ι → Fin (2 ^ k) → F`, not by
a fixed slot, so the same lemma serves the old word of a level, and the new word that the commit
stage adds. Every stage also preserves a predicate `keep` on the oracle data and the message. A
later stage uses it for the closeness of the message to the old word.

## Main definitions

* `Whir.oodInRel`: the input relation of a sampling stage. The message satisfies `keep` and the
  pending claims.
* `Whir.oodOutRel`: the output relation. The message is a candidate for the word that satisfies
  `keep` and the pending claims, or `MultiCandidate` holds: two distinct candidates satisfy the
  pending claims.
* `Whir.oodCollision`: two distinct members of a list agree on all weights at `z`.
* `Whir.oodStepBadEvents`, `Whir.oodBlockBadEvents`: the bad event at the challenge of a step and
  of a block.
* `Whir.oodStepKnowledgeStateFunction`, `Whir.oodBlockKnowledgeStateFunction`: the named
  bad-event state functions.
* `Whir.oodStepOutKnowledgeStateFunction`: the state function of a later step, from `oodOutRel` to
  `oodOutRel`, with no bad event.
* `Whir.oodSeqRel`, `Whir.oodSeqKnowledgeStateFunction`: the state function of the sequence, from
  `oodInRel` to `oodOutRel`, by `Choreo.repeatUpKnowledgeStateFunction`.
* `Whir.restrictRelOut`: a knowledge state function for a smaller output relation.
* `Whir.oodStepUniqueKnowledgeStateFunction`, `Whir.oodBlockUniqueKnowledgeStateFunction`,
  `Whir.oodSeqUniqueKnowledgeStateFunction`: the named state functions from the candidate-list
  input relation to `UniqueCandidateRel`. The sequence one is defined for every `s`.

## Main statements

* `Whir.oodCollision_of_multiCandidate`, `Whir.oodBlockCollision_of_multiCandidate`: if two
  distinct candidates satisfy the claims of the answers at `z`, then `z` is a collision.
* `Whir.prob_oodStepBad_le`, `Whir.prob_oodBlockBad_le`: the collision bound
  `OutOfDomainSample.collisionProbBound` for a uniform challenge.
* `Whir.oodStep_rbrKnowledgeSoundness`, `Whir.oodBlock_rbrKnowledgeSoundness`: round-by-round
  knowledge soundness of a step and of a block, from `oodInRel` to `oodOutRel`.
* `Whir.oodStepOutKnowledgeStateFunction_extractAlong`,
  `Whir.oodSeqKnowledgeStateFunction_extractAlong`: the extractors of a later step and of the
  sequence are the identity.
* `Whir.oodSeqKnowledgeStateFunction_locallyBounded`: the local bound of the sequence.
* `Whir.oodStepOut_rbrKnowledgeSoundness`: a later step keeps `oodOutRel` with error `0`.
* `Whir.oodSeq_rbrKnowledgeSoundness`: the sequence of steps, from `oodInRel` to `oodOutRel`,
  derived from `oodSeqKnowledgeStateFunction`.
* `Whir.oodStep_rbrKnowledgeSoundness_unique`, `Whir.oodBlock_rbrKnowledgeSoundness_unique`,
  `Whir.oodSeq_rbrKnowledgeSoundness_unique`: the specializations to the output relation
  `UniqueCandidateRel`, with the input relation of the membership in the candidate list. The
  sequence version holds for every `s`.
* `Whir.oodStepUniqueKnowledgeStateFunction_extractAlong`,
  `Whir.oodBlockUniqueKnowledgeStateFunction_extractAlong`,
  `Whir.oodSeqUniqueKnowledgeStateFunction_extractAlong`: the extractors of the unique-candidate
  state functions are the identity.
* `Whir.oodStepUniqueKnowledgeStateFunction_locallyBounded`,
  `Whir.oodBlockUniqueKnowledgeStateFunction_locallyBounded`,
  `Whir.oodSeqUniqueKnowledgeStateFunction_locallyBounded`: their local bounds.
* `Whir.rbrKnowledgeSoundnessOfNodes_of_relOut_le`: a smaller output relation keeps
  round-by-round knowledge soundness.

## Implementation notes

* **The output is a disjunction.** A sample does not make a candidate unique, since a collision
  can leave two candidates. The output relation therefore says that the message is a candidate
  that satisfies `keep`, or `MultiCandidate` holds. The terminal condition of the state function
  splits on the two cases. In the first, the claims of the input are among the pending claims of
  the output, so the input relation holds at the output witness. In the second,
  `oodCollision_of_multiCandidate` gives a collision at the challenge, which is the bad event.
  The identity leaf is correct in both cases.
* **No candidacy in the input.** `oodInRel` does not say that the message is a candidate for the
  word. The commit stage before a sample commits the new word of the message, and it cannot
  constrain the candidates of that word.
* **The word does not depend on the statement.** The accessor `word : B.Data → …` reads the oracle
  data only. The stages pass the oracles through, so the same word is read before and after the
  stage.
* **One loop of steps.** `oodSeq` is a loop of `oodStep`. Step `0` is a step from `oodInRel` to
  `oodOutRel`, with the collision bad event. Every later step goes from `oodOutRel` to itself
  with error `0` and no bad event (`oodStepOut_rbrKnowledgeSoundness`): added claims only remove
  candidates, so `MultiCandidate.mono` keeps the second disjunct. The named state function
  `oodSeqKnowledgeStateFunction` composes the steps with
  `Choreo.repeatUpKnowledgeStateFunction`, and its extractor is the identity, because every step
  carries the witness back unchanged.
* **Why a sequence needs a step.** Extraction must deduce `oodInRel` from `oodOutRel`. With no
  steps the stage outputs its input claims, and the `MultiCandidate` disjunct of `oodOutRel` can
  hold for every witness while `oodInRel` fails: two candidates can satisfy the input claims, and
  `keep` can fail on every message. The protocol has no challenge at which to charge this event.
  So `oodSeq_rbrKnowledgeSoundness` assumes `0 < s`. The specialization to a unique candidate
  (`oodSeq_rbrKnowledgeSoundness_unique`) needs no such assumption: a unique candidate excludes
  `MultiCandidate`, and a candidate that satisfies the input claims gives `oodInRel`.

## References

* [Arnon, G., Chiesa, A., Fenzi, G., and Yogev, E., *WHIR: Reed–Solomon Proximity Testing
    with Super-Fast Verification*][ACFY24]
* [Bünz, B., Chiesa, A., Fenzi, G., Wang, W., *Linear-Time Accumulation Schemes*, ePrint
  2025/753][BCFW25]
-/

@[expose] public section

namespace Whir

open Interactive Interactive.Choreo OracleComp
open scoped ENNReal
open scoped Interactive.Choreo.ProtocolNotation

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {ι : Type} [Fintype ι] {c k : ℕ}
  {Chal Idx : Type} {B : OracleBundle}

/-! ## Restricting the output relation -/

/-- **A knowledge state function for a smaller output relation.** The state function `K` of the
verifier `V` for the output relation `relOut` is also one for any output relation `relOut'` that
implies `relOut`. The states, the witnesses and the extractor stay those of `K`, since fewer
outputs are valid (`KnowledgeStateFunction.restrictOutput`). -/
def restrictRelOut {StmtIn StmtOut : Type}
    {spec : OracleProtocolSpec} {inputOracles outputOracles : OracleBundle}
    {WitIn : (StmtIn × inputOracles.Data) → Type}
    {W : (StmtIn × inputOracles.Data) → OracleTranscript spec → Type}
    {V : OracleVerifier spec StmtIn StmtOut inputOracles outputOracles}
    {relIn : (stmt : StmtIn × inputOracles.Data) → WitIn stmt → Prop}
    {relOut relOut' : (stmt : StmtIn × inputOracles.Data) → (tr : OracleTranscript spec) →
      OracleVerifier.Output StmtOut outputOracles → W stmt tr → Prop}
    (K : V.KnowledgeStateFunction relIn relOut)
    (hle : ∀ stmt tr out w, relOut' stmt tr out w → relOut stmt tr out w) :
    V.KnowledgeStateFunction relIn relOut' :=
  K.restrictOutput fun stmt tr w ⟨out, hdecision, hout⟩ => ⟨out, hdecision, hle stmt tr out w hout⟩

/-- **A smaller output relation keeps round-by-round knowledge soundness.** If the verifier is
round-by-round knowledge sound for the output relation `relOut`, it is so for any output relation
`relOut'` that implies `relOut`, with the same draw and errors. Fewer outputs are valid, so the
extractor of `relOut` still works. `Choreo.Knowledge` and the round-by-round modules have no such
lemma: `rbrKnowledgeSoundnessOfNodes_mono` changes the errors only. -/
theorem rbrKnowledgeSoundnessOfNodes_of_relOut_le {StmtIn StmtOut : Type}
    {spec : OracleProtocolSpec} {inputOracles outputOracles : OracleBundle}
    {WitIn : (StmtIn × inputOracles.Data) → Type}
    {W : (StmtIn × inputOracles.Data) → OracleTranscript spec → Type}
    {V : OracleVerifier spec StmtIn StmtOut inputOracles outputOracles}
    {relIn : (stmt : StmtIn × inputOracles.Data) → WitIn stmt → Prop}
    {relOut relOut' : (stmt : StmtIn × inputOracles.Data) → (tr : OracleTranscript spec) →
      OracleVerifier.Output StmtOut outputOracles → W stmt tr → Prop}
    {draw : QueryImpl (challengeSpec oracleRoles spec) ProbComp}
    {ε : ChallengeNode oracleRoles spec → ℝ≥0∞}
    (h : V.rbrKnowledgeSoundnessOfNodes relIn relOut draw ε)
    (hle : ∀ stmt tr out w, relOut' stmt tr out w → relOut stmt tr out w) :
    V.rbrKnowledgeSoundnessOfNodes relIn relOut' draw ε := by
  rw [OracleVerifier.rbrKnowledgeSoundnessOfNodes_iff_exists_locallyBounded] at h ⊢
  obtain ⟨K, hK⟩ := h
  exact ⟨restrictRelOut K hle, hK⟩

/-! ## Relations and collisions -/

/-- **The input relation of a sampling stage.** The message satisfies the preserved predicate
`keep` on the oracle data, and every pending claim holds on it. It does not say that the message is
a candidate for the new word, because the commit stage before a sample cannot constrain the
candidates of that word. -/
def oodInRel (keep : B.Data → (Fin (2 ^ (k + c)) → F) → Prop) :
    List (LinearClaim F (k + c)) × B.Data → (Fin (2 ^ (k + c)) → F) → Prop :=
  fun x m => keep x.2 m ∧ AllHold x.1 m

/-- **The output relation of a sampling stage.** Either the message is a candidate for the word
that satisfies the pending claims and `keep`, or two distinct candidates satisfy the pending
claims (`MultiCandidate`). The second case is where a collision of the challenge is the bad
event. -/
def oodOutRel (C : EvaluableCode F c ι) (k A : ℕ) (word : B.Data → ι → Fin (2 ^ k) → F)
    (keep : B.Data → (Fin (2 ^ (k + c)) → F) → Prop) :
    List (LinearClaim F (k + c)) × B.Data → (Fin (2 ^ (k + c)) → F) → Prop :=
  fun x m =>
    (CandidateRel C k A (fun y => word y.2) (fun y => y.1) x m ∧ keep x.2 m) ∨
      MultiCandidate C k A (fun y => word y.2) (fun y => y.1) x

/-- **A collision at `z`.** Two distinct members of the list `L` agree on all weights that the
challenge `z` selects. -/
def oodCollision {Chal' Idx' : Type} (P : OutOfDomainSample F (k + c) Chal' Idx')
    (L : Finset (Fin (2 ^ (k + c)) → F)) (z : Chal') : Prop :=
  ∃ m ∈ L, ∃ m' ∈ L, m ≠ m' ∧ AgreeOnWeights (P.weights z) m m'

omit [Fintype F] [DecidableEq F] in
/-- The claims of an answer determine every entry of the honest answer. -/
private theorem oodAnswer_eq_of_allHold (P : OutOfDomainSample F (k + c) Chal Idx)
    (idx : List Idx) (z : Chal) (ans : Fin idx.length → F) {m : Fin (2 ^ (k + c)) → F}
    (h : AllHold (oodClaims P idx z ans) m) : oodAnswer P idx z m = ans := by
  funext i
  exact h _ (List.mem_ofFn.mpr ⟨i, rfl⟩)

/-- **Two candidates after a step give a collision.** Let `idx` cover all answer indices. If two
distinct candidates for the word satisfy the claims `cls` and the claims of the answer `ans` at
`z`, then both give the answers `ans` on every weight, so they agree on all weights at `z`
(`agreeOnWeights_iff_oodAnswer`), and `z` is a collision. -/
theorem oodCollision_of_multiCandidate (P : OutOfDomainSample F (k + c) Chal Idx)
    (idx : List Idx) (hidx : CoversIdx idx) (C : EvaluableCode F c ι) (A : ℕ)
    (word : B.Data → ι → Fin (2 ^ k) → F) (cls : List (LinearClaim F (k + c))) (o : B.Data)
    (z : Chal) (ans : Fin idx.length → F)
    (h : MultiCandidate C k A (fun y => word y.2) (fun y => y.1)
      (cls ++ oodClaims P idx z ans, o)) :
    oodCollision P (candidates C k A (word o)) z := by
  obtain ⟨m, m', hne, ⟨hm, h⟩, ⟨hm', h'⟩⟩ := h
  refine ⟨m, hm, m', hm', hne, (agreeOnWeights_iff_oodAnswer P idx hidx z m m').mpr ?_⟩
  exact (oodAnswer_eq_of_allHold P idx z ans ((allHold_append _ _ _).mp h).2).trans
    (oodAnswer_eq_of_allHold P idx z ans ((allHold_append _ _ _).mp h').2).symm

/-- **Two candidates after a block give a collision.** The block analogue of
`oodCollision_of_multiCandidate`: two distinct candidates that satisfy the claims of the block
answers `ans` at the challenges `z` agree on all weights of the block `P.block s` at `z`. -/
theorem oodBlockCollision_of_multiCandidate (P : OutOfDomainSample F (k + c) Chal Idx) (s : ℕ)
    (idx : List Idx) (hidx : CoversIdx idx) (C : EvaluableCode F c ι) (A : ℕ)
    (word : B.Data → ι → Fin (2 ^ k) → F) (cls : List (LinearClaim F (k + c))) (o : B.Data)
    (z : Fin s → Chal) (ans : Fin s → Fin idx.length → F)
    (h : MultiCandidate C k A (fun y => word y.2) (fun y => y.1)
      (cls ++ oodBlockClaims P s idx z ans, o)) :
    oodCollision (P.block s) (candidates C k A (word o)) z := by
  obtain ⟨m, m', hne, ⟨hm, h⟩, ⟨hm', h'⟩⟩ := h
  refine ⟨m, hm, m', hm', hne, ?_⟩
  rintro ⟨i, a⟩
  have hstep (v) (hv : AllHold (cls ++ oodBlockClaims P s idx z ans) v) :
      oodAnswer P idx (z i) v = ans i := by
    apply oodAnswer_eq_of_allHold
    exact fun cl hc => hv cl (List.mem_append_right _
      (List.mem_flatMap.mpr ⟨i, List.mem_finRange i, hc⟩))
  exact (agreeOnWeights_iff_oodAnswer P idx hidx (z i) m m').mpr
    ((hstep m h).trans (hstep m' h').symm) a

/-! ## One out-of-domain step -/

section Step

variable (P : OutOfDomainSample F (k + c) Chal Idx) (idx : List Idx) (C : EvaluableCode F c ι)
  (A : ℕ) (word : B.Data → ι → Fin (2 ^ k) → F)
  (keep : B.Data → (Fin (2 ^ (k + c)) → F) → Prop)

/-- **The bad events of `oodStep`**, at the input `x`. The challenge `z` is bad when two distinct
candidates for the word agree on all weights at `z`. The answer has no event. -/
def oodStepBadEvents (x : List (LinearClaim F (k + c)) × B.Data) :
    BadEventTree oracleRoles (oodStepSpec F Chal idx.length) :=
  .oracleChallenge (fun z => oodCollision P (candidates C k A (word x.2)) z) fun _ =>
    .message fun _ => .done

/-- **The terminal condition of `oodStep`.** Let `idx` cover all answer indices. If the output
witness satisfies `oodOutRel`, then it satisfies `oodInRel` at the input, or the challenge is a
collision. In the first disjunct of the output, the claims of the input are among the output
claims. In the second, `oodCollision_of_multiCandidate` gives the collision. -/
theorem oodStep_knowledgeTerminal (hidx : CoversIdx idx)
    (x : List (LinearClaim F (k + c)) × B.Data)
    (tr : OracleTranscript (oodStepSpec F Chal idx.length)) (w : Fin (2 ^ (k + c)) → F)
    (hout : oodOutRel C k A word keep
      (((oodStep (B := B) P idx x.1).eval x.2 tr).2.1,
        ((oodStep (B := B) P idx x.1).eval x.2 tr).2.2) w) :
    oodInRel keep x w ∨ (oodStepBadEvents P idx C A word x).Occurs tr := by
  obtain ⟨z, ans, ⟨⟩⟩ := tr
  rw [eval_oodStep] at hout
  rcases hout with ⟨⟨_, hc⟩, hk⟩ | hm
  · exact Or.inl ⟨hk, ((allHold_append _ _ _).mp hc).1⟩
  · exact Or.inr (Or.inl (oodCollision_of_multiCandidate P idx hidx C A word x.1 x.2 z ans hm))

/-- **The state function of `oodStep`**, from `oodInRel` to `oodOutRel`: the bad-event state
function of `oodStepBadEvents`, whose leaf is the identity. -/
def oodStepKnowledgeStateFunction (hidx : CoversIdx idx) :
    (oracleVerifier (oodStep (B := B) P idx)).KnowledgeStateFunction
      (W := fun _ _ => Fin (2 ^ (k + c)) → F) (oodInRel keep)
      (fun _ _ => oodOutRel C k A word keep) :=
  badEventsKnowledgeStateFunction (oodStep (B := B) P idx) (oodInRel keep)
    (oodOutRel C k A word keep) (oodStepBadEvents P idx C A word) (fun _ _ w => w)
    fun x tr w _ hout => oodStep_knowledgeTerminal P idx C A word keep hidx x tr w hout

/-- **The extractor of `oodStep` is the identity**: along every transcript it returns the output
witness. -/
theorem oodStepKnowledgeStateFunction_extractAlong (hidx : CoversIdx idx)
    (x : List (LinearClaim F (k + c)) × B.Data)
    (tr : OracleTranscript (oodStepSpec F Chal idx.length)) (w : Fin (2 ^ (k + c)) → F) :
    (oodStepKnowledgeStateFunction P idx C A word keep hidx).extractAlong x tr w = some w := by
  unfold oodStepKnowledgeStateFunction
  rw [badEventsKnowledgeStateFunction_extractAlong]

/-- **The bad events of a later step**: none. The challenge has the event `False`, and the answer
has none. -/
def oodStepOutBadEvents :
    BadEventTree oracleRoles (oodStepSpec F Chal idx.length) :=
  .oracleChallenge (fun _ => False) fun _ => .message fun _ => .done

/-- **The terminal condition of a later step.** If the output witness satisfies `oodOutRel`, then it
satisfies `oodOutRel` at the input. Added claims only remove candidates, so `MultiCandidate.mono`
keeps the second disjunct, and the first disjunct keeps the candidate and `keep` with fewer claims
to check. -/
theorem oodStepOut_knowledgeTerminal (x : List (LinearClaim F (k + c)) × B.Data)
    (tr : OracleTranscript (oodStepSpec F Chal idx.length)) (w : Fin (2 ^ (k + c)) → F)
    (hout : oodOutRel C k A word keep
      (((oodStep (B := B) P idx x.1).eval x.2 tr).2.1,
        ((oodStep (B := B) P idx x.1).eval x.2 tr).2.2) w) :
    oodOutRel C k A word keep x w ∨ (oodStepOutBadEvents (Chal := Chal) idx).Occurs tr := by
  obtain ⟨z, ans, ⟨⟩⟩ := tr
  rw [eval_oodStep] at hout
  left
  rcases hout with ⟨⟨hm, hc⟩, hk⟩ | hmulti
  · exact Or.inl ⟨⟨hm, ((allHold_append _ _ _).mp hc).1⟩, hk⟩
  · exact Or.inr (MultiCandidate.mono (claims' := fun y => y.1 ++ oodClaims P idx z ans)
      (fun _ h => ((allHold_append _ _ _).mp h).1) hmulti)

/-- **The state function of a later step of `oodSeq`**, from `oodOutRel` to `oodOutRel`: the
bad-event state function of `oodStepOutBadEvents`, whose leaf is the identity. -/
def oodStepOutKnowledgeStateFunction :
    (oracleVerifier (oodStep (B := B) P idx)).KnowledgeStateFunction
      (W := fun _ _ => Fin (2 ^ (k + c)) → F) (oodOutRel C k A word keep)
      (fun _ _ => oodOutRel C k A word keep) :=
  badEventsKnowledgeStateFunction (oodStep (B := B) P idx) (oodOutRel C k A word keep)
    (oodOutRel C k A word keep) (fun _ => oodStepOutBadEvents (Chal := Chal) idx)
    (fun _ _ w => w)
    fun x tr w _ hout => oodStepOut_knowledgeTerminal P idx C A word keep x tr w hout

/-- **The extractor of a later step is the identity**: along every transcript it returns the output
witness. -/
theorem oodStepOutKnowledgeStateFunction_extractAlong
    (x : List (LinearClaim F (k + c)) × B.Data)
    (tr : OracleTranscript (oodStepSpec F Chal idx.length)) (w : Fin (2 ^ (k + c)) → F) :
    (oodStepOutKnowledgeStateFunction P idx C A word keep).extractAlong x tr w = some w := by
  unfold oodStepOutKnowledgeStateFunction
  rw [badEventsKnowledgeStateFunction_extractAlong]

/-- **The state function of `oodStep` for a unique candidate**, from `oodInRel` with `keep` the
membership in the candidate list to `UniqueCandidateRel`. It is `oodStepKnowledgeStateFunction`
restricted to the output relation `UniqueCandidateRel`, which implies `oodOutRel`: a unique
candidate excludes `MultiCandidate`. -/
def oodStepUniqueKnowledgeStateFunction (hidx : CoversIdx idx) :
    (oracleVerifier (oodStep (B := B) P idx)).KnowledgeStateFunction
      (W := fun _ _ => Fin (2 ^ (k + c)) → F)
      (oodInRel fun o m => m ∈ candidates C k A (word o))
      (fun _ _ => UniqueCandidateRel C k A (fun y => word y.2) (fun y => y.1)) :=
  restrictRelOut
    (oodStepKnowledgeStateFunction P idx C A word (fun o m => m ∈ candidates C k A (word o))
      hidx)
    fun _ _ _ _ h => Or.inl ⟨h.candidateRel, h.candidateRel.1⟩

/-- **The extractor of `oodStep` for a unique candidate is the identity**: along every transcript
it returns the output witness. -/
theorem oodStepUniqueKnowledgeStateFunction_extractAlong (hidx : CoversIdx idx)
    (x : List (LinearClaim F (k + c)) × B.Data)
    (tr : OracleTranscript (oodStepSpec F Chal idx.length)) (w : Fin (2 ^ (k + c)) → F) :
    (oodStepUniqueKnowledgeStateFunction P idx C A word hidx).extractAlong x tr w = some w := by
  exact oodStepKnowledgeStateFunction_extractAlong P idx C A word
    (fun o m => m ∈ candidates C k A (word o)) hidx x tr w

variable [SampleableType Chal]

/-- **The collision bound of a step.** Let `P` obey its collision bound, and let the candidate list
of every input have at most `L` members. A uniform challenge is a collision with probability at
most `P.collisionProbBound L`, that is `choose L 2 * maxCollisions / |Chal|`
(`OutOfDomainSample.CollisionBound.collision_prob_le`). -/
theorem prob_oodStepBad_le [Fintype Chal] [Fintype Idx] (hP : P.CollisionBound) (L : ℕ)
    (o : B.Data) (hL : (candidates C k A (word o)).card ≤ L) :
    Pr{let z ← $ᵗ Chal}[oodCollision P (candidates C k A (word o)) z] ≤
      ENNReal.ofReal (P.collisionProbBound L) := by
  classical
  unfold oodCollision
  rw [SampleableType.prEvent_uniformSample]
  have h := hP.collision_prob_le (candidates C k A (word o))
  have hmono : P.collisionProbBound (candidates C k A (word o)).card ≤
      P.collisionProbBound L :=
    div_le_div_of_nonneg_right
      (Nat.cast_le.mpr (Nat.mul_le_mul_right _ (Nat.choose_le_choose 2 hL))) (Nat.cast_nonneg _)
  have hr := ENNReal.ofReal_le_ofReal (Rat.cast_le (K := ℝ) |>.mpr (h.trans hmono))
  rw [Rat.cast_div, Rat.cast_natCast, Rat.cast_natCast,
    ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_natCast,
    ENNReal.ofReal_natCast] at hr
  exact hr

/-- **The state function of `oodStep` is locally bounded**, with the uniform sampler and the error
`ENNReal.ofReal (P.collisionProbBound L)` at the challenge. -/
theorem oodStepKnowledgeStateFunction_locallyBounded [Fintype Chal] [Fintype Idx]
    (hP : P.CollisionBound) (L : ℕ) (hL : ∀ y, (candidates C k A (word y)).card ≤ L)
    (hidx : CoversIdx idx) :
    KnowledgeStateFunction.LocallyBoundedOfNodes
      (oodStepKnowledgeStateFunction P idx C A word keep hidx)
      ⟨uniformDraw (oodStepSpec F Chal idx.length)⟩
      (fun _ => ENNReal.ofReal (P.collisionProbBound L)) :=
  locallyBoundedOfNodes_badEventsKnowledgeStateFunction (oodStep (B := B) P idx) _ _
    (oodStepBadEvents P idx C A word) _
    (fun x => ⟨prob_oodStepBad_le P C A word hP L x.2 (hL x.2), fun _ _ _ => trivial⟩)
    fun x tr w _ hout => oodStep_knowledgeTerminal P idx C A word keep hidx x tr w hout

/-- **Round-by-round knowledge soundness of `oodStep`**, from `oodInRel` to `oodOutRel`, with the
uniform sampler and the error `ENNReal.ofReal (P.collisionProbBound L)`, that is
`choose L 2 * maxCollisions / |Chal|`, at the challenge. The collision bound of `P`, the bound `L`
on the candidate lists, and `CoversIdx idx` give the error. The extractor is the identity. -/
theorem oodStep_rbrKnowledgeSoundness [Fintype Chal] [Fintype Idx] (hP : P.CollisionBound)
    (L : ℕ) (hL : ∀ y, (candidates C k A (word y)).card ≤ L) (hidx : CoversIdx idx) :
    (oracleVerifier (oodStep (B := B) P idx)).rbrKnowledgeSoundnessOfNodes
      (oodInRel keep) (fun _ _ => oodOutRel C k A word keep)
      ⟨uniformDraw (oodStepSpec F Chal idx.length)⟩
      (fun _ => ENNReal.ofReal (P.collisionProbBound L)) :=
  oracleVerifier_rbrKnowledgeSoundness_of_badEvents _ _ _ _ _ (oodStepBadEvents P idx C A word)
    (fun _ _ w => w)
    (fun x => ⟨prob_oodStepBad_le P C A word hP L x.2 (hL x.2), fun _ _ _ => trivial⟩)
    fun x tr w _ hout => oodStep_knowledgeTerminal P idx C A word keep hidx x tr w hout

/-- **The state function of a later step is locally bounded**, with the uniform sampler and error
`0`: the step has no bad event. -/
theorem oodStepOutKnowledgeStateFunction_locallyBounded :
    KnowledgeStateFunction.LocallyBoundedOfNodes
      (oodStepOutKnowledgeStateFunction P idx C A word keep)
      ⟨uniformDraw (oodStepSpec F Chal idx.length)⟩ (fun _ => 0) :=
  locallyBoundedOfNodes_badEventsKnowledgeStateFunction (oodStep (B := B) P idx) _ _
    (fun _ => oodStepOutBadEvents (Chal := Chal) idx) _
    (fun _ => ⟨(prEvent_false _).le, fun _ _ _ => trivial⟩)
    fun x tr w _ hout => oodStepOut_knowledgeTerminal P idx C A word keep x tr w hout

/-- **A later step keeps `oodOutRel`, with error `0`.** After the first step of a sequence, the
output relation is already the input relation. The step has no bad event, so its error is `0`. The
extractor is the identity (`oodStepOutKnowledgeStateFunction`). -/
theorem oodStepOut_rbrKnowledgeSoundness :
    (oracleVerifier (oodStep (B := B) P idx)).rbrKnowledgeSoundnessOfNodes
      (oodOutRel C k A word keep) (fun _ _ => oodOutRel C k A word keep)
      ⟨uniformDraw (oodStepSpec F Chal idx.length)⟩ (fun _ => 0) :=
  (OracleVerifier.rbrKnowledgeSoundnessOfNodes_iff_exists_locallyBounded ..).mpr
    ⟨oodStepOutKnowledgeStateFunction P idx C A word keep,
      oodStepOutKnowledgeStateFunction_locallyBounded P idx C A word keep⟩

/-- **The state function of `oodStep` for a unique candidate is locally bounded**, with the uniform
sampler and the error `ENNReal.ofReal (P.collisionProbBound L)` at the challenge, the error of
`oodStepKnowledgeStateFunction_locallyBounded`. -/
theorem oodStepUniqueKnowledgeStateFunction_locallyBounded [Fintype Chal] [Fintype Idx]
    (hP : P.CollisionBound) (L : ℕ) (hL : ∀ y, (candidates C k A (word y)).card ≤ L)
    (hidx : CoversIdx idx) :
    KnowledgeStateFunction.LocallyBoundedOfNodes
      (oodStepUniqueKnowledgeStateFunction P idx C A word hidx)
      ⟨uniformDraw (oodStepSpec F Chal idx.length)⟩
      (fun _ => ENNReal.ofReal (P.collisionProbBound L)) := by
  exact oodStepKnowledgeStateFunction_locallyBounded P idx C A word
    (fun o m => m ∈ candidates C k A (word o)) hP L hL hidx

/-- **Round-by-round knowledge soundness of `oodStep` for a unique candidate.** The input
relation is `oodInRel` with `keep` the membership in the candidate list, and the output relation is
`UniqueCandidateRel`: the witness is the only candidate that satisfies the pending claims. The
sampler and the error are those of `oodStep_rbrKnowledgeSoundness`, and so is the extractor, the
identity. It is the existence of the named state function `oodStepUniqueKnowledgeStateFunction`,
locally bounded by `oodStepUniqueKnowledgeStateFunction_locallyBounded`
(`rbrKnowledgeSoundnessOfNodes_iff_exists_locallyBounded`). The state function is the restriction
of `oodStepKnowledgeStateFunction` to the first disjunct of `oodOutRel`, since a unique candidate
excludes `MultiCandidate`. -/
theorem oodStep_rbrKnowledgeSoundness_unique [Fintype Chal] [Fintype Idx]
    (hP : P.CollisionBound) (L : ℕ) (hL : ∀ y, (candidates C k A (word y)).card ≤ L)
    (hidx : CoversIdx idx) :
    (oracleVerifier (oodStep (B := B) P idx)).rbrKnowledgeSoundnessOfNodes
      (oodInRel fun o m => m ∈ candidates C k A (word o))
      (fun _ _ => UniqueCandidateRel C k A (fun y => word y.2) (fun y => y.1))
      ⟨uniformDraw (oodStepSpec F Chal idx.length)⟩
      (fun _ => ENNReal.ofReal (P.collisionProbBound L)) := by
  exact (OracleVerifier.rbrKnowledgeSoundnessOfNodes_iff_exists_locallyBounded ..).mpr
    ⟨oodStepUniqueKnowledgeStateFunction P idx C A word hidx,
      oodStepUniqueKnowledgeStateFunction_locallyBounded P idx C A word hP L hL hidx⟩

end Step

/-! ## One block of out-of-domain samples -/

section Block

variable (P : OutOfDomainSample F (k + c) Chal Idx) (s : ℕ) (idx : List Idx)
  (C : EvaluableCode F c ι) (A : ℕ) (word : B.Data → ι → Fin (2 ^ k) → F)
  (keep : B.Data → (Fin (2 ^ (k + c)) → F) → Prop)

/-- **The bad events of `oodBlock`**, at the input `x`. The challenge tuple `z` is bad when two
distinct candidates for the word agree on all weights of the block `P.block s` at `z`. -/
def oodBlockBadEvents (x : List (LinearClaim F (k + c)) × B.Data) :
    BadEventTree oracleRoles (oodBlockSpec F Chal s idx.length) :=
  .oracleChallenge (fun z => oodCollision (P.block s) (candidates C k A (word x.2)) z) fun _ =>
    .message fun _ => .done

/-- **The terminal condition of `oodBlock`.** The block analogue of `oodStep_knowledgeTerminal`,
with `oodBlockCollision_of_multiCandidate` for the second disjunct. -/
theorem oodBlock_knowledgeTerminal (hidx : CoversIdx idx)
    (x : List (LinearClaim F (k + c)) × B.Data)
    (tr : OracleTranscript (oodBlockSpec F Chal s idx.length)) (w : Fin (2 ^ (k + c)) → F)
    (hout : oodOutRel C k A word keep
      (((oodBlock (B := B) P s idx x.1).eval x.2 tr).2.1,
        ((oodBlock (B := B) P s idx x.1).eval x.2 tr).2.2) w) :
    oodInRel keep x w ∨ (oodBlockBadEvents P s idx C A word x).Occurs tr := by
  obtain ⟨z, ans, ⟨⟩⟩ := tr
  rw [eval_oodBlock] at hout
  rcases hout with ⟨⟨_, hc⟩, hk⟩ | hm
  · exact Or.inl ⟨hk, ((allHold_append _ _ _).mp hc).1⟩
  · exact Or.inr (Or.inl
      (oodBlockCollision_of_multiCandidate P s idx hidx C A word x.1 x.2 z ans hm))

/-- **The state function of `oodBlock`**, from `oodInRel` to `oodOutRel`: the bad-event state
function of `oodBlockBadEvents`, whose leaf is the identity. -/
def oodBlockKnowledgeStateFunction (hidx : CoversIdx idx) :
    (oracleVerifier (oodBlock (B := B) P s idx)).KnowledgeStateFunction
      (W := fun _ _ => Fin (2 ^ (k + c)) → F) (oodInRel keep)
      (fun _ _ => oodOutRel C k A word keep) :=
  badEventsKnowledgeStateFunction (oodBlock (B := B) P s idx) (oodInRel keep)
    (oodOutRel C k A word keep) (oodBlockBadEvents P s idx C A word) (fun _ _ w => w)
    fun x tr w _ hout => oodBlock_knowledgeTerminal P s idx C A word keep hidx x tr w hout

/-- **The extractor of `oodBlock` is the identity**: along every transcript it returns the output
witness. -/
theorem oodBlockKnowledgeStateFunction_extractAlong (hidx : CoversIdx idx)
    (x : List (LinearClaim F (k + c)) × B.Data)
    (tr : OracleTranscript (oodBlockSpec F Chal s idx.length)) (w : Fin (2 ^ (k + c)) → F) :
    (oodBlockKnowledgeStateFunction P s idx C A word keep hidx).extractAlong x tr w =
      some w := by
  unfold oodBlockKnowledgeStateFunction
  rw [badEventsKnowledgeStateFunction_extractAlong]

/-- **The state function of `oodBlock` for a unique candidate**, from `oodInRel` with `keep` the
membership in the candidate list to `UniqueCandidateRel`. It is `oodBlockKnowledgeStateFunction`
restricted to the output relation `UniqueCandidateRel`, which implies `oodOutRel`. -/
def oodBlockUniqueKnowledgeStateFunction (hidx : CoversIdx idx) :
    (oracleVerifier (oodBlock (B := B) P s idx)).KnowledgeStateFunction
      (W := fun _ _ => Fin (2 ^ (k + c)) → F)
      (oodInRel fun o m => m ∈ candidates C k A (word o))
      (fun _ _ => UniqueCandidateRel C k A (fun y => word y.2) (fun y => y.1)) :=
  restrictRelOut
    (oodBlockKnowledgeStateFunction P s idx C A word (fun o m => m ∈ candidates C k A (word o))
      hidx)
    fun _ _ _ _ h => Or.inl ⟨h.candidateRel, h.candidateRel.1⟩

/-- **The extractor of `oodBlock` for a unique candidate is the identity**: along every transcript
it returns the output witness. -/
theorem oodBlockUniqueKnowledgeStateFunction_extractAlong (hidx : CoversIdx idx)
    (x : List (LinearClaim F (k + c)) × B.Data)
    (tr : OracleTranscript (oodBlockSpec F Chal s idx.length)) (w : Fin (2 ^ (k + c)) → F) :
    (oodBlockUniqueKnowledgeStateFunction P s idx C A word hidx).extractAlong x tr w =
      some w := by
  exact oodBlockKnowledgeStateFunction_extractAlong P s idx C A word
    (fun o m => m ∈ candidates C k A (word o)) hidx x tr w

variable [SampleableType Chal]

/-- **The collision bound of a block.** Let `P` obey its collision bound, and let the candidate
list of every input have at most `L` members. A uniform tuple of challenges is a collision of the
block with probability at most `(P.block s).collisionProbBound L`
(`OutOfDomainSample.block_collisionBound`). -/
theorem prob_oodBlockBad_le [Fintype Chal] [Fintype Idx] (hP : P.CollisionBound) (L : ℕ)
    (o : B.Data) (hL : (candidates C k A (word o)).card ≤ L) :
    Pr{let z ← $ᵗ (Fin s → Chal)}[oodCollision (P.block s) (candidates C k A (word o)) z] ≤
      ENNReal.ofReal ((P.block s).collisionProbBound L) := by
  exact prob_oodStepBad_le (P.block s) C A word
    (OutOfDomainSample.block_collisionBound hP s) L o hL

/-- **The state function of `oodBlock` is locally bounded**, with the uniform sampler and the error
`ENNReal.ofReal ((P.block s).collisionProbBound L)` at the challenge tuple. -/
theorem oodBlockKnowledgeStateFunction_locallyBounded [Fintype Chal] [Fintype Idx]
    (hP : P.CollisionBound) (L : ℕ) (hL : ∀ y, (candidates C k A (word y)).card ≤ L)
    (hidx : CoversIdx idx) :
    KnowledgeStateFunction.LocallyBoundedOfNodes
      (oodBlockKnowledgeStateFunction P s idx C A word keep hidx)
      ⟨uniformDraw (oodBlockSpec F Chal s idx.length)⟩
      (fun _ => ENNReal.ofReal ((P.block s).collisionProbBound L)) :=
  locallyBoundedOfNodes_badEventsKnowledgeStateFunction (oodBlock (B := B) P s idx) _ _
    (oodBlockBadEvents P s idx C A word) _
    (fun x => ⟨prob_oodBlockBad_le P s C A word hP L x.2 (hL x.2), fun _ _ _ => trivial⟩)
    fun x tr w _ hout => oodBlock_knowledgeTerminal P s idx C A word keep hidx x tr w hout

/-- **Round-by-round knowledge soundness of `oodBlock`**, from `oodInRel` to `oodOutRel`, with the
uniform sampler and the error `ENNReal.ofReal ((P.block s).collisionProbBound L)` at the challenge
tuple, that is `choose L 2 * maxCollisions ^ s / |Chal| ^ s`. The collision bound of the block
comes from that of `P` (`OutOfDomainSample.block_collisionBound`). The extractor is the
identity. -/
theorem oodBlock_rbrKnowledgeSoundness [Fintype Chal] [Fintype Idx] (hP : P.CollisionBound)
    (L : ℕ) (hL : ∀ y, (candidates C k A (word y)).card ≤ L) (hidx : CoversIdx idx) :
    (oracleVerifier (oodBlock (B := B) P s idx)).rbrKnowledgeSoundnessOfNodes
      (oodInRel keep) (fun _ _ => oodOutRel C k A word keep)
      ⟨uniformDraw (oodBlockSpec F Chal s idx.length)⟩
      (fun _ => ENNReal.ofReal ((P.block s).collisionProbBound L)) :=
  oracleVerifier_rbrKnowledgeSoundness_of_badEvents _ _ _ _ _
    (oodBlockBadEvents P s idx C A word) (fun _ _ w => w)
    (fun x => ⟨prob_oodBlockBad_le P s C A word hP L x.2 (hL x.2), fun _ _ _ => trivial⟩)
    fun x tr w _ hout => oodBlock_knowledgeTerminal P s idx C A word keep hidx x tr w hout

/-- **The state function of `oodBlock` for a unique candidate is locally bounded**, with the
uniform sampler and the error `ENNReal.ofReal ((P.block s).collisionProbBound L)` at the challenge
tuple, the error of `oodBlockKnowledgeStateFunction_locallyBounded`. -/
theorem oodBlockUniqueKnowledgeStateFunction_locallyBounded [Fintype Chal] [Fintype Idx]
    (hP : P.CollisionBound) (L : ℕ) (hL : ∀ y, (candidates C k A (word y)).card ≤ L)
    (hidx : CoversIdx idx) :
    KnowledgeStateFunction.LocallyBoundedOfNodes
      (oodBlockUniqueKnowledgeStateFunction P s idx C A word hidx)
      ⟨uniformDraw (oodBlockSpec F Chal s idx.length)⟩
      (fun _ => ENNReal.ofReal ((P.block s).collisionProbBound L)) := by
  exact oodBlockKnowledgeStateFunction_locallyBounded P s idx C A word
    (fun o m => m ∈ candidates C k A (word o)) hP L hL hidx

/-- **Round-by-round knowledge soundness of `oodBlock` for a unique candidate.** The input
relation is `oodInRel` with `keep` the membership in the candidate list, and the output relation is
`UniqueCandidateRel`. The sampler and the error are those of `oodBlock_rbrKnowledgeSoundness`, and
so is the extractor, the identity. It is the existence of the named state function
`oodBlockUniqueKnowledgeStateFunction`, locally bounded by
`oodBlockUniqueKnowledgeStateFunction_locallyBounded`
(`rbrKnowledgeSoundnessOfNodes_iff_exists_locallyBounded`). -/
theorem oodBlock_rbrKnowledgeSoundness_unique [Fintype Chal] [Fintype Idx]
    (hP : P.CollisionBound) (L : ℕ) (hL : ∀ y, (candidates C k A (word y)).card ≤ L)
    (hidx : CoversIdx idx) :
    (oracleVerifier (oodBlock (B := B) P s idx)).rbrKnowledgeSoundnessOfNodes
      (oodInRel fun o m => m ∈ candidates C k A (word o))
      (fun _ _ => UniqueCandidateRel C k A (fun y => word y.2) (fun y => y.1))
      ⟨uniformDraw (oodBlockSpec F Chal s idx.length)⟩
      (fun _ => ENNReal.ofReal ((P.block s).collisionProbBound L)) := by
  exact (OracleVerifier.rbrKnowledgeSoundnessOfNodes_iff_exists_locallyBounded ..).mpr
    ⟨oodBlockUniqueKnowledgeStateFunction P s idx C A word hidx,
      oodBlockUniqueKnowledgeStateFunction_locallyBounded P s idx C A word hP L hL hidx⟩

end Block

/-! ## A sequence of out-of-domain steps -/

section Seq

variable (P : OutOfDomainSample F (k + c) Chal Idx) (idx : List Idx) (C : EvaluableCode F c ι)
  (A : ℕ) (word : B.Data → ι → Fin (2 ^ k) → F)
  (keep : B.Data → (Fin (2 ^ (k + c)) → F) → Prop)

/-- **The relation at boundary `i` of a sequence**: `oodInRel keep` at the start, `i = 0`, and
`oodOutRel` after the first step, `i ≠ 0`. -/
def oodSeqRel (i : ℕ) :
    List (LinearClaim F (k + c)) × B.Data → (Fin (2 ^ (k + c)) → F) → Prop :=
  if i = 0 then oodInRel keep else oodOutRel C k A word keep

/-- At boundary `0` the relation is `oodInRel`. -/
theorem oodSeqRel_of_eq_zero {i : ℕ} (hi : i = 0) :
    oodSeqRel C A word keep i = oodInRel keep := by
  simp [oodSeqRel, hi]

/-- At a boundary after the first step the relation is `oodOutRel`. -/
theorem oodSeqRel_of_ne_zero {i : ℕ} (hi : i ≠ 0) :
    oodSeqRel C A word keep i = oodOutRel C k A word keep := by
  simp [oodSeqRel, hi]

/-- **The state function of `oodSeq`**, from `oodInRel` to `oodOutRel`. It is
`Choreo.repeatUpKnowledgeStateFunction` of the steps, with the relation `oodSeqRel` at every
boundary. Step `0` has the state function `oodStepKnowledgeStateFunction`, from `oodInRel` to
`oodOutRel`, and every later step has `oodStepOutKnowledgeStateFunction`, from `oodOutRel` to
itself. The tail outputs the claims and has no bad event. The sequence needs `0 < s`: the tail goes
from `oodOutRel` to `oodOutRel`, which is the relation at boundary `s` only if `s ≠ 0`. -/
def oodSeqKnowledgeStateFunction (s : ℕ) (hs : 0 < s) (hidx : CoversIdx idx) :
    (oracleVerifier (oodSeq (B := B) P s idx)).KnowledgeStateFunction
      (W := fun _ _ => Fin (2 ^ (k + c)) → F) (oodInRel keep)
      (fun _ _ => oodOutRel C k A word keep) :=
  repeatUpKnowledgeStateFunction (T := fun _ => List (LinearClaim F (k + c)))
    (B := fun _ => B) (W := fun _ => Fin (2 ^ (k + c)) → F)
    (Wit := fun _ => Fin (2 ^ (k + c)) → F) (p := fun _ => oodStepSpec F Chal idx.length)
    (q := OracleProtocolSpec.done) (relOut := oodOutRel C k A word keep) s
    (fun _ => oodStep P idx) (oodSeq (B := B) P 0 idx) (oodSeqRel C A word keep)
    (fun i => by
      by_cases hi : (i : ℕ) = 0
      · rw [oodSeqRel_of_eq_zero C A word keep hi,
          oodSeqRel_of_ne_zero C A word keep (Nat.succ_ne_zero _)]
        exact oodStepKnowledgeStateFunction P idx C A word keep hidx
      · rw [oodSeqRel_of_ne_zero C A word keep hi,
          oodSeqRel_of_ne_zero C A word keep (Nat.succ_ne_zero _)]
        exact oodStepOutKnowledgeStateFunction P idx C A word keep)
    (by
      rw [oodSeqRel_of_ne_zero C A word keep hs.ne']
      exact badEventsKnowledgeStateFunction (oodSeq (B := B) P 0 idx) (oodOutRel C k A word keep)
        (oodOutRel C k A word keep)
        (fun _ => (.done : BadEventTree oracleRoles (oodSeqSpec F Chal 0 idx.length)))
        (fun _ _ w => w) fun _ _ _ _ h => Or.inl h)

/-- A loop of sampling steps passes the witness back unchanged if each step and the tail do. -/
private theorem extractAlong_repeatUp_oodStep (s : ℕ) {q : OracleProtocolSpec}
    (tail : Choreo.OracleScript (List (LinearClaim F (k + c))) B (List (LinearClaim F (k + c))) B
      q (Fin (2 ^ (k + c)) → F) (Fin (2 ^ (k + c)) → F))
    {Fbody : ∀ i : Fin s, (oracleVerifier (oodStep (B := B) P idx)).KnowledgeStateFunction
      (W := fun _ _ => Fin (2 ^ (k + c)) → F) (oodSeqRel C A word keep i)
      (fun _ _ => oodSeqRel C A word keep (i + 1))}
    {Ftail : (oracleVerifier tail).KnowledgeStateFunction
      (W := fun _ _ => Fin (2 ^ (k + c)) → F) (oodSeqRel C A word keep s)
      (fun _ _ => oodOutRel C k A word keep)}
    (hbody : ∀ i x tr w, (Fbody i).extractAlong x tr w = some w)
    (htail : ∀ x tr w, Ftail.extractAlong x tr w = some w)
    (x : List (LinearClaim F (k + c)) × B.Data)
    (tr : OracleTranscript (repeatProtocolSpec (fun _ => oodStepSpec F Chal idx.length) s q))
    (w : Fin (2 ^ (k + c)) → F) :
    (repeatUpKnowledgeStateFunction (T := fun _ => List (LinearClaim F (k + c)))
      (B := fun _ => B) (W := fun _ => Fin (2 ^ (k + c)) → F)
      (Wit := fun _ => Fin (2 ^ (k + c)) → F) (p := fun _ => oodStepSpec F Chal idx.length)
      s (fun _ => oodStep P idx) tail (oodSeqRel C A word keep) Fbody Ftail).extractAlong x tr w =
      some w := by
  induction s generalizing q with
  | zero => exact htail x tr w
  | succ s ih =>
    refine ih (protocol
      input y
      run oodStep P idx
      run tail)
      (Ftail := bindKnowledgeStateFunction _ _ (Fbody (Fin.last s)) Ftail)
      (fun i => hbody i.castSucc) ?_ tr
    rintro y ⟨z, ans, rest⟩ m
    refine (bindKnowledgeStateFunction_extractAlong _ _ (Fbody (Fin.last s)) Ftail y
      ⟨z, ans, ⟨⟩⟩ rest m).trans ?_
    rw [htail, Option.bind_some]
    exact hbody _ _ _ _

/-- **The extractor of `oodSeq` is the identity**: along every transcript it returns the output
witness, since every step passes the witness back unchanged. -/
theorem oodSeqKnowledgeStateFunction_extractAlong (s : ℕ) (hs : 0 < s) (hidx : CoversIdx idx)
    (x : List (LinearClaim F (k + c)) × B.Data)
    (tr : OracleTranscript (oodSeqSpec F Chal s idx.length)) (w : Fin (2 ^ (k + c)) → F) :
    (oodSeqKnowledgeStateFunction P idx C A word keep s hs hidx).extractAlong x tr w = some w := by
  obtain _ | s := s
  · exact (Nat.lt_irrefl 0 hs).elim
  unfold oodSeqKnowledgeStateFunction
  refine extractAlong_repeatUp_oodStep P idx C A word keep (s + 1)
    (oodSeq (B := B) P 0 idx) ?_ ?_ x tr w
  · rintro ⟨_ | i, hi⟩ y t m
    · exact oodStepKnowledgeStateFunction_extractAlong P idx C A word keep hidx y t m
    · exact oodStepOutKnowledgeStateFunction_extractAlong P idx C A word keep y t m
  · intro y t m
    exact badEventsKnowledgeStateFunction_extractAlong (oodSeq (B := B) P 0 idx)
      (oodOutRel C k A word keep) (oodOutRel C k A word keep)
      (fun _ => (.done : BadEventTree oracleRoles (oodSeqSpec F Chal 0 idx.length)))
      (fun _ _ w => w) (fun _ _ _ _ h => Or.inl h) y t m

/-- **The state function of `oodSeq` for a unique candidate**, from `oodInRel` with `keep` the
membership in the candidate list to `UniqueCandidateRel`, for every number of steps `s`.

With `s = 0` the stage outputs its input claims unchanged. The state function is
`badEventsKnowledgeStateFunction` with the bad event `.done` and the identity leaf: a unique
candidate that satisfies the claims is a candidate that satisfies them, which is `oodInRel`
(`UniqueCandidateRel.candidateRel`). With `s + 1` steps it is `oodSeqKnowledgeStateFunction`
restricted to the output relation `UniqueCandidateRel`, which implies `oodOutRel`. -/
def oodSeqUniqueKnowledgeStateFunction (s : ℕ) (hidx : CoversIdx idx) :
    (oracleVerifier (oodSeq (B := B) P s idx)).KnowledgeStateFunction
      (W := fun _ _ => Fin (2 ^ (k + c)) → F)
      (oodInRel fun o m => m ∈ candidates C k A (word o))
      (fun _ _ => UniqueCandidateRel C k A (fun y => word y.2) (fun y => y.1)) :=
  match s with
  | 0 =>
    badEventsKnowledgeStateFunction (oodSeq (B := B) P 0 idx)
      (oodInRel fun o m => m ∈ candidates C k A (word o))
      (UniqueCandidateRel C k A (fun y => word y.2) (fun y => y.1))
      (fun _ => (.done : BadEventTree oracleRoles (oodSeqSpec F Chal 0 idx.length)))
      (fun _ _ w => w) fun _ _ _ _ h => Or.inl h.candidateRel
  | s + 1 =>
    restrictRelOut
      (oodSeqKnowledgeStateFunction P idx C A word (fun o m => m ∈ candidates C k A (word o))
        (s + 1) (Nat.succ_pos s) hidx)
      fun _ _ _ _ h => Or.inl ⟨h.candidateRel, h.candidateRel.1⟩

/-- **The extractor of `oodSeq` for a unique candidate is the identity**: along every transcript it
returns the output witness, for every number of steps `s`. -/
theorem oodSeqUniqueKnowledgeStateFunction_extractAlong (s : ℕ) (hidx : CoversIdx idx)
    (x : List (LinearClaim F (k + c)) × B.Data)
    (tr : OracleTranscript (oodSeqSpec F Chal s idx.length)) (w : Fin (2 ^ (k + c)) → F) :
    (oodSeqUniqueKnowledgeStateFunction P idx C A word s hidx).extractAlong x tr w =
      some w := by
  cases s with
  | zero =>
    erw [oodSeqUniqueKnowledgeStateFunction, badEventsKnowledgeStateFunction_extractAlong]
  | succ s =>
    exact oodSeqKnowledgeStateFunction_extractAlong P idx C A word
      (fun o m => m ∈ candidates C k A (word o)) (s + 1) (Nat.succ_pos s) hidx x tr w

variable [SampleableType Chal]

/-- **The errors of `oodSeq`**: the error `e` at the challenge of step `0` of the loop, and `0` at
the challenges of the other steps. -/
def oodSeqError (s : ℕ) (e : ℝ≥0∞) :
    ChallengeNode oracleRoles (oodSeqSpec F Chal s idx.length) → ℝ≥0∞ :=
  repeatNodes (M := fun _ => ℝ≥0∞) s OracleProtocolSpec.done
    (fun i _ => if (i : ℕ) = 0 then e else 0) fun _ => 0

/-- **The state function of `oodSeq` is locally bounded**, with the uniform sampler. Step `0` of the
loop has the collision error `ENNReal.ofReal (P.collisionProbBound L)` at its challenge, and the
later steps have error `0` (`oodSeqError`). The proof uses
`Choreo.locallyBoundedOfNodes_repeatUpKnowledgeStateFunction_uniform` with
`oodStepKnowledgeStateFunction_locallyBounded` for step `0` and
`oodStepOutKnowledgeStateFunction_locallyBounded` for the later steps. -/
theorem oodSeqKnowledgeStateFunction_locallyBounded [Fintype Chal] [Fintype Idx]
    (hP : P.CollisionBound) (s : ℕ) (hs : 0 < s) (L : ℕ)
    (hL : ∀ y, (candidates C k A (word y)).card ≤ L) (hidx : CoversIdx idx) :
    KnowledgeStateFunction.LocallyBoundedOfNodes
      (oodSeqKnowledgeStateFunction P idx C A word keep s hs hidx)
      ⟨uniformDraw (oodSeqSpec F Chal s idx.length)⟩
      (oodSeqError idx s (ENNReal.ofReal (P.collisionProbBound L))) := by
  obtain _ | s := s
  · exact (Nat.lt_irrefl 0 hs).elim
  unfold oodSeqKnowledgeStateFunction oodSeqError
  refine locallyBoundedOfNodes_repeatUpKnowledgeStateFunction_uniform
    (T := fun _ => List (LinearClaim F (k + c))) (B := fun _ => B)
    (W := fun _ => Fin (2 ^ (k + c)) → F) (Wit := fun _ => Fin (2 ^ (k + c)) → F)
    (p := fun _ => oodStepSpec F Chal idx.length) (q := OracleProtocolSpec.done) (s + 1)
    (fun _ => oodStep P idx) (oodSeq (B := B) P 0 idx) (oodSeqRel C A word keep)
    (fun i _ => if (i : ℕ) = 0 then ENNReal.ofReal (P.collisionProbBound L) else 0) ?_ ?_
  · rintro ⟨_ | i, hi⟩
    · exact oodStepKnowledgeStateFunction_locallyBounded P idx C A word keep hP L hL hidx
    · exact oodStepOutKnowledgeStateFunction_locallyBounded P idx C A word keep
  · exact locallyBoundedOfNodes_badEventsKnowledgeStateFunction (oodSeq (B := B) P 0 idx)
      (oodOutRel C k A word keep) (oodOutRel C k A word keep)
      (fun _ => (.done : BadEventTree oracleRoles (oodSeqSpec F Chal 0 idx.length)))
      (fun _ _ w => w) (fun _ => trivial) (fun _ _ _ _ h => Or.inl h)

/-- **Round-by-round knowledge soundness of `oodSeq`**, from `oodInRel` to `oodOutRel`, with the
uniform sampler. Step `0` of the loop has the collision error
`ENNReal.ofReal (P.collisionProbBound L)` at its challenge, and the later steps have error `0`
(`oodSeqError`). It follows from the named state function `oodSeqKnowledgeStateFunction` and its
local bound `oodSeqKnowledgeStateFunction_locallyBounded`.

The loop must have a step, `0 < s`. Extraction needs `oodInRel` from `oodOutRel`. A loop of no
steps outputs its input claims, and then the `MultiCandidate` disjunct of `oodOutRel` can hold
for every witness while `oodInRel` fails: two candidates can satisfy the input claims, and `keep`
can fail on every message. The protocol has no challenge at which to charge this event, so no
error bound covers it. -/
theorem oodSeq_rbrKnowledgeSoundness [Fintype Chal] [Fintype Idx] (hP : P.CollisionBound)
    (s : ℕ) (hs : 0 < s) (L : ℕ) (hL : ∀ y, (candidates C k A (word y)).card ≤ L)
    (hidx : CoversIdx idx) :
    (oracleVerifier (oodSeq (B := B) P s idx)).rbrKnowledgeSoundnessOfNodes
      (oodInRel keep) (fun _ _ => oodOutRel C k A word keep)
      ⟨uniformDraw (oodSeqSpec F Chal s idx.length)⟩
      (oodSeqError idx s (ENNReal.ofReal (P.collisionProbBound L))) :=
  (OracleVerifier.rbrKnowledgeSoundnessOfNodes_iff_exists_locallyBounded ..).mpr
    ⟨oodSeqKnowledgeStateFunction P idx C A word keep s hs hidx,
      oodSeqKnowledgeStateFunction_locallyBounded P idx C A word keep hP s hs L hL hidx⟩

/-- **The state function of `oodSeq` for a unique candidate is locally bounded**, with the uniform
sampler and the error of `oodSeqKnowledgeStateFunction_locallyBounded`, for every number of steps
`s`: the error `ENNReal.ofReal (P.collisionProbBound L)` at the challenge of step `0`, and `0` at
the others (`oodSeqError`). With `s = 0` the protocol has no challenge. -/
theorem oodSeqUniqueKnowledgeStateFunction_locallyBounded [Fintype Chal] [Fintype Idx]
    (hP : P.CollisionBound) (s : ℕ) (L : ℕ) (hL : ∀ y, (candidates C k A (word y)).card ≤ L)
    (hidx : CoversIdx idx) :
    KnowledgeStateFunction.LocallyBoundedOfNodes
      (oodSeqUniqueKnowledgeStateFunction P idx C A word s hidx)
      ⟨uniformDraw (oodSeqSpec F Chal s idx.length)⟩
      (oodSeqError idx s (ENNReal.ofReal (P.collisionProbBound L))) := by
  cases s with
  | zero =>
    rw [oodSeqUniqueKnowledgeStateFunction]
    exact locallyBoundedOfNodes_badEventsKnowledgeStateFunction (oodSeq (B := B) P 0 idx) _ _
      (fun _ => (.done : BadEventTree oracleRoles (oodSeqSpec F Chal 0 idx.length))) _
      (fun _ => trivial) _
  | succ s =>
    exact oodSeqKnowledgeStateFunction_locallyBounded P idx C A word
      (fun o m => m ∈ candidates C k A (word o)) hP (s + 1) (Nat.succ_pos s) L hL hidx

/-- **Round-by-round knowledge soundness of `oodSeq` for a unique candidate.** The input relation
is `oodInRel` with `keep` the membership in the candidate list, and the output relation is
`UniqueCandidateRel`. The sampler and the error are those of `oodSeq_rbrKnowledgeSoundness`
(`oodSeqError`). The extractor is the identity. It is the existence of the named state function
`oodSeqUniqueKnowledgeStateFunction`, locally bounded by
`oodSeqUniqueKnowledgeStateFunction_locallyBounded`
(`rbrKnowledgeSoundnessOfNodes_iff_exists_locallyBounded`).

The statement holds for every `s`, including `s = 0`. For `s > 0` it restricts
`oodSeq_rbrKnowledgeSoundness` to the first disjunct of `oodOutRel`, with the same named state
function `oodSeqKnowledgeStateFunction`. With `s = 0` the stage outputs its input claims
unchanged, so a unique candidate that satisfies them is already a candidate that satisfies the
input relation. The identity extractor works with error `0`: the state function is
`badEventsKnowledgeStateFunction` with the bad event `.done`, the identity leaf, and the first
projection of the output relation as the terminal proof. -/
theorem oodSeq_rbrKnowledgeSoundness_unique [Fintype Chal] [Fintype Idx]
    (hP : P.CollisionBound) (s : ℕ) (L : ℕ) (hL : ∀ y, (candidates C k A (word y)).card ≤ L)
    (hidx : CoversIdx idx) :
    (oracleVerifier (oodSeq (B := B) P s idx)).rbrKnowledgeSoundnessOfNodes
      (oodInRel fun o m => m ∈ candidates C k A (word o))
      (fun _ _ => UniqueCandidateRel C k A (fun y => word y.2) (fun y => y.1))
      ⟨uniformDraw (oodSeqSpec F Chal s idx.length)⟩
      (oodSeqError idx s (ENNReal.ofReal (P.collisionProbBound L))) := by
  exact (OracleVerifier.rbrKnowledgeSoundnessOfNodes_iff_exists_locallyBounded ..).mpr
    ⟨oodSeqUniqueKnowledgeStateFunction P idx C A word s hidx,
      oodSeqUniqueKnowledgeStateFunction_locallyBounded P idx C A word hP s L hL hidx⟩

end Seq

end Whir
