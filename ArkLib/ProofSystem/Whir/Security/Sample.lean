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

An out-of-domain sample turns a list of candidates into one candidate. The verifier draws a
challenge `z`, the prover announces the answers at `z`, and the answers become pending claims. Two
distinct candidates both satisfy the new claims only if they agree on all the weights at `z`
(`AgreeOnWeights`), and a collision bound (`OutOfDomainSample.CollisionBound`) makes that rare.

This module proves round-by-round knowledge soundness of the three sampling stages `oodStep`,
`oodBlock` and `oodSeq` (`Stage/Sample.lean`), with one bad event at each challenge: two distinct
candidates of the word of the input agree on all weights at `z`. The input relation is
`CandidateRel` and the output relation is `UniqueCandidateRel`. The extractor is the identity,
since the stages keep the prover's message.

The word is read from the oracle data by an accessor `word : B.Data → ι → Fin (2 ^ k) → F`, not by
a fixed slot, so the same lemma serves the old word of a level, and the new word that the commit
stage adds.

## Main definitions

* `Whir.oodCandidateRel`, `Whir.oodUniqueCandidateRel`: the input and output relations of the
  sampling stages.
* `Whir.oodCollision`: two distinct members of a list agree on all weights at `z`.
* `Whir.oodStepBadEvents`, `Whir.oodBlockBadEvents`: the bad event at the challenge of a step and
  of a block.
* `Whir.oodStepKnowledgeStateFunction`, `Whir.oodBlockKnowledgeStateFunction`: the named
  bad-event state functions.

## Main statements

* `Whir.prob_oodStepBad_le`, `Whir.prob_oodBlockBad_le`: the collision bound
  `OutOfDomainSample.collisionProbBound` for a uniform challenge.
* `Whir.oodStep_unique_of_not_collision`, `Whir.oodBlock_unique_of_not_collision`: if the
  challenge is not a collision, every candidate that satisfies the new claims is the only one.
* `Whir.oodStep_rbrKnowledgeSoundness`, `Whir.oodBlock_rbrKnowledgeSoundness`,
  `Whir.oodSeq_rbrKnowledgeSoundness`: round-by-round knowledge soundness of the stages.

## Implementation notes

* **The terminal condition is immediate.** The framework asks that a valid output witness give an
  input witness or a bad event (`Choreo.badEventsKnowledgeStateFunction`). `UniqueCandidateRel` is
  `CandidateRel` and one more clause, and the claims of the input are among those of the output,
  so the input relation holds at the output witness with no bad event. The bad event and its
  bound record where the uniqueness comes from, and `oodStep_unique_of_not_collision` is the
  converse that uses them: with no collision at `z`, every candidate of the output claims is
  unique.
* **The word does not depend on the statement.** The accessor `word : B.Data → …` reads the oracle
  data only. The stages pass the oracles through, so the same word is read before and after the
  stage.
* **One loop of steps.** `oodSeq` is a loop of `oodStep`. Uniqueness does not pass backward from
  the claims of a later step to those of an earlier step (a candidate of the earlier claims need
  not satisfy the later claims). The proof composes steps that keep `CandidateRel` through
  `Choreo.rbrKnowledgeSoundness_repeatUp_uniform` and ends with a script that outputs
  `UniqueCandidateRel`. Step `0` has the collision bad event and the other steps have none (error
  `0`): one collision-free challenge makes the candidate unique, and further claims keep it unique
  (`oodUniqueCandidateRel_append`). `oodStep_cand_rbrKnowledgeSoundness` is the step lemma with
  any bad event, from `oodCandidateRel` to itself.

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

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {ι : Type} [Fintype ι] {c k : ℕ}
  {Chal Idx : Type} {B : OracleBundle}

/-! ## Relations and collisions -/

/-- **The input relation of a sampling stage.** The message is a candidate of threshold `A` for the
word that `word` reads from the oracle data, and every pending claim holds on it. -/
abbrev oodCandidateRel (C : EvaluableCode F c ι) (k A : ℕ) (word : B.Data → ι → Fin (2 ^ k) → F) :
    List (LinearClaim F (k + c)) × B.Data → (Fin (2 ^ (k + c)) → F) → Prop :=
  CandidateRel C k A (fun x => word x.2) (fun x => x.1)

/-- **The output relation of a sampling stage.** The message is the only candidate of threshold `A`
for the word that satisfies the pending claims. -/
abbrev oodUniqueCandidateRel (C : EvaluableCode F c ι) (k A : ℕ)
    (word : B.Data → ι → Fin (2 ^ k) → F) :
    List (LinearClaim F (k + c)) × B.Data → (Fin (2 ^ (k + c)) → F) → Prop :=
  UniqueCandidateRel C k A (fun x => word x.2) (fun x => x.1)

/-- **A collision at `z`.** Two distinct members of the list `L` agree on all weights that the
challenge `z` selects. -/
def oodCollision {Chal' Idx' : Type} (P : OutOfDomainSample F (k + c) Chal' Idx')
    (L : Finset (Fin (2 ^ (k + c)) → F)) (z : Chal') : Prop :=
  ∃ m ∈ L, ∃ m' ∈ L, m ≠ m' ∧ AgreeOnWeights (P.weights z) m m'

/-! ## One out-of-domain step -/

section Step

variable (P : OutOfDomainSample F (k + c) Chal Idx) (idx : List Idx) (C : EvaluableCode F c ι)
  (A : ℕ) (word : B.Data → ι → Fin (2 ^ k) → F)

/-- **The bad events of `oodStep`**, at the input `x`. The challenge `z` is bad when two distinct
candidates for the word agree on all weights at `z`. The answer has no event. -/
def oodStepBadEvents (x : List (LinearClaim F (k + c)) × B.Data) :
    BadEventTree oracleRoles (oodStepSpec F Chal idx.length) :=
  .oracleChallenge (fun z => oodCollision P (candidates C k A (word x.2)) z) fun _ =>
    .message fun _ => .done

/-- **The terminal condition of `oodStep`.** A valid output witness is a valid input witness. The
output relation is the input relation and uniqueness, and the claims of the input are among the
output claims. -/
theorem oodStep_knowledgeTerminal (x : List (LinearClaim F (k + c)) × B.Data)
    (tr : OracleTranscript (oodStepSpec F Chal idx.length)) (w : Fin (2 ^ (k + c)) → F)
    (hout : oodUniqueCandidateRel C k A word
      (((oodStep (B := B) P idx x.1).eval x.2 tr).2.1,
        ((oodStep (B := B) P idx x.1).eval x.2 tr).2.2) w) :
    oodCandidateRel C k A word x w ∨ (oodStepBadEvents P idx C A word x).Occurs tr := by
  obtain ⟨z, ans, ⟨⟩⟩ := tr
  exact Or.inl ⟨hout.1.1, ((allHold_append _ _ _).1 hout.1.2).1⟩

/-- **The state function of `oodStep`**, from `oodCandidateRel` to `oodUniqueCandidateRel`: the
bad-event state function of `oodStepBadEvents`, whose leaf is the identity. -/
def oodStepKnowledgeStateFunction :
    (oracleVerifier (oodStep (B := B) P idx)).KnowledgeStateFunction
      (W := fun _ _ => Fin (2 ^ (k + c)) → F) (oodCandidateRel C k A word)
      (fun _ _ => oodUniqueCandidateRel C k A word) :=
  badEventsKnowledgeStateFunction (oodStep (B := B) P idx) (oodCandidateRel C k A word)
    (oodUniqueCandidateRel C k A word) (oodStepBadEvents P idx C A word) (fun _ _ w => w)
    fun x tr w _ hout => oodStep_knowledgeTerminal P idx C A word x tr w hout

/-- **The extractor of `oodStep` is the identity**: along every transcript it returns the output
witness. -/
theorem oodStepKnowledgeStateFunction_extractAlong (x : List (LinearClaim F (k + c)) × B.Data)
    (tr : OracleTranscript (oodStepSpec F Chal idx.length)) (w : Fin (2 ^ (k + c)) → F) :
    (oodStepKnowledgeStateFunction P idx C A word).extractAlong x tr w = some w := by
  sorry

variable [SampleableType Chal]

/-- **The collision bound of a step.** Let `P` obey its collision bound, and let the candidate list
of every input have at most `L` members. A uniform challenge is a collision with probability at
most `P.collisionProbBound L`, that is `choose L 2 * maxCollisions / |Chal|`
(`OutOfDomainSample.CollisionBound.collision_prob_le`). -/
theorem prob_oodStepBad_le [Fintype Chal] [Fintype Idx] (hP : P.CollisionBound) (L : ℕ)
    (o : B.Data) (hL : (candidates C k A (word o)).card ≤ L) :
    Pr{let z ← $ᵗ Chal}[oodCollision P (candidates C k A (word o)) z] ≤
      ENNReal.ofReal (P.collisionProbBound L) := by
  sorry

/-- **The state function of `oodStep` is locally bounded**, with the uniform sampler and the error
`ENNReal.ofReal (P.collisionProbBound L)` at the challenge. -/
theorem oodStepKnowledgeStateFunction_locallyBounded [Fintype Chal] [Fintype Idx]
    (hP : P.CollisionBound) (L : ℕ) (hL : ∀ y, (candidates C k A (word y)).card ≤ L) :
    KnowledgeStateFunction.LocallyBoundedOfNodes (oodStepKnowledgeStateFunction P idx C A word)
      ⟨uniformDraw (oodStepSpec F Chal idx.length)⟩
      (fun _ => ENNReal.ofReal (P.collisionProbBound L)) :=
  locallyBoundedOfNodes_badEventsKnowledgeStateFunction (oodStep (B := B) P idx) _ _
    (oodStepBadEvents P idx C A word) _
    (fun x => ⟨prob_oodStepBad_le P C A word hP L x.2 (hL x.2), fun _ _ _ => trivial⟩)
    fun x tr w _ hout => oodStep_knowledgeTerminal P idx C A word x tr w hout

/-- **Round-by-round knowledge soundness of `oodStep`**, from `oodCandidateRel` to
`oodUniqueCandidateRel`, with the uniform sampler and the error
`ENNReal.ofReal (P.collisionProbBound L)`, that is `choose L 2 * maxCollisions / |Chal|`, at the
challenge. The collision bound of `P` and the bound `L` on the candidate lists give the error. The
extractor is the identity. -/
theorem oodStep_rbrKnowledgeSoundness [Fintype Chal] [Fintype Idx]
    (hP : P.CollisionBound) (L : ℕ) (hL : ∀ y, (candidates C k A (word y)).card ≤ L) :
    (oracleVerifier (oodStep (B := B) P idx)).rbrKnowledgeSoundnessOfNodes
      (oodCandidateRel C k A word) (fun _ _ => oodUniqueCandidateRel C k A word)
      ⟨uniformDraw (oodStepSpec F Chal idx.length)⟩
      (fun _ => ENNReal.ofReal (P.collisionProbBound L)) :=
  oracleVerifier_rbrKnowledgeSoundness_of_badEvents _ _ _ _ _ (oodStepBadEvents P idx C A word)
    (fun _ _ w => w)
    (fun x => ⟨prob_oodStepBad_le P C A word hP L x.2 (hL x.2), fun _ _ _ => trivial⟩)
    fun x tr w _ hout => oodStep_knowledgeTerminal P idx C A word x tr w hout

/-- **A step that keeps `oodCandidateRel`, with any bad event.** For every event `bad` on the
challenge with probability at most `e`, the step is round-by-round knowledge sound from
`oodCandidateRel` to itself with error `e`. The terminal condition holds with no bad event, since
every claim of the input is a claim of the output. `oodSeq_rbrKnowledgeSoundness` uses this with
the collision event for the first step and with `False` for the others. -/
theorem oodStep_cand_rbrKnowledgeSoundness (bad : Chal → Prop) (e : ℝ≥0∞)
    (hbad : Pr{let z ← $ᵗ Chal}[bad z] ≤ e) :
    (oracleVerifier (oodStep (B := B) P idx)).rbrKnowledgeSoundnessOfNodes
      (oodCandidateRel C k A word) (fun _ _ => oodCandidateRel C k A word)
      ⟨uniformDraw (oodStepSpec F Chal idx.length)⟩ (fun _ => e) :=
  oracleVerifier_rbrKnowledgeSoundness_of_badEvents _ _ _ _ _
    (fun _ => .oracleChallenge bad fun _ => .message fun _ => .done) (fun _ _ w => w)
    (fun _ => ⟨hbad, fun _ _ _ => trivial⟩)
    fun x tr w _ hout => by
      obtain ⟨z, ans, ⟨⟩⟩ := tr
      exact Or.inl ⟨hout.1, ((allHold_append _ _ _).1 hout.2).1⟩

end Step

/-- **No collision gives uniqueness, for a step.** Let `idx` cover all answer indices. Suppose no
two distinct candidates for the word agree on all weights at `z`. Then every candidate that
satisfies the claims of the input and the claims of the answer `ans` at `z` is the only one. Two
such candidates have the answers `ans` on the weights of `idx`, so they agree on all weights at
`z` (`agreeOnWeights_iff_oodAnswer`). -/
theorem oodStep_unique_of_not_collision (P : OutOfDomainSample F (k + c) Chal Idx)
    (idx : List Idx) (hidx : CoversIdx idx) (C : EvaluableCode F c ι) (A : ℕ)
    (word : B.Data → ι → Fin (2 ^ k) → F) (cls : List (LinearClaim F (k + c))) (o : B.Data)
    (z : Chal) (ans : Fin idx.length → F)
    (hz : ¬ oodCollision P (candidates C k A (word o)) z) (m : Fin (2 ^ (k + c)) → F)
    (hm : oodCandidateRel C k A word (cls ++ oodClaims P idx z ans, o) m) :
    oodUniqueCandidateRel C k A word (cls ++ oodClaims P idx z ans, o) m := by
  sorry

/-! ## One block of out-of-domain samples -/

section Block

variable (P : OutOfDomainSample F (k + c) Chal Idx) (s : ℕ) (idx : List Idx)
  (C : EvaluableCode F c ι) (A : ℕ) (word : B.Data → ι → Fin (2 ^ k) → F)

/-- **The bad events of `oodBlock`**, at the input `x`. The challenge tuple `z` is bad when two
distinct candidates for the word agree on all weights of the block `P.block s` at `z`. -/
def oodBlockBadEvents (x : List (LinearClaim F (k + c)) × B.Data) :
    BadEventTree oracleRoles (oodBlockSpec F Chal s idx.length) :=
  .oracleChallenge (fun z => oodCollision (P.block s) (candidates C k A (word x.2)) z) fun _ =>
    .message fun _ => .done

/-- **The terminal condition of `oodBlock`.** A valid output witness is a valid input witness, for
the reason of `oodStep_knowledgeTerminal`. -/
theorem oodBlock_knowledgeTerminal (x : List (LinearClaim F (k + c)) × B.Data)
    (tr : OracleTranscript (oodBlockSpec F Chal s idx.length)) (w : Fin (2 ^ (k + c)) → F)
    (hout : oodUniqueCandidateRel C k A word
      (((oodBlock (B := B) P s idx x.1).eval x.2 tr).2.1,
        ((oodBlock (B := B) P s idx x.1).eval x.2 tr).2.2) w) :
    oodCandidateRel C k A word x w ∨ (oodBlockBadEvents P s idx C A word x).Occurs tr := by
  obtain ⟨z, ans, ⟨⟩⟩ := tr
  exact Or.inl ⟨hout.1.1, ((allHold_append _ _ _).1 hout.1.2).1⟩

/-- **The state function of `oodBlock`**, from `oodCandidateRel` to `oodUniqueCandidateRel`: the
bad-event state function of `oodBlockBadEvents`, whose leaf is the identity. -/
def oodBlockKnowledgeStateFunction :
    (oracleVerifier (oodBlock (B := B) P s idx)).KnowledgeStateFunction
      (W := fun _ _ => Fin (2 ^ (k + c)) → F) (oodCandidateRel C k A word)
      (fun _ _ => oodUniqueCandidateRel C k A word) :=
  badEventsKnowledgeStateFunction (oodBlock (B := B) P s idx) (oodCandidateRel C k A word)
    (oodUniqueCandidateRel C k A word) (oodBlockBadEvents P s idx C A word) (fun _ _ w => w)
    fun x tr w _ hout => oodBlock_knowledgeTerminal P s idx C A word x tr w hout

/-- **The extractor of `oodBlock` is the identity**: along every transcript it returns the output
witness. -/
theorem oodBlockKnowledgeStateFunction_extractAlong (x : List (LinearClaim F (k + c)) × B.Data)
    (tr : OracleTranscript (oodBlockSpec F Chal s idx.length)) (w : Fin (2 ^ (k + c)) → F) :
    (oodBlockKnowledgeStateFunction P s idx C A word).extractAlong x tr w = some w := by
  sorry

variable [SampleableType Chal]

/-- **The collision bound of a block.** Let `P` obey its collision bound, and let the candidate
list of every input have at most `L` members. A uniform tuple of challenges is a collision of the
block with probability at most `(P.block s).collisionProbBound L`
(`OutOfDomainSample.block_collisionBound`). -/
theorem prob_oodBlockBad_le [Fintype Chal] [Fintype Idx] (hP : P.CollisionBound) (L : ℕ)
    (o : B.Data) (hL : (candidates C k A (word o)).card ≤ L) :
    Pr{let z ← $ᵗ (Fin s → Chal)}[oodCollision (P.block s) (candidates C k A (word o)) z] ≤
      ENNReal.ofReal ((P.block s).collisionProbBound L) := by
  sorry

/-- **The state function of `oodBlock` is locally bounded**, with the uniform sampler and the error
`ENNReal.ofReal ((P.block s).collisionProbBound L)` at the challenge tuple. -/
theorem oodBlockKnowledgeStateFunction_locallyBounded [Fintype Chal] [Fintype Idx]
    (hP : P.CollisionBound) (L : ℕ) (hL : ∀ y, (candidates C k A (word y)).card ≤ L) :
    KnowledgeStateFunction.LocallyBoundedOfNodes
      (oodBlockKnowledgeStateFunction P s idx C A word)
      ⟨uniformDraw (oodBlockSpec F Chal s idx.length)⟩
      (fun _ => ENNReal.ofReal ((P.block s).collisionProbBound L)) :=
  locallyBoundedOfNodes_badEventsKnowledgeStateFunction (oodBlock (B := B) P s idx) _ _
    (oodBlockBadEvents P s idx C A word) _
    (fun x => ⟨prob_oodBlockBad_le P s C A word hP L x.2 (hL x.2), fun _ _ _ => trivial⟩)
    fun x tr w _ hout => oodBlock_knowledgeTerminal P s idx C A word x tr w hout

/-- **Round-by-round knowledge soundness of `oodBlock`**, from `oodCandidateRel` to
`oodUniqueCandidateRel`, with the uniform sampler and the error
`ENNReal.ofReal ((P.block s).collisionProbBound L)` at the challenge tuple, that is
`choose L 2 * maxCollisions ^ s / |Chal| ^ s`. The collision bound of the block comes from that of
`P` (`OutOfDomainSample.block_collisionBound`). The extractor is the identity. -/
theorem oodBlock_rbrKnowledgeSoundness [Fintype Chal] [Fintype Idx]
    (hP : P.CollisionBound) (L : ℕ) (hL : ∀ y, (candidates C k A (word y)).card ≤ L) :
    (oracleVerifier (oodBlock (B := B) P s idx)).rbrKnowledgeSoundnessOfNodes
      (oodCandidateRel C k A word) (fun _ _ => oodUniqueCandidateRel C k A word)
      ⟨uniformDraw (oodBlockSpec F Chal s idx.length)⟩
      (fun _ => ENNReal.ofReal ((P.block s).collisionProbBound L)) :=
  oracleVerifier_rbrKnowledgeSoundness_of_badEvents _ _ _ _ _
    (oodBlockBadEvents P s idx C A word) (fun _ _ w => w)
    (fun x => ⟨prob_oodBlockBad_le P s C A word hP L x.2 (hL x.2), fun _ _ _ => trivial⟩)
    fun x tr w _ hout => oodBlock_knowledgeTerminal P s idx C A word x tr w hout

end Block

/-- **No collision gives uniqueness, for a block.** Let `idx` cover all answer indices. Suppose no
two distinct candidates for the word agree on all weights of the block at `z`. Then every
candidate that satisfies the claims of the input and the claims of the answers `ans` at `z` is the
only one. -/
theorem oodBlock_unique_of_not_collision (P : OutOfDomainSample F (k + c) Chal Idx) (s : ℕ)
    (idx : List Idx) (hidx : CoversIdx idx) (C : EvaluableCode F c ι) (A : ℕ)
    (word : B.Data → ι → Fin (2 ^ k) → F) (cls : List (LinearClaim F (k + c))) (o : B.Data)
    (z : Fin s → Chal) (ans : Fin s → Fin idx.length → F)
    (hz : ¬ oodCollision (P.block s) (candidates C k A (word o)) z)
    (m : Fin (2 ^ (k + c)) → F)
    (hm : oodCandidateRel C k A word (cls ++ oodBlockClaims P s idx z ans, o) m) :
    oodUniqueCandidateRel C k A word (cls ++ oodBlockClaims P s idx z ans, o) m := by
  sorry

/-- **Uniqueness persists when claims are added.** If the message is the only candidate that
satisfies the claims `cls`, and it satisfies the further claims `extra`, then it is the only
candidate that satisfies `cls ++ extra`: more claims only remove candidates. This is why a
sequence of steps needs one collision-free step. -/
theorem oodUniqueCandidateRel_append (C : EvaluableCode F c ι) (A : ℕ)
    (word : B.Data → ι → Fin (2 ^ k) → F) (cls extra : List (LinearClaim F (k + c)))
    (o : B.Data) (m : Fin (2 ^ (k + c)) → F)
    (hm : oodUniqueCandidateRel C k A word (cls, o) m) (hextra : AllHold extra m) :
    oodUniqueCandidateRel C k A word (cls ++ extra, o) m :=
  ⟨⟨hm.1.1, (allHold_append _ _ _).2 ⟨hm.1.2, hextra⟩⟩,
    fun m' hm' => hm.2 m' ⟨hm'.1, ((allHold_append _ _ _).1 hm'.2).1⟩⟩

/-! ## A sequence of out-of-domain steps -/

section Seq

variable (P : OutOfDomainSample F (k + c) Chal Idx) (idx : List Idx) (C : EvaluableCode F c ι)
  (A : ℕ) (word : B.Data → ι → Fin (2 ^ k) → F) [SampleableType Chal]

/-- **The errors of `oodSeq`**: the error `e` at the challenge of step `0` of the loop, and `0` at
the challenges of the other steps. -/
noncomputable def oodSeqError (s : ℕ) (e : ℝ≥0∞) :
    ChallengeNode oracleRoles (oodSeqSpec F Chal s idx.length) → ℝ≥0∞ :=
  repeatNodes (M := fun _ => ℝ≥0∞) s OracleProtocolSpec.done
    (fun i _ => if (i : ℕ) = 0 then e else 0) fun _ => 0

/-- **Round-by-round knowledge soundness of `oodSeq`**, from `oodCandidateRel` to
`oodUniqueCandidateRel`, with the uniform sampler. Step `0` of the loop has the collision error
`ENNReal.ofReal (P.collisionProbBound L)` at its challenge, and the other steps have error `0`
(`oodSeqError`). The proof composes `oodStep_cand_rbrKnowledgeSoundness` over the steps with
`Choreo.rbrKnowledgeSoundness_repeatUp_uniform`, using the collision event at step `0` and `False`
at the others, and ends with the tail that outputs the claims. -/
theorem oodSeq_rbrKnowledgeSoundness [Fintype Chal] [Fintype Idx]
    (hP : P.CollisionBound) (s : ℕ) (L : ℕ)
    (hL : ∀ y, (candidates C k A (word y)).card ≤ L) :
    (oracleVerifier (oodSeq (B := B) P s idx)).rbrKnowledgeSoundnessOfNodes
      (oodCandidateRel C k A word) (fun _ _ => oodUniqueCandidateRel C k A word)
      ⟨uniformDraw (oodSeqSpec F Chal s idx.length)⟩
      (oodSeqError idx s (ENNReal.ofReal (P.collisionProbBound L))) := by
  sorry

end Seq

end Whir
