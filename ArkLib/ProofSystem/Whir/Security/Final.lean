/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import ArkLib.Interactive.Choreo.Knowledge
public import ArkLib.Interactive.Choreo.KnowledgeBadEvents
public import ArkLib.ProofSystem.Sumcheck.CodecLoop
public import ArkLib.ProofSystem.Whir.Security.Batch
public import ArkLib.ProofSystem.Whir.Stage.Final

/-!
# Round-by-round knowledge of the closing stages of WHIR

The last level of WHIR sends its message in the clear, checks the pending claims against it, runs a
Sum-check on the remaining variables, and ends with a final claim. This module states round-by-round
knowledge soundness of each closing stage of `Stage/Final.lean`.

* `finalMessage` sends the message. The extractor reads it from the transcript.
* `finalCheck` checks every pending claim on the message. The check is the knowledge of the input
  relation, so the stage has error `0`.
* `finalCheckBatched`, `finalCheckBatchedOfList` and `finalCheckBatchedFor` check the combination of
  the pending claims. The message is fixed before the seed is drawn, so the one bad event is that
  the message fails a pending claim and satisfies the combined claim. The error is
  `B.evasionProbBound`, with no union over candidates.
* `tail` is the Sum-check loop, and its knowledge soundness is the theorem for that loop.
* `terminal` ends with a final claim that it checks in the direct mode and returns in the deferred
  mode.

## Main definitions

* `Whir.finalMessageOutRel`: the relation that holds on the sent message.
* `Whir.finalCheckInRel`: the pending claims hold on the message, and a relation `Q` holds.
* `Whir.finalCheckBatchedBadEvents`: the bad event at the seed of the batched final check.
* `Whir.tailRoundBadEvents`, `Whir.tailRoundKnowledgeStateFunction`,
  `Whir.tailKnowledgeStateFunction`: the bad event of a round of the tail, and the named state
  functions of a round and of the tail.
* `Whir.terminalInRel`, `Whir.terminalOutRel`: the relations of `terminal`, with the claim in the
  output relation only in the deferred mode.
* `Whir.finalMessageKnowledgeStateFunction`, `Whir.finalCheckKnowledgeStateFunction`,
  `Whir.finalCheckBatchedKnowledgeStateFunction`, `Whir.terminalKnowledgeStateFunction`: the named
  state functions. `OfList` and `For` variants of the batched check have the same names with those
  infixes.

## Main statements

* `Whir.finalMessage_rbrKnowledgeSoundness`: round-by-round knowledge soundness of `finalMessage`.
* `Whir.finalCheck_rbrKnowledgeSoundness`: round-by-round knowledge soundness of `finalCheck`.
* `Whir.prob_finalCheckBatchedBad_le`: the bad event of the batched check has probability at most
  `evasionError B`.
* `Whir.finalCheckBatched_rbrKnowledgeSoundness`: round-by-round knowledge soundness of the batched
  check, with the `OfList` and `For` versions.
* `Whir.tail_rbrKnowledgeSoundness`: round-by-round knowledge soundness of the Sum-check tail, from
  `Sumcheck.Summand.sumcheckWith_rbrKnowledgeSoundness` through `tail_eq_sumcheckWith`.
* `Whir.tailKnowledgeStateFunction_extractAlong`,
  `Whir.tailKnowledgeStateFunction_locallyBounded`: the extractor of the state function of the
  tail returns `()`, and the state function is locally bounded by `C.sumcheckRbrError n`.
* `Whir.terminal_rbrKnowledgeSoundness`: round-by-round knowledge soundness of `terminal`.

## Implementation notes

* **The message in the statement.** `finalMessage` outputs the statement with the message that the
  prover sent. Its output relation asks the input relation `rel` of the *sent* message, and ignores
  the output witness. The extractor returns the sent message `tr.1`, which is the clear message of
  the transcript.
* **The checks give the input relation.** `finalCheck` and the batched checks have an input
  relation that says the pending claims hold on the message and that a relation `Q` holds. A
  transcript on which the checks pass gives the claims, so the terminal condition reads `hchk`, the
  hypothesis that every check of the script holds. The relation `Q` on the message, the oracle data
  and the prover's state passes through, and the extractor is the identity.
* **Batching is one message.** The batched checks have one seed and one message, so the union bound
  of `Security/Batch.lean` has one term. The theorems take that the error vector of the message
  is reachable (`hreach`), which holds for the `power`, `independent` and `eqTensor` schedules.
* **The tail.** `tail S D C n` is by definition `S.sumcheckWith D C n`
  (`tail_eq_sumcheckWith`), so the theorem for the loop gives the theorem for the tail with the
  same relations and errors. That theorem is existential. `tailKnowledgeStateFunction` is the named
  and computable state function: the bad event of a round is that the input claim is false, the
  check on the decoded polynomial passes and the output claim is true
  (`tailRoundBadEvents`), and `Choreo.repeatDownKnowledgeStateFunction` composes the rounds with
  the empty loop.
* **The direct and the deferred mode.** In the direct mode the verifier checks the final claim, so
  the claim holds on an accepted transcript, and the output relation is `Q`. In the deferred mode
  the check always passes, so the output relation asks the claim as well.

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

variable {F : Type} [Field F] {c : ℕ}

/-! ## The final message -/

section Message

variable {X : Type} {B : OracleBundle} (rel : X × B.Data → (Fin (2 ^ c) → F) → Prop)

/-- **The output relation of `finalMessage`.** The relation `rel` holds at the statement and the
oracle data of the output, with the message that the prover sent as the witness. The output witness
is not read. -/
def finalMessageOutRel :
    (X × (Fin (2 ^ c) → F)) × B.Data → (Fin (2 ^ c) → F) → Prop :=
  fun out _ => rel (out.1.1, out.2) out.1.2

/-- **The state function of `finalMessage`**, from `rel` to `finalMessageOutRel rel`: the bad-event
state function with no bad event, whose leaf is the clear message of the transcript. -/
def finalMessageKnowledgeStateFunction :
    (oracleVerifier (finalMessage (c := c) (F := F) (B := B) (X := X))).KnowledgeStateFunction
      (W := fun _ _ => Fin (2 ^ c) → F) rel (fun _ _ => finalMessageOutRel rel) :=
  badEventsKnowledgeStateFunction (finalMessage (c := c) (F := F) (B := B) (X := X)) rel
    (finalMessageOutRel rel) (fun _ => .message fun _ => .done) (fun _ tr _ => tr.1)
    (fun _ _ _ _ h => Or.inl h)

omit [Field F] in
/-- **The extractor of `finalMessage` reads the clear message**: along every transcript it returns
the message that the prover sent. -/
theorem finalMessageKnowledgeStateFunction_extractAlong (x : X × B.Data)
    (tr : OracleTranscript (finalMessageSpec F c)) (w : Fin (2 ^ c) → F) :
    (finalMessageKnowledgeStateFunction rel).extractAlong x tr w = some tr.1 :=
  Choreo.badEventsKnowledgeStateFunction_extractAlong _ _ _ _ _ _ x tr w

omit [Field F] in
/-- **The state function of `finalMessage` is locally bounded**, with the uniform sampler and error
`0`. The stage draws no challenge. -/
theorem finalMessageKnowledgeStateFunction_locallyBounded :
    KnowledgeStateFunction.LocallyBoundedOfNodes (finalMessageKnowledgeStateFunction rel)
      ⟨uniformDraw (finalMessageSpec F c)⟩ (fun _ => 0) :=
  locallyBoundedOfNodes_badEventsKnowledgeStateFunction
    (finalMessage (c := c) (F := F) (B := B) (X := X)) rel _ (fun _ => .message fun _ => .done) _
    (fun _ _ => trivial) fun _ _ _ _ h => Or.inl h

omit [Field F] in
/-- **Round-by-round knowledge soundness of `finalMessage`**, from any relation `rel` on the
statement and the message to `finalMessageOutRel rel`, with the uniform sampler and error `0`. The
extractor returns the clear message of the transcript. -/
theorem finalMessage_rbrKnowledgeSoundness :
    (oracleVerifier (finalMessage (c := c) (F := F) (B := B) (X := X))).rbrKnowledgeSoundnessOfNodes
      rel (fun _ _ => finalMessageOutRel rel) ⟨uniformDraw (finalMessageSpec F c)⟩
      (fun _ => 0) :=
  oracleVerifier_rbrKnowledgeSoundness_of_badEvents _ _ _ _ _ (fun _ => .message fun _ => .done)
    (fun _ tr _ => tr.1) (fun _ _ => trivial) fun _ _ _ _ h => Or.inl h

end Message

/-! ## The claim-by-claim check -/

section Check

variable [DecidableEq F] {B : OracleBundle} {W : Type}
  (Q : (Fin (2 ^ c) → F) → B.Data → W → Prop)

/-- **The input relation of `finalCheck`.** Every pending claim holds on the message, and the
relation `Q` holds on the message, the oracle data and the prover's state. -/
def finalCheckInRel : (List (LinearClaim F c) × (Fin (2 ^ c) → F)) × B.Data → W → Prop :=
  fun x w => AllHold x.1.1 x.1.2 ∧ Q x.1.2 x.2 w

/-- **The output relation of `finalCheck`.** The relation `Q` holds at the output message and the
oracle data. -/
def finalCheckOutRel : (Fin (2 ^ c) → F) × B.Data → W → Prop :=
  fun out w => Q out.1 out.2 w

/-- **The bad events of the closing checks that draw no challenge**: none. -/
def finalCheckBadEvents : BadEventTree oracleRoles finalCheckSpec :=
  .done

/-- **The terminal condition of `finalCheck`.** If every check of the script holds and the output
witness satisfies `Q` at the output, then the input relation holds at the same witness. The check
says that every pending claim holds on the message, and `Q` at the output is `Q` at the input
message. -/
theorem finalCheck_knowledgeTerminal (x : (List (LinearClaim F c) × (Fin (2 ^ c) → F)) × B.Data)
    (tr : OracleTranscript finalCheckSpec) (w : W)
    (hchk : ∀ chk ∈ ((finalCheck (c := c) (F := F) (B := B) (W := W) x.1).eval x.2 tr).1,
      chk.holds = true)
    (hout : finalCheckOutRel Q
      (((finalCheck (c := c) (F := F) (B := B) (W := W) x.1).eval x.2 tr).2.1,
        ((finalCheck (c := c) (F := F) (B := B) (W := W) x.1).eval x.2 tr).2.2) w) :
    finalCheckInRel Q x w ∨ finalCheckBadEvents.Occurs tr := by
  obtain ⟨⟩ := tr
  obtain ⟨⟨cls, m⟩, o⟩ := x
  rw [eval_finalCheck] at hchk hout
  exact Or.inl ⟨of_decide_eq_true (hchk _ (List.mem_singleton_self _)), hout⟩

/-- **The state function of `finalCheck`**, from `finalCheckInRel Q` to `finalCheckOutRel Q`: the
bad-event state function with no bad event, whose leaf is the identity. -/
def finalCheckKnowledgeStateFunction :
    (oracleVerifier (finalCheck (c := c) (F := F) (B := B) (W := W))).KnowledgeStateFunction
      (W := fun _ _ => W) (finalCheckInRel Q) (fun _ _ => finalCheckOutRel Q) :=
  badEventsKnowledgeStateFunction (finalCheck (c := c) (F := F) (B := B) (W := W))
    (finalCheckInRel Q) (finalCheckOutRel Q) (fun _ => finalCheckBadEvents) (fun _ _ w => w)
    fun x tr w hchk hout => finalCheck_knowledgeTerminal Q x tr w hchk hout

/-- **The extractor of `finalCheck` is the identity**: along every transcript it returns the output
witness. -/
theorem finalCheckKnowledgeStateFunction_extractAlong
    (x : (List (LinearClaim F c) × (Fin (2 ^ c) → F)) × B.Data)
    (tr : OracleTranscript finalCheckSpec) (w : W) :
    (finalCheckKnowledgeStateFunction Q).extractAlong x tr w = some w :=
  Choreo.badEventsKnowledgeStateFunction_extractAlong _ _ _ _ _ _ x tr w

/-- **The state function of `finalCheck` is locally bounded**, with the uniform sampler and error
`0`. The stage draws no challenge. -/
theorem finalCheckKnowledgeStateFunction_locallyBounded :
    KnowledgeStateFunction.LocallyBoundedOfNodes (finalCheckKnowledgeStateFunction Q)
      ⟨uniformDraw finalCheckSpec⟩ (fun _ => 0) :=
  locallyBoundedOfNodes_badEventsKnowledgeStateFunction
    (finalCheck (c := c) (F := F) (B := B) (W := W)) _ _ (fun _ => finalCheckBadEvents) _
    (fun _ => trivial) fun x tr w hchk hout => finalCheck_knowledgeTerminal Q x tr w hchk hout

/-- **Round-by-round knowledge soundness of `finalCheck`**, from `finalCheckInRel Q` to
`finalCheckOutRel Q`, with the uniform sampler and error `0`. The check supplies the pending claims
of the input relation, and the extractor is the identity. -/
theorem finalCheck_rbrKnowledgeSoundness :
    (oracleVerifier (finalCheck (c := c) (F := F) (B := B) (W := W))).rbrKnowledgeSoundnessOfNodes
      (finalCheckInRel Q) (fun _ _ => finalCheckOutRel Q) ⟨uniformDraw finalCheckSpec⟩
      (fun _ => 0) :=
  oracleVerifier_rbrKnowledgeSoundness_of_badEvents _ _ _ _ _ (fun _ => finalCheckBadEvents)
    (fun _ _ w => w) (fun _ => trivial) fun x tr w hchk hout =>
      finalCheck_knowledgeTerminal Q x tr w hchk hout

end Check

/-! ## The batched check on `t` claims -/

section Batched

variable [DecidableEq F] {O : OracleBundle} {W : Type} {C : Type} {t : ℕ}
  (B : BatchSchedule F C t) (Q : (Fin (2 ^ c) → F) → O.Data → W → Prop)

/-- **The input relation of `finalCheckBatched`.** Every one of the `t` pending claims holds on the
message, and `Q` holds on the message, the oracle data and the prover's state. -/
def finalCheckBatchedInRel :
    ((Fin t → LinearClaim F c) × (Fin (2 ^ c) → F)) × O.Data → W → Prop :=
  fun x w => AllHold (List.ofFn x.1.1) x.1.2 ∧ Q x.1.2 x.2 w

/-- **The bad events of `finalCheckBatched`**, at the input `x`. The seed `ρ` is bad when the
message fails a pending claim and satisfies the combined claim of `ρ`. -/
def finalCheckBatchedBadEvents (x : ((Fin t → LinearClaim F c) × (Fin (2 ^ c) → F)) × O.Data) :
    BadEventTree oracleRoles (batchSeedSpec C) :=
  .oracleChallenge
    (fun ρ => CombinedFails (List.ofFn x.1.1) (LinearClaim.combine (B.coeffs ρ) x.1.1) x.1.2)
    fun _ => .done

/-- **The terminal condition of `finalCheckBatched`.** If every check holds and the output witness
satisfies `Q` at the output, then the input relation holds, or the seed of the transcript is bad.
The check says the combined claim holds on the message. Either every pending claim holds, or the
message fails one of them, and that is the bad event. -/
theorem finalCheckBatched_knowledgeTerminal
    (x : ((Fin t → LinearClaim F c) × (Fin (2 ^ c) → F)) × O.Data)
    (tr : OracleTranscript (batchSeedSpec C)) (w : W)
    (hchk : ∀ chk ∈ ((finalCheckBatched (c := c) (O := O) (W := W) B x.1).eval x.2 tr).1,
      chk.holds = true)
    (hout : finalCheckOutRel Q
      (((finalCheckBatched (c := c) (O := O) (W := W) B x.1).eval x.2 tr).2.1,
        ((finalCheckBatched (c := c) (O := O) (W := W) B x.1).eval x.2 tr).2.2) w) :
    finalCheckBatchedInRel Q x w ∨ (finalCheckBatchedBadEvents B x).Occurs tr := by
  obtain ⟨ρ, ⟨⟩⟩ := tr
  obtain ⟨⟨cls, m⟩, o⟩ := x
  rw [eval_finalCheckBatched] at hchk hout
  by_cases h : AllHold (List.ofFn cls) m
  · exact Or.inl ⟨h, hout⟩
  · exact Or.inr (Or.inl ⟨h, of_decide_eq_true (hchk _ (List.mem_singleton_self _))⟩)

/-- **The state function of `finalCheckBatched`**, from `finalCheckBatchedInRel Q` to
`finalCheckOutRel Q`: the bad-event state function of `finalCheckBatchedBadEvents`, whose leaf is
the identity. -/
def finalCheckBatchedKnowledgeStateFunction :
    (oracleVerifier (finalCheckBatched (c := c) (O := O) (W := W) B)).KnowledgeStateFunction
      (W := fun _ _ => W) (finalCheckBatchedInRel Q) (fun _ _ => finalCheckOutRel Q) :=
  badEventsKnowledgeStateFunction (finalCheckBatched (c := c) (O := O) (W := W) B)
    (finalCheckBatchedInRel Q) (finalCheckOutRel Q) (finalCheckBatchedBadEvents B)
    (fun _ _ w => w) fun x tr w hchk hout =>
      finalCheckBatched_knowledgeTerminal B Q x tr w hchk hout

/-- **The extractor of `finalCheckBatched` is the identity.** -/
theorem finalCheckBatchedKnowledgeStateFunction_extractAlong
    (x : ((Fin t → LinearClaim F c) × (Fin (2 ^ c) → F)) × O.Data)
    (tr : OracleTranscript (batchSeedSpec C)) (w : W) :
    (finalCheckBatchedKnowledgeStateFunction B Q).extractAlong x tr w = some w :=
  Choreo.badEventsKnowledgeStateFunction_extractAlong _ _ _ _ _ _ x tr w

variable [Fintype C] [SampleableType C]

/-- **The bound at the seed of `finalCheckBatched`.** Let `B` be zero-evading and let the error
vector `i ↦ (cls i).error msg` of the message be reachable. A uniform seed is bad with probability
at most `evasionError B`. If the message fails a claim, its error vector is nonzero, and the
combined error vanishes at a fraction of the seeds that is at most `B.evasionProbBound`. -/
theorem prob_finalCheckBatchedBad_le (hB : B.IsZeroEvading)
    (x : ((Fin t → LinearClaim F c) × (Fin (2 ^ c) → F)) × O.Data)
    (hreach : B.Reachable fun i => (x.1.1 i).error x.1.2) :
    Pr{let ρ ← $ᵗ C}[CombinedFails (List.ofFn x.1.1) (LinearClaim.combine (B.coeffs ρ) x.1.1)
      x.1.2] ≤ evasionError B := by
  exact prob_combinedFails_le hB (fun _ hc => List.mem_ofFn.mp hc) hreach

/-- **The state function of `finalCheckBatched` is locally bounded**, with the uniform sampler and
the error `evasionError B` at the seed. -/
theorem finalCheckBatchedKnowledgeStateFunction_locallyBounded (hB : B.IsZeroEvading)
    (hreach : ∀ (cls : Fin t → LinearClaim F c) (msg : Fin (2 ^ c) → F),
      B.Reachable fun i => (cls i).error msg) :
    KnowledgeStateFunction.LocallyBoundedOfNodes (finalCheckBatchedKnowledgeStateFunction B Q)
      ⟨uniformDraw (batchSeedSpec C)⟩ (fun _ => evasionError B) :=
  locallyBoundedOfNodes_badEventsKnowledgeStateFunction
    (finalCheckBatched (c := c) (O := O) (W := W) B) _ _ (finalCheckBatchedBadEvents B) _
    (fun x => ⟨prob_finalCheckBatchedBad_le B hB x (hreach _ _), fun _ _ => trivial⟩)
    fun x tr w hchk hout => finalCheckBatched_knowledgeTerminal B Q x tr w hchk hout

/-- **Round-by-round knowledge soundness of `finalCheckBatched`**, from `finalCheckBatchedInRel Q`
to `finalCheckOutRel Q`, with the uniform sampler and the error `B.evasionProbBound` at the seed.
The message is one message, so there is no union over candidates. The extractor is the identity. -/
theorem finalCheckBatched_rbrKnowledgeSoundness (hB : B.IsZeroEvading)
    (hreach : ∀ (cls : Fin t → LinearClaim F c) (msg : Fin (2 ^ c) → F),
      B.Reachable fun i => (cls i).error msg) :
    (oracleVerifier
      (finalCheckBatched (c := c) (O := O) (W := W) B)).rbrKnowledgeSoundnessOfNodes
      (finalCheckBatchedInRel Q) (fun _ _ => finalCheckOutRel Q)
      ⟨uniformDraw (batchSeedSpec C)⟩ (fun _ => evasionError B) :=
  oracleVerifier_rbrKnowledgeSoundness_of_badEvents _ _ _ _ _ (finalCheckBatchedBadEvents B)
    (fun _ _ w => w)
    (fun x => ⟨prob_finalCheckBatchedBad_le B hB x (hreach _ _), fun _ _ => trivial⟩)
    fun x tr w hchk hout => finalCheckBatched_knowledgeTerminal B Q x tr w hchk hout

end Batched

/-! ## The batched check on a list of claims -/

section BatchedOfList

variable [DecidableEq F] {O : OracleBundle} {W : Type} {C : Type} {t : ℕ}
  (B : BatchSchedule F C t) (Q : (Fin (2 ^ c) → F) → O.Data → W → Prop)

/-- **The input relation of `finalCheckBatchedOfList`.** Every claim of the list holds on the
message, and `Q` holds on the message, the oracle data and the prover's state. -/
def finalCheckBatchedOfListInRel :
    ({ cls : List (LinearClaim F c) // cls.length ≤ t } × (Fin (2 ^ c) → F)) × O.Data → W →
      Prop :=
  fun x w => AllHold x.1.1.val x.1.2 ∧ Q x.1.2 x.2 w

/-- **The bad events of `finalCheckBatchedOfList`**, at the input `x`. The seed `ρ` is bad when the
message fails a claim of the list and satisfies the combined claim of the list padded with zero
claims. -/
def finalCheckBatchedOfListBadEvents
    (x : ({ cls : List (LinearClaim F c) // cls.length ≤ t } × (Fin (2 ^ c) → F)) × O.Data) :
    BadEventTree oracleRoles (batchSeedSpec C) :=
  .oracleChallenge
    (fun ρ => CombinedFails x.1.1.val
      (LinearClaim.combine (B.coeffs ρ) fun i => LinearClaim.nth x.1.1.val i) x.1.2)
    fun _ => .done

/-- **The terminal condition of `finalCheckBatchedOfList`**, the list analogue of
`finalCheckBatched_knowledgeTerminal`. -/
theorem finalCheckBatchedOfList_knowledgeTerminal
    (x : ({ cls : List (LinearClaim F c) // cls.length ≤ t } × (Fin (2 ^ c) → F)) × O.Data)
    (tr : OracleTranscript (batchSeedSpec C)) (w : W)
    (hchk : ∀ chk ∈ ((finalCheckBatchedOfList (c := c) (O := O) (W := W) B x.1).eval x.2 tr).1,
      chk.holds = true)
    (hout : finalCheckOutRel Q
      (((finalCheckBatchedOfList (c := c) (O := O) (W := W) B x.1).eval x.2 tr).2.1,
        ((finalCheckBatchedOfList (c := c) (O := O) (W := W) B x.1).eval x.2 tr).2.2) w) :
    finalCheckBatchedOfListInRel Q x w ∨ (finalCheckBatchedOfListBadEvents B x).Occurs tr := by
  obtain ⟨ρ, ⟨⟩⟩ := tr
  obtain ⟨⟨cls, m⟩, o⟩ := x
  rw [eval_finalCheckBatchedOfList] at hchk hout
  by_cases h : AllHold cls.val m
  · exact Or.inl ⟨h, hout⟩
  · exact Or.inr (Or.inl ⟨h, of_decide_eq_true (hchk _ (List.mem_singleton_self _))⟩)

/-- **The state function of `finalCheckBatchedOfList`**, from `finalCheckBatchedOfListInRel Q` to
`finalCheckOutRel Q`, with the identity leaf. -/
def finalCheckBatchedOfListKnowledgeStateFunction :
    (oracleVerifier (finalCheckBatchedOfList (c := c) (O := O) (W := W) B)).KnowledgeStateFunction
      (W := fun _ _ => W) (finalCheckBatchedOfListInRel Q) (fun _ _ => finalCheckOutRel Q) :=
  badEventsKnowledgeStateFunction (finalCheckBatchedOfList (c := c) (O := O) (W := W) B)
    (finalCheckBatchedOfListInRel Q) (finalCheckOutRel Q) (finalCheckBatchedOfListBadEvents B)
    (fun _ _ w => w) fun x tr w hchk hout =>
      finalCheckBatchedOfList_knowledgeTerminal B Q x tr w hchk hout

/-- **The extractor of `finalCheckBatchedOfList` is the identity.** -/
theorem finalCheckBatchedOfListKnowledgeStateFunction_extractAlong
    (x : ({ cls : List (LinearClaim F c) // cls.length ≤ t } × (Fin (2 ^ c) → F)) × O.Data)
    (tr : OracleTranscript (batchSeedSpec C)) (w : W) :
    (finalCheckBatchedOfListKnowledgeStateFunction B Q).extractAlong x tr w = some w :=
  Choreo.badEventsKnowledgeStateFunction_extractAlong _ _ _ _ _ _ x tr w

variable [Fintype C] [SampleableType C]

/-- **The bound at the seed of `finalCheckBatchedOfList`**, the list analogue of
`prob_finalCheckBatchedBad_le`, with the error vector `i ↦ (LinearClaim.nth cls i).error msg` of the
padded list. -/
theorem prob_finalCheckBatchedOfListBad_le (hB : B.IsZeroEvading)
    (x : ({ cls : List (LinearClaim F c) // cls.length ≤ t } × (Fin (2 ^ c) → F)) × O.Data)
    (hreach : B.Reachable fun i => (LinearClaim.nth x.1.1.val i).error x.1.2) :
    Pr{let ρ ← $ᵗ C}[CombinedFails x.1.1.val
      (LinearClaim.combine (B.coeffs ρ) fun i => LinearClaim.nth x.1.1.val i) x.1.2] ≤
        evasionError B := by
  exact prob_combinedFails_le hB (LinearClaim.exists_nth_eq_of_mem x.1.1.property) hreach

/-- **The state function of `finalCheckBatchedOfList` is locally bounded**, with the uniform sampler
and the error `evasionError B` at the seed. -/
theorem finalCheckBatchedOfListKnowledgeStateFunction_locallyBounded (hB : B.IsZeroEvading)
    (hreach : ∀ (cls : { cls : List (LinearClaim F c) // cls.length ≤ t })
      (msg : Fin (2 ^ c) → F), B.Reachable fun i => (LinearClaim.nth cls.val i).error msg) :
    KnowledgeStateFunction.LocallyBoundedOfNodes
      (finalCheckBatchedOfListKnowledgeStateFunction B Q)
      ⟨uniformDraw (batchSeedSpec C)⟩ (fun _ => evasionError B) :=
  locallyBoundedOfNodes_badEventsKnowledgeStateFunction
    (finalCheckBatchedOfList (c := c) (O := O) (W := W) B) _ _
    (finalCheckBatchedOfListBadEvents B) _
    (fun x => ⟨prob_finalCheckBatchedOfListBad_le B hB x (hreach _ _), fun _ _ => trivial⟩)
    fun x tr w hchk hout => finalCheckBatchedOfList_knowledgeTerminal B Q x tr w hchk hout

/-- **Round-by-round knowledge soundness of `finalCheckBatchedOfList`**, with the uniform sampler
and the error `B.evasionProbBound` at the seed. -/
theorem finalCheckBatchedOfList_rbrKnowledgeSoundness (hB : B.IsZeroEvading)
    (hreach : ∀ (cls : { cls : List (LinearClaim F c) // cls.length ≤ t })
      (msg : Fin (2 ^ c) → F), B.Reachable fun i => (LinearClaim.nth cls.val i).error msg) :
    (oracleVerifier
      (finalCheckBatchedOfList (c := c) (O := O) (W := W) B)).rbrKnowledgeSoundnessOfNodes
      (finalCheckBatchedOfListInRel Q) (fun _ _ => finalCheckOutRel Q)
      ⟨uniformDraw (batchSeedSpec C)⟩ (fun _ => evasionError B) :=
  oracleVerifier_rbrKnowledgeSoundness_of_badEvents _ _ _ _ _
    (finalCheckBatchedOfListBadEvents B) (fun _ _ w => w)
    (fun x => ⟨prob_finalCheckBatchedOfListBad_le B hB x (hreach _ _), fun _ _ => trivial⟩)
    fun x tr w hchk hout => finalCheckBatchedOfList_knowledgeTerminal B Q x tr w hchk hout

end BatchedOfList

/-! ## The batched check for a given list of claims -/

section BatchedFor

variable [DecidableEq F] {O : OracleBundle} {W : Type} {C : ℕ → Type}
  (B : ∀ t, BatchSchedule F (C t) t) (cls : List (LinearClaim F c))
  (Q : (Fin (2 ^ c) → F) → O.Data → W → Prop)

/-- **The input relation of `finalCheckBatchedFor`.** Every claim of the fixed list `cls` holds on
the message, and `Q` holds on the message, the oracle data and the prover's state. -/
def finalCheckBatchedForInRel : (Fin (2 ^ c) → F) × O.Data → W → Prop :=
  fun x w => AllHold cls x.1 ∧ Q x.1 x.2 w

/-- **The bad events of `finalCheckBatchedFor`**, at the input `x`. The seed `ρ` of the schedule
`B cls.length` is bad when the message fails a claim of `cls` and satisfies the combined claim. -/
def finalCheckBatchedForBadEvents (x : (Fin (2 ^ c) → F) × O.Data) :
    BadEventTree oracleRoles (batchSeedSpec (C cls.length)) :=
  .oracleChallenge
    (fun ρ => CombinedFails cls (LinearClaim.combine ((B cls.length).coeffs ρ) cls.get) x.1)
    fun _ => .done

/-- **The terminal condition of `finalCheckBatchedFor`**, the analogue of
`finalCheckBatched_knowledgeTerminal` for the fixed list `cls`. -/
theorem finalCheckBatchedFor_knowledgeTerminal (x : (Fin (2 ^ c) → F) × O.Data)
    (tr : OracleTranscript (batchSeedSpec (C cls.length))) (w : W)
    (hchk : ∀ chk ∈ ((finalCheckBatchedFor (c := c) (O := O) (W := W) B cls x.1).eval x.2 tr).1,
      chk.holds = true)
    (hout : finalCheckOutRel Q
      (((finalCheckBatchedFor (c := c) (O := O) (W := W) B cls x.1).eval x.2 tr).2.1,
        ((finalCheckBatchedFor (c := c) (O := O) (W := W) B cls x.1).eval x.2 tr).2.2) w) :
    finalCheckBatchedForInRel cls Q x w ∨ (finalCheckBatchedForBadEvents B cls x).Occurs tr := by
  obtain ⟨ρ, ⟨⟩⟩ := tr
  obtain ⟨m, o⟩ := x
  rw [eval_finalCheckBatchedFor] at hchk hout
  by_cases h : AllHold cls m
  · exact Or.inl ⟨h, hout⟩
  · exact Or.inr (Or.inl ⟨h, of_decide_eq_true (hchk _ (List.mem_singleton_self _))⟩)

/-- **The state function of `finalCheckBatchedFor`**, from `finalCheckBatchedForInRel cls Q` to
`finalCheckOutRel Q`, with the identity leaf. -/
def finalCheckBatchedForKnowledgeStateFunction :
    (oracleVerifier
      (finalCheckBatchedFor (c := c) (O := O) (W := W) B cls)).KnowledgeStateFunction
      (W := fun _ _ => W) (finalCheckBatchedForInRel cls Q) (fun _ _ => finalCheckOutRel Q) :=
  badEventsKnowledgeStateFunction (finalCheckBatchedFor (c := c) (O := O) (W := W) B cls)
    (finalCheckBatchedForInRel cls Q) (finalCheckOutRel Q) (finalCheckBatchedForBadEvents B cls)
    (fun _ _ w => w) fun x tr w hchk hout =>
      finalCheckBatchedFor_knowledgeTerminal B cls Q x tr w hchk hout

/-- **The extractor of `finalCheckBatchedFor` is the identity.** -/
theorem finalCheckBatchedForKnowledgeStateFunction_extractAlong (x : (Fin (2 ^ c) → F) × O.Data)
    (tr : OracleTranscript (batchSeedSpec (C cls.length))) (w : W) :
    (finalCheckBatchedForKnowledgeStateFunction B cls Q).extractAlong x tr w = some w :=
  Choreo.badEventsKnowledgeStateFunction_extractAlong _ _ _ _ _ _ x tr w

variable [Fintype (C cls.length)] [SampleableType (C cls.length)]

/-- **The bound at the seed of `finalCheckBatchedFor`**, the analogue of
`prob_finalCheckBatchedBad_le` for the schedule `B cls.length` and the error vector
`i ↦ (cls.get i).error msg`. -/
theorem prob_finalCheckBatchedForBad_le (hB : (B cls.length).IsZeroEvading)
    (x : (Fin (2 ^ c) → F) × O.Data)
    (hreach : (B cls.length).Reachable fun i => (cls.get i).error x.1) :
    Pr{let ρ ← $ᵗ (C cls.length)}[CombinedFails cls
      (LinearClaim.combine ((B cls.length).coeffs ρ) cls.get) x.1] ≤
        evasionError (B cls.length) := by
  exact prob_combinedFails_le hB (fun _ hc => List.mem_iff_get.mp hc) hreach

/-- **The state function of `finalCheckBatchedFor` is locally bounded**, with the uniform sampler
and the error `evasionError (B cls.length)` at the seed. -/
theorem finalCheckBatchedForKnowledgeStateFunction_locallyBounded
    (hB : (B cls.length).IsZeroEvading)
    (hreach : ∀ msg : Fin (2 ^ c) → F, (B cls.length).Reachable fun i => (cls.get i).error msg) :
    KnowledgeStateFunction.LocallyBoundedOfNodes
      (finalCheckBatchedForKnowledgeStateFunction B cls Q)
      ⟨uniformDraw (batchSeedSpec (C cls.length))⟩ (fun _ => evasionError (B cls.length)) :=
  locallyBoundedOfNodes_badEventsKnowledgeStateFunction
    (finalCheckBatchedFor (c := c) (O := O) (W := W) B cls) _ _
    (finalCheckBatchedForBadEvents B cls) _
    (fun x => ⟨prob_finalCheckBatchedForBad_le B cls hB x (hreach _), fun _ _ => trivial⟩)
    fun x tr w hchk hout => finalCheckBatchedFor_knowledgeTerminal B cls Q x tr w hchk hout

/-- **Round-by-round knowledge soundness of `finalCheckBatchedFor`**, with the uniform sampler and
the error `(B cls.length).evasionProbBound` at the seed. -/
theorem finalCheckBatchedFor_rbrKnowledgeSoundness (hB : (B cls.length).IsZeroEvading)
    (hreach : ∀ msg : Fin (2 ^ c) → F, (B cls.length).Reachable fun i => (cls.get i).error msg) :
    (oracleVerifier
      (finalCheckBatchedFor (c := c) (O := O) (W := W) B cls)).rbrKnowledgeSoundnessOfNodes
      (finalCheckBatchedForInRel cls Q) (fun _ _ => finalCheckOutRel Q)
      ⟨uniformDraw (batchSeedSpec (C cls.length))⟩ (fun _ => evasionError (B cls.length)) :=
  oracleVerifier_rbrKnowledgeSoundness_of_badEvents _ _ _ _ _
    (finalCheckBatchedForBadEvents B cls) (fun _ _ w => w)
    (fun x => ⟨prob_finalCheckBatchedForBad_le B cls hB x (hreach _), fun _ _ => trivial⟩)
    fun x tr w hchk hout => finalCheckBatchedFor_knowledgeTerminal B cls Q x tr w hchk hout

end BatchedFor

/-! ## The Sum-check tail -/

section Tail

open Sumcheck

open scoped NNReal
open Sumcheck.Impl.Representation (evaluate toMessage evaluate_eq)

variable {R : Type} [CommSemiring R] [DecidableEq R] {deg d : ℕ}
  [IsDomain R] [Fintype R] [SampleableType R]

/-- **Round-by-round knowledge soundness of the Sum-check tail.** The tail `tail S D C n` is the
Sum-check loop `S.sumcheckWith D C n` (`tail_eq_sumcheckWith`), so the knowledge theorem of the loop
applies with the same relations, the uniform sampler, and the errors `C.sumcheckRbrError n`. -/
theorem tail_rbrKnowledgeSoundness (S : Summand R deg) (D : Fin d → R) (C : Codec R deg) (n : ℕ) :
    (Choreo.oracleVerifier (tail S D C n)).rbrKnowledgeSoundnessOfNodes
      (fun c (_ : Unit) => c ∈ S.language D n) (fun _ _ out (_ : Unit) => out ∈ S.language D 0)
      ⟨Choreo.uniformDraw (C.sumcheckProtocolSpec n)⟩ (C.sumcheckRbrError n) := by
  rw [tail_eq_sumcheckWith]
  exact S.sumcheckWith_rbrKnowledgeSoundness D C n

/-- **The bad event of a round of the tail** at the input claim `x`: after the message `msg`, the
challenge `r` is bad if the input claim is false, the check `∑ i, g (D i) = t` of the decoded
polynomial `g` passes, and the output claim at `r` is true. It is the event of
`Sumcheck.Summand.roundWith_rbrSoundness`. -/
def tailRoundBadEvents (S : Summand R deg) (D : Fin d → R) (C : Codec R deg) (k : ℕ)
    (x : (R × S.Stmt (k + 1)) × (S.Oracle (k + 1)).Data) :
    BadEventTree oracleRoles C.roundProtocolSpec :=
  .message fun msg => .oracleChallenge
    (fun r => x ∉ S.language D (k + 1) ∧
      ∑ i, evaluate R deg (C.decode (Rule.grid D) x.1.1 msg) (D i) = x.1.1 ∧
      ((evaluate R deg (C.decode (Rule.grid D) x.1.1 msg) r, S.fixStmt r x.1.2),
        (S.fixOracle r).f x.2) ∈ S.language D k) fun _ => .done

/-- **The knowledge state function of a round of the tail**, from the bad events
`tailRoundBadEvents`. The witness is `()`, and the extractor returns it. -/
def tailRoundKnowledgeStateFunction (S : Summand R deg) (D : Fin d → R) (C : Codec R deg)
    (k : ℕ) :
    (Choreo.oracleVerifier (S.roundWith D C k)).KnowledgeStateFunction
      (W := fun _ _ => Unit) (fun c (_ : Unit) => c ∈ S.language D (k + 1))
      (fun _ _ out (_ : Unit) => out ∈ S.language D k) :=
  Choreo.badEventsKnowledgeStateFunction (S.roundWith D C k) _ _ (tailRoundBadEvents S D C k)
    (fun _ _ _ => ()) fun x tr w hchk hout => by
      obtain ⟨⟨t, y⟩, o⟩ := x
      obtain ⟨msg, r, ⟨⟩⟩ := tr
      by_cases h : ((t, y), o) ∈ S.language D (k + 1)
      · exact Or.inl h
      · rw [Summand.eval_roundWith, Summand.eval_round] at hchk hout
        simp only [List.mem_singleton, forall_eq] at hchk
        exact Or.inr (Or.inl ⟨h, of_decide_eq_true hchk, hout⟩)

/-- **The knowledge state function of the empty loop of the tail**: the loop of no rounds outputs
its input claim, so the state is the input relation, with the witness `()`. -/
def tailZeroKnowledgeStateFunction (S : Summand R deg) (D : Fin d → R) (C : Codec R deg) :
    (Choreo.oracleVerifier (tail S D C 0)).KnowledgeStateFunction
      (W := fun _ _ => Unit) (fun c (_ : Unit) => c ∈ S.language D 0)
      (fun _ _ out (_ : Unit) => out ∈ S.language D 0) :=
  Choreo.badEventsKnowledgeStateFunction (tail S D C 0) _ _ (fun _ => .done)
    (fun _ _ _ => ()) fun _ _ _ _ hout => Or.inl hout

/-- **The knowledge state function of the Sum-check tail.** It composes the state functions of the
rounds `tailRoundKnowledgeStateFunction` with the state function of the empty loop
(`Choreo.repeatDownKnowledgeStateFunction`). Each suffix requires the preceding rounds to have
passed their checks. At the leaf, all round checks must pass and the final claim must hold. -/
def tailKnowledgeStateFunction (S : Summand R deg) (D : Fin d → R) (C : Codec R deg) (n : ℕ) :
    (Choreo.oracleVerifier (tail S D C n)).KnowledgeStateFunction
      (W := fun _ _ => Unit) (fun c (_ : Unit) => c ∈ S.language D n)
      (fun _ _ out (_ : Unit) => out ∈ S.language D 0) :=
  Choreo.repeatDownKnowledgeStateFunction (T := fun k => R × S.Stmt k) (B := S.Oracle)
    (W := fun _ => Unit) (p := fun _ => C.roundProtocolSpec) (Wit := fun _ => Unit) n
    (fun k => S.roundWith D C k) (S.sumcheckWith D C 0) (fun k c _ => c ∈ S.language D k)
    (fun k => tailRoundKnowledgeStateFunction S D C k) (tailZeroKnowledgeStateFunction S D C)

omit [Fintype R] [SampleableType R] in
/-- **The extractor of the tail returns the unit witness.** Along every transcript, the state
function `tailKnowledgeStateFunction` extracts `()` from the output witness `()`. -/
theorem tailKnowledgeStateFunction_extractAlong (S : Summand R deg) (D : Fin d → R)
    (C : Codec R deg) (n : ℕ) (x : (R × S.Stmt n) × (S.Oracle n).Data)
    (tr : OracleTranscript (C.sumcheckProtocolSpec n)) (w : Unit) :
    (tailKnowledgeStateFunction S D C n).extractAlong x tr w = some () := by
  induction n with
  | zero => rfl
  | succ n ih =>
    obtain ⟨m, r, rest⟩ := tr
    let head : OracleTranscript C.roundProtocolSpec := ⟨m, r, ⟨⟩⟩
    change (Choreo.bindKnowledgeStateFunction (S.roundWith D C n) (tail S D C n)
      (tailRoundKnowledgeStateFunction S D C n) (tailKnowledgeStateFunction S D C n)).extractAlong
        x (Generic.Transcript.append C.roundProtocolSpec (fun _ => C.sumcheckProtocolSpec n)
          head rest) w = some ()
    rw [Choreo.bindKnowledgeStateFunction_extractAlong, ih, Option.bind_some]
    exact Choreo.badEventsKnowledgeStateFunction_extractAlong (S.roundWith D C n) _ _
      (tailRoundBadEvents S D C n) (fun _ _ _ => ()) _ _ head w

/-- **The state function of a round of the tail is locally bounded** at the error `deg / |R|` at
its one challenge, with the uniform sampler. The decoded polynomial depends only on the claim and
the message, both fixed before the challenge, so the argument of
`Sumcheck.Summand.roundWith_rbrSoundness` applies. -/
theorem tailRoundKnowledgeStateFunction_locallyBounded (S : Summand R deg) (D : Fin d → R)
    (C : Codec R deg) (k : ℕ) :
    (tailRoundKnowledgeStateFunction S D C k).LocallyBoundedOfNodes
      ⟨Choreo.uniformDraw C.roundProtocolSpec⟩
      (fun _ => (((deg : ℝ≥0) / Fintype.card R : ℝ≥0) : ℝ≥0∞)) := by
  refine Choreo.locallyBoundedOfNodes_badEventsKnowledgeStateFunction _ _ _ _ _ (fun x => ?_) _
  obtain ⟨⟨t, y⟩, o⟩ := x
  refine fun msg => ⟨?_, fun _ _ => BadEventTree.bounded_done _ _⟩
  set g := C.decode (Rule.grid D) t msg
  change Pr{let r ← $ᵗ R}[((t, y), o) ∉ S.language D (k + 1) ∧
      ∑ i, evaluate R deg g (D i) = t ∧
      ((evaluate R deg g r, S.fixStmt r y), (S.fixOracle r).f o) ∈ S.language D k] ≤
    (((deg : ℝ≥0) / Fintype.card R : ℝ≥0) : ℝ≥0∞)
  by_cases hfalse : ((t, y), o) ∈ S.language D (k + 1)
  · exact (prEvent_eq_zero_of_forall_not _ _ fun r hr => hr.1 hfalse).trans_le bot_le
  by_cases hsum : ∑ i, evaluate R deg g (D i) = t
  · obtain ⟨a, ha⟩ : ∃ a, evaluate R deg (roundMessage deg D (S.poly y o)) (D a) ≠
        evaluate R deg g (D a) := by
      by_contra! h
      exact hfalse ((sum_evaluate_roundMessage deg D (S.poly y o)).symm.trans
        ((Finset.sum_congr rfl fun a _ => h a).trans hsum))
    refine (prEvent_mono _ _ _ fun r hr => ?_).trans (Probability.prob_agreement_of_sum_ne {D a}
      (toMessage R deg (roundMessage deg D (S.poly y o))) (toMessage R deg g)
      (by simpa [← evaluate_eq] using ha))
    rw [← evaluate_eq, ← evaluate_eq, evaluate_roundMessage_eq_sum_fixFirstVar,
      ← S.poly_fixStmt_fixOracle]
    exact hr.2.2
  · exact (prEvent_eq_zero_of_forall_not _ _ fun r hr => hsum hr.2.1).trans_le bot_le

/-- **The state function of the tail is locally bounded** at the errors `C.sumcheckRbrError n`
with the uniform sampler of the loop. The rounds are bounded by
`tailRoundKnowledgeStateFunction_locallyBounded`, and the empty loop has no challenge. -/
theorem tailKnowledgeStateFunction_locallyBounded (S : Summand R deg) (D : Fin d → R)
    (C : Codec R deg) (n : ℕ) :
    (tailKnowledgeStateFunction S D C n).LocallyBoundedOfNodes
      ⟨Choreo.uniformDraw (C.sumcheckProtocolSpec n)⟩ (C.sumcheckRbrError n) :=
  Choreo.locallyBoundedOfNodes_repeatDownKnowledgeStateFunction_uniform
    (T := fun k => R × S.Stmt k) (B := S.Oracle) (W := fun _ => Unit)
    (p := fun _ => C.roundProtocolSpec) (Wit := fun _ => Unit) n (fun k => S.roundWith D C k)
    (S.sumcheckWith D C 0) (fun k c _ => c ∈ S.language D k) _
    (fun k => tailRoundKnowledgeStateFunction_locallyBounded S D C k)
    (Choreo.locallyBoundedOfNodes_badEventsKnowledgeStateFunction _ _ _ _ _
      (fun _ => BadEventTree.bounded_done _ _) _)

end Tail

/-! ## The terminal stage -/

section Terminal

variable [DecidableEq F] {B : OracleBundle} {W : Type} (mode : TerminalMode)
  (Q : LinearClaim F c → (Fin (2 ^ c) → F) → B.Data → W → Prop)

/-- **The input relation of `terminal`.** The relation `Q` holds on the claim, the message, the
oracle data and the prover's state, and the claim holds on the message. -/
def terminalInRel : (LinearClaim F c × (Fin (2 ^ c) → F)) × B.Data → W → Prop :=
  fun x w => Q x.1.1 x.1.2 x.2 w ∧ x.1.1.Holds x.1.2

/-- **The output relation of `terminal`.** In the deferred mode the verifier does not check the
claim, so the output relation asks `Q` and that the claim holds on the message. In the direct mode
the verifier has checked the claim, so the output relation asks `Q` only. -/
def terminalOutRel : (LinearClaim F c × (Fin (2 ^ c) → F)) × B.Data → W → Prop :=
  fun out w =>
    if mode = TerminalMode.deferred then Q out.1.1 out.1.2 out.2 w ∧ out.1.1.Holds out.1.2
    else Q out.1.1 out.1.2 out.2 w

/-- **The terminal condition of `terminal`.** If every check holds and the output witness satisfies
`terminalOutRel`, then it satisfies `terminalInRel`. In the deferred mode the output relation is the
input relation. In the direct mode the check gives that the claim holds on the message. -/
theorem terminal_knowledgeTerminal (x : (LinearClaim F c × (Fin (2 ^ c) → F)) × B.Data)
    (tr : OracleTranscript finalCheckSpec) (w : W)
    (hchk : ∀ chk ∈ ((terminal (c := c) (F := F) (B := B) (W := W) mode x.1).eval x.2 tr).1,
      chk.holds = true)
    (hout : terminalOutRel mode Q
      (((terminal (c := c) (F := F) (B := B) (W := W) mode x.1).eval x.2 tr).2.1,
        ((terminal (c := c) (F := F) (B := B) (W := W) mode x.1).eval x.2 tr).2.2) w) :
    terminalInRel Q x w ∨ finalCheckBadEvents.Occurs tr := by
  obtain ⟨⟩ := tr
  obtain ⟨⟨cl, m⟩, o⟩ := x
  rw [eval_terminal] at hchk hout
  left
  unfold terminalOutRel at hout
  split at hout
  · exact hout
  · rename_i hd
    have h : mode = TerminalMode.deferred ∨ cl.Holds m :=
      of_decide_eq_true (hchk _ (List.mem_singleton_self _))
    exact ⟨hout, h.resolve_left hd⟩

/-- **The state function of `terminal`**, from `terminalInRel Q` to `terminalOutRel mode Q`: the
bad-event state function with no bad event, whose leaf is the identity. -/
def terminalKnowledgeStateFunction :
    (oracleVerifier (terminal (c := c) (F := F) (B := B) (W := W) mode)).KnowledgeStateFunction
      (W := fun _ _ => W) (terminalInRel Q) (fun _ _ => terminalOutRel mode Q) :=
  badEventsKnowledgeStateFunction (terminal (c := c) (F := F) (B := B) (W := W) mode)
    (terminalInRel Q) (terminalOutRel mode Q) (fun _ => finalCheckBadEvents) (fun _ _ w => w)
    fun x tr w hchk hout => terminal_knowledgeTerminal mode Q x tr w hchk hout

/-- **The extractor of `terminal` is the identity.** -/
theorem terminalKnowledgeStateFunction_extractAlong
    (x : (LinearClaim F c × (Fin (2 ^ c) → F)) × B.Data) (tr : OracleTranscript finalCheckSpec)
    (w : W) :
    (terminalKnowledgeStateFunction mode Q).extractAlong x tr w = some w :=
  Choreo.badEventsKnowledgeStateFunction_extractAlong _ _ _ _ _ _ x tr w

/-- **The state function of `terminal` is locally bounded**, with the uniform sampler and error
`0`. The stage draws no challenge. -/
theorem terminalKnowledgeStateFunction_locallyBounded :
    KnowledgeStateFunction.LocallyBoundedOfNodes (terminalKnowledgeStateFunction mode Q)
      ⟨uniformDraw finalCheckSpec⟩ (fun _ => 0) :=
  locallyBoundedOfNodes_badEventsKnowledgeStateFunction
    (terminal (c := c) (F := F) (B := B) (W := W) mode) _ _ (fun _ => finalCheckBadEvents) _
    (fun _ => trivial) fun x tr w hchk hout => terminal_knowledgeTerminal mode Q x tr w hchk hout

/-- **Round-by-round knowledge soundness of `terminal`**, from `terminalInRel Q` to
`terminalOutRel mode Q`, with the uniform sampler and error `0`. The output relation is
`Q ∧ cl.Holds msg` in the deferred mode and `Q` in the direct mode. -/
theorem terminal_rbrKnowledgeSoundness :
    (oracleVerifier
      (terminal (c := c) (F := F) (B := B) (W := W) mode)).rbrKnowledgeSoundnessOfNodes
      (terminalInRel Q) (fun _ _ => terminalOutRel mode Q) ⟨uniformDraw finalCheckSpec⟩
      (fun _ => 0) :=
  oracleVerifier_rbrKnowledgeSoundness_of_badEvents _ _ _ _ _ (fun _ => finalCheckBadEvents)
    (fun _ _ w => w) (fun _ => trivial) fun x tr w hchk hout =>
      terminal_knowledgeTerminal mode Q x tr w hchk hout

end Terminal

end Whir
