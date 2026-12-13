/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tom Wambsgans, Quang Dao

Derived-source notice:
Copyright (c) 2026 leanEthereum
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tom Wambsgans
Modified for ArkLib: the components are oracle scripts, with security on their oracle verifiers
Source: https://github.com/leanEthereum/leanVM/tree/273ee9794677b73d2051d8882ae478e30afbd937
formal/lean_vm/LeanVM/Protocol/ToArkLib/Typed/SendChecked.lean
formal/lean_vm/LeanVM/Protocol/ToArkLib/Typed/SampleChallenge.lean
formal/lean_vm/LeanVM/Protocol/ToArkLib/Typed/Decode.lean
-/
module

public import ArkLib.Interactive.Choreo.Completeness
public import ArkLib.Interactive.Choreo.Draw
public import ArkLib.Interactive.Choreo.Notation
public import ArkLib.Interactive.Security.RoundByRound.ChallengeBounds
public import ArkLib.Interactive.Security.RoundByRound.KnowledgeTree
public import VCVio.OracleComp.Constructions.SampleableType.Measure

/-!
# Checked one-step scripts

This file defines three small oracle scripts and states their completeness and round-by-round
knowledge soundness. Each is one step of a larger protocol, joined to the others by `Choreo.bind`.
The two checked steps `sendChecked` and `sampleChallenge` pass the input oracles and the witness
through unchanged.

* `Choreo.sendChecked M honest check out`: the prover sends a message `m : M`, the verifier checks
  `check s m` on the statement `s`, and the output statement is `out s m`. It reads

  ```
  protocol
    input s, oracles o, witness w
    prover sends m : M := honest s o w
    verifier checks "sendChecked" : check s m = true
    output out s m, oracles o
  ```

* `Choreo.sampleChallenge C check f`: the verifier checks `check s`, draws a challenge `c : C`,
  and the output statement is `f s c`. It reads

  ```
  protocol
    input s, oracles o
    verifier checks "sampleChallenge" : check s = true
    verifier sends challenge c : C
    output f s c, oracles o
  ```

* `Choreo.sendDecoded M' enc dec msg k`: the prover sends its first message `m : M` encoded as
  `enc s m : M'`. The verifier decodes a wire message `m'` as `dec s m'` and continues with the
  script `k s (dec s m')`. `Choreo.sendFirst M msg k` is the same script without encoding.
  `sendDecoded` samples the message and next state together, then sends the encoding and installs
  the new state.

  ```
  protocol
    input s, oracles o, witness p
    prover samples (m, p') ← msg s p o
    prover sends m' : M' := enc s m, witness p'
    run fun s => k s (dec s m')
  ```

The checked message `sendChecked` is knowledge sound at every error when a passing message whose
output claim is in the output relation at a witness puts the input claim in the input relation at
the same witness. Its protocol has no challenge, so the local error condition holds at every
error, but this alone does not give knowledge soundness. The state function
`sendCheckedKnowledgeStateFunction` needs the same-witness hypothesis because its extractor is the
identity; another extractor may return a different witness. Conversely, every knowledge state
function maps a passing message with an output in the output relation to some input witness,
possibly a different one. So if some message passes
the check on a statement with no witness, and its output claim is in the output relation at some
witness, no knowledge state function exists at all. The challenge step is knowledge sound at error
`N / |C|` when the challenge is drawn uniformly from `C` and every claim that passes the check has
at most `N` bad challenges. For a statement that passes the check and has no witness, every error
at the challenge is at least the probability that the challenge carries the statement into the
output relation. Decoding the first message keeps knowledge soundness at the same errors when the
draw and the error after the first message do not depend on it. The decoder need not be
injective, and the extractor of the decoded script on a wire message is the original extractor on
the decoded message. Completeness transfers to the decoded script if decoding inverts encoding,
`dec s (enc s m) = m`.

The knowledge state functions are explicit. Those of the two checked steps keep the witness at
every step, and that of the decoded script reuses, below each wire message, the branch of the
original state function at the decoded message.

In every statement about the two checked steps, the input relation `relIn` and the output
relation `relOut` are sets of pairs of a claim and a witness. A claim is a statement with the data
of the input oracles. The oracle verifier's input relation is `fun x w => (x, w) ∈ relIn`, and its
output relation is `fun _ _ out w => (out, w) ∈ relOut`.

## Main definitions

* `Choreo.sendChecked`: a prover message followed by a check of the verifier.
* `Choreo.sampleChallenge`: a check of the verifier followed by a challenge.
* `Choreo.sampleBadChallenge`: the challenges that carry a claim outside the input relation into
  the output relation, at the same witness.
* `Choreo.sendDecoded`, `Choreo.sendFirst`: a script whose first message is read through a
  decoder.
* `Choreo.sendCheckedKnowledgeStateFunction`, `Choreo.sampleChallengeKnowledgeStateFunction`: the
  knowledge state functions of the two checked steps, whose extractors keep the witness.
  `Choreo.sampleChallengeTree` is the knowledge tree of the checked challenge at one claim.
* `KnowledgeStateFunction.decodeFirst`: a knowledge state function read through a decoder of the
  first message, with the branch of the original below the decoded message.
* `Choreo.sendDecodedKnowledgeStateFunction`: the knowledge state function of the decoded script
  built from one of the script that sends its first message as it is.

## Main statements

* `Choreo.sendChecked_perfectlyComplete`: the checked message is perfectly complete when the
  honest message passes the check and its output claim is in the output relation at the same
  witness.
* `Choreo.sendCheckedKnowledgeStateFunction_locallyBounded`,
  `Choreo.sendCheckedKnowledgeStateFunction_extractAlong`,
  `Choreo.sendChecked_rbrKnowledgeSoundness`:
  when a passing message whose output claim is in the output relation at a witness puts the input
  claim in the input relation at the same witness, the knowledge state function of the checked
  message is locally bounded at every draw and error, its extractor returns the output witness,
  and the checked message is knowledge sound at every error.
* `Choreo.sendChecked_reflect`, `Choreo.sendChecked_not_rbrKnowledgeSoundness`: if a message
  passes the check and its output claim is in the output relation at some witness, every knowledge
  state function of the checked message yields an input witness, possibly a different one. So a
  message that passes the check on a claim with no witness, and whose output claim is in the
  output relation at some witness, rules out knowledge soundness.
* `Choreo.sampleChallenge_perfectlyComplete`: the checked challenge is perfectly complete when
  every claim in the input relation passes the check and every challenge carries it into the
  output relation at the same witness.
* `Choreo.sampleChallengeKnowledgeStateFunction_locallyBounded`,
  `Choreo.sampleChallengeKnowledgeStateFunction_extractAlong`,
  `Choreo.sampleChallenge_rbrKnowledgeSoundness`: when the challenge is drawn uniformly and every
  claim that passes the check has at most `N` bad challenges, the knowledge state function of the
  checked challenge is locally bounded at error `N / |C|`, its extractor returns the output
  witness, and the checked challenge is knowledge sound at error `N / |C|`.
* `Choreo.card_sampleBadChallenge_le_of_unit`: with the witness `Unit`, the bad challenges are
  those that carry a claim outside the input relation into the output relation.
* `Choreo.sampleChallenge_prEvent_escape_le`, `Choreo.sampleChallenge_one_le`: for a claim with
  no witness that passes the check, the error of every knowledge soundness statement of the
  checked challenge bounds the probability that a challenge carries the claim into the output
  relation, and is at least `1` when every challenge does.
* `Choreo.sendDecoded_perfectlyComplete`: if decoding inverts encoding, the decoded script is
  perfectly complete when the script that sends its first message as it is is.
* `KnowledgeStateFunction.extractAlong_decodeFirst`,
  `Choreo.sendDecodedKnowledgeStateFunction_extractAlong`: the extractor of the decoded state
  function on the wire message `m'` is the original extractor on the decoded message `dec s m'`.
* `KnowledgeStateFunction.BoundedAt.decodeFirst`,
  `Choreo.sendDecodedKnowledgeStateFunction_locallyBounded`,
  `Choreo.sendDecoded_rbrKnowledgeSoundness`: when the draws and errors after the first message
  match, the decoded state function keeps the local bound of the original, and the decoded script
  keeps the errors of knowledge soundness.

## Implementation notes

* The two checked steps are written in the `protocol` notation
  (`ArkLib.Interactive.Choreo.Notation`). Their checks are named `"sendChecked"` and
  `"sampleChallenge"`. The check of `sendChecked` follows its only move, so the notation makes it
  a step of the verifier's final computation, and that of `sampleChallenge` precedes the challenge,
  so it is a `Choreo.check` step. Their output oracles are the input oracles unchanged. In
  `sendDecoded`, the prover's `msg` may change its private state and the continuation `k` may
  change the output oracles.
* The verifier of `sampleChallenge` checks the statement before it draws the challenge. Neither
  `check` nor `f` reads the oracle data, which a verifier reaches only through queries.
* The knowledge state functions of the two checked steps come from knowledge trees
  (`RBRKnowledgeCert.toKnowledgeStateFunction`). A tree is indexed by a draw and errors, which do
  not change its states or extraction maps. The state function of `sendChecked` uses the uniform
  draw and error `0`. Its protocol has no challenge node, so the local bound holds at every draw
  and error. That of `sampleChallenge` uses the uniform draw and error `⊤`. Its local bound at
  `N / |C|` reads the tree with the error `N / |C|` at the one receiver cursor.
* The decoded script reads the first message at the type `M'` and the rest of the protocol `rest`
  does not depend on it. So every cursor below the wire message `m'` is a cursor below the decoded
  message `dec s m'` of the original, and `KnowledgeStateFunction.decodeFirst` reads the original
  state function there. The knowledge soundness transfer asks that the draw and the error below
  every first message are the same, because the decoded message `dec s m'` depends on the
  statement.
* Completeness of the decoded script holds when decoding inverts encoding, a sufficient condition:
  the honest run on the encoded message continues on its decoding, which is the honest message.

## References

* [Bünz, B., Chiesa, A., Fenzi, G., Wang, W., *Linear-Time Accumulation Schemes*, ePrint
  2025/753][BCFW25]
-/

@[expose] public section

namespace Interactive.Choreo

open Interaction
open PFunctor FreeM Interaction.TwoParty.Lens OracleComp
open scoped ENNReal Interactive.Choreo.ProtocolNotation

/-! ### A checked prover message -/

section sendChecked

variable {In : OracleBundle} {StmtIn StmtOut Wit : Type}

/-- **A checked prover message.** The prover sends `honest s o w : M`, computed from the statement
`s`, the contents of the input oracles `o` and its witness `w`. The verifier reads the message `m`,
checks `check s m` under the name `"sendChecked"` and outputs the statement `out s m`. The input
oracles and the witness pass through unchanged. The check follows the only move, so it is a step
of the verifier's final computation. -/
def sendChecked (M : Type) (honest : StmtIn → In.Data → Wit → M) (check : StmtIn → M → Bool)
    (out : StmtIn → M → StmtOut) :
    OracleScript StmtIn In StmtOut In
      (OracleProtocolSpec.message M fun _ => OracleProtocolSpec.done) Wit Wit :=
  protocol
    input s, oracles o, witness w
    prover sends m : M := honest s o w
    verifier checks "sendChecked" : check s m = true
    output out s m, oracles o

/-- On the transcript of the message `m`, the checked message makes the check `check s m` and
outputs `out s m` with the input oracle data `d`. -/
theorem eval_sendChecked (M : Type) (honest : StmtIn → In.Data → Wit → M)
    (check : StmtIn → M → Bool) (out : StmtIn → M → StmtOut) (s : StmtIn) (d : In.Data)
    (m : M) :
    (sendChecked M honest check out s).eval d ⟨m, ⟨⟩⟩ =
      ([⟨"sendChecked", check s m⟩], out s m, d) :=
  rfl

variable {M : Type} {honest : StmtIn → In.Data → Wit → M} {check : StmtIn → M → Bool}
  {out : StmtIn → M → StmtOut}
  {relIn : Set ((StmtIn × In.Data) × Wit)} {relOut : Set ((StmtOut × In.Data) × Wit)}

/-- **Completeness of the checked message.** Suppose that on every claim `(s, d)` in the input
relation with the witness `w`, the honest message passes the check and its output claim is in the
output relation with the same witness. Then the checked message is perfectly complete. -/
theorem sendChecked_perfectlyComplete
    (h : ∀ s d w, ((s, d), w) ∈ relIn →
      check s (honest s d w) = true ∧ ((out s (honest s d w), d), w) ∈ relOut) :
    PerfectlyComplete (sendChecked M honest check out) relIn relOut := by
  rintro ⟨s, d⟩ w hin obs hobs
  obtain ⟨hc, hout⟩ := h s d w hin
  simp only [jointRun, sendChecked, jointRunAux_send, liftUnif_pure, jointRunAux_finish,
    simulateQ_pure, mem_support_bind_iff, mem_support_pure_iff] at hobs
  obtain ⟨_, rfl, _, rfl, rfl⟩ := hobs
  exact ⟨by simpa using! hc, hout⟩

/-- **The knowledge state function of the checked message.** Suppose that a message `m` passing
the check, with an output claim `(out s m, d)` in the output relation at the witness `w`, puts the
claim `(s, d)` in the input relation at the same witness. The state before the message is the
input relation. The state after the message `m` at the witness `w` is that `m` passes the check on
`s` and `((out s m, d), w)` is in the output relation. Every extraction map keeps the witness. -/
def sendCheckedKnowledgeStateFunction
    (h : ∀ s d w m, check s m = true → ((out s m, d), w) ∈ relOut → ((s, d), w) ∈ relIn) :
    (oracleVerifier (sendChecked M honest check out)).KnowledgeStateFunction
      (fun x w => (x, w) ∈ relIn) (fun _ _ o (w : Wit) => (o, w) ∈ relOut) :=
  RBRKnowledgeCert.toKnowledgeStateFunction
    (draw := ⟨uniformDraw (OracleProtocolSpec.message M fun _ => OracleProtocolSpec.done)⟩)
    (ε := 0) _ _ fun stmt => .ofTree <| .message (fun _ => Wit)
      (fun m w => check stmt.1 m = true ∧ ((out stmt.1 m, stmt.2), w) ∈ relOut) (fun _ => id)
      (fun m w hw => h stmt.1 stmt.2 w m hw.1 hw.2) fun m => .done id fun w hv => by
        obtain ⟨s, d⟩ := stmt
        have ha := (oracleVerifier_validAcceptance_iff _ _ _ _ _).mp hv
        rw [eval_sendChecked] at ha
        exact ⟨ha.1 _ List.mem_cons_self, ha.2⟩

/-- **The local bound of the checked message.** The knowledge state function of the checked
message is locally bounded for every draw and every error: its protocol has no challenge. -/
theorem sendCheckedKnowledgeStateFunction_locallyBounded
    (h : ∀ s d w m, check s m = true → ((out s m, d), w) ∈ relOut → ((s, d), w) ∈ relIn)
    (draw : QueryImpl (challengeSpec oracleRoles
      (OracleProtocolSpec.message M fun _ => OracleProtocolSpec.done)) ProbComp)
    (ε : ChallengeNode oracleRoles (OracleProtocolSpec.message M fun _ => OracleProtocolSpec.done) →
      ℝ≥0∞) :
    (sendCheckedKnowledgeStateFunction (honest := honest) h).LocallyBoundedOfNodes draw ε := by
  intro _ _ _ pathPrefix hr _
  cases pathPrefix with
  | root => cases hr
  | down _ tail => cases tail

/-- **The extractor of the checked message keeps the witness.** Along every transcript, the
knowledge state function of the checked message extracts the output witness `w` as the input
witness `w`. -/
theorem sendCheckedKnowledgeStateFunction_extractAlong
    (h : ∀ s d w m, check s m = true → ((out s m, d), w) ∈ relOut → ((s, d), w) ∈ relIn)
    (stmt : StmtIn × In.Data)
    (tr : OracleTranscript (OracleProtocolSpec.message M fun _ => OracleProtocolSpec.done))
    (w : Wit) :
    (sendCheckedKnowledgeStateFunction (honest := honest) h).extractAlong stmt tr w = some w := by
  obtain ⟨_, ⟨⟩⟩ := tr
  rfl

/-- **Knowledge soundness of the checked message at every error.** Suppose that a message `m`
passing the check, with an output claim `(out s m, d)` in the output relation at the witness `w`,
puts the claim `(s, d)` in the input relation at the same witness. Then the oracle verifier of the
checked message is round-by-round knowledge sound for every draw and every error, with the
knowledge state function `sendCheckedKnowledgeStateFunction`, whose extractor keeps the
witness. -/
theorem sendChecked_rbrKnowledgeSoundness
    (h : ∀ s d w m, check s m = true → ((out s m, d), w) ∈ relOut → ((s, d), w) ∈ relIn)
    (draw : QueryImpl (challengeSpec oracleRoles
      (OracleProtocolSpec.message M fun _ => OracleProtocolSpec.done)) ProbComp)
    (ε : ChallengeNode oracleRoles (OracleProtocolSpec.message M fun _ => OracleProtocolSpec.done) →
      ℝ≥0∞) :
    (oracleVerifier (sendChecked M honest check out)).rbrKnowledgeSoundnessOfNodes
      (fun x w => (x, w) ∈ relIn) (fun _ _ o w => (o, w) ∈ relOut) draw ε :=
  (OracleVerifier.rbrKnowledgeSoundnessOfNodes_iff_exists_locallyBounded _ _ _ _ _).mpr
    ⟨_, sendCheckedKnowledgeStateFunction_locallyBounded h draw ε⟩

/-- **Every knowledge state function of the checked message reflects the output relation.** Let
`F` be any knowledge state function of the checked message. If a message `m` passes the check on
the statement `s` and its output claim `(out s m, d)` is in the output relation at some witness,
then the claim `(s, d)` is in the input relation at some witness, possibly a different one. -/
theorem sendChecked_reflect
    (F : (oracleVerifier (sendChecked M honest check out)).KnowledgeStateFunction
      (fun x w => (x, w) ∈ relIn) (fun _ _ o (w : Wit) => (o, w) ∈ relOut))
    (s : StmtIn) (d : In.Data) (m : M) (hc : check s m = true) (w : Wit)
    (hout : ((out s m, d), w) ∈ relOut) : ∃ w', ((s, d), w') ∈ relIn := by
  have hv : (oracleVerifier (sendChecked M honest check out)).validAcceptance (s, d)
      ⟨m, ⟨⟩⟩ {o | (o, w) ∈ relOut} := by
    rw [oracleVerifier_validAcceptance_iff, eval_sendChecked]
    exact ⟨by simpa using hc, hout⟩
  obtain ⟨w', _, hw'⟩ := F.exists_extractAlong_of_noChallenge (s, d) ⟨m, ⟨⟩⟩ w hv rfl
  exact ⟨w', hw'⟩

/-- **No knowledge soundness of a checked message that accepts without a witness.** Suppose the
claim `(s, d)` has no witness in the input relation, while some message `m` passes the check on
`s` and its output claim `(out s m, d)` is in the output relation at some witness. Then the oracle
verifier of the checked message is not round-by-round knowledge sound, for any draw and any
error. -/
theorem sendChecked_not_rbrKnowledgeSoundness
    {draw : QueryImpl (challengeSpec oracleRoles
      (OracleProtocolSpec.message M fun _ => OracleProtocolSpec.done)) ProbComp}
    {ε : ChallengeNode oracleRoles (OracleProtocolSpec.message M fun _ => OracleProtocolSpec.done) →
      ℝ≥0∞}
    (s : StmtIn) (d : In.Data) (hin : ∀ w, ((s, d), w) ∉ relIn) (m : M) (hc : check s m = true)
    (w : Wit) (hout : ((out s m, d), w) ∈ relOut) :
    ¬ (oracleVerifier (sendChecked M honest check out)).rbrKnowledgeSoundnessOfNodes
      (fun x w => (x, w) ∈ relIn) (fun _ _ o w => (o, w) ∈ relOut) draw ε := by
  rw [OracleVerifier.rbrKnowledgeSoundnessOfNodes_iff_exists_locallyBounded]
  rintro ⟨F, _⟩
  obtain ⟨w', hw'⟩ := sendChecked_reflect F s d m hc w hout
  exact hin w' hw'

end sendChecked

/-! ### A checked challenge -/

section sampleChallenge

variable {In : OracleBundle} {StmtIn StmtOut Wit : Type}

/-- **A checked challenge.** The verifier checks `check s` on the statement `s` under the name
`"sampleChallenge"`, draws a challenge `c : C` and outputs the statement `f s c`. The input
oracles and the witness pass through unchanged. -/
def sampleChallenge (C : Type) (check : StmtIn → Bool) (f : StmtIn → C → StmtOut) :
    OracleScript StmtIn In StmtOut In (OracleProtocolSpec.challenge C OracleProtocolSpec.done)
      Wit Wit :=
  protocol
    input s, oracles o
    verifier checks "sampleChallenge" : check s = true
    verifier sends challenge c : C
    output f s c, oracles o

/-- On the transcript of the challenge `c`, the checked challenge makes the check `check s` and
outputs `f s c` with the input oracle data `d`. -/
theorem eval_sampleChallenge (C : Type) (check : StmtIn → Bool) (f : StmtIn → C → StmtOut)
    (s : StmtIn) (d : In.Data) (c : C) :
    (sampleChallenge (Wit := Wit) C check f s).eval d ⟨c, ⟨⟩⟩ =
      ([⟨"sampleChallenge", check s⟩], f s c, d) :=
  rfl

/-- The bad challenges of the checked challenge at the claim `(s, d)`: those `c` for which some
witness is outside the input relation at `(s, d)` and in the output relation at `(f s c, d)`. -/
def sampleBadChallenge {C : Type} (relIn : Set ((StmtIn × In.Data) × Wit))
    (relOut : Set ((StmtOut × In.Data) × Wit)) (f : StmtIn → C → StmtOut) (s : StmtIn)
    (d : In.Data) (c : C) : Prop :=
  ∃ w, ((s, d), w) ∉ relIn ∧ ((f s c, d), w) ∈ relOut

/-- **The bad challenges with the witness `Unit`.** If the claim `(s, d)` is outside the input
relation and at most `N` challenges carry it into the output relation, then at most `N`
challenges are bad at `(s, d)`. A claim inside the input relation has no bad challenge. -/
theorem card_sampleBadChallenge_le_of_unit {C : Type} [Finite C]
    {relIn : Set ((StmtIn × In.Data) × Unit)} {relOut : Set ((StmtOut × In.Data) × Unit)}
    {f : StmtIn → C → StmtOut} (N : ℕ) (s : StmtIn) (d : In.Data)
    (h : ((s, d), ()) ∉ relIn → Nat.card {c // ((f s c, d), ()) ∈ relOut} ≤ N) :
    Nat.card {c // sampleBadChallenge relIn relOut f s d c} ≤ N := by
  by_cases hin : ((s, d), ()) ∈ relIn
  · have : IsEmpty {c // sampleBadChallenge relIn relOut f s d c} :=
      ⟨fun ⟨_, ⟨⟩, hw, _⟩ => hw hin⟩
    simp
  · refine le_trans ?_ (h hin)
    refine Nat.card_le_card_of_injective (fun c => ⟨c.1, ?_⟩)
      fun _ _ he => Subtype.ext (congrArg Subtype.val he :)
    obtain ⟨⟨⟩, _, hw⟩ := c.2
    exact hw

variable {C : Type} {check : StmtIn → Bool} {f : StmtIn → C → StmtOut}
  {relIn : Set ((StmtIn × In.Data) × Wit)} {relOut : Set ((StmtOut × In.Data) × Wit)}

/-- **Completeness of the checked challenge.** Suppose that every claim `(s, d)` in the input
relation passes the check, and that every challenge `c` puts `(f s c, d)` in the output relation at
the same witness. Then the checked challenge is perfectly complete. -/
theorem sampleChallenge_perfectlyComplete
    (h : ∀ s d w, ((s, d), w) ∈ relIn → check s = true ∧ ∀ c, ((f s c, d), w) ∈ relOut) :
    PerfectlyComplete (sampleChallenge C check f) relIn relOut := by
  rintro ⟨s, d⟩ w hin obs hobs
  obtain ⟨hc, hout⟩ := h s d w hin
  simp only [jointRun, sampleChallenge, jointRunAux_check, jointRunAux_challenge,
    jointRunAux_finish, simulateQ_pure, mem_support_bind_iff, mem_support_pure_iff] at hobs
  obtain ⟨c, _, _, rfl, rfl⟩ := hobs
  exact ⟨by simp [hc], hout c⟩

/-- **The knowledge tree of the checked challenge** at the claim `(s, d)`, for the node draw
`draw` and the node errors `ε`. The state before the challenge is the input relation. The state
after the challenge `c` at the witness `w` is that `s` passes the check and `((f s c, d), w)` is in
the output relation. Every extraction map keeps the witness. The hypothesis `hbound` bounds, by the
error at the challenge, the probability of the joint event that `s` passes the check and the drawn
challenge `c` is bad, that is, `sampleBadChallenge relIn relOut f s d c` holds. The predicate
`sampleBadChallenge` alone omits the check. -/
def sampleChallengeTree
    (draw : QueryImpl (challengeSpec oracleRoles
      (OracleProtocolSpec.challenge C OracleProtocolSpec.done)) ProbComp)
    (ε : ChallengeNode oracleRoles (OracleProtocolSpec.challenge C OracleProtocolSpec.done) →
      ℝ≥0∞)
    (s : StmtIn) (d : In.Data)
    (hbound : Pr{let c ← @id (ProbComp C) (draw ⟨.inl ⟨⟩, rfl⟩)}[∃ w,
      ((s, d), w) ∉ relIn ∧ check s = true ∧ ((f s c, d), w) ∈ relOut] ≤ ε ⟨.inl ⟨⟩, rfl⟩) :
    RBRKnowledgeTree oracleRoles (OracleProtocolSpec.challenge C OracleProtocolSpec.done) Wit
      (fun w => ((s, d), w) ∈ relIn) (fun _ => Wit)
      (fun tr w => (oracleVerifier (sampleChallenge (Wit := Wit) C check f)).validAcceptance
        (s, d) tr {o | (o, w) ∈ relOut}) draw ε :=
  .oracleChallenge (fun _ => Wit) (fun c w => check s = true ∧ ((f s c, d), w) ∈ relOut)
    (fun _ => id) hbound fun c => .done id fun w hv => by
      have ha := (oracleVerifier_validAcceptance_iff _ _ _ _ _).mp hv
      rw [eval_sampleChallenge] at ha
      exact ⟨ha.1 _ List.mem_cons_self, ha.2⟩

/-- **The knowledge state function of the checked challenge.** At the claim `(s, d)`, it is the
knowledge tree `sampleChallengeTree`: the state before the challenge is the input relation, the
state after the challenge `c` at the witness `w` is that `s` passes the check and
`((f s c, d), w)` is in the output relation, and every extraction map keeps the witness. -/
def sampleChallengeKnowledgeStateFunction [SampleableType C] :
    (oracleVerifier (sampleChallenge (Wit := Wit) C check f)).KnowledgeStateFunction
      (fun x w => (x, w) ∈ relIn) (fun _ _ o (w : Wit) => (o, w) ∈ relOut) :=
  RBRKnowledgeCert.toKnowledgeStateFunction _ _ fun stmt =>
    .ofTree <| sampleChallengeTree ⟨uniformDraw _⟩ (fun _ => ⊤) stmt.1 stmt.2 le_top

/-- The uniform challenge is bad with probability at most `N / |C|` when at most `N` challenges
are bad at a statement that passes the check. -/
private theorem prEvent_sampleBadChallenge_le [SampleableType C] (N : ℕ)
    (hN : ∀ s d, check s = true → Nat.card {c // sampleBadChallenge relIn relOut f s d c} ≤ N)
    (s : StmtIn) (d : In.Data) :
    Pr{let c ← $ᵗ C}[∃ w, ((s, d), w) ∉ relIn ∧ check s = true ∧ ((f s c, d), w) ∈ relOut] ≤
      (N : ℝ≥0∞) / Nat.card C := by
  by_cases hc : check s = true
  · classical
    let := Fintype.ofFinite C
    simp only [hc, true_and]
    change Pr{let c ← $ᵗ C}[sampleBadChallenge relIn relOut f s d c] ≤ _
    rw [Nat.card_eq_fintype_card, SampleableType.prEvent_uniformSample_le_div_iff,
      ← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
    exact hN s d hc
  · exact (prEvent_eq_zero_of_forall_not _ _ fun _ ⟨_, _, hcheck, _⟩ =>
      hc hcheck).trans_le bot_le

/-- **The local bound of the checked challenge.** Let the challenge be drawn uniformly from the
finite type `C`. Suppose that every statement passing the check has at most `N` bad challenges at
every input oracle data. Then the knowledge state function of the checked challenge is locally
bounded with the error `N / |C|` at its challenge. -/
theorem sampleChallengeKnowledgeStateFunction_locallyBounded [SampleableType C] (N : ℕ)
    (hN : ∀ s d, check s = true → Nat.card {c // sampleBadChallenge relIn relOut f s d c} ≤ N) :
    (sampleChallengeKnowledgeStateFunction (C := C) (check := check) (f := f) (relIn := relIn)
      (relOut := relOut)).LocallyBoundedOfNodes
      ⟨uniformDraw (OracleProtocolSpec.challenge C OracleProtocolSpec.done)⟩
      (fun _ => (N : ℝ≥0∞) / (Nat.card C : ℝ≥0∞)) := by
  rintro ⟨s, d⟩ _ _ pathPrefix hr history
  cases pathPrefix with
  | root =>
    let T := sampleChallengeTree (Wit := Wit) (check := check) (f := f) (relIn := relIn)
      (relOut := relOut) ⟨uniformDraw (OracleProtocolSpec.challenge C OracleProtocolSpec.done)⟩
      (fun _ => (N : ℝ≥0∞) / (Nat.card C : ℝ≥0∞)) s d
      (prEvent_sampleBadChallenge_le N hN s d)
    exact T.stateAt_challengeBound (.root _) hr history
  | down _ tail => cases tail

/-- **The extractor of the checked challenge keeps the witness.** Along every transcript, the
knowledge state function of the checked challenge extracts the output witness `w` as the input
witness `w`. -/
theorem sampleChallengeKnowledgeStateFunction_extractAlong [SampleableType C]
    (stmt : StmtIn × In.Data)
    (tr : OracleTranscript (OracleProtocolSpec.challenge C OracleProtocolSpec.done)) (w : Wit) :
    (sampleChallengeKnowledgeStateFunction (C := C) (check := check) (f := f) (relIn := relIn)
      (relOut := relOut)).extractAlong stmt tr w = some w := by
  obtain ⟨_, ⟨⟩⟩ := tr
  rfl

/-- **Knowledge soundness of the checked challenge at error `N / |C|`.** Let the challenge be
drawn uniformly from the finite type `C`. Suppose that every statement passing the check has at
most `N` bad challenges at every input oracle data. Then the oracle verifier of the checked
challenge is round-by-round knowledge sound with the error `N / |C|` at its challenge, with the
knowledge state function `sampleChallengeKnowledgeStateFunction`, whose extractor keeps the
witness. -/
theorem sampleChallenge_rbrKnowledgeSoundness [SampleableType C] (N : ℕ)
    (hN : ∀ s d, check s = true → Nat.card {c // sampleBadChallenge relIn relOut f s d c} ≤ N) :
    (oracleVerifier (sampleChallenge (Wit := Wit) C check f)).rbrKnowledgeSoundnessOfNodes
      (fun x w => (x, w) ∈ relIn) (fun _ _ o w => (o, w) ∈ relOut)
      ⟨uniformDraw (OracleProtocolSpec.challenge C OracleProtocolSpec.done)⟩
      (fun _ => (N : ℝ≥0∞) / (Nat.card C : ℝ≥0∞)) :=
  (OracleVerifier.rbrKnowledgeSoundnessOfNodes_iff_exists_locallyBounded _ _ _ _ _).mpr
    ⟨_, sampleChallengeKnowledgeStateFunction_locallyBounded N hN⟩

/-- **Every knowledge soundness statement of the checked challenge bounds the escape.** Let the
oracle verifier of the checked challenge be round-by-round knowledge sound with the node draw
`draw` and the node errors `ε`. Let the claim `(s, d)` have no witness in the input relation and
pass the check. Then the challenge drawn by `draw` carries `(f s c, d)` into the output relation,
at some witness, with probability at most the error at the challenge. -/
theorem sampleChallenge_prEvent_escape_le
    {draw : QueryImpl (challengeSpec oracleRoles
      (OracleProtocolSpec.challenge C OracleProtocolSpec.done)) ProbComp}
    {ε : ChallengeNode oracleRoles (OracleProtocolSpec.challenge C OracleProtocolSpec.done) →
      ℝ≥0∞}
    (hsound : (oracleVerifier (sampleChallenge (Wit := Wit) C check f)).rbrKnowledgeSoundnessOfNodes
      (fun x w => (x, w) ∈ relIn) (fun _ _ o w => (o, w) ∈ relOut) draw ε)
    (s : StmtIn) (d : In.Data) (hin : ∀ w, ((s, d), w) ∉ relIn) (hc : check s = true) :
    Pr{let c ← @id (ProbComp C) (draw ⟨.inl ⟨⟩, rfl⟩)}[∃ w, ((f s c, d), w) ∈ relOut] ≤
      ε ⟨.inl ⟨⟩, rfl⟩ := by
  rw [OracleVerifier.rbrKnowledgeSoundnessOfNodes_iff_nodes] at hsound
  have hb := prEvent_escape_le_of_rbrKnowledgeSoundnessOfNodes hsound rfl (s, d) hin
  refine le_trans (prEvent_mono _ _ _ ?_) hb
  rintro c ⟨w, hout⟩
  refine ⟨⟨⟩, w, rfl, ?_⟩
  rw [oracleVerifier_validAcceptance_iff, eval_sampleChallenge]
  exact ⟨by simpa using hc, hout⟩

/-- **No knowledge soundness of the checked challenge below error one.** Let the oracle verifier
of the checked challenge be round-by-round knowledge sound with the node draw `draw` and the node
errors `ε`. If some claim `(s, d)` with no witness in the input relation passes the check, and
every challenge `c` carries `(f s c, d)` into the output relation at some witness, then the error
at the challenge is at least `1`. -/
theorem sampleChallenge_one_le
    {draw : QueryImpl (challengeSpec oracleRoles
      (OracleProtocolSpec.challenge C OracleProtocolSpec.done)) ProbComp}
    {ε : ChallengeNode oracleRoles (OracleProtocolSpec.challenge C OracleProtocolSpec.done) →
      ℝ≥0∞}
    (hsound : (oracleVerifier (sampleChallenge (Wit := Wit) C check f)).rbrKnowledgeSoundnessOfNodes
      (fun x w => (x, w) ∈ relIn) (fun _ _ o w => (o, w) ∈ relOut) draw ε)
    (s : StmtIn) (d : In.Data) (hin : ∀ w, ((s, d), w) ∉ relIn) (hc : check s = true)
    (hesc : ∀ c, ∃ w, ((f s c, d), w) ∈ relOut) :
    1 ≤ ε ⟨.inl ⟨⟩, rfl⟩ := by
  have hb := sampleChallenge_prEvent_escape_le hsound s d hin hc
  exact ((prEvent_eq_one_iff _ _).mpr fun c _ => hesc c).symm.trans_le hb

end sampleChallenge

/-! ### Decoding the first message -/

section sendDecoded

variable {In Out : OracleBundle} {StmtIn StmtOut P P' Q M : Type} {rest : OracleProtocolSpec}

/-- **A script whose first message is read through a decoder.** The honest prover computes its
first message `m : M` and its next private state `p'` with the randomized `msg`, and sends the
encoding `enc s m : M'`. The verifier decodes the wire message `m'` as `dec s m'` and the script
continues with `k s (dec s m')`. The rest of the protocol `rest` does not depend on the message.

Both parties continue on the decoded branch `k s (dec s m')`. The prover does not keep the
continuation `k s m` of its original message. This differs from the leanVM script, where the
decoding changes only the first wire message and the honest prover keeps its original
continuation. The two agree when `dec s (enc s m) = m`, the left-inverse hypothesis of
`sendDecoded_perfectlyComplete`. Without it, a continuation that reads the decoded message can
give the honest run a different transcript. This does not affect the verifier's security.

The script reads

```
protocol
  input s, oracles o, witness p
  prover samples (m, p') ← msg s p o
  prover sends m' : M' := enc s m, witness p'
  run fun s => k s (dec s m')
```

Its continuation is the `run` line. -/
def sendDecoded (M' : Type) (enc : StmtIn → M → M') (dec : StmtIn → M' → M)
    (msg : StmtIn → P → In.Data → ProbComp (M × P'))
    (k : StmtIn → M → Choreo .oracle (.base In) Out P' Q StmtOut rest) :
    OracleScript StmtIn In StmtOut Out (OracleProtocolSpec.message M' fun _ => rest) P Q :=
  protocol
    input s, oracles o, witness p
    prover samples (m, p') ← msg s p o
    prover sends m' : M' := enc s m, witness p'
    run fun s => k s (dec s m')

/-- **The script that sends its first message as it is**: `sendDecoded` with the identity
encoding and decoding. The script reads

```
protocol
  input s, oracles o, witness p
  prover samples (m, p') ← msg s p o
  prover sends m : M := m, witness p'
  run fun s => k s m
```
-/
abbrev sendFirst (M : Type) (msg : StmtIn → P → In.Data → ProbComp (M × P'))
    (k : StmtIn → M → Choreo .oracle (.base In) Out P' Q StmtOut rest) :
    OracleScript StmtIn In StmtOut Out (OracleProtocolSpec.message M fun _ => rest) P Q :=
  protocol
    input s, oracles o, witness p
    prover samples (m, p') ← msg s p o
    prover sends m : M := m, witness p'
    run fun s => k s m

/-- On the transcript of the wire message `m'` followed by `tr`, the decoded script evaluates as
its continuation at the decoded message `dec s m'`. -/
theorem eval_sendDecoded {M' : Type} (enc : StmtIn → M → M') (dec : StmtIn → M' → M)
    (msg : StmtIn → P → In.Data → ProbComp (M × P'))
    (k : StmtIn → M → Choreo .oracle (.base In) Out P' Q StmtOut rest) (s : StmtIn)
    (d : In.Data) (m' : M') (tr : OracleTranscript rest) :
    (sendDecoded M' enc dec msg k s).eval d ⟨m', tr⟩ = (k s (dec s m')).eval d tr :=
  rfl

/-- **Completeness of the decoded script.** If the script that sends its first message as it is
(`sendFirst`) is perfectly complete, and decoding inverts encoding (`dec s (enc s m) = m`), then
the decoded script is perfectly complete between the same relations. -/
theorem sendDecoded_perfectlyComplete {M' : Type} {enc : StmtIn → M → M'}
    {dec : StmtIn → M' → M} {msg : StmtIn → P → In.Data → ProbComp (M × P')}
    {k : StmtIn → M → Choreo .oracle (.base In) Out P' Q StmtOut rest}
    {relIn : Set ((StmtIn × In.Data) × P)} {relOut : Set ((StmtOut × Out.Data) × Q)}
    (hdec : ∀ s m, dec s (enc s m) = m)
    (h : PerfectlyComplete (sendFirst M msg k) relIn relOut) :
    PerfectlyComplete (sendDecoded M' enc dec msg k) relIn relOut := by
  rintro ⟨s, d⟩ w hin obs hobs
  simp only [jointRun, sendDecoded, jointRunAux_send, mem_support_bind_iff, support_liftUnif,
    support_simulateQ_liftChalMessage, mem_support_pure_iff] at hobs
  obtain ⟨mp, hmp, res, hres, rfl⟩ := hobs
  obtain ⟨⟨m, p⟩, hm, rfl⟩ := mem_support_map_peel _ _ hmp
  dsimp only at hres
  rw [hdec] at hres
  apply h (s, d) w hin ⟨⟨m, res.1⟩, res.2⟩
  simp only [jointRun, sendFirst, jointRunAux_send, mem_support_bind_iff,
    support_liftUnif, support_simulateQ_liftChalMessage, mem_support_pure_iff]
  refine ⟨⟨m, p⟩, ?_, res, hres, rfl⟩
  rw [_root_.support_map]
  exact ⟨(m, p), hm, rfl⟩

/-! ### Reading the first message through a decoder -/

section decodeFirst

variable {S M M' : Type} {rest : OracleProtocolSpec} {WitIn : S → Type}
  {W : S → OracleTranscript (OracleProtocolSpec.message M fun _ => rest) → Type}
  {relIn : (stmt : S) → WitIn stmt → Prop}
  {validOutput : (stmt : S) → (tr : OracleTranscript (OracleProtocolSpec.message M fun _ => rest)) →
    W stmt tr → Prop}

/-- **A knowledge state function read through a decoder of the first message.** Let `F` be a
knowledge state function for a protocol whose first move is a message of type `M` and whose rest
`rest` does not depend on it. For a decoder `dec : S → M' → M`, this is the knowledge state
function for the same protocol with first message of type `M'`. Below the wire message `m'` on
the statement `stmt`, its witnesses, states and extraction maps are those of `F` below the decoded
message `dec stmt m'`. Before the first message they are those of `F`. A valid output on a wire
transcript must be valid for `F` on the decoded transcript (`hvalid`). -/
def _root_.Interactive.KnowledgeStateFunction.decodeFirst
    (F : KnowledgeStateFunction oracleRoles (OracleProtocolSpec.message M fun _ => rest) S W WitIn
      relIn validOutput)
    (dec : S → M' → M)
    {validOutput' : (stmt : S) →
      (tr : OracleTranscript (OracleProtocolSpec.message M' fun _ => rest)) →
      W stmt ⟨dec stmt tr.1, tr.2⟩ → Prop}
    (hvalid : ∀ stmt m' tr w, validOutput' stmt ⟨m', tr⟩ w → validOutput stmt ⟨dec stmt m', tr⟩ w) :
    KnowledgeStateFunction oracleRoles (OracleProtocolSpec.message M' fun _ => rest) S
      (fun stmt tr => W stmt ⟨dec stmt tr.1, tr.2⟩) WitIn relIn validOutput' where
  Witness stmt {_} pathPrefix history :=
    match pathPrefix, history with
    | .root _, _ => F.Witness stmt (.root _) ⟨⟩
    | .down _ tail, history =>
      F.Witness stmt (.down (dec stmt history.1.1) tail) ⟨⟨dec stmt history.1.1, rfl⟩, history.2⟩
  toFun stmt {_} pathPrefix history :=
    match pathPrefix, history with
    | .root _, _ => F.toFun stmt (.root _) ⟨⟩
    | .down _ tail, history =>
      F.toFun stmt (.down (dec stmt history.1.1) tail) ⟨⟨dec stmt history.1.1, rfl⟩, history.2⟩
  extractRoot := F.extractRoot
  extractStep stmt {_ _} pathPrefix history x :=
    match pathPrefix, history, x with
    | .root _, _, m' => F.extractStep stmt (.root _) ⟨⟩ (dec stmt m')
    | .down _ tail, history, x =>
      F.extractStep stmt (.down (dec stmt history.1.1) tail) ⟨⟨dec stmt history.1.1, rfl⟩,
        history.2⟩ x
  extractLeaf stmt pathPrefix history := by
    rcases pathPrefix with _ | ⟨_, tail⟩
    rcases history with ⟨⟨m', rfl⟩, history⟩
    exact F.extractLeaf stmt (.down (dec stmt m') tail) ⟨⟨dec stmt m', rfl⟩, history⟩
  emptyTranscript := F.emptyTranscript
  proverMove pathPrefix history stmt hsender x :=
    match pathPrefix, history, x with
    | .root _, _, m' => F.proverMove (.root _) ⟨⟩ stmt hsender (dec stmt m')
    | .down _ tail, history, x =>
      F.proverMove (.down (dec stmt history.1.1) tail) ⟨⟨dec stmt history.1.1, rfl⟩, history.2⟩
        stmt hsender x
  fullTranscript pathPrefix history stmt w hv := by
    rcases pathPrefix with _ | ⟨_, tail⟩
    rcases history with ⟨⟨m', rfl⟩, history⟩
    exact F.fullTranscript (.down (dec stmt m') tail) ⟨⟨dec stmt m', rfl⟩, history⟩ stmt w
      (hvalid stmt m' _ w hv)


/-- Backward extraction below the wire message `m'` is backward extraction of `F` below the
decoded message `dec stmt m'`. The output witness is transported to the completed transcript of
either side. -/
theorem _root_.Interactive.KnowledgeStateFunction.extractFrom_decodeFirst
    (F : KnowledgeStateFunction oracleRoles (OracleProtocolSpec.message M fun _ => rest) S W WitIn
      relIn validOutput)
    (dec : S → M' → M)
    {validOutput' : (stmt : S) →
      (tr : OracleTranscript (OracleProtocolSpec.message M' fun _ => rest)) →
      W stmt ⟨dec stmt tr.1, tr.2⟩ → Prop}
    (hvalid : ∀ stmt m' tr w, validOutput' stmt ⟨m', tr⟩ w → validOutput stmt ⟨dec stmt m', tr⟩ w)
    (stmt : S) (m' : M') : ∀ {t : OracleProtocolSpec} (tail : Cursor.Spine rest t)
      (history : PartialTranscriptAt oracleRoles tail) (tr : OracleTranscript t) {α : Type}
      (w : α)
      (e : α = (fun tr' : OracleTranscript (OracleProtocolSpec.message M' fun _ => rest) =>
        W stmt ⟨dec stmt tr'.1, tr'.2⟩)
          (PartialTranscriptAt.completeWith oracleRoles (.down m' tail) ⟨⟨m', rfl⟩, history⟩ tr))
      (e' : α = W stmt (PartialTranscriptAt.completeWith oracleRoles (.down (dec stmt m') tail)
        ⟨⟨dec stmt m', rfl⟩, history⟩ tr)),
      (F.decodeFirst dec hvalid).extractFrom stmt (.down m' tail) ⟨⟨m', rfl⟩, history⟩ tr
          (cast e w) =
        F.extractFrom stmt (.down (dec stmt m') tail) ⟨⟨dec stmt m', rfl⟩, history⟩ tr
          (cast e' w)
  | .pure _, _, _, _, _, _, _, _ => rfl
  | .liftBind _ _, tail, history, ⟨y, tr⟩, _, w, e, e' =>
    congrArg (F.extractStep stmt (.down (dec stmt m') tail) ⟨⟨dec stmt m', rfl⟩, history⟩ y)
      (KnowledgeStateFunction.extractFrom_decodeFirst F dec hvalid stmt m' (tail.comp _)
        (PartialTranscriptAt.snoc oracleRoles tail history y) tr w e e')

/-- **The decoded extractor is the original extractor on the decoded transcript.** Along the
transcript of the wire message `m'` followed by `tr`, the knowledge state function read through
the decoder extracts what `F` extracts along the decoded message `dec stmt m'` followed by
`tr`. -/
theorem _root_.Interactive.KnowledgeStateFunction.extractAlong_decodeFirst
    (F : KnowledgeStateFunction oracleRoles (OracleProtocolSpec.message M fun _ => rest) S W WitIn
      relIn validOutput)
    (dec : S → M' → M)
    {validOutput' : (stmt : S) →
      (tr : OracleTranscript (OracleProtocolSpec.message M' fun _ => rest)) →
      W stmt ⟨dec stmt tr.1, tr.2⟩ → Prop}
    (hvalid : ∀ stmt m' tr w, validOutput' stmt ⟨m', tr⟩ w → validOutput stmt ⟨dec stmt m', tr⟩ w)
    (stmt : S) (m' : M') (tr : OracleTranscript rest) (w : W stmt ⟨dec stmt m', tr⟩) :
    (F.decodeFirst dec hvalid).extractAlong stmt ⟨m', tr⟩ w =
      F.extractAlong stmt ⟨dec stmt m', tr⟩ w :=
  congrArg (fun z => F.extractRoot stmt (F.extractStep stmt (.root _) ⟨⟩ (dec stmt m') z))
    (KnowledgeStateFunction.extractFrom_decodeFirst F dec hvalid stmt m' (.root _) ⟨⟩ tr w _ _)

/-- **The local bound of the decoded knowledge state function.** Let the decoded protocol have
the node draw `draw'` and the node errors `ε'`. Suppose that for every wire message `m'`, the
state function of `F` below the decoded message `dec stmt m'` is bounded at the statement `stmt`
with the draw and errors that `draw'` and `ε'` have below `m'`. Then the knowledge state function
read through the decoder is bounded at `stmt` with `draw'` and `ε'`. -/
theorem _root_.Interactive.KnowledgeStateFunction.BoundedAt.decodeFirst
    {F : KnowledgeStateFunction oracleRoles (OracleProtocolSpec.message M fun _ => rest) S W WitIn
      relIn validOutput}
    {dec : S → M' → M}
    {validOutput' : (stmt : S) →
      (tr : OracleTranscript (OracleProtocolSpec.message M' fun _ => rest)) →
      W stmt ⟨dec stmt tr.1, tr.2⟩ → Prop}
    (hvalid : ∀ stmt m' tr w, validOutput' stmt ⟨m', tr⟩ w → validOutput stmt ⟨dec stmt m', tr⟩ w)
    {draw' : QueryImpl (challengeSpec oracleRoles (OracleProtocolSpec.message M' fun _ => rest))
      ProbComp}
    {ε' : ChallengeNode oracleRoles (OracleProtocolSpec.message M' fun _ => rest) → ℝ≥0∞}
    {stmt : S}
    (h : ∀ m', (F.child (dec stmt m')).BoundedAtOfNodes (drawChild oracleRoles draw' m')
      (errChild oracleRoles ε' m') stmt) :
    (F.decodeFirst dec hvalid).BoundedAtOfNodes draw' ε' stmt := by
  intro a next pathPrefix hr history
  cases pathPrefix with
  | root => cases hr
  | down _ tail =>
    obtain ⟨⟨m', rfl⟩, history⟩ := history
    exact h m' a next tail hr history

end decodeFirst

/-- On the wire message `m'` followed by `tr`, the decoded script accepts exactly when the script
that sends its first message as it is accepts on the decoded message `dec s m'` followed by
`tr`, with the same set of outputs. -/
theorem validAcceptance_sendDecoded {M' : Type} (enc : StmtIn → M → M') (dec : StmtIn → M' → M)
    (msg : StmtIn → P → In.Data → ProbComp (M × P'))
    (k : StmtIn → M → Choreo .oracle (.base In) Out P' Q StmtOut rest) (s : StmtIn)
    (d : In.Data) (m' : M') (tr : OracleTranscript rest)
    (L : Set (OracleVerifier.Output StmtOut Out)) :
    (oracleVerifier (sendDecoded M' enc dec msg k)).validAcceptance (s, d) ⟨m', tr⟩ L ↔
      (oracleVerifier (sendFirst M msg k)).validAcceptance (s, d) ⟨dec s m', tr⟩ L := by
  rw [oracleVerifier_validAcceptance_iff, oracleVerifier_validAcceptance_iff]
  rfl

section knowledge

variable {Wit WitOut M' : Type} {enc : StmtIn → M → M'} {dec : StmtIn → M' → M}
  {msg : StmtIn → P → In.Data → ProbComp (M × P')}
  {k : StmtIn → M → Choreo .oracle (.base In) Out P' Q StmtOut rest}
  {relIn : StmtIn × In.Data → Wit → Prop}
  {relOut : OracleVerifier.Output StmtOut Out → WitOut → Prop}

/-- **The knowledge state function of the decoded script.** Let `F` be a knowledge state function
of the script that sends its first message as it is (`sendFirst`). On the claim `(s, d)`, below
the wire message `m'`, the decoded script uses the branch of `F` below the decoded message
`dec s m'`: the same witnesses, states and extraction maps
(`KnowledgeStateFunction.decodeFirst`). -/
def sendDecodedKnowledgeStateFunction
    (F : (oracleVerifier (sendFirst M msg k)).KnowledgeStateFunction relIn (fun _ _ => relOut)) :
    (oracleVerifier (sendDecoded M' enc dec msg k)).KnowledgeStateFunction relIn
      (fun _ _ => relOut) :=
  F.decodeFirst (fun stmt => dec stmt.1) fun stmt m' tr _ hv =>
    (validAcceptance_sendDecoded enc dec msg k stmt.1 stmt.2 m' tr _).mp hv

/-- **The decoded extractor reads the original extractor at the decoded message.** Along the
wire message `m'` followed by `tr`, the knowledge state function of the decoded script extracts
from the output witness `w` what `F` extracts along the decoded message `dec s m'` followed by
`tr`. -/
theorem sendDecodedKnowledgeStateFunction_extractAlong
    (F : (oracleVerifier (sendFirst M msg k)).KnowledgeStateFunction relIn (fun _ _ => relOut))
    (s : StmtIn) (d : In.Data) (m' : M') (tr : OracleTranscript rest) (w : WitOut) :
    (sendDecodedKnowledgeStateFunction (enc := enc) (dec := dec) F).extractAlong (s, d) ⟨m', tr⟩ w =
      F.extractAlong (s, d) ⟨dec s m', tr⟩ w :=
  F.extractAlong_decodeFirst (fun stmt => dec stmt.1) _ (s, d) m' tr w

/-- **The local bound of the decoded script.** Let `F` be locally bounded with the node draw `draw`
and the node errors `ε`. Let the decoded script have the node draw `draw'` and the node errors
`ε'`, and suppose that below every wire message `m'` and every message `m` they restrict to the
draw and errors that `draw` and `ε` have below `m`. Then the knowledge state function of the
decoded script is locally bounded with `draw'` and `ε'`. -/
theorem sendDecodedKnowledgeStateFunction_locallyBounded
    {draw : QueryImpl (challengeSpec oracleRoles (OracleProtocolSpec.message M fun _ => rest))
      ProbComp}
    {ε : ChallengeNode oracleRoles (OracleProtocolSpec.message M fun _ => rest) → ℝ≥0∞}
    {draw' : QueryImpl (challengeSpec oracleRoles (OracleProtocolSpec.message M' fun _ => rest))
      ProbComp}
    {ε' : ChallengeNode oracleRoles (OracleProtocolSpec.message M' fun _ => rest) → ℝ≥0∞}
    (hdraw : ∀ m' m, drawChild oracleRoles draw' m' = drawChild oracleRoles draw m)
    (herr : ∀ m' m, errChild oracleRoles ε' m' = errChild oracleRoles ε m)
    {F : (oracleVerifier (sendFirst M msg k)).KnowledgeStateFunction relIn (fun _ _ => relOut)}
    (hF : F.LocallyBoundedOfNodes draw ε) :
    (sendDecodedKnowledgeStateFunction (enc := enc) (dec := dec) F).LocallyBoundedOfNodes
      draw' ε' := by
  rintro ⟨s, d⟩
  refine KnowledgeStateFunction.BoundedAt.decodeFirst (F := F) (dec := fun stmt => dec stmt.1)
    (stmt := (s, d)) _ fun m' => ?_
  rw [hdraw m' (dec s m'), herr m' (dec s m')]
  exact (hF (s, d)).child (dec s m')

/-- **Knowledge soundness of the decoded script at the same errors.** Let the script that sends
its first message as it is (`sendFirst`) be round-by-round knowledge sound with the node draw
`draw` and the node errors `ε`. Let the decoded script have the node draw `draw'` and the node
errors `ε'`, and suppose that below every wire message `m'` and every message `m` they restrict to
the draw and errors that `draw` and `ε` have below `m`. Then the decoded script is round-by-round
knowledge sound with `draw'` and `ε'`, for every decoder `dec`, injective or not. Its knowledge
state function is `sendDecodedKnowledgeStateFunction` of the original's, whose extractor on the
wire message `m'` is the original's on `dec s m'`. -/
theorem sendDecoded_rbrKnowledgeSoundness
    {draw : QueryImpl (challengeSpec oracleRoles (OracleProtocolSpec.message M fun _ => rest))
      ProbComp}
    {ε : ChallengeNode oracleRoles (OracleProtocolSpec.message M fun _ => rest) → ℝ≥0∞}
    {draw' : QueryImpl (challengeSpec oracleRoles (OracleProtocolSpec.message M' fun _ => rest))
      ProbComp}
    {ε' : ChallengeNode oracleRoles (OracleProtocolSpec.message M' fun _ => rest) → ℝ≥0∞}
    (hdraw : ∀ m' m, drawChild oracleRoles draw' m' = drawChild oracleRoles draw m)
    (herr : ∀ m' m, errChild oracleRoles ε' m' = errChild oracleRoles ε m)
    (h : (oracleVerifier (sendFirst M msg k)).rbrKnowledgeSoundnessOfNodes relIn
      (fun _ _ => relOut) draw ε) :
    (oracleVerifier (sendDecoded M' enc dec msg k)).rbrKnowledgeSoundnessOfNodes relIn
      (fun _ _ => relOut) draw' ε' := by
  obtain ⟨F, hF⟩ :=
    (OracleVerifier.rbrKnowledgeSoundnessOfNodes_iff_exists_locallyBounded _ _ _ _ _).mp h
  exact (OracleVerifier.rbrKnowledgeSoundnessOfNodes_iff_exists_locallyBounded _ _ _ _ _).mpr
    ⟨_, sendDecodedKnowledgeStateFunction_locallyBounded hdraw herr hF⟩

end knowledge

end sendDecoded

end Interactive.Choreo
