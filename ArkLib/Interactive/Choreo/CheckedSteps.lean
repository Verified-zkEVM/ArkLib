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
  `check s m` on the statement `s`, and the output statement is `out s m`.
* `Choreo.sampleChallenge C check f`: the verifier checks `check s`, draws a challenge `c : C`,
  and the output statement is `f s c`.
* `Choreo.sendDecoded M' enc dec msg k`: the prover sends its first message `m : M` encoded as
  `enc s m : M'`. The verifier decodes a wire message `m'` as `dec s m'` and continues with the
  script `k s (dec s m')`. `Choreo.sendFirst M msg k` is the same script without encoding.

A message carries no challenge, so `sendChecked` is knowledge sound at every error when the check
and the output relation imply the input relation at the same witness. Conversely, every knowledge
state function maps a passing message with an output in the output relation to some input
witness, possibly a different one. So if some message passes the check on a statement with no
witness, and its output claim is in the output relation at some witness, no knowledge state
function exists at all. The challenge step is knowledge sound at error `N / |C|` when the challenge
is drawn uniformly from `C` and at most `N` challenges are bad. For a statement that passes the
check and has no witness, every error at the challenge is at least the probability that the
challenge carries the statement into the output relation. Decoding the first message keeps
knowledge soundness at the same errors when the draw and the error after the first message do not
depend on it. The decoder need not be injective. Completeness needs `dec s (enc s m) = m`.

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

## Main statements

* `Choreo.sendChecked_perfectlyComplete`, `Choreo.sendChecked_rbrKnowledgeSoundness`: completeness
  and knowledge soundness at every error of the checked message.
* `Choreo.sendChecked_reflect`, `Choreo.sendChecked_not_rbrKnowledgeSoundness`: every knowledge
  state function of the checked message reflects a passing message into the input relation. So a
  message that passes the check on a claim with no witness, and whose output claim is in the
  output relation at some witness, rules out knowledge soundness.
* `Choreo.sampleChallenge_perfectlyComplete`, `Choreo.sampleChallenge_rbrKnowledgeSoundness`:
  completeness of the checked challenge, and knowledge soundness at error `N / |C|` when the
  challenge is drawn uniformly.
* `Choreo.card_sampleBadChallenge_le_of_unit`: with the witness `Unit`, the bad challenges are
  those that carry a claim outside the input relation into the output relation.
* `Choreo.sampleChallenge_prEvent_escape_le`, `Choreo.sampleChallenge_one_le`: for a claim with
  no witness that passes the check, the error of every knowledge soundness statement of the
  checked challenge bounds the probability that a challenge carries the claim into the output
  relation, and is at least `1` when every challenge does.
* `Choreo.sendDecoded_perfectlyComplete`, `Choreo.sendDecoded_rbrKnowledgeSoundness`: decoding the
  first message keeps completeness, and keeps the error bound of knowledge soundness when the
  draws and errors after the first message match.

## Implementation notes

* The checks of the two checked steps are `Choreo.check` steps named `"sendChecked"` and
  `"sampleChallenge"`. Their output oracles are `OracleMap.id`, the input oracles unchanged. In
  `sendDecoded`, the prover's `msg` may change its private state and the continuation `k` may
  change the output oracles.
* The verifier of `sampleChallenge` checks the statement before it draws the challenge. Neither
  `check` nor `f` reads the oracle data, which a verifier reaches only through queries.
* Knowledge soundness of `sendChecked` holds at every node error: its protocol has no challenge
  node.
* The decoded script reads the first message at the type `M'` and the rest of the protocol `rest`
  does not depend on it. The knowledge soundness transfer asks that the draw and the error below
  every first message are the same, so that the decoded message `dec s m'`, which depends on the
  statement, can choose the branch of the original state function.

## References

* [Bünz, B., Chiesa, A., Fenzi, G., Wang, W., *Linear-Time Accumulation Schemes*, ePrint
  2025/753][BCFW25]
-/

@[expose] public section

namespace Interactive.Choreo

open Interaction
open PFunctor FreeM Interaction.TwoParty.Lens OracleComp
open scoped ENNReal

/-! ### A checked prover message -/

section sendChecked

variable {In : OracleBundle} {StmtIn StmtOut Wit : Type}

/-- **A checked prover message.** The prover sends `honest s d w : M`, computed from the statement
`s`, the input oracle data `d` and its witness `w`. The verifier reads the message `m`, checks
`check s m` under the name `"sendChecked"` and outputs the statement `out s m`. The input oracles
and the witness pass through unchanged. -/
def sendChecked (M : Type) (honest : StmtIn → In.Data → Wit → M) (check : StmtIn → M → Bool)
    (out : StmtIn → M → StmtOut) :
    OracleScript StmtIn In StmtOut In
      (OracleProtocolSpec.message M fun _ => OracleProtocolSpec.done) Wit Wit :=
  fun s => .sendDet M (P' := fun _ => Wit) (fun w d => ⟨honest s d w, w⟩) fun m =>
    .check "sendChecked" (check s m) (.done (out s m) (OracleMap.id In))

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
  simp only [jointRun, sendChecked, sendDet, jointRunAux_send, liftUnif_pure,
    jointRunAux_check, done, jointRunAux_finish, simulateQ_pure, mem_support_bind_iff,
    mem_support_pure_iff] at hobs
  obtain ⟨_, rfl, _, rfl, rfl⟩ := hobs
  exact ⟨by simp [hc, VerifierComp.eval_pure], hout⟩

/-- **Knowledge soundness of the checked message at every error.** Suppose that a message `m`
passing the check, with an output claim `(out s m, d)` in the output relation at the witness `w`,
puts the claim `(s, d)` in the input relation at the same witness. Then the oracle verifier of the
checked message is round-by-round knowledge sound for every draw and every error. The extractor
keeps the witness. -/
theorem sendChecked_rbrKnowledgeSoundness
    (h : ∀ s d w m, check s m = true → ((out s m, d), w) ∈ relOut → ((s, d), w) ∈ relIn)
    (draw : QueryImpl (challengeSpec oracleRoles
      (OracleProtocolSpec.message M fun _ => OracleProtocolSpec.done)) ProbComp)
    (ε : ChallengeNode oracleRoles (OracleProtocolSpec.message M fun _ => OracleProtocolSpec.done) →
      ℝ≥0∞) :
    (oracleVerifier (sendChecked M honest check out)).rbrKnowledgeSoundnessOfNodes
      (fun x w => (x, w) ∈ relIn) (fun _ _ o w => (o, w) ∈ relOut) draw ε := by
  refine RBRKnowledgeCert.oracleVerifier_rbrKnowledgeSoundnessOfNodes _ _ _ _ _ ?_
  rintro ⟨s, d⟩
  refine .ofTree <| .messageKeep fun m => .done id ?_
  intro w hv
  have ha := (oracleVerifier_validAcceptance_iff _ _ _ _ _).mp hv
  rw [eval_sendChecked] at ha
  exact h s d w m (ha.1 _ List.mem_cons_self) ha.2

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
  fun s => .check "sampleChallenge" (check s)
    (.challenge C fun c => .done (f s c) (OracleMap.id In))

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
  simp only [jointRun, sampleChallenge, jointRunAux_check, jointRunAux_challenge, done,
    jointRunAux_finish, simulateQ_pure, mem_support_bind_iff, mem_support_pure_iff] at hobs
  obtain ⟨c, _, _, rfl, rfl⟩ := hobs
  exact ⟨by simp [hc, VerifierComp.eval_pure], hout c⟩

/-- **Knowledge soundness of the checked challenge at error `N / |C|`.** Let the challenge be
drawn uniformly from the finite type `C`. Suppose that every statement passing the check has at
most `N` bad challenges at every input oracle data. Then the oracle verifier of the checked
challenge is round-by-round knowledge sound with the error `N / |C|` at its challenge. The
extractor keeps the witness. -/
theorem sampleChallenge_rbrKnowledgeSoundness [SampleableType C] (N : ℕ)
    (hN : ∀ s d, check s = true → Nat.card {c // sampleBadChallenge relIn relOut f s d c} ≤ N) :
    (oracleVerifier (sampleChallenge (Wit := Wit) C check f)).rbrKnowledgeSoundnessOfNodes
      (fun x w => (x, w) ∈ relIn) (fun _ _ o w => (o, w) ∈ relOut)
      ⟨uniformDraw (OracleProtocolSpec.challenge C OracleProtocolSpec.done)⟩
      (fun _ => (N : ℝ≥0∞) / (Nat.card C : ℝ≥0∞)) := by
  refine RBRKnowledgeCert.oracleVerifier_rbrKnowledgeSoundnessOfNodes _ _ _ _ _ ?_
  rintro ⟨s, d⟩
  refine .ofTree <| .oracleChallenge (fun _ => Wit)
    (fun c w => check s = true ∧ ((f s c, d), w) ∈ relOut) (fun _ => id) ?_ fun c => .done id ?_
  · change Pr{let c ← $ᵗ C}[∃ w, ((s, d), w) ∉ relIn ∧
        check s = true ∧ ((f s c, d), w) ∈ relOut] ≤ (N : ℝ≥0∞) / Nat.card C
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
  · intro w hv
    have ha := (oracleVerifier_validAcceptance_iff _ _ _ _ _).mp hv
    rw [eval_sampleChallenge] at ha
    exact ⟨ha.1 _ List.mem_cons_self, ha.2⟩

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
first message `m : M` and its next private state with `msg`, and sends the encoding `enc s m : M'`.
The verifier decodes the wire message `m'` as `dec s m'` and the script continues with
`k s (dec s m')`. The rest of the protocol `rest` does not depend on the message. -/
def sendDecoded (M' : Type) (enc : StmtIn → M → M') (dec : StmtIn → M' → M)
    (msg : StmtIn → P → In.Data → ProbComp (M × P'))
    (k : StmtIn → M → Choreo .oracle (.base In) Out P' Q StmtOut rest) :
    OracleScript StmtIn In StmtOut Out (OracleProtocolSpec.message M' fun _ => rest) P Q :=
  fun s => .send M' (P' := fun _ => P') (fun p d => (fun x => ⟨enc s x.1, x.2⟩) <$> msg s p d)
    fun m' => k s (dec s m')

/-- **The script that sends its first message as it is**: `sendDecoded` with the identity
encoding and decoding. -/
abbrev sendFirst (M : Type) (msg : StmtIn → P → In.Data → ProbComp (M × P'))
    (k : StmtIn → M → Choreo .oracle (.base In) Out P' Q StmtOut rest) :
    OracleScript StmtIn In StmtOut Out (OracleProtocolSpec.message M fun _ => rest) P Q :=
  sendDecoded M (fun _ => id) (fun _ => id) msg k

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
  simp only [jointRun, sendFirst, sendDecoded, jointRunAux_send, mem_support_bind_iff,
    support_liftUnif, support_simulateQ_liftChalMessage, mem_support_pure_iff]
  refine ⟨⟨m, p⟩, ?_, res, hres, rfl⟩
  rw [_root_.support_map]
  exact ⟨(m, p), hm, rfl⟩

/-- A bounded state function gives a knowledge tree at each input, starting with the same
root witnesses and predicate. -/
private theorem nonempty_knowledgeTree {S : Type} {p : OracleProtocolSpec}
    {WitIn : S → Type} {W : S → OracleTranscript p → Type}
    {rel : (x : S) → WitIn x → Prop} {valid : (x : S) → (tr : OracleTranscript p) → W x tr → Prop}
    (F : KnowledgeStateFunction oracleRoles p S W WitIn rel valid)
    {draw : QueryImpl (challengeSpec oracleRoles p) ProbComp}
    {ε : ChallengeNode oracleRoles p → ℝ≥0∞} (x : S) (hb : F.BoundedAtOfNodes draw ε x) :
    Nonempty (RBRKnowledgeTree oracleRoles p (F.Witness x (.root _) ⟨⟩)
      (F.toFun x (.root _) ⟨⟩) (W x) (valid x) draw ε) := by
  induction p using FreeM.rec generalizing WitIn with
  | pure u =>
    cases u
    exact ⟨.done (F.extractLeaf x (.root _) ⟨⟩) (F.fullTranscript (.root _) ⟨⟩ x)⟩
  | liftBind a next ih =>
    have child (m : Move oracleRoles a) :=
      ih _ (F.child m) (draw := drawChild oracleRoles draw m) (ε := errChild oracleRoles ε m)
        (KnowledgeStateFunction.BoundedAt.child hb m)
    cases ho : owner oracleRoles a with
    | sender =>
      exact ⟨.proverMove ho _ _ (F.extractStep x (.root _) ⟨⟩)
        (F.proverMove (.root _) ⟨⟩ x ho) fun m => Classical.choice (child m)⟩
    | receiver =>
      refine ⟨.challenge ho _ _ (F.extractStep x (.root _) ⟨⟩) ?_
        fun m => Classical.choice (child m)⟩
      have bound := hb a next (.root _) ho ⟨⟩
      have he : prefixSampleAt oracleRoles (PrefixDraw.ofNodes oracleRoles draw) (.root _) ho ⟨⟩ =
          rootDraw oracleRoles a next draw ho := LawfulFunctor.id_map _
      rw [he] at bound
      exact bound

/-- **Knowledge soundness of the decoded script at the same errors.** Let the script that sends
its first message as it is (`sendFirst`) be round-by-round knowledge sound with the node draw
`draw` and the node errors `ε`. Let the decoded script have the node draw `draw'` and the node
errors `ε'`, and suppose that below every wire message `m'` and every message `m` they restrict to
the draw and errors that `draw` and `ε` have below `m`. Then the decoded script is round-by-round
knowledge sound with `draw'` and `ε'`, for every decoder `dec`, injective or not.

Unlike leanVM's `Security.decode`, the theorem only asserts that a bounded state function exists.
The proof chooses, below the wire message `m'`, a knowledge tree that starts with the root
predicate of the original's branch at `dec s m'`. The conclusion does not say that the extractors
after the first message agree. -/
theorem sendDecoded_rbrKnowledgeSoundness {Wit WitOut M' : Type} {enc : StmtIn → M → M'}
    {dec : StmtIn → M' → M} {msg : StmtIn → P → In.Data → ProbComp (M × P')}
    {k : StmtIn → M → Choreo .oracle (.base In) Out P' Q StmtOut rest}
    {relIn : StmtIn × In.Data → Wit → Prop}
    {relOut : OracleVerifier.Output StmtOut Out → WitOut → Prop}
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
  rw [OracleVerifier.rbrKnowledgeSoundnessOfNodes_iff_exists_locallyBounded] at h
  obtain ⟨F, hb⟩ := h
  refine RBRKnowledgeCert.oracleVerifier_rbrKnowledgeSoundnessOfNodes _ _ _ _ _ ?_
  rintro ⟨s, d⟩
  refine ⟨_, _, F.extractRoot (s, d), F.emptyTranscript (s, d), ?_⟩
  refine .message (fun m' => (F.child (dec s m')).Witness (s, d) (.root _) ⟨⟩)
    (fun m' => (F.child (dec s m')).toFun (s, d) (.root _) ⟨⟩)
    (fun m' => F.extractStep (s, d) (.root _) ⟨⟩ (dec s m'))
    (fun m' => F.proverMove (.root _) ⟨⟩ (s, d) rfl (dec s m')) ?_
  intro m'
  rw [hdraw m' (dec s m'), herr m' (dec s m')]
  have he : (fun (tr : OracleTranscript rest) (w : WitOut) =>
      (oracleVerifier (sendDecoded M' enc dec msg k)).validAcceptance (s, d)
        ⟨m', tr⟩ {o | relOut o w}) =
      (fun tr w => (oracleVerifier (sendFirst M msg k)).validAcceptance (s, d)
        ⟨dec s m', tr⟩ {o | relOut o w}) := by
    funext tr w
    rw [oracleVerifier_validAcceptance_iff, oracleVerifier_validAcceptance_iff]
    rfl
  rw [he]
  exact Classical.choice (nonempty_knowledgeTree (F.child (dec s m')) (s, d)
    ((hb (s, d)).child (dec s m')))

end sendDecoded

end Interactive.Choreo
