/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
import ArkLib.Interactive.Choreo.AttachWitness
import ArkLib.Interactive.Choreo.CompletenessError
import ArkLib.Interactive.Choreo.Draw
import Mathlib.Data.ZMod.Basic

/-!
# Tests for completeness with an error from bad events

The toy protocol has two stages over `ZMod 3`. In the first stage the prover sends its witness
`v` as an oracle (`Choreo.attachWitness`). In the second stage the verifier draws a challenge `r`
and outputs it. The output relation asks that `r ≠ v`. The honest run fails exactly when the
challenge hits the committed value, which happens with probability `1/3`.

1. The two stages and the toy protocol.
2. Completeness outside bad events: the first stage is perfectly complete, the second stage is
   complete outside the event `r = v`, read from the oracle data of its input claim, and
   `Choreo.CompleteOutside.bind` composes them. `Choreo.CompleteOutside.precompose` adds a prover
   update in front, and a separate theorem checks that the updated prover sends the updated
   witness.
3. A suffix event that changes with the prefix oracle payload: two prefix transcripts with the same
   path of the protocol spec and different payloads flag different challenges.
4. Completeness of the projected oracle reduction with error `1/3`, from
   `BadEventTree.bounded_append`, `BadEventTree.bounded_none` and the uniform sampler.
5. The private-bit fixture: an enumerated table of the challenges that a private-state-indexed
   family and a transcript-only family flag. It shows why the bad events of
   `Choreo.CompleteOutside` read the claim and not the prover's private state.
6. The new theorems use only the standard axioms.
-/

open Interactive Interactive.Choreo Interaction OracleComp PFunctor
open scoped Interactive.Choreo.ProtocolNotation ENNReal

namespace Choreo.CompletenessErrorTests

/-! ### 1. The stages -/

/-- Uniform challenges in `ZMod 3 = Fin 3`. -/
private instance : SampleableType (ZMod 3) := inferInstanceAs (SampleableType (Fin 3))

/-- The interface of the committed oracle: one query returns the whole value. -/
abbrev valInterface : OracleInterface (ZMod 3) := OracleInterface.instDefault

/-- The oracles after the value is sent: the empty input bundle and the value oracle. -/
abbrev Committed : OracleBundle := OracleBundle.empty.sum (OracleBundle.of (ZMod 3) valInterface)

/-- The protocol of the first stage: one oracle message. -/
abbrev commitProtocolSpec : OracleProtocolSpec :=
  OracleProtocolSpec.oracle (ZMod 3) valInterface OracleProtocolSpec.done

/-- The protocol of the second stage: one challenge. -/
abbrev challengeProtocolSpec : OracleProtocolSpec := OracleProtocolSpec.challenge
    (ZMod 3) OracleProtocolSpec.done

/-- The protocol of the toy protocol: the oracle message, then the challenge. -/
abbrev toyProtocolSpec : OracleProtocolSpec := FreeM.append commitProtocolSpec fun _ =>
    challengeProtocolSpec

/-- The first stage: the prover sends its witness `v` as an oracle. -/
def commitStep : OracleScript Unit OracleBundle.empty Unit Committed commitProtocolSpec
    (ZMod 3) Unit :=
  attachWitness valInterface

/-- The second stage: the verifier draws a challenge `r` and outputs it, with the oracles
unchanged. -/
def challengeStep : OracleScript Unit Committed (ZMod 3) Committed challengeProtocolSpec :=
  protocol
    input _c, oracles M
    verifier sends challenge r : ZMod 3
    output r, oracles M

/-- The toy protocol: send the value, then run the challenge stage. -/
def toy : OracleScript Unit OracleBundle.empty (ZMod 3) Committed toyProtocolSpec (ZMod 3) Unit :=
  fun x => (commitStep x).bind challengeStep

/-- The output relation: the challenge differs from the committed value. -/
def outRel : Set ((ZMod 3 × Committed.Data) × Unit) := {z | z.1.1 ≠ z.1.2.2}

/-! ### 2. Completeness outside bad events -/

/-- The bad event of the second stage on the input claim `q`: the challenge equals the committed
value, which `q` holds as oracle data. -/
def challengeBad (q : Unit × Committed.Data) : BadEventTree oracleRoles challengeProtocolSpec :=
  .oracleChallenge (fun r => r = q.2.2) fun _ => .done

/-- The bad events of the toy protocol: none in the first stage, then the event of the second
stage at the claim that the first stage's transcript gives. -/
def toyBad (q : Unit × OracleBundle.empty.Data) : BadEventTree oracleRoles toyProtocolSpec :=
  (BadEventTree.none commitProtocolSpec).append (p₂ := fun _ => challengeProtocolSpec) fun tr₁ =>
    challengeBad (evalClaim (commitStep q.1) q.2 tr₁)

/-- The first stage is perfectly complete, for every witness. -/
theorem commitStep_perfectlyComplete :
    PerfectlyComplete commitStep {_z | True} {z | z.1 ∈ (Set.univ : Set (Unit × Committed.Data))} :=
  attachWitness_perfectlyComplete (rel := fun _ _ => True) fun _ _ _ _ => Set.mem_univ _

/-- The second stage is complete outside its bad event: every honest run whose challenge differs
from the committed value accepts, and its output lies in `outRel`. -/
theorem challengeStep_completeOutside :
    CompleteOutside challengeStep {z | z.1 ∈ (Set.univ : Set (Unit × Committed.Data))} outRel
      challengeBad := by
  rintro stmt w - obs hobs hclean
  simp only [jointRun, challengeStep, jointRunAux_challenge, jointRunAux_finish,
    simulateQ_pure, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hobs
  obtain ⟨r, -, _, rfl, rfl⟩ := hobs
  refine ⟨rfl, fun hr => hclean (.inl hr)⟩

/-- **The toy protocol is complete outside its bad events**, by `CompleteOutside.bind`. -/
theorem toy_completeOutside : CompleteOutside toy {_z | True} outRel toyBad :=
  CompleteOutside.bind commitStep_perfectlyComplete.completeOutside challengeStep_completeOutside

/-- The toy protocol after a prover update that adds one to the witness. -/
def shiftedToy :
    OracleScript Unit OracleBundle.empty (ZMod 3) Committed toyProtocolSpec (ZMod 3) Unit :=
  fun x => .proverUpdate (fun w _ => pure (w + 1)) (toy x)

/-- The prover update keeps completeness outside the same bad events
(`CompleteOutside.precompose`). -/
theorem shiftedToy_completeOutside : CompleteOutside shiftedToy {_z | True} outRel toyBad :=
  toy_completeOutside.precompose (fun _ w => w + 1) fun _ _ _ => trivial

/-- On every possible outcome of the joint run of `shiftedToy` from the witness `w`, the prover
sends the updated witness `w + 1` as its oracle message, not `w`. -/
theorem shiftedToy_sends (w : ZMod 3) :
    ∀ obs ∈ support (jointRun shiftedToy () () w), obs.1.1 = w + 1 := by
  intro obs hobs
  simp only [shiftedToy, jointRun, jointRunAux_proverUpdate, liftUnif_pure, pure_bind] at hobs
  obtain ⟨o₁, h₁, o₂, -, ht, -⟩ := support_jointRunAux_bindPath_append
    (p₂ := fun _ => challengeProtocolSpec) (commitStep ()) (fun _ => challengeStep) (w + 1) () true
    obs hobs
  simp only [commitStep, attachWitness, withInputOracles, jointRunAux_sendOracle,
    jointRunAux_proverUpdate, jointRunAux_finish, liftUnif_pure, simulateQ_pure,
    mem_support_bind_iff, support_pure, Set.mem_singleton_iff, simulateQ_bind] at h₁
  obtain ⟨_, rfl, _, ⟨_, -, rfl⟩, rfl⟩ := h₁
  rw [ht]
  rfl

/-! ### 3. A suffix event that reads the prefix payload -/

/-- The transcript of the toy protocol with committed value `v` and challenge `r`. -/
abbrev toyTranscript (v r : ZMod 3) : Generic.Transcript oracleRoles toyProtocolSpec :=
  Generic.Transcript.append commitProtocolSpec (fun _ => challengeProtocolSpec) ⟨v, ⟨⟩⟩ ⟨r, ⟨⟩⟩

/-- A bad event of the toy protocol occurs exactly when the challenge equals the committed value. -/
theorem toyBad_occurs_iff (v r : ZMod 3) :
    (toyBad ((), ())).Occurs (toyTranscript v r) ↔ r = v := by
  rw [toyBad, BadEventTree.occurs_append]
  simp only [BadEventTree.occurs_none, false_or]
  exact ⟨fun h => h.elim id False.elim, .inl⟩

/-- The two prefix transcripts with payloads `0` and `1` have the same path of the protocol spec,
since an oracle message is not part of the path of the protocol spec. -/
example : Generic.Transcript.path (roles := oracleRoles) (s := commitProtocolSpec) ⟨(0 : ZMod 3),
    ⟨⟩⟩ =
    Generic.Transcript.path (roles := oracleRoles) (s := commitProtocolSpec) ⟨(1 : ZMod 3), ⟨⟩⟩ :=
  rfl

/-- On the same path of the protocol spec, the payload `0` flags the challenge `0` and the payload
`1` does not. -/
example : (toyBad ((), ())).Occurs (toyTranscript 0 0) ∧
    ¬ (toyBad ((), ())).Occurs (toyTranscript 1 0) := by
  rw [toyBad_occurs_iff, toyBad_occurs_iff]
  decide

/-! ### 4. Completeness with error `1/3` -/

/-- The bad event of the second stage has probability `1/3` under the uniform sampler, at every
claim. -/
theorem challengeBad_bounded (q : Unit × Committed.Data) :
    (challengeBad q).Bounded ⟨uniformDraw challengeProtocolSpec⟩ fun _ => 3⁻¹ := by
  refine ⟨?_, fun _ _ => trivial⟩
  change Pr{let r ← $ᵗ (ZMod 3)}[r = q.2.2] ≤ 3⁻¹
  rw [SampleableType.prEvent_uniformSample_eq_singleton, ZMod.card]
  rfl

/-- **Completeness of the toy protocol with error `1/3`.** The bad events of the toy protocol are
bounded by the errors that `combineDraw` combines from `0` on the first stage and `1/3` on the
second (`BadEventTree.bounded_append`). Every path meets one challenge node, and the largest path
sum is therefore at most `1/3`. -/
theorem toy_completeness :
    (oracleReduction toy).completeness (.ofStateless ⟨uniformDraw toyProtocolSpec⟩) {_z | True}
      outRel
      3⁻¹ := by
  have hb : ∀ stmt w, (stmt, w) ∈ {_z : (Unit × OracleBundle.empty.Data) × ZMod 3 | True} →
      (toyBad stmt).Bounded ⟨uniformDraw toyProtocolSpec⟩
        (combineDraw (m := fun _ => ℝ≥0∞) oracleRoles commitProtocolSpec (fun _ =>
          challengeProtocolSpec)
          0 fun _ _ => 3⁻¹) := by
    intro stmt _ _
    rw [uniformDraw_append]
    exact BadEventTree.bounded_append _ _ _ _ _ _ (BadEventTree.bounded_none _)
      fun _ _ => challengeBad_bounded _
  have herr : (⨆ path, ∑ c ∈ challengeNodesOn oracleRoles toyProtocolSpec path,
      combineDraw (m := fun _ => ℝ≥0∞) oracleRoles commitProtocolSpec (fun _ =>
        challengeProtocolSpec)
        0 (fun _ _ => 3⁻¹) c) ≤ 3⁻¹ := by
    refine (iSup_sum_challengeNodesOn_le_nsmul (k := 1) (fun c => ?_) fun path => ?_).trans
      (one_nsmul _).le
    · rcases c with ⟨_ | ⟨⟨⟩, _ | ⟨r, n⟩⟩, h⟩
      · exact nomatch h
      · exact le_rfl
      · exact n.elim
    · rcases path with ⟨⟨⟩, r, ⟨⟩⟩
      exact le_of_eq rfl
  let : MeasurableSpace (Outcome oracleRoles toyProtocolSpec
      (fun _ => OracleVerifier.Output (ZMod 3) Committed × Unit)
      (OracleVerifier.Output (ZMod 3) Committed)) := ⊤
  exact completeness_mono (toy_completeOutside.completeness hb) herr

/-! ### 5. The private-bit fixture

A prefix samples a private bit `b` and passes it to the suffix without a move. The suffix draws a
challenge `ch : Bool` and declares it bad when `ch = b`. Its honest prover sends the flag `ch = b`,
and the verifier checks the flag. For each private bit the suffix's bad event has probability
`1/2`. A family of bad events that reads only the transcript does not see `b`. To cover both
private bits it must flag every challenge that is bad for some bit, which is both challenges, and
its error is `1`. The table lists, for each private bit, the challenges each family flags. -/

/-- The challenges of the suffix. -/
def bitChallenges : List Bool := [false, true]

/-- The bad event of the suffix indexed by the private bit `b`: the challenge equals `b`. -/
abbrev PrivateBad (b ch : Bool) : Prop := ch = b

/-- The transcript-only family that covers both private bits: the challenge is bad for some
private bit. -/
abbrev TranscriptOnlyBad (ch : Bool) : Prop := ∃ b : Bool, PrivateBad b ch

/-- For each private bit `b`: the bit, the challenges that the family indexed by `b` flags, and the
challenges that the transcript-only family flags. -/
def privateBitTable : List (Bool × List Bool × List Bool) :=
  bitChallenges.map fun b =>
    (b, bitChallenges.filter fun ch => decide (PrivateBad b ch),
      bitChallenges.filter fun ch => decide (TranscriptOnlyBad ch))

-- The table evaluates. Its printed form is not part of the test.
#guard_msgs (drop info) in
#eval privateBitTable

/-- For each private bit `b`, the family indexed by `b` flags the challenge `b` only, and the
transcript-only family flags both challenges. -/
example : privateBitTable = [(false, [false], [false, true]), (true, [true], [false, true])] := by
  decide

/-- For each private bit, the family indexed by the bit flags one challenge of two, and the
transcript-only family flags two of two. -/
example : privateBitTable.map (fun row => (row.2.1.length, row.2.2.length)) = [(1, 2), (1, 2)] := by
  decide

/-- The transcript-only family flags every challenge. -/
example : ∀ ch, TranscriptOnlyBad ch := by
  decide

/-! ### 6. Axioms -/

run_cmd do
  for decl in [``Interactive.BadEventTree.occurs_none,
      ``Interactive.BadEventTree.bounded_none,
      ``Interactive.BadEventTree.occurs_append,
      ``Interactive.BadEventTree.bounded_append,
      ``Interactive.Choreo.jointRunAux_claim_eq_evalClaim,
      ``Interactive.Choreo.support_jointRunAux_bindPath_append,
      ``Interactive.Choreo.CompleteOutside.completeness,
      ``Interactive.Choreo.PerfectlyComplete.completeOutside,
      ``Interactive.Choreo.CompleteOutside.bind,
      ``Interactive.Choreo.CompleteOutside.precompose,
      ``Choreo.CompletenessErrorTests.challengeStep_completeOutside,
      ``Choreo.CompletenessErrorTests.toy_completeOutside,
      ``Choreo.CompletenessErrorTests.shiftedToy_completeOutside,
      ``Choreo.CompletenessErrorTests.shiftedToy_sends,
      ``Choreo.CompletenessErrorTests.toyBad_occurs_iff,
      ``Choreo.CompletenessErrorTests.challengeBad_bounded,
      ``Choreo.CompletenessErrorTests.toy_completeness] do
    for ax in ← Lean.collectAxioms decl do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax} in {decl}"

end Choreo.CompletenessErrorTests
