/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
import ArkLib.Interactive.Choreo.CheckedSteps

/-!
# Tests for the checked one-step scripts

This file tests `ArkLib.Interactive.Choreo.CheckedSteps`, ported from leanVM.

1. **A checked square root.** The prover sends a square root `m` of the claim `s`, and the verifier
   checks `m * m = s`. The check fails on a wrong message. The step is complete, and knowledge
   sound at every error because the check and the output relation imply the input relation. Its
   extractor returns the output witness.
2. **A check that passes without a witness.** With a check that always passes and an empty input
   relation, the checked message has no knowledge soundness statement at all.
3. **A checked challenge.** The verifier draws a bit `c` and outputs `s || c`. The claim `true`
   is the language. From the claim `false` exactly one of the two challenges is bad, so the error
   is `1 / 2`. A failed check rejects every challenge. The extractor returns the output witness.
4. **Error one.** If every challenge carries a claim with no witness into the output relation,
   every knowledge soundness statement has error at least `1` at the challenge, and the uniform
   bound `N / |C|` with `N = |C|` attains it.
5. **A decoder that is not injective.** The wire message is a natural number, read as its parity.
   The wire messages `0` and `2` decode to the same message, and the decoded script is complete
   and knowledge sound at the original's errors. A second suffix draws a uniform bit `c` after
   the bit `b` and outputs `b && c`. From the empty input relation into the claim `true`, the
   original is knowledge sound at error `1 / 2`, and the parity decoder keeps that error. With
   Boolean witnesses, the decoded extractor on a wire message is the original extractor on its
   parity: on the wire message `2` it returns `true` from `true` and `false` from `false`, and it
   negates when the original's leaf map does.
6. **Regression tests for the results that ArkLib already has.** The uniform root draw (leanVM's
   front verifiers), the composition of two checked steps (leanVM's `Append`), a step that maps
   the statement and sends nothing (leanVM's `PassThrough`) and a query followed by a check
   (leanVM's `Commit`).

Every script written out by hand in this file uses the `protocol` notation
(`ArkLib.Interactive.Choreo.Notation`): the continuations `afterBit` and `andAfter` of the decoded
scripts, the composition `sqrtThenChallenge` as two `run` lines, the pass-through `doubleStep` and
the question `commitQuestion`. The other scripts are built from the library definitions, and
`sendTrue` is a prover message function, not a script.

## References

* `ArkLib.Interactive.Choreo.CheckedSteps`, the statements under test.
-/

open Interactive Interactive.Choreo Interaction OracleComp PFunctor
open scoped Interactive.Choreo.ProtocolNotation ENNReal

namespace Choreo.CheckedStepsTests

/-! ### 1. A checked square root -/

/-- The input relation: the witness is a square root of the claim. -/
def sqrtRel : Set ((ℕ × OracleBundle.empty.Data) × ℕ) := {z | z.2 * z.2 = z.1.1}

/-- The output relation: the witness is the output statement. -/
def eqRel : Set ((ℕ × OracleBundle.empty.Data) × ℕ) := {z | z.2 = z.1.1}

/-- The prover sends its witness, the verifier checks that it squares to the claim and outputs
it. -/
def sqrtStep : OracleScript ℕ OracleBundle.empty ℕ OracleBundle.empty
    (OracleProtocolSpec.message ℕ fun _ => OracleProtocolSpec.done) ℕ ℕ :=
  sendChecked ℕ (fun _ _ w => w) (fun s m => m * m == s) fun _ m => m

/-- The check passes on a square root. -/
example : ((sqrtStep 9).eval () ⟨(3 : ℕ), ⟨⟩⟩).1 = [⟨"sendChecked", true⟩] := by decide

/-- The check fails on a message that is not a square root, and the verifier rejects. -/
example : ((sqrtStep 9).eval () ⟨(4 : ℕ), ⟨⟩⟩).1.all VerifierCheck.holds = false := by decide

/-- The output statement is the message, whether the check passes or not. -/
example : ((sqrtStep 9).eval () ⟨(4 : ℕ), ⟨⟩⟩).2.1 = 4 := by decide

/-- The checked square root is perfectly complete: the honest message is the witness. -/
example : PerfectlyComplete sqrtStep sqrtRel eqRel :=
  sendChecked_perfectlyComplete fun _ _ _ h => ⟨by simpa [sqrtRel] using h, rfl⟩

/-- A passing message equal to the output witness is a square root of the claim. -/
theorem sqrt_reflect (s : ℕ) (d : OracleBundle.empty.Data) (w m : ℕ)
    (hc : (m * m == s) = true) (hout : ((m, d), w) ∈ eqRel) : ((s, d), w) ∈ sqrtRel := by
  change w = m at hout
  simpa [sqrtRel, hout] using hc

/-- The checked square root is round-by-round knowledge sound at every error: a passing message
equal to the output witness is a square root of the claim. -/
example (draw : QueryImpl (challengeSpec oracleRoles
      (OracleProtocolSpec.message ℕ fun _ => OracleProtocolSpec.done)) ProbComp)
    (ε : ChallengeNode oracleRoles (OracleProtocolSpec.message ℕ fun _ => OracleProtocolSpec.done) →
      ℝ≥0∞) :
    (oracleVerifier sqrtStep).rbrKnowledgeSoundnessOfNodes (fun x w => (x, w) ∈ sqrtRel)
      (fun _ _ o w => (o, w) ∈ eqRel) draw ε :=
  sendChecked_rbrKnowledgeSoundness sqrt_reflect draw ε

/-- The extractor of the checked square root returns the output witness, here `3` along the
message `3` on the claim `9`. -/
example : (sendCheckedKnowledgeStateFunction (honest := fun _ _ w => w) sqrt_reflect).extractAlong
    (9, ()) ⟨(3 : ℕ), ⟨⟩⟩ 3 = some 3 :=
  sendCheckedKnowledgeStateFunction_extractAlong _ _ _ _

/-! ### 2. A check that passes without a witness -/

/-- The checked message whose check always passes. -/
def openStep : OracleScript ℕ OracleBundle.empty ℕ OracleBundle.empty
    (OracleProtocolSpec.message ℕ fun _ => OracleProtocolSpec.done) ℕ ℕ :=
  sendChecked ℕ (fun _ _ w => w) (fun _ _ => true) fun _ m => m

/-- The check of `openStep` passes on every message. -/
example (s m : ℕ) : ((openStep s).eval () ⟨m, ⟨⟩⟩).1.all VerifierCheck.holds = true := rfl

/-- **Challenge-free impossibility.** From the empty input relation, the message `0` passes and
reaches the output relation, so `openStep` has no knowledge soundness statement at any draw and
error. -/
example (draw : QueryImpl (challengeSpec oracleRoles
      (OracleProtocolSpec.message ℕ fun _ => OracleProtocolSpec.done)) ProbComp)
    (ε : ChallengeNode oracleRoles (OracleProtocolSpec.message ℕ fun _ => OracleProtocolSpec.done) →
      ℝ≥0∞) :
    ¬ (oracleVerifier openStep).rbrKnowledgeSoundnessOfNodes
      (fun x w => (x, w) ∈ (∅ : Set ((ℕ × OracleBundle.empty.Data) × ℕ)))
      (fun _ _ o w => (o, w) ∈ eqRel) draw ε :=
  sendChecked_not_rbrKnowledgeSoundness 0 () (fun _ h => h) 0 rfl 0 rfl

/-- Every knowledge state function of `sqrtStep` reflects a passing message: the square root `3`
of `9` with the output witness `3` gives a witness of the claim `9`. -/
example (F : (oracleVerifier sqrtStep).KnowledgeStateFunction (fun x w => (x, w) ∈ sqrtRel)
      (fun _ _ o (w : ℕ) => (o, w) ∈ eqRel)) :
    ∃ w', ((9, ()), w') ∈ sqrtRel :=
  sendChecked_reflect F 9 () 3 rfl 3 rfl

/-! ### 3. A checked challenge -/

/-- The input relation: the claim is `true`. -/
def trueRel : Set ((Bool × OracleBundle.empty.Data) × Unit) := {z | z.1.1 = true}

/-- The verifier checks nothing, draws a bit `c` and outputs `s || c`. -/
def orStep : OracleScript Bool OracleBundle.empty Bool OracleBundle.empty
    (OracleProtocolSpec.challenge Bool OracleProtocolSpec.done) Unit Unit :=
  sampleChallenge Bool (fun _ => true) fun s c => s || c

/-- The verifier that checks the claim first: it rejects the claim `false` at every challenge. -/
def guardedOrStep : OracleScript Bool OracleBundle.empty Bool OracleBundle.empty
    (OracleProtocolSpec.challenge Bool OracleProtocolSpec.done) Unit Unit :=
  sampleChallenge Bool (fun s => s) fun s c => s || c

/-- The check of `guardedOrStep` fails on the claim `false`, at either challenge. -/
example : ∀ c : Bool, ((guardedOrStep false).eval () ⟨c, ⟨⟩⟩).1 = [⟨"sampleChallenge", false⟩] :=
  by decide

/-- On the claim `false`, the challenge `true` carries `orStep` into the language. -/
example : ((orStep false).eval () ⟨true, ⟨⟩⟩).2.1 = true := by decide

/-- On the claim `false`, the challenge `false` keeps `orStep` outside the language. -/
example : ((orStep false).eval () ⟨false, ⟨⟩⟩).2.1 = false := by decide

/-- From the claim `false`, exactly one challenge of two is bad. -/
example : Nat.card {c // sampleBadChallenge trueRel trueRel (fun s c => s || c) false () c} = 1 :=
  by simp [sampleBadChallenge, trueRel]

/-- From the claim `true`, no challenge is bad. -/
example : Nat.card {c // sampleBadChallenge trueRel trueRel (fun s c => s || c) true () c} = 0 :=
  by simp [sampleBadChallenge, trueRel]

/-- With the witness `Unit`, the count of bad challenges equals the count of challenges that carry
the claim into the output relation when `s = false`, and no challenge is bad when `s = true`. -/
example (s : Bool) :
    Nat.card {c // sampleBadChallenge trueRel trueRel (fun s c => s || c) s () c} ≤ 1 :=
  card_sampleBadChallenge_le_of_unit (In := OracleBundle.empty) (relIn := trueRel)
    (relOut := trueRel) 1 s () fun hs => by
      change s ≠ true at hs
      simp [trueRel, Bool.eq_false_iff.2 hs]

/-- **Knowledge soundness at error `1 / 2`.** -/
example : (oracleVerifier orStep).rbrKnowledgeSoundnessOfNodes (fun x w => (x, w) ∈ trueRel)
    (fun _ _ o w => (o, w) ∈ trueRel)
    ⟨uniformDraw (OracleProtocolSpec.challenge Bool OracleProtocolSpec.done)⟩
    (fun _ => (1 : ℝ≥0∞) / (Nat.card Bool : ℝ≥0∞)) :=
  sampleChallenge_rbrKnowledgeSoundness 1 fun s d _ => by
    cases s <;> simp [sampleBadChallenge, trueRel]

/-- The extractor of the checked challenge returns the output witness. -/
example : (sampleChallengeKnowledgeStateFunction (Wit := Unit) (C := Bool)
    (In := OracleBundle.empty) (check := fun _ => true) (f := fun s c => s || c) (relIn := trueRel)
    (relOut := trueRel)).extractAlong (false, ()) ⟨true, ⟨⟩⟩ () = some () :=
  sampleChallengeKnowledgeStateFunction_extractAlong _ _ _

/-- `orStep` is complete from the language to the language. -/
example : PerfectlyComplete orStep trueRel trueRel :=
  sampleChallenge_perfectlyComplete fun s d w h => ⟨rfl, fun c => by
    change s = true at h
    simp [trueRel, h]⟩

/-- **Every bound on `orStep` is at least the escape probability.** From the claim `false`, the
uniform challenge reaches the language with probability `1 / 2`, so every error at the challenge
is at least `1 / 2`. -/
example {ε : ChallengeNode oracleRoles (OracleProtocolSpec.challenge Bool OracleProtocolSpec.done) →
      ℝ≥0∞}
    (h : (oracleVerifier orStep).rbrKnowledgeSoundnessOfNodes (fun x w => (x, w) ∈ trueRel)
      (fun _ _ o w => (o, w) ∈ trueRel)
      ⟨uniformDraw (OracleProtocolSpec.challenge Bool OracleProtocolSpec.done)⟩ ε) :
    1 / 2 ≤ ε ⟨.inl ⟨⟩, rfl⟩ := by
  have := sampleChallenge_prEvent_escape_le h false () (fun _ h => by simp [trueRel] at h) rfl
  refine le_trans ?_ this
  calc
    (1 / 2 : ℝ≥0∞) = Pr{let c ← ($ᵗ Bool : ProbComp Bool)}[c = true] := by
      rw [SampleableType.prEvent_uniformSample_eq_singleton, Fintype.card_bool, Nat.cast_ofNat,
        one_div]
    _ ≤ _ := prEvent_mono _ _ _ fun _ hc => ⟨(), hc⟩

/-! ### 4. Error one -/

/-- The verifier outputs the challenge itself. -/
def echoStep : OracleScript Bool OracleBundle.empty Bool OracleBundle.empty
    (OracleProtocolSpec.challenge Bool OracleProtocolSpec.done) Unit Unit :=
  sampleChallenge Bool (fun _ => true) fun _ c => c

/-- **Error one.** From the empty input relation into every output, every challenge escapes, so
every knowledge soundness statement of `echoStep` has error at least `1`. -/
example {draw : QueryImpl (challengeSpec oracleRoles
      (OracleProtocolSpec.challenge Bool OracleProtocolSpec.done)) ProbComp}
    {ε : ChallengeNode oracleRoles (OracleProtocolSpec.challenge Bool OracleProtocolSpec.done) →
      ℝ≥0∞}
    (h : (oracleVerifier echoStep).rbrKnowledgeSoundnessOfNodes
      (fun x w => (x, w) ∈ (∅ : Set ((Bool × OracleBundle.empty.Data) × Unit)))
      (fun _ _ o w => (o, w) ∈ (Set.univ : Set ((Bool × OracleBundle.empty.Data) × Unit)))
      draw ε) :
    1 ≤ ε ⟨.inl ⟨⟩, rfl⟩ :=
  sampleChallenge_one_le h false () (fun _ h => h) rfl fun _ => ⟨(), trivial⟩

/-- The bound `N / |C|` with `N = |C| = 2` attains error one for `echoStep`. -/
example : (oracleVerifier echoStep).rbrKnowledgeSoundnessOfNodes
    (fun x w => (x, w) ∈ (∅ : Set ((Bool × OracleBundle.empty.Data) × Unit)))
    (fun _ _ o w => (o, w) ∈ (Set.univ : Set ((Bool × OracleBundle.empty.Data) × Unit)))
    ⟨uniformDraw (OracleProtocolSpec.challenge Bool OracleProtocolSpec.done)⟩
    (fun _ => (2 : ℕ) / (Nat.card Bool : ℝ≥0∞)) :=
  sampleChallenge_rbrKnowledgeSoundness 2 fun _ _ _ => by
    refine (Finite.card_subtype_le _).trans ?_
    simp

/-! ### 5. A decoder that is not injective -/

/-- The encoding of a bit as a wire message: `0` for `true`, `1` for `false`. -/
def encBit (_ : Unit) (b : Bool) : ℕ := if b then 0 else 1

/-- The decoding of a wire message as its parity: every even number is `true`. -/
def decBit (_ : Unit) (n : ℕ) : Bool := n % 2 == 0

/-- After the bit `b`, the verifier checks that `b` is `true` and outputs it. -/
def afterBit (_ : Unit) :
    Bool → Choreo .oracle (.base OracleBundle.empty) OracleBundle.empty Unit Unit Bool
      OracleProtocolSpec.done :=
  protocol
    input b, oracles o
    verifier checks "bit" : b = true
    output b, oracles o

/-- The honest prover sends the bit `true`. This is the prover's randomized message function
`msg` of `sendDecoded`, not a script, so it is an ordinary term. -/
def sendTrue (_ : Unit) (_ : Unit) (_ : OracleBundle.empty.Data) : ProbComp (Bool × Unit) :=
  pure (true, ())

/-- The script that reads its bit on the wire through `decBit`. -/
def wireStep : OracleScript Unit OracleBundle.empty Bool OracleBundle.empty
    (OracleProtocolSpec.message ℕ fun _ => OracleProtocolSpec.done) Unit Unit :=
  sendDecoded ℕ encBit decBit sendTrue afterBit

/-- Decoding inverts encoding. -/
example : ∀ b, decBit () (encBit () b) = b := by decide

/-- The decoder is not injective: the wire messages `0` and `2` evaluate alike. -/
example : (wireStep ()).eval () ⟨(0 : ℕ), ⟨⟩⟩ = (wireStep ()).eval () ⟨(2 : ℕ), ⟨⟩⟩ := by decide

/-- The wire message `1` decodes to `false`, and its check fails. -/
example : ((wireStep ()).eval () ⟨(1 : ℕ), ⟨⟩⟩).1 = [⟨"bit", false⟩] := by decide

/-- The decoded script is complete: the honest bit `true` passes the check, and the output claim
is in `trueRel`. -/
example : PerfectlyComplete wireStep Set.univ trueRel :=
  sendDecoded_perfectlyComplete (by decide) fun _ _ _ obs hobs => by
    simp only [jointRun, sendFirst, sendTrue, jointRunAux_send, mem_support_bind_iff,
      support_liftUnif, support_simulateQ_liftChalMessage, _root_.support_map, support_pure,
      Set.mem_singleton_iff] at hobs
    obtain ⟨_, ⟨_, rfl, rfl⟩, res, hres, rfl⟩ := hobs
    simp only [afterBit, withInputOracles, jointRunAux_finish, support_pure,
      Set.mem_singleton_iff] at hres
    subst hres
    exact ⟨rfl, rfl⟩

/-- The decoded script is knowledge sound at the original's errors, though `decBit` is not
injective. The protocol has no challenge, so the draws below every message agree. -/
example {relIn : Unit × OracleBundle.empty.Data → Unit → Prop}
    {relOut : OracleVerifier.Output Bool OracleBundle.empty → Unit → Prop}
    {draw : QueryImpl (challengeSpec oracleRoles
      (OracleProtocolSpec.message Bool fun _ => OracleProtocolSpec.done)) ProbComp}
    {ε : ChallengeNode oracleRoles
      (OracleProtocolSpec.message Bool fun _ => OracleProtocolSpec.done) → ℝ≥0∞}
    {draw' : QueryImpl (challengeSpec oracleRoles
      (OracleProtocolSpec.message ℕ fun _ => OracleProtocolSpec.done)) ProbComp}
    {ε' : ChallengeNode oracleRoles
      (OracleProtocolSpec.message ℕ fun _ => OracleProtocolSpec.done) → ℝ≥0∞}
    (h : (oracleVerifier (sendFirst Bool sendTrue afterBit)).rbrKnowledgeSoundnessOfNodes relIn
      (fun _ _ => relOut) draw ε) :
    (oracleVerifier wireStep).rbrKnowledgeSoundnessOfNodes relIn (fun _ _ => relOut) draw' ε' :=
  sendDecoded_rbrKnowledgeSoundness
    (fun _ _ => QueryImpl.ext fun q => PEmpty.elim q.val)
    (fun _ _ => funext fun q => PEmpty.elim q.val) h

/-- A knowledge state function of the script that sends its bit as it is, with Boolean witnesses
and relations that accept both witnesses. Its leaf map is `leaf`, and every other extraction map
keeps the witness. -/
def bitKnowledgeStateFunction (leaf : Bool → Bool) :
    (oracleVerifier (sendFirst Bool sendTrue afterBit)).KnowledgeStateFunction
      (fun _ (_ : Bool) => True) (fun _ _ _ (_ : Bool) => True) :=
  RBRKnowledgeCert.toKnowledgeStateFunction
    (draw := ⟨uniformDraw (OracleProtocolSpec.message Bool fun _ => OracleProtocolSpec.done)⟩)
    (ε := 0) _ _ fun _ => .ofTree <| .messageKeep fun _ => .done leaf fun _ _ => trivial

/-- The knowledge state function of `wireStep` read through the parity decoder from
`bitKnowledgeStateFunction leaf`. -/
abbrev wireKnowledgeStateFunction (leaf : Bool → Bool) :
    (oracleVerifier wireStep).KnowledgeStateFunction
      (fun _ (_ : Bool) => True) (fun _ _ _ (_ : Bool) => True) :=
  sendDecodedKnowledgeStateFunction (bitKnowledgeStateFunction leaf)

/-- **The decoded extractor keeps distinct witnesses apart.** On the wire message `2`, which decodes
to `true`, the decoded state function built from the one that keeps the witness extracts `true`
from `true` and `false` from `false`. A constant or negating leaf map would fail one of the two. -/
example : (wireKnowledgeStateFunction id).extractAlong ((), ()) ⟨(2 : ℕ), ⟨⟩⟩ true = some true :=
  rfl

/-- The decoded extractor on the wire message `2` extracts `false` from `false`. -/
example : (wireKnowledgeStateFunction id).extractAlong ((), ()) ⟨(2 : ℕ), ⟨⟩⟩ false = some false :=
  rfl

/-- **The decoded extractor is the original extractor on the decoded message**, for both witnesses
and the wire messages `0` to `3`, whose parities cover both bits, with the leaf map that keeps the
witness and the one that negates it. -/
example : ∀ leaf ∈ [id, not], ∀ w : Bool, ∀ n : Fin 4,
    (wireKnowledgeStateFunction leaf).extractAlong ((), ()) ⟨n.val, ⟨⟩⟩ w =
      (bitKnowledgeStateFunction leaf).extractAlong ((), ()) ⟨decBit () n.val, ⟨⟩⟩ w := by
  decide

/-- The same equation from `sendDecodedKnowledgeStateFunction_extractAlong`, at every wire message
and witness. -/
example (leaf : Bool → Bool) (n : ℕ) (w : Bool) :
    (wireKnowledgeStateFunction leaf).extractAlong ((), ()) ⟨n, ⟨⟩⟩ w =
      (bitKnowledgeStateFunction leaf).extractAlong ((), ()) ⟨decBit () n, ⟨⟩⟩ w :=
  sendDecodedKnowledgeStateFunction_extractAlong (enc := encBit) (dec := decBit)
    (bitKnowledgeStateFunction leaf) () () n ⟨⟩ w

/-- With the negating leaf map, the decoded extractor negates too: it returns the original's
branch at the decoded message, not a fixed extractor. -/
example : (wireKnowledgeStateFunction not).extractAlong ((), ()) ⟨(2 : ℕ), ⟨⟩⟩ true = some false :=
  rfl

/-- A knowledge state function of the script that sends its bit as it is, whose leaf map depends on
the bit: it keeps the witness after `true` and negates it after `false`. -/
def branchKnowledgeStateFunction :
    (oracleVerifier (sendFirst Bool sendTrue afterBit)).KnowledgeStateFunction
      (fun _ (_ : Bool) => True) (fun _ _ _ (_ : Bool) => True) :=
  RBRKnowledgeCert.toKnowledgeStateFunction
    (draw := ⟨uniformDraw (OracleProtocolSpec.message Bool fun _ => OracleProtocolSpec.done)⟩)
    (ε := 0) _ _ fun _ =>
      .ofTree <| .messageKeep fun b => .done (if b then id else not) fun _ _ => trivial

/-- **The decoded extractor follows the decoded branch.** On the wire message `1`, which decodes
to `false`, the decoded extractor negates the output witness `true`. -/
example : (sendDecodedKnowledgeStateFunction (enc := encBit) (dec := decBit)
    branchKnowledgeStateFunction).extractAlong ((), ()) ⟨(1 : ℕ), ⟨⟩⟩ true = some false :=
  rfl

/-- On the wire message `2`, which decodes to `true`, the decoded extractor keeps the output
witness `true`. -/
example : (sendDecodedKnowledgeStateFunction (enc := encBit) (dec := decBit)
    branchKnowledgeStateFunction).extractAlong ((), ()) ⟨(2 : ℕ), ⟨⟩⟩ true = some true :=
  rfl

/-- After the bit `b`, the verifier draws a bit `c` and outputs `b && c`. -/
def andAfter (_ : Unit) :
    Bool → Choreo .oracle (.base OracleBundle.empty) OracleBundle.empty Unit Unit Bool
      (OracleProtocolSpec.challenge Bool OracleProtocolSpec.done) :=
  protocol
    input b, oracles o
    verifier sends challenge c : Bool
    output b && c, oracles o

/-- The protocol of a first message of type `X` followed by a challenge bit. -/
abbrev msgThenBit (X : Type) : OracleProtocolSpec :=
  OracleProtocolSpec.message X fun _ => OracleProtocolSpec.challenge Bool OracleProtocolSpec.done

/-- The script that reads its bit on the wire through `decBit` and then draws a challenge. -/
def wireAndStep : OracleScript Unit OracleBundle.empty Bool OracleBundle.empty (msgThenBit ℕ)
    Unit Unit :=
  sendDecoded ℕ encBit decBit sendTrue andAfter

/-- **The original bound.** From the empty input relation, the output `b && c` is `true` only if
the uniform challenge `c` is `true`, so the script that sends its bit as it is has error `1 / 2`. -/
theorem andFirst_rbrKnowledgeSoundness :
    (oracleVerifier (sendFirst Bool sendTrue andAfter)).rbrKnowledgeSoundnessOfNodes
      (fun _ (_ : Unit) => False) (fun _ _ o w => (o, w) ∈ trueRel)
      ⟨uniformDraw (msgThenBit Bool)⟩ (fun _ => 1 / 2) := by
  refine RBRKnowledgeCert.oracleVerifier_rbrKnowledgeSoundnessOfNodes _ _ _ _ _ ?_
  rintro ⟨s, d⟩
  refine .ofTree <| .messageKeep fun b => .oracleChallenge (fun _ => Unit)
    (fun c w => ((b && c, d), w) ∈ trueRel) (fun _ => id) ?_ fun c => .done id ?_
  · change Pr{let c ← ($ᵗ Bool : ProbComp Bool)}[∃ w : Unit, ¬ False ∧
        ((b && c, d), w) ∈ trueRel] ≤ 1 / 2
    calc
      _ ≤ Pr{let c ← ($ᵗ Bool : ProbComp Bool)}[c = true] :=
        prEvent_mono _ _ _ fun c ⟨_, _, h⟩ => by
          change (b && c) = true at h
          rw [Bool.and_eq_true] at h
          exact h.2
      _ = 1 / 2 := by
        rw [SampleableType.prEvent_uniformSample_eq_singleton, Fintype.card_bool, Nat.cast_ofNat,
          one_div]
  · intro w hv
    exact ((oracleVerifier_validAcceptance_iff _ _ _ _ _).mp hv).2

/-- **The bound through the parity decoder.** The decoded script keeps the error `1 / 2` at its
challenge: the draws and errors below every wire message and every bit are those of the
challenge bit. -/
example : (oracleVerifier wireAndStep).rbrKnowledgeSoundnessOfNodes
    (fun _ (_ : Unit) => False) (fun _ _ o w => (o, w) ∈ trueRel)
    ⟨uniformDraw (msgThenBit ℕ)⟩ (fun _ => 1 / 2) :=
  sendDecoded_rbrKnowledgeSoundness (fun _ _ => rfl) (fun _ _ => rfl)
    andFirst_rbrKnowledgeSoundness

/-! ### 6. Regression tests for results ArkLib already has -/

/-- leanVM's front verifier draws the schedule's challenge: the uniform root draw is `$ᵗ C`. -/
example : uniformDraw (OracleProtocolSpec.challenge Bool OracleProtocolSpec.done) ⟨.inl ⟨⟩, rfl⟩ =
    ($ᵗ Bool) :=
  rfl

/-- leanVM's `Append`: the checked square root followed by a checked challenge on its output.
The first `run` line expands to `Choreo.bind`. The checks of both steps appear in order. -/
def sqrtThenChallenge : OracleScript ℕ OracleBundle.empty ℕ OracleBundle.empty
    (FreeM.append (OracleProtocolSpec.message ℕ fun _ => OracleProtocolSpec.done)
      fun _ => OracleProtocolSpec.challenge Bool OracleProtocolSpec.done) ℕ ℕ :=
  protocol
    input s
    run sqrtStep
    run sampleChallenge Bool (fun t => t != 0) fun t c => if c then t else t + 1

/-- The composed script checks the square root, then the output, and outputs by the challenge. -/
example : (sqrtThenChallenge 9).eval () ⟨(3 : ℕ), ⟨false, ⟨⟩⟩⟩ =
    ([⟨"sendChecked", true⟩, ⟨"sampleChallenge", true⟩], 4, ()) := by
  decide

/-- leanVM's `PassThrough`: a step that maps the statement, sends nothing and keeps the input
oracles. -/
def doubleStep : OracleScript ℕ OracleBundle.empty ℕ OracleBundle.empty OracleProtocolSpec.done
    ℕ ℕ :=
  protocol
    input s, oracles o
    output 2 * s, oracles o

/-- The pass-through step makes no check and outputs the mapped statement. -/
example : (doubleStep 5).eval () ⟨⟩ = ([], 10, ()) := by decide

/-- The interface of the committed number: one query returns it. -/
abbrev natInterface : OracleInterface ℕ := OracleInterface.instDefault

/-- leanVM's `Commit`: the prover sends the statement as an oracle, and the verifier queries it
once, checks the answer against the statement and outputs it. -/
def commitQuestion : OracleScript ℕ OracleBundle.empty ℕ (OracleBundle.of ℕ natInterface)
    (OracleProtocolSpec.oracle ℕ natInterface OracleProtocolSpec.done) :=
  protocol
    input s, oracles _M
    prover sends oracle g : ℕ using natInterface := s
    verifier queries v : ℕ := g ()
    verifier checks "commit" : v = s
    output s, oracles g

/-- The question accepts the oracle that holds the statement. -/
example : ((commitQuestion 3).eval () ⟨(3 : ℕ), ⟨⟩⟩).1 = [⟨"commit", true⟩] := by decide

/-- The question rejects an oracle that differs from the statement. -/
example : ((commitQuestion 3).eval () ⟨(4 : ℕ), ⟨⟩⟩).1 = [⟨"commit", false⟩] := by decide

/--
info: 'Interactive.Choreo.sendDecoded_perfectlyComplete' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Interactive.Choreo.sendDecoded_perfectlyComplete

/--
info: 'Interactive.Choreo.sendDecodedKnowledgeStateFunction_extractAlong' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs in
#print axioms Interactive.Choreo.sendDecodedKnowledgeStateFunction_extractAlong

/--
info: 'Interactive.Choreo.sendDecodedKnowledgeStateFunction_locallyBounded' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Interactive.Choreo.sendDecodedKnowledgeStateFunction_locallyBounded

/--
info: 'Interactive.Choreo.sendDecoded_rbrKnowledgeSoundness' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Interactive.Choreo.sendDecoded_rbrKnowledgeSoundness

end Choreo.CheckedStepsTests
