/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/

import ArkLib.Interactive.BCS.General.CommitmentSecurityInstances
import ArkLib.Interactive.BCS.General.RoundByRoundTransfer
import ArkLib.Interactive.Choreo.Draw
import ArkLib.Interactive.Choreo.KnowledgeBadEvents
import ArkLib.Interactive.Choreo.Projection
import ArkLib.ProofSystem.Whir.OutOfDomainSample
import Mathlib.Algebra.Field.ZMod
import ArkLibTest.Interactive.BCS.General.Common

/-!
# Round-by-round security of general BCS on small examples

The first section builds a commit phase with a challenge: WHIR's out-of-domain sample [ACFY24].
The prover sends a codeword as an oracle message, the verifier draws an out-of-domain challenge
`z`, and the prover answers with the inner products of its message with the weights of `z`. A
checkpoint commits to a message of the list decoding of the codeword whose answers match.
Binding fails when two distinct messages of the list have the same answers at `z`. The collision
bound of the sample bounds the probability of this event, so the commit phase is round-by-round
binding with the nonzero error `choose ℓ 2 * maxCollisions / |Chal|`, where `ℓ` bounds the list
size. The second section instantiates it with lines over `ZMod 17` and a list of two lines, where
the error is `1 / 17`.

The third section applies the transfer theorem `compile_rbrKnowledgeSoundness` to a spot check
written in the `protocol` notation. The prover sends a table of two bits, which is committed in the
clear, receives a challenge bit and sends a number, which is kept as an oracle message. The verifier
reads the table at the challenge. If the source verifier is round-by-round knowledge sound, then so
is the compiled verifier, for the same relations, and its error is the source error at the source
challenge, at every challenge of the compiled protocol.

The fourth section is a closed instance with no hypothesis. The source verifier receives an oracle
bit and accepts it if it equals the input bit or if its uniform challenge in `Fin 5` is `0`. The
plan commits to the bit with a masked commitment: the verifier draws `z` in `Fin 3`, and the prover
answers with the bit, or with `false` when `z = 0`. The opening phase draws a bit `e` and checks the
opened bit only when `e` is `true`. The compiled verifier is round-by-round knowledge sound with
three distinct errors: `1 / 3` at the commit challenge (binding), `1 / 5` at the source challenge
and `1 / 2` at the opening challenge. The section ends by running the extractor of the compiled
certificate with `#eval` on transcripts whose witness is known.

## Main definitions

* `oodCommitment`: the commitment of WHIR's out-of-domain sample, with the message sent in the
  clear in the opening protocol.
* `oodRelation`: its commitment relation from the list decoding of the codeword.
* `oodBindingError`: the collision error `choose ℓ 2 * maxCollisions / |Chal|`.
* `spotScript`: the source protocol of the third section.
* `spotPlan`: commit to the table in the clear and keep the number.
* `maskCommitment`, `sourceScript`, `closedPlan`, `closedPhase`: the closed instance.
* `closedCert`: the certificate that `compiledCert` builds for the closed instance, and
  `closedExtract`, its extractor run at the trivial error `1`.

## Main statements

* `oodRelation_isBinding`: the relation is binding.
* `oodCommitment_rbrBinding`: the commit phase is round-by-round binding with error
  `oodBindingError`.
* `lineSample_bindingError`, `lineCommitment_rbrBinding`: over `ZMod 17` this error is `1 / 17`.
* `compiledSpotError_eq`: the error profile of the compiled spot check is the source error at the
  source challenge, at every challenge.
* `compile_spot_rbrKnowledgeSoundness`: the compiled spot check is round-by-round knowledge sound
  with that error profile.
* `compiledClosedError_commit`, `compiledClosedError_source`, `compiledClosedError_opening`,
  `compiledClosedError_lt_one`: the error profile of the closed instance.
* `compile_closed_rbrKnowledgeSoundness`: the compiled closed instance is round-by-round knowledge
  sound with that error profile.
* `closedCert_extract`: the certificate at the stated errors extracts the same witness as
  `closedExtract`.

## References

* [Arnon, G., Chiesa, A., Fenzi, G., and Yogev, E., *WHIR: Reed–Solomon Proximity Testing
    with Super-Fast Verification*][ACFY24]

Parts of this file were produced with Claude (Anthropic).
-/

namespace Interactive.BCS.General.RoundByRoundTests

open Interaction PFunctor FreeM Interaction.TwoParty.Lens OracleComp OracleSpec
open Interactive.Choreo (OracleScript)
open Interactive.BCS.General.Tests (specOf)
open scoped ENNReal

/-! ### The out-of-domain sample -/

section OutOfDomain

variable {F : Type} [Field F] [DecidableEq F] {c : ℕ} {Chal Idx : Type} [Fintype Idx]
  {Codeword : Type} {J : OracleInterface Codeword}
  {I : OracleInterface (Fin (2 ^ c) → F)} [∀ q, DecidableEq (I.spec q)]

variable (F Chal Idx Codeword J) in
/-- The commit phase of the out-of-domain sample: the prover sends a codeword as an oracle message,
the verifier draws the challenge `z`, and the prover sends one answer for each index. -/
abbrev oodCommitSpec : OracleProtocolSpec :=
  .oracle Codeword J (.challenge Chal (.message (Idx → F) fun _ => .done))

/-- The answers of the message `m` at the challenge `z`: its inner products with the weights of
`z`. -/
def oodAnswers (P : Whir.OutOfDomainSample F c Chal Idx) (z : Chal) (m : Fin (2 ^ c) → F) :
    Idx → F :=
  fun j => (P.weights z j).inner m

/-- **The commitment of the out-of-domain sample.** The honest prover sends the codeword `encode m`
of its message `m`, receives the challenge `z` and sends the answers of `m` at `z`. In the opening
protocol the prover sends the message in the clear. The verifier checks the claims and the answers
against it. WHIR opens by further rounds instead, which are out of the scope of this test. -/
def oodCommitment (P : Whir.OutOfDomainSample F c Chal Idx)
    (encode : (Fin (2 ^ c) → F) → Codeword) :
    InteractiveCommitment []ₒ (Fin (2 ^ c) → F) I where
  commitProtocolSpec := oodCommitSpec F Chal Idx Codeword J
  Aux _ := PUnit
  committer m := pure ⟨encode m, pure fun z => pure ⟨oodAnswers P z m, pure ⟨⟩⟩⟩
  openProtocolSpec _ _ := .message (Fin (2 ^ c) → F) fun _ => .done
  openProver m _ _ _ := pure ⟨m, pure ⟨⟩⟩
  openVerifier v claims :=
    { verify := fun _ w => do
        checkClaims (I := I) (fun q => pure (I.answer w.1 q)) claims.1 claims.2
        guard (oodAnswers P v.2.1 w.1 = v.2.2.1)
      outputMap := fun _ _ => OracleMap.toEmpty _ }

/-- The checkpoint of the out-of-domain sample commits to `m` if `m` is in the list decoding
`list f` of the codeword `f` and has the sent answers at the challenge. Binding fails if two
distinct messages of the list have the same answers at the challenge. -/
def oodRelation (P : Whir.OutOfDomainSample F c Chal Idx)
    (encode : (Fin (2 ^ c) → F) → Codeword) (list : Codeword → Finset (Fin (2 ^ c) → F)) :
    CommitmentRelation (oodCommitment (J := J) (I := I) P encode).Checkpoint (Fin (2 ^ c) → F) where
  commitsTo cp m := m ∈ list cp.1.1 ∧ oodAnswers P cp.1.2.1 m = cp.1.2.2.1
  bindingBroken cp := ∃ m ∈ list cp.1.1, ∃ m' ∈ list cp.1.1, m ≠ m' ∧
    Whir.AgreeOnWeights (P.weights cp.1.2.1) m m'

variable (P : Whir.OutOfDomainSample F c Chal Idx) (encode : (Fin (2 ^ c) → F) → Codeword)
  (list : Codeword → Finset (Fin (2 ^ c) → F))

/-- **The out-of-domain relation is binding.** If no two distinct messages of the list have the
same answers, at most one message of the list has the sent answers. -/
theorem oodRelation_isBinding : (oodRelation (J := J) (I := I) P encode list).IsBinding := by
  intro cp m m' hbroken hm hm'
  by_contra hne
  exact hbroken ⟨m, hm.1, m', hm'.1, hne, fun j => (congrFun hm.2 j).trans (congrFun hm'.2 j).symm⟩

variable [Fintype Chal]

/-- The collision error of the out-of-domain sample for lists of at most `ℓ` messages:
`choose ℓ 2 * maxCollisions / |Chal|`. -/
noncomputable def oodBindingError (ℓ : ℕ) : ℝ≥0∞ :=
  ((ℓ.choose 2 * P.maxCollisions : ℕ) : ℝ≥0∞) / Fintype.card Chal

/-- **The out-of-domain commit phase is round-by-round binding.** Let the sample obey its
collision bound and let every list decoding have at most `ℓ` messages. Then binding fails at the
challenge with probability at most `choose ℓ 2 * maxCollisions / |Chal|`: the list is fixed
before the challenge, and the collision bound counts the challenges at which two of its messages
collide. -/
theorem oodCommitment_rbrBinding (hP : P.CollisionBound) {ℓ : ℕ}
    (hlist : ∀ f, (list f).card ≤ ℓ) :
    InteractiveCommitment.RbrBinding (oodRelation (J := J) (I := I) P encode list)
      (fun _ => oodBindingError P ℓ) := by
  intro draw hdraw
  refine rbrSoundnessUsing_of_badEvents oracleRoles _ _ draw _
    (fun _ => .oracle fun f => .oracleChallenge
      (fun z => ∃ m ∈ list f, ∃ m' ∈ list f, m ≠ m' ∧ Whir.AgreeOnWeights (P.weights z) m m')
      fun _ => .message fun _ => .done)
    (fun _ _ f => ⟨?_, fun _ _ _ => trivial⟩)
    (fun _ _ ⟨_, _, _, _⟩ hbroken => Or.inl hbroken)
  obtain ⟨inst, hinst⟩ := hdraw ⟨.inr ⟨(), .inl ⟨⟩⟩, rfl⟩
  classical
  change Pr{let z ← draw ⟨.inr ⟨(), .inl ⟨⟩⟩, rfl⟩}[∃ m ∈ list f, ∃ m' ∈ list f, m ≠ m' ∧
    Whir.AgreeOnWeights (P.weights z) m m'] ≤ oodBindingError P ℓ
  rw [hinst]
  let : SampleableType Chal := inst
  change Pr{let z ← $ᵗ Chal}[_] ≤ ((_ : ℕ) : ℝ≥0∞) / (Fintype.card Chal : ℝ≥0∞)
  rw [SampleableType.prEvent_uniformSample_le_div_iff]
  exact (hP.collision_le (list f)).trans
    (Nat.mul_le_mul_right _ (Nat.choose_le_choose 2 (hlist f)))

end OutOfDomain

/-! ### The out-of-domain sample of WHIR over `ZMod 17` -/

section WhirLines

private instance : Fact (Nat.Prime 17) := ⟨by decide⟩

/-- The field of the WHIR example. -/
abbrev F17 := ZMod 17

/-- The evaluation domain `{1, …, 6}`. -/
def dom17 : Fin 6 ↪ F17 := ⟨fun i => (i.val : F17) + 1, by decide⟩

/-- The univariate out-of-domain sample of the monomial encoding of lines: the answer at `y` is the
value of the line at `y`. -/
def lineSample : Whir.OutOfDomainSample F17 1 F17 Unit := Whir.OutOfDomainSample.monomial dom17 1

/-- The codeword of the line `m 0 + m 1 * x` on the domain. -/
def lineCode (m : Fin (2 ^ 1) → F17) : Fin 6 → F17 := fun i => m 0 + m 1 * dom17 i

/-- The lines `1 + 2 * x` and `3 + 5 * x`. They meet at `x = 5`. -/
def twoLines : Finset (Fin (2 ^ 1) → F17) := {![1, 2], ![3, 5]}

/-- A line, read at one coefficient per query. -/
abbrev lineInterface : OracleInterface (Fin (2 ^ 1) → F17) := OracleInterface.instFunction

instance (q : lineInterface.Query) : DecidableEq (lineInterface.spec q) :=
  inferInstanceAs (DecidableEq F17)

/-- A codeword, read at one position per query. -/
abbrev codewordInterface : OracleInterface (Fin 6 → F17) := OracleInterface.instFunction

/-- Two distinct lines meet at most once, so the sample collides at most once for each pair, and the
collision error for lists of two lines is `1 / 17`. -/
theorem lineSample_bindingError : oodBindingError lineSample 2 = 1 / 17 := by
  have h : lineSample.maxCollisions = 1 := rfl
  simp [oodBindingError, h, ZMod.card]

/-- **The out-of-domain commit phase of WHIR over `ZMod 17` is round-by-round binding with the
error `1 / 17`** when every codeword decodes to the lines `1 + 2 * x` and `3 + 5 * x`. The collision
bound of the sample is proved (`Whir.OutOfDomainSample.monomial_collisionBound`), not assumed. -/
theorem lineCommitment_rbrBinding :
    InteractiveCommitment.RbrBinding
      (oodRelation (J := codewordInterface) (I := lineInterface) lineSample lineCode
        fun _ => twoLines)
      (fun _ => 1 / 17) := by
  have h := oodCommitment_rbrBinding (J := codewordInterface) (I := lineInterface) lineSample
    lineCode (fun _ => twoLines) (Whir.OutOfDomainSample.monomial_collisionBound dom17 1)
    (fun _ => Finset.card_le_two)
  rwa [lineSample_bindingError] at h

end WhirLines

/-! ### The transfer theorem on a spot check -/

/-- A table of two bits, read at one position per query. -/
abbrev tableInterface : OracleInterface (Bool → Bool) := OracleInterface.instFunction

/-- A number, read as a whole by one query. -/
abbrev numberInterface : OracleInterface ℕ := OracleInterface.instDefault

instance (q : tableInterface.Query) : DecidableEq (tableInterface.spec q) :=
  inferInstanceAs (DecidableEq Bool)

section Script

open scoped Interactive.Choreo.ProtocolNotation

/-- **The spot check.** The input statement is a bit. The prover sends a table of two bits as an
oracle message, receives a challenge bit `c` and sends a number as a second oracle message. The
verifier checks that the table has the input bit at `c`, and outputs the number. -/
def spotScript :=
  (protocol
    input expected
    prover sends oracle table : Bool → Bool using tableInterface := fun _ => true
    verifier sends challenge c : Bool
    prover sends oracle number : ℕ using numberInterface := 7
    verifier queries bit : Bool := table c
    verifier queries n : ℕ := number ()
    verifier checks "the table has the input bit at the challenge" : bit = expected
    output n : OracleScript Bool .empty ℕ .empty _)

end Script

/-- The spec of the spot check. -/
abbrev spotSpec : OracleProtocolSpec := specOf spotScript

/-- The verifier of the spot check. -/
def spotVerifier : OracleVerifier spotSpec Bool ℕ .empty .empty :=
  (Choreo.oracleReduction spotScript).verifier

/-- Commit to the table in the clear and keep the number as an oracle message. -/
abbrev spotPlan : CommitPlan []ₒ spotSpec :=
  (.commit (.clear []ₒ (Bool → Bool) tableInterface) (inferInstanceAs (DecidableEq Bool)), .keep,
    ⟨⟩)

/-- The table in the clear. -/
abbrev clearTable : InteractiveCommitment []ₒ (Bool → Bool) tableInterface :=
  .clear []ₒ (Bool → Bool) tableInterface

/-- The opening phase of the plan: the sequential openings, here the empty opening of the table in
the clear. -/
abbrev spotPhase : OpeningPhase spotPlan := sequentialOpeningPhase spotPlan

/-- The commitment relations of the plan: `clearRelation` for the table. -/
abbrev spotRelations : spotPlan.Relations := (InteractiveCommitment.clearRelation, ⟨⟩, ⟨⟩)

/-- The binding errors of the plan, all zero. -/
abbrev spotBindingErrors : spotPlan.BindingErrors :=
  ((0 : BindingErrorEntry clearTable), ⟨⟩, ⟨⟩)

/-- The opening errors of the plan, all zero. -/
abbrev spotOpeningErrors : spotPlan.OpeningErrors :=
  ((0 : OpeningErrorEntry clearTable), ⟨⟩, ⟨⟩)

/-- The table in the clear is round-by-round secure with zero errors, and the number is kept. -/
theorem spotPlan_rbrSecure : spotPlan.RbrSecure spotRelations spotBindingErrors spotOpeningErrors :=
  ⟨InteractiveCommitment.clear_rbrSecure, trivial, trivial⟩

/-- The only challenge of the spot check. -/
def spotChallenge : ChallengeNode oracleRoles spotSpec := ⟨.inr ⟨(), .inl ⟨⟩⟩, rfl⟩

/-- The error profile of the compiled spot check for the source errors `εV`. -/
noncomputable abbrev compiledSpotError (εV : ChallengeNode oracleRoles spotSpec → ℝ≥0∞) :
    ChallengeNode oracleRoles (protocolWith spotPlan spotPhase) → ℝ≥0∞ :=
  compiledRbrError spotPlan spotPhase εV spotBindingErrors
    (sequentialOpeningError spotPlan spotOpeningErrors)

/-- **The error profile of the compiled spot check.** The compiled protocol has one challenge, the
source challenge, and its error is the source error there. The commit phase of the table in the
clear, the claims and the opening contain no challenge. -/
theorem compiledSpotError_eq (εV : ChallengeNode oracleRoles spotSpec → ℝ≥0∞)
    (n : ChallengeNode oracleRoles (protocolWith spotPlan spotPhase)) :
    compiledSpotError εV n = εV spotChallenge := by
  rcases n with ⟨_ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, n⟩⟩⟩⟩, h⟩
  all_goals first
    | rfl
    | cases h
    | exact n.elim

/-- **The transfer theorem on the spot check.** Let the verifier of the spot check be
round-by-round knowledge sound at a uniform draw, with the error `εV` at its challenge. Then the
verifier of the compiled spot check, with the table in the clear and the number kept, is
round-by-round knowledge sound for the same relations at every uniform draw, with the error
`εV spotChallenge` at every challenge. -/
theorem compile_spot_rbrKnowledgeSoundness {WitIn WitOut : Type}
    {relIn : Set ((Bool × OracleBundle.empty.Data) × WitIn)}
    {relOut : Set (OracleVerifier.Output ℕ .empty × WitOut)}
    {εV : ChallengeNode oracleRoles spotSpec → ℝ≥0∞} {dV : ChallengeDraw spotSpec}
    (hdV : dV.IsUniform) (hV : spotVerifier.rbrKnowledgeSoundnessUsing dV relIn relOut εV)
    {draw : ChallengeDraw (protocolWith spotPlan spotPhase)} (hdraw : draw.IsUniform) :
    (verifier spotPlan spotPhase spotVerifier).toOracleVerifier.rbrKnowledgeSoundnessUsing draw
      relIn relOut fun _ => εV spotChallenge := by
  have h := compile_rbrKnowledgeSoundness (s := spotPlan) (phase := spotPhase) hdV hV
    spotPlan_rbrSecure (sequentialOpeningPhase_rbrSound spotPlan_rbrSecure) hdraw
  rwa [show compiledRbrError spotPlan spotPhase εV spotBindingErrors
    (sequentialOpeningError spotPlan spotOpeningErrors) = fun _ => εV spotChallenge from
      funext (compiledSpotError_eq εV)] at h

/-! ### A closed instance

The source protocol, the commitment and the opening phase of this section have nonzero errors at
their challenges: `1 / 5` at the source challenge, `1 / 3` at the commit challenge and `1 / 2` at
the opening challenge. Every hypothesis of the transfer theorem is proved, so the compiled verifier
is round-by-round knowledge sound with no assumption, and the error at each challenge of the
compiled protocol is the error of the phase that the challenge comes from. -/

section Closed

/-- A bit, read as a whole by one query. -/
abbrev bitInterface : OracleInterface Bool := OracleInterface.instDefault

instance (q : bitInterface.Query) : DecidableEq (bitInterface.spec q) :=
  inferInstanceAs (DecidableEq Bool)

/-- A uniform draw hits a fixed value with probability `1 / |Chal|`. -/
theorem prEvent_uniformSample_eq {Chal : Type} [Fintype Chal] (inst : SampleableType Chal)
    (a : Chal) : Pr{let z ← @uniformSample Chal inst}[z = a] = (Fintype.card Chal : ℝ≥0∞)⁻¹ :=
  @SampleableType.prEvent_uniformSample_eq_singleton Chal inst _ a

/-! #### The masked commitment -/

/-- The answer of the masked commitment to the bit `m` at the challenge `z`: the bit `m`, except at
the challenge `0`, where the answer is `false` for both bits. -/
def maskedBit (z : Fin 3) (m : Bool) : Bool := if z = 0 then false else m

/-- **The masked commitment to a bit.** The verifier draws a challenge `z` among three values and
the committer sends `maskedBit z m` for its bit `m`. At `z = 0` the answer does not depend on `m`,
and binding fails. In its own opening protocol the committer sends the bit in the clear. -/
def maskCommitment : InteractiveCommitment []ₒ Bool bitInterface where
  commitProtocolSpec := .challenge (Fin 3) (.message Bool fun _ => .done)
  Aux _ := PUnit
  committer m := pure fun z => pure ⟨maskedBit z m, pure ⟨⟩⟩
  openProtocolSpec _ _ := .message Bool fun _ => .done
  openProver m _ _ _ := pure ⟨m, pure ⟨⟩⟩
  openVerifier v claims :=
    { verify := fun _ w => do
        guard (maskedBit v.1 w.1 = v.2.1)
        checkClaims (I := bitInterface) (fun q => pure (bitInterface.answer w.1 q)) claims.1
          claims.2
      outputMap := fun _ _ => OracleMap.toEmpty _ }

/-- The commitment relation of the masked commitment. The checkpoint with the challenge `z` and the
answer `y` commits to every bit whose masked bit at `z` is `y`. Binding fails at the challenge
`0`. -/
def maskRelation : CommitmentRelation maskCommitment.Checkpoint Bool where
  commitsTo cp m := maskedBit cp.1.1 m = cp.1.2.1
  bindingBroken cp := @Eq (Fin 3) cp.1.1 0

/-- **The masked relation is binding.** Away from the challenge `0` the answer is the bit. -/
theorem maskRelation_isBinding : maskRelation.IsBinding := by
  intro cp m m' hnb hm hm'
  have hz : ¬ @Eq (Fin 3) cp.1.1 0 := hnb
  have hm₁ : maskedBit cp.1.1 m = cp.1.2.1 := hm
  have hm₂ : maskedBit cp.1.1 m' = cp.1.2.1 := hm'
  rw [maskedBit, ite_eq_right hz] at hm₁ hm₂
  exact hm₁.trans hm₂.symm

/-- **The masked commitment is round-by-round binding with every error `ε ≥ 1 / 3`**: binding
fails exactly when the uniform challenge is `0`. -/
theorem maskCommitment_rbrBinding {ε : ℝ≥0∞} (hε : (3 : ℝ≥0∞)⁻¹ ≤ ε) :
    InteractiveCommitment.RbrBinding maskRelation fun _ => ε := by
  intro draw hdraw
  refine rbrSoundnessUsing_of_badEvents oracleRoles _ _ draw _
    (fun _ => .oracleChallenge (fun z : Fin 3 => z = 0) fun _ => .message fun _ => .done)
    (fun _ _ => ⟨?_, fun _ _ _ => trivial⟩)
    (fun _ _ ⟨_, _, _⟩ hbroken => Or.inl hbroken)
  obtain ⟨inst, hinst⟩ := hdraw ⟨.inl ⟨⟩, rfl⟩
  change Pr{let z ← draw ⟨.inl ⟨⟩, rfl⟩}[@Eq (Fin 3) z 0] ≤ ε
  rw [hinst]
  exact (prEvent_uniformSample_eq (Chal := Fin 3) inst 0).trans_le (le_trans (by simp) hε)

/-! #### The source protocol -/

section SourceScript

open scoped Interactive.Choreo.ProtocolNotation

/-- **The source protocol.** The input statement is a bit. The prover sends a bit as an oracle
message, and the verifier draws a challenge `c` among five values. The verifier accepts if the sent
bit is the input bit or if `c = 0`, and outputs the sent bit. -/
def sourceScript :=
  (protocol
    input expected
    prover sends oracle bit : Bool using bitInterface := expected
    verifier sends challenge c : Fin 5
    verifier queries b : Bool := bit ()
    verifier checks "the bit is the input bit or the challenge is zero" : b = expected ∨ c = 0
    output b : OracleScript Bool .empty Bool .empty _)

end SourceScript

/-- The spec of the source protocol. -/
abbrev sourceSpec : OracleProtocolSpec := specOf sourceScript

/-- The verifier of the source protocol. -/
abbrev sourceVerifier : OracleVerifier sourceSpec Bool Bool .empty .empty :=
  Choreo.oracleVerifier sourceScript

/-- The input relation of the source protocol: the witness is the input bit. -/
def sourceRelation : Set ((Bool × OracleBundle.empty.Data) × Bool) := {z | z.2 = z.1.1}

/-- The output relation of the source protocol: every output, with no witness. -/
abbrev sourceOutput : Set (OracleVerifier.Output Bool .empty × PUnit) := Set.univ

/-- The event of the source protocol: the challenge is `0`. -/
def zeroChallengeEvent (_ : Bool × OracleBundle.empty.Data) :
    BadEventTree oracleRoles sourceSpec :=
  .oracle fun _ => .oracleChallenge (fun c : Fin 5 => c = 0) fun _ => .done

/-- On the transcript with the sent bit `b` and the challenge `c`, the source verifier checks that
`b` is the input bit or that `c = 0`. -/
theorem sourceScript_checks (expected b : Bool) (c : Fin 5) (data : OracleBundle.empty.Data) :
    ((sourceScript expected).eval data ⟨b, c, ⟨⟩⟩).1 =
      [⟨"the bit is the input bit or the challenge is zero", decide (b = expected ∨ c = 0)⟩] :=
  rfl

/-- If the source verifier accepts, the sent bit is the input bit or the challenge is `0`. -/
theorem sourceScript_terminal (x : Bool × OracleBundle.empty.Data)
    (tr : OracleTranscript sourceSpec) (w : PUnit)
    (hchecks : ∀ chk ∈ ((sourceScript x.1).eval x.2 tr).1, chk.holds = true)
    (_ : (((sourceScript x.1).eval x.2 tr).2, w) ∈ sourceOutput) :
    (x, tr.1) ∈ sourceRelation ∨ (zeroChallengeEvent x).Occurs tr := by
  obtain ⟨b, c, ⟨⟩⟩ := tr
  rw [sourceScript_checks] at hchecks
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq, decide_eq_true_eq] at hchecks
  exact hchecks.imp id fun h => Or.inl h

/-- **The knowledge state function of the source verifier.** It extracts the sent bit, and its
state is false only while the input bit differs from the extracted bit and the challenge is not
`0`. -/
def sourceKnowledge : sourceVerifier.KnowledgeStateFunction sourceRelation sourceOutput :=
  Choreo.badEventsKnowledgeStateFunction sourceScript sourceRelation sourceOutput
    zeroChallengeEvent (fun _ tr _ => tr.1) sourceScript_terminal

/-- At a uniform draw the challenge is `0` with probability `1 / 5`, so the event is bounded by
every error `ε ≥ 1 / 5`. -/
theorem zeroChallengeEvent_bounded {draw : ChallengeDraw sourceSpec} (hdraw : draw.IsUniform)
    {ε : ℝ≥0∞} (hε : (5 : ℝ≥0∞)⁻¹ ≤ ε) (x : Bool × OracleBundle.empty.Data) :
    (zeroChallengeEvent x).Bounded draw fun _ => ε := by
  intro _
  refine ⟨?_, fun _ _ => trivial⟩
  obtain ⟨inst, hinst⟩ := hdraw ⟨.inr ⟨(), .inl ⟨⟩⟩, rfl⟩
  change Pr{let c ← draw ⟨.inr ⟨(), .inl ⟨⟩⟩, rfl⟩}[@Eq (Fin 5) c 0] ≤ ε
  rw [hinst]
  exact (prEvent_uniformSample_eq (Chal := Fin 5) inst 0).trans_le (le_trans (by simp) hε)

/-- The source knowledge state function is bounded by every error `ε ≥ 1 / 5` at every uniform
draw. -/
theorem sourceKnowledge_locallyBounded {draw : ChallengeDraw sourceSpec}
    (hdraw : draw.IsUniform) {ε : ℝ≥0∞} (hε : (5 : ℝ≥0∞)⁻¹ ≤ ε) :
    sourceKnowledge.LocallyBounded draw fun _ => ε :=
  Choreo.locallyBounded_badEventsKnowledgeStateFunction sourceScript sourceRelation sourceOutput
    zeroChallengeEvent (fun _ tr _ => tr.1) (zeroChallengeEvent_bounded hdraw hε)
    sourceScript_terminal

/-- **The source verifier is round-by-round knowledge sound** with the error `1 / 5` at every
uniform draw. -/
theorem sourceVerifier_rbrKnowledgeSoundness {draw : ChallengeDraw sourceSpec}
    (hdraw : draw.IsUniform) :
    sourceVerifier.rbrKnowledgeSoundnessUsing draw sourceRelation sourceOutput
      fun _ => (5 : ℝ≥0∞)⁻¹ :=
  (OracleVerifier.rbrKnowledgeSoundnessUsing_iff_exists_locallyBounded _ _ _ _ _).mpr
    ⟨sourceKnowledge, sourceKnowledge_locallyBounded hdraw le_rfl⟩

/-- Every challenge of the source protocol is drawn uniformly. -/
instance : Choreo.HasUniformChallenges sourceSpec :=
  ⟨.oracle _ _ (.challenge _ .done)⟩

/-- The uniform draw of the source protocol. -/
abbrev sourceDraw : ChallengeDraw sourceSpec := challengeQueryImpl oracleRoles sourceSpec

/-! #### The plan and the opening phase -/

/-- Commit to the sent bit with the masked commitment. -/
abbrev closedPlan : CommitPlan []ₒ sourceSpec :=
  (.commit maskCommitment (inferInstanceAs (DecidableEq Unit)), ⟨⟩)

/-- The commitment relations of the plan: `maskRelation` for the sent bit. -/
abbrev closedRelations : closedPlan.Relations := (maskRelation, ⟨⟩)

/-- The binding errors of the plan: `1 / 3` at the commit challenge. -/
noncomputable abbrev closedBindingErrors : closedPlan.BindingErrors :=
  ((fun _ => (3 : ℝ≥0∞)⁻¹ : BindingErrorEntry maskCommitment), ⟨⟩)

/-- The masked commitment is binding and round-by-round binding with every error
`ε ≥ 1 / 3`. -/
theorem closedPlan_rbrBinding_le {ε : ℝ≥0∞} (hε : (3 : ℝ≥0∞)⁻¹ ≤ ε) :
    closedPlan.RbrBinding closedRelations ((fun _ => ε : BindingErrorEntry maskCommitment), ⟨⟩) :=
  ⟨⟨maskRelation_isBinding, maskCommitment_rbrBinding hε⟩, trivial⟩

/-- The masked commitment is binding and round-by-round binding with the error `1 / 3`. -/
theorem closedPlan_rbrBinding : closedPlan.RbrBinding closedRelations closedBindingErrors :=
  closedPlan_rbrBinding_le le_rfl

/-- The opening protocol of the plan: the verifier draws a bit `e`, and the prover sends the
committed bit. -/
abbrev checkedOpeningSpec : OracleProtocolSpec := .challenge Bool (.message Bool fun _ => .done)

/-- The check of the opened bit `m` against the masked commitment's view `v` and the claims `c`:
the masked bit of `m` is the sent answer, and the claimed answers are those of `m`. -/
def openCheck {κ : Type} {spec : OracleSpec κ}
    (v : ViewTranscript maskCommitment.commitProtocolSpec) (c : BCS.Claim bitInterface)
    (m : Bool) : OptionT (OracleComp spec) PUnit := do
  guard (maskedBit v.1 m = v.2.1)
  checkClaims (I := bitInterface) (fun q => pure (bitInterface.answer m q)) c.1 c.2

/-- If `openCheck` accepts, the checkpoint commits to the opened bit and the claims agree with
it. -/
theorem openCheck_sound {κ : Type} {spec : OracleSpec κ} (impl : QueryImpl spec Id)
    (v : ViewTranscript maskCommitment.commitProtocolSpec) (c : BCS.Claim bitInterface)
    (m : Bool) (u : PUnit)
    (h : (simulateQ impl (openCheck v c m).run : Id (Option PUnit)) = some u) :
    maskedBit v.1 m = v.2.1 ∧ c.2 = bitInterface.batch.answer m c.1 := by
  change (simulateQ impl ((guard (maskedBit v.1 m = v.2.1) >>= fun _ =>
    checkClaims (I := bitInterface) (fun q => pure (bitInterface.answer m q)) c.1 c.2 :
      OptionT (OracleComp spec) PUnit).run) : Id (Option PUnit)) = some u at h
  by_cases hm : maskedBit v.1 m = v.2.1
  · have accept : guard (maskedBit v.1 m = v.2.1) =
        (pure () : OptionT (OracleComp spec) Unit) := ite_eq_left hm
    rw [accept, LawfulMonad.pure_bind] at h
    exact ⟨hm, checkClaims_eq_batch_answer impl _ m (fun _ => simulateQ_pure _ _) c.1 c.2 u h⟩
  · have reject : guard (maskedBit v.1 m = v.2.1) =
        (failure : OptionT (OracleComp spec) Unit) := ite_eq_right hm
    rw [reject, OptionT.run_bind, OptionT.run_failure, Option.elimM, simulateQ_bind,
      simulateQ_pure] at h
    exact absurd h (by simp)

/-- **The opening phase of the plan**, a spot check. The verifier draws a bit `e`, and the prover
sends the committed bit `m`. At `e = true` the verifier checks `m` against the commit view and the
claims (`openCheck`). At `e = false` it accepts without a check. -/
def closedPhase : OpeningPhase closedPlan where
  spec _ _ _ := checkedOpeningSpec
  prover _ messages _ _ := pure fun _ => pure ⟨messages.1, pure ⟨⟩⟩
  verifier _ views c :=
    { verify := fun _ w => if @Eq Bool w.1 true then openCheck views.1 c.1 w.2.1 else pure ⟨⟩
      outputMap := fun _ _ => OracleMap.toEmpty _ }

/-- The event of the opening phase: the verifier skips the check. -/
def skippedCheckEvent : BadEventTree oracleRoles checkedOpeningSpec :=
  .oracleChallenge (fun e : Bool => e = false) fun _ => .message fun _ => .done

/-- **The opening phase gives the group promise.** If the opening verifier accepts and did not skip
the check, the checkpoint commits to the opened bit and the claims agree with it. -/
theorem closedOpening_terminal (r : Path sourceSpec) (views : CommitmentViews closedPlan r)
    (c : Claims closedPlan r)
    (stmt : PUnit × (commitmentOracles closedPlan r views.toCommitments).Data)
    (tr : OracleTranscript checkedOpeningSpec) (w : PUnit)
    (hacc : (closedPhase.verifier r views c).toOracleVerifier.validAcceptance stmt tr
      {t | (t, w) ∈ (Set.univ : Set (OracleVerifier.Output PUnit .empty × PUnit))}) :
    CommitPlan.GroupPromise closedPlan closedRelations r views c stmt.2 (tr.2.1, ⟨⟩) ∨
      skippedCheckEvent.Occurs tr := by
  obtain ⟨e, m, ⟨⟩⟩ := tr
  obtain ⟨t, hv, -⟩ := (OracleVerifier.validAcceptance_iff_verifyWith _ _ _ _).mp hacc
  have hrun := (AmbientOracleVerifier.toOracleVerifier_verifyWith_eq _ _ _ _).symm.trans hv
  cases e
  · exact Or.inr (Or.inl rfl)
  · obtain ⟨hcommit, hclaims⟩ := openCheck_sound _ views.1 c.1 m t hrun
    exact Or.inl (Or.inr ⟨⟨hcommit, trivial⟩, ⟨hclaims, trivial⟩⟩)

/-- **The knowledge state function of the opening phase**, from the group promise relation. It
extracts the opened bit. -/
def closedOpeningKnowledge (r : Path sourceSpec) (views : CommitmentViews closedPlan r)
    (c : Claims closedPlan r) :
    (closedPhase.verifier r views c).toOracleVerifier.KnowledgeStateFunction
      {z | CommitPlan.GroupPromise closedPlan closedRelations r views c z.1.2 z.2}
      (Set.univ : Set (OracleVerifier.Output PUnit .empty × PUnit)) :=
  KnowledgeStateFunction.ofBadEvents _ _ (fun _ => skippedCheckEvent)
    (fun _ tr _ => (tr.2.1, ⟨⟩)) (closedOpening_terminal r views c)

/-- At a uniform draw the verifier skips the check with probability `1 / 2`, so the event is
bounded by every error `ε ≥ 1 / 2`. -/
theorem skippedCheckEvent_bounded {draw : ChallengeDraw checkedOpeningSpec}
    (hdraw : draw.IsUniform) {ε : ℝ≥0∞} (hε : (2 : ℝ≥0∞)⁻¹ ≤ ε) :
    skippedCheckEvent.Bounded draw fun _ => ε := by
  refine ⟨?_, fun _ _ _ => trivial⟩
  obtain ⟨inst, hinst⟩ := hdraw ⟨.inl ⟨⟩, rfl⟩
  change Pr{let e ← draw ⟨.inl ⟨⟩, rfl⟩}[@Eq Bool e false] ≤ ε
  rw [hinst]
  exact (prEvent_uniformSample_eq (Chal := Bool) inst false).trans_le (le_trans (by simp) hε)

/-- The opening knowledge state function is bounded by every error `ε ≥ 1 / 2` at every uniform
draw. -/
theorem closedOpeningKnowledge_locallyBounded (r : Path sourceSpec)
    (views : CommitmentViews closedPlan r) (c : Claims closedPlan r)
    {draw : ChallengeDraw checkedOpeningSpec} (hdraw : draw.IsUniform) {ε : ℝ≥0∞}
    (hε : (2 : ℝ≥0∞)⁻¹ ≤ ε) : (closedOpeningKnowledge r views c).LocallyBounded draw fun _ => ε :=
  KnowledgeStateFunction.locallyBounded_ofBadEvents _ _ _ _
    (fun _ => skippedCheckEvent_bounded hdraw hε) _

/-- **The opening phase is round-by-round sound for the group promise relation** with the error
`1 / 2`. -/
theorem closedPhase_rbrSound : closedPhase.RbrSound closedRelations fun _ _ _ _ => (2 : ℝ≥0∞)⁻¹ :=
  fun r views c _ hdraw =>
    (OracleVerifier.rbrKnowledgeSoundnessUsing_iff_exists_locallyBounded _ _ _ _ _).mpr
      ⟨closedOpeningKnowledge r views c,
        closedOpeningKnowledge_locallyBounded r views c hdraw le_rfl⟩

/-! #### The compiled verifier -/

/-- The error profile of the compiled verifier of the closed instance. -/
noncomputable abbrev compiledClosedError :
    ChallengeNode oracleRoles (protocolWith closedPlan closedPhase) → ℝ≥0∞ :=
  compiledRbrError closedPlan closedPhase (fun _ => (5 : ℝ≥0∞)⁻¹) closedBindingErrors
    fun _ _ _ _ => (2 : ℝ≥0∞)⁻¹

/-- The first challenge of the compiled protocol is the commit challenge. Its error is the binding
error `1 / 3`. -/
theorem compiledClosedError_commit : compiledClosedError ⟨.inl ⟨⟩, rfl⟩ = (3 : ℝ≥0∞)⁻¹ :=
  rfl

/-- After the masked answer `y` comes the source challenge. Its error is the source error
`1 / 5`. -/
theorem compiledClosedError_source (y : Bool) :
    compiledClosedError ⟨.inr ⟨(), .inr ⟨y, .inl ⟨⟩⟩⟩, rfl⟩ = (5 : ℝ≥0∞)⁻¹ :=
  rfl

/-- After the claims comes the opening challenge. Its error is the opening error `1 / 2`. -/
theorem compiledClosedError_opening (y : Bool) (claims : BCS.Claim bitInterface × PUnit) :
    compiledClosedError ⟨.inr ⟨(), .inr ⟨y, .inr ⟨(), .inr ⟨claims, .inl ⟨⟩⟩⟩⟩⟩, rfl⟩ =
      (2 : ℝ≥0∞)⁻¹ :=
  rfl

/-- Every error of the compiled verifier is below one. -/
theorem compiledClosedError_lt_one (n : ChallengeNode oracleRoles
    (protocolWith closedPlan closedPhase)) : compiledClosedError n < 1 := by
  rcases n with ⟨_ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, n⟩⟩⟩⟩⟩⟩, h⟩
  all_goals first
    | exact ENNReal.inv_lt_one.2 (by norm_num : (1 : ℝ≥0∞) < 3)
    | exact ENNReal.inv_lt_one.2 (by norm_num : (1 : ℝ≥0∞) < 5)
    | exact ENNReal.inv_lt_one.2 (by norm_num : (1 : ℝ≥0∞) < 2)
    | cases h

/-- **The transfer theorem on the closed instance.** The compiled verifier, with the sent bit
committed by the masked commitment and opened by the spot check, is round-by-round knowledge sound
for the source relations at every uniform draw. Its errors are `1 / 3` at the commit challenge,
`1 / 5` at the source challenge and `1 / 2` at the opening challenge. The only hypothesis is that
the draw is uniform. `compile_closed_rbrKnowledgeSoundness_sampleable` removes it for the draw of
the `SampleableType` instances.

The input witness is the input bit itself, so some extractor satisfies the property with zero
error. What this instance tests is the transfer: the explicit certificate `closedCert` built by
`compiledCert`, and where each of the three distinct errors lands. -/
theorem compile_closed_rbrKnowledgeSoundness
    {draw : ChallengeDraw (protocolWith closedPlan closedPhase)} (hdraw : draw.IsUniform) :
    (verifier closedPlan closedPhase sourceVerifier).toOracleVerifier.rbrKnowledgeSoundnessUsing
      draw sourceRelation sourceOutput compiledClosedError :=
  compile_rbrKnowledgeSoundness_of_rbrBinding challengeQueryImpl_isUniform
    (sourceVerifier_rbrKnowledgeSoundness challengeQueryImpl_isUniform) closedPlan_rbrBinding
    closedPhase_rbrSound hdraw

/-! #### Running the extractor -/

/-- Every challenge of the compiled protocol is drawn uniformly. -/
instance : Choreo.HasUniformChallenges (protocolWith closedPlan closedPhase) :=
  ⟨.challenge _ (.message _ fun _ => .challenge _ (.message _ fun _ =>
    .challenge _ (.message _ fun _ => .done)))⟩

/-- `compile_closed_rbrKnowledgeSoundness` at the draw of the `SampleableType` instances, with no
hypothesis. -/
theorem compile_closed_rbrKnowledgeSoundness_sampleable :
    (verifier closedPlan closedPhase sourceVerifier).toOracleVerifier.rbrKnowledgeSoundnessUsing
      (challengeQueryImpl oracleRoles _) sourceRelation sourceOutput compiledClosedError :=
  compile_closed_rbrKnowledgeSoundness challengeQueryImpl_isUniform

/-- **The certificate of the compiled verifier** at the input bit `expected` and the stated errors
`1 / 3`, `1 / 5` and `1 / 2`, built by `compiledCert` from the knowledge state functions of the
source verifier and of the opening phase. It is noncomputable only because it carries these real
errors in its type. -/
noncomputable def closedCert (expected : Bool) :=
  compiledCert sourceKnowledge (sourceKnowledge_locallyBounded challengeQueryImpl_isUniform le_rfl)
    (challengeQueryImpl_isUniform (q := sourceSpec)) closedPlan_rbrBinding
    (fun r views c _ _ => closedOpeningKnowledge r views c)
    (εOpen := fun _ _ _ _ => (2 : ℝ≥0∞)⁻¹)
    (fun r views c _ hdraw => closedOpeningKnowledge_locallyBounded r views c hdraw le_rfl)
    (expected, ()) (challengeQueryImpl oracleRoles _) challengeQueryImpl_isUniform

/-- The same certificate as `closedCert`, built from the same knowledge state functions at the
trivial error `1` everywhere. Its errors compile, so `#eval` can run its extractor. -/
def closedRunCert (expected : Bool) :=
  compiledCert sourceKnowledge
    (sourceKnowledge_locallyBounded challengeQueryImpl_isUniform (ε := 1)
      (ENNReal.inv_le_one.2 (by norm_num)))
    (challengeQueryImpl_isUniform (q := sourceSpec))
    (closedPlan_rbrBinding_le (ε := 1) (ENNReal.inv_le_one.2 (by norm_num)))
    (fun r views c _ _ => closedOpeningKnowledge r views c)
    (εOpen := fun _ _ _ _ => 1)
    (fun r views c _ hdraw => closedOpeningKnowledge_locallyBounded r views c hdraw
      (ENNReal.inv_le_one.2 (by norm_num)))
    (expected, ()) (challengeQueryImpl oracleRoles _) challengeQueryImpl_isUniform

/-- The compiled transcript with the commit challenge `z`, the masked answer `y`, the source
challenge `c`, the claimed value `claimed` of the sent bit, the opening challenge `e` and the opened
bit `opened`. -/
def compiledTranscript (z : Fin 3) (y : Bool) (c : Fin 5) (claimed e opened : Bool) :
    OracleTranscript (protocolWith closedPlan closedPhase) :=
  ⟨z, y, c, (⟨[()], fun _ => claimed⟩, ⟨⟩), e, opened, ⟨⟩⟩

/-- The input witness that the certificate extracts from a compiled transcript at the input bit
`expected`. -/
def closedExtract (expected : Bool) (tr : OracleTranscript (protocolWith closedPlan closedPhase)) :
    Option Bool :=
  (closedRunCert expected).extractRoot ((closedRunCert expected).tree.extractAlong tr ⟨⟩)

/-- The certificate at the stated errors extracts the same witness as the executed one: the
errors index the certificate but do not enter its extractor. -/
theorem closedCert_extract (expected : Bool)
    (tr : OracleTranscript (protocolWith closedPlan closedPhase)) :
    (closedCert expected).extractRoot ((closedCert expected).tree.extractAlong tr ⟨⟩) =
      closedExtract expected tr :=
  rfl

-- An honest prover with the bit `true` answers `true` at the challenge `1` and opens `true`. The
-- extracted witness is `true`, the input bit. An honest prover with the bit `false` at the
-- challenge `2` gives `false`. At the challenge `0` binding fails, the masked answer is `false`,
-- and the extractor follows the opened bit. In the fourth transcript the claim is `true`, the
-- opening challenge `false` skips the opening check, and the opened bit is `false`: the extractor
-- returns the opened bit, not the claim or the input bit. Both knowledge state functions extract on
-- every transcript, so extraction never fails here.
/-- info: (some true, some false, some true, some false) -/
#guard_msgs in
#eval (closedExtract true (compiledTranscript 1 true 2 true true true),
  closedExtract false (compiledTranscript 2 false 3 false true false),
  closedExtract true (compiledTranscript 0 false 4 true false true),
  closedExtract true (compiledTranscript 0 false 4 true false false))

end Closed

end Interactive.BCS.General.RoundByRoundTests
