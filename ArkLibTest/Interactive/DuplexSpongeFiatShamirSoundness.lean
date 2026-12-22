/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen, Yuxi Zheng, Michele Orrù
-/

import ArkLib.Interactive.FiatShamir.DuplexSponge.Soundness
import ArkLib.Interactive.FiatShamir.DuplexSponge.KnowledgeSoundness

/-! Instantiate the soundness and knowledge soundness of duplex-sponge Fiat–Shamir on a protocol
over bytes with one prover message and one challenge, with salt length `1`, rate `2` and capacity
`1`. The statement is a byte `x` and a witness is a square root `w` of `x` modulo `256`. The
prover sends one byte, the verifier answers with a two-byte challenge, and accepts iff the byte is
a square root of `x` or the challenge is zero. The statement `2` has no square root.

The codec encodes the message as one unit and decodes the challenge by the identity on two units,
so its decoder bias is zero. The salt and the message fill one rate block, and the challenge
fills the next one. The DSFS verifier makes at most `1 + 1 + 1 + 1 = 4` sponge queries. -/
namespace Interactive.Tests.DuplexSpongeFiatShamirSoundness

open Interactive.DuplexSponge OracleComp OracleSpec Interaction PFunctor FreeM
  Interaction.TwoParty.Lens
open scoped ENNReal

/-! ## Fixture -/

private instance : SpongeSize UInt8 where
  N := 3
  R := 2

private instance : VCVCompatible UInt8 where

private abbrev ambient : OracleSpec PEmpty := []ₒ

/-- A challenge of two bytes. -/
private abbrev Word := Vector UInt8 2

/-- The zero challenge. -/
private abbrev zeroWord : Word := #v[0, 0]

/-- One message byte, then one two-byte challenge. -/
private def protocol : ProtocolSpec :=
  .liftBind (.message UInt8) fun _ =>
    .liftBind (.challenge Word) fun _ => .pure ()

/-- Encode the message as one unit and decode the challenge by the identity on two units. -/
private def codec : Codec protocol UInt8 where
  messageSize _ := 1
  challengeSize _ := 2
  encode := fun ⟨node, h⟩ m =>
    match node with
    | .inl _ => #v[m]
    | .inr ⟨_, .inl _⟩ => nomatch h
    | .inr ⟨_, .inr ⟨⟨⟩, node⟩⟩ => nomatch node
  parse := fun ⟨node, h⟩ word =>
    match node with
    | .inl _ => some (word[0]'(by decide))
    | .inr ⟨_, .inl _⟩ => nomatch h
    | .inr ⟨_, .inr ⟨⟨⟩, node⟩⟩ => nomatch node
  parse_encode := by
    rintro ⟨node, h⟩ m
    rcases node with _ | ⟨_, _ | ⟨⟨⟩, node⟩⟩
    · rfl
    · contradiction
    · nomatch node
  encode_of_parse_eq_some := by
    rintro ⟨node, h⟩ word m hp
    rcases node with _ | ⟨_, _ | ⟨⟨⟩, node⟩⟩
    · ext i hi
      have : i = 0 := by omega
      subst this
      simp [(Option.some.inj hp).symm]
    · exact nomatch h
    · exact nomatch node
  decode := fun ⟨node, h⟩ v =>
    match node with
    | .inl _ => nomatch h
    | .inr ⟨_, .inl _⟩ => v
    | .inr ⟨_, .inr ⟨⟨⟩, node⟩⟩ => nomatch node
  decode_surjective := fun ⟨node, h⟩ =>
    match node with
    | .inl _ => nomatch h
    | .inr ⟨_, .inl _⟩ => Function.surjective_id
    | .inr ⟨_, .inr ⟨⟨⟩, node⟩⟩ => nomatch node

/-- The challenge starts at a full squeeze cursor. -/
private theorem aligned : codec.ChallengesAligned := fun _ => ⟨rfl, trivial⟩

/-- Honest permutation budget of `codec`: `rateBlocks UInt8 1 + rateBlocks UInt8 2 = 2`. -/
private theorem hasBudget : Codec.HasHonestBudget protocol codec 2 :=
  ⟨by change rateBlocks UInt8 1 ≤ 2; decide,
    fun _ => ⟨by change rateBlocks UInt8 2 ≤ 2 - rateBlocks UInt8 1; decide, trivial⟩⟩

/-! `ChallengesAligned` also constrains the challenges after the first: a later challenge needs a
message of positive size since the previous one. -/

/-- A challenge after a message of positive size is aligned. -/
example : Codec.ChallengesAligned
    (protocol := .liftBind (.challenge Word) fun _ =>
      .liftBind (.message UInt8) fun _ =>
        .liftBind (.challenge Word) fun _ => .pure ())
    { messageSize := fun _ => 1
      challengeSize := fun _ => 2
      encode := fun ⟨node, h⟩ m =>
        match node with
        | .inl _ => nomatch h
        | .inr ⟨⟨⟩, .inl _⟩ => #v[m]
        | .inr ⟨⟨⟩, .inr ⟨_, .inl _⟩⟩ => nomatch h
        | .inr ⟨⟨⟩, .inr ⟨_, .inr ⟨⟨⟩, n⟩⟩⟩ => nomatch n
      parse := fun ⟨node, h⟩ w =>
        match node with
        | .inl _ => nomatch h
        | .inr ⟨⟨⟩, .inl _⟩ => some (w[0]'(by decide))
        | .inr ⟨⟨⟩, .inr ⟨_, .inl _⟩⟩ => nomatch h
        | .inr ⟨⟨⟩, .inr ⟨_, .inr ⟨⟨⟩, n⟩⟩⟩ => nomatch n
      parse_encode := by
        rintro ⟨node, h⟩ m
        rcases node with _ | ⟨⟨⟩, _ | ⟨_, _ | ⟨⟨⟩, n⟩⟩⟩
        · contradiction
        · rfl
        · contradiction
        · nomatch n
      encode_of_parse_eq_some := by
        rintro ⟨node, h⟩ w m hp
        rcases node with _ | ⟨⟨⟩, _ | ⟨_, _ | ⟨⟨⟩, n⟩⟩⟩
        · contradiction
        · ext i hi
          have : i = 0 := by change i < 1 at hi; omega
          subst this
          simp [(Option.some.inj hp).symm]
        · contradiction
        · nomatch n
      decode := fun ⟨node, h⟩ v =>
        match node with
        | .inl _ => v
        | .inr ⟨⟨⟩, .inl _⟩ => nomatch h
        | .inr ⟨⟨⟩, .inr ⟨_, .inl _⟩⟩ => v
        | .inr ⟨⟨⟩, .inr ⟨_, .inr ⟨⟨⟩, n⟩⟩⟩ => nomatch n
      decode_surjective := fun ⟨node, h⟩ =>
        match node with
        | .inl _ => Function.surjective_id
        | .inr ⟨⟨⟩, .inl _⟩ => nomatch h
        | .inr ⟨⟨⟩, .inr ⟨_, .inl _⟩⟩ => Function.surjective_id
        | .inr ⟨⟨⟩, .inr ⟨_, .inr ⟨⟨⟩, n⟩⟩⟩ => nomatch n } :=
  ⟨rfl, fun _ => ⟨rfl, trivial⟩⟩

/-- Two adjacent challenges are not aligned. -/
example : ¬ Codec.ChallengesAligned
    (protocol := .liftBind (.challenge Word) fun _ =>
      .liftBind (.challenge Word) fun _ => .pure ())
    { messageSize := fun _ => 0
      challengeSize := fun _ => 2
      encode := fun ⟨node, h⟩ =>
        match node with
        | .inl _ => nomatch h
        | .inr ⟨⟨⟩, .inl _⟩ => nomatch h
        | .inr ⟨⟨⟩, .inr ⟨⟨⟩, n⟩⟩ => nomatch n
      parse := fun ⟨node, h⟩ =>
        match node with
        | .inl _ => nomatch h
        | .inr ⟨⟨⟩, .inl _⟩ => nomatch h
        | .inr ⟨⟨⟩, .inr ⟨⟨⟩, n⟩⟩ => nomatch n
      parse_encode := by
        rintro ⟨node, h⟩
        rcases node with _ | ⟨⟨⟩, _ | ⟨⟨⟩, n⟩⟩
        · contradiction
        · contradiction
        · nomatch n
      encode_of_parse_eq_some := by
        rintro ⟨node, h⟩
        rcases node with _ | ⟨⟨⟩, _ | ⟨⟨⟩, n⟩⟩
        · contradiction
        · contradiction
        · nomatch n
      decode := fun ⟨node, _⟩ v =>
        match node with
        | .inl _ => v
        | .inr ⟨⟨⟩, .inl _⟩ => v
        | .inr ⟨⟨⟩, .inr ⟨⟨⟩, n⟩⟩ => nomatch n
      decode_surjective := fun ⟨node, _⟩ =>
        match node with
        | .inl _ => Function.surjective_id
        | .inr ⟨⟨⟩, .inl _⟩ => Function.surjective_id
        | .inr ⟨⟨⟩, .inr ⟨⟨⟩, n⟩⟩ => nomatch n } :=
  fun h => Bool.false_ne_true h.2.1

/-- A challenge after an empty message is not aligned. -/
example : ¬ Codec.ChallengesAligned
    (protocol := .liftBind (.challenge Word) fun _ =>
      .liftBind (.message Unit) fun _ =>
        .liftBind (.challenge Word) fun _ => .pure ())
    { messageSize := fun _ => 0
      challengeSize := fun _ => 2
      encode := fun _ _ => #v[]
      parse := fun ⟨node, h⟩ _ =>
        match node with
        | .inl _ => nomatch h
        | .inr ⟨⟨⟩, .inl _⟩ => some ()
        | .inr ⟨⟨⟩, .inr ⟨_, .inl _⟩⟩ => nomatch h
        | .inr ⟨⟨⟩, .inr ⟨_, .inr ⟨⟨⟩, n⟩⟩⟩ => nomatch n
      parse_encode := by
        rintro ⟨node, h⟩ _
        rcases node with _ | ⟨⟨⟩, _ | ⟨_, _ | ⟨⟨⟩, n⟩⟩⟩
        · contradiction
        · rfl
        · contradiction
        · nomatch n
      encode_of_parse_eq_some := by
        rintro ⟨node, h⟩ w _ _
        rcases node with _ | ⟨⟨⟩, _ | ⟨_, _ | ⟨⟨⟩, n⟩⟩⟩
        · contradiction
        · ext i hi; omega
        · contradiction
        · nomatch n
      decode := fun ⟨node, h⟩ v =>
        match node with
        | .inl _ => v
        | .inr ⟨⟨⟩, .inl _⟩ => nomatch h
        | .inr ⟨⟨⟩, .inr ⟨_, .inl _⟩⟩ => v
        | .inr ⟨⟨⟩, .inr ⟨_, .inr ⟨⟨⟩, n⟩⟩⟩ => nomatch n
      decode_surjective := fun ⟨node, h⟩ =>
        match node with
        | .inl _ => Function.surjective_id
        | .inr ⟨⟨⟩, .inl _⟩ => nomatch h
        | .inr ⟨⟨⟩, .inr ⟨_, .inl _⟩⟩ => Function.surjective_id
        | .inr ⟨⟨⟩, .inr ⟨_, .inr ⟨⟨⟩, n⟩⟩⟩ => nomatch n } :=
  fun h => Bool.false_ne_true (h.2 ()).1

private abbrev salted : ProtocolSpec := saltedProtocol UInt8 1 protocol

private instance (c : ChallengeNode plainRoles protocol) :
    SampleableType (challengeSpec plainRoles protocol c) :=
  match c with
  | ⟨.inl _, h⟩ => nomatch h
  | ⟨.inr ⟨_, .inl _⟩, _⟩ => inferInstanceAs (SampleableType Word)
  | ⟨.inr ⟨_, .inr ⟨_, node⟩⟩, _⟩ => nomatch node

private instance (c : ChallengeNode plainRoles salted) :
    SampleableType (challengeSpec plainRoles salted c) :=
  match c with
  | ⟨.inl _, h⟩ => nomatch h
  | ⟨.inr ⟨_, .inl _⟩, h⟩ => nomatch h
  | ⟨.inr ⟨_, .inr ⟨_, .inl _⟩⟩, _⟩ => inferInstanceAs (SampleableType Word)
  | ⟨.inr ⟨_, .inr ⟨_, .inr ⟨_, node⟩⟩⟩, _⟩ => nomatch node

private noncomputable instance : DecidableEq (ChallengeNode plainRoles salted) :=
  Classical.decEq _

/-- Accept iff the message is a square root of the statement or the challenge is zero. -/
private def verifier : Interactive.Verifier ambient protocol UInt8 Unit where
  verify x tr :=
    let root : UInt8 := tr.1
    let challenge : Word := tr.2.1
    if root * root = x ∨ challenge = zeroWord then pure () else failure

/-- A witness for the statement `x` is a square root of `x` modulo `256`. -/
private abbrev input : Set (UInt8 × UInt8) := {z | z.2 * z.2 = z.1}

private abbrev inputLanguage : Set UInt8 := {x | ∃ w : UInt8, (x, w) ∈ input}

private abbrev output : Set (Unit × Unit) := Set.univ

private abbrev saltedVerifier := prependSaltVerifier (U := UInt8) verifier 1

/-- The message byte of a salted transcript. -/
private def messageOf (tr : Transcript salted) : UInt8 := tr.2.1

/-- The challenge word of a salted transcript. -/
private def challengeOf (tr : Transcript salted) : Word := tr.2.2.1

/-- The salted verifier accepts only transcripts whose message is a square root of the statement
or whose challenge is zero. -/
private theorem accepts_of_validAcceptance {σ : Type} {impl : QueryImpl ambient (StateT σ ProbComp)}
    {x : UInt8} {tr : Transcript salted} {P : Set Unit}
    (h : saltedVerifier.validAcceptance impl x tr P) :
    messageOf tr * messageOf tr = x ∨ challengeOf tr = zeroWord := by
  rcases tr with ⟨salt, m, c, ⟨⟩⟩
  simp only [Verifier.validAcceptance, saltedVerifier, prependSaltVerifier, verifier] at h
  split at h
  · next hc => exact hc
  · simp at h

/-! ## Runtime evidence

The codec, the query count, the salted protocol and the salted verifier are computable. -/

-- `2` has no square root modulo `256`, and `4` has one.
/-- info: true -/
#guard_msgs in
#eval decide (!((List.range 256).any fun n => n.toUInt8 * n.toUInt8 == 2))
/-- info: true -/
#guard_msgs in
#eval decide ((List.range 256).any fun n => n.toUInt8 * n.toUInt8 == 4)

/-- info: true -/
#guard_msgs in
#eval decide (verifierQueryBound UInt8 1 2 = 4)

/-- info: true -/
#guard_msgs in
#eval decide ((codec.encode ⟨.inl (), rfl⟩ (7 : UInt8)).toList = [7])
/-- info: true -/
#guard_msgs in
#eval decide ((show Word from codec.decode ⟨.inr ⟨(7 : UInt8), .inl ()⟩, rfl⟩ #v[3, 5]) ==
  #v[3, 5])
/-- info: true -/
#guard_msgs in
#eval decide (codec.challengeSize ⟨.inr ⟨(7 : UInt8), .inl ()⟩, rfl⟩ = 2)

/-- Run the salted verifier on the salt `9`, the message `root` and the challenge `c`. -/
private def runSalted (x root : UInt8) (c : Word) : Option Unit :=
  let tr : Transcript salted := ⟨#v[9], root, c, ⟨⟩⟩
  (simulateQ (⟨fun q => q.elim⟩ : QueryImpl ambient Id)
    (saltedVerifier.verify x tr).run).run

/-- info: true -/
#guard_msgs in
#eval decide (runSalted 4 2 #v[1, 1] = some ())
/-- info: true -/
#guard_msgs in
#eval decide (runSalted 4 3 #v[1, 1] = none)
/-- info: true -/
#guard_msgs in
#eval decide (runSalted 2 3 #v[0, 0] = some ())

private abbrev Log := Array String

/-- Answer hash and permutation queries with fixed functions, and log them. -/
private def spongeImpl : QueryImpl (ambient + duplexSpongeOracle UInt8 UInt8) (StateM Log) where
  toFun
    | .inl q => q.elim
    | .inr (.inl _) => fun log => (#v[0], log.push "hash")
    | .inr (.inr (.inl s)) => fun log => (s.map (· + 1), log.push "forward")
    | .inr (.inr (.inr s)) => fun log => (s.map (· - 1), log.push "inverse")

/-- Run the DSFS verifier on the statement `x`, the salt `9` and the message `root`. -/
private def runDSFS (x root : UInt8) : Option Unit × Log :=
  let tr : Transcript (ProtocolSpec.narg (DuplexSponge.Proof UInt8 1 protocol)) :=
    ⟨(#v[9], ⟨root, (), ()⟩), ()⟩
  let V := Verifier.duplexSpongeFiatShamir verifier codec 1
  (simulateQ spongeImpl (V.verify x tr).run).run #[]

-- The salt and the message share one rate block, and the challenge is squeezed from the next
-- state: the DSFS verifier makes one hash query and one permutation call, within the per-move
-- count `4`. It accepts a square root and rejects a non-root whose squeezed challenge is not zero.
/-- info: true -/
#guard_msgs in
#eval decide ((runDSFS 4 2).2 == #["hash", "forward"])
/-- info: true -/
#guard_msgs in
#eval decide ((runDSFS 4 2).2.size ≤ verifierQueryBound UInt8 1 2)
/-- info: true -/
#guard_msgs in
#eval decide ((runDSFS 4 2).1 == some ())
/-- info: true -/
#guard_msgs in
#eval decide ((runDSFS 4 3).1 == none)

/-! ## The state-restoration premise

The salted verifier is round-by-round sound with error `1/65536` at its only challenge, hence
state-restoration sound with error `(Q + 1)/65536`. -/

private theorem card_UInt8 : Fintype.card UInt8 = 256 := by
  rw [← FinEnum.card_eq_fintypeCard, FinEnum.card_UInt8]
  rfl

private theorem card_Word : Fintype.card Word = 65536 := by
  rw [Fintype.card_congr Equiv.rootVectorEquivFin, Fintype.card_fun, Fintype.card_fin, card_UInt8]
  rfl

/-- The salted protocol draws its challenge word uniformly. -/
private theorem sampleAt_challenge (salt : Vector UInt8 1) (m : UInt8) (h) :
    sampleAt plainRoles (challengeQueryImpl plainRoles salted) (.down salt (.down m (.root _))) h =
      ($ᵗ Word : ProbComp Word) :=
  LawfulFunctor.id_map _


section RoundByRound

variable {σ : Type} (impl : QueryImpl ambient (StateT σ ProbComp))

/-- The statement has a square root before the message; after the message, the message is a
square root; after the challenge, the message is a square root or the challenge is zero. -/
private def state : StateFunction plainRoles salted UInt8 inputLanguage
    (fun stmt tr => saltedVerifier.validAcceptance impl stmt tr
      (Set.univ : Set Unit)) where
  toFun {_} pathPrefix history x := match pathPrefix, history with
    | .root _, _ => x ∈ inputLanguage
    | .down _ (.root _), _ => x ∈ inputLanguage
    | .down _ (.down _ (.root _)), history =>
      let root : UInt8 := history.2.1.1
      root * root = x
    | .down _ (.down _ (.down _ _)), history =>
      let root : UInt8 := history.2.1.1
      let challenge : Word := history.2.2.1.1
      root * root = x ∨ challenge = zeroWord
  emptyTranscript _ h := h
  proverMove pathPrefix history x howner hnot m := by
    cases pathPrefix with
    | root => exact hnot
    | down _ tail =>
      cases tail with
      | root => exact fun h => hnot ⟨m, h⟩
      | down _ tail =>
        cases tail with
        | root => exact nomatch howner
        | down _ tail => cases tail
  fullTranscript pathPrefix history x hnot := by
    cases pathPrefix with
    | down _ tail =>
      cases tail with
      | down _ tail =>
        cases tail with
        | down _ tail =>
          cases tail
          obtain ⟨⟨_, rfl⟩, ⟨_, rfl⟩, ⟨_, rfl⟩, ⟨⟩⟩ := history
          exact fun h => hnot (accepts_of_validAcceptance h)

/-- The challenge is zero with probability `1/65536`. -/
private theorem salted_rbrSoundness [Nonempty σ] :
    saltedVerifier.rbrSoundness impl inputLanguage (Set.univ : Set Unit)
      (fun _ => 1 / 65536) := by
  refine ⟨state impl, ?_⟩
  intro x _ a next pathPrefix h history
  cases pathPrefix with
  | root => exact nomatch h
  | down _ tail =>
    cases tail with
    | root => exact nomatch h
    | down _ tail =>
      cases tail with
      | root =>
        rw [sampleAt_challenge]
        refine (prEvent_mono _ _ (fun c : Word => c = zeroWord) ?_).trans ?_
        · rintro c ⟨hbefore, hafter⟩
          exact hafter.resolve_left hbefore
        · rw [SampleableType.prEvent_uniformSample_eq_singleton, card_Word]
          norm_num
      | down _ tail => cases tail

end RoundByRound

/-- The salted verifier is state-restoration sound with error `(Q + 1)/65536`. -/
private theorem salted_srSoundness (world : StatefulOracle unifSpec ambient) (Q : ℕ) :
    saltedVerifier.srSoundness world fsKeyedCounts inputLanguage Set.univ Q
      ((Q + 1 : ℕ) * (1 / 65536)) := by
  obtain ⟨st, _⟩ := OracleComp.support_nonempty world.init
  let : Nonempty world.State := ⟨st⟩
  exact Verifier.srSoundness_of_rbrSoundness_uniform (salted_rbrSoundness world.impl)
    (fun _ => trivial) (fun _ => le_rfl) fun path => by
      obtain ⟨_, _, _, ⟨⟩⟩ := path
      exact le_of_eq rfl

/-! ## Soundness

With one sponge query, the error is `2/65536` for the salted verifier, `(1 + 4)²/256` for a
capacity collision, and zero for the decoder bias: `3201/32768` in total. -/

private theorem decode_bijective (node : ChallengeNode plainRoles protocol) :
    Function.Bijective (codec.decode node) :=
  match node with
  | ⟨.inl _, h⟩ => nomatch h
  | ⟨.inr ⟨_, .inl _⟩, _⟩ => Function.bijective_id
  | ⟨.inr ⟨_, .inr ⟨_, node⟩⟩, _⟩ => nomatch node

/-- The identity decoder has no bias. -/
private noncomputable def bias : Codec.PathBias protocol codec where
  bound _ := 0
  allowances := [0]
  covers _ := ⟨le_rfl, trivial⟩
  decode_isBiased node := by
    rw [discreteTVDist.eq_zero_of_evalDistEq
      (SampleableType.map_uniformSample_evalDistEq_of_bijective
        (β := challengeSpec plainRoles protocol node) (decode_bijective node)).symm]
    simp

private theorem bias_max : bias.max = 0 := by simp [Codec.PathBias.max, bias]

private theorem bias_total : bias.total = 0 := by simp [Codec.PathBias.total, bias]

/-- The error of the fixture at one sponge query. -/
private theorem error_eq :
    ((1 + 1 : ℕ) : ℝ≥0∞) * (1 / 65536) +
        ((1 + verifierQueryBound UInt8 1 2 : ℕ) : ℝ≥0∞) ^ 2 /
          (Fintype.card UInt8 : ℝ≥0∞) ^ SpongeSize.C UInt8 +
        (1 : ℕ) * (bias.max : ℝ≥0∞) + (bias.total : ℝ≥0∞) =
      3201 / 32768 := by
  have hL : verifierQueryBound UInt8 1 2 = 4 := rfl
  have hC : SpongeSize.C UInt8 = 1 := rfl
  rw [hL, hC, card_UInt8, bias_max, bias_total]
  norm_num
  rw [← ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness),
    ENNReal.toReal_add (by finiteness) (by finiteness)]
  simp only [ENNReal.toReal_mul, ENNReal.toReal_div]
  norm_num

/-- DSFS soundness of the fixture at one sponge query, with error `3201/32768`. -/
theorem soundness (world : StatefulOracle unifSpec ambient) :
    (Verifier.duplexSpongeFiatShamir verifier codec 1).soundness
      (idealWorldWith (StmtIn := UInt8) (U := UInt8) world).toStatefulOracle
      (publicQueryCounts (ι := PEmpty) (StmtIn := UInt8) (U := UInt8)) inputLanguage
      Set.univ 1 (3201 / 32768) := by
  have h := Verifier.duplexSpongeFiatShamir_soundness_of_challengesAligned (StmtIn := UInt8)
    protocol codec aligned hasBudget bias 1 verifier world (fun _ => False) inputLanguage
    Set.univ 1 _ (salted_srSoundness world 1)
  rwa [error_eq] at h

/-! ## Knowledge soundness

The knowledge state function extracts the square root from the message. It is round-by-round
knowledge sound with error `1/65536` at the challenge, hence the salted verifier is
state-restoration knowledge sound with error `(Q + 1)/65536` for its completed-view extractor.
With one sponge query, the DSFS extractor built from that extractor has error `3201/32768`. -/

private noncomputable instance : DecidableEq (ChallengeNode plainRoles protocol) :=
  Classical.decEq _

/-- The DSFS output decoder: the accepted unit statement has the unit witness. -/
private abbrev decoder (_ : UInt8) : Extractor.OutputDecoder (roles := plainRoles)
    (protocol := ProtocolSpec.narg (DuplexSponge.Proof UInt8 1 protocol))
    (ProverOut := fun _ => Unit) (WitOut := fun _ => Unit)
    Unit Unit :=
  ⟨fun _ _ => some (), fun _ _ _ => some (), fun _ _ _ => ()⟩

section RoundByRoundKnowledge

variable {σ : Type} (impl : QueryImpl ambient (StateT σ ProbComp))

/-- Every intermediate witness is a byte. Before the message it is a square root of the
statement; after the message, the message is a square root; after the challenge, the message is
a square root or the challenge is zero. Extraction replaces the witness by the message at the
message step and keeps it otherwise. -/
private def knowledge : KnowledgeStateFunction plainRoles salted UInt8 (fun _ _ => Unit)
    (fun _ => UInt8) (fun x w => (x, w) ∈ input)
    (fun x tr _ => saltedVerifier.validAcceptance impl x tr Set.univ) where
  Witness _ {_} _ _ := UInt8
  toFun x {_} pathPrefix history w := match pathPrefix, history with
    | .root _, _ => w * w = x
    | .down _ (.root _), _ => w * w = x
    | .down _ (.down _ (.root _)), history =>
      let root : UInt8 := history.2.1.1
      root * root = x
    | .down _ (.down _ (.down _ _)), history =>
      let root : UInt8 := history.2.1.1
      let challenge : Word := history.2.2.1.1
      root * root = x ∨ challenge = zeroWord
  extractRoot _ w := some w
  extractStep _ {_ _} pathPrefix _ m w := by
    cases pathPrefix with
    | root => exact w
    | down _ tail =>
      cases tail with
      | root => exact (show UInt8 from m)
      | down _ _ => exact w
  extractLeaf _ _ _ _ := 0
  emptyTranscript _ w h := ⟨w, rfl, h⟩
  proverMove pathPrefix _ _ howner m w hw := by
    cases pathPrefix with
    | root => exact hw
    | down _ tail =>
      cases tail with
      | root => exact hw
      | down _ tail =>
        cases tail with
        | root => exact nomatch howner
        | down _ tail => cases tail
  fullTranscript pathPrefix history x _ hvalid := by
    cases pathPrefix with
    | down _ tail =>
      cases tail with
      | down _ tail =>
        cases tail with
        | down _ tail =>
          cases tail
          obtain ⟨⟨_, rfl⟩, ⟨_, rfl⟩, ⟨_, rfl⟩, ⟨⟩⟩ := history
          exact accepts_of_validAcceptance hvalid

/-- The extractor returns the message byte of the transcript. -/
private theorem extractAlong_eq (x : UInt8) (tr : Transcript salted) :
    (knowledge impl).extractAlong x tr () = some (messageOf tr) := by
  rcases tr with ⟨_, _, _, ⟨⟩⟩
  rfl

/-- A bad challenge is zero, which has probability `1/65536`. -/
private theorem knowledge_bounded :
    (knowledge impl).LocallyBounded (challengeQueryImpl plainRoles salted)
      (fun _ => 1 / 65536) := by
  intro x a next pathPrefix h history
  cases pathPrefix with
  | root => exact nomatch h
  | down _ tail =>
    cases tail with
    | root => exact nomatch h
    | down _ tail =>
      cases tail with
      | root =>
        erw [prefixSampleAt_ofNodes, sampleAt_challenge]
        refine (prEvent_mono _ _ (fun c : Word => c = zeroWord) ?_).trans ?_
        · rintro c ⟨_, hbefore, hafter⟩
          exact hafter.resolve_left hbefore
        · rw [SampleableType.prEvent_uniformSample_eq_singleton, card_Word]
          norm_num [PrefixError.ofNodes]
      | down _ tail => cases tail

end RoundByRoundKnowledge

/-- The completed-view extractor of the knowledge state function. -/
private noncomputable abbrev srExtractor (world : StatefulOracle unifSpec ambient) :=
  (knowledge world.impl).srExtractor (ambient := ambient)
    (WitOut := fun _ path => saltedFamily (fun _ => Unit) ⟨path, ()⟩) fun _ _ _ => some ()

/-- The salted verifier is state-restoration knowledge sound with error `(Q + 1)/65536`. -/
private theorem salted_srKnowledgeSoundness (world : StatefulOracle unifSpec ambient) (Q : ℕ) :
    saltedVerifier.srKnowledgeSoundnessWith world fsKeyedCounts input output
      (FiatShamir.srClaim fun x => saltedDecoder (decoder x))
      (FiatShamir.srWitness fun x => saltedDecoder (decoder x))
      (FiatShamir.srReadOut fun x => saltedDecoder (decoder x)) (srExtractor world) Q
      ((Q + 1 : ℕ) * (1 / 65536)) :=
  saltedVerifier.srKnowledgeSoundnessWith_mono world fsKeyedCounts
    (Verifier.srKnowledgeSoundnessWith_of_rbrKnowledgeSoundness
      (relOut := fun _ _ _ _ => True) (knowledge world.impl)
      (knowledge_bounded world.impl) _ (fun _ _ _ _ _ _ => ⟨(), rfl, trivial⟩)
      (fun _ => trivial) Q)
    le_rfl (srError_le_uniform (fun _ => le_rfl) fun path => by
      obtain ⟨_, _, _, ⟨⟩⟩ := path
      exact le_of_eq rfl)

/-- DSFS knowledge soundness of the fixture at one sponge query, with `d2sExtractor` applied to
the completed-view extractor and error `3201/32768`. -/
theorem knowledgeSoundness (world : StatefulOracle unifSpec ambient) :
    NARG.Verifier.knowledgeSoundnessWith
      (Verifier.duplexSpongeFiatShamir verifier codec 1)
      (idealWorldWith (StmtIn := UInt8) (U := UInt8) world).toStatefulOracle
      (publicQueryCounts (ι := PEmpty) (StmtIn := UInt8) (U := UInt8)) input
      output 1 decoder
      (d2sExtractor codec (srExtractor world).toNARG)
      (3201 / 32768) := by
  have h := Verifier.duplexSpongeFiatShamir_knowledgeSoundnessWith_of_sr_of_challengesAligned
    (StmtIn := UInt8) protocol codec aligned hasBudget bias 1 verifier world (fun _ => False) input
    output decoder (srExtractor world) 1 _ (salted_srKnowledgeSoundness world 1)
  rwa [error_eq] at h

/-! ## Non-trivial ambient oracle counting -/

section AmbientCounting

private abbrev AmbientOracle := Unit →ₒ UInt8

/-- Count every query to `AmbientOracle`. -/
private abbrev ambientCountsAll : Unit → Prop := fun _ => True

/-- Accept iff the challenge is zero, after querying `AmbientOracle`. -/
private def ambientVerifier : Interactive.Verifier AmbientOracle protocol UInt8 Unit where
  verify _ tr :=
    let challenge : Word := tr.2.1
    if challenge = zeroWord then do
      let _ ← liftM (AmbientOracle.query ())
      pure ()
    else failure

private abbrev saltedAmbientVerifier := prependSaltVerifier (U := UInt8) ambientVerifier 1

private theorem ambient_accepts {σ : Type} {impl : QueryImpl AmbientOracle (StateT σ ProbComp)}
    {x : UInt8} {tr : Transcript salted} {P : Set Unit}
    (h : saltedAmbientVerifier.validAcceptance impl x tr P) :
    challengeOf tr = zeroWord := by
  rcases tr with ⟨salt, m, c, ⟨⟩⟩
  simp only [Verifier.validAcceptance, saltedAmbientVerifier, prependSaltVerifier,
    ambientVerifier] at h
  split at h
  · next hc => exact hc
  · simp at h

private def ambientState {σ : Type} (impl : QueryImpl AmbientOracle (StateT σ ProbComp)) :
    StateFunction plainRoles salted UInt8 (∅ : Set UInt8)
      (fun stmt tr => saltedAmbientVerifier.validAcceptance impl stmt tr
        (Set.univ : Set Unit)) where
  toFun {_} pathPrefix history _ := match pathPrefix, history with
    | .root _, _ => False
    | .down _ (.root _), _ => False
    | .down _ (.down _ (.root _)), _ => False
    | .down _ (.down _ (.down _ _)), history =>
      let challenge : Word := history.2.2.1.1
      challenge = zeroWord
  emptyTranscript _ h := h
  proverMove pathPrefix _ _ howner hnot _ := by
    cases pathPrefix with
    | root => exact hnot
    | down _ tail =>
      cases tail with
      | root => exact hnot
      | down _ tail =>
        cases tail with
        | root => exact nomatch howner
        | down _ tail => cases tail
  fullTranscript pathPrefix history _ hnot := by
    cases pathPrefix with
    | down _ tail =>
      cases tail with
      | down _ tail =>
        cases tail with
        | down _ tail =>
          cases tail
          obtain ⟨⟨_, rfl⟩, ⟨_, rfl⟩, ⟨_, rfl⟩, ⟨⟩⟩ := history
          exact fun h => hnot (ambient_accepts h)

private theorem ambient_rbrSoundness {σ : Type} [Nonempty σ]
    (impl : QueryImpl AmbientOracle (StateT σ ProbComp)) :
    saltedAmbientVerifier.rbrSoundness impl (∅ : Set UInt8) (Set.univ : Set Unit)
      (fun _ => 1 / 65536) := by
  refine ⟨ambientState impl, ?_⟩
  intro _ _ _ _ pathPrefix h _
  cases pathPrefix with
  | root => exact nomatch h
  | down _ tail =>
    cases tail with
    | root => exact nomatch h
    | down _ tail =>
      cases tail with
      | root =>
        rw [sampleAt_challenge]
        refine (prEvent_mono _ _ (fun c : Word => c = zeroWord) ?_).trans ?_
        · rintro c ⟨_, hafter⟩
          exact hafter
        · rw [SampleableType.prEvent_uniformSample_eq_singleton, card_Word]
          norm_num
      | down _ tail => cases tail

private theorem ambient_srSoundness (world : StatefulOracle unifSpec AmbientOracle) (Q : ℕ) :
    saltedAmbientVerifier.srSoundness world (fsKeyedCountsWith ambientCountsAll)
      (∅ : Set UInt8) Set.univ Q ((Q + 1 : ℕ) * (1 / 65536)) := by
  obtain ⟨st, _⟩ := OracleComp.support_nonempty world.init
  let : Nonempty world.State := ⟨st⟩
  exact Verifier.srSoundness_of_rbrSoundness_uniform (ambient_rbrSoundness world.impl)
    (fun _ => trivial) (fun _ => le_rfl) fun path => by
      obtain ⟨_, _, _, ⟨⟩⟩ := path
      exact le_of_eq rfl

/-- Instantiate `Verifier.duplexSpongeFiatShamir_soundness` with non-trivial `ambientCounts`. -/
theorem soundness_withAmbient (world : StatefulOracle unifSpec AmbientOracle) :
    (Verifier.duplexSpongeFiatShamir ambientVerifier codec 1).soundness
      (idealWorldWith (StmtIn := UInt8) (U := UInt8) world).toStatefulOracle
      (publicQueryCountsWith (ι := Unit) (StmtIn := UInt8) (U := UInt8) ambientCountsAll)
      (∅ : Set UInt8) Set.univ 1 (3201 / 32768) := by
  have h := Verifier.duplexSpongeFiatShamir_soundness_of_challengesAligned (StmtIn := UInt8)
    protocol codec aligned hasBudget bias 1 ambientVerifier world ambientCountsAll
    (∅ : Set UInt8) Set.univ 1 _ (ambient_srSoundness world 1)
  rwa [error_eq] at h

private def ambientKnowledge {σ : Type} (impl : QueryImpl AmbientOracle (StateT σ ProbComp)) :
    KnowledgeStateFunction plainRoles salted UInt8 (fun _ _ => Unit)
      (fun _ => Unit) (fun x w => (x, w) ∈ (∅ : Set (UInt8 × Unit)))
      (fun x tr _ => saltedAmbientVerifier.validAcceptance impl x tr Set.univ) where
  Witness _ {_} _ _ := Unit
  toFun _ {_} pathPrefix history _ := match pathPrefix, history with
    | .root _, _ => False
    | .down _ (.root _), _ => False
    | .down _ (.down _ (.root _)), _ => False
    | .down _ (.down _ (.down _ _)), history =>
      let challenge : Word := history.2.2.1.1
      challenge = zeroWord
  extractRoot _ _ := some ()
  extractStep _ {_ _} _ _ _ _ := ()
  extractLeaf _ _ _ _ := ()
  emptyTranscript _ _ h := False.elim (by simp at h)
  proverMove pathPrefix _ _ howner _ _ hw := by
    cases pathPrefix with
    | root => exact hw
    | down _ tail =>
      cases tail with
      | root => exact hw
      | down _ tail =>
        cases tail with
        | root => exact nomatch howner
        | down _ tail => cases tail
  fullTranscript pathPrefix history _ _ hvalid := by
    cases pathPrefix with
    | down _ tail =>
      cases tail with
      | down _ tail =>
        cases tail with
        | down _ tail =>
          cases tail
          obtain ⟨⟨_, rfl⟩, ⟨_, rfl⟩, ⟨_, rfl⟩, ⟨⟩⟩ := history
          exact ambient_accepts hvalid

private theorem ambient_knowledge_bounded {σ : Type}
    (impl : QueryImpl AmbientOracle (StateT σ ProbComp)) :
    (ambientKnowledge impl).LocallyBounded (challengeQueryImpl plainRoles salted)
      (fun _ => 1 / 65536) := by
  intro _ _ _ pathPrefix h _
  cases pathPrefix with
  | root => exact nomatch h
  | down _ tail =>
    cases tail with
    | root => exact nomatch h
    | down _ tail =>
      cases tail with
      | root =>
        erw [prefixSampleAt_ofNodes, sampleAt_challenge]
        refine (prEvent_mono _ _ (fun c : Word => c = zeroWord) ?_).trans ?_
        · rintro c ⟨_, _, hafter⟩
          exact hafter
        · rw [SampleableType.prEvent_uniformSample_eq_singleton, card_Word]
          norm_num [PrefixError.ofNodes]
      | down _ tail => cases tail

private noncomputable abbrev ambientSrExtractor (world : StatefulOracle unifSpec AmbientOracle) :=
  (ambientKnowledge world.impl).srExtractor (ambient := AmbientOracle)
    (WitOut := fun _ path => saltedFamily (fun _ => Unit) ⟨path, ()⟩) fun _ _ _ => some ()

private theorem ambient_srKnowledgeSoundness (world : StatefulOracle unifSpec AmbientOracle)
    (Q : ℕ) :
    saltedAmbientVerifier.srKnowledgeSoundnessWith world (fsKeyedCountsWith ambientCountsAll)
      (∅ : Set (UInt8 × Unit)) output
      (FiatShamir.srClaim fun x => saltedDecoder (decoder x))
      (FiatShamir.srWitness fun x => saltedDecoder (decoder x))
      (FiatShamir.srReadOut fun x => saltedDecoder (decoder x))
      (ambientSrExtractor world) Q ((Q + 1 : ℕ) * (1 / 65536)) :=
  saltedAmbientVerifier.srKnowledgeSoundnessWith_mono world (fsKeyedCountsWith ambientCountsAll)
    (Verifier.srKnowledgeSoundnessWith_of_rbrKnowledgeSoundness
      (relOut := fun _ _ _ _ => True) (ambientKnowledge world.impl)
      (ambient_knowledge_bounded world.impl) _ (fun _ _ _ _ _ _ => ⟨(), rfl, trivial⟩)
      (fun _ => trivial) Q)
    le_rfl (srError_le_uniform (fun _ => le_rfl) fun path => by
      obtain ⟨_, _, _, ⟨⟩⟩ := path
      exact le_of_eq rfl)

/-- Instantiate `Verifier.duplexSpongeFiatShamir_knowledgeSoundnessWith_of_sr` with non-trivial
`ambientCounts`. -/
theorem knowledgeSoundness_withAmbient (world : StatefulOracle unifSpec AmbientOracle) :
    NARG.Verifier.knowledgeSoundnessWith
      (Verifier.duplexSpongeFiatShamir ambientVerifier codec 1)
      (idealWorldWith (StmtIn := UInt8) (U := UInt8) world).toStatefulOracle
      (publicQueryCountsWith (ι := Unit) (StmtIn := UInt8) (U := UInt8) ambientCountsAll)
      (∅ : Set (UInt8 × Unit)) output 1 decoder
      (d2sExtractor codec (ambientSrExtractor world).toNARG)
      (3201 / 32768) := by
  have h := Verifier.duplexSpongeFiatShamir_knowledgeSoundnessWith_of_sr_of_challengesAligned
    (StmtIn := UInt8) protocol codec aligned hasBudget bias 1 ambientVerifier world
    ambientCountsAll (∅ : Set (UInt8 × Unit)) output decoder (ambientSrExtractor world) 1 _
    (ambient_srKnowledgeSoundness world 1)
  rwa [error_eq] at h

end AmbientCounting

/-! ## Dependent branching-tree acceptance test

Message 1 is a branch bit `b : Bool` encoded as one byte (`0` or `1`):
* `b = false`: `P(1 byte) → V(2 bytes)` (depth 2 after `b`);
* `b = true`: `P(2 bytes) → V(1 byte) → P(1 byte) → V(2 bytes)` (depth 4 after `b`).

One `Codec`, one `Codec.PathBias`, and one `Codec.HasHonestBudget` cover both branches, proving
DSFS soundness and knowledge soundness directly over the branching `ProtocolSpec` tree. -/

section BranchingTree

private abbrev Byte := Vector UInt8 1
private abbrev zeroByte : Byte := #v[0]

private def branchTail : Bool → ProtocolSpec
  | false =>
      .liftBind (.message UInt8) fun _ =>
        .liftBind (.challenge Word) fun _ => .pure ()
  | true =>
      .liftBind (.message Word) fun _ =>
        .liftBind (.challenge Byte) fun _ =>
          .liftBind (.message UInt8) fun _ =>
            .liftBind (.challenge Word) fun _ => .pure ()

private def branchingProtocol : ProtocolSpec :=
  .liftBind (.message Bool) branchTail

private abbrev branchingSalted : ProtocolSpec := saltedProtocol UInt8 1 branchingProtocol

private def branchCodec : (b : Bool) → Codec (branchTail b) UInt8
  | false => codec
  | true =>
    { messageSize := fun
        | ⟨.inl _, _⟩ => 2
        | ⟨.inr ⟨_, .inl _⟩, h⟩ => nomatch h
        | ⟨.inr ⟨_, .inr ⟨⟨⟩, .inl _⟩⟩, _⟩ => 1
        | ⟨.inr ⟨_, .inr ⟨⟨⟩, .inr ⟨_, .inl _⟩⟩⟩, h⟩ => nomatch h
        | ⟨.inr ⟨_, .inr ⟨⟨⟩, .inr ⟨_, .inr ⟨⟨⟩, n⟩⟩⟩⟩, _⟩ => nomatch n
      challengeSize := fun
        | ⟨.inl _, h⟩ => nomatch h
        | ⟨.inr ⟨_, .inl _⟩, _⟩ => 1
        | ⟨.inr ⟨_, .inr ⟨⟨⟩, .inl _⟩⟩, h⟩ => nomatch h
        | ⟨.inr ⟨_, .inr ⟨⟨⟩, .inr ⟨_, .inl _⟩⟩⟩, _⟩ => 2
        | ⟨.inr ⟨_, .inr ⟨⟨⟩, .inr ⟨_, .inr ⟨⟨⟩, n⟩⟩⟩⟩, _⟩ => nomatch n
      encode := fun
        | ⟨.inl _, _⟩, m => m
        | ⟨.inr ⟨_, .inl _⟩, h⟩, _ => nomatch h
        | ⟨.inr ⟨_, .inr ⟨⟨⟩, .inl _⟩⟩, _⟩, m => #v[m]
        | ⟨.inr ⟨_, .inr ⟨⟨⟩, .inr ⟨_, .inl _⟩⟩⟩, h⟩, _ => nomatch h
        | ⟨.inr ⟨_, .inr ⟨⟨⟩, .inr ⟨_, .inr ⟨⟨⟩, n⟩⟩⟩⟩, _⟩, _ => nomatch n
      parse := fun
        | ⟨.inl _, _⟩, w => some w
        | ⟨.inr ⟨_, .inl _⟩, h⟩, _ => nomatch h
        | ⟨.inr ⟨_, .inr ⟨⟨⟩, .inl _⟩⟩, _⟩, w => some (w[0]'(Nat.zero_lt_one))
        | ⟨.inr ⟨_, .inr ⟨⟨⟩, .inr ⟨_, .inl _⟩⟩⟩, h⟩, _ => nomatch h
        | ⟨.inr ⟨_, .inr ⟨⟨⟩, .inr ⟨_, .inr ⟨⟨⟩, n⟩⟩⟩⟩, _⟩, _ => nomatch n
      parse_encode := by
        rintro ⟨node, h⟩ m
        rcases node with _ | ⟨_, _ | ⟨⟨⟩, _ | ⟨_, _ | ⟨⟨⟩, n⟩⟩⟩⟩
        · rfl
        · contradiction
        · rfl
        · contradiction
        · nomatch n
      encode_of_parse_eq_some := by
        rintro ⟨node, h⟩ w m hp
        rcases node with _ | ⟨_, _ | ⟨⟨⟩, _ | ⟨_, _ | ⟨⟨⟩, n⟩⟩⟩⟩
        · exact (Option.some.inj hp).symm
        · contradiction
        · ext i hi
          have : i = 0 := by change i < 1 at hi; omega
          subst this
          simp [(Option.some.inj hp).symm]
        · contradiction
        · nomatch n
      decode := fun
        | ⟨.inl _, h⟩, _ => nomatch h
        | ⟨.inr ⟨_, .inl _⟩, _⟩, v => v
        | ⟨.inr ⟨_, .inr ⟨⟨⟩, .inl _⟩⟩, h⟩, _ => nomatch h
        | ⟨.inr ⟨_, .inr ⟨⟨⟩, .inr ⟨_, .inl _⟩⟩⟩, _⟩, v => v
        | ⟨.inr ⟨_, .inr ⟨⟨⟩, .inr ⟨_, .inr ⟨⟨⟩, n⟩⟩⟩⟩, _⟩, _ => nomatch n
      decode_surjective := fun
        | ⟨.inl _, h⟩ => nomatch h
        | ⟨.inr ⟨_, .inl _⟩, _⟩ => Function.surjective_id
        | ⟨.inr ⟨_, .inr ⟨⟨⟩, .inl _⟩⟩, h⟩ => nomatch h
        | ⟨.inr ⟨_, .inr ⟨⟨⟩, .inr ⟨_, .inl _⟩⟩⟩, _⟩ => Function.surjective_id
        | ⟨.inr ⟨_, .inr ⟨⟨⟩, .inr ⟨_, .inr ⟨⟨⟩, n⟩⟩⟩⟩, _⟩ => nomatch n }

private def branchingCodec : Codec branchingProtocol UInt8 where
  messageSize
    | ⟨.inl _, _⟩ => 1
    | ⟨.inr ⟨b, n⟩, h⟩ => (branchCodec b).messageSize ⟨n, h⟩
  challengeSize
    | ⟨.inl _, h⟩ => nomatch h
    | ⟨.inr ⟨b, n⟩, h⟩ => (branchCodec b).challengeSize ⟨n, h⟩
  encode
    | ⟨.inl _, _⟩, false => #v[0]
    | ⟨.inl _, _⟩, true => #v[1]
    | ⟨.inr ⟨b, n⟩, h⟩, m => (branchCodec b).encode ⟨n, h⟩ m
  parse
    | ⟨.inl _, _⟩, w =>
        if w[0]'(Nat.zero_lt_one) == 0 then some false
        else if w[0]'(Nat.zero_lt_one) == 1 then some true
        else none
    | ⟨.inr ⟨b, n⟩, h⟩, w => (branchCodec b).parse ⟨n, h⟩ w
  parse_encode := by
    rintro ⟨node, h⟩ m
    rcases node with _ | ⟨b, n⟩
    · cases m <;> rfl
    · exact (branchCodec b).parse_encode ⟨n, h⟩ m
  encode_of_parse_eq_some := by
    rintro ⟨node, h⟩ w m hp
    rcases node with _ | ⟨b, n⟩
    · change (if w[0]'(Nat.zero_lt_one) == 0 then some false
        else if w[0]'(Nat.zero_lt_one) == 1 then some true else none) = some m at hp
      split_ifs at hp with h0 h1
      · cases hp; ext i hi; have : i = 0 := by change i < 1 at hi; omega
        subst this; exact congrArg UInt8.toNat (beq_iff_eq.mp h0).symm
      · cases hp; ext i hi; have : i = 0 := by change i < 1 at hi; omega
        subst this; exact congrArg UInt8.toNat (beq_iff_eq.mp h1).symm
    · exact (branchCodec b).encode_of_parse_eq_some ⟨n, h⟩ w m hp
  decode
    | ⟨.inl _, h⟩, _ => nomatch h
    | ⟨.inr ⟨b, n⟩, h⟩, v => (branchCodec b).decode ⟨n, h⟩ v
  decode_surjective
    | ⟨.inl _, h⟩ => nomatch h
    | ⟨.inr ⟨b, n⟩, h⟩ => (branchCodec b).decode_surjective ⟨n, h⟩

private theorem branching_aligned : branchingCodec.ChallengesAligned := by
  rintro (_ | _)
  · exact fun _ => ⟨rfl, trivial⟩
  · exact fun _ => ⟨rfl, fun _ => ⟨rfl, trivial⟩⟩

private theorem branching_pos (node : ChallengeNode plainRoles branchingProtocol) :
    0 < branchingCodec.challengeSize node := by
  rcases node with ⟨(_ | ⟨b, n⟩), h⟩
  · contradiction
  · cases b
    · rcases n with _ | ⟨_, _ | ⟨⟨⟩, n⟩⟩
      · contradiction
      · exact Nat.two_pos
      · nomatch n
    · rcases n with _ | ⟨_, _ | ⟨⟨⟩, _ | ⟨_, _ | ⟨⟨⟩, n⟩⟩⟩⟩
      · contradiction
      · exact Nat.one_pos
      · contradiction
      · exact Nat.two_pos
      · nomatch n

private theorem branching_budget : Codec.HasHonestBudget branchingProtocol branchingCodec 5 :=
  ⟨by change rateBlocks UInt8 1 ≤ 5; decide, fun b => by
    cases b
    · exact ⟨by change rateBlocks UInt8 1 ≤ 5 - rateBlocks UInt8 1; decide,
        fun _ => ⟨by change rateBlocks UInt8 2 ≤ 5 - rateBlocks UInt8 1 - rateBlocks UInt8 1
                     decide, trivial⟩⟩
    · exact ⟨by change rateBlocks UInt8 2 ≤ 5 - rateBlocks UInt8 1; decide,
        fun _ => ⟨by change rateBlocks UInt8 1 ≤ 5 - rateBlocks UInt8 1 - rateBlocks UInt8 2
                     decide,
          ⟨by change rateBlocks UInt8 1 ≤
                5 - rateBlocks UInt8 1 - rateBlocks UInt8 2 - rateBlocks UInt8 1; decide,
            fun _ => ⟨by
              change rateBlocks UInt8 2 ≤ 5 - rateBlocks UInt8 1 - rateBlocks UInt8 2 -
                rateBlocks UInt8 1 - rateBlocks UInt8 1
              decide, trivial⟩⟩⟩⟩⟩

private instance (c : ChallengeNode plainRoles branchingProtocol) :
    SampleableType (challengeSpec plainRoles branchingProtocol c) :=
  match c with
  | ⟨.inl _, h⟩ => nomatch h
  | ⟨.inr ⟨false, .inl _⟩, h⟩ => nomatch h
  | ⟨.inr ⟨false, .inr ⟨_, .inl _⟩⟩, _⟩ => inferInstanceAs (SampleableType Word)
  | ⟨.inr ⟨false, .inr ⟨_, .inr ⟨_, n⟩⟩⟩, _⟩ => nomatch n
  | ⟨.inr ⟨true, .inl _⟩, h⟩ => nomatch h
  | ⟨.inr ⟨true, .inr ⟨_, .inl _⟩⟩, _⟩ => inferInstanceAs (SampleableType Byte)
  | ⟨.inr ⟨true, .inr ⟨_, .inr ⟨⟨⟩, .inl _⟩⟩⟩, h⟩ => nomatch h
  | ⟨.inr ⟨true, .inr ⟨_, .inr ⟨⟨⟩, .inr ⟨_, .inl _⟩⟩⟩⟩, _⟩ =>
      inferInstanceAs (SampleableType Word)
  | ⟨.inr ⟨true, .inr ⟨_, .inr ⟨⟨⟩, .inr ⟨_, .inr ⟨⟨⟩, n⟩⟩⟩⟩⟩, _⟩ => nomatch n

private instance (c : ChallengeNode plainRoles branchingSalted) :
    SampleableType (challengeSpec plainRoles branchingSalted c) :=
  match c with
  | ⟨.inl _, h⟩ => nomatch h
  | ⟨.inr ⟨_, .inl _⟩, h⟩ => nomatch h
  | ⟨.inr ⟨_, .inr ⟨false, .inl _⟩⟩, h⟩ => nomatch h
  | ⟨.inr ⟨_, .inr ⟨false, .inr ⟨_, .inl _⟩⟩⟩, _⟩ => inferInstanceAs (SampleableType Word)
  | ⟨.inr ⟨_, .inr ⟨false, .inr ⟨_, .inr ⟨_, n⟩⟩⟩⟩, _⟩ => nomatch n
  | ⟨.inr ⟨_, .inr ⟨true, .inl _⟩⟩, h⟩ => nomatch h
  | ⟨.inr ⟨_, .inr ⟨true, .inr ⟨_, .inl _⟩⟩⟩, _⟩ => inferInstanceAs (SampleableType Byte)
  | ⟨.inr ⟨_, .inr ⟨true, .inr ⟨_, .inr ⟨⟨⟩, .inl _⟩⟩⟩⟩, h⟩ => nomatch h
  | ⟨.inr ⟨_, .inr ⟨true, .inr ⟨_, .inr ⟨⟨⟩, .inr ⟨_, .inl _⟩⟩⟩⟩⟩, _⟩ =>
      inferInstanceAs (SampleableType Word)
  | ⟨.inr ⟨_, .inr ⟨true, .inr ⟨_, .inr ⟨⟨⟩, .inr ⟨_, .inr ⟨⟨⟩, n⟩⟩⟩⟩⟩⟩, _⟩ => nomatch n

private noncomputable instance : DecidableEq (ChallengeNode plainRoles branchingProtocol) :=
  Classical.decEq _

private noncomputable instance : DecidableEq (ChallengeNode plainRoles branchingSalted) :=
  Classical.decEq _

private theorem branching_decode_bijective (node : ChallengeNode plainRoles branchingProtocol) :
    Function.Bijective (branchingCodec.decode node) := by
  rcases node with ⟨node, h⟩
  rcases node with _ | ⟨b, n⟩
  · contradiction
  · cases b
    · rcases n with _ | ⟨_, _ | ⟨⟨⟩, n⟩⟩
      · contradiction
      · exact Function.bijective_id
      · nomatch n
    · rcases n with _ | ⟨_, _ | ⟨⟨⟩, _ | ⟨_, _ | ⟨⟨⟩, n⟩⟩⟩⟩
      · contradiction
      · exact Function.bijective_id
      · contradiction
      · exact Function.bijective_id
      · nomatch n

private noncomputable def branchingBias : Codec.PathBias branchingProtocol branchingCodec where
  bound _ := 0
  allowances := [0, 0]
  covers b := by
    cases b
    · exact fun _ => ⟨le_rfl, trivial⟩
    · exact fun _ => ⟨le_rfl, fun _ => ⟨le_rfl, trivial⟩⟩
  decode_isBiased node := by
    rw [discreteTVDist.eq_zero_of_evalDistEq
      (SampleableType.map_uniformSample_evalDistEq_of_bijective
        (β := challengeSpec plainRoles branchingProtocol node)
        (branching_decode_bijective node)).symm]
    simp

private def branchingVerifier : Interactive.Verifier ambient branchingProtocol UInt8 Unit where
  verify _ tr :=
    match tr with
    | ⟨false, _, c, _⟩ =>
      let challenge : Word := c
      if challenge = zeroWord then pure () else failure
    | ⟨true, _, _, _, c, _⟩ =>
      let challenge : Word := c
      if challenge = zeroWord then pure () else failure

private abbrev branchingSaltedVerifier := prependSaltVerifier (U := UInt8) branchingVerifier 1

private theorem sampleAt_false_word (salt : Vector UInt8 1) (m : UInt8) (h) :
    sampleAt plainRoles (challengeQueryImpl plainRoles branchingSalted)
      (.down salt (.down false (.down m (.root _)))) h = ($ᵗ Word : ProbComp Word) :=
  LawfulFunctor.id_map _

private theorem sampleAt_true_word (salt : Vector UInt8 1) (m₁ : Word)
    (c₁ : PlainPoly.B (PlainPos.challenge Byte)) (m₂ : UInt8) (h) :
    sampleAt plainRoles (challengeQueryImpl plainRoles branchingSalted)
      (.down salt (.down true (.down m₁ (.down c₁ (.down m₂ (.root _)))))) h =
      ($ᵗ Word : ProbComp Word) :=
  LawfulFunctor.id_map _

private def branchingPred : ∀ {t : ProtocolSpec},
    (pathPrefix : Cursor.Spine branchingSalted t) →
    PartialTranscriptAt plainRoles pathPrefix → Prop
  | _, .down _ (.down false (.down _ (.down _ _))), history =>
    (history.2.2.2.1.1 : Word) = zeroWord
  | _, .down _ (.down true (.down _ (.down _ (.down _ (.down _ _))))), history =>
    (history.2.2.2.2.2.1.1 : Word) = zeroWord
  | _, _, _ => False

private def branchingState {σ : Type} (impl : QueryImpl ambient (StateT σ ProbComp)) :
    StateFunction plainRoles branchingSalted UInt8 (∅ : Set UInt8)
      (fun stmt tr => branchingSaltedVerifier.validAcceptance impl stmt tr
        (Set.univ : Set Unit)) where
  toFun {_} pathPrefix history _ := branchingPred pathPrefix history
  emptyTranscript _ h := h
  proverMove pathPrefix history _ howner hnot m := by
    cases pathPrefix with
    | root => exact hnot
    | down _ tail =>
      cases tail with
      | root => cases m <;> exact hnot
      | down b tail =>
        cases b with
        | false =>
          cases tail with
          | root => exact hnot
          | down _ tail =>
            cases tail with
            | root => exact nomatch howner
            | down _ tail => cases tail
        | true =>
          cases tail with
          | root => exact hnot
          | down _ tail =>
            cases tail with
            | root => exact nomatch howner
            | down _ tail =>
              cases tail with
              | root => exact hnot
              | down _ tail =>
                cases tail with
                | root => exact nomatch howner
                | down _ tail => cases tail
  fullTranscript pathPrefix history _ hnot := by
    cases pathPrefix with
    | down _ tail =>
      cases tail with
      | down b tail =>
        cases b with
        | false =>
          cases tail with
          | down _ tail =>
            cases tail with
            | down _ tail =>
              cases tail
              intro h
              rcases history with ⟨⟨s, hs⟩, ⟨b, hb⟩, ⟨m, hm⟩, ⟨c, hc⟩, ⟨⟩⟩
              cases b
              · cases hs; cases hb; cases hm; cases hc
                change branchingSaltedVerifier.validAcceptance impl _ ⟨s, false, m, c, ()⟩ _ at h
                simp only [Verifier.validAcceptance, branchingSaltedVerifier, prependSaltVerifier,
                  branchingVerifier] at h
                split at h <;> first | exact hnot (by assumption) | simp at h
              · cases hb
        | true =>
          cases tail with
          | down _ tail =>
            cases tail with
            | down _ tail =>
              cases tail with
              | down _ tail =>
                cases tail with
                | down _ tail =>
                  cases tail
                  intro h
                  rcases history with ⟨⟨s, hs⟩, ⟨b, hb⟩, ⟨m₁, hm₁⟩, ⟨c₁, hc₁⟩, ⟨m₂, hm₂⟩,
                    ⟨c₂, hc₂⟩, ⟨⟩⟩
                  cases b
                  · cases hb
                  · cases hs; cases hb; cases hm₁; cases hc₁; cases hm₂; cases hc₂
                    change branchingSaltedVerifier.validAcceptance impl _
                      ⟨s, true, m₁, c₁, m₂, c₂, ()⟩ _ at h
                    simp only [Verifier.validAcceptance, branchingSaltedVerifier,
                      prependSaltVerifier, branchingVerifier] at h
                    split at h <;> first | exact hnot (by assumption) | simp at h

private noncomputable def branchingStepErr : ChallengeNode plainRoles branchingSalted → ℝ≥0∞
  | ⟨.inr ⟨_, .inr ⟨true, .inr ⟨_, .inl _⟩⟩⟩, _⟩ => 0
  | _ => 1 / 65536

private theorem branchingStepErr_le (c : ChallengeNode plainRoles branchingSalted) :
    branchingStepErr c ≤ 1 / 65536 := by
  unfold branchingStepErr
  split <;> simp

private theorem branchingStepErr_sum_le (path : Path branchingSalted) :
    ∑ c ∈ challengeNodesOn plainRoles branchingSalted path, branchingStepErr c ≤ 1 / 65536 := by
  obtain ⟨s, b, rest⟩ := path
  cases b with
  | false =>
    obtain ⟨m, c, ⟨⟩⟩ := rest
    change ∑ x ∈ challengeNodesOn plainRoles
        (.liftBind (.message (Vector UInt8 1)) fun _ =>
          .liftBind (.message Bool) branchTail)
        ⟨s, ⟨false, ⟨m, ⟨c, ()⟩⟩⟩⟩, branchingStepErr x ≤ (1 / 65536 : ℝ≥0∞)
    simp only [challengeNodesOn, branchTail, owner, plainRoles]
    erw [Finset.sum_map, Finset.sum_map, Finset.sum_map, Finset.sum_cons, Finset.sum_map,
      Finset.sum_empty]
    simp only [add_zero, branchingStepErr]
    exact le_rfl
  | true =>
    obtain ⟨m₁, c₁, m₂, c₂, ⟨⟩⟩ := rest
    change ∑ x ∈ challengeNodesOn plainRoles
        (.liftBind (.message (Vector UInt8 1)) fun _ =>
          .liftBind (.message Bool) branchTail)
        ⟨s, ⟨true, ⟨m₁, ⟨c₁, ⟨m₂, ⟨c₂, ()⟩⟩⟩⟩⟩⟩, branchingStepErr x ≤ (1 / 65536 : ℝ≥0∞)
    simp only [challengeNodesOn, branchTail, owner, plainRoles]
    erw [Finset.sum_map, Finset.sum_map, Finset.sum_map, Finset.sum_cons, Finset.sum_map,
      Finset.sum_map, Finset.sum_cons, Finset.sum_map, Finset.sum_empty]
    simp only [add_zero, branchingStepErr]
    exact (zero_add (1 / 65536 : ℝ≥0∞)).le

private theorem branchingError_le (Q : ℕ) :
    Q * (⨆ c, branchingStepErr c) +
      ⨆ path, ∑ c ∈ challengeNodesOn plainRoles branchingSalted path, branchingStepErr c ≤
      (Q + 1 : ℕ) * (1 / 65536) := by
  rw [Nat.cast_add, add_mul, Nat.cast_one, one_mul]
  exact add_le_add (mul_le_mul_right (iSup_le branchingStepErr_le) _)
    (iSup_le branchingStepErr_sum_le)

private theorem branching_rbrSoundness {σ : Type} [Nonempty σ]
    (impl : QueryImpl ambient (StateT σ ProbComp)) :
    branchingSaltedVerifier.rbrSoundness impl (∅ : Set UInt8) (Set.univ : Set Unit)
      branchingStepErr := by
  refine ⟨branchingState impl, ?_⟩
  intro _ _ _ _ pathPrefix h _
  cases pathPrefix with
  | root => exact nomatch h
  | down _ tail =>
    cases tail with
    | root => exact nomatch h
    | down b tail =>
      cases b with
      | false =>
        cases tail with
        | root => exact nomatch h
        | down _ tail =>
          cases tail with
          | root =>
            rw [sampleAt_false_word]
            exact (prEvent_mono _ _ (fun c : Word => c = zeroWord) (fun _ hc => hc.2)).trans
              (by rw [SampleableType.prEvent_uniformSample_eq_singleton, card_Word]
                  norm_num [branchingStepErr, spineChallenge, spineNode]
                  rfl)
          | down _ tail => cases tail
      | true =>
        cases tail with
        | root => exact nomatch h
        | down _ tail =>
          cases tail with
          | root =>
            exact le_trans (prEvent_mono _ _ (fun _ => False) (fun _ hc => hc.2))
              (by simp [branchingStepErr])
          | down _ tail =>
            cases tail with
            | root => exact nomatch h
            | down _ tail =>
              cases tail with
              | root =>
                rw [sampleAt_true_word]
                exact (prEvent_mono _ _ (fun c : Word => c = zeroWord) (fun _ hc => hc.2)).trans
                  (by rw [SampleableType.prEvent_uniformSample_eq_singleton, card_Word]
                      norm_num [branchingStepErr, spineChallenge, spineNode]
                      rfl)
              | down _ tail => cases tail

private theorem branching_srSoundness (world : StatefulOracle unifSpec ambient) (Q : ℕ) :
    branchingSaltedVerifier.srSoundness world fsKeyedCounts (∅ : Set UInt8) Set.univ Q
      ((Q + 1 : ℕ) * (1 / 65536)) := by
  obtain ⟨st, _⟩ := OracleComp.support_nonempty world.init
  let : Nonempty world.State := ⟨st⟩
  exact branchingSaltedVerifier.srSoundness_mono world fsKeyedCounts
    (Verifier.srSoundness_of_rbrSoundness (branching_rbrSoundness world.impl) (fun _ => trivial))
    le_rfl (branchingError_le Q)

private theorem branching_bias_max : branchingBias.max = 0 := by
  simp [Codec.PathBias.max, branchingBias]

private theorem branching_bias_total : branchingBias.total = 0 := by
  simp [Codec.PathBias.total, branchingBias]

private theorem branching_error_eq :
    ((1 + 1 : ℕ) : ℝ≥0∞) * (1 / 65536) +
        ((1 + verifierQueryBound UInt8 1 5 : ℕ) : ℝ≥0∞) ^ 2 /
          (Fintype.card UInt8 : ℝ≥0∞) ^ SpongeSize.C UInt8 +
        (1 : ℕ) * (branchingBias.max : ℝ≥0∞) + (branchingBias.total : ℝ≥0∞) =
      8193 / 32768 := by
  have hL : verifierQueryBound UInt8 1 5 = 7 := rfl
  have hC : SpongeSize.C UInt8 = 1 := rfl
  rw [hL, hC, card_UInt8, branching_bias_max, branching_bias_total]
  norm_num
  rw [← ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness),
    ENNReal.toReal_add (by finiteness) (by finiteness)]
  simp only [ENNReal.toReal_mul, ENNReal.toReal_div]
  norm_num

/-- Dependent branching-tree DSFS soundness with one `Codec`, one `Codec.PathBias`, and one
`Codec.HasHonestBudget`. -/
theorem branching_soundness (world : StatefulOracle unifSpec ambient) :
    (Verifier.duplexSpongeFiatShamir branchingVerifier branchingCodec 1).soundness
      (idealWorldWith (StmtIn := UInt8) (U := UInt8) world).toStatefulOracle
      (publicQueryCounts (ι := PEmpty) (StmtIn := UInt8) (U := UInt8))
      (∅ : Set UInt8) Set.univ 1 (8193 / 32768) := by
  have h := Verifier.duplexSpongeFiatShamir_soundness_of_challengesAligned (StmtIn := UInt8)
    branchingProtocol branchingCodec branching_aligned branching_budget branchingBias 1
    branchingVerifier world (fun _ => False) (∅ : Set UInt8) Set.univ 1 _
    (branching_srSoundness world 1)
  rwa [branching_error_eq] at h

private abbrev branchingDecoder (_ : UInt8) : Extractor.OutputDecoder (roles := plainRoles)
    (protocol := ProtocolSpec.narg (DuplexSponge.Proof UInt8 1 branchingProtocol))
    (ProverOut := fun _ => Unit) (WitOut := fun _ => Unit) Unit Unit :=
  ⟨fun _ _ => some (), fun _ _ _ => some (), fun _ _ _ => ()⟩

private def branchingKnowledge {σ : Type} (impl : QueryImpl ambient (StateT σ ProbComp)) :
    KnowledgeStateFunction plainRoles branchingSalted UInt8 (fun _ _ => Unit)
      (fun _ => Unit) (fun x w => (x, w) ∈ (∅ : Set (UInt8 × Unit)))
      (fun x tr _ => branchingSaltedVerifier.validAcceptance impl x tr Set.univ) where
  Witness _ {_} _ _ := Unit
  toFun _ {_} pathPrefix history _ := branchingPred pathPrefix history
  extractRoot _ _ := some ()
  extractStep _ {_ _} _ _ _ _ := ()
  extractLeaf _ _ _ _ := ()
  emptyTranscript _ _ h := False.elim h
  proverMove pathPrefix _ _ howner m _ hw := by
    cases pathPrefix with
    | root => exact hw
    | down _ tail =>
      cases tail with
      | root => cases m <;> exact hw
      | down b tail =>
        cases b with
        | false =>
          cases tail with
          | root => exact hw
          | down _ tail =>
            cases tail with
            | root => exact nomatch howner
            | down _ tail => cases tail
        | true =>
          cases tail with
          | root => exact hw
          | down _ tail =>
            cases tail with
            | root => exact nomatch howner
            | down _ tail =>
              cases tail with
              | root => exact hw
              | down _ tail =>
                cases tail with
                | root => exact nomatch howner
                | down _ tail => cases tail
  fullTranscript pathPrefix history _ _ hvalid := by
    cases pathPrefix with
    | down _ tail =>
      cases tail with
      | down b tail =>
        cases b with
        | false =>
          cases tail with
          | down _ tail =>
            cases tail with
            | down _ tail =>
              cases tail
              rcases history with ⟨⟨s, hs⟩, ⟨b, hb⟩, ⟨m, hm⟩, ⟨c, hc⟩, ⟨⟩⟩
              cases b
              · cases hs; cases hb; cases hm; cases hc
                change branchingSaltedVerifier.validAcceptance impl _
                  ⟨s, false, m, c, ()⟩ _ at hvalid
                simp only [Verifier.validAcceptance, branchingSaltedVerifier, prependSaltVerifier,
                  branchingVerifier] at hvalid
                split at hvalid <;> first | assumption | simp at hvalid
              · cases hb
        | true =>
          cases tail with
          | down _ tail =>
            cases tail with
            | down _ tail =>
              cases tail with
              | down _ tail =>
                cases tail with
                | down _ tail =>
                  cases tail
                  rcases history with ⟨⟨s, hs⟩, ⟨b, hb⟩, ⟨m₁, hm₁⟩, ⟨c₁, hc₁⟩, ⟨m₂, hm₂⟩,
                    ⟨c₂, hc₂⟩, ⟨⟩⟩
                  cases b
                  · cases hb
                  · cases hs; cases hb; cases hm₁; cases hc₁; cases hm₂; cases hc₂
                    change branchingSaltedVerifier.validAcceptance impl _
                      ⟨s, true, m₁, c₁, m₂, c₂, ()⟩ _ at hvalid
                    simp only [Verifier.validAcceptance, branchingSaltedVerifier,
                      prependSaltVerifier, branchingVerifier] at hvalid
                    split at hvalid <;> first | assumption | simp at hvalid

private theorem branching_knowledge_bounded {σ : Type}
    (impl : QueryImpl ambient (StateT σ ProbComp)) :
    (branchingKnowledge impl).LocallyBounded (challengeQueryImpl plainRoles branchingSalted)
      branchingStepErr := by
  intro _ _ _ pathPrefix h _
  cases pathPrefix with
  | root => exact nomatch h
  | down _ tail =>
    cases tail with
    | root => exact nomatch h
    | down b tail =>
      cases b with
      | false =>
        cases tail with
        | root => exact nomatch h
        | down _ tail =>
          cases tail with
          | root =>
            erw [prefixSampleAt_ofNodes]
            rw [sampleAt_false_word]
            exact (prEvent_mono _ _ (fun c : Word => c = zeroWord)
              (fun _ ⟨_, _, hafter⟩ => hafter)).trans
              (by rw [SampleableType.prEvent_uniformSample_eq_singleton, card_Word]
                  norm_num [PrefixError.ofNodes, branchingStepErr, spineChallenge, spineNode]
                  rfl)
          | down _ tail => cases tail
      | true =>
        cases tail with
        | root => exact nomatch h
        | down _ tail =>
          cases tail with
          | root =>
            erw [prefixSampleAt_ofNodes]
            exact le_trans (prEvent_mono _ _ (fun _ => False) (fun _ ⟨_, _, hafter⟩ => hafter))
              (by simp [PrefixError.ofNodes, branchingStepErr])
          | down _ tail =>
            cases tail with
            | root => exact nomatch h
            | down _ tail =>
              cases tail with
              | root =>
                erw [prefixSampleAt_ofNodes]
                rw [sampleAt_true_word]
                exact (prEvent_mono _ _ (fun c : Word => c = zeroWord)
              (fun _ ⟨_, _, hafter⟩ => hafter)).trans
                  (by rw [SampleableType.prEvent_uniformSample_eq_singleton, card_Word]
                      norm_num [PrefixError.ofNodes, branchingStepErr, spineChallenge, spineNode]
                      rfl)
              | down _ tail => cases tail

private noncomputable abbrev branchingSrExtractor (world : StatefulOracle unifSpec ambient) :=
  (branchingKnowledge world.impl).srExtractor (ambient := ambient)
    (WitOut := fun _ path => saltedFamily (fun _ => Unit) ⟨path, ()⟩) fun _ _ _ => some ()

private theorem branching_srKnowledgeSoundness (world : StatefulOracle unifSpec ambient) (Q : ℕ) :
    branchingSaltedVerifier.srKnowledgeSoundnessWith world fsKeyedCounts
      (∅ : Set (UInt8 × Unit)) output
      (FiatShamir.srClaim fun x => saltedDecoder (branchingDecoder x))
      (FiatShamir.srWitness fun x => saltedDecoder (branchingDecoder x))
      (FiatShamir.srReadOut fun x => saltedDecoder (branchingDecoder x))
      (branchingSrExtractor world) Q ((Q + 1 : ℕ) * (1 / 65536)) :=
  branchingSaltedVerifier.srKnowledgeSoundnessWith_mono world fsKeyedCounts
    (Verifier.srKnowledgeSoundnessWith_of_rbrKnowledgeSoundness
      (relOut := fun _ _ _ _ => True) (branchingKnowledge world.impl)
      (branching_knowledge_bounded world.impl) _ (fun _ _ _ _ _ _ => ⟨(), rfl, trivial⟩)
      (fun _ => trivial) Q)
    le_rfl (branchingError_le Q)

/-- Dependent branching-tree DSFS knowledge soundness with one `Codec`, one `Codec.PathBias`,
and one `Codec.HasHonestBudget`. -/
theorem branching_knowledgeSoundness (world : StatefulOracle unifSpec ambient) :
    NARG.Verifier.knowledgeSoundnessWith
      (Verifier.duplexSpongeFiatShamir branchingVerifier branchingCodec 1)
      (idealWorldWith (StmtIn := UInt8) (U := UInt8) world).toStatefulOracle
      (publicQueryCounts (ι := PEmpty) (StmtIn := UInt8) (U := UInt8))
      (∅ : Set (UInt8 × Unit)) output 1 branchingDecoder
      (d2sExtractor branchingCodec (branchingSrExtractor world).toNARG)
      (8193 / 32768) := by
  have h := Verifier.duplexSpongeFiatShamir_knowledgeSoundnessWith_of_sr_of_challengesAligned
    (StmtIn := UInt8) branchingProtocol branchingCodec branching_aligned branching_budget
    branchingBias 1 branchingVerifier world (fun _ => False) (∅ : Set (UInt8 × Unit)) output
    branchingDecoder (branchingSrExtractor world) 1 _ (branching_srKnowledgeSoundness world 1)
  rwa [branching_error_eq] at h

-- Runtime check of the branching verifier query bound `1 + rateBlocks 1 + 5 = 7`.
/-- info: true -/
#guard_msgs in
#eval decide (verifierQueryBound UInt8 1 5 = 7)

end BranchingTree

end Interactive.Tests.DuplexSpongeFiatShamirSoundness
