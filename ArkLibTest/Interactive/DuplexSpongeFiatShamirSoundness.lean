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
private def schedule : StaticProtocol := .message UInt8 (.challenge Word .done)

/-- Encode the message as one unit and decode the challenge by the identity on two units. -/
private def sc : StaticCodec UInt8 schedule :=
  .message 1 (fun m => #v[m]) (fun word => some (word[0]'(by decide)))
    (fun _ => rfl)
    (fun {v _} h => by
      ext i hi
      have : i = 0 := by omega
      subst this
      simp [(Option.some.inj h).symm])
    (.challenge 2 id Function.surjective_id .done)

/-- The challenge starts at a full squeeze cursor. -/
private theorem aligned : sc.ChallengesAligned := ⟨rfl, trivial⟩

/-! `ChallengesAligned` also constrains the challenges after the first: a later challenge needs a
message of positive size since the previous one. -/

/-- A challenge after a message of positive size is aligned. -/
example : (StaticCodec.challenge (U := UInt8) (tail := .message UInt8 (.challenge Word .done)) 2
    id Function.surjective_id (.message 1 (fun m => #v[m])
      (fun word => some (word[0]'(by decide))) (fun _ => rfl)
      (fun {v _} h => by
        ext i hi
        have : i = 0 := by omega
        subst this
        simp [(Option.some.inj h).symm])
      (.challenge 2 id Function.surjective_id .done))).ChallengesAligned :=
  ⟨rfl, rfl, trivial⟩

/-- Two adjacent challenges are not aligned. -/
example : ¬ (StaticCodec.challenge (U := UInt8) (tail := .challenge Word .done) 2 id
    Function.surjective_id (.challenge 2 id Function.surjective_id .done)).ChallengesAligned :=
  fun h => Bool.false_ne_true h.2.1

/-- A challenge after an empty message is not aligned. -/
example : ¬ (StaticCodec.challenge (U := UInt8) (tail := .message Unit (.challenge Word .done)) 2
    id Function.surjective_id (.message 0 (fun _ => #v[]) (fun _ => some ()) (fun _ => rfl)
      (fun _ => by ext i hi; omega)
      (.challenge 2 id Function.surjective_id .done))).ChallengesAligned :=
  fun h => Bool.false_ne_true h.2.1

private abbrev salted : ProtocolSpec := saltedProtocol UInt8 1 schedule.toProtocol

private instance (c : ChallengeNode plainRoles schedule.toProtocol) :
    SampleableType (challengeSpec plainRoles schedule.toProtocol c) :=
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
private def verifier :
    Interactive.Verifier ambient schedule.toProtocol UInt8 Unit where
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
#eval decide (sc.verifierQueryCount 1 = 4)
/-- info: true -/
#guard_msgs in
#eval decide (sc.permutationQueryCount = 2)

/-- info: true -/
#guard_msgs in
#eval decide (((StaticCodec.toCodec schedule sc).encode ⟨.inl (), rfl⟩ (7 : UInt8)).toList = [7])
/-- info: true -/
#guard_msgs in
#eval decide ((show Word from (StaticCodec.toCodec schedule sc).decode
  ⟨.inr ⟨(7 : UInt8), .inl ()⟩, rfl⟩ #v[3, 5]) == #v[3, 5])
/-- info: true -/
#guard_msgs in
#eval decide
  ((StaticCodec.toCodec schedule sc).challengeSize ⟨.inr ⟨(7 : UInt8), .inl ()⟩, rfl⟩ = 2)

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
  let tr : Transcript (ProtocolSpec.narg (DuplexSponge.Proof UInt8 1 schedule.toProtocol)) :=
    ⟨(#v[9], ⟨root, (), ()⟩), ()⟩
  let V := Verifier.duplexSpongeFiatShamir verifier (StaticCodec.toCodec schedule sc) 1
  (simulateQ spongeImpl (V.verify x tr).run).run #[]

-- The salt and the message share one rate block, and the challenge is squeezed from the next
-- state: the DSFS verifier makes one hash query and one permutation call, within the per-move
-- count `4`. It accepts a square root and rejects a non-root whose squeezed challenge is not zero.
/-- info: true -/
#guard_msgs in
#eval decide ((runDSFS 4 2).2 == #["hash", "forward"])
/-- info: true -/
#guard_msgs in
#eval decide ((runDSFS 4 2).2.size ≤ sc.verifierQueryCount 1)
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


/-- The unsalted protocol draws its challenge word uniformly. -/
private theorem plain_sampleAt_challenge (m : UInt8) (h) :
    sampleAt plainRoles (challengeQueryImpl plainRoles schedule.toProtocol) (.down m (.root _)) h =
      ($ᵗ Word : ProbComp Word) :=
  LawfulFunctor.id_map _

/-- The verifier accepts only transcripts whose message is a square root of the statement or whose
challenge is zero. -/
private theorem plain_accepts_of_validAcceptance {σ : Type}
    {impl : QueryImpl ambient (StateT σ ProbComp)} {x : UInt8}
    {tr : Transcript schedule.toProtocol} {P : Set Unit}
    (h : verifier.validAcceptance impl x tr P) :
    (show UInt8 from tr.1) * (show UInt8 from tr.1) = x ∨ (show Word from tr.2.1) = zeroWord := by
  rcases tr with ⟨m, c, ⟨⟩⟩
  simp only [Verifier.validAcceptance, verifier] at h
  split at h
  · next hc => exact hc
  · simp at h

section RoundByRound

variable {σ : Type} (impl : QueryImpl ambient (StateT σ ProbComp))

/-- The round-by-round certificate of the verifier without the salt. The statement has a square
root before the message; after the message, the message is a square root; after the challenge,
the message is a square root or the challenge is zero. -/
private def state : StateFunction plainRoles schedule.toProtocol UInt8 inputLanguage
    (fun stmt tr => verifier.validAcceptance impl stmt tr (Set.univ : Set Unit)) where
  toFun {_} pathPrefix history x := match pathPrefix, history with
    | .root _, _ => x ∈ inputLanguage
    | .down _ (.root _), history =>
      let root : UInt8 := history.1.1
      root * root = x
    | .down _ (.down _ _), history =>
      let root : UInt8 := history.1.1
      let challenge : Word := history.2.1.1
      root * root = x ∨ challenge = zeroWord
  emptyTranscript _ h := h
  proverMove pathPrefix history x howner hnot m := by
    cases pathPrefix with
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
        cases tail
        obtain ⟨⟨_, rfl⟩, ⟨_, rfl⟩, ⟨⟩⟩ := history
        exact fun h => hnot (plain_accepts_of_validAcceptance h)

/-- The verifier without the salt is round-by-round sound with error `1/65536`: the challenge is
zero with that probability. -/
private theorem rbrSoundness [Nonempty σ] :
    verifier.rbrSoundness impl inputLanguage (Set.univ : Set Unit) (fun _ => 1 / 65536) := by
  refine ⟨state impl, ?_⟩
  intro x _ a next pathPrefix h history
  cases pathPrefix with
  | root => exact nomatch h
  | down _ tail =>
    cases tail with
    | root =>
      rw [plain_sampleAt_challenge]
      refine (prEvent_mono _ _ (fun c : Word => c = zeroWord) ?_).trans ?_
      · rintro c ⟨hbefore, hafter⟩
        exact hafter.resolve_left hbefore
      · rw [SampleableType.prEvent_uniformSample_eq_singleton, card_Word]
        norm_num
    | down _ tail => cases tail

end RoundByRound

/-- Every path of the protocol meets one challenge. -/
private theorem card_challengeNodesOn (path : Path schedule.toProtocol) :
    (challengeNodesOn plainRoles schedule.toProtocol path).card ≤ 1 := by
  obtain ⟨_, _, ⟨⟩⟩ := path
  exact le_of_eq rfl

/-! ## Soundness

The verifier without the salt is round-by-round sound with error `1/65536`.
`Verifier.duplexSpongeFiatShamir_soundness_of_rbrSoundness_uniform` lifts this certificate through
the salt. With one sponge query, the error is `(1 + 1)/65536` for the salted verifier,
`(1 + 4)²/256` for a capacity collision, and zero for the decoder bias: `3201/32768` in total. -/

private theorem decode_bijective (node : ChallengeNode plainRoles schedule.toProtocol) :
    Function.Bijective ((StaticCodec.toCodec schedule sc).decode node) :=
  match node with
  | ⟨.inl _, h⟩ => nomatch h
  | ⟨.inr ⟨_, .inl _⟩, _⟩ => Function.bijective_id
  | ⟨.inr ⟨_, .inr ⟨_, node⟩⟩, _⟩ => nomatch node

/-- The identity decoder has no bias. -/
private noncomputable def bias : Codec.PositionBias schedule (StaticCodec.toCodec schedule sc) where
  bound _ := 0
  decode_isBiased node := by
    rw [discreteTVDist.eq_zero_of_evalDistEq
      (SampleableType.map_uniformSample_evalDistEq_of_bijective
        (β := challengeSpec plainRoles schedule.toProtocol node) (decode_bijective node)).symm]
    simp

private theorem bias_max : bias.max = 0 := by simp [Codec.PositionBias.max, bias]

private theorem bias_total : bias.total = 0 := by simp [Codec.PositionBias.total, bias]

/-- The error of the fixture at one sponge query. -/
private theorem error_eq :
    ((1 + 1 : ℕ) : ℝ≥0∞) * (1 / 65536) +
        ((1 + sc.verifierQueryCount 1 : ℕ) : ℝ≥0∞) ^ 2 /
          (Fintype.card UInt8 : ℝ≥0∞) ^ SpongeSize.C UInt8 +
        (1 : ℕ) * (bias.max : ℝ≥0∞) + (bias.total : ℝ≥0∞) =
      3201 / 32768 := by
  have hL : sc.verifierQueryCount 1 = 4 := rfl
  have hC : SpongeSize.C UInt8 = 1 := rfl
  rw [hL, hC, card_UInt8, bias_max, bias_total]
  norm_num
  rw [← ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness),
    ENNReal.toReal_add (by finiteness) (by finiteness)]
  simp only [ENNReal.toReal_mul, ENNReal.toReal_div]
  norm_num

/-- DSFS soundness of the fixture at one sponge query, with error `3201/32768`. -/
theorem soundness (world : StatefulOracle unifSpec ambient) :
    (Verifier.duplexSpongeFiatShamir verifier (StaticCodec.toCodec schedule sc) 1).soundness
      (idealWorldWith (StmtIn := UInt8) (U := UInt8) world).toStatefulOracle
      (publicQueryCounts (ι := PEmpty) (StmtIn := UInt8) (U := UInt8)) inputLanguage
      Set.univ 1 (3201 / 32768) := by
  obtain ⟨st, _⟩ := OracleComp.support_nonempty world.init
  let : Nonempty world.State := ⟨st⟩
  have h := Verifier.duplexSpongeFiatShamir_soundness_of_rbrSoundness_uniform (StmtIn := UInt8)
    schedule sc aligned bias 1 verifier world (fun _ => False) inputLanguage Set.univ 1 1
    (1 / 65536) (rbrSoundness world.impl) (fun _ => le_rfl) card_challengeNodesOn
  rwa [error_eq] at h

/-! ## Knowledge soundness

The knowledge state function extracts the square root from the message. It is round-by-round
knowledge sound with error `1/65536` at the challenge, hence the salted verifier is
state-restoration knowledge sound with error `(Q + 1)/65536` for its completed-view extractor.
With one sponge query, the DSFS extractor built from that extractor has error `3201/32768`. -/

private noncomputable instance : DecidableEq (ChallengeNode plainRoles schedule.toProtocol) :=
  Classical.decEq _

/-- The DSFS output decoder: the accepted unit statement has the unit witness. -/
private abbrev decoder (_ : UInt8) : Extractor.OutputDecoder (roles := plainRoles)
    (protocol := ProtocolSpec.narg (DuplexSponge.Proof UInt8 1 schedule.toProtocol))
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
      (Verifier.duplexSpongeFiatShamir verifier (StaticCodec.toCodec schedule sc) 1)
      (idealWorldWith (StmtIn := UInt8) (U := UInt8) world).toStatefulOracle
      (publicQueryCounts (ι := PEmpty) (StmtIn := UInt8) (U := UInt8)) input
      output 1 decoder
      (d2sExtractor (StaticCodec.toCodec schedule sc) (srExtractor world).toNARG)
      (3201 / 32768) := by
  have h := Verifier.duplexSpongeFiatShamir_knowledgeSoundnessWith_of_sr (StmtIn := UInt8)
    schedule sc aligned (fun ⟨.inr ⟨_, .inl _⟩, _⟩ => Nat.two_pos) bias 1 verifier world
    (fun _ => False) input output decoder (srExtractor world) 1 _
    (salted_srKnowledgeSoundness world 1)
  rwa [error_eq] at h

/-! ## Non-trivial ambient oracle counting -/

section AmbientCounting

private abbrev AmbientOracle := Unit →ₒ UInt8

/-- Count every query to `AmbientOracle`. -/
private abbrev ambientCountsAll : Unit → Prop := fun _ => True

/-- Accept iff the challenge is zero, after querying `AmbientOracle`. -/
private def ambientVerifier :
    Interactive.Verifier AmbientOracle schedule.toProtocol UInt8 Unit where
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
    (Verifier.duplexSpongeFiatShamir ambientVerifier (StaticCodec.toCodec schedule sc) 1).soundness
      (idealWorldWith (StmtIn := UInt8) (U := UInt8) world).toStatefulOracle
      (publicQueryCountsWith (ι := Unit) (StmtIn := UInt8) (U := UInt8) ambientCountsAll)
      (∅ : Set UInt8) Set.univ 1 (3201 / 32768) := by
  have h := Verifier.duplexSpongeFiatShamir_soundness (StmtIn := UInt8) schedule sc aligned bias 1
    ambientVerifier world ambientCountsAll (∅ : Set UInt8) Set.univ 1 _
    (ambient_srSoundness world 1)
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
      (Verifier.duplexSpongeFiatShamir ambientVerifier (StaticCodec.toCodec schedule sc) 1)
      (idealWorldWith (StmtIn := UInt8) (U := UInt8) world).toStatefulOracle
      (publicQueryCountsWith (ι := Unit) (StmtIn := UInt8) (U := UInt8) ambientCountsAll)
      (∅ : Set (UInt8 × Unit)) output 1 decoder
      (d2sExtractor (StaticCodec.toCodec schedule sc) (ambientSrExtractor world).toNARG)
      (3201 / 32768) := by
  have h := Verifier.duplexSpongeFiatShamir_knowledgeSoundnessWith_of_sr (StmtIn := UInt8)
    schedule sc aligned (fun ⟨.inr ⟨_, .inl _⟩, _⟩ => Nat.two_pos) bias 1 ambientVerifier world
    ambientCountsAll (∅ : Set (UInt8 × Unit)) output decoder (ambientSrExtractor world) 1 _
    (ambient_srKnowledgeSoundness world 1)
  rwa [error_eq] at h

end AmbientCounting

end Interactive.Tests.DuplexSpongeFiatShamirSoundness
