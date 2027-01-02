/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks, Aleksei Voskresenskii
-/

import ArkLib.Interactive.Choreo.FiatShamir
import ArkLib.Interactive.FiatShamir.DuplexSponge.SaltedVerifier
import ArkLib.Interactive.FiatShamir.DuplexSponge.Soundness
import ArkLib.Interactive.Security.StateRestoration.Salt
import ArkLib.ProofSystem.Sumcheck.Loop
import Mathlib.Algebra.Field.ZMod
import VCVio.OracleComp.FinRatPMF

/-! Tests for the salt of duplex-sponge Fiat–Shamir, `prependSaltVerifier V δ`.

* Keys: a challenge key of the salted protocol is the statement, the salt and the node without
  the salt. A different salt gives a different key at the same node. The cached random oracle
  replays the answer of a repeated key, and two different keys can still receive equal answers.
* Sum-check: two rounds of Sum-check of degree one over `ZMod 17` are round-by-round sound with
  error `1/17` per round. Both the one salt of `prependSaltVerifier` and a salt before every
  challenge (`Verifier.ignoreSalt`) give state-restoration error `(Q + 2)/17`.
* Duplex-sponge Fiat–Shamir: a public table of Sum-check inputs is fixed before the soundness
  experiment. The finite statement consists of the claimed sum and a table index encoded into
  `Vector (ZMod 17) 2`. The two degree-one polynomial messages use length-tagged coefficient
  arrays, and each challenge consumes one field element with zero decoder bias. With one salt
  element, rate one, capacity four, and query budget one, the explicit soundness bound is
  strictly below one.

Parts of this file were produced with Claude (Anthropic).
Parts of this file were produced with Codex (OpenAI) and Gemini (Google).
-/

namespace Interactive.Tests.DuplexSpongeSaltedVerifier

open Interactive.DuplexSponge OracleComp OracleSpec Interaction PFunctor FreeM
  Interaction.TwoParty.Lens
open scoped ENNReal

attribute [local instance] sampleableSaltedProtocol

/-! ## Keys

The protocol `base` has one Boolean challenge. The salted protocol sends a salt of one Boolean
first. -/

private abbrev base : ProtocolSpec := .challenge Bool .done

private abbrev salted : ProtocolSpec := saltedProtocol Bool 1 base

-- The salt is the first prover message.
example : salted = .message (Vector Bool 1) fun _ => .challenge Bool .done := rfl

private instance (c : ChallengeNode plainRoles base) :
    SampleableType (challengeSpec plainRoles base c) := by
  obtain ⟨(_ | ⟨_, impossible⟩), _⟩ := c
  · exact (inferInstance : SampleableType Bool)
  · nomatch impossible

/-- Equality of challenge nodes of `salted`, which key the random oracle. -/
private instance : DecidableEq (ChallengeNode plainRoles salted) := by
  letI : DecidableEq (Node salted) := inferInstanceAs
    (DecidableEq (PUnit ⊕ ((s : Vector Bool 1) × (PUnit ⊕ ((_ : Unit) × PEmpty)))))
  infer_instance

/-- The challenge node of `base`. -/
private abbrev baseNode : ChallengeNode plainRoles base := ⟨.inl ⟨⟩, rfl⟩

-- The node records its salt, and dropping the salt gives the node of `base`.
example (s : Vector Bool 1) : (saltedNode s baseNode).firstMessage = s := rfl
example (s : Vector Bool 1) : (saltedNode s baseNode).dropMessage = baseNode := rfl

-- The salt and the node of `base` determine the node.
example (c : ChallengeNode plainRoles salted) (hn : c.dropMessage = baseNode) :
    c = saltedNode c.firstMessage baseNode :=
  ChallengeNode.ext_firstMessage_dropMessage rfl hn

-- At a fixed statement, a different salt gives a different key.
example : (((), saltedNode #v[false] baseNode) : Unit × ChallengeNode plainRoles salted) ≠
    ((), saltedNode #v[true] baseNode) := by
  decide

/-- Query the keyed random oracle at the keys of the salts `s₁` and `s₂`, and test whether the
answers agree. -/
private def answersAgree (s₁ s₂ : Vector Bool 1) :
    OracleComp (keyedChallengeSpec Unit salted) Bool := do
  let a : Bool ← query (spec := keyedChallengeSpec Unit salted) ((), saltedNode s₁ baseNode)
  let b : Bool ← query (spec := keyedChallengeSpec Unit salted) ((), saltedNode s₂ baseNode)
  return a == b

/-- The probability that the cached random oracle, from an empty cache, gives equal answers. -/
private def agreeProb (s₁ s₂ : Vector Bool 1) : ℚ :=
  (simulateQ FinRatPMF.finRatImpl
    (Prod.fst <$> (simulateQ (keyedChallengeSpec Unit salted).randomOracle
      (answersAgree s₁ s₂)).run ∅)).prob true

-- A repeated key replays the cached answer. Two keys that differ only in the salt receive
-- independent answers, which agree with probability `1/2`.
run_cmd do
  unless agreeProb #v[false] #v[false] == 1 do
    throwError "a repeated key should replay the cached answer"
  unless agreeProb #v[false] #v[true] == 1 / 2 do
    throwError "two keys with different salts should agree with probability 1/2"

/-! ## Sum-check

Two rounds of Sum-check of degree one over `ZMod 17`, with the sum over `{0,1}²`. -/

section Sumcheck

open Sumcheck Choreo

local instance : Fact (Nat.Prime 17) := ⟨by decide⟩

local instance : SampleableType (ZMod 17) := SampleableType.ofEquiv (ZMod.finEquiv 17).toEquiv

private abbrev sumcheckTwo : OracleProtocolSpec := sumcheckProtocolSpec (ZMod 17) 1 2

private abbrev Sc := oracleSummand (ZMod 17) 1

/-- The plain verifier of two rounds of Sum-check. -/
private noncomputable abbrev plainVerifier := (oracleVerifier (Sc.sumcheck ![0, 1] 2)).toPlain

private instance : DecidableEq ((ZMod 17 × Sc.Stmt 2) × (Sc.Oracle 2).Data) :=
  inferInstanceAs (DecidableEq ((ZMod 17 × Unit) × Input (ZMod 17) 1 2))

/-- The plain verifier is round-by-round sound in every world. Round-by-round knowledge soundness
of the oracle verifier passes to the plain verifier (`toPlain_rbrKnowledgeSoundness`) and then
gives round-by-round soundness. -/
private theorem plain_rbrSoundness
    (world : StatefulOracle unifSpec ([]ₒ : OracleSpec PEmpty.{1}))
    [Nonempty world.State] :
    plainVerifier.rbrSoundness world (Sc.language ![0, 1] 2) (Sc.language ![0, 1] 0)
      (fun c => sumcheckRbrError (ZMod 17) 1 2 c.erase) := by
  have hk := toPlain_rbrKnowledgeSoundness
      (oracleVerifier (Sc.sumcheck ![0, 1] 2)) world
      (Sc.sumcheck_rbrKnowledgeSoundness ![0, 1] 2)
  exact rbrSoundnessUsing_of_rbrKnowledgeSoundnessUsing_unit hk

/-- Every path of the plain protocol meets at most two challenges. -/
private theorem card_le (path : Path sumcheckTwo.toPlain) :
    (challengeNodesOn plainRoles sumcheckTwo.toPlain path).card ≤ 2 := by
  rw [OracleProtocolSpec.card_challengeNodesOn_pathOfPlain]
  refine (card_challengeNodesOn_repeatDownProtocolSpec_le 2 OracleProtocolSpec.done
      (fun _ => 1) 0 (fun _ path => ?_) (fun _ => le_rfl) _).trans_eq rfl
  rcases path with ⟨_, _, ⟨⟩⟩
  rw [card_challengeNodesOn_sender (h := rfl), card_challengeNodesOn_receiver (h := rfl),
    challengeNodesOn_pure, Finset.card_empty]

/-- Each round has error at most `1/17`. -/
private theorem error_le (c : ChallengeNode plainRoles sumcheckTwo.toPlain) :
    sumcheckRbrError (ZMod 17) 1 2 c.erase ≤ 1 / 17 :=
  (sumcheckRbrError_le (ZMod 17) 1 2 _).trans_eq (by simp [ZMod.card])

/-- One salt before the first move: state-restoration error `(Q + 2)/17`. -/
theorem srSoundness_prependSalt (U : Type) (δ : ℕ)
    [DecidableEq (ChallengeNode plainRoles (saltedProtocol U δ sumcheckTwo.toPlain))]
    (world : StatefulOracle unifSpec ([]ₒ : OracleSpec PEmpty.{1})) [Nonempty world.State]
    (Q : ℕ) :
    (prependSaltVerifier (U := U) plainVerifier δ).srSoundness world (fun _ => True)
      (Sc.language ![0, 1] 2) (Sc.language ![0, 1] 0) Q ((Q + 2 : ℕ) * (1 / 17)) :=
  srSoundness_prependSaltVerifier_uniform (plain_rbrSoundness world) (fun _ => trivial) error_le
    card_le

/-- A salt before every challenge: state-restoration error `(Q + 2)/17`. -/
theorem srSoundness_ignoreSalt (S : ChallengeNode plainRoles sumcheckTwo.toPlain → Type)
    [DecidableEq (ChallengeNode plainRoles (sumcheckTwo.toPlain.salt S))]
    [∀ c, SampleableType (challengeSpec plainRoles (sumcheckTwo.toPlain.salt S) c)]
    (world : StatefulOracle unifSpec ([]ₒ : OracleSpec PEmpty.{1})) [Nonempty world.State]
    (Q : ℕ) :
    (plainVerifier.ignoreSalt S).srSoundness world (fun _ => True)
      (Sc.language ![0, 1] 2) (Sc.language ![0, 1] 0) Q ((Q + 2 : ℕ) * (1 / 17)) :=
  Verifier.srSoundness_ignoreSalt_uniform (plain_rbrSoundness world) (fun _ => trivial) error_le
    card_le

/-! ## Duplex-sponge Fiat–Shamir for Sum-check -/

section DuplexSpongeSumcheck

private abbrev F := ZMod 17

local instance : VCVCompatible F where

local instance : SpongeUnit F where
  zero := 0

local instance : SpongeSize F where
  N := 5
  R := 1

/-! ### Finite statements

Fix a public table of seventeen arbitrary degree-one bivariate Sum-check inputs. The adversary
can choose both a claimed sum and a field index into this table. Every original input occurs in
some such table, including the constant table containing that input in every entry. -/

/-- Public input data shared by the prover and verifier. -/
abbrev SumcheckTable := Vector (Input F 1 2) 17

/-- The hash input consists of the claimed sum and the public input index. -/
abbrev SumcheckStatement := Vector F 2

/-- Encode the claimed sum and the input index into two field elements. -/
def encodeSumcheckStmt (s : F × F) : SumcheckStatement :=
  #v[s.1, s.2]

/-- Read the claimed sum and input index from a finite statement. -/
def sumcheckStmtParts (v : SumcheckStatement) : F × F :=
  (v[0], v[1])

/-- The finite statement representation has an executable inverse. -/
def sumcheckStmtEquiv : (F × F) ≃ SumcheckStatement where
  toFun := encodeSumcheckStmt
  invFun := sumcheckStmtParts
  left_inv _ := rfl
  right_inv v := by
    ext i hi
    match i with
    | 0 => rfl
    | 1 => rfl
    | i + 2 => omega

/-- Distinct pairs of claimed sums and input indices have distinct hash inputs. -/
theorem encodeSumcheckStmt_injective : Function.Injective encodeSumcheckStmt :=
  sumcheckStmtEquiv.injective

/-- Look up the public polynomial and reconstruct the statement of `plainVerifier`. -/
def decodeSumcheckStmt (table : SumcheckTable) (v : SumcheckStatement) :
    (F × Sc.Stmt 2) × (Sc.Oracle 2).Data :=
  let s := sumcheckStmtParts v
  ((s.1, ()), table[s.2.val]'(ZMod.val_lt s.2))

/-- Decoding retrieves exactly the selected input and the original claimed sum. -/
theorem decodeSumcheckStmt_encode (table : SumcheckTable) (t idx : F) :
    decodeSumcheckStmt table (encodeSumcheckStmt (t, idx)) =
      ((t, ()), table[idx.val]'(ZMod.val_lt idx)) :=
  rfl

/-- The original Sum-check language pulled back to the finite statement space. -/
def sumcheckVecLanguage (table : SumcheckTable) : Set SumcheckStatement :=
  decodeSumcheckStmt table ⁻¹' Sc.language ![0, 1] 2

/-- The finite representation preserves the Sum-check relation at every table entry. -/
theorem mem_sumcheckVecLanguage_iff (table : SumcheckTable) (t idx : F) :
    encodeSumcheckStmt (t, idx) ∈ sumcheckVecLanguage table ↔
      ((t, ()), table[idx.val]'(ZMod.val_lt idx)) ∈ Sc.language ![0, 1] 2 :=
  Iff.rfl

/-- Every original polynomial input is represented by the corresponding constant public table. -/
theorem mem_sumcheckVecLanguage_replicate (t : F) (p : Input F 1 2) :
    encodeSumcheckStmt (t, 0) ∈ sumcheckVecLanguage (Vector.replicate 17 p) ↔
      ((t, ()), p) ∈ Sc.language ![0, 1] 2 := by
  rw [mem_sumcheckVecLanguage_iff]
  simp

/-- Precompose the input of a verifier with an executable statement decoder. -/
private def onStatements {ι A B C : Type} {ambient : OracleSpec ι}
    {protocol : ProtocolSpec} (V : Interactive.Verifier ambient protocol A C) (f : B → A) :
    Interactive.Verifier ambient protocol B C where
  verify x tr := V.verify (f x) tr

section StatementPullback

-- Reindex a soundness witness and its pointwise obligations along the statement decoder.
local syntax "pullStatement " ident " along " ident : tactic

local macro_rules
  | `(tactic| pullStatement $h:ident along $f:ident) =>
    `(tactic|
      first
      | exact @$h
      | (intro x
         exact @$h ($f x))
      | (intro a
         have ha := @$h a
         pullStatement ha along $f)
      | (obtain ⟨a, b⟩ := $h
         refine ⟨?_, ?_⟩
         · pullStatement a along $f
         · pullStatement b along $f)
      | (obtain ⟨a, b, c⟩ := $h
         refine ⟨?_, ?_, ?_⟩
         · pullStatement a along $f
         · pullStatement b along $f
         · pullStatement c along $f)
      | (obtain ⟨a, b, c, d⟩ := $h
         refine ⟨?_, ?_, ?_, ?_⟩
         · pullStatement a along $f
         · pullStatement b along $f
         · pullStatement c along $f
         · pullStatement d along $f)
      | (obtain ⟨a, b, c, d, e⟩ := $h
         refine ⟨?_, ?_, ?_, ?_, ?_⟩
         · pullStatement a along $f
         · pullStatement b along $f
         · pullStatement c along $f
         · pullStatement d along $f
         · pullStatement e along $f)
      | (obtain ⟨a⟩ := $h
         refine ⟨?_⟩
         pullStatement a along $f))

/-- Precomposing the statement preserves round-by-round soundness for the pulled-back language. -/
private theorem onStatements_rbrSoundness {ι A B C : Type} {ambient : OracleSpec ι}
    {protocol : ProtocolSpec}
    [∀ c, SampleableType (challengeSpec plainRoles protocol c)]
    {V : Interactive.Verifier ambient protocol A C}
    {world : StatefulOracle unifSpec ambient} [Nonempty world.State]
    {L : Set A} {L' : Set C}
    {ε : ChallengeNode plainRoles protocol → ℝ≥0∞} (f : B → A)
    (h : V.rbrSoundness world L L' ε) :
    (onStatements V f).rbrSoundness world (f ⁻¹' L) L' ε := by
  unfold Verifier.rbrSoundness Verifier.rbrSoundnessUsing at h ⊢
  pullStatement h along f

end StatementPullback

/-- The finite verifier runs precisely the original Sum-check verifier after table lookup. -/
theorem sumcheckTableVerifier_verify (table : SumcheckTable) (v : SumcheckStatement)
    (tr : Transcript sumcheckTwo.toPlain) :
    (onStatements plainVerifier (decodeSumcheckStmt table)).verify v tr =
      plainVerifier.verify (decodeSumcheckStmt table v) tr :=
  rfl

/-- The original error function, with erasure elaborated at the plain protocol. -/
private noncomputable abbrev plainError
    (c : ChallengeNode plainRoles sumcheckTwo.toPlain) : ℝ≥0∞ :=
  sumcheckRbrError F 1 2 c.erase

private theorem table_rbrSoundness (table : SumcheckTable)
    (world : StatefulOracle unifSpec ([]ₒ : OracleSpec PEmpty.{1})) [Nonempty world.State] :
    (onStatements plainVerifier (decodeSumcheckStmt table)).rbrSoundness world
      (sumcheckVecLanguage table) (Sc.language ![0, 1] 0) plainError :=
  onStatements_rbrSoundness (protocol := sumcheckTwo.toPlain) (V := plainVerifier)
    (world := world) (L := Sc.language ![0, 1] 2) (L' := Sc.language ![0, 1] 0)
    (ε := plainError) (decodeSumcheckStmt table) (plain_rbrSoundness world)

/-! ### Polynomial messages

A degree-one polynomial has at most two coefficients in its normalized dense representation.
The first encoded element records the array length. The remaining elements store its coefficients,
with zero padding. The parser checks the representation invariant, the degree bound and the
canonical encoding. -/

private abbrev RoundMessage := Sumcheck.Impl.Representation.Message F 1

private def packCoefficients (a : Array F) : Vector F 3 :=
  match a.toList with
  | [] => #v[0, 0, 0]
  | [x] => #v[1, x, 0]
  | x :: y :: _ => #v[2, x, y]

private def unpackCoefficients (v : Vector F 3) : Array F :=
  if v[0] = 0 then #[]
  else if v[0] = 1 then #[v[1]]
  else #[v[1], v[2]]

private theorem unpackCoefficients_pack (g : RoundMessage) :
    unpackCoefficients (packCoefficients g.val.val) = g.val.val := by
  rcases g with ⟨⟨⟨l⟩, _⟩, hd⟩
  rcases l with _ | ⟨x, _ | ⟨y, _ | ⟨z, t⟩⟩⟩
  · rfl
  · rfl
  · rfl
  · exfalso
    have h : 1 < t.length + 2 := by omega
    exact (not_le_of_gt (WithBot.coe_lt_coe.mpr h)) hd

/-- Reconstruct a bounded polynomial and accept only its canonical coefficient array. -/
private def readCoefficients (a : Array F) : Option RoundMessage :=
  let g := Sumcheck.Impl.Representation.Message.ofFn (R := F) (deg := 1)
    (fun i => a[i.val]?.getD 0)
  if g.val.val = a then some g else none

private theorem readCoefficients_val (g : RoundMessage) :
    readCoefficients g.val.val = some g := by
  have hcoeff :
      (fun i : Fin 2 => g.val.val[i.val]?.getD 0) =
        (fun i : Fin 2 => g.val.coeff i.val) := by
    rcases g with ⟨⟨⟨l⟩, _⟩, _⟩
    funext i
    fin_cases i <;> rcases l with _ | ⟨x, _ | ⟨y, t⟩⟩ <;> rfl
  have h :
      Sumcheck.Impl.Representation.Message.ofFn (R := F) (deg := 1)
        (fun i => g.val.val[i.val]?.getD 0) = g := by
    rw [hcoeff]
    apply Subtype.ext
    solve_by_elim only [Sumcheck.Impl.Representation.Message.val_ofFn_coeff, g.property]
  unfold readCoefficients
  rw [h]
  simp

/-- Encode a degree-one Sum-check message in three field elements. -/
private def encodeMessage (g : RoundMessage) : Vector F 3 :=
  packCoefficients g.val.val

/-- Reject malformed coefficient arrays and noncanonical padding. -/
private def parseMessage (v : Vector F 3) : Option RoundMessage :=
  match readCoefficients (unpackCoefficients v) with
  | none => none
  | some g => if encodeMessage g = v then some g else none

-- Executable parser check: canonical encoding is accepted, noncanonical padding is rejected.
run_cmd do
  unless (parseMessage #v[1, 1, 0]).isSome do
    throwError "canonical degree-one polynomial encoding should parse"
  unless (parseMessage #v[0, 1, 0]).isNone do
    throwError "noncanonical zero-length padding should be rejected"

private theorem parseMessage_encodeMessage (g : RoundMessage) :
    parseMessage (encodeMessage g) = some g := by
  have h : readCoefficients (unpackCoefficients (encodeMessage g)) = some g := by
    unfold encodeMessage
    rw [unpackCoefficients_pack, readCoefficients_val]
  unfold parseMessage
  rw [h]
  simp

private theorem encodeMessage_of_parseMessage {v : Vector F 3} {g : RoundMessage}
    (h : parseMessage v = some g) : encodeMessage g = v := by
  unfold parseMessage at h
  split at h
  · contradiction
  · split at h
    · cases h
      assumption
    · contradiction

/-! ### Static schedule and single-element challenges -/

/-- The fixed message and challenge schedule of the two Sum-check rounds. -/
private abbrev sumcheckSchedule : StaticProtocol :=
  .message RoundMessage
    (.challenge F (.message RoundMessage (.challenge F .done)))

/-- The static schedule interprets to the original plain Sum-check protocol. -/
theorem sumcheckSchedule_toProtocol :
    sumcheckSchedule.toProtocol = sumcheckTwo.toPlain :=
  rfl

/-- Recover the family of challenge samplers at a verifier's original protocol index. -/
private abbrev verifierSamplers {ι A C : Type} {ambient : OracleSpec ι}
    {protocol : ProtocolSpec} (_V : Interactive.Verifier ambient protocol A C)
    [s : ∀ c, SampleableType (challengeSpec plainRoles protocol c)] :
    ∀ c, SampleableType (challengeSpec plainRoles protocol c) :=
  s

/-- Use the plain verifier's samplers at the definitionally equal static schedule. -/
private noncomputable instance scheduleSampleable
    (c : ChallengeNode plainRoles sumcheckSchedule.toProtocol) :
    SampleableType (challengeSpec plainRoles sumcheckSchedule.toProtocol c) := by
  let samplers := verifierSamplers plainVerifier
  exact samplers c

/-- The table verifier with the protocol index fixed to the static schedule. -/
private noncomputable abbrev scheduledVerifier (table : SumcheckTable) :=
  onStatements (protocol := sumcheckSchedule.toProtocol) plainVerifier
    (decodeSumcheckStmt table)

/-- The scheduled verifier agrees definitionally with the original plain verifier. -/
theorem scheduledVerifier_verify (table : SumcheckTable) (v : SumcheckStatement)
    (tr : Transcript sumcheckSchedule.toProtocol) :
    (scheduledVerifier table).verify v tr =
      plainVerifier.verify (decodeSumcheckStmt table v) tr :=
  rfl

/-- Reindex the original round errors along the definitional protocol equality. -/
private noncomputable abbrev scheduledError
    (c : ChallengeNode plainRoles sumcheckSchedule.toProtocol) : ℝ≥0∞ :=
  plainError c

private theorem scheduled_rbrSoundness (table : SumcheckTable)
    (world : StatefulOracle unifSpec ([]ₒ : OracleSpec PEmpty.{1})) [Nonempty world.State] :
    (scheduledVerifier table).rbrSoundness world
      (sumcheckVecLanguage table) (Sc.language ![0, 1] 0) scheduledError :=
  table_rbrSoundness table world

private theorem scheduled_error_le
    (c : ChallengeNode plainRoles sumcheckSchedule.toProtocol) :
    scheduledError c ≤ 1 / 17 :=
  error_le c

private theorem scheduled_card_le (path : Path sumcheckSchedule.toProtocol) :
    (challengeNodesOn plainRoles sumcheckSchedule.toProtocol path).card ≤ 2 :=
  card_le path

private def decodeChallenge (v : Vector F 1) : F := v[0]

/-- Squeezing one field element gives a bijective challenge decoder. -/
private def challengeEquiv : Vector F 1 ≃ F where
  toFun := decodeChallenge
  invFun r := #v[r]
  left_inv v := by
    ext i hi
    match i with
    | 0 => rfl
    | i + 1 => omega
  right_inv _ := rfl

private theorem decodeChallenge_surjective : Function.Surjective decodeChallenge :=
  challengeEquiv.surjective

/-- Each round absorbs three elements and squeezes one element. The compiler separately
absorbs the initial public salt. -/
def sumcheckCodec : StaticCodec F sumcheckSchedule :=
  .message 3 encodeMessage parseMessage parseMessage_encodeMessage
    encodeMessage_of_parseMessage
    (.challenge 1 decodeChallenge decodeChallenge_surjective
      (.message 3 encodeMessage parseMessage parseMessage_encodeMessage
        encodeMessage_of_parseMessage
        (.challenge 1 decodeChallenge decodeChallenge_surjective .done)))

/-- Each challenge follows a positive-length message. -/
theorem sumcheckCodec_aligned : sumcheckCodec.ChallengesAligned := by
  repeat' constructor

/-- The initial salt is a single field element followed by the two Sum-check rounds. -/
example :
    saltedProtocol F 1 sumcheckSchedule.toProtocol =
      ProtocolSpec.message (Vector F 1) fun _ => sumcheckTwo.toPlain :=
  rfl

/-- One hash, one salt block, six message blocks and two challenge blocks. -/
theorem sumcheckCodec_verifierQueryCount :
    sumcheckCodec.verifierQueryCount 1 = 10 :=
  rfl

/-! ### Decoder bias

The unique preimage of `r` is `#v[r]`. Consequently the pushforward of the uniform distribution
on single-element words is the uniform distribution on the challenge field. -/

open OracleComp SampleableType in
private theorem decodeChallenge_bias_zero :
    discreteTVDist
      ($ᵗ F : OracleComp unifSpec F)
      (decodeChallenge <$> ($ᵗ (Vector F 1) : OracleComp unifSpec (Vector F 1))) ≤ 0 := by
  classical
  have hcard : Fintype.card (Vector F 1) = Fintype.card F :=
    Fintype.card_congr challengeEquiv
  have hevent (P : F → Prop) :
      Pr{let x ← ($ᵗ F : OracleComp unifSpec F)}[P x] =
        Pr{let x ← (decodeChallenge <$>
          ($ᵗ (Vector F 1) : OracleComp unifSpec (Vector F 1)))}[P x] := by
    have he : {v : Vector F 1 // P (decodeChallenge v)} ≃ {r : F // P r} :=
      challengeEquiv.subtypeEquiv fun _ => Iff.rfl
    have hsub := Fintype.card_congr he
    have hfilter :
        (Finset.univ.filter fun v : Vector F 1 => P (decodeChallenge v)).card =
          (Finset.univ.filter P).card := by
      simpa only [Fintype.card_subtype] using hsub
    rw [prEvent_map, prEvent_uniformSample, prEvent_uniformSample]
    simp only [*]
  apply le_of_eq
  rw [discreteTVDist.eq_half_sum_abs, Finset.sum_eq_zero, zero_div]
  intro x _
  rw [hevent (· = x), sub_self, abs_zero]

/-- Both challenge positions have zero decoder bias. -/
private noncomputable def sumcheckBias :
    Codec.PositionBias sumcheckSchedule (StaticCodec.toCodec sumcheckSchedule sumcheckCodec) := by
  refine ⟨fun _ => 0, ?_⟩
  rintro ⟨(_ | ⟨_, _ | ⟨⟨⟩, _ | ⟨_, _ | ⟨⟨⟩, impossible⟩⟩⟩⟩), h⟩
  · nomatch h
  · exact decodeChallenge_bias_zero
  · nomatch h
  · exact decodeChallenge_bias_zero
  · nomatch impossible

private theorem sumcheckBias_max : sumcheckBias.max = 0 := by
  simp [Codec.PositionBias.max, sumcheckBias]

private theorem sumcheckBias_total : sumcheckBias.total = 0 := by
  simp [Codec.PositionBias.total, sumcheckBias]

/-! ### Concrete soundness

The public query budget is one. The salted source error is `3/17`, the verifier makes at most
ten sponge queries, and the capacity collision term is `121/17⁴`. Both bias terms vanish. -/

/-- The explicit source, collision and decoder-bias contributions for this example. -/
noncomputable def sumcheckDuplexError : ℝ≥0∞ :=
  ((1 + 2 : ℕ) : ℝ≥0∞) * (1 / 17) +
    ((1 + 10 : ℕ) : ℝ≥0∞) ^ 2 / (17 : ℝ≥0∞) ^ 4 +
    (1 : ℝ≥0∞) * 0 + 0

/-- The concrete duplex-sponge soundness error is strictly below one. -/
theorem sumcheckDuplexError_lt_one : sumcheckDuplexError < 1 := by
  unfold sumcheckDuplexError
  rw [mul_zero, add_zero, add_zero]
  rw [← ENNReal.toReal_lt_toReal (by finiteness) (by finiteness),
    ENNReal.toReal_add (by finiteness) (by finiteness)]
  norm_num [ENNReal.toReal_mul, ENNReal.toReal_div, ENNReal.toReal_pow]

/-- Duplex-sponge Fiat–Shamir soundness for the original two-round Sum-check verifier
on the finite public table. The uniform round-by-round theorem first applies the salted
state-restoration reduction and then the duplex-sponge soundness theorem. -/
theorem sumcheckDuplexSponge_soundness (table : SumcheckTable)
    (world : StatefulOracle unifSpec ([]ₒ : OracleSpec PEmpty.{1})) [Nonempty world.State] :
    (Verifier.duplexSpongeFiatShamir
      (scheduledVerifier table)
      (StaticCodec.toCodec sumcheckSchedule sumcheckCodec) 1).soundness
      (idealWorldWith (StmtIn := SumcheckStatement) (U := F) world).toStatefulOracle
      (publicQueryCountsWith (ι := PEmpty.{1}) (StmtIn := SumcheckStatement)
        (U := F) (fun _ => True))
      (sumcheckVecLanguage table) (Sc.language ![0, 1] 0) 1 sumcheckDuplexError := by
  have h := Verifier.duplexSpongeFiatShamir_soundness_of_rbrSoundness_uniform
    sumcheckSchedule sumcheckCodec sumcheckCodec_aligned sumcheckBias 1
    (scheduledVerifier table) world (fun _ => True)
    (sumcheckVecLanguage table) (Sc.language ![0, 1] 0) 1 2 (1 / 17)
    (ε := scheduledError)
    (scheduled_rbrSoundness table world) scheduled_error_le scheduled_card_le
  have hcard : Fintype.card F = 17 := ZMod.card 17
  have hcap : SpongeSize.C F = 4 := rfl
  rw [sumcheckCodec_verifierQueryCount, hcard, hcap, sumcheckBias_max,
    sumcheckBias_total] at h
  simpa [sumcheckDuplexError] using h

/-- The compiled verifier has a nontrivial soundness bound with one adversary query,
one salt element and four capacity elements. The final claim is interpreted in the original
zero-variable Sum-check language. -/
theorem sumcheckDuplexSponge_soundness_lt_one (table : SumcheckTable)
    (world : StatefulOracle unifSpec ([]ₒ : OracleSpec PEmpty.{1})) [Nonempty world.State] :
    (Verifier.duplexSpongeFiatShamir
      (scheduledVerifier table)
      (StaticCodec.toCodec sumcheckSchedule sumcheckCodec) 1).soundness
      (idealWorldWith (StmtIn := SumcheckStatement) (U := F) world).toStatefulOracle
      (publicQueryCountsWith (ι := PEmpty.{1}) (StmtIn := SumcheckStatement)
        (U := F) (fun _ => True))
      (sumcheckVecLanguage table) (Sc.language ![0, 1] 0) 1
      (((1 + 2 : ℕ) : ℝ≥0∞) * (1 / 17) +
        ((1 + 10 : ℕ) : ℝ≥0∞) ^ 2 / (17 : ℝ≥0∞) ^ 4 +
        (1 : ℝ≥0∞) * 0 + 0) ∧
    (((1 + 2 : ℕ) : ℝ≥0∞) * (1 / 17) +
      ((1 + 10 : ℕ) : ℝ≥0∞) ^ 2 / (17 : ℝ≥0∞) ^ 4 +
      (1 : ℝ≥0∞) * 0 + 0) < 1 :=
  ⟨sumcheckDuplexSponge_soundness table world, sumcheckDuplexError_lt_one⟩

end DuplexSpongeSumcheck

end Sumcheck

end Interactive.Tests.DuplexSpongeSaltedVerifier
