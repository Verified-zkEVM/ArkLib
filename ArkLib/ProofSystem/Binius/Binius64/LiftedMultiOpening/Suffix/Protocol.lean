/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen
-/
module

public import ArkLib.Interactive.Choreo.Draw
public import ArkLib.Interactive.Oracle.Reduction
public import ArkLib.ProofSystem.Binius.Binius64.Opening.Spec
public import ArkLib.ProofSystem.Binius.Binius64.LiftedMultiOpening.Suffix.Schedule
public import VCVio.OracleComp.Constructions.SampleableType.Basic
public import ArkLib.ProofSystem.Binius.Binius64.Encoding.InterleavedWitness

/-!
# Schedule-driven suffix oracle protocol for lifted multi-opening

A round sends two sumcheck coefficients, sends a folded oracle if the schedule calls for one,
and then samples the field challenge. The terminal oracle is fixed before the remaining field
challenges and all query indices. The verifier reads it in full at the end; reads of earlier
oracles are restricted to the queried fibers. The terminal word is not a second prover message.
The verifier samples the query indices as one tuple of independent uniform draws, with no
prover move between draws.

## Relation to `ArkLib.ProofSystem.Binius.BinaryBasefold.Protocol`

The interactive sibling is `ArkLib.ProofSystem.Binius.BinaryBasefold.Protocol`, which states
the computable evaluation IOP of [DP24] Construction 4.12 using the `protocol` notation on
`ArkLib.Interactive`. This module instead follows the Binius64 schedule directly using a
move list (`LiftedMultiOpening.Suffix.Schedule`), keeping the interleaved lane fold, compressed
quadratic sumcheck messages (`CompressedSumcheck.RoundMessage`), full-word terminal repetition
check, and single-tuple query challenge. `Domain.TypedFold` connects the underlying fold steps to
`BinaryBasefold.fold` and `BinaryBasefold.iteratedFold`.

## Main definitions

* `sampleableChallenge`
* `uniformDraw`
* `inputOracle`
* `MessageQuery`
* `messageQuery`

## Main statements

* `sampleableChallenge_eq_uniform`
* `uniformDraw_eq_challengeQueryImpl`
* `oracleProof_verifier`

## References

* [Diamond, B. E., and Posen, J., *Polylogarithmic Proofs for Multilinears over
  Binary Towers*][DP24]
* [Binius64 opening verifier][binius64-opening]
* [Binius64 FRI commitment schedule][binius64-schedule]

[binius64-opening]: https://github.com/binius-zk/binius64/blob/487127b4af96f5d0c0bf2c960fcd0c706ef13b11/crates/iop/src/basefold/opening.rs
[binius64-schedule]: https://github.com/binius-zk/binius64/blob/487127b4af96f5d0c0bf2c960fcd0c706ef13b11/crates/iop/src/fri/fold.rs

Parts of this file were produced with Antigravity, Claude, and Codex.
-/

@[expose] public section

section

namespace Binius.Binius64.LiftedMultiOpening.Suffix

open Binius.Binius64.Opening

open Interactive Interaction OracleComp OracleSpec

/-- The uniform sampler at a challenge node uses either the field or the bounded query index. -/
@[instance_reducible]
def sampleableChallenge {F : Type} [SampleableType F] : (moves : List Move) →
    (node : ChallengeNode oracleRoles (protocolSpecOf F moves)) →
    SampleableType (challengeSpec oracleRoles (protocolSpecOf F moves) node)
  | [], ⟨node, _⟩ => node.elim
  | .polynomial :: _, ⟨.inl _, h⟩ => nomatch h
  | .word _ :: _, ⟨.inl _, h⟩ => nomatch h
  | .fieldChallenge :: _, ⟨.inl _, _⟩ => inferInstanceAs (SampleableType F)
  | .queryChallenge n count :: _, ⟨.inl _, _⟩ =>
    inferInstanceAs (SampleableType (Fin count → Fin (2 ^ n)))
  | .polynomial :: moves, ⟨.inr ⟨_, node⟩, h⟩ => sampleableChallenge moves ⟨node, h⟩
  | .word _ :: moves, ⟨.inr ⟨_, node⟩, h⟩ => sampleableChallenge moves ⟨node, h⟩
  | .fieldChallenge :: moves, ⟨.inr ⟨_, node⟩, h⟩ => sampleableChallenge moves ⟨node, h⟩
  | .queryChallenge _ _ :: moves, ⟨.inr ⟨_, node⟩, h⟩ => sampleableChallenge moves ⟨node, h⟩

/-- Sample each verifier challenge independently and uniformly from its field or index space. -/
def uniformDraw (F : Type) [SampleableType F] (config : AdditiveFri.Config) :
    QueryImpl (challengeSpec oracleRoles (protocolSpec F config)) ProbComp :=
  @challengeQueryImpl _ oracleRoles (protocolSpec F config) (sampleableChallenge (schedule config))

/-- Uniform challenge sampler synthesis for `protocolSpecOf`. -/
instance instHasUniformChallengesProtocolSpecOf {F : Type} [SampleableType F] :
    (moves : List Move) → Choreo.HasUniformChallenges (protocolSpecOf F moves)
  | [] => Choreo.HasUniformChallenges.done
  | .polynomial :: moves =>
    have := instHasUniformChallengesProtocolSpecOf (F := F) moves
    Choreo.HasUniformChallenges.message _ _
  | .word _ :: moves =>
    have := instHasUniformChallengesProtocolSpecOf (F := F) moves
    Choreo.HasUniformChallenges.oracle _ _ _
  | .fieldChallenge :: moves =>
    have := instHasUniformChallengesProtocolSpecOf (F := F) moves
    Choreo.HasUniformChallenges.challenge _ _
  | .queryChallenge _ _ :: moves =>
    have := instHasUniformChallengesProtocolSpecOf (F := F) moves
    Choreo.HasUniformChallenges.challenge _ _

/-- Uniform challenge sampler synthesis for `protocolSpec`. -/
instance instHasUniformChallengesProtocolSpec {F : Type} [SampleableType F]
    (config : AdditiveFri.Config) :
    Choreo.HasUniformChallenges (protocolSpec F config) :=
  instHasUniformChallengesProtocolSpecOf (schedule config)

/-- `sampleableChallenge` agrees with the synthesized `HasUniformChallenges` sampler. -/
theorem sampleableChallenge_eq_uniform {F : Type} [SampleableType F]
    (moves : List Move) (node : ChallengeNode oracleRoles (protocolSpecOf F moves)) :
    sampleableChallenge moves node =
      (instHasUniformChallengesProtocolSpecOf (F := F) moves).uniform.oracleSampleable node := by
  induction moves with
  | nil => exact node.val.elim
  | cons m rest ih =>
    rcases node with ⟨val, h⟩
    cases m with
    | polynomial =>
      rcases val with _ | ⟨_, n⟩
      · exact nomatch h
      · exact ih ⟨n, h⟩
    | word _ =>
      rcases val with _ | ⟨_, n⟩
      · exact nomatch h
      · exact ih ⟨n, h⟩
    | fieldChallenge =>
      rcases val with _ | ⟨_, n⟩
      · rfl
      · exact ih ⟨n, h⟩
    | queryChallenge _ _ =>
      rcases val with _ | ⟨_, n⟩
      · rfl
      · exact ih ⟨n, h⟩

/-- `uniformDraw` agrees with `challengeQueryImpl` for the synthesized uniform instances. -/
theorem uniformDraw_eq_challengeQueryImpl (F : Type) [SampleableType F]
    (config : AdditiveFri.Config) :
    uniformDraw F config = challengeQueryImpl oracleRoles (protocolSpec F config) := by
  ext node
  exact congrArg (fun inst => @uniformSample _ inst)
    (sampleableChallenge_eq_uniform (schedule config) node)

/-- The input oracle is the interleaved Reed–Solomon word. -/
abbrev inputOracle (F : Type) (config : AdditiveFri.Config) : OracleBundle :=
  OracleBundle.ofInst (Word F config.logInputLength)

/-- Query index and decoder for one message oracle read in a view. -/
abbrev MessageQuery (F : Type) (moves : List Move)
    (view : ViewTranscript (protocolSpecOf F moves)) :=
  (query : (oracleMessageBundle (protocolSpecOf F moves) view.path).Query) ×
    ((oracleMessageBundle (protocolSpecOf F moves) view.path).spec query → F)

/-- Route a zero-based index in the sent oracle sequence and a symbol index to a query of the
corresponding oracle on the view's path. -/
def messageQuery {F : Type} : (moves : List Move) →
    (view : ViewTranscript (protocolSpecOf F moves)) → ℕ → ℕ → Option (MessageQuery F moves view)
  | [], _, _, _ => none
  | .polynomial :: moves, ⟨_, view⟩, round, index => messageQuery moves view round index
  | .fieldChallenge :: moves, ⟨_, view⟩, round, index => messageQuery moves view round index
  | .queryChallenge _ _ :: moves, ⟨_, view⟩, round, index => messageQuery moves view round index
  | .word n :: _, ⟨_, _⟩, 0, index =>
    if h : index < 2 ^ n then some ⟨.inl ⟨index, h⟩, id⟩ else none
  | .word _ :: moves, ⟨_, view⟩, round + 1, index =>
    (messageQuery moves view round index).map fun ⟨q, answer⟩ => ⟨.inr q, answer⟩

/-- Query a symbol in the zero-based sequence of folded oracle messages. The input
bundle is part of the query type but does not receive this query. -/
def readFoldedSymbol {F : Type} {moves : List Move} (input : OracleBundle)
    (view : ViewTranscript (protocolSpecOf F moves)) (round index : ℕ) :
    OptionT (OracleComp (pathBundle input (protocolSpecOf F moves) view.path).spec) F :=
  let bundle := pathBundle input (protocolSpecOf F moves) view.path
  match messageQuery moves view round index with
  | none => failure
  | some ⟨q, answer⟩ => OptionT.lift (answer <$> bundle.spec.query (.inr q))

/-- Read a symbol from the input oracle (round zero) or a prover oracle (later rounds). -/
def readSymbol {F : Type} (config : AdditiveFri.Config)
    (view : ViewTranscript (protocolSpec F config))
    (round index : ℕ) :
    OptionT (OracleComp (pathBundle (inputOracle F config) (protocolSpec F config) view.path).spec)
      F := do
  let bundle := pathBundle (inputOracle F config) (protocolSpec F config) view.path
  match round with
  | 0 =>
    if h : index < 2 ^ config.logInputLength then
      OptionT.lift (bundle.spec.query (.inl ⟨index, h⟩))
    else
      failure
  | r + 1 => readFoldedSymbol (inputOracle F config) view r index

variable {F : Type} [CommRing F]

/-- Check the full interactive view using only the prescribed oracle reads. The final word
is read in full from the last sent oracle, not from a new message. -/
def verifier [DecidableEq F] (config : AdditiveFri.Config) (twiddle : ℕ → ℕ → F) :
    OracleVerifier (protocolSpec F config) (Opening.Statement F config.challengeCount) Unit
      (inputOracle F config) OracleBundle.empty where
  verify stmt view := do
    let data := viewData (schedule config) view
    let evaluate (challenges : Array F) :=
      stmt.evaluateMultiplier fun i => challenges[i.val]?.getD 0
    let _ ← Opening.verifyQueriesM config twiddle stmt.target evaluate (readSymbol config view)
      data.rounds.toArray data.challenges.toArray data.queries.toArray
    return ()
  outputMap _ _ := OracleMap.toEmpty _

/-- The field challenges and most recent commitment carried by the opening prover. -/
structure ProverState (F : Type) where
  /-- Field challenges received by the opening proper. -/
  challenges : Array F
  /-- The previous word, how many challenges it binds, and its log length. -/
  previous : Option (Array F × ℕ × ℕ)

/-- Compute the prover's next folded word from the challenge prefix and previous word. -/
def nextWord (config : AdditiveFri.Config) (twiddle : ℕ → ℕ → F) (input : Array F)
    (state : ProverState F) : Array F :=
  match state.previous with
  | none => AdditiveFri.foldInterleaved config.logLength input state.challenges
  | some (word, consumed, logLength) =>
    AdditiveFri.foldWord twiddle logLength word (state.challenges.extract consumed
      state.challenges.size)

/-- The compressed sumcheck message at the next opening index. -/
def sumcheckRoundMessage [BEq F] [LawfulBEq F] {n : ℕ}
    (multiplier witness : (Fin n → Fin 2) → F)
    (index : ℕ) (challenges : Array F) : CompressedSumcheck.RoundMessage F :=
  if h : index < n then
    CompressedSumcheck.honestMessage ⟨index, h⟩ multiplier witness (fun j =>
      challenges[j.val]?.getD 0)
  else ⟨0, 0⟩

/-- Sumcheck round-message specialization for a single-oracle configuration. -/
abbrev roundMessage [BEq F] [LawfulBEq F] (config : AdditiveFri.Config)
    (multiplier witness : (Fin config.challengeCount → Fin 2) → F) :=
  sumcheckRoundMessage multiplier witness

omit [CommRing F] in
/-- Run the shared prover schedule with the supplied sumcheck and word computations. -/
def honestStrategyWith (roundMessage : ℕ → Array F → CompressedSumcheck.RoundMessage F)
    (nextWord : ProverState F → Array F) [Zero F] :
    (moves : List Move) → ProverState F →
      OracleProverStrategy unifSpec (protocolSpecOf F moves)
        (fun _ => OracleVerifier.Output Unit OracleBundle.empty × Unit)
  | [], _ => pure (((), ()), ())
  | .polynomial :: moves, state =>
    let msg := roundMessage state.challenges.size state.challenges
    pure ⟨msg, honestStrategyWith roundMessage nextWord moves state⟩
  | .word n :: moves, state =>
    let word := nextWord state
    let next := { state with previous := some (word, state.challenges.size, n) }
    pure ⟨fun i => word[i.val]?.getD 0,
      honestStrategyWith roundMessage nextWord moves next⟩
  | .fieldChallenge :: moves, state =>
    pure fun challenge => honestStrategyWith roundMessage nextWord moves
      { state with challenges := state.challenges.push challenge }
  | .queryChallenge _ _ :: moves, state =>
    pure fun _ => honestStrategyWith roundMessage nextWord moves state

/-- The honest single-oracle prover strategy along the opening schedule. -/
def honestStrategy [BEq F] [LawfulBEq F] (config : AdditiveFri.Config)
    (twiddle : ℕ → ℕ → F) (input : Array F)
    (multiplier witness : (Fin config.challengeCount → Fin 2) → F) :=
  honestStrategyWith (roundMessage config multiplier witness) (nextWord config twiddle input)

/-- The Binius64 product-sumcheck opening as an interactive oracle proof. The honest prover
produces each message from the witness and the challenges already received. -/
def oracleProof [DecidableEq F] [BEq F] [LawfulBEq F] (config : AdditiveFri.Config)
    (twiddle : ℕ → ℕ → F) :
    OracleProof (protocolSpec F config) (Opening.Statement F config.challengeCount)
      (inputOracle F config) ((Fin config.challengeCount → Fin 2) → F) where
  prover stmt input witness :=
    honestStrategy config twiddle (Array.ofFn input) stmt.multiplier witness
      (schedule config) ⟨#[], none⟩
  verifier := verifier config twiddle

/-- The opening proof uses the same verifier as the standalone interactive opening. -/
theorem oracleProof_verifier [DecidableEq F] [BEq F] [LawfulBEq F] (config : AdditiveFri.Config)
    (twiddle : ℕ → ℕ → F) : (oracleProof config twiddle).verifier = verifier config twiddle := by
  unfold oracleProof
  rfl

end Binius.Binius64.LiftedMultiOpening.Suffix

end

/-! ### Input relations for the Binius64 product-sum opening

Both relations pair the public product-sum claim with a packed witness.
Completeness uses the exact witness encoding. Knowledge soundness allows an
input within the unique-decoding radius of that encoding.
-/

section

namespace Binius.Binius64.LiftedMultiOpening.Suffix

open Binius.Binius64.Opening

open Encoding Interactive
open scoped BigOperators

/-- A true product-sum claim paired with the exact encoding of its witness, under the
supported fold schedule and GHASH domain size. -/
def productClaimRelation (config : AdditiveFri.Config) : Set
    (OracleVerifier.Output (Opening.Statement Ghash config.challengeCount)
      (inputOracle Ghash config) × PackedWitness config) :=
  { (claim, witness) | config.isValid = true ∧
      0 < config.logLength ∧ config.logLength < 128 ∧
      claim.1.target = ∑ y, witness y * claim.1.multiplier y ∧
      encodeWitness config witness = some claim.2 }

/-- The product-sum claim holds for a witness compatible with the opening's input oracle. -/
def productClaimProximity (config : AdditiveFri.Config)
    (claim : OracleVerifier.Output (Opening.Statement Ghash config.challengeCount)
      (inputOracle Ghash config)) (witness : PackedWitness config) : Prop :=
  claim.1.target = ∑ y, witness y * claim.1.multiplier y ∧
    oracleCompatible config claim.2 witness

end Binius.Binius64.LiftedMultiOpening.Suffix

end
