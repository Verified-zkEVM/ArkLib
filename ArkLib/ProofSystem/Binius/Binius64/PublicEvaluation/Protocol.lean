/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen
-/
module

public import ArkLib.Interactive.Choreo.Draw
public import ArkLib.Interactive.Oracle.Reduction
public import ArkLib.ProofSystem.Binius.Binius64.PublicEvaluation.Spec
public import ArkLib.ProofSystem.Binius.Binius64.PublicEvaluation.SpecCorrectness

/-!
# Binius64 public evaluation on the interaction layer

This module states the Binius64 public evaluation check as an interactive protocol with no
input or output oracles (`OracleBundle.empty`). The prover sends the local evaluation claim
and the ring-switching column table, the verifier draws the seven row challenges, and the
parties then execute `n` rounds of compressed product sumcheck. The verifier evaluates both
terminal factors directly from the public words and point.

`verifier_verifyWith_eq_verify` connects the interaction-layer verifier to the array verifier
`PublicEvaluation.verify`. Unlike Rust's `verify_public_eval`, which returns
`Ok(extensionFactor * claim)`, `stmt.claimed` is placed in `Statement` so output agreement can
be expressed as `validStatement` membership for `OracleVerifier.nonAdaptiveSoundness`,
including when `extensionFactor = 0`.

## Main definitions

* `Binius.Binius64.PublicEvaluation.Statement`: public words, evaluation point, and claimed
  extended evaluation.
* `Binius.Binius64.PublicEvaluation.expectedEvaluation`: the reference extended evaluation
  of the public words.
* `Binius.Binius64.PublicEvaluation.validStatement`: the language of valid public claims.
* `Binius.Binius64.PublicEvaluation.roundsProtocolSpec`, `protocolSpec`: protocol trees for
  the sumcheck suffix and full public evaluation protocol.
* `Binius.Binius64.PublicEvaluation.verifier`, `honestStrategy`, `oracleProof`: the
  interaction-layer verifier, honest prover, and proof object.

## Main statements

* `Binius.Binius64.PublicEvaluation.verifier_verifyWith_eq_verify`: acceptance of the
  interaction-layer verifier agrees with `PublicEvaluation.verify` together with the
  arity and zero-extension checks.

## References

* [Diamond, B. E., and Posen, J., *Polylogarithmic Proofs for Multilinears over
  Binary Towers*][DP24]
* [Binius64 ring-switching verifier](https://github.com/binius-zk/binius64/blob/487127b4af96f5d0c0bf2c960fcd0c706ef13b11/crates/verifier/src/ring_switch.rs)

Parts of this file were produced with Codex, Antigravity, and Claude.
-/

@[expose] public section

namespace Binius.Binius64.PublicEvaluation

open Interactive Interaction OracleComp OracleSpec Interaction.TwoParty.Lens

/-- Public statement for evaluating a packed public word array at `point`. -/
structure Statement (n : ℕ) where
  /-- Public 64-bit words being evaluated. -/
  words : Array UInt64
  /-- Full evaluation point (seven packing bits, `n` packed coordinates, and surplus bits). -/
  point : Array Ghash
  /-- Claimed evaluation after zero extension to `point`. -/
  claimed : Ghash

/-- Evaluate the public words at the full point, rejecting points shorter than its packed
arity plus the seven packing coordinates. -/
def expectedEvaluation (words : Array UInt64) (point : Array Ghash) : Option Ghash := do
  let n := packedLog words.size
  if point.size < 7 + n then failure
  let packed ← RingSwitch.packWitness n words
  pure (extensionFactor n point *
    RingSwitch.sourceEvaluation (2 ^ n) (packingPoint point) (packedPoint n point)
      Fin.elim0 (RingSwitch.packedTable packed))

/-- A public statement is valid when its word array has packed arity `n` and its claimed
value equals `expectedEvaluation`. -/
def validStatement (n : ℕ) : Set (Statement n × OracleBundle.empty.Data) :=
  { z | packedLog z.1.words.size = n ∧ expectedEvaluation z.1.words z.1.point = some z.1.claimed }

/-- Protocol spec for `k` rounds of compressed product sumcheck. -/
def roundsProtocolSpec : ℕ → OracleProtocolSpec
  | 0 => .done
  | k + 1 =>
    .message (CompressedSumcheck.RoundMessage Ghash) fun _ =>
      .challenge Ghash (roundsProtocolSpec k)

/-- Protocol spec for public evaluation: send the local claim and ring-switching columns,
draw the seven row challenges, and run `n` rounds of compressed sumcheck. -/
def protocolSpec (n : ℕ) : OracleProtocolSpec :=
  .message Ghash fun _ =>
    .message (RingSwitch.BasisIndex → Ghash) fun _ =>
      .challenge (Fin 7 → Ghash) (roundsProtocolSpec n)

/-- Read the compressed sumcheck messages and field challenges from a rounds view. -/
def roundsViewData : {k : ℕ} → ViewTranscript (roundsProtocolSpec k) →
    List (CompressedSumcheck.RoundMessage Ghash) × List Ghash
  | 0, _ => ([], [])
  | _ + 1, ⟨msg, c, rest⟩ =>
    let (msgs, cs) := roundsViewData rest
    (msg :: msgs, c :: cs)

/-- Each round view supplies exactly `k` messages and `k` field challenges. -/
theorem roundsViewData_lengths : {k : ℕ} → (v : ViewTranscript (roundsProtocolSpec k)) →
    (roundsViewData v).1.length = k ∧ (roundsViewData v).2.length = k
  | 0, _ => ⟨rfl, rfl⟩
  | _ + 1, ⟨_, _, rest⟩ => by
    have ⟨hm, hc⟩ := roundsViewData_lengths rest
    exact ⟨by simp [roundsViewData, hm], by simp [roundsViewData, hc]⟩

/-- The interaction-layer verifier for public evaluation. It uses no oracles and delegates
the algebraic checks to `PublicEvaluation.verify`. -/
def verifier (n : ℕ) :
    OracleVerifier (protocolSpec n) (Statement n) Unit OracleBundle.empty OracleBundle.empty where
  verify stmt view := do
    let claim : Ghash := view.1
    let columns : RingSwitch.BasisIndex → Ghash := view.2.1
    let row : Fin 7 → Ghash := view.2.2.1
    let rest : ViewTranscript (roundsProtocolSpec n) := view.2.2.2
    if packedLog stmt.words.size != n then failure
    if stmt.claimed != extensionFactor n stmt.point * claim then failure
    let (msgs, cs) := roundsViewData rest
    let _ ← OptionT.mk (pure (verify stmt.words stmt.point row cs.toArray
      ⟨claim, columns, msgs.toArray⟩))
    return ()
  outputMap _ _ := OracleMap.toEmpty _

/-- Read-back theorem connecting the interaction-layer verifier to `PublicEvaluation.verify`. -/
theorem verifier_verifyWith_eq_verify {n : ℕ} (stmt : Statement n)
    (claim : Ghash) (columns : RingSwitch.BasisIndex → Ghash) (row : Fin 7 → Ghash)
    (rest : ViewTranscript (roundsProtocolSpec n))
    (input : OracleBundle.empty.Data)
    (msgs : (oracleMessageBundle (protocolSpec n)
      (Generic.Transcript.path (roles := viewRoles)
        (⟨claim, columns, row, rest⟩ : ViewTranscript (protocolSpec n)))).Data) :
    let (roundMsgs, cs) := roundsViewData rest
    (verifier n).verifyWith stmt ⟨claim, columns, row, rest⟩ (input, msgs) =
      if packedLog stmt.words.size = n ∧ stmt.claimed = extensionFactor n stmt.point * claim then
        (verify stmt.words stmt.point row cs.toArray ⟨claim, columns, roundMsgs.toArray⟩).map
          (fun _ => ())
      else none := by
  dsimp only
  by_cases hArity : packedLog stmt.words.size = n
  · by_cases hExt : stmt.claimed = extensionFactor n stmt.point * claim
    · rw [ite_eq_left ⟨hArity, hExt⟩]
      simp [OracleVerifier.verifyWith, verifier, hArity, hExt]
      cases verify stmt.words stmt.point row (roundsViewData rest).2.toArray
        ⟨claim, columns, (roundsViewData rest).1.toArray⟩ <;> rfl
    · rw [ite_eq_right (fun h => hExt h.2)]
      simp [OracleVerifier.verifyWith, verifier, hArity, hExt]
      rfl
  · rw [ite_eq_right (fun h => hArity h.1)]
    simp [OracleVerifier.verifyWith, verifier, hArity]
    rfl

/-- Honest prover strategy for `k` remaining sumcheck rounds given the running challenge
prefix. -/
def honestRoundsStrategy {m : Type → Type} [Pure m] {n : ℕ}
    (a p : (Fin n → Fin 2) → Ghash) :
    (k : ℕ) → Array Ghash →
      Focal oracleRoles m (roundsProtocolSpec k)
        (fun _ => OracleVerifier.Output Unit OracleBundle.empty × Unit)
  | 0, _ => pure (((), ()), ())
  | k + 1, challenges =>
    let msg :=
      if h : challenges.size < n then
        CompressedSumcheck.honestMessage ⟨challenges.size, h⟩ a p
          (fun j => challenges[j.val]?.getD 0)
      else ⟨0, 0⟩
    pure ⟨msg, pure fun c => honestRoundsStrategy a p k (challenges.push c)⟩

/-- Honest prover strategy for the full public evaluation protocol. -/
def honestStrategy {m : Type → Type} [Pure m] (n : ℕ) (stmt : Statement n) :
    Focal oracleRoles m (protocolSpec n)
      (fun _ => OracleVerifier.Output Unit OracleBundle.empty × Unit) :=
  match RingSwitch.packWitness n stmt.words with
  | none =>
    pure ⟨(0 : Ghash), pure ⟨fun _ => (0 : Ghash), pure fun _ =>
      honestRoundsStrategy (n := n) (fun _ => 0) (fun _ => 0) n #[]⟩⟩
  | some packed =>
    let p := RingSwitch.packedTable (n := n) packed
    let z := packedPoint n stmt.point
    let claim := RingSwitch.sourceEvaluation (2 ^ n) (packingPoint stmt.point) z Fin.elim0 p
    let columns := RingSwitch.honestColumns (2 ^ n) z Fin.elim0 p
    pure ⟨claim, pure ⟨columns, pure fun row =>
      let a := RingSwitch.multiplierTable (2 ^ n) z Fin.elim0 row
      honestRoundsStrategy (fun b => a (b ∘ Fin.rev)) (fun b => p (b ∘ Fin.rev)) n #[]⟩⟩

/-- Binius64 public evaluation packaged as an interactive proof with no oracles. -/
def oracleProof (n : ℕ) :
    OracleProof (protocolSpec n) (Statement n) OracleBundle.empty Unit where
  prover stmt _ _ := honestStrategy n stmt
  verifier := verifier n

/-- The proof object uses `verifier n`. -/
theorem oracleProof_verifier (n : ℕ) : (oracleProof n).verifier = verifier n := rfl

/-- Uniform challenge sampler synthesis for `roundsProtocolSpec`. -/
instance instHasUniformChallengesRoundsProtocolSpec :
    (k : ℕ) → Choreo.HasUniformChallenges (roundsProtocolSpec k)
  | 0 => Choreo.HasUniformChallenges.done
  | k + 1 =>
    have := instHasUniformChallengesRoundsProtocolSpec k
    Choreo.HasUniformChallenges.message _ _

/-- Uniform challenge sampler synthesis for `protocolSpec`. -/
instance instHasUniformChallengesProtocolSpec (n : ℕ) :
    Choreo.HasUniformChallenges (protocolSpec n) :=
  Choreo.HasUniformChallenges.message _ _

end Binius.Binius64.PublicEvaluation
