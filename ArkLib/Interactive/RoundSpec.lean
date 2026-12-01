/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ArkLib Contributors
-/
module

public import ArkLib.Interactive.Protocol
public import Mathlib.Data.Fin.Tuple.Basic

/-!
# Fixed-round plain protocols

Each round consists of a prover message and a verifier challenge. Their types depend only on the
round index. The prover may send a final response after the last challenge. A shape path records
all prover messages, and a transcript also records the challenges.
-/

@[expose] public section

namespace Interactive

open PFunctor FreeM Interaction.TwoParty.Lens

/-- A plain protocol with `n` message–challenge pairs and an optional final prover response.
The oracle analogue, `Interactive.StateRestoration.Round`, also specifies how
to query an oracle message and how to sample the challenge. -/
structure RoundSpec (n : ℕ) where
  /-- The prover's message in round `i`. -/
  Message : Fin n → Type
  /-- The verifier's challenge in round `i`. -/
  Challenge : Fin n → Type
  /-- The final response type. With `none`, the protocol ends immediately after its rounds. -/
  finalMessage : Option Type := none

namespace RoundSpec

/-- The rounds after the first message and challenge. -/
def tail {n : ℕ} (rounds : RoundSpec (n + 1)) : RoundSpec n where
  Message i := rounds.Message i.succ
  Challenge i := rounds.Challenge i.succ
  finalMessage := rounds.finalMessage

/-- The moves after the last challenge. A final response adds one prover move. -/
def endpointProtocol : Option Type → Protocol
  | none => .done
  | some X => .message X fun _ => .done

/-- The final response, with `Unit` representing the empty tuple at an absent endpoint. -/
abbrev FinalResponse {n : ℕ} (r : RoundSpec n) := r.finalMessage.getD Unit

/-- Play the rounds in order, starting with the prover's first message. -/
def protocol : {n : ℕ} → RoundSpec n → Protocol
  | 0, r => endpointProtocol r.finalMessage
  | _ + 1, rounds => .message (rounds.Message 0) fun _ =>
      .challenge (rounds.Challenge 0) rounds.tail.protocol

/-- Split a nonempty shape path at its first message. -/
def pathStep {n : ℕ} (r : RoundSpec (n + 1)) :
    Path r.protocol ≃ r.Message 0 × Path r.tail.protocol where
  toFun p := (p.1, p.2.2)
  invFun p := ⟨p.1, (), p.2⟩
  left_inv := by rintro ⟨_, ⟨⟨⟩, _⟩⟩; rfl
  right_inv _ := rfl

/-- At the endpoint, the shape path records the optional final response. -/
def endpointPathEquiv : (f : Option Type) → Path (endpointProtocol f) ≃ f.getD Unit
  | none => Equiv.refl _
  | some _ => ⟨fun p => p.1, fun x => ⟨x, ()⟩, fun _ => rfl, fun _ => rfl⟩

/-- Record an empty sequence of rounds beside the final response. -/
def emptyTupleEquiv (A : Fin 0 → Type) (F : Type) : F ≃ (∀ i, A i) × F where
  toFun x := (fun i => i.elim0, x)
  invFun p := p.2
  left_inv _ := rfl
  right_inv _ := Prod.ext (funext fun i => i.elim0) rfl

/-- Prepend the first round to the sequence while retaining the final response. -/
def consTupleEquiv {n : ℕ} (A : Fin (n + 1) → Type) (F : Type) :
    A 0 × ((∀ i : Fin n, A i.succ) × F) ≃ (∀ i, A i) × F :=
  (Equiv.prodAssoc _ _ _).symm.trans ((Fin.consEquiv A).prodCongr (.refl F))

/-- A shape path records each round's prover message and the final response. -/
def pathEquiv : {n : ℕ} → (r : RoundSpec n) →
    Path r.protocol ≃ (∀ i, r.Message i) × r.FinalResponse
  | 0, r => (endpointPathEquiv r.finalMessage).trans (emptyTupleEquiv _ _)
  | _ + 1, r => (pathStep r).trans <|
      (Equiv.prodCongr (.refl _) r.tail.pathEquiv).trans (consTupleEquiv r.Message _)

/-- Split a nonempty transcript after its first challenge. -/
def transcriptStep {n : ℕ} (r : RoundSpec (n + 1)) :
    Transcript plainSig r.protocol ≃
      (r.Message 0 × r.Challenge 0) × Transcript plainSig r.tail.protocol where
  toFun tr := ((tr.1, tr.2.1), tr.2.2)
  invFun tr := ⟨tr.1.1, tr.1.2, tr.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- At the endpoint, the transcript records the optional final response. -/
def endpointTranscriptEquiv : (f : Option Type) →
    Transcript plainSig (endpointProtocol f) ≃ f.getD Unit
  | none => Equiv.refl _
  | some _ => ⟨fun tr => tr.1, fun x => ⟨x, ()⟩, fun _ => rfl, fun _ => rfl⟩

/-- A transcript records each message–challenge pair and the final response. -/
def transcriptEquiv : {n : ℕ} → (r : RoundSpec n) →
    Transcript plainSig r.protocol ≃ (∀ i, r.Message i × r.Challenge i) × r.FinalResponse
  | 0, r => (endpointTranscriptEquiv r.finalMessage).trans (emptyTupleEquiv _ _)
  | _ + 1, r => (transcriptStep r).trans <|
      (Equiv.prodCongr (.refl _) r.tail.transcriptEquiv).trans
        (consTupleEquiv (fun i => r.Message i × r.Challenge i) _)

/-- Taking the shape path of a transcript keeps the message in each round. -/
theorem pathEquiv_transcript_path {n : ℕ} (r : RoundSpec n) (tr : Transcript plainSig r.protocol)
    (i : Fin n) : (r.pathEquiv tr.path).1 i = ((r.transcriptEquiv tr).1 i).1 := by
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · rfl
    · exact ih r.tail tr.2.2 j

/-- Taking the shape path of a transcript keeps its final response. -/
theorem pathEquiv_transcript_final {n : ℕ} (r : RoundSpec n) (tr : Transcript plainSig r.protocol) :
    (r.pathEquiv tr.path).2 = (r.transcriptEquiv tr).2 := by
  induction n with
  | zero =>
    obtain ⟨_, _, _ | F⟩ := r <;> rfl
  | succ n ih => exact ih r.tail tr.2.2

end RoundSpec

end Interactive
