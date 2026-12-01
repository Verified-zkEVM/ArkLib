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
round index. A shape path records one message per round, and a transcript records both moves.
-/

@[expose] public section

namespace Interactive

open PFunctor FreeM Interaction.TwoParty.Lens

/-- The message and challenge types of a plain protocol with `n` rounds. The protocol ends after
the last challenge. The oracle analogue, `Interactive.StateRestoration.Round`, also specifies how
to query an oracle message and how to sample the challenge. -/
structure RoundSpec (n : ℕ) where
  /-- The prover's message in round `i`. -/
  Message : Fin n → Type
  /-- The verifier's challenge in round `i`. -/
  Challenge : Fin n → Type

namespace RoundSpec

/-- The rounds after the first message and challenge. -/
def tail {n : ℕ} (rounds : RoundSpec (n + 1)) : RoundSpec n where
  Message i := rounds.Message i.succ
  Challenge i := rounds.Challenge i.succ

/-- Play the rounds in order, starting with the prover's first message. -/
def protocol : {n : ℕ} → RoundSpec n → Protocol
  | 0, _ => .done
  | _ + 1, rounds => .message (rounds.Message 0) fun _ =>
      .challenge (rounds.Challenge 0) rounds.tail.protocol

/-- Split a nonempty shape path at its first message. -/
def pathStep {n : ℕ} (r : RoundSpec (n + 1)) :
    Path r.protocol ≃ r.Message 0 × Path r.tail.protocol where
  toFun p := (p.1, p.2.2)
  invFun p := ⟨p.1, (), p.2⟩
  left_inv := by rintro ⟨_, ⟨⟨⟩, _⟩⟩; rfl
  right_inv _ := rfl

/-- A shape path records exactly one prover message per round. -/
def pathEquiv : {n : ℕ} → (r : RoundSpec n) → Path r.protocol ≃ (∀ i, r.Message i)
  | 0, _ => ⟨fun _ i => i.elim0, fun _ => (), fun _ => rfl, fun _ => funext fun i => i.elim0⟩
  | _ + 1, r => (pathStep r).trans <|
      (Equiv.prodCongr (.refl _) r.tail.pathEquiv).trans (Fin.consEquiv r.Message)

/-- Split a nonempty transcript after its first challenge. -/
def transcriptStep {n : ℕ} (r : RoundSpec (n + 1)) :
    Transcript plainSig r.protocol ≃
      (r.Message 0 × r.Challenge 0) × Transcript plainSig r.tail.protocol where
  toFun tr := ((tr.1, tr.2.1), tr.2.2)
  invFun tr := ⟨tr.1.1, tr.1.2, tr.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- A transcript records the prover's message and the verifier's challenge in every round. -/
def transcriptEquiv : {n : ℕ} → (r : RoundSpec n) →
    Transcript plainSig r.protocol ≃ (∀ i, r.Message i × r.Challenge i)
  | 0, _ => ⟨fun _ i => i.elim0, fun _ => (), fun _ => rfl, fun _ => funext fun i => i.elim0⟩
  | _ + 1, r => (transcriptStep r).trans <|
      (Equiv.prodCongr (.refl _) r.tail.transcriptEquiv).trans
        (Fin.consEquiv fun i => r.Message i × r.Challenge i)

/-- Taking the shape path of a transcript keeps the message in each round. -/
theorem pathEquiv_transcript_path {n : ℕ} (r : RoundSpec n) (tr : Transcript plainSig r.protocol)
    (i : Fin n) : r.pathEquiv tr.path i = (r.transcriptEquiv tr i).1 := by
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · rfl
    · exact ih r.tail tr.2.2 j

end RoundSpec

end Interactive
