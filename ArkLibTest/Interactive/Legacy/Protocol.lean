/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
import ArkLib.Interactive.Legacy.Protocol

/-! Acceptance examples for the legacy protocol tree and the transcript equivalence. -/

open PFunctor PFunctor.FreeM Interactive Interaction Interaction.TwoParty.Lens _root_.ProtocolSpec

namespace Interactive.Legacy.Tests

/-- Two prover messages, two challenges, then one more message: every direction, with
consecutive rounds of the same owner. -/
def mixed : _root_.ProtocolSpec 5 := ⟨!v[.P_to_V, .P_to_V, .V_to_P, .V_to_P, .P_to_V],
  !v[Nat, Bool, Bool, Nat, Unit]⟩

example : protocol mixed =
    .liftBind (.message Nat) fun _ => .liftBind (.message Bool) fun _ =>
      .liftBind (.challenge Bool) fun _ => .liftBind (.challenge Nat) fun _ =>
        .liftBind (.message Unit) fun _ => .pure ⟨⟩ := rfl

/-- The empty protocol is a single leaf, and its only path is the empty transcript. -/
example : protocol (n := 0) !p[] = .pure ⟨⟩ := rfl

example (tr : FullTranscript (n := 0) !p[]) : (transcriptEquiv !p[]).symm tr = ⟨⟩ := rfl

/-- A runtime path through the mixed tree. -/
def mixedPath : Transcript (protocol mixed) :=
  ⟨(3 : Nat), ⟨true, ⟨false, ⟨(7 : Nat), ⟨(), ⟨⟩⟩⟩⟩⟩⟩

example : decode mixed mixedPath 0 = (3 : Nat) := rfl
example : decode mixed mixedPath 1 = true := rfl
example : decode mixed mixedPath 2 = false := rfl
example : decode mixed mixedPath 3 = (7 : Nat) := rfl

example : saltedProtocol Unit mixed = ProtocolSpec.message Unit (fun _ => protocol mixed) := rfl

example : (transcriptEquiv mixed).symm (decode mixed mixedPath) = mixedPath := rfl

/-- Challenge values are recorded in the transcript without changing the path of the protocol spec.
-/
example : mixedPath.path =
    Generic.Transcript.path (roles := plainRoles) (s := (protocol mixed))
      ⟨(3 : Nat), ⟨true, ⟨true, ⟨(0 : Nat), ⟨(), ⟨⟩⟩⟩⟩⟩⟩ := rfl

/-- Only challenge rounds are receiver nodes. -/
example : owner plainRoles (plainRound mixed 1) = .sender := rfl
example : owner plainRoles (plainRound mixed 2) = .receiver := rfl

/-- A legacy message oracle interface for the oracle tree. -/
instance mixedOracles : ∀ i, OracleInterface (mixed.Message i) := fun _ =>
  { Query := Unit, spec := Unit →ₒ Unit, answer := fun _ _ => () }

example : oracleProtocol mixed =
    .liftBind (.oracle Nat (mixedOracles ⟨0, rfl⟩)) fun _ =>
      .liftBind (.oracle Bool (mixedOracles ⟨1, rfl⟩))
        fun _ => .liftBind (.challenge Bool) fun _ => .liftBind (.challenge Nat) fun _ =>
          .liftBind (.oracle Unit (mixedOracles ⟨4, rfl⟩))
            fun _ => .pure ⟨⟩ := rfl

example : oracleDecode mixed ⟨(3 : Nat), ⟨true, ⟨false, ⟨(7 : Nat), ⟨(), ⟨⟩⟩⟩⟩⟩⟩ =
    decode mixed mixedPath := rfl

end Interactive.Legacy.Tests
