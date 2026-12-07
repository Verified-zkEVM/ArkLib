/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/

import ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Construction
import ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.FullWalk

/-!
# A trailing challenge handler that changes ambient state

The protocol has one prover message followed by one challenge. The prover's handler for that
trailing challenge sets a flag in a stateful ambient oracle, and the verifier accepts exactly when
the flag is set. The interactive protocol accepts on every run.

* The optimized compiled prover stops after the prover message and never runs the handler, so
  the compiled verifier reads an unset flag and rejects.
* The full-walk prover runs the handler, and the compiled verifier accepts.

The protocol violates `InteractiveProtocol.PreservesTerminalState`, the hypothesis of the
optimized prover's completeness theorems; the example shows that the hypothesis is needed.
-/

open OracleComp OracleSpec ProtocolSpec

namespace DuplexSpongeTerminalHandler

instance : SpongeSize UInt8 where
  N := 4
  R := 2

/-- One prover message, then one challenge. -/
abbrev spec : ProtocolSpec 2 :=
  ⟨fun i => if i.val = 0 then .P_to_V else .V_to_P, fun _ => Vector UInt8 1⟩

section

local instance (i : spec.MessageIdx) : Serialize (spec.Message i) (Vector UInt8 1) where
  serialize := id

local instance (i : spec.MessageIdx) : Serialize.IsInjective (spec.Message i) (Vector UInt8 1) where
  serialize_inj := Function.injective_id

local instance (i : spec.ChallengeIdx) : Deserialize (spec.Challenge i) (Vector UInt8 1) where
  deserialize := id

instance : Codec spec UInt8 :=
  Codec.mk' spec UInt8 (fun _ => 1) (fun _ => 1) (fun _ => Function.surjective_id)

end

/-- Query `true` sets the flag; query `false` reads it. -/
abbrev flagSpec : OracleSpec Bool := Bool →ₒ Bool

/-- The stateful handler of the flag oracle. -/
def flagImpl {m : Type → Type} [Monad m] : QueryImpl flagSpec (StateT Bool m) :=
  ⟨fun q flag => pure (if q then (true, true) else (flag, flag))⟩

/-- The prover sends a zero byte; its handler for the trailing challenge sets the flag.
The verifier accepts exactly when the flag is set. -/
def protocol : InteractiveProtocol.Core flagSpec Unit Unit spec where
  prover :=
    { PrvState := fun _ => Unit
      input := fun _ => ()
      sendMessage := fun _ _ => pure (#v[0], ())
      receiveChallenge := fun _ _ => do
        let _ ← (flagSpec.query true : OracleComp flagSpec Bool)
        pure fun _ => () }
  verifier := ⟨fun _ _ => (flagSpec.query false : OracleComp flagSpec Bool)⟩

/-- Fixed sponge answers: the hash returns zeros and the permutation adds one to each byte. -/
def spongeAnswers : QueryImpl (duplexSpongeOracle Unit UInt8) Id where
  toFun
    | .inl _ => pure (Vector.replicate (SpongeSize.C UInt8) 0)
    | .inr (.inl state) => pure (state.map (· + 1))
    | .inr (.inr state) => pure (state.map (· - 1))

/-- The flag oracle together with the fixed sponge answers. -/
def impl : QueryImpl (flagSpec + duplexSpongeOracle Unit UInt8) (StateT Bool Id) :=
  DuplexSpongeFS.ScheduledExecution.interp flagImpl spongeAnswers

def runFrom {α : Type} (comp : OracleComp (flagSpec + duplexSpongeOracle Unit UInt8) α) : α :=
  Id.run ((simulateQ impl comp).run' false)

/-- The challenge oracle of the interactive experiment answers every challenge with `#v[5]`. -/
def ipImpl : QueryImpl (flagSpec + [spec.Challenge]ₒ'challengeOracleInterface) (StateT Bool Id) :=
  (flagImpl (m := Id)) + (⟨fun _ => pure #v[5]⟩ :
    QueryImpl ([spec.Challenge]ₒ'challengeOracleInterface) (StateT Bool Id))

/-- The interactive protocol accepts when every challenge is `#v[5]`. -/
theorem interactive_accepts :
    Id.run ((simulateQ ipImpl (protocol.run () ())).run' false) = true := by
  decide

def optimized := protocol.duplexSpongeFiatShamir (U := UInt8) 1 (pure #v[7])

def fullWalk := DuplexSpongeFS.FullWalk.argument (U := UInt8) 1 protocol (pure #v[7])

run_cmd do
  unless Id.run ((simulateQ ipImpl (protocol.run () ())).run' false) do
    throwError "The interactive protocol must accept: its handler sets the flag"
  if runFrom (optimized.run () ()) then
    throwError "The optimized compiled prover skips the handler, so the verifier must reject"
  unless runFrom (fullWalk.run () ()) do
    throwError "The full-walk prover runs the handler, so the verifier must accept"
  unless runFrom (optimized.prover () ()) == runFrom (fullWalk.prover () ()) do
    throwError "Both provers must send the same NARG string"

/-- The optimized argument rejects at the fixed salt and sponge answers. -/
theorem optimized_rejects : runFrom (optimized.run () ()) = false := by
  decide

/-- The full-walk argument accepts at the fixed salt and sponge answers. -/
theorem fullWalk_accepts : runFrom (fullWalk.run () ()) = true := by
  decide

end DuplexSpongeTerminalHandler

#print axioms DuplexSpongeFS.FullWalk.uniform_perfectCompleteness
#print axioms DuplexSpongeFS.FullWalk.uniform_completeness
#print axioms DuplexSpongeFS.FullWalk.perfectCompleteness_fixed
#print axioms DuplexSpongeTerminalHandler.optimized_rejects
#print axioms DuplexSpongeTerminalHandler.fullWalk_accepts
