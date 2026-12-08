/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao, Chung Thai Nguyen, Yuxi Zheng, Michele Orrù
-/

import ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Construction
import ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Completeness
import ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Optimized

/-!
# A trailing verifier message handler that changes ambient state

The protocol has one prover message followed by one verifier message. The prover's handler for that
trailing verifier message sets a flag in a stateful ambient oracle, and the verifier accepts
exactly when the flag is set. The interactive protocol accepts on every run.

* The optimized compiled prover stops after the prover message and never runs the handler, so
  the compiled verifier reads an unset flag and rejects.
* The full-walk prover runs the handler, and the compiled verifier accepts.

The protocol violates `InteractiveProtocol.PreservesTerminalState`, the hypothesis of the
optimized prover's completeness theorems; the example shows that the hypothesis is needed.
-/

open OracleComp OracleSpec ProtocolSpec

namespace DuplexSpongeTerminalHandler

local instance : SampleableType UInt8 :=
  SampleableType.ofEquiv
    (⟨UInt8.ofFin, UInt8.toFin, by intro i; simp, by intro u; simp⟩ : Fin 256 ≃ UInt8)

instance : SpongeSize UInt8 where
  N := 4
  R := 2

/-- One prover message, then one verifier message. -/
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

/-- The prover sends a zero byte; its handler for the trailing verifier message sets the flag.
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

/-- The interactive experiment's verifier message oracle always returns `#v[5]`. -/
def ipImpl : QueryImpl (flagSpec + [spec.Challenge]ₒ'challengeOracleInterface) (StateT Bool Id) :=
  (flagImpl (m := Id)) + (⟨fun _ => pure #v[5]⟩ :
    QueryImpl ([spec.Challenge]ₒ'challengeOracleInterface) (StateT Bool Id))

/-- The interactive protocol accepts when every verifier message is `#v[5]`. -/
theorem interactive_accepts :
    Id.run ((simulateQ ipImpl (protocol.run () ())).run' false) = true := by
  decide

def optimized := protocol.duplexSpongeFiatShamirOptimized (U := UInt8) 1 (pure #v[7])

def fullWalk := protocol.duplexSpongeFiatShamir (U := UInt8) 1 (pure #v[7])

/-- The optimized argument rejects at the fixed salt and sponge answers. -/
theorem optimized_rejects : runFrom (optimized.run () ()) = false := by
  decide

/-- The full-walk argument accepts at the fixed salt and sponge answers. -/
theorem fullWalk_accepts : runFrom (fullWalk.run () ()) = true := by
  decide

/-- Both provers send the same NARG string; only the ambient state after the run differs. -/
theorem provers_agree : runFrom (optimized.prover () ()) = runFrom (fullWalk.prover () ()) := by
  decide

/-- The interactive protocol accepts for every sampled verifier message, despite changing ambient
state. -/
theorem interactive_perfectCompleteness :
    protocol.completeness (pure false) (flagImpl (m := ProbComp)) Set.univ 0 := by
  rintro ⟨⟩ ⟨⟩ _
  have hRun : protocol.run () () = (do
      let _ ← spec.getChallenge ⟨1, rfl⟩
      let _ ← liftM (flagSpec.query true : OracleComp flagSpec Bool)
      liftM (flagSpec.query false : OracleComp flagSpec Bool)) := by
    simp [InteractiveProtocol.Core.run, Prover.runToRound, Prover.processRound,
      InteractiveProver.toReductionProver, protocol, spec]
  simp only [hRun, simulateQ_bind, QueryImpl.simulateQ_addLift_liftM_left,
    QueryImpl.simulateQ_addLift_liftM_right]
  simp only [Fin.isValue, Challenge, ChallengeIdx,
    HasQuery.instOfMonadLift_query, flagImpl, simulateQ_query, OracleQuery.input_query,
    OracleQuery.cont_query, ↓reduceIte, id_map, monadLift_self, Bool.false_eq_true,
    StateT.run'_eq, StateT.run_bind, StateT.run_monadLift, bind_pure_comp, bind_map_left,
    map_bind, Functor.map_map, pure_bind, _root_.prEvent_bind_const, ↓prEvent_true_eq_one,
    one_mul, ENNReal.coe_zero, tsub_zero, ge_iff_le]
  change (1 : ENNReal) ≤ Pr{let b ← (pure true : ProbComp Bool)}[b = true]
  simp

/-- The public default theorem applies to the state-changing terminal handler without a
terminal-state preservation hypothesis. -/
example :
    fullWalk.completeness (pure false)
      (DuplexSpongeFS.ScheduledExecution.interp (flagImpl (m := ProbComp)) spongeAnswers)
      Set.univ 0 :=
  DuplexSpongeFS.payload_perfectCompleteness_fixed protocol (pure false) flagImpl spongeAnswers
    #v[7] Set.univ interactive_perfectCompleteness

end DuplexSpongeTerminalHandler

/-- info: 'DuplexSpongeFS.FullWalk.uniform_perfectCompleteness' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms DuplexSpongeFS.FullWalk.uniform_perfectCompleteness

/-- info: 'DuplexSpongeFS.FullWalk.uniform_completeness' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms DuplexSpongeFS.FullWalk.uniform_completeness

/-- info: 'DuplexSpongeFS.FullWalk.perfectCompleteness_fixed' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms DuplexSpongeFS.FullWalk.perfectCompleteness_fixed

/-- info: 'DuplexSpongeFS.Optimized.Completeness.uniform_completeness_iff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms DuplexSpongeFS.Optimized.Completeness.uniform_completeness_iff

/-- info: 'DuplexSpongeTerminalHandler.optimized_rejects' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms DuplexSpongeTerminalHandler.optimized_rejects

/-- info: 'DuplexSpongeTerminalHandler.fullWalk_accepts' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms DuplexSpongeTerminalHandler.fullWalk_accepts
