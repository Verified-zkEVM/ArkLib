/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen, Yuxi Zheng, Michele Orrù
-/

import ArkLib.OracleReduction.NARG.FiatShamir.Canonical
import ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Construction

/-!
# Single-salt parameter regressions

Both transformations expose one fixed-length salt as metadata. Successive NARG strings request
successive samples. The length-zero case uses those same interfaces and security theorems.
-/

open OracleComp OracleSpec ProtocolSpec

namespace CanonicalParameters

instance : SpongeSize UInt8 where
  N := 4
  R := 2

abbrev spec : OracleSpec Unit := Unit →ₒ Vector UInt8 2
abbrev reduction : Reduction spec Unit Unit Unit Unit !p[] := Reduction.id
abbrev proof : Proof spec Unit Unit !p[] :=
  { prover :=
      { PrvState := fun _ => Unit
        input := fun _ => ()
        sendMessage := fun i => i.val.elim0
        receiveChallenge := fun i => i.val.elim0
        output := fun _ => pure (true, ()) }
    verifier := { verify := fun _ _ => pure true } }

instance : Codec !p[] UInt8 where
  proverMessageSize i := i.val.elim0
  verifierMessageSize i := i.val.elim0
  encode i := i.val.elim0
  decode i := i.val.elim0
  encode_injective i := i.val.elim0
  decode_surjective i := i.val.elim0

/-- Count draws, using their index to distinguish successive sampled salts. -/
def saltImpl : QueryImpl spec (StateT Nat Id) where
  toFun _ count := (Vector.replicate 2 (UInt8.ofNat count), count + 1)

def verifierMessageImpl : QueryImpl (canonicalFSOracle Unit !p[] UInt8 2) (StateT Nat Id) where
  toFun key := key.1.val.elim0

def canonicalImpl : QueryImpl (spec + canonicalFSOracle Unit !p[] UInt8 2) (StateT Nat Id) :=
  QueryImpl.addLift saltImpl verifierMessageImpl

def spongeImpl : QueryImpl (duplexSpongeOracle Unit UInt8) (StateT Nat Id) where
  toFun
    | .inl _ => pure (Vector.replicate (SpongeSize.C UInt8) 0)
    | .inr (.inl state) => pure state
    | .inr (.inr state) => pure state

def duplexImpl : QueryImpl (spec + duplexSpongeOracle Unit UInt8) (StateT Nat Id) :=
  QueryImpl.addLift saltImpl spongeImpl

example : Id.run ((simulateQ canonicalImpl (do
    let P := reduction.prover.fiatShamirSalted 2 (spec.query ())
    let (first, _) ← P.sendMessage ⟨0, rfl⟩ (P.input ((), ()))
    let (second, _) ← P.sendMessage ⟨0, rfl⟩ (P.input ((), ()))
    return (first.1.toList, second.1.toList))).run 0) = (([0, 0], [1, 1]), 2) := by
  rfl

example : Id.run ((simulateQ duplexImpl (do
    let P := proof.prover.duplexSpongeFiatShamir 2 (spec.query ())
    let (first, _) ← P.sendMessage ⟨0, rfl⟩ (P.input ((), ()))
    let (second, _) ← P.sendMessage ⟨0, rfl⟩ (P.input ((), ()))
    return (first.1.toList, second.1.toList))).run 0) = (([0, 0], [1, 1]), 2) := by
  rfl

/-- Zero length changes neither the application types nor the original message family. -/
example : NonInteractiveReduction (FiatShamirNARGString !p[] UInt8 0)
    (spec + canonicalFSOracle Unit !p[] UInt8 0) Unit Unit Unit Unit :=
  reduction.fiatShamirSalted 0 (pure #v[])

example : NonInteractiveArgument (spec + duplexSpongeOracle Unit UInt8) Unit Unit
    (DSFSTypedNARGString !p[] UInt8 0) :=
  (⟨proof.prover.toInteractiveProver, proof.verifier.toInteractiveVerifier⟩ :
    InteractiveProtocol.Core spec Unit Unit !p[]).duplexSpongeFiatShamir 0 (pure #v[])

/-- The upstream unsalted compiler and salt-bearing compiler coexist in one import closure. -/
example : NonInteractiveReduction ((!p[] : ProtocolSpec 0).Messages)
    (spec + fsVerifierMessageOracle Unit !p[]) Unit Unit Unit Unit :=
  reduction.fiatShamir

end CanonicalParameters


namespace SRSaltContext

open OracleComp OracleSpec ProtocolSpec

abbrev protocol : ProtocolSpec 1 := ⟨!v[.V_to_P], !v[Bool]⟩

/-- Distinct salts address distinct challenge entries for the same original statement. -/
def table : QueryImpl (srVerifierMessageOracle (Bool × Bool) protocol) Id where
  toFun | ⟨⟨⟨0, _⟩, _⟩, ((_, salt), _)⟩ => salt

def impl : QueryImpl []ₒ
    (StateT (QueryImpl (srVerifierMessageOracle (Bool × Bool) protocol) Id) ProbComp) where
  toFun q := nomatch q

def challengeVerifier : Verifier []ₒ Bool Bool protocol where
  verify _ tr := pure (tr 0)

def statementVerifier : Verifier []ₒ Bool Bool protocol where
  verify x _ := pure x

/-- Salt is a separate extractor input, not part of the statement or input relation. -/
def extractor : Extractor.StateRestoration []ₒ Bool Bool Unit protocol (Salt := Bool) :=
  fun _ salt _ _ _ _ => pure salt

-- Changing only the salt changes the verifier message. Input validity still tests `false`.
example (salt : Bool) :
    Verifier.StateRestoration.soundnessFailureProb (Salt := Bool) (pure table) impl
      {true} {true} challengeVerifier
      (pure ((false, salt), default)) = if salt then 1 else 0 := by
  change Pr{let result ← pure (false, some salt)}[
    match result with
    | (x, some b) => b ∈ ({true} : Set Bool) ∧ x ∉ ({true} : Set Bool)
    | _ => False] = _
  cases salt <;> simp


-- The verifier receives `true` even when the salt is `false`; extraction receives the salt.
example (salt : Bool) :
    Verifier.StateRestoration.knowledgeSoundnessFailureProb (Salt := Bool) (pure table) impl
      extractor {(_x, w) | w = true} {(b, _) | b = true}
      statementVerifier (pure ((true, salt), default, ())) = if salt then 0 else 1 := by
  change Pr{let result ← pure (true, some salt, some true, ())}[
    relationKSFailEvent {p : Bool × Bool | p.2 = true}
      {p : Bool × Unit | p.1 = true} result] = _
  cases salt <;> simp [relationKSFailEvent]


end SRSaltContext

namespace FSExtractorRuntime

open OracleComp OracleSpec ProtocolSpec

abbrev ambient : OracleSpec Unit := Unit →ₒ Nat
abbrev protocol : ProtocolSpec 1 := ⟨fun _ => .V_to_P, fun _ => Bool⟩
abbrev fsOracle := fsVerifierMessageOracle (Bool × Bool) protocol

instance : VCVCompatible Bool where

instance : ∀ i, VCVCompatible (protocol.Challenge i) := fun _ =>
  inferInstanceAs (VCVCompatible Bool)

instance : ∀ i, DecidableEq (protocol.Message i) := by
  rintro ⟨_, h⟩
  cases h

/-- The delegated extractor checks the salt and both forwarded logs, then queries the ambient
oracle. Its witness depends on the reconstructed verifier challenge. -/
def srExtractor : Extractor.StateRestoration ambient Bool Nat Unit protocol (Salt := Bool) :=
  fun x salt _ tr logP logV => do
    let answer : Nat ← liftM ((unifSpec + ambient).query (.inr ()))
    let challenge : Bool := tr.challenges ⟨0, rfl⟩
    if x && salt && logP.length == 1 &&
        decide (logP.fst = [⟨(), 7⟩]) && logP.snd.isEmpty &&
        decide (logV = [⟨(), 9⟩]) then
      pure (answer + if challenge then 1 else 0)
    else failure

def proverLog : QueryLog (ambient + fsOracle) :=
  QueryLog.inl [⟨(), 7⟩]

def verifierLog (challenge : Bool) : QueryLog (ambient + fsOracle) :=
  QueryLog.inr [canonChalEntry (true, true) (default : protocol.Messages) 0 rfl challenge] ++
    QueryLog.inl [⟨(), 9⟩]

def privateImpl : QueryImpl unifSpec (StateT Nat Id) where
  toFun _ count := (⟨0, Nat.zero_lt_succ _⟩, count + 1000)

def ambientImpl : QueryImpl ambient (StateT Nat Id) where
  toFun _ count := (42, count + 1)

def challengeImpl : QueryImpl fsOracle (StateT Nat Id) where
  toFun _ count := (false, count + 100)

def impl : QueryImpl (unifSpec + (ambient + fsOracle)) (StateT Nat Id) :=
  QueryImpl.addLift privateImpl
    (QueryImpl.addLift ambientImpl challengeImpl :
      QueryImpl (ambient + fsOracle) (StateT Nat Id))

/- The FS wrapper reconstructs both challenge answers from the verifier log, forwards the
original prover and ambient verifier logs, and routes the extractor's ambient query exactly once.
The oracle handlers assign different state increments to detect a query sent to the wrong slot. -/
def checkRuntime : IO Unit := do
  let proof : FSSaltedNARGString protocol Bool := (true, default)
  let run (challenge : Bool) := Id.run ((simulateQ impl
    (CanonicalFS.fsSRDelegatingNARGExtractor srExtractor true proof proverLog
      (verifierLog challenge)).run).run 0)
  unless run false == (some 42, 1) && run true == (some 43, 1) do
    throw (IO.userError "FS extractor returned wrong witness or query count")

end FSExtractorRuntime

def main : IO Unit := FSExtractorRuntime.checkRuntime
