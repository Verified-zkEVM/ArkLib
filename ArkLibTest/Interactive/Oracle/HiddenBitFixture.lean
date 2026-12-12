/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/

import ArkLib.Interactive.Oracle.LoggedExecution
import ArkLib.Interactive.Oracle.Routing
import VCVio.OracleComp.StatefulOracle.Basic

/-! # The hidden-bit runtime fixture

The runtime samples a hidden bit once at setup. The prover may query the runtime through its own
oracle `bitRequests`: the request `false` answers a dummy `false`, the request `true` reveals the
hidden bit, and each request increments a count. The prefix receives a `Unit` challenge; its
decision reads the input oracle once, which holds `false`, and exports the input. The suffix
receives a public guess and then a reveal challenge, which the runtime answers with the hidden
bit. The suffix decision reads the export as a pad and claims `revealed ^^ pad`; its output data
is `guess ^^ pad`. In the charged runtime history a reveal, by request or by challenge, costs 3,
a dummy request costs 1 and the `Unit` challenge costs nothing.

An oracle verifier queries only its input and message oracles, so the hidden bit reaches the
suffix decision as the public reveal challenge, drawn after the guess. The runtime keeps the bit
in its state, and only the prover can query it before the reveal. -/

open PFunctor PFunctor.FreeM Interactive Interaction Interaction.TwoParty.Lens
  OracleComp OracleSpec

namespace Interactive.HiddenBitFixture

/-- The prover's requests to the runtime: `false` requests a dummy answer; `true` reveals the
hidden bit. -/
abbrev bitRequests : OracleSpec Bool := Bool →ₒ Bool

/-- One bit-valued oracle slot, used for the input and the exports. -/
@[instance_reducible] def bits : OracleBundle :=
  OracleBundle.ofIndexed (fun _ : Unit => Bool) fun _ => OracleInterface.instDefault

/-- The input slot holds `false`. -/
def falseData : ∀ _ : Unit, Bool := fun _ => false

/-- The verifier sends a `Unit` challenge. -/
@[instance_reducible] def bitFirst : OracleProtocolSpec :=
  .liftBind (.challenge Unit) (fun _ => .pure ⟨⟩)

/-- The prover sends a public guess, then the verifier sends the reveal challenge. -/
@[instance_reducible] def bitSecond : OracleProtocolSpec :=
  .liftBind (.message Bool) (fun _ => .liftBind (.challenge Bool) (fun _ => .pure ⟨⟩))

/-- The `Unit` challenge, then the guess and the reveal challenge. -/
abbrev bitCombined : OracleProtocolSpec := bitFirst.append (fun _ => bitSecond)

/-- The bundle of the prefix decision. -/
abbrev firstBundle :=
  pathBundle bits bitFirst (Generic.Transcript.path (⟨⟨⟩, ⟨⟩⟩ : ViewTranscript bitFirst))

/-- The prefix decision reads its input once and ignores the answer; the prefix exports its
input. -/
def bitPrefix : OracleVerifier bitFirst Unit Unit bits bits where
  verify _ v := by
    rcases v with ⟨⟨⟩, ⟨⟩⟩
    change OptionT (OracleComp firstBundle.spec) Unit
    exact do
      let _ : Bool ← liftM (firstBundle.spec.query (.inl ⟨(), ()⟩))
      pure ()
  outputMap _ _ := OracleMap.fst _ _

/-- The path of the suffix after `guess`. -/
abbrev secondPath (guess : Bool) : Path bitSecond := ⟨guess, ⟨⟩, ⟨⟩⟩

/-- The bundle of the suffix decision after `guess`. -/
abbrev secondBundle (guess : Bool) := pathBundle bits bitSecond (secondPath guess)

/-- Export `guess ^^ pad`, reading the pad from the exported input. -/
def xorMap (guess : Bool) : OracleMap (secondBundle guess) bits where
  f x _ := guess ^^ (show Bool from x.1 ())
  impl.toFun _ := do
    let pad : Bool ← (OracleMap.fst bits (oracleMessageBundle bitSecond (secondPath guess))).impl
      ⟨(), ()⟩
    pure (guess ^^ pad)
  law _ _ := rfl

/-- The suffix decision reads the pad and claims `revealed ^^ pad` for the revealed bit of its
view. -/
def bitSuffix : OracleVerifier bitSecond Unit Bool bits bits where
  verify _ v := by
    rcases v with ⟨guess, revealed, ⟨⟩⟩
    change OptionT (OracleComp (secondBundle guess).spec) Bool
    exact do
      let pad : Bool ← liftM ((secondBundle guess).spec.query (.inl ⟨(), ()⟩))
      pure ((show Bool from revealed) ^^ pad)
  outputMap _ v := by
    rcases v with ⟨guess, _, ⟨⟩⟩
    exact xorMap guess

/-- The composite output map is the suffix output map after `suffixRoute`. -/
def bitCompatible : OracleVerifier.OutputCompatibility bitPrefix (fun _ => bitSuffix) where
  outputMap stmt v :=
    (bitSuffix.outputMap () (Generic.Transcript.split bitFirst (fun _ => bitSecond) v).2).comp
      (OracleVerifier.suffixRoute bitPrefix stmt v)
  agrees _ _ _ _ _ := rfl

/-- The composed hidden-bit verifier. -/
def bitVerifier := bitPrefix.append (fun _ => bitSuffix) bitCompatible

/-- A prover that commits to `guess` without querying, keeping `secret` as private output. -/
def guessProver (guess : Bool) (secret : Nat) :
    OracleProverStrategy bitRequests bitCombined (fun _ => Nat) :=
  Generic.ProverStrategy.append (s₂ := fun _ => bitSecond) (pure fun _ => pure secret)
    (fun _ memory => pure (pure ⟨guess, pure fun _ => pure memory⟩))

/-- A prover that reveals the hidden bit in the seam slot, between the `Unit` challenge and its
guess, and sends it. -/
def informedProver (secret : Nat) :
    OracleProverStrategy bitRequests bitCombined (fun _ => Nat) :=
  Generic.ProverStrategy.append (s₂ := fun _ => bitSecond) (pure fun _ => pure secret)
    (fun _ memory => do
      let hidden : Bool ← liftM (bitRequests.query true)
      pure (pure ⟨hidden, pure fun _ => pure memory⟩))

/-- The `Unit` challenge is `()`, and the reveal challenge is `hidden`. -/
def bitChallenges (hidden : Bool) : QueryImpl (challengeSpec oracleRoles bitCombined) Id where
  toFun
  | ⟨.inl _, _⟩ => pure ()
  | ⟨.inr ⟨_, .inl _⟩, h⟩ => nomatch h
  | ⟨.inr ⟨_, .inr ⟨_, .inl _⟩⟩, _⟩ => pure hidden
  | ⟨.inr ⟨_, .inr ⟨_, .inr ⟨_, n⟩⟩⟩, _⟩ => n.elim

/-- The full query and challenge surface of the hidden-bit runtime. -/
abbrev bitFull := bitRequests + challengeSpec oracleRoles bitCombined

/-- Setup samples the hidden bit; each prover request increments the count. The reveal challenge
answers the hidden bit, and challenges leave the state alone. -/
abbrev bitRuntime : StatefulOracle coinSpec bitFull where
  State := Bool × Nat
  init := do
    let hidden : Bool ← liftM (coinSpec.query ())
    pure (hidden, 0)
  impl := ⟨fun
    | .inl request => fun state =>
      pure (if request then state.1 else false, (state.1, state.2 + 1))
    | .inr c => fun state => pure (bitChallenges state.1 c, state)⟩

/-- The charge of one query of the runtime history: 3 for a reveal request or the reveal
challenge, 1 for a dummy request, nothing for the `Unit` challenge. -/
def entryCharge : bitFull.Domain → Nat
  | .inl request => if request then 3 else 1
  | .inr ⟨.inl _, _⟩ => 0
  | .inr ⟨.inr _, _⟩ => 3

/-- Charge a runtime history query by query with `entryCharge`. -/
def bitCharge (history : QueryLog bitFull) : Nat :=
  (history.map fun entry => entryCharge entry.1).sum

/-- The `Unit` challenge query in the surface trace. -/
def challengeEntry : bitFull.Domain := .inr ⟨.inl ⟨⟩, rfl⟩

/-- The reveal challenge query in the surface trace, after the guess `guess`. -/
def revealEntry (guess : Bool) : bitFull.Domain := .inr ⟨.inr ⟨(), .inr ⟨guess, .inl ⟨⟩⟩⟩, rfl⟩

end Interactive.HiddenBitFixture
