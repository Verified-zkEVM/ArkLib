/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/

import ArkLib.Interactive.BCS.Reduction

/-!
# Earlier verifier effects in interactive BCS

## Main definitions

* `sequential` puts a writing check before a reading check.
* `world` starts with a zero bit and sets it on the first write.

## Main statements

* `unstable` rules out the stability certificate for the second check.

## Implementation notes

Two distinct positions must contain the same bit. The source requires them to differ, so
an accepting record always represents a false statement. The prover makes no world calls.
The first verifier changes the state seen by the second.

## References

* [ChiesaYogev2024, Lemma 24.3.2]

Parts of this file were produced with Claude (Anthropic) and Codex (OpenAI).
-/

namespace Interactive.BCS.Tests.Mutable

open Interaction PFunctor FreeM Interaction.TwoParty.Lens OracleComp OracleSpec
open scoped ENNReal

/-- Two names for the same bit. -/
abbrev bit : OracleInterface Bool where
  Query := Bool
  spec := Bool →ₒ Bool
  answer b _ := b

/-- False reads the bit and true sets it. -/
abbrev memory : OracleSpec Bool := Bool →ₒ Bool

/-- A writer checks equality. A reader also accepts if the stored bit is true. -/
abbrev scheme (write : Bool) : FunctionalCommitment memory Bool bit where
  PP := Unit
  Cm := Bool
  Aux := Unit
  setup := pure ()
  commit _ b := pure (b, ())
  openProtocolSpec _ := .done
  prover _ _ _ _ _ _ := pure ⟨⟩
  verifier _ := ⟨fun x _ => OptionT.mk do
    let b ← QueryImpl.id' memory write
    return if BEq.beq (α := Bool) x.2.1 x.2.2 || (!write && b) then some ⟨⟩ else none⟩

/-- Package the verifier and its fixed public parameter. -/
abbrev slot (write : Bool) : Slot memory bit :=
  ⟨scheme write, (), inferInstanceAs (DecidableEq Bool)⟩

/-- The first message is read only to force an honest check. -/
abbrev source : OracleProtocolSpec := .oracle Bool bit (.oracle Bool bit .done)

/-- The decision requires different answers from the second oracle. -/
def unequal : OracleVerifier source Unit Unit .empty .empty where
  verify _ v := match v with
    | ⟨(), (), ⟨⟩⟩ =>
      let spec := (pathBundle .empty source ⟨(), (), ⟨⟩⟩).spec
      OptionT.mk do
        let _ ← (liftM (spec.query (.inr (.inl false))) : OracleComp spec Bool)
        let a ← (liftM (spec.query (.inr (.inr (.inl false)))) : OracleComp spec Bool)
        let b ← (liftM (spec.query (.inr (.inr (.inl true)))) : OracleComp spec Bool)
        return if a != b then some () else none
  outputMap _ _ := OracleMap.toEmpty _

-- Every possible source transcript rejects.
example (a b : Bool) : unequal.verifyWith () ⟨(), (), ⟨⟩⟩ ((), a, b, ()) = none := by
  cases b <;> rfl

/-- A writer precedes a reader. -/
abbrev sequential : Schemes memory source := (slot true, slot false, ⟨⟩)

/-- The adversary claims distinct answers and publishes false. -/
abbrev lie : Claim bit := ⟨[false, true], fun i => i.val == 1⟩

/-- Both openings have empty transcripts. -/
abbrev wire : Transcript (protocol sequential) :=
  ⟨false, false, (⟨[false], fun _ => false⟩, lie, ()), ⟨⟩⟩

/-- Return the old bit and apply the command. -/
def step (write state : Bool) : Bool × Bool := (state, state || write)

/-- Mutable state for the stability condition. -/
abbrev world : StatefulOracle unifSpec memory :=
  .mk Bool (pure false) ⟨fun q s => pure (step q s)⟩

/-- Replay one or both checks from the initial state. -/
def run (act : OracleComp memory (Option Unit)) : Bool × List Bool :=
  let (result, log) := (simulateQ (⟨step⟩ : QueryImpl memory (StateM Bool))
    act.withQueryLog).run' false
  (result.isSome, log.map (·.1))

/-- Convert a batch verdict to a unit option. -/
def alone (write : Bool) (claim : Claim bit)
    (tr : Transcript ((scheme write).sequentialBatch.openProtocolSpec claim.1)) :
    OracleComp memory (Option Unit) := do
  let z ← (((scheme write).sequentialBatch.verifier claim.1).verify ((), false, claim.2) tr).run
  return z.map fun _ => ()

/-- Check the true first claim and then the false second claim. -/
def together := ((verifier sequential unequal).verify ((), ()) wire).run

/-- info: [(true, [true]), (false, [false, false]), (true, [true, false, false])] -/
#guard_msgs in
#eval [run (alone true ⟨[false], fun _ => false⟩ ⟨⟩), run (alone false lie ⟨⟩), run together]

/-- A single false answer fails when checking a writer from any state, or a reader from zero. -/
theorem isolated (write state cm ans q : Bool) (hs : state = false ∨ write = true)
    (hne : cm ≠ ans) :
    (simulateQ (⟨step⟩ : QueryImpl memory (StateM Bool))
      (((scheme write).verifier q).verify ((), cm, ans) ⟨⟩).run).run state =
        (none, state || write) := by
  cases write <;> cases state <;> cases cm <;> cases ans <;> simp_all <;> rfl

/-- A single write changes the acceptance probability from zero to one. -/
theorem unstable : ¬ Stable world ⟨Bool, bit, slot false⟩ := by
  intro h
  let before : OracleComp memory Unit := do
    let _ ← QueryImpl.id' memory true
    pure ()
  have heq := h false before false lie ⟨⟩
  change Pr{let z ← (pure (some PUnit.unit) : ProbComp (Option PUnit))}[z.isSome] =
    Pr{let z ← (pure none : ProbComp (Option PUnit))}[z.isSome] at heq
  simp at heq

end Interactive.BCS.Tests.Mutable
