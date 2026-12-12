/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/

import ArkLib.Interactive.Execution

/-! Acceptance examples for protocol spec independence, recorded challenges and terminal effects. -/

open PFunctor PFunctor.FreeM Interactive Interaction Interaction.TwoParty.Lens

namespace Interactive.Tests

def done : ProtocolSpec := .pure ⟨⟩
def coin : ProtocolSpec := .liftBind (.challenge Bool) (fun _ => done)

example : Generic.Transcript.path (roles := plainRoles) (s := coin) ⟨true, ⟨⟩⟩ =
    Generic.Transcript.path (roles := plainRoles) (s := coin) ⟨false, ⟨⟩⟩ := rfl

def branching : ProtocolSpec :=
  .liftBind (.message Bool) (fun (b : Bool) => if b = true then coin else done)

example : Generic.Transcript.path (roles := plainRoles) (s := branching) ⟨false, ⟨⟩⟩ ≠
    Generic.Transcript.path (roles := plainRoles) (s := branching) ⟨true, ⟨true, ⟨⟩⟩⟩ := by
  intro h
  have := congrArg Sigma.fst h
  exact Bool.false_ne_true this

def echo : Focal plainRoles Id coin (fun _ => Bool) := fun b => b

def trueCoin : Counterpart plainRoles Id coin (fun _ => PUnit) := ⟨true, ⟨⟩⟩
def falseCoin : Counterpart plainRoles Id coin (fun _ => PUnit) := ⟨false, ⟨⟩⟩

example : (Interaction.TwoParty.Lens.run (OutC := fun _ => PUnit) coin echo trueCoin).2.1 =
    true := by
  rfl

example : (Interaction.TwoParty.Lens.run (OutC := fun _ => PUnit) coin echo falseCoin).2.1 =
    false := by
  rfl

/-- A stored challenge draw that always fails. -/
def failingDraw : (c : ChallengeNode plainRoles coin) → Option (challengeSpec plainRoles coin c) :=
  fun _ => none

def optionEcho : Focal plainRoles Option coin (fun _ => Bool) := some fun b => some b

/-- Executing the converted sampler runs the failing draw. -/
example : Interaction.TwoParty.Lens.run (OutC := fun _ => PUnit) coin optionEcho
    (publicCoinSampler plainRoles coin failingDraw).toCounterpart = none := rfl

run_cmd do
  unless (Interaction.TwoParty.Lens.run (OutC := fun _ => PUnit) coin optionEcho
      (sampler plainRoles coin failingDraw)).isNone do
    throwError "the runner's sampler did not execute its draw"

def leaf : Focal plainRoles (StateM Nat) done (fun _ => Nat) := do
  modify (· + 1)
  get

def leafSampler : Counterpart plainRoles (StateM Nat) done (fun _ => PUnit) := pure ⟨⟩

example : (Interaction.TwoParty.Lens.run (OutC := fun _ => PUnit) done leaf leafSampler).run 0 =
    (⟨⟨⟩, 1, ⟨⟩⟩, 1) := by
  rfl

run_cmd do
  unless ((Interaction.TwoParty.Lens.run (OutC := fun _ => PUnit)
    done leaf leafSampler).run 0).2 == 1 do
    throwError "the zero-round leaf must execute exactly once"

/-- The second challenge of two appended coins is the suffix coin's only challenge. -/
def secondChallenge : ChallengeNode plainRoles (coin.append fun _ => coin) :=
  ⟨.inr ⟨⟨⟩, .inl ⟨⟩⟩, rfl⟩

example : ChallengeNode.appendEquiv plainRoles coin (fun _ => coin) ⟨.inl ⟨⟩, rfl⟩ =
    .inl ⟨.inl ⟨⟩, rfl⟩ := rfl

example : ChallengeNode.appendEquiv plainRoles coin (fun _ => coin) secondChallenge =
    .inr ⟨⟨⟨⟩, ⟨⟩⟩, ⟨.inl ⟨⟩, rfl⟩⟩ := rfl

example : (ChallengeNode.appendEquiv plainRoles coin (fun _ => coin)).symm
    (.inr ⟨⟨⟨⟩, ⟨⟩⟩, ⟨.inl ⟨⟩, rfl⟩⟩) = secondChallenge := rfl

run_cmd do
  unless (ChallengeNode.appendEquiv plainRoles coin (fun _ => coin) secondChallenge).isRight do
    throwError "the second challenge of two coins must belong to the suffix"

end Interactive.Tests

run_cmd do
  for decl in [``Interactive.toCounterpart_publicCoinSampler,
      ``Interactive.toCounterpart_publicCoinOracleSampler,
      ``Interactive.Node.appendJoin_appendSplit,
      ``Interactive.Node.appendSplit_appendJoin,
      ``Interactive.Node.position_appendEquiv,
      ``Interactive.ChallengeNode.appendEquiv] do
    for ax in ← Lean.collectAxioms decl do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax} in {decl}"
