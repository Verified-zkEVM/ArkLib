/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/

import ArkLib.Interactive.Oracle.Verifier

/-! Query-only decisions and agreement of embedded and virtual output oracles. -/

open PFunctor PFunctor.FreeM Interactive Interaction Interactive.Oracle
open OracleComp

namespace Interactive.OracleTests

/-- The one function oracle, at the only index. -/
abbrev functionSlot (_ : PUnit) : OracleBundle :=
  OracleBundle.of (Nat → Nat) OracleInterface.instFunction

@[instance_reducible] def functions : OracleBundle := OracleBundle.indexed functionSlot

def doubled : OracleMap functions functions where
  f x _ n := 2 * x ⟨⟩ n
  impl.toFun q := do
    let n : Nat ← liftM (functions.spec.query q)
    pure (2 * n)
  law x q := by
    simp only [simulateQ_bind, simulateQ_pure]
    rfl

def embedded := OracleMap.reindex functionSlot (fun _ : PUnit => PUnit.unit)

example : simulateQ (functions.answer (fun _ n => n + 5))
    (embedded.impl ⟨⟨⟩, (3 : Nat)⟩) = (8 : Nat) := rfl

example : simulateQ (functions.answer (fun _ n => n + 5))
    ((doubled.comp embedded).impl ⟨⟨⟩, (3 : Nat)⟩) = (16 : Nat) := rfl

/-- The empty indexed input bundle, with its index in `Type 0`. -/
@[instance_reducible] def emptyFamily : OracleBundle :=
  OracleBundle.ofIndexed (fun i : PEmpty => PEmpty.elim i) fun i => i.elim

@[instance_reducible] def tree : OracleProtocol :=
  .liftBind (.oracle (Nat → Nat) OracleInterface.instFunction) (fun _ => .pure ⟨⟩)

def first : OracleTranscript tree := ⟨fun n => n + 5, ⟨⟩⟩
def second : OracleTranscript tree := ⟨fun n => 2 * n, ⟨⟩⟩

example : first.path = second.path := rfl
example : toView tree first = toView tree second := rfl

/-- The decision can name an evaluation query but receives no function payload. -/
def queryDecision : OracleVerifier emptySpec0 tree Unit Nat emptyFamily
    functions where
  decide _ v := by
    rcases v with ⟨⟨⟩, ⟨⟩⟩
    change OptionT (OracleComp (emptySpec0 + (pathBundle emptyFamily tree ⟨⟨⟩, ⟨⟩⟩).spec)) Nat
    exact do
      let n : Nat ← pathLift emptySpec0 emptyFamily (protocol := tree) ⟨⟨⟩, ⟨⟩⟩ (.inl (3 : Nat))
      pure n
  outputMap _ v :=
    { f := fun x _ => x.2.1
      impl := ⟨fun q => liftM ((pathBundle emptyFamily tree v.path).spec.query (.inr (.inl q.2)))⟩
      law := fun _ _ => rfl }

example : oracleMessageImpl tree first (.inl (3 : Nat)) = (8 : Nat) := rfl
example : oracleMessageImpl tree second (.inl (3 : Nat)) = (6 : Nat) := rfl

run_cmd do
  let answer : Nat := simulateQ (functions.answer (fun _ n => n + 5))
    ((doubled.comp embedded).impl ⟨⟨⟩, (3 : Nat)⟩)
  unless answer == 16 do throwError "virtual routing disagrees with materialized output"

end Interactive.OracleTests

namespace Interactive.OracleTests

/-- The small oracle protocol with no rounds. -/
abbrev emptyTree : OracleProtocol := .pure ⟨⟩
/-- The oracle bundle of the protocol with no rounds and no input oracles: both parts are empty. -/
abbrev emptyBundle := pathBundle emptyFamily emptyTree ⟨⟩

/-- The empty pair of input data and path oracle messages. -/
def emptyData : emptyBundle.Data := (fun i => i.elim, ())

/-- The prefix can return a statement obtained from an ambient query. -/
def ambientPrefix : OracleVerifier (Unit →ₒ Bool) emptyTree Unit Bool
    emptyFamily emptyFamily where
  decide _ v := by
    cases v
    change OptionT (OracleComp ((Unit →ₒ Bool) + emptyBundle.spec)) Bool
    exact do
      let bit : Bool ← liftM (((Unit →ₒ Bool) + emptyBundle.spec).query (.inl ()))
      pure bit
  outputMap _ _ :=
    { f := fun _ i => i.elim
      impl := ⟨fun q => q.1.elim⟩
      law := fun _ q => q.1.elim }

/-- The suffix can lawfully expose its input statement as a constant oracle. -/
def constantSuffix : OracleVerifier (Unit →ₒ Bool) emptyTree Bool Unit
    emptyFamily functions where
  decide _ _ := pure ()
  outputMap bit _ :=
    { f := fun _ _ _ => if bit then 1 else 0
      impl := ⟨fun _ => pure (if bit then (1 : Nat) else (0 : Nat))⟩
      law := fun _ _ => rfl }

/-- With no bundle data or public moves, one output map cannot expose both ambient answers. -/
example (output : OracleMap emptyBundle functions) :
    ¬ ∀ bit, output.f emptyData ⟨⟩ 0 =
      ((constantSuffix.outputMap bit ⟨⟩).f emptyData) ⟨⟩ 0 := by
  intro h
  have h₀ := h false
  have h₁ := h true
  change output.f emptyData ⟨⟩ 0 = 0 at h₀
  change output.f emptyData ⟨⟩ 0 = 1 at h₁
  exact Nat.zero_ne_one (h₀.symm.trans h₁)

end Interactive.OracleTests

run_cmd do
  for decl in [``Interactive.plain_challenge_shape,
      ``Interactive.oracle_payload_shape, ``Interactive.Reduction.run,
      ``Interactive.OracleMap.comp, ``Interactive.OracleMap.simulate_eq,
      ``Interactive.oracleMessageBundle_split_append,
      ``Interactive.oracleMessageBundle_append_split,
      ``Interactive.oracleMessages_append, ``Interactive.oracleMessageImpl_append,
      ``Interactive.OracleVerifier.run] do
    for ax in ← Lean.collectAxioms decl do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax} in {decl}"
