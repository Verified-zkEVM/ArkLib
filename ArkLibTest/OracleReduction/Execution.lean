/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
import ArkLib.OracleReduction.Execution

/-!
# Execution of plain and oracle reductions

These tests distinguish prover and verifier outputs, check rejection and track the position
on a private coin tape across the prover's steps.
-/

open OracleComp OracleSpec ProtocolSpec

namespace OracleReduction.ExecutionTests

/-- A message, a challenge, then a second message. -/
def twoWay : ProtocolSpec 3 := ⟨!v[.P_to_V, .V_to_P, .P_to_V], !v[Nat, Bool, Nat]⟩

/-- A legacy prover with a counter state. Its outputs differ from the verifier's. -/
def counterProver : Prover []ₒ Nat Nat Nat Nat twoWay where
  PrvState _ := Nat
  input sw := sw.1 + sw.2
  sendMessage
    | ⟨0, _⟩ => fun st => pure (st, st + 1)
    | ⟨1, h⟩ => nomatch h
    | ⟨2, _⟩ => fun st => pure (st * 10, st)
  receiveChallenge
    | ⟨0, h⟩ => nomatch h
    | ⟨1, _⟩ => fun st => pure (fun b => bif (show Bool from b) then st else 0)
    | ⟨2, h⟩ => nomatch h
  output st := pure (st, st + 100)

/-- A legacy verifier that accepts when the challenge is `true` and adds the last message. -/
def lastIfTrue : Verifier []ₒ Nat Nat twoWay where
  verify stmt tr := bif (show Bool from tr 1) then pure (stmt + show Nat from tr 2) else failure

def counterReduction : Reduction []ₒ Nat Nat Nat Nat twoWay :=
  ⟨counterProver, lastIfTrue⟩

/-- Constant legacy challenges. -/
def constChallenge (b : Bool) : (i : twoWay.ChallengeIdx) → twoWay.Challenge i
  | ⟨⟨0, _⟩, h⟩ => nomatch h
  | ⟨⟨1, _⟩, _⟩ => show Bool from b
  | ⟨⟨2, _⟩, h⟩ => nomatch h

/-- Answer legacy challenge queries with a constant, in `Id`. -/
def legacyAnswers (b : Bool) : QueryImpl ([]ₒ + [twoWay.Challenge]ₒ) Id :=
  QueryImpl.add ⟨fun q => q.elim⟩ ⟨fun q => constChallenge b q.1⟩

private abbrev RunResult (StmtOut : Type) :=
  Option ((twoWay.FullTranscript × StmtOut × Nat) × StmtOut)

/-- Keep the last message and both parties' outputs. -/
def outputs (r : RunResult Nat) : Option (Nat × (Nat × Nat) × Nat) :=
  r.map fun x => (show Nat from x.1.1 2, x.1.2, x.2)

/-- An accepting run keeps the prover's output `(6, 106)` and the verifier's output `2 + 60`. -/
example : outputs (simulateQ (legacyAnswers true) (counterReduction.run 2 3).run) =
    some (60, (6, 106), 62) := by
  decide

/-- A rejecting run is the outcome `none`. -/
example : outputs (simulateQ (legacyAnswers false) (counterReduction.run 2 3).run) = none := by
  decide

/-- A test prover that draws private coins in both message rounds, while preparing the challenge
continuation, and at output. The final message's sample space depends on the accumulated state. -/
private def stagedCoins : Prover (unifSpec + []ₒ) Nat Nat Nat Nat twoWay where
  PrvState _ := Nat
  input sw := sw.1 + sw.2
  sendMessage
    | ⟨0, _⟩ => fun st => do
      let draw ← (unifSpec + []ₒ).query (.inl 1)
      pure (draw.val, st + draw.val)
    | ⟨1, h⟩ => nomatch h
    | ⟨2, _⟩ => fun st => do
      let draw ← (unifSpec + []ₒ).query (.inl (st + 4))
      pure (st + draw.val, st + draw.val)
  receiveChallenge
    | ⟨0, h⟩ => nomatch h
    | ⟨1, _⟩ => fun st => do
      let draw ← (unifSpec + []ₒ).query (.inl 1)
      pure fun b => bif (show Bool from b) then st + draw.val else st
    | ⟨2, h⟩ => nomatch h
  output st := do
    let draw ← (unifSpec + []ₒ).query (.inl st)
    pure (st, draw.val)

private def indexTape : OracleComp.CoinTape :=
  fun k n => ⟨k % (n + 1), Nat.mod_lt _ (Nat.succ_pos n)⟩

example :
    let result := simulateQ (legacyAnswers true) ((stagedCoins.fixTape indexTape).run 0 0)
    ((show Nat from result.1 0), (show Nat from result.1 2), result.2) = (0, 3, 3, 3) := by
  decide

namespace Oracle

instance twoWayOracles : ∀ i, OracleInterface (twoWay.Message i) :=
  fun _ => OracleInterface.instDefault

/-- One input oracle statement. -/
abbrev InStmt : Unit → Type := fun _ => Nat

instance : ∀ i, OracleInterface (InStmt i) := fun _ => OracleInterface.instDefault

/-- One virtual output oracle. -/
abbrev OutSum : Unit → Type := fun _ => Nat

instance : ∀ i, OracleInterface (OutSum i) := fun _ => OracleInterface.instDefault

/-- Forward the input oracle at `true` and the first message at `false`. -/
abbrev OutCopy : Bool → Type := fun _ => Nat

instance : ∀ i, OracleInterface (OutCopy i) := fun _ => OracleInterface.instDefault

instance : ∀ t, Inhabited (([]ₒ : OracleSpec PEmpty).Range t) := fun t => t.elim

/-- Read the input oracle and the last message, and accept with their sum
plus the statement when the challenge is `true`. -/
def decide (stmt : Nat) (ch : twoWay.Challenges) :
    OptionT (OracleComp ([]ₒ + ([InStmt]ₒ + [twoWay.Message]ₒ))) Nat := do
  let a ← OptionT.lift
    (query (spec := []ₒ + ([InStmt]ₒ + [twoWay.Message]ₒ)) (.inr (.inl ⟨(), ()⟩)))
  let b ← OptionT.lift
    (query (spec := []ₒ + ([InStmt]ₒ + [twoWay.Message]ₒ)) (.inr (.inr ⟨⟨2, rfl⟩, ()⟩)))
  bif (show Bool from ch ⟨1, rfl⟩) then pure (stmt + (show Nat from a) + (show Nat from b))
    else failure

/-- The output oracle adds the input oracle and both messages. -/
def sumVerifier : OracleVerifier []ₒ Nat InStmt Nat OutSum twoWay where
  verify := decide
  outputOracle := .inr {
    materializeOutput _ o msgs _ :=
      (show Nat from o ()) + (show Nat from msgs ⟨0, rfl⟩) + (show Nat from msgs ⟨2, rfl⟩)
    simulateOutputQuery _ := ⟨fun _ => do
      let a ← query (spec := []ₒ + ([InStmt]ₒ + [twoWay.Message]ₒ)) (.inr (.inl ⟨(), ()⟩))
      let b ← query (spec := []ₒ + ([InStmt]ₒ + [twoWay.Message]ₒ))
        (.inr (.inr ⟨⟨0, rfl⟩, ()⟩))
      let c ← query (spec := []ₒ + ([InStmt]ₒ + [twoWay.Message]ₒ))
        (.inr (.inr ⟨⟨2, rfl⟩, ()⟩))
      pure ((show Nat from a) + (show Nat from b) + (show Nat from c))⟩
    simulateOutputQuery_eq _ _ _ _ := rfl }

/-- Forward the input oracle and the first message. -/
def copyVerifier : OracleVerifier []ₒ Nat InStmt Nat OutCopy twoWay where
  verify := decide
  outputOracle := .inl {
    embed := ⟨fun b => bif b then .inl () else .inr ⟨0, rfl⟩, by
      intro a b h; cases a <;> cases b <;> simp_all⟩
    hEq := fun b => by cases b <;> rfl
    outputInterface_heq := fun b => by cases b <;> rfl }

/-- A legacy oracle prover with a counter state. Its output statement, oracle data and witness
differ from the verifier's outputs. -/
def counterProver {ιₛₒ : Type} (OStmtOut : ιₛₒ → Type)
    [∀ i, OracleInterface (OStmtOut i)] (out : Nat → ∀ i, OStmtOut i) :
    OracleProver []ₒ Nat InStmt Nat Nat OStmtOut Nat twoWay where
  PrvState _ := Nat
  input sw := sw.1.1 + (show Nat from sw.1.2 ()) + sw.2
  sendMessage
    | ⟨0, _⟩ => fun st => pure (st, st + 1)
    | ⟨1, h⟩ => nomatch h
    | ⟨2, _⟩ => fun st => pure (st * 10, st)
  receiveChallenge
    | ⟨0, h⟩ => nomatch h
    | ⟨1, _⟩ => fun st => pure (fun b => bif (show Bool from b) then st else 0)
    | ⟨2, h⟩ => nomatch h
  output st := pure ((st, out st), st + 100)

def sumReduction :
    OracleReduction []ₒ Nat InStmt Nat Nat OutSum Nat twoWay :=
  ⟨counterProver OutSum (fun st _ => st + 1), sumVerifier⟩

def copyReduction :
    OracleReduction []ₒ Nat InStmt Nat Nat OutCopy Nat twoWay :=
  ⟨counterProver OutCopy (fun st b => bif b then st else st + 1), copyVerifier⟩

/-- The input oracle holds `5`. -/
def five : ∀ i, InStmt i := fun _ => (5 : Nat)

/-- Keep the last message, both output statements and oracle data, and the prover's witness. -/
def sumOutputs (r : RunResult (Nat × ∀ i, OutSum i)) :
    Option (Nat × Nat × Nat × Nat × Nat × Nat) :=
  r.map fun x => (show Nat from x.1.1 2, x.1.2.1.1, x.1.2.1.2 (), x.1.2.2, x.2.1, x.2.2 ())

/-- Read both output statements, both pairs of oracle values and the prover's witness. -/
def copyOutputs (r : RunResult (Nat × ∀ i, OutCopy i)) :
    Option (Nat × (Nat × Nat) × Nat × Nat × (Nat × Nat)) :=
  r.map fun x => (x.1.2.1.1, (x.1.2.1.2 true, x.1.2.1.2 false), x.1.2.2, x.2.1,
    (x.2.2 true, x.2.2 false))

/-- With statement `2`, input oracle `5` and witness `3`, the prover sends `10` and `110`, then
outputs statement `11`, data `12` and witness `111`. The verifier accepts with
`2 + 5 + 110` and the virtual output `5 + 10 + 110`. -/
example : sumOutputs (simulateQ (legacyAnswers true) (sumReduction.run 2 five 3).run) =
    some (110, 11, 12, 111, 117, 125) := by
  decide

example : sumOutputs (simulateQ (legacyAnswers false) (sumReduction.run 2 five 3).run) = none := by
  decide

/-- The verifier forwards the input oracle `5` and the first message `10`. The prover returns
its own `(11, 12)`. -/
example : copyOutputs (simulateQ (legacyAnswers true) (copyReduction.run 2 five 3).run) =
    some (11, (11, 12), 111, 117, (5, 10)) := by
  decide

end Oracle

end OracleReduction.ExecutionTests
