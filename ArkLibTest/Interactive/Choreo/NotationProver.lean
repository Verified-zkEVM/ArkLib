/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/

import ArkLib.Interactive.Choreo.Notation
import ArkLibTest.Interactive.Choreo.Notation

/-!
# Tests for the prover lines of the protocol notation

Tests for the `prover runs` and `prover updates witness` lines and the `, witness w'` clause of
the `protocol` notation of `ArkLib.Interactive.Choreo.Notation`. The expansion tests use `rfl` to
compare scripts with their documented `Choreo` terms.

1. A `prover runs` line above a `prover sends` or `prover sends oracle` line, with and without a
   `witness` clause. A rejected script has a `prover runs` line without a line of the right kind
   below it, an unsupported pattern, or a later mention of a bound variable (also in a type or
   after a loop). Only binders count: `Bool` in `(b : Bool)` is free.
2. Stacks of two and three `prover runs` lines above a `prover sends` or `prover sends oracle`
   line. A later line of the stack reads the earlier variables and the input oracles, and a name
   may shadow an earlier one.
3. A standalone `prover updates witness := e` and `prover updates witness ← e` line: before a
   challenge, before the verifier's final queries, with a new witness type.
4. A stack above a `prover updates witness` line or an `output` line with a `witness` clause.
5. Rejected stacks: a stack without a `witness` clause on the `output` line below it, or with
   another line below it, a variable of the stack that a later line, the message type, the `using`
   interface, the output statement or the `oracles` clause mentions, stale capture inside a later
   private expression with an ambient variable in scope, a stale name in the type of a pattern, and
   a `prover updates witness` line at the end of a block.
6. Queries before private moves: `prover updates witness` (deterministic and monadic) and a
   `prover runs` stack above `output` move earlier queries into `Choreo.verifierRun` so `outputMap`
   replays them, while a bare `output ..., witness ...` leaves them in `Choreo.finish`.
7. Loop counters: rejecting witness collisions with an upward or downward `repeat` counter,
   rejecting a stale `prover runs` variable as a loop counter, and allowing the counter name in the
   loop tail.

## References

* `ArkLib.Interactive.Choreo.Notation`: the syntax under test.
-/

open Interactive Interactive.Choreo Interaction OracleComp
open scoped Interactive.Choreo.ProtocolNotation

namespace Choreo.NotationProverTests

open Choreo.NotationTests

/-! ### 1. A `prover runs` line above a `prover sends` line -/

section ProverRuns

local macro "stale_error " c:command : command =>
  `(
/-- error: `b` is bound by a `prover runs` line. Only the later `prover runs` lines of its stack and
the line right below the stack can use it. -/
  #guard_msgs (error, drop warning) in $c)

variable (b : ℕ) (k : PlainScript ℕ ℕ .done ℕ ℕ) (kF : PlainScript ℕ (Fin (b + 1)) .done ℕ ℕ)
  (kP : PlainScript ℕ (Fin (b + 1) × ℕ) .done ℕ ℕ)

/-- The plain protocol with two messages `ℕ`. -/
abbrev twoMsgSpec : ProtocolSpec := ProtocolSpec.message ℕ fun _ => oneMessageProtocolSpec

/-- A message from a `prover runs` line with a witness of a new type `ℕ × Bool`, as the raw
`Choreo.send`. -/
example : (protocol
    input t, witness w
    prover runs b ← ($ᵗ Bool : ProbComp Bool)
    prover sends a : ℕ := if b then w else t, witness (w, b)
    output a, witness (w.1 + 1, !w.2) : PlainScript ℕ ℕ oneMessageProtocolSpec ℕ (ℕ × Bool)) =
    fun t => Choreo.send ℕ (P' := fun _ => _)
      (fun w _ => (fun b => ⟨if b then w else t, (w, b)⟩) <$> ($ᵗ Bool : ProbComp Bool))
      fun a => Choreo.proverUpdate (fun w _ => pure (w.1 + 1, !w.2))
        (Choreo.finish (OracleMap.toEmpty _) (pure a)) := rfl

/-- Without a `witness` clause, the state after a message from a `prover runs` line is the state
before. -/
example : (protocol
    input t, witness w
    prover runs b ← ($ᵗ Bool : ProbComp Bool)
    prover sends a : ℕ := if b then w else t
    output a : PlainScript ℕ ℕ oneMessageProtocolSpec ℕ ℕ) =
    fun t => Choreo.send ℕ (P' := fun _ => _)
      (fun w _ => (fun b => ⟨if b then w else t, w⟩) <$> ($ᵗ Bool : ProbComp Bool))
      fun a => Choreo.finish (OracleMap.toEmpty _) (pure a) := rfl

/-- A `witness` clause without a `prover runs` line is `Choreo.send` with the pure message
`⟨e, w'⟩`. -/
example : (protocol
    input t, witness w
    prover sends a : ℕ := w + 1, witness (w, t)
    output a, witness (w.1 + w.2, w.2) : PlainScript ℕ ℕ oneMessageProtocolSpec ℕ (ℕ × ℕ)) =
    fun t => Choreo.send ℕ (P' := fun _ => _) (fun w _ => pure ⟨w + 1, (w, t)⟩) fun a =>
      Choreo.proverUpdate (fun w _ => pure (w.1 + w.2, w.2))
        (Choreo.finish (OracleMap.toEmpty _) (pure a)) := rfl

/-- An oracle message after a `prover runs` line that reads `f`, with a new witness type, as
`sendOracle`. -/
example : (protocol
    input t, oracles f : natSlot.bundle, witness w : ℕ
    prover runs r ← (fun b => if b then f t else w) <$> ($ᵗ Bool : ProbComp Bool)
    prover sends oracle g : ℕ → ℕ := fun z => f z + r, witness (w, r == w)
    verifier queries v : ℕ := g t
    output v, oracles g : OracleScript ℕ natSlot.bundle ℕ
      (OracleBundle.of (ℕ → ℕ) inferInstance) oneOracleProtocolSpec ℕ (ℕ × Bool)) =
    fun t => withInputOracles (In := natSlot.bundle) (P := ℕ) fun f =>
      Choreo.sendOracle (ℕ → ℕ) inferInstance
        (fun w data => let f := (OracleMap.weaken f).f data
          (fun r => (fun z => f z + r, (w, r == w))) <$>
            ((fun b => if b then f t else w) <$> ($ᵗ Bool : ProbComp Bool)))
        fun g => Choreo.finish (OracleMap.weaken g) (VerifierComp.query g t >>= fun v => pure v) :=
  rfl

/-- A deterministic update after an oracle message is `Choreo.sendOracle` with `pure`. -/
example : (protocol
    input t, oracles f : natSlot.bundle, witness w : ℕ
    prover sends oracle g : ℕ → ℕ := fun z => f z + w, witness (w, t)
    verifier queries v : ℕ := g t
    output v, oracles g : OracleScript ℕ natSlot.bundle ℕ
      (OracleBundle.of (ℕ → ℕ) inferInstance) oneOracleProtocolSpec ℕ (ℕ × ℕ)) =
    fun t => withInputOracles (In := natSlot.bundle) (P := ℕ) fun f =>
      Choreo.sendOracle (ℕ → ℕ) inferInstance
        (fun w data => let f := (OracleMap.weaken f).f data; pure (fun z => f z + w, (w, t)))
        fun g => Choreo.finish (OracleMap.weaken g) (VerifierComp.query g t >>= fun v => pure v) :=
  rfl

/-- Two `prover runs` lines, each with its own message. The message `m` reuses a variable name, and
the second line reads it. -/
example : (protocol
    input t, witness w
    prover runs (m, p') ← (fun b => (if b then w else t, w + 1)) <$> ($ᵗ Bool : ProbComp Bool)
    prover sends m : ℕ := m, witness p'
    prover runs (m, p') ← (fun b => (if b then m else t, (w, w + 1))) <$> ($ᵗ Bool)
    prover sends b : ℕ := m, witness p'
    output b : PlainScript ℕ ℕ twoMsgSpec ℕ (ℕ × ℕ)) = fun t =>
    Choreo.send ℕ (P' := fun _ => _)
      (fun w _ => (fun (m, p') => ⟨m, p'⟩) <$>
        ((fun b => (if b then w else t, w + 1)) <$> ($ᵗ Bool : ProbComp Bool)))
      fun m => Choreo.send ℕ (P' := fun _ => _)
        (fun w _ => (fun (m, p') => ⟨m, p'⟩) <$>
          ((fun b => (if b then m else t, (w, w + 1))) <$> ($ᵗ Bool)))
        fun b => Choreo.finish (OracleMap.toEmpty _) (pure b) := rfl

/-- error: a `prover runs` line must be followed by another `prover runs` line, a `prover sends`
line, a `prover updates witness` line or an `output` line with a `witness` clause -/
#guard_msgs (error, drop warning) in
def runsThenChallenge : PlainScript ℕ ℕ oneMessageProtocolSpec ℕ ℕ :=
  protocol
    input t, witness w
    prover runs b ← ($ᵗ Bool : ProbComp Bool)
    verifier sends challenge r : ℕ
    prover sends a : ℕ := w
    output a

/-- error: a `prover runs` line must be followed by another `prover runs` line, a `prover sends`
line, a `prover updates witness` line or an `output` line with a `witness` clause -/
#guard_msgs (error, drop warning) in
def runsThenOutput : PlainScript ℕ ℕ ProtocolSpec.done ℕ ℕ :=
  protocol
    input t, witness w
    prover runs b ← ($ᵗ Bool : ProbComp Bool)
    output t

stale_error def runStaleCheckAfter : PlainScript ℕ ℕ oneMessageProtocolSpec ℕ ℕ :=
  protocol
    input t, witness w
    prover runs b ← ($ᵗ Bool : ProbComp Bool)
    prover sends a : ℕ := if b then w else t
    verifier checks "stale" : b = true
    output a

stale_error def runStaleCheckBefore : PlainScript ℕ ℕ twoMsgSpec ℕ ℕ :=
  protocol
    input t, witness w
    prover runs b ← ($ᵗ Bool : ProbComp Bool)
    prover sends a : ℕ := if b then w else t
    verifier checks "stale" : b = true
    prover sends c : ℕ := a
    output c

stale_error def runStaleProver : PlainScript ℕ ℕ twoMsgSpec ℕ ℕ :=
  protocol
    input t, witness w
    prover runs b ← ($ᵗ Bool : ProbComp Bool)
    prover sends a : ℕ := if b then w else t
    prover sends c : ℕ := if b then a else t
    output c

stale_error def runStaleOutput : PlainScript ℕ ℕ oneMessageProtocolSpec ℕ Bool :=
  protocol
    input t, witness w
    prover runs b ← ($ᵗ Bool : ProbComp Bool)
    prover sends a : ℕ := if b then w else t
    output a, witness b

/-- error: `w` already names the witness. A value bound by a `prover runs` line cannot reuse the
name of an oracle or of the witness. -/
#guard_msgs (error, drop warning) in
def runReusesWitness : PlainScript ℕ ℕ oneMessageProtocolSpec ℕ ℕ :=
  protocol
    input t, witness w
    prover runs w ← ($ᵗ Bool : ProbComp Bool)
    prover sends a : ℕ := t
    output a

stale_error def runStaleAnnotation : PlainScript ℕ ℕ twoMsgSpec ℕ ℕ :=
  protocol
    input t, witness w
    prover runs b ← (pure w : ProbComp ℕ)
    prover sends a : ℕ := b
    prover runs (i : Fin (b + 1)) ← pure 0
    prover sends c : ℕ := a + i.val
    output c

/-- The prover sends a natural number followed by a Boolean. -/
abbrev natBoolSpec : ProtocolSpec := .message ℕ fun _ => .message Bool fun _ => .done

/-- Only the pattern binds: the type `Bool` of `(b : Bool)` is no variable of the pattern. -/
example : (protocol
    input t, witness w
    prover runs (b : Bool) ← ($ᵗ Bool : ProbComp Bool)
    prover sends a : ℕ := if b then w else t
    prover sends c : Bool := true
    output if c then a else 0 : PlainScript ℕ ℕ natBoolSpec ℕ ℕ) = (protocol
    input t, witness w
    prover runs b ← ($ᵗ Bool : ProbComp Bool)
    prover sends a : ℕ := if b then w else t
    prover sends c : Bool := true
    output if c then a else 0 : PlainScript ℕ ℕ natBoolSpec ℕ ℕ) := rfl

stale_error def staleAfterBare : PlainScript ℕ ℕ oneMessageProtocolSpec ℕ ℕ :=
  protocol
    input t, witness w
    prover runs b ← (pure w : ProbComp ℕ)
    prover sends a : ℕ := b
    run kF
    input (x : Fin (b + 1))
    output x.val + a

stale_error def staleBareStruct : PlainScript ℕ ℕ oneMessageProtocolSpec ℕ ℕ :=
  protocol
    input t, witness w
    prover runs b ← (pure w : ProbComp ℕ)
    prover sends a : ℕ := b
    run kP
    input {fst := x, snd := y : Fin (b + 1) × ℕ}
    output x.val + y + a

stale_error def staleAfterLoop : PlainScript ℕ ℕ oneMessageProtocolSpec ℕ ℕ :=
  protocol
    input t, witness w
    prover runs b ← (pure w : ProbComp ℕ)
    prover sends a : ℕ := b
    repeat _i < 2, statement ℕ
      run k
    input {fst := x, snd := y : Fin (b + 1) × ℕ}
    output x.val + y + a

stale_error def staleInLoopBody : PlainScript ℕ ℕ oneMessageProtocolSpec ℕ ℕ :=
  protocol
    input t, witness w
    prover runs b ← (pure w : ProbComp ℕ)
    prover sends a : ℕ := b
    repeat _i < 2, statement ℕ
      input (x : Fin (b + 1))
      output x.val
    output a

stale_error def loopTail : PlainScript ℕ ℕ oneMessageProtocolSpec ℕ ℕ :=
  protocol
    input t
    repeat _i < 1, statement ℕ, witness ℕ
      input _x, witness w
      prover runs b ← (pure w : ProbComp ℕ)
      prover sends a : ℕ := b
      output a
    input y
    verifier checks "match" : y = b
    output b

stale_error def loopTailNested : PlainScript ℕ ℕ oneMessageProtocolSpec ℕ ℕ :=
  protocol
    input t
    repeat _i < 1, statement ℕ, witness ℕ
      input _x, witness w
      repeat downward _j < 1, statement ℕ, witness ℕ
        input _z, witness v
        prover runs b ← (pure v : ProbComp ℕ)
        prover sends a : ℕ := b
        output a
      output 0
    output b

stale_error def loopShadow : PlainScript ℕ ℕ oneMessageProtocolSpec ℕ ℕ :=
  protocol
    input t
    repeat _i < 1, statement ℕ, witness ℕ
      input _x, witness w
      prover runs b ← (pure w : ProbComp ℕ)
      prover sends b : ℕ := b
      output b
    output b

stale_error def shadowRun : PlainScript ℕ ℕ oneMessageProtocolSpec ℕ ℕ :=
  protocol
    input t, witness w
    prover runs b ← (pure w : ProbComp ℕ)
    prover sends _a : ℕ := b
    run _y, witness b ← k
    output b, witness b + 1

stale_error def shadowInputWitness : PlainScript ℕ ℕ oneMessageProtocolSpec ℕ ℕ :=
  protocol
    input t, witness w
    prover runs b ← (pure w : ProbComp ℕ)
    prover sends _a : ℕ := b
    run k
    input _y, witness b
    output 0

stale_error def shadowInputOracles : PlainScript ℕ ℕ oneMessageProtocolSpec ℕ ℕ :=
  protocol
    input t, witness w
    prover runs b ← (pure w : ProbComp ℕ)
    prover sends _a : ℕ := b
    run k
    input _y, oracles b
    output 0

/-- An oracle that only the annotation of a `prover runs` line reads. The expansion reads `f`
through `weaken`. -/
def useOracleType : OracleScript ℕ natSlot.bundle ℕ .empty
    (OracleProtocolSpec.message ℕ fun _ => OracleProtocolSpec.done) ℕ ℕ :=
  protocol
    input t, oracles f : natSlot.bundle, witness w : ℕ
    prover runs (i : Fin (f t + 1)) ← pure 0
    prover sends a : ℕ := i.val + w
    output a

example : useOracleType = (fun t => withInputOracles (In := natSlot.bundle) (P := ℕ) fun f =>
    Choreo.send ℕ (P' := fun _ => _)
      (fun w data => let f := (OracleMap.weaken f).f data
        (fun (i : Fin (f t + 1)) => ⟨i.val + w, w⟩) <$> pure 0)
      fun a => Choreo.finish (OracleMap.toEmpty _) (pure a) :
    OracleScript ℕ natSlot.bundle ℕ .empty
      (OracleProtocolSpec.message ℕ fun _ => OracleProtocolSpec.done) ℕ ℕ) := rfl

/-- error: a `prover runs` pattern supports only identifiers, `_`, `⟨...⟩`, tuples and type
ascriptions -/
#guard_msgs (error, drop warning) in
def runStructPattern : PlainScript ℕ ℕ twoMsgSpec ℕ ℕ :=
  protocol
    input t, witness w
    prover runs b ← (pure w : ProbComp ℕ)
    prover sends a : ℕ := b
    prover runs {fst := x, snd := y : Fin (b + 1) × ℕ} ← pure (0, t)
    prover sends c : ℕ := b + x.val + y
    output a + c

/-- error: a `prover runs` pattern supports only identifiers, `_`, `⟨...⟩`, tuples and type
ascriptions -/
#guard_msgs (error, drop warning) in
def runCtorPattern : PlainScript ℕ ℕ oneMessageProtocolSpec ℕ ℕ :=
  protocol
    input t, witness w
    prover runs (Prod.mk x y) ← (pure (w, t) : ProbComp (ℕ × ℕ))
    prover sends a : ℕ := x + y
    output a

/-- error: `b` is bound by the `prover runs` stack above. Only the payload and `witness` clause of
this `prover sends` line can use it, not its message type. -/
#guard_msgs (error, drop warning) in
def runStaleSendType : PlainScript ℕ ℕ twoMsgSpec ℕ ℕ :=
  protocol
    input t, witness w
    prover runs b ← (pure w : ProbComp ℕ)
    prover sends a : ℕ := b
    prover runs b ← (pure (w + t) : ProbComp ℕ)
    prover sends c : Fin (b + 1) := 0, witness b
    output a + c.val

/-- error: `b` is bound by the `prover runs` stack above. Only the payload and `witness` clause of
this `prover sends` line can use it, not its message type. -/
#guard_msgs (error, drop warning) in
def runSendTypeOuter : PlainScript ℕ ℕ oneMessageProtocolSpec ℕ ℕ :=
  protocol
    input t, witness w
    prover runs b ← (pure w : ProbComp ℕ)
    prover sends a : Fin (b + 1) := 0
    output a.val

/-- error: `b` is bound by the `prover runs` stack above. Only the payload and `witness` clause of
this `prover sends oracle` line can use it, not its message type. -/
#guard_msgs (error, drop warning) in
def runOracleSendType (I : (k : ℕ) → OracleInterface (Fin (k + 1))) :
    OracleScript ℕ natSlot.bundle ℕ (.of (Fin (b + 1)) (I b))
      (OracleProtocolSpec.oracle (Fin (b + 1)) (I b) .done) ℕ ℕ :=
  protocol
    input t, witness w
    prover runs b ← (pure w : ProbComp ℕ)
    prover sends oracle g : Fin (b + 1) using I 0 := 0
    output t

/-- error: `b` is bound by the `prover runs` stack above. Only the payload and `witness` clause of
this `prover sends oracle` line can use it, not its `using` interface. -/
#guard_msgs (error, drop warning) in
def runStaleInterface (I : OracleInterface ℕ) :
    OracleScript ℕ natSlot.bundle ℕ (.of ℕ I) (OracleProtocolSpec.oracle ℕ I .done) ℕ ℕ :=
  protocol
    input t, witness w
    prover runs b ← (pure w : ProbComp ℕ)
    prover sends oracle g : ℕ using (if b = 0 then I else I) := b
    output t

/-- Every supported pattern: `_`, `⟨…⟩`, tuples and ascriptions. The input `fst` is free. -/
def runShapesPP : PlainScript ℕ ℕ twoMsgSpec ℕ ℕ :=
  protocol
    input fst, witness w
    prover runs ⟨(x : ℕ), _⟩ ← (pure (w, true) : ProbComp (ℕ × Bool))
    prover sends a : ℕ := x
    prover runs ((y : ℕ), (z : Bool)) ← pure (w, true)
    prover sends c : ℕ := if z then y else a
    output fst + a + c

end ProverRuns

/-! ### 2. Stacks of `prover runs` lines above a send -/

section Stacks

/-- Two lines. The second reads the variable of the first. The message line reads both, and its
`witness` clause reads the first. -/
example : (protocol
    input t, witness w
    prover runs b ← ($ᵗ Bool : ProbComp Bool)
    prover runs c ← (pure (if b then w else t) : ProbComp ℕ)
    prover sends a : ℕ := c + 1, witness (w, b)
    output a : PlainScript ℕ ℕ oneMessageProtocolSpec ℕ (ℕ × Bool)) =
    fun t => Choreo.send ℕ (P' := fun _ => _)
      (fun w _ => ($ᵗ Bool : ProbComp Bool) >>= fun b =>
        (fun c => ⟨c + 1, (w, b)⟩) <$> (pure (if b then w else t) : ProbComp ℕ))
      fun a => Choreo.finish (OracleMap.toEmpty _) (pure a) := rfl

/-- Three lines above an oracle message. The first line is the only one that reads the oracle `f`,
and the message line does not read it. The expansion reads `f` once, above all three lines. -/
example : (protocol
    input t, oracles f : natSlot.bundle, witness w : ℕ
    prover runs x ← (pure (f t) : ProbComp ℕ)
    prover runs y ← (pure (x + w) : ProbComp ℕ)
    prover runs z ← (fun b => if b then y else x) <$> ($ᵗ Bool : ProbComp Bool)
    prover sends oracle g : ℕ → ℕ := fun q => q + z, witness (w, y)
    verifier queries v : ℕ := g t
    output v, oracles g : OracleScript ℕ natSlot.bundle ℕ
      (OracleBundle.of (ℕ → ℕ) inferInstance) oneOracleProtocolSpec ℕ (ℕ × ℕ)) =
    fun t => withInputOracles (In := natSlot.bundle) (P := ℕ) fun f =>
      Choreo.sendOracle (ℕ → ℕ) inferInstance
        (fun w data => let f := (OracleMap.weaken f).f data
          (pure (f t) : ProbComp ℕ) >>= fun x => (pure (x + w) : ProbComp ℕ) >>= fun y =>
            (fun z => (fun q => q + z, (w, y))) <$>
              ((fun b => if b then y else x) <$> ($ᵗ Bool : ProbComp Bool)))
        fun g => Choreo.finish (OracleMap.weaken g) (VerifierComp.query g t >>= fun v => pure v) :=
  rfl

/-- A name bound twice in a stack. The second line reads the first value, and the message line
reads the second. -/
example : (protocol
    input t, witness w
    prover runs b ← (pure w : ProbComp ℕ)
    prover runs b ← (pure (b + t) : ProbComp ℕ)
    prover sends a : ℕ := b
    output a : PlainScript ℕ ℕ oneMessageProtocolSpec ℕ ℕ) =
    fun t => Choreo.send ℕ (P' := fun _ => _)
      (fun w _ => (pure w : ProbComp ℕ) >>= fun b =>
        (fun b => ⟨b, w⟩) <$> (pure (b + t) : ProbComp ℕ))
      fun a => Choreo.finish (OracleMap.toEmpty _) (pure a) := rfl

/-- The message of the line below a stack may reuse the name of a variable of the stack. -/
example : (protocol
    input t, witness w
    prover runs b ← (pure w : ProbComp ℕ)
    prover runs c ← (pure (b + t) : ProbComp ℕ)
    prover sends b : ℕ := b + c
    output b : PlainScript ℕ ℕ oneMessageProtocolSpec ℕ ℕ) =
    fun t => Choreo.send ℕ (P' := fun _ => _)
      (fun w _ => (pure w : ProbComp ℕ) >>= fun b =>
        (fun c => ⟨b + c, w⟩) <$> (pure (b + t) : ProbComp ℕ))
      fun b => Choreo.finish (OracleMap.toEmpty _) (pure b) := rfl

/-- A stack above a send, then a second stack with the same names above the next send. -/
example : (protocol
    input t, witness w
    prover runs b ← (pure w : ProbComp ℕ)
    prover runs c ← (pure (b + t) : ProbComp ℕ)
    prover sends a : ℕ := c
    prover runs b ← (pure (a + 1) : ProbComp ℕ)
    prover runs c ← (pure (b + a) : ProbComp ℕ)
    prover sends d : ℕ := b + c
    output d : PlainScript ℕ ℕ twoMsgSpec ℕ ℕ) = fun t =>
    Choreo.send ℕ (P' := fun _ => _)
      (fun w _ => (pure w : ProbComp ℕ) >>= fun b =>
        (fun c => ⟨c, w⟩) <$> (pure (b + t) : ProbComp ℕ))
      fun a => Choreo.send ℕ (P' := fun _ => _)
        (fun w _ => (pure (a + 1) : ProbComp ℕ) >>= fun b =>
          (fun c => ⟨b + c, w⟩) <$> (pure (b + a) : ProbComp ℕ))
        fun d => Choreo.finish (OracleMap.toEmpty _) (pure d) := rfl

end Stacks

/-! ### 3. Standalone `prover updates witness` lines -/

section Updates

/-- A deterministic update before a challenge, with a new witness type. The lines below keep the
name `w` for the new state. -/
example : (protocol
    input t, witness w
    prover updates witness := (w, t)
    verifier sends challenge r : ℕ
    prover sends a : ℕ := w.1 + r + w.2
    output a : PlainScript ℕ ℕ (ProtocolSpec.challenge ℕ oneMessageProtocolSpec) ℕ (ℕ × ℕ)) =
    fun t => Choreo.proverUpdate (fun w _ => pure (w, t))
      (Choreo.challenge ℕ fun r => Choreo.send ℕ (P' := fun _ => _)
        (fun w _ => pure ⟨w.1 + r + w.2, w⟩)
        fun a => Choreo.finish (OracleMap.toEmpty _) (pure a)) := rfl

/-- A probabilistic update is the step itself, with no `pure` and no `<$>`. -/
example : (protocol
    input t, witness w
    prover updates witness ← (fun b => (w, b)) <$> ($ᵗ Bool : ProbComp Bool)
    verifier sends challenge r : ℕ
    prover sends a : ℕ := if w.2 then r else t
    output a : PlainScript ℕ ℕ (ProtocolSpec.challenge ℕ oneMessageProtocolSpec) ℕ (ℕ × Bool)) =
    fun t => Choreo.proverUpdate
      (fun w _ => (fun b => (w, b)) <$> ($ᵗ Bool : ProbComp Bool))
      (Choreo.challenge ℕ fun r => Choreo.send ℕ (P' := fun _ => _)
        (fun w _ => pure ⟨if w.2 then r else t, w⟩)
        fun a => Choreo.finish (OracleMap.toEmpty _) (pure a)) := rfl

/-- An update reads the oracles in scope, and the verifier's queries after it stay inside
`Choreo.finish`. -/
example : (protocol
    input t, oracles f : natSlot.bundle, witness w : ℕ
    prover updates witness := (f t, w)
    verifier queries v : ℕ := f t
    output v : OracleScript ℕ natSlot.bundle ℕ .empty OracleProtocolSpec.done ℕ (ℕ × ℕ)) =
    fun t => withInputOracles (In := natSlot.bundle) (P := ℕ) fun f =>
      Choreo.proverUpdate (fun w data => let f := (OracleMap.weaken f).f data; pure (f t, w))
        (Choreo.finish (OracleMap.toEmpty _) (VerifierComp.query f t >>= fun v => pure v)) := rfl

/-- Two updates in a row, the second reading the type that the first gave the state. -/
example : (protocol
    input t, witness w
    prover updates witness := (w, t)
    prover updates witness ← (pure (w.1 + w.2) : ProbComp ℕ)
    prover sends a : ℕ := w
    output a : PlainScript ℕ ℕ oneMessageProtocolSpec ℕ ℕ) =
    fun t => Choreo.proverUpdate (fun w _ => pure (w, t))
      (Choreo.proverUpdate (fun w _ => (pure (w.1 + w.2) : ProbComp ℕ))
        (Choreo.send ℕ (P' := fun _ => _) (fun w _ => pure ⟨w, w⟩)
          fun a => Choreo.finish (OracleMap.toEmpty _) (pure a))) := rfl

end Updates

/-! ### 4. A stack above an update or an output -/

section StackUpdates

/-- A stack of two lines above a deterministic update. -/
example : (protocol
    input t, witness w
    prover runs b ← ($ᵗ Bool : ProbComp Bool)
    prover runs c ← (pure (if b then w else t) : ProbComp ℕ)
    prover updates witness := (c, b)
    prover sends a : ℕ := w.1
    output a : PlainScript ℕ ℕ oneMessageProtocolSpec ℕ (ℕ × Bool)) =
    fun t => Choreo.proverUpdate
      (fun w _ => ($ᵗ Bool : ProbComp Bool) >>= fun b =>
        (fun c => (c, b)) <$> (pure (if b then w else t) : ProbComp ℕ))
      (Choreo.send ℕ (P' := fun _ => _) (fun w _ => pure ⟨w.1, w⟩)
        fun a => Choreo.finish (OracleMap.toEmpty _) (pure a)) := rfl

/-- A stack of two lines above a probabilistic update: the update ends the bind chain. -/
example : (protocol
    input t, witness w
    prover runs b ← ($ᵗ Bool : ProbComp Bool)
    prover runs c ← (pure (if b then w else t) : ProbComp ℕ)
    prover updates witness ← (fun d => (c, d)) <$> (pure b : ProbComp Bool)
    prover sends a : ℕ := w.1
    output a : PlainScript ℕ ℕ oneMessageProtocolSpec ℕ (ℕ × Bool)) =
    fun t => Choreo.proverUpdate
      (fun w _ => ($ᵗ Bool : ProbComp Bool) >>= fun b =>
        (pure (if b then w else t) : ProbComp ℕ) >>= fun c =>
          (fun d => (c, d)) <$> (pure b : ProbComp Bool))
      (Choreo.send ℕ (P' := fun _ => _) (fun w _ => pure ⟨w.1, w⟩)
        fun a => Choreo.finish (OracleMap.toEmpty _) (pure a)) := rfl

/-- One line above a probabilistic update. -/
example : (protocol
    input t, witness w
    prover runs b ← ($ᵗ Bool : ProbComp Bool)
    prover updates witness ← (pure (b, w) : ProbComp (Bool × ℕ))
    prover sends a : ℕ := w.2 + t
    output a : PlainScript ℕ ℕ oneMessageProtocolSpec ℕ (Bool × ℕ)) =
    fun t => Choreo.proverUpdate
      (fun w _ => ($ᵗ Bool : ProbComp Bool) >>= fun b => (pure (b, w) : ProbComp (Bool × ℕ)))
      (Choreo.send ℕ (P' := fun _ => _) (fun w _ => pure ⟨w.2 + t, w⟩)
        fun a => Choreo.finish (OracleMap.toEmpty _) (pure a)) := rfl

/-- A stack above an `output` line with `oracles` and `witness` clauses. -/
example : (protocol
    input t, oracles f : natSlot.bundle, witness w : ℕ
    prover runs b ← ($ᵗ Bool : ProbComp Bool)
    prover runs c ← (pure (f t + w) : ProbComp ℕ)
    output t, oracles f, witness (c, b) :
      OracleScript ℕ natSlot.bundle ℕ natSlot.bundle OracleProtocolSpec.done ℕ (ℕ × Bool)) =
    fun t => withInputOracles (In := natSlot.bundle) (P := ℕ) fun f =>
      Choreo.proverUpdate
        (fun w data => let f := (OracleMap.weaken f).f data
          ($ᵗ Bool : ProbComp Bool) >>= fun b =>
            (fun c => (c, b)) <$> (pure (f t + w) : ProbComp ℕ))
        (Choreo.finish (OracleMap.weaken f) (pure t)) := rfl

/-- A stack of one line above an `output` line with a `witness` clause only. -/
example : (protocol
    input t, witness w
    prover runs b ← ($ᵗ Bool : ProbComp Bool)
    output t, witness (b, w) : PlainScript ℕ ℕ ProtocolSpec.done ℕ (Bool × ℕ)) =
    fun t => Choreo.proverUpdate
      (fun w _ => (fun b => (b, w)) <$> ($ᵗ Bool : ProbComp Bool))
      (Choreo.finish (OracleMap.toEmpty _) (pure t)) := rfl

end StackUpdates

/-! ### 5. Rejected stacks and updates -/

section RejectedRuns

local macro "stale_error " c:command : command =>
  `(
/-- error: `b` is bound by a `prover runs` line. Only the later `prover runs` lines of its stack and
the line right below the stack can use it. -/
  #guard_msgs (error, drop warning) in $c)

variable (b : ℕ) (k : PlainScript ℕ ℕ .done ℕ ℕ)

/-- error: a `prover runs` line must be followed by another `prover runs` line, a `prover sends`
line, a `prover updates witness` line or an `output` line with a `witness` clause -/
#guard_msgs (error, drop warning) in
def stackThenOutput : PlainScript ℕ ℕ ProtocolSpec.done ℕ ℕ :=
  protocol
    input t, witness w
    prover runs b ← ($ᵗ Bool : ProbComp Bool)
    prover runs c ← ($ᵗ Bool : ProbComp Bool)
    output t

/-- error: a `prover runs` line must be followed by another `prover runs` line, a `prover sends`
line, a `prover updates witness` line or an `output` line with a `witness` clause -/
#guard_msgs (error, drop warning) in
def stackThenCheck : PlainScript ℕ ℕ ProtocolSpec.done ℕ ℕ :=
  protocol
    input t, witness w
    prover runs b ← ($ᵗ Bool : ProbComp Bool)
    prover runs c ← ($ᵗ Bool : ProbComp Bool)
    verifier checks "t" : t = t
    output t, witness b

/-- error: a `prover runs` line must be followed by another `prover runs` line, a `prover sends`
line, a `prover updates witness` line or an `output` line with a `witness` clause -/
#guard_msgs (error, drop warning) in
def stackThenChallenge : PlainScript ℕ ℕ (ProtocolSpec.challenge ℕ .done) ℕ ℕ :=
  protocol
    input t, witness w
    prover runs b ← ($ᵗ Bool : ProbComp Bool)
    prover runs c ← ($ᵗ Bool : ProbComp Bool)
    verifier sends challenge r : ℕ
    output r

/-- error: a `prover runs` line must be followed by another `prover runs` line, a `prover sends`
line, a `prover updates witness` line or an `output` line with a `witness` clause -/
#guard_msgs (error, drop warning) in
def stackThenRun : PlainScript ℕ ℕ .done ℕ ℕ :=
  protocol
    input t, witness w
    prover runs b ← ($ᵗ Bool : ProbComp Bool)
    run k

/-- error: a `prover runs` line must be followed by another `prover runs` line, a `prover sends`
line, a `prover updates witness` line or an `output` line with a `witness` clause -/
#guard_msgs (error, drop warning) in
def stackThenInput : PlainScript ℕ ℕ .done ℕ ℕ :=
  protocol
    input t, witness w
    prover runs b ← (pure w : ProbComp ℕ)
    input x
    output x

/-- error: a `prover runs` line must be followed by another `prover runs` line, a `prover sends`
line, a `prover updates witness` line or an `output` line with a `witness` clause -/
#guard_msgs (error, drop warning) in
def stackAtEnd : PlainScript ℕ ℕ ProtocolSpec.done ℕ ℕ :=
  protocol
    input t, witness w
    prover runs b ← ($ᵗ Bool : ProbComp Bool)

stale_error def stackLeakAfterSend : PlainScript ℕ ℕ oneMessageProtocolSpec ℕ ℕ :=
  protocol
    input t, witness w
    prover runs b ← (pure w : ProbComp ℕ)
    prover runs c ← (pure (b + t) : ProbComp ℕ)
    prover sends a : ℕ := b + c
    verifier checks "stale" : b = 0
    output a

stale_error def stackLeakAfterUpdate : PlainScript ℕ ℕ ProtocolSpec.done ℕ ℕ :=
  protocol
    input t, witness w
    prover runs b ← (pure w : ProbComp ℕ)
    prover runs c ← (pure (b + t) : ProbComp ℕ)
    prover updates witness := b + c
    verifier checks "stale" : b = 0
    output t

stale_error def stackLeakAfterUpdateComp : PlainScript ℕ ℕ ProtocolSpec.done ℕ ℕ :=
  protocol
    input t, witness w
    prover runs b ← (pure w : ProbComp ℕ)
    prover runs c ← (pure (b + t) : ProbComp ℕ)
    prover updates witness ← (pure (b + c) : ProbComp ℕ)
    output b

/-- error: `b` is bound by the `prover runs` stack above. Only the `witness` clause of this
`output` line can use it, not its output statement. -/
#guard_msgs (error, drop warning) in
def stackLeakIntoOutput : PlainScript ℕ ℕ ProtocolSpec.done ℕ ℕ :=
  protocol
    input t, witness w
    prover runs b ← (pure w : ProbComp ℕ)
    prover runs c ← (pure (b + t) : ProbComp ℕ)
    output b, witness c

/-- error: `b` is bound by the `prover runs` stack above. Only the `witness` clause of this
`output` line can use it, not its `oracles` clause. -/
#guard_msgs (error, drop warning) in
def stackLeakIntoOutputOracles :
    OracleScript ℕ natSlot.bundle ℕ natSlot.bundle OracleProtocolSpec.done ℕ ℕ :=
  protocol
    input t, oracles f : natSlot.bundle, witness w : ℕ
    prover runs b ← (pure w : ProbComp ℕ)
    output t, oracles (if b = 0 then f else f), witness b

/-- error: `b` is bound by the `prover runs` stack above. Only the payload and `witness` clause of
this `prover sends` line can use it, not its message type. -/
#guard_msgs (error, drop warning) in
def stackLeakIntoSendType : PlainScript ℕ ℕ oneMessageProtocolSpec ℕ ℕ :=
  protocol
    input t, witness w
    prover runs b ← (pure w : ProbComp ℕ)
    prover runs c ← (pure (b + t) : ProbComp ℕ)
    prover sends a : Fin (b + 1) := 0
    output a.val

stale_error def staleOuterInRunsOutput : PlainScript ℕ ℕ ProtocolSpec.done ℕ ℕ :=
  protocol
    input t, witness w
    prover runs b ← (pure w : ProbComp ℕ)
    prover updates witness := b
    prover runs c ← (pure t : ProbComp ℕ)
    output b, witness c

stale_error def staleOuterInSendType : PlainScript ℕ ℕ twoMsgSpec ℕ ℕ :=
  protocol
    input t, witness w
    prover runs b ← (pure w : ProbComp ℕ)
    prover sends a : ℕ := b
    prover runs c ← (pure t : ProbComp ℕ)
    prover sends d : Fin (b + 1) := 0, witness c
    output a + d.val

stale_error def staleCaptureInUpdate : PlainScript ℕ ℕ ProtocolSpec.done ℕ ℕ :=
  protocol
    input t, witness w
    prover runs b ← (pure w : ProbComp ℕ)
    prover updates witness := b
    prover runs c ← (pure t : ProbComp ℕ)
    prover updates witness := b + c
    output t

stale_error def staleCaptureInUpdateComp : PlainScript ℕ ℕ ProtocolSpec.done ℕ ℕ :=
  protocol
    input t, witness w
    prover runs b ← (pure w : ProbComp ℕ)
    prover updates witness := b
    prover runs c ← (pure t : ProbComp ℕ)
    prover updates witness ← (pure (b + c) : ProbComp ℕ)
    output t

stale_error def staleCaptureInRunsOutput : PlainScript ℕ ℕ ProtocolSpec.done ℕ ℕ :=
  protocol
    input t, witness w
    prover runs b ← (pure w : ProbComp ℕ)
    prover updates witness := b
    prover runs c ← (pure t : ProbComp ℕ)
    output t, witness b + c

/-- Positive control: rebinding an expired `prover runs` name in a second stack succeeds even with
an ambient `b : ℕ` in scope, and refers to the new binding rather than the ambient parameter. -/
example (b : ℕ) : (fun _ : ℕ => (protocol
    input t, witness w
    prover runs b ← (pure w : ProbComp ℕ)
    prover updates witness := b
    prover runs b ← (pure (w + 1) : ProbComp ℕ)
    prover runs c ← (pure t : ProbComp ℕ)
    output t, witness b + c : PlainScript ℕ ℕ ProtocolSpec.done ℕ ℕ)) b =
    fun t =>
      Choreo.proverUpdate (fun w _ => (fun b => b) <$> (pure w : ProbComp ℕ))
        (Choreo.proverUpdate
          (fun w _ => (pure (w + 1) : ProbComp ℕ) >>= fun b =>
            (fun c => b + c) <$> (pure t : ProbComp ℕ))
          (Choreo.finish (OracleMap.toEmpty _) (pure t))) := rfl

stale_error def stackLeakAfterLoop : PlainScript ℕ ℕ oneMessageProtocolSpec ℕ ℕ :=
  protocol
    input t
    repeat _i < 1, statement ℕ, witness ℕ
      input _x, witness w
      prover runs b ← (pure w : ProbComp ℕ)
      prover runs c ← (pure (b + w) : ProbComp ℕ)
      prover updates witness := c
      output 0
    output b

stale_error def stackStaleAnnotation : PlainScript ℕ ℕ twoMsgSpec ℕ ℕ :=
  protocol
    input t, witness w
    prover runs b ← (pure w : ProbComp ℕ)
    prover sends a : ℕ := b
    prover runs c ← (pure t : ProbComp ℕ)
    prover runs (i : Fin (b + 1)) ← pure 0
    prover sends d : ℕ := c + i.val
    output d

/-- error: `w` already names the witness. A value bound by a `prover runs` line cannot reuse the
name of an oracle or of the witness. -/
#guard_msgs (error, drop warning) in
def stackReusesWitness : PlainScript ℕ ℕ oneMessageProtocolSpec ℕ ℕ :=
  protocol
    input t, witness w
    prover runs c ← (pure t : ProbComp ℕ)
    prover runs w ← (pure c : ProbComp ℕ)
    prover sends a : ℕ := c
    output a

/-- error: a `prover runs` pattern supports only identifiers, `_`, `⟨...⟩`, tuples and type
ascriptions -/
#guard_msgs (error, drop warning) in
def stackCtorPattern : PlainScript ℕ ℕ oneMessageProtocolSpec ℕ ℕ :=
  protocol
    input t, witness w
    prover runs c ← (pure t : ProbComp ℕ)
    prover runs (Prod.mk x y) ← (pure (c, t) : ProbComp (ℕ × ℕ))
    prover sends a : ℕ := x + y
    output a

/-- error: a `prover runs` pattern supports only identifiers, `_`, `⟨...⟩`, tuples and type
ascriptions -/
#guard_msgs (error, drop warning) in
def stackStructPattern : PlainScript ℕ ℕ oneMessageProtocolSpec ℕ ℕ :=
  protocol
    input t, witness w
    prover runs c ← (pure t : ProbComp ℕ)
    prover runs {fst := x, snd := y : ℕ × ℕ} ← (pure (c, t) : ProbComp (ℕ × ℕ))
    prover sends a : ℕ := x + y
    output a

/-- error: a protocol ends with an `output` line or a `run` line -/
#guard_msgs (error, drop warning) in
def updateAtEnd : PlainScript ℕ ℕ ProtocolSpec.done ℕ ℕ :=
  protocol
    input t, witness w
    prover updates witness := t

/-- error: a protocol ends with an `output` line or a `run` line -/
#guard_msgs (error, drop warning) in
def updateCompAtEnd : PlainScript ℕ ℕ ProtocolSpec.done ℕ ℕ :=
  protocol
    input t, witness w
    prover runs b ← (pure t : ProbComp ℕ)
    prover updates witness ← (pure b : ProbComp ℕ)

end RejectedRuns

/-! ### 6. Queries before private moves -/

section QueryBeforePrivateMove

/-- An oracle script with no messages, used to observe whether queries become `Choreo.verifierRun`
or stay in `Choreo.finish`. -/
abbrev QueryMoveScript :=
  OracleScript ℕ natSlot.bundle ℕ natSlot.bundle OracleProtocolSpec.done ℕ ℕ

/-- Run the verifier and the output oracle map at key `3` independently against `loggingOracle`,
returning each output with its recorded query log. -/
def traceQ (s : QueryMoveScript) (x : ℕ := 11) : (Option ℕ × List ℕ) × (ℕ × List ℕ) :=
  let v : VerifierComp (.base natSlot.bundle) ℕ :=
    (s x).toPublic.compile ⟨⟩ (OracleMap.id natSlot.bundle) (OracleMap.toEmpty natSlot.bundle)
  let m : OracleMap natSlot.bundle natSlot.bundle :=
    (s x).toPublic.outputMap ⟨⟩ (OracleMap.id natSlot.bundle) (OracleMap.toEmpty natSlot.bundle)
  ((simulateQ loggingOracle (v.run (OracleMap.id natSlot.bundle)).run).run [],
    (simulateQ loggingOracle (m.impl (3 : ℕ))).run [])

/-- A deterministic identity update after a query moves that query into `Choreo.verifierRun`, so
`outputMap` replays query `1` before answering `3`. -/
def queryBeforeDetUpdate : QueryMoveScript :=
  protocol
    input t, oracles f : natSlot.bundle, witness w : ℕ
    verifier queries a : ℕ := f (1 : ℕ)
    verifier checks "before" : a = t
    prover updates witness := w
    verifier queries b : ℕ := f (2 : ℕ)
    verifier checks "after" : b = 12
    output a + b, oracles f

/-- A monadic update after a query also moves that query into `Choreo.verifierRun`. -/
def queryBeforeCompUpdate : QueryMoveScript :=
  protocol
    input t, oracles f : natSlot.bundle, witness w : ℕ
    verifier queries a : ℕ := f (1 : ℕ)
    verifier checks "before" : a = t
    prover updates witness ← (pure (w + a) : ProbComp ℕ)
    verifier queries b : ℕ := f (2 : ℕ)
    verifier checks "after" : b = 12
    output a + b, oracles f

/-- A two-line `prover runs` stack ending in `output ..., witness ...` is a move, so the query
before it becomes `Choreo.verifierRun` and is replayed by `outputMap`. -/
def queryBeforeRunsOutput : QueryMoveScript :=
  protocol
    input t, oracles f : natSlot.bundle, witness w : ℕ
    verifier queries a : ℕ := f (1 : ℕ)
    verifier checks "before" : a = t
    prover runs u ← (pure (w + a) : ProbComp ℕ)
    prover runs v ← (pure (u + 1) : ProbComp ℕ)
    output a, oracles f, witness v

/-- Control: a bare `output ..., witness ...` with no preceding private move leaves both queries
inside `Choreo.finish`, so `outputMap` does not replay query `1`. -/
def queryBeforeBareOutput : QueryMoveScript :=
  protocol
    input t, oracles f : natSlot.bundle, witness w : ℕ
    verifier queries a : ℕ := f (1 : ℕ)
    verifier checks "before" : a = t
    verifier queries b : ℕ := f (2 : ℕ)
    verifier checks "after" : b = 12
    output a + b, oracles f, witness w

/-- info: ((some 23, [1, 2]), 13, [1, 3]) -/
#guard_msgs in
#eval traceQ queryBeforeDetUpdate 11

/-- info: ((none, [1]), 13, [1, 3]) -/
#guard_msgs in
#eval traceQ queryBeforeDetUpdate 0

/-- info: ((some 23, [1, 2]), 13, [1, 3]) -/
#guard_msgs in
#eval traceQ queryBeforeCompUpdate 11

/-- info: ((none, [1]), 13, [1, 3]) -/
#guard_msgs in
#eval traceQ queryBeforeCompUpdate 0

/-- info: ((some 11, [1]), 13, [1, 3]) -/
#guard_msgs in
#eval traceQ queryBeforeRunsOutput 11

/-- info: ((none, [1]), 13, [1, 3]) -/
#guard_msgs in
#eval traceQ queryBeforeRunsOutput 0

/-- info: ((some 23, [1, 2]), 13, [3]) -/
#guard_msgs in
#eval traceQ queryBeforeBareOutput 11

/-- info: ((none, [1]), 13, [3]) -/
#guard_msgs in
#eval traceQ queryBeforeBareOutput 0

end QueryBeforePrivateMove

/-! ### 7. Loop counter collisions and stale loop counters -/

section LoopCounters

/-- error: `i` already names a value of this script. An oracle or the witness needs a name of its
own, because prover expressions and verifier lines read it differently. -/
#guard_msgs (error, drop warning) in
def repeatUpCounterWitnessCollision : PlainScript (Fin 2) (Fin 2) .done (Fin 2) (Fin 2) :=
  protocol
    input t
    repeat i < 2, statement Fin 2, witness Fin 2, protocol ProtocolSpec.done
      input _x, witness i
      prover runs z ← (pure i : ProbComp (Fin 2))
      output i, witness z
    input y
    output y

/-- error: `i` already names a value of this script. An oracle or the witness needs a name of its
own, because prover expressions and verifier lines read it differently. -/
#guard_msgs (error, drop warning) in
def repeatDownCounterWitnessCollision : PlainScript (Fin 2) (Fin 2) .done (Fin 2) (Fin 2) :=
  protocol
    input t
    repeat downward i < 2, statement Fin 2, witness Fin 2, protocol ProtocolSpec.done
      input _x, witness i
      prover runs z ← (pure i : ProbComp (Fin 2))
      output i, witness z
    input y
    output y

/-- error: `b` is bound by a `prover runs` line. Only the later `prover runs` lines of its stack and
the line right below the stack can use it. -/
#guard_msgs (error, drop warning) in
def repeatStaleCounter : PlainScript ℕ ℕ .done ℕ ℕ :=
  protocol
    input t, witness w
    prover runs b ← (pure w : ProbComp ℕ)
    prover updates witness := b
    repeat b < 2, statement ℕ, witness ℕ, protocol ProtocolSpec.done
      input x, witness v
      output x, witness v
    input y
    output y

/-- Positive control: the loop counter `i` is scoped to the loop body only, so the tail after the
loop may still use `i` as its witness name. -/
example : (protocol
    input t
    repeat i < 2, statement ℕ, witness ℕ, protocol ProtocolSpec.done
      input x, witness w
      output x + i.val, witness w + i.val
    input y, witness i
    output y, witness i + 1 : PlainScript ℕ ℕ .done ℕ ℕ) =
    fun t => Choreo.repeatUp (T := fun _ => ℕ) (B := Function.const ℕ _)
      (W := fun _ => ℕ) (p := fun _ => ProtocolSpec.done) 2
      (fun (i : Fin 2) x => Choreo.proverUpdate (fun w _ => pure (w + i.val))
        (Choreo.finish (OracleMap.toEmpty _) (pure (x + i.val))))
      (fun y => Choreo.proverUpdate (fun i _ => pure (i + 1))
        (Choreo.finish (OracleMap.toEmpty _) (pure y))) t := rfl

end LoopCounters

end Choreo.NotationProverTests
