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
   another line below it, a variable of the stack that a later line, the output statement or the
   `oracles` clause of the `output` line mentions, a stale name in the type of a pattern, and a
   `prover updates witness` line at the end of a block.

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

stale_error def runStaleSendType : PlainScript ℕ ℕ twoMsgSpec ℕ ℕ :=
  protocol
    input t, witness w
    prover runs b ← (pure w : ProbComp ℕ)
    prover sends a : ℕ := b
    prover runs b ← (pure (w + t) : ProbComp ℕ)
    prover sends c : Fin (b + 1) := 0, witness b
    output a + c.val

stale_error def runSendTypeOuter : PlainScript ℕ ℕ oneMessageProtocolSpec ℕ ℕ :=
  protocol
    input t, witness w
    prover runs b ← (pure w : ProbComp ℕ)
    prover sends a : Fin (b + 1) := 0
    output a.val

stale_error def runStaleInterface (I : OracleInterface ℕ) :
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

stale_error def stackLeakIntoOutput : PlainScript ℕ ℕ ProtocolSpec.done ℕ ℕ :=
  protocol
    input t, witness w
    prover runs b ← (pure w : ProbComp ℕ)
    prover runs c ← (pure (b + t) : ProbComp ℕ)
    output b, witness c

stale_error def stackLeakIntoOutputOracles :
    OracleScript ℕ natSlot.bundle ℕ natSlot.bundle OracleProtocolSpec.done ℕ ℕ :=
  protocol
    input t, oracles f : natSlot.bundle, witness w : ℕ
    prover runs b ← (pure w : ProbComp ℕ)
    output t, oracles (if b = 0 then f else f), witness b

stale_error def stackLeakIntoSendType : PlainScript ℕ ℕ oneMessageProtocolSpec ℕ ℕ :=
  protocol
    input t, witness w
    prover runs b ← (pure w : ProbComp ℕ)
    prover runs c ← (pure (b + t) : ProbComp ℕ)
    prover sends a : Fin (b + 1) := 0
    output a.val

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

end Choreo.NotationProverTests
