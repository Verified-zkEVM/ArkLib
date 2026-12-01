/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import ArkLib.Interactive.Protocol
public import VCVio.OracleComp.SimSemantics.Append
public import VCVio.OracleComp.SimSemantics.QueryImpl.Compose

/-!
# Provers

A prover plays the prover's side of a protocol. At each of its own messages it computes the
message to send. At each challenge it waits for the challenge and continues from it. At the end
of the protocol it computes an output. Every step is an oracle computation, so the prover may
query the oracles of `ambient` (for example a random oracle) along the way.

## Plain protocols

For a plain protocol the prover type unfolds as follows. Each line is a `rfl` theorem below.

* `Prover.done_eq`: at `done`, the prover computes its output,
  `OracleComp ambient (Out ⟨⟩)`.
* `Prover.message_eq`: at `message X rest`, the prover computes a message `x : X` together with
  its prover for `rest x`, `OracleComp ambient ((x : X) × Prover … (rest x) …)`.
* `Prover.challenge_eq`: at `challenge C rest`, the prover computes how it answers every
  challenge, `OracleComp ambient ((c : C) → Prover … rest …)`.

`Readable.Prover` writes the same type from scratch by recursion on the protocol, without
PolyFun, and `Readable.prover_eq` proves that the two types are equal.

## How the definition uses PolyFun

`Prover l ambient s Out` is PolyFun's focal strategy `Focal l (OracleComp ambient) s Out`. The
signature lens `l` says who makes each move: with `plainSig` the prover sends messages and the
verifier sends challenges. With `oracleSig` the prover also sends oracle messages, and the same
definition gives the prover of an oracle protocol. At each node PolyFun's `Choice` gives the
focal party a pair `(x : X) × next x` at its own moves and a function `(x : X) → next x` at the
other party's moves. `Strategy` puts an effect, here an oracle computation, before every node and
at the leaf.
-/

@[expose] public section

universe uA

namespace Interactive

open Interaction

open PFunctor FreeM Interaction.TwoParty.Lens OracleComp

/-- A prover for the protocol `s`, whose moves are assigned by the signature lens `l`. Every
step is an oracle computation in `ambient`. The prover cannot query the verifier's challenge
service: challenges reach it only as moves of the protocol. After the full transcript `tr` the
prover outputs a value of type `Out tr`.

For plain protocols, `Prover.done_eq`, `Prover.message_eq` and `Prover.challenge_eq` unfold this
type case by case, and `Readable.Prover` gives a definition from scratch. -/
abbrev Prover {P : PFunctor.{uA, 0}} (l : PFunctor.Lens P rolePoly0)
    {ι : Type} (ambient : OracleSpec ι) (s : FreeM P Unit)
    (Out : Transcript l s → Type) := Focal l (OracleComp ambient) s Out

section Plain

variable {ι : Type} {ambient : OracleSpec ι}

/-- At the end of a plain protocol, the prover computes its output. -/
theorem Prover.done_eq (Out : Transcript plainSig Protocol.done → Type) :
    Prover plainSig ambient Protocol.done Out = OracleComp ambient (Out ⟨⟩) := rfl

/-- At a message, the prover computes the message `x` together with its prover for the rest of
the protocol after `x`. -/
theorem Prover.message_eq (X : Type) (rest : X → Protocol)
    (Out : Transcript plainSig (Protocol.message X rest) → Type) :
    Prover plainSig ambient (Protocol.message X rest) Out =
      OracleComp ambient ((x : X) × Prover plainSig ambient (rest x) (fun tr => Out ⟨x, tr⟩)) :=
  rfl

/-- At a challenge, the prover computes its prover for the rest of the protocol after each
challenge `c`. -/
theorem Prover.challenge_eq (C : Type) (rest : Protocol)
    (Out : Transcript plainSig (Protocol.challenge C rest) → Type) :
    Prover plainSig ambient (Protocol.challenge C rest) Out =
      OracleComp ambient ((c : C) → Prover plainSig ambient rest (fun tr => Out ⟨c, tr⟩)) :=
  rfl

end Plain

namespace Readable

/-- The prover of a plain protocol, defined from scratch by recursion on the protocol. This is
the definition to read first. After the readable transcript `tr` (`Readable.Transcript`) the
prover outputs a value of type `Out tr`. `prover_eq` proves that it is the type
`Interactive.Prover plainSig` used by the library.

* At `done` the prover computes its output.
* At `message X rest` it computes a message `x : X` and its prover for `rest x`.
* At `challenge C rest` it computes, for every challenge `c : C`, its prover for `rest`.

The challenge case is written with PolyFun's constructor, since `Protocol.challenge` is not a
`match` pattern. -/
def Prover {ι : Type} (ambient : OracleSpec ι) :
    (s : Protocol) → (Transcript s → Type) → Type
  | Protocol.done, Out => OracleComp ambient (Out ⟨⟩)
  | Protocol.message X rest, Out =>
    OracleComp ambient ((x : X) × Prover ambient (rest x) (fun tr => Out ⟨x, tr⟩))
  | .liftBind (.challenge C) rest, Out =>
    OracleComp ambient ((c : C) → Prover ambient (rest ()) (fun tr => Out ⟨c, tr⟩))

/-- The prover defined from scratch is the library's prover. The library indexes the output by
its own transcripts, which `Transcript.ofTranscript` converts. -/
theorem prover_eq {ι : Type} (ambient : OracleSpec ι) :
    (s : Protocol) → (Out : Transcript s → Type) →
      Prover ambient s Out =
        Interactive.Prover plainSig ambient s (fun tr => Out (Transcript.ofTranscript tr))
  | Protocol.done, _ => rfl
  | Protocol.message X rest, Out =>
    congrArg (fun F : X → Type => OracleComp ambient ((x : X) × F x))
      (funext fun x => prover_eq ambient (rest x) (fun tr => Out ⟨x, tr⟩))
  | .liftBind (.challenge C) rest, Out =>
    congrArg (fun F : C → Type => OracleComp ambient ((c : C) → F c))
      (funext fun c => prover_eq ambient (rest ()) (fun tr => Out ⟨c, tr⟩))

end Readable

/-- Interpret each prover slot through an oracle handler, node by node and at the leaf.

The recursion is the generic strategy map at this homomorphism, written out so that its node and
leaf equations are available to importing modules. -/
def Prover.simulate {P : PFunctor.{uA, 0}} {l : PFunctor.Lens P rolePoly0}
    {ι : Type} {ambient : OracleSpec ι} {m : Type → Type} [Monad m]
    (impl : QueryImpl ambient m) : {s : FreeM P Unit} →
    {Out : Transcript l s → Type} → Prover l ambient s Out → Focal l m s Out
  | .pure _, _, p => simulateQ impl p
  | .liftBind a _, _, p =>
    Choice.map .focal (owner l a) (fun _ next => Prover.simulate impl next) <$> simulateQ impl p

/-- At a leaf, simulation interprets the prover's final action. -/
theorem Prover.simulate_done {P : PFunctor.{uA, 0}} {l : PFunctor.Lens P rolePoly0}
    {ι : Type} {ambient : OracleSpec ι} {m : Type → Type} [Monad m]
    (impl : QueryImpl ambient m)
    {Out : Transcript l (Pure.pure (f := FreeM P) PUnit.unit) → Type}
    (p : Prover l ambient (Pure.pure (f := FreeM P) PUnit.unit) Out) :
    Prover.simulate impl p = (simulateQ impl p : m (Out ⟨⟩)) := rfl

/-- At a node, simulation interprets the slot and simulates every continuation. -/
theorem Prover.simulate_node {P : PFunctor.{uA, 0}} {l : PFunctor.Lens P rolePoly0}
    {ι : Type} {ambient : OracleSpec ι} {m : Type → Type} [Monad m]
    (impl : QueryImpl ambient m) (a : P.A) (rest : P.B a → FreeM P Unit)
    {Out : Transcript l (.liftBind a rest) → Type}
    (p : Prover l ambient (.liftBind a rest) Out) :
    Prover.simulate impl p =
      Choice.map .focal (owner l a) (fun _ next => Prover.simulate impl next) <$>
        simulateQ impl p := rfl

/-- Simulation interprets a computation that constructs a prover, then simulates its moves. -/
theorem Prover.simulate_joinSlot {P : PFunctor.{uA, 0}}
    {l : PFunctor.Lens P rolePoly0} {ι : Type}
    {ambient : OracleSpec ι} {m : Type → Type} [Monad m] [LawfulMonad m]
    (impl : QueryImpl ambient m) {s : FreeM P Unit}
    {Out : Transcript l s → Type} (p : OracleComp ambient (Prover l ambient s Out)) :
    Prover.simulate impl (Strategy.joinSlot p) =
      Strategy.joinSlot (Prover.simulate impl <$> simulateQ impl p) := by
  cases s with
  | pure x =>
      simp only [Strategy.joinSlot, Prover.simulate, simulateQ_bind, bind_map_left, id_eq]
  | liftBind a rest =>
      rw [Prover.simulate_node]
      change _ <$> simulateQ impl (p >>= id) = (_ <$> simulateQ impl p) >>= id
      rw [simulateQ_bind, _root_.map_bind, bind_map_left]
      rfl

/-- Simulating a simulated prover composes the two handlers. -/
theorem Prover.simulate_simulate {P : PFunctor.{uA, 0}} {l : PFunctor.Lens P rolePoly0}
    {κ κ' : Type} {spec : OracleSpec κ} {spec' : OracleSpec κ'}
    {n : Type → Type} [Monad n] [LawfulMonad n]
    (F : QueryImpl spec' n) (G : QueryImpl spec (OracleComp spec')) :
    (s : FreeM P Unit) → {Out : Transcript l s → Type} →
    (p : Prover l spec s Out) →
    Prover.simulate F (Prover.simulate G p) = Prover.simulate ⟨fun q => simulateQ F (G q)⟩ p
  | .pure _, _, p => by
    rw [Prover.simulate_done, Prover.simulate_done, Prover.simulate_done]
    exact QueryImpl.simulateQ_simulateQ_eq_of_apply (fun _ => rfl) p
  | .liftBind a rest, _, p => by
    rw [Prover.simulate_node, Prover.simulate_node, Prover.simulate_node, simulateQ_map,
      Functor.map_map, QueryImpl.simulateQ_simulateQ_eq_mk_of_apply (fun _ => rfl) p]
    refine congrArg (· <$> _) (funext fun v => ?_)
    refine (congrFun (Choice.map_comp _ _ _ _) v).trans ?_
    exact congrArg (fun f => Choice.map .focal (owner l a) f v)
      (funext fun x => funext fun r => Prover.simulate_simulate F G _ r)

end Interactive
