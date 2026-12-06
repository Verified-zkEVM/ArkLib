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

A prover plays the prover's side of a protocol. At each of its own messages it computes the message
to send. At each challenge it waits for the challenge and continues from it. At the end of the
protocol it computes an output. Every step is an oracle computation, so the prover may query the
oracles of `ambient` (for example a random oracle) along the way.

For a plain protocol the prover type `Prover ambient protocol Out` unfolds as follows, by `rfl`:

* at `done`, the prover computes its output, `OracleComp ambient (Out ⟨⟩)`;
* at `message X rest`, it computes a message `x : X` together with its prover for `rest x`,
  `OracleComp ambient ((x : X) × Prover ambient (rest x) …)`;
* at `challenge C rest`, it computes how it answers every challenge,
  `OracleComp ambient (C → Prover ambient rest …)`.

## Main definitions

* `Prover ambient protocol Out`: a prover for the plain protocol `protocol`. After a run whose
  public messages are `msgs`, it outputs a value of type `Out msgs`.
* `Readable.Prover`: the plain prover written by recursion on the protocol, with its output indexed
  by the readable transcript.
* `Generic.Prover roles ambient protocol ProverOut`: the prover shared by plain and oracle
  protocols, with output `ProverOut tr` after the transcript `tr`. The role assignment `roles`
  makes it a plain prover (`plainRoles`) or an oracle prover (`oracleRoles`).
* `Generic.Prover.simulate impl p`: the prover `p` with its oracle queries answered by `impl`.

## Main statements

* `Prover.done_eq`, `Prover.message_eq`, `Prover.challenge_eq`: the three cases above.
* `Readable.prover_eq`: `Readable.Prover` is the generic prover at `plainRoles`.
* `Generic.Prover.simulate_simulate`: answering the queries twice is answering them once with the
  composed implementation.

## Implementation notes

`Generic.Prover roles ambient protocol ProverOut` is PolyFun's focal strategy
`Focal roles (OracleComp ambient) protocol ProverOut`. The role assignment `roles` says who makes
each move. At each node PolyFun's `Choice` gives the focal party a pair `(x : X) × next x` at its
own moves and a function `(x : X) → next x` at the other party's moves. `Strategy` puts an effect,
here an oracle computation, before every node and at the leaf.
-/

@[expose] public section

universe uA

namespace Interactive

open Interaction

open PFunctor FreeM Interaction.TwoParty.Lens OracleComp

namespace Generic

/-- A prover for the protocol tree `protocol`, whose moves are assigned by the role assignment
`roles`. Every step is an oracle computation in `ambient`. The challenges reach the prover only as
moves of the protocol: it cannot query the challenge oracle. After the full transcript `tr` the
prover outputs a value of type `ProverOut tr`.

This is the form shared by plain and oracle protocols. A plain protocol's prover is
`Interactive.Prover ambient protocol Out`. -/
abbrev Prover {P : PFunctor.{uA, 0}} (roles : PFunctor.Lens P rolePoly0)
    {ι : Type} (ambient : OracleSpec ι) (protocol : FreeM P Unit)
    (ProverOut : Generic.Transcript roles protocol → Type) := Focal roles (OracleComp ambient)
      protocol ProverOut

end Generic

/-- A prover for the plain protocol `protocol`. At each of its messages it computes the message, and
at each challenge it continues from the challenge. Every step is an oracle computation in
`ambient`. After a run whose public messages are `msgs`, the prover outputs a value of type
`Out msgs`.

This is the generic prover `Generic.Prover` at the plain role assignment `plainRoles`. -/
abbrev Prover {ι : Type} (ambient : OracleSpec ι) (protocol : Protocol)
    (Out : PublicMessages protocol → Type) : Type :=
  Generic.Prover plainRoles ambient protocol (fun tr => Out tr.publicMessages)

section Plain

variable {ι : Type} {ambient : OracleSpec ι}

/-- At the end of a plain protocol, the prover computes its output. -/
theorem Prover.done_eq (Out : PublicMessages Protocol.done → Type) :
    Prover ambient Protocol.done Out = OracleComp ambient (Out ⟨⟩) := rfl

/-- At a message, the prover computes the message `x` together with its prover for the rest of
the protocol after `x`. -/
theorem Prover.message_eq (X : Type) (rest : X → Protocol)
    (Out : PublicMessages (Protocol.message X rest) → Type) :
    Prover ambient (Protocol.message X rest) Out =
      OracleComp ambient ((x : X) × Prover ambient (rest x) (fun msgs => Out ⟨x, msgs⟩)) :=
  rfl

/-- At a challenge, the prover computes its prover for the rest of the protocol after each
challenge. The public messages record the placeholder `()` for the challenge. -/
theorem Prover.challenge_eq (C : Type) (rest : Protocol)
    (Out : PublicMessages (Protocol.challenge C rest) → Type) :
    Prover ambient (Protocol.challenge C rest) Out =
      OracleComp ambient (C → Prover ambient rest (fun msgs => Out ⟨(), msgs⟩)) :=
  rfl

end Plain

namespace Readable

/-- The prover of a plain protocol, by recursion on the protocol. After the readable transcript
`tr` (`Readable.Transcript`) the prover outputs a value of type `ProverOut tr`. `prover_eq` proves
that it is the type `Interactive.Generic.Prover plainRoles` used by the library.

* At `done` the prover computes its output.
* At `message X rest` it computes a message `x : X` and its prover for `rest x`.
* At `challenge C rest` it computes, for every challenge `c : C`, its prover for `rest`.

The challenge case is written with PolyFun's constructor, since `Protocol.challenge` is not a
`match` pattern. -/
def Prover {ι : Type} (ambient : OracleSpec ι) :
    (protocol : Protocol) → (Transcript protocol → Type) → Type
  | Protocol.done, ProverOut => OracleComp ambient (ProverOut ⟨⟩)
  | Protocol.message X rest, ProverOut =>
    OracleComp ambient ((x : X) × Prover ambient (rest x) (fun tr => ProverOut ⟨x, tr⟩))
  | .liftBind (.challenge C) rest, ProverOut =>
    OracleComp ambient ((c : C) → Prover ambient (rest ()) (fun tr => ProverOut ⟨c, tr⟩))

/-- The readable prover `Readable.Prover` is the library's `Interactive.Generic.Prover plainRoles`. The
library indexes the output by its own transcripts, which `Transcript.ofTranscript` converts. -/
theorem prover_eq {ι : Type} (ambient : OracleSpec ι) :
    (protocol : Protocol) → (ProverOut : Transcript protocol → Type) →
      Prover ambient protocol ProverOut =
        Interactive.Generic.Prover plainRoles ambient protocol (fun tr => ProverOut
          (Transcript.ofTranscript tr))
  | Protocol.done, _ => rfl
  | Protocol.message X rest, ProverOut =>
    congrArg (fun F : X → Type => OracleComp ambient ((x : X) × F x))
      (funext fun x => prover_eq ambient (rest x) (fun tr => ProverOut ⟨x, tr⟩))
  | .liftBind (.challenge C) rest, ProverOut =>
    congrArg (fun F : C → Type => OracleComp ambient ((c : C) → F c))
      (funext fun c => prover_eq ambient (rest ()) (fun tr => ProverOut ⟨c, tr⟩))

end Readable

namespace Generic

/-- The prover `p` with its `ambient` queries answered by `impl`: at every step it runs the step's
oracle computation through `simulateQ impl`.

This is PolyFun's map of strategies along `simulateQ impl`, written out so that its equations at a
node and at the leaf unfold in other modules. -/
def Prover.simulate {P : PFunctor.{uA, 0}} {roles : PFunctor.Lens P rolePoly0}
    {ι : Type} {ambient : OracleSpec ι} {m : Type → Type} [Monad m]
    (impl : QueryImpl ambient m) : {protocol : FreeM P Unit} →
    {ProverOut : Generic.Transcript roles protocol → Type} → Generic.Prover roles ambient protocol ProverOut →
      Focal roles m protocol ProverOut
  | .pure _, _, p => simulateQ impl p
  | .liftBind a _, _, p =>
    Choice.map .focal (owner roles a) (fun _ next => Generic.Prover.simulate impl next) <$> simulateQ impl p

/-- Lift a prover that uses only ambient queries into the interface with private coins. -/
abbrev Prover.withCoins {P : PFunctor.{uA, 0}} {roles : PFunctor.Lens P rolePoly0}
    {ι : Type} {ambient : OracleSpec ι} {protocol' : FreeM P Unit} {ProverOut : Generic.Transcript roles
      protocol' → Type}
    (p : Generic.Prover roles ambient protocol' ProverOut) : Generic.Prover roles (unifSpec + ambient)
      protocol' ProverOut :=
  p.simulate (QueryImpl.ofLift ambient (OracleComp (unifSpec + ambient)))

/-- At the end of the protocol, `Generic.Prover.simulate` answers the queries of the output computation. -/
theorem Prover.simulate_done {P : PFunctor.{uA, 0}} {roles : PFunctor.Lens P rolePoly0}
    {ι : Type} {ambient : OracleSpec ι} {m : Type → Type} [Monad m]
    (impl : QueryImpl ambient m)
    {ProverOut : Generic.Transcript roles (Pure.pure (f := FreeM P) PUnit.unit) → Type}
    (p : Generic.Prover roles ambient (Pure.pure (f := FreeM P) PUnit.unit) ProverOut) :
    Generic.Prover.simulate impl p = (simulateQ impl p : m (ProverOut ⟨⟩)) := rfl

/-- At a node, `Generic.Prover.simulate` answers the queries of the step and continues with
`Generic.Prover.simulate` on each next prover. -/
theorem Prover.simulate_node {P : PFunctor.{uA, 0}} {roles : PFunctor.Lens P rolePoly0}
    {ι : Type} {ambient : OracleSpec ι} {m : Type → Type} [Monad m]
    (impl : QueryImpl ambient m) (a : P.A) (rest : P.B a → FreeM P Unit)
    {ProverOut : Generic.Transcript roles (.liftBind a rest) → Type}
    (p : Generic.Prover roles ambient (.liftBind a rest) ProverOut) :
    Generic.Prover.simulate impl p =
      Choice.map .focal (owner roles a) (fun _ next => Generic.Prover.simulate impl next) <$>
        simulateQ impl p := rfl

/-- Answering the queries of a prover built by an oracle computation `p` answers the queries of `p`,
then those of the prover it returns. -/
theorem Prover.simulate_joinSlot {P : PFunctor.{uA, 0}}
    {roles : PFunctor.Lens P rolePoly0} {ι : Type}
    {ambient : OracleSpec ι} {m : Type → Type} [Monad m] [LawfulMonad m]
    (impl : QueryImpl ambient m) {protocol : FreeM P Unit}
    {ProverOut : Generic.Transcript roles protocol → Type} (p : OracleComp ambient (Generic.Prover roles ambient
      protocol ProverOut)) :
    Generic.Prover.simulate impl (Strategy.joinSlot p) =
      Strategy.joinSlot (Generic.Prover.simulate impl <$> simulateQ impl p) := by
  cases protocol with
  | pure x =>
      simp only [Strategy.joinSlot, Generic.Prover.simulate, simulateQ_bind, bind_map_left, id_eq]
  | liftBind a rest =>
      rw [Generic.Prover.simulate_node]
      change _ <$> simulateQ impl (p >>= id) = (_ <$> simulateQ impl p) >>= id
      rw [simulateQ_bind, _root_.map_bind, bind_map_left]
      rfl

/-- Answering the queries with `G` and then with `F` is answering them once with `G` followed by
`F`. -/
theorem Prover.simulate_simulate {P : PFunctor.{uA, 0}} {roles : PFunctor.Lens P rolePoly0}
    {κ κ' : Type} {spec : OracleSpec κ} {spec' : OracleSpec κ'}
    {n : Type → Type} [Monad n] [LawfulMonad n]
    (F : QueryImpl spec' n) (G : QueryImpl spec (OracleComp spec')) :
    (protocol : FreeM P Unit) → {ProverOut : Generic.Transcript roles protocol → Type} →
    (p : Generic.Prover roles spec protocol ProverOut) →
    Generic.Prover.simulate F (Generic.Prover.simulate G p) = Generic.Prover.simulate ⟨fun q => simulateQ F (G q)⟩ p
  | .pure _, _, p => by
    rw [Generic.Prover.simulate_done, Generic.Prover.simulate_done, Generic.Prover.simulate_done]
    exact QueryImpl.simulateQ_simulateQ_eq_of_apply (fun _ => rfl) p
  | .liftBind a rest, _, p => by
    rw [Generic.Prover.simulate_node, Generic.Prover.simulate_node, Generic.Prover.simulate_node, simulateQ_map,
      Functor.map_map, QueryImpl.simulateQ_simulateQ_eq_mk_of_apply (fun _ => rfl) p]
    refine congrArg (· <$> _) (funext fun v => ?_)
    refine (congrFun (Choice.map_comp _ _ _ _) v).trans ?_
    exact congrArg (fun f => Choice.map .focal (owner roles a) f v)
      (funext fun x => funext fun r => Generic.Prover.simulate_simulate F G _ r)

end Generic


end Interactive
