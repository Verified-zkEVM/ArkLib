/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import ArkLib.Interactive.ProtocolSpec
public import VCVio.OracleComp.SimSemantics.Append
public import VCVio.OracleComp.SimSemantics.QueryImpl.Compose

/-!
# Provers

A prover plays the prover's side of a protocol. At each of its own messages it computes the message
to send. At each challenge it waits for the challenge and continues from it. At the end of the
protocol it computes an output. Every step is an oracle computation, so the prover may query the
oracles of `ambient` (for example a random oracle) along the way.

For a plain protocol the prover type unfolds as follows, by `rfl`:

* at `done`, the prover computes its output, `OracleComp ambient (ProverOut ⟨⟩)`;
* at `message X rest`, it computes a message `x : X` together with its prover for `rest x`,
  `OracleComp ambient ((x : X) × ProverStrategy … (rest x) …)`;
* at `challenge C rest`, it computes how it answers every challenge, `OracleComp ambient ((c : C) →
  ProverStrategy … rest …)`.

## Main definitions

* `Generic.ProverStrategy roles ambient protocol ProverOut`: a prover for the protocol `protocol`
  with output `ProverOut tr` after the transcript `tr`. The role assignment `roles` makes it a plain
  prover (`plainRoles`) or an oracle prover (`oracleRoles`).
* `ProverStrategy ambient protocol ProverOut`: `Generic.ProverStrategy` at `plainRoles`, the prover
  of a plain protocol. `OracleProverStrategy` in `ArkLib.Interactive.Oracle.Prover` is the same at
  `oracleRoles`.
* `Readable.Prover`: the plain prover, written by recursion on the protocol.
* `Generic.ProverStrategy.simulate impl p`: the prover `p` with its oracle queries answered by
  `impl`.

## Main statements

* `ProverStrategy.done_eq`, `ProverStrategy.message_eq`, `ProverStrategy.challenge_eq`: the three
  cases above.
* `Readable.prover_eq`: `Readable.Prover` is the library's prover.
* `Generic.ProverStrategy.simulate_simulate`: answering the queries twice is answering them once
  with the composed implementation.
* `Generic.ProverStrategy.simulate_mapOutput`: answering the queries commutes with mapping the
  prover's output.

## Implementation notes

`Generic.ProverStrategy roles ambient protocol ProverOut` is PolyFun's focal strategy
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

/-- A prover for the protocol `protocol`, whose moves are assigned by the role assignment `roles`.
Every step is an oracle computation in `ambient`. The challenges reach the prover only as moves of
the protocol: it cannot query the challenge oracle. After the full transcript `tr` the prover
outputs a value of type `ProverOut tr`.

For plain protocols, `ProverStrategy.done_eq`, `ProverStrategy.message_eq` and
`ProverStrategy.challenge_eq` unfold this type case by case. `Readable.prover_eq` proves it equal to
`Readable.Prover`, which is written by recursion on the protocol. -/
abbrev Generic.ProverStrategy {P : PFunctor.{uA, 0}} (roles : PFunctor.Lens P rolePoly0)
    {ι : Type} (ambient : OracleSpec ι) (protocol : FreeM P Unit)
    (ProverOut : Generic.Transcript roles protocol → Type) :=
    Focal roles (OracleComp ambient) protocol ProverOut

/-- A prover for the plain protocol `protocol`: `Generic.ProverStrategy` at the role assignment
`plainRoles`. Every step is an oracle computation in `ambient`. After the full transcript `tr` the
prover outputs a value of type `ProverOut tr`. -/
abbrev ProverStrategy {ι : Type} (ambient : OracleSpec ι) (protocol : ProtocolSpec)
    (ProverOut : Transcript protocol → Type) := Generic.ProverStrategy plainRoles ambient
      protocol ProverOut

section Plain

variable {ι : Type} {ambient : OracleSpec ι}

/-- At the end of a plain protocol, the prover computes its output. -/
theorem ProverStrategy.done_eq (ProverOut : Transcript ProtocolSpec.done → Type) :
    ProverStrategy ambient ProtocolSpec.done ProverOut = OracleComp ambient (ProverOut ⟨⟩) := rfl

/-- At a message, the prover computes the message `x` together with its prover for the rest of
the protocol after `x`. -/
theorem ProverStrategy.message_eq (X : Type) (rest : X → ProtocolSpec)
    (ProverOut : Transcript (ProtocolSpec.message X rest) → Type) :
    ProverStrategy ambient (ProtocolSpec.message X rest) ProverOut =
      OracleComp ambient ((x : X) × ProverStrategy ambient (rest x) (fun tr => ProverOut ⟨x,
        tr⟩)) :=
  rfl

/-- At a challenge, the prover computes its prover for the rest of the protocol after each
challenge `c`. -/
theorem ProverStrategy.challenge_eq (C : Type) (rest : ProtocolSpec)
    (ProverOut : Transcript (ProtocolSpec.challenge C rest) → Type) :
    ProverStrategy ambient (ProtocolSpec.challenge C rest) ProverOut =
      OracleComp ambient ((c : C) → ProverStrategy ambient rest (fun tr => ProverOut ⟨c, tr⟩)) :=
  rfl

end Plain

namespace Readable

/-- The prover of a plain protocol, by recursion on the protocol. After the readable transcript
`tr` (`Readable.Transcript`) the prover outputs a value of type `ProverOut tr`. `prover_eq` proves
that it is the type `ProverStrategy` used by the library.

* At `done` the prover computes its output.
* At `message X rest` it computes a message `x : X` and its prover for `rest x`.
* At `challenge C rest` it computes, for every challenge `c : C`, its prover for `rest`.

The challenge case is written with PolyFun's constructor, since `ProtocolSpec.challenge` is not a
`match` pattern. -/
def Prover {ι : Type} (ambient : OracleSpec ι) :
    (protocol : ProtocolSpec) → (Transcript protocol → Type) → Type
  | ProtocolSpec.done, ProverOut => OracleComp ambient (ProverOut ⟨⟩)
  | ProtocolSpec.message X rest, ProverOut =>
    OracleComp ambient ((x : X) × Prover ambient (rest x) (fun tr => ProverOut ⟨x, tr⟩))
  | .liftBind (.challenge C) rest, ProverOut =>
    OracleComp ambient ((c : C) → Prover ambient (rest ()) (fun tr => ProverOut ⟨c, tr⟩))

/-- The readable prover `Readable.Prover` is the library's `ProverStrategy`. The
library indexes the output by its own transcripts, which `Transcript.ofTranscript` converts. -/
theorem prover_eq {ι : Type} (ambient : OracleSpec ι) :
    (protocol : ProtocolSpec) → (ProverOut : Transcript protocol → Type) →
      Prover ambient protocol ProverOut =
        ProverStrategy ambient protocol (fun tr => ProverOut
          (Transcript.ofTranscript tr))
  | ProtocolSpec.done, _ => rfl
  | ProtocolSpec.message X rest, ProverOut =>
    congrArg (fun F : X → Type => OracleComp ambient ((x : X) × F x))
      (funext fun x => prover_eq ambient (rest x) (fun tr => ProverOut ⟨x, tr⟩))
  | .liftBind (.challenge C) rest, ProverOut =>
    congrArg (fun F : C → Type => OracleComp ambient ((c : C) → F c))
      (funext fun c => prover_eq ambient (rest ()) (fun tr => ProverOut ⟨c, tr⟩))

end Readable

/-- The prover `p` with its `ambient` queries answered by `impl`: at every step it runs the step's
oracle computation through `simulateQ impl`.

This is PolyFun's map of strategies along `simulateQ impl`, written out so that its equations at a
node and at the leaf unfold in other modules. -/
def Generic.ProverStrategy.simulate {P : PFunctor.{uA, 0}} {roles : PFunctor.Lens P rolePoly0}
    {ι : Type} {ambient : OracleSpec ι} {m : Type → Type} [Monad m]
    (impl : QueryImpl ambient m) : {protocol : FreeM P Unit} →
    {ProverOut : Generic.Transcript roles protocol → Type} →
      Generic.ProverStrategy roles ambient protocol ProverOut →
      Focal roles m protocol ProverOut
  | .pure _, _, p => simulateQ impl p
  | .liftBind a _, _, p =>
    Choice.map .focal (owner roles a) (fun _ next => Generic.ProverStrategy.simulate impl next) <$>
      simulateQ impl p

/-- Lift a prover that uses only ambient queries into the interface with private coins. -/
abbrev Generic.ProverStrategy.withCoins {P : PFunctor.{uA, 0}} {roles : PFunctor.Lens P rolePoly0}
    {ι : Type} {ambient : OracleSpec ι} {protocol' : FreeM P Unit}
    {ProverOut : Generic.Transcript roles protocol' → Type}
    (p : Generic.ProverStrategy roles ambient protocol' ProverOut) :
    Generic.ProverStrategy roles (unifSpec + ambient) protocol' ProverOut :=
  p.simulate (QueryImpl.ofLift ambient (OracleComp (unifSpec + ambient)))

/-- At the end of the protocol, `Generic.ProverStrategy.simulate` answers the queries of the output
computation. -/
theorem Generic.ProverStrategy.simulate_done {P : PFunctor.{uA, 0}}
    {roles : PFunctor.Lens P rolePoly0} {ι : Type} {ambient : OracleSpec ι}
    {m : Type → Type} [Monad m] (impl : QueryImpl ambient m)
    {ProverOut : Generic.Transcript roles (Pure.pure (f := FreeM P) PUnit.unit) → Type}
    (p : Generic.ProverStrategy roles ambient (Pure.pure (f := FreeM P) PUnit.unit) ProverOut) :
    Generic.ProverStrategy.simulate impl p = (simulateQ impl p : m (ProverOut ⟨⟩)) := rfl

/-- At a node, `Generic.ProverStrategy.simulate` answers the queries of the step and continues with
`Generic.ProverStrategy.simulate` on each next prover. -/
theorem Generic.ProverStrategy.simulate_node {P : PFunctor.{uA, 0}}
    {roles : PFunctor.Lens P rolePoly0} {ι : Type} {ambient : OracleSpec ι}
    {m : Type → Type} [Monad m] (impl : QueryImpl ambient m) (a : P.A) (rest : P.B a → FreeM P Unit)
    {ProverOut : Generic.Transcript roles (.liftBind a rest) → Type}
    (p : Generic.ProverStrategy roles ambient (.liftBind a rest) ProverOut) :
    Generic.ProverStrategy.simulate impl p =
      Choice.map .focal (owner roles a)
        (fun _ next => Generic.ProverStrategy.simulate impl next) <$>
        simulateQ impl p := rfl

/-- Answering the queries of a prover built by an oracle computation `p` answers the queries of `p`,
then those of the prover it returns. -/
theorem Generic.ProverStrategy.simulate_joinSlot {P : PFunctor.{uA, 0}}
    {roles : PFunctor.Lens P rolePoly0} {ι : Type}
    {ambient : OracleSpec ι} {m : Type → Type} [Monad m] [LawfulMonad m]
    (impl : QueryImpl ambient m) {protocol : FreeM P Unit}
    {ProverOut : Generic.Transcript roles protocol → Type}
    (p : OracleComp ambient (Generic.ProverStrategy roles ambient protocol ProverOut)) :
    Generic.ProverStrategy.simulate impl (Strategy.joinSlot p) =
      Strategy.joinSlot (Generic.ProverStrategy.simulate impl <$> simulateQ impl p) := by
  cases protocol with
  | pure x =>
      simp only [Strategy.joinSlot, Generic.ProverStrategy.simulate, simulateQ_bind,
        bind_map_left, id_eq]
  | liftBind a rest =>
      rw [Generic.ProverStrategy.simulate_node]
      change _ <$> simulateQ impl (p >>= id) = (_ <$> simulateQ impl p) >>= id
      rw [simulateQ_bind, _root_.map_bind, bind_map_left]
      rfl

/-- Answering the queries with `G` and then with `F` is answering them once with `G` followed by
`F`. -/
theorem Generic.ProverStrategy.simulate_simulate {P : PFunctor.{uA, 0}}
    {roles : PFunctor.Lens P rolePoly0} {κ κ' : Type} {spec : OracleSpec κ} {spec' : OracleSpec κ'}
    {n : Type → Type} [Monad n] [LawfulMonad n] (F : QueryImpl spec' n)
    (G : QueryImpl spec (OracleComp spec')) :
    (protocol : FreeM P Unit) → {ProverOut : Generic.Transcript roles protocol → Type} →
    (p : Generic.ProverStrategy roles spec protocol ProverOut) →
    Generic.ProverStrategy.simulate F (Generic.ProverStrategy.simulate G p) =
      Generic.ProverStrategy.simulate ⟨fun q => simulateQ F (G q)⟩ p
  | .pure _, _, p => by
    rw [Generic.ProverStrategy.simulate_done, Generic.ProverStrategy.simulate_done,
      Generic.ProverStrategy.simulate_done]
    exact QueryImpl.simulateQ_simulateQ_eq_of_apply (fun _ => rfl) p
  | .liftBind a rest, _, p => by
    rw [Generic.ProverStrategy.simulate_node, Generic.ProverStrategy.simulate_node,
      Generic.ProverStrategy.simulate_node, simulateQ_map, Functor.map_map,
      QueryImpl.simulateQ_simulateQ_eq_mk_of_apply (fun _ => rfl) p]
    refine congrArg (· <$> _) (funext fun v => ?_)
    refine (congrFun (Choice.map_comp _ _ _ _) v).trans ?_
    exact congrArg (fun f => Choice.map .focal (owner roles a) f v)
      (funext fun x => funext fun r => Generic.ProverStrategy.simulate_simulate F G _ r)

/-- Answering each query with the same query leaves a prover unchanged. -/
theorem Generic.ProverStrategy.simulate_id' {P : PFunctor.{uA, 0}}
    {roles : PFunctor.Lens P rolePoly0} {κ : Type} {spec : OracleSpec κ} :
    (protocol : FreeM P Unit) → {ProverOut : Generic.Transcript roles protocol → Type} →
    (p : Generic.ProverStrategy roles spec protocol ProverOut) →
    Generic.ProverStrategy.simulate (QueryImpl.id' spec) p = p
  | .pure _, _, p => by
    rw [Generic.ProverStrategy.simulate_done]
    exact simulateQ_id' p
  | .liftBind a rest, _, p => by
    rw [Generic.ProverStrategy.simulate_node, simulateQ_id']
    refine (congrArg (· <$> p) (funext fun v => ?_)).trans (LawfulFunctor.id_map p)
    exact (congrArg (fun f => Choice.map .focal (owner roles a) f v)
      (funext fun x => funext fun r => Generic.ProverStrategy.simulate_id' _ r)).trans
      (congrFun (Choice.map_id _ _) v)

/-- Simulating a prover commutes with mapping its output. -/
theorem Generic.ProverStrategy.simulate_mapOutput {P : PFunctor.{uA, 0}}
    {roles : PFunctor.Lens P rolePoly0} {ι : Type} {ambient : OracleSpec.{0, 0} ι} {m : Type → Type}
    [Monad m] [LawfulMonad m] (impl : QueryImpl ambient m) :
    (protocol : FreeM P Unit) → {A B : Generic.Transcript roles protocol → Type} →
    (f : ∀ tr, A tr → B tr) → (p : Generic.ProverStrategy roles ambient protocol A) →
    Generic.ProverStrategy.simulate impl (Strategy.mapOutput f p) =
      Strategy.mapOutput f (Generic.ProverStrategy.simulate impl p)
  | .pure _, _, _, f, p => by
    change simulateQ impl (f _ <$> p) = f _ <$> simulateQ impl p
    rw [simulateQ_map]
  | .liftBind a rest, _, _, f, p => by
    rw [Generic.ProverStrategy.simulate_node, Generic.ProverStrategy.simulate_node]
    change _ <$> simulateQ impl (Choice.map .focal (owner roles a) _ <$> p) =
      Choice.map .focal (owner roles a) _ <$> (_ <$> simulateQ impl p)
    rw [simulateQ_map, Functor.map_map, Functor.map_map]
    refine congrArg (· <$> _) (funext fun v => ?_)
    refine (congrFun (Choice.map_comp _ _ _ _) v).trans ?_
    refine Eq.trans ?_ (congrFun (Choice.map_comp _ _ _ _) v).symm
    exact congrArg (fun g => Choice.map .focal (owner roles a) g v)
      (funext fun x => funext fun r => Generic.ProverStrategy.simulate_mapOutput impl _
        (fun tr => f ⟨x, tr⟩) r)

end Interactive
