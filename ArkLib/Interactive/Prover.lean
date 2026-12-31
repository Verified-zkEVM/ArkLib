/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import ArkLib.Interactive.ProtocolSpec
public import ToMathlib.Control.StateT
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
* `Generic.ProverStrategy.simulateWithState` passes a handler state from one move to the next.

## Main statements

* `ProverStrategy.done_eq`, `ProverStrategy.message_eq`, `ProverStrategy.challenge_eq`: the three
  cases above.
* `Readable.prover_eq`: `Readable.Prover` is the library's prover.
* `Generic.ProverStrategy.simulate_simulate`: answering the queries twice is answering them once
  with the composed implementation.
* `Generic.ProverStrategy.simulate_mapOutput`: answering the queries commutes with mapping the
  prover's output.
* `Generic.ProverStrategy.run_simulateWithState` compares the resulting run with an execution
  in the state monad against the lifted counterpart.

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

namespace Generic.ProverStrategy

variable {P : PFunctor.{uA, 0}} {roles : PFunctor.Lens P rolePoly0}
  {ι : Type} {ambient : OracleSpec ι} {m : Type → Type} [Monad m] {σ : Type}

/-- Simulate each prover action from the state left by the previous action. At a receiving
node all continuations inherit the same state until the incoming move selects one. The final
output includes the state after the leaf action, so it also accounts for queries made there. -/
def simulateWithState (impl : QueryImpl ambient (StateT σ m)) :
    {protocol : FreeM P Unit} → {ProverOut : Generic.Transcript roles protocol → Type} →
    σ → Generic.ProverStrategy roles ambient protocol ProverOut →
    Focal roles m protocol (fun tr => ProverOut tr × σ)
  | .pure _, _, state, prover => (simulateQ impl prover).run state
  | .liftBind a _, _, state, prover =>
    (fun result => Choice.map .focal (owner roles a)
      (fun _ next => simulateWithState impl result.2 next) result.1) <$>
        (simulateQ impl prover).run state

/-- The last simulation step returns the output and the state of the output computation. -/
theorem simulateWithState_done (impl : QueryImpl ambient (StateT σ m)) (state : σ)
    {ProverOut : Generic.Transcript roles (Pure.pure (f := FreeM P) PUnit.unit) → Type}
    (prover : Generic.ProverStrategy roles ambient
      (Pure.pure (f := FreeM P) PUnit.unit) ProverOut) :
    simulateWithState impl state prover =
      ((simulateQ impl prover).run state : m (ProverOut ⟨⟩ × σ)) := rfl

/-- At a node, the state passed to the next prover includes exactly the effects through
the current move. This exposes the state at each interaction boundary. -/
theorem simulateWithState_node (impl : QueryImpl ambient (StateT σ m)) (state : σ)
    (a : P.A) (rest : P.B a → FreeM P Unit)
    {ProverOut : Generic.Transcript roles (.liftBind a rest) → Type}
    (prover : Generic.ProverStrategy roles ambient (.liftBind a rest) ProverOut) :
    simulateWithState impl state prover =
      (fun result => Choice.map .focal (owner roles a)
        (fun _ next => simulateWithState impl result.2 next) result.1) <$>
          (simulateQ impl prover).run state := rfl

variable [LawfulMonad m]

/-- A lifted stateless handler leaves the state untouched. Forgetting it at the leaf gives
the ordinary simulation as a strategy, before choosing any counterpart. -/
theorem mapOutput_simulateWithState_liftTarget (impl : QueryImpl ambient m) (state : σ) :
    (protocol : FreeM P Unit) → {ProverOut : Generic.Transcript roles protocol → Type} →
    (prover : Generic.ProverStrategy roles ambient protocol ProverOut) →
    Strategy.mapOutput (B := ProverOut) (fun _ => Prod.fst)
      (simulateWithState (impl.liftTarget (StateT σ m)) state prover) = simulate impl prover
  | .pure _, _, prover => by
    change Prod.fst <$> (simulateQ (impl.liftTarget (StateT σ m)) prover).run state =
      simulateQ impl prover
    rw [simulateQ_liftTarget, StateT.run_liftM, LawfulMonad.bind_pure_comp, Functor.map_map]
    exact LawfulFunctor.id_map _
  | .liftBind a rest, _, prover => by
    rw [simulateWithState_node, simulate_node, simulateQ_liftTarget, StateT.run_liftM,
      LawfulMonad.bind_pure_comp]
    change Choice.map .focal (owner roles a) _ <$> (_ <$> (_ <$> simulateQ impl prover)) = _
    rw [Functor.map_map, Functor.map_map]
    refine congrArg (· <$> _) (funext fun payload => ?_)
    refine (congrFun (Choice.map_comp _ _ _ _) payload).trans ?_
    exact congrArg (fun f => Choice.map .focal (owner roles a) f payload)
      (funext fun _ => funext fun next =>
        mapOutput_simulateWithState_liftTarget impl state _ next)

/-- Lift the other party's actions through `StateT` without giving it access to the prover's
state. This is the counterpart used to compare the two ways of running a simulation. -/
def liftCounterpart (σ : Type) :
    {protocol : FreeM P Unit} → {Out : Generic.Transcript roles protocol → Type} →
    Counterpart roles m protocol Out → Counterpart roles (StateT σ m) protocol Out
  | .pure _, _, other => liftM other
  | .liftBind a _, _, other =>
    Choice.map .counterpart (owner roles a) (fun _ next => liftCounterpart σ next) <$>
      (liftM other : StateT σ m _)

private theorem step_state {X R S : Type} {A A' B : X → Type}
    (role : Interaction.TwoParty.Role) (state : σ)
    (action : StateT σ m (Choice .focal role X A)) (other : m (Choice .counterpart role X B))
    (next : σ → ∀ x, A x → A' x) (pack : R × σ → S)
    (left : ∀ x, A' x → B x → m S) (right : ∀ x, A x → B x → StateT σ m R)
    (h : ∀ state x p c, left x (next state x p) c = pack <$> (right x p c).run state) :
    step role .focalFirst
      ((fun result => Choice.map .focal role (next result.2) result.1) <$> action.run state)
      other left =
      pack <$> (step role .focalFirst action (liftM other) right).run state := by
  cases role <;> simp only [step, Schedule.seq, bind_map_left, Choice.map, StateT.run_bind,
    StateT.run_liftM, bind_assoc, LawfulMonad.pure_bind, _root_.map_bind, h]

/-- Running the state-threading prover in `m` agrees with running both parties in `StateT σ m`
from the same initial state. The map pairs the final state with the prover output and leaves
the transcript and counterpart output unchanged. This equality holds before interpreting any
remaining effects in `m`. -/
theorem run_simulateWithState (impl : QueryImpl ambient (StateT σ m)) :
    (protocol : FreeM P Unit) → {ProverOut Out : Generic.Transcript roles protocol → Type} →
    (state : σ) → (prover : Generic.ProverStrategy roles ambient protocol ProverOut) →
    (other : Counterpart roles m protocol Out) →
    Interaction.TwoParty.Lens.run protocol (simulateWithState impl state prover) other =
      (fun result => ⟨result.1.1, (result.1.2.1, result.2), result.1.2.2⟩) <$>
        (Interaction.TwoParty.Lens.run protocol (simulate impl prover)
          (liftCounterpart σ other)).run state
  | .pure ⟨⟩, _, _, state, prover, other => by
    rw [run_pure, run_pure]
    simp only [simulateWithState, simulate, liftCounterpart, StateT.run_bind, StateT.run_liftM,
      StateT.run_pure, bind_assoc, LawfulMonad.pure_bind, _root_.map_bind,
      LawfulApplicative.map_pure]
  | .liftBind a rest, _, _, state, prover, other => by
    rw [run_node, run_node, simulateWithState_node, simulate_node, liftCounterpart, step_map]
    refine step_state _ state _ _ (fun st _ next => simulateWithState impl st next) _ _ _ ?_
    intro st x next counterpart
    rw [run_simulateWithState impl (rest (roles.toFunB a x)), bind_map_left, StateT.run_bind,
      _root_.map_bind]
    simp only [StateT.run_pure, LawfulApplicative.map_pure]

end Generic.ProverStrategy

end Interactive
