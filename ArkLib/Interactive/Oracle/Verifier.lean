/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import ArkLib.Interactive.Execution
public import ArkLib.Interactive.Oracle.Message
public import ArkLib.Relation.OracleBundle
public import VCVio.OracleComp.SimSemantics.QueryImpl.Compose

/-!
# Oracle verifiers

In an interactive oracle proof (IOP) the verifier gets oracle access to the prover's messages.
It may query a message, for example to evaluate a committed polynomial at a point, but it does
not read the message. An oracle reduction also gives the verifier oracle access to the input,
and its output includes new oracles. This file defines that verifier and its run.

An oracle verifier makes one decision, after the interaction has ended. It reads the input
statement and its view of the run, in which each oracle message is only a marker. It may query
the oracles of `ambient`, the input oracles and the oracle messages of the run, but it never
reads the values of the oracles. It then either rejects or outputs a statement, together with
output oracles (`outputMap`). The output oracles are implemented from the input oracles and the
oracle messages on the path alone, without `ambient`.

The oracles that a decision may query depend on the shape path of the run: `pathBundle` joins
the input oracles with the oracle messages on the path (`ArkLib.Interactive.Oracle.Message`).
An output oracle is one `OracleMap`: concrete data, an implementation of its queries, and the law
that the two agree.

`Readable.OracleVerifier` states the decision and the output map on the readable view
(`Readable.ViewTranscript`), which leaves out the oracle messages.
`Readable.OracleVerifier.equiv` identifies it with the library's `OracleVerifier`, which splits
the view into its shape path and the moves along that path.

## Running an oracle verifier

`OracleVerifier.run V stmt data prover` is the oracle form of `Verifier.run`
(`ArkLib/Interactive/Execution.lean`). The prover plays against the sampler. Then the decision
runs on the view, and its queries to the input oracles and the oracle messages are answered from
`data` and the messages in the transcript. On acceptance, the output is the output statement
together with the data of the output oracles. `OracleVerifier.run_eq` unfolds the run, and
`run_eq_decideWith` writes it with `decideWith`, the decision with its oracle queries answered.

`OracleVerifier.executeWith` is the shared mechanism behind `run` and the logged runs. It takes
an interpretation of the interaction and of the decision, each of which may also return a trace.
-/

@[expose] public section

universe v v'

namespace Interactive

open Interaction

open PFunctor FreeM Interaction.TwoParty.Lens OracleComp Oracle


/-- The bundle a decision at path `p` may query: the input bundle and the path
oracle messages. -/
abbrev pathBundle (inputs : OracleBundle)
    (s : OracleProtocol) (p : Path s) : OracleBundle :=
  inputs.sum (oracleMessageBundle s p)

/-- A passive oracle verifier. The output statement type `T p` and the output oracle bundle
`outputs p` are indexed by the public shape path `p` of the run, so a public message may change
both. A verifier with one output type and bundle uses constant functions of the path.

`Readable.OracleVerifier` gives the same verifier on the full view, and
`Readable.OracleVerifier.equiv` identifies the two forms. -/
structure OracleVerifier {ι : Type} (ambient : OracleSpec ι)
    (s : OracleProtocol) (S : Type) (T : Path s → Type)
    (inputs : OracleBundle) (outputs : Path s → OracleBundle) where
  /-- The decision has query access to inputs and path oracle messages, never their raw values. -/
  decide : S → (p : Path s) → View s p →
    OptionT (OracleComp (ambient + (pathBundle inputs s p).spec)) (T p)
  /-- The output interface may use the public statement and verifier view. -/
  outputMap : S → (p : Path s) → View s p →
    OracleMap (pathBundle inputs s p) (outputs p)

/-- The output statement paired with the concrete output oracle data, at each shape path. -/
abbrev OracleVerifier.Output {s : OracleProtocol} (T : Path s → Type)
    (outputs : Path s → OracleBundle) (p : Path s) : Type :=
  T p × (outputs p).Data

namespace Readable

/-- The oracle verifier of an oracle protocol, stated on the readable view. This is the definition
to read first.

After the interaction, `decide` reads the input statement and the view `v` of the run
(`Readable.ViewTranscript`), which leaves out the oracle messages. It may query `ambient`, the
input oracles `inputs` and the oracle messages on the shape path `v.path`, and it either rejects
or outputs a statement of type `T v.path`. `outputMap` gives the output oracles `outputs v.path`,
implemented from the input oracles and the oracle messages on the path, without `ambient`. -/
structure OracleVerifier {ι : Type} (ambient : OracleSpec ι)
    (s : OracleProtocol) (S : Type) (T : Path s → Type)
    (inputs : OracleBundle) (outputs : Path s → OracleBundle) where
  /-- The decision on the input statement and the view of the run. -/
  decide : S → (v : ViewTranscript s) →
    OptionT (OracleComp (ambient + (pathBundle inputs s v.path).spec)) (T v.path)
  /-- The output oracles, implemented from the input oracles and the path's oracle messages. -/
  outputMap : S → (v : ViewTranscript s) →
    OracleMap (pathBundle inputs s v.path) (outputs v.path)

namespace OracleVerifier

variable {ι : Type} {ambient : OracleSpec ι} {s : OracleProtocol} {S : Type}
  {T : Path s → Type} {inputs : OracleBundle} {outputs : Path s → OracleBundle}

/-- The library form of a readable oracle verifier: it decides on the readable form of the view.
The casts move the types along `ViewTranscript.path_ofTranscript`. -/
def toOracleVerifier (V : OracleVerifier ambient s S T inputs outputs) :
    Interactive.OracleVerifier ambient s S T inputs outputs where
  decide stmt _ v :=
    cast (congrArg (fun p => OptionT (OracleComp (ambient + (pathBundle inputs s p).spec)) (T p))
        ((ViewTranscript.path_ofTranscript v.val).trans v.property))
      (V.decide stmt (ViewTranscript.ofTranscript v.val))
  outputMap stmt _ v :=
    cast (congrArg (fun p => OracleMap (pathBundle inputs s p) (outputs p))
        ((ViewTranscript.path_ofTranscript v.val).trans v.property))
      (V.outputMap stmt (ViewTranscript.ofTranscript v.val))

/-- The readable form of a library oracle verifier: it works on the library form of the view. -/
def ofOracleVerifier (V : Interactive.OracleVerifier ambient s S T inputs outputs) :
    OracleVerifier ambient s S T inputs outputs where
  decide stmt v := V.decide stmt v.path ⟨v.toTranscript, rfl⟩
  outputMap stmt v := V.outputMap stmt v.path ⟨v.toTranscript, rfl⟩

/-- On a view, the library form makes the readable decision. -/
@[simp]
theorem toOracleVerifier_decide (V : OracleVerifier ambient s S T inputs outputs) (stmt : S)
    (v : ViewTranscript s) :
    V.toOracleVerifier.decide stmt v.path ⟨v.toTranscript, rfl⟩ = V.decide stmt v :=
  eq_of_heq ((cast_heq _ _).trans
    (congr_arg_heq (V.decide stmt) (ViewTranscript.ofTranscript_toTranscript v)))

/-- On a view, the library form gives the readable output oracles. -/
@[simp]
theorem toOracleVerifier_outputMap (V : OracleVerifier ambient s S T inputs outputs) (stmt : S)
    (v : ViewTranscript s) :
    V.toOracleVerifier.outputMap stmt v.path ⟨v.toTranscript, rfl⟩ = V.outputMap stmt v :=
  eq_of_heq ((cast_heq _ _).trans
    (congr_arg_heq (V.outputMap stmt) (ViewTranscript.ofTranscript_toTranscript v)))

/-- The readable oracle verifiers are the library's oracle verifiers. -/
def equiv : OracleVerifier ambient s S T inputs outputs ≃
    Interactive.OracleVerifier ambient s S T inputs outputs where
  toFun := toOracleVerifier
  invFun := ofOracleVerifier
  left_inv V := by
    cases V with
    | mk decide outputMap =>
      simp only [ofOracleVerifier, OracleVerifier.mk.injEq]
      constructor
      · funext stmt v
        exact toOracleVerifier_decide ⟨decide, outputMap⟩ stmt v
      · funext stmt v
        exact toOracleVerifier_outputMap ⟨decide, outputMap⟩ stmt v
  right_inv V := by
    cases V with
    | mk decide outputMap =>
      simp only [toOracleVerifier, ofOracleVerifier, Interactive.OracleVerifier.mk.injEq]
      constructor
      · funext stmt p v
        obtain ⟨tr, rfl⟩ := v
        exact eq_of_heq ((cast_heq _ _).trans
          (congr_arg_heq (fun t => decide stmt t.path ⟨t, rfl⟩)
            (ViewTranscript.toTranscript_ofTranscript tr)))
      · funext stmt p v
        obtain ⟨tr, rfl⟩ := v
        exact eq_of_heq ((cast_heq _ _).trans
          (congr_arg_heq (fun t => outputMap stmt t.path ⟨t, rfl⟩)
            (ViewTranscript.toTranscript_ofTranscript tr)))

end OracleVerifier

end Readable

/-- Lift the queries to the oracle nodes of a completed path into the query interface of a
decision on that path. Compiler inlining keeps the input bundle, which only fixes the query
interface, out of execution. -/
@[macro_inline, simps]
def pathLift {ι : Type} (ambient : OracleSpec ι)
    (inputs : OracleBundle) {s : OracleProtocol} (p : Path s) :
    QueryImpl (oracleMessageSpec s p) (OracleComp (ambient + (pathBundle inputs s p).spec)) where
  toFun q := liftM ((ambient + (pathBundle inputs s p).spec).query
    (.inr (.inr q)))

/-- Lifted path-oracle queries, answered from input data and path oracle messages with ambient
queries answered in any lawful monad, are a pure computation of the path oracle messages: they
make no ambient query. -/
theorem simulateQ_pathLift {ι : Type}
    {ambient : OracleSpec ι}
    {inputs : OracleBundle} {m : Type → Type v} [Monad m] [LawfulMonad m]
    (amb : QueryImpl ambient m) {s : OracleProtocol} (p : Path s) (x : inputs.Data)
    (pl : (oracleMessageBundle s p).Data) {α : Type}
    (oa : OracleComp (oracleMessageSpec s p) α) :
    simulateQ (QueryImpl.addLift amb ((pathBundle inputs s p).answer (x, pl)))
        (simulateQ (pathLift ambient inputs p) oa) =
      (pure (simulateQ ((oracleMessageBundle s p).answer pl) oa) : m α) := by
  refine (QueryImpl.simulateQ_simulateQ_eq_of_apply
    (impl := ((oracleMessageBundle s p).answer pl).liftTarget m)
    (fun t => ?_) oa).trans ?_
  · simp only [QueryImpl.addLift_def]
    exact QueryImpl.simulateQ_add_query_right _ _ _
  · rw [simulateQ_liftTarget]
    rfl

/-- The decision with its queries to the input oracles and oracle messages answered from the
data `x`. Only the ambient queries remain.

Its possible results, with every ambient answer allowed, are the statements the decision can
return on that data and view.
-/
def OracleVerifier.decideWith {ι : Type} {ambient : OracleSpec ι}
    {s : OracleProtocol} {S : Type} {T : Path s → Type}
    {inputs : OracleBundle} {outputs : Path s → OracleBundle}
    (V : OracleVerifier ambient s S T inputs outputs) (stmt : S) (p : Path s) (v : View s p)
    (data : (pathBundle inputs s p).Data) :
    OracleComp ambient (Option (T p)) :=
  simulateQ (QueryImpl.addLift (QueryImpl.id' ambient)
    ((pathBundle inputs s p).answer data)) (V.decide stmt p v).run

/-- Interpreting ambient queries after closing bundle queries agrees with closing them
together under the ambient handler. -/
theorem OracleVerifier.simulateQ_decideWith {ι : Type}
    {ambient : OracleSpec ι} {s : OracleProtocol} {S : Type}
    {T : Path s → Type}
    {inputs : OracleBundle} {outputs : Path s → OracleBundle}
    {m : Type → Type v} [Monad m] [LawfulMonad m]
    (V : OracleVerifier ambient s S T inputs outputs) (impl : QueryImpl ambient m)
    (stmt : S) (p : Path s) (v : View s p)
    (data : (pathBundle inputs s p).Data) :
    simulateQ impl (V.decideWith stmt p v data) =
      simulateQ (QueryImpl.addLift impl
        ((pathBundle inputs s p).answer data))
        (V.decide stmt p v).run := by
  unfold OracleVerifier.decideWith
  refine QueryImpl.simulateQ_simulateQ_eq_of_apply (fun q => ?_) _
  rcases q with q | q
  · simp [QueryImpl.addLift_def]
  · simp only [QueryImpl.addLift_def]
    change simulateQ impl (pure _) = pure _
    simp

/-- The shared execution mechanism. It runs the interaction once through `interpret`, then runs
`decision` on the transcript's view and oracle data, and computes the output oracles from the
same transcript.

The `decision` callback receives the raw bundle data of the path. An interpreter must use that
data only to answer the decision's queries, for example through `(pathBundle inputs s p).answer`.
Reading the oracle messages directly would bypass the decision's queries. -/
def OracleVerifier.executeWith {ι : Type} {ambient : OracleSpec ι}
    {s : OracleProtocol} {S : Type} {T : Path s → Type}
    {inputs : OracleBundle} {outputs : Path s → OracleBundle}
    {Out : Transcript oracleSig s → Type} {m : Type → Type} [Monad m]
    {ITrace : Type} {DTrace : Path s → Type}
    (V : OracleVerifier ambient s S T inputs outputs) (stmt : S) (data : inputs.Data)
    (interpret : {A : Type} → m A →
      OracleComp (ambient + challengeSpec oracleSig s) (A × ITrace))
    (prover : Focal oracleSig m s Out) (coins : Counterpart oracleSig m s (fun _ => PUnit))
    (decision : (p : Path s) → View s p → (pathBundle inputs s p).Data →
      OracleComp (ambient + challengeSpec oracleSig s) (Option (T p) × DTrace p)) :
    OracleComp (ambient + challengeSpec oracleSig s)
      ((obs : Outcome oracleSig s Out (OracleVerifier.Output T outputs)) ×
        ITrace × DTrace (Transcript.path obs.1)) := do
  let ⟨⟨tr, out, _⟩, trace⟩ ← interpret (Interaction.TwoParty.Lens.run s prover coins)
  let p := Transcript.path tr
  let view := toView s tr
  let pathData : (pathBundle inputs s p).Data := (data, oracleMessages s tr)
  let (verdict, decisionTrace) ← decision p view pathData
  pure ⟨⟨tr, out, verdict.map fun t => (t, (V.outputMap stmt p view).f pathData)⟩,
    trace, decisionTrace⟩

/-- Run the oracle verifier `V` on the input statement `stmt` and input oracle data `data`
against `prover`. This is the definition to read first.

The prover plays against the sampler. The decision then reads the view of the transcript, and
its queries to the input oracles and the oracle messages are answered from `data` and the
transcript. An accepted run returns the output statement with the data of its output oracles. -/
def OracleVerifier.run {ι : Type} {ambient : OracleSpec ι}
    {s : OracleProtocol} {S : Type} {T : Path s → Type}
    {inputs : OracleBundle} {outputs : Path s → OracleBundle}
    {Out : Transcript oracleSig s → Type}
    (V : OracleVerifier ambient s S T inputs outputs) (stmt : S) (data : inputs.Data)
    (prover : Prover oracleSig ambient s Out) :
    OracleComp (ambient + challengeSpec oracleSig s)
      (Outcome oracleSig s Out (OracleVerifier.Output T outputs)) :=
  Sigma.fst <$> V.executeWith stmt data
    (ITrace := PUnit) (DTrace := fun _ => PUnit)
    (fun action => (fun result => (result, PUnit.unit)) <$> action)
    (prover.simulate (QueryImpl.ofLift ambient (OracleComp (ambient + challengeSpec oracleSig s))))
    (sampler oracleSig s (QueryImpl.ofLift (challengeSpec oracleSig s)
      (OracleComp (ambient + challengeSpec oracleSig s))))
    (fun p view pathData => (fun verdict => (verdict, PUnit.unit)) <$>
      simulateQ (QueryImpl.addLift
        ((QueryImpl.ofLift ambient (OracleComp (ambient + challengeSpec oracleSig s))) :
          QueryImpl ambient (OracleComp (ambient + challengeSpec oracleSig s)))
        ((pathBundle inputs s p).answer pathData)) (V.decide stmt p view).run)

/-- `OracleVerifier.run` unfolded: the interaction, then the decision with its oracle queries
answered from the input data and the run's oracle messages. -/
theorem OracleVerifier.run_eq {ι : Type} {ambient : OracleSpec ι}
    {s : OracleProtocol} {S : Type} {T : Path s → Type}
    {inputs : OracleBundle} {outputs : Path s → OracleBundle}
    {Out : Transcript oracleSig s → Type}
    (V : OracleVerifier ambient s S T inputs outputs) (stmt : S) (data : inputs.Data)
    (prover : Prover oracleSig ambient s Out) :
    V.run stmt data prover = (do
  let ⟨tr, out, _⟩ ← Interaction.TwoParty.Lens.run s
    (prover.simulate ⟨fun q => liftM ((ambient + challengeSpec oracleSig s).query (.inl q))⟩)
    (sampler oracleSig s (fun c =>
      liftM ((ambient + challengeSpec oracleSig s).query (.inr c))))
  let p := Transcript.path tr
  let view := toView s tr
  let pathData : (pathBundle inputs s p).Data := (data, oracleMessages s tr)
  let verdict ← simulateQ
    (QueryImpl.addLift
      (⟨fun q => liftM ((ambient + challengeSpec oracleSig s).query (.inl q))⟩ :
        QueryImpl ambient (OracleComp (ambient + challengeSpec oracleSig s)))
      ((pathBundle inputs s p).answer pathData))
    (V.decide stmt p view).run
  pure ⟨tr, out, verdict.map fun t => (t, (V.outputMap stmt p view).f pathData)⟩
) := by
  unfold OracleVerifier.run OracleVerifier.executeWith
  unfold QueryImpl.ofLift
  simp only [_root_.map_bind, bind_map_left]
  rfl

/-- A run is the interaction, then the decision answered from the input and the run's oracle
messages, with its ambient queries sent to the ambient part of the run's oracle. The input is any
oracle bundle, as in `OracleVerifier.run_eq`. -/
theorem OracleVerifier.run_eq_decideWith {ι : Type} {ambient : OracleSpec ι}
    {s : OracleProtocol} {S : Type} {T : Path s → Type}
    {inputs : OracleBundle} {outputs : Path s → OracleBundle}
    {Out : Transcript oracleSig s → Type}
    (V : OracleVerifier ambient s S T inputs outputs) (stmt : S) (x : inputs.Data)
    (prover : Prover oracleSig ambient s Out) :
    V.run stmt x prover = (do
      let ⟨tr, out, _⟩ ← Interaction.TwoParty.Lens.run s
        (prover.simulate ⟨fun q => liftM ((ambient + challengeSpec oracleSig s).query (.inl q))⟩)
        (sampler oracleSig s fun c => liftM ((ambient + challengeSpec oracleSig s).query (.inr c)))
      let verdict ← simulateQ
        (⟨fun q => liftM ((ambient + challengeSpec oracleSig s).query (.inl q))⟩ :
          QueryImpl ambient (OracleComp (ambient + challengeSpec oracleSig s)))
        (V.decideWith stmt _ (toView s tr) (x, oracleMessages s tr))
      pure ⟨tr, out, verdict.map fun t =>
        (t, (V.outputMap stmt _ (toView s tr)).f (x, oracleMessages s tr))⟩) := by
  rw [OracleVerifier.run_eq]
  refine bind_congr fun y => ?_
  obtain ⟨tr, o, ⟨⟩⟩ := y
  dsimp only
  exact congrArg (fun d => d >>= _)
    (OracleVerifier.simulateQ_decideWith V _ stmt _ (toView s tr)
      (x, oracleMessages s tr)).symm

section BundleAnswers

variable {ι : Type} {κ : Type} {ρ : Type} {α : Type}
  {ambient : OracleSpec ι} {chal : OracleSpec κ}
  {bundle : OracleSpec ρ}

/-- Answering bundle queries before interpretation agrees with interpreting them beside the
restricted ambient handler, for any lawful target monad. -/
theorem simulateQ_bundleAnswer {m : Type → Type v} [Monad m] [LawfulMonad m]
    (H : QueryImpl (ambient + chal) m) (answer : QueryImpl bundle Id)
    (program : OracleComp (ambient + bundle) α) :
    simulateQ H (simulateQ (QueryImpl.addLift
      (⟨fun q => liftM ((ambient + chal).query (.inl q))⟩ :
        QueryImpl ambient (OracleComp (ambient + chal))) answer) program) =
      simulateQ (QueryImpl.addLift ⟨fun q => H (.inl q)⟩ answer) program := by
  refine QueryImpl.simulateQ_simulateQ_eq_of_apply (fun q => ?_) program
  rcases q with q | q
  · simp
  · exact simulateQ_pure _ _

/-- Deterministic bundle answers commute with adjoining any lifted challenge handler. -/
theorem simulateQ_addLift_bundleAnswer {m : Type → Type v} [Monad m] [LawfulMonad m]
    {n : Type → Type v'} [MonadLiftT n m]
    (impl : QueryImpl ambient m) (draw : QueryImpl chal n) (answer : QueryImpl bundle Id)
    (program : OracleComp (ambient + bundle) α) :
    simulateQ (impl.addLift draw : QueryImpl (ambient + chal) m)
      (simulateQ (QueryImpl.addLift
        (⟨fun q => liftM ((ambient + chal).query (.inl q))⟩ :
          QueryImpl ambient (OracleComp (ambient + chal))) answer) program) =
      simulateQ (impl.addLift answer : QueryImpl (ambient + bundle) m) program := by
  simpa using simulateQ_bundleAnswer (impl.addLift draw : QueryImpl (ambient + chal) m)
    answer program

end BundleAnswers

end Interactive
