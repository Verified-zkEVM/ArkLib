/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao, Alexander Hicks
-/
module

public import ArkLib.Interactive.Execution
public import ArkLib.Interactive.Oracle.Message
public import ArkLib.Interactive.Oracle.Prover
public import ArkLib.Relation.OracleBundle
public import VCVio.OracleComp.QueryTracking.LoggingOracle.Core
public import VCVio.OracleComp.SimSemantics.QueryImpl.Compose

/-!
# Oracle verifiers

In an interactive oracle proof (IOP) the verifier gets oracle access to the prover's messages.
It may query a message, for example to evaluate a committed polynomial at a point, but it does
not read the message. An oracle reduction also gives the verifier oracle access to the input,
and its output includes new oracles. This file defines that verifier and its run.

An oracle verifier makes one decision, after the interaction has ended. It reads the input
statement and its view of the run, in which each oracle message is only a marker. It may query
the input oracles and the oracle messages of the run, but it never reads their values, and it
queries no other oracle. It then either rejects or outputs a statement, together with output
oracles (`outputMap`). The output oracles are implemented from the input oracles and the oracle
messages on the path.

The oracles that a decision may query depend on the path of the protocol spec of the run:
`pathBundle` joins the input oracles with the oracle messages on the path of the view. An output
oracle is one `OracleMap`: concrete data, an implementation of its queries, and the equation that
the two agree.

`OracleVerifier.run V stmt data prover` plays the prover against the sampler. The decision then
runs on the view of the transcript (`toView`). Its input oracle queries are answered from `data`
and its message oracle queries from the transcript, through `viewMessages`. On acceptance, the
output is the output statement together with the data of the output oracles. Since the decision
queries nothing else, it is a function of the input statement, the view and the oracle data
(`OracleVerifier.verifyWith`).

## Main definitions

* `pathBundle inputOracles protocol path`: the input oracles and the oracle messages on the path
  `path`.
* `OracleVerifier protocol StmtIn StmtOut inputOracles outputOracles`: an oracle verifier, with
  its decision `verify` and its output oracles `outputMap`.
* `OracleVerifier.Output StmtOut outputOracles`: an output statement with the data of its output
  oracles.
* `OracleVerifier.verifyWith`: the decision with its queries to the input oracles and the oracle
  messages answered from given data, as a value.
* `OracleVerifier.executeWith`: the run with the interaction and the decision as parameters.
* `OracleVerifier.run`: the run of an oracle verifier against a prover.

## Main statements

* `OracleVerifier.run_eq`: `run` unfolded into the interaction and the decision `verifyWith`.
* `OracleVerifier.simulateQ_liftTarget_verify`: answering the decision's queries in any lawful
  monad returns `verifyWith`.
* `simulateQ_pathLift`: a program over the oracle messages, answered through the path bundle, is
  the program answered from the oracle messages alone.

## Implementation notes

`OracleVerifier.executeWith` takes an interpretation of the interaction and one of the decision,
each of which may also return a trace. The interpretations choose the monad of the run. The
prover's steps query its own oracles (`spec` in `OracleVerifier.run`, the private coins
`unifSpec` for an honest prover), and the challenges come from the challenge oracle. Both the
plain and logged runners use `executeWith`.
-/

@[expose] public section

universe v v'

namespace Interactive

open Interaction

open PFunctor FreeM Interaction.TwoParty.Lens OracleComp


/-- The oracles that a decision at the path of the protocol spec `path` may query: the input oracles
`inputOracles`, followed by the oracle messages on `path`. -/
abbrev pathBundle (inputOracles : OracleBundle)
    (protocol' : OracleProtocolSpec) (path' : Path protocol') : OracleBundle :=
  inputOracles.sum (oracleMessageBundle protocol' path')

/-- An oracle verifier of the oracle protocol `protocol`. It acts only after the interaction: its
decision reads the input statement and the view of the run (`ViewTranscript protocol`), which has a
marker in place of each oracle message. It may query the input oracles and the oracle messages on
the view's path, and it rejects or outputs a statement. It queries no other oracle. Its output
oracles are computed from the input oracles and the oracle messages. The output statement has type
`StmtOut`, and the output oracles form the bundle `outputOracles`. -/
structure OracleVerifier (protocol : OracleProtocolSpec) (StmtIn : Type) (StmtOut : Type)
    (inputOracles : OracleBundle) (outputOracles : OracleBundle) where
  /-- The decision on the input statement and the view. It may query the input oracles and the
  oracle messages on the view's path, but it does not read their values. -/
  verify : StmtIn → (v : ViewTranscript protocol) →
    OptionT (OracleComp (pathBundle inputOracles protocol v.path).spec) StmtOut
  /-- The output oracles, as an oracle map from the input oracles and the oracle messages on the
  view's path. It may depend on the input statement and the view. -/
  outputMap : StmtIn → (v : ViewTranscript protocol) →
    OracleMap (pathBundle inputOracles protocol v.path) outputOracles

/-- The output statement paired with the concrete output oracle data. -/
abbrev OracleVerifier.Output (StmtOut : Type) (outputOracles : OracleBundle) : Type :=
  StmtOut × outputOracles.Data

/-! ### Answering the decision's oracle queries -/

/-- Send each query to an oracle message on the path `path` to the same query in the query
interface of a decision at `path`, which also has the input oracles. The compiler inlines it
(`macro_inline`), which keeps the input bundle out of the compiled code: the bundle only fixes
the query interface. -/
@[macro_inline, simps]
def pathLift (inputOracles : OracleBundle) {protocol : OracleProtocolSpec} (path : Path protocol) :
    QueryImpl (oracleMessageSpec protocol path)
      (OracleComp (pathBundle inputOracles protocol path).spec) where
  toFun q := liftM ((pathBundle inputOracles protocol path).spec.query (.inr q))

/-- A program over the oracle messages, sent through `pathLift` and then answered from the input
data and the oracle messages, is the program answered from the oracle messages alone. -/
theorem simulateQ_pathLift {inputOracles : OracleBundle} {protocol : OracleProtocolSpec}
    (path : Path protocol) (x : inputOracles.Data)
    (pl : (oracleMessageBundle protocol path).Data) {α : Type}
    (oa : OracleComp (oracleMessageSpec protocol path) α) :
    simulateQ ((pathBundle inputOracles protocol path).answer (x, pl))
        (simulateQ (pathLift inputOracles path) oa) =
      simulateQ ((oracleMessageBundle protocol path).answer pl) oa :=
  QueryImpl.simulateQ_simulateQ_eq_of_apply (fun _ => rfl) oa

/-- The decision with its queries to the input oracles and oracle messages answered from the
data `data`. No query remains, so the result is a value: the statement the decision returns on
that data and view, or `none` for a rejection. -/
def OracleVerifier.verifyWith {protocol : OracleProtocolSpec} {StmtIn : Type} {StmtOut : Type}
    {inputOracles : OracleBundle} {outputOracles : OracleBundle}
    (V : OracleVerifier protocol StmtIn StmtOut inputOracles outputOracles) (stmt : StmtIn)
    (v : ViewTranscript protocol) (data : (pathBundle inputOracles protocol v.path).Data) :
    Option StmtOut :=
  simulateQ ((pathBundle inputOracles protocol v.path).answer data) (V.verify stmt v).run

namespace OracleVerifier

variable {StmtIn StmtOut : Type} {protocol : OracleProtocolSpec}
  {inputOracles outputOracles : OracleBundle}

/-- The decision of `V` with its queries to the input oracles and the oracle messages answered from
`data`, together with the log of those queries in order and with repeats. The first component is
`verifyWith` (`fst_verifyWithLog`), and the second records the queries and answers. -/
def verifyWithLog (V : OracleVerifier protocol StmtIn StmtOut inputOracles outputOracles)
    (stmt : StmtIn) (v : ViewTranscript protocol)
    (data : (pathBundle inputOracles protocol v.path).Data) :
    Option StmtOut × OracleSpec.QueryLog (pathBundle inputOracles protocol v.path).spec :=
  (simulateQ ((pathBundle inputOracles protocol v.path).answer data).withLogging
    (V.verify stmt v).run).run

/-- Forgetting the log of the logged decision gives `verifyWith`. -/
theorem fst_verifyWithLog (V : OracleVerifier protocol StmtIn StmtOut inputOracles outputOracles)
    (stmt : StmtIn) (v : ViewTranscript protocol)
    (data : (pathBundle inputOracles protocol v.path).Data) :
    (V.verifyWithLog stmt v data).1 = V.verifyWith stmt v data :=
  QueryImpl.fst_map_run_withLogging ((pathBundle inputOracles protocol v.path).answer data)
    (V.verify stmt v).run

end OracleVerifier

/-- Answering the queries of the decision from `data` in any lawful monad returns the value
`verifyWith` of the decision on that data. -/
theorem OracleVerifier.simulateQ_liftTarget_verify {protocol : OracleProtocolSpec} {StmtIn : Type}
    {StmtOut : Type} {inputOracles : OracleBundle} {outputOracles : OracleBundle}
    {m : Type → Type v} [Monad m] [LawfulMonad m]
    (V : OracleVerifier protocol StmtIn StmtOut inputOracles outputOracles) (stmt : StmtIn)
    (v : ViewTranscript protocol) (data : (pathBundle inputOracles protocol v.path).Data) :
    simulateQ (((pathBundle inputOracles protocol v.path).answer data).liftTarget m)
        (V.verify stmt v).run =
      pure (V.verifyWith stmt v data) :=
  by rw [simulateQ_liftTarget]; rfl

/-! ### Running an oracle verifier -/

/-- The run of an oracle verifier, with the interaction and the decision as parameters. It runs the
interaction of `prover` and `coins` once through `interpret`, then runs `decision` on the
transcript's view and oracle data, and computes the output oracles from the same view and data.
`OracleVerifier.run` and the logged runs are instances.

The `decision` callback receives the raw bundle data of the view's path. An interpreter must use
that data only to answer the decision's queries, for example through
`(pathBundle inputOracles protocol v.path).answer`. Reading the oracle messages directly would
bypass the decision's queries. -/
def OracleVerifier.executeWith
    {protocol : OracleProtocolSpec} {StmtIn : Type} {StmtOut : Type}
    {inputOracles : OracleBundle} {outputOracles : OracleBundle}
    {ProverOut : OracleTranscript protocol → Type} {m m' : Type → Type} [Monad m] [Monad m']
    {ITrace : Type} {DTrace : Path protocol → Type}
    (V : OracleVerifier protocol StmtIn StmtOut inputOracles outputOracles) (stmt : StmtIn)
      (data : inputOracles.Data)
    (interpret : {A : Type} → m A → m' (A × ITrace))
    (prover : Focal oracleRoles m protocol ProverOut) (coins : Counterpart oracleRoles m protocol
      (fun _ => PUnit))
    (decision : (v : ViewTranscript protocol) → (pathBundle inputOracles protocol v.path).Data →
      m' (Option StmtOut × DTrace v.path)) :
    m' ((obs : Outcome oracleRoles protocol ProverOut (OracleVerifier.Output StmtOut
      outputOracles)) ×
        ITrace × DTrace (toView protocol obs.1).path) := do
  let ⟨⟨tr, out, _⟩, trace⟩ ← interpret (Interaction.TwoParty.Lens.run protocol prover coins)
  let view := toView protocol tr
  let pathData : (pathBundle inputOracles protocol view.path).Data :=
    (data, viewMessages protocol tr)
  let (verdict, decisionTrace) ← decision view pathData
  pure ⟨⟨tr, out, verdict.map fun t => (t, (V.outputMap stmt view).f pathData)⟩,
    trace, decisionTrace⟩

/-- Run the oracle verifier `V` on the input statement `stmt` and input oracle data `data`
against `prover`, whose steps query the oracles `spec`.

The prover plays against the sampler. The decision then reads the view of the transcript, and
its queries to the input oracles and the oracle messages are answered from `data` and the
transcript. It makes no other query. An accepted run returns the output statement with the data
of its output oracles. The run is `OracleVerifier.executeWith` with no traces, and
`OracleVerifier.run_eq` unfolds it. -/
def OracleVerifier.run {ι : Type} {spec : OracleSpec ι}
    {protocol : OracleProtocolSpec} {StmtIn : Type} {StmtOut : Type}
    {inputOracles : OracleBundle} {outputOracles : OracleBundle}
    {ProverOut : OracleTranscript protocol → Type}
    (V : OracleVerifier protocol StmtIn StmtOut inputOracles outputOracles) (stmt : StmtIn)
      (data : inputOracles.Data)
    (prover : OracleProverStrategy spec protocol ProverOut) :
    OracleComp (spec + challengeSpec oracleRoles protocol)
      (Outcome oracleRoles protocol ProverOut (OracleVerifier.Output StmtOut outputOracles)) :=
  Sigma.fst <$> V.executeWith stmt data
    (ITrace := PUnit) (DTrace := fun _ => PUnit)
    (fun action => (fun result => (result, PUnit.unit)) <$> action)
    (prover.simulate (QueryImpl.ofLift spec (OracleComp (spec + challengeSpec oracleRoles
      protocol))))
    (sampler oracleRoles protocol (QueryImpl.ofLift (challengeSpec oracleRoles protocol)
      (OracleComp (spec + challengeSpec oracleRoles protocol))))
    (fun view pathData => pure (V.verifyWith stmt view pathData, PUnit.unit))

/-- `OracleVerifier.run` unfolded: the interaction, then the decision on the view with its oracle
queries answered from the input data `data` and the run's oracle messages. -/
theorem OracleVerifier.run_eq {ι : Type} {spec : OracleSpec ι}
    {protocol : OracleProtocolSpec} {StmtIn : Type} {StmtOut : Type}
    {inputOracles : OracleBundle} {outputOracles : OracleBundle}
    {ProverOut : OracleTranscript protocol → Type}
    (V : OracleVerifier protocol StmtIn StmtOut inputOracles outputOracles) (stmt : StmtIn)
      (data : inputOracles.Data)
    (prover : OracleProverStrategy spec protocol ProverOut) :
    V.run stmt data prover = (do
      let ⟨tr, out, _⟩ ← Interaction.TwoParty.Lens.run protocol
        (prover.simulate ⟨fun q => liftM ((spec + challengeSpec oracleRoles protocol).query
          (.inl q))⟩)
        (sampler oracleRoles protocol fun c => liftM ((spec + challengeSpec oracleRoles
          protocol).query (.inr c)))
      pure ⟨tr, out, (V.verifyWith stmt (toView protocol tr) (data, viewMessages protocol tr)).map
        fun t => (t, (V.outputMap stmt (toView protocol tr)).f
          (data, viewMessages protocol tr))⟩) := by
  unfold OracleVerifier.run OracleVerifier.executeWith
  unfold QueryImpl.ofLift
  simp only [_root_.map_bind, bind_map_left]
  rfl

end Interactive
