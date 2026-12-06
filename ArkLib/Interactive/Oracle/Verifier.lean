/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import ArkLib.Interactive.Execution
public import ArkLib.Interactive.Oracle.Message
public import ArkLib.Interactive.Oracle.Prover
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

The oracles that a decision may query depend on the shape path of the run: `pathBundle` joins the
input oracles with the oracle messages on the path of the view. An output oracle is one
`OracleMap`: concrete data, an implementation of its queries, and the equation that the two agree.

`OracleVerifier.run V stmt data prover` plays the prover against the sampler. The decision then
runs on the view of the transcript (`toView`). Its input oracle queries are answered from `data`
and its message oracle queries from the transcript, through `viewMessages`. On acceptance, the
output is the output statement together with the data of the output oracles.

## Main definitions

* `pathBundle inputOracles protocol path`: the input oracles and the oracle messages on the path
  `path`.
* `OracleVerifier ambient protocol StmtIn StmtOut inputOracles outputOracles`: an oracle verifier,
  with its decision `verify` and its output oracles `outputMap`.
* `OracleVerifier.Output StmtOut outputOracles`: an output statement with the data of its output
  oracles.
* `OracleVerifier.verifyWith`: the decision with its queries to the input oracles and the oracle
  messages answered from given data.
* `OracleVerifier.executeWith`: the run with the interaction and the decision as parameters.
* `OracleVerifier.run`: the run of an oracle verifier against a prover.

## Main statements

* `OracleVerifier.run_eq`: `run` unfolded into the interaction and the decision.
* `OracleVerifier.run_eq_verifyWith`: `run` written with `verifyWith`.
* `OracleVerifier.simulateQ_verifyWith`: answering the ambient queries of `verifyWith` is
  answering all queries of the decision at once.
* `simulateQ_pathLift`: a program over the oracle messages makes no ambient query once its
  queries are answered.
* `simulateQ_bundleAnswer`: the oracle queries of a program can be answered before the ambient
  queries or together with them.

## Implementation notes

`OracleVerifier.executeWith` takes an interpretation of the interaction and one of the decision,
each of which may also return a trace. The interpretations choose the monad of the run.
Classical games put private coins first, then the world and challenges. They embed the verifier's
ambient queries into the world. Both the plain and logged runners use `executeWith`.
-/

@[expose] public section

universe v v'

namespace Interactive

open Interaction

open PFunctor FreeM Interaction.TwoParty.Lens OracleComp Oracle


/-- The oracles that a decision at the shape path `path` may query: the input oracles
`inputOracles`, followed by the oracle messages on `path`. -/
abbrev pathBundle (inputOracles : OracleBundle)
    (protocol' : OracleProtocol) (path' : Path protocol') : OracleBundle :=
  inputOracles.sum (oracleMessageBundle protocol' path')

/-- An oracle verifier of the oracle protocol `protocol`. It acts only after the interaction: its
decision reads the input statement and the view of the run (`ViewTranscript protocol`), which has a
marker in place of each oracle message. It may query `ambient`, the input oracles and the oracle
messages on the view's path, and it rejects or outputs a statement. Its output oracles are computed
from the input oracles and the oracle messages. The output statement has type `StmtOut`, and the
output oracles form the bundle `outputOracles`. -/
structure OracleVerifier {ι : Type} (ambient : OracleSpec ι)
    (protocol : OracleProtocol) (StmtIn : Type) (StmtOut : Type)
    (inputOracles : OracleBundle) (outputOracles : OracleBundle) where
  /-- The decision on the input statement and the view. It may query `ambient`, the input oracles
  and the oracle messages on the view's path, but it does not read their values. -/
  verify : StmtIn → (v : ViewTranscript protocol) →
    OptionT (OracleComp (ambient + (pathBundle inputOracles protocol v.path).spec)) StmtOut
  /-- The output oracles, as an oracle map from the input oracles and the oracle messages on the
  view's path. It may depend on the input statement and the view, and it makes no ambient query. -/
  outputMap : StmtIn → (v : ViewTranscript protocol) →
    OracleMap (pathBundle inputOracles protocol v.path) outputOracles

/-- The output statement paired with the concrete output oracle data. -/
abbrev OracleVerifier.Output (StmtOut : Type) (outputOracles : OracleBundle) : Type :=
  StmtOut × outputOracles.Data

/-! ### Answering the decision's oracle queries -/

/-- Send each query to an oracle message on the path `path` to the same query in the query
interface of a decision at `path`, which also has the ambient oracles and the input oracles. The
compiler inlines it (`macro_inline`), which keeps the input bundle out of the compiled code: the
bundle only fixes the query interface. -/
@[macro_inline, simps]
def pathLift {ι : Type} (ambient : OracleSpec ι)
    (inputOracles : OracleBundle) {protocol : OracleProtocol} (path : Path protocol) :
    QueryImpl (oracleMessageSpec protocol path) (OracleComp (ambient + (pathBundle inputOracles
      protocol path).spec)) where
  toFun q := liftM ((ambient + (pathBundle inputOracles protocol path).spec).query
    (.inr (.inr q)))

/-- A program over the oracle messages, sent through `pathLift` and then answered from the input
data and the oracle messages, with the ambient queries answered in any lawful monad, makes no
ambient query: it is `pure` of the program answered from the oracle messages alone. -/
theorem simulateQ_pathLift {ι : Type}
    {ambient : OracleSpec ι}
    {inputOracles : OracleBundle} {m : Type → Type v} [Monad m] [LawfulMonad m]
    (amb : QueryImpl ambient m) {protocol : OracleProtocol} (path : Path protocol)
      (x : inputOracles.Data)
    (pl : (oracleMessageBundle protocol path).Data) {α : Type}
    (oa : OracleComp (oracleMessageSpec protocol path) α) :
    simulateQ (QueryImpl.addLift amb ((pathBundle inputOracles protocol path).answer (x, pl)))
        (simulateQ (pathLift ambient inputOracles path) oa) =
      (pure (simulateQ ((oracleMessageBundle protocol path).answer pl) oa) : m α) := by
  refine (QueryImpl.simulateQ_simulateQ_eq_of_apply
    (impl := ((oracleMessageBundle protocol path).answer pl).liftTarget m)
    (fun t => ?_) oa).trans ?_
  · simp only [QueryImpl.addLift_def]
    exact QueryImpl.simulateQ_add_query_right _ _ _
  · rw [simulateQ_liftTarget]
    rfl

/-- The decision with its queries to the input oracles and oracle messages answered from the
data `data`. Only the ambient queries remain.

Its possible results, with every ambient answer allowed, are the statements the decision can
return on that data and view.
-/
def OracleVerifier.verifyWith {ι : Type} {ambient : OracleSpec ι}
    {protocol : OracleProtocol} {StmtIn : Type} {StmtOut : Type}
    {inputOracles : OracleBundle} {outputOracles : OracleBundle}
    (V : OracleVerifier ambient protocol StmtIn StmtOut inputOracles outputOracles) (stmt : StmtIn)
    (v : ViewTranscript protocol) (data : (pathBundle inputOracles protocol v.path).Data) :
    OracleComp ambient (Option StmtOut) :=
  simulateQ (QueryImpl.addLift (QueryImpl.id' ambient)
    ((pathBundle inputOracles protocol v.path).answer data)) (V.verify stmt v).run

/-- Answering the ambient queries of `verifyWith` with `impl` is answering the ambient queries of
the decision with `impl` and its oracle queries from `data`, in one pass. -/
theorem OracleVerifier.simulateQ_verifyWith {ι : Type}
    {ambient : OracleSpec ι} {protocol : OracleProtocol} {StmtIn : Type}
    {StmtOut : Type}
    {inputOracles : OracleBundle} {outputOracles : OracleBundle}
    {m : Type → Type v} [Monad m] [LawfulMonad m]
    (V : OracleVerifier ambient protocol StmtIn StmtOut inputOracles outputOracles)
      (impl : QueryImpl ambient m)
    (stmt : StmtIn) (v : ViewTranscript protocol)
    (data : (pathBundle inputOracles protocol v.path).Data) :
    simulateQ impl (V.verifyWith stmt v data) =
      simulateQ (QueryImpl.addLift impl
        ((pathBundle inputOracles protocol v.path).answer data))
        (V.verify stmt v).run := by
  unfold OracleVerifier.verifyWith
  refine QueryImpl.simulateQ_simulateQ_eq_of_apply (fun q => ?_) _
  rcases q with q | q
  · simp [QueryImpl.addLift_def]
  · simp only [QueryImpl.addLift_def]
    change simulateQ impl (pure _) = pure _
    simp

/-! ### Running an oracle verifier -/

/-- The run of an oracle verifier, with the interaction and the decision as parameters. It runs the
interaction of `prover` and `coins` once through `interpret`, then runs `decision` on the
transcript's view and oracle data, and computes the output oracles from the same view and data.
`OracleVerifier.run` and the logged runs are instances.

The `decision` callback receives the raw bundle data of the view's path. An interpreter must use
that data only to answer the decision's queries, for example through
`(pathBundle inputOracles protocol v.path).answer`. Reading the oracle messages directly would
bypass the decision's queries. -/
def OracleVerifier.executeWith {ι : Type} {ambient : OracleSpec ι}
    {protocol : OracleProtocol} {StmtIn : Type} {StmtOut : Type}
    {inputOracles : OracleBundle} {outputOracles : OracleBundle}
    {ProverOut : OracleTranscript protocol → Type} {m m' : Type → Type} [Monad m] [Monad m']
    {ITrace : Type} {DTrace : Path protocol → Type}
    (V : OracleVerifier ambient protocol StmtIn StmtOut inputOracles outputOracles) (stmt : StmtIn)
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
against `prover`.

The prover plays against the sampler. The decision then reads the view of the transcript, and
its queries to the input oracles and the oracle messages are answered from `data` and the
transcript. An accepted run returns the output statement with the data of its output oracles.
The run is `OracleVerifier.executeWith` with no traces, and `OracleVerifier.run_eq` and
`OracleVerifier.run_eq_verifyWith` unfold it. -/
def OracleVerifier.run {ι : Type} {ambient : OracleSpec ι}
    {protocol : OracleProtocol} {StmtIn : Type} {StmtOut : Type}
    {inputOracles : OracleBundle} {outputOracles : OracleBundle}
    {ProverOut : OracleTranscript protocol → Type}
    (V : OracleVerifier ambient protocol StmtIn StmtOut inputOracles outputOracles) (stmt : StmtIn)
      (data : inputOracles.Data)
    (prover : OracleProverStrategy ambient protocol ProverOut) :
    OracleComp (ambient + challengeSpec oracleRoles protocol)
      (Outcome oracleRoles protocol ProverOut (OracleVerifier.Output StmtOut outputOracles)) :=
  Sigma.fst <$> V.executeWith stmt data
    (ITrace := PUnit) (DTrace := fun _ => PUnit)
    (fun action => (fun result => (result, PUnit.unit)) <$> action)
    (prover.simulate (QueryImpl.ofLift ambient (OracleComp (ambient + challengeSpec oracleRoles
      protocol))))
    (sampler oracleRoles protocol (QueryImpl.ofLift (challengeSpec oracleRoles protocol)
      (OracleComp (ambient + challengeSpec oracleRoles protocol))))
    (fun view pathData => (fun verdict => (verdict, PUnit.unit)) <$>
      simulateQ (QueryImpl.addLift
        ((QueryImpl.ofLift ambient (OracleComp (ambient + challengeSpec oracleRoles protocol))) :
          QueryImpl ambient (OracleComp (ambient + challengeSpec oracleRoles protocol)))
        ((pathBundle inputOracles protocol view.path).answer pathData)) (V.verify stmt view).run)

/-- `OracleVerifier.run` unfolded: the interaction, then the decision on the view with its oracle
queries answered from the input data and the run's oracle messages. -/
theorem OracleVerifier.run_eq {ι : Type} {ambient : OracleSpec ι}
    {protocol : OracleProtocol} {StmtIn : Type} {StmtOut : Type}
    {inputOracles : OracleBundle} {outputOracles : OracleBundle}
    {ProverOut : OracleTranscript protocol → Type}
    (V : OracleVerifier ambient protocol StmtIn StmtOut inputOracles outputOracles) (stmt : StmtIn)
      (data : inputOracles.Data)
    (prover : OracleProverStrategy ambient protocol ProverOut) :
    V.run stmt data prover = (do
  let ⟨tr, out, _⟩ ← Interaction.TwoParty.Lens.run protocol
    (prover.simulate ⟨fun q => liftM ((ambient + challengeSpec oracleRoles protocol).query
      (.inl q))⟩)
    (sampler oracleRoles protocol (fun c =>
      liftM ((ambient + challengeSpec oracleRoles protocol).query (.inr c))))
  let view := toView protocol tr
  let pathData : (pathBundle inputOracles protocol view.path).Data :=
    (data, viewMessages protocol tr)
  let verdict ← simulateQ
    (QueryImpl.addLift
      (⟨fun q => liftM ((ambient + challengeSpec oracleRoles protocol).query (.inl q))⟩ :
        QueryImpl ambient (OracleComp (ambient + challengeSpec oracleRoles protocol)))
      ((pathBundle inputOracles protocol view.path).answer pathData))
    (V.verify stmt view).run
  pure ⟨tr, out, verdict.map fun t => (t, (V.outputMap stmt view).f pathData)⟩
) := by
  unfold OracleVerifier.run OracleVerifier.executeWith
  unfold QueryImpl.ofLift
  simp only [_root_.map_bind, bind_map_left]
  rfl

/-- `OracleVerifier.run` written with `verifyWith`: the interaction, then the decision on the view
with its oracle queries answered from the input data `x` and the run's oracle messages, and with
its ambient queries passed to the ambient oracles of the run. -/
theorem OracleVerifier.run_eq_verifyWith {ι : Type} {ambient : OracleSpec ι}
    {protocol : OracleProtocol} {StmtIn : Type} {StmtOut : Type}
    {inputOracles : OracleBundle} {outputOracles : OracleBundle}
    {ProverOut : OracleTranscript protocol → Type}
    (V : OracleVerifier ambient protocol StmtIn StmtOut inputOracles outputOracles) (stmt : StmtIn)
      (x : inputOracles.Data)
    (prover : OracleProverStrategy ambient protocol ProverOut) :
    V.run stmt x prover = (do
      let ⟨tr, out, _⟩ ← Interaction.TwoParty.Lens.run protocol
        (prover.simulate ⟨fun q => liftM ((ambient + challengeSpec oracleRoles protocol).query
          (.inl q))⟩)
        (sampler oracleRoles protocol fun c => liftM ((ambient + challengeSpec oracleRoles
          protocol).query
          (.inr c)))
      let verdict ← simulateQ
        (⟨fun q => liftM ((ambient + challengeSpec oracleRoles protocol).query (.inl q))⟩ :
          QueryImpl ambient (OracleComp (ambient + challengeSpec oracleRoles protocol)))
        (V.verifyWith stmt (toView protocol tr) (x, viewMessages protocol tr))
      pure ⟨tr, out, verdict.map fun t =>
        (t, (V.outputMap stmt (toView protocol tr)).f (x, viewMessages protocol tr))⟩) := by
  rw [OracleVerifier.run_eq]
  refine bind_congr fun y => ?_
  obtain ⟨tr, o, ⟨⟩⟩ := y
  dsimp only
  exact congrArg (fun d => d >>= _)
    (OracleVerifier.simulateQ_verifyWith V _ stmt (toView protocol tr)
      (x, viewMessages protocol tr)).symm

/-! ### Answering the oracle queries before the others -/

section BundleAnswers

variable {ι : Type} {κ : Type} {ρ : Type} {α : Type}
  {ambient : OracleSpec ι} {chal : OracleSpec κ}
  {bundle : OracleSpec ρ}

/-- Answer the oracle queries of a program with the deterministic `answer` and then the remaining
ambient queries with `H`. This is the same as answering the oracle queries with `answer` and the
ambient queries with the ambient part of `H` in one pass, in any lawful monad. -/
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

/-- `simulateQ_bundleAnswer` for a handler made of an ambient handler `impl` and a challenge
handler `draw`. The program makes no challenge query, so `draw` drops out. -/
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
