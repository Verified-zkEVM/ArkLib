/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import ArkLib.Interactive.Security.Model
public import VCVio.OracleComp.QueryTracking.LoggingOracle.Core

/-!
# The queries of an oracle verifier run, by move

The logged run (`OracleVerifier.runWithLog`) gives two logs: the ambient queries made during the
interaction, and the decision's queries. Some statements need to know where in the run each query
happened, for example to know which oracles had been sent by then. This file records the queries
of a run move by move. So far only `ArkLib.Interactive.Oracle.SentOracles` and the tests build on
it.

A run of an oracle protocol is a sequence of moves: prover messages, challenge draws and oracle
messages. The log has one entry per participant action, not per move. The prover and the sampler
each act at every move and once more at the leaf, where the prover computes its output. These
leaf actions get entries too. The verifier makes its queries once, in its decision after the
last move, and the decision is one more entry. A separate prover setup is not a move either. For
that reason an entry of the log is named for what it holds: the queries that one querier made at
one partial transcript (`PartialTranscript oracleSig s`, from `ArkLib.Interactive.Transcript`),
which holds the moves already made, including challenges and oracle messages.

The run uses the coins, world and challenge slots in that order. The verifier's embedding
routes its declared ambient queries to the world. Each action keeps the order and multiplicity
of its public queries. The move entries record queries to `ambient` and the challenge oracles.
The decision has a separate log. Forgetting the entries (`QueriesByMove.toLog`) gives the two
logs of `OracleVerifier.runWithLog`: the ambient queries of the prover and the sampler, and the
decision's log. It keeps only the `ambient` part of the entries of the moves and drops the queries
to the challenge oracles.

## Main definitions

* `Querier`: who made the queries of an entry: the prover, the sampler or the decision.
* `QueriesAt spec s`: one entry: a partial transcript, the querier that made queries there, and
  its queries.
* `MoveInstrumentation.mapMovesWith`: wrap each action of a strategy, for example so that it logs
  an entry. The runner `Interaction.TwoParty.Lens.run` still performs every move.
* `runLoggingMoves`: run two strategies and log an entry for each action.
* `OracleVerifier.QueriesByMove V Out`: the queries of a whole run of `V`, by move, with the
  outcome and the decision's queries.
* `OracleVerifier.runWithQueriesByMove`: the run of `V` that produces them.
* `OracleVerifier.AmbientQueriesByMove`, `OracleVerifier.runWithAmbientQueriesByMove`: the same,
  with only the decision's ambient queries.

## Main statements

* `MoveInstrumentation.run_mapMovesWith`: the runner commutes with wrapping each action.
* `runLoggingMoves_log`: concatenating the queries of the entries gives the query log of the
  ordinary run.
* `OracleVerifier.runWithQueriesByMove_toLog`,
  `OracleVerifier.runWithAmbientQueriesByMove_toLog`: forgetting the entries gives the logs of
  the interaction and of the decision.
-/

@[expose] public section

universe u uA vC

namespace Interactive

open Interaction

open PFunctor FreeM Interaction.TwoParty.Lens OracleComp Oracle OracleSpec

/-! ### Entries of the log -/

/-- The party that made the queries of an entry. -/
inductive Querier where
  /-- The prover, which acts at every move and at the leaf, and possibly in a setup before the
  run. -/
  | prover
  /-- The sampler, which acts at every move and at the leaf. -/
  | sampler
  /-- The verifier's decision, after the last move. -/
  | decision
  deriving DecidableEq

/-- The two-party role of the querier. The prover sends, and the sampler and the decision
receive. The role depends only on the querier. -/
def Querier.role : Querier → Interaction.TwoParty.Role
  | .prover => .sender
  | .sampler | .decision => .receiver

/-- The queries that one querier made at one partial transcript: the moves made before them, the
querier and all its queries. -/
structure QueriesAt {ι : Type} (spec : OracleSpec ι) (s : OracleProtocol) where
  /-- The moves made before these queries. -/
  before : PartialTranscript oracleSig s
  /-- The party that made these queries. -/
  querier : Querier
  /-- The queries and their successful responses, in order and with repeats. -/
  queries : QueryLog spec

namespace QueriesAt

/-- The two-party role of the entry's querier. -/
def role {ι : Type} {spec : OracleSpec ι} {s : OracleProtocol}
    (entry : QueriesAt spec s) : Interaction.TwoParty.Role := entry.querier.role

/-- Turn an entry of the child protocol reached by the move `x` into an entry of the parent
protocol, by putting `x` in front of its partial transcript. -/
def cons {ι : Type} {spec : OracleSpec ι} {a : OraclePos}
    {next : OraclePoly.B a → OracleProtocol} (x : Move oracleSig a)
    (entry : QueriesAt spec (next (oracleSig.toFunB a x))) : QueriesAt spec (.liftBind a next) :=
  ⟨.cons x entry.before, entry.querier, entry.queries⟩

end QueriesAt

/-- Concatenate the queries of the entries, in execution order. -/
def concatQueries {ι : Type} {spec : OracleSpec ι} {s : OracleProtocol}
    (entries : List (QueriesAt spec s)) : QueryLog spec := entries.flatMap (·.queries)

/-! ### Wrapping each action of a strategy -/

namespace MoveInstrumentation

/-- A monad morphism applied to PolyFun's exchange `step` equals `step` of the morphism applied to
each part. -/
theorem map_step {m n : Type u → Type u} [Monad m] [Monad n]
    (F : m →ᵐ n) {X R : Type u} {A B : X → Type u} (role : Interaction.TwoParty.Role)
    (p : m (Choice .focal role X A)) (c : m (Choice .counterpart role X B))
    (k : ∀ x, A x → B x → m R) :
    F.toFun R (step role .focalFirst p c k) =
      step role .focalFirst (F.toFun _ p) (F.toFun _ c)
        (fun x a b => F.toFun R (k x a b)) := by
  cases role <;> simp only [step, Schedule.seq, F.toFun_bind']

section Strategies
variable {P : PFunctor.{uA, u}} {l : PFunctor.Lens P rolePoly.{u}}
  {m n k : Type u → Type u} [Monad m] [Monad n] [Monad k]
  {C : FreeM P PUnit.{u + 1} → Type vC}

/-- Wrap every action of a strategy with `action`, at each node and at the leaf. Each action also
receives an environment `C s`, which `descend` updates along each move. The result is again a
strategy: the runner `Interaction.TwoParty.Lens.run` still performs every exchange. -/
def mapMovesWith
    (action : {s : FreeM P PUnit.{u + 1}} → {A : Type u} →
      C s → Participant.{u} → m A → n A)
    (descend : (a : P.A) → (next : P.B a → FreeM P PUnit.{u + 1}) →
      (x : Move l a) → C (.liftBind a next) → C (next (l.toFunB a x))) :
    {s : FreeM P PUnit.{u + 1}} → {Out : Transcript l s → Type u} →
    C s → (agent : Participant.{u}) → Strategy l m agent s Out → Strategy l n agent s Out
  | .pure _, _, env, agent, p => action env agent p
  | .liftBind a next, _, env, agent, p =>
    Choice.map agent (owner l a)
      (fun x child => mapMovesWith (@action) descend (descend a next x env) agent child) <$>
        action env agent p

/-- The runner `TwoParty.Lens.run` commutes with wrapping each action by `mapMovesWith`: `F`
applied to the run of the wrapped strategies is `G` applied to the run of the original ones. It
suffices that applying `F` to each wrapped action agrees with applying `G` to the unwrapped
action. The polynomial, the lens, the environment and all three monads are arbitrary. PolyFun
does not state this law, and with it a logged run needs no runner of its own. -/
theorem run_mapMovesWith [LawfulMonad m] [LawfulMonad n] [LawfulMonad k]
    (F : n →ᵐ k) (G : m →ᵐ k)
    (action : {s : FreeM P PUnit.{u + 1}} → {A : Type u} →
      C s → Participant.{u} → m A → n A)
    (descend : (a : P.A) → (next : P.B a → FreeM P PUnit.{u + 1}) →
      (x : Move l a) → C (.liftBind a next) → C (next (l.toFunB a x)))
    (comm : ∀ {s A} (env : C s) agent (p : m A), F.toFun A (action env agent p) = G.toFun A p) :
    (s : FreeM P PUnit.{u + 1}) → {OutP OutC : Transcript l s → Type u} →
    (env : C s) → (p : Focal l m s OutP) → (c : Counterpart l m s OutC) →
    F.toFun _ (TwoParty.Lens.run s (mapMovesWith (C := C) (@action) descend env .focal p)
      (mapMovesWith (C := C) (@action) descend env .counterpart c)) =
      G.toFun _ (Interaction.TwoParty.Lens.run s p c)
  | .pure leaf, _, _, env, p, c => by
    cases leaf
    simp only [mapMovesWith, FreeM.pure_eq_pure, run_done, F.toFun_bind', G.toFun_bind',
      F.toFun_pure', G.toFun_pure', comm]
  | .liftBind a next, _, _, env, p, c => by
    rw [run_node, run_node]
    simp only [mapMovesWith, step_map_left, step_map_right]
    rw [map_step F, map_step G]
    simp only [comm]
    congr 1
    funext x pn cn
    simp only [F.toFun_bind', G.toFun_bind', F.toFun_pure', G.toFun_pure']
    rw [run_mapMovesWith F G (@action) descend comm]

end Strategies

/-- Map each entry of a list-valued writer to a list, and concatenate the results. This is a monad
morphism. PolyFun's `WriterT.mapOutputHom` would need a `[Monoid M]` instance, and Lean does not
find `Monoid (List _)` with these imports, so this file keeps its own version. -/
def writerMap {m : Type u → Type u} [Monad m] [LawfulMonad m] {A B : Type u}
    (f : A → List B) : WriterT (List A) m →ᵐ WriterT (List B) m where
  toFun _ p := WriterT.mk ((fun r => (r.1, r.2.flatMap f)) <$> p.run)
  toFun_pure' _ := by
    apply WriterT.ext
    simp [WriterT.run_mk]
  toFun_bind' p k := by
    apply WriterT.ext
    simp only [WriterT.run_mk, WriterT.run_bind, _root_.map_bind,
      Functor.map_map, bind_map_left]
    congr 1
    funext r
    congr 1
    funext t
    simp only [List.flatMap_append]

end MoveInstrumentation

/-! ### Logging a run move by move -/

/-- Run one participant action and log it as an entry. The entry records the partial transcript,
the querier and the successful queries. The querier is the prover for the focal participant and
the sampler for the counterpart. -/
def logMove {ι : Type} {spec : OracleSpec ι} {root s : OracleProtocol} {A : Type}
    (embed : PartialTranscript oracleSig s → PartialTranscript oracleSig root)
    (agent : Participant)
    (p : OracleComp spec A) : WriterT (List (QueriesAt spec root)) (OracleComp spec) A :=
  WriterT.mk ((fun r => (r.1, [⟨embed .empty,
    match agent with | .focal => .prover | .counterpart => .sampler, r.2⟩])) <$>
      p.withQueryLog)

/-- From an embedding of the partial transcripts of `.liftBind a next` into those of the root
protocol, the embedding for the child reached by the move `x`: put `x` in front, then embed. -/
def embedAfterMove {root : OracleProtocol} (a : OraclePos)
    (next : OraclePoly.B a → OracleProtocol) (x : Move oracleSig a)
    (embed : PartialTranscript oracleSig (.liftBind a next) → PartialTranscript oracleSig root) :
    PartialTranscript oracleSig (next (oracleSig.toFunB a x)) →
      PartialTranscript oracleSig root :=
  fun tail => embed (.cons x tail)

/-- Run the strategies `p` and `c` with `TwoParty.Lens.run`, each action wrapped by `logMove`.
The writer monad collects one entry per action. -/
def runLoggingMoves {ι : Type} {spec : OracleSpec ι} (s : OracleProtocol)
    {OutP OutC : Transcript oracleSig s → Type}
    (p : Focal oracleSig (OracleComp spec) s OutP)
    (c : Counterpart oracleSig (OracleComp spec) s OutC) :
    OracleComp spec (((tr : Transcript oracleSig s) × OutP tr × OutC tr) ×
      List (QueriesAt spec s)) :=
  (Interaction.TwoParty.Lens.run s
    (MoveInstrumentation.mapMovesWith
      (C := fun t => PartialTranscript oracleSig t → PartialTranscript oracleSig s)
      (@logMove ι spec s) (@embedAfterMove s) id .focal p)
    (MoveInstrumentation.mapMovesWith
      (C := fun t => PartialTranscript oracleSig t → PartialTranscript oracleSig s)
      (@logMove ι spec s) (@embedAfterMove s) id .counterpart c)).run

/-- Concatenating the queries of the logged entries gives the query log of the ordinary run. The
proof applies `MoveInstrumentation.run_mapMovesWith`. -/
theorem runLoggingMoves_log {ι : Type} {spec : OracleSpec ι} (s : OracleProtocol)
    {OutP OutC : Transcript oracleSig s → Type}
    (p : Focal oracleSig (OracleComp spec) s OutP)
    (c : Counterpart oracleSig (OracleComp spec) s OutC) :
    (fun r => (r.1, concatQueries r.2)) <$> runLoggingMoves s p c =
      (Interaction.TwoParty.Lens.run s p c).withQueryLog := by
  have comm {t A} (env : PartialTranscript oracleSig t → PartialTranscript oracleSig s) agent
      (program : OracleComp spec A) :
      (MoveInstrumentation.writerMap (fun entry : QueriesAt spec s => entry.queries))
        (logMove env agent program) = simulateQ spec.loggingOracle program := by
    apply WriterT.ext
    simp only [MoveInstrumentation.writerMap, logMove, WriterT.run_mk, Functor.map_map]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    change (fun a => (a.1, a.2)) <$> program.withQueryLog = program.withQueryLog
    exact LawfulFunctor.id_map _
  have natural := MoveInstrumentation.run_mapMovesWith
    (MoveInstrumentation.writerMap (fun entry : QueriesAt spec s => entry.queries))
    (simulateQ' spec.loggingOracle) (@logMove ι spec s)
    (@embedAfterMove s)
    (fun env agent program => comm env agent program) s id p c
  exact congrArg WriterT.run natural

/-- Putting a move in front of the partial transcript of each child entry does not change the
concatenated queries. -/
theorem concatQueries_cons {ι : Type} {spec : OracleSpec ι} {a : OraclePos}
    {next : OraclePoly.B a → OracleProtocol} (x : Move oracleSig a)
    (entries : List (QueriesAt spec (next (oracleSig.toFunB a x)))) :
    concatQueries (entries.map (QueriesAt.cons x)) = concatQueries entries := by
  induction entries with
  | nil => rfl
  | cons entry entries ih =>
    simpa only [concatQueries, List.map_cons, List.flatMap_cons, QueriesAt.cons] using
      congrArg (entry.queries ++ ·) ih

/-- Keeping only the ambient queries of each entry commutes with concatenating the entries'
queries in order. -/
theorem concatQueries_fst {ι κ : Type} {a : OracleSpec ι} {b : OracleSpec κ}
    {s : OracleProtocol} (entries : List (QueriesAt (a + b) s)) :
    concatQueries (entries.map (fun entry =>
      (⟨entry.before, entry.querier, entry.queries.fst⟩ : QueriesAt a s))) =
      (concatQueries entries).fst := by
  induction entries with
  | nil => rfl
  | cons entry rest ih =>
    simpa only [concatQueries, List.map_cons, List.flatMap_cons, QueryLog.fst_append] using
      congrArg (entry.queries.fst ++ ·) ih

/-- Keep the public queries of an entry. -/
def QueriesAt.publicQueries {ι : Type} {spec : OracleSpec ι} {s : OracleProtocol}
    (entry : QueriesAt (unifSpec + spec) s) : QueriesAt spec s :=
  ⟨entry.before, entry.querier, entry.queries.publicQueries⟩

/-- Projecting private coins out of each entry preserves the order of public queries. -/
theorem concatQueries_publicQueries {ι : Type} {spec : OracleSpec ι} {s : OracleProtocol}
    (entries : List (QueriesAt (unifSpec + spec) s)) :
    concatQueries (entries.map QueriesAt.publicQueries) =
      (concatQueries entries).publicQueries := by
  induction entries with
  | nil => rfl
  | cons entry rest ih =>
    simpa only [concatQueries, List.map_cons, List.flatMap_cons, QueryLog.snd_append,
      QueriesAt.publicQueries, QueryLog.publicQueries] using
      congrArg (entry.queries.publicQueries ++ ·) ih

/-! ### The queries of a verifier run by move -/

namespace OracleVerifier

variable {ι : Type} {S : Type} {ambient : OracleSpec ι} {s : OracleProtocol}
  {T : Path s → Type} {inputs : OracleBundle} {outputs : Path s → OracleBundle}
  {Out : Transcript oracleSig s → Type}

/-- The queries of a completed run by move: the entries of the prover and the sampler, and the full
query log of the final decision. -/
structure QueriesByMove (V : OracleVerifier ambient s S T inputs outputs)
    (Out : Transcript oracleSig s → Type) where
  /-- The outcome of the run: the transcript, the prover's output and the verdict, which may be a
  rejection. -/
  outcome : Outcome oracleSig s Out (OracleVerifier.Output T outputs)
  /-- The entries of the moves before the final decision, in execution order. -/
  moves : List (QueriesAt (ambient + challengeSpec oracleSig s) s)
  /-- The decision's queries as the decision made them: its ambient queries and its queries to
  the input oracles and the oracle messages. -/
  decisionQueries : QueryLog
    (ambient + (pathBundle inputs s (Transcript.path outcome.1)).spec)

namespace QueriesByMove

/-- Forget the entries and keep the two logs of `OracleVerifier.runWithLog`: the ambient queries
of the moves, concatenated in order, and the decision's queries. -/
def toLog {V : OracleVerifier ambient s S T inputs outputs} (r : QueriesByMove V Out) :=
  (⟨r.outcome, (concatQueries r.moves).fst, r.decisionQueries⟩ :
    (obs : Outcome oracleSig s Out (OracleVerifier.Output T outputs)) × QueryLog ambient ×
      QueryLog (ambient + (pathBundle inputs s (Transcript.path obs.1)).spec))

/-- The verifier's decision as an entry. Its partial transcript is the whole transcript of the
run, and its querier is `decision`, which has the receiver role. -/
def decision {V : OracleVerifier ambient s S T inputs outputs} (r : QueriesByMove V Out) :
    QueriesAt ambient s :=
  ⟨PartialTranscript.ofTranscript s r.outcome.1, .decision, r.decisionQueries.fst⟩

/-- The entries of the moves with only their ambient queries, followed by the decision. The
verifier queries only in its final decision, which is therefore one entry, the last. -/
def withDecision {V : OracleVerifier ambient s S T inputs outputs} (r : QueriesByMove V Out) :
    List (QueriesAt ambient s) :=
  r.moves.map (fun entry => ⟨entry.before, entry.querier, entry.queries.fst⟩) ++
    [r.decision]

/-- Each entry of `withDecision`, picked by its index, is a member of `withDecision`. -/
theorem mem_withDecision {V : OracleVerifier ambient s S T inputs outputs}
    (r : QueriesByMove V Out) (i : Fin r.withDecision.length) :
    r.withDecision[i] ∈ r.withDecision := List.getElem_mem _

/-- Keeping only the ambient queries of each move's entry commutes with concatenating the
moves' queries. -/
theorem moves_queries {V : OracleVerifier ambient s S T inputs outputs}
    (r : QueriesByMove V Out) :
    concatQueries (r.moves.map (fun entry =>
      (⟨entry.before, entry.querier, entry.queries.fst⟩ : QueriesAt ambient s))) =
      (concatQueries r.moves).fst := concatQueries_fst r.moves

/-- The concatenated queries of `withDecision` are the moves' ambient queries followed by the
decision's ambient queries. -/
theorem withDecision_queries {V : OracleVerifier ambient s S T inputs outputs}
    (r : QueriesByMove V Out) :
    concatQueries r.withDecision = (concatQueries r.moves).fst ++ r.decisionQueries.fst := by
  change (List.flatMap (fun entry : QueriesAt ambient s => entry.queries) (_ ++ _)) = _
  rw [List.flatMap_append]
  simpa only [concatQueries, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    decision] using
    congrArg (· ++ r.decisionQueries.fst) r.moves_queries

/-- Add a separate prover setup entry, with the given queries, in front of the moves' entries. It
sits at the empty partial transcript. -/
def withProverSetup {V : OracleVerifier ambient s S T inputs outputs}
    (r : QueriesByMove V Out) (queries : QueryLog ambient) : QueriesByMove V Out :=
  { r with moves := ⟨.empty, .prover, QueryLog.inl queries⟩ :: r.moves }

/-- The setup entry's queries come before the queries of all moves. -/
theorem toLog_withProverSetup {V : OracleVerifier ambient s S T inputs outputs}
    (r : QueriesByMove V Out) (queries : QueryLog ambient) :
    (r.withProverSetup queries).toLog =
      ⟨r.outcome, queries ++ (concatQueries r.moves).fst, r.decisionQueries⟩ := by
  simp only [toLog, withProverSetup, concatQueries, List.flatMap_cons, QueryLog.fst_append,
    QueryLog.fst_inl]
  rfl

/-- The decision is one of the entries of the run. -/
theorem decision_mem_withDecision {V : OracleVerifier ambient s S T inputs outputs}
    (r : QueriesByMove V Out) :
    r.decision ∈ r.withDecision := by simp [withDecision]

/-- The partial transcript at the decision is exactly the whole transcript of this run. -/
theorem decision_before {V : OracleVerifier ambient s S T inputs outputs}
    (r : QueriesByMove V Out) :
    r.decision.before = PartialTranscript.ofTranscript s r.outcome.1 := rfl

end QueriesByMove

/-- Run the verifier once. Log each move's queries with the partial transcript before the move,
then log the verifier's decision. The decision's log has both its bundle queries and its
ambient queries. -/
def runWithQueriesByMove (V : OracleVerifier ambient s S T inputs outputs) (stmt : S)
    (data : inputs.Data) (prover : Prover oracleSig (unifSpec + ambient) s Out) :
    OracleComp (unifSpec + (ambient + challengeSpec oracleSig s)) (QueriesByMove V Out) :=
  let full := unifSpec + (ambient + challengeSpec oracleSig s)
  (fun r => ⟨r.1, r.2.1, r.2.2⟩) <$> V.executeWith stmt data
    (ITrace := List (QueriesAt (ambient + challengeSpec oracleSig s) s))
    (DTrace := fun p => QueryLog (ambient + (pathBundle inputs s p).spec))
    (fun action => (fun r => (r.1, r.2.map QueriesAt.publicQueries)) <$> action.run)
    (MoveInstrumentation.mapMovesWith
      (C := fun t => PartialTranscript oracleSig t → PartialTranscript oracleSig s)
      (@logMove _ full s) (@embedAfterMove s) id .focal
      (prover.simulate QueryImpl.proverWithCoins))
    (MoveInstrumentation.mapMovesWith
      (C := fun t => PartialTranscript oracleSig t → PartialTranscript oracleSig s)
      (@logMove _ full s) (@embedAfterMove s) id .counterpart
      (sampler oracleSig s QueryImpl.challengeWithCoins))
    (fun p view pathData => (simulateQ (QueryImpl.addLift
      (QueryImpl.verifierWithCoins : QueryImpl ambient (OracleComp full))
      ((pathBundle inputs s p).answer pathData)).withLogging
      (V.decide stmt p view).run).run)

/-- Forgetting the entries gives the run with the queries of the interaction logged, followed by
the decision with all its queries logged. -/
theorem runWithQueriesByMove_toLog (V : OracleVerifier ambient s S T inputs outputs) (stmt : S)
    (data : inputs.Data) (prover : Prover oracleSig (unifSpec + ambient) s Out) :
    QueriesByMove.toLog <$> V.runWithQueriesByMove stmt data prover = (do
  let full := unifSpec + (ambient + challengeSpec oracleSig s)
  let ⟨⟨tr, out, _⟩, proveLog⟩ ← (simulateQ (QueryImpl.id' full).withLogging
    (Interaction.TwoParty.Lens.run s
      (prover.simulate QueryImpl.proverWithCoins)
      (sampler oracleSig s QueryImpl.challengeWithCoins))).run
  let p := Transcript.path tr
  let view := toView s tr
  let pathData : (pathBundle inputs s p).Data := (data, oracleMessages s tr)
  let handler : QueryImpl (ambient + (pathBundle inputs s p).spec)
      (OracleComp full) := QueryImpl.addLift
    (QueryImpl.verifierWithCoins : QueryImpl ambient (OracleComp full))
    ((pathBundle inputs s p).answer pathData)
  let ⟨verdict, verifyLog⟩ ← (simulateQ handler.withLogging (V.decide stmt p view).run).run
  pure ⟨⟨tr, out, verdict.map fun t => (t, (V.outputMap stmt p view).f pathData)⟩,
    proveLog.publicQueries.fst, verifyLog⟩) := by
  simp only [runWithQueriesByMove, executeWith, Functor.map_map, _root_.map_bind, bind_map_left]
  have id_logging {α : Type} (p : OracleComp (unifSpec + (ambient + challengeSpec oracleSig s)) α) :
      (simulateQ (QueryImpl.id' _).withLogging p).run =
        p.withQueryLog := rfl
  rw [id_logging, ← runLoggingMoves_log, bind_map_left]
  refine bind_congr fun r => ?_
  simp only [QueriesByMove.toLog, LawfulApplicative.map_pure, concatQueries_publicQueries]

/-! ### Ambient queries by move -/

section AmbientQueriesByMove

variable {ι : Type} {S : Type} {ambient : OracleSpec ι} {s : OracleProtocol}
  {T : Path s → Type} {inputs : OracleBundle} {outputs : Path s → OracleBundle}
  {Out : Transcript oracleSig s → Type}

/-- The entries of the moves of a run, with their ambient queries and challenge draws, and the
ambient queries of the final decision. The decision's queries to the input oracles and the oracle
messages are not recorded. -/
structure AmbientQueriesByMove (V : OracleVerifier ambient s S T inputs outputs)
    (Out : Transcript oracleSig s → Type) where
  /-- The outcome of the run: the transcript, the prover's output and the verdict, which may be a
  rejection. -/
  outcome : Outcome oracleSig s Out (OracleVerifier.Output T outputs)
  /-- The entries of the moves, produced by the same runner as in `QueriesByMove`. -/
  moves : List (QueriesAt (ambient + challengeSpec oracleSig s) s)
  /-- The decision's ambient queries and the answers it received. -/
  decisionQueries : QueryLog ambient

namespace AmbientQueriesByMove

/-- Forget the entries and keep the two logs of `OracleVerifier.runWithAmbientLog`: the ambient
queries of the moves, concatenated in order, and the decision's ambient queries. -/
def toLog {V : OracleVerifier ambient s S T inputs outputs} (r : AmbientQueriesByMove V Out) :=
  (r.outcome, (concatQueries r.moves).fst, r.decisionQueries)

/-- The verifier's decision as an entry. Its partial transcript is the whole transcript of the
run, and its querier is `decision`, which has the receiver role. -/
def decision {V : OracleVerifier ambient s S T inputs outputs}
    (r : AmbientQueriesByMove V Out) :
    QueriesAt ambient s :=
  ⟨PartialTranscript.ofTranscript s r.outcome.1, .decision, r.decisionQueries⟩

/-- The moves of the run with only their ambient queries, ending with the decision as its own
entry. -/
def withDecision {V : OracleVerifier ambient s S T inputs outputs}
    (r : AmbientQueriesByMove V Out) :
    List (QueriesAt ambient s) :=
  r.moves.map (fun entry => ⟨entry.before, entry.querier, entry.queries.fst⟩) ++
    [r.decision]

/-- Each entry of `withDecision`, picked by its index, is a member of `withDecision`. -/
theorem mem_withDecision {V : OracleVerifier ambient s S T inputs outputs}
    (r : AmbientQueriesByMove V Out) (i : Fin r.withDecision.length) :
    r.withDecision[i] ∈ r.withDecision := List.getElem_mem _

/-- The decision is one of the entries of `withDecision`. -/
theorem decision_mem_withDecision {V : OracleVerifier ambient s S T inputs outputs}
    (r : AmbientQueriesByMove V Out) : r.decision ∈ r.withDecision := by simp [withDecision]

/-- The concatenated queries of `withDecision` are the moves' ambient queries followed by the
decision's ambient queries. -/
theorem withDecision_queries {V : OracleVerifier ambient s S T inputs outputs}
    (r : AmbientQueriesByMove V Out) :
    concatQueries r.withDecision = (concatQueries r.moves).fst ++ r.decisionQueries := by
  change (List.flatMap (fun entry : QueriesAt ambient s => entry.queries) (_ ++ _)) = _
  rw [List.flatMap_append]
  simpa only [concatQueries, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    decision] using congrArg (· ++ r.decisionQueries) (concatQueries_fst r.moves)

end AmbientQueriesByMove

/-- Run the verifier as `runWithQueriesByMove` does, with the same entries for the moves, but log
only the ambient queries of the final decision. -/
def runWithAmbientQueriesByMove (V : OracleVerifier ambient s S T inputs outputs) (stmt : S)
    (data : inputs.Data) (prover : Prover oracleSig (unifSpec + ambient) s Out) :
    OracleComp (unifSpec + (ambient + challengeSpec oracleSig s)) (AmbientQueriesByMove V Out) :=
  let full := unifSpec + (ambient + challengeSpec oracleSig s)
  let toFull : QueryImpl ambient (OracleComp full) := QueryImpl.verifierWithCoins
  (fun r => ⟨r.1, r.2.1, r.2.2⟩) <$> V.executeWith stmt data
    (ITrace := List (QueriesAt (ambient + challengeSpec oracleSig s) s))
    (DTrace := fun _ => QueryLog ambient)
    (fun action => (fun r => (r.1, r.2.map QueriesAt.publicQueries)) <$> action.run)
    (MoveInstrumentation.mapMovesWith
      (C := fun t => PartialTranscript oracleSig t → PartialTranscript oracleSig s)
      (@logMove _ full s) (@embedAfterMove s) id .focal
      (prover.simulate QueryImpl.proverWithCoins))
    (MoveInstrumentation.mapMovesWith
      (C := fun t => PartialTranscript oracleSig t → PartialTranscript oracleSig s)
      (@logMove _ full s) (@embedAfterMove s) id .counterpart
      (sampler oracleSig s QueryImpl.challengeWithCoins))
    (fun p view pathData => (simulateQ
      (QueryImpl.addLift toFull.withLogging ((pathBundle inputs s p).answer pathData) :
        QueryImpl _ (WriterT (QueryLog ambient) (OracleComp full)))
      (V.decide stmt p view).run).run)

/-- Forgetting the entries gives the run with the queries of the interaction logged, followed by
the decision with its ambient queries logged. -/
theorem runWithAmbientQueriesByMove_toLog (V : OracleVerifier ambient s S T inputs outputs)
    (stmt : S) (data : inputs.Data) (prover : Prover oracleSig (unifSpec + ambient) s Out) :
    AmbientQueriesByMove.toLog <$> V.runWithAmbientQueriesByMove stmt data prover = (
      let full := unifSpec + (ambient + challengeSpec oracleSig s)
      let toFull : QueryImpl ambient (OracleComp full) := QueryImpl.verifierWithCoins
      (simulateQ (QueryImpl.id' full).withLogging (TwoParty.Lens.run s
        (prover.simulate QueryImpl.proverWithCoins)
        (sampler oracleSig s QueryImpl.challengeWithCoins))).run >>= fun x =>
      let tr := x.1.1
      let p := Transcript.path tr
      let pathData : (pathBundle inputs s p).Data := (data, oracleMessages s tr)
      (simulateQ (QueryImpl.addLift toFull.withLogging
          ((pathBundle inputs s p).answer pathData) :
            QueryImpl _ (WriterT (QueryLog ambient) (OracleComp full)))
        (V.decide stmt p (toView s tr)).run).run >>= fun y =>
      pure (⟨tr, x.1.2.1, y.1.map fun t => (t, (V.outputMap stmt p (toView s tr)).f pathData)⟩,
        x.2.publicQueries.fst, y.2)) := by
  simp only [runWithAmbientQueriesByMove, executeWith, Functor.map_map,
    _root_.map_bind, bind_map_left]
  have id_logging {α : Type} (p : OracleComp (unifSpec + (ambient + challengeSpec oracleSig s)) α) :
      (simulateQ (QueryImpl.id' _).withLogging p).run =
        p.withQueryLog := rfl
  rw [id_logging, ← runLoggingMoves_log, bind_map_left]
  refine bind_congr fun r => ?_
  simp only [AmbientQueriesByMove.toLog, LawfulApplicative.map_pure, concatQueries_publicQueries]

end AmbientQueriesByMove

end OracleVerifier
end Interactive
