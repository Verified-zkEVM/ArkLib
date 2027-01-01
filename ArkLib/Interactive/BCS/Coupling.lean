/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import ArkLib.ToVCVio.UniformDraws
public import ArkLib.Interactive.BCS.Reduction
public import ArkLib.Interactive.Security.RunPrivateDraws

/-!
# Coupling the online prover to the compiled experiment

The reduction prover simulates the compiled interaction in its own state. Each time it sends
an oracle message, it extracts the data from the log through the corresponding commitment.

## Main definitions

* `simulatePlay` runs the prover with private challenge draws and records the log at each send.

## Main statements

* `traceRun_bind` expresses the compiled experiment as a private simulation followed by the
  verifier's decision in the resulting world state.
* `coupling_bind` and `coupling` identify the joint law of the chosen input, reconstructed
  source transcript and saved prover output. The former allows a randomized continuation.

## Implementation notes

The log at each send includes the chooser's queries and all prover queries through that send.
Public messages and commitments both advance the send index. Challenges leave it unchanged.
The coupling omits the verifier verdicts. Relating the verdicts requires a separate argument
about replay and the accepted openings.

## References

* [Chiesa, A., and Yogev, E., *Building Cryptographic Proofs from Hash Functions*][ChiesaYogev2024],
  Lemma 24.3.2.

Parts of this file were produced with Claude (Anthropic) and Codex (OpenAI).
-/

@[expose] public section

namespace Interactive.BCS

open Interaction PFunctor FreeM Interaction.TwoParty.Lens OracleComp OracleSpec
open scoped ENNReal

variable {ι : Type} {ambient : OracleSpec.{0, 0} ι} {p : OracleProtocolSpec}
  {X S T W U : Type} {I : OracleInterface X} {B : OracleBundle}

open FunctionalCommitment

variable (s : Schemes ambient p) (d : Budgets s) (world : StatefulOracle unifSpec ambient)
  {O : Transcript (protocol s) → Type}

variable (V : OracleVerifier p S T B .empty)
  [∀ c, SampleableType (challengeSpec plainRoles (protocol s) c)]
  (adv : AdaptiveProver ambient (S × B.Data) (protocol s) O)

section Play

variable {A : Type}

/-- Simulate each action in the same world, recording the cumulative log at each send.
After the last send the log selector returns the final prover log. -/
def simulatePlay (w : StatefulOracle unifSpec ambient) :
    (q : ProtocolSpec) → {F : Transcript q → Type} → Draw q → Memory w →
    ProverStrategy (unifSpec + ambient) q F →
    ((tr : Transcript q) → F tr → (ℕ → QueryLog ambient) → Memory w → ProbComp A) → ProbComp A
  | .pure _, _, _, mem, P, f => do
    let (out, last) ← (simulateQ (logging w) (show OracleComp _ _ from P)).run mem
    f ⟨⟩ out (fun _ => last.2) last
  | .liftBind (.message _) next, _, draw, mem, P, f => do
    let (⟨x, tail⟩, st) ← (simulateQ (logging w) (show OracleComp _ _ from P)).run mem
    simulatePlay w (next x) ⟨fun c => draw ⟨.inr ⟨x, c.val⟩, c.property⟩⟩ st tail
      fun tr out cuts => f ⟨x, tr⟩ out (Nat.casesOn · st.2 cuts)
  | .liftBind (.challenge _) next, _, draw, mem, P, f => do
    let (more, st) ← (simulateQ (logging w) (show OracleComp _ _ from P)).run mem
    let x ← draw ⟨.inl ⟨⟩, rfl⟩
    simulatePlay w (next ()) ⟨fun c => draw ⟨.inr ⟨(), c.val⟩, c.property⟩⟩ st (more x)
      fun tr => f ⟨x, tr⟩

/-- A private draw preserves the world state and log. -/
theorem logging_liftCompLeft (w : StatefulOracle unifSpec ambient) (a : ProbComp A) :
    simulateQ (logging w) (liftCompLeft a) = liftM a := by
  unfold liftCompLeft
  rw [QueryImpl.simulateQ_liftComp_left_eq_of_apply _
    ((QueryImpl.id' unifSpec).liftTarget (StateT (Memory w) ProbComp)) (fun _ => rfl),
    simulateQ_liftTarget, simulateQ_id']

/-- Ignoring the cuts gives the result and final memory of the entire logged execution. -/
theorem simulatePlay_ignore_cuts (w : StatefulOracle unifSpec ambient) :
    (q : ProtocolSpec) → {F : Transcript q → Type} → (draw : Draw q) → (mem : Memory w) →
    (P : ProverStrategy (unifSpec + ambient) q F) →
    (f : (tr : Transcript q) → F tr → Memory w → ProbComp A) →
    simulatePlay w q draw mem P (fun tr out _ => f tr out) = (do
      let (⟨tr, out, _⟩, last) ← (simulateQ (logging w) (Interaction.TwoParty.Lens.run q P
        (sampler plainRoles q fun c => liftCompLeft (draw c)))).run mem
      f tr out last)
  | .pure ⟨⟩, _, _, mem, P, f => by
    rw [simulatePlay, run_pure]
    simp only [sampler, samplerEnd, PureEnd.toStrategy, PureEnd.mapOutput,
      simulateQ_bind, simulateQ_pure, StateT.run_bind,
      StateT.run_pure, bind_assoc, LawfulMonad.pure_bind]
  | .liftBind (.message _) next, _, draw, mem, P, f => by
    rw [simulatePlay, run_node, sampler_message]
    simp only [owner_plain_message, step, Schedule.seq, LawfulMonad.pure_bind]
    erw [simulateQ_bind, StateT.run_bind, bind_assoc]
    refine bind_congr fun ⟨⟨x, tail⟩, st⟩ => ?_
    erw [simulateQ_bind, StateT.run_bind, bind_assoc]
    simp only [simulateQ_pure, StateT.run_pure, LawfulMonad.pure_bind]
    rw [simulatePlay_ignore_cuts w (next x)]
    exact bind_congr fun ⟨⟨_, _, _⟩, _⟩ => rfl
  | .liftBind (.challenge _) next, _, draw, mem, P, f => by
    rw [simulatePlay, run_node, sampler_challenge]
    simp only [owner_plain_challenge, bind_map_left, step, Schedule.seq]
    erw [simulateQ_bind, StateT.run_bind, bind_assoc]
    refine bind_congr fun ⟨more, st⟩ => ?_
    erw [simulateQ_bind, StateT.run_bind, bind_assoc, logging_liftCompLeft, StateT.run_liftM,
      bind_assoc]
    simp only [LawfulMonad.pure_bind]
    refine bind_congr fun x => ?_
    erw [simulateQ_bind, StateT.run_bind, bind_assoc]
    simp only [simulateQ_pure, StateT.run_pure, LawfulMonad.pure_bind]
    rw [simulatePlay_ignore_cuts w (next ())]
    exact bind_congr fun ⟨⟨_, _, _⟩, _⟩ => rfl

open ProverLogSegments
section Actions

variable {κ : Type} {chal : OracleSpec κ} {root : ProtocolSpec}

local notation "Full" => unifSpec + (ambient + chal)

/-- Run the prover and sampler with a log for each action. At each send, record the
partial transcript before the move in the coordinates of the original protocol. -/
private def runActions (q : ProtocolSpec) {F : Transcript q → Type}
    (env : PartialTranscript plainRoles q → PartialTranscript plainRoles root)
    (P : ProverStrategy Full q F)
    (draw : QueryImpl (challengeSpec plainRoles q) (OracleComp Full)) :
    OracleComp Full (((tr : Transcript q) × F tr × Unit) × List (Entry Full root)) :=
  (Interaction.TwoParty.Lens.run q
    (MoveInstrumentation.mapMovesWith
      (C := fun t => PartialTranscript plainRoles t → PartialTranscript plainRoles root)
      (@logAction _ Full root) (@descend root) env .focal P)
    (MoveInstrumentation.mapMovesWith
      (C := fun t => PartialTranscript plainRoles t → PartialTranscript plainRoles root)
      (@logAction _ Full root) (@descend root) env .counterpart
      (sampler plainRoles q draw))).run

/-- A send records the prover's queries with a marker and an empty sampler log. -/
private theorem runActions_message {next : X → ProtocolSpec}
    {F : Transcript (.liftBind (.message X) next) → Type}
    (env : PartialTranscript plainRoles (.liftBind (.message X) next) →
      PartialTranscript plainRoles root)
    (P : ProverStrategy Full (.liftBind (.message X) next) F)
    (draw : QueryImpl (challengeSpec plainRoles (.liftBind (.message X) next)) (OracleComp Full)) :
    runActions _ env P draw = (do
      let (⟨x, tail⟩, queries) ← (show OracleComp Full _ from P).withQueryLog
      let (⟨tr, out, _⟩, entries) ← runActions (next x)
        (descend (.message X) next x env) tail
        ⟨fun c => draw ⟨.inr ⟨x, c.val⟩, c.property⟩⟩
      pure (⟨⟨x, tr⟩, out, ()⟩, (some (env .empty), queries) :: (none, []) :: entries)) := by
  unfold runActions
  erw [run_node, sampler_message]
  simp only [MoveInstrumentation.mapMovesWith, owner_plain_message,
    step, Schedule.seq, logAction, WriterT.run_bind, WriterT.run_mk, WriterT.run_pure,
    bind_map_left, _root_.map_bind, withQueryLog_pure, LawfulMonad.pure_bind,
    LawfulApplicative.map_pure, List.empty_eq, List.cons_append, List.nil_append, List.append_nil]
  rfl

/-- A challenge records the prover's action and then the draw, both without markers. -/
private theorem runActions_challenge {next : Unit → ProtocolSpec}
    {F : Transcript (.liftBind (.challenge X) next) → Type}
    (env : PartialTranscript plainRoles (.liftBind (.challenge X) next) →
      PartialTranscript plainRoles root)
    (P : ProverStrategy Full (.liftBind (.challenge X) next) F)
    (draw : QueryImpl (challengeSpec plainRoles (.liftBind (.challenge X) next))
      (OracleComp Full)) :
    runActions _ env P draw = (do
      let (more, queries) ← (show OracleComp Full _ from P).withQueryLog
      let (x, answers) ← (draw ⟨.inl ⟨⟩, rfl⟩).withQueryLog
      let (⟨tr, out, _⟩, entries) ← runActions (next ())
        (descend (.challenge X) next x env) (more x)
        ⟨fun c => draw ⟨.inr ⟨(), c.val⟩, c.property⟩⟩
      pure (⟨⟨x, tr⟩, out, ()⟩, (none, queries) :: (none, answers) :: entries)) := by
  unfold runActions
  erw [run_node, sampler_challenge]
  simp only [MoveInstrumentation.mapMovesWith, owner_plain_challenge,
    step, Schedule.seq, logAction, WriterT.run_bind, WriterT.run_mk, WriterT.run_pure,
    bind_map_left, _root_.map_bind, withQueryLog_map,
    LawfulApplicative.map_pure, List.empty_eq, List.cons_append, List.nil_append, List.append_nil]
  rfl

/-- At a leaf the prover's final action contributes its queries without a send marker. -/
private theorem runActions_done {F : Transcript (.pure ()) → Type}
    (env : PartialTranscript plainRoles (FreeM.pure ()) → PartialTranscript plainRoles root)
    (P : ProverStrategy Full (.pure ()) F)
    (draw : QueryImpl (challengeSpec plainRoles (.pure ())) (OracleComp Full)) :
    runActions _ env P draw = (do
      let (out, queries) ← (show OracleComp Full _ from P).withQueryLog
      pure (⟨⟨⟩, out, ()⟩, [(none, queries), (none, [])])) := by
  unfold runActions
  simp only [MoveInstrumentation.mapMovesWith, run_pure, sampler, samplerEnd,
    PureEnd.toStrategy, PureEnd.mapOutput, logAction, WriterT.run_bind, WriterT.run_mk,
    WriterT.run_pure, bind_map_left, withQueryLog_pure, LawfulMonad.pure_bind,
    LawfulApplicative.map_pure]
  rfl

/-- Accumulate an action log, setting aside the current log at each send. -/
private def scanCuts :
    List (Entry Full root) → QueryLog ambient → (ℕ → QueryLog ambient) × QueryLog ambient
  | [], log => (fun _ => log, log)
  | (none, qs) :: rest, log => scanCuts rest (log ++ qs.publicQueries.fst)
  | (some _, qs) :: rest, log =>
    let soFar := log ++ qs.publicQueries.fst
    let tail := scanCuts rest soFar
    (fun i => Nat.casesOn i soFar tail.1, tail.2)

/-- Prepend the chooser log to the cumulative log at send `i`. Past the last send,
use the log of the entire interaction, including the prover's final action. -/
private def cutsAt (log : QueryLog ambient) (seg : ProverLogSegments ambient root) (i : ℕ) :
    QueryLog ambient :=
  log ++ if h : i < seg.messages.length then seg.cumulative ⟨i, h⟩ else seg.concat

/-- Scanning the entries gives the same send prefixes and final log as splitting
the entries at sends and then concatenating the resulting segments. -/
private theorem scanCuts_eq (entries : List (Entry Full root))
    (log pending : QueryLog ambient) :
    scanCuts entries (log ++ pending) =
      (cutsAt log (splitAtSends entries pending),
        log ++ (splitAtSends entries pending).concat) := by
  induction entries generalizing log pending with
  | nil =>
    ext i <;> simp [scanCuts, splitAtSends, cutsAt, concat]
  | cons entry entries ih =>
    obtain ⟨marker, qs⟩ := entry
    cases marker with
    | none => simp only [scanCuts, splitAtSends, List.append_assoc, ih]
    | some before =>
      have h := ih (log ++ pending ++ qs.publicQueries.fst) []
      rw [List.append_nil] at h
      simp only [scanCuts, splitAtSends, h]
      refine Prod.ext (funext fun i => ?_) ?_
      · cases i with
        | zero => simp [cutsAt, cumulative]
        | succ i =>
          simp [cutsAt, cumulative, concat]
          split <;> simp
      · simp [concat]

/-- Run the world handler in its own state and answer coin and challenge queries
with private draws. -/
private def respond (w : StatefulOracle unifSpec ambient) (draw : QueryImpl chal ProbComp) :
    QueryImpl Full (StateT w.State ProbComp) :=
  (QueryImpl.id' unifSpec).liftTarget (StateT w.State ProbComp) +
    (w.impl + draw.liftTarget (StateT w.State ProbComp))

/-- Logging one prover action directly gives the same result and state as running
the instrumented action and retaining only its world queries. -/
private theorem logging_action (w : StatefulOracle unifSpec ambient)
    (draw : QueryImpl chal ProbComp) (a : OracleComp (unifSpec + ambient) A)
    (st : w.State) (log : QueryLog ambient) :
    (simulateQ (logging w) a).run (st, log) =
      (fun z => (z.1.1, z.2, log ++ z.1.2.publicQueries.fst)) <$>
        (simulateQ (respond w draw)
          (simulateQ QueryImpl.proverWithCoins a).withQueryLog).run st := by
  induction a using OracleComp.inductionOn generalizing st log with
  | pure a => simp [QueryLog.publicQueries, QueryLog.snd, QueryLog.fst]
  | query_bind q k ih =>
    rw [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, simulateQ_bind,
      withQueryLog_bind]
    rcases q with q | q
    · have h : QueryImpl.proverWithCoins (ambient := ambient) (chal := chal) (.inl q) =
          liftM ((Full).query (.inl q)) := rfl
      rw [simulateQ_spec_query, h, withQueryLog_query]
      simp only [simulateQ_bind, simulateQ_spec_query, simulateQ_map, StateT.run_bind,
        StateT.run_map, _root_.map_bind, bind_assoc, LawfulMonad.pure_bind]
      have coin : (respond w draw (.inl q)).run st =
          (do let x ← liftM (unifSpec.query q); pure (x, st)) := rfl
      have logged : (logging w (.inl q)).run (st, log) =
          (do let x ← liftM (unifSpec.query q); pure (x, st, log)) := rfl
      rw [coin, logged]
      simp only [bind_assoc, LawfulMonad.pure_bind, ih, Functor.map_map]
      rfl
    · have h : QueryImpl.proverWithCoins (ambient := ambient) (chal := chal) (.inr q) =
          liftM ((Full).query (.inr (.inl q))) := rfl
      rw [simulateQ_spec_query, h, withQueryLog_query]
      simp only [simulateQ_bind, simulateQ_spec_query, simulateQ_map, StateT.run_bind,
        StateT.run_map, _root_.map_bind, bind_assoc, LawfulMonad.pure_bind]
      have logged : (logging w (.inr q)).run (st, log) =
          (do let x ← (w.impl q).run st; pure (x.1, x.2, log ++ [⟨q, x.1⟩])) := rfl
      rw [logged, bind_assoc]
      refine bind_congr fun a => ?_
      rw [LawfulMonad.pure_bind, ih, Functor.map_map]
      simp [QueryLog.publicQueries, QueryLog.snd, QueryLog.fst]

/-- The empty action log contains no world queries. -/
private theorem empty_projection :
    QueryLog.fst (spec₁ := ambient) (spec₂ := chal)
      (QueryLog.publicQueries (privateSpec := unifSpec) []) = [] := rfl

/-- If challenge draws have no world effects and match the private draws, scanning
the instrumented interaction recovers the private simulation and all its log prefixes. -/
private theorem runActions_eq (w : StatefulOracle unifSpec ambient)
    (draw : QueryImpl chal ProbComp) :
    (q : ProtocolSpec) → {F : Transcript q → Type} →
    (env : PartialTranscript plainRoles q → PartialTranscript plainRoles root) →
    (P : ProverStrategy (unifSpec + ambient) q F) →
    (child : QueryImpl (challengeSpec plainRoles q) (OracleComp Full)) →
    (coins : Draw q) →
    (∀ c st, (simulateQ (respond w draw) (child c).withWorldQueryLog).run st =
      (fun x => ((x, []), st)) <$> coins c) →
    (st : w.State) → (log : QueryLog ambient) →
    (f : (tr : Transcript q) → F tr → (ℕ → QueryLog ambient) → Memory w → ProbComp A) →
    (do
      let z ← (simulateQ (respond w draw) (runActions q env
        (P.simulate QueryImpl.proverWithCoins) child)).run st
      let info := scanCuts z.1.2 log
      f z.1.1.1 z.1.1.2.1 info.1 (z.2, info.2)) = simulatePlay w q coins (st, log) P f
  | .pure ⟨⟩, _, env, P, child, coins, h, st, log, f => by
    rw [simulatePlay, logging_action w draw, runActions_done,
      Generic.ProverStrategy.simulate_done]
    simp only [simulateQ_bind, StateT.run_bind, bind_assoc, simulateQ_pure, StateT.run_pure,
      LawfulMonad.pure_bind, bind_map_left, scanCuts,
      empty_projection, List.append_nil]
  | .liftBind (.message _) next, _, env, P, child, coins, h, st, log, f => by
    rw [simulatePlay, logging_action w draw, runActions_message,
      Generic.ProverStrategy.simulate_node]
    erw [withQueryLog_map, bind_map_left, simulateQ_bind, StateT.run_bind, bind_assoc,
      bind_map_left]
    refine bind_congr fun ⟨⟨⟨x, tail⟩, queries⟩, state⟩ => ?_
    erw [simulateQ_bind, StateT.run_bind, bind_assoc]
    simp only [simulateQ_pure, StateT.run_pure, LawfulMonad.pure_bind, scanCuts,
      empty_projection, List.append_nil]
    exact runActions_eq w draw (next x) (descend (.message _) next x env) tail
      ⟨fun c => child ⟨.inr ⟨x, c.val⟩, c.property⟩⟩
      ⟨fun c => coins ⟨.inr ⟨x, c.val⟩, c.property⟩⟩
      (fun c => h ⟨.inr ⟨x, c.val⟩, c.property⟩) state (log ++ queries.publicQueries.fst)
      (fun tr out cuts => f ⟨x, tr⟩ out (Nat.casesOn · (log ++ queries.publicQueries.fst) cuts))
  | .liftBind (.challenge X) next, _, env, P, child, coins, h, st, log, f => by
    rw [simulatePlay, logging_action w draw, runActions_challenge,
      Generic.ProverStrategy.simulate_node]
    erw [withQueryLog_map, bind_map_left, simulateQ_bind, StateT.run_bind, bind_assoc,
      bind_map_left]
    refine bind_congr fun ⟨⟨more, queries⟩, state⟩ => ?_
    erw [simulateQ_bind, StateT.run_bind, bind_assoc]
    have hd := h ⟨.inl ⟨⟩, rfl⟩ state
    rw [withWorldQueryLog_eq, simulateQ_map, StateT.run_map] at hd
    let cont := fun z : (X × QueryLog ambient) × w.State =>
      simulatePlay w (next ()) ⟨fun c => coins ⟨.inr ⟨(), c.val⟩, c.property⟩⟩
        (z.2, log ++ queries.publicQueries.fst ++ z.1.2) (more z.1.1) fun tr => f ⟨z.1.1, tr⟩
    have hb := congrArg (· >>= cont) hd
    erw [bind_map_left, bind_map_left] at hb
    refine Eq.trans ?_ (Eq.trans hb ?_)
    · refine bind_congr fun ⟨⟨x, answers⟩, st'⟩ => ?_
      erw [simulateQ_bind, StateT.run_bind, bind_assoc]
      simp only [simulateQ_pure, StateT.run_pure, LawfulMonad.pure_bind, scanCuts]
      exact runActions_eq w draw (next ()) (descend (.challenge X) next x env) (more x)
        ⟨fun c => child ⟨.inr ⟨(), c.val⟩, c.property⟩⟩
        ⟨fun c => coins ⟨.inr ⟨(), c.val⟩, c.property⟩⟩
        (fun c => h ⟨.inr ⟨(), c.val⟩, c.property⟩) st'
        (log ++ queries.publicQueries.fst ++ answers.publicQueries.fst) (fun tr => f ⟨x, tr⟩)
    · simp only [List.append_nil]

/-- With stateless challenges the product experiment needs only the world state. -/
private theorem experiment_respond (w : StatefulOracle unifSpec ambient)
    (draw : QueryImpl chal ProbComp) (program : OracleComp Full A) :
    (w.prod (.ofStateless draw)).experiment program =
      w.runGame (simulateQ (respond w draw) program) := by
  rw [experiment_drawChallenges, StatefulOracle.experiment]
  apply congrArg w.runGame
  apply QueryImpl.simulateQ_simulateQ_eq_of_apply
  rintro (q | q | q)
  · exact simulateQ_spec_query w.withImports.impl (.inl q)
  · exact simulateQ_spec_query w.withImports.impl (.inr q)
  · change simulateQ ((QueryImpl.id' unifSpec).liftTarget (StateT w.State ProbComp) +
      w.impl) (liftComp (draw q) (unifSpec + ambient)) = _
    rw [QueryImpl.simulateQ_add_liftComp_left, simulateQ_liftTarget, simulateQ_id']
    rfl

/-- Drawing a challenge leaves the world state unchanged and logs no world query. -/
private theorem respond_challenge (w : StatefulOracle unifSpec ambient)
    (draw : QueryImpl chal ProbComp) (c : κ) (st : w.State) :
    (simulateQ (respond w draw)
      (QueryImpl.challengeWithCoins c).withWorldQueryLog).run st =
      (fun x => ((x, []), st)) <$> draw c := by
  have h : QueryImpl.challengeWithCoins (ambient := ambient) (chal := chal) c =
      liftM ((Full).query (.inr (.inr c))) := rfl
  rw [withWorldQueryLog_eq, h, withQueryLog_query, simulateQ_map, simulateQ_bind,
    simulateQ_spec_query, StateT.run_map, StateT.run_bind]
  simp [respond, QueryLog.publicQueries, QueryLog.fst, QueryLog.snd, Functor.map_map]

/-- After discarding the verifier log and final state, the instrumented decision
has the same result as running the verifier directly in the world. -/
private theorem respond_decision (w : StatefulOracle unifSpec ambient)
    (draw : QueryImpl chal ProbComp) (program : OracleComp ambient X)
    (st : w.State) (f : X → ProbComp A) :
    ((simulateQ (respond w draw)
      (simulateQ QueryImpl.verifierWithCoins.withLogging program).run).run st >>= fun z =>
      f z.1.1) = ((simulateQ w.impl program).run' st >>= f) := by
  have h : simulateQ (respond w draw) (simulateQ QueryImpl.verifierWithCoins program) =
      simulateQ w.impl program := by
    apply QueryImpl.simulateQ_simulateQ_eq_of_apply
    intro q
    exact simulateQ_spec_query _ _
  rw [← h, ← QueryImpl.fst_map_run_withLogging QueryImpl.verifierWithCoins program,
    simulateQ_map, StateT.run'_eq, StateT.run_map,
    bind_map_left, bind_map_left]

end Actions

/-- Simulate the chooser and every prover action privately, then run the verifier's decision
from the resulting world state. The continuation sees every publication cut and the final log. -/
theorem traceRun_bind (f : (S × B.Data) → (tr : Transcript (protocol s)) → O tr →
    (ℕ → QueryLog ambient) → QueryLog ambient → Option T → ProbComp A) :
    (traceRun s world V adv >>= fun z =>
      f z.input z.obs.1 z.obs.2.1 z.cut (z.initial ++ z.segments.concat) z.obs.2.2) = (do
      let (input, state, mem) ← choose s world adv
      simulatePlay world (protocol s) (challengeQueryImpl plainRoles _) mem
        (adv.prover input state) fun tr out cuts last => do
          let verdict ← (simulateQ world.impl ((verifier s V).verify input tr).run).run' last.1
          f input tr out cuts last.2 verdict) := by
  let draw := challengeQueryImpl plainRoles (protocol s)
  rw [traceRun, StatefulOracle.fresh, experiment_respond, StatefulOracle.runGame,
    choose, bind_assoc, bind_assoc]
  refine bind_congr fun st => ?_
  rw [logging_action world draw, simulateQ_bind, StateT.run'_bind', bind_assoc,
    withWorldQueryLog_eq, simulateQ_map, StateT.run_map, bind_map_left, bind_map_left,
    bind_assoc]
  refine bind_congr fun ⟨⟨⟨input, state⟩, qs⟩, st'⟩ => ?_
  simp only [List.nil_append, LawfulMonad.pure_bind]
  rw [← runActions_eq world draw (root := protocol s) _ id _ QueryImpl.challengeWithCoins _
    (respond_challenge world draw)]
  have hp {D : Type} (x : D) (u : world.State) :
      (pure x : StateT world.State ProbComp D).run' u = pure x := by simp
  simp only [Verifier.runWithProverLogSegments, simulateQ_bind, StateT.run'_bind', bind_assoc,
    simulateQ_pure, hp, LawfulMonad.pure_bind]
  refine bind_congr fun ⟨⟨⟨tr, out, _⟩, entries⟩, last⟩ => ?_
  have hc := scanCuts_eq entries qs.publicQueries.fst []
  rw [List.append_nil] at hc
  rw [hc]
  exact respond_decision world draw ((verifier s V).verify input tr).run last
    (f input tr out (cutsAt qs.publicQueries.fst (splitAtSends entries []))
      (qs.publicQueries.fst ++ (splitAtSends entries []).concat))

end Play

section Project

variable {A D : Type}

/-- At a source leaf, the reduction plays the complete remaining argument and returns the
decoded output. -/
private theorem run_openingPhase (w : StatefulOracle unifSpec ambient) :
    (q : ProtocolSpec) → {F : Transcript q → Type} →
    (P : ProverStrategy (unifSpec + ambient) q F) → (draw : Draw q) → (mem : Memory w) →
    (g : (tr : Transcript q) → F tr → D) → (f : D → ProbComp A) →
    (Interaction.TwoParty.Lens.run q
      (Generic.ProverStrategy.simulateWithState (logging w) mem (Strategy.mapOutput g P))
      (sampler plainRoles q draw) >>= fun r => f r.2.1.1) =
      simulatePlay w q draw mem P (fun tr out _ _ => f (g tr out))
  | .pure ⟨⟩, _, P, draw, mem, g, f => by
    rw [simulatePlay, run_pure]
    simp only [Strategy.mapOutput, Generic.ProverStrategy.simulateWithState, sampler, samplerEnd,
      PureEnd.toStrategy, PureEnd.mapOutput, simulateQ_map, StateT.run_map, bind_assoc,
      bind_map_left, LawfulMonad.pure_bind]
  | .liftBind (.message X) next, _, P, draw, mem, g, f => by
    erw [run_sampler_sender (roles := plainRoles) (a := .message X) (next := next) rfl,
      cast_eq, Generic.ProverStrategy.simulateWithState_node, bind_map_left, simulatePlay]
    simp only [Strategy.mapOutput, PureEnd.mapOutput, simulateQ_map, StateT.run_map, bind_map_left]
    exact bind_congr fun ⟨⟨x, tail⟩, st⟩ => run_openingPhase w (next x) tail
      ⟨fun c => draw ⟨.inr ⟨x, c.val⟩, c.property⟩⟩ st (fun tr => g ⟨x, tr⟩) f
  | .liftBind (.challenge X) next, _, P, draw, mem, g, f => by
    erw [run_sampler_receiver (roles := plainRoles) (a := .challenge X) (next := next) rfl,
      cast_eq, Generic.ProverStrategy.simulateWithState_node, bind_map_left, simulatePlay]
    simp only [Strategy.mapOutput, PureEnd.mapOutput, simulateQ_map, StateT.run_map, bind_map_left]
    exact bind_congr fun ⟨more, st⟩ => bind_congr fun x => run_openingPhase w (next ()) (more x)
      ⟨fun c => draw ⟨.inr ⟨(), c.val⟩, c.property⟩⟩ st (fun tr => g ⟨x, tr⟩) f

/-- Forwarding a challenge preserves its uniform law. At a send the reduction uses exactly
the current memory, before the prover continues. -/
private theorem run_project (s : Schemes ambient p) (e : Extractors s)
    (k : Path p → ProtocolSpec)
    [source : ∀ c, SampleableType (challengeSpec oracleRoles p c)]
    [draw : ∀ c, SampleableType (challengeSpec plainRoles (commitPhase s k) c)]
    {F : Transcript (commitPhase s k) → Type}
    (P : ProverStrategy (unifSpec + ambient) (commitPhase s k) F)
    (mem : Memory world) (g : (tr : Transcript (commitPhase s k)) → F tr → D)
    (f : OracleTranscript p → D → ProbComp A) :
    (Interaction.TwoParty.Lens.run p
      (project world s e k (challengeQueryImpl plainRoles _) mem (Strategy.mapOutput g P))
      (sampler oracleRoles p (challengeQueryImpl oracleRoles _)) >>= fun z => f z.1 z.2.1) =ᵈ
    simulatePlay world (commitPhase s k) (challengeQueryImpl plainRoles _) mem P
      (fun tr out cuts _ =>
        let z := parse s k tr
        f (rebuild s e z.1 z.2.1 cuts) (g tr out)) := by
  induction p using FreeM.rec generalizing source mem with
  | pure u =>
    cases u
    erw [run_done (l := oracleRoles) (OutP := fun _ => D) (OutC := fun _ => Unit)
      _ (pure ()), project, bind_assoc, bind_assoc]
    simp only [LawfulMonad.pure_bind]
    erw [run_openingPhase]
    exact .refl _
  | liftBind a next ih =>
    cases a with
    | message X =>
      erw [run_sampler_sender (roles := oracleRoles) (a := .message X) (next := next) rfl,
        cast_eq, project, bind_assoc, simulatePlay]
      erw [Strategy.mapOutput, PureEnd.mapOutput, simulateQ_map, StateT.run_map, bind_map_left]
      refine EvalDistEq.bind (.refl _) fun ⟨⟨x, tail⟩, st⟩ => ?_
      erw [LawfulMonad.pure_bind]
      exact ih x (s x) (fun i => e ⟨x, i⟩) (fun r => k ⟨x, r⟩)
        (source := fun c => source ⟨.inr ⟨x, c.val⟩, c.property⟩)
        (draw := fun c => draw ⟨.inr ⟨x, c.val⟩, c.property⟩)
        tail st (fun tr => g ⟨x, tr⟩) (fun tr => f ⟨x, tr⟩)
    | challenge X =>
      erw [run_sampler_receiver (roles := oracleRoles) (a := .challenge X) (next := next) rfl,
        cast_eq, project, bind_assoc, simulatePlay]
      erw [Strategy.mapOutput, PureEnd.mapOutput, simulateQ_map, StateT.run_map, bind_map_left]
      refine EvalDistEq.bind (.refl _) fun ⟨more, st⟩ => ?_
      erw [LawfulMonad.pure_bind]
      refine EvalDistEq.bind (SampleableType.uniformSample_eq_dist (A := X) (source ⟨.inl ⟨⟩, rfl⟩)
        (draw ⟨.inl ⟨⟩, rfl⟩)) fun x => ?_
      exact ih () s e (fun r => k ⟨(), r⟩)
        (source := fun c => source ⟨.inr ⟨(), c.val⟩, c.property⟩)
        (draw := fun c => draw ⟨.inr ⟨(), c.val⟩, c.property⟩)
        (more x) st (fun tr => g ⟨x, tr⟩) (fun tr => f ⟨x, tr⟩)
    | oracle X I =>
      erw [run_sampler_sender (roles := oracleRoles) (a := .oracle X I) (next := next) rfl,
        cast_eq, project, bind_assoc, simulatePlay]
      erw [Strategy.mapOutput, PureEnd.mapOutput, simulateQ_map, StateT.run_map, bind_map_left]
      refine EvalDistEq.bind (.refl _) fun ⟨⟨cm, tail⟩, st⟩ => ?_
      erw [LawfulMonad.pure_bind]
      exact ih () s.2 (fun i => e (.inr i)) (fun r => k ⟨(), r⟩)
        (source := fun c => source ⟨.inr ⟨(), c.val⟩, c.property⟩)
        (draw := fun c => draw ⟨.inr ⟨cm, c.val⟩, c.property⟩)
        tail st (fun tr => g ⟨cm, tr⟩)
        (fun tr => f ⟨(e (.inl ())).extract s.1.pp cm st.2, tr⟩)

/-- Pointwise equality in law of the continuations implies equality in law
after the private simulation. -/
private theorem simulatePlay_congr (w : StatefulOracle unifSpec ambient) :
    (q : ProtocolSpec) → {F : Transcript q → Type} → (draw : Draw q) → (mem : Memory w) →
    (P : ProverStrategy (unifSpec + ambient) q F) →
    (f g : (tr : Transcript q) → F tr → (ℕ → QueryLog ambient) → Memory w → ProbComp A) →
    (∀ tr out cuts last, f tr out cuts last =ᵈ g tr out cuts last) →
    simulatePlay w q draw mem P f =ᵈ simulatePlay w q draw mem P g
  | .pure _, _, draw, mem, P, f, g, h => by
    rw [simulatePlay, simulatePlay]
    exact EvalDistEq.bind_right _ fun _ => h _ _ _ _
  | .liftBind (.message _) next, _, draw, mem, P, f, g, h => by
    rw [simulatePlay, simulatePlay]
    refine EvalDistEq.bind_right _ fun ⟨⟨x, tail⟩, st⟩ => ?_
    exact simulatePlay_congr w (next x) _ st tail _ _ fun _ _ _ _ => h _ _ _ _
  | .liftBind (.challenge _) next, _, draw, mem, P, f, g, h => by
    rw [simulatePlay, simulatePlay]
    refine EvalDistEq.bind_right _ fun ⟨more, st⟩ => EvalDistEq.bind_right _ fun x => ?_
    exact simulatePlay_congr w (next ()) _ st (more x) _ _ fun _ _ _ _ => h _ _ _ _

/-- The coupling also preserves any randomized continuation of the two observations. -/
theorem coupling_bind [∀ c, SampleableType (challengeSpec oracleRoles p c)]
    (test : (S × B.Data) → OracleTranscript p → Record (S × B.Data) (protocol s) O →
      ProbComp A) :
    (traceRun s world V adv >>= fun z =>
      test z.input (extractTranscript s d.extractors z.obs.1 z.cut)
        (z.input, ⟨z.obs.1, z.obs.2.1⟩)) =ᵈ
    ((StatefulOracle.fresh _).experiment
      (OracleVerifier.withRandomInput (choose s world adv)
        (reductionProver s world d.extractors adv)
        (fun x => V.run x.1 x.2)) >>= fun z => test z.1 z.2.1 z.2.2.1) := by
  rw [traceRun_bind s world V adv (fun input tr out cuts _ _ =>
    test input (extractTranscript s d.extractors tr cuts) (input, ⟨tr, out⟩))]
  erw [OracleVerifier.runWithRandomInput_eq V (challengeQueryImpl oracleRoles p)]
  conv_rhs => rw [bind_assoc]
  refine EvalDistEq.bind_right _ fun ⟨input, state, mem⟩ => ?_
  erw [bind_map_left, OracleVerifier.experiment_run_ofStateless, bind_assoc]
  simp only [LawfulMonad.pure_bind]
  refine EvalDistEq.trans ?_ (run_project world s d.extractors (openingPhase s)
    (draw := inferInstanceAs (∀ c, SampleableType (challengeSpec plainRoles (protocol s) c)))
    (adv.prover input state) mem (fun tr out => (input, ⟨tr, out⟩)) (test input)).symm
  refine simulatePlay_congr world (protocol s) _ mem _ _ _ fun tr out cuts last => ?_
  exact OracleComp.EvalDistEq.bind_const _ _

end Project

/-- The online reconstruction and the IOP simulation have the same joint law, including
the chosen input and all data needed by an arbitrary output decoder. -/
theorem coupling [∀ c, SampleableType (challengeSpec oracleRoles p c)]
    (event : (S × B.Data) → OracleTranscript p → Record (S × B.Data) (protocol s) O → Prop) :
    Pr{let z ← traceRun s world V adv}[
      event z.input (extractTranscript s d.extractors z.obs.1 z.cut)
        (z.input, ⟨z.obs.1, z.obs.2.1⟩)] =
    Pr{let (input, obs) ← ((StatefulOracle.fresh _).experiment
      (OracleVerifier.withRandomInput (choose s world adv)
        (reductionProver s world d.extractors adv)
        (fun x => V.run x.1 x.2)))}[event input obs.1 obs.2.1] := by
  have h := coupling_bind s d world V adv (fun input tr out => pure (event input tr out))
  have he := h.prEvent_eq (fun b => b)
  simpa only [← map_eq_pure_bind, prEvent_map] using he

end Interactive.BCS
