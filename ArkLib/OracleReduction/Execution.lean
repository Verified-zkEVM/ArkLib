/-
Copyright (c) 2024-2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao, Alexander Hicks, Devon Tuma, Pietro Monticone, Tobias Rothmann
-/
module

public import ArkLib.OracleReduction.Basic
public import ArkLib.Security.PrivateCoins
public import VCVio.OracleComp.SimSemantics.StateT.Basic
public import ArkLib.Data.Fin.Basic
public import ArkLib.ToMathlib.Control.MonadLift
public import VCVio.OracleComp.EvalDist
public import VCVio.EvalDist.List
public import ToMathlib.Data.Vector
-- Owns `OracleComp.support_ofFn_mapM_index`, used in `Verifier.run_all_eq_bind` below.
public import VCVio.OracleComp.Constructions.Replicate
public import VCVio.OracleComp.QueryTracking.LoggingOracle.Core
public import VCVio.OracleComp.SimSemantics.OptionT.Basic

/-!
  # Execution Semantics of Interactive Oracle Reductions

  The prover runs against the world and challenge oracles, then the verifier decides from the
  transcript. When the prover has private coins, the slots are coins, world and challenges.
  A verifier with an embedded world interface reaches the same world queries in the enlarged
  game. A fixed tape supplies the prover's private answers and preserves its world requests.
-/

@[expose] public section

open OracleComp OracleSpec SubSpec ProtocolSpec

universe u v

section Execution

variable {ι : Type} {oSpec : OracleSpec ι}
  {StmtIn : Type} {ιₛᵢ : Type} {OStmtIn : ιₛᵢ → Type} [Oₛᵢ : ∀ i, OracleInterface (OStmtIn i)]
 {WitIn : Type}
  {StmtOut : Type} {ιₛₒ : Type} {OStmtOut : ιₛₒ → Type}
  [Oₛₒ : ∀ i, OracleInterface (OStmtOut i)] {WitOut : Type}
  {n : ℕ} {pSpec : ProtocolSpec n}

namespace Prover

/--
Prover's function for processing the next round, given the current result of the previous round, and
a function for getting the challenge.
-/
@[inline, specialize]
def processRound (j : Fin n)
    (prover : Prover oSpec StmtIn WitIn StmtOut WitOut pSpec)
    (currentResult : OracleComp (oSpec + [pSpec.Challenge]ₒ)
      (pSpec.Transcript j.castSucc × prover.PrvState j.castSucc)) :
      OracleComp (oSpec + [pSpec.Challenge]ₒ)
        (pSpec.Transcript j.succ × prover.PrvState j.succ) := do
  let ⟨transcript, state⟩ ← currentResult
  match hDir : pSpec.dir j with
  | .V_to_P => do
    let challenge ← pSpec.getChallenge ⟨j, hDir⟩
    letI newState := (← prover.receiveChallenge ⟨j, hDir⟩ state) challenge
    return ⟨transcript.concat challenge, newState⟩
  | .P_to_V => do
    let ⟨msg, newState⟩ ← prover.sendMessage ⟨j, hDir⟩ state
    return ⟨transcript.concat msg, newState⟩

/-- Processing a round factors through its current transcript and private state. -/
theorem processRound_bind (prover : Prover oSpec StmtIn WitIn StmtOut WitOut pSpec)
    (j : Fin n)
    (current : OracleComp (oSpec + [pSpec.Challenge]ₒ)
      (pSpec.Transcript j.castSucc × prover.PrvState j.castSucc)) :
    prover.processRound j current =
      current >>= fun x ↦ prover.processRound j (pure x) := by
  simp only [processRound, pure_bind]

/-- Run the prover in an interactive reduction up to round index `i`, via first inputting the
  statement and witness, and then processing each round up to round `i`. Returns the transcript up
  to round `i`, and the prover's state after round `i`.
-/
@[inline, specialize]
def runToRound (i : Fin (n + 1))
    (stmt : StmtIn) (wit : WitIn) (prover : Prover oSpec StmtIn WitIn StmtOut WitOut pSpec) :
      OracleComp (oSpec + [pSpec.Challenge]ₒ) (pSpec.Transcript i × prover.PrvState i) :=
  Fin.induction
    (pure ⟨default, prover.input (stmt, wit)⟩)
    (prover.processRound)
    i

/-- Run the prover in an interactive reduction up to round `i`, logging all the queries made by the
  prover. Returns the transcript up to that round, the prover's state after that round, and the
  log of the prover's oracle queries. This basically just wraps `runToRound` with a logging
  oracle.
-/
@[inline, specialize]
def runWithLogToRound (i : Fin (n + 1))
    (stmt : StmtIn) (wit : WitIn) (prover : Prover oSpec StmtIn WitIn StmtOut WitOut pSpec) :
      OracleComp (oSpec + [pSpec.Challenge]ₒ)
        ((pSpec.Transcript i × prover.PrvState i) × QueryLog (oSpec + [pSpec.Challenge]ₒ)) :=
  WriterT.run (simulateQ loggingOracle (prover.runToRound i stmt wit))

/-- Run the prover in an interactive reduction. Returns the output statement and witness, and the
  transcript. See `runWithLog` for a version that additionally returns the log of the
  prover's oracle queries.
-/
@[inline, specialize]
def run (stmt : StmtIn) (wit : WitIn)
    (prover : Prover oSpec StmtIn WitIn StmtOut WitOut pSpec) :
      OracleComp (oSpec + [pSpec.Challenge]ₒ) (FullTranscript pSpec × StmtOut × WitOut) := do
  let ⟨transcript, state⟩ ← prover.runToRound (Fin.last n) stmt wit
  return ⟨transcript, ← prover.output state⟩

/-- Run the prover in an interactive reduction, logging all the queries made by the prover. Returns
  the transcript, the output statement and witness, and the log of the prover's oracle queries.

Note: this is just a wrapper around `run` that logs the queries made by the prover.
-/
@[inline, specialize]
def runWithLog (stmt : StmtIn) (wit : WitIn)
    (prover : Prover oSpec StmtIn WitIn StmtOut WitOut pSpec) :
      OracleComp (oSpec + [pSpec.Challenge]ₒ)
        ((FullTranscript pSpec × StmtOut × WitOut) × QueryLog (oSpec + [pSpec.Challenge]ₒ)) :=
  (simulateQ loggingOracle (prover.run stmt wit)).run

@[simp]
lemma runWithLog_discard_log_eq_run (stmt : StmtIn) (wit : WitIn)
    (prover : Prover oSpec StmtIn WitIn StmtOut WitOut pSpec) :
      Prod.fst <$> prover.runWithLog stmt wit = prover.run stmt wit := by
  simp [runWithLog]

end Prover

/-- Run the (non-oracle) verifier in an interactive reduction. It takes in the input statement and
  the transcript, and return the output statement.
-/
@[inline, specialize, reducible]
def Verifier.run (stmt : StmtIn) (transcript : FullTranscript pSpec)
    (verifier : Verifier oSpec StmtIn StmtOut pSpec) : OptionT (OracleComp oSpec) StmtOut :=
  verifier.verify stmt transcript

/-- Run the oracle verifier in the interactive protocol. Returns the verifier's output, including
    both the output statement and oracle statements, and the log of queries made by the verifier.
-/
@[inline, specialize]
def OracleVerifier.run [Oₘ : ∀ i, OracleInterface (pSpec.Message i)]
    (stmt : StmtIn) (oStmtIn : ∀ i, OStmtIn i) (transcript : FullTranscript pSpec)
    (verifier : OracleVerifier oSpec StmtIn OStmtIn StmtOut OStmtOut pSpec) :
      OptionT (OracleComp oSpec) (StmtOut × (∀ i, OStmtOut i)) :=
  verifier.toVerifier.run ⟨stmt, oStmtIn⟩ transcript

/-- Running an oracle verifier then is equal to running its non-oracle counterpart -/
@[simp]
theorem OracleVerifier.run_eq_run_verifier [Oₘ : ∀ i, OracleInterface (pSpec.Message i)]
    {stmt : StmtIn} {oStmt : ∀ i, OStmtIn i} {transcript : FullTranscript pSpec}
    {verifier : OracleVerifier oSpec StmtIn OStmtIn StmtOut OStmtOut pSpec} :
      verifier.run stmt oStmt transcript =
        verifier.toVerifier.run ⟨stmt, oStmt⟩ transcript := rfl

/-- An execution of an interactive reduction on a given initial statement and witness. Consists of
  first running the prover, and then the verifier. Returns the full transcript, the output statement
  and witness from the prover, and the output statement from the verifier.

  See `Reduction.runWithLog` for a version that additionally returns the logs of the prover's and
  the verifier's oracle queries.
-/
@[inline, specialize]
def Reduction.run (stmt : StmtIn) (wit : WitIn)
    (reduction : Reduction oSpec StmtIn WitIn StmtOut WitOut pSpec) :
      OptionT (OracleComp (oSpec + [pSpec.Challenge]ₒ))
        ((FullTranscript pSpec × StmtOut × WitOut) × StmtOut) := do
  -- `ctxOut` contains both the output statement and witness after running the prover
  let proverResult ← reduction.prover.run stmt wit
  let stmtOut ← liftM (reduction.verifier.run stmt proverResult.1).run
  return ⟨proverResult, ← stmtOut.getM⟩

/-- Expose the prover/verifier boundary in the optional reduction execution. -/
theorem Reduction.run_run_eq_bind
    (reduction : Reduction oSpec StmtIn WitIn StmtOut WitOut pSpec)
    (stmt : StmtIn) (wit : WitIn) :
    (reduction.run stmt wit).run = (do
      let pr ← reduction.prover.run stmt wit
      let out ← liftComp (reduction.verifier.run stmt pr.1).run
        (oSpec + [pSpec.Challenge]ₒ)
      pure (out.map (fun v ↦ (pr, v)))) := by
  simp only [Reduction.run, OptionT.run_bind, ← monadLift_liftM_OptionT,
    OptionT.run_monadLift, Option.elimM,
    bind_map_left, Option.elim_some, liftComp_eq_liftM]
  congr 1
  funext pr
  congr 1
  funext out
  cases out <;> rfl

/-- Run a reduction and return only the verifier's output statement, discarding the full transcript
  and prover witness. Useful when only the final verdict matters (e.g. for `Proof`s). -/
def Reduction.verdict (stmt : StmtIn) (wit : WitIn)
    (reduction : Reduction oSpec StmtIn WitIn StmtOut WitOut pSpec) :
      OptionT (OracleComp (oSpec + [pSpec.Challenge]ₒ)) StmtOut := do
  let ⟨_, stmtOut⟩ ← reduction.run stmt wit
  return stmtOut

/-- Running `Reduction.verdict` is running the reduction and projecting the verdict. -/
lemma Reduction.verdict_run_eq_map_run
    (reduction : Reduction oSpec StmtIn WitIn StmtOut WitOut pSpec)
    (stmt : StmtIn) (wit : WitIn) :
    (reduction.verdict stmt wit).run =
      Option.map (fun result : (FullTranscript pSpec × StmtOut × WitOut) × StmtOut =>
        result.2) <$> (reduction.run stmt wit).run := by
  simp [Reduction.verdict, OptionT.run_map]

/-- Run a reduction on `L` instances (given by indexed statements and witnesses), and sequence the
  full successful run results. Returns `none` if any instance fails, otherwise returns a function
  from indices to the full run data. -/
def Reduction.allRuns {L : ℕ}
    (stmts : Fin L → StmtIn) (wits : Fin L → WitIn)
    (reduction : Reduction oSpec StmtIn WitIn StmtOut WitOut pSpec) :
      OracleComp (oSpec + [pSpec.Challenge]ₒ)
        (Option (Fin L → ((FullTranscript pSpec × StmtOut × WitOut) × StmtOut))) := do
  let results ← (Vector.ofFn id).mapM fun i => (reduction.run (stmts i) (wits i)).run
  return (results.mapM id).map fun v => fun i => v[i]

/-- Run a reduction on `L` instances and project each successful full run result through `extract`.
  Returns `none` if any instance fails, otherwise returns the indexed extracted outputs. -/
def Reduction.allOutputs {L : ℕ} {α : Type}
    (extract : ((FullTranscript pSpec × StmtOut × WitOut) × StmtOut) → α)
    (stmts : Fin L → StmtIn) (wits : Fin L → WitIn)
    (reduction : Reduction oSpec StmtIn WitIn StmtOut WitOut pSpec) :
      OracleComp (oSpec + [pSpec.Challenge]ₒ) (Option (Fin L → α)) := do
  let results ← reduction.allRuns stmts wits
  return results.map fun resultOf => fun i => extract (resultOf i)

/-- Run a reduction on `L` instances (given by indexed statements and witnesses), and sequence the
  results. Returns `none` if any instance fails, otherwise returns a function from indices to
  the verifier's output statements. -/
def Reduction.allVerdicts {L : ℕ}
    (stmts : Fin L → StmtIn) (wits : Fin L → WitIn)
    (reduction : Reduction oSpec StmtIn WitIn StmtOut WitOut pSpec) :
      OracleComp (oSpec + [pSpec.Challenge]ₒ) (Option (Fin L → StmtOut)) := do
  let results ← (Vector.ofFn id).mapM fun i => (reduction.verdict (stmts i) (wits i)).run
  return (results.mapM id).map fun v => fun i => v[i]

/-- `allVerdicts` has the same distribution as `allOutputs` with a projection retaining the
  verifier output as the first component; it differs only by a pure post-map. -/
lemma Reduction.allVerdicts_eq_map_allOutputs_fst {L : ℕ} {β : Type}
    (extract : ((FullTranscript pSpec × StmtOut × WitOut) × StmtOut) → β)
    (stmts : Fin L → StmtIn) (wits : Fin L → WitIn)
    (reduction : Reduction oSpec StmtIn WitIn StmtOut WitOut pSpec) :
    reduction.allVerdicts stmts wits =
      (Option.map (fun resultOf => fun i => (resultOf i).1)) <$>
        reduction.allOutputs (fun result => (result.2, extract result)) stmts wits := by
  unfold Reduction.allVerdicts Reduction.allOutputs Reduction.allRuns
  simp only [map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_apply]
  rw [Vector.mapM_bind_map_eq
    (v := Vector.ofFn (id : Fin L → Fin L))
    (f₁ := fun i => (reduction.verdict (stmts i) (wits i)).run)
    (f₂ := fun i => (reduction.run (stmts i) (wits i)).run)
    (g := Option.map (fun result : (FullTranscript pSpec × StmtOut × WitOut) × StmtOut =>
      result.2))
    (post₁ := fun results =>
      pure ((results.mapM id).map fun v => fun i => v[i]))
    (post₂ := fun results =>
      pure (Option.map (fun resultOf => fun i => (resultOf i).1)
        (Option.map (fun resultOf => fun i => ((resultOf i).2, extract (resultOf i)))
          (Option.map (fun v => fun i => v[i]) (results.mapM id)))))]
  · intro i
    exact Reduction.verdict_run_eq_map_run reduction (stmts i) (wits i)
  · intro results
    congr 1
    rw [Vector.mapM_id_option_map_comm]
    cases h : results.mapM id with
    | none => simp
    | some v =>
        simp only [Option.map_some, Option.some.injEq]
        funext i
        simp

lemma Reduction.support_allOutputs_index
    {StmtIn WitIn StmtOut WitOut α : Type} {n : ℕ} {pSpec : ProtocolSpec n} {L : ℕ}
    (extract : ((FullTranscript pSpec × StmtOut × WitOut) × StmtOut) → α)
    (stmts : Fin L → StmtIn) (wits : Fin L → WitIn)
    (reduction : Reduction oSpec StmtIn WitIn StmtOut WitOut pSpec)
    {y : Option (Fin L → α)}
    (hy : y ∈ support (reduction.allOutputs extract stmts wits))
    {resultOf : Fin L → α} (hy_eq : y = some resultOf) (i : Fin L) :
      ∃ result, some result ∈ support (reduction.run (stmts i) (wits i)).run ∧
        extract result = resultOf i := by
  unfold Reduction.allOutputs at hy
  rw [mem_support_bind_iff] at hy
  obtain ⟨runsOpt, hrunsOpt, hy_mem⟩ := hy
  rw [mem_support_pure_iff] at hy_mem
  rw [hy_eq] at hy_mem
  cases hruns : runsOpt with
  | none => simp [hruns] at hy_mem
  | some runOf =>
      simp only [hruns, Option.map_some, Option.some.injEq] at hy_mem
      unfold Reduction.allRuns at hrunsOpt
      rw [mem_support_bind_iff] at hrunsOpt
      obtain ⟨results, hresults, hrunsOpt⟩ := hrunsOpt
      rw [mem_support_pure_iff] at hrunsOpt
      cases hseq : results.mapM id with
      | none => simp [hseq, hruns] at hrunsOpt
      | some results' =>
          simp only [hseq, Option.map_some] at hrunsOpt
          rw [hruns] at hrunsOpt
          simp only [Option.some.injEq] at hrunsOpt
          have hidx : results[i] = some results'[i] :=
            Vector.mapM_id_some_index hseq i
          refine ⟨results'[i], ?_, ?_⟩
          · simpa [hidx] using
              OracleComp.support_ofFn_mapM_index
                (fun i => (reduction.run (stmts i) (wits i)).run) hresults i
          · have hrunOf_i := congrFun hrunsOpt i
            have hresult_i := congrFun hy_mem i
            rw [hresult_i, hrunOf_i]

/-- If a reduction's verifier is a pure function `f` of the input statement and full transcript,
    then the verifier output of any complete result in the support of `Reduction.run` equals
    `f stmt td` applied to the input statement and the produced transcript. -/
lemma Reduction.support_run_pure_verifier
    {StmtIn WitIn StmtOut WitOut : Type}
    {n : ℕ} {pSpec : ProtocolSpec n}
    (reduction : Reduction oSpec StmtIn WitIn StmtOut WitOut pSpec)
    (f : StmtIn → FullTranscript pSpec → StmtOut)
    (hf : ∀ stmt td,
      reduction.verifier.verify stmt td =
        (pure (f stmt td) : OptionT (OracleComp oSpec) StmtOut))
    (stmt : StmtIn) (wit : WitIn)
    {y : Option ((FullTranscript pSpec × StmtOut × WitOut) × StmtOut)}
    (hy : y ∈ support (reduction.run stmt wit).run)
    {td : FullTranscript pSpec} {prv : StmtOut × WitOut} {vOut : StmtOut}
    (heq : y = some ((td, prv), vOut)) : vOut = f stmt td := by
  rw [heq] at hy
  unfold Reduction.run at hy
  simp only [OptionT.run_bind, Option.elimM] at hy
  rw [mem_support_bind_iff] at hy
  obtain ⟨proverResultOpt, _hprover, hy⟩ := hy
  cases proverResultOpt with
  | none =>
      exfalso
      simp at hy
  | some proverResult =>
      simp only [Option.elim_some] at hy
      rw [mem_support_bind_iff] at hy
      obtain ⟨stmtOutOpt, hstmtOutOpt, hy⟩ := hy
      simp only [ChallengeIdx, Challenge, Verifier.run, hf, OptionT.run_pure, liftM_pure,
        support_pure, Set.mem_singleton_iff] at hstmtOutOpt
      subst stmtOutOpt
      simp only [Option.elim_some, Option.getM_some, OptionT.run_pure, pure_bind,
        support_pure, Set.mem_singleton_iff] at hy
      injection hy with hpair
      have htd : td = proverResult.1 := congrArg Prod.fst (congrArg Prod.fst hpair)
      have hvOut : vOut = f stmt proverResult.1 := congrArg Prod.snd hpair
      rw [htd]
      exact hvOut

/-- An execution of an interactive reduction on a given initial statement and witness. Consists of
  first running the prover, and then the verifier. Returns the full transcript, the output statement
  and witness from the prover, and the output statement from the verifier, along with the logs of
  the prover's and the verifier's oracle queries.
-/
@[inline, specialize]
def Reduction.runWithLog (stmt : StmtIn) (wit : WitIn)
    (reduction : Reduction oSpec StmtIn WitIn StmtOut WitOut pSpec) :
      OptionT (OracleComp (oSpec + [pSpec.Challenge]ₒ))
        (((FullTranscript pSpec × StmtOut × WitOut) × StmtOut) ×
          QueryLog (oSpec + [pSpec.Challenge]ₒ) × QueryLog oSpec) := do
  -- `ctxOut` contains both the output statement and witness after running the prover
  let ⟨proverResult, proveQueryLog⟩ ← reduction.prover.runWithLog stmt wit
  let ⟨stmtOut, verifyQueryLog⟩ ←
    liftM (simulateQ loggingOracle (reduction.verifier.run stmt proverResult.1)).run
  return ⟨⟨proverResult, ← stmtOut.getM⟩, proveQueryLog, verifyQueryLog⟩

/-- Logging the queries made by both parties do not change the output of the reduction.

Both logs are discarded the same way: `monadLift_bind_fst` pulls the `Prod.fst` projection inside
the lift, which exposes the party's logged run to the lemma that strips its log —
`Prover.runWithLog_discard_log_eq_run` for the prover and VCVio's
`loggingOracle.fst_map_run_simulateQ` for the verifier. The `▸`/`exact` spelling is forced rather
than stylistic: after `simp only` the goal is not type-correct at `instances` transparency (ArkLib's
`Verifier.run` is an `OptionT`, which `kabstract` sees as `OracleComp _ (Option _)`), so `rw`
cannot operate on it. -/
@[simp]
theorem Reduction.runWithLog_discard_logs_eq_run
    {stmt : StmtIn} {wit : WitIn}
    {reduction : Reduction oSpec StmtIn WitIn StmtOut WitOut pSpec} :
      Prod.fst <$>
        reduction.runWithLog stmt wit = reduction.run stmt wit := by
  simp only [Reduction.runWithLog, Reduction.run, map_bind, map_pure]
  have hProver := monadLift_bind_fst (m := OracleComp (oSpec + [pSpec.Challenge]ₒ))
    (n := OptionT (OracleComp (oSpec + [pSpec.Challenge]ₒ)))
    (Prover.runWithLog stmt wit reduction.prover)
    (fun proverResult =>
      liftM (simulateQ loggingOracle (Verifier.run stmt proverResult.1 reduction.verifier)).run
        >>= fun a_1 => (fun a_2 => (proverResult, a_2)) <$> a_1.1.getM)
  exact hProver ▸ by
    rw [Prover.runWithLog_discard_log_eq_run]
    congr 1; ext proverResult
    have hVerif := monadLift_bind_fst (m := OracleComp oSpec)
      (n := OptionT (OracleComp (oSpec + [pSpec.Challenge]ₒ)))
      (simulateQ loggingOracle (Verifier.run stmt proverResult.1 reduction.verifier)).run
      (fun stmtOut => (fun a_2 => (proverResult, a_2)) <$> stmtOut.getM)
    exact hVerif ▸ by rw [loggingOracle.fst_map_run_simulateQ]; rfl

/-- Run an interactive oracle reduction. Returns the full transcript, the output statement and
  witness, the log of all prover's oracle queries, and the log of all verifier's oracle queries to
  the prover's messages and to the shared oracle.
-/
@[inline, specialize]
def OracleReduction.run [∀ i, OracleInterface (pSpec.Message i)]
    (stmt : StmtIn) (oStmt : ∀ i, OStmtIn i) (wit : WitIn)
    (reduction : OracleReduction oSpec StmtIn OStmtIn WitIn StmtOut OStmtOut WitOut pSpec) :
      OptionT (OracleComp (oSpec + [pSpec.Challenge]ₒ))
        ((FullTranscript pSpec × (StmtOut × ∀ i, OStmtOut i) × WitOut) ×
          (StmtOut × ∀ i, OStmtOut i)) := do
  let proverResult ← reduction.prover.run ⟨stmt, oStmt⟩ wit
  let stmtOut ← liftM (reduction.verifier.run stmt oStmt proverResult.1).run
  return ⟨proverResult, ← stmtOut.getM⟩

/-- Run an interactive oracle reduction. Returns the full transcript, the output statement and
  witness, the log of all prover's oracle queries, and the log of all verifier's oracle queries to
  the prover's messages and to the shared oracle.
-/
@[inline, specialize]
def OracleReduction.runWithLog [∀ i, OracleInterface (pSpec.Message i)]
    (stmt : StmtIn) (oStmt : ∀ i, OStmtIn i) (wit : WitIn)
    (reduction : OracleReduction oSpec StmtIn OStmtIn WitIn StmtOut OStmtOut WitOut pSpec) :
      OptionT (OracleComp (oSpec + [pSpec.Challenge]ₒ))
        ((FullTranscript pSpec × (StmtOut × ∀ i, OStmtOut i) × WitOut) ×
          (StmtOut × ∀ i, OStmtOut i) ×
            QueryLog (oSpec + [pSpec.Challenge]ₒ) × QueryLog oSpec) := do
  let ⟨proverResult, proveQueryLog⟩ ←
    (simulateQ loggingOracle (reduction.prover.run ⟨stmt, oStmt⟩ wit)).run
  let ⟨stmtOut, verifyQueryLog⟩ ←
    liftM (simulateQ loggingOracle (reduction.verifier.run stmt oStmt proverResult.1)).run
  return ⟨proverResult, ← stmtOut.getM, proveQueryLog, verifyQueryLog⟩

/-- Running an oracle reduction is equal to running its non-oracle counterpart -/
@[simp]
theorem OracleReduction.run_eq_run_reduction [∀ i, OracleInterface (pSpec.Message i)]
    {stmt : StmtIn} {oStmt : ∀ i, OStmtIn i} {wit : WitIn}
    {oracleReduction : OracleReduction oSpec StmtIn OStmtIn WitIn StmtOut OStmtOut WitOut pSpec} :
      oracleReduction.run stmt oStmt wit =
        oracleReduction.toReduction.run ⟨stmt, oStmt⟩ wit := by
  simp only [OracleReduction.run, Reduction.run, OracleVerifier.run_eq_run_verifier,
    OracleReduction.toReduction]

@[simp]
theorem Prover.runToRound_zero_of_prover_first
    (stmt : StmtIn) (wit : WitIn) (prover : Prover oSpec StmtIn WitIn StmtOut WitOut pSpec) :
      prover.runToRound 0 stmt wit = (pure (default, prover.input (stmt, wit))) := by
  simp [Prover.runToRound]

/-- One-step unfolding of `runToRound`: running to round `i.succ` is running to round
`i.castSucc` and then processing round `i`. The workhorse for collapsing concrete
protocol executions round by round (e.g. in component completeness proofs). -/
theorem Prover.runToRound_succ (i : Fin n)
    (stmt : StmtIn) (wit : WitIn) (prover : Prover oSpec StmtIn WitIn StmtOut WitOut pSpec) :
      prover.runToRound i.succ stmt wit =
        prover.processRound i (prover.runToRound i.castSucc stmt wit) :=
  Fin.induction_succ _ _ _

/-- **Per-direction unfold of `processRound` (verifier-to-prover round).** When round `j` is a
challenge round (`pSpec.dir j = .V_to_P`), processing it reads the previous result, draws the
challenge, feeds it to `receiveChallenge`, and appends it to the transcript. This resolves the
internal dependent `match hDir : pSpec.dir j` *once, at the framework level*, so concrete-protocol
proofs no longer re-derive the direction split (and its `⟨j, hDir⟩` index proofs) by hand. Pairs
with `processRound_of_dir_eq_P_to_V`, and with the `runToRound` unfolding lemmas above, to give a
clean, monad-law-friendly challenge-first normal form for any `Prover.run`. -/
theorem Prover.processRound_of_dir_eq_V_to_P (j : Fin n) (hDir : pSpec.dir j = .V_to_P)
    (prover : Prover oSpec StmtIn WitIn StmtOut WitOut pSpec)
    (currentResult : OracleComp (oSpec + [pSpec.Challenge]ₒ)
      (pSpec.Transcript j.castSucc × prover.PrvState j.castSucc)) :
    prover.processRound j currentResult = (do
      let ⟨transcript, state⟩ ← currentResult
      let challenge ← pSpec.getChallenge ⟨j, hDir⟩
      let newState := (← prover.receiveChallenge ⟨j, hDir⟩ state) challenge
      return ⟨transcript.concat challenge, newState⟩) := by
  simp only [Prover.processRound]
  split <;> rename_i h
  · rfl
  · exact absurd (hDir.symm.trans h) (by decide)

/-- **Per-direction unfold of `processRound` (prover-to-verifier round).** When round `j` is a
message round (`pSpec.dir j = .P_to_V`), processing it reads the previous result, runs
`sendMessage`, and appends the message to the transcript. The framework-level counterpart of
`processRound_of_dir_eq_V_to_P`; see its docstring. -/
theorem Prover.processRound_of_dir_eq_P_to_V (j : Fin n) (hDir : pSpec.dir j = .P_to_V)
    (prover : Prover oSpec StmtIn WitIn StmtOut WitOut pSpec)
    (currentResult : OracleComp (oSpec + [pSpec.Challenge]ₒ)
      (pSpec.Transcript j.castSucc × prover.PrvState j.castSucc)) :
    prover.processRound j currentResult = (do
      let ⟨transcript, state⟩ ← currentResult
      let ⟨msg, newState⟩ ← prover.sendMessage ⟨j, hDir⟩ state
      return ⟨transcript.concat msg, newState⟩) := by
  simp only [Prover.processRound]
  split <;> rename_i h
  · exact absurd (hDir.symm.trans h) (by decide)
  · rfl

/-- Answer private prover coins from the tape and leave world and challenge queries as
queries in their original slots. Only coin requests advance the tape. -/
def _root_.QueryImpl.fixProverTape {κ : Type} {chal : OracleSpec κ}
    (tape : OracleComp.CoinTape) :
    QueryImpl ((unifSpec + oSpec) + chal) (StateT ℕ (OracleComp (oSpec + chal))) :=
  let forward := QueryImpl.id' (oSpec + chal)
  ((OracleComp.fixTape (m := OracleComp (oSpec + chal)) tape).addLift forward.restrictLeft :
    QueryImpl (unifSpec + oSpec) (StateT ℕ (OracleComp (oSpec + chal)))) +
      forward.restrictRight.liftTarget (StateT ℕ (OracleComp (oSpec + chal)))

/-- Fix the coins in one prover stage and relay its requests to the world. -/
def _root_.QueryImpl.fixProverStage (tape : OracleComp.CoinTape) :
    QueryImpl (unifSpec + oSpec) (StateT ℕ (OracleComp oSpec)) :=
  (OracleComp.fixTape (m := OracleComp oSpec) tape).addLift (QueryImpl.id' oSpec)

namespace Prover

/-- Give a prover a fixed tape for its private coins. Its state carries the tape position across
all rounds, including the computation that prepares a challenge-dependent state update. -/
@[reducible] def fixTape (prover : Prover (unifSpec + oSpec) StmtIn WitIn StmtOut WitOut pSpec)
    (tape : OracleComp.CoinTape) : Prover oSpec StmtIn WitIn StmtOut WitOut pSpec where
  PrvState i := prover.PrvState i × ℕ
  input input := (prover.input input, 0)
  sendMessage i st :=
    (fun r => (r.1.1, r.1.2, r.2)) <$>
      (simulateQ (QueryImpl.fixProverStage tape) (prover.sendMessage i st.1)).run st.2
  receiveChallenge i st :=
    (fun r challenge => (r.1 challenge, r.2)) <$>
      (simulateQ (QueryImpl.fixProverStage tape) (prover.receiveChallenge i st.1)).run st.2
  output st := (simulateQ (QueryImpl.fixProverStage tape) (prover.output st.1)).run' st.2

-- Capture the left injection used by the generic round runner before specializing its specs.
private abbrev liftStageLeft {κ α : Type} {chal : OracleSpec κ}
    (program : OracleComp oSpec α) : OracleComp (oSpec + chal) α := liftM program

private theorem liftComp_run_fixProverStage {κ α : Type} {chal : OracleSpec κ}
    (tape : OracleComp.CoinTape) (program : OracleComp (unifSpec + oSpec) α)
    (pos : ℕ) :
    liftComp ((simulateQ (QueryImpl.fixProverStage tape) program).run pos) (oSpec + chal) =
      (simulateQ (QueryImpl.fixProverTape tape) (liftStageLeft (chal := chal) program)).run
        pos := by
  let forward := (QueryImpl.id' (oSpec + chal)).restrictLeft
  let stage : QueryImpl (unifSpec + oSpec) (StateT ℕ (OracleComp (oSpec + chal))) :=
    (OracleComp.fixTape (m := OracleComp (oSpec + chal)) tape).addLift forward
  have hstage : simulateQ (QueryImpl.fixProverTape tape)
      (liftStageLeft (chal := chal) program) = simulateQ stage program := by
    change simulateQ _ (simulateQ (QueryImpl.id' ((unifSpec + oSpec) + chal)).restrictLeft
      program) = _
    apply QueryImpl.simulateQ_simulateQ_eq_of_apply
    rintro (q | q)
    · change simulateQ _ (liftM (((unifSpec + oSpec) + chal).query (.inl (.inl q)))) = _
      rw [simulateQ_spec_query]
      rfl
    · change simulateQ _ (liftM (((unifSpec + oSpec) + chal).query (.inl (.inr q)))) = _
      rw [simulateQ_spec_query]
      rfl
  rw [hstage, liftComp_def]
  apply simulateQ_StateT_compose
  intro q s
  rcases q with q | q
  · change simulateQ _ (pure (tape s q, s + 1)) = pure (tape s q, s + 1)
    rw [simulateQ_pure]
  · simp only [QueryImpl.fixProverStage, stage, QueryImpl.addLift_def, QueryImpl.liftTarget_self,
      QueryImpl.add_apply_inr, QueryImpl.liftTarget_apply, StateT.run_monadLift,
      QueryImpl.id'_apply]
    rfl

private theorem runToRound_fixTape
    (prover : Prover (unifSpec + oSpec) StmtIn WitIn StmtOut WitOut pSpec)
    (tape : OracleComp.CoinTape) (stmt : StmtIn) (wit : WitIn) (i : Fin (n + 1)) :
    (prover.fixTape tape).runToRound i stmt wit =
      (fun r => (r.1.1, r.1.2, r.2)) <$>
        (simulateQ (QueryImpl.fixProverTape tape) (prover.runToRound i stmt wit)).run 0 := by
  induction i using Fin.induction with
  | zero => simp [fixTape]
  | succ j ih =>
    rw [Prover.runToRound_succ, Prover.runToRound_succ, ih]
    cases h : pSpec.dir j
    · rw [Prover.processRound_of_dir_eq_P_to_V _ h, Prover.processRound_of_dir_eq_P_to_V _ h]
      simp only [simulateQ_bind, StateT.run_bind, _root_.map_bind, bind_map_left]
      apply bind_congr
      intro r
      conv_lhs =>
        simp only [fixTape, ← liftComp_eq_liftM, liftComp_map, bind_map_left,
          liftComp_run_fixProverStage]
      simp [StateT.run_pure]
    · rw [Prover.processRound_of_dir_eq_V_to_P _ h, Prover.processRound_of_dir_eq_V_to_P _ h]
      simp only [simulateQ_bind, StateT.run_bind, _root_.map_bind, bind_map_left]
      apply bind_congr
      intro r
      have challenge :
          (simulateQ (QueryImpl.fixProverTape (oSpec := oSpec) tape)
            (liftM (pSpec.getChallenge ⟨j, h⟩) :
              OracleComp ((unifSpec + oSpec) + [pSpec.Challenge]ₒ) _)).run r.2 =
            (fun c => (c, r.2)) <$>
              (liftM (pSpec.getChallenge ⟨j, h⟩) : OracleComp (oSpec + [pSpec.Challenge]ₒ) _) := by
        rfl
      erw [challenge, bind_map_left]
      apply bind_congr
      intro c
      conv_lhs =>
        simp only [fixTape, ← liftComp_eq_liftM, liftComp_map, bind_map_left,
          liftComp_run_fixProverStage]
      simp [StateT.run_pure]

/-- Fixing the tape within each prover round gives the same run as answering its private coin
queries from the tape throughout the execution. -/
theorem run_fixTape (prover : Prover (unifSpec + oSpec) StmtIn WitIn StmtOut WitOut pSpec)
    (tape : OracleComp.CoinTape) (stmt : StmtIn) (wit : WitIn) :
    (prover.fixTape tape).run stmt wit =
      (simulateQ (QueryImpl.fixProverTape tape) (prover.run stmt wit)).run' 0 := by
  simp only [run, runToRound_fixTape, StateT.run'_eq, simulateQ_bind, StateT.run_bind,
    _root_.map_bind, bind_map_left]
  apply bind_congr
  intro r
  conv_lhs =>
    simp only [← liftComp_eq_liftM, liftComp_map, bind_map_left, liftComp_run_fixProverStage]
  simp only [simulateQ_pure, StateT.run_pure, LawfulApplicative.map_pure]
  rfl

end Prover

end Execution

variable {ι : Type} {oSpec : OracleSpec ι}
  {StmtIn : Type} {ιₛᵢ : Type} {OStmtIn : ιₛᵢ → Type} [Oₛᵢ : ∀ i, OracleInterface (OStmtIn i)]
  {WitIn : Type}
  {StmtOut : Type} {ιₛₒ : Type} {OStmtOut : ιₛₒ → Type} [Oₛₒ : ∀ i, OracleInterface (OStmtOut i)]
  {WitOut : Type}
  {n : ℕ} {pSpec : ProtocolSpec n} [Oₘ : ∀ i, OracleInterface (pSpec.Message i)]

section Trivial

/-- Running the identity or trivial reduction results in the same input statement and witness, and
  empty transcript. -/
@[simp]
theorem Reduction.id_run (stmt : StmtIn) (wit : WitIn) :
    (Reduction.id : Reduction oSpec StmtIn WitIn _ _ _).run stmt wit =
      pure ⟨⟨default, stmt, wit⟩, stmt⟩ := by
  simp [Reduction.run, Reduction.id, Prover.run, Verifier.run, Prover.id, Verifier.id]
  rfl

/-- Running the identity or trivial reduction, with logging of queries to the shared oracle,
  results in the same input statement and witness, empty transcript, and empty query logs. -/
@[simp]
theorem Reduction.id_runWithLog (stmt : StmtIn) (wit : WitIn) :
    (Reduction.id : Reduction oSpec StmtIn WitIn _ _ _).runWithLog stmt wit =
      pure ⟨⟨⟨default, stmt, wit⟩, stmt⟩, [], []⟩ := by
  simp_all only [ChallengeIdx, Challenge]
  rfl

/-- Running the identity or trivial oracle reduction results in the same input statement, oracle
  statement, and witness. -/
@[simp]
theorem OracleReduction.id_run (stmt : StmtIn) (oStmt : ∀ i, OStmtIn i) (wit : WitIn) :
    (OracleReduction.id : OracleReduction oSpec StmtIn OStmtIn WitIn _ _ _ _).run stmt oStmt wit =
      pure ⟨⟨default, ⟨stmt, oStmt⟩, wit⟩, ⟨stmt, oStmt⟩⟩ := by
  simp_all only [ChallengeIdx, Challenge, run_eq_run_reduction, id_toReduction, Reduction.id_run]

/-- Running the identity or trivial oracle reduction results in the same input statement, oracle
  statement, and witness. -/
@[simp]
theorem OracleReduction.id_runWithLog (stmt : StmtIn) (oStmt : ∀ i, OStmtIn i) (wit : WitIn) :
    (OracleReduction.id : OracleReduction oSpec StmtIn OStmtIn WitIn _ _ _ _).runWithLog
      stmt oStmt wit = pure ⟨⟨default, ⟨stmt, oStmt⟩, wit⟩, ⟨stmt, oStmt⟩, [], []⟩ := by
  simp only [OracleReduction.runWithLog, OracleVerifier.run, Prover.run, OracleReduction.id,
    OracleProver.id, OracleVerifier.id, Prover.id,
    Prover.runToRound,
    monadLift_pure, pure_bind, Option.getM]
  rfl

end Trivial

section SingleMessage

/-! Simplification lemmas for protocols with a single message -/

variable {pSpec : ProtocolSpec 1}

@[simp]
theorem Prover.runToRound_one_of_prover_first [ProverOnly pSpec] (stmt : StmtIn) (wit : WitIn)
    (prover : Prover oSpec StmtIn WitIn StmtOut WitOut pSpec) :
      prover.runToRound 1 stmt wit = (do
        let state := prover.input (stmt, wit)
        let ⟨msg, state⟩ ← liftComp (prover.sendMessage ⟨0, prover_first pSpec⟩ state) _
        return (fun i => match i with | ⟨0, _⟩ => msg, state)) := by
  have hDir : pSpec.dir 0 = .P_to_V := by simp
  change prover.runToRound (Fin.succ (0 : Fin 1)) stmt wit = _
  rw [Prover.runToRound_succ, Prover.processRound_of_dir_eq_P_to_V 0 hDir]
  simp only [Fin.castSucc_zero, Prover.runToRound_zero_of_prover_first,
    ChallengeIdx, Challenge, Fin.isValue, Message,
    Fin.succ_zero_eq_one, liftComp_eq_liftM, Nat.reduceAdd,
    Fin.coe_ofNat_eq_mod, Nat.reduceMod, take_Type, pure_bind, bind_pure_comp]
  congr
  funext a
  congr
  funext i
  have hi : i = Fin.last 0 := by ext; omega
  subst i
  exact Transcript.concat_last a.1 (default : pSpec.Transcript 0)

@[simp]
theorem Prover.runToRound_one_of_verifier_first [VerifierOnly pSpec] (stmt : StmtIn) (wit : WitIn)
    (prover : Prover oSpec StmtIn WitIn StmtOut WitOut pSpec) :
      prover.runToRound 1 stmt wit = (do
        let state := prover.input (stmt, wit)
        let challenge ← liftComp (pSpec.getChallenge ⟨0, by simp⟩) _
        letI newState := (← liftComp (prover.receiveChallenge ⟨0, by simp⟩ state) _) challenge
        return (fun i => match i with | ⟨0, _⟩ => challenge, newState)) := by
  have hDir : pSpec.dir 0 = .V_to_P := by simp
  change prover.runToRound (Fin.succ (0 : Fin 1)) stmt wit = _
  rw [Prover.runToRound_succ, Prover.processRound_of_dir_eq_V_to_P 0 hDir]
  simp only [Fin.castSucc_zero, Prover.runToRound_zero_of_prover_first,
    ChallengeIdx, Challenge, Fin.isValue,
    HasQuery.instOfMonadLift_query, Fin.succ_zero_eq_one,
    liftComp_eq_liftM, Nat.reduceAdd, Fin.coe_ofNat_eq_mod,
    Nat.reduceMod, take_Type, pure_bind, bind_pure_comp]
  congr 1
  funext challenge
  congr 1
  funext f
  simp only [default, Prod.mk.injEq]
  constructor
  · funext i
    have hi : i = Fin.last 0 := by ext; omega
    subst i
    exact Transcript.concat_last challenge (default : pSpec.Transcript 0)
  · trivial

@[simp]
theorem Prover.run_of_verifier_first [VerifierOnly pSpec] (stmt : StmtIn) (wit : WitIn)
    (prover : Prover oSpec StmtIn WitIn StmtOut WitOut pSpec) :
      prover.run stmt wit = (do
        let state := prover.input (stmt, wit)
        let challenge ← liftComp (pSpec.getChallenge ⟨0, by simp⟩) _
        let f ← liftComp (prover.receiveChallenge ⟨0, by simp⟩ state) _
        let ctxOut ← prover.output (f challenge)
        return ((fun i => match i with | ⟨0, _⟩ => challenge), ctxOut)) := by
  simp [Prover.run]; rfl

@[simp]
theorem Prover.run_of_prover_first [ProverOnly pSpec] (stmt : StmtIn) (wit : WitIn)
    (prover : Prover oSpec StmtIn WitIn StmtOut WitOut pSpec) :
      prover.run stmt wit = (do
        let state := prover.input (stmt, wit)
        let ⟨msg, state⟩ ← liftComp (prover.sendMessage ⟨0, prover_first pSpec⟩ state) _
        let ctxOut ← prover.output state
        return ((fun i => match i with | ⟨0, _⟩ => msg), ctxOut)) := by
  simp [Prover.run]; rfl

-- @[simp]
theorem Reduction.run_of_prover_first [ProverOnly pSpec] (stmt : StmtIn) (wit : WitIn)
    (reduction : Reduction oSpec StmtIn WitIn StmtOut WitOut pSpec) :
      reduction.run stmt wit = (do
        let state := reduction.prover.input (stmt, wit)
        let ⟨msg, state⟩ ← (reduction.prover.sendMessage ⟨0, prover_first pSpec⟩ state)
        let ctxOut ← reduction.prover.output state
        let transcript : pSpec.FullTranscript := fun i => match i with | ⟨0, _⟩ => msg
        let stmtOut ← (reduction.verifier.verify stmt transcript).run
        return (⟨transcript, ctxOut⟩, ← stmtOut.getM)) := by
  simp only [Reduction.run, Verifier.run]
  rw [Prover.run_of_prover_first]
  simp only [liftComp_eq_liftM, bind_assoc, pure_bind, monadLift_bind, monadLift_pure,
    monadLift_liftM_OptionT]

namespace Reduction

local instance nonInteractiveProverOnly (Message : Type) :
    ProverOnly (⟨!v[.P_to_V], !v[Message]⟩ : ProtocolSpec 1) where
  prover_first' := rfl

private theorem sim_add_optionLift {ι κ : Type} {spec : OracleSpec ι}
    {extra : OracleSpec κ} {α : Type} (impl : QueryImpl spec ProbComp)
    (g : QueryImpl extra ProbComp) (oa : OracleComp spec α) :
    simulateQ (impl + g) (liftM oa : OptionT (OracleComp (spec + extra)) α).run =
      some <$> simulateQ impl oa := by
  rw [← monadLift_liftM_OptionT]
  simp only [OptionT.run_monadLift, simulateQ_map, ← liftComp_eq_liftM, monadLift_self]
  rw [QueryImpl.simulateQ_add_liftComp_left]

/-- Interpreting an optional value retains both success and failure unchanged. -/
theorem _root_.OracleComp.simulateQ_getM_run {ι α : Type} {spec : OracleSpec ι}
    {m : Type → Type*} [Monad m] (impl : QueryImpl spec m) (x : Option α) :
    simulateQ impl (x.getM : OptionT (OracleComp spec) α).run = pure x := by
  cases x <;> rfl

/-- Under a stateless oracle handler, a one-message execution first generates the message,
then computes the prover's output from its final state and verifies the single-message transcript.
The result is `none` if verification fails. -/
theorem simulate_narg_run {ι : Type} {spec : OracleSpec ι} {Message Stmt Wit Out OutWit : Type}
    (R : NonInteractiveReduction Message spec Stmt Wit Out OutWit)
    (impl : QueryImpl spec ProbComp) (stmt : Stmt) (wit : Wit) :
    simulateQ (impl + (⟨fun q => isEmptyElim q.1⟩ : QueryImpl
      ([(⟨!v[.P_to_V], !v[Message]⟩ : ProtocolSpec 1).Challenge]ₒ'challengeOracleInterface)
      ProbComp))
      (R.run stmt wit).run = (do
      let (message, lastPrvState) ← simulateQ impl
        (R.prover.sendMessage ⟨0, rfl⟩ (R.prover.input (stmt, wit)))
      let output ← simulateQ impl (R.prover.output lastPrvState)
      let transcript : (⟨!v[.P_to_V], !v[Message]⟩ : ProtocolSpec 1).FullTranscript :=
        fun i => match i with | ⟨0, _⟩ => message
      let result ← simulateQ impl (R.verifier.verify stmt transcript).run
      pure (result.map fun b => ((transcript, output), b))) := by
  rw [Reduction.run_of_prover_first]
  simp only [OptionT.run_bind, Option.elimM, simulateQ_bind, sim_add_optionLift, bind_map_left,
    Option.elim_some]
  apply bind_congr
  intro sent
  apply bind_congr
  intro output
  simp only [simulateQ_getM_run, pure_bind]
  apply bind_congr
  intro result
  cases result <;> rfl

end Reduction

end SingleMessage
