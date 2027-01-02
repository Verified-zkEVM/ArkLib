/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import ArkLib.Interactive.Security.Model

/-!
# Running a verifier with stateless challenge draws

## Main statements

* `Verifier.experiment_runWithCoins_ofStateless` draws each challenge from the coin interface
  and leaves world queries to the stateful oracle.
* `OracleVerifier.experiment_run_ofStateless` draws challenges in the prover's sampling monad
  and evaluates the decision on the transcript and the supplied input data.

## Implementation notes

Both equations are equalities of programs. They preserve the order of the prover's draws,
the challenge draws and all queries to the world. The proof for a plain verifier projects
away the trivial state of the challenge handler.

Parts of this file were produced with Claude (Anthropic) and Codex (OpenAI).
-/

@[expose] public section

namespace Interactive

open Interaction Interaction.TwoParty.Lens OracleComp OracleSpec

variable {ι κ α : Type} {ambient : OracleSpec ι} {chal : OracleSpec κ}
  {StmtIn StmtOut : Type}

/-- Route challenges to private draws while keeping the prover's coin and world queries. -/
def drawChallenges (draw : QueryImpl chal ProbComp) :
    QueryImpl (unifSpec + (ambient + chal)) (OracleComp (unifSpec + ambient)) :=
  (QueryImpl.id' (unifSpec + ambient)).restrictLeft +
    ((QueryImpl.id' (unifSpec + ambient)).restrictRight +
      (⟨fun c => liftCompLeft (draw c)⟩ : QueryImpl chal (OracleComp (unifSpec + ambient))))

/-- The product experiment with stateless challenges needs only the state of the world. -/
theorem experiment_drawChallenges (world : StatefulOracle unifSpec ambient)
    (draw : QueryImpl chal ProbComp) (program : OracleComp (unifSpec + (ambient + chal)) α) :
    (world.prod (.ofStateless draw)).experiment program =
      world.experiment (simulateQ (drawChallenges draw) program) := by
  simp only [StatefulOracle.experiment, StatefulOracle.runGame, StatefulOracle.prod,
    StatefulOracle.ofStateless, StatefulOracle.ofHandler, bind_assoc, pure_bind]
  refine bind_congr fun state => ?_
  rw [← QueryImpl.simulateQ_compose]
  refine run'_simulateQ_eq_of_query_map_eq _ _ Prod.fst ?_ program (state, PUnit.unit)
  rintro (q | q | c) ⟨s, ⟨⟩⟩
  · simp [QueryImpl.compose, drawChallenges, Functor.map_map, QueryImpl.restrictLeft]
  · simp [QueryImpl.compose, drawChallenges, Functor.map_map, QueryImpl.restrictRight, Prod.map]
  · have h : simulateQ world.withImports.impl
        (liftCompLeft (extraSpec := ambient) (draw c)) =
        liftM (m := ProbComp) (n := StateT world.State ProbComp) (draw c) := by
      change simulateQ ((QueryImpl.id' unifSpec).liftTarget (StateT world.State ProbComp) +
        world.impl) (liftComp (draw c) (unifSpec + ambient)) = _
      rw [QueryImpl.simulateQ_add_liftComp_left, simulateQ_liftTarget, simulateQ_id']
    change _ = (simulateQ world.withImports.impl (liftCompLeft (draw c))).run s
    rw [h]
    simp [Functor.map_map, QueryImpl.Stateful.ofStateless]

/-- A stateless challenge handler samples in the private coin slot. The verifier still
queries the same world after the interaction. -/
theorem Verifier.experiment_runWithCoins_ofStateless {protocol : ProtocolSpec}
    {ProverOut : Transcript protocol → Type}
    (V : Verifier ambient protocol StmtIn StmtOut) (world : StatefulOracle unifSpec ambient)
    (draw : QueryImpl (challengeSpec plainRoles protocol) ProbComp)
    (stmt : StmtIn) (p : ProverStrategy (unifSpec + ambient) protocol ProverOut) :
    (world.prod (.ofStateless draw)).experiment (V.runWithCoins stmt p) =
      world.experiment (do
        let ⟨tr, out, _⟩ ← Interaction.TwoParty.Lens.run protocol p
          (sampler plainRoles protocol fun c => liftCompLeft (draw c))
        let verdict ← liftCompRight (V.verify stmt tr).run
        pure ⟨tr, out, verdict⟩) := by
  rw [experiment_drawChallenges, Verifier.runWithCoins, Verifier.liftWorld_self,
    simulateQ_bind, simulateQ_run_simulate_sampler]
  have hp : (⟨fun q => simulateQ (drawChallenges draw)
      (QueryImpl.proverWithCoins (ambient := ambient) q)⟩ :
        QueryImpl (unifSpec + ambient) (OracleComp (unifSpec + ambient))) =
      QueryImpl.id' (unifSpec + ambient) := by
    ext (q | q) : 1 <;> exact simulateQ_spec_query _ _
  have hc : (fun c => simulateQ (drawChallenges (ambient := ambient) draw)
      (QueryImpl.challengeWithCoins c)) = fun c => liftCompLeft (draw c) := by
    funext c
    exact simulateQ_spec_query _ _
  rw [hp, hc, Generic.ProverStrategy.simulate_id']
  refine congrArg world.experiment (bind_congr fun ⟨tr, out, _⟩ => ?_)
  rw [simulateQ_bind]
  simp only [simulateQ_pure]
  congr 1
  apply QueryImpl.simulateQ_simulateQ_eq_of_apply
  intro q
  exact simulateQ_spec_query _ _

/-- A run with stateless challenges samples directly in the coin monad. Its decision uses
the input oracle data and the messages on the realized path. -/
theorem OracleVerifier.experiment_run_ofStateless {protocol : OracleProtocolSpec}
    {inputOracles outputOracles : OracleBundle} {ProverOut : OracleTranscript protocol → Type}
    (V : OracleVerifier protocol StmtIn StmtOut inputOracles outputOracles)
    (draw : QueryImpl (challengeSpec oracleRoles protocol) ProbComp)
    (stmt : StmtIn) (data : inputOracles.Data)
    (p : OracleProverStrategy unifSpec protocol ProverOut) :
    (StatefulOracle.ofStateless draw).experiment (V.run stmt data p) = (do
      let ⟨tr, out, _⟩ ← Interaction.TwoParty.Lens.run protocol p
        (sampler oracleRoles protocol draw)
      pure ⟨tr, out, (V.verifyWith stmt (toView protocol tr) (data, viewMessages protocol tr)).map
        fun t => (t, (V.outputMap stmt (toView protocol tr)).f
          (data, viewMessages protocol tr))⟩) := by
  rw [experiment_ofStateless, OracleVerifier.run_eq, simulateQ_bind,
    simulateQ_run_simulate_sampler]
  simp only [simulateQ_spec_query, QueryImpl.add_apply_inl, QueryImpl.add_apply_inr,
    simulateQ_pure]
  erw [Generic.ProverStrategy.simulate_id']

end Interactive
