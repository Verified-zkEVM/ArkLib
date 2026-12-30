/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import ArkLib.Interactive.Security.Extractor
public import ArkLib.Interactive.Security.Soundness

/-!
# Oracle extraction games through `toPlain`

This file relates the non-adaptive extraction game of an oracle verifier `V` to the non-adaptive
extraction game of its plain translation `V.toPlain`, which lives over the empty spec `[]ₒ`. The
plain game draws its challenges from `oracle.route (OracleProtocolSpec.routeChallenges protocol)`,
which answers each plain challenge with the oracle challenge at the erased node.

## Main definitions

* `Extractor.OutputDecoder.toPlain`: an oracle output decoder read on plain transcripts.
* `Extractor.OracleStraightLine.toPlain`: a straight-line oracle extractor read on plain
  transcripts. It draws the same coins and ignores the two query logs, which are empty over
  `[]ₒ`.
* `OracleProtocolSpec.proverOfPlain`: the oracle prover that plays a classical plain prover, with
  its output read at the full transcript.

## Main statements

* `OracleVerifier.evalDist_extractionGame_classicalProverToPlain`: the extraction game of an
  oracle prover `P` has the distribution of the plain extraction game of
  `classicalProverToPlain P`, with outcomes read through `ofPlainOutcome`.
* `OracleVerifier.exists_evalDist_extractionGame_toPlain`: every plain prover has an oracle
  prover with the same relation between the two games.
* `Extractor.OracleStraightLine.toPlain_surjective`: every plain straight-line extractor of
  `protocol.toPlain` over `[]ₒ` whose output witness type is read at the oracle transcript is the
  translation of an oracle extractor.

`OracleVerifier.nonAdaptiveKnowledgeSoundnessWithExtractor_iff` and
`OracleVerifier.nonAdaptiveKnowledgeSoundness_iff` in `KnowledgeSoundness.lean` combine these facts.
-/

@[expose] public section

namespace Interactive

open Interaction

open PFunctor FreeM Interaction.TwoParty.Lens OracleComp OracleSpec MeasureTheory
open scoped ENNReal

private theorem sigma_mk_cast {T U : Type} {F : T → Type} {a b : T} (h : a = b) (x : F a)
    (u : U) : (⟨a, x, u⟩ : (t : T) × F t × U) = ⟨b, cast (congrArg F h) x, u⟩ := by
  subst h
  rfl

namespace OracleProtocolSpec

/-- Answering the coin queries of a classical plain program with its coins alone and lifting the
result back is the program itself: the empty spec `[]ₒ` has no query. -/
theorem simulateQ_ofLift_simulateQ_coinsOfPlain {α : Type}
    (program : OracleComp (unifSpec + []ₒ) α) :
    simulateQ (QueryImpl.ofLift unifSpec (OracleComp (unifSpec + []ₒ)))
        (simulateQ coinsOfPlain program) = program := by
  rw [← QueryImpl.simulateQ_compose]
  conv_rhs => rw [← simulateQ_id' program]
  congr 1
  ext q
  rcases q with q | q
  · exact simulateQ_spec_query _ q
  · exact q.elim

/-- Routing a classical plain program that only draws coins gives the same coin program in the
oracle run. -/
theorem simulateQ_routeWithCoins_liftComp (protocol : OracleProtocolSpec) {α : Type}
    (program : ProbComp α) :
    simulateQ (routeChallenges protocol).routeWithCoins
        (liftComp (simulateQ (QueryImpl.ofLift unifSpec (OracleComp (unifSpec + []ₒ))) program)
          (unifSpec + ([]ₒ + challengeSpec plainRoles protocol.toPlain))) =
      liftComp program (unifSpec + challengeSpec oracleRoles protocol) := by
  rw [liftComp_def, liftComp_def, ← QueryImpl.simulateQ_compose,
    ← QueryImpl.simulateQ_compose]
  congr 1

/-- The oracle prover that plays a classical plain prover, with its output read at the full
transcript. -/
def proverOfPlain (protocol : OracleProtocolSpec) {ProverOut : OracleTranscript protocol → Type}
    (prover : ProverStrategy (unifSpec + []ₒ) protocol.toPlain
      (fun tr => ProverOut (protocol.ofPlainTranscript tr))) :
    OracleProverStrategy unifSpec protocol ProverOut :=
  Strategy.mapOutput
    (fun tr out => cast (congrArg ProverOut (protocol.ofPlainTranscript_toPlainTranscript tr)) out)
    (protocol.classicalProverOfPlain prover)

end OracleProtocolSpec

namespace Extractor

variable {protocol : OracleProtocolSpec} {ProverOut WitOut : OracleTranscript protocol → Type}

/-- An oracle output decoder read on plain transcripts and plain outcomes of `protocol.toPlain`. -/
def OutputDecoder.toPlain {StmtOut DecodedWit : Type}
    (D : OutputDecoder (roles := oracleRoles) (ProverOut := ProverOut) (WitOut := WitOut)
      StmtOut DecodedWit) :
    OutputDecoder (roles := plainRoles) (protocol := protocol.toPlain)
      (ProverOut := fun tr => ProverOut (protocol.ofPlainTranscript tr))
      (WitOut := fun tr => WitOut (protocol.ofPlainTranscript tr)) StmtOut DecodedWit where
  claim tr out := D.claim (protocol.ofPlainTranscript tr) out
  witness obs t h := D.witness (protocol.ofPlainOutcome obs) t h
  convert tr t w := D.convert (protocol.ofPlainTranscript tr) t w

/-- A straight-line oracle extractor read on plain transcripts of `protocol.toPlain`. It draws the
same coins and ignores the two query logs, which are empty over `[]ₒ`. -/
def OracleStraightLine.toPlain {StmtIn WitIn : Type}
    (E : OracleStraightLine protocol StmtIn WitIn WitOut) :
    StraightLine []ₒ protocol.toPlain StmtIn WitIn
      (fun tr => WitOut (protocol.ofPlainTranscript tr)) :=
  fun stmt tr out _ _ => OptionT.mk (simulateQ
    (QueryImpl.ofLift unifSpec (OracleComp (unifSpec + []ₒ)))
    (E stmt (protocol.ofPlainTranscript tr) out).run)

/-- The oracle extractor that runs a plain extractor on the plain transcript, with empty query
logs and its coins alone. -/
private def OracleStraightLine.ofPlain {StmtIn WitIn : Type}
    (E : StraightLine []ₒ protocol.toPlain StmtIn WitIn
      (fun tr => WitOut (protocol.ofPlainTranscript tr))) :
    OracleStraightLine protocol StmtIn WitIn WitOut :=
  fun stmt tr out => OptionT.mk (simulateQ OracleProtocolSpec.coinsOfPlain
    (E stmt (protocol.toPlainTranscript tr)
      (cast (congrArg WitOut (protocol.ofPlainTranscript_toPlainTranscript tr).symm) out)
      [] []).run)

private theorem queryLog_emptySpec_eq_nil (log : QueryLog ([]ₒ : OracleSpec PEmpty)) :
    log = [] := by
  cases log with
  | nil => rfl
  | cons entry _ => exact entry.1.elim

private theorem OracleStraightLine.toPlain_ofPlain {StmtIn WitIn : Type}
    (E : StraightLine []ₒ protocol.toPlain StmtIn WitIn
      (fun tr => WitOut (protocol.ofPlainTranscript tr))) :
    (OracleStraightLine.ofPlain E).toPlain = E := by
  have key : ∀ (stmt : StmtIn) (a b : Transcript protocol.toPlain) (_ : a = b)
      (x : WitOut (protocol.ofPlainTranscript a))
      (hx : WitOut (protocol.ofPlainTranscript a) = WitOut (protocol.ofPlainTranscript b)),
      E stmt b (cast hx x) [] [] = E stmt a x [] [] := by
    intro stmt a b h
    subst h
    intro x hx
    rfl
  funext stmt tr out proveLog verifyLog
  rw [queryLog_emptySpec_eq_nil proveLog, queryLog_emptySpec_eq_nil verifyLog]
  change OptionT.mk (simulateQ _ (simulateQ OracleProtocolSpec.coinsOfPlain _)) = _
  rw [OracleProtocolSpec.simulateQ_ofLift_simulateQ_coinsOfPlain]
  exact congrArg OptionT.run
    (key stmt tr _ (protocol.toPlainTranscript_ofPlainTranscript tr).symm out _)

/-- Every straight-line extractor of `protocol.toPlain` over `[]ₒ` whose output witness type is
read at the oracle transcript is the translation of a straight-line oracle extractor. -/
theorem OracleStraightLine.toPlain_surjective {StmtIn WitIn : Type} :
    Function.Surjective (OracleStraightLine.toPlain (protocol := protocol)
      (StmtIn := StmtIn) (WitIn := WitIn) (WitOut := WitOut)) :=
  fun E => ⟨OracleStraightLine.ofPlain E, OracleStraightLine.toPlain_ofPlain E⟩

end Extractor

open OracleProtocolSpec

namespace OracleVerifier

variable {protocol : OracleProtocolSpec}
  {StmtIn StmtOut : Type} {inputOracles outputOracles : OracleBundle}
  {ProverOut WitOut : OracleTranscript protocol → Type} {WitIn : Type}

private theorem run_mapOutput_cast
    (V : OracleVerifier protocol StmtIn StmtOut inputOracles outputOracles)
    (stmt : StmtIn) (data : inputOracles.Data) {A B : OracleTranscript protocol → Type}
    (f : ∀ tr, A tr → B tr) (prover : OracleProverStrategy unifSpec protocol A) :
    V.run stmt data (Strategy.mapOutput f prover) =
      (fun obs => ⟨obs.1, f obs.1 obs.2.1, obs.2.2⟩) <$> V.run stmt data prover := by
  rw [run_eq, run_eq, Generic.ProverStrategy.simulate_mapOutput, run_mapOutput_focal]
  simp only [map_eq_bind_pure_comp, bind_assoc]
  refine bind_congr fun r => ?_
  obtain ⟨tr, a, ⟨⟩⟩ := r
  simp

/-- The run of `V` against `proverOfPlain prover` is the classical run of `V.toPlain` against
`prover`, with its challenge queries routed to the challenge queries of the oracle run and its
outcomes read as oracle outcomes. -/
theorem run_proverOfPlain
    (V : OracleVerifier protocol StmtIn StmtOut inputOracles outputOracles)
    (stmt : StmtIn) (data : inputOracles.Data)
    (prover : ProverStrategy (unifSpec + []ₒ) protocol.toPlain
      (fun tr => ProverOut (protocol.ofPlainTranscript tr))) :
    V.run stmt data (protocol.proverOfPlain prover) =
      protocol.ofPlainOutcome <$> simulateQ (routeChallenges protocol).routeWithCoins
        (V.toPlain.runWithCoins (stmt, data) prover) := by
  rw [proverOfPlain, run_mapOutput_cast, ← V.map_run_classicalProverOfPlain, Functor.map_map]
  congr 1
  funext z
  exact (sigma_mk_cast (F := ProverOut) (protocol.ofPlainTranscript_toPlainTranscript z.1)
    z.2.1 z.2.2).symm

/-- If the routed classical run of `V.toPlain` against `plainProver`, with outcomes read as
oracle outcomes, is the run of `V` against `prover`, then the routed plain extraction game, with
outcomes read as oracle outcomes, is the oracle extraction game. -/
private theorem map_simulateQ_extractionGame_toPlain
    (V : OracleVerifier protocol StmtIn StmtOut inputOracles outputOracles)
    (readOut : Extractor.OutputReader (roles := oracleRoles) (ProverOut := ProverOut)
      (WitOut := WitOut) (StmtOut := OracleVerifier.Output StmtOut outputOracles))
    (E : Extractor.OracleStraightLine protocol (StmtIn × inputOracles.Data) WitIn WitOut)
    (stmt : StmtIn × inputOracles.Data)
    (plainProver : ProverStrategy (unifSpec + []ₒ) protocol.toPlain
      (fun tr => ProverOut (protocol.ofPlainTranscript tr)))
    (prover : OracleProverStrategy unifSpec protocol ProverOut)
    (hrun : protocol.ofPlainOutcome <$> simulateQ (routeChallenges protocol).routeWithCoins
        (V.toPlain.runWithCoins stmt plainProver) = V.run stmt.1 stmt.2 prover) :
    (fun z => (protocol.ofPlainOutcome z.1, z.2)) <$>
        simulateQ (routeChallenges protocol).routeWithCoins
          (Interactive.extractionGame V.toPlain
            (WitOut := fun tr => WitOut (protocol.ofPlainTranscript tr))
            (fun obs t h => readOut (protocol.ofPlainOutcome obs) t h) E.toPlain stmt
            plainProver) =
      V.extractionGame readOut E stmt prover := by
  have hgame : Interactive.extractionGame V.toPlain
      (WitOut := fun tr => WitOut (protocol.ofPlainTranscript tr))
      (fun obs t h => readOut (protocol.ofPlainOutcome obs) t h) E.toPlain stmt plainProver =
      V.toPlain.runWithCoins stmt plainProver >>= fun obs => Prod.mk obs <$>
        (match h : obs.2.2 with
          | none => pure none
          | some t => (readOut (protocol.ofPlainOutcome obs) t h).elim (pure none)
              (fun out => OracleComp.liftComp (E.toPlain stmt obs.1 out [] []).run
                (unifSpec + ([]ₒ + challengeSpec plainRoles protocol.toPlain)))) := by
    unfold Interactive.extractionGame
    rw [Verifier.liftWorld_self, ← Verifier.runWithLog_fst, bind_map_left]
    refine bind_congr fun x => ?_
    rcases x with ⟨⟨tr, out, verdict⟩, proveLog, verifyLog⟩
    cases verdict <;> rfl
  rw [hgame, OracleVerifier.extractionGame, ← hrun, simulateQ_bind, _root_.map_bind,
    bind_map_left]
  refine bind_congr fun obs => ?_
  rcases obs with ⟨tr, out, verdict⟩
  cases verdict with
  | none =>
    simp [ofPlainOutcome]
  | some t =>
    simp only [ofPlainOutcome, Extractor.OracleStraightLine.toPlain, OptionT.run_mk,
      simulateQ_map, Functor.map_map]
    generalize readOut _ _ _ = r
    cases r with
    | none => simp
    | some w =>
      simp only [Option.elim_some]
      exact congrArg (Functor.map _) (simulateQ_routeWithCoins_liftComp protocol _)

/-- The measure form of `map_simulateQ_extractionGame_toPlain`: the plain game under the routed
oracle gives each preimage of a set of oracle outcomes the probability that the oracle game gives
the set. -/
private theorem evalDist_extractionGame_toPlain_apply
    (V : OracleVerifier protocol StmtIn StmtOut inputOracles outputOracles)
    (oracle : StatefulOracle unifSpec (challengeSpec oracleRoles protocol))
    (readOut : Extractor.OutputReader (roles := oracleRoles) (ProverOut := ProverOut)
      (WitOut := WitOut) (StmtOut := OracleVerifier.Output StmtOut outputOracles))
    (E : Extractor.OracleStraightLine protocol (StmtIn × inputOracles.Data) WitIn WitOut)
    (stmt : StmtIn × inputOracles.Data)
    (plainProver : ProverStrategy (unifSpec + []ₒ) protocol.toPlain
      (fun tr => ProverOut (protocol.ofPlainTranscript tr)))
    (prover : OracleProverStrategy unifSpec protocol ProverOut)
    (hrun : protocol.ofPlainOutcome <$> simulateQ (routeChallenges protocol).routeWithCoins
        (V.toPlain.runWithCoins stmt plainProver) = V.run stmt.1 stmt.2 prover)
    (S : Set (Outcome oracleRoles protocol ProverOut (Output StmtOut outputOracles) ×
      Option WitIn)) :
    letI : MeasurableSpace (Outcome plainRoles protocol.toPlain
      (fun tr => ProverOut (protocol.ofPlainTranscript tr)) (Output StmtOut outputOracles) ×
        Option WitIn) := ⊤
    letI : MeasurableSpace (Outcome oracleRoles protocol ProverOut
      (Output StmtOut outputOracles) × Option WitIn) := ⊤
    𝒟[(oracle.route (routeChallenges protocol)).experiment
        (Interactive.extractionGame V.toPlain
          (WitOut := fun tr => WitOut (protocol.ofPlainTranscript tr))
          (fun obs t h => readOut (protocol.ofPlainOutcome obs) t h) E.toPlain stmt
          plainProver)] ((fun z => (protocol.ofPlainOutcome z.1, z.2)) ⁻¹' S) =
      𝒟[oracle.experiment (V.extractionGame readOut E stmt prover)] S := by
  let : MeasurableSpace (Outcome plainRoles protocol.toPlain
      (fun tr => ProverOut (protocol.ofPlainTranscript tr)) (Output StmtOut outputOracles) ×
        Option WitIn) := ⊤
  let : MeasurableSpace (Outcome oracleRoles protocol ProverOut
      (Output StmtOut outputOracles) × Option WitIn) := ⊤
  rw [← map_simulateQ_extractionGame_toPlain V readOut E stmt plainProver prover hrun,
    StatefulOracle.experiment_map, experiment_simulateQ_routeWithCoins,
    evalDist_map _ measurable_from_top, Measure.map_apply measurable_from_top
      (MeasurableSpace.measurableSet_top)]

/-- The non-adaptive extraction game of an oracle prover `prover` against `V` gives each set `S` of
oracle outcomes and extracted witnesses the probability that the plain extraction game of
`classicalProverToPlain prover` against `V.toPlain` gives the plain outcomes whose oracle reading
lies in `S`. The plain game draws its challenges from `oracle.route (routeChallenges protocol)`.
-/
theorem evalDist_extractionGame_classicalProverToPlain
    (V : OracleVerifier protocol StmtIn StmtOut inputOracles outputOracles)
    (oracle : StatefulOracle unifSpec (challengeSpec oracleRoles protocol))
    (readOut : Extractor.OutputReader (roles := oracleRoles) (ProverOut := ProverOut)
      (WitOut := WitOut) (StmtOut := OracleVerifier.Output StmtOut outputOracles))
    (E : Extractor.OracleStraightLine protocol (StmtIn × inputOracles.Data) WitIn WitOut)
    (stmt : StmtIn × inputOracles.Data)
    (prover : OracleProverStrategy unifSpec protocol ProverOut)
    (S : Set (Outcome oracleRoles protocol ProverOut (Output StmtOut outputOracles) ×
      Option WitIn)) :
    letI : MeasurableSpace (Outcome plainRoles protocol.toPlain
      (fun tr => ProverOut (protocol.ofPlainTranscript tr)) (Output StmtOut outputOracles) ×
        Option WitIn) := ⊤
    letI : MeasurableSpace (Outcome oracleRoles protocol ProverOut
      (Output StmtOut outputOracles) × Option WitIn) := ⊤
    𝒟[(oracle.route (routeChallenges protocol)).experiment
        (Interactive.extractionGame V.toPlain
          (WitOut := fun tr => WitOut (protocol.ofPlainTranscript tr))
          (fun obs t h => readOut (protocol.ofPlainOutcome obs) t h) E.toPlain stmt
          (protocol.classicalProverToPlain prover))]
        ((fun z => (protocol.ofPlainOutcome z.1, z.2)) ⁻¹' S) =
      𝒟[oracle.experiment (V.extractionGame readOut E stmt prover)] S :=
  evalDist_extractionGame_toPlain_apply V oracle readOut E stmt _ prover
    (V.map_simulateQ_runWithCoins_toPlain stmt.1 stmt.2 prover) S

/-- For every plain prover against `V.toPlain` there is an oracle prover against `V` whose
non-adaptive extraction game gives each set `S` of oracle outcomes and extracted witnesses the
probability that the plain extraction game gives the plain outcomes whose oracle reading lies in
`S`. The plain game draws its challenges from `oracle.route (routeChallenges protocol)`. -/
theorem exists_evalDist_extractionGame_toPlain
    (V : OracleVerifier protocol StmtIn StmtOut inputOracles outputOracles)
    (oracle : StatefulOracle unifSpec (challengeSpec oracleRoles protocol))
    (readOut : Extractor.OutputReader (roles := oracleRoles) (ProverOut := ProverOut)
      (WitOut := WitOut) (StmtOut := OracleVerifier.Output StmtOut outputOracles))
    (E : Extractor.OracleStraightLine protocol (StmtIn × inputOracles.Data) WitIn WitOut)
    (stmt : StmtIn × inputOracles.Data)
    (plainProver : ProverStrategy (unifSpec + []ₒ) protocol.toPlain
      (fun tr => ProverOut (protocol.ofPlainTranscript tr))) :
    ∃ prover : OracleProverStrategy unifSpec protocol ProverOut,
      ∀ S : Set (Outcome oracleRoles protocol ProverOut (Output StmtOut outputOracles) ×
        Option WitIn),
      letI : MeasurableSpace (Outcome plainRoles protocol.toPlain
        (fun tr => ProverOut (protocol.ofPlainTranscript tr)) (Output StmtOut outputOracles) ×
          Option WitIn) := ⊤
      letI : MeasurableSpace (Outcome oracleRoles protocol ProverOut
        (Output StmtOut outputOracles) × Option WitIn) := ⊤
      𝒟[(oracle.route (routeChallenges protocol)).experiment
          (Interactive.extractionGame V.toPlain
            (WitOut := fun tr => WitOut (protocol.ofPlainTranscript tr))
            (fun obs t h => readOut (protocol.ofPlainOutcome obs) t h) E.toPlain stmt
            plainProver)]
          ((fun z => (protocol.ofPlainOutcome z.1, z.2)) ⁻¹' S) =
        𝒟[oracle.experiment (V.extractionGame readOut E stmt prover)] S :=
  ⟨protocol.proverOfPlain plainProver, evalDist_extractionGame_toPlain_apply V oracle readOut E
    stmt plainProver _ (V.run_proverOfPlain stmt.1 stmt.2 plainProver).symm⟩

end OracleVerifier

end Interactive
