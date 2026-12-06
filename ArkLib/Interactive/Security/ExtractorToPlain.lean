/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import ArkLib.Interactive.Security.Extractor
public import ArkLib.Interactive.Oracle.ToPlain

/-!
# Oracle extraction games through `toPlain`

This file relates the classical extraction game of an oracle verifier `V` to the classical
extraction game of its plain translation `V.toPlain`. The plain game draws its challenges from
`oracle.route (OracleProtocol.routeChallenges ambient protocol)`, which answers each plain
challenge with the oracle challenge at the erased node.

## Main definitions

* `OracleProtocol.ofPlainOutcome`: the oracle outcome with the same transcript, prover output and
  verdict as an outcome of the plain run.
* `Extractor.OutputDecoder.toPlain`: an oracle output decoder read on plain transcripts.
* `Extractor.OracleStraightLine.toPlain`: a straight-line oracle extractor read on plain
  transcripts.

## Main statements

* `OracleVerifier.evalDist_extractionGame_focalToPlain`: the extraction game of an oracle prover
  `P` has the distribution of the plain extraction game of `focalToPlain P`, with outcomes read
  through `ofPlainOutcome`.
* `OracleVerifier.exists_evalDist_extractionGame_toPlain`: every plain prover has an oracle
  prover with the same relation between the two games.
* `Extractor.OracleStraightLine.toPlain_surjective`: every plain straight-line extractor of
  `protocol.toPlain` is the translation of an oracle extractor.

`OracleVerifier.classicalKnowledgeSoundnessWith_iff` and
`OracleVerifier.classicalKnowledgeSoundness_iff` in `KnowledgeSoundness.lean` combine these facts.
-/

@[expose] public section

namespace Interactive

open Interaction

open PFunctor FreeM Interaction.TwoParty.Lens OracleComp OracleSpec MeasureTheory
open scoped ENNReal

/-- Answering the queries of a logged run and then routing them is logging the routed answers. -/
private theorem simulateQ_run_withLogging {ι₁ ι₂ ι₃ α : Type} {spec₁ : OracleSpec ι₁}
    {spec₂ : OracleSpec ι₂} {spec₃ : OracleSpec ι₃}
    (route : QueryImpl spec₂ (OracleComp spec₃)) (impl : QueryImpl spec₁ (OracleComp spec₂))
    (program : OracleComp spec₁ α) :
    simulateQ route (simulateQ impl.withLogging program).run =
      (simulateQ (⟨fun q => simulateQ route (impl q)⟩ :
        QueryImpl spec₁ (OracleComp spec₃)).withLogging program).run := by
  induction program using OracleComp.inductionOn with
  | pure x => simp
  | query_bind q k ih =>
    simp [QueryImpl.withLogging_apply, WriterT.run_tell, ih]

private theorem sigma_mk_cast {T U : Type} {F : T → Type} {a b : T} (h : a = b) (x : F a)
    (u : U) : (⟨a, x, u⟩ : (t : T) × F t × U) = ⟨b, cast (congrArg F h) x, u⟩ := by
  subst h
  rfl

namespace OracleProtocol

variable {ι : Type} {ambient : OracleSpec.{0, 0} ι}

/-- The oracle outcome with the transcript, prover output and verdict of a plain outcome. -/
def ofPlainOutcome (protocol : OracleProtocol) {ProverOut : OracleTranscript protocol → Type}
    {S : Type}
    (obs : Outcome plainRoles protocol.toPlain
      (fun tr => ProverOut (protocol.ofPlainTranscript tr)) S) :
    Outcome oracleRoles protocol ProverOut S :=
  ⟨protocol.ofPlainTranscript obs.1, obs.2.1, obs.2.2⟩

/-- The routing of a classical plain run with its private coins: coin and world queries go to the
same slots, and each plain challenge goes to the oracle challenge at its erased node. -/
abbrev routeWithCoins (ambient : OracleSpec.{0, 0} ι) (protocol : OracleProtocol) :
    QueryImpl (unifSpec + (ambient + challengeSpec plainRoles protocol.toPlain))
      (OracleComp (unifSpec + (ambient + challengeSpec oracleRoles protocol))) :=
  (QueryImpl.id' unifSpec).addLift (routeChallenges ambient protocol)

/-- Running `oracle` on a routed plain program is running the routed oracle on the program. -/
theorem experiment_simulateQ_routeWithCoins (protocol : OracleProtocol)
    (oracle : StatefulOracle unifSpec (ambient + challengeSpec oracleRoles protocol)) {α : Type}
    (program : OracleComp (unifSpec + (ambient + challengeSpec plainRoles protocol.toPlain)) α) :
    oracle.experiment (simulateQ (routeWithCoins ambient protocol) program) =
      (oracle.route (routeChallenges ambient protocol)).experiment program := by
  rw [StatefulOracle.experiment_eq_map_experimentWithState,
    StatefulOracle.experiment_eq_map_experimentWithState,
    StatefulOracle.experimentWithState_simulateQ]

private theorem routeWithCoins_proverWithCoins (protocol : OracleProtocol)
    (q : (unifSpec + ambient).Domain) :
    simulateQ (routeWithCoins ambient protocol)
        (QueryImpl.proverWithCoins (chal := challengeSpec plainRoles protocol.toPlain) q) =
      QueryImpl.proverWithCoins (chal := challengeSpec oracleRoles protocol) q := by
  rcases q with c | a
  · change simulateQ _ (liftM ((unifSpec + (ambient + challengeSpec plainRoles
      protocol.toPlain)).query (.inl c))) = _
    rw [simulateQ_spec_query]
    rfl
  · change simulateQ _ (liftM ((unifSpec + (ambient + challengeSpec plainRoles
      protocol.toPlain)).query (.inr (.inl a)))) = _
    rw [simulateQ_spec_query]
    rfl

private theorem routeWithCoins_verifierWithCoins (protocol : OracleProtocol)
    (q : ambient.Domain) :
    simulateQ (routeWithCoins ambient protocol)
        (QueryImpl.verifierWithCoins (chal := challengeSpec plainRoles protocol.toPlain) q) =
      QueryImpl.verifierWithCoins (chal := challengeSpec oracleRoles protocol) q := by
  change simulateQ _ (liftM ((unifSpec + (ambient + challengeSpec plainRoles
      protocol.toPlain)).query (.inr (.inl q)))) = _
  rw [simulateQ_spec_query]
  rfl

private theorem routeWithCoins_challengeWithCoins (protocol : OracleProtocol) :
    (fun c => simulateQ (routeWithCoins ambient protocol)
        (QueryImpl.challengeWithCoins (ambient := ambient)
          (chal := challengeSpec plainRoles protocol.toPlain) c)) =
      plainDraw protocol (fun c => QueryImpl.challengeWithCoins (ambient := ambient)
          (chal := challengeSpec oracleRoles protocol) c) := by
  funext c
  change simulateQ _ (liftM ((unifSpec + (ambient + challengeSpec plainRoles
      protocol.toPlain)).query (.inr (.inr c)))) = _
  rw [simulateQ_spec_query]
  change liftComp (plainDraw protocol _ c) _ = _
  refine (plainDraw_map
    (fun {β} (x : OracleComp (ambient + challengeSpec oracleRoles protocol) β) =>
      liftComp x (unifSpec + (ambient + challengeSpec oracleRoles protocol))) protocol _
    c).symm.trans ?_
  congr 1

private theorem routeWithCoins_apply_challenge (protocol : OracleProtocol)
    (c : ChallengeNode plainRoles protocol.toPlain) :
    routeWithCoins ambient protocol (.inr (.inr c)) =
      plainDraw protocol (fun c => QueryImpl.challengeWithCoins (ambient := ambient)
          (chal := challengeSpec oracleRoles protocol) c) c := by
  have h := congrFun (routeWithCoins_challengeWithCoins (ambient := ambient) protocol) c
  refine Eq.trans ?_ h
  change _ = simulateQ _ (liftM ((unifSpec + (ambient + challengeSpec plainRoles
      protocol.toPlain)).query (.inr (.inr c))))
  rw [simulateQ_spec_query]

private theorem routeWithCoins_apply_world (protocol : OracleProtocol) (a : ι) :
    routeWithCoins ambient protocol (.inr (.inl a)) =
      QueryImpl.verifierWithCoins (chal := challengeSpec oracleRoles protocol) a := by
  refine Eq.trans ?_ (routeWithCoins_verifierWithCoins protocol a)
  change _ = simulateQ _ (liftM ((unifSpec + (ambient + challengeSpec plainRoles
      protocol.toPlain)).query (.inr (.inl a))))
  rw [simulateQ_spec_query]

/-- Routing commutes with logging the world queries: the routing sends world queries to world
queries and the other queries to queries outside the world. -/
theorem simulateQ_routeWithCoins_withWorldQueryLog (protocol : OracleProtocol) {α : Type}
    (program : OracleComp (unifSpec + (ambient + challengeSpec plainRoles protocol.toPlain)) α) :
    simulateQ (routeWithCoins ambient protocol) program.withWorldQueryLog =
      (simulateQ (routeWithCoins ambient protocol) program).withWorldQueryLog := by
  unfold OracleComp.withWorldQueryLog
  refine (withQueryLog_simulateQ_project (routeWithCoins ambient protocol)
    (fun l => l.publicQueries.fst) (fun l => l.publicQueries.fst) rfl rfl
    (fun s t => by simp) (fun s t => by simp) ?_ program).symm
  rintro (c | a | c)
  · change (fun z => (z.1, z.2.publicQueries.fst)) <$> (liftM ((unifSpec + (ambient +
      challengeSpec oracleRoles protocol)).query (.inl c)) : OracleComp _ _).withQueryLog = _
    simp [OracleComp.withQueryLog_query]
    rfl
  · rw [routeWithCoins_apply_world]
    change (fun z => (z.1, z.2.publicQueries.fst)) <$> (liftM ((unifSpec + (ambient +
      challengeSpec oracleRoles protocol)).query (.inr (.inl a))) : OracleComp _ _).withQueryLog =
      Functor.map _ (liftM ((unifSpec + (ambient +
      challengeSpec oracleRoles protocol)).query (.inr (.inl a))) : OracleComp _ _)
    simp [OracleComp.withQueryLog_query]
    rfl
  · rw [routeWithCoins_apply_challenge]
    have hF := plainDraw_map
      (fun {β} (x : OracleComp (unifSpec + (ambient + challengeSpec oracleRoles protocol)) β) =>
        (fun z => (z.1, z.2.publicQueries.fst)) <$> x.withQueryLog) protocol
      (fun c => QueryImpl.challengeWithCoins (ambient := ambient)
          (chal := challengeSpec oracleRoles protocol) c) c
    have hG := plainDraw_map
      (fun {β} (x : OracleComp (unifSpec + (ambient + challengeSpec oracleRoles protocol)) β) =>
        (fun r => (r, ([] : List ((t : ι) × ambient.Range t)))) <$> x) protocol
      (fun c => QueryImpl.challengeWithCoins (ambient := ambient)
          (chal := challengeSpec oracleRoles protocol) c) c
    refine hF.symm.trans (Eq.trans ?_ hG)
    congr 1
    funext c
    change (fun z => (z.1, z.2.publicQueries.fst)) <$> (liftM ((unifSpec + (ambient +
      challengeSpec oracleRoles protocol)).query (.inr (.inr c))) : OracleComp _ _).withQueryLog =
      Functor.map _ (liftM ((unifSpec + (ambient +
      challengeSpec oracleRoles protocol)).query (.inr (.inr c))) : OracleComp _ _)
    simp [OracleComp.withQueryLog_query]
    rfl

/-- Routing a program that queries only the coins and the world leaves it unchanged. -/
theorem simulateQ_routeWithCoins_liftComp (protocol : OracleProtocol) {α : Type}
    (program : OracleComp (unifSpec + ambient) α) :
    simulateQ (routeWithCoins ambient protocol)
        (liftComp program (unifSpec + (ambient + challengeSpec plainRoles protocol.toPlain))) =
      liftComp program (unifSpec + (ambient + challengeSpec oracleRoles protocol)) := by
  rw [liftComp_def, liftComp_def, ← QueryImpl.simulateQ_compose]
  congr 1
  ext q
  rcases q with c | a
  · change simulateQ _ (liftM ((unifSpec + (ambient + challengeSpec plainRoles
      protocol.toPlain)).query (.inl c))) = _
    rw [simulateQ_spec_query]
    rfl
  · change simulateQ _ (liftM ((unifSpec + (ambient + challengeSpec plainRoles
      protocol.toPlain)).query (.inr (.inl a)))) = _
    rw [simulateQ_spec_query, routeWithCoins_apply_world]
    rfl

/-- The routed logged interaction of a plain prover draws each challenge with `plainDraw`. -/
private theorem simulateQ_routeWithCoins_interaction (protocol : OracleProtocol)
    {ProverOut : Transcript protocol.toPlain → Type}
    (prover : ProverStrategy (unifSpec + ambient) protocol.toPlain ProverOut) :
    simulateQ (routeWithCoins ambient protocol)
        (OracleComp.withWorldQueryLog (Interaction.TwoParty.Lens.run protocol.toPlain
          (prover.simulate QueryImpl.proverWithCoins)
          (sampler plainRoles protocol.toPlain QueryImpl.challengeWithCoins))) =
      OracleComp.withWorldQueryLog (Interaction.TwoParty.Lens.run protocol.toPlain
          (prover.simulate QueryImpl.proverWithCoins)
          (sampler plainRoles protocol.toPlain
            (plainDraw protocol QueryImpl.challengeWithCoins))) := by
  have himpl : (⟨fun q => simulateQ (routeWithCoins ambient protocol)
      (QueryImpl.proverWithCoins (chal := challengeSpec plainRoles protocol.toPlain) q)⟩ :
        QueryImpl (unifSpec + ambient)
          (OracleComp (unifSpec + (ambient + challengeSpec oracleRoles protocol)))) =
      QueryImpl.proverWithCoins (chal := challengeSpec oracleRoles protocol) := by
    ext q
    exact routeWithCoins_proverWithCoins protocol q
  rw [simulateQ_routeWithCoins_withWorldQueryLog, simulateQ_run_simulate_sampler, himpl]
  congr 3
  exact routeWithCoins_challengeWithCoins protocol

/-- The routed logged interaction of `focalToPlain prover`, with its transcript read as an oracle
transcript, is the logged interaction of `prover`. -/
private theorem interaction_focalToPlain (protocol : OracleProtocol)
    {ProverOut : OracleTranscript protocol → Type}
    (prover : OracleProverStrategy (unifSpec + ambient) protocol ProverOut) :
    (fun x => (⟨protocol.ofPlainTranscript x.1.1, x.1.2.1, x.1.2.2⟩, x.2)) <$>
        simulateQ (routeWithCoins ambient protocol)
          (OracleComp.withWorldQueryLog (Interaction.TwoParty.Lens.run protocol.toPlain
            (Generic.ProverStrategy.simulate QueryImpl.proverWithCoins
              (protocol.focalToPlain prover))
            (sampler plainRoles protocol.toPlain QueryImpl.challengeWithCoins))) =
      OracleComp.withWorldQueryLog (Interaction.TwoParty.Lens.run protocol
          (prover.simulate QueryImpl.proverWithCoins)
          (sampler oracleRoles protocol QueryImpl.challengeWithCoins)) := by
  rw [simulateQ_routeWithCoins_interaction, simulate_focalToPlain]
  have hrun := run_focalToPlain protocol
    (Generic.ProverStrategy.simulate QueryImpl.proverWithCoins prover)
    (fun c => QueryImpl.challengeWithCoins (ambient := ambient)
      (chal := challengeSpec oracleRoles protocol) c) pure
  rw [_root_.bind_pure, LawfulMonad.bind_pure_comp] at hrun
  rw [← hrun]
  unfold OracleComp.withWorldQueryLog
  rw [OracleComp.withQueryLog_map, Functor.map_map, Functor.map_map]

/-- The oracle prover that plays a plain prover, with its output read at the full transcript. -/
private def proverOfPlain (protocol : OracleProtocol) {ι' : Type} {spec : OracleSpec ι'}
    {ProverOut : OracleTranscript protocol → Type}
    (prover : ProverStrategy spec protocol.toPlain
      (fun tr => ProverOut (protocol.ofPlainTranscript tr))) :
    OracleProverStrategy spec protocol ProverOut :=
  Strategy.mapOutput
    (fun tr out => cast (congrArg ProverOut (protocol.ofPlainTranscript_toPlainTranscript tr)) out)
    (protocol.focalOfPlain prover)

/-- The routed logged interaction of a plain prover, with its transcript read as an oracle
transcript, is the logged interaction of `proverOfPlain`. -/
private theorem interaction_proverOfPlain (protocol : OracleProtocol)
    {ProverOut : OracleTranscript protocol → Type}
    (prover : ProverStrategy (unifSpec + ambient) protocol.toPlain
      (fun tr => ProverOut (protocol.ofPlainTranscript tr))) :
    (fun x => (⟨protocol.ofPlainTranscript x.1.1, x.1.2.1, x.1.2.2⟩, x.2)) <$>
        simulateQ (routeWithCoins ambient protocol)
          (OracleComp.withWorldQueryLog (Interaction.TwoParty.Lens.run protocol.toPlain
            (prover.simulate QueryImpl.proverWithCoins)
            (sampler plainRoles protocol.toPlain QueryImpl.challengeWithCoins))) =
      OracleComp.withWorldQueryLog (Interaction.TwoParty.Lens.run protocol
          ((proverOfPlain protocol prover).simulate QueryImpl.proverWithCoins)
          (sampler oracleRoles protocol QueryImpl.challengeWithCoins)) := by
  rw [simulateQ_routeWithCoins_interaction, proverOfPlain,
    Generic.ProverStrategy.simulate_mapOutput, simulate_focalOfPlain, run_mapOutput_focal]
  have hrun := run_focalOfPlain protocol
    (Generic.ProverStrategy.simulate QueryImpl.proverWithCoins prover)
    (fun c => QueryImpl.challengeWithCoins (ambient := ambient)
      (chal := challengeSpec oracleRoles protocol) c) pure
  rw [_root_.bind_pure, LawfulMonad.bind_pure_comp] at hrun
  rw [← hrun]
  unfold OracleComp.withWorldQueryLog
  rw [OracleComp.withQueryLog_map, OracleComp.withQueryLog_map, Functor.map_map, Functor.map_map,
    Functor.map_map]
  congr 1
  funext z
  congr 1
  exact sigma_mk_cast (F := ProverOut) (protocol.ofPlainTranscript_toPlainTranscript z.1.1)
    z.1.2.1 z.1.2.2

end OracleProtocol

namespace Extractor

variable {ι : Type} {ambient : OracleSpec.{0, 0} ι} {protocol : OracleProtocol}
  {ProverOut WitOut : OracleTranscript protocol → Type}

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

/-- A straight-line oracle extractor read on plain transcripts of `protocol.toPlain`. -/
def OracleStraightLine.toPlain {StmtIn WitIn : Type}
    (E : OracleStraightLine ambient protocol StmtIn WitIn WitOut) :
    StraightLine ambient protocol.toPlain StmtIn WitIn
      (fun tr => WitOut (protocol.ofPlainTranscript tr)) :=
  fun stmt tr out => E stmt (protocol.ofPlainTranscript tr) out

/-- The oracle extractor that runs a plain extractor on the plain transcript. -/
private def OracleStraightLine.ofPlain {StmtIn WitIn : Type}
    (E : StraightLine ambient protocol.toPlain StmtIn WitIn
      (fun tr => WitOut (protocol.ofPlainTranscript tr))) :
    OracleStraightLine ambient protocol StmtIn WitIn WitOut :=
  fun stmt tr out => E stmt (protocol.toPlainTranscript tr)
    (cast (congrArg WitOut (protocol.ofPlainTranscript_toPlainTranscript tr).symm) out)

private theorem OracleStraightLine.toPlain_ofPlain {StmtIn WitIn : Type}
    (E : StraightLine ambient protocol.toPlain StmtIn WitIn
      (fun tr => WitOut (protocol.ofPlainTranscript tr))) :
    (OracleStraightLine.ofPlain E).toPlain = E := by
  have key : ∀ (stmt : StmtIn) (a b : Transcript protocol.toPlain) (_ : a = b)
      (x : WitOut (protocol.ofPlainTranscript a))
      (hx : WitOut (protocol.ofPlainTranscript a) = WitOut (protocol.ofPlainTranscript b)),
      E stmt b (cast hx x) = E stmt a x := by
    intro stmt a b h
    subst h
    intro x hx
    rfl
  funext stmt tr out
  exact key stmt tr _ (protocol.toPlainTranscript_ofPlainTranscript tr).symm out _

/-- Every straight-line extractor of `protocol.toPlain` whose output witness type is read at the
oracle transcript is the translation of a straight-line oracle extractor. -/
theorem OracleStraightLine.toPlain_surjective {StmtIn WitIn : Type} :
    Function.Surjective (OracleStraightLine.toPlain (ambient := ambient) (protocol := protocol)
      (StmtIn := StmtIn) (WitIn := WitIn) (WitOut := WitOut)) :=
  fun E => ⟨OracleStraightLine.ofPlain E, OracleStraightLine.toPlain_ofPlain E⟩

end Extractor

open OracleProtocol

namespace OracleVerifier

variable {ι : Type} {ambient : OracleSpec.{0, 0} ι} {protocol : OracleProtocol}
  {StmtIn StmtOut : Type} {inputOracles outputOracles : OracleBundle}
  {ProverOut WitOut : OracleTranscript protocol → Type} {WitIn : Type}

/-- Lifting the world queries of an oracle verifier commutes with `toPlain`. -/
theorem toPlain_liftWorld {κ : Type} {verifierSpec : OracleSpec.{0, 0} κ}
    (V : OracleVerifier verifierSpec protocol StmtIn StmtOut inputOracles outputOracles)
    (embedding : verifierSpec ⊂ₒ ambient) :
    (V.liftWorld embedding).toPlain = V.toPlain.liftWorld embedding := by
  unfold OracleVerifier.toPlain Verifier.liftWorld
  congr 1
  funext stmt tr
  simp only [decisionOn, verifyWith_liftWorld, OptionT.run_mk, liftComp_map]
  rfl

/-- The logged decision of `V` on a transcript answers the bundle queries from the data and logs
the world queries. -/
private theorem run_withLogging_decisionOn {ι' : Type} {spec : OracleSpec ι'}
    (V : OracleVerifier ambient protocol StmtIn StmtOut inputOracles outputOracles)
    (impl : QueryImpl ambient (OracleComp spec))
    (stmt : StmtIn × inputOracles.Data) (tr : OracleTranscript protocol) :
    (simulateQ impl.withLogging (V.decisionOn stmt tr)).run =
      (fun y => (y.1.map fun t => (t, (V.outputMap stmt.1 (toView protocol tr)).f
          (stmt.2, viewMessages protocol tr)), y.2)) <$>
        (simulateQ (QueryImpl.addLift impl.withLogging
          ((pathBundle inputOracles protocol (toView protocol tr).path).answer
            (stmt.2, viewMessages protocol tr)) :
            QueryImpl _ (WriterT (QueryLog ambient) (OracleComp spec)))
          (V.verify stmt.1 (toView protocol tr)).run).run := by
  rw [decisionOn, simulateQ_map, WriterT.run_map, simulateQ_verifyWith]

/-- If the routed logged interaction of `plainProver` is the logged interaction of `prover`, then
the routed plain extraction game, with outcomes read as oracle outcomes, is the oracle extraction
game. -/
private theorem map_simulateQ_extractionGame_toPlain
    (V : OracleVerifier ambient protocol StmtIn StmtOut inputOracles outputOracles)
    (readOut : Extractor.OutputReader (roles := oracleRoles) (ProverOut := ProverOut)
      (WitOut := WitOut) (StmtOut := OracleVerifier.Output StmtOut outputOracles))
    (E : Extractor.OracleStraightLine ambient protocol (StmtIn × inputOracles.Data) WitIn WitOut)
    (stmt : StmtIn × inputOracles.Data)
    (plainProver : ProverStrategy (unifSpec + ambient) protocol.toPlain
      (fun tr => ProverOut (protocol.ofPlainTranscript tr)))
    (prover : OracleProverStrategy (unifSpec + ambient) protocol ProverOut)
    (hprover : (fun x => (⟨protocol.ofPlainTranscript x.1.1, x.1.2.1, x.1.2.2⟩, x.2)) <$>
        simulateQ (routeWithCoins ambient protocol)
          (OracleComp.withWorldQueryLog (Interaction.TwoParty.Lens.run protocol.toPlain
            (Generic.ProverStrategy.simulate QueryImpl.proverWithCoins plainProver)
            (sampler plainRoles protocol.toPlain QueryImpl.challengeWithCoins))) =
      OracleComp.withWorldQueryLog (Interaction.TwoParty.Lens.run protocol
          (Generic.ProverStrategy.simulate QueryImpl.proverWithCoins prover)
          (sampler oracleRoles protocol QueryImpl.challengeWithCoins))) :
    (fun z => (protocol.ofPlainOutcome z.1, z.2)) <$>
        simulateQ (routeWithCoins ambient protocol)
          (Interactive.extractionGame V.toPlain
            (WitOut := fun tr => WitOut (protocol.ofPlainTranscript tr))
            (fun obs t h => readOut (protocol.ofPlainOutcome obs) t h) E.toPlain stmt
            plainProver) =
      V.extractionGame readOut E stmt prover := by
  rw [OracleVerifier.extractionGame, runWithAmbientLog_eq, ← hprover]
  simp only [Interactive.extractionGame, Verifier.runWithLog, Verifier.liftWorld_self,
    OracleVerifier.liftWorld_self, bind_assoc, simulateQ_bind, _root_.map_bind, bind_map_left]
  refine bind_congr fun x => ?_
  have himpl : (⟨fun q => simulateQ (routeWithCoins ambient protocol)
      (QueryImpl.verifierWithCoins (chal := challengeSpec plainRoles protocol.toPlain) q)⟩ :
        QueryImpl ambient
          (OracleComp (unifSpec + (ambient + challengeSpec oracleRoles protocol)))) =
      QueryImpl.verifierWithCoins := by
    ext q
    exact routeWithCoins_verifierWithCoins protocol q
  rw [simulateQ_run_withLogging, himpl, toPlain_verify, run_withLogging_decisionOn,
    bind_map_left]
  refine bind_congr fun y => ?_
  rcases x with ⟨⟨tr, out, ⟨⟩⟩, proveLog⟩
  rcases y with ⟨verdict, verifyLog⟩
  cases verdict with
  | none =>
    simp [ofPlainOutcome, Extractor.OracleStraightLine.toPlain]
  | some t =>
    simp only [ofPlainOutcome, Extractor.OracleStraightLine.toPlain, QueryImpl.addLift_def,
      Option.map_some, simulateQ_pure, liftComp_eq_liftM, simulateQ_map, Functor.map_map,
      LawfulMonad.pure_bind]
    generalize readOut _ _ _ = r
    cases r with
    | none => rfl
    | some w => exact congrArg (Functor.map _) (simulateQ_routeWithCoins_liftComp protocol _)

/-- `map_simulateQ_extractionGame_toPlain` for a verifier whose world queries are lifted along an
inclusion. -/
private theorem map_simulateQ_extractionGame_toPlain_embedding {κ : Type}
    {verifierSpec : OracleSpec.{0, 0} κ}
    (V : OracleVerifier verifierSpec protocol StmtIn StmtOut inputOracles outputOracles)
    (readOut : Extractor.OutputReader (roles := oracleRoles) (ProverOut := ProverOut)
      (WitOut := WitOut) (StmtOut := OracleVerifier.Output StmtOut outputOracles))
    (E : Extractor.OracleStraightLine ambient protocol (StmtIn × inputOracles.Data) WitIn WitOut)
    (stmt : StmtIn × inputOracles.Data)
    (plainProver : ProverStrategy (unifSpec + ambient) protocol.toPlain
      (fun tr => ProverOut (protocol.ofPlainTranscript tr)))
    (prover : OracleProverStrategy (unifSpec + ambient) protocol ProverOut)
    (hprover : (fun x => (⟨protocol.ofPlainTranscript x.1.1, x.1.2.1, x.1.2.2⟩, x.2)) <$>
        simulateQ (routeWithCoins ambient protocol)
          (OracleComp.withWorldQueryLog (Interaction.TwoParty.Lens.run protocol.toPlain
            (Generic.ProverStrategy.simulate QueryImpl.proverWithCoins plainProver)
            (sampler plainRoles protocol.toPlain QueryImpl.challengeWithCoins))) =
      OracleComp.withWorldQueryLog (Interaction.TwoParty.Lens.run protocol
          (Generic.ProverStrategy.simulate QueryImpl.proverWithCoins prover)
          (sampler oracleRoles protocol QueryImpl.challengeWithCoins)))
    (embedding : verifierSpec ⊂ₒ ambient) :
    (fun z => (protocol.ofPlainOutcome z.1, z.2)) <$>
        simulateQ (routeWithCoins ambient protocol)
          (Interactive.extractionGame V.toPlain
            (WitOut := fun tr => WitOut (protocol.ofPlainTranscript tr))
            (fun obs t h => readOut (protocol.ofPlainOutcome obs) t h) E.toPlain stmt
            plainProver embedding) =
      V.extractionGame readOut E stmt prover embedding := by
  have h := map_simulateQ_extractionGame_toPlain (V.liftWorld embedding) readOut E stmt
    plainProver prover hprover
  simpa only [Interactive.extractionGame, OracleVerifier.extractionGame,
    OracleVerifier.liftWorld_self, Verifier.liftWorld_self, toPlain_liftWorld] using h

/-- The measure form of `map_simulateQ_extractionGame_toPlain_embedding`: the plain game under the
routed oracle gives each preimage of a set of oracle outcomes the probability that the oracle game
gives the set. -/
private theorem evalDist_extractionGame_toPlain_apply {κ : Type}
    {verifierSpec : OracleSpec.{0, 0} κ}
    (V : OracleVerifier verifierSpec protocol StmtIn StmtOut inputOracles outputOracles)
    (oracle : StatefulOracle unifSpec (ambient + challengeSpec oracleRoles protocol))
    (readOut : Extractor.OutputReader (roles := oracleRoles) (ProverOut := ProverOut)
      (WitOut := WitOut) (StmtOut := OracleVerifier.Output StmtOut outputOracles))
    (E : Extractor.OracleStraightLine ambient protocol (StmtIn × inputOracles.Data) WitIn WitOut)
    (stmt : StmtIn × inputOracles.Data)
    (plainProver : ProverStrategy (unifSpec + ambient) protocol.toPlain
      (fun tr => ProverOut (protocol.ofPlainTranscript tr)))
    (prover : OracleProverStrategy (unifSpec + ambient) protocol ProverOut)
    (hprover : (fun x => (⟨protocol.ofPlainTranscript x.1.1, x.1.2.1, x.1.2.2⟩, x.2)) <$>
        simulateQ (routeWithCoins ambient protocol)
          (OracleComp.withWorldQueryLog (Interaction.TwoParty.Lens.run protocol.toPlain
            (Generic.ProverStrategy.simulate QueryImpl.proverWithCoins plainProver)
            (sampler plainRoles protocol.toPlain QueryImpl.challengeWithCoins))) =
      OracleComp.withWorldQueryLog (Interaction.TwoParty.Lens.run protocol
          (Generic.ProverStrategy.simulate QueryImpl.proverWithCoins prover)
          (sampler oracleRoles protocol QueryImpl.challengeWithCoins)))
    (embedding : verifierSpec ⊂ₒ ambient)
    (S : Set (Outcome oracleRoles protocol ProverOut (Output StmtOut outputOracles) ×
      Option WitIn)) :
    letI : MeasurableSpace (Outcome plainRoles protocol.toPlain
      (fun tr => ProverOut (protocol.ofPlainTranscript tr)) (Output StmtOut outputOracles) ×
        Option WitIn) := ⊤
    letI : MeasurableSpace (Outcome oracleRoles protocol ProverOut
      (Output StmtOut outputOracles) × Option WitIn) := ⊤
    𝒟[(oracle.route (routeChallenges ambient protocol)).experiment
        (Interactive.extractionGame V.toPlain
          (WitOut := fun tr => WitOut (protocol.ofPlainTranscript tr))
          (fun obs t h => readOut (protocol.ofPlainOutcome obs) t h) E.toPlain stmt plainProver
          embedding)] ((fun z => (protocol.ofPlainOutcome z.1, z.2)) ⁻¹' S) =
      𝒟[oracle.experiment (V.extractionGame readOut E stmt prover embedding)] S := by
  let : MeasurableSpace (Outcome plainRoles protocol.toPlain
      (fun tr => ProverOut (protocol.ofPlainTranscript tr)) (Output StmtOut outputOracles) ×
        Option WitIn) := ⊤
  let : MeasurableSpace (Outcome oracleRoles protocol ProverOut
      (Output StmtOut outputOracles) × Option WitIn) := ⊤
  rw [← map_simulateQ_extractionGame_toPlain_embedding V readOut E stmt plainProver prover
    hprover embedding, StatefulOracle.experiment_map, experiment_simulateQ_routeWithCoins,
    evalDist_map _ measurable_from_top, Measure.map_apply measurable_from_top
      (MeasurableSpace.measurableSet_top)]

/-- The classical extraction game of an oracle prover `prover` against `V` gives each set `S` of
oracle outcomes and extracted witnesses the probability that the plain extraction game of
`focalToPlain prover` against `V.toPlain` gives the plain outcomes whose oracle reading lies in
`S`. The plain game draws its challenges from `oracle.route (routeChallenges ambient protocol)`.
-/
theorem evalDist_extractionGame_focalToPlain {κ : Type}
    {verifierSpec : OracleSpec.{0, 0} κ}
    (V : OracleVerifier verifierSpec protocol StmtIn StmtOut inputOracles outputOracles)
    (oracle : StatefulOracle unifSpec (ambient + challengeSpec oracleRoles protocol))
    (readOut : Extractor.OutputReader (roles := oracleRoles) (ProverOut := ProverOut)
      (WitOut := WitOut) (StmtOut := OracleVerifier.Output StmtOut outputOracles))
    (E : Extractor.OracleStraightLine ambient protocol (StmtIn × inputOracles.Data) WitIn WitOut)
    (stmt : StmtIn × inputOracles.Data)
    (prover : OracleProverStrategy (unifSpec + ambient) protocol ProverOut)
    (embedding : verifierSpec ⊂ₒ ambient)
    (S : Set (Outcome oracleRoles protocol ProverOut (Output StmtOut outputOracles) ×
      Option WitIn)) :
    letI : MeasurableSpace (Outcome plainRoles protocol.toPlain
      (fun tr => ProverOut (protocol.ofPlainTranscript tr)) (Output StmtOut outputOracles) ×
        Option WitIn) := ⊤
    letI : MeasurableSpace (Outcome oracleRoles protocol ProverOut
      (Output StmtOut outputOracles) × Option WitIn) := ⊤
    𝒟[(oracle.route (routeChallenges ambient protocol)).experiment
        (Interactive.extractionGame V.toPlain
          (WitOut := fun tr => WitOut (protocol.ofPlainTranscript tr))
          (fun obs t h => readOut (protocol.ofPlainOutcome obs) t h) E.toPlain stmt
          (protocol.focalToPlain prover) embedding)]
        ((fun z => (protocol.ofPlainOutcome z.1, z.2)) ⁻¹' S) =
      𝒟[oracle.experiment (V.extractionGame readOut E stmt prover embedding)] S :=
  evalDist_extractionGame_toPlain_apply V oracle readOut E stmt _ prover
    (interaction_focalToPlain protocol prover) embedding S

/-- For every plain prover against `V.toPlain` there is an oracle prover against `V` whose
classical extraction game gives each set `S` of oracle outcomes and extracted witnesses the
probability that the plain extraction game gives the plain outcomes whose oracle reading lies in
`S`. The plain game draws its challenges from `oracle.route (routeChallenges ambient protocol)`.
-/
theorem exists_evalDist_extractionGame_toPlain {κ : Type}
    {verifierSpec : OracleSpec.{0, 0} κ}
    (V : OracleVerifier verifierSpec protocol StmtIn StmtOut inputOracles outputOracles)
    (oracle : StatefulOracle unifSpec (ambient + challengeSpec oracleRoles protocol))
    (readOut : Extractor.OutputReader (roles := oracleRoles) (ProverOut := ProverOut)
      (WitOut := WitOut) (StmtOut := OracleVerifier.Output StmtOut outputOracles))
    (E : Extractor.OracleStraightLine ambient protocol (StmtIn × inputOracles.Data) WitIn WitOut)
    (stmt : StmtIn × inputOracles.Data)
    (plainProver : ProverStrategy (unifSpec + ambient) protocol.toPlain
      (fun tr => ProverOut (protocol.ofPlainTranscript tr)))
    (embedding : verifierSpec ⊂ₒ ambient) :
    ∃ prover : OracleProverStrategy (unifSpec + ambient) protocol ProverOut,
      ∀ S : Set (Outcome oracleRoles protocol ProverOut (Output StmtOut outputOracles) ×
        Option WitIn),
      letI : MeasurableSpace (Outcome plainRoles protocol.toPlain
        (fun tr => ProverOut (protocol.ofPlainTranscript tr)) (Output StmtOut outputOracles) ×
          Option WitIn) := ⊤
      letI : MeasurableSpace (Outcome oracleRoles protocol ProverOut
        (Output StmtOut outputOracles) × Option WitIn) := ⊤
      𝒟[(oracle.route (routeChallenges ambient protocol)).experiment
          (Interactive.extractionGame V.toPlain
            (WitOut := fun tr => WitOut (protocol.ofPlainTranscript tr))
            (fun obs t h => readOut (protocol.ofPlainOutcome obs) t h) E.toPlain stmt
            plainProver embedding)]
          ((fun z => (protocol.ofPlainOutcome z.1, z.2)) ⁻¹' S) =
        𝒟[oracle.experiment (V.extractionGame readOut E stmt prover embedding)] S :=
  ⟨proverOfPlain protocol plainProver, evalDist_extractionGame_toPlain_apply V oracle readOut E
    stmt plainProver _ (interaction_proverOfPlain protocol plainProver) embedding⟩

end OracleVerifier

end Interactive
