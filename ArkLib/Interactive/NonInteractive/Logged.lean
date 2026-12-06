/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ArkLib Contributors
-/
module

public import ArkLib.Interactive.NonInteractive.Security

/-!
# Logging a one-message adversary

The adaptive prover's public log contains the chooser, message and output queries in that order.
-/

@[expose] public section

namespace Interactive

open PFunctor FreeM Interaction.TwoParty.Lens OracleSpec OracleComp

variable {ι StmtIn P α : Type} {world : OracleSpec ι} {StmtOut : P → Type}
  {ProverOut WitOut : Generic.Transcript plainRoles (Protocol.narg P) → Type} {WitIn : StmtIn →
      Type}

private def send (p : Generic.Prover plainRoles (unifSpec + world) (Protocol.narg P) ProverOut) :
    OracleComp (unifSpec + world) ((path : P) × ProverOut ⟨path, ()⟩) := do
  let ⟨proof, finish⟩ ← p
  return ⟨proof, ← finish⟩

private theorem nargRun (p : Generic.Prover plainRoles (unifSpec + world) (Protocol.narg P)
    ProverOut) :
    run (Protocol.narg P) (p.simulate QueryImpl.proverWithCoins)
        (sampler plainRoles _ QueryImpl.challengeWithCoins) =
      simulateQ QueryImpl.proverWithCoins
        ((fun z => (⟨⟨z.1, ()⟩, z.2, ()⟩ :
          (tr : Generic.Transcript plainRoles (Protocol.narg P)) × ProverOut tr × Unit)) <$> send p)
            := by
  conv_lhs => rw [← _root_.bind_pure (run _ _ _)]
  simp only [Protocol.narg, Protocol.message]
  erw [run_sampler_sender (roles := plainRoles) (a := PlainPos.message P)
    (next := fun _ => Protocol.done) (ProverOut := ProverOut) rfl]
  let spec := unifSpec + (world + challengeSpec plainRoles (Protocol.narg P))
  change (((fun v => (⟨v.1, simulateQ QueryImpl.proverWithCoins v.2⟩ :
    (proof : P) × OracleComp spec (ProverOut ⟨proof, ()⟩))) <$>
    simulateQ QueryImpl.proverWithCoins p) >>= _) = _
  erw [bind_map_left]
  simp only [send, _root_.map_bind, simulateQ_bind]
  apply bind_congr
  rintro ⟨a, finish⟩
  rw [Interaction.TwoParty.Lens.run_pure]
  simp only [map_eq_pure_bind, simulateQ_bind, simulateQ_pure, bind_assoc, LawfulMonad.pure_bind]
  rfl

private theorem proverLog {κ : Type} {chal : OracleSpec κ} (p : OracleComp (unifSpec + world) α) :
    (simulateQ (QueryImpl.proverWithCoins (chal := chal)) p).withWorldQueryLog =
      simulateQ QueryImpl.proverWithCoins
        ((fun z => (z.1, z.2.publicQueries)) <$> p.withQueryLog) := by
  apply withQueryLog_simulateQ_project QueryImpl.proverWithCoins
    QueryLog.publicQueries (fun z => z.publicQueries.fst) rfl rfl
    (by intros; apply QueryLog.snd_append)
    (by intros; simp only [QueryLog.publicQueries, QueryLog.snd_append, QueryLog.fst_append])
  rintro (q | q) <;>
    simp [QueryImpl.proverWithCoins, QueryImpl.restrictLeft_apply,
      withQueryLog_query, QueryLog.publicQueries, QueryLog.fst, QueryLog.snd]

private theorem logged_decision {κ : Type} {chal : OracleSpec κ} (p : OracleComp world α) :
    (simulateQ (QueryImpl.verifierWithCoins (chal := chal)).withLogging p).run =
      simulateQ QueryImpl.proverWithCoins (liftComp p.withQueryLog (unifSpec + world)) := by
  rw [← subst_map_pathLogResult_withPath, subst_eq_simulateQ, map_pathLogResult_withPath]
  exact (QueryImpl.simulateQ_liftComp_right_eq_of_apply
    QueryImpl.proverWithCoins QueryImpl.verifierWithCoins (fun _ => rfl) _).symm

namespace NARG

local notation "compiledProtocol" => Protocol.narg P
local notation "RunOutcome" => Outcome plainRoles compiledProtocol ProverOut (fun path => StmtOut
    (Protocol.narg.pathEquiv path))

/-- Run and log the flattened prover and the verifier's decision. If the verifier accepts and
the output reader returns a witness, pass that witness and the public query logs to the extractor.
Return the statement, outcome and optional extracted witness. -/
def extractionProgram (V : NARG.Verifier world StmtIn P StmtOut)
    (reader : StmtIn → Extractor.OutputReader (protocol := compiledProtocol) (ProverOut :=
      ProverOut)
      (WitOut := WitOut)
      (StmtOut := fun path => StmtOut (Protocol.narg.pathEquiv path)))
    (E : Extractor.StraightLine world compiledProtocol WitIn WitOut)
    (adv : AdaptiveProver world StmtIn compiledProtocol ProverOut) :
    OracleComp (unifSpec + world) ((stmt : StmtIn) × RunOutcome × Option (WitIn stmt)) := do
  let (z, log) ← adv.nargProgram.withQueryLog
  let tr : Generic.Transcript plainRoles compiledProtocol := ⟨z.2.1, ()⟩
  let (verdict, decision) ← liftComp (V.decide z.1 tr.path (toPlainView _ tr)).run.withQueryLog
    (unifSpec + world)
  let obs : RunOutcome := ⟨tr, z.2.2, verdict⟩
  let wit ← match h : obs.2.2 with
    | none => pure none
    | some t => (reader z.1 obs t h).elim (pure none) fun out =>
        (E z.1 tr out log.publicQueries decision).run
  pure ⟨z.1, obs, wit⟩

private theorem nargProgram_eq (adv : AdaptiveProver world StmtIn compiledProtocol ProverOut) :
    adv.nargProgram = (do
      let (stmt, state) ← adv.choose
      Prod.mk stmt <$> send (adv.prover stmt state)) := by
  apply bind_congr
  rintro ⟨stmt, state⟩
  simp only [send, _root_.map_bind]
  apply bind_congr
  rintro ⟨proof, finish⟩
  simp only [_root_.map_bind, LawfulApplicative.map_pure]

/-- The one-message adaptive extraction game equals the flattened program with its private
coin and world queries routed to the game's interface. -/
theorem adaptiveExtractionGame_eq (V : NARG.Verifier world StmtIn P StmtOut)
    (reader : StmtIn → Extractor.OutputReader (protocol := compiledProtocol) (ProverOut :=
      ProverOut)
      (WitOut := WitOut)
      (StmtOut := fun path => StmtOut (Protocol.narg.pathEquiv path)))
    (E : Extractor.StraightLine world compiledProtocol WitIn WitOut)
    (adv : AdaptiveProver world StmtIn compiledProtocol ProverOut) :
    V.adaptiveExtractionGame reader E adv =
      simulateQ QueryImpl.proverWithCoins (extractionProgram V reader E adv) := by
  unfold Interactive.Verifier.adaptiveExtractionGame extractionProgram
  rw [proverLog, nargProgram_eq, withQueryLog_bind]
  simp only [simulateQ_map, bind_map_left, simulateQ_bind, bind_assoc]
  apply bind_congr
  rintro ⟨⟨stmt, state⟩, chooseLog⟩
  simp only [Interactive.extractionGame, Interactive.Verifier.liftWorld_self,
    Interactive.Verifier.runWithLog, nargRun]
  rw [proverLog]
  simp only [withQueryLog_map, logged_decision,
    simulateQ_map, _root_.map_bind, bind_map_left, bind_assoc,
    Functor.map_map]
  apply bind_congr
  rintro ⟨⟨proof, out⟩, proveLog⟩
  dsimp only [Function.comp_apply, Prod.map, id_eq]
  apply bind_congr
  rintro ⟨v, log⟩
  cases v with
  | none => rfl
  | some t =>
    simp only [simulateQ_pure, LawfulMonad.pure_bind, simulateQ_bind,
      QueryLog.publicQueries, QueryLog.snd_append]
    cases reader stmt ⟨⟨proof, ()⟩, out, some t⟩ t rfl with
    | none => rfl
    | some w =>
      simp only [Option.elim_some, map_eq_pure_bind]
      congr 1
      rw [liftComp_def]
      congr 1
      ext q
      cases q <;> rfl

/-- The one-message adaptive run chooses its statement, proof and payload before the decision. -/
theorem adaptiveRun_eq (V : NARG.Verifier world StmtIn P StmtOut) (adv : AdaptiveProver world StmtIn
    compiledProtocol ProverOut) :
    V.adaptiveRun adv = simulateQ QueryImpl.proverWithCoins (do
      let (stmt, ⟨p, out⟩) ← adv.nargProgram
      let tr : Generic.Transcript plainRoles compiledProtocol := ⟨p, ()⟩
      let v ← liftComp (V.decide stmt tr.path (toPlainView _ tr)).run (unifSpec + world)
      pure (stmt, (⟨tr, out, v⟩ : RunOutcome))) := by
  unfold Interactive.Verifier.adaptiveRun AdaptiveProver.nargProgram
  simp only [NARG.Verifier.runWithCoins_eq, simulateQ_bind, bind_assoc]
  apply bind_congr
  rintro ⟨stmt, st⟩
  simp only [_root_.map_bind]
  apply bind_congr
  rintro ⟨p, finish⟩
  simp only [simulateQ_bind, _root_.map_bind, bind_assoc, simulateQ_pure,
    LawfulMonad.pure_bind, LawfulApplicative.map_pure]

end NARG

end Interactive
