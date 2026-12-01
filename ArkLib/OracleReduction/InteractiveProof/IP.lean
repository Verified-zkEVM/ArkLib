/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuxi Zheng, Chung Thai Nguyen, Michele Orrù
-/
module

public import ArkLib.OracleReduction.Security.Basic
public import ArkLib.Security.PrivateCoins
public import VCVio.OracleComp.SimSemantics.StateT.Measure

/-!
# Honest public-coin interactive protocols

The prover supplies input and round algorithms. The verifier decides whether to accept the
statement and transcript. The interface reuses the existing round executor and supplies
compatibility adapters for reduction-based security predicates and proofs.

## Main definitions

* `InteractiveProtocol` pairs a prover and verifier over shared oracles and private uniform coins.
* `InteractiveProtocol.completeness` takes a handler for the shared oracles.
* `InteractiveProtocol.Core` uses the full oracle interface supplied to it.
* `Reduction.mapOracles` routes the ambient queries of a reduction.

## Main results

* `InteractiveProtocol.Core.toReduction_completeness_iff` relates protocol and reduction
  completeness.
* `Reduction.mapOracles_completeness_iff` transports completeness across compatible handlers.

## References

* [Chiesa, A. and Orrù, M., *A Fiat–Shamir Transformation From Duplex Sponges*][CO25]
-/

@[expose] public section

open OracleComp OracleSpec ProtocolSpec
open scoped NNReal

/-- An honest interactive prover with an input statement and witness, and no terminal output. -/
structure InteractiveProver {ι : Type} (oSpec : OracleSpec ι)
    (Statement Witness : Type) {n : ℕ} (pSpec : ProtocolSpec n) extends
    ProverRound oSpec pSpec, ProverInput Statement Witness (PrvState 0)

/-- A public-coin verifier's decision algorithm.
Random verifier messages are supplied in the transcript. -/
structure InteractiveVerifier {ι : Type} (oSpec : OracleSpec ι)
    (Statement : Type) {n : ℕ} (pSpec : ProtocolSpec n) where
  verify : Statement → pSpec.FullTranscript → OracleComp oSpec Bool

/-- A public-coin protocol over the full oracle specification supplied to both algorithms. -/
structure InteractiveProtocol.Core {ι : Type} (oSpec : OracleSpec ι)
    (Statement Witness : Type) {n : ℕ} (pSpec : ProtocolSpec n) where
  prover : InteractiveProver oSpec Statement Witness pSpec
  verifier : InteractiveVerifier oSpec Statement pSpec

/-- A public-coin protocol over shared oracles `oSpec`, with a final slot for private uniform
draws by the prover and verifier. -/
abbrev InteractiveProtocol {ι : Type} (oSpec : OracleSpec ι)
    (StmtIn WitIn : Type) {n : ℕ} (pSpec : ProtocolSpec n) :=
  InteractiveProtocol.Core (oSpec + unifSpec) StmtIn WitIn pSpec

variable {ι : Type} {oSpec : OracleSpec ι} {Statement Witness : Type}
  {n : ℕ} {pSpec : ProtocolSpec n}

/-- Forget the output algorithm of a reduction prover when using it in an interactive protocol. -/
def Prover.toInteractiveProver {StmtOut WitOut : Type}
    (P : Prover oSpec Statement Witness StmtOut WitOut pSpec) :
    InteractiveProver oSpec Statement Witness pSpec where
  toProverRound := P.toProverRound
  input := P.input

/-- Interpret an aborting Boolean verifier as a decision algorithm, treating abort as rejection. -/
def Verifier.toInteractiveVerifier (V : Verifier oSpec Statement Bool pSpec) :
    InteractiveVerifier oSpec Statement pSpec where
  verify := fun stmt transcript => do
    return (← (V.verify stmt transcript).run).getD false

/-- Internal compatibility adapter for the existing reduction-based execution proofs.
The terminal output is dummy data and is not executed by the NARG-string constructors. -/
def InteractiveProver.toReductionProver
    (P : InteractiveProver oSpec Statement Witness pSpec) :
    Prover oSpec Statement Witness Bool Unit pSpec where
  toProverRound := P.toProverRound
  input := P.input
  output := fun _ => pure (true, ())

/-- Embed a decision algorithm into the existing verifier proof machinery without changing
its oracle effects. A rejection bit stays `some false`, distinct from an abort. -/
def InteractiveVerifier.toReductionVerifier
    (V : InteractiveVerifier oSpec Statement pSpec) :
    Verifier oSpec Statement Bool pSpec where
  verify := fun stmt transcript => OptionT.lift (V.verify stmt transcript)

/-- Compatibility view for the existing security predicates and theorems. -/
def InteractiveProtocol.Core.toReduction
    (IP : InteractiveProtocol.Core oSpec Statement Witness pSpec) :
    Proof oSpec Statement Witness pSpec where
  prover := IP.prover.toReductionProver
  verifier := IP.verifier.toReductionVerifier

@[simp] theorem InteractiveProver.toReductionProver_toInteractiveProver
    (P : InteractiveProver oSpec Statement Witness pSpec) :
    P.toReductionProver.toInteractiveProver = P := rfl

@[simp] theorem InteractiveVerifier.toReductionVerifier_run
    (V : InteractiveVerifier oSpec Statement pSpec)
    (stmt : Statement) (transcript : pSpec.FullTranscript) :
    (V.toReductionVerifier.verify stmt transcript).run = some <$> V.verify stmt transcript := by
  simp [InteractiveVerifier.toReductionVerifier, OptionT.lift]

/-- Execute the honest interaction and return the verifier's decision.
The established round executor fixes query ordering; no terminal prover output is executed. -/
def InteractiveProtocol.Core.run (IP : InteractiveProtocol.Core oSpec Statement Witness pSpec)
    (stmt : Statement) (wit : Witness) : OracleComp (oSpec + [pSpec.Challenge]ₒ) Bool := do
  let (transcript, _) ← IP.prover.toReductionProver.runToRound (Fin.last n) stmt wit
  (IP.verifier.verify stmt transcript).liftComp _

/-- The compatibility view returns the same decision
and performs exactly the same oracle queries. -/
theorem InteractiveProtocol.Core.toReduction_verdict
    (IP : InteractiveProtocol.Core oSpec Statement Witness pSpec)
    (stmt : Statement) (wit : Witness) :
    (IP.toReduction.verdict stmt wit).run = some <$> IP.run stmt wit := by
  simp [Reduction.verdict, Reduction.run, Prover.run, Verifier.run,
    InteractiveProtocol.Core.toReduction, InteractiveProver.toReductionProver,
    InteractiveVerifier.toReductionVerifier, InteractiveProtocol.Core.run,
    Option.getM, ← monadLift_liftM_OptionT]

/-- Interactive completeness samples a fresh uniform verifier message at each verifier round. -/
def InteractiveProtocol.Core.completeness {σ : Type}
    [∀ i, SampleableType (pSpec.Challenge i)]
    (IP : InteractiveProtocol.Core oSpec Statement Witness pSpec)
    (init : ProbComp σ) (impl : QueryImpl oSpec (StateT σ ProbComp))
    (relation : Set (Statement × Witness)) (error : ℝ≥0) : Prop :=
  ∀ stmt wit, (stmt, wit) ∈ relation →
    let roundImpl : QueryImpl (oSpec + [pSpec.Challenge]ₒ) (StateT σ ProbComp) :=
      QueryImpl.addLift impl challengeQueryImpl
    Pr{let accepted ← (simulateQ roundImpl (IP.run stmt wit)).run' (← init)}[
      accepted = true] ≥ 1 - error

/-- Interactive completeness with uniform private draws and a handler for the shared oracles. -/
abbrev InteractiveProtocol.completeness {σ : Type}
    [∀ i, SampleableType (pSpec.Challenge i)]
    (IP : InteractiveProtocol oSpec Statement Witness pSpec)
    (init : ProbComp σ) (impl : QueryImpl oSpec (StateT σ ProbComp))
    (relation : Set (Statement × Witness)) (error : ℝ≥0) : Prop :=
  InteractiveProtocol.Core.completeness IP init impl.withUniformCoins relation error

/-- The compatibility reduction has exactly the protocol's completeness error. -/
@[simp] theorem InteractiveProtocol.Core.toReduction_completeness_iff {σ : Type}
    [∀ i, SampleableType (pSpec.Challenge i)]
    (IP : InteractiveProtocol.Core oSpec Statement Witness pSpec) (init : ProbComp σ)
    (impl : QueryImpl oSpec (StateT σ ProbComp)) (relation : Set (Statement × Witness)) (ε : ℝ≥0) :
    IP.toReduction.completeness init impl relation ε ↔
      IP.completeness init impl relation ε := by
  simp only [Proof.completeness, Reduction.completeness, InteractiveProtocol.Core.completeness,
    OptionT.prEvent_eq_run]
  apply forall_congr'
  intro stmt
  apply forall_congr'
  intro wit
  apply imp_congr_right
  intro _
  simp [Reduction.run, Prover.run, Verifier.run, InteractiveProtocol.Core.toReduction,
    InteractiveProver.toReductionProver, InteractiveVerifier.toReductionVerifier,
    InteractiveProtocol.Core.run, Option.getM, ← monadLift_liftM_OptionT, acceptRejectRel,
    OptionT.lift]

/-! ### Routing ambient queries -/

section OracleRouting

variable {κ StmtOut WitOut : Type} {targetSpec : OracleSpec κ}
  (route : QueryImpl oSpec (OracleComp targetSpec))

/-- Route only the oracle queries made by the round algorithms. -/
def ProverRound.mapOracles (P : ProverRound oSpec pSpec) :
    ProverRound targetSpec pSpec where
  PrvState := P.PrvState
  sendMessage i state := simulateQ route (P.sendMessage i state)
  receiveChallenge i state := simulateQ route (P.receiveChallenge i state)

/-- Route a prover’s round and output queries while retaining its private states. -/
def Prover.mapOracles (P : Prover oSpec Statement Witness StmtOut WitOut pSpec)
    (route : QueryImpl oSpec (OracleComp targetSpec)) :
    Prover targetSpec Statement Witness StmtOut WitOut pSpec where
  toProverRound := P.toProverRound.mapOracles route
  input := P.input
  output state := simulateQ route (P.output state)

/-- Route the ambient queries in both algorithms of a reduction. -/
def Reduction.mapOracles (R : Reduction oSpec Statement Witness StmtOut WitOut pSpec)
    (route : QueryImpl oSpec (OracleComp targetSpec)) :
    Reduction targetSpec Statement Witness StmtOut WitOut pSpec where
  prover := R.prover.mapOracles route
  verifier.verify stmt transcript := OptionT.mk
    (simulateQ route (R.verifier.verify stmt transcript).run)

variable {m : Type → Type} [Monad m] [LawfulMonad m]
    (sourceImpl : QueryImpl oSpec m) (targetImpl : QueryImpl targetSpec m)
    (challengeImpl : QueryImpl [pSpec.Challenge]ₒ m)
    (hRoute : ∀ q, simulateQ targetImpl (route q) = sourceImpl q)

include hRoute

private theorem simulateQ_mapOracles_lift {α : Type} (oa : OracleComp oSpec α) :
    simulateQ (targetImpl + challengeImpl) ((simulateQ route oa).liftComp _) =
      simulateQ (sourceImpl + challengeImpl) (oa.liftComp _) := by
  rw [QueryImpl.simulateQ_add_liftComp_left, QueryImpl.simulateQ_add_liftComp_left]
  exact QueryImpl.simulateQ_simulateQ_eq_of_apply hRoute oa

private theorem Prover.simulateQ_mapOracles_runToRound
    (P : Prover oSpec Statement Witness StmtOut WitOut pSpec)
    (i : Fin (n + 1)) (stmt : Statement) (wit : Witness) :
    simulateQ (targetImpl + challengeImpl) ((P.mapOracles route).runToRound i stmt wit) =
      simulateQ (sourceImpl + challengeImpl) (P.runToRound i stmt wit) := by
  induction i using Fin.induction with
  | zero => rfl
  | succ i ih =>
    rw [Prover.runToRound_succ, Prover.runToRound_succ]
    cases hDir : pSpec.dir i
    · rw [Prover.processRound_of_dir_eq_P_to_V _ hDir,
        Prover.processRound_of_dir_eq_P_to_V _ hDir]
      simp only [simulateQ_bind, ih]
      apply bind_congr
      rintro ⟨transcript, state⟩
      simp only [Prover.mapOracles, ProverRound.mapOracles, simulateQ_pure,
        ← liftComp_eq_liftM,
        simulateQ_mapOracles_lift route sourceImpl targetImpl challengeImpl hRoute]
    · rw [Prover.processRound_of_dir_eq_V_to_P _ hDir,
        Prover.processRound_of_dir_eq_V_to_P _ hDir]
      simp only [simulateQ_bind, ih]
      apply bind_congr
      rintro ⟨transcript, state⟩
      simp only [← liftComp_eq_liftM, QueryImpl.simulateQ_add_liftComp_right]
      apply bind_congr
      intro challenge
      simp only [Prover.mapOracles, ProverRound.mapOracles, simulateQ_pure,
        simulateQ_mapOracles_lift route sourceImpl targetImpl challengeImpl hRoute]

private theorem Prover.simulateQ_mapOracles_run
    (P : Prover oSpec Statement Witness StmtOut WitOut pSpec)
    (stmt : Statement) (wit : Witness) :
    simulateQ (targetImpl + challengeImpl) ((P.mapOracles route).run stmt wit) =
      simulateQ (sourceImpl + challengeImpl) (P.run stmt wit) := by
  simp only [Prover.run, simulateQ_bind, P.simulateQ_mapOracles_runToRound route sourceImpl
    targetImpl challengeImpl hRoute]
  apply bind_congr
  rintro ⟨transcript, state⟩
  simp only [Prover.mapOracles, simulateQ_pure, ← liftComp_eq_liftM,
    simulateQ_mapOracles_lift route sourceImpl targetImpl challengeImpl hRoute]

/-- Running a routed reduction agrees with the original run under compatible handlers. -/
private theorem Reduction.simulateQ_mapOracles_run
    (R : Reduction oSpec Statement Witness StmtOut WitOut pSpec)
    (stmt : Statement) (wit : Witness) :
    simulateQ (targetImpl + challengeImpl) (((R.mapOracles route).run stmt wit).run) =
      simulateQ (sourceImpl + challengeImpl) ((R.run stmt wit).run) := by
  rw [Reduction.run_run_eq_bind, Reduction.run_run_eq_bind]
  simp only [Reduction.mapOracles, simulateQ_bind, R.prover.simulateQ_mapOracles_run route
    sourceImpl targetImpl challengeImpl hRoute]
  apply bind_congr
  intro proverResult
  simp only [Verifier.run, OptionT.run_mk, simulateQ_pure,
    simulateQ_mapOracles_lift route sourceImpl targetImpl challengeImpl hRoute]

end OracleRouting

/-- Allow private sampling in the interface while preserving each round and verifier query. -/
def InteractiveProtocol.Core.withPrivateCoins
    (IP : InteractiveProtocol.Core oSpec Statement Witness pSpec) :
    InteractiveProtocol oSpec Statement Witness pSpec where
  prover := {
    toProverRound := IP.prover.toProverRound.mapOracles ⟨fun q => liftM (oSpec.query q)⟩
    input := IP.prover.input }
  verifier.verify stmt transcript := liftCompLeft (IP.verifier.verify stmt transcript)

/-- Embed a protocol over the shared oracles into the corresponding randomized protocol. -/
instance InteractiveProtocol.Core.coeAddPrivateCoins :
    CoeTail (InteractiveProtocol.Core oSpec Statement Witness pSpec)
      (InteractiveProtocol oSpec Statement Witness pSpec) :=
  ⟨InteractiveProtocol.Core.withPrivateCoins⟩

/-- Compatible routing preserves a reduction's completeness error. -/
theorem Reduction.mapOracles_completeness_iff {κ σ StmtOut WitOut : Type}
    {targetSpec : OracleSpec κ} [∀ i, SampleableType (pSpec.Challenge i)]
    (R : Reduction oSpec Statement Witness StmtOut WitOut pSpec)
    (route : QueryImpl oSpec (OracleComp targetSpec)) (init : ProbComp σ)
    (sourceImpl : QueryImpl oSpec (StateT σ ProbComp))
    (targetImpl : QueryImpl targetSpec (StateT σ ProbComp))
    (hRoute : ∀ q, simulateQ targetImpl (route q) = sourceImpl q)
    (relIn : Set (Statement × Witness)) (relOut : Set (StmtOut × WitOut)) (ε : ℝ≥0) :
    (R.mapOracles route).completeness init targetImpl relIn relOut ε ↔
      R.completeness init sourceImpl relIn relOut ε := by
  simp only [Reduction.completeness, QueryImpl.addLift_def, QueryImpl.liftTarget_self]
  simp_rw [R.simulateQ_mapOracles_run route sourceImpl targetImpl
    (challengeQueryImpl.liftTarget _) hRoute]
