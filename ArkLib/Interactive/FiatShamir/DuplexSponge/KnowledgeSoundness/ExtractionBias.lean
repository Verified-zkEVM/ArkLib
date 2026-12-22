/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen, Yuxi Zheng, Michele Orrù
-/
module

public import ArkLib.Interactive.FiatShamir.DuplexSponge.KnowledgeSoundness.ExtractionGames
public import ArkLib.Interactive.FiatShamir.DuplexSponge.Soundness.NativeDirect
public import ArkLib.Interactive.FiatShamir.DuplexSponge.StaticCodec

/-!
# The decoder-bias charge of the direct extraction prefix

The native direct prefix runs the logged adversary and then the direct verifier, keeping their
exact logs. It stays within `Q * bias.max + bias.total`: the logged adversary is charged
`bias.max` per counted sponge query, the word view reads each challenge position of the proof path
at most once, and the source decision makes no charged query. The bias hop applies this bound
before it runs the extraction tail, which reads only the final word cache.

## Main statements

* `isChargeBound_nativeDirectLoggedPrefix`: the charge bound for the native prover and the direct
  verifier with their exact logs.
-/

@[expose] public section

namespace Interactive.DuplexSponge

open OracleComp OracleSpec Interaction PFunctor FreeM Interaction.TwoParty.Lens
open scoped NNReal ENNReal

variable {ι StmtIn U : Type} {ambient : OracleSpec ι} [SpongeSize U] {δ : Nat}
  {schedule : StaticProtocol} [SampleableType U]
  [∀ node, SampleableType (challengeSpec plainRoles schedule.toProtocol node)]

variable [SpongeUnit U] [Fintype U] [∀ n, SampleableType (Vector U n)]
  [∀ node : ChallengeNode plainRoles schedule.toProtocol,
    SampleableType (Move plainRoles (node.val.position schedule.toProtocol))]
  [DecidableEq StmtIn] [DecidableEq U] [DecidableEq (ChallengeNode plainRoles schedule.toProtocol)]

end Interactive.DuplexSponge

/-! ## The native logged prefix -/

namespace Interactive.DuplexSponge

open OracleComp OracleSpec Interaction PFunctor FreeM
open scoped NNReal

variable {ι StmtIn U : Type} {ambient : OracleSpec ι} [SpongeSize U] [SpongeUnit U]
  {δ : Nat} {protocol : ProtocolSpec} {schedule : StaticProtocol}
  [DecidableEq StmtIn] [DecidableEq U] [∀ n, SampleableType (Vector U n)]
  [SampleableType U] [∀ node, SampleableType (challengeSpec plainRoles schedule.toProtocol node)]

local notation "Words" c => unifSpec + (ambient + challengeWordSpec StmtIn U δ c)

private theorem isChargeBound_withQueryLog {κ α : Type} {spec : OracleSpec κ}
    {program : OracleComp spec α} {charge : κ → ℝ≥0} {budget : ℝ≥0}
    (h : IsChargeBound program charge budget) :
    IsChargeBound program.withQueryLog charge budget := by
  apply (isChargeBound_map_iff' Prod.fst program.withQueryLog).1
  have hforget : Prod.fst <$> program.withQueryLog = program :=
    loggingOracle.fst_map_run_simulateQ program
  rwa [hforget]

/-- The native prover and direct verifier retain their own query logs for the extractor. -/
def nativeDirectLoggedPrefix {StmtOut : Type}
    {ProverOut : Transcript (ProtocolSpec.narg (Proof U δ protocol)) → Type}
    (V : Interactive.Verifier ambient protocol StmtIn StmtOut)
    (codec : Codec protocol U)
    (adv : AdaptiveProver (ambient + duplexSpongeOracle StmtIn U) StmtIn
      (ProtocolSpec.narg (Proof U δ protocol)) ProverOut) :
    OracleComp (Words codec)
      (((StmtIn × (proof : Proof U δ protocol) × ProverOut ⟨proof, ()⟩) ×
          QueryLog (Words codec)) × (Option StmtOut × QueryLog (Words codec))) := do
  let p ← (D2SQuery.transformTotal codec adv.nargProgram).withQueryLog
  let d ← (nativeDirectDecide V codec p.1.1 p.1.2.1).withQueryLog
  pure (p, d)

/-- The logged prefix has the same charge bound as the native prover and direct verifier. -/
theorem isChargeBound_nativeDirectLoggedPrefix {StmtOut : Type}
    {ProverOut : Transcript (ProtocolSpec.narg (Proof U δ schedule.toProtocol)) → Type}
    {codec : Codec schedule.toProtocol U}
    (bias : Codec.PositionBias schedule codec)
    (V : Interactive.Verifier ambient schedule.toProtocol StmtIn StmtOut)
    (adv : AdaptiveProver (ambient + duplexSpongeOracle StmtIn U) StmtIn
      (ProtocolSpec.narg (Proof U δ schedule.toProtocol)) ProverOut) (Q : ℕ)
    (hQ : adv.nargProgram.IsQueryBoundP
      (publicQueryCounts (ι := ι) (StmtIn := StmtIn) (U := U)) Q) :
    IsChargeBound (nativeDirectLoggedPrefix V codec adv)
      (nativeWordCharge (ambient := ambient) bias) (Q * bias.max + bias.total) := by
  refine IsChargeBound.bind (isChargeBound_withQueryLog
    (isChargeBound_transformTotal bias _ Q hQ)) fun p => ?_
  exact (IsChargeBound.bind (B₂ := 0)
    (isChargeBound_withQueryLog (isChargeBound_nativeDirectDecide bias V p.1.1 p.1.2.1))
    fun _ => isChargeBound_pure _).mono (add_zero _).le

end Interactive.DuplexSponge
