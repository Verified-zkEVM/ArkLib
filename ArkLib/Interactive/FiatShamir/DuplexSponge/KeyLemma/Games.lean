/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen, Yuxi Zheng, Michele Orrù
-/
module

public import ArkLib.Interactive.FiatShamir.DuplexSponge.KnowledgeSoundness.ExtractionQueryBound

/-!
# Logged games for the duplex-sponge Fiat–Shamir main lemma

Each game records the chosen statement, salted proof, adversary output and verifier verdict.
It also records both chronological query logs in the salted Fiat–Shamir interface.
An outer `none` represents a prover abort. A verifier rejection retains the proof and the logs.

## Main definitions

* `Output`: the common observation, with the prover and verifier tags represented
  by separate fields.
* `hyb0`: the ideal duplex-sponge experiment followed by the concrete D2STrace.

## References

* [Chiesa, A. and Orrù, M., *A Fiat–Shamir Transformation From Duplex Sponges*][CO25],
  Figure 4.
-/

@[expose] public section

namespace Interactive.DuplexSponge.KeyLemma

open OracleComp OracleSpec Interaction PFunctor FreeM TraceTransform

variable {ι StmtIn StmtOut U : Type} {ambient : OracleSpec ι} {δ : Nat} {protocol : ProtocolSpec}

/-- The observation of a completed prover run in the logged hybrids. The proof's salt
and path are represented by `Proof`. The logs use the corresponding `saltedPath` keys. -/
structure Output (ambient : OracleSpec ι) (StmtIn StmtOut U : Type) (δ : Nat)
    (protocol : ProtocolSpec)
    (ProverOut : Transcript (ProtocolSpec.narg (Proof U δ protocol)) → Type) where
  statement : StmtIn
  proof : Proof U δ protocol
  proverOut : ProverOut ⟨proof, ()⟩
  verdict : Option StmtOut
  proverLog : QueryLog (ambient + keyedChallengeSpec StmtIn (saltedProtocol U δ protocol))
  verifierLog : QueryLog (ambient + keyedChallengeSpec StmtIn (saltedProtocol U δ protocol))

variable {ProverOut : Transcript (ProtocolSpec.narg (Proof U δ protocol)) → Type}

local notation "ProverResult" =>
  (StmtIn × (proof : Proof U δ protocol) × ProverOut (Sigma.mk proof ()))
local notation "Observed" => Output ambient StmtIn StmtOut U δ protocol ProverOut

/-- Keep the proof and verdict when trace translation fails, with empty query logs. -/
def outputOfTrace (x : ProverResult) (verdict : Option StmtOut)
    (trace : Option (TaggedLog Bool (ambient + targetSpec StmtIn U δ protocol))) :
    Observed :=
  let entries := trace.getD []
  ⟨x.1, x.2.1, x.2.2, verdict,
    saltedLog (entries.filterMap fun (tag, entry) => if tag then none else some entry),
    saltedLog (entries.filterMap fun (tag, entry) => if tag then some entry else none)⟩

section Ideal

variable [SpongeUnit U] [SpongeSize U] [DecidableEq StmtIn] [DecidableEq U]
  [DecidableEq (ChallengeNode plainRoles protocol)] [SampleableType U]

/-- Translate the original DSFS query occurrences, including the verifier log on rejection. -/
def observeD2STrace (codec : Codec protocol U)
    (x : ProverResult) (verdict : Option StmtOut)
    (log : TaggedLog Bool (ambient + duplexSpongeOracle StmtIn U)) : ProbComp Observed :=
  outputOfTrace x verdict <$>
    simulateQ (⟨fun _ => $ᵗ U⟩ : QueryImpl (Unit →ₒ U) ProbComp)
      (d2sTrace (δ := δ) codec log).run

/-- The logged prefix followed by a trace translation that uses only private coins. -/
def hyb0Program
    (V : Interactive.Verifier ambient protocol StmtIn StmtOut)
    (codec : Codec protocol U)
    (adv : AdaptiveProver (ambient + duplexSpongeOracle StmtIn U) StmtIn
      (ProtocolSpec.narg (Proof U δ protocol)) ProverOut) :
    OracleComp (unifSpec + (ambient + duplexSpongeOracle StmtIn U)) (Option Observed) := do
  let z ← dsfsLoggedPrefix V codec adv
  liftComp (some <$> observeD2STrace codec z.1.1 z.2.1 (taggedPrefixLogs z.1.2 z.2.2)) _

/-- The trace observer reads the same words as completion of the recorded histories. -/
theorem observeD2STrace_evalDistEq_fillHistories [∀ n, SampleableType (Vector U n)]
    (codec : Codec protocol U)
    (x : ProverResult) (verdict : Option StmtOut)
    (log : TaggedLog Bool (ambient + duplexSpongeOracle StmtIn U))
    {table : SpongeTable StmtIn U} (hr : SpongeTable.Records (occurrenceTable log) table)
    (hcf : table.CollisionFree)
    (histories : List (D2SQuery.SqueezeHistory StmtIn U δ protocol))
    (hvalid : ∀ h ∈ histories, h.Valid codec table)
    (hkeys : (histories.map D2SQuery.SqueezeHistory.key).Nodup)
    (hcover : HistoriesCover codec (occurrenceTable log) log [] histories) :
    observeD2STrace codec x verdict log =ᵈ (do
      let completed ← D2SQuery.fillHistories codec histories
      pure (outputOfTrace x verdict
        (traceFromCache codec (occurrenceTable log) completed.1 log))) := by
  simpa only [observeD2STrace, _root_.map_bind, LawfulApplicative.map_pure] using
    (d2sTrace_evalDistEq_fillHistories codec log hr hcf histories hvalid hkeys hcover).map
      (outputOfTrace x verdict)

/-- The trace translation uses private coins and adds no public sponge queries. -/
theorem isQueryBoundP_hyb0Program {schedule : StaticProtocol}
    [DecidableEq (ChallengeNode plainRoles schedule.toProtocol)]
    (sc : StaticCodec U schedule)
    {ProverOut : Transcript (ProtocolSpec.narg (Proof U δ schedule.toProtocol)) → Type}
    (V : Interactive.Verifier ambient schedule.toProtocol StmtIn StmtOut)
    (adv : AdaptiveProver (ambient + duplexSpongeOracle StmtIn U) StmtIn
      (ProtocolSpec.narg (Proof U δ schedule.toProtocol)) ProverOut) {Q : ℕ}
    (hQ : adv.nargProgram.IsQueryBoundP (publicQueryCounts (ι := ι) (StmtIn := StmtIn)
      (U := U)) Q) :
    (hyb0Program V (StaticCodec.toCodec schedule sc) adv).IsQueryBoundP
      (publicQueryCounts (ι := ι) (StmtIn := StmtIn) (U := U))
      (Q + sc.verifierQueryCount δ) := by
  unfold hyb0Program
  rw [← Nat.add_zero (Q + sc.verifierQueryCount δ)]
  refine isQueryBoundP_bind (isQueryBoundP_dsfsLoggedPrefix sc V adv hQ) fun z _ => ?_
  exact isQueryBoundP_liftComp_zero _ fun t => by
    rcases t with t | t <;> exact id

variable [VCVCompatible StmtIn] [VCVCompatible U]

/-- Run the DSFS experiment and translate its complete tagged log.
The adversary is a total adaptive prover, so the outer abort branch is unreachable. -/
noncomputable def hyb0
    (world : StatefulOracle unifSpec ambient)
    (V : Interactive.Verifier ambient protocol StmtIn StmtOut)
    (codec : Codec protocol U)
    (adv : AdaptiveProver (ambient + duplexSpongeOracle StmtIn U) StmtIn
      (ProtocolSpec.narg (Proof U δ protocol)) ProverOut) :
    ProbComp (Option Observed) :=
  (idealWorldWith (StmtIn := StmtIn) (U := U) world).toStatefulOracle.experiment
    (hyb0Program V codec adv)

end Ideal

end Interactive.DuplexSponge.KeyLemma
