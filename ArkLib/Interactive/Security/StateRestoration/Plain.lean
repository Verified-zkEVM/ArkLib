/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao, Chung Thai Nguyen, Yuxi Zheng, Michele Orrù
-/
module

public import ArkLib.Interactive.Security.StateRestoration.Completion
public import ArkLib.Interactive.Security.Extractor

/-!
# State restoration for plain protocols

The prover chooses its input and path after querying a statement-keyed challenge oracle.
Completion uses the same oracle. The verifier sees the completed view and queries the world.

This is the plain-protocol game of [ChiesaYogev2024, v1.2, Definition 13.2.1] and
[CO25, Definition 3.12]. The prover's output type may depend on both the statement and the path;
the verifier's output statement type is fixed.
-/

@[expose] public section

namespace Interactive

open PFunctor FreeM OracleComp OracleSpec

/-- A prover that chooses the input statement, the path of prover messages and its output. -/
abbrev SRProver {ι : Type} (ambient : OracleSpec ι) (StmtIn : Type) (protocol : ProtocolSpec)
    (ProverOut : StmtIn → Path protocol → Type) :=
  OracleComp (unifSpec + (ambient + keyedChallengeSpec StmtIn protocol))
    ((stmt : StmtIn) × (path : Path protocol) × ProverOut stmt path)

/-- The completed state-restoration run and the public queries each party made. -/
structure SROutcome {ι : Type} (ambient : OracleSpec ι) (StmtIn : Type) (protocol : ProtocolSpec)
    (ProverOut : StmtIn → Path protocol → Type) (StmtOut : Type) where
  /-- The input chosen by the prover. -/
  stmt : StmtIn
  /-- The prover messages selected for verification. -/
  path : Path protocol
  /-- The transcript after completion queries the challenges on the path. -/
  view : TranscriptAt plainRoles protocol path
  /-- The prover's output for the selected input and path. -/
  proverOut : ProverOut stmt path
  /-- The verifier's output statement, or `none` on rejection. -/
  verdict : Option StmtOut
  /-- The prover's world and keyed challenge queries, in order. -/
  adversaryLog : QueryLog (ambient + keyedChallengeSpec StmtIn protocol)
  /-- The verifier's world queries during its decision. -/
  verifierLog : QueryLog ambient

variable {ι κ : Type} {ambient : OracleSpec ι} {verifierSpec : OracleSpec κ}
  {protocol : ProtocolSpec} {StmtIn : Type} {StmtOut : Type} {Out : StmtIn → Path
    protocol → Type}

/-- Run the prover, complete its selected path and record the verifier's decision. -/
def srGame (V : Verifier verifierSpec protocol StmtIn StmtOut) (adv : SRProver ambient StmtIn
    protocol Out)
    (embedding : verifierSpec ⊂ₒ ambient := by
      first | exact OracleSpec.SubSpec.identity _ | infer_instance) :
    OracleComp (unifSpec + (ambient + keyedChallengeSpec StmtIn protocol)) (SROutcome ambient
      StmtIn protocol Out StmtOut) := do
  let ⟨⟨stmt, path, out⟩, queries⟩ ← adv.withQueryLog
  let view ← simulateQ QueryImpl.challengeWithCoins (complete stmt path)
  let ⟨verdict, verifyLog⟩ ← simulateQ QueryImpl.verifierWithCoins
    ((V.liftWorld embedding).verify stmt view.1).run.withQueryLog
  return ⟨stmt, path, view, out, verdict, queries.publicQueries, verifyLog⟩

/-- A straight-line extractor takes the statement, selected path, completed transcript, decoded
output witness and both public query logs. It may draw private coins and query the world and
keyed challenge cache before returning an optional input witness. The interface places no bound
on time or queries. -/
structure SRExtractor {ι : Type} (ambient' : OracleSpec ι) (StmtIn : Type) (protocol : ProtocolSpec)
    (WitIn : Type) (WitOut : StmtIn → Path protocol → Type) where
  /-- Extract an optional input witness from the completed run. -/
  extract : (stmt : StmtIn) → (path : Path protocol) → TranscriptAt plainRoles protocol path →
    WitOut stmt path → QueryLog (ambient' + keyedChallengeSpec StmtIn protocol) →
    QueryLog ambient' →
    OptionT (OracleComp (unifSpec + (ambient' + keyedChallengeSpec StmtIn protocol))) WitIn

variable {WitIn : Type} {WitOut : StmtIn → Path protocol → Type}

/-- Build a query-free extractor from a pure function of the input statement, selected path
and prover's public query log. The function returns an optional input witness. -/
def SRExtractor.ofDeterministic
    (f : (stmt : StmtIn) → Path protocol → QueryLog (ambient + keyedChallengeSpec StmtIn protocol) →
      Option WitIn) : SRExtractor ambient StmtIn protocol WitIn WitOut where
  extract stmt path _ _ trace _ := OptionT.mk (pure (f stmt path trace))

/-- A deterministic extractor returns its answer without making any queries. -/
@[simp] theorem SRExtractor.ofDeterministic_extract
    (f : (stmt : StmtIn) → Path protocol → QueryLog (ambient + keyedChallengeSpec StmtIn protocol) →
      Option WitIn) (stmt : StmtIn) (path : Path protocol)
    (view : TranscriptAt plainRoles protocol path)
    (out : WitOut stmt path) (trace : QueryLog (ambient + keyedChallengeSpec StmtIn protocol))
    (verifyLog : QueryLog ambient) :
    ((SRExtractor.ofDeterministic f).extract stmt path view out trace verifyLog).run =
      pure (f stmt path trace) := rfl

end Interactive
