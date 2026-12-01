/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import ArkLib.Interactive.Security.StateRestoration.Completion
public import ArkLib.Interactive.Security.Extractor

/-!
# State restoration for plain protocols

The prover chooses its input and path after querying a statement-keyed challenge oracle.
Completion uses the same oracle. The verifier sees the completed view and queries the world.

This is the plain-protocol game of [ChiesaYogev2024, v1.2, Definition 13.2.1] and
[CO25, Definition 3.12]. The output type may depend on both the statement and the path.

`Legacy/SRTransfer.lean` connects this game to the legacy single-salt plain game.
The bridge to the fixed-round oracle game in `StateRestoration/Game.lean` is future work.
-/

@[expose] public section

namespace Interactive

open PFunctor FreeM OracleComp OracleSpec

/-- A prover that chooses the input statement, the path of prover messages and its output. -/
abbrev SRProver {ι : Type} (worldSpec : OracleSpec ι) (StmtIn : Type) (protocol : Protocol)
    (ProverOut : StmtIn → Path protocol → Type) :=
  OracleComp (unifSpec + (worldSpec + keyedChallengeSpec StmtIn protocol))
    ((stmt : StmtIn) × (path : Path protocol) × ProverOut stmt path)

/-- The completed state-restoration run and the public queries each party made. -/
structure SROutcome {ι : Type} (worldSpec : OracleSpec ι) (StmtIn : Type) (protocol : Protocol)
    (ProverOut : StmtIn → Path protocol → Type) (StmtOut : Path protocol → Type) where
  /-- The input chosen by the prover. -/
  stmt : StmtIn
  /-- The prover messages selected for verification. -/
  path : Path protocol
  /-- The transcript after completion queries the challenges on the path. -/
  view : PlainView protocol path
  /-- The prover's output for the selected input and path. -/
  proverOut : ProverOut stmt path
  /-- The verifier's output statement, or `none` on rejection. -/
  verdict : Option (StmtOut path)
  /-- The prover's world and keyed challenge queries, in order. -/
  adversaryLog : QueryLog (worldSpec + keyedChallengeSpec StmtIn protocol)
  /-- The verifier's world queries during its decision. -/
  verifierLog : QueryLog worldSpec

variable {ι κ : Type} {ambient : OracleSpec ι} {verifierSpec : OracleSpec κ}
  {s : Protocol} {S : Type} {T : Path s → Type} {Out : S → Path s → Type}

/-- Run the prover, complete its selected path and record the verifier's decision. -/
def srGame (V : Verifier verifierSpec s S T) (adv : SRProver ambient S s Out)
    (embedding : verifierSpec ⊂ₒ ambient := by
      first | exact OracleSpec.SubSpec.identity _ | infer_instance) :
    OracleComp (unifSpec + (ambient + keyedChallengeSpec S s)) (SROutcome ambient S s Out T) := do
  let ⟨⟨stmt, path, out⟩, queries⟩ ← adv.withQueryLog
  let view ← simulateQ QueryImpl.challengeWithCoins (complete stmt path)
  let ⟨verdict, verifyLog⟩ ← simulateQ QueryImpl.verifierWithCoins
    ((V.liftWorld embedding).decide stmt path view).run.withQueryLog
  return ⟨stmt, path, view, out, verdict, queries.publicQueries, verifyLog⟩

/-- A straight-line extractor can draw private coins and query the world and challenge cache
after verification. It receives the completed challenges, both public logs and the decoded
output witness. The interface places no bound on time or queries. Classical choice can therefore
select an input witness from the statement alone whenever one exists.

[ChiesaYogev2024, Definition 13.2.3] allows randomized extraction with the challenges and
specifies an extraction time. [CO25, Definition 3.14] requires a deterministic polynomial-time
extractor with the final prover messages and the move trace. -/
structure SRExtractor {ι : Type} (worldSpec : OracleSpec ι) (StmtIn : Type) (protocol : Protocol)
    (WitIn : StmtIn → Type) (WitOut : StmtIn → Path protocol → Type) where
  /-- Extract an optional input witness from the completed run. -/
  extract : (stmt : StmtIn) → (path : Path protocol) → PlainView protocol path →
    WitOut stmt path → QueryLog (worldSpec + keyedChallengeSpec StmtIn protocol) →
    QueryLog worldSpec →
    OptionT (OracleComp (unifSpec + (worldSpec + keyedChallengeSpec StmtIn protocol))) (WitIn stmt)

variable {WitIn : S → Type} {WitOut : S → Path s → Type}

/-- Restrict extraction to a pure function of the statement, final prover messages and adversary
trace. This models the inputs of [CO25, Definition 3.14] for IPs and Definition 3.6 for NARGs.
The function makes no oracle queries and receives no output witness, verifier log or separate
completed challenges. Its running time is unrestricted. CO25 also requires polynomial time. -/
def SRExtractor.ofDeterministic
    (f : (stmt : S) → Path s → QueryLog (ambient + keyedChallengeSpec S s) →
      Option (WitIn stmt)) : SRExtractor ambient S s WitIn WitOut where
  extract stmt path _ _ trace _ := OptionT.mk (pure (f stmt path trace))

/-- A deterministic extractor returns its answer without making any queries. -/
@[simp] theorem SRExtractor.ofDeterministic_extract
    (f : (stmt : S) → Path s → QueryLog (ambient + keyedChallengeSpec S s) →
      Option (WitIn stmt)) (stmt : S) (path : Path s) (view : PlainView s path)
    (out : WitOut stmt path) (trace : QueryLog (ambient + keyedChallengeSpec S s))
    (verifyLog : QueryLog ambient) :
    ((SRExtractor.ofDeterministic f).extract stmt path view out trace verifyLog).run =
      pure (f stmt path trace) := rfl

end Interactive
