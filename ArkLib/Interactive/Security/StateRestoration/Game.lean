/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao, Chung Thai Nguyen, Yuxi Zheng, Michele Orrù
-/
module

public import ArkLib.Interactive.Security.CachedChallenges
public import ArkLib.Interactive.Security.ChallengeReplay
public import ArkLib.Interactive.Security.Extractor

/-!
# The state-restoration game

This file defines the state-restoration experiment for plain protocols. Its docstring is also the
overview of the `StateRestoration` folder.

## Setting

A protocol is a tree of prover messages and verifier challenges. A challenge node fixes the
position of a challenge and the prover messages before it. In the game the prover has one
challenge oracle, keyed by an input statement and a challenge node (`keyedChallengeSpec`). It may
query any node, for any input, in any order, between its private coins and world queries. It then
commits to one input statement, one path of prover messages and an output (`SRProver`).
Completion reads the challenges on that path from the same oracle (`complete`), and the verifier
decides on the completed transcript (`srGame`). The oracle answers a repeated query from its
cache: a prover that restores an earlier state sees the same challenge again. A straight-line
extractor (`SRExtractor`) sees the completed run and both public query logs.

## Paper map

* `srGame` is the plain-protocol game of [ChiesaYogev2024, v1.2, Definition 13.2.1] and
  [CO25, Definition 3.12]. The prover's output type may depend on the statement and the path.
* `Notions` states soundness and knowledge soundness for this game, following
  [ChiesaYogev2024, v1.2, Definitions 13.2.1–13.2.3] and [CO25, Definitions 3.12–3.14].
* `OfRoundByRound` proves that round-by-round soundness implies state-restoration soundness, and
  the same for knowledge soundness, with the round-by-round argument of [CCHLRRW19]. For a fixed
  number of rounds its error bounds are those of [ChiesaYogev2024, v1.2, Theorems 31.2.1 and
  31.3.1] with `t = Q`. When backward extraction depends only on the statement and the prover
  messages, the deterministic extractor has the prover-message form of
  [ChiesaYogev2024, v1.2, Construction 31.3.2].

## Main theorem

Let the verifier be round-by-round sound with error `ε c` at each challenge node `c`. Let the
prover make at most `Q` keyed queries. Then the probability that the verifier accepts a false
input with an output in the output language is at most `Q · ⨆ c, ε c` plus the supremum over paths
of `∑ ε c` over the challenge nodes on the path (`Verifier.srSoundness_of_rbrSoundness`). If
every node error is at most `e` and every path has at most `k` challenges, this bound is at most
`(Q + k) · e` (`srError_le_uniform`). Round-by-round knowledge soundness gives the same bound for
knowledge soundness, with an extractor that decodes the output witness and extracts backwards
along the completed transcript (`Verifier.srKnowledgeSoundness_of_rbrKnowledgeSoundness`).

## Reading order

1. `Game` (this file): the experiment.
2. `Notions`: soundness and knowledge soundness.
3. `OfRoundByRound`: the main theorems. Its proof has three steps, one file each:
   `OfRoundByRound/Trace` (a supported run's cache and verdict), `OfRoundByRound/BadKey`
   (acceptance on a false input lands on a bad key) and `OfRoundByRound/Charge` (the union bound
   over the charged keys).

`Completion` shows that completion reads the answers the prover already cached, and `Honest` shows
that an honest prover gives the classical experiment. The Fiat–Shamir compiler and extractor use
these two files.

## Not covered

* The game adds no salt of its own: a key is an input statement and a challenge node. A protocol
  can carry salt in its prover messages, and the salt is then part of every later node. The
  former game with an independent salt prefix per round has no dedicated theorem here.
* Oracle verifiers enter through their plain image `OracleVerifier.toPlain`.
* Measured extraction, which bounds the extractor's cost, is not ported to this game.
-/

@[expose] public section

namespace Interactive

open Interaction PFunctor FreeM Interaction.TwoParty.Lens OracleComp OracleSpec

/-! ### Keys -/

/-- The challenge specification with one query per input statement and challenge node. -/
abbrev keyedChallengeSpec (StmtIn : Type) (protocol : ProtocolSpec) :
    OracleSpec (StmtIn × ChallengeNode plainRoles protocol) :=
  fun key => challengeSpec plainRoles protocol key.2

section Keys

variable {StmtIn : Type} {protocol : ProtocolSpec}

/-- Uniform sampling of the answer to a keyed query uses the sampler for its challenge node. -/
instance keyedChallengeSampleable [∀ q, SampleableType (challengeSpec plainRoles protocol q)]
    (key : StmtIn × ChallengeNode plainRoles protocol) : SampleableType (keyedChallengeSpec StmtIn
      protocol key) :=
  ‹∀ q, SampleableType (challengeSpec plainRoles protocol q)› key.2

/-- Answer an unkeyed challenge query for `stmt` by querying the corresponding keyed challenge. -/
def keyByStatement (stmt : StmtIn) :
    QueryImpl (challengeSpec plainRoles protocol) (OracleComp (keyedChallengeSpec StmtIn
      protocol)) :=
  ⟨fun q => liftM ((keyedChallengeSpec StmtIn protocol).query (stmt, q))⟩

end Keys

/-! ### The prover -/

/-- A prover that chooses the input statement, the path of prover messages and its output. -/
abbrev SRProver {ι : Type} (ambient : OracleSpec ι) (StmtIn : Type) (protocol : ProtocolSpec)
    (ProverOut : StmtIn → Path protocol → Type) :=
  OracleComp (unifSpec + (ambient + keyedChallengeSpec StmtIn protocol))
    ((stmt : StmtIn) × (path : Path protocol) × ProverOut stmt path)

/-! ### Completion -/

/-- Attach a move before a transcript of the selected subtree at a given path. -/
def TranscriptAt.prepend {a : PlainPos} {rest : PlainPoly.B a → ProtocolSpec}
    (move : Move plainRoles a) {path : Path (rest (plainRoles.toFunB a move))}
    (tail : TranscriptAt plainRoles (rest (plainRoles.toFunB a move)) path) :
    TranscriptAt plainRoles (.liftBind a rest) ⟨plainRoles.toFunB a move, path⟩ :=
  ⟨⟨move, tail.1⟩, congrArg (Sigma.mk (plainRoles.toFunB a move)) tail.2⟩

/-- Fill a path with challenges drawn by the given computation at each challenge node. -/
def completeWith {m : Type → Type} [Monad m] :
    (protocol : ProtocolSpec) → (path : Path protocol) →
    ((q : ChallengeNode plainRoles protocol) → m (challengeSpec plainRoles protocol q)) → m
      (TranscriptAt plainRoles protocol path)
  | .pure _, ⟨⟩, _ => pure ⟨⟨⟩, rfl⟩
  | .liftBind (.message X) rest, ⟨msg, path⟩, draw =>
    TranscriptAt.prepend (a := .message X) msg <$>
      completeWith (rest msg) path (childDraw plainRoles (.message X) rest draw msg)
  | .liftBind (.challenge C) rest, ⟨⟨⟩, path⟩, draw => do
    let value ← rootDraw plainRoles (.challenge C) rest draw rfl
    TranscriptAt.prepend (a := .challenge C) value <$>
      completeWith (rest ()) path (childDraw plainRoles (.challenge C) rest draw ())

/-- Fill a path with the challenge answers at its nodes for the statement `stmt`. -/
def complete {StmtIn : Type} {protocol : ProtocolSpec} (stmt : StmtIn) (path : Path protocol) :
    OracleComp (keyedChallengeSpec StmtIn protocol) (TranscriptAt plainRoles protocol path) :=
  completeWith protocol path (keyByStatement stmt)

/-! ### The experiment -/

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

section Game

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

end Game

end Interactive
