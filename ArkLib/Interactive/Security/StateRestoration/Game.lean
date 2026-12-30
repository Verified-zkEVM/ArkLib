/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao, Chung Thai Nguyen, Yuxi Zheng, Michele Orrù
-/
module

public import ArkLib.Interactive.Security.Model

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
decides on the completed transcript (`srGame`). `srGame` is an oracle program over private coins,
the world and the challenge oracle. `Verifier.srModel` runs it with the caller's world
implementation and a challenge oracle that starts from an empty cache and, on a cache miss,
samples a uniform answer with the challenge type's sampler (`StatefulOracle.cached`). The oracle
answers a repeated query from its cache: a prover that restores an earlier state sees the same
challenge again. A straight-line extractor (`SRExtractor`) sees the completed run and both public
query logs.

## Paper map

`srGame` is an unsalted tree variant of the state-restoration games of
[ChiesaYogev2024, v1.2, Definitions 13.2.1 and 23.2.1] (IPs and IOPs) and
[CO25, Definitions 3.12–3.14]. The cited games key each challenge by a prefix that includes a
separate prover-chosen salt field per round. The prover may reuse a salt or choose it from earlier
answers. There, two moves that differ only in salt can receive different answers. This game adds
no salt: a key is an input statement and a challenge node. At a fixed input and fixed preceding
prover messages, a salt outside the messages cannot change the key. A protocol can instead encode
the salt in a prover message, and the salt then changes every later key. Intuitively, for the
alternating tree of the cited protocol's messages and challenges, with the same inputs and
alphabets and empty salts, the keys of the cited games and of this game correspond one to one.
No result here proves that specialization.

* `Notions` states soundness and knowledge soundness for this game, following
  [ChiesaYogev2024, v1.2, Definitions 13.2.1–13.2.3] and [CO25, Definitions 3.12–3.14]. The
  extractors differ. The book fixes one time-bounded extractor for all salt sizes, instance
  bounds, query budgets and deterministic provers. `Verifier.srKnowledgeSoundness` allows a
  different extractor at each budget, places no time bound on it, and gives it the completed
  view, the converted output witness and both query logs.
* `OfRoundByRound` proves that round-by-round soundness implies state-restoration soundness, and
  the same for knowledge soundness, with the round-by-round argument of [CCHLRRW19]. The
  round-by-round premise uses the game's world implementation and the uniform challenge sampler.
  For a fixed number of rounds the error bounds have the form of those of
  [ChiesaYogev2024, v1.2, Theorems 31.2.1 and 31.3.1] with `t = Q`. The bounds correspond, but
  no result here derives the cited theorems from them. The deterministic extractor of
  `Verifier.srKnowledgeSoundnessWithExtractor_of_rbrKnowledgeSoundness_of_factors` has the
  prover-message form of [ChiesaYogev2024, v1.2, Construction 31.3.2]. It needs the premise
  `factors`: whenever decoding succeeds and the verifier validly accepts with an output related to
  the decoded witness, backward extraction equals a given function of the statement and the prover
  messages. A path that carries salts in its prover messages exposes them to that function.

## Main theorem

Let the verifier be round-by-round sound with error `ε c` at each challenge node `c`, for the
game's world implementation and the uniform challenge sampler `challengeQueryImpl`. Let the
prover make at most `Q` keyed queries. Then the probability that the verifier accepts a false
input with an output in the output language is at most `Q · ⨆ c, ε c` plus the supremum over
paths of `∑ ε c` over the challenge nodes on the path (`Verifier.srSoundness_of_rbrSoundness`).
If every node error is at most `e` and every path has at most `k` challenges, this bound is at
most `(Q + k) · e` (`srError_le_uniform`).

Round-by-round knowledge soundness, for the same world implementation and challenge sampler,
gives the same bound for knowledge soundness
(`Verifier.srKnowledgeSoundness_of_rbrKnowledgeSoundness`) under one more premise. Three maps act
on the prover's output. The optional payload reader `witness` reads a decoded witness from the
prover's payload. `readWitness` converts a decoded witness into the extractor's witness type
`WitOut`. The terminal decoder `decode` turns a value of `WitOut` into an optional terminal
witness of the knowledge state function. The compatibility premise `hrel` asks: for every
statement, transcript, output `t` that the verifier accepts from some world state, and external
witness `w` with `(t, w)` in the output relation, `decode` succeeds on `readWitness` of `w` and
gives a witness that satisfies the terminal relation `relOut` with `t`. The premise covers every
such `w`, not only the witnesses that the payload reader returns. The theorem's extractor decodes
the converted witness and extracts backwards along the completed transcript. Extraction preserves
the joint distribution of the input and the outcome. It fails when the extractor returns `none`
or returns a witness whose pair with the input is not in the input relation.

## Reading order

1. `Game` (this file): the experiment.
2. `Notions`: soundness and knowledge soundness.
3. `OfRoundByRound`: the main theorems. Its proof has three steps, one file each:
   `OfRoundByRound/Trace` (a supported run's cache and verdict), `OfRoundByRound/BadKey`
   (acceptance with an output in the output language on a false input lands on a bad key) and
   `OfRoundByRound/Charge` (the union bound over the charged keys).
4. `Measured` and `MeasuredOfRoundByRound`: knowledge soundness with one extractor for every
   query budget that runs a measured program, and its proof from round-by-round knowledge
   soundness.

`Completion` and `Honest` serve replay and the Fiat–Shamir compiler and extractor. `Completion`
shows that every challenge answer of a supported completion is in the final cache
(`complete_cache_hits`). Completion samples on a cache miss, even when the prover made no
queries. If the cache already holds a transcript's answers, completion replays them and leaves
the cache unchanged (`complete_cached`). If the prover's public log covers the selected path,
completion returns the view read from the log (`complete_of_mem_support_logged_prover`). `Honest`
shows that for an honest prover at a fixed input, the game's statement, transcript, prover output
and verdict (`SROutcome.toOutcome`, which drops both query logs) have the distribution of the
non-adaptive cached experiment (`Verifier.experiment_srGame_ofProverStrategy`).

## Not covered

* The game adds no salt of its own: a key is an input statement and a challenge node. A protocol
  can carry salt in its prover messages, and the salt is then part of every later node. The
  former game with a separate prover-chosen salt field per round has no dedicated theorem here.
* Oracle verifiers enter through their plain image `OracleVerifier.toPlain`.
* The notions of `Notions` and the theorems of `OfRoundByRound` bound probabilities only and
  place no resource bound on the extractor. `Measured` adds the cost-indexed form
  `Verifier.srKnowledgeSoundnessWithResources`, and `MeasuredOfRoundByRound` proves it from a
  measured knowledge state function.

## References

* [Chiesa, A., and Yogev, E., *Building Cryptographic Proofs from Hash Functions*][ChiesaYogev2024]
* [Chiesa, A., and Orrù, M., *A Fiat–Shamir Transformation From Duplex Sponges*][CO25]
* [Canetti, R., Chen, Y., Holmgren, J., Lombardi, A., Rothblum, G. N., Rothblum, R. D., and
    Wichs, D., *Fiat–Shamir: from Practice to Theory*][CCHLRRW19]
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
  ⟨⟨move, tail.val⟩, congrArg (Sigma.mk (plainRoles.toFunB a move)) tail.property⟩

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
    ((V.liftWorld embedding).verify stmt view.val).run.withQueryLog
  return ⟨stmt, path, view, out, verdict, queries.publicQueries, verifyLog⟩

/-- A straight-line extractor takes the statement, selected path, completed transcript, converted
output witness (the result of `readWitness`) and both public query logs. It may draw private
coins and query the world and keyed challenge cache before returning an optional input witness.
The interface places no bound on time or queries. -/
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
