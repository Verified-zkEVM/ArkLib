/-
Copyright (c) 2024-2025 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao, Chung Thai Nguyen, Alexander Hicks, Michele Orrù, Yuxi Zheng
-/
module

public import ArkLib.OracleReduction.InteractiveProof.Soundness
public import ArkLib.OracleReduction.ProtocolSpec.DeriveTranscript
public import VCVio.OracleComp.QueryTracking.QueryLog

/-!
# State-Restoration Security Definitions

This module uses the legacy `ProtocolSpec`, `Prover`, and `Verifier` representation.
Shared game execution is independent of that representation and lives in `ArkLib.Security`.

This file defines SR prover and extractor types, soundness experiments, and security predicates
adapted from [ChiesaYogev2024, Definitions 13.2.1–13.2.3] and [CO25, Definitions 3.12–3.14].
Each notion has an unbounded and a query-bounded form. The query bound counts only queries for
verifier messages, which `isSrChallengeMove` selects.
Query-bounded knowledge soundness fixes one extractor before all natural-number budgets.
The generic SR extractor may use randomness, query the ambient oracles `oSpec`, and read both
query logs; it has no prover handle. The ordinary public-coin extractor `IP.SRExtractor` makes no
oracle query. No deterministic or running-time claim is made for either.
Without a running-time bound, the existential knowledge-soundness predicates collapse to relation
soundness (`Verifier.StateRestoration.knowledgeSoundness_iff_relationSoundness`).
The final lemmas preserve these bounds when custom or extra sampling interfaces are compiled
into the prover's private coins, without changing the extractor's public logs.

## Salt

Each verifier-message query contains a salt that the prover chooses. The key of every SR query
is the statement–salt pair `(x, τ) : StmtIn × Salt` together with the prover-message prefix.
The prover's final output selects the salt that transcript reconstruction uses. The salt is
separate game data, and verification and the input relation use only the original statement.
This is the salted game of [CO25, Definition 3.12] with salt sizes `δ = (δ₁, 0, …, 0)`, that is,
with a single salt before the first round. The duplex-sponge Fiat–Shamir transformation needs
exactly this case.

Single-salt public-coin guarantees transfer to the keyed plain game with the same query budget
and error when the challenge keys are finite and the table is sampled uniformly.

Per-round salts, as in [ChiesaYogev2024, Definition 13.2.1] and general CO25, have no separate
definition here. They are expressed by the unsalted game (`Salt := Unit`) on
`ProtocolSpec.addSalt`, whose prover messages carry the round's salt, with a verifier that
ignores the salts. Each key then holds every prover message and salt up to its round.

This file does not prove two results:
* a lemma relating this game to the per-round salted game of the sources;
* the theorem that round-by-round soundness implies SR soundness of `pSpec.addSalt` for all
  finite, non-empty salt types.

The interaction layer's game, `Interactive.srGame`, adds no salt of its own. A protocol there can
carry salt in its prover messages, and the salt is then part of every later key. No
interaction-layer theorem treats a separate prover-chosen salt field per round.

## Eager sampling of the SR table

The `init` argument samples a deterministic verifier-message table of type
`QueryImpl (srVerifierMessageOracle (StmtIn × Salt) pSpec) Id`. Each key includes only the
prover messages preceding that challenge. The key type can be finite even when the final
prover message has infinite type.

`OracleReduction.sampleFiatShamirChallengeTable` constructs a uniform initializer from
`Fintype` instances for the statement–salt pairs, prover messages and challenges, with
inhabited challenges.

## References

* [Chiesa, A. and Yogev, E., *Building Cryptographic Proofs from Hash Functions*][ChiesaYogev2024]
* [Chiesa, A. and Orrù, M., *A Fiat–Shamir Transformation From Duplex Sponges*][CO25]
-/

@[expose] public section

noncomputable section

open OracleComp OracleSpec ProtocolSpec
open scoped NNReal ProbabilityTheory

variable {ι : Type}

namespace Prover

/-- An SR soundness prover returns `((𝕩, τ), α)`: the original statement, chosen salt,
and full prover-message tuple. It may request verifier messages `ρᵢ ← fᵢ((𝕩, τ), α[<i])`,
query the ambient oracles `oSpec`, and draw private uniform coins through `unifSpec`. -/
abbrev StateRestoration.Soundness (oSpec : OracleSpec ι) (StmtIn : Type) {Salt : Type} {n : ℕ}
    (pSpec : ProtocolSpec n) :=
  OracleComp (unifSpec + (oSpec + srVerifierMessageOracle (StmtIn × Salt) pSpec))
    ((StmtIn × Salt) × pSpec.Messages)

/-- An SR knowledge-soundness prover returns `((𝕩, τ), α, w_out)`, adding an output witness
`w_out` to the soundness prover's output. It has the same oracle access: verifier-message
queries `ρᵢ ← fᵢ(qᵢ)`, ambient queries to `oSpec`, and private uniform coins. -/
abbrev StateRestoration.KnowledgeSoundness (oSpec : OracleSpec ι) (StmtIn WitOut : Type)
    {Salt : Type} {n : ℕ} (pSpec : ProtocolSpec n) :=
  OracleComp (unifSpec + (oSpec + srVerifierMessageOracle (StmtIn × Salt) pSpec))
    ((StmtIn × Salt) × pSpec.Messages × WitOut)

end Prover

namespace Extractor

/-- A non-rewinding SR extractor computes `E(𝕩, τ, w_out, T, tr_P, tr_V)`, producing
an input witness `w_in` or failure `⊥`. Here `T` is the full transcript, `tr_P` records the
prover's ambient queries and SR moves, excluding its private coin queries. The log `tr_V`
records all verifier queries to `oSpec`.

The extractor may query `oSpec` and sample through `unifSpec`. Its interface supplies no
prover handle or direct access to the verifier-message oracles `fᵢ`. Failure on a valid
verifier output counts as extraction failure. -/
def StateRestoration (oSpec : OracleSpec ι)
    (StmtIn WitIn WitOut : Type) {Salt : Type} {n : ℕ} (pSpec : ProtocolSpec n) :=
  StmtIn → -- input statement
  Salt → -- salt context chosen by the prover
  WitOut → -- output witness
  pSpec.FullTranscript → -- transcript
  QueryLog (oSpec + srVerifierMessageOracle (StmtIn × Salt) pSpec) → -- prover's query log
  QueryLog oSpec → -- verifier's query log
  OptionT (OracleComp (unifSpec + oSpec)) WitIn -- private sampling and ambient queries

end Extractor

variable {oSpec : OracleSpec ι}
  {StmtIn WitIn StmtOut WitOut Salt : Type}
  {n : ℕ} {pSpec : ProtocolSpec n}
  (init : ProbComp (QueryImpl (srVerifierMessageOracle (StmtIn × Salt) pSpec) Id))
  (impl : QueryImpl oSpec (StateT
    (QueryImpl (srVerifierMessageOracle (StmtIn × Salt) pSpec) Id) ProbComp))

/-- Run `((𝕩, τ), α) ← P`, reconstruct `T ← α.deriveTranscriptSR (𝕩, τ)`,
and return `(T, (𝕩, τ))`. Reconstruction queries each verifier-message oracle using the
chosen salt and prover-message prefix. The prover chooses `τ`; the enclosing
experiment answers its private coins uniformly. The IP verifier later receives only `𝕩` and
`T`. -/
def srSoundnessGame
    (P : Prover.StateRestoration.Soundness oSpec StmtIn pSpec (Salt := Salt)) :
    OracleComp (unifSpec + (oSpec + srVerifierMessageOracle (StmtIn × Salt) pSpec))
      (pSpec.FullTranscript × (StmtIn × Salt)) := do
  let ⟨(stmtIn, salt), messages⟩ ← P
  let transcript ← liftComp (messages.deriveTranscriptSR (oSpec := oSpec) (stmtIn, salt))
    (unifSpec + (oSpec + srVerifierMessageOracle (StmtIn × Salt) pSpec))
  return ⟨transcript, (stmtIn, salt)⟩

namespace Verifier

namespace StateRestoration

/-- Run the prover, reconstruct its selected transcript, and evaluate the verifier. The
initial oracle table is drawn from `init`. The prover's private coins are answered uniformly. -/
def soundnessExperiment
    (verifier : Verifier oSpec StmtIn StmtOut pSpec)
    (srProver : Prover.StateRestoration.Soundness oSpec StmtIn pSpec (Salt := Salt)) :
    ProbComp (StmtIn × Option StmtOut) :=
  AdaptiveGame.run init
    ((QueryImpl.id' unifSpec).addLift
      (impl + srChallengeQueryImpl' (Statement := StmtIn × Salt) (pSpec := pSpec))) srProver
    (fun ((x, salt), messages) => do
      let transcript ← liftComp (messages.deriveTranscriptSR (oSpec := oSpec) (x, salt)) _
      liftComp (verifier.run x transcript) _)
    (fun result stmtOut => (result.1.1, stmtOut))

/-- False acceptance requires a false input statement and an accepted verifier output. -/
def soundnessFailureEvent (langIn : Set StmtIn) (langOut : Set StmtOut) :
    StmtIn × Option StmtOut → Prop
  | (stmtIn, some stmtOut) => stmtOut ∈ langOut ∧ stmtIn ∉ langIn
  | _ => False

/-- The SR false-acceptance probability for a fixed prover:
`Pr[𝕩 ∉ langIn ∧ y ≠ ⊥ ∧ y ∈ langOut]`. -/
def soundnessFailureProb
    (langIn : Set StmtIn) (langOut : Set StmtOut)
    (verifier : Verifier oSpec StmtIn StmtOut pSpec)
    (srProver : Prover.StateRestoration.Soundness oSpec StmtIn pSpec (Salt := Salt)) :
    ENNReal :=
  Pr{let result ← soundnessExperiment init impl verifier srProver}[
    soundnessFailureEvent langIn langOut result]

/-- The shared adaptive soundness experiment runs the original SR game and verifier. -/
theorem soundnessFailureProb_eq
    (langIn : Set StmtIn) (langOut : Set StmtOut)
    (verifier : Verifier oSpec StmtIn StmtOut pSpec)
    (srProver : Prover.StateRestoration.Soundness oSpec StmtIn pSpec (Salt := Salt)) :
      soundnessFailureProb init impl langIn langOut verifier srProver =
  let experiment : ProbComp (StmtIn × Option StmtOut) := do
    StateT.run' (simulateQ
      (QueryImpl.addLift (QueryImpl.id' unifSpec)
        (impl + srChallengeQueryImpl' (Statement := StmtIn × Salt) (pSpec := pSpec))) (do
      let ⟨transcript, (stmtIn, _salt)⟩ ← srSoundnessGame (Salt := Salt) srProver
      let stmtOut ← liftComp (verifier.run stmtIn transcript) _
      return (stmtIn, stmtOut))) (← init)
  Pr{let result ← experiment}[
    match result with
    | ⟨stmtIn, some stmtOut⟩ => stmtOut ∈ langOut ∧ stmtIn ∉ langIn
    | _ => False] := by
  simp only [soundnessFailureProb, soundnessExperiment, AdaptiveGame.run, srSoundnessGame,
    bind_assoc, pure_bind]
  rfl

/-- Reconstruct the transcript, then log the verifier's ambient queries. Reconstruction
uses the same challenge table as the prover and takes place outside the log. -/
def reconstructAndVerifyWithLog {κ : Type} {privateSpec : OracleSpec κ}
    (verifier : Verifier oSpec StmtIn StmtOut pSpec)
    (input : StmtIn × Salt) (messages : pSpec.Messages) :
    OracleComp (privateSpec + (oSpec + srVerifierMessageOracle (StmtIn × Salt) pSpec))
      (pSpec.FullTranscript × Option StmtOut × QueryLog oSpec) := do
  let transcript ← liftComp (messages.deriveTranscriptSR (oSpec := oSpec) input) _
  let (stmtOut, logV) ← liftComp (verifier.run input.1 transcript).run.withQueryLog _
  return (transcript, stmtOut, logV)

/-- Run the SR prover, reconstruct `T`, and compute `y ← verifier(𝕩, T)`, returning
`((𝕩, τ), w_out, T, tr_P, y, tr_V)`. The log `tr_P` contains the prover's ambient queries
and SR moves, excluding its `privateSpec` queries. The log `tr_V` records all verifier queries
to `oSpec`. Transcript-reconstruction queries are excluded from both logs. -/
def knowledgeSoundnessProverVerifierExp {κ : Type} {privateSpec : OracleSpec κ}
    (verifier : Verifier oSpec StmtIn StmtOut pSpec)
    (srProver : OracleComp (privateSpec + (oSpec + srVerifierMessageOracle (StmtIn × Salt) pSpec))
      ((StmtIn × Salt) × pSpec.Messages × WitOut)) :
    OracleComp (privateSpec + (oSpec + srVerifierMessageOracle (StmtIn × Salt) pSpec))
      ((StmtIn × Salt) × WitOut × pSpec.FullTranscript ×
        QueryLog (oSpec + srVerifierMessageOracle (StmtIn × Salt) pSpec) ×
        Option StmtOut × QueryLog oSpec) := do
  let ⟨⟨(stmtIn, salt), messages, witOut⟩, proverLog⟩ ← srProver.withQueryLog
  let tr := proverLog.publicQueries
  let transcript ← liftComp (messages.deriveTranscriptSR (oSpec := oSpec) (stmtIn, salt))
    (privateSpec + (oSpec + srVerifierMessageOracle (StmtIn × Salt) pSpec))
  let ⟨stmtOut, tr_V⟩ ←
    liftComp (simulateQ loggingOracle (verifier.run stmtIn transcript).run).run _
  return ((stmtIn, salt), witOut, transcript, tr, stmtOut, tr_V)

/-- After the prover and verifier run, compute `w_in ← E(𝕩, τ, w_out, T, tr_P, tr_V)`.
The prover's and the extractor's private coins are answered uniformly. The extractor's public
handler exposes only the ambient oracles. -/
def knowledgeSoundnessExperiment
    (srExtractor : Extractor.StateRestoration oSpec StmtIn WitIn WitOut pSpec (Salt := Salt))
    (verifier : Verifier oSpec StmtIn StmtOut pSpec)
    (srProver : Prover.StateRestoration.KnowledgeSoundness
      oSpec StmtIn WitOut pSpec (Salt := Salt)) :
    ProbComp (StmtIn × Option WitIn × Option StmtOut × WitOut) :=
  AdaptiveGame.runWithExtractor init
    ((QueryImpl.id' unifSpec).addLift
      (impl + srChallengeQueryImpl' (Statement := StmtIn × Salt) (pSpec := pSpec)))
    ((QueryImpl.id' unifSpec).addLift impl)
    srProver.withQueryLog
    (fun ((input, messages, _), _) => reconstructAndVerifyWithLog verifier input messages)
    (fun (((x, salt), _, witOut), logP) (transcript, _, logV) =>
      srExtractor x salt witOut transcript logP.publicQueries logV)
    (fun ((input, _, witOut), _) (_, stmtOut, _) witIn => (input.1, witIn, stmtOut, witOut))

/-- The SR extraction-failure probability for a fixed prover and extractor:
`Pr[y ≠ ⊥ ∧ (y, w_out) ∈ relOut ∧ (w_in = ⊥ ∨ (𝕩, w_in) ∉ relIn)]`. -/
def knowledgeSoundnessFailureProb
    (srExtractor : Extractor.StateRestoration oSpec StmtIn WitIn WitOut pSpec (Salt := Salt))
    (relIn : Set (StmtIn × WitIn)) (relOut : Set (StmtOut × WitOut))
    (verifier : Verifier oSpec StmtIn StmtOut pSpec)
    (srProver : Prover.StateRestoration.KnowledgeSoundness
      oSpec StmtIn WitOut pSpec (Salt := Salt)) : ENNReal :=
  Pr{let result ← knowledgeSoundnessExperiment init impl srExtractor verifier srProver}[
    relationKSFailEvent relIn relOut result]

/-- The shared adaptive extraction experiment exposes the original SR verifier and logs. -/
theorem knowledgeSoundnessFailureProb_eq
    (srExtractor : Extractor.StateRestoration oSpec StmtIn WitIn WitOut pSpec (Salt := Salt))
    (relIn : Set (StmtIn × WitIn)) (relOut : Set (StmtOut × WitOut))
    (verifier : Verifier oSpec StmtIn StmtOut pSpec)
    (srProver : Prover.StateRestoration.KnowledgeSoundness
      oSpec StmtIn WitOut pSpec (Salt := Salt)) :
    knowledgeSoundnessFailureProb init impl srExtractor relIn relOut verifier
      srProver =
  let experiment : ProbComp (StmtIn × Option WitIn × Option StmtOut × WitOut) := do
    StateT.run' (do
      let ⟨(x, salt), witOut, transcript, tr, stmtOut, trV⟩ ←
        simulateQ (QueryImpl.addLift (QueryImpl.id' unifSpec)
          (impl + srChallengeQueryImpl' (Statement := StmtIn × Salt) (pSpec := pSpec)))
          (knowledgeSoundnessProverVerifierExp (Salt := Salt) verifier srProver)
      let witIn ← simulateQ ((QueryImpl.id' unifSpec).addLift impl)
        (srExtractor x salt witOut transcript tr trV).run
      pure (x, witIn, stmtOut, witOut)) (← init)
  Pr{let result ← experiment}[relationKSFailEvent relIn relOut result] := by
  simp only [knowledgeSoundnessFailureProb, knowledgeSoundnessExperiment,
    AdaptiveGame.runWithExtractor, AdaptiveGame.execute,
    reconstructAndVerifyWithLog, knowledgeSoundnessProverVerifierExp, withQueryLog,
    simulateQ_bind, simulateQ_pure, bind_assoc, pure_bind]
  rfl

/-- Select SR moves: `isSrChallengeMove (.inr (i, q)) = True`, while ambient queries
`.inl q` give `False`. The security predicates use `publicQuerySelector` to exclude
private draws. -/
def isSrChallengeMove : (oSpec + srVerifierMessageOracle (StmtIn × Salt) pSpec).Domain → Prop
  | .inl _ => False
  | .inr _ => True

/-- The SR move selector is decidable without equality on query inputs. -/
instance instDecidablePredSRChallengeMove :
    DecidablePred (isSrChallengeMove (Salt := Salt) (oSpec := oSpec)
      (StmtIn := StmtIn) (pSpec := pSpec)) := fun q =>
  match q with
  | .inl _ => isFalse id
  | .inr _ => isTrue True.intro

/-! ## State-restoration security predicates

Both unbounded and query-bounded predicates use the same experiments. A query bound restricts
the malicious prover; it does not truncate the game. Its selector applies only to ambient queries
and SR moves; private draws are always excluded from the bound.
-/

/-- SR soundness with error `ε`: every prover satisfies
`Pr[𝕩 ∉ langIn ∧ y ≠ ⊥ ∧ y ∈ langOut] ≤ ε`, with no query bound. -/
def soundness
    (langIn : Set StmtIn) (langOut : Set StmtOut)
    (verifier : Verifier oSpec StmtIn StmtOut pSpec)
    (srSoundnessError : ENNReal) : Prop :=
  ∀ P : Prover.StateRestoration.Soundness oSpec StmtIn pSpec (Salt := Salt),
    soundnessFailureProb (Salt := Salt) init impl langIn langOut verifier P
      ≤ srSoundnessError

/-- SR soundness with error `error` for every prover making at most `t` queries selected by
`queryBoundSelector`. Set the selector to `isSrChallengeMove (Salt := Salt)` for a `t`-move
SR prover. Private samples are excluded from the budget. -/
def soundnessQueryBounded
    (langIn : Set StmtIn) (langOut : Set StmtOut)
    (verifier : Verifier oSpec StmtIn StmtOut pSpec)
    (queryBoundSelector : (oSpec + srVerifierMessageOracle (StmtIn × Salt) pSpec).Domain → Prop)
    [DecidablePred queryBoundSelector] (t : ℕ) (error : ENNReal) : Prop :=
  AdaptiveGame.Bounded
    (fun P => P.IsQueryBoundP (publicQuerySelector queryBoundSelector) t)
    (soundnessExperiment (Salt := Salt) init impl verifier)
    (soundnessFailureEvent langIn langOut) error

/-- For the fixed extractor `E`, every SR prover satisfies
`Pr[valid verifier output ∧ extraction failure] ≤ error`, with no query bound.
The event is the one defined by `knowledgeSoundnessFailureProb`. -/
def knowledgeSoundnessWithExtractor
    (relIn : Set (StmtIn × WitIn)) (relOut : Set (StmtOut × WitOut))
    (verifier : Verifier oSpec StmtIn StmtOut pSpec)
    (extractor : Extractor.StateRestoration oSpec StmtIn WitIn WitOut pSpec (Salt := Salt))
    (error : ENNReal) : Prop :=
  ∀ P : Prover.StateRestoration.KnowledgeSoundness
    oSpec StmtIn WitOut pSpec (Salt := Salt),
    knowledgeSoundnessFailureProb (Salt := Salt) init impl extractor relIn relOut verifier P
      ≤ error

/-- SR knowledge soundness with error `ε`:
`∃ E, ∀ P, Pr[valid verifier output ∧ extraction failure] ≤ ε`, with no query bound.
The non-rewinding extractor `E` is fixed before the prover. Failure `w_in = ⊥` is included
in the event defined by `knowledgeSoundnessFailureProb`. The extractor is unrestricted:
classical choice can recover a witness from any true statement, ignoring the transcript and logs.
See `knowledgeSoundness_iff_relationSoundness` for the resulting equivalence with relation
soundness, and `IP.srKnowledgeSoundness_iff_srSoundness` for the ordinary public-coin SR case. -/
def knowledgeSoundness
    (relIn : Set (StmtIn × WitIn)) (relOut : Set (StmtOut × WitOut))
    (verifier : Verifier oSpec StmtIn StmtOut pSpec)
    (srKnowledgeSoundnessError : ENNReal) : Prop :=
  ∃ extractor, knowledgeSoundnessWithExtractor (Salt := Salt) init impl relIn relOut verifier
    extractor
    srKnowledgeSoundnessError

/-- For the fixed extractor `E` and budget `t`, require
`Pr[valid verifier output ∧ extraction failure] ≤ error` for every prover making at most
`t` queries selected by `queryBoundSelector`. Private samples are excluded from the budget. -/
def knowledgeSoundnessQueryBoundedWithExtractor
    (relIn : Set (StmtIn × WitIn)) (relOut : Set (StmtOut × WitOut))
    (verifier : Verifier oSpec StmtIn StmtOut pSpec)
    (extractor : Extractor.StateRestoration oSpec StmtIn WitIn WitOut pSpec (Salt := Salt))
    (queryBoundSelector : (oSpec + srVerifierMessageOracle (StmtIn × Salt) pSpec).Domain → Prop)
    [DecidablePred queryBoundSelector] (t : ℕ) (error : ENNReal) : Prop :=
  AdaptiveGame.Bounded
    (fun P => P.IsQueryBoundP (publicQuerySelector queryBoundSelector) t)
    (knowledgeSoundnessExperiment (Salt := Salt) init impl extractor verifier)
    (relationKSFailEvent relIn relOut) error

/-- One non-rewinding extractor for all query budgets:
`∃ E, ∀ t, ∀ P with ≤ t selected queries, Pr[valid output ∧ extraction failure] ≤ error t`.
The extractor is fixed before both the budget and prover; `queryBoundSelector` chooses which
non-private prover queries count. As in `knowledgeSoundness`, the extractor may use classical
choice to recover a witness from the input statement. See
`knowledgeSoundnessQueryBounded_iff_relationSoundnessQueryBounded` for the resulting equivalence
with query-bounded relation soundness. -/
def knowledgeSoundnessQueryBounded
    (relIn : Set (StmtIn × WitIn)) (relOut : Set (StmtOut × WitOut))
    (verifier : Verifier oSpec StmtIn StmtOut pSpec)
    (queryBoundSelector : (oSpec + srVerifierMessageOracle (StmtIn × Salt) pSpec).Domain → Prop)
    [DecidablePred queryBoundSelector] (error : ℕ → ENNReal) : Prop :=
  ∃ extractor, ∀ t, knowledgeSoundnessQueryBoundedWithExtractor (Salt := Salt) init impl relIn
    relOut verifier
    extractor queryBoundSelector t (error t)

/-! ## Unrestricted extraction and relation soundness

The extractor in `knowledgeSoundness` and `knowledgeSoundnessQueryBounded` has no resource bound,
so it can pick a witness for the input statement by classical choice. Both predicates are
therefore equivalent to relation soundness: a false input statement must not come with an
accepted output–witness pair. The output witness is the one the prover returns. Replacing
`relOut` by its language would give a weaker event, since a valid output statement can come
with an invalid output witness.
-/

/-- Run the SR knowledge-soundness prover, reconstruct its selected transcript, and evaluate the
verifier, returning `(𝕩, y, w_out)`. No extractor runs and no query is logged. -/
def relationSoundnessExperiment
    (verifier : Verifier oSpec StmtIn StmtOut pSpec)
    (srProver : Prover.StateRestoration.KnowledgeSoundness
      oSpec StmtIn WitOut pSpec (Salt := Salt)) :
    ProbComp (StmtIn × Option StmtOut × WitOut) :=
  AdaptiveGame.run init
    ((QueryImpl.id' unifSpec).addLift
      (impl + srChallengeQueryImpl' (Statement := StmtIn × Salt) (pSpec := pSpec))) srProver
    (fun ((x, salt), messages, _) => do
      let transcript ← liftComp (messages.deriveTranscriptSR (oSpec := oSpec) (x, salt)) _
      liftComp (verifier.run x transcript) _)
    (fun ((x, _), _, witOut) stmtOut => (x, stmtOut, witOut))

/-- Relation-soundness failure: `𝕩 ∉ langIn ∧ y ≠ ⊥ ∧ (y, w_out) ∈ relOut`. -/
def relationSoundnessFailureEvent (langIn : Set StmtIn) (relOut : Set (StmtOut × WitOut)) :
    StmtIn × Option StmtOut × WitOut → Prop :=
  fun a => a.1 ∉ langIn ∧ ∃ stmtOut ∈ a.2.1, (stmtOut, a.2.2) ∈ relOut

/-- SR relation soundness with error `ε`: every SR knowledge-soundness prover satisfies
`Pr[𝕩 ∉ langIn ∧ y ≠ ⊥ ∧ (y, w_out) ∈ relOut] ≤ ε`, with no query bound. -/
def relationSoundness
    (langIn : Set StmtIn) (relOut : Set (StmtOut × WitOut))
    (verifier : Verifier oSpec StmtIn StmtOut pSpec) (error : ENNReal) : Prop :=
  ∀ P : Prover.StateRestoration.KnowledgeSoundness oSpec StmtIn WitOut pSpec (Salt := Salt),
    Pr{let a ← relationSoundnessExperiment init impl verifier P}[
      relationSoundnessFailureEvent langIn relOut a] ≤ error

/-- SR relation soundness with error `error` for every prover making at most `t` queries
selected by `queryBoundSelector`. Private samples are excluded from the budget. -/
def relationSoundnessQueryBounded
    (langIn : Set StmtIn) (relOut : Set (StmtOut × WitOut))
    (verifier : Verifier oSpec StmtIn StmtOut pSpec)
    (queryBoundSelector : (oSpec + srVerifierMessageOracle (StmtIn × Salt) pSpec).Domain → Prop)
    [DecidablePred queryBoundSelector] (t : ℕ) (error : ENNReal) : Prop :=
  AdaptiveGame.Bounded
    (fun P => P.IsQueryBoundP (publicQuerySelector queryBoundSelector) t)
    (relationSoundnessExperiment (Salt := Salt) init impl verifier)
    (relationSoundnessFailureEvent langIn relOut) error

/-- Discarding the extractor and both query logs preserves every event on the input statement,
the verifier output, and the prover's output witness. -/
theorem knowledgeSoundnessExperiment_prEvent
    (srExtractor : Extractor.StateRestoration oSpec StmtIn WitIn WitOut pSpec (Salt := Salt))
    (verifier : Verifier oSpec StmtIn StmtOut pSpec)
    (srProver : Prover.StateRestoration.KnowledgeSoundness
      oSpec StmtIn WitOut pSpec (Salt := Salt))
    (bad : StmtIn × Option WitIn × Option StmtOut × WitOut → Prop)
    (base : StmtIn × Option StmtOut × WitOut → Prop)
    (h : ∀ x w y z, bad (x, w, y, z) ↔ base (x, y, z)) :
    Pr{let out ← knowledgeSoundnessExperiment init impl srExtractor verifier srProver}[
      bad out] =
      Pr{let out ← relationSoundnessExperiment init impl verifier srProver}[base out] := by
  have forget {ι α : Type} {spec : OracleSpec ι} (p : OracleComp spec α) :
      Prod.fst <$> p.withQueryLog = p := loggingOracle.fst_map_run_simulateQ p
  rw [knowledgeSoundnessExperiment,
    AdaptiveGame.prEvent_runWithExtractor_eq init _ _ srProver.withQueryLog _ _ _ bad
      (fun a v => base (a.1.1.1, v.2.1, a.1.2.2)) (by
        rintro ⟨⟨⟨x, salt⟩, messages, z⟩, logP⟩ ⟨tr, y, logV⟩ w
        exact h x w y z)]
  have erase : (do
      let a ← srProver.withQueryLog
      let v ← reconstructAndVerifyWithLog verifier a.1.1 a.1.2.1
      pure (base (a.1.1.1, v.2.1, a.1.2.2))) = (do
      let a ← srProver
      let tr ← liftComp (a.2.1.deriveTranscriptSR (oSpec := oSpec) a.1) _
      let y ← liftComp (verifier.run a.1.1 tr) _
      pure (base (a.1.1, y, a.2.2))) := by
    rw [← bind_map_left Prod.fst srProver.withQueryLog
      (fun a : (StmtIn × Salt) × pSpec.Messages × WitOut => do
        let v ← reconstructAndVerifyWithLog verifier a.1 a.2.1
        pure (base (a.1.1, v.2.1, a.2.2))), forget]
    apply bind_congr
    rintro ⟨input, messages, z⟩
    simp only [reconstructAndVerifyWithLog, bind_assoc, pure_bind]
    apply bind_congr
    intro tr
    rw [← bind_map_left Prod.fst (liftComp (verifier.run input.1 tr).run.withQueryLog _)
      (fun y => pure (base (input.1, y, z)))]
    simp only [← liftComp_map, forget]
    rfl
  simp only [AdaptiveGame.run]
  rw [erase]
  simp only [relationSoundnessExperiment, AdaptiveGame.run, StateT.run'_eq, simulateQ_bind,
    simulateQ_pure, StateT.run_bind, StateT.run_pure, map_bind, map_pure, bind_assoc]

end StateRestoration
end Verifier

/-- The unrestricted SR extractor: it returns a witness for the input statement by classical
choice and ignores the salt, output witness, transcript, and both logs. It makes no query. -/
def Extractor.StateRestoration.choose (relIn : Set (StmtIn × WitIn)) :
    Extractor.StateRestoration oSpec StmtIn WitIn WitOut pSpec (Salt := Salt) :=
  fun x _ _ _ _ _ => OptionT.mk (pure (relIn.chooseWitness x))

namespace Verifier
namespace StateRestoration

/-- Every extractor fails at least as often as a false input statement comes with an accepted
output–witness pair. -/
theorem relationSoundnessFailure_le_knowledgeSoundnessFailureProb
    (srExtractor : Extractor.StateRestoration oSpec StmtIn WitIn WitOut pSpec (Salt := Salt))
    (relIn : Set (StmtIn × WitIn)) (relOut : Set (StmtOut × WitOut))
    (verifier : Verifier oSpec StmtIn StmtOut pSpec)
    (srProver : Prover.StateRestoration.KnowledgeSoundness
      oSpec StmtIn WitOut pSpec (Salt := Salt)) :
    Pr{let a ← relationSoundnessExperiment init impl verifier srProver}[
      relationSoundnessFailureEvent relIn.language relOut a] ≤
      knowledgeSoundnessFailureProb init impl srExtractor relIn relOut verifier srProver := by
  rw [← knowledgeSoundnessExperiment_prEvent init impl srExtractor verifier srProver
    (fun a => relationSoundnessFailureEvent relIn.language relOut (a.1, a.2.2.1, a.2.2.2)) _
    (fun _ _ _ _ => Iff.rfl)]
  refine prEvent_mono _ _ _ ?_
  rintro ⟨x, w, y, z⟩ ⟨hx, hy⟩
  exact (relationKSFailEvent_iff _ _ _ _ _ _).2
    ⟨fun v _ => (Set.not_mem_language_iff _ _).1 hx v, hy⟩

/-- The classical-choice extractor fails exactly when a false input statement comes with an
accepted output–witness pair. -/
theorem knowledgeSoundnessFailureProb_choose
    (relIn : Set (StmtIn × WitIn)) (relOut : Set (StmtOut × WitOut))
    (verifier : Verifier oSpec StmtIn StmtOut pSpec)
    (srProver : Prover.StateRestoration.KnowledgeSoundness
      oSpec StmtIn WitOut pSpec (Salt := Salt)) :
    knowledgeSoundnessFailureProb init impl (Extractor.StateRestoration.choose relIn) relIn relOut
      verifier srProver =
      Pr{let a ← relationSoundnessExperiment init impl verifier srProver}[
        relationSoundnessFailureEvent relIn.language relOut a] := by
  have hc (x : StmtIn) (y : Option StmtOut) (z : WitOut) :
      relationKSFailEvent relIn relOut (x, relIn.chooseWitness x, y, z) ↔
        relationSoundnessFailureEvent relIn.language relOut (x, y, z) := by
    simp only [relationKSFailEvent_iff, Set.forall_mem_chooseWitness_notMem_iff,
      relationSoundnessFailureEvent]
  rw [← knowledgeSoundnessExperiment_prEvent init impl (Extractor.StateRestoration.choose relIn)
    verifier srProver
    (fun a => relationSoundnessFailureEvent relIn.language relOut (a.1, a.2.2.1, a.2.2.2)) _
    (fun _ _ _ _ => Iff.rfl)]
  simp only [knowledgeSoundnessFailureProb, knowledgeSoundnessExperiment,
    AdaptiveGame.runWithExtractor, AdaptiveGame.execute, Extractor.StateRestoration.choose,
    OptionT.run_mk, simulateQ_pure, simulateQ_bind, StateT.run'_eq, StateT.run_bind,
    StateT.run_pure, map_bind, map_pure, bind_assoc, pure_bind, hc]

/-- Unrestricted SR knowledge soundness is SR relation soundness for the input language, with
the same error. The output witness stays in the event. -/
theorem knowledgeSoundness_iff_relationSoundness
    (relIn : Set (StmtIn × WitIn)) (relOut : Set (StmtOut × WitOut))
    (verifier : Verifier oSpec StmtIn StmtOut pSpec) (error : ENNReal) :
    knowledgeSoundness (Salt := Salt) init impl relIn relOut verifier error ↔
      relationSoundness (Salt := Salt) init impl relIn.language relOut verifier error := by
  constructor
  · rintro ⟨E, hE⟩ P
    exact (relationSoundnessFailure_le_knowledgeSoundnessFailureProb init impl E relIn relOut
      verifier P).trans (hE P)
  · intro h
    refine ⟨Extractor.StateRestoration.choose relIn, fun P => ?_⟩
    rw [knowledgeSoundnessFailureProb_choose]
    exact h P

/-- Query-bounded SR knowledge soundness with one extractor for all budgets is query-bounded
SR relation soundness at every budget, with the same errors and query selector. -/
theorem knowledgeSoundnessQueryBounded_iff_relationSoundnessQueryBounded
    (relIn : Set (StmtIn × WitIn)) (relOut : Set (StmtOut × WitOut))
    (verifier : Verifier oSpec StmtIn StmtOut pSpec)
    (queryBoundSelector : (oSpec + srVerifierMessageOracle (StmtIn × Salt) pSpec).Domain → Prop)
    [DecidablePred queryBoundSelector] (error : ℕ → ENNReal) :
    knowledgeSoundnessQueryBounded (Salt := Salt) init impl relIn relOut verifier
        queryBoundSelector error ↔
      ∀ t, relationSoundnessQueryBounded (Salt := Salt) init impl relIn.language relOut verifier
        queryBoundSelector t (error t) := by
  constructor
  · rintro ⟨E, hE⟩ t P hP
    exact (relationSoundnessFailure_le_knowledgeSoundnessFailureProb init impl E relIn relOut
      verifier P).trans (hE t P hP)
  · intro h
    refine ⟨Extractor.StateRestoration.choose relIn, fun t P hP => ?_⟩
    have := knowledgeSoundnessFailureProb_choose init impl relIn relOut verifier P
    rw [knowledgeSoundnessFailureProb] at this
    rw [this]
    exact h t P hP

end StateRestoration
end Verifier

end

open OracleComp OracleSpec

/-! ## State-restoration experiments -/

open OracleComp OracleSpec ProtocolSpec
namespace Verifier.StateRestoration
variable {ι κ : Type} {oSpec : OracleSpec ι} {privateSpec : OracleSpec κ}
  {StmtIn WitIn StmtOut WitOut Salt : Type} {n : ℕ} {pSpec : ProtocolSpec n}
  (init : ProbComp (QueryImpl (srVerifierMessageOracle (StmtIn × Salt) pSpec) Id))
  (impl : QueryImpl oSpec (StateT
      (QueryImpl (srVerifierMessageOracle (StmtIn × Salt) pSpec) Id) ProbComp))
  (sampler : QueryImpl privateSpec ProbComp)

private theorem knowledgeSoundnessProverVerifierExp_eq_publicLog
    (V : Verifier oSpec StmtIn StmtOut pSpec) {κ' : Type} {spec : OracleSpec κ'}
    (Q : OracleComp (spec + (oSpec + srVerifierMessageOracle (StmtIn × Salt) pSpec))
      ((StmtIn × Salt) × pSpec.Messages × WitOut)) :
    knowledgeSoundnessProverVerifierExp (Salt := Salt) V Q = (do
      let ⟨⟨x, messages, witOut⟩, tr⟩ ←
        (fun r : ((StmtIn × Salt) × pSpec.Messages × WitOut) ×
          QueryLog (spec + (oSpec + srVerifierMessageOracle (StmtIn × Salt) pSpec)) =>
            (r.1, r.2.publicQueries)) <$> Q.withQueryLog
      let transcript ← liftComp (messages.deriveTranscriptSR (oSpec := oSpec) x) _
      let ⟨stmtOut, trV⟩ ←
        liftComp (V.run x.1 transcript).run.withQueryLog _
      return (x, witOut, transcript, tr, stmtOut, trV)) := by
  simp only [knowledgeSoundnessProverVerifierExp, withQueryLog, bind_map_left]
  rfl

/-- An SR prover whose private coins come from `sampler` is a uniform-coin SR prover:
`normalizePrivateCoins sampler P` makes the same public queries and gives the same soundness
experiment. -/
theorem soundnessExperiment_normalizePrivateCoins (V : Verifier oSpec StmtIn StmtOut pSpec)
    (P : OracleComp (privateSpec + (oSpec + srVerifierMessageOracle (StmtIn × Salt) pSpec))
      ((StmtIn × Salt) × pSpec.Messages)) :
    soundnessExperiment (Salt := Salt) init impl V (normalizePrivateCoins sampler P) =
      AdaptiveGame.run init
        (sampler.addLift
          (impl + srChallengeQueryImpl' (Statement := StmtIn × Salt) (pSpec := pSpec))) P
        (fun ((x, salt), messages) => do
          let transcript ← liftComp (messages.deriveTranscriptSR (oSpec := oSpec) (x, salt)) _
          liftComp (V.run x transcript) _)
        (fun result stmtOut => (result.1.1, stmtOut)) := by
  simp only [soundnessExperiment, AdaptiveGame.run]
  simp only [simulateQ_bind, simulateQ_pure, bind_assoc]
  simp only [simulateQ_normalizePrivateCoins]
  simp only [QueryImpl.addLift_def, QueryImpl.liftTarget_self, simulateQ_add_liftComp_sum_right,
    simulateQ_add_add_liftComp_right, StateT.run'_bind', StateT.run'_pure']

private theorem runWithExtractor_eq_proverVerifierExp {κ' : Type} {spec : OracleSpec κ'}
    (H : QueryImpl (spec + (oSpec + srVerifierMessageOracle (StmtIn × Salt) pSpec))
      (StateT (QueryImpl (srVerifierMessageOracle (StmtIn × Salt) pSpec) Id) ProbComp))
    (E : Extractor.StateRestoration oSpec StmtIn WitIn WitOut pSpec (Salt := Salt))
    (V : Verifier oSpec StmtIn StmtOut pSpec)
    (Q : OracleComp (spec + (oSpec + srVerifierMessageOracle (StmtIn × Salt) pSpec))
      ((StmtIn × Salt) × pSpec.Messages × WitOut)) :
    AdaptiveGame.runWithExtractor init H ((QueryImpl.id' unifSpec).addLift impl)
      Q.withQueryLog
      (fun ((input, messages, _), _) => reconstructAndVerifyWithLog V input messages)
      (fun (((x, salt), _, witOut), logP) (transcript, _, logV) =>
        E x salt witOut transcript logP.publicQueries logV)
      (fun ((input, _, witOut), _) (_, stmtOut, _) witIn => (input.1, witIn, stmtOut, witOut)) =
    (do
      StateT.run' (do
        let ⟨(x, salt), witOut, transcript, tr, stmtOut, trV⟩ ←
          simulateQ H (knowledgeSoundnessProverVerifierExp (Salt := Salt) V Q)
        let witIn ← simulateQ ((QueryImpl.id' unifSpec).addLift impl)
          (E x salt witOut transcript tr trV).run
        pure (x, witIn, stmtOut, witOut)) (← init)) := by
  simp only [AdaptiveGame.runWithExtractor, AdaptiveGame.execute,
    reconstructAndVerifyWithLog, knowledgeSoundnessProverVerifierExp, withQueryLog,
    simulateQ_bind, simulateQ_pure, bind_assoc, pure_bind]
  rfl

/-- An SR knowledge prover whose private coins come from `sampler` is a uniform-coin prover:
`normalizePrivateCoins sampler P` gives the same extraction experiment, including the public
query log that the extractor receives. -/
theorem knowledgeSoundnessExperiment_normalizePrivateCoins
    (E : Extractor.StateRestoration oSpec StmtIn WitIn WitOut pSpec (Salt := Salt))
    (V : Verifier oSpec StmtIn StmtOut pSpec)
    (P : OracleComp (privateSpec + (oSpec + srVerifierMessageOracle (StmtIn × Salt) pSpec))
      ((StmtIn × Salt) × pSpec.Messages × WitOut)) :
    knowledgeSoundnessExperiment (Salt := Salt) init impl E V (normalizePrivateCoins sampler P) =
      AdaptiveGame.runWithExtractor init
        (sampler.addLift
          (impl + srChallengeQueryImpl' (Statement := StmtIn × Salt) (pSpec := pSpec)))
        ((QueryImpl.id' unifSpec).addLift impl)
        P.withQueryLog
        (fun ((input, messages, _), _) => reconstructAndVerifyWithLog V input messages)
        (fun (((x, salt), _, witOut), logP) (transcript, _, logV) =>
          E x salt witOut transcript logP.publicQueries logV)
        (fun ((input, _, witOut), _) (_, stmtOut, _) witIn =>
          (input.1, witIn, stmtOut, witOut)) := by
  simp only [knowledgeSoundnessExperiment]
  rw [runWithExtractor_eq_proverVerifierExp, runWithExtractor_eq_proverVerifierExp]
  rw [knowledgeSoundnessProverVerifierExp_eq_publicLog (Salt := Salt),
    knowledgeSoundnessProverVerifierExp_eq_publicLog (Salt := Salt)]
  rw [publicQueries_withQueryLog_normalizePrivateCoins]
  simp only [simulateQ_bind, simulateQ_pure]
  simp only [simulateQ_normalizePrivateCoins]
  simp only [QueryImpl.addLift_def, QueryImpl.liftTarget_self, simulateQ_map,
    simulateQ_add_liftComp_sum_right, simulateQ_add_add_liftComp_right, bind_map_left, bind_assoc,
    pure_bind, StateT.run'_bind', StateT.run'_pure']

/-- A move-bounded SR soundness bound for uniform-coin provers covers provers whose private
coins come from any sampler. -/
theorem soundnessQueryBounded_apply_sampler
    (langIn : Set StmtIn) (langOut : Set StmtOut)
    (V : Verifier oSpec StmtIn StmtOut pSpec) (t : ℕ) (error : ENNReal)
    (h : soundnessQueryBounded (Salt := Salt) init impl langIn langOut V (isSrChallengeMove
      (Salt := Salt)) t error)
    (P : OracleComp (privateSpec + (oSpec + srVerifierMessageOracle (StmtIn × Salt) pSpec))
      ((StmtIn × Salt) × pSpec.Messages))
    (hP : P.IsQueryBoundP
      (publicQuerySelector (isSrChallengeMove (Salt := Salt) (oSpec := oSpec))) t) :
    Pr{let result ← AdaptiveGame.run init
        (sampler.addLift
          (impl + srChallengeQueryImpl' (Statement := StmtIn × Salt) (pSpec := pSpec))) P
        (fun ((x, salt), messages) => do
          let transcript ← liftComp (messages.deriveTranscriptSR (oSpec := oSpec) (x, salt)) _
          liftComp (V.run x transcript) _)
        (fun result stmtOut => (result.1.1, stmtOut))}[
      soundnessFailureEvent langIn langOut result] ≤ error := by
  classical
  rw [← soundnessExperiment_normalizePrivateCoins (Salt := Salt) init impl sampler]
  exact h _ (hP.normalizePrivateCoins sampler (isSrChallengeMove (Salt := Salt)))

/-- An SR extractor for uniform-coin provers also extracts from provers whose private coins
come from any sampler, with the same move bound and error. -/
theorem knowledgeSoundnessQueryBoundedWithExtractor_apply_sampler
    (E : Extractor.StateRestoration oSpec StmtIn WitIn WitOut pSpec (Salt := Salt))
    (relIn : Set (StmtIn × WitIn)) (relOut : Set (StmtOut × WitOut))
    (V : Verifier oSpec StmtIn StmtOut pSpec) (t : ℕ) (error : ENNReal)
    (h : knowledgeSoundnessQueryBoundedWithExtractor (Salt := Salt) init impl relIn relOut V E
      (isSrChallengeMove (Salt := Salt)) t error)
    (P : OracleComp (privateSpec + (oSpec + srVerifierMessageOracle (StmtIn × Salt) pSpec))
      ((StmtIn × Salt) × pSpec.Messages × WitOut))
    (hP : P.IsQueryBoundP
      (publicQuerySelector (isSrChallengeMove (Salt := Salt) (oSpec := oSpec))) t) :
    Pr{let result ← AdaptiveGame.runWithExtractor init
        (sampler.addLift
          (impl + srChallengeQueryImpl' (Statement := StmtIn × Salt) (pSpec := pSpec)))
        ((QueryImpl.id' unifSpec).addLift impl)
        P.withQueryLog
        (fun ((input, messages, _), _) => reconstructAndVerifyWithLog V input messages)
        (fun (((x, salt), _, witOut), logP) (transcript, _, logV) =>
          E x salt witOut transcript logP.publicQueries logV)
        (fun ((input, _, witOut), _) (_, stmtOut, _) witIn =>
          (input.1, witIn, stmtOut, witOut))}[
      relationKSFailEvent relIn relOut result] ≤ error := by
  classical
  rw [← knowledgeSoundnessExperiment_normalizePrivateCoins (Salt := Salt) init impl sampler]
  exact h _ (hP.normalizePrivateCoins sampler (isSrChallengeMove (Salt := Salt)))

end Verifier.StateRestoration

namespace Verifier.StateRestoration

section AmbientSampling

variable {ι : Type} {oSpec : OracleSpec ι} {StmtIn WitIn StmtOut WitOut Salt : Type}
  {n : ℕ} {pSpec : ProtocolSpec n}

/-- Adding a sampling slot to the ambient interface does not strengthen an SR prover:
its samples can all be routed through the private interface. -/
theorem soundnessFailureProb_mergePrivateCoins
    (init : ProbComp (QueryImpl (srVerifierMessageOracle (StmtIn × Salt) pSpec) Id))
    (impl : QueryImpl oSpec (StateT
      (QueryImpl (srVerifierMessageOracle (StmtIn × Salt) pSpec) Id) ProbComp))
    (langIn : Set StmtIn) (langOut : Set StmtOut)
    (V : Verifier oSpec StmtIn StmtOut pSpec)
    (P : Prover.StateRestoration.Soundness (unifSpec + oSpec)
      StmtIn pSpec (Salt := Salt)) :
    soundnessFailureProb (Salt := Salt) init ((QueryImpl.id' unifSpec).addLift impl)
      langIn langOut (V.liftOracles (targetSpec := unifSpec + oSpec)) P =
    soundnessFailureProb (Salt := Salt) init impl langIn langOut V P.mergeLeft := by
  let challenge := srChallengeQueryImpl' (Statement := StmtIn × Salt) (pSpec := pSpec)
  have htr (x : StmtIn × Salt) (messages : pSpec.Messages) :=
    simulateQ_deriveTranscriptSR_eq
      (((QueryImpl.id' unifSpec).addLift impl : QueryImpl _
        (StateT (QueryImpl (srVerifierMessageOracle (StmtIn × Salt) pSpec) Id) ProbComp)) +
        challenge)
      (impl + challenge) (fun _ => rfl) x messages
  have hmerge := simulateQ_mergeLeft ((QueryImpl.id' unifSpec).liftTarget _) impl challenge P
  simp only [soundnessFailureProb_eq, srSoundnessGame]
  simp only [simulateQ_bind, simulateQ_pure, bind_assoc, pure_bind,
    QueryImpl.addLift_def, QueryImpl.liftTarget_self,
    simulateQ_add_liftComp_sum_right, simulateQ_add_add_liftComp_right]
  simp only [Verifier.liftOracles, Verifier.run]
  rw [hmerge]
  simp only [challenge,
    QueryImpl.addLift_def, QueryImpl.liftTarget_self] at htr
  simp only [htr, OptionT.mk, QueryImpl.simulateQ_add_liftComp_right]
  rfl

/-- A move-bounded SR soundness premise remains valid when private sampling is carried
through an extra ambient slot. The verifier continues to use only its original oracles. -/
theorem soundnessQueryBounded_addPrivateCoins
    (init : ProbComp (QueryImpl (srVerifierMessageOracle (StmtIn × Salt) pSpec) Id))
    (impl : QueryImpl oSpec (StateT
      (QueryImpl (srVerifierMessageOracle (StmtIn × Salt) pSpec) Id) ProbComp))
    (langIn : Set StmtIn) (langOut : Set StmtOut)
    (V : Verifier oSpec StmtIn StmtOut pSpec) (t : ℕ) (ε : ENNReal)
    (hSR : soundnessQueryBounded (Salt := Salt) init impl langIn langOut V (isSrChallengeMove
      (Salt := Salt)) t ε) :
    soundnessQueryBounded (Salt := Salt) init ((QueryImpl.id' unifSpec).addLift impl) langIn
      langOut (V.liftOracles (targetSpec := unifSpec + oSpec))
      (isSrChallengeMove (Salt := Salt)) t ε := by
  intro P hP
  change soundnessFailureProb init _ langIn langOut _ P ≤ ε
  rw [soundnessFailureProb_mergePrivateCoins (Salt := Salt)]
  apply hSR P.mergeLeft
  apply hP.simulateQ_of_step <;> intro q hq <;>
    rcases q with q | ((q | q) | q) <;>
      simp_all [QueryImpl.mergeLeft, publicQuerySelector, isSrChallengeMove]

/-- Lift an SR extractor to the temporary ambient sampling interface. Its supplied logs
are projected back to the original public oracles and SR moves. -/
def addPrivateCoinsExtractor
    (E : Extractor.StateRestoration oSpec StmtIn WitIn WitOut pSpec (Salt := Salt)) :
    Extractor.StateRestoration (unifSpec + oSpec) StmtIn WitIn WitOut pSpec (Salt := Salt) :=
  fun x salt w tr log logV => OptionT.mk
    (liftCompRight (E x salt w tr log.eraseLeft logV.snd).run)

/-- Merging the prover's two sampling slots preserves the SR extraction-failure probability.
The adapter removes entries from the extra sampling slot before passing the logs to `E`. -/
theorem knowledgeSoundnessFailureProb_mergePrivateCoins
    (init : ProbComp (QueryImpl (srVerifierMessageOracle (StmtIn × Salt) pSpec) Id))
    (impl : QueryImpl oSpec (StateT
      (QueryImpl (srVerifierMessageOracle (StmtIn × Salt) pSpec) Id) ProbComp))
    (E : Extractor.StateRestoration oSpec StmtIn WitIn WitOut pSpec (Salt := Salt))
    (relIn : Set (StmtIn × WitIn)) (relOut : Set (StmtOut × WitOut))
    (V : Verifier oSpec StmtIn StmtOut pSpec)
    (P : Prover.StateRestoration.KnowledgeSoundness (unifSpec + oSpec)
      StmtIn WitOut pSpec (Salt := Salt)) :
    knowledgeSoundnessFailureProb (Salt := Salt) init ((QueryImpl.id' unifSpec).addLift impl)
      (addPrivateCoinsExtractor (Salt := Salt) E) relIn relOut
      (V.liftOracles (targetSpec := unifSpec + oSpec)) P =
    knowledgeSoundnessFailureProb (Salt := Salt) init impl E relIn relOut V P.mergeLeft := by
  let challenge := srChallengeQueryImpl' (Statement := StmtIn × Salt) (pSpec := pSpec)
  have htr (x : StmtIn × Salt) (messages : pSpec.Messages) :=
    simulateQ_deriveTranscriptSR_eq
      (((QueryImpl.id' unifSpec).addLift impl : QueryImpl _
        (StateT (QueryImpl (srVerifierMessageOracle (StmtIn × Salt) pSpec) Id) ProbComp)) +
        challenge)
      (impl + challenge) (fun _ => rfl) x messages
  have hlog (x : StmtIn) (tr : pSpec.FullTranscript) :
      (simulateQ loggingOracle
        ((V.liftOracles (targetSpec := unifSpec + oSpec)).run x tr).run).run =
        liftCompRight (V.run x tr).run.withQueryLog >>= fun z =>
          pure (z.1, QueryLog.inr z.2) := by
    change (liftCompRight (V.run x tr).run).withQueryLog = _
    simp only [liftCompRight, withQueryLog_liftComp_right, map_eq_pure_bind]
  simp only [knowledgeSoundnessFailureProb_eq]
  rw [knowledgeSoundnessProverVerifierExp_eq_publicLog (Salt := Salt) V,
    snd_withQueryLog_mergeLeft]
  unfold knowledgeSoundnessProverVerifierExp
  simp only [simulateQ_bind, simulateQ_pure,
    hlog, QueryImpl.addLift_def, QueryImpl.liftTarget_self,
    simulateQ_add_liftComp_sum_right, simulateQ_add_add_liftComp_right, bind_assoc, pure_bind]
  rw [simulateQ_mergeLeft]
  simp only [simulateQ_map, bind_map_left]
  simp only [addPrivateCoinsExtractor, OptionT.run_mk, liftCompRight,
    QueryImpl.simulateQ_add_liftComp_right]
  simp only [challenge,
    QueryImpl.addLift_def, QueryImpl.liftTarget_self] at htr
  simp only [htr, QueryLog.snd_inr]

/-- The same SR extractor works after routing temporary ambient sampling privately. -/
theorem knowledgeSoundnessQueryBoundedWithExtractor_addPrivateCoins
    (init : ProbComp (QueryImpl (srVerifierMessageOracle (StmtIn × Salt) pSpec) Id))
    (impl : QueryImpl oSpec (StateT
      (QueryImpl (srVerifierMessageOracle (StmtIn × Salt) pSpec) Id) ProbComp))
    (E : Extractor.StateRestoration oSpec StmtIn WitIn WitOut pSpec (Salt := Salt))
    (relIn : Set (StmtIn × WitIn)) (relOut : Set (StmtOut × WitOut))
    (V : Verifier oSpec StmtIn StmtOut pSpec) (t : ℕ) (ε : ENNReal)
    (hSR : knowledgeSoundnessQueryBoundedWithExtractor (Salt := Salt) init impl relIn relOut V E
      (isSrChallengeMove (Salt := Salt)) t ε) :
    knowledgeSoundnessQueryBoundedWithExtractor (Salt := Salt) init
      ((QueryImpl.id' unifSpec).addLift impl) relIn relOut
      (V.liftOracles (targetSpec := unifSpec + oSpec))
      (addPrivateCoinsExtractor (Salt := Salt) E) (isSrChallengeMove (Salt := Salt)) t ε := by
  intro P hP
  change knowledgeSoundnessFailureProb init _ _ relIn relOut _ P ≤ ε
  rw [knowledgeSoundnessFailureProb_mergePrivateCoins (Salt := Salt)]
  apply hSR P.mergeLeft
  apply hP.simulateQ_of_step <;> intro q hq <;>
    rcases q with q | ((q | q) | q) <;>
      simp_all [QueryImpl.mergeLeft, publicQuerySelector, isSrChallengeMove]

end AmbientSampling
end Verifier.StateRestoration

/-! ## Derived NARG specializations -/

open OracleComp OracleSpec ProtocolSpec
open scoped NNReal ProbabilityTheory

private theorem withQueryLog_map {ι α β : Type} {spec : OracleSpec ι}
    (f : α → β) (p : OracleComp spec α) :
    (f <$> p).withQueryLog = (fun a => (f a.1, a.2)) <$> p.withQueryLog := by
  simp [withQueryLog, simulateQ_map, WriterT.run_map]

namespace Verifier.StateRestoration
variable {ι : Type} {oSpec : OracleSpec ι}
  {StmtIn WitIn StmtOut WitOut Salt : Type} {n : ℕ} {pSpec : ProtocolSpec n}

/-- The derived NARG verifier reconstructs the transcript using the statement and salt,
then runs the original verifier. The proof consists of the prover messages. -/
def toNARGVerifier (V : Verifier oSpec StmtIn StmtOut pSpec) :
    NARG.Verifier (oSpec + srVerifierMessageOracle (StmtIn × Salt) pSpec)
      (StmtIn × Salt) pSpec.Messages StmtOut :=
  fun x messages => OptionT.mk do
    let transcript ← messages.deriveTranscriptSR (oSpec := oSpec) x
    liftComp (V.run x.1 transcript).run _

variable (init : ProbComp (QueryImpl (srVerifierMessageOracle (StmtIn × Salt) pSpec) Id))
  (impl : QueryImpl oSpec (StateT
    (QueryImpl (srVerifierMessageOracle (StmtIn × Salt) pSpec) Id) ProbComp))

/-- The derived NARG experiment preserves the accepted statement and verifier output. -/
theorem soundnessExperiment_toNARG
    (V : Verifier oSpec StmtIn StmtOut pSpec)
    (P : Prover.StateRestoration.Soundness oSpec StmtIn pSpec (Salt := Salt)) :
    (fun a => a.2.map (a.1, ·)) <$> soundnessExperiment init impl V P =
    Option.map (fun a => (a.1.1, a.2)) <$>
      adaptiveNARGSoundnessExp init
        (impl + srChallengeQueryImpl' (Statement := StmtIn × Salt) (pSpec := pSpec))
        (toNARGVerifier V) P := by
  simp only [soundnessExperiment, adaptiveNARGSoundnessExp, toNARGVerifier,
    AdaptiveGame.run, OptionT.run_mk, liftComp_bind,
    simulateQ_bind, simulateQ_pure, map_bind, QueryImpl.addLift_def, QueryImpl.liftTarget_self,
    simulateQ_add_liftComp_sum_right, simulateQ_add_add_liftComp_right]
  simp [StateT.run'_eq, map_bind,
    QueryImpl.simulateQ_add_liftM_left, Verifier.run]
  rfl

/-- Forgetting the salt in the failure event gives exactly the SR soundness error. -/
theorem soundnessFailureProb_toNARG
    (langIn : Set StmtIn) (langOut : Set StmtOut)
    (V : Verifier oSpec StmtIn StmtOut pSpec)
    (P : Prover.StateRestoration.Soundness oSpec StmtIn pSpec (Salt := Salt)) :
    soundnessFailureProb init impl langIn langOut V P =
      Pr{let out ← (adaptiveNARGSoundnessExp init
        (impl + srChallengeQueryImpl' (Statement := StmtIn × Salt) (pSpec := pSpec))
        (toNARGVerifier V) P)}[nargSoundFailEvent (Prod.fst ⁻¹' langIn) langOut out] := by
  have h := congrArg (fun p => Pr{let out ← p}[nargSoundFailEvent langIn langOut out])
    (soundnessExperiment_toNARG init impl V P)
  simp only [prEvent_map] at h
  convert h using 1
  · unfold soundnessFailureProb
    congr 2
    funext a
    rcases a with ⟨x, out⟩
    cases out <;> simp [soundnessFailureEvent, nargSoundFailEvent, and_comm]
  · congr 3
    funext out
    cases out <;> simp [nargSoundFailEvent]

/-- The derived NARG verifier has the same bounded soundness contract and query selector. -/
theorem soundnessQueryBounded_iff_adaptiveNARGSoundnessQueryBounded
    (langIn : Set StmtIn) (langOut : Set StmtOut)
    (V : Verifier oSpec StmtIn StmtOut pSpec)
    (counts : (oSpec + srVerifierMessageOracle (StmtIn × Salt) pSpec).Domain → Prop)
    [DecidablePred counts] (t : ℕ) (error : ENNReal) :
    soundnessQueryBounded init impl langIn langOut V counts t error ↔
    (toNARGVerifier V).adaptiveNARGSoundnessQueryBounded init
      (impl + srChallengeQueryImpl' (Statement := StmtIn × Salt) (pSpec := pSpec))
      (Prod.fst ⁻¹' langIn) langOut counts t error := by
  unfold NARG.Verifier.adaptiveNARGSoundnessQueryBounded
  unfold soundnessQueryBounded AdaptiveGame.Bounded
  simp only [← soundnessFailureProb_toNARG, soundnessFailureProb]
end Verifier.StateRestoration

namespace Verifier.StateRestoration
variable {ι : Type} {oSpec : OracleSpec ι}
  {StmtIn WitIn StmtOut WitOut Salt : Type} {n : ℕ} {pSpec : ProtocolSpec n}

/-- Include the output witness in the NARG string and return it alongside the verifier output.
This turns the SR output relation into the NARG output language. -/
def toNARGKnowledgeVerifier (V : Verifier oSpec StmtIn StmtOut pSpec) :
    NARG.Verifier (oSpec + srVerifierMessageOracle (StmtIn × Salt) pSpec)
      (StmtIn × Salt) (pSpec.Messages × WitOut) (StmtOut × WitOut) :=
  fun x proof => (fun y => (y, proof.2)) <$> toNARGVerifier V x proof.1

variable [DecidableEq StmtIn] [DecidableEq Salt]
  [∀ i, DecidableEq (pSpec.Message i)] [∀ i, Inhabited (pSpec.Challenge i)]

/-- Recover the transcript from the verifier's challenge log, without issuing queries.
Only the ambient verifier log is passed to the original named SR extractor. The NARG extractor
may also query the verifier-message oracles, but this one never does. -/
def toNARGExtractor
    (E : Extractor.StateRestoration oSpec StmtIn WitIn WitOut pSpec (Salt := Salt)) :
    (StmtIn × Salt) → (pSpec.Messages × WitOut) →
      QueryLog (oSpec + srVerifierMessageOracle (StmtIn × Salt) pSpec) →
      QueryLog (oSpec + srVerifierMessageOracle (StmtIn × Salt) pSpec) →
      OptionT (OracleComp (unifSpec + (oSpec + srVerifierMessageOracle (StmtIn × Salt) pSpec)))
        WitIn :=
  fun x proof logP logV => OptionT.mk <| liftPublicLeft (E x.1 x.2 proof.2
    (FullTranscript.ofMessagesChallenges proof.1 (proof.1.challengesOfLog x logV.snd))
    logP logV.fst).run

omit [DecidableEq StmtIn] [DecidableEq Salt] [∀ i, DecidableEq (pSpec.Message i)]
    [∀ i, Inhabited (pSpec.Challenge i)] in
private theorem runWithLog_toNARGKnowledgeVerifier
    (V : Verifier oSpec StmtIn StmtOut pSpec) (x : StmtIn × Salt)
    (proof : pSpec.Messages × WitOut) :
    (toNARGKnowledgeVerifier V).runWithLog x proof =
      (do
        let cs ← chalTupleUpTo (oSpec := oSpec) x proof.1 ⟨n, Nat.lt_succ_self n⟩
        let tr := FullTranscript.ofMessagesChallenges proof.1
          (fun r => cs ⟨⟨r.val.val, r.val.isLt⟩, r.property⟩)
        let result ← liftComp (V.run x.1 tr).run.withQueryLog
          (oSpec + srVerifierMessageOracle (StmtIn × Salt) pSpec)
        return (result.1.map (·, proof.2),
          QueryLog.inr (canonChalLog x proof.1 ⟨n, Nat.lt_succ_self n⟩ cs) ++
            QueryLog.inl result.2)) := by
  have hLog : (proof.1.deriveTranscriptSR (oSpec := oSpec) x).withQueryLog =
      (do
        let cs ← chalTupleUpTo (oSpec := oSpec) x proof.1 ⟨n, Nat.lt_succ_self n⟩
        pure (show pSpec.FullTranscript from
          FullTranscript.ofMessagesChallenges proof.1
            (fun r => cs ⟨⟨r.val.val, r.val.isLt⟩, r.property⟩),
          QueryLog.inr (canonChalLog x proof.1 ⟨n, Nat.lt_succ_self n⟩ cs))) :=
    logged_deriveTranscriptSRAux_eq (oSpec := oSpec) x proof.1 ⟨n, Nat.lt_succ_self n⟩
  simp only [NARG.Verifier.runWithLog, toNARGKnowledgeVerifier, toNARGVerifier,
    OptionT.run_map, OptionT.run_mk, withQueryLog_map, withQueryLog_bind,
    hLog, withQueryLog_liftComp_left, map_bind, Functor.map_map]
  simp only [bind_assoc, pure_bind, map_eq_pure_bind, Prod.map, id_eq]
end Verifier.StateRestoration

namespace Verifier.StateRestoration
variable {ι : Type} {oSpec : OracleSpec ι}
  {StmtIn WitIn StmtOut WitOut Salt : Type} {n : ℕ} {pSpec : ProtocolSpec n}
  [DecidableEq StmtIn] [DecidableEq Salt]
  [∀ i, DecidableEq (pSpec.Message i)] [∀ i, Inhabited (pSpec.Challenge i)]

private theorem toNARGExtractor_canonLog
    (E : Extractor.StateRestoration oSpec StmtIn WitIn WitOut pSpec (Salt := Salt))
    (x : StmtIn × Salt) (proof : pSpec.Messages × WitOut)
    (cs : pSpec.ChallengesUpTo ⟨n, Nat.lt_succ_self n⟩)
    (logP : QueryLog (oSpec + srVerifierMessageOracle (StmtIn × Salt) pSpec))
    (logV : QueryLog oSpec) :
    (toNARGExtractor E x proof logP
      (QueryLog.inr (canonChalLog x proof.1 ⟨n, Nat.lt_succ_self n⟩ cs) ++
        QueryLog.inl logV)).run =
      liftPublicLeft (E x.1 x.2 proof.2
        (FullTranscript.ofMessagesChallenges proof.1
          (fun r => cs ⟨⟨r.val.val, r.val.isLt⟩, r.property⟩)) logP logV).run := by
  simp [toNARGExtractor, QueryLog.snd_append, QueryLog.fst_append,
    Messages.challengesOfLog_canonChalLog]

variable (init : ProbComp (QueryImpl (srVerifierMessageOracle (StmtIn × Salt) pSpec) Id))
  (impl : QueryImpl oSpec (StateT
    (QueryImpl (srVerifierMessageOracle (StmtIn × Salt) pSpec) Id) ProbComp))

/-- The derived NARG experiment preserves extraction and the accepted output-witness pair. -/
theorem knowledgeSoundnessExperiment_toNARG
    (V : Verifier oSpec StmtIn StmtOut pSpec)
    (E : Extractor.StateRestoration oSpec StmtIn WitIn WitOut pSpec (Salt := Salt))
    (P : Prover.StateRestoration.KnowledgeSoundness
      oSpec StmtIn WitOut pSpec (Salt := Salt)) :
    (fun a => (a.1, a.2.1, a.2.2.1.map (·, a.2.2.2))) <$>
      knowledgeSoundnessExperiment init impl E V P =
    (fun a => (a.1.1, a.2)) <$>
      adaptiveNARGKnowledgeSoundnessExp init
        (impl + srChallengeQueryImpl' (Statement := StmtIn × Salt) (pSpec := pSpec))
        (toNARGKnowledgeVerifier V) (toNARGExtractor E) P := by
  have hDerive (x : StmtIn × Salt) (messages : pSpec.Messages) :
      messages.deriveTranscriptSR (oSpec := oSpec) x = (do
        let cs ← chalTupleUpTo (oSpec := oSpec) x messages ⟨n, Nat.lt_succ_self n⟩
        pure (show pSpec.FullTranscript from
          FullTranscript.ofMessagesChallenges messages
            (fun r => cs ⟨⟨r.val.val, r.val.isLt⟩, r.property⟩))) :=
    Messages.deriveTranscriptSR_eq_chalTupleUpTo x messages
  simp only [knowledgeSoundnessExperiment, adaptiveNARGKnowledgeSoundnessExp,
    runWithLog_toNARGKnowledgeVerifier, AdaptiveGame.runWithExtractor,
    AdaptiveGame.execute, reconstructAndVerifyWithLog,
    liftComp_bind, liftComp_pure,
    bind_assoc, pure_bind, simulateQ_bind, simulateQ_pure,
    toNARGExtractor_canonLog, map_bind, QueryImpl.addLift_def, QueryImpl.liftTarget_self,
    simulateQ_add_liftComp_sum_right, simulateQ_add_add_liftComp_right,
    simulateQ_liftPublicLeft]
  simp [hDerive, QueryImpl.simulateQ_add_liftM_left,
    StateT.run'_eq, map_bind]
end Verifier.StateRestoration

namespace Verifier.StateRestoration
variable {ι : Type} {oSpec : OracleSpec ι}
  {StmtIn WitIn StmtOut WitOut Salt : Type} {n : ℕ} {pSpec : ProtocolSpec n}
  [DecidableEq StmtIn] [DecidableEq Salt]
  [∀ i, DecidableEq (pSpec.Message i)] [∀ i, Inhabited (pSpec.Challenge i)]
  (init : ProbComp (QueryImpl (srVerifierMessageOracle (StmtIn × Salt) pSpec) Id))
  (impl : QueryImpl oSpec (StateT
    (QueryImpl (srVerifierMessageOracle (StmtIn × Salt) pSpec) Id) ProbComp))

/-- SR extraction failure is the derived NARG failure event, with exactly the same named
extractor execution. Reconstruction uses only the logged answers. -/
theorem knowledgeSoundnessFailureProb_toNARG
    (relIn : Set (StmtIn × WitIn)) (relOut : Set (StmtOut × WitOut))
    (V : Verifier oSpec StmtIn StmtOut pSpec)
    (E : Extractor.StateRestoration oSpec StmtIn WitIn WitOut pSpec (Salt := Salt))
    (P : Prover.StateRestoration.KnowledgeSoundness
      oSpec StmtIn WitOut pSpec (Salt := Salt)) :
    knowledgeSoundnessFailureProb init impl E relIn relOut V P =
    Pr{let out ← (adaptiveNARGKnowledgeSoundnessExp init
      (impl + srChallengeQueryImpl' (Statement := StmtIn × Salt) (pSpec := pSpec))
      (toNARGKnowledgeVerifier V) (toNARGExtractor E) P)}[
        nargKSFailEvent {a | (a.1.1, a.2) ∈ relIn} relOut out] := by
  have h := congrArg (fun p => Pr{let out ← p}[nargKSFailEvent relIn relOut out])
    (knowledgeSoundnessExperiment_toNARG init impl V E P)
  simp only [prEvent_map] at h
  have hSR (a : StmtIn × Option WitIn × Option StmtOut × WitOut) :
      nargKSFailEvent relIn relOut (a.1, a.2.1, a.2.2.1.map (·, a.2.2.2)) =
      relationKSFailEvent relIn relOut a := by
    rcases a with ⟨x, wit, out, w⟩
    cases wit <;> cases out <;> rfl
  have hNARG (a : (StmtIn × Salt) × Option WitIn × Option (StmtOut × WitOut)) :
      nargKSFailEvent relIn relOut (a.1.1, a.2) =
      nargKSFailEvent {a | (a.1.1, a.2) ∈ relIn} relOut a := by
    rcases a with ⟨x, wit, out⟩
    cases wit <;> cases out <;> rfl
  simpa only [knowledgeSoundnessFailureProb, hSR, hNARG] using h

/-- The bounded SR knowledge contract is the derived NARG contract. The adapter retains the
extractor's ambient-oracle access and hides reconstruction queries from its original logs. -/
theorem knowledgeSoundnessQueryBoundedWithExtractor_iff_adaptiveNARGKnowledgeSoundness
    (relIn : Set (StmtIn × WitIn)) (relOut : Set (StmtOut × WitOut))
    (V : Verifier oSpec StmtIn StmtOut pSpec)
    (E : Extractor.StateRestoration oSpec StmtIn WitIn WitOut pSpec (Salt := Salt))
    (counts : (oSpec + srVerifierMessageOracle (StmtIn × Salt) pSpec).Domain → Prop)
    [DecidablePred counts] (t : ℕ) (error : ENNReal) :
    knowledgeSoundnessQueryBoundedWithExtractor init impl relIn relOut V E counts t error ↔
    (toNARGKnowledgeVerifier V).adaptiveNARGKnowledgeSoundnessQueryBoundedWithExtractor init
      (impl + srChallengeQueryImpl' (Statement := StmtIn × Salt) (pSpec := pSpec))
      {a | (a.1.1, a.2) ∈ relIn} relOut
      (toNARGExtractor E) counts t error := by
  unfold NARG.Verifier.adaptiveNARGKnowledgeSoundnessQueryBoundedWithExtractor
  unfold knowledgeSoundnessQueryBoundedWithExtractor AdaptiveGame.Bounded
  simp only [← knowledgeSoundnessFailureProb_toNARG, knowledgeSoundnessFailureProb]

/-- The same derived NARG characterization holds for unbounded SR adversaries. -/
theorem knowledgeSoundnessWithExtractor_iff_adaptiveNARGKnowledgeSoundness
    (relIn : Set (StmtIn × WitIn)) (relOut : Set (StmtOut × WitOut))
    (V : Verifier oSpec StmtIn StmtOut pSpec)
    (E : Extractor.StateRestoration oSpec StmtIn WitIn WitOut pSpec (Salt := Salt))
    (error : ENNReal) :
    knowledgeSoundnessWithExtractor init impl relIn relOut V E error ↔
    (toNARGKnowledgeVerifier V).adaptiveNARGKnowledgeSoundnessWithExtractor init
      (impl + srChallengeQueryImpl' (Statement := StmtIn × Salt) (pSpec := pSpec))
      {a | (a.1.1, a.2) ∈ relIn} relOut
      (toNARGExtractor E) error := by
  unfold NARG.Verifier.adaptiveNARGKnowledgeSoundnessWithExtractor
  unfold knowledgeSoundnessWithExtractor
  simp only [knowledgeSoundnessFailureProb_toNARG]
end Verifier.StateRestoration

namespace Verifier.StateRestoration

/-- SR soundness without a query bound is soundness of the same derived NARG verifier. -/
theorem soundness_iff_adaptiveNARGSoundness
    {ι StmtIn StmtOut Salt : Type} {oSpec : OracleSpec ι}
    {n : ℕ} {pSpec : ProtocolSpec n}
    (init : ProbComp (QueryImpl (srVerifierMessageOracle (StmtIn × Salt) pSpec) Id))
    (impl : QueryImpl oSpec (StateT
      (QueryImpl (srVerifierMessageOracle (StmtIn × Salt) pSpec) Id) ProbComp))
    (langIn : Set StmtIn) (langOut : Set StmtOut)
    (V : Verifier oSpec StmtIn StmtOut pSpec) (error : ENNReal) :
    soundness init impl langIn langOut V error ↔
    (toNARGVerifier V).adaptiveNARGSoundness init
      (impl + srChallengeQueryImpl' (Statement := StmtIn × Salt) (pSpec := pSpec))
      (Prod.fst ⁻¹' langIn) langOut error := by
  unfold NARG.Verifier.adaptiveNARGSoundness
  unfold soundness
  simp only [soundnessFailureProb_toNARG]

end Verifier.StateRestoration

/-! ## Ordinary public-coin state restoration -/

namespace IP

/-- An ordinary public-coin verifier's statement and full transcript determine its final
decision. Both `none` and `some false` mean rejection. -/
abbrev Verifier (Statement : Type) {n : ℕ} (pSpec : ProtocolSpec n) :=
  _root_.Verifier []ₒ Statement Bool pSpec

/-- The empty interface has a unique handler, with no state effects. -/
@[simps]
def emptyImpl {σ : Type} : QueryImpl []ₒ (StateT σ ProbComp) where
  toFun q := nomatch q

/-- An SR adversary returns `((𝕩, τ), α)`: the statement, chosen salt, and prover messages.
It queries the single-salt challenge oracles and uses private coins. The empty summand is
only the generic backend's interface adapter. -/
abbrev SRProver (Statement : Type) {Salt : Type} {n : ℕ} (pSpec : ProtocolSpec n) :=
  Prover.StateRestoration.Soundness []ₒ Statement pSpec (Salt := Salt)

/-- An ordinary non-rewinding SR extractor computes `E(𝕩, τ, T, tr_sr)` from the original
statement, chosen salt, final transcript, and SR move-response trace. It may draw private coins
and may fail. It makes no oracle query: it has no prover handle, no private sampling log, and no
access to the verifier-message functions. No running-time bound is imposed. The inputs are those
of [ChiesaYogev2024, Definition 13.2.3], which allows a probabilistic extractor.

The interface is more permissive than both sources. [CO25, Definition 3.14] asks for a
deterministic extractor although the paper's use of it needs randomness, so ArkLib keeps the
randomized form. CO25 also withholds the verifier messages, which the final transcript contains.
A source's extractor is the specialization that satisfies the source's time bound; for CO25 it
also ignores the verifier messages and is deterministic. A theorem that claims a source's notion
must exhibit an extractor of that form. -/
abbrev SRExtractor (Statement Witness : Type) {Salt : Type} {n : ℕ} (pSpec : ProtocolSpec n) :=
  Statement → Salt → pSpec.FullTranscript →
    QueryLog (srVerifierMessageOracle (Statement × Salt) pSpec) →
    OptionT ProbComp Witness

/-- Run an ordinary SR adversary and reconstruct its final transcript using the same
verifier-message functions queried during its moves. -/
def srGame {Statement Salt : Type} {n : ℕ} {pSpec : ProtocolSpec n}
    (P : SRProver Statement pSpec (Salt := Salt)) :
    OracleComp (unifSpec + ([]ₒ + srVerifierMessageOracle (Statement × Salt) pSpec))
      (pSpec.FullTranscript × (Statement × Salt)) :=
  srSoundnessGame (Salt := Salt) P

/-- The internal reduction output relation for Boolean acceptance has a dummy witness. -/
def acceptRelation : Set (Bool × Unit) := {result | result.1 ∈ ({true} : Set Bool)}

/-- Add the unique dummy witness required by the generic reduction game. -/
def SRProver.toReduction {Statement Salt : Type} {n : ℕ} {pSpec : ProtocolSpec n}
    (P : SRProver Statement pSpec (Salt := Salt)) :
    Prover.StateRestoration.KnowledgeSoundness []ₒ Statement Unit pSpec (Salt := Salt) :=
  (fun result => (result.1, result.2, ())) <$> P

/-- Erase the generic game's dummy witness. This does not change any query. -/
def SRProver.ofReduction {Statement Salt : Type} {n : ℕ} {pSpec : ProtocolSpec n}
    (P : Prover.StateRestoration.KnowledgeSoundness
      []ₒ Statement Unit pSpec (Salt := Salt)) :
    SRProver Statement pSpec (Salt := Salt) :=
  (fun result => (result.1, result.2.1)) <$> P

/-- The dummy output witness carries no information. -/
theorem SRProver.toReduction_ofReduction {Statement Salt : Type} {n : ℕ}
    {pSpec : ProtocolSpec n}
    (P : Prover.StateRestoration.KnowledgeSoundness
      []ₒ Statement Unit pSpec (Salt := Salt)) :
    (SRProver.ofReduction P).toReduction = P := by
  unfold Prover.StateRestoration.KnowledgeSoundness at P
  simp only [SRProver.toReduction, SRProver.ofReduction, Functor.map_map]
  have h : (fun result : (Statement × Salt) × pSpec.Messages × Unit =>
      (result.1, result.2.1, ())) = id := by
    funext ⟨x, messages, u⟩
    cases u
    rfl
  rw [h, id_map]

/-- Adapt the ordinary extractor to the general reduction interface. Pass it the statement,
salt, transcript, and SR move-response log, discarding the empty ambient logs and dummy witness. -/
def SRExtractor.toReduction {Statement Witness Salt : Type} {n : ℕ} {pSpec : ProtocolSpec n}
    (E : SRExtractor Statement Witness pSpec (Salt := Salt)) :
    Extractor.StateRestoration []ₒ Statement Witness Unit pSpec (Salt := Salt) :=
  fun x salt _ transcript log _ => OptionT.mk
    (liftComp (E x salt transcript log.snd).run (unifSpec + []ₒ))

section

variable {Statement Witness Salt : Type} {n : ℕ} {pSpec : ProtocolSpec n}
  (init : ProbComp (QueryImpl (srVerifierMessageOracle (Statement × Salt) pSpec) Id))

/-- Extraction failure for an ordinary SR adversary. The dummy witness is introduced only
inside the general backend; the adversary and extractor interfaces do not expose it. -/
noncomputable def srKnowledgeSoundnessFailureProb (relation : Set (Statement × Witness))
    (V : Verifier Statement pSpec) (E : SRExtractor Statement Witness pSpec (Salt := Salt))
    (P : SRProver Statement pSpec (Salt := Salt)) : ENNReal :=
  _root_.Verifier.StateRestoration.knowledgeSoundnessFailureProb (Salt := Salt) init emptyImpl
    E.toReduction relation acceptRelation V P.toReduction

/-- The same named ordinary extractor works in the general dummy-witness game. -/
theorem srKnowledgeSoundnessQueryBoundedWithExtractor_to_generic
    (relation : Set (Statement × Witness)) (V : Verifier Statement pSpec)
    (E : SRExtractor Statement Witness pSpec (Salt := Salt)) (t : ℕ) (error : ENNReal)
    (h : ∀ P : SRProver Statement pSpec (Salt := Salt),
      P.IsQueryBoundP (publicQuerySelector
        (_root_.Verifier.StateRestoration.isSrChallengeMove (Salt := Salt) (oSpec := []ₒ))) t →
      srKnowledgeSoundnessFailureProb (Salt := Salt) init relation V E P ≤ error) :
    _root_.Verifier.StateRestoration.knowledgeSoundnessQueryBoundedWithExtractor (Salt := Salt)
      init emptyImpl relation acceptRelation V E.toReduction
      (_root_.Verifier.StateRestoration.isSrChallengeMove (Salt := Salt)) t error := by
  intro P hP
  unfold Prover.StateRestoration.KnowledgeSoundness at P
  have hBound : (SRProver.ofReduction P).IsQueryBoundP
      (publicQuerySelector (_root_.Verifier.StateRestoration.isSrChallengeMove (Salt := Salt)
        (oSpec := []ₒ))) t := by
    simpa only [SRProver.ofReduction, isQueryBoundP_map_iff] using hP
  have hResult := h (SRProver.ofReduction P) hBound
  unfold srKnowledgeSoundnessFailureProb at hResult
  simp only [SRProver.toReduction_ofReduction] at hResult
  exact hResult

private theorem srKnowledgeSoundnessExp_prEvent
    (V : Verifier Statement pSpec) (E : SRExtractor Statement Witness pSpec (Salt := Salt))
    (P : SRProver Statement pSpec (Salt := Salt)) (base : Statement × Option Bool → Prop) :
    Pr{let a ← (_root_.Verifier.StateRestoration.knowledgeSoundnessExperiment init emptyImpl
      E.toReduction V P.toReduction)}[base (a.1, a.2.2.1)] =
    Pr{let a ← (_root_.Verifier.StateRestoration.soundnessExperiment init emptyImpl V P)}[
      base a] := by
  rw [_root_.Verifier.StateRestoration.knowledgeSoundnessExperiment_prEvent init emptyImpl
    E.toReduction V P.toReduction _ (fun a => base (a.1, a.2.1)) (fun _ _ _ _ => Iff.rfl)]
  simp only [_root_.Verifier.StateRestoration.relationSoundnessExperiment,
    _root_.Verifier.StateRestoration.soundnessExperiment, AdaptiveGame.run,
    SRProver.toReduction, bind_map_left, StateT.run'_eq, simulateQ_bind, simulateQ_pure,
    StateT.run_bind, StateT.run_pure, map_bind, map_pure, bind_assoc]

end

section Families

variable {Statement Witness : Type} {Salt : ℕ → ℕ → Type}
  {rounds : ℕ → ℕ → ℕ} {pSpec : ∀ s n, ProtocolSpec (rounds s n)}
  (init : ∀ s n, ProbComp
    (QueryImpl (srVerifierMessageOracle (Statement × Salt s n) (pSpec s n)) Id))
  (V : ∀ s n, Verifier Statement (pSpec s n))

/-- **[ChiesaYogev2024, state-restoration soundness]** SR soundness for every public salt-size
parameter `s`, instance-size bound `n`, and move budget `t`. The salt carrier and challenge
sampler may depend on `s,n`. Guarding the final decision implements the joint event
`size x ≤ n ∧ x ∉ language ∧ accepted`; it does not condition or truncate the game. -/
def srSoundness (language : Set Statement) (size : Statement → ℕ)
    (error : ℕ → ℕ → ℕ → ENNReal) : Prop :=
  ∀ s n t, _root_.Verifier.StateRestoration.soundnessQueryBounded (Salt := Salt s n)
    (init s n) emptyImpl language {true} ((V s n).restrictSize size n)
    (_root_.Verifier.StateRestoration.isSrChallengeMove (Salt := Salt s n)) t (error s n t)

/-- The state-restoration bound for a supplied non-rewinding extractor family, for every
salt-size parameter `s`, instance-size bound `n`, move budget, and adversary. The family may
depend on `s` and `n`; no efficiency guarantee is imposed. -/
def srKnowledgeSoundnessWithExtractor (relation : Set (Statement × Witness)) (size : Statement → ℕ)
    (E : ∀ s n, SRExtractor Statement Witness (pSpec s n) (Salt := Salt s n))
    (error : ℕ → ℕ → ℕ → ENNReal) : Prop :=
  ∀ s n t (P : SRProver Statement (pSpec s n) (Salt := Salt s n)),
    P.IsQueryBoundP (publicQuerySelector
      (_root_.Verifier.StateRestoration.isSrChallengeMove (Salt := Salt s n) (oSpec := []ₒ))) t →
    srKnowledgeSoundnessFailureProb (init s n) relation ((V s n).restrictSize size n)
      (E s n) P ≤ error s n t

/-- **[ChiesaYogev2024, state-restoration knowledge soundness]** One non-rewinding extractor
family satisfies `srKnowledgeSoundnessWithExtractor`. With no resource bound on the
extractor, classical witness selection gives an extractor from soundness for the relation's
language. See `IP.srKnowledgeSoundness_iff_srSoundness` for this equivalence. -/
def srKnowledgeSoundness (relation : Set (Statement × Witness)) (size : Statement → ℕ)
    (error : ℕ → ℕ → ℕ → ENNReal) : Prop :=
  ∃ E, srKnowledgeSoundnessWithExtractor init V relation size E error

/-- Unrestricted existential SR extraction is equivalent to soundness for the input language. -/
theorem srKnowledgeSoundness_iff_srSoundness
    (relation : Set (Statement × Witness)) (size : Statement → ℕ)
    (error : ℕ → ℕ → ℕ → ENNReal) :
    srKnowledgeSoundness init V relation size error ↔
      srSoundness init V relation.language size error := by
  let base := _root_.Verifier.StateRestoration.soundnessFailureEvent relation.language {true}
  constructor
  · rintro ⟨E, hE⟩ s n t P hP
    change Pr{let a ← (_root_.Verifier.StateRestoration.soundnessExperiment
      (init s n) emptyImpl ((V s n).restrictSize size n) P)}[base a] ≤ _
    rw [← srKnowledgeSoundnessExp_prEvent (init s n) _ (E s n) P base]
    refine (prEvent_mono _ _ _ ?_).trans (hE s n t P hP)
    rintro ⟨x, w, _ | y, u⟩ h
    · exact False.elim h
    · apply (relationKSFailEvent_iff _ _ _ _ _ _).2
      exact ⟨fun v _ => (Set.not_mem_language_iff _ _).1 h.2 v,
        y, rfl, h.1⟩
  · intro h
    let E : ∀ s n, SRExtractor Statement Witness (pSpec s n) (Salt := Salt s n) :=
      fun _ _ x _ _ _ => OptionT.mk (pure (relation.chooseWitness x))
    refine ⟨E, fun s n t P hP => ?_⟩
    have hc (x : Statement) (y : Option Bool) (u : Unit) :
        relationKSFailEvent relation acceptRelation (x, relation.chooseWitness x, y, u) ↔
          base (x, y) := by
      rw [relationKSFailEvent_iff, Set.forall_mem_chooseWitness_notMem_iff]
      cases y <;> simp [base, _root_.Verifier.StateRestoration.soundnessFailureEvent,
        acceptRelation, and_comm]
    have hm := srKnowledgeSoundnessExp_prEvent (init s n)
      ((V s n).restrictSize size n) (E s n) P base
    change Pr{let a ← (_root_.Verifier.StateRestoration.knowledgeSoundnessExperiment
      (init s n) emptyImpl (E s n).toReduction ((V s n).restrictSize size n) P.toReduction)}[
      relationKSFailEvent relation acceptRelation a] ≤ _
    have he : Pr{let a ← (_root_.Verifier.StateRestoration.knowledgeSoundnessExperiment
        (init s n) emptyImpl (E s n).toReduction ((V s n).restrictSize size n) P.toReduction)}[
        relationKSFailEvent relation acceptRelation a] =
        Pr{let a ← (_root_.Verifier.StateRestoration.soundnessExperiment
          (init s n) emptyImpl ((V s n).restrictSize size n) P)}[base a] := by
      rw [← hm]
      simp only [_root_.Verifier.StateRestoration.knowledgeSoundnessExperiment,
        AdaptiveGame.runWithExtractor, AdaptiveGame.execute, E, SRExtractor.toReduction,
        OptionT.run_mk, liftComp_pure, simulateQ_pure, simulateQ_bind,
        StateT.run'_eq, StateT.run_bind, StateT.run_pure, map_bind, map_pure,
        bind_assoc, pure_bind, hc]
    exact he.le.trans (h s n t P hP)

end Families

end IP
