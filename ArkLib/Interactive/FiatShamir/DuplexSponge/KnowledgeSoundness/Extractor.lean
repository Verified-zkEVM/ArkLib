/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen, Yuxi Zheng, Michele Orrù
-/
module

public import ArkLib.Interactive.FiatShamir.DuplexSponge.Soundness.TranslatedProver
public import ArkLib.Interactive.FiatShamir.DuplexSponge.Soundness.WordIntertwining
public import ArkLib.Interactive.FiatShamir.DuplexSponge.Soundness.DirectVerifier
public import ArkLib.Interactive.FiatShamir.Extractor
public import ArkLib.Interactive.FiatShamir.DuplexSponge.Soundness.TraceTransform

/-!
# The duplex-sponge knowledge extractor

`d2sExtractor` translates the tagged prover and verifier logs with `TraceTransform.d2sTrace`
and runs the salted Fiat–Shamir extractor on the translated logs.

## References

* [Chiesa, A. and Orrù, M., *A Fiat–Shamir Transformation From Duplex Sponges*][CO25],
  Section 6.2.

## Proofs and transcripts

A DSFS proof `(salt, path)` is the salted Fiat–Shamir path `⟨salt, path⟩`. Prover outputs,
witness types and output decoders transport along this identification (`proofTranscript`,
`saltedTranscript`, `saltedFamily`).

`dsfsExtractor E` turns a straight-line extractor `E` of the salted Fiat–Shamir verifier into a
straight-line extractor of the DSFS verifier. It makes no sponge query:

1. it replays the simulator's bookkeeping on the sponge entries of the prover's and then the
   verifier's log (`replaySpongeLog`);
2. it draws uniform words at the word keys of the programmed blocks and writes the programmed
   blocks into them (`fillWords`), and reads the keyed challenges off these words
   (`keyedCacheOf`);
3. it rebuilds the prover's Fiat–Shamir log (`fiatShamirProverLog`): world entries are copied,
   and a keyed entry is inserted where a word key is first programmed; it completes the salted
   path with the keyed challenges and rebuilds the verifier's Fiat–Shamir log
   (`FiatShamir.verifierLog`);
4. it runs `E`, answering its keyed queries from the keyed challenges and, at other keys, with
   lazily cached uniform challenges drawn from its private coins (`extractorKeyedImpl`).

Steps 3 and 4 form `extractWithWords`, whose interface has no sponge oracle.

The replay uses BackTrack and `Codec.parse` to recover the encoded prover messages.
The remaining `noncomputable` declarations use classical equality in the programmed-key cache;
key recovery does not choose an existential transcript.
-/

@[expose] public section

namespace Interactive.DuplexSponge

open OracleComp OracleSpec Interaction PFunctor FreeM Interaction.TwoParty.Lens

variable {ι StmtIn U : Type} {ambient : OracleSpec ι} {δ : Nat} {protocol : ProtocolSpec}

/-! ## Replaying the simulator on a query log -/

section Replay

variable [SpongeSize U] [SpongeUnit U] [DecidableEq StmtIn] [DecidableEq U]

/-- The simulator state after a sponge query with the given answer. A cached query leaves the
state unchanged. A fresh answer is recorded in the table; a fresh forward answer at the honest
input of a squeeze key not yet programmed also programs that key. This is the bookkeeping of
`simulatorImpl`, with the sampled values read from the answer. -/
noncomputable def replaySpongeEntry (codec : Codec protocol U)
    (sim : SimulatorState StmtIn U δ protocol) :
    (q : (duplexSpongeOracle StmtIn U).Domain) → (duplexSpongeOracle StmtIn U).Range q →
      SimulatorState StmtIn U δ protocol
  | .inl stmt, value =>
      match sim.table.hashLookup stmt with
      | some _ => sim
      | none => { sim with table := .hash stmt value :: sim.table }
  | .inr (.inl input), output =>
      match sim.table.forwardLookup input with
      | some _ => sim
      | none =>
          match freshSqueezeKey codec sim input with
          | some key =>
              { table := .forward input output :: sim.table
                programmed := (key, output) :: sim.programmed }
          | none => { sim with table := .forward input output :: sim.table }
  | .inr (.inr output), input =>
      match sim.table.inverseLookup output with
      | some _ => sim
      | none => { sim with table := .inverse input output :: sim.table }

/-- Replay one entry of a public log: world entries leave the simulator state unchanged. -/
noncomputable def replayLogEntry (codec : Codec protocol U)
    (sim : SimulatorState StmtIn U δ protocol) :
    ((t : (ambient + duplexSpongeOracle StmtIn U).Domain) ×
      (ambient + duplexSpongeOracle StmtIn U).Range t) → SimulatorState StmtIn U δ protocol
  | ⟨.inl _, _⟩ => sim
  | ⟨.inr q, answer⟩ => replaySpongeEntry codec sim q answer

/-- Replay the sponge entries of a public log, oldest first, from a simulator state. -/
noncomputable def replaySpongeLog (codec : Codec protocol U)
    (sim : SimulatorState StmtIn U δ protocol)
    (log : QueryLog (ambient + duplexSpongeOracle StmtIn U)) :
    SimulatorState StmtIn U δ protocol :=
  log.foldl (replayLogEntry codec) sim

end Replay

/-! ## The Fiat–Shamir logs -/

section Logs

variable [SpongeSize U] [SpongeUnit U] [DecidableEq StmtIn] [DecidableEq U]
  [DecidableEq (ChallengeNode plainRoles protocol)]

/-- The word key whose first block a sponge query programs, if it does: a fresh forward query at
the honest input of a squeeze key not yet programmed, when no block of that key's word is
programmed yet. The translated prover makes its keyed query exactly at such a sponge query. -/
noncomputable def firstProgrammedWordKey (codec : Codec protocol U)
    (sim : SimulatorState StmtIn U δ protocol) :
    (duplexSpongeOracle StmtIn U).Domain →
      Option (StmtIn × Vector U δ × ChallengeNode plainRoles protocol)
  | .inr (.inl input) =>
      match sim.table.forwardLookup input with
      | some _ => none
      | none => (freshSqueezeKey codec sim input).bind fun key =>
          if sim.programmed.any (fun entry => decide (entry.1.wordKey = key.wordKey)) then none
          else some key.wordKey
  | _ => none

/-- The keyed Fiat–Shamir entry of a word key, read from a keyed cache. -/
def keyedEntry (keyed : (keyedChallengeSpec StmtIn (saltedProtocol U δ protocol)).QueryCache)
    (key : StmtIn × Vector U δ × ChallengeNode plainRoles protocol) :
    Option ((t : (ambient + keyedChallengeSpec StmtIn (saltedProtocol U δ protocol)).Domain) ×
      (ambient + keyedChallengeSpec StmtIn (saltedProtocol U δ protocol)).Range t) :=
  (keyed (key.1, saltedNode key.2.1 key.2.2)).map fun challenge =>
    ⟨.inr (key.1, saltedNode key.2.1 key.2.2), challenge⟩

/-- The public log of the translated prover read off the DSFS adversary's public log: world
entries are copied, and the keyed entry of a word key, with its cached challenge, is inserted at
the sponge entry that first programs a block of that word. -/
noncomputable def fiatShamirProverLog (codec : Codec protocol U)
    (keyed : (keyedChallengeSpec StmtIn (saltedProtocol U δ protocol)).QueryCache) :
    SimulatorState StmtIn U δ protocol → QueryLog (ambient + duplexSpongeOracle StmtIn U) →
      QueryLog (ambient + keyedChallengeSpec StmtIn (saltedProtocol U δ protocol))
  | _, [] => []
  | sim, ⟨.inl q, answer⟩ :: log =>
      ⟨.inl q, answer⟩ :: fiatShamirProverLog codec keyed sim log
  | sim, ⟨.inr q, answer⟩ :: log =>
      let rest := fiatShamirProverLog codec keyed (replaySpongeEntry codec sim q answer) log
      match (firstProgrammedWordKey codec sim q).bind (keyedEntry keyed) with
      | some entry => entry :: rest
      | none => rest

/-- Complete a salted path with the challenges of a keyed cache, if all are cached. -/
def keyedView (keyed : (keyedChallengeSpec StmtIn (saltedProtocol U δ protocol)).QueryCache)
    (stmt : StmtIn) (path : Path (saltedProtocol U δ protocol)) :
    Option (TranscriptAt plainRoles (saltedProtocol U δ protocol) path) :=
  completeWith (saltedProtocol U δ protocol) path fun q => keyed (stmt, q)

end Logs

/-! ## The extractor -/

section Extractor

variable [SpongeSize U] [SpongeUnit U] [DecidableEq StmtIn] [DecidableEq U]
  [DecidableEq (ChallengeNode plainRoles protocol)]
  [DecidableEq (ChallengeNode plainRoles (saltedProtocol U δ protocol))]
  [∀ q, SampleableType (challengeSpec plainRoles (saltedProtocol U δ protocol) q)]

/-- Uniform keyed challenges drawn from private coins. -/
def keyedUniform :
    QueryImpl (keyedChallengeSpec StmtIn (saltedProtocol U δ protocol))
      (OracleComp (unifSpec + ambient)) where
  toFun key := liftComp ($ᵗ (keyedChallengeSpec StmtIn (saltedProtocol U δ protocol) key)) _

/-- The extractor's answers to the queries of a Fiat–Shamir extractor: private coins and world
queries are forwarded; keyed queries are answered from a keyed cache, and on a miss with a
uniform challenge drawn from the private coins and cached. Its target interface has no sponge. -/
def extractorKeyedImpl :
    QueryImpl (unifSpec + (ambient + keyedChallengeSpec StmtIn (saltedProtocol U δ protocol)))
      (StateT (keyedChallengeSpec StmtIn (saltedProtocol U δ protocol)).QueryCache
        (OracleComp (unifSpec + ambient))) where
  toFun
  | .inl n => StateT.lift (query (spec := unifSpec + ambient) (.inl n))
  | .inr (.inl q) => StateT.lift (query (spec := unifSpec + ambient) (.inr q))
  | .inr (.inr key) => (keyedUniform (ambient := ambient)).withCaching key

/-- The extraction step after the challenge words are fixed: read the keyed challenges off the
words, rebuild the translated prover's log and the salted Fiat–Shamir verifier's log, and run `E`
on the salted transcript, answering its keyed queries from the keyed challenges and lazily sampled
uniform challenges. It fails when a challenge of the salted path is missing. Its interface has
no sponge. -/
noncomputable def extractWithWords (codec : Codec protocol U)
 {WitIn : Type}
    {WitOut : Transcript (ProtocolSpec.narg (Proof U δ protocol)) → Type}
    (E : Extractor.StraightLine (ambient + keyedChallengeSpec StmtIn (saltedProtocol U δ protocol))
      (ProtocolSpec.narg (Path (saltedProtocol U δ protocol))) StmtIn WitIn (saltedFamily WitOut))
    (stmt : StmtIn) (tr : Transcript (ProtocolSpec.narg (Proof U δ protocol)))
    (out : WitOut tr) (proveLog : QueryLog (ambient + duplexSpongeOracle StmtIn U))
    (verifyLog : QueryLog ambient) (words : (challengeWordSpec StmtIn U δ codec).QueryCache) :
    OracleComp (unifSpec + ambient) (Option WitIn) :=
  let keyed := keyedCacheOf words
  match keyedView keyed stmt (saltedPath tr.1) with
  | none => pure none
  | some view =>
      (simulateQ (extractorKeyedImpl (ambient := ambient))
        (E stmt (saltedTranscript tr) out (fiatShamirProverLog codec keyed {} proveLog)
          (FiatShamir.verifierLog stmt view verifyLog)).run).run' keyed

variable [∀ n, SampleableType (Vector U n)]

/-- **The DSFS extractor of a salted Fiat–Shamir extractor.** It replays the simulator's
bookkeeping on the sponge entries of the prover's and the verifier's logs, draws uniform words at
the word keys of the programmed blocks with those blocks written in (`fillWords`), and runs
`extractWithWords` on them with the world entries of the verifier's log. It makes no sponge
query. The replay runs BackTrack and the supplied message parser; classical equality in the
programmed-key cache is the remaining noncomputable operation. -/
noncomputable def dsfsExtractor (codec : Codec protocol U)
 {WitIn : Type}
    {WitOut : Transcript (ProtocolSpec.narg (Proof U δ protocol)) → Type}
    (E : Extractor.StraightLine (ambient + keyedChallengeSpec StmtIn (saltedProtocol U δ protocol))
      (ProtocolSpec.narg (Path (saltedProtocol U δ protocol))) StmtIn WitIn (saltedFamily WitOut)) :
    Extractor.StraightLine (ambient + duplexSpongeOracle StmtIn U)
      (ProtocolSpec.narg (Proof U δ protocol)) StmtIn WitIn WitOut :=
  fun stmt tr out proveLog verifyLog => OptionT.mk do
    let sim := replaySpongeLog codec (replaySpongeLog codec {} proveLog) verifyLog
    let words ← liftComp (fillWords codec sim) (unifSpec + (ambient + duplexSpongeOracle StmtIn U))
    liftComp (extractWithWords codec E stmt tr out proveLog verifyLog.fst words)
      (unifSpec + (ambient + duplexSpongeOracle StmtIn U))

end Extractor

/-! ## The D2STrace extractor -/

section TraceExtractor

/-- Express a D2STrace output log in the salted canonical FS interface, without changing its
order or dropping repeated queries. -/
def saltedLog (log : QueryLog (ambient + TraceTransform.targetSpec StmtIn U δ protocol)) :
    QueryLog (ambient + keyedChallengeSpec StmtIn (saltedProtocol U δ protocol)) :=
  log.map fun
  | ⟨.inl q, answer⟩ => ⟨.inl q, answer⟩
  | ⟨.inr key, answer⟩ =>
    ⟨.inr (key.1, saltedNode key.2.1 key.2.2), keyedOfChallenge key answer⟩

variable [DecidableEq StmtIn]
  [DecidableEq (ChallengeNode plainRoles (saltedProtocol U δ protocol))]

/-- Read the keyed replies from a translated log into the source extractor's oracle cache.
Ambient entries are passed to the extractor in the log and do not enter this cache. -/
def translatedKeyedCache
    (log : QueryLog (ambient + keyedChallengeSpec StmtIn (saltedProtocol U δ protocol))) :
    (keyedChallengeSpec StmtIn (saltedProtocol U δ protocol)).QueryCache :=
  log.foldl (fun cache entry => match entry with
    | ⟨.inl _, _⟩ => cache
    | ⟨.inr key, answer⟩ => cache.cacheQuery key answer) ∅

variable [SpongeSize U] [SpongeUnit U] [DecidableEq U]
  [DecidableEq (ChallengeNode plainRoles protocol)] [SampleableType U]
  [∀ q, SampleableType (challengeSpec plainRoles (saltedProtocol U δ protocol) q)]

/-- Translate the tagged prover and verifier logs with D2STrace, then run the
canonical FS extractor. BackTrack recovers verifier-message keys; LookAhead completes their
encoded replies with private coins. The source extractor receives the translated logs in order
and queries the recovered cache, drawing fresh uniform replies only at missing keys.

A failed trace translation returns `none`. This extractor makes no public sponge query. -/
def d2sExtractor (codec : Codec protocol U)
    {WitIn : Type}
    {WitOut : Transcript (ProtocolSpec.narg (Proof U δ protocol)) → Type}
    (E : Extractor.StraightLine (ambient + keyedChallengeSpec StmtIn (saltedProtocol U δ protocol))
      (ProtocolSpec.narg (Path (saltedProtocol U δ protocol))) StmtIn WitIn (saltedFamily WitOut)) :
    Extractor.StraightLine (ambient + duplexSpongeOracle StmtIn U)
      (ProtocolSpec.narg (Proof U δ protocol)) StmtIn WitIn WitOut :=
  fun stmt tr out proveLog verifyLog => OptionT.mk do
    let tagged := proveLog.map (false, ·) ++ verifyLog.map (true, ·)
    let unitSampler : QueryImpl (Unit →ₒ U) ProbComp := ⟨fun _ => $ᵗ U⟩
    let translated ← liftComp
      (simulateQ unitSampler (TraceTransform.d2sTrace (δ := δ) codec tagged).run)
      (unifSpec + (ambient + duplexSpongeOracle StmtIn U))
    match translated with
    | none => pure none
    | some translated =>
      let proverLog := saltedLog (translated.filterMap fun (tag, entry) =>
        if tag then none else some entry)
      let verifierLog := saltedLog (translated.filterMap fun (tag, entry) =>
        if tag then some entry else none)
      let cache := translatedKeyedCache (proverLog ++ verifierLog)
      liftComp
        ((simulateQ (extractorKeyedImpl (ambient := ambient))
          (E stmt (saltedTranscript tr) out proverLog verifierLog).run).run' cache)
        (unifSpec + (ambient + duplexSpongeOracle StmtIn U))


end TraceExtractor

end Interactive.DuplexSponge
