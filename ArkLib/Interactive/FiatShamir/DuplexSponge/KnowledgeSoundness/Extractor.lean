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

A DSFS proof `(salt, path)` is the salted Fiat–Shamir path `⟨salt, path⟩`. The maps
`proofTranscript` and `saltedTranscript` identify the two transcripts, and `saltedFamily`
reindexes the prover's output type along them. When the log translation succeeds, `d2sExtractor`
passes the decoded witness to `E` unchanged.

`d2sExtractor codec E` turns a straight-line extractor `E` for salted Fiat–Shamir into a
straight-line extractor for DSFS. It makes no sponge queries.

1. `TraceTransform.d2sTrace` translates the tagged prover and verifier logs. It recovers the
   verifier-message keys and completes their encoded replies with private coins. If translation
   fails, the extractor returns `none`.
2. `translatedKeyedCache` reads the keyed challenges from the translated logs.
3. The extractor runs `E` on those logs. The handler `extractorKeyedImpl` answers keyed queries
   from the cache. At a missing key it draws a uniform challenge with private coins and caches it.

Key recovery uses BackTrack and `Codec.parse` to recover the encoded prover messages.
The extractor is computable.
-/

@[expose] public section

namespace Interactive.DuplexSponge

open OracleComp OracleSpec Interaction PFunctor FreeM Interaction.TwoParty.Lens

variable {ι StmtIn U : Type} {ambient : OracleSpec ι} {δ : Nat} {protocol : ProtocolSpec}

/-! ## The Fiat–Shamir logs -/

section Logs

variable [SpongeSize U] [SpongeUnit U] [DecidableEq StmtIn] [DecidableEq U]
  [DecidableEq (ChallengeNode plainRoles protocol)]

/-- Complete a salted path with the challenges of a keyed cache, if all are cached. -/
def keyedView (keyed : (keyedChallengeSpec StmtIn (saltedProtocol U δ protocol)).QueryCache)
    (stmt : StmtIn) (path : Path (saltedProtocol U δ protocol)) :
    Option (TranscriptAt plainRoles (saltedProtocol U δ protocol) path) :=
  completeWith (saltedProtocol U δ protocol) path fun q => keyed (stmt, q)

end Logs

/-! ## Answering the extractor's keyed queries -/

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
    {DecodedWit : Type}
    (E : Extractor.StraightLine (ambient + keyedChallengeSpec StmtIn (saltedProtocol U δ protocol))
      (ProtocolSpec.narg (Path (saltedProtocol U δ protocol))) StmtIn WitIn DecodedWit) :
    Extractor.StraightLine (ambient + duplexSpongeOracle StmtIn U)
      (ProtocolSpec.narg (Proof U δ protocol)) StmtIn WitIn DecodedWit :=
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
