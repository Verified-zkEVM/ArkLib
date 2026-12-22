/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen, Yuxi Zheng, Michele Orrù
-/
module

public import ArkLib.Interactive.FiatShamir.DuplexSponge.KnowledgeSoundness.ExtractionFiatShamir

/-!
# The extraction tail from a completed trace

The two phases of D2STrace keep their tags through cache readback. When they supply
the prover log, verifier log, and cache of the direct word game, the two extraction
tails have the same output law.

## Main results

* `TraceTransform.traceFromCache_uniformTag` preserves the tag of every entry in a phase.
* `run_nativeCacheExtractionTail_evalDistEq_keyed` identifies the two extraction tails.
-/

@[expose] public section

namespace Interactive.DuplexSponge

open OracleComp OracleSpec Interaction PFunctor FreeM Interaction.TwoParty.Lens
open D2SQuery TraceTransform

variable {ι StmtIn StmtOut U : Type} {ambient : OracleSpec ι}
  {δ : Nat} {protocol : ProtocolSpec}

local notation "Word" codec => challengeWordSpec StmtIn U δ codec
local notation "FS" => ambient + keyedChallengeSpec StmtIn (saltedProtocol U δ protocol)
local notation "Source" => ambient + targetSpec StmtIn U δ protocol
local notation "Full" => unifSpec + (ambient + duplexSpongeOracle StmtIn U)

section UniformTag

variable [SpongeSize U] [SpongeUnit U] [DecidableEq StmtIn] [DecidableEq U]

/-- Trace readback preserves a uniform phase tag, including on repeated log entries. -/
theorem TraceTransform.traceFromCache_uniformTag {Tag : Type}
    (codec : Codec protocol U) (occurrences : SpongeTable StmtIn U)
    (cache : (Word codec).QueryCache) (tag : Tag)
    (log : (ambient + duplexSpongeOracle StmtIn U).QueryLog)
    {translated : TaggedLog Tag Source}
    (h : traceFromCache codec occurrences cache (log.map (tag, ·)) = some translated) :
    translated = (translated.map Prod.snd).map (tag, ·) := by
  induction log generalizing translated with
  | nil =>
    change some [] = some translated at h
    cases h
    rfl
  | cons entry rest ih =>
    rcases entry with ⟨q | stmt | input | output, reply⟩
    · cases ht : traceFromCache codec occurrences cache (rest.map (tag, ·)) with
      | none => simp [traceFromCache, ht] at h
      | some tail =>
        rw [List.map_cons, traceFromCache, ht] at h
        have hh : (tag, ⟨.inl q, reply⟩) :: tail = translated := Option.some.inj h
        subst translated
        exact congrArg (List.cons (tag, ⟨.inl q, reply⟩)) (ih ht)
    · exact ih h
    · cases hp : backtrackSqueezeKey (δ := δ) codec occurrences input with
      | err => simp [traceFromCache, hp] at h
      | noResult => exact ih (by simpa only [List.map_cons, traceFromCache, hp] using h)
      | some key =>
        by_cases hb : key.block = 0
        · cases hc : cache (key.stmt, key.salt, key.node) with
          | none => simp [traceFromCache, hp, hb, hc] at h
          | some answer =>
            cases ht : traceFromCache codec occurrences cache (rest.map (tag, ·)) with
            | none => simp [traceFromCache, hp, hb, hc, ht] at h
            | some tail =>
              simp only [List.map_cons, traceFromCache, hp, hb, ne_eq, not_true_eq_false,
                ite_false, hc, ht] at h
              have hh : (tag, ⟨.inr (key.stmt, key.salt, key.node), answer.1⟩) :: tail =
                  translated := Option.some.inj h
              subst translated
              exact congrArg (List.cons (tag, ⟨.inr (key.stmt, key.salt, key.node), answer.1⟩))
                (ih ht)
        · exact ih (by simpa [traceFromCache, hp, hb] using h)
    · exact ih h

end UniformTag

/-- Completing the salted path with the keyed cache prepends the salt to the word view. -/
private theorem keyedView_of_wordView
    (codec : Codec protocol U) (cache : (Word codec).QueryCache)
    (stmt : StmtIn) (proof : Proof U δ protocol)
    (view : TranscriptAt plainRoles protocol proof.2)
    (hview : completeWith protocol proof.2 (fun q => (cache (stmt, proof.1, q)).map Prod.fst) =
      some view) :
    keyedView (keyedCacheOf cache) stmt (saltedPath proof) =
      some (TranscriptAt.prepend (a := .message (Vector U δ)) (rest := fun _ => protocol)
        proof.1 view) := by
  change ((TranscriptAt.prepend (a := .message (Vector U δ)) (rest := fun _ => protocol)
      proof.1) <$>
    completeWith protocol proof.2 (fun q => (cache (stmt, proof.1, q)).map Prod.fst)) = _
  rw [hview]
  rfl

section Extraction

variable [SpongeSize U] [DecidableEq StmtIn]
  [DecidableEq (ChallengeNode plainRoles (saltedProtocol U δ protocol))]
  [∀ q, SampleableType (challengeSpec plainRoles (saltedProtocol U δ protocol) q)]
  {ProverOut WitOut : Transcript (ProtocolSpec.narg (Proof U δ protocol)) → Type}
  {WitIn DecodedWit : Type}

/-- Once the translated trace supplies the prover log, verifier log and replies of the word
game, both extraction tails run the same extractor from the same ambient state. -/
theorem run_nativeCacheExtractionTail_evalDistEq_keyed
    (D : StmtIn → Extractor.OutputDecoder (roles := plainRoles)
      (protocol := ProtocolSpec.narg (Proof U δ protocol)) (ProverOut := ProverOut)
      (WitOut := WitOut) StmtOut DecodedWit)
    (E : Extractor.StraightLine (ambient + keyedChallengeSpec StmtIn (saltedProtocol U δ protocol))
      (ProtocolSpec.narg (Path (saltedProtocol U δ protocol))) StmtIn WitIn (saltedFamily WitOut))
    (codec : Codec protocol U) (world : StatefulOracle unifSpec ambient)
    (x : StmtIn × (proof : Proof U δ protocol) × ProverOut ⟨proof, ()⟩)
    (slog : (Full).QueryLog) (vlog : (ambient + duplexSpongeOracle StmtIn U).QueryLog)
    (decision : Option StmtOut × ambient.QueryLog) (a : world.State)
    (cache : (Word codec).QueryCache)
    (pLog vLog : (Source).QueryLog) (view : TranscriptAt plainRoles protocol x.2.1.2)
    (hcache : translatedKeyedCache (saltedLog pLog ++ saltedLog vLog) = keyedCacheOf cache)
    (hview : completeWith protocol x.2.1.2
      (fun q => (cache (x.1, x.2.1.1, q)).map Prod.fst) = some view)
    (hlog : saltedLog vLog = FiatShamir.verifierLog x.1
      (TranscriptAt.prepend (a := .message (Vector U δ)) (rest := fun _ => protocol)
        x.2.1.1 view) decision.2) :
    (simulateQ world.withImports.impl
      (extractionTailWithTranslation D E ((x, slog), (decision.1, vlog))
        (pure (some (pLog.map (false, ·) ++ vLog.map (true, ·)))))).run' a =ᵈ
    keyedExtractionTail D E world x (saltedLog pLog) decision (a, keyedCacheOf cache) := by
  have hk := keyedView_of_wordView codec cache x.1 x.2.1 view hview
  have hleft : List.filterMap (fun (tag, entry) => if tag then none else some entry)
      (pLog.map (false, ·) ++ vLog.map (true, ·)) = pLog := by
    simp [List.filterMap_map]
  have hright : List.filterMap (fun (tag, entry) => if tag then some entry else none)
      (pLog.map (false, ·) ++ vLog.map (true, ·)) = vLog := by
    simp [List.filterMap_map]
  rcases decision with ⟨_ | t, dlog⟩
  · simp only [extractionTailWithTranslation, keyedExtractionTail, LawfulMonad.pure_bind,
      simulateQ_pure, StateT.run'_eq, StateT.run_pure, LawfulApplicative.map_pure]
    exact EvalDistEq.rfl
  · simp only [extractionTailWithTranslation, keyedExtractionTail]
    generalize (D x.1).reader _ t _ = r
    rcases r with _ | out
    · simp only [Option.elim_none, LawfulMonad.pure_bind, simulateQ_pure,
        StateT.run'_eq, StateT.run_pure, LawfulApplicative.map_pure]
      exact EvalDistEq.rfl
    · simp only [Option.elim_some, LawfulMonad.pure_bind, extractFromTranslatedLogs,
        hleft, hright, hcache, hk, simulateQ_bind, simulateQ_pure, StateT.run_bind,
        StateT.run_pure, StateT.run'_eq, _root_.map_bind, LawfulApplicative.map_pure]
      rw [hlog]
      let program := (E x.1 (saltedTranscript ⟨x.2.1, ()⟩) out (saltedLog pLog)
        (FiatShamir.verifierLog x.1
          (TranscriptAt.prepend (a := .message (Vector U δ)) (rest := fun _ => protocol)
            x.2.1.1 view) dlog)).run
      have h := (run'_extractorKeyedImpl_evalDistEq world program (keyedCacheOf cache) a).bind_left
        (fun w => pure (⟨x.1, ⟨⟨x.2.1, ()⟩, x.2.2, some t⟩, w⟩ :
          StmtIn × DuplexSpongeOutcome (δ := δ) StmtOut ProverOut × Option WitIn))
      rw [bind_map_left] at h
      simpa only [StateT.run'_eq, bind_map_left] using! h

end Extraction

end Interactive.DuplexSponge
