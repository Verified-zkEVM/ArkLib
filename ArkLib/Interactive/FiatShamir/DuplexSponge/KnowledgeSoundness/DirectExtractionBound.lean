/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen, Yuxi Zheng, Michele Orrù
-/
module

public import ArkLib.Interactive.FiatShamir.DuplexSponge.Soundness.WordGameBound
public import ArkLib.Interactive.FiatShamir.DuplexSponge.KnowledgeSoundness.ExtractionHybrids
public import ArkLib.Interactive.FiatShamir.DuplexSponge.KnowledgeSoundness.ExtractionQueryBound
public import ArkLib.Interactive.FiatShamir.DuplexSponge.KnowledgeSoundness.ExtractionDirect

/-!
# From the ideal world to direct extraction

For a static codec whose challenges are rate-aligned and occupy at least one unit each, the DSFS
extraction program with the extractor `dsfsExtractor codec E` in the ideal world is bounded by a
capacity collision, at most `(Q + L)² / |U|^C` for an adversary with at most `Q` sponge queries
and `L = sc.verifierQueryCount δ`, plus the same event in the challenge-word game in which the
verifier reads its challenges from the word cache, followed by the extraction tail.

The hops are those of the soundness proof, applied to the normal form of the extraction program
(`playGame_extractionProgram_evalDistEq_normal`):

1. the ideal world has the output law of the lazy ideal sponge
   (`experiment_idealWorldWith_evalDistEq_lazy`);
2. the lazy sponge is dominated by the D2S simulator with fresh blocks, up to a capacity collision
   (`prEvent_playGame_lazy_le_simulator`);
3. the collision has probability at most `(Q + L)² / |U|^C`
   (`playGame_freshBlock_eq_playWordGame`, `prEvent_playWordGame_not_collisionFree_le`,
   `isQueryBoundP_liftPublic_dsfsExtractionNormal`);
4. fresh blocks with the extractor's filled words are the word game followed by the extraction
   tail (`playGame_freshBlock_extraction_evalDistEq`);
5. without a collision, the DSFS verifier reads its challenges from the word cache
   (`prEvent_wordGameThen_le_direct`).
-/

@[expose] public section

namespace Interactive.DuplexSponge

open OracleComp OracleSpec Oracle Interaction PFunctor FreeM Interaction.TwoParty.Lens
open scoped ENNReal

variable {ι StmtIn StmtOut U : Type} {ambient : OracleSpec ι} [SpongeUnit U] [SpongeSize U]
  [VCVCompatible StmtIn] [VCVCompatible U] [∀ n, SampleableType (Vector U n)]
  {schedule : StaticProtocol} {δ : Nat}
  [DecidableEq (ChallengeNode plainRoles schedule.toProtocol)]
  [DecidableEq (ChallengeNode plainRoles (saltedProtocol U δ schedule.toProtocol))]
  [∀ q, SampleableType (challengeSpec plainRoles (saltedProtocol U δ schedule.toProtocol) q)]
  {ProverOut WitOut :
    Transcript plainRoles (Protocol.narg (Proof U δ schedule.toProtocol)) → Type}
  {WitIn : StmtIn → Type} {outputRelation : PromiseRelation StmtOut}

/-- **From the ideal world to direct extraction.** For an adversary with at most `Q` public
sponge queries, an event of the DSFS extraction program with the extractor `dsfsExtractor E` in
the ideal world is bounded by the collision term `(Q + L)² / |U|^C`, where
`L = sc.verifierQueryCount δ`, plus the same event in the challenge-word game with uniform words,
the direct verifier and the extraction tail. -/
theorem prEvent_extractionProgram_le_directExtraction
    (sc : StaticCodec U schedule) (haligned : sc.ChallengesAligned)
    (hpos : ∀ node, 0 < (StaticCodec.toCodec schedule sc).challengeSize node)
    (V : Interactive.Verifier ambient schedule.toProtocol StmtIn (fun _ => StmtOut))
    (world : StatefulOracle unifSpec ambient)
    (D : StmtIn → Extractor.OutputDecoder (roles := plainRoles)
      (protocol := Protocol.narg (Proof U δ schedule.toProtocol)) (ProverOut := ProverOut)
      (WitOut := WitOut) (fun path => PromiseRelation.const outputRelation
        (Proof U δ schedule.toProtocol) (Protocol.narg.pathEquiv path)))
    (E : Extractor.StraightLine
      (ambient + keyedChallengeSpec StmtIn (saltedProtocol U δ schedule.toProtocol))
      (Protocol.narg (Path (saltedProtocol U δ schedule.toProtocol))) WitIn (saltedFamily WitOut))
    (adv : AdaptiveProver (ambient + duplexSpongeOracle StmtIn U) StmtIn
      (Protocol.narg (Proof U δ schedule.toProtocol)) ProverOut) (Q : ℕ)
    (hQ : adv.nargProgram.IsQueryBoundP (publicQueryCounts (ι := ι) (StmtIn := StmtIn)
      (U := U)) Q)
    (event : ((stmt : StmtIn) ×
        DuplexSpongeOutcome (δ := δ) StmtOut ProverOut × Option (WitIn stmt)) →
      Prop) :
    Pr{let z ← (idealWorldWith (StmtIn := StmtIn) (U := U) world).toStatefulOracle.experiment
        (NARG.extractionProgram
          (Verifier.duplexSpongeFiatShamir V (StaticCodec.toCodec schedule sc) δ)
          (fun stmt => (D stmt).reader) (dsfsExtractor (StaticCodec.toCodec schedule sc) E)
          adv)}[event z] ≤
      ((Q + sc.verifierQueryCount δ : ℕ) : ℝ≥0∞) ^ 2 /
          (Fintype.card U : ℝ≥0∞) ^ SpongeSize.C U +
        Pr{let z ← (wordGameThen (StaticCodec.toCodec schedule sc) world
          (wordSampler (StaticCodec.toCodec schedule sc))
          (directLoggedPrefix V (StaticCodec.toCodec schedule sc) adv)
          (dsfsExtractionTail (StaticCodec.toCodec schedule sc) D E))}[event z.1] := by
  let codec := StaticCodec.toCodec schedule sc
  let N := dsfsExtractionNormal V codec D E adv
  have hlazy := (experiment_idealWorldWith_evalDistEq_lazy world
    (NARG.extractionProgram (Verifier.duplexSpongeFiatShamir V codec δ)
      (fun stmt => (D stmt).reader) (dsfsExtractor codec E) adv)).prEvent_eq event
  have hnormal := (playGame_extractionProgram_evalDistEq_normal world lazySpongeImpl []
    V codec D E adv).prEvent_eq event
  have hsimulator := prEvent_playGame_lazy_le_simulator (δ := δ) codec world N event
  have hsplit := (prEvent_mono
    (playGame world (simulatorWith (δ := δ) codec freshBlockSource) ({}, ()) N)
    (fun z => event z.1 ∨ ¬ z.2.1.table.CollisionFree)
    (fun z => ¬ z.2.1.table.CollisionFree ∨ (event z.1 ∧ z.2.1.table.CollisionFree))
    fun z hz => by
      by_cases hcf : z.2.1.table.CollisionFree
      · exact Or.inr ⟨hz.resolve_right (not_not.mpr hcf), hcf⟩
      · exact Or.inl hcf).trans (prEvent_or_le _ _ _)
  have hwords := (playGame_freshBlock_eq_playWordGame (δ := δ) codec world N).prEvent_eq
    (fun w => ¬ w.2.CollisionFree)
  have hcollision := prEvent_playWordGame_not_collisionFree_le codec world (wordSampler codec)
    (liftPublic N) _ (isQueryBoundP_liftPublic_dsfsExtractionNormal D E sc V adv hQ)
  have htail := (playGame_freshBlock_extraction_evalDistEq D E world V codec adv).prEvent_eq
    (fun w => event w.1 ∧ w.2.CollisionFree)
  have hdirect := prEvent_wordGameThen_le_direct D E sc haligned hpos world (wordSampler codec)
    (wordSampler_decodes codec) V adv event
  simp only [prEvent_map] at hlazy hnormal hwords htail
  refine (le_of_eq (hlazy.trans hnormal)).trans (hsimulator.trans (hsplit.trans ?_))
  rw [hwords, htail]
  exact add_le_add hcollision hdirect

end Interactive.DuplexSponge
