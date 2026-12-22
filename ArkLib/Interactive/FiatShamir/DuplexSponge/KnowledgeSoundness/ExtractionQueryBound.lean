/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen, Yuxi Zheng, Michele Orrù
-/
module

public import ArkLib.Interactive.FiatShamir.DuplexSponge.KnowledgeSoundness.ExtractionGames
public import ArkLib.Interactive.FiatShamir.DuplexSponge.Soundness.VerifierQueryBound

/-!
# The sponge-query budget of the DSFS extraction program

The normal form `dsfsExtractionNormal` of the DSFS extraction program runs the logged adversary,
the logged DSFS decision, the extractor's word sampling and the extraction tail. Logging does not
change the queries, the word sampling uses only coins, and the tail makes no sponge query. So an
adversary with at most `Q` public sponge queries gives an extraction program with at most
`Q + verifierQueryCount` sponge queries, the same budget as the soundness core.

## Main statements

* `isQueryBoundP_liftPublic_dsfsExtractionNormal`: the bound in the hybrid interface, as needed by
  `prEvent_playWordGame_not_collisionFree_le`.
-/

@[expose] public section

namespace Interactive.DuplexSponge

open OracleComp OracleSpec Interaction PFunctor FreeM Interaction.TwoParty.Lens

section Lifts

variable {ι κ α : Type} {spec : OracleSpec ι} {superSpec : OracleSpec κ}

/-- A lifted program makes no query of a kind that no lifted query has. -/
theorem isQueryBoundP_liftComp_zero [MonadLiftT (OracleQuery spec) (OracleQuery superSpec)]
    (oa : OracleComp spec α) {p : κ → Prop} [DecidablePred p]
    (hp : ∀ t, ¬ p ((liftLens spec superSpec).toFunA t)) :
    (liftComp oa superSpec).IsQueryBoundP p 0 := by
  rw [liftComp_eq_mapLens_liftLens]
  exact IsQueryBoundP.mapLens _ ((isQueryBoundP_false oa 0).of_imp fun t h => hp t h)

end Lifts

variable {ι StmtIn StmtOut U : Type} {ambient : OracleSpec ι} [SpongeUnit U] [SpongeSize U]
  [DecidableEq StmtIn]

/-- The sponge queries of the DSFS world interface `ambient + sponge`. -/
def worldSpongeCounts (t : ι ⊕ (StmtIn ⊕ CanonicalSpongeState U ⊕ CanonicalSpongeState U)) :
    Prop :=
  match t with
  | .inr _ => True
  | .inl _ => False

instance : DecidablePred (worldSpongeCounts (ι := ι) (StmtIn := StmtIn) (U := U)) :=
  fun t => match t with
  | .inl _ => isFalse id
  | .inr _ => isTrue trivial

omit [SpongeUnit U] [DecidableEq StmtIn] in
/-- A world program lifted into the public interface: its public sponge queries are its sponge
queries. -/
theorem isQueryBoundP_liftComp_public {β : Type}
    {oa : OracleComp (ambient + duplexSpongeOracle StmtIn U) β} {n : ℕ}
    (h : oa.IsQueryBoundP (worldSpongeCounts (ι := ι) (StmtIn := StmtIn) (U := U)) n) :
    (liftComp oa (unifSpec + (ambient + duplexSpongeOracle StmtIn U))).IsQueryBoundP
      (publicQueryCounts (ι := ι) (StmtIn := StmtIn) (U := U)) n := by
  rw [liftComp_eq_mapLens_liftLens]
  refine IsQueryBoundP.mapLens _ (h.of_imp fun t ht => ?_)
  rcases t with t | t
  · exact ht
  · trivial

variable {δ : Nat} {schedule : StaticProtocol}

omit [DecidableEq StmtIn] in
/-- The logged DSFS decision makes at most `verifierQueryCount` sponge queries. -/
theorem isQueryBoundP_withQueryLog_duplexSpongeFiatShamir_decide
    (sc : StaticCodec U schedule)
    (V : Interactive.Verifier ambient schedule.toProtocol StmtIn StmtOut)
    (stmt : StmtIn) (proof : Proof U δ schedule.toProtocol) :
    let tr : Transcript (ProtocolSpec.narg (Proof U δ schedule.toProtocol)) :=
      ⟨proof, ()⟩
    ((Verifier.duplexSpongeFiatShamir V (StaticCodec.toCodec schedule sc) δ).verify stmt
      tr).run.withQueryLog.IsQueryBoundP
      (worldSpongeCounts (ι := ι) (StmtIn := StmtIn) (U := U)) (sc.verifierQueryCount δ) := by
  intro tr
  rw [isQueryBoundP_withQueryLog_iff, duplexSpongeFiatShamir_verify_run_eq_completeFromStart,
    ← Nat.add_zero (sc.verifierQueryCount δ)]
  refine isQueryBoundP_bind (IsTotalQueryBound.isQueryBoundP ?_) fun x _ => ?_
  · refine isTotalQueryBound_liftComp ?_
    refine IsTotalQueryBound.simulateQ_of_step
      (completeFromStart_isTotalQueryBound _ _ _ _ _) fun t => ?_
    rcases t with t | t <;> exact isTotalQueryBound_liftM_query _
  · exact isQueryBoundP_liftComp_zero _ fun t => id

variable [DecidableEq U] [DecidableEq (ChallengeNode plainRoles schedule.toProtocol)]
  [DecidableEq (ChallengeNode plainRoles (saltedProtocol U δ schedule.toProtocol))]
  [∀ q, SampleableType (challengeSpec plainRoles (saltedProtocol U δ schedule.toProtocol) q)]
  [∀ n, SampleableType (Vector U n)]
  {ProverOut WitOut :
    Transcript (ProtocolSpec.narg (Proof U δ schedule.toProtocol)) → Type}
  {WitIn DecodedWit : Type}
  (D : StmtIn → Extractor.OutputDecoder (roles := plainRoles)
      (protocol := ProtocolSpec.narg (Proof U δ schedule.toProtocol)) (ProverOut := ProverOut)
      (WitOut := WitOut) StmtOut DecodedWit)
  (E : Extractor.StraightLine
      (ambient + keyedChallengeSpec StmtIn (saltedProtocol U δ schedule.toProtocol))
      (ProtocolSpec.narg (Path (saltedProtocol U δ schedule.toProtocol))) StmtIn WitIn
        (saltedFamily WitOut))

omit [DecidableEq StmtIn] [DecidableEq U]
  [DecidableEq (ChallengeNode plainRoles schedule.toProtocol)]
  [DecidableEq (ChallengeNode plainRoles (saltedProtocol U δ schedule.toProtocol))]
  [∀ q, SampleableType (challengeSpec plainRoles (saltedProtocol U δ schedule.toProtocol) q)]
  [∀ n, SampleableType (Vector U n)] in
/-- The logged adversary and DSFS verifier together use at most `Q + verifierQueryCount`
public sponge queries. -/
theorem isQueryBoundP_dsfsLoggedPrefix (sc : StaticCodec U schedule)
    (V : Interactive.Verifier ambient schedule.toProtocol StmtIn StmtOut)
    (adv : AdaptiveProver (ambient + duplexSpongeOracle StmtIn U) StmtIn
      (ProtocolSpec.narg (Proof U δ schedule.toProtocol)) ProverOut) {Q : ℕ}
    (hQ : adv.nargProgram.IsQueryBoundP (publicQueryCounts (ι := ι) (StmtIn := StmtIn)
      (U := U)) Q) :
    (dsfsLoggedPrefix V (StaticCodec.toCodec schedule sc) adv).IsQueryBoundP
      (publicQueryCounts (ι := ι) (StmtIn := StmtIn) (U := U))
      (Q + sc.verifierQueryCount δ) := by
  unfold dsfsLoggedPrefix
  refine isQueryBoundP_bind ((isQueryBoundP_withQueryLog_iff _ _ _).mpr hQ) fun zl _ => ?_
  rcases zl with ⟨⟨stmt, proof, out⟩, log⟩
  dsimp only
  rw [← map_eq_pure_bind]
  exact (isQueryBoundP_map_iff _ _ _).mpr
    (isQueryBoundP_liftComp_public
      (isQueryBoundP_withQueryLog_duplexSpongeFiatShamir_decide sc V stmt proof))

/-- The DSFS extraction program in normal form makes at most `Q + verifierQueryCount` public
sponge queries when the adversary makes at most `Q`. -/
private theorem isQueryBoundP_dsfsExtractionNormal (sc : StaticCodec U schedule)
    (V : Interactive.Verifier ambient schedule.toProtocol StmtIn StmtOut)
    (adv : AdaptiveProver (ambient + duplexSpongeOracle StmtIn U) StmtIn
      (ProtocolSpec.narg (Proof U δ schedule.toProtocol)) ProverOut) {Q : ℕ}
    (hQ : adv.nargProgram.IsQueryBoundP (publicQueryCounts (ι := ι) (StmtIn := StmtIn)
      (U := U)) Q) :
    (dsfsExtractionNormal V (StaticCodec.toCodec schedule sc) D E adv).IsQueryBoundP
      (publicQueryCounts (ι := ι) (StmtIn := StmtIn) (U := U))
      (Q + sc.verifierQueryCount δ) := by
  unfold dsfsExtractionNormal
  rw [← Nat.add_zero (Q + sc.verifierQueryCount δ)]
  refine isQueryBoundP_bind (isQueryBoundP_dsfsLoggedPrefix sc V adv hQ) fun d _ => ?_
  rw [← Nat.add_zero 0]
  refine isQueryBoundP_bind (isQueryBoundP_liftComp_zero _ fun t => id) fun words _ => ?_
  exact isQueryBoundP_liftComp_zero _ fun t => by rcases t with t | t <;> exact id

/-- **Query budget of the extraction program.** The lifted normal form of the DSFS extraction
program makes at most `Q + verifierQueryCount` sponge queries in the hybrid interface when the
adversary makes at most `Q` public sponge queries. -/
theorem isQueryBoundP_liftPublic_dsfsExtractionNormal (sc : StaticCodec U schedule)
    (V : Interactive.Verifier ambient schedule.toProtocol StmtIn StmtOut)
    (adv : AdaptiveProver (ambient + duplexSpongeOracle StmtIn U) StmtIn
      (ProtocolSpec.narg (Proof U δ schedule.toProtocol)) ProverOut) {Q : ℕ}
    (hQ : adv.nargProgram.IsQueryBoundP (publicQueryCounts (ι := ι) (StmtIn := StmtIn)
      (U := U)) Q) :
    (liftPublic (δ := δ) (codec := StaticCodec.toCodec schedule sc)
        (dsfsExtractionNormal V (StaticCodec.toCodec schedule sc) D E adv)).IsQueryBoundP
      (hybridSpongeCounts (ι := ι) (StmtIn := StmtIn) (U := U) (δ := δ)
        (protocol := schedule.toProtocol)) (Q + sc.verifierQueryCount δ) :=
  isQueryBoundP_liftPublic (isQueryBoundP_dsfsExtractionNormal D E sc V adv hQ)

omit [∀ n, SampleableType (Vector U n)] in
/-- The native extraction tail adds no public sponge query to the logged prefix. -/
theorem isQueryBoundP_liftPublic_d2sExtractionProgram [SampleableType U]
    (sc : StaticCodec U schedule)
    (V : Interactive.Verifier ambient schedule.toProtocol StmtIn StmtOut)
    (adv : AdaptiveProver (ambient + duplexSpongeOracle StmtIn U) StmtIn
      (ProtocolSpec.narg (Proof U δ schedule.toProtocol)) ProverOut) {Q : ℕ}
    (hQ : adv.nargProgram.IsQueryBoundP (publicQueryCounts (ι := ι) (StmtIn := StmtIn)
      (U := U)) Q) :
    (liftPublic (δ := δ) (codec := StaticCodec.toCodec schedule sc)
        (NARG.extractionProgram
          (Verifier.duplexSpongeFiatShamir V (StaticCodec.toCodec schedule sc) δ)
          (fun stmt => (D stmt).reader) (d2sExtractor (StaticCodec.toCodec schedule sc) E)
          adv)).IsQueryBoundP
      (hybridSpongeCounts (ι := ι) (StmtIn := StmtIn) (U := U) (δ := δ)
        (protocol := schedule.toProtocol)) (Q + sc.verifierQueryCount δ) := by
  rw [extractionProgram_eq_nativeExtractionTail]
  apply isQueryBoundP_liftPublic
  rw [← Nat.add_zero (Q + sc.verifierQueryCount δ)]
  refine isQueryBoundP_bind (isQueryBoundP_dsfsLoggedPrefix sc V adv hQ) fun _ _ => ?_
  exact isQueryBoundP_liftComp_zero _ fun t => by rcases t with t | t <;> exact id

end Interactive.DuplexSponge
