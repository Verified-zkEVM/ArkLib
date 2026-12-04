/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen, Yuxi Zheng, Michele Orrù
-/
module

public import ArkLib.Interactive.FiatShamir.DuplexSponge.KnowledgeSoundness.ExtractionGames
public import ArkLib.Interactive.FiatShamir.DuplexSponge.KnowledgeSoundness.SimulatorReplay

/-!
# Fresh blocks with the extractor's words and the word game

The DSFS extraction program in normal form (`dsfsExtractionNormal`) runs the logged prefix, draws
the extractor's words with `fillWords` at the replayed simulator state, and runs a sponge-free
tail. In the fresh-block game the replayed state is the final simulator state, so the drawn words
are `fillWordState` of the final game state. Since `fillWordState` intertwines the fresh-block
game with the word game (`intertwines_fillWordState`), the fresh-block game with the extractor's
words has the law of the word game followed by the tail reading the final word cache.

## Main statements

* `playGame_freshBlock_extraction_evalDistEq`: the fresh-block game of the normal form has the
  joint law of output and simulator table of `wordGameThen` over the word sampler with the
  extraction tail.
-/

@[expose] public section

namespace Interactive.DuplexSponge

open OracleComp OracleSpec Oracle Interaction PFunctor FreeM Interaction.TwoParty.Lens

variable {ι StmtIn U : Type} {ambient : OracleSpec ι} [SpongeUnit U] [SpongeSize U]

omit [SpongeUnit U] in
/-- A sponge-free program runs in a game as in the ambient world, on an unchanged sponge
state. -/
private theorem run_simulateQ_gameImpl_liftComp {τ α : Type}
    (world : StatefulOracle unifSpec ambient)
    (spongeImpl : QueryImpl (duplexSpongeOracle StmtIn U) (StateT τ ProbComp))
    (oa : OracleComp (unifSpec + ambient) α) (s : world.State × τ) :
    (simulateQ (gameImpl world.impl spongeImpl)
        (liftComp oa (unifSpec + (ambient + duplexSpongeOracle StmtIn U)))).run s =
      (fun z => (z.1, (z.2, s.2))) <$> (simulateQ world.withImports.impl oa).run s.1 := by
  induction oa using OracleComp.inductionOn generalizing s with
  | pure x => simp
  | query_bind t k ih =>
    rw [liftComp_bind, liftComp_query, simulateQ_bind, StateT.run_bind, simulateQ_bind,
      StateT.run_bind, _root_.map_bind]
    simp only [OracleQuery.cont_query, OracleQuery.input_query, ih]
    rcases t with n | q
    · change (simulateQ (gameImpl world.impl spongeImpl) (liftM ((unifSpec + (ambient +
        duplexSpongeOracle StmtIn U)).query (.inl n)))).run s >>= _ = _
      simp [gameImpl]
    · change (simulateQ (gameImpl world.impl spongeImpl) (liftM ((unifSpec + (ambient +
        duplexSpongeOracle StmtIn U)).query (.inr (.inl q))))).run s >>= _ = _
      simp [gameImpl]

variable [DecidableEq StmtIn] [DecidableEq U] [∀ n, SampleableType (Vector U n)]
  {δ : Nat} {protocol : Protocol}

/-- In a game whose sponge handler is the simulator with a source that forwards private coins,
replaying the log of a lifted world program gives the final simulator state. -/
private theorem replaySpongeLog_eq_of_mem_support_liftComp {σ τ α : Type} (codec : Codec protocol U)
    (ambientImpl : QueryImpl ambient (StateT σ ProbComp))
    (source : QueryImpl (squeezeBlockSpec StmtIn U δ protocol + unifSpec) (StateT τ ProbComp))
    (hcoins : ∀ n, source (.inr n) = StateT.lift (query (spec := unifSpec) n))
    (oa : OracleComp (ambient + duplexSpongeOracle StmtIn U) α)
    (s : σ × (SimulatorState StmtIn U δ protocol × τ)) :
    ∀ z ∈ support ((simulateQ (gameImpl ambientImpl (simulatorWith codec source))
        (liftComp oa.withQueryLog (unifSpec + (ambient + duplexSpongeOracle StmtIn U)))).run s),
      replaySpongeLog codec s.2.1 z.1.2 = z.2.2.1 := by
  intro z hz
  have h := replaySpongeLog_eq_of_mem_support codec ambientImpl source hcoins
    (liftComp oa (unifSpec + (ambient + duplexSpongeOracle StmtIn U))) s
    ((z.1.1, QueryLog.inr z.1.2), z.2) (by
      rw [withQueryLog_liftComp_right, simulateQ_map, StateT.run_map, _root_.support_map]
      exact ⟨z, hz, rfl⟩)
  simpa [QueryLog.publicQueries, QueryLog.snd_inr] using h

/-- The word game runs a lifted public program as the game whose simulator reads its blocks from
the cached word oracle. -/
private theorem simulateQ_wordGameImpl_liftPublic (codec : Codec protocol U)
    [DecidableEq (ChallengeNode plainRoles protocol)]
    (world : StatefulOracle unifSpec ambient)
    (sampler : QueryImpl (challengeWordSpec StmtIn U δ codec) ProbComp) {α : Type}
    (program : OracleComp (unifSpec + (ambient + duplexSpongeOracle StmtIn U)) α) :
    simulateQ (wordGameImpl codec world.impl sampler) (liftPublic program) =
      simulateQ (gameImpl world.impl
        (simulatorWith codec (challengeWordSource codec sampler.withCaching))) program := by
  unfold liftPublic
  refine QueryImpl.simulateQ_simulateQ_eq_of_apply (fun t => ?_) program
  rcases t with n | q | q <;> simp <;> rfl

/-- In a game whose sponge handler is the simulator with a source that forwards private coins,
replaying the prover's and then the verifier's log of the logged DSFS prefix gives the final
simulator state. -/
private theorem replaySpongeLog_dsfsLoggedPrefix_of_mem_support {σ τ StmtOut : Type}
    {ProverOut : Transcript plainRoles (Protocol.narg (Proof U δ protocol)) → Type}
    (codec : Codec protocol U) (ambientImpl : QueryImpl ambient (StateT σ ProbComp))
    (source : QueryImpl (squeezeBlockSpec StmtIn U δ protocol + unifSpec) (StateT τ ProbComp))
    (hcoins : ∀ n, source (.inr n) = StateT.lift (query (spec := unifSpec) n))
    (V : Interactive.Verifier ambient protocol StmtIn (fun _ => StmtOut))
    (adv : AdaptiveProver (ambient + duplexSpongeOracle StmtIn U) StmtIn
      (Protocol.narg (Proof U δ protocol)) ProverOut)
    (s : σ × (SimulatorState StmtIn U δ protocol × τ)) :
    ∀ z ∈ support ((simulateQ (gameImpl ambientImpl (simulatorWith codec source))
        (dsfsLoggedPrefix V codec adv)).run s),
      replaySpongeLog codec (replaySpongeLog codec s.2.1 z.1.1.2.publicQueries) z.1.2.2 =
        z.2.2.1 := by
  intro z hz
  unfold dsfsLoggedPrefix at hz
  simp only [simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at hz
  obtain ⟨y, hy, w, hw, hz⟩ := hz
  simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
  subst hz
  rw [replaySpongeLog_eq_of_mem_support codec ambientImpl source hcoins _ s y hy]
  exact replaySpongeLog_eq_of_mem_support_liftComp codec ambientImpl source hcoins _ y.2 w hw

section Extraction

variable [DecidableEq (ChallengeNode plainRoles protocol)]
  [DecidableEq (ChallengeNode plainRoles (saltedProtocol U δ protocol))]
  [∀ q, SampleableType (challengeSpec plainRoles (saltedProtocol U δ protocol) q)]
  {StmtOut : Type}
  {ProverOut WitOut : Transcript plainRoles (Protocol.narg (Proof U δ protocol)) → Type}
  {WitIn : StmtIn → Type} {outputRelation : PromiseRelation StmtOut}
  (D : StmtIn → Extractor.OutputDecoder (roles := plainRoles)
      (protocol := Protocol.narg (Proof U δ protocol)) (ProverOut := ProverOut)
      (WitOut := WitOut) (fun path => PromiseRelation.const outputRelation (Proof U δ protocol)
        (Protocol.narg.pathEquiv path)))
  (E : Extractor.StraightLine (ambient + keyedChallengeSpec StmtIn (saltedProtocol U δ protocol))
      (Protocol.narg (Path (saltedProtocol U δ protocol))) WitIn (saltedFamily WitOut))

/-- Fresh blocks with the extractor's filled words have the joint law of output and simulator
table of the word game followed by the extraction tail reading the final word cache. -/
theorem playGame_freshBlock_extraction_evalDistEq [Finite U]
    (world : StatefulOracle unifSpec ambient)
    (V : Interactive.Verifier ambient protocol StmtIn (fun _ => StmtOut))
    (codec : Codec protocol U)
    (adv : AdaptiveProver (ambient + duplexSpongeOracle StmtIn U) StmtIn
      (Protocol.narg (Proof U δ protocol)) ProverOut) :
    (fun z => (z.1, z.2.1.table)) <$>
        playGame world (simulatorWith (δ := δ) codec freshBlockSource) ({}, ())
          (dsfsExtractionNormal V codec D E adv) =ᵈ
      (fun z => (z.1, z.2.1.table)) <$> wordGameThen codec world (wordSampler codec)
        (spongeLoggedPrefix V codec adv) (dsfsExtractionTail codec D E) := by
  let prog := dsfsLoggedPrefix V codec adv
  let F := fun (p : ((StmtIn × (proof : Proof U δ protocol) × ProverOut ⟨proof, ()⟩) ×
        QueryLog (unifSpec + (ambient + duplexSpongeOracle StmtIn U))) ×
        (Option StmtOut × QueryLog (ambient + duplexSpongeOracle StmtIn U)))
      (s' : world.State × WordState StmtIn U δ codec) =>
    (fun y => (y, s'.2.1.table)) <$> (simulateQ world.withImports.impl
      (dsfsExtractionTail codec D E (p.1, (p.2.1, p.2.2.fst)) s'.2.2)).run' s'.1
  simp only [playGame, wordGameThen, spongeLoggedPrefix, _root_.map_bind]
  refine EvalDistEq.bind_right _ fun a => ?_
  let : MeasurableSpace (((stmt : StmtIn) × DuplexSpongeOutcome (δ := δ) StmtOut ProverOut ×
    Option (WitIn stmt)) × SpongeTable StmtIn U) := ⊤
  have key := EvalDistEq.of_evalDist_eq
    ((intertwines_fillWordState (δ := δ) codec world.impl).evalDist_simulateQ_run prog
      (a, ({}, ())) F)
  have hstart : fillWordState codec (a, (({} : SimulatorState StmtIn U δ protocol), ())) =
      pure (a, ({}, ∅)) := by
    simp only [fillWordState, fillWords, sampleWords, List.map_nil, LawfulApplicative.map_pure]
    congr
  rw [hstart, LawfulMonad.pure_bind] at key
  refine EvalDistEq.trans ?_ (key.trans ?_)
  · unfold dsfsExtractionNormal
    simp only [simulateQ_bind, StateT.run_bind, bind_assoc, run_simulateQ_gameImpl_liftComp_coins,
      run_simulateQ_gameImpl_liftComp, bind_map_left]
    refine EvalDistEq.bind_congr_of_support _ fun z hz => ?_
    rw [replaySpongeLog_dsfsLoggedPrefix_of_mem_support codec world.impl freshBlockSource
      (fun _ => rfl) V adv _ z hz]
    simp [fillWordState, F]
  · simp only [simulateQ_map, StateT.run_map, simulateQ_wordGameImpl_liftPublic, bind_map_left]
    simp only [F, StateT.run'_eq, LawfulApplicative.map_pure, LawfulMonad.bind_pure_comp,
      Functor.map_map]
    exact _root_.EvalDistEq.refl _

end Extraction

end Interactive.DuplexSponge
