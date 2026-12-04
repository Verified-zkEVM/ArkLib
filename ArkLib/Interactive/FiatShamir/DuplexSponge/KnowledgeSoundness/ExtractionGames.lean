/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen, Yuxi Zheng, Michele Orrù
-/
module

public import ArkLib.Interactive.FiatShamir.DuplexSponge.KnowledgeSoundness.Extractor
public import ArkLib.Interactive.FiatShamir.DuplexSponge.Soundness.LazySpongeEquiv

/-!
# The DSFS extraction games

The extraction program of the DSFS verifier with the extractor `dsfsExtractor E` runs the
adversary and the DSFS decision with logging (`dsfsLoggedPrefix`), and then, on acceptance with
a decoded output witness, the extractor. The extractor draws its words before it reads the
salted path, so it is convenient to draw the words unconditionally after the prefix and to
run a sponge-free tail on them (`dsfsExtractionTail`); this is the normal form
`dsfsExtractionNormal`.

In the word hybrids, `wordGameThen` runs a prefix in the word game and then a sponge-free tail
in the ambient world, reading the final word cache. The prefixes are the logged DSFS prefix
(`spongeLoggedPrefix`) and its direct-verifier counterpart (`directLoggedPrefix`).

## Main statements

* `playGame_extractionProgram_evalDistEq_normal`: in every game, the DSFS extraction program has
  the output law of its normal form.
* `spongeLoggedPrefix_eq`: the logged DSFS prefix in the hybrid interface is the adversary, the
  sponge view and the logged source decision.
-/

@[expose] public section

namespace Interactive.DuplexSponge

open OracleComp OracleSpec Oracle Interaction PFunctor FreeM Interaction.TwoParty.Lens

variable {ι StmtIn StmtOut U : Type} {ambient : OracleSpec ι} [SpongeUnit U] [SpongeSize U]

/-! ## Coin programs in a game -/

omit [SpongeUnit U] in
/-- A coin program runs in a game on an unchanged state. -/
theorem run_simulateQ_gameImpl_liftComp_coins {σ τ β : Type}
    (ambientImpl : QueryImpl ambient (StateT σ ProbComp))
    (spongeImpl : QueryImpl (duplexSpongeOracle StmtIn U) (StateT τ ProbComp))
    (pc : ProbComp β) (s : σ × τ) :
    (simulateQ (gameImpl ambientImpl spongeImpl)
        (liftComp pc (unifSpec + (ambient + duplexSpongeOracle StmtIn U)))).run s =
      (·, s) <$> pc :=
  QueryImpl.Stateful.simulateQ_liftComp_run_of_query _ (fun _ _ => rfl) pc s

/-! ## The logged prefix and the extraction tail -/

section Programs

variable {δ : Nat} {protocol : Protocol}
  {ProverOut WitOut : Transcript plainRoles (Protocol.narg (Proof U δ protocol)) → Type}

/-- The DSFS outcome type. -/
abbrev DuplexSpongeOutcome (StmtOut : Type) (ProverOut :
    Transcript plainRoles (Protocol.narg (Proof U δ protocol)) → Type) :=
  Outcome plainRoles (Protocol.narg (Proof U δ protocol)) ProverOut (fun _ => StmtOut)

/-- The logged prefix of the DSFS extraction program: the adversary with its query log, then the
DSFS decision with its query log. -/
def dsfsLoggedPrefix (V : Interactive.Verifier ambient protocol StmtIn (fun _ => StmtOut))
    (codec : Codec protocol U)
    (adv : AdaptiveProver (ambient + duplexSpongeOracle StmtIn U) StmtIn
      (Protocol.narg (Proof U δ protocol)) ProverOut) :
    OracleComp (unifSpec + (ambient + duplexSpongeOracle StmtIn U))
      (((StmtIn × (proof : Proof U δ protocol) × ProverOut ⟨proof, ()⟩) ×
        QueryLog (unifSpec + (ambient + duplexSpongeOracle StmtIn U))) ×
        (Option StmtOut × QueryLog (ambient + duplexSpongeOracle StmtIn U))) := do
  let (z, log) ← adv.nargProgram.withQueryLog
  let tr : Transcript plainRoles (Protocol.narg (Proof U δ protocol)) := ⟨z.2.1, ()⟩
  let d ← liftComp ((Verifier.duplexSpongeFiatShamir V codec δ).decide z.1 tr.path
    (toPlainView _ tr)).run.withQueryLog (unifSpec + (ambient + duplexSpongeOracle StmtIn U))
  pure ((z, log), d)

/-- The logged prefix in the hybrid interface, keeping only the world entries of the decision
log. -/
def spongeLoggedPrefix (V : Interactive.Verifier ambient protocol StmtIn (fun _ => StmtOut))
    (codec : Codec protocol U)
    (adv : AdaptiveProver (ambient + duplexSpongeOracle StmtIn U) StmtIn
      (Protocol.narg (Proof U δ protocol)) ProverOut) :
    OracleComp (hybridSpec ambient StmtIn U δ codec)
      (((StmtIn × (proof : Proof U δ protocol) × ProverOut ⟨proof, ()⟩) ×
        QueryLog (unifSpec + (ambient + duplexSpongeOracle StmtIn U))) ×
        (Option StmtOut × QueryLog ambient)) :=
  (fun p => (p.1, (p.2.1, p.2.2.fst))) <$> liftPublic (dsfsLoggedPrefix V codec adv)

/-- The logged prefix with the direct verifier: the adversary with its query log, the word view,
and the source decision with its query log. -/
def directLoggedPrefix (V : Interactive.Verifier ambient protocol StmtIn (fun _ => StmtOut))
    (codec : Codec protocol U)
    (adv : AdaptiveProver (ambient + duplexSpongeOracle StmtIn U) StmtIn
      (Protocol.narg (Proof U δ protocol)) ProverOut) :
    OracleComp (hybridSpec ambient StmtIn U δ codec)
      (((StmtIn × (proof : Proof U δ protocol) × ProverOut ⟨proof, ()⟩) ×
        QueryLog (unifSpec + (ambient + duplexSpongeOracle StmtIn U))) ×
        (Option StmtOut × QueryLog ambient)) := do
  let (z, log) ← liftPublic adv.nargProgram.withQueryLog
  let view ← wordView codec z.1 z.2.1
  let d ← liftAmbientHybrid codec (V.decide z.1 z.2.1.2 view).run.withQueryLog
  pure ((z, log), d)

variable [DecidableEq StmtIn] [DecidableEq U] [DecidableEq (ChallengeNode plainRoles protocol)]

/-- Read the words at a list of keys into a cache. -/
def readWords (codec : Codec protocol U)
    (keys : List (StmtIn × Vector U δ × ChallengeNode plainRoles protocol)) :
    OracleComp (challengeWordSpec StmtIn U δ codec)
      (challengeWordSpec StmtIn U δ codec).QueryCache :=
  keys.foldlM (fun cache key => do
    let word ← query (spec := challengeWordSpec StmtIn U δ codec) key
    pure (cache.cacheQuery key word)) ∅

/-- The word game followed by a sponge-free tail that reads the final word cache. The tail runs
in the ambient world from the final ambient state. -/
noncomputable def wordGameThen [∀ n, SampleableType (Vector U n)] (codec : Codec protocol U)
    (world : StatefulOracle unifSpec ambient)
    (sampler : QueryImpl (challengeWordSpec StmtIn U δ codec) ProbComp) {α β : Type}
    (pre : OracleComp (hybridSpec ambient StmtIn U δ codec) α)
    (post : α → (challengeWordSpec StmtIn U δ codec).QueryCache →
      OracleComp (unifSpec + ambient) β) :
    ProbComp (β × WordState StmtIn U δ codec) := do
  let a ← world.init
  let (x, s) ← (simulateQ (wordGameImpl codec world.impl sampler) pre).run (a, ({}, ∅))
  let y ← (simulateQ world.withImports.impl (post x s.2.2)).run' s.1
  pure (y, s.2)

variable [DecidableEq (ChallengeNode plainRoles (saltedProtocol U δ protocol))]
  [∀ q, SampleableType (challengeSpec plainRoles (saltedProtocol U δ protocol) q)]
  {WitIn : StmtIn → Type} {outputRelation : PromiseRelation StmtOut}

/-- The extraction tail after the prefix, given the challenge words: form the outcome and, on
acceptance with a decoded output witness, run `extractWithWords`. Only the world entries of the
decision log enter. -/
noncomputable def dsfsExtractionTail (codec : Codec protocol U)
    (D : StmtIn → Extractor.OutputDecoder (roles := plainRoles)
      (protocol := Protocol.narg (Proof U δ protocol)) (ProverOut := ProverOut)
      (WitOut := WitOut) (fun path => PromiseRelation.const outputRelation (Proof U δ protocol)
        (Protocol.narg.pathEquiv path)))
    (E : Extractor.StraightLine (ambient + keyedChallengeSpec StmtIn (saltedProtocol U δ protocol))
      (Protocol.narg (Path (saltedProtocol U δ protocol))) WitIn (saltedFamily WitOut))
    (p : ((StmtIn × (proof : Proof U δ protocol) × ProverOut ⟨proof, ()⟩) ×
        QueryLog (unifSpec + (ambient + duplexSpongeOracle StmtIn U))) ×
        (Option StmtOut × QueryLog ambient))
    (words : (challengeWordSpec StmtIn U δ codec).QueryCache) :
    OracleComp (unifSpec + ambient)
      ((stmt : StmtIn) × DuplexSpongeOutcome (δ := δ) StmtOut ProverOut × Option (WitIn stmt)) := do
  let z := p.1.1
  let tr : Transcript plainRoles (Protocol.narg (Proof U δ protocol)) := ⟨z.2.1, ()⟩
  let obs : DuplexSpongeOutcome (δ := δ) StmtOut ProverOut := ⟨tr, z.2.2, p.2.1⟩
  let wit ← match h : obs.2.2 with
    | none => pure none
    | some t => ((D z.1).reader obs t h).elim (pure none) fun out =>
        extractWithWords codec E z.1 tr out p.1.2.publicQueries p.2.2 words
  pure ⟨z.1, obs, wit⟩

variable [∀ n, SampleableType (Vector U n)]

/-- The DSFS extraction program in normal form: the logged prefix, then the extractor's words
drawn unconditionally, then the extraction tail. -/
noncomputable def dsfsExtractionNormal
    (V : Interactive.Verifier ambient protocol StmtIn (fun _ => StmtOut))
    (codec : Codec protocol U)
    (D : StmtIn → Extractor.OutputDecoder (roles := plainRoles)
      (protocol := Protocol.narg (Proof U δ protocol)) (ProverOut := ProverOut)
      (WitOut := WitOut) (fun path => PromiseRelation.const outputRelation (Proof U δ protocol)
        (Protocol.narg.pathEquiv path)))
    (E : Extractor.StraightLine (ambient + keyedChallengeSpec StmtIn (saltedProtocol U δ protocol))
      (Protocol.narg (Path (saltedProtocol U δ protocol))) WitIn (saltedFamily WitOut))
    (adv : AdaptiveProver (ambient + duplexSpongeOracle StmtIn U) StmtIn
      (Protocol.narg (Proof U δ protocol)) ProverOut) :
    OracleComp (unifSpec + (ambient + duplexSpongeOracle StmtIn U))
      ((stmt : StmtIn) × DuplexSpongeOutcome (δ := δ) StmtOut ProverOut × Option (WitIn stmt)) := do
  let p ← dsfsLoggedPrefix V codec adv
  let words ← liftComp (fillWords codec (replaySpongeLog codec
    (replaySpongeLog codec {} p.1.2.publicQueries) p.2.2)) _
  liftComp (dsfsExtractionTail codec D E (p.1, (p.2.1, p.2.2.fst)) words) _

/-- **Normal form of the extraction program.** In every game, the DSFS extraction program with
the extractor `dsfsExtractor E` has the output law of `dsfsExtractionNormal`. -/
theorem playGame_extractionProgram_evalDistEq_normal {σ : Type}
    (world : StatefulOracle unifSpec ambient)
    (spongeImpl : QueryImpl (duplexSpongeOracle StmtIn U) (StateT σ ProbComp)) (start : σ)
    (V : Interactive.Verifier ambient protocol StmtIn (fun _ => StmtOut))
    (codec : Codec protocol U)
    (D : StmtIn → Extractor.OutputDecoder (roles := plainRoles)
      (protocol := Protocol.narg (Proof U δ protocol)) (ProverOut := ProverOut)
      (WitOut := WitOut) (fun path => PromiseRelation.const outputRelation (Proof U δ protocol)
        (Protocol.narg.pathEquiv path)))
    (E : Extractor.StraightLine (ambient + keyedChallengeSpec StmtIn (saltedProtocol U δ protocol))
      (Protocol.narg (Path (saltedProtocol U δ protocol))) WitIn (saltedFamily WitOut))
    (adv : AdaptiveProver (ambient + duplexSpongeOracle StmtIn U) StmtIn
      (Protocol.narg (Proof U δ protocol)) ProverOut) :
    Prod.fst <$> playGame world spongeImpl start
        (NARG.extractionProgram (Verifier.duplexSpongeFiatShamir V codec δ)
          (fun stmt => (D stmt).reader) (dsfsExtractor codec E) adv) =ᵈ
      Prod.fst <$> playGame world spongeImpl start (dsfsExtractionNormal V codec D E adv) := by
  simp only [playGame, _root_.map_bind]
  refine EvalDistEq.bind_right _ fun a => ?_
  unfold NARG.extractionProgram dsfsExtractionNormal dsfsLoggedPrefix
  simp only [bind_assoc, LawfulMonad.pure_bind, simulateQ_bind, StateT.run_bind]
  refine EvalDistEq.bind_right _ fun zl => ?_
  refine EvalDistEq.bind_right _ fun d => ?_
  rcases zl with ⟨⟨⟨stmt, proof, out⟩, log⟩, s⟩
  rcases d with ⟨⟨verdict, dlog⟩, s'⟩
  simp only [run_simulateQ_gameImpl_liftComp_coins]
  -- Without extraction, the words are drawn and discarded.
  have hdrop : ∀ {γ : Type} (x : γ), (pure x : ProbComp γ) =ᵈ
      (fillWords codec (replaySpongeLog codec (replaySpongeLog codec
        ({} : SimulatorState StmtIn U δ protocol) log.publicQueries) dlog) >>= fun _ => pure x) :=
    fun x => by
      simpa only [map_eq_bind_pure_comp, Function.comp_def] using
        (EvalDistEq.map_const (fillWords codec (replaySpongeLog codec
          (replaySpongeLog codec ({} : SimulatorState StmtIn U δ protocol) log.publicQueries)
            dlog)) x).symm
  cases verdict with
  | none =>
    simp only [dsfsExtractionTail, simulateQ_pure, StateT.run_pure, liftComp_pure,
      LawfulMonad.pure_bind, LawfulApplicative.map_pure, bind_map_left]
    exact hdrop _
  | some t =>
    simp only [dsfsExtractionTail]
    cases (D stmt).reader ⟨⟨proof, ()⟩, (out, some t)⟩ t rfl with
    | none =>
      simp only [Option.elim_none, LawfulMonad.pure_bind, simulateQ_pure, StateT.run_pure,
        liftComp_pure, LawfulApplicative.map_pure, bind_map_left]
      exact hdrop _
    | some o =>
      simp only [Option.elim_some, dsfsExtractor, OptionT.run_mk, liftComp_bind,
        liftComp_pure, simulateQ_bind, simulateQ_pure, StateT.run_bind, StateT.run_pure,
        run_simulateQ_gameImpl_liftComp_coins, bind_map_left, bind_assoc, LawfulMonad.pure_bind]
      exact EvalDistEq.refl _

end Programs

/-! ## The logged prefix in the hybrid interface -/

section Hybrid

variable {δ : Nat} {protocol : Protocol}
  {ProverOut : Transcript plainRoles (Protocol.narg (Proof U δ protocol)) → Type}

omit [SpongeUnit U] in
/-- `liftPublic` commutes with `bind`. -/
private theorem liftPublic_bind (codec : Codec protocol U) {α β : Type}
    (oa : OracleComp (unifSpec + (ambient + duplexSpongeOracle StmtIn U)) α)
    (f : α → OracleComp (unifSpec + (ambient + duplexSpongeOracle StmtIn U)) β) :
    liftPublic (δ := δ) (codec := codec) (oa >>= f) =
      liftPublic oa >>= fun a => liftPublic (f a) :=
  simulateQ_bind _ _ _

omit [SpongeUnit U] in
/-- `liftPublic` commutes with `map`. -/
private theorem liftPublic_map (codec : Codec protocol U) {α β : Type}
    (oa : OracleComp (unifSpec + (ambient + duplexSpongeOracle StmtIn U)) α) (f : α → β) :
    liftPublic (δ := δ) (codec := codec) (f <$> oa) = f <$> liftPublic oa :=
  simulateQ_map _ _ _

omit [SpongeUnit U] in
/-- `liftPublic` of a pure value is pure. -/
private theorem liftPublic_pure (codec : Codec protocol U) {α : Type} (a : α) :
    liftPublic (δ := δ) (codec := codec) (ambient := ambient) (StmtIn := StmtIn)
      (pure a) = pure a :=
  simulateQ_pure _ _

omit [SpongeUnit U] in
/-- A world program lifted into the public interface is a world program of the hybrid
interface. -/
private theorem liftPublic_liftComp_liftComp_left (codec : Codec protocol U) {β : Type}
    (q : OracleComp ambient β) :
    liftPublic (δ := δ) (codec := codec)
      (liftComp (liftComp q (ambient + duplexSpongeOracle StmtIn U))
        (unifSpec + (ambient + duplexSpongeOracle StmtIn U))) = liftAmbientHybrid codec q := by
  simp only [liftPublic, liftComp_def, ← QueryImpl.simulateQ_compose, liftAmbientHybrid]
  congr 1

omit [SpongeUnit U] in
/-- A sponge program lifted into the public interface is a sponge program of the hybrid
interface. -/
private theorem liftPublic_liftComp_liftComp_right (codec : Codec protocol U) {β : Type}
    (r : OracleComp (duplexSpongeOracle StmtIn U) β) :
    liftPublic (δ := δ) (codec := codec)
      (liftComp (liftComp r (ambient + duplexSpongeOracle StmtIn U))
        (unifSpec + (ambient + duplexSpongeOracle StmtIn U))) = liftSponge codec r := by
  simp only [liftPublic, liftComp_def, ← QueryImpl.simulateQ_compose, liftSponge]
  congr 1

/-- The DSFS decision completes the proof path through the sponge and then runs the source
decision. -/
theorem duplexSpongeFiatShamir_decide_run_eq_completeFromStart
    (V : Interactive.Verifier ambient protocol StmtIn (fun _ => StmtOut))
    (codec : Codec protocol U) (stmt : StmtIn) (proof : Proof U δ protocol) :
    let tr : Transcript plainRoles (Protocol.narg (Proof U δ protocol)) := ⟨proof, ()⟩
    ((Verifier.duplexSpongeFiatShamir V codec δ).decide stmt tr.path (toPlainView _ tr)).run =
      (liftComp (simulateQ forwardSpongeToFull
          (completeFromStart protocol codec stmt proof.1 proof.2))
          (ambient + duplexSpongeOracle StmtIn U) >>= fun x =>
        liftComp (V.decide stmt proof.2 x.1).run (ambient + duplexSpongeOracle StmtIn U)) := by
  intro tr
  simp only [Interactive.DuplexSponge.Verifier.duplexSpongeFiatShamir,
    Interactive.Verifier.liftWorld,
    Interactive.DuplexSponge.Verifier.duplexSpongeFiatShamirForward, OptionT.run_mk,
    liftComp_bind]
  congr 1
  · simp only [liftComp_def, ← QueryImpl.simulateQ_compose]
    congr 1
    apply QueryImpl.ext
    rintro (q | q)
    · rfl
    · rfl
  · funext x
    simp only [liftComp_def, ← QueryImpl.simulateQ_compose]
    congr 1

/-- The world entries of the logged DSFS decision are the log of the source decision: the sponge
part makes no world query. -/
private theorem fst_withQueryLog_duplexSpongeFiatShamir_decide_run
    (V : Interactive.Verifier ambient protocol StmtIn (fun _ => StmtOut))
    (codec : Codec protocol U) (stmt : StmtIn) (proof : Proof U δ protocol) :
    let tr : Transcript plainRoles (Protocol.narg (Proof U δ protocol)) := ⟨proof, ()⟩
    (fun d => (d.1, d.2.fst)) <$>
      ((Verifier.duplexSpongeFiatShamir V codec δ).decide stmt tr.path
        (toPlainView _ tr)).run.withQueryLog =
      (liftComp (simulateQ forwardSpongeToFull
          (completeFromStart protocol codec stmt proof.1 proof.2))
          (ambient + duplexSpongeOracle StmtIn U) >>= fun x =>
        liftComp (V.decide stmt proof.2 x.1).run.withQueryLog
          (ambient + duplexSpongeOracle StmtIn U)) := by
  intro tr
  rw [duplexSpongeFiatShamir_decide_run_eq_completeFromStart, withQueryLog_bind,
    withQueryLog_liftComp_right]
  simp only [bind_map_left, _root_.map_bind, withQueryLog_liftComp_left, Functor.map_map,
    Prod.map, id_eq, QueryLog.fst_append, QueryLog.fst_inr, QueryLog.fst_inl, List.nil_append,
    id_map']
  have hfst : ∀ {α β : Type} (X : OracleComp (duplexSpongeOracle StmtIn U) α)
      (f : α → OracleComp (ambient + duplexSpongeOracle StmtIn U) β),
      (liftComp X.withQueryLog (ambient + duplexSpongeOracle StmtIn U) >>= fun a => f a.1) =
        liftComp X (ambient + duplexSpongeOracle StmtIn U) >>= f := by
    intro α β X f
    rw [← bind_map_left Prod.fst, ← liftComp_map, withQueryLog,
      QueryImpl.fst_map_run_withLogging, simulateQ_id']
  exact hfst _ fun x : PlainView protocol proof.2 × CanonicalDuplexSponge U =>
    liftComp (V.decide stmt proof.2 x.1).run.withQueryLog (ambient + duplexSpongeOracle StmtIn U)

/-- The logged DSFS prefix in the hybrid interface is the logged adversary, the sponge view and
the logged source decision. -/
theorem spongeLoggedPrefix_eq (V : Interactive.Verifier ambient protocol StmtIn (fun _ => StmtOut))
    (codec : Codec protocol U)
    (adv : AdaptiveProver (ambient + duplexSpongeOracle StmtIn U) StmtIn
      (Protocol.narg (Proof U δ protocol)) ProverOut) :
    spongeLoggedPrefix V codec adv = (do
      let (z, log) ← liftPublic adv.nargProgram.withQueryLog
      let view ← spongeView codec z.1 z.2.1
      let d ← liftAmbientHybrid codec (V.decide z.1 z.2.1.2 view).run.withQueryLog
      pure ((z, log), d)) := by
  unfold spongeLoggedPrefix dsfsLoggedPrefix
  simp only [liftPublic_bind, liftPublic_pure, _root_.map_bind]
  refine bind_congr fun zl => ?_
  have key := congrArg (liftPublic (δ := δ) (codec := codec))
    (congrArg (liftComp · (unifSpec + (ambient + duplexSpongeOracle StmtIn U)))
      (fst_withQueryLog_duplexSpongeFiatShamir_decide_run V codec zl.1.1 zl.1.2.1))
  simp only [liftComp_map, liftComp_bind, liftPublic_liftComp_liftComp_left,
    liftPublic_liftComp_liftComp_right, liftPublic_map, liftPublic_bind] at key
  have key' := congrArg (· >>= fun d =>
    (pure (zl, d) : OracleComp (hybridSpec ambient StmtIn U δ codec) _)) key
  simp only [bind_map_left, bind_assoc] at key'
  simp only [LawfulApplicative.map_pure, Prod.mk.eta, key', spongeView, liftSponge, simulateQ_map,
    bind_map_left]

end Hybrid

end Interactive.DuplexSponge
