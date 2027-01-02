/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksei Voskresenskii
-/

import ArkLib.Interactive.FiatShamir.DuplexSponge.Completeness.Quantitative

/-!
# Acceptance tests for quantitative duplex-sponge completeness (`#1851`)

Covers:
1. A one-challenge protocol with proven source completeness error `1 / 256`, a fixed sponge and
   salt where the compiled reduction fails deterministically, and a random-sponge completeness
   bound strictly below `1`.
2. The message–challenge–message echo protocol from `DuplexSpongeCompleteness.lean`.
3. Separate examples exercising:
   * a stateful ambient counter world,
   * an output relation inspecting `WitOut`,
   * a nonuniform private-coin salt sampler,
   * branches with different path lengths, and
   * a surjective decoder with nonzero bias (`biasedDecode 0 = false`, `1, 2 ↦ true`).
-/

namespace Interactive.Tests.DuplexSpongeCompletenessQuantitative

open Interactive.DuplexSponge OracleComp OracleSpec MeasureTheory
open scoped ENNReal NNReal

private instance : SpongeSize UInt8 where
  N := 2
  R := 1

private local instance : SampleableType UInt8 :=
  SampleableType.ofEquiv
    (⟨UInt8.ofFin, UInt8.toFin, by intro i; simp, by intro u; simp⟩ : Fin 256 ≃ UInt8)

private local instance : VCVCompatible Unit where
private local instance : VCVCompatible UInt8 where
private local instance : VCVCompatible Bool where

private theorem card_uint8 : Fintype.card UInt8 = 256 := by
  let e : UInt8 ≃ Fin 256 :=
    ⟨UInt8.toFin, UInt8.ofFin, fun u => by simp, fun i => by simp⟩
  rw [Fintype.card_congr e, Fintype.card_fin]

private abbrev Word := Vector UInt8 1

private def noMessage {α : Sort _} {C : Type} (node : MessageNode (.challenge C .done)) : α :=
  match node with
  | ⟨.inl (), h⟩ => nomatch h
  | ⟨.inr ⟨(), q⟩, _⟩ => nomatch q

private theorem zeroBiasIdTV {α : Type} [SampleableType α] :
    discreteTVDist ($ᵗ α) (id <$> ($ᵗ α)) ≤ (0 : ℝ) := by
  let : MeasurableSpace α := ⊤
  rw [id_map]
  exact le_of_eq (discreteTVDist.self _)

/-! ### 1. One-challenge example: source error `1 / 256`, failing fixed replay, bound `< 1` -/

namespace OneChallenge

private abbrev protocol : ProtocolSpec := .challenge Word .done

private def codec : DuplexSponge.Codec protocol UInt8 where
  messageSize _ := 1
  challengeSize _ := 1
  encode := fun node => noMessage node
  parse := fun node => noMessage node
  parse_encode := fun node => noMessage node
  encode_of_parse_eq_some := fun node => noMessage node
  decode
    | ⟨.inl (), _⟩, word => word
    | ⟨.inr ⟨(), q⟩, _⟩, _ => nomatch q
  decode_surjective
    | ⟨.inl (), _⟩ => Function.surjective_id
    | ⟨.inr ⟨(), q⟩, _⟩ => nomatch q

private def source : Interactive.Reduction emptySpec protocol Unit Unit Word Unit where
  prover _ _ := pure (fun msg => pure (msg, ()))
  verifier.verify _ tr :=
    let w : Word := tr.1
    if w == #v[0] then failure else pure w

private abbrev world : StatefulOracle unifSpec emptySpec := .empty

private local instance : ∀ c, SampleableType (challengeSpec plainRoles protocol c) :=
  fun ⟨node, _⟩ =>
    match node with
    | .inl _ => inferInstanceAs (SampleableType Word)
    | .inr ⟨(), q⟩ => nomatch q

private def zeroBias : Codec.PathBias protocol codec where
  bound _ := 0
  allowances := [0]
  covers := ⟨le_rfl, trivial⟩
  decode_isBiased node := by
    obtain ⟨node, h⟩ := node
    cases node with
    | inl u =>
      cases u
      let : MeasurableSpace Word := ⊤
      let : MeasurableSpace (challengeSpec plainRoles protocol ⟨.inl (), h⟩) := ⊤
      have : MeasurableSingletonClass Word := ⟨fun _ => trivial⟩
      refine (le_of_eq (discreteTVDist.congr_evalDistEq
        (mx' := ($ᵗ Word)) (my' := id <$> ($ᵗ Word)) ?_ ?_)).trans
        (zeroBiasIdTV (α := Word))
      · exact evalDistEq_iff_evalDist_eq.mpr
          (SampleableType.evalDist_uniformSample_inst_irrel _ _)
      · exact EvalDistEq.map_congr id (evalDistEq_iff_evalDist_eq.mpr
          (SampleableType.evalDist_uniformSample_inst_irrel _ _))
    | inr p =>
      cases p.1
      exact nomatch p.2

private theorem source_complete :
    source.completeness world Set.univ Set.univ (1 / 256 : ℝ≥0∞) := by
  rintro ⟨⟩ ⟨⟩ _
  let : MeasurableSpace (Outcome plainRoles protocol (fun _ => Word × Unit) Word) := ⊤
  let : MeasurableSpace Word := ⊤
  have : MeasurableSingletonClass Word := ⟨fun _ => trivial⟩
  change 1 - (1 / 256 : ℝ≥0∞) ≤
    𝒟[(world.prod (.fresh _)).experiment (source.runOutcome () ())] _
  rw [← prEvent_eq_evalDist_of_discrete]
  have hcard : Fintype.card Word = 256 := by
    let e : Word ≃ UInt8 :=
      ⟨fun v => v[0], fun u => #v[u], fun v => by
        ext i hi
        have : i = 0 := by omega
        subst this
        rfl, fun _ => rfl⟩
    rw [Fintype.card_congr e, card_uint8]
  have hne_prob : Pr{let w ← ($ᵗ Word)}[w ≠ #v[0]] = 1 - (1 / 256 : ℝ≥0∞) := by
    have hsum : Pr{let w ← ($ᵗ Word)}[w = #v[0]] + Pr{let w ← ($ᵗ Word)}[w ≠ #v[0]] = 1 := by
      simpa using prEvent_add_prEvent_not (mx := ($ᵗ Word)) (p := fun w => w = #v[0])
    have hz : Pr{let w ← ($ᵗ Word)}[w = #v[0]] = (1 / 256 : ℝ≥0∞) := by
      rw [prEvent_eq_evalDist_of_discrete, SampleableType.evalDist_uniformSample,
        ProbabilityTheory.uniformOn_univ]
      have hset : {x : Word | x = #v[0]} = {#v[0]} := by ext w; simp
      rw [hset, Measure.count_singleton, hcard]
      simp [one_div]
    rw [hz, add_comm] at hsum
    exact ENNReal.eq_sub_of_add_eq (by simp) hsum
  have hsrc_run :
      Interaction.TwoParty.Lens.run protocol
          ((source.prover () ()).simulate
            (QueryImpl.proverWithCoins (chal := challengeSpec plainRoles protocol)))
          (sampler plainRoles protocol QueryImpl.challengeWithCoins) =
        (fun w : (challengeSpec plainRoles protocol).Range ⟨.inl (), rfl⟩ =>
          (⟨⟨w, ()⟩, (w, ()), ()⟩ :
            (_ : Transcript protocol) × (Word × Unit) × Unit)) <$>
          QueryImpl.challengeWithCoins (ambient := emptySpec)
            (⟨.inl (), rfl⟩ : ChallengeNode plainRoles protocol) :=
    rfl
  have hexp_eq : (world.prod (.fresh _)).experiment (source.runOutcome () ()) =
      (fun w : Word =>
        (⟨⟨w, ()⟩, (w, ()), if w == #v[0] then none else some w⟩ :
          Outcome plainRoles protocol (fun _ => Word × Unit) Word)) <$> ($ᵗ Word) := by
    unfold StatefulOracle.experiment StatefulOracle.runGame
    rw [Reduction.runOutcome, Verifier.runWithCoins, hsrc_run]
    simp only [StatefulOracle.prod, StatefulOracle.fresh, StatefulOracle.withImports,
      Verifier.liftWorld_self, source, StateT.run'_eq,
      simulateQ_bind, simulateQ_pure, StateT.run_bind, StateT.run_pure,
      LawfulMonad.pure_bind, QueryImpl.challengeWithCoins, QueryImpl.restrictRight_apply,
      QueryImpl.reassocRight_apply_inr, QueryImpl.Stateful.ofStateless,
      map_eq_bind_pure_comp, Function.comp_def, bind_assoc]
    let h := unifSpec.passthrough +
      (QueryImpl.liftTarget (StateT PUnit.{1} (OracleComp unifSpec))
        (QueryImpl.empty : QueryImpl emptySpec (OracleComp unifSpec))).parallelStateT
        (QueryImpl.liftTarget (StateT PUnit.{1} (OracleComp unifSpec))
          (uniformSampleImpl (spec := challengeSpec plainRoles protocol)))
    change (do
      let x ← ($ᵗ Word)
      let x_1 ← (simulateQ h (simulateQ QueryImpl.verifierWithCoins
        (OptionT.run (if (x == #v[0]) = true then failure else pure x :
          OptionT (OracleComp emptySpec) Word)))).run (PUnit.unit, PUnit.unit)
      pure (⟨⟨x, ()⟩, ((x, ()), x_1.1)⟩ :
        Outcome plainRoles protocol (fun _ => Word × Unit) Word)) = _
    refine bind_congr fun w => ?_
    by_cases hw : w = #v[0]
    · simp only [hw, beq_self_eq_true, ↓reduceIte, OptionT.run_failure]
      erw [simulateQ_pure, StateT.run_pure]
      simp
    · have hbeq : (w == #v[0]) = false := beq_false_of_ne hw
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte, OptionT.run_pure]
      erw [simulateQ_pure, StateT.run_pure]
      simp
  rw [hexp_eq, prEvent_map]
  have hpred : (fun w : Word =>
      OutputJudgement.ofPair.honest Set.univ
        (⟨⟨w, ()⟩, (w, ()), if w == #v[0] then none else some w⟩ :
          Outcome plainRoles protocol (fun _ => Word × Unit) Word)) =
      (fun w : Word => w ≠ #v[0]) := by
    funext w
    apply propext
    by_cases hw : w = #v[0]
    · simp [hw, OutputJudgement.ofPair_honest_iff]
    · have hbeq : (w == #v[0]) = false := beq_false_of_ne hw
      simp [hw, hbeq, OutputJudgement.ofPair_honest_iff]
  rw [hpred, hne_prob]

/-- Compiled reduction against a random sponge satisfies completeness error `5 / 256 < 1`. -/
example :
    (Reduction.duplexSpongeFiatShamir source codec 1 (liftM ($ᵗ Vector UInt8 1))).completeness
      (world.prod (randomSpongeOracle Unit UInt8)) Set.univ Set.univ
      ((1 / 256 : ℝ≥0∞) + min 1 ((((rateBlocks UInt8 1 + 1) ^ 2 : ℕ) : ℝ≥0∞) /
        (Fintype.card UInt8 : ℝ≥0∞) ^ (SpongeSize.C UInt8)) + (zeroBias.total : ℝ≥0∞)) :=
  Reduction.duplexSpongeFiatShamir_completeness source world codec ($ᵗ Vector UInt8 1)
    source_complete ⟨⟨not_false, trivial⟩, fun node => noMessage node⟩ 1 ⟨by decide, trivial⟩
    zeroBias

/-- Numeric check that the compiled completeness error is strictly below `1`. -/
example :
    (1 / 256 : ℝ≥0∞) + min 1 ((((rateBlocks UInt8 1 + 1) ^ 2 : ℕ) : ℝ≥0∞) /
      (Fintype.card UInt8 : ℝ≥0∞) ^ (SpongeSize.C UInt8)) + (zeroBias.total : ℝ≥0∞) < 1 := by
  have hrb : rateBlocks UInt8 1 = 1 := rfl
  have hc : SpongeSize.C UInt8 = 1 := rfl
  have hcard : Fintype.card UInt8 = 256 := card_uint8
  have hb : zeroBias.total = 0 := by simp [Codec.PathBias.total, zeroBias]
  rw [hrb, hc, hcard, hb]
  have hle : min (1 : ℝ≥0∞) (((1 + 1) ^ 2 : ℕ) / (256 : ℝ≥0∞) ^ 1) ≤ 4 / 256 := by
    refine (min_le_right _ _).trans_eq ?_
    simp [pow_one]
  calc (1 / 256 : ℝ≥0∞) + min 1 (((1 + 1) ^ 2 : ℕ) / (256 : ℝ≥0∞) ^ 1) + (0 : ℝ≥0)
      = 1 / 256 + min 1 (((1 + 1) ^ 2 : ℕ) / (256 : ℝ≥0∞) ^ 1) := by simp
    _ ≤ 1 / 256 + 4 / 256 := add_le_add le_rfl hle
    _ = 5 / 256 := by rw [← ENNReal.add_div]; norm_num
    _ < 1 := by
        rw [ENNReal.div_lt_iff (Or.inl (by norm_num)) (Or.inl (by norm_num))]
        norm_num

/-- A fixed sponge whose identity permutation maps `#v[0, 0]` to `#v[0, 0]` fails replay
deterministically when the salt is `#v[0]`. -/
def badFamily : DuplexSpongeOracleFamily Unit UInt8 :=
  (⟨fun _ => #v[0]⟩, Equiv.refl (CanonicalSpongeState UInt8))

example :
    let game := ((fixedSpongeWorld world badFamily).prod (.fresh _)).experiment
      ((Reduction.duplexSpongeFiatShamir source codec 1 (pure #v[0])).runOutcome () ())
    Pr{let o ← game}[OutputJudgement.ofPair.honest Set.univ o] = 0 := by
  intro game
  have hgame : game =
      (pure (ofOutcome (#v[0] : Word)
        (⟨⟨(#v[0] : Word), ()⟩, ((#v[0] : Word), ()), none⟩ :
          Outcome plainRoles protocol (fun _ => Word × Unit) Word)) : ProbComp _) := by
    dsimp only [game]
    rw [Reduction.experiment_duplexSpongeFiatShamir_fixed, fixedChallengeWorld,
      StatefulOracle.experiment_eq_map_experimentWithState,
      ← StatefulOracle.experimentWithState_simulateQ,
      simulateQ_runOutcome_fixedChallenge]
    have hmsg : codec.decode (⟨.inl (), rfl⟩ : ChallengeNode plainRoles protocol)
        (evalWithAnswerFn (fixedForwardImpl badFamily.realizationAnswer)
          ((fixedSpongeStart badFamily () (#v[0] : Word)).squeeze
            (codec.challengeSize (⟨.inl (), rfl⟩ : ChallengeNode plainRoles protocol)))).1 =
        (#v[0] : Word) := by
      simp [badFamily, fixedSpongeStart, DuplexSponge.start,
        DuplexSponge.absorb, DuplexSponge.squeeze, evalWithAnswerFn,
        fixedForwardImpl, DuplexSpongeOracleFamily.realizationAnswer, codec]
      rfl
    generalize hf : fixedForwardImpl badFamily.realizationAnswer = forward at hmsg ⊢
    generalize hs : fixedSpongeStart badFamily () (#v[0] : Word) = sponge at hmsg ⊢
    simp only [source, protocol, ProtocolSpec.challenge, ProtocolSpec.done,
      runProverTranscript, StatefulOracle.experimentWithState]
    set root : ChallengeNode plainRoles protocol := ⟨.inl (), rfl⟩
    set msg : Word := codec.decode root (evalWithAnswerFn forward (sponge.squeeze
      (codec.challengeSize root))).1
    have hmsg_eq : msg = (#v[0] : Word) := hmsg
    simp only [LawfulMonad.pure_bind, hmsg_eq, QueryImpl.Stateful.runState]
    erw [simulateQ_pure]
    simp only [PFunctor.FreeM.pure_eq_pure, PFunctor.FreeM.liftBind_eq, PFunctor.FreeM.bind_eq_bind,
      PFunctor.FreeM.Displayed.pure_eq, StateT.run_pure, hmsg_eq]
    exact map_pure _ _
  rw [hgame, prEvent_eq_zero_iff]
  intro o ho
  simp only [support_pure, Set.mem_singleton_iff] at ho
  subst ho
  simp [ofOutcome, OutputJudgement.ofPair_honest_iff]

end OneChallenge

/-! ### 2. Message–challenge–message echo protocol -/

namespace Echo

private abbrev protocol : ProtocolSpec :=
  .liftBind (.message Word) fun _ => .liftBind (.challenge Word) fun _ =>
    .liftBind (.message Word) fun _ => .pure ⟨⟩

private def codec : DuplexSponge.Codec protocol UInt8 where
  messageSize _ := 1
  challengeSize _ := 1
  encode := fun ⟨node, h⟩ v =>
    match node with
    | .inl _ => v
    | .inr ⟨_, .inl _⟩ => nomatch h
    | .inr ⟨_, .inr ⟨⟨⟩, .inl _⟩⟩ => v
    | .inr ⟨_, .inr ⟨⟨⟩, .inr ⟨_, node⟩⟩⟩ => nomatch node
  parse := fun ⟨node, h⟩ word =>
    match node with
    | .inl _ => some word
    | .inr ⟨_, .inl _⟩ => nomatch h
    | .inr ⟨_, .inr ⟨⟨⟩, .inl _⟩⟩ => some word
    | .inr ⟨_, .inr ⟨⟨⟩, .inr ⟨_, node⟩⟩⟩ => nomatch node
  parse_encode := fun ⟨node, h⟩ _ =>
    match node with
    | .inl _ => rfl
    | .inr ⟨_, .inl _⟩ => nomatch h
    | .inr ⟨_, .inr ⟨⟨⟩, .inl _⟩⟩ => rfl
    | .inr ⟨_, .inr ⟨⟨⟩, .inr ⟨_, node⟩⟩⟩ => nomatch node
  encode_of_parse_eq_some := fun ⟨node, h⟩ _ _ hparse =>
    match node with
    | .inl _ => (Option.some.inj hparse).symm
    | .inr ⟨_, .inl _⟩ => nomatch h
    | .inr ⟨_, .inr ⟨⟨⟩, .inl _⟩⟩ => (Option.some.inj hparse).symm
    | .inr ⟨_, .inr ⟨⟨⟩, .inr ⟨_, node⟩⟩⟩ => nomatch node
  decode := fun ⟨node, h⟩ v =>
    match node with
    | .inl _ => nomatch h
    | .inr ⟨_, .inl _⟩ => v
    | .inr ⟨_, .inr ⟨⟨⟩, node⟩⟩ => nomatch node
  decode_surjective := fun ⟨node, h⟩ =>
    match node with
    | .inl _ => nomatch h
    | .inr ⟨_, .inl _⟩ => Function.surjective_id
    | .inr ⟨_, .inr ⟨⟨⟩, node⟩⟩ => nomatch node

private def source : Interactive.Proof emptySpec protocol Unit Unit where
  prover _ _ := pure ⟨#v[13], pure fun challenge => pure ⟨challenge, pure ((), ())⟩⟩
  verifier.verify _ tr :=
    let challenge : Word := tr.2.1
    if challenge == tr.2.2.1 then pure () else failure

private abbrev world : StatefulOracle unifSpec emptySpec := .empty

private local instance : ∀ c, SampleableType (challengeSpec plainRoles protocol c) :=
  fun ⟨node, h⟩ =>
    match node with
    | .inl _ => nomatch h
    | .inr ⟨_, .inl _⟩ => inferInstanceAs (SampleableType Word)
    | .inr ⟨_, .inr ⟨⟨⟩, node⟩⟩ => nomatch node

private def echoBias : Codec.PathBias protocol codec where
  bound _ := 0
  allowances := [0]
  covers := fun _ => ⟨le_rfl, fun _ => trivial⟩
  decode_isBiased := fun ⟨node, h⟩ =>
    match node with
    | .inl _ => nomatch h
    | .inr ⟨_, .inl _⟩ => zeroBiasIdTV (α := Word)
    | .inr ⟨_, .inr ⟨⟨⟩, node⟩⟩ => nomatch node

private abbrev echoRoot : ChallengeNode plainRoles protocol :=
  ⟨.inr ⟨#v[13], .inl ⟨⟩⟩, rfl⟩

private theorem echo_source_run :
    Interaction.TwoParty.Lens.run protocol
        ((source.prover () ()).simulate
          (QueryImpl.proverWithCoins (chal := challengeSpec plainRoles protocol)))
        (sampler plainRoles protocol QueryImpl.challengeWithCoins) =
      (fun c : (challengeSpec plainRoles protocol).Range echoRoot =>
        (⟨⟨#v[13], c, c, ⟨⟩⟩, ((), ()), ()⟩ :
          (_ : Transcript protocol) × (Unit × Unit) × Unit)) <$>
        QueryImpl.challengeWithCoins (ambient := emptySpec) echoRoot :=
  rfl

private theorem echo_source_complete : source.completeness world Set.univ Set.univ 0 := by
  rintro ⟨⟩ ⟨⟩ _
  let : MeasurableSpace (Outcome plainRoles protocol (fun _ => Unit × Unit) Unit) := ⊤
  change 1 - 0 ≤ 𝒟[(world.prod (.fresh _)).experiment (source.runOutcome () ())] _
  rw [← prEvent_eq_evalDist_of_discrete, prEvent_eq_one_of_forall_mem_support]
  · simp
  · intro o ho
    have ho := StatefulOracle.support_experiment_subset _ _ ho
    rw [Reduction.runOutcome, Verifier.runWithCoins, echo_source_run] at ho
    simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at ho
    obtain ⟨x, hx, v, hv, rfl⟩ := ho
    rw [_root_.support_map] at hx
    obtain ⟨c, -, rfl⟩ := hx
    simp only [Verifier.liftWorld_self, source] at hv
    have hcc : (show Word from c) == (show Word from c) := beq_self_eq_true _
    simp only [hcc, ↓reduceIte, OptionT.run_pure, simulateQ_pure, support_pure,
      Set.mem_singleton_iff] at hv
    subst hv
    exact OutputJudgement.ofPair_honest_iff.mpr ⟨(), rfl, rfl, Set.mem_univ _⟩

example :
    (Reduction.duplexSpongeFiatShamir source codec 2 (pure #v[7, 42])).completeness
      (world.prod (randomSpongeOracle Unit UInt8)) Set.univ Set.univ
      (0 + min 1 ((((rateBlocks UInt8 2 + 3) ^ 2 : ℕ) : ℝ≥0∞) /
        (Fintype.card UInt8 : ℝ≥0∞) ^ (SpongeSize.C UInt8)) + (echoBias.total : ℝ≥0∞)) :=
  Reduction.duplexSpongeFiatShamir_completeness source world codec (pure #v[7, 42])
    echo_source_complete
    ⟨fun _ => ⟨not_false, ⟨not_false, fun _ => ⟨not_false, trivial⟩⟩⟩,
     fun ⟨node, h⟩ => match node with
      | .inl _ => Nat.zero_lt_one
      | .inr ⟨_, .inl _⟩ => nomatch h
      | .inr ⟨_, .inr ⟨⟨⟩, .inl _⟩⟩ => Nat.zero_lt_one
      | .inr ⟨_, .inr ⟨⟨⟩, .inr ⟨_, n⟩⟩⟩ => nomatch n⟩
    3
    ⟨by change rateBlocks UInt8 1 ≤ 3; decide, fun _ =>
      ⟨by change rateBlocks UInt8 1 ≤ 3 - rateBlocks UInt8 1; decide,
       by change rateBlocks UInt8 1 ≤ 3 - rateBlocks UInt8 1 - rateBlocks UInt8 1; decide,
       fun _ => trivial⟩⟩
    echoBias

end Echo

/-! ### 3. Stateful counter world, `WitOut` relation, nonuniform salt, variable branches,
and surjective decoder with nonzero bias -/

namespace Features

/-- Ambient world exposing a single counter tick query returning `Nat`. -/
private abbrev counterSpec : OracleSpec Unit := Unit →ₒ Nat

/-- Stateful ambient counter incrementing on every query starting from `0`. -/
private def counterWorld : StatefulOracle unifSpec counterSpec where
  State := Nat
  init := pure 0
  impl := ⟨fun _ => StateT.mk fun n => pure (n, n + 1)⟩

private abbrev doneProto : ProtocolSpec := .pure ⟨⟩

private def doneCodec : DuplexSponge.Codec doneProto UInt8 where
  messageSize := fun ⟨_, h⟩ => nomatch h
  challengeSize := fun ⟨_, h⟩ => nomatch h
  encode := fun ⟨_, h⟩ => nomatch h
  parse := fun ⟨_, h⟩ => nomatch h
  parse_encode := fun ⟨_, h⟩ => nomatch h
  encode_of_parse_eq_some := fun ⟨_, h⟩ => nomatch h
  decode := fun ⟨_, h⟩ => nomatch h
  decode_surjective := fun ⟨_, h⟩ => nomatch h

private local instance : ∀ c, SampleableType (challengeSpec plainRoles doneProto c) :=
  fun ⟨_, h⟩ => nomatch h

private def doneBias : Codec.PathBias doneProto doneCodec where
  bound := fun ⟨_, h⟩ => nomatch h
  allowances := []
  covers := trivial
  decode_isBiased := fun ⟨_, h⟩ => nomatch h

/-- Reduction querying the stateful counter and exposing it in `WitOut`. -/
private def counterRed :
    Interactive.Reduction counterSpec doneProto Unit Unit Unit Nat where
  prover _ _ := do
    let k ← query (spec := unifSpec + counterSpec) (.inr ())
    pure ((), k)
  verifier.verify _ _ := pure ()

/-- Output relation explicitly inspecting `WitOut` (`k = 0`). -/
private def outRelWit : Set (Unit × Nat) := {p | p.2 = 0}

/-- Nonuniform salt sampler always emitting `#v[7]`. -/
private def fixedSalt : ProbComp (Vector UInt8 1) := pure #v[7]

private theorem counter_complete : counterRed.completeness counterWorld Set.univ outRelWit 0 := by
  intro _ _ _
  let : MeasurableSpace (Outcome plainRoles doneProto (fun _ => Unit × Nat) Unit) := ⊤
  change 1 - 0 ≤ 𝒟[(counterWorld.prod (.fresh _)).experiment (counterRed.runOutcome () ())] _
  rw [← prEvent_eq_evalDist_of_discrete, prEvent_eq_one_of_forall_mem_support]
  · simp
  · intro o ho
    have : o = ⟨⟨⟩, ((), 0), some ()⟩ := by
      rw [Reduction.runOutcome, Verifier.runWithCoins, Interaction.TwoParty.Lens.run_pure] at ho
      dsimp only [StatefulOracle.experiment, StatefulOracle.runGame, counterWorld, counterRed,
        StateT.run'_eq, StatefulOracle.prod, StatefulOracle.fresh, StatefulOracle.withImports,
        Verifier.liftWorld, Generic.ProverStrategy.simulate, sampler, samplerEnd,
        QueryImpl.proverWithCoins, Interaction.TwoParty.Lens.PureEnd.toStrategy,
        Interaction.TwoParty.Lens.PureEnd.mapOutput,
        QueryImpl.Stateful.ofStateless] at ho
      let impl := unifSpec.passthrough +
        QueryImpl.parallelStateT
          ({ toFun := fun _ => StateT.mk fun n => pure (n, n + 1) } :
            QueryImpl.Stateful unifSpec counterSpec Nat)
          (QueryImpl.liftTarget (StateT PUnit.{1} (OracleComp unifSpec))
            (uniformSampleImpl (spec := challengeSpec plainRoles doneProto)))
      let prog : OracleComp (unifSpec + (counterSpec + challengeSpec plainRoles doneProto))
          (Unit × Nat) :=
        simulateQ QueryImpl.reassocRight.restrictLeft (do
          let k ← query (spec := unifSpec + counterSpec) (.inr ())
          pure ((), k))
      have hho :
          ((do
            let x ← (simulateQ impl prog).run (0, PUnit.unit)
            pure (⟨PUnit.unit, (x.1, some ())⟩ :
              Outcome plainRoles doneProto (fun _ => Unit × Nat) Unit)) : ProbComp _) =
          pure ⟨PUnit.unit, (((), 0), some ())⟩ := by
        dsimp only [impl, prog]
        simp only [simulateQ_bind, simulateQ_pure, StateT.run_bind, StateT.run_pure]
        rfl
      simp only [bind_assoc, LawfulMonad.pure_bind, map_eq_bind_pure_comp,
        Function.comp_def] at ho
      have ho' : o ∈ support (do
          let x ← (simulateQ impl prog).run (0, PUnit.unit)
          pure (⟨PUnit.unit, (x.1, some ())⟩ :
            Outcome plainRoles doneProto (fun _ => Unit × Nat) Unit)) := by
        exact ho
      rw [hho, support_pure, Set.mem_singleton_iff] at ho'
      exact ho'
    subst this
    exact OutputJudgement.ofPair_honest_iff.mpr ⟨(), rfl, rfl, rfl⟩

/-- Exercises stateful ambient counter world + `WitOut` relation + nonuniform salt sampler. -/
example :
    (Reduction.duplexSpongeFiatShamir counterRed doneCodec 1 (liftM fixedSalt)).completeness
      (counterWorld.prod (randomSpongeOracle Unit UInt8)) Set.univ outRelWit
      (0 + min 1 ((((rateBlocks UInt8 1 + 0) ^ 2 : ℕ) : ℝ≥0∞) /
        (Fintype.card UInt8 : ℝ≥0∞) ^ (SpongeSize.C UInt8)) + (doneBias.total : ℝ≥0∞)) :=
  Reduction.duplexSpongeFiatShamir_completeness counterRed counterWorld doneCodec fixedSalt
    counter_complete ⟨trivial, fun ⟨_, h⟩ => nomatch h⟩ 0 trivial doneBias

/-- Branching protocol: branch `false` terminates immediately; branch `true` asks a challenge. -/
private abbrev branchProto : ProtocolSpec :=
  .liftBind (.message Bool) fun (b : Bool) =>
    if b then ProtocolSpec.challenge Word ProtocolSpec.done else ProtocolSpec.done

private def branchCodec : DuplexSponge.Codec branchProto UInt8 where
  messageSize _ := 1
  challengeSize _ := 1
  encode := fun ⟨node, h⟩ v =>
    match node with
    | .inl _ => #v[if (show Bool from v) then 1 else 0]
    | .inr ⟨false, n⟩ => nomatch n
    | .inr ⟨true, .inl _⟩ => nomatch h
    | .inr ⟨true, .inr ⟨_, n⟩⟩ => nomatch n
  parse := fun ⟨node, h⟩ w =>
    match node with
    | .inl _ =>
      if w == #v[1] then some true else if w == #v[0] then some false else none
    | .inr ⟨false, n⟩ => nomatch n
    | .inr ⟨true, .inl _⟩ => nomatch h
    | .inr ⟨true, .inr ⟨_, n⟩⟩ => nomatch n
  parse_encode := fun ⟨node, h⟩ v =>
    match node with
    | .inl _ => by dsimp only; cases v <;> rfl
    | .inr ⟨false, n⟩ => nomatch n
    | .inr ⟨true, .inl _⟩ => nomatch h
    | .inr ⟨true, .inr ⟨_, n⟩⟩ => nomatch n
  encode_of_parse_eq_some := fun ⟨node, h⟩ w v hparse =>
    match node with
    | .inl _ => by
      dsimp only at hparse
      split_ifs at hparse with h1 h0
      · cases hparse; exact (beq_iff_eq.mp h1).symm
      · cases hparse; exact (beq_iff_eq.mp h0).symm
    | .inr ⟨false, n⟩ => nomatch n
    | .inr ⟨true, .inl _⟩ => nomatch h
    | .inr ⟨true, .inr ⟨_, n⟩⟩ => nomatch n
  decode := fun ⟨node, h⟩ w =>
    match node with
    | .inl _ => nomatch h
    | .inr ⟨false, n⟩ => nomatch n
    | .inr ⟨true, .inl _⟩ => w
    | .inr ⟨true, .inr ⟨_, n⟩⟩ => nomatch n
  decode_surjective := fun ⟨node, h⟩ =>
    match node with
    | .inl _ => nomatch h
    | .inr ⟨false, n⟩ => nomatch n
    | .inr ⟨true, .inl _⟩ => Function.surjective_id
    | .inr ⟨true, .inr ⟨_, n⟩⟩ => nomatch n

private local instance : ∀ c, SampleableType (challengeSpec plainRoles branchProto c) :=
  fun ⟨node, _⟩ =>
    match node with
    | .inl _ => nomatch ‹_›
    | .inr ⟨false, n⟩ => nomatch n
    | .inr ⟨true, .inl _⟩ => inferInstanceAs (SampleableType Word)
    | .inr ⟨true, .inr ⟨_, n⟩⟩ => nomatch n

private def branchBias : Codec.PathBias branchProto branchCodec where
  bound _ := 0
  allowances := [0]
  covers := fun b => by
    cases b
    · exact trivial
    · exact ⟨le_rfl, trivial⟩
  decode_isBiased := fun ⟨node, h⟩ =>
    match node with
    | .inl _ => nomatch h
    | .inr ⟨false, n⟩ => nomatch n
    | .inr ⟨true, .inl _⟩ => zeroBiasIdTV (α := Word)
    | .inr ⟨true, .inr ⟨_, n⟩⟩ => nomatch n

/-- Exercises variable-length protocol branches (`0` vs `1` verifier challenges). -/
example :
    Codec.HasHonestBudget branchProto branchCodec 2 ∧ branchBias.total = 0 := by
  refine ⟨⟨by decide, fun b => ?_⟩, by simp [Codec.PathBias.total, branchBias]⟩
  cases b
  · exact trivial
  · exact ⟨by decide, trivial⟩

/-- Surjective biased decoder on `Bool`: byte `0 ↦ false`, all other `255` bytes `↦ true`. -/
private abbrev biasedProto : ProtocolSpec := .challenge Bool .done

private def biasedDecode (w : Word) : Bool := w[0] != 0

private def biasedCodec : DuplexSponge.Codec biasedProto UInt8 where
  messageSize _ := 1
  challengeSize _ := 1
  encode := fun node => noMessage node
  parse := fun node => noMessage node
  parse_encode := fun node => noMessage node
  encode_of_parse_eq_some := fun node => noMessage node
  decode
    | ⟨.inl (), _⟩, w => biasedDecode w
    | ⟨.inr ⟨(), q⟩, _⟩, _ => nomatch q
  decode_surjective
    | ⟨.inl (), _⟩ => fun b => match b with
      | false => ⟨#v[0], rfl⟩
      | true => ⟨#v[1], rfl⟩
    | ⟨.inr ⟨(), q⟩, _⟩ => nomatch q

private local instance : ∀ c, SampleableType (challengeSpec plainRoles biasedProto c) :=
  fun ⟨node, _⟩ =>
    match node with
    | .inl _ => inferInstanceAs (SampleableType Bool)
    | .inr ⟨(), q⟩ => nomatch q

private def nonzeroBias : Codec.PathBias biasedProto biasedCodec where
  bound _ := 1
  allowances := [1]
  covers := ⟨le_rfl, trivial⟩
  decode_isBiased node := by
    obtain ⟨node, h⟩ := node
    cases node with
    | inl u =>
      cases u
      let : MeasurableSpace Bool := ⊤
      exact discreteTVDist.le_one _ _
    | inr p =>
      cases p.1
      exact nomatch p.2

/-- Exercises a surjective decoder whose bias is strictly positive (`biasedDecode 0 = false`,
while `biasedDecode 1 = biasedDecode 2 = true`). -/
example : (0 : ℝ≥0) < nonzeroBias.total ∧
    biasedDecode #v[0] = false ∧ biasedDecode #v[1] = true ∧ biasedDecode #v[2] = true := by
  refine ⟨by simp [Codec.PathBias.total, nonzeroBias], by decide, by decide, by decide⟩

end Features

#print axioms Interactive.DuplexSponge.Reduction.duplexSpongeFiatShamir_completeness

end Interactive.Tests.DuplexSpongeCompletenessQuantitative
