/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen, Yuxi Zheng, Michele Orrù
-/
module

public import ArkLib.Interactive.FiatShamir.DuplexSponge.KnowledgeSoundness.ExtractionGames
public import ArkLib.Interactive.FiatShamir.DuplexSponge.Soundness.DecoderBiasHop
public import ArkLib.Interactive.FiatShamir.DuplexSponge.StaticCodec

/-!
# The decoder-bias hop for extraction

In the word game followed by a sponge-free tail (`wordGameThen`), replacing the word sampler by
the challenge sampler costs at most the weighted budget of the prefix under `hybridCharge`. The
tail only post-processes the full prefix run (output, ambient state and word state), so it adds
nothing; this is why the tail reads the final word cache instead of querying words.

The direct logged prefix stays within `Q * bias.max + bias.total`: the logged adversary is
charged `bias.max` per counted sponge query, the word view reads each challenge position of the
proof path at most once, and the source decision makes no charged query.

## Main statements

* `prEvent_directExtraction_word_le_challenge`: the hop for the direct extraction game.
-/

@[expose] public section

namespace Interactive.DuplexSponge

open OracleComp OracleSpec Oracle Interaction PFunctor FreeM Interaction.TwoParty.Lens
open scoped NNReal ENNReal

variable {ι StmtIn U : Type} {ambient : OracleSpec ι} [SpongeSize U] {δ : Nat}
  {schedule : StaticProtocol} [SampleableType U]
  [∀ node, SampleableType (challengeSpec plainRoles schedule.toProtocol node)]

section Budgets

/-- The word view reads each challenge position of the proof path at most once. -/
private theorem isChargeBound_wordView {codec : Codec schedule.toProtocol U}
    (bias : Codec.PositionBias schedule codec) (stmt : StmtIn)
    (proof : Proof U δ schedule.toProtocol) :
    IsChargeBound (wordView (ambient := ambient) codec stmt proof)
      (hybridCharge (ambient := ambient) bias) bias.total := by
  unfold wordView liftWord wordViewProgram
  refine isChargeBound_simulateQ
    (c := fun key : StmtIn × Vector U δ × ChallengeNode plainRoles schedule.toProtocol =>
      bias.bound (schedule.challengePosition key.2.2))
    (fun _ => isChargeBound_query _ le_rfl) ?_
  refine (isChargeBound_map_iff' _ _).2 ?_
  refine isChargeBound_simulateQ (c := fun key => saltedNodeCharge bias key.2)
    (fun t => ?_) (isChargeBound_complete_salted bias stmt _)
  rcases t with ⟨key, ⟨_ | ⟨salt, node⟩, h⟩⟩
  · cases h
  · exact (isChargeBound_map_iff' _ _).2 (isChargeBound_query _ le_rfl)

/-- An ambient program embedded in the hybrid interface makes no charged query. -/
private theorem isChargeBound_liftAmbientHybrid {α : Type} {codec : Codec schedule.toProtocol U}
    (bias : Codec.PositionBias schedule codec) (program : OracleComp ambient α) :
    IsChargeBound (liftAmbientHybrid (StmtIn := StmtIn) (δ := δ) codec program)
      (hybridCharge (ambient := ambient) bias) 0 :=
  isChargeBound_simulateQ (c := fun _ => 0)
    (fun _ => isChargeBound_query _ (by simp [hybridCharge])) (isChargeBound_zero _ le_rfl)

/-- The direct logged prefix stays within `Q * bias.max + bias.total`. -/
private theorem isChargeBound_directLoggedPrefix {StmtOut : Type}
    {ProverOut : Transcript plainRoles (Protocol.narg (Proof U δ schedule.toProtocol)) → Type}
    {codec : Codec schedule.toProtocol U} (bias : Codec.PositionBias schedule codec)
    (V : Interactive.Verifier ambient schedule.toProtocol StmtIn (fun _ => StmtOut))
    (adv : AdaptiveProver (ambient + duplexSpongeOracle StmtIn U) StmtIn
      (Protocol.narg (Proof U δ schedule.toProtocol)) ProverOut) (Q : ℕ)
    (hQ : adv.nargProgram.IsQueryBoundP (publicQueryCounts (ι := ι) (StmtIn := StmtIn) (U := U))
      Q) :
    IsChargeBound (directLoggedPrefix V codec adv) (hybridCharge (ambient := ambient) bias)
      (Q * bias.max + bias.total) := by
  have hlog : adv.nargProgram.withQueryLog.IsQueryBoundP
      (publicQueryCounts (ι := ι) (StmtIn := StmtIn) (U := U)) Q :=
    (isQueryBoundP_withQueryLog_iff _ _ _).2 hQ
  refine IsChargeBound.bind (isChargeBound_liftPublic bias _ Q hlog) fun x => ?_
  rw [← add_zero bias.total]
  refine IsChargeBound.bind (isChargeBound_wordView bias _ _) fun _ => ?_
  exact (IsChargeBound.bind (B₂ := 0) (isChargeBound_liftAmbientHybrid bias _) fun _ =>
    isChargeBound_pure _).mono (add_zero _).le

end Budgets

variable [SpongeUnit U] [Fintype U] [∀ n, SampleableType (Vector U n)]
  [∀ node : ChallengeNode plainRoles schedule.toProtocol,
    SampleableType (Move plainRoles (node.val.position schedule.toProtocol))]
  [DecidableEq StmtIn] [DecidableEq U] [DecidableEq (ChallengeNode plainRoles schedule.toProtocol)]

/-- **Decoder-bias hop with a tail.** Replacing the word sampler by the challenge sampler in
`wordGameThen` costs at most the weighted budget of the prefix, whatever the tail. -/
private theorem prEvent_wordGameThen_word_le_challenge {α β : Type}
    {codec : Codec schedule.toProtocol U} (bias : Codec.PositionBias schedule codec)
    (world : StatefulOracle unifSpec ambient)
    (pre : OracleComp (hybridSpec ambient StmtIn U δ codec) α)
    (post : α → (challengeWordSpec StmtIn U δ codec).QueryCache →
      OracleComp (unifSpec + ambient) β)
    {budget : ℝ≥0} (hpre : IsChargeBound pre (hybridCharge (ambient := ambient) bias) budget)
    (event : β → Prop) :
    Pr{let z ← wordGameThen codec world (wordSampler codec) pre post}[event z.1] ≤
      Pr{let z ← wordGameThen codec world (challengeSampler codec) pre post}[event z.1] +
        (budget : ℝ≥0∞) := by
  have hTV : discreteTVDist (wordGameThen codec world (wordSampler codec) pre post)
      (wordGameThen codec world (challengeSampler codec) pre post) ≤ (budget : ℝ) := by
    refine discreteTVDist.bind_bind_le_of_forall_le _ _ _ (by positivity) fun a => ?_
    refine (discreteTVDist.bind_le _ _ _).trans ?_
    exact discreteTVDist_simulateQ_run_le _ _ (hybridCharge bias)
      (discreteTVDist_wordGameImpl_le bias world.impl) _ hpre _
  refine (prEvent_le_prEvent_add_ofReal_discreteTVDist _
    (wordGameThen codec world (challengeSampler codec) pre post) (fun z => event z.1)).trans ?_
  gcongr
  exact (ENNReal.ofReal_le_ofReal hTV).trans_eq (ENNReal.ofReal_coe_nnreal)

/-- **Decoder-bias hop for extraction.** Replacing decoded uniform words by uniform challenges in
the direct extraction game costs at most `Q * bias.max + bias.total`. -/
theorem prEvent_directExtraction_word_le_challenge {StmtOut : Type}
    [DecidableEq (ChallengeNode plainRoles (saltedProtocol U δ schedule.toProtocol))]
    [∀ q, SampleableType (challengeSpec plainRoles (saltedProtocol U δ schedule.toProtocol) q)]
    {ProverOut WitOut : Transcript plainRoles (Protocol.narg (Proof U δ schedule.toProtocol)) →
      Type}
    {WitIn : StmtIn → Type} {outputRelation : PromiseRelation StmtOut}
    (D : StmtIn → Extractor.OutputDecoder (roles := plainRoles)
      (protocol := Protocol.narg (Proof U δ schedule.toProtocol)) (ProverOut := ProverOut)
      (WitOut := WitOut) (fun path => PromiseRelation.const outputRelation
        (Proof U δ schedule.toProtocol) (Protocol.narg.pathEquiv path)))
    (E : Extractor.StraightLine
      (ambient + keyedChallengeSpec StmtIn (saltedProtocol U δ schedule.toProtocol))
      (Protocol.narg (Path (saltedProtocol U δ schedule.toProtocol))) WitIn (saltedFamily WitOut))
    (sc : StaticCodec U schedule)
    (bias : Codec.PositionBias schedule (StaticCodec.toCodec schedule sc))
    (world : StatefulOracle unifSpec ambient)
    (V : Interactive.Verifier ambient schedule.toProtocol StmtIn (fun _ => StmtOut))
    (adv : AdaptiveProver (ambient + duplexSpongeOracle StmtIn U) StmtIn
      (Protocol.narg (Proof U δ schedule.toProtocol)) ProverOut) (Q : ℕ)
    (hQ : adv.nargProgram.IsQueryBoundP (publicQueryCounts (ι := ι) (StmtIn := StmtIn)
      (U := U)) Q)
    (event : ((stmt : StmtIn) ×
        DuplexSpongeOutcome (δ := δ) StmtOut ProverOut × Option (WitIn stmt)) →
      Prop) :
    Pr{let z ← (wordGameThen (StaticCodec.toCodec schedule sc) world
        (wordSampler (StaticCodec.toCodec schedule sc))
        (directLoggedPrefix V (StaticCodec.toCodec schedule sc) adv)
        (dsfsExtractionTail (StaticCodec.toCodec schedule sc) D E))}[event z.1] ≤
      Pr{let z ← (wordGameThen (StaticCodec.toCodec schedule sc) world
        (challengeSampler (StaticCodec.toCodec schedule sc))
        (directLoggedPrefix V (StaticCodec.toCodec schedule sc) adv)
        (dsfsExtractionTail (StaticCodec.toCodec schedule sc) D E))}[event z.1] +
        Q * (bias.max : ℝ≥0∞) + (bias.total : ℝ≥0∞) := by
  refine (prEvent_wordGameThen_word_le_challenge bias world _ _
    (isChargeBound_directLoggedPrefix bias V adv Q hQ) event).trans_eq ?_
  push_cast
  rw [add_assoc]

end Interactive.DuplexSponge
