/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen, Yuxi Zheng, Michele Orrù, Quang Dao
-/

import ArkLib.Interactive.FiatShamir.DuplexSponge.ZeroKnowledge
import ArkLib.Interactive.FiatShamir.DuplexSponge.Nondegeneracy

/-!
# Adaptive zero knowledge on arbitrary schedules

Verify that `Simulator` (via the open partial rate buffer `SpongeBuffer`) and
`Reduction.duplexSpongeFiatShamir_zeroKnowledgeWith` / `_zeroKnowledge` work directly on the
original reduction, codec, and decoder-bias bound with no `Codec.ChallengesAligned` premise:

1. `V₁(1) → V₂(2)` sharing one rate block (`R = 4`).
2. `V₁(3) → V₂(3)` straddling two rate blocks (`R = 4`).
3. `V₁(1) → P(0) → V₂(2)` skipping flush on the empty prover message (`R = 4`).
4. `P(1) → V(0) → P(1)` and `V(0) → V(1)` with zero-length challenges (`R = 4`).
5. Initial challenge `V(1) → P(1)` and trailing prover message `P(1) → V(1) → P(1)`.
6. Branching tree where `false` follows `V₁(1) → V₂(1)` and `true` follows `P(1) → V(1) → P(1)`.
-/

namespace Interactive.Tests.DuplexSpongeZKSchedule

open Interactive.DuplexSponge OracleComp OracleSpec Interaction.TwoParty.Lens

private instance : VCVCompatible UInt8 where
private instance : VCVCompatible Unit where

private instance : SpongeSize UInt8 where
  N := 5
  R := 4

private abbrev ambient : OracleSpec Unit := Unit →ₒ Vector UInt8 2
private abbrev ambientImpl : QueryImpl ambient ProbComp := ⟨fun _ => pure #v[0, 0]⟩
private abbrev input : Set (Unit × Unit) := {⟨(), ()⟩}
private abbrev W (n : Nat) := Vector UInt8 n

private def detCoins : QueryImpl unifSpec Id := ⟨fun _ => 0⟩
private def detPerm : QueryImpl (forwardPermutationOracle (CanonicalSpongeState UInt8)) Id :=
  ⟨fun s => s.map (· + 1)⟩

private def execCompile {protocol : ProtocolSpec} (codec : Codec protocol UInt8)
    (sampler : ChallengeSampler protocol codec) (tr : Transcript protocol) :
    PermutationProgram UInt8 :=
  let start : CanonicalDuplexSponge UInt8 :=
    { state := #v[0, 0, 0, 0, 0], absorbPos := 0, squeezePos := Fin.last 4 }
  simulateQ (detCoins + detPerm) (compileTranscriptSponge protocol codec sampler tr (.closed start))

private def idSampler {protocol : ProtocolSpec} (codec : Codec protocol UInt8)
    [∀ c : ChallengeNode plainRoles protocol,
      DecidableEq (Move plainRoles (c.val.position protocol))]
    [∀ c : ChallengeNode plainRoles protocol, FinEnum (Vector UInt8 (codec.challengeSize c))] :
    ChallengeSampler protocol codec :=
  ChallengeSampler.uniform codec

private theorem decode_bijective_of_id {α β : Type} (e : α ≃ β) :
    Function.Bijective e := e.bijective

private theorem zero_tv_id {protocol : ProtocolSpec} (codec : Codec protocol UInt8)
    [∀ c : ChallengeNode plainRoles protocol, SampleableType (challengeSpec plainRoles protocol c)]
    (node : ChallengeNode plainRoles protocol)
    (hbij : Function.Bijective (codec.decode node)) :
    discreteTVDist ($ᵗ (challengeSpec plainRoles protocol node))
      (codec.decode node <$> ($ᵗ (Vector UInt8 (codec.challengeSize node)))) ≤ 0 := by
  rw [discreteTVDist.eq_zero_of_evalDistEq
    (SampleableType.map_uniformSample_evalDistEq_of_bijective
      (β := challengeSpec plainRoles protocol node) hbij).symm]

private theorem emptyVerifier_viewLaw {protocol : ProtocolSpec}
    [∀ c : ChallengeNode plainRoles protocol, SampleableType (challengeSpec plainRoles protocol c)]
    (R : Interactive.Proof ambient protocol Unit Unit)
    (hv : ∀ s tr, (R.verifier.verify s tr).run = pure (some ()))
    (stmt wit : Unit) :
    R.honestVerifierView (.ofStateless ambientImpl) stmt wit =ᵈ
      (fun tr : Transcript protocol => (⟨tr.path, ⟨tr, rfl⟩, []⟩ : HonestVerifierView ambient _))
        <$> HonestInteraction.interact (QueryImpl.id' unifSpec + ambientImpl)
          protocol (R.prover stmt wit) (fun c => $ᵗ (challengeSpec plainRoles protocol c)) := by
  have h := HonestInteraction.honestTranscript_ofStateless ambientImpl R stmt wit
  refine EvalDistEq.trans ?_
    (EvalDistEq.map_congr
      (fun tr : Transcript protocol =>
        (⟨tr.path, ⟨tr, rfl⟩, []⟩ : HonestVerifierView ambient protocol)) h)
  let : MeasurableSpace (HonestVerifierView ambient protocol) := ⊤
  apply EvalDistEq.of_evalDist_eq
  apply congrArg evalDist
  unfold Reduction.honestVerifierView
  have hrun :
      ((StatefulOracle.ofStateless ambientImpl).prod
        (.fresh (challengeSpec plainRoles protocol))).experiment (R.viewProgram stmt wit) =
        simulateQ (QueryImpl.id' unifSpec + (ambientImpl + uniformSampleImpl))
          (R.viewProgram stmt wit) :=
    (StatefulOracle.experiment_stateless_withImports (pure PUnit.unit) ambientImpl
      uniformSampleImpl _).trans (LawfulMonad.pure_bind _ _)
  rw [hrun, Reduction.viewProgram_eq_bind, simulateQ_bind]
  simp only [Functor.map_map, _root_.map_bind]
  refine bind_congr fun result => ?_
  rw [hv]; simp

/-! ## Case 1 & 2: `V₁(a) → V₂(b)` (same block for `1, 2`; straddling 2 blocks for `3, 3`) -/

section TwoChallenges

private abbrev vvProto (a b : Nat) : ProtocolSpec :=
  .challenge (W a) (.challenge (W b) .done)

private def vvCodec (a b : Nat) : Codec (vvProto a b) UInt8 where
  messageSize
    | ⟨.inl _, h⟩ | ⟨.inr ⟨(), .inl _⟩, h⟩ => nomatch h
    | ⟨.inr ⟨(), .inr ⟨(), node⟩⟩, _⟩ => nomatch node
  challengeSize
    | ⟨.inl _, _⟩ => a
    | ⟨.inr ⟨(), .inl _⟩, _⟩ => b
    | ⟨.inr ⟨(), .inr ⟨(), node⟩⟩, _⟩ => nomatch node
  encode
    | ⟨.inl _, h⟩ | ⟨.inr ⟨(), .inl _⟩, h⟩ => nomatch h
    | ⟨.inr ⟨(), .inr ⟨(), node⟩⟩, _⟩ => nomatch node
  parse
    | ⟨.inl _, h⟩ | ⟨.inr ⟨(), .inl _⟩, h⟩ => nomatch h
    | ⟨.inr ⟨(), .inr ⟨(), node⟩⟩, _⟩ => nomatch node
  parse_encode
    | ⟨.inl _, h⟩, _ | ⟨.inr ⟨(), .inl _⟩, h⟩, _ => nomatch h
    | ⟨.inr ⟨(), .inr ⟨(), node⟩⟩, _⟩, _ => nomatch node
  encode_of_parse_eq_some
    | ⟨.inl _, h⟩, _, _, _ | ⟨.inr ⟨(), .inl _⟩, h⟩, _, _, _ => nomatch h
    | ⟨.inr ⟨(), .inr ⟨(), node⟩⟩, _⟩, _, _, _ => nomatch node
  decode
    | ⟨.inl _, _⟩ | ⟨.inr ⟨(), .inl _⟩, _⟩ => id
    | ⟨.inr ⟨(), .inr ⟨(), node⟩⟩, _⟩ => nomatch node
  decode_surjective
    | ⟨.inl _, _⟩ | ⟨.inr ⟨(), .inl _⟩, _⟩ => Function.surjective_id
    | ⟨.inr ⟨(), .inr ⟨(), node⟩⟩, _⟩ => nomatch node

private instance (a b : Nat) (c : ChallengeNode plainRoles (vvProto a b)) :
    DecidableEq (Move plainRoles (c.val.position (vvProto a b))) :=
  match c with
  | ⟨.inl _, _⟩ => inferInstanceAs (DecidableEq (W a))
  | ⟨.inr ⟨(), .inl _⟩, _⟩ => inferInstanceAs (DecidableEq (W b))
  | ⟨.inr ⟨(), .inr ⟨(), n⟩⟩, _⟩ => nomatch n

private instance (a b : Nat) (c : ChallengeNode plainRoles (vvProto a b)) :
    FinEnum (Vector UInt8 ((vvCodec a b).challengeSize c)) :=
  match c with
  | ⟨.inl _, _⟩ => FinEnum.ofEquiv _ (Equiv.rootVectorEquivFin (α := UInt8) (n := a))
  | ⟨.inr ⟨(), .inl _⟩, _⟩ => FinEnum.ofEquiv _ (Equiv.rootVectorEquivFin (α := UInt8) (n := b))
  | ⟨.inr ⟨(), .inr ⟨(), n⟩⟩, _⟩ => nomatch n

private instance (a b : Nat) (c : ChallengeNode plainRoles (vvProto a b)) :
    SampleableType (challengeSpec plainRoles (vvProto a b) c) :=
  match c with
  | ⟨.inl _, _⟩ => inferInstanceAs (SampleableType (W a))
  | ⟨.inr ⟨(), .inl _⟩, _⟩ => inferInstanceAs (SampleableType (W b))
  | ⟨.inr ⟨(), .inr ⟨(), n⟩⟩, _⟩ => nomatch n

private noncomputable def vvBias (a b : Nat) : Codec.PathBias (vvProto a b) (vvCodec a b) where
  bound _ := 0
  allowances := [0, 0]
  covers := ⟨le_rfl, le_rfl, trivial⟩
  decode_isBiased
    | ⟨.inl _, _⟩ => zero_tv_id (vvCodec a b) _ Function.bijective_id
    | ⟨.inr ⟨(), .inl _⟩, _⟩ => zero_tv_id (vvCodec a b) _ Function.bijective_id
    | ⟨.inr ⟨(), .inr ⟨(), n⟩⟩, _⟩ => nomatch n

private theorem vv_not_aligned (a b : Nat) : ¬ (vvCodec a b).ChallengesAligned :=
  fun h => Bool.noConfusion h.2.1

private def vvSource (a b : Nat) : Interactive.Proof ambient (vvProto a b) Unit Unit where
  prover _ _ := pure fun _ => pure fun _ => pure ((), ())
  verifier.verify _ _ := pure ()

private def vvViewSim (a b : Nat) : HonestVerifierSimulator ambient Unit (vvProto a b) :=
  fun _ => do
    let c₁ ← $ᵗ (W a)
    let c₂ ← $ᵗ (W b)
    let tr : Transcript (vvProto a b) := ⟨c₁, c₂, ⟨⟩⟩
    pure (some ⟨tr.path, ⟨tr, rfl⟩, []⟩)

private theorem vv_hvzk (a b : Nat) :
    (vvSource a b).hvzkWith (.ofStateless ambientImpl) input (vvViewSim a b) (fun _ => 0) := by
  intro stmt w _
  apply le_of_eq
  rw [discreteTVDist.eq_zero_of_evalDistEq ?_, ENNReal.ofReal_zero]
  refine (EvalDistEq.map_congr some
    (emptyVerifier_viewLaw (vvSource a b) (fun _ _ => rfl) stmt w)).trans ?_
  simp only [vvSource, vvViewSim, HonestInteraction.interact, bind_pure_comp, map_bind,
    Functor.map_map]
  erw [simulateQ_pure, LawfulMonad.pure_bind]
  refine EvalDistEq.bind_right _ fun c₁ => ?_
  erw [simulateQ_pure, LawfulMonad.pure_bind]
  dsimp only
  erw [simulateQ_pure]
  simp only [map_eq_bind_pure_comp, Function.comp_def]
  erw [bind_assoc]
  simp only [LawfulMonad.pure_bind]
  rfl

private theorem vv_same_block_budget : Codec.HasHonestBudget (vvProto 1 2) (vvCodec 1 2) 2 := by
  refine ⟨by decide, by decide, trivial⟩

private theorem vv_straddle_budget : Codec.HasHonestBudget (vvProto 3 3) (vvCodec 3 3) 2 := by
  refine ⟨by decide, by decide, trivial⟩

private def vvExecSampler (a b : Nat) : ChallengeSampler (vvProto a b) (vvCodec a b) where
  sample
    | ⟨.inl _, _⟩, v => pure ⟨v, rfl⟩
    | ⟨.inr ⟨(), .inl _⟩, _⟩, v => pure ⟨v, rfl⟩
    | ⟨.inr ⟨(), .inr ⟨(), n⟩⟩, _⟩, _ => nomatch n

run_cmd do
  -- `V₁(1) → V₂(2)` shares 1 rate block (`R = 4`), emitting 1 permutation edge.
  let e1 := (execCompile (vvCodec 1 2) (vvExecSampler 1 2) ⟨#v[1], #v[2, 3], ⟨⟩⟩).length
  unless e1 == 1 do throwError s!"expected 1 edge for V(1)→V(2), got {e1}"
  -- `V₁(3) → V₂(3)` straddles 2 rate blocks (`R = 4`), emitting 2 permutation edges.
  let e2 := (execCompile (vvCodec 3 3) (vvExecSampler 3 3) ⟨#v[1, 2, 3], #v[4, 5, 6], ⟨⟩⟩).length
  unless e2 == 2 do throwError s!"expected 2 edges for V(3)→V(3), got {e2}"
  -- `V(0) → V(1)` emits 1 edge (`V(0)` emits 0).
  let e3 := (execCompile (vvCodec 0 1) (vvExecSampler 0 1) ⟨#v[], #v[7], ⟨⟩⟩).length
  unless e3 == 1 do throwError s!"expected 1 edge for V(0)→V(1), got {e3}"

private theorem zk_vv_same_block (Q : Nat) :
    NARG.zeroKnowledgeWith
      (Reduction.duplexSpongeFiatShamir (vvSource 1 2) (vvCodec 1 2) 1
        (liftM (uniformSalt (U := UInt8) 1)))
      (idealWorldWith (StmtIn := Unit) (U := UInt8) (StatefulOracle.ofStateless ambientImpl))
      input (fun q => publicPermutationQuery (ambient := ambient) (StmtIn := Unit)
        (U := UInt8) q = true) Q
      (zkSimulator (vvProto 1 2) (vvCodec 1 2) (idSampler _) (uniformSalt 1)
        (StatefulOracle.ofStateless ambientImpl) (vvViewSim 1 2))
      (ENNReal.ofReal (zeroKnowledgeError UInt8 1 Q (rateBlocks UInt8 1 + 2) 0
        (vvBias 1 2).total)) :=
  Reduction.duplexSpongeFiatShamir_zeroKnowledgeWith (vvProto 1 2) (vvCodec 1 2) (idSampler _)
    (vvSource 1 2) input ambientImpl (vvViewSim 1 2) 0 (by simpa using vv_hvzk 1 2)
    (vvBias 1 2) (ProgrammedHonestSponge.samplesUniformPreimages_uniform _) 2 vv_same_block_budget Q

private theorem zk_vv_straddle (Q : Nat) :
    NARG.zeroKnowledgeWith
      (Reduction.duplexSpongeFiatShamir (vvSource 3 3) (vvCodec 3 3) 1
        (liftM (uniformSalt (U := UInt8) 1)))
      (idealWorldWith (StmtIn := Unit) (U := UInt8) (StatefulOracle.ofStateless ambientImpl))
      input (fun q => publicPermutationQuery (ambient := ambient) (StmtIn := Unit)
        (U := UInt8) q = true) Q
      (zkSimulator (vvProto 3 3) (vvCodec 3 3) (idSampler _) (uniformSalt 1)
        (StatefulOracle.ofStateless ambientImpl) (vvViewSim 3 3))
      (ENNReal.ofReal (zeroKnowledgeError UInt8 1 Q (rateBlocks UInt8 1 + 2) 0
        (vvBias 3 3).total)) :=
  Reduction.duplexSpongeFiatShamir_zeroKnowledgeWith (vvProto 3 3) (vvCodec 3 3) (idSampler _)
    (vvSource 3 3) input ambientImpl (vvViewSim 3 3) 0 (by simpa using vv_hvzk 3 3)
    (vvBias 3 3) (ProgrammedHonestSponge.samplesUniformPreimages_uniform _) 2 vv_straddle_budget Q

end TwoChallenges

/-! ## Case 3: `V₁(1) → P(0) → V₂(2)` (empty prover message does NOT flush!) -/

section EmptyBetweenChallenges

private abbrev vpvProto : ProtocolSpec :=
  .challenge (W 1) (.message Unit fun _ => .challenge (W 2) .done)

private def vpvCodec : Codec vpvProto UInt8 where
  messageSize
    | ⟨.inr ⟨(), .inl _⟩, _⟩ => 0
    | ⟨.inl _, h⟩ | ⟨.inr ⟨(), .inr ⟨(), .inl _⟩⟩, h⟩ => nomatch h
    | ⟨.inr ⟨(), .inr ⟨(), .inr ⟨(), n⟩⟩⟩, _⟩ => nomatch n
  challengeSize
    | ⟨.inl _, _⟩ => 1
    | ⟨.inr ⟨(), .inr ⟨(), .inl _⟩⟩, _⟩ => 2
    | ⟨.inr ⟨(), .inl _⟩, h⟩ => nomatch h
    | ⟨.inr ⟨(), .inr ⟨(), .inr ⟨(), n⟩⟩⟩, _⟩ => nomatch n
  encode
    | ⟨.inr ⟨(), .inl _⟩, _⟩ => fun _ => #v[]
    | ⟨.inl _, h⟩ | ⟨.inr ⟨(), .inr ⟨(), .inl _⟩⟩, h⟩ => nomatch h
    | ⟨.inr ⟨(), .inr ⟨(), .inr ⟨(), n⟩⟩⟩, _⟩ => nomatch n
  parse
    | ⟨.inr ⟨(), .inl _⟩, _⟩ => fun _ => some ()
    | ⟨.inl _, h⟩ | ⟨.inr ⟨(), .inr ⟨(), .inl _⟩⟩, h⟩ => nomatch h
    | ⟨.inr ⟨(), .inr ⟨(), .inr ⟨(), n⟩⟩⟩, _⟩ => nomatch n
  parse_encode
    | ⟨.inr ⟨(), .inl _⟩, _⟩, () => rfl
    | ⟨.inl _, h⟩, _ | ⟨.inr ⟨(), .inr ⟨(), .inl _⟩⟩, h⟩, _ => nomatch h
    | ⟨.inr ⟨(), .inr ⟨(), .inr ⟨(), n⟩⟩⟩, _⟩, _ => nomatch n
  encode_of_parse_eq_some
    | ⟨.inr ⟨(), .inl _⟩, _⟩, v, (), _ => by
        apply Vector.ext
        intro i hi
        exact absurd hi (Nat.not_lt_zero i)
    | ⟨.inl _, h⟩, _, _, _ | ⟨.inr ⟨(), .inr ⟨(), .inl _⟩⟩, h⟩, _, _, _ => nomatch h
    | ⟨.inr ⟨(), .inr ⟨(), .inr ⟨(), n⟩⟩⟩, _⟩, _, _, _ => nomatch n
  decode
    | ⟨.inl _, _⟩ | ⟨.inr ⟨(), .inr ⟨(), .inl _⟩⟩, _⟩ => id
    | ⟨.inr ⟨(), .inl _⟩, h⟩ => nomatch h
    | ⟨.inr ⟨(), .inr ⟨(), .inr ⟨(), n⟩⟩⟩, _⟩ => nomatch n
  decode_surjective
    | ⟨.inl _, _⟩ | ⟨.inr ⟨(), .inr ⟨(), .inl _⟩⟩, _⟩ => Function.surjective_id
    | ⟨.inr ⟨(), .inl _⟩, h⟩ => nomatch h
    | ⟨.inr ⟨(), .inr ⟨(), .inr ⟨(), n⟩⟩⟩, _⟩ => nomatch n

private instance (c : ChallengeNode plainRoles vpvProto) :
    DecidableEq (Move plainRoles (c.val.position vpvProto)) :=
  match c with
  | ⟨.inl _, _⟩ => inferInstanceAs (DecidableEq (W 1))
  | ⟨.inr ⟨(), .inr ⟨(), .inl _⟩⟩, _⟩ => inferInstanceAs (DecidableEq (W 2))

private instance (c : ChallengeNode plainRoles vpvProto) :
    FinEnum (Vector UInt8 (vpvCodec.challengeSize c)) :=
  match c with
  | ⟨.inl _, _⟩ => FinEnum.ofEquiv _ (Equiv.rootVectorEquivFin (α := UInt8) (n := 1))
  | ⟨.inr ⟨(), .inr ⟨(), .inl _⟩⟩, _⟩ =>
      FinEnum.ofEquiv _ (Equiv.rootVectorEquivFin (α := UInt8) (n := 2))

private instance (c : ChallengeNode plainRoles vpvProto) :
    SampleableType (challengeSpec plainRoles vpvProto c) :=
  match c with
  | ⟨.inl _, _⟩ => inferInstanceAs (SampleableType (W 1))
  | ⟨.inr ⟨(), .inr ⟨(), .inl _⟩⟩, _⟩ => inferInstanceAs (SampleableType (W 2))

private noncomputable def vpvBias : Codec.PathBias vpvProto vpvCodec where
  bound _ := 0
  allowances := [0, 0]
  covers := ⟨le_rfl, fun _ => ⟨le_rfl, trivial⟩⟩
  decode_isBiased
    | ⟨.inl _, _⟩ => zero_tv_id vpvCodec _ Function.bijective_id
    | ⟨.inr ⟨(), .inr ⟨(), .inl _⟩⟩, _⟩ => zero_tv_id vpvCodec _ Function.bijective_id

private def vpvSource : Interactive.Proof ambient vpvProto Unit Unit where
  prover _ _ := pure fun _ => pure ⟨(), pure fun _ => pure ((), ())⟩
  verifier.verify _ _ := pure ()

private def vpvViewSim : HonestVerifierSimulator ambient Unit vpvProto :=
  fun _ => do
    let c₁ ← $ᵗ (W 1)
    let c₂ ← $ᵗ (W 2)
    let tr : Transcript vpvProto := ⟨c₁, (), c₂, ⟨⟩⟩
    pure (some ⟨tr.path, ⟨tr, rfl⟩, []⟩)

private theorem vpv_hvzk :
    vpvSource.hvzkWith (.ofStateless ambientImpl) input vpvViewSim (fun _ => 0) := by
  intro stmt w _
  apply le_of_eq
  rw [discreteTVDist.eq_zero_of_evalDistEq ?_, ENNReal.ofReal_zero]
  refine (EvalDistEq.map_congr some
    (emptyVerifier_viewLaw vpvSource (fun _ _ => rfl) stmt w)).trans ?_
  simp only [vpvSource, vpvViewSim, HonestInteraction.interact, bind_pure_comp, map_bind,
    Functor.map_map]
  rfl

private theorem vpv_budget : Codec.HasHonestBudget vpvProto vpvCodec 2 :=
  ⟨by change rateBlocks UInt8 1 ≤ 2; decide,
   by simp only [vpvCodec, Codec.child, rateBlocks]; decide,
   fun _ => ⟨by simp only [vpvCodec, Codec.child, rateBlocks]; decide, trivial⟩⟩

private def vpvExecSampler : ChallengeSampler vpvProto vpvCodec where
  sample
    | ⟨.inl _, _⟩, v => pure ⟨v, rfl⟩
    | ⟨.inr ⟨(), .inr ⟨(), .inl _⟩⟩, _⟩, v => pure ⟨v, rfl⟩

run_cmd do
  -- `V₁(1) → P(0) → V₂(2)` does NOT flush at `P(0)`, so it emits only 1 edge (`R = 4`).
  let e := (execCompile vpvCodec vpvExecSampler ⟨#v[1], (), #v[2, 3], ⟨⟩⟩).length
  unless e == 1 do throwError s!"expected 1 edge for V(1)→P(0)→V(2), got {e}"

private theorem zk_vpv (Q : Nat) :
    NARG.zeroKnowledgeWith
      (Reduction.duplexSpongeFiatShamir vpvSource vpvCodec 1
        (liftM (uniformSalt (U := UInt8) 1)))
      (idealWorldWith (StmtIn := Unit) (U := UInt8) (StatefulOracle.ofStateless ambientImpl))
      input (fun q => publicPermutationQuery (ambient := ambient) (StmtIn := Unit)
        (U := UInt8) q = true) Q
      (zkSimulator vpvProto vpvCodec (idSampler _) (uniformSalt 1)
        (StatefulOracle.ofStateless ambientImpl) vpvViewSim)
      (ENNReal.ofReal (zeroKnowledgeError UInt8 1 Q (rateBlocks UInt8 1 + 2) 0 vpvBias.total)) :=
  Reduction.duplexSpongeFiatShamir_zeroKnowledgeWith vpvProto vpvCodec (idSampler _)
    vpvSource input ambientImpl vpvViewSim 0 (by simpa using vpv_hvzk)
    vpvBias (ProgrammedHonestSponge.samplesUniformPreimages_uniform _) 2 vpv_budget Q

end EmptyBetweenChallenges

/-! ## Case 4: `P(1) → V(0) → P(1)` (standalone zero-length challenge) -/

section ZeroChallenge

private abbrev pzpProto : ProtocolSpec :=
  .message (W 1) fun _ => .challenge (W 0) (.message (W 1) fun _ => .done)

private def pzpCodec : Codec pzpProto UInt8 where
  messageSize _ := 1
  challengeSize _ := 0
  encode
    | ⟨.inl _, _⟩ | ⟨.inr ⟨_, .inr ⟨(), .inl _⟩⟩, _⟩ => id
    | ⟨.inr ⟨_, .inl _⟩, h⟩ => nomatch h
    | ⟨.inr ⟨_, .inr ⟨(), .inr ⟨_, n⟩⟩⟩, _⟩ => nomatch n
  parse
    | ⟨.inl _, _⟩ | ⟨.inr ⟨_, .inr ⟨(), .inl _⟩⟩, _⟩ => some
    | ⟨.inr ⟨_, .inl _⟩, h⟩ => nomatch h
    | ⟨.inr ⟨_, .inr ⟨(), .inr ⟨_, n⟩⟩⟩, _⟩ => nomatch n
  parse_encode
    | ⟨.inl _, _⟩, _ | ⟨.inr ⟨_, .inr ⟨(), .inl _⟩⟩, _⟩, _ => rfl
    | ⟨.inr ⟨_, .inl _⟩, h⟩, _ => nomatch h
    | ⟨.inr ⟨_, .inr ⟨(), .inr ⟨_, n⟩⟩⟩, _⟩, _ => nomatch n
  encode_of_parse_eq_some
    | ⟨.inl _, _⟩, _, _, h | ⟨.inr ⟨_, .inr ⟨(), .inl _⟩⟩, _⟩, _, _, h => by cases h; rfl
    | ⟨.inr ⟨_, .inl _⟩, h⟩, _, _, _ => nomatch h
    | ⟨.inr ⟨_, .inr ⟨(), .inr ⟨_, n⟩⟩⟩, _⟩, _, _, _ => nomatch n
  decode
    | ⟨.inr ⟨_, .inl _⟩, _⟩ => id
    | ⟨.inl _, h⟩ | ⟨.inr ⟨_, .inr ⟨(), .inl _⟩⟩, h⟩ => nomatch h
    | ⟨.inr ⟨_, .inr ⟨(), .inr ⟨_, n⟩⟩⟩, _⟩ => nomatch n
  decode_surjective
    | ⟨.inr ⟨_, .inl _⟩, _⟩ => Function.surjective_id
    | ⟨.inl _, h⟩ | ⟨.inr ⟨_, .inr ⟨(), .inl _⟩⟩, h⟩ => nomatch h
    | ⟨.inr ⟨_, .inr ⟨(), .inr ⟨_, n⟩⟩⟩, _⟩ => nomatch n

private instance (c : ChallengeNode plainRoles pzpProto) :
    DecidableEq (Move plainRoles (c.val.position pzpProto)) :=
  match c with
  | ⟨.inr ⟨_, .inl _⟩, _⟩ => inferInstanceAs (DecidableEq (W 0))

private instance (c : ChallengeNode plainRoles pzpProto) :
    FinEnum (Vector UInt8 (pzpCodec.challengeSize c)) :=
  FinEnum.ofEquiv _ (Equiv.rootVectorEquivFin (α := UInt8) (n := 0))

private instance (c : ChallengeNode plainRoles pzpProto) :
    SampleableType (challengeSpec plainRoles pzpProto c) :=
  match c with
  | ⟨.inr ⟨_, .inl _⟩, _⟩ => inferInstanceAs (SampleableType (W 0))

private noncomputable def pzpBias : Codec.PathBias pzpProto pzpCodec where
  bound _ := 0
  allowances := [0]
  covers := fun _ => ⟨le_rfl, fun _ => trivial⟩
  decode_isBiased
    | ⟨.inr ⟨_, .inl _⟩, _⟩ => zero_tv_id pzpCodec _ Function.bijective_id

private def pzpSource : Interactive.Proof ambient pzpProto Unit Unit where
  prover _ _ := pure ⟨#v[1], pure fun _ => pure ⟨#v[2], pure ((), ())⟩⟩
  verifier.verify _ _ := pure ()

private def pzpViewSim : HonestVerifierSimulator ambient Unit pzpProto :=
  fun _ => do
    let c ← $ᵗ (W 0)
    let tr : Transcript pzpProto := ⟨#v[1], c, #v[2], ⟨⟩⟩
    pure (some ⟨tr.path, ⟨tr, rfl⟩, []⟩)

private theorem pzp_hvzk :
    pzpSource.hvzkWith (.ofStateless ambientImpl) input pzpViewSim (fun _ => 0) := by
  intro stmt w _
  apply le_of_eq
  rw [discreteTVDist.eq_zero_of_evalDistEq ?_, ENNReal.ofReal_zero]
  refine (EvalDistEq.map_congr some
    (emptyVerifier_viewLaw pzpSource (fun _ _ => rfl) stmt w)).trans ?_
  simp only [pzpSource, pzpViewSim, HonestInteraction.interact, bind_pure_comp, map_bind,
    Functor.map_map]
  rfl

private theorem pzp_budget : Codec.HasHonestBudget pzpProto pzpCodec 2 :=
  ⟨by simp only [pzpCodec, rateBlocks]; decide,
   fun _ => ⟨by simp only [pzpCodec, Codec.child, rateBlocks]; decide,
     by simp only [pzpCodec, Codec.child, rateBlocks]; decide, fun _ => trivial⟩⟩

private def pzpExecSampler : ChallengeSampler pzpProto pzpCodec where
  sample
    | ⟨.inr ⟨_, .inl _⟩, _⟩, v => pure ⟨v, rfl⟩

run_cmd do
  -- `P(1) → V(0) → P(1)` emits 0 permutation edges (`R = 4`).
  let e := (execCompile pzpCodec pzpExecSampler ⟨#v[1], #v[], #v[2], ⟨⟩⟩).length
  unless e == 0 do throwError s!"expected 0 edges for P(1)→V(0)→P(1), got {e}"

private theorem zk_pzp :
    NARG.zeroKnowledge
      (Reduction.duplexSpongeFiatShamir pzpSource pzpCodec 1
        (liftM (uniformSalt (U := UInt8) 1)))
      (idealWorldWith (StmtIn := Unit) (U := UInt8) (StatefulOracle.ofStateless ambientImpl))
      input (fun q => publicPermutationQuery (ambient := ambient) (StmtIn := Unit)
        (U := UInt8) q = true)
      (fun Q => ENNReal.ofReal (zeroKnowledgeError UInt8 1 Q (rateBlocks UInt8 1 + 2) 0
        pzpBias.total)) :=
  Reduction.duplexSpongeFiatShamir_zeroKnowledge pzpProto pzpCodec (idSampler _)
    pzpSource input ambientImpl pzpViewSim 0 (by simpa using pzp_hvzk)
    pzpBias (ProgrammedHonestSponge.samplesUniformPreimages_uniform _) 2 pzp_budget

end ZeroChallenge

/-! ## Case 5: Initial `V(1) → P(1)` (initial challenge & trailing prover message) -/

section InitialChallenge

private abbrev vpProto : ProtocolSpec :=
  .challenge (W 1) (.message (W 1) fun _ => .done)

private def vpCodec : Codec vpProto UInt8 where
  messageSize
    | ⟨.inr ⟨(), .inl _⟩, _⟩ => 1
    | ⟨.inl _, h⟩ => nomatch h
    | ⟨.inr ⟨(), .inr ⟨_, n⟩⟩, _⟩ => nomatch n
  challengeSize
    | ⟨.inl _, _⟩ => 1
    | ⟨.inr ⟨(), .inl _⟩, h⟩ => nomatch h
    | ⟨.inr ⟨(), .inr ⟨_, n⟩⟩, _⟩ => nomatch n
  encode
    | ⟨.inr ⟨(), .inl _⟩, _⟩ => id
    | ⟨.inl _, h⟩ => nomatch h
    | ⟨.inr ⟨(), .inr ⟨_, n⟩⟩, _⟩ => nomatch n
  parse
    | ⟨.inr ⟨(), .inl _⟩, _⟩ => some
    | ⟨.inl _, h⟩ => nomatch h
    | ⟨.inr ⟨(), .inr ⟨_, n⟩⟩, _⟩ => nomatch n
  parse_encode
    | ⟨.inr ⟨(), .inl _⟩, _⟩, _ => rfl
    | ⟨.inl _, h⟩, _ => nomatch h
    | ⟨.inr ⟨(), .inr ⟨_, n⟩⟩, _⟩, _ => nomatch n
  encode_of_parse_eq_some
    | ⟨.inr ⟨(), .inl _⟩, _⟩, _, _, h => by cases h; rfl
    | ⟨.inl _, h⟩, _, _, _ => nomatch h
    | ⟨.inr ⟨(), .inr ⟨_, n⟩⟩, _⟩, _, _, _ => nomatch n
  decode
    | ⟨.inl _, _⟩ => id
    | ⟨.inr ⟨(), .inl _⟩, h⟩ => nomatch h
    | ⟨.inr ⟨(), .inr ⟨_, n⟩⟩, _⟩ => nomatch n
  decode_surjective
    | ⟨.inl _, _⟩ => Function.surjective_id
    | ⟨.inr ⟨(), .inl _⟩, h⟩ => nomatch h
    | ⟨.inr ⟨(), .inr ⟨_, n⟩⟩, _⟩ => nomatch n

private instance (c : ChallengeNode plainRoles vpProto) :
    DecidableEq (Move plainRoles (c.val.position vpProto)) :=
  match c with
  | ⟨.inl _, _⟩ => inferInstanceAs (DecidableEq (W 1))

private instance (c : ChallengeNode plainRoles vpProto) :
    FinEnum (Vector UInt8 (vpCodec.challengeSize c)) :=
  match c with
  | ⟨.inl _, _⟩ => FinEnum.ofEquiv _ (Equiv.rootVectorEquivFin (α := UInt8) (n := 1))

private instance (c : ChallengeNode plainRoles vpProto) :
    SampleableType (challengeSpec plainRoles vpProto c) :=
  match c with
  | ⟨.inl _, _⟩ => inferInstanceAs (SampleableType (W 1))

private noncomputable def vpBias : Codec.PathBias vpProto vpCodec where
  bound _ := 0
  allowances := [0]
  covers := ⟨le_rfl, fun _ => trivial⟩
  decode_isBiased
    | ⟨.inl _, _⟩ => zero_tv_id vpCodec _ Function.bijective_id

private def vpSource : Interactive.Proof ambient vpProto Unit Unit where
  prover _ _ := pure fun c => pure ⟨c, pure ((), ())⟩
  verifier.verify _ _ := pure ()

private def vpViewSim : HonestVerifierSimulator ambient Unit vpProto :=
  fun _ => do
    let c ← $ᵗ (W 1)
    let tr : Transcript vpProto := ⟨c, c, ⟨⟩⟩
    pure (some ⟨tr.path, ⟨tr, rfl⟩, []⟩)

private theorem vp_hvzk :
    vpSource.hvzkWith (.ofStateless ambientImpl) input vpViewSim (fun _ => 0) := by
  intro stmt w _
  apply le_of_eq
  rw [discreteTVDist.eq_zero_of_evalDistEq ?_, ENNReal.ofReal_zero]
  refine (EvalDistEq.map_congr some
    (emptyVerifier_viewLaw vpSource (fun _ _ => rfl) stmt w)).trans ?_
  simp only [vpSource, vpViewSim, HonestInteraction.interact, bind_pure_comp, map_bind,
    Functor.map_map]
  rfl

private theorem vp_budget : Codec.HasHonestBudget vpProto vpCodec 2 :=
  ⟨by simp only [vpCodec, rateBlocks]; decide,
   by simp only [vpCodec, Codec.child, rateBlocks]; decide, fun _ => trivial⟩

private def vpExecSampler : ChallengeSampler vpProto vpCodec where
  sample
    | ⟨.inl _, _⟩, v => pure ⟨v, rfl⟩

run_cmd do
  -- `V(1) → P(1)` flushes the open 1-unit buffer before absorbing `P(1)`, emitting 1 edge.
  let e := (execCompile vpCodec vpExecSampler ⟨#v[5], #v[6], ⟨⟩⟩).length
  unless e == 1 do throwError s!"expected 1 edge for V(1)→P(1), got {e}"

private theorem zk_vp :
    NARG.zeroKnowledge
      (Reduction.duplexSpongeFiatShamir vpSource vpCodec 1
        (liftM (uniformSalt (U := UInt8) 1)))
      (idealWorldWith (StmtIn := Unit) (U := UInt8) (StatefulOracle.ofStateless ambientImpl))
      input (fun q => publicPermutationQuery (ambient := ambient) (StmtIn := Unit)
        (U := UInt8) q = true)
      (fun Q => ENNReal.ofReal (zeroKnowledgeError UInt8 1 Q (rateBlocks UInt8 1 + 2) 0
        vpBias.total)) :=
  Reduction.duplexSpongeFiatShamir_zeroKnowledge vpProto vpCodec (idSampler _)
    vpSource input ambientImpl vpViewSim 0 (by simpa using vp_hvzk)
    vpBias (ProgrammedHonestSponge.samplesUniformPreimages_uniform _) 2 vp_budget

end InitialChallenge

/-! ## Case 6: Branching tree (`false`: `V₁(1) → V₂(1)`, `true`: `P(1) → V(1) → P(1)`) -/

section BranchingTree

private abbrev branchProto : ProtocolSpec :=
  .message Bool fun b =>
    if b then .message (W 1) fun _ => .challenge (W 1) (.message (W 1) fun _ => .done)
    else .challenge (W 1) (.challenge (W 1) .done)

private def branchCodec : Codec branchProto UInt8 where
  messageSize
    | ⟨.inl (), _⟩ => 1
    | ⟨.inr ⟨true, .inl _⟩, _⟩ => 1
    | ⟨.inr ⟨true, .inr ⟨_, .inr ⟨(), .inl _⟩⟩⟩, _⟩ => 1
    | ⟨.inr ⟨true, .inr ⟨_, .inl _⟩⟩, h⟩
    | ⟨.inr ⟨false, .inl _⟩, h⟩
    | ⟨.inr ⟨false, .inr ⟨(), .inl _⟩⟩, h⟩ => nomatch h
    | ⟨.inr ⟨true, .inr ⟨_, .inr ⟨(), .inr ⟨_, n⟩⟩⟩⟩, _⟩
    | ⟨.inr ⟨false, .inr ⟨(), .inr ⟨(), n⟩⟩⟩, _⟩ => nomatch n
  challengeSize
    | ⟨.inr ⟨true, .inr ⟨_, .inl _⟩⟩, _⟩ => 1
    | ⟨.inr ⟨false, .inl _⟩, _⟩ => 1
    | ⟨.inr ⟨false, .inr ⟨(), .inl _⟩⟩, _⟩ => 1
    | ⟨.inl _, h⟩
    | ⟨.inr ⟨true, .inl _⟩, h⟩
    | ⟨.inr ⟨true, .inr ⟨_, .inr ⟨(), .inl _⟩⟩⟩, h⟩ => nomatch h
    | ⟨.inr ⟨true, .inr ⟨_, .inr ⟨(), .inr ⟨_, n⟩⟩⟩⟩, _⟩
    | ⟨.inr ⟨false, .inr ⟨(), .inr ⟨(), n⟩⟩⟩, _⟩ => nomatch n
  encode
    | ⟨.inl (), _⟩ => fun (b : Bool) => #v[if b then 1 else 0]
    | ⟨.inr ⟨true, .inl _⟩, _⟩
    | ⟨.inr ⟨true, .inr ⟨_, .inr ⟨(), .inl _⟩⟩⟩, _⟩ => id
    | ⟨.inr ⟨true, .inr ⟨_, .inl _⟩⟩, h⟩
    | ⟨.inr ⟨false, .inl _⟩, h⟩
    | ⟨.inr ⟨false, .inr ⟨(), .inl _⟩⟩, h⟩ => nomatch h
    | ⟨.inr ⟨true, .inr ⟨_, .inr ⟨(), .inr ⟨_, n⟩⟩⟩⟩, _⟩
    | ⟨.inr ⟨false, .inr ⟨(), .inr ⟨(), n⟩⟩⟩, _⟩ => nomatch n
  parse
    | ⟨.inl (), _⟩ => fun v =>
        if v[0] == 1 then some true else if v[0] == 0 then some false else none
    | ⟨.inr ⟨true, .inl _⟩, _⟩
    | ⟨.inr ⟨true, .inr ⟨_, .inr ⟨(), .inl _⟩⟩⟩, _⟩ => some
    | ⟨.inr ⟨true, .inr ⟨_, .inl _⟩⟩, h⟩
    | ⟨.inr ⟨false, .inl _⟩, h⟩
    | ⟨.inr ⟨false, .inr ⟨(), .inl _⟩⟩, h⟩ => nomatch h
    | ⟨.inr ⟨true, .inr ⟨_, .inr ⟨(), .inr ⟨_, n⟩⟩⟩⟩, _⟩
    | ⟨.inr ⟨false, .inr ⟨(), .inr ⟨(), n⟩⟩⟩, _⟩ => nomatch n
  parse_encode
    | ⟨.inl (), _⟩, b => by
        change Bool at b
        cases b <;> simp
    | ⟨.inr ⟨true, .inl _⟩, _⟩, _
    | ⟨.inr ⟨true, .inr ⟨_, .inr ⟨(), .inl _⟩⟩⟩, _⟩, _ => rfl
    | ⟨.inr ⟨true, .inr ⟨_, .inl _⟩⟩, h⟩, _
    | ⟨.inr ⟨false, .inl _⟩, h⟩, _
    | ⟨.inr ⟨false, .inr ⟨(), .inl _⟩⟩, h⟩, _ => nomatch h
    | ⟨.inr ⟨true, .inr ⟨_, .inr ⟨(), .inr ⟨_, n⟩⟩⟩⟩, _⟩, _
    | ⟨.inr ⟨false, .inr ⟨(), .inr ⟨(), n⟩⟩⟩, _⟩, _ => nomatch n
  encode_of_parse_eq_some
    | ⟨.inl (), _⟩, v, b, h => by
        by_cases h1 : v[0] = 1
        · simp only [h1, beq_self_eq_true, ↓reduceIte] at h
          cases h
          apply Vector.ext
          intro i hi
          have hi0 : i = 0 := Nat.lt_one_iff.mp hi
          subst hi0
          exact h1.symm
        · by_cases h0 : v[0] = 0
          · simp only [h0, beq_self_eq_true, ↓reduceIte] at h
            cases h
            apply Vector.ext
            intro i hi
            have hi0 : i = 0 := Nat.lt_one_iff.mp hi
            subst hi0
            exact h0.symm
          · simp only [beq_false_of_ne h1, beq_false_of_ne h0, Bool.false_eq_true,
              ↓reduceIte, reduceCtorEq] at h
    | ⟨.inr ⟨true, .inl _⟩, _⟩, _, _, h
    | ⟨.inr ⟨true, .inr ⟨_, .inr ⟨(), .inl _⟩⟩⟩, _⟩, _, _, h => by cases h; rfl
    | ⟨.inr ⟨true, .inr ⟨_, .inl _⟩⟩, h⟩, _, _, _
    | ⟨.inr ⟨false, .inl _⟩, h⟩, _, _, _
    | ⟨.inr ⟨false, .inr ⟨(), .inl _⟩⟩, h⟩, _, _, _ => nomatch h
    | ⟨.inr ⟨true, .inr ⟨_, .inr ⟨(), .inr ⟨_, n⟩⟩⟩⟩, _⟩, _, _, _
    | ⟨.inr ⟨false, .inr ⟨(), .inr ⟨(), n⟩⟩⟩, _⟩, _, _, _ => nomatch n
  decode
    | ⟨.inr ⟨true, .inr ⟨_, .inl _⟩⟩, _⟩
    | ⟨.inr ⟨false, .inl _⟩, _⟩
    | ⟨.inr ⟨false, .inr ⟨(), .inl _⟩⟩, _⟩ => id
    | ⟨.inl (), h⟩
    | ⟨.inr ⟨true, .inl _⟩, h⟩
    | ⟨.inr ⟨true, .inr ⟨_, .inr ⟨(), .inl _⟩⟩⟩, h⟩ => nomatch h
    | ⟨.inr ⟨true, .inr ⟨_, .inr ⟨(), .inr ⟨_, n⟩⟩⟩⟩, _⟩
    | ⟨.inr ⟨false, .inr ⟨(), .inr ⟨(), n⟩⟩⟩, _⟩ => nomatch n
  decode_surjective
    | ⟨.inr ⟨true, .inr ⟨_, .inl _⟩⟩, _⟩
    | ⟨.inr ⟨false, .inl _⟩, _⟩
    | ⟨.inr ⟨false, .inr ⟨(), .inl _⟩⟩, _⟩ => Function.surjective_id
    | ⟨.inl (), h⟩
    | ⟨.inr ⟨true, .inl _⟩, h⟩
    | ⟨.inr ⟨true, .inr ⟨_, .inr ⟨(), .inl _⟩⟩⟩, h⟩ => nomatch h
    | ⟨.inr ⟨true, .inr ⟨_, .inr ⟨(), .inr ⟨_, n⟩⟩⟩⟩, _⟩
    | ⟨.inr ⟨false, .inr ⟨(), .inr ⟨(), n⟩⟩⟩, _⟩ => nomatch n

private instance (c : ChallengeNode plainRoles branchProto) :
    DecidableEq (Move plainRoles (c.val.position branchProto)) :=
  match c with
  | ⟨.inr ⟨true, .inr ⟨_, .inl _⟩⟩, _⟩
  | ⟨.inr ⟨false, .inl _⟩, _⟩
  | ⟨.inr ⟨false, .inr ⟨(), .inl _⟩⟩, _⟩ => inferInstanceAs (DecidableEq (W 1))

private instance (c : ChallengeNode plainRoles branchProto) :
    FinEnum (Vector UInt8 (branchCodec.challengeSize c)) :=
  match c with
  | ⟨.inr ⟨true, .inr ⟨_, .inl _⟩⟩, _⟩
  | ⟨.inr ⟨false, .inl _⟩, _⟩
  | ⟨.inr ⟨false, .inr ⟨(), .inl _⟩⟩, _⟩ =>
      FinEnum.ofEquiv _ (Equiv.rootVectorEquivFin (α := UInt8) (n := 1))

private instance (c : ChallengeNode plainRoles branchProto) :
    SampleableType (challengeSpec plainRoles branchProto c) :=
  match c with
  | ⟨.inr ⟨true, .inr ⟨_, .inl _⟩⟩, _⟩
  | ⟨.inr ⟨false, .inl _⟩, _⟩
  | ⟨.inr ⟨false, .inr ⟨(), .inl _⟩⟩, _⟩ => inferInstanceAs (SampleableType (W 1))

private noncomputable def branchBias : Codec.PathBias branchProto branchCodec where
  bound _ := 0
  allowances := [0, 0]
  covers := fun
    | true => fun _ => ⟨le_rfl, fun _ => trivial⟩
    | false => ⟨le_rfl, le_rfl, trivial⟩
  decode_isBiased
    | ⟨.inr ⟨true, .inr ⟨_, .inl _⟩⟩, _⟩ => zero_tv_id branchCodec _ Function.bijective_id
    | ⟨.inr ⟨false, .inl _⟩, _⟩ => zero_tv_id branchCodec _ Function.bijective_id
    | ⟨.inr ⟨false, .inr ⟨(), .inl _⟩⟩, _⟩ => zero_tv_id branchCodec _ Function.bijective_id

private def branchSource : Interactive.Proof ambient branchProto Unit Unit where
  prover _ _ := pure ⟨false, pure fun _ => pure fun _ => pure ((), ())⟩
  verifier.verify _ _ := pure ()

private def branchViewSim : HonestVerifierSimulator ambient Unit branchProto :=
  fun _ => do
    let c₁ ← $ᵗ (W 1)
    let c₂ ← $ᵗ (W 1)
    let tr : Transcript branchProto := ⟨false, c₁, c₂, ⟨⟩⟩
    pure (some ⟨tr.path, ⟨tr, rfl⟩, []⟩)

private theorem branch_hvzk :
    branchSource.hvzkWith (.ofStateless ambientImpl) input branchViewSim (fun _ => 0) := by
  intro stmt w _
  apply le_of_eq
  rw [discreteTVDist.eq_zero_of_evalDistEq ?_, ENNReal.ofReal_zero]
  refine (EvalDistEq.map_congr some
    (emptyVerifier_viewLaw branchSource (fun _ _ => rfl) stmt w)).trans ?_
  simp only [branchSource, branchViewSim, HonestInteraction.interact, bind_pure_comp, map_bind,
    Functor.map_map]
  rfl

private theorem branch_budget : Codec.HasHonestBudget branchProto branchCodec 4 := by
  refine ⟨by simp only [branchCodec, rateBlocks]; decide, fun
    | true => ⟨by simp only [branchCodec, Codec.child, rateBlocks]; decide,
        fun _ => ⟨by simp only [branchCodec, Codec.child, rateBlocks]; decide,
          by simp only [branchCodec, Codec.child, rateBlocks]; decide, fun _ => trivial⟩⟩
    | false => ⟨by simp only [branchCodec, Codec.child, rateBlocks]; decide,
        by simp only [branchCodec, Codec.child, rateBlocks]; decide, trivial⟩⟩

private def branchExecSampler : ChallengeSampler branchProto branchCodec where
  sample
    | ⟨.inr ⟨true, .inr ⟨_, .inl _⟩⟩, _⟩, v => pure ⟨v, rfl⟩
    | ⟨.inr ⟨false, .inl _⟩, _⟩, v => pure ⟨v, rfl⟩
    | ⟨.inr ⟨false, .inr ⟨(), .inl _⟩⟩, _⟩, v => pure ⟨v, rfl⟩

run_cmd do
  -- Branch `false` (`P(1) → V₁(1) → V₂(1)`) emits 1 edge (`R = 4`).
  let e1 := (execCompile branchCodec branchExecSampler ⟨false, #v[1], #v[2], ⟨⟩⟩).length
  unless e1 == 1 do throwError s!"expected 1 edge for branch false, got {e1}"
  -- Branch `true` (`P(1) → P(1) → V(1) → P(1)`) emits 1 edge (`R = 4`).
  let e2 := (execCompile branchCodec branchExecSampler ⟨true, #v[1], #v[2], #v[3], ⟨⟩⟩).length
  unless e2 == 1 do throwError s!"expected 1 edge for branch true, got {e2}"

private theorem zk_branch :
    NARG.zeroKnowledge
      (Reduction.duplexSpongeFiatShamir branchSource branchCodec 1
        (liftM (uniformSalt (U := UInt8) 1)))
      (idealWorldWith (StmtIn := Unit) (U := UInt8) (StatefulOracle.ofStateless ambientImpl))
      input (fun q => publicPermutationQuery (ambient := ambient) (StmtIn := Unit)
        (U := UInt8) q = true)
      (fun Q => ENNReal.ofReal (zeroKnowledgeError UInt8 1 Q (rateBlocks UInt8 1 + 4) 0
        branchBias.total)) :=
  Reduction.duplexSpongeFiatShamir_zeroKnowledge branchProto branchCodec (idSampler _)
    branchSource input ambientImpl branchViewSim 0 (by simpa using branch_hvzk)
    branchBias (ProgrammedHonestSponge.samplesUniformPreimages_uniform _) 4 branch_budget

end BranchingTree

end Interactive.Tests.DuplexSpongeZKSchedule
