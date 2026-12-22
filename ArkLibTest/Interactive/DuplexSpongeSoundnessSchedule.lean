/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen, Yuxi Zheng, Michele Orrù, Quang Dao
-/

import ArkLib.Interactive.FiatShamir.DuplexSponge.Soundness
import ArkLib.Interactive.FiatShamir.DuplexSponge.KnowledgeSoundness

/-!
# Soundness and knowledge soundness on arbitrary schedules

Exercises `Verifier.duplexSpongeFiatShamir_soundness`,
`Verifier.duplexSpongeFiatShamir_knowledgeSoundnessWith_of_sr`, and the
`_of_maxPosRunLen_le_one` specializations with zero `ChallengesAligned` and zero `hpos`:

1. `V₁(1) → V₂(2)` sharing one rate block (`R = 4`, `k = 2`, budget `2 * Q`), including a
   non-trivial challenge-checking verifier (`soundness_vv_zero_accept`).
2. `V₁(3) → V₂(3)` straddling two rate blocks (`R = 4`, `k = 2`, budget `2 * Q`).
3. `V₁(1) → P(0) → V₂(2)` with inhabited `P(0) = Unit` (`R = 4`, `k = 2`).
4. Branching tree with dead `P(0) = Empty` (`parse = none`) alongside `P(1) → V(1) → P(1)`.
5. Zero-length challenges: standalone `V(0)`, `V(0) → V(0)`, and `V(0) → V(1)` in KS without
   `hpos`, plus `k = 1` specialization for budget `Q` and bias `Q * bias.max + bias.total`.
-/

namespace Interactive.Tests.DuplexSpongeSoundnessSchedule

open Interactive.DuplexSponge OracleComp OracleSpec Interaction.TwoParty.Lens
open scoped ENNReal

private instance : VCVCompatible UInt8 where
private instance : VCVCompatible Unit where

private instance : SpongeSize UInt8 where
  N := 5
  R := 4

private abbrev ambient : OracleSpec PEmpty := []ₒ
private abbrev W (n : Nat) := Vector UInt8 n
private abbrev inputLang : Set Unit := ∅
private abbrev inputRel : Set (Unit × Unit) := ∅
private abbrev outputRel : Set (Unit × Unit) := Set.univ

private theorem zero_tv_id {protocol : ProtocolSpec} (codec : Codec protocol UInt8)
    [∀ c : ChallengeNode plainRoles protocol, SampleableType (challengeSpec plainRoles protocol c)]
    (node : ChallengeNode plainRoles protocol)
    (hbij : Function.Bijective (codec.decode node)) :
    discreteTVDist ($ᵗ (challengeSpec plainRoles protocol node))
      (codec.decode node <$> ($ᵗ (Vector UInt8 (codec.challengeSize node)))) ≤ 0 := by
  rw [discreteTVDist.eq_zero_of_evalDistEq
    (SampleableType.map_uniformSample_evalDistEq_of_bijective
      (β := challengeSpec plainRoles protocol node) hbij).symm]

private abbrev unitDecoder (protocol : ProtocolSpec) (_ : Unit) :
    Extractor.OutputDecoder (roles := plainRoles)
      (protocol := ProtocolSpec.narg (DuplexSponge.Proof UInt8 1 protocol))
      (ProverOut := fun _ => Unit) (WitOut := fun _ => Unit) Unit Unit :=
  ⟨fun _ _ => some (), fun _ _ _ => some (), fun _ _ _ => ()⟩

private def rejectVerifier (protocol : ProtocolSpec) :
    Interactive.Verifier ambient protocol Unit Unit where
  verify _ _ := failure

private theorem reject_validAcceptance_false {protocol : ProtocolSpec} {σ : Type}
    (impl : QueryImpl ambient (StateT σ ProbComp)) (x : Unit)
    (tr : Transcript (saltedProtocol UInt8 1 protocol)) (L : Set Unit) :
    (prependSaltVerifier (U := UInt8) (rejectVerifier protocol) 1).validAcceptance
      impl x tr L ↔ False := by
  simp [Verifier.validAcceptance, prependSaltVerifier, rejectVerifier]

private theorem reject_rbrSoundness {protocol : ProtocolSpec} {σ : Type} [Nonempty σ]
    [∀ c : ChallengeNode plainRoles (saltedProtocol UInt8 1 protocol),
      SampleableType (challengeSpec plainRoles (saltedProtocol UInt8 1 protocol) c)]
    (impl : QueryImpl ambient (StateT σ ProbComp)) :
    (prependSaltVerifier (U := UInt8) (rejectVerifier protocol) 1).rbrSoundness
      impl inputLang Set.univ (fun _ => 0) := by
  refine ⟨⟨fun _ _ _ => False,
    fun _ h => h,
    fun _ _ _ _ _ _ h => h,
    fun _ _ x hnot hvalid => hnot ((reject_validAcceptance_false impl x _ _).1 hvalid)⟩, ?_⟩
  intro _ _ _ _ _ _ _
  simp [prEvent_norm]

private theorem reject_srSoundness {protocol : ProtocolSpec}
    [DecidableEq (ChallengeNode plainRoles (saltedProtocol UInt8 1 protocol))]
    [∀ c : ChallengeNode plainRoles (saltedProtocol UInt8 1 protocol),
      SampleableType (challengeSpec plainRoles (saltedProtocol UInt8 1 protocol) c)]
    (world : StatefulOracle unifSpec ambient) (Q : ℕ) :
    (prependSaltVerifier (U := UInt8) (rejectVerifier protocol) 1).srSoundness
      world (fsKeyedCountsWith (fun _ => False)) inputLang Set.univ Q 0 := by
  obtain ⟨st, _⟩ := OracleComp.support_nonempty world.init
  let _ : Nonempty world.State := ⟨st⟩
  exact (prependSaltVerifier (U := UInt8) (rejectVerifier protocol) 1).srSoundness_mono
    world (fsKeyedCountsWith (fun _ => False))
    (Verifier.srSoundness_of_rbrSoundness
      (reject_rbrSoundness (protocol := protocol) world.impl)
      (fun _ => trivial))
    le_rfl (by simp)

private def rejectKnowledge {protocol : ProtocolSpec} {σ : Type}
    (impl : QueryImpl ambient (StateT σ ProbComp)) :
    KnowledgeStateFunction plainRoles (saltedProtocol UInt8 1 protocol) Unit (fun _ _ => Unit)
      (fun _ => Unit) (fun x w => (x, w) ∈ inputRel)
      (fun x tr _ =>
        (prependSaltVerifier (U := UInt8) (rejectVerifier protocol) 1).validAcceptance
          impl x tr Set.univ) where
  Witness _ {_} _ _ := Unit
  toFun _ {_} _ _ _ := False
  extractRoot _ _ := some ()
  extractStep _ {_ _} _ _ _ _ := ()
  extractLeaf _ _ _ _ := ()
  emptyTranscript _ _ h := False.elim h
  proverMove _ _ _ _ _ _ h := h
  fullTranscript _ _ x _ h := (reject_validAcceptance_false impl x _ _).1 h

private theorem reject_srKnowledgeSoundness {protocol : ProtocolSpec}
    [DecidableEq (ChallengeNode plainRoles (saltedProtocol UInt8 1 protocol))]
    [∀ c : ChallengeNode plainRoles (saltedProtocol UInt8 1 protocol),
      SampleableType (challengeSpec plainRoles (saltedProtocol UInt8 1 protocol) c)]
    (world : StatefulOracle unifSpec ambient) (Q : ℕ) :
    (prependSaltVerifier (U := UInt8) (rejectVerifier protocol) 1).srKnowledgeSoundnessWith
      world (fsKeyedCountsWith (fun _ => False)) inputRel outputRel
      (FiatShamir.srClaim fun x => saltedDecoder (unitDecoder protocol x))
      (FiatShamir.srWitness fun x => saltedDecoder (unitDecoder protocol x))
      (FiatShamir.srReadOut fun x => saltedDecoder (unitDecoder protocol x))
      ((rejectKnowledge (protocol := protocol) world.impl).srExtractor
        (ambient := ambient)
        (WitOut := fun _ path => saltedFamily (fun _ => Unit) ⟨path, ()⟩)
        fun _ _ _ => some ())
      Q 0 := by
  have hbound : (rejectKnowledge (protocol := protocol) world.impl).LocallyBounded
      (challengeQueryImpl plainRoles (saltedProtocol UInt8 1 protocol)) (fun _ => 0) := by
    intro _ _ _ _ _ _
    refine (prEvent_mono _ _ (fun _ => False) ?_).trans (by simp [prEvent_norm])
    rintro _ ⟨_, _, h⟩
    exact h
  exact (prependSaltVerifier (U := UInt8) (rejectVerifier protocol) 1).srKnowledgeSoundnessWith_mono
    world (fsKeyedCountsWith (fun _ => False))
    (Verifier.srKnowledgeSoundnessWith_of_rbrKnowledgeSoundness
      (relOut := fun _ _ _ _ => True)
      (rejectKnowledge (protocol := protocol) world.impl) hbound
      _ (fun _ _ _ _ _ _ => ⟨(), rfl, trivial⟩) (fun _ => trivial) Q)
    le_rfl (by simp)

/-! ## Cases 1 & 2: `V₁(a) → V₂(b)` (same block `1, 2`; straddling `3, 3`) -/

section TwoChallenges

private abbrev vvProto (a b : Nat) : ProtocolSpec :=
  .challenge (W a) (.challenge (W b) .done)

private def vvCodec (a b : Nat) : Codec (vvProto a b) UInt8 where
  messageSize
    | ⟨.inl _, h⟩ | ⟨.inr ⟨(), .inl _⟩, h⟩ => nomatch h
    | ⟨.inr ⟨(), .inr ⟨(), n⟩⟩, _⟩ => nomatch n
  challengeSize
    | ⟨.inl _, _⟩ => a
    | ⟨.inr ⟨(), .inl _⟩, _⟩ => b
    | ⟨.inr ⟨(), .inr ⟨(), n⟩⟩, _⟩ => nomatch n
  encode
    | ⟨.inl _, h⟩ | ⟨.inr ⟨(), .inl _⟩, h⟩ => nomatch h
    | ⟨.inr ⟨(), .inr ⟨(), n⟩⟩, _⟩ => nomatch n
  parse
    | ⟨.inl _, h⟩ | ⟨.inr ⟨(), .inl _⟩, h⟩ => nomatch h
    | ⟨.inr ⟨(), .inr ⟨(), n⟩⟩, _⟩ => nomatch n
  parse_encode
    | ⟨.inl _, h⟩, _ | ⟨.inr ⟨(), .inl _⟩, h⟩, _ => nomatch h
    | ⟨.inr ⟨(), .inr ⟨(), n⟩⟩, _⟩, _ => nomatch n
  encode_of_parse_eq_some
    | ⟨.inl _, h⟩, _, _, _ | ⟨.inr ⟨(), .inl _⟩, h⟩, _, _, _ => nomatch h
    | ⟨.inr ⟨(), .inr ⟨(), n⟩⟩, _⟩, _, _, _ => nomatch n
  decode
    | ⟨.inl _, _⟩ | ⟨.inr ⟨(), .inl _⟩, _⟩ => id
    | ⟨.inr ⟨(), .inr ⟨(), n⟩⟩, _⟩ => nomatch n
  decode_surjective
    | ⟨.inl _, _⟩ | ⟨.inr ⟨(), .inl _⟩, _⟩ => Function.surjective_id
    | ⟨.inr ⟨(), .inr ⟨(), n⟩⟩, _⟩ => nomatch n

private instance (a b : Nat) (c : ChallengeNode plainRoles (vvProto a b)) :
    SampleableType (challengeSpec plainRoles (vvProto a b) c) :=
  match c with
  | ⟨.inl _, _⟩ => inferInstanceAs (SampleableType (W a))
  | ⟨.inr ⟨(), .inl _⟩, _⟩ => inferInstanceAs (SampleableType (W b))
  | ⟨.inr ⟨(), .inr ⟨(), n⟩⟩, _⟩ => nomatch n

private instance (a b : Nat)
    (c : ChallengeNode plainRoles (saltedProtocol UInt8 1 (vvProto a b))) :
    SampleableType (challengeSpec plainRoles (saltedProtocol UInt8 1 (vvProto a b)) c) :=
  match c with
  | ⟨.inl _, h⟩ => nomatch h
  | ⟨.inr ⟨_, .inl _⟩, _⟩ => inferInstanceAs (SampleableType (W a))
  | ⟨.inr ⟨_, .inr ⟨(), .inl _⟩⟩, _⟩ => inferInstanceAs (SampleableType (W b))
  | ⟨.inr ⟨_, .inr ⟨(), .inr ⟨(), n⟩⟩⟩, _⟩ => nomatch n

private noncomputable instance (a b : Nat) :
    DecidableEq (ChallengeNode plainRoles (vvProto a b)) := Classical.decEq _

private noncomputable instance (a b : Nat) :
    DecidableEq (ChallengeNode plainRoles (saltedProtocol UInt8 1 (vvProto a b))) :=
  Classical.decEq _

private noncomputable def vvBias (a b : Nat) : Codec.PathBias (vvProto a b) (vvCodec a b) where
  bound _ := 0
  allowances := [0, 0]
  covers := ⟨le_rfl, le_rfl, trivial⟩
  decode_isBiased
    | ⟨.inl _, _⟩ => zero_tv_id (vvCodec a b) _ Function.bijective_id
    | ⟨.inr ⟨(), .inl _⟩, _⟩ => zero_tv_id (vvCodec a b) _ Function.bijective_id
    | ⟨.inr ⟨(), .inr ⟨(), n⟩⟩, _⟩ => nomatch n

private theorem vv_maxPosRunLen_two : Codec.HasMaxPosRunLen (vvProto 1 2) (vvCodec 1 2) 2 := by
  simp [Codec.HasMaxPosRunLen, Codec.HasMaxPosRunLenFrom, vvCodec, Codec.child]

private theorem vv_straddle_maxPosRunLen_two :
    Codec.HasMaxPosRunLen (vvProto 3 3) (vvCodec 3 3) 2 := by
  simp [Codec.HasMaxPosRunLen, Codec.HasMaxPosRunLenFrom, vvCodec, Codec.child]

private theorem vv_same_budget : Codec.HasHonestBudget (vvProto 1 2) (vvCodec 1 2) 2 :=
  ⟨by decide, by decide, trivial⟩

private theorem vv_straddle_budget : Codec.HasHonestBudget (vvProto 3 3) (vvCodec 3 3) 2 :=
  ⟨by decide, by decide, trivial⟩

/-- Non-trivial challenge verifier on `V₁(1) → V₂(2)` accepting iff both challenges are zero. -/
private def vvAcceptZero : Interactive.Verifier ambient (vvProto 1 2) Unit Unit where
  verify _ tr :=
    let c₁ : W 1 := tr.1
    let c₂ : W 2 := tr.2.1
    if c₁ == #v[0] && c₂ == #v[0, 0] then pure () else failure

private def vvZeroState {σ : Type} (impl : QueryImpl ambient (StateT σ ProbComp)) :
    StateFunction plainRoles (saltedProtocol UInt8 1 (vvProto 1 2)) Unit inputLang
      (fun stmt tr =>
        (prependSaltVerifier (U := UInt8) vvAcceptZero 1).validAcceptance
          impl stmt tr Set.univ) where
  toFun {_} pathPrefix history _ := match pathPrefix, history with
    | .root _, _ => False
    | .down _ (.root _), _ => False
    | .down _ (.down _ (.root _)), _ => False
    | .down _ (.down _ (.down _ _)), h =>
      let c₁ : W 1 := h.2.1.1
      let c₂ : W 2 := h.2.2.1.1
      c₁ = #v[0] ∧ c₂ = #v[0, 0]
  emptyTranscript _ h := h
  proverMove pathPrefix _ _ howner hnot _ := by
    cases pathPrefix with
    | root => exact hnot
    | down _ tail =>
      cases tail with
      | root => exact nomatch howner
      | down _ tail =>
        cases tail with
        | root => exact nomatch howner
        | down _ tail => cases tail
  fullTranscript pathPrefix history _ hnot hvalid := by
    cases pathPrefix with
    | down _ tail =>
      cases tail with
      | down _ tail =>
        cases tail with
        | down _ tail =>
          cases tail
          obtain ⟨⟨_, rfl⟩, ⟨_, rfl⟩, ⟨_, rfl⟩, ⟨⟩⟩ := history
          simp only [Verifier.validAcceptance, prependSaltVerifier, vvAcceptZero] at hvalid
          split at hvalid
          · rename_i hcond
            simp only [Bool.and_eq_true, beq_iff_eq] at hcond
            exact hnot hcond
          · simp at hvalid

private theorem card_UInt8 : Fintype.card UInt8 = 256 := by
  rw [← FinEnum.card_eq_fintypeCard, FinEnum.card_UInt8]
  rfl

private theorem card_W2 : Fintype.card (W 2) = 65536 := by
  rw [Fintype.card_congr Equiv.rootVectorEquivFin, Fintype.card_fun, Fintype.card_fin, card_UInt8]
  rfl

private theorem sampleAt_vv_second (salt : W 1) (h) :
    sampleAt plainRoles (challengeQueryImpl plainRoles (saltedProtocol UInt8 1 (vvProto 1 2)))
      (.down salt (.down () (.root _))) h = ($ᵗ (W 2) : ProbComp (W 2)) :=
  LawfulFunctor.id_map _

private theorem vv_zero_rbrSoundness {σ : Type} [Nonempty σ]
    (impl : QueryImpl ambient (StateT σ ProbComp)) :
    (prependSaltVerifier (U := UInt8) vvAcceptZero 1).rbrSoundness
      impl inputLang Set.univ (fun _ => 1 / 65536) := by
  refine ⟨vvZeroState impl, ?_⟩
  intro _ _ _ _ pathPrefix h _
  cases pathPrefix with
  | root => exact nomatch h
  | down _ tail =>
    cases tail with
    | root =>
      refine (prEvent_mono _ _ (fun _ => False) ?_).trans (by simp [prEvent_norm])
      rintro c ⟨_, hafter⟩
      exact hafter
    | down _ tail =>
      cases tail with
      | root =>
        erw [sampleAt_vv_second]
        refine (prEvent_mono _ _ (fun c : W 2 => c = #v[0, 0]) ?_).trans ?_
        · rintro c ⟨_, hafter⟩; exact hafter.2
        · rw [SampleableType.prEvent_uniformSample_eq_singleton, card_W2]
          norm_num
      | down _ tail => cases tail

private theorem vv_zero_srSoundness (world : StatefulOracle unifSpec ambient) (Q : ℕ) :
    (prependSaltVerifier (U := UInt8) vvAcceptZero 1).srSoundness
      world (fsKeyedCountsWith (fun _ => False)) inputLang Set.univ Q
      ((Q + 2 : ℕ) * (1 / 65536)) := by
  obtain ⟨st, _⟩ := OracleComp.support_nonempty world.init
  let _ : Nonempty world.State := ⟨st⟩
  exact Verifier.srSoundness_of_rbrSoundness_uniform
    (vv_zero_rbrSoundness world.impl)
    (fun _ => trivial) (fun _ => le_rfl) fun path => by
      obtain ⟨s, c₁, c₂, ⟨⟩⟩ := path
      classical
      rw [show (challengeNodesOn plainRoles (saltedProtocol UInt8 1 (vvProto 1 2))
        ⟨s, c₁, c₂, ()⟩).card = 2 by
        dsimp only [challengeNodesOn, plainRoles, owner]
        erw [Finset.card_map, Finset.card_cons, Finset.card_map, Finset.card_cons,
          Finset.card_map, Finset.card_empty]
        · exact Finset.notMem_empty _
        · intro hm
          rw [Finset.mem_map] at hm
          rcases hm with ⟨_, _, h⟩
          exact Sum.inr_ne_inl (congrArg Subtype.val h)]

/-- Non-trivial challenge-checking soundness on `V₁(1) → V₂(2)` (`R = 4`, `k = 2`,
salted SR queried at budget `2 * Q`). -/
theorem soundness_vv_zero_accept (world : StatefulOracle unifSpec ambient) (Q : ℕ) :
    (Verifier.duplexSpongeFiatShamir vvAcceptZero (vvCodec 1 2) 1).soundness
      (idealWorldWith (StmtIn := Unit) (U := UInt8) world).toStatefulOracle
      (publicQueryCounts (ι := PEmpty) (StmtIn := Unit) (U := UInt8))
      inputLang Set.univ Q
      (((max 1 (min (SpongeSize.R UInt8) 2) * Q + 2 : ℕ) : ℝ≥0∞) * (1 / 65536) +
        ((Q + verifierQueryBound UInt8 1 2 : ℕ) : ℝ≥0∞) ^ 2 /
          (Fintype.card UInt8 : ℝ≥0∞) ^ SpongeSize.C UInt8 +
        ((min (SpongeSize.R UInt8) 2 * Q : ℕ) : ℝ≥0∞) * (vvBias 1 2).max +
        (vvBias 1 2).total) :=
  Verifier.duplexSpongeFiatShamir_soundness (StmtIn := Unit) (vvProto 1 2) (vvCodec 1 2)
    vv_maxPosRunLen_two vv_same_budget (vvBias 1 2) 1 vvAcceptZero world (fun _ => False)
    inputLang Set.univ Q _ (vv_zero_srSoundness world _)

/-- `V₁(1) → V₂(2)` sharing one rate block (`R = 4`, `k = 2`, budget `2 * Q`): KS. -/
theorem ks_vv_same_block (world : StatefulOracle unifSpec ambient) (Q : ℕ) :
    NARG.Verifier.knowledgeSoundnessWith
      (Verifier.duplexSpongeFiatShamir (rejectVerifier (vvProto 1 2)) (vvCodec 1 2) 1)
      (idealWorldWith (StmtIn := Unit) (U := UInt8) world).toStatefulOracle
      (publicQueryCounts (ι := PEmpty) (StmtIn := Unit) (U := UInt8))
      inputRel outputRel Q (unitDecoder (vvProto 1 2))
      (d2sExtractor (vvCodec 1 2)
        ((rejectKnowledge (protocol := vvProto 1 2) world.impl).srExtractor
          (ambient := ambient)
          (WitOut := fun _ path => saltedFamily (fun _ => Unit) ⟨path, ()⟩)
          fun _ _ _ => some ()).toNARG)
      (0 + ((Q + verifierQueryBound UInt8 1 2 : ℕ) : ℝ≥0∞) ^ 2 /
          (Fintype.card UInt8 : ℝ≥0∞) ^ SpongeSize.C UInt8 +
          ((min (SpongeSize.R UInt8) 2 * Q : ℕ) : ℝ≥0∞) * (vvBias 1 2).max +
          (vvBias 1 2).total) :=
  Verifier.duplexSpongeFiatShamir_knowledgeSoundnessWith_of_sr (StmtIn := Unit)
    (vvProto 1 2) (vvCodec 1 2) vv_maxPosRunLen_two vv_same_budget (vvBias 1 2) 1
    (rejectVerifier (vvProto 1 2)) world (fun _ => False) inputRel outputRel
    (unitDecoder (vvProto 1 2)) _ Q 0 (reject_srKnowledgeSoundness world _)

/-- `V₁(3) → V₂(3)` straddling two rate blocks (`R = 4`, `k = 2`): soundness. -/
theorem soundness_vv_straddle (world : StatefulOracle unifSpec ambient) (Q : ℕ) :
    (Verifier.duplexSpongeFiatShamir (rejectVerifier (vvProto 3 3)) (vvCodec 3 3) 1).soundness
      (idealWorldWith (StmtIn := Unit) (U := UInt8) world).toStatefulOracle
      (publicQueryCounts (ι := PEmpty) (StmtIn := Unit) (U := UInt8))
      inputLang Set.univ Q
      (0 + ((Q + verifierQueryBound UInt8 1 2 : ℕ) : ℝ≥0∞) ^ 2 /
          (Fintype.card UInt8 : ℝ≥0∞) ^ SpongeSize.C UInt8 +
          ((min (SpongeSize.R UInt8) 2 * Q : ℕ) : ℝ≥0∞) * (vvBias 3 3).max +
          (vvBias 3 3).total) :=
  Verifier.duplexSpongeFiatShamir_soundness (StmtIn := Unit) (vvProto 3 3) (vvCodec 3 3)
    vv_straddle_maxPosRunLen_two vv_straddle_budget (vvBias 3 3) 1
    (rejectVerifier (vvProto 3 3)) world (fun _ => False) inputLang Set.univ Q 0
    (reject_srSoundness world _)

/-- `V₁(3) → V₂(3)` straddling two rate blocks (`R = 4`, `k = 2`): KS. -/
theorem ks_vv_straddle (world : StatefulOracle unifSpec ambient) (Q : ℕ) :
    NARG.Verifier.knowledgeSoundnessWith
      (Verifier.duplexSpongeFiatShamir (rejectVerifier (vvProto 3 3)) (vvCodec 3 3) 1)
      (idealWorldWith (StmtIn := Unit) (U := UInt8) world).toStatefulOracle
      (publicQueryCounts (ι := PEmpty) (StmtIn := Unit) (U := UInt8))
      inputRel outputRel Q (unitDecoder (vvProto 3 3))
      (d2sExtractor (vvCodec 3 3)
        ((rejectKnowledge (protocol := vvProto 3 3) world.impl).srExtractor
          (ambient := ambient)
          (WitOut := fun _ path => saltedFamily (fun _ => Unit) ⟨path, ()⟩)
          fun _ _ _ => some ()).toNARG)
      (0 + ((Q + verifierQueryBound UInt8 1 2 : ℕ) : ℝ≥0∞) ^ 2 /
          (Fintype.card UInt8 : ℝ≥0∞) ^ SpongeSize.C UInt8 +
          ((min (SpongeSize.R UInt8) 2 * Q : ℕ) : ℝ≥0∞) * (vvBias 3 3).max +
          (vvBias 3 3).total) :=
  Verifier.duplexSpongeFiatShamir_knowledgeSoundnessWith_of_sr (StmtIn := Unit)
    (vvProto 3 3) (vvCodec 3 3) vv_straddle_maxPosRunLen_two vv_straddle_budget (vvBias 3 3) 1
    (rejectVerifier (vvProto 3 3)) world (fun _ => False) inputRel outputRel
    (unitDecoder (vvProto 3 3)) _ Q 0 (reject_srKnowledgeSoundness world _)

end TwoChallenges

/-! ## Case 3: `V₁(1) → P(0) (inhabited Unit) → V₂(2)` -/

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
    | ⟨.inr ⟨(), .inl _⟩, _⟩, _, (), _ => by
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
    SampleableType (challengeSpec plainRoles vpvProto c) :=
  match c with
  | ⟨.inl _, _⟩ => inferInstanceAs (SampleableType (W 1))
  | ⟨.inr ⟨(), .inr ⟨(), .inl _⟩⟩, _⟩ => inferInstanceAs (SampleableType (W 2))

private instance (c : ChallengeNode plainRoles (saltedProtocol UInt8 1 vpvProto)) :
    SampleableType (challengeSpec plainRoles (saltedProtocol UInt8 1 vpvProto) c) :=
  match c with
  | ⟨.inl _, h⟩ => nomatch h
  | ⟨.inr ⟨_, .inl _⟩, _⟩ => inferInstanceAs (SampleableType (W 1))
  | ⟨.inr ⟨_, .inr ⟨(), .inr ⟨(), .inl _⟩⟩⟩, _⟩ => inferInstanceAs (SampleableType (W 2))

private noncomputable instance : DecidableEq (ChallengeNode plainRoles vpvProto) :=
  Classical.decEq _

private noncomputable instance :
    DecidableEq (ChallengeNode plainRoles (saltedProtocol UInt8 1 vpvProto)) :=
  Classical.decEq _

private noncomputable def vpvBias : Codec.PathBias vpvProto vpvCodec where
  bound _ := 0
  allowances := [0, 0]
  covers := ⟨le_rfl, fun _ => ⟨le_rfl, trivial⟩⟩
  decode_isBiased
    | ⟨.inl _, _⟩ => zero_tv_id vpvCodec _ Function.bijective_id
    | ⟨.inr ⟨(), .inr ⟨(), .inl _⟩⟩, _⟩ => zero_tv_id vpvCodec _ Function.bijective_id

private theorem vpv_maxPosRunLen_two : Codec.HasMaxPosRunLen vpvProto vpvCodec 2 := by
  unfold Codec.HasMaxPosRunLen
  simp only [Codec.HasMaxPosRunLenFrom, vpvCodec, Codec.child, ↓reduceDIte]
  simp

private theorem vpv_budget : Codec.HasHonestBudget vpvProto vpvCodec 2 :=
  ⟨by change rateBlocks UInt8 1 ≤ 2; decide,
   by simp only [vpvCodec, Codec.child, rateBlocks]; decide,
   fun _ => ⟨by simp only [vpvCodec, Codec.child, rateBlocks]; decide, trivial⟩⟩

/-- `V₁(1) → P(0) (inhabited) → V₂(2)`: KS without `ChallengesAligned`. -/
theorem ks_vpv (world : StatefulOracle unifSpec ambient) (Q : ℕ) :
    NARG.Verifier.knowledgeSoundnessWith
      (Verifier.duplexSpongeFiatShamir (rejectVerifier vpvProto) vpvCodec 1)
      (idealWorldWith (StmtIn := Unit) (U := UInt8) world).toStatefulOracle
      (publicQueryCounts (ι := PEmpty) (StmtIn := Unit) (U := UInt8))
      inputRel outputRel Q (unitDecoder vpvProto)
      (d2sExtractor vpvCodec
        ((rejectKnowledge (protocol := vpvProto) world.impl).srExtractor
          (ambient := ambient)
          (WitOut := fun _ path => saltedFamily (fun _ => Unit) ⟨path, ()⟩)
          fun _ _ _ => some ()).toNARG)
      (0 + ((Q + verifierQueryBound UInt8 1 2 : ℕ) : ℝ≥0∞) ^ 2 /
          (Fintype.card UInt8 : ℝ≥0∞) ^ SpongeSize.C UInt8 +
          ((min (SpongeSize.R UInt8) 2 * Q : ℕ) : ℝ≥0∞) * vpvBias.max + vpvBias.total) :=
  Verifier.duplexSpongeFiatShamir_knowledgeSoundnessWith_of_sr (StmtIn := Unit)
    vpvProto vpvCodec vpv_maxPosRunLen_two vpv_budget vpvBias 1 (rejectVerifier vpvProto) world
    (fun _ => False) inputRel outputRel (unitDecoder vpvProto) _ Q 0
    (reject_srKnowledgeSoundness world _)

end EmptyBetweenChallenges

/-! ## Case 4: Branching tree with dead `P(0) = Empty` (`parse = none`) -/

section DeadZeroBranch

private abbrev deadProto : ProtocolSpec :=
  .message Bool fun b =>
    if b then .message (W 1) fun _ => .challenge (W 1) (.message (W 1) fun _ => .done)
    else .message Empty fun e => Empty.elim e

private def deadCodec : Codec deadProto UInt8 where
  messageSize
    | ⟨.inl (), _⟩ => 1
    | ⟨.inr ⟨true, .inl _⟩, _⟩ => 1
    | ⟨.inr ⟨true, .inr ⟨_, .inr ⟨(), .inl _⟩⟩⟩, _⟩ => 1
    | ⟨.inr ⟨false, .inl _⟩, _⟩ => 0
    | ⟨.inr ⟨true, .inr ⟨_, .inl _⟩⟩, h⟩ => nomatch h
    | ⟨.inr ⟨false, .inr ⟨e, _⟩⟩, _⟩ => Empty.elim e
    | ⟨.inr ⟨true, .inr ⟨_, .inr ⟨(), .inr ⟨_, n⟩⟩⟩⟩, _⟩ => nomatch n
  challengeSize
    | ⟨.inr ⟨true, .inr ⟨_, .inl _⟩⟩, _⟩ => 1
    | ⟨.inl (), h⟩ | ⟨.inr ⟨true, .inl _⟩, h⟩
    | ⟨.inr ⟨true, .inr ⟨_, .inr ⟨(), .inl _⟩⟩⟩, h⟩
    | ⟨.inr ⟨false, .inl _⟩, h⟩ => nomatch h
    | ⟨.inr ⟨false, .inr ⟨e, _⟩⟩, _⟩ => Empty.elim e
    | ⟨.inr ⟨true, .inr ⟨_, .inr ⟨(), .inr ⟨_, n⟩⟩⟩⟩, _⟩ => nomatch n
  encode node :=
    match node with
    | ⟨.inl (), _⟩ => fun (b : Bool) => #v[if b then 1 else 0]
    | ⟨.inr ⟨true, .inl _⟩, _⟩
    | ⟨.inr ⟨true, .inr ⟨_, .inr ⟨(), .inl _⟩⟩⟩, _⟩ => id
    | ⟨.inr ⟨false, .inl _⟩, _⟩ => fun e => Empty.elim e
    | ⟨.inr ⟨true, .inr ⟨_, .inl _⟩⟩, h⟩ => nomatch h
    | ⟨.inr ⟨false, .inr ⟨e, _⟩⟩, _⟩ => Empty.elim e
    | ⟨.inr ⟨true, .inr ⟨_, .inr ⟨(), .inr ⟨_, n⟩⟩⟩⟩, _⟩ => nomatch n
  parse node :=
    match node with
    | ⟨.inl (), _⟩ => fun v =>
        if v[0] == 1 then some true else if v[0] == 0 then some false else none
    | ⟨.inr ⟨true, .inl _⟩, _⟩
    | ⟨.inr ⟨true, .inr ⟨_, .inr ⟨(), .inl _⟩⟩⟩, _⟩ => some
    | ⟨.inr ⟨false, .inl _⟩, _⟩ => fun _ => none
    | ⟨.inr ⟨true, .inr ⟨_, .inl _⟩⟩, h⟩ => nomatch h
    | ⟨.inr ⟨false, .inr ⟨e, _⟩⟩, _⟩ => Empty.elim e
    | ⟨.inr ⟨true, .inr ⟨_, .inr ⟨(), .inr ⟨_, n⟩⟩⟩⟩, _⟩ => nomatch n
  parse_encode node :=
    match node with
    | ⟨.inl (), _⟩ => fun b => by change Bool at b; cases b <;> simp
    | ⟨.inr ⟨true, .inl _⟩, _⟩
    | ⟨.inr ⟨true, .inr ⟨_, .inr ⟨(), .inl _⟩⟩⟩, _⟩ => fun _ => rfl
    | ⟨.inr ⟨false, .inl _⟩, _⟩ => fun e => Empty.elim e
    | ⟨.inr ⟨true, .inr ⟨_, .inl _⟩⟩, h⟩ => nomatch h
    | ⟨.inr ⟨false, .inr ⟨e, _⟩⟩, _⟩ => Empty.elim e
    | ⟨.inr ⟨true, .inr ⟨_, .inr ⟨(), .inr ⟨_, n⟩⟩⟩⟩, _⟩ => nomatch n
  encode_of_parse_eq_some node :=
    match node with
    | ⟨.inl (), _⟩ => fun v b h => by
        by_cases h1 : v[0] = 1
        · simp only [h1, beq_self_eq_true, ↓reduceIte] at h
          cases h; apply Vector.ext; intro i hi
          have : i = 0 := Nat.lt_one_iff.mp hi; subst this; exact h1.symm
        · by_cases h0 : v[0] = 0
          · simp only [h0, beq_self_eq_true, ↓reduceIte] at h
            cases h; apply Vector.ext; intro i hi
            have : i = 0 := Nat.lt_one_iff.mp hi; subst this; exact h0.symm
          · simp only [beq_false_of_ne h1, beq_false_of_ne h0, Bool.false_eq_true,
              ↓reduceIte, reduceCtorEq] at h
    | ⟨.inr ⟨true, .inl _⟩, _⟩
    | ⟨.inr ⟨true, .inr ⟨_, .inr ⟨(), .inl _⟩⟩⟩, _⟩ => fun _ _ h => by cases h; rfl
    | ⟨.inr ⟨false, .inl _⟩, _⟩ => fun _ _ h => by cases h
    | ⟨.inr ⟨true, .inr ⟨_, .inl _⟩⟩, h⟩ => nomatch h
    | ⟨.inr ⟨false, .inr ⟨e, _⟩⟩, _⟩ => Empty.elim e
    | ⟨.inr ⟨true, .inr ⟨_, .inr ⟨(), .inr ⟨_, n⟩⟩⟩⟩, _⟩ => nomatch n
  decode
    | ⟨.inr ⟨true, .inr ⟨_, .inl _⟩⟩, _⟩ => id
    | ⟨.inl (), h⟩ | ⟨.inr ⟨true, .inl _⟩, h⟩
    | ⟨.inr ⟨true, .inr ⟨_, .inr ⟨(), .inl _⟩⟩⟩, h⟩
    | ⟨.inr ⟨false, .inl _⟩, h⟩ => nomatch h
    | ⟨.inr ⟨false, .inr ⟨e, _⟩⟩, _⟩ => Empty.elim e
    | ⟨.inr ⟨true, .inr ⟨_, .inr ⟨_, n⟩⟩⟩, _⟩ => nomatch n
  decode_surjective
    | ⟨.inr ⟨true, .inr ⟨_, .inl _⟩⟩, _⟩ => Function.surjective_id
    | ⟨.inl (), h⟩ | ⟨.inr ⟨true, .inl _⟩, h⟩
    | ⟨.inr ⟨true, .inr ⟨_, .inr ⟨(), .inl _⟩⟩⟩, h⟩
    | ⟨.inr ⟨false, .inl _⟩, h⟩ => nomatch h
    | ⟨.inr ⟨false, .inr ⟨e, _⟩⟩, _⟩ => Empty.elim e
    | ⟨.inr ⟨true, .inr ⟨_, .inr ⟨_, n⟩⟩⟩, _⟩ => nomatch n

private instance (c : ChallengeNode plainRoles deadProto) :
    SampleableType (challengeSpec plainRoles deadProto c) :=
  match c with
  | ⟨.inr ⟨true, .inr ⟨_, .inl _⟩⟩, _⟩ => inferInstanceAs (SampleableType (W 1))
  | ⟨.inr ⟨false, .inr ⟨e, _⟩⟩, _⟩ => Empty.elim e

private instance (c : ChallengeNode plainRoles (saltedProtocol UInt8 1 deadProto)) :
    SampleableType (challengeSpec plainRoles (saltedProtocol UInt8 1 deadProto) c) :=
  match c with
  | ⟨.inl _, h⟩ => nomatch h
  | ⟨.inr ⟨_, .inr ⟨true, .inr ⟨_, .inl _⟩⟩⟩, _⟩ => inferInstanceAs (SampleableType (W 1))
  | ⟨.inr ⟨_, .inr ⟨false, .inr ⟨e, _⟩⟩⟩, _⟩ => Empty.elim e

private noncomputable instance : DecidableEq (ChallengeNode plainRoles deadProto) :=
  Classical.decEq _

private noncomputable instance :
    DecidableEq (ChallengeNode plainRoles (saltedProtocol UInt8 1 deadProto)) :=
  Classical.decEq _

private noncomputable def deadBias : Codec.PathBias deadProto deadCodec where
  bound _ := 0
  allowances := [0]
  covers := fun
    | true => fun _ => ⟨le_rfl, fun _ => trivial⟩
    | false => fun e => Empty.elim e
  decode_isBiased
    | ⟨.inr ⟨true, .inr ⟨_, .inl _⟩⟩, _⟩ => zero_tv_id deadCodec _ Function.bijective_id
    | ⟨.inr ⟨false, .inr ⟨e, _⟩⟩, _⟩ => Empty.elim e

private theorem dead_maxPosRunLen_one : Codec.HasMaxPosRunLen deadProto deadCodec 1 := by
  unfold Codec.HasMaxPosRunLen
  rw [Codec.HasMaxPosRunLenFrom.eq_def]; dsimp only
  have h0 : deadCodec.messageSize ⟨.inl (), rfl⟩ = 1 := rfl
  rw [dite_eq_right (by rw [h0]; decide)]
  refine ⟨Nat.zero_le 1, fun b => ?_⟩
  cases b
  · change Codec.HasMaxPosRunLenFrom 1 0
      (.message Empty fun e => Empty.elim e) (deadCodec.child false)
    rw [Codec.HasMaxPosRunLenFrom.eq_def]; dsimp only
    rw [dite_eq_left (show (deadCodec.child false).messageSize ⟨.inl (), rfl⟩ = 0 from rfl)]
    exact Nat.zero_le 1
  · change Codec.HasMaxPosRunLenFrom 1 0
      (.message (W 1) fun _ => .challenge (W 1) (.message (W 1) fun _ => .done))
      (deadCodec.child true)
    rw [Codec.HasMaxPosRunLenFrom.eq_def]; dsimp only
    have h1 : (deadCodec.child true).messageSize ⟨.inl (), rfl⟩ = 1 := rfl
    rw [dite_eq_right (by rw [h1]; decide)]
    refine ⟨Nat.zero_le 1, fun m => ?_⟩
    rw [Codec.HasMaxPosRunLenFrom.eq_def]; dsimp only
    have hc : ((deadCodec.child true).child m).challengeSize ⟨.inl (), rfl⟩ = 1 := rfl
    refine ⟨by rw [hc]; decide, ?_⟩
    rw [Codec.HasMaxPosRunLenFrom.eq_def]; dsimp only
    have h2 : (((deadCodec.child true).child m).child ()).messageSize ⟨.inl (), rfl⟩ = 1 := rfl
    rw [dite_eq_right (by rw [h2]; decide)]
    exact ⟨by rw [hc]; decide, fun _ => Nat.zero_le 1⟩

private theorem dead_budget : Codec.HasHonestBudget deadProto deadCodec 4 :=
  ⟨by simp only [deadCodec, rateBlocks]; decide, fun
    | true => ⟨by simp only [deadCodec, Codec.child, rateBlocks]; decide,
        fun _ => ⟨by simp only [deadCodec, Codec.child, rateBlocks]; decide,
          by simp only [deadCodec, Codec.child, rateBlocks]; decide, fun _ => trivial⟩⟩
    | false => ⟨by simp only [deadCodec, Codec.child, rateBlocks]; decide,
        fun e => Empty.elim e⟩⟩

/-- Branching tree with dead `P(0) = Empty` (`parse = none`) and `k = 1` specialization. -/
theorem ks_dead_branch_k_one (world : StatefulOracle unifSpec ambient) (Q : ℕ) :
    NARG.Verifier.knowledgeSoundnessWith
      (Verifier.duplexSpongeFiatShamir (rejectVerifier deadProto) deadCodec 1)
      (idealWorldWith (StmtIn := Unit) (U := UInt8) world).toStatefulOracle
      (publicQueryCounts (ι := PEmpty) (StmtIn := Unit) (U := UInt8))
      inputRel outputRel Q (unitDecoder deadProto)
      (d2sExtractor deadCodec
        ((rejectKnowledge (protocol := deadProto) world.impl).srExtractor
          (ambient := ambient)
          (WitOut := fun _ path => saltedFamily (fun _ => Unit) ⟨path, ()⟩)
          fun _ _ _ => some ()).toNARG)
      (0 + ((Q + verifierQueryBound UInt8 1 4 : ℕ) : ℝ≥0∞) ^ 2 /
          (Fintype.card UInt8 : ℝ≥0∞) ^ SpongeSize.C UInt8 +
          Q * deadBias.max + deadBias.total) :=
  Verifier.duplexSpongeFiatShamir_knowledgeSoundnessWith_of_sr_of_maxPosRunLen_le_one
    (StmtIn := Unit) deadProto deadCodec dead_maxPosRunLen_one le_rfl dead_budget deadBias 1
    (rejectVerifier deadProto) world (fun _ => False) inputRel outputRel
    (unitDecoder deadProto) _ Q 0 (reject_srKnowledgeSoundness world Q)

end DeadZeroBranch

/-! ## Case 5: Zero-length challenges (`V(0)`, `V(0) → V(0)`, `V(0) → V(1)`) without `hpos` -/

section ZeroChallenges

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
    SampleableType (challengeSpec plainRoles pzpProto c) :=
  match c with
  | ⟨.inr ⟨_, .inl _⟩, _⟩ => inferInstanceAs (SampleableType (W 0))

private instance (c : ChallengeNode plainRoles (saltedProtocol UInt8 1 pzpProto)) :
    SampleableType (challengeSpec plainRoles (saltedProtocol UInt8 1 pzpProto) c) :=
  match c with
  | ⟨.inl _, h⟩ => nomatch h
  | ⟨.inr ⟨_, .inr ⟨_, .inl _⟩⟩, _⟩ => inferInstanceAs (SampleableType (W 0))

private noncomputable instance : DecidableEq (ChallengeNode plainRoles pzpProto) :=
  Classical.decEq _

private noncomputable instance :
    DecidableEq (ChallengeNode plainRoles (saltedProtocol UInt8 1 pzpProto)) :=
  Classical.decEq _

private noncomputable def pzpBias : Codec.PathBias pzpProto pzpCodec where
  bound _ := 0
  allowances := [0]
  covers := fun _ => ⟨le_rfl, fun _ => trivial⟩
  decode_isBiased
    | ⟨.inr ⟨_, .inl _⟩, _⟩ => zero_tv_id pzpCodec _ Function.bijective_id

private theorem pzp_maxPosRunLen_zero : Codec.HasMaxPosRunLen pzpProto pzpCodec 0 := by
  unfold Codec.HasMaxPosRunLen
  simp only [Codec.HasMaxPosRunLenFrom, pzpCodec, Codec.child]
  exact ⟨Nat.zero_le 0, fun _ => ⟨Nat.zero_le 0, Nat.zero_le 0, fun _ => Nat.zero_le 0⟩⟩

private theorem pzp_budget : Codec.HasHonestBudget pzpProto pzpCodec 2 :=
  ⟨by simp only [pzpCodec, rateBlocks]; decide,
   fun _ => ⟨by simp only [pzpCodec, Codec.child, rateBlocks]; decide,
     by simp only [pzpCodec, Codec.child, rateBlocks]; decide, fun _ => trivial⟩⟩

/-- Standalone `P(1) → V(0) → P(1)` in KS without `hpos`, recovering budget `Q`. -/
theorem ks_pzp_zero (world : StatefulOracle unifSpec ambient) (Q : ℕ) :
    NARG.Verifier.knowledgeSoundnessWith
      (Verifier.duplexSpongeFiatShamir (rejectVerifier pzpProto) pzpCodec 1)
      (idealWorldWith (StmtIn := Unit) (U := UInt8) world).toStatefulOracle
      (publicQueryCounts (ι := PEmpty) (StmtIn := Unit) (U := UInt8))
      inputRel outputRel Q (unitDecoder pzpProto)
      (d2sExtractor pzpCodec
        ((rejectKnowledge (protocol := pzpProto) world.impl).srExtractor
          (ambient := ambient)
          (WitOut := fun _ path => saltedFamily (fun _ => Unit) ⟨path, ()⟩)
          fun _ _ _ => some ()).toNARG)
      (0 + ((Q + verifierQueryBound UInt8 1 2 : ℕ) : ℝ≥0∞) ^ 2 /
          (Fintype.card UInt8 : ℝ≥0∞) ^ SpongeSize.C UInt8 +
          Q * pzpBias.max + pzpBias.total) :=
  Verifier.duplexSpongeFiatShamir_knowledgeSoundnessWith_of_sr_of_maxPosRunLen_le_one
    (StmtIn := Unit) pzpProto pzpCodec pzp_maxPosRunLen_zero (Nat.zero_le 1) pzp_budget pzpBias 1
    (rejectVerifier pzpProto) world (fun _ => False) inputRel outputRel
    (unitDecoder pzpProto) _ Q 0 (reject_srKnowledgeSoundness world Q)

/-- `V(0) → V(0)` in KS without `hpos` (reuses `vvProto 0 0`). -/
theorem ks_vv_zero_zero (world : StatefulOracle unifSpec ambient) (Q : ℕ) :
    NARG.Verifier.knowledgeSoundnessWith
      (Verifier.duplexSpongeFiatShamir (rejectVerifier (vvProto 0 0)) (vvCodec 0 0) 1)
      (idealWorldWith (StmtIn := Unit) (U := UInt8) world).toStatefulOracle
      (publicQueryCounts (ι := PEmpty) (StmtIn := Unit) (U := UInt8))
      inputRel outputRel Q (unitDecoder (vvProto 0 0))
      (d2sExtractor (vvCodec 0 0)
        ((rejectKnowledge (protocol := vvProto 0 0) world.impl).srExtractor
          (ambient := ambient)
          (WitOut := fun _ path => saltedFamily (fun _ => Unit) ⟨path, ()⟩)
          fun _ _ _ => some ()).toNARG)
      (0 + ((Q + verifierQueryBound UInt8 1 0 : ℕ) : ℝ≥0∞) ^ 2 /
          (Fintype.card UInt8 : ℝ≥0∞) ^ SpongeSize.C UInt8 +
          Q * (vvBias 0 0).max + (vvBias 0 0).total) :=
  Verifier.duplexSpongeFiatShamir_knowledgeSoundnessWith_of_sr_of_maxPosRunLen_le_one
    (StmtIn := Unit) (vvProto 0 0) (vvCodec 0 0)
    (by simp [Codec.HasMaxPosRunLen, Codec.HasMaxPosRunLenFrom, vvCodec, Codec.child])
    (Nat.zero_le 1) ⟨by decide, by decide, trivial⟩ (vvBias 0 0) 1
    (rejectVerifier (vvProto 0 0)) world (fun _ => False) inputRel outputRel
    (unitDecoder (vvProto 0 0)) _ Q 0 (reject_srKnowledgeSoundness world Q)

/-- `V(0) → V(1)` in KS without `hpos`, using `k = 1` specialization for budget `Q`. -/
theorem ks_vv_zero_one (world : StatefulOracle unifSpec ambient) (Q : ℕ) :
    NARG.Verifier.knowledgeSoundnessWith
      (Verifier.duplexSpongeFiatShamir (rejectVerifier (vvProto 0 1)) (vvCodec 0 1) 1)
      (idealWorldWith (StmtIn := Unit) (U := UInt8) world).toStatefulOracle
      (publicQueryCounts (ι := PEmpty) (StmtIn := Unit) (U := UInt8))
      inputRel outputRel Q (unitDecoder (vvProto 0 1))
      (d2sExtractor (vvCodec 0 1)
        ((rejectKnowledge (protocol := vvProto 0 1) world.impl).srExtractor
          (ambient := ambient)
          (WitOut := fun _ path => saltedFamily (fun _ => Unit) ⟨path, ()⟩)
          fun _ _ _ => some ()).toNARG)
      (0 + ((Q + verifierQueryBound UInt8 1 1 : ℕ) : ℝ≥0∞) ^ 2 /
          (Fintype.card UInt8 : ℝ≥0∞) ^ SpongeSize.C UInt8 +
          Q * (vvBias 0 1).max + (vvBias 0 1).total) :=
  Verifier.duplexSpongeFiatShamir_knowledgeSoundnessWith_of_sr_of_maxPosRunLen_le_one
    (StmtIn := Unit) (vvProto 0 1) (vvCodec 0 1)
    (by simp [Codec.HasMaxPosRunLen, Codec.HasMaxPosRunLenFrom, vvCodec, Codec.child])
    le_rfl ⟨by decide, by decide, trivial⟩ (vvBias 0 1) 1
    (rejectVerifier (vvProto 0 1)) world (fun _ => False) inputRel outputRel
    (unitDecoder (vvProto 0 1)) _ Q 0 (reject_srKnowledgeSoundness world Q)

end ZeroChallenges

end Interactive.Tests.DuplexSpongeSoundnessSchedule
