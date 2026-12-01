/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ArkLib Contributors
-/
import ArkLib.Interactive.FiatShamir.KnowledgeSoundness
import ArkLib.Interactive.Legacy.SRPlainExtractor
import ArkLib.Interactive.Legacy.SRReverse

/-! Acceptance examples for the legacy single-salt state-restoration bridge. -/

namespace Interactive.Legacy.Tests

open OracleComp OracleSpec ProtocolSpec PFunctor.FreeM
open scoped ENNReal

/-- A proof with a single Boolean challenge after the salt. -/
abbrev srExample : ProtocolSpec 1 := ⟨!v[.V_to_P], !v[Bool]⟩

private instance : ∀ i, Fintype (srExample.Message i) := fun i => by
  have hd := i.property
  rw [show i.val = 0 from Fin.fin_one_eq_zero _] at hd
  exact nomatch hd

private instance : ∀ i, Fintype (srExample.Challenge i) := fun i => by
  have h : i.val = 0 := Fin.fin_one_eq_zero _
  unfold ProtocolSpec.Challenge
  rw [h]
  exact inferInstanceAs (Fintype Bool)

private instance : ∀ i, Inhabited (srExample.Challenge i) := fun i => by
  have h : i.val = 0 := Fin.fin_one_eq_zero _
  unfold ProtocolSpec.Challenge
  rw [h]
  exact inferInstanceAs (Inhabited Bool)

private instance : ∀ i, SampleableType (srExample.Challenge i) := fun i => by
  have h : i.val = 0 := Fin.fin_one_eq_zero _
  unfold ProtocolSpec.Challenge
  rw [h]
  exact inferInstanceAs (SampleableType Bool)

private instance :
    ∀ node, SampleableType (challengeSpec plainSig (saltedProtocol Unit srExample) node) :=
  srChallengeSampleable Unit srExample

private def challenge : ChallengeNode plainSig (saltedProtocol Unit srExample) :=
  ⟨.inr ⟨(), .inl ⟨⟩⟩, rfl⟩

private abbrev ExampleSpec := unifSpec + ([]ₒ + keyedChallengeSpec Unit
  (saltedProtocol Unit srExample))

private def queries : OracleComp ExampleSpec Unit :=
  liftM (ExampleSpec.query (.inl 1)) >>= fun _ =>
    liftM (ExampleSpec.query (.inr (.inr ((), challenge)))) >>= fun _ =>
      pure ()

private theorem bounded : queries.IsQueryBoundP (srCounts Unit Unit srExample) 1 := by
  simp only [queries, isQueryBoundP_query_bind_iff, srCounts, isQueryBoundP_pure]
  simp

example : ¬ queries.IsQueryBoundP (srCounts Unit Unit srExample) 0 := by
  simp only [queries, isQueryBoundP_query_bind_iff, srCounts, isQueryBoundP_pure]
  simp only [not_false_eq_true, lt_self_iff_false, or_false, not_true_eq_false, reduceIte, or_self,
    implies_true, and_true, true_and, not_forall, exists_const_iff]
  exact ⟨(0 : Fin 2)⟩

private def prover :
    SRProver []ₒ Unit (saltedProtocol Unit srExample) (fun _ _ => Unit) :=
  (fun _ => ⟨(), ⟨(), ⟨(), ⟨⟩⟩⟩, ()⟩) <$> queries

example : (lowerSRProver prover).IsQueryBoundP
    (publicQuerySelector (_root_.Verifier.StateRestoration.isSrChallengeMove
      (StmtIn := Unit) (Salt := Unit) (pSpec := srExample) (oSpec := []ₒ))) 1 := by
  apply lowerSRProver_bound
  simpa only [prover, isQueryBoundP_map_iff] using bounded

private noncomputable instance : DecidableEq (ChallengeNode plainSig
    (saltedProtocol Unit srExample)) := Classical.decEq _

private def verifier : IP.Verifier Unit srExample :=
  ⟨fun _ _ => pure false⟩

private noncomputable instance legacyTableSampler :
    SampleableType (QueryImpl (srVerifierMessageOracle (Unit × Unit) srExample) Id) :=
  OracleReduction.sampleableTypeFSChallengeOracle

private noncomputable abbrev legacyTable :=
  OracleReduction.sampleFiatShamirChallengeTable (Unit × Unit) srExample

private theorem legacySoundness : _root_.Verifier.StateRestoration.soundnessQueryBounded
    legacyTable IP.emptyImpl ∅ {true} verifier
    (_root_.Verifier.StateRestoration.isSrChallengeMove (Salt := Unit)) 1 0 := by
  intro prover _
  rw [srLegacySoundnessExperiment]
  refine (prEvent_eq_zero_of_forall_mem_support _ _ ?_).le
  intro result hresult
  simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hresult
  obtain ⟨_, _, ⟨⟨x, _⟩, _, rfl⟩⟩ := hresult
  change ¬ _root_.Verifier.StateRestoration.soundnessFailureEvent (∅ : Set Unit) {true}
    (x.1, some false)
  simp [_root_.Verifier.StateRestoration.soundnessFailureEvent]

example : (embedSaltedVerifier Unit verifier).srSoundness srEmptyWorld
    (srCounts Unit Unit srExample) (legacyLang ∅) ((legacyLang {true}).const _) 1 0 :=
  srSoundness_of_legacy legacyTable (EvalDistEq.refl _) verifier ∅ {true} 1 0 legacySoundness

private def extractor :
    _root_.Extractor.StateRestoration []ₒ Unit Bool Unit srExample (Salt := Unit) :=
  fun _ _ _ _ _ _ => OptionT.mk (some <$> liftComp ($ᵗ Bool) (unifSpec + []ₒ))

private abbrev saltedTree := saltedProtocol Unit srExample

private def decoder (_ : Unit) : Extractor.OutputDecoder
    (l := plainSig) (s := Protocol.narg (Path saltedTree))
    (Out := fun _ => Unit) (Wout := fun _ => Unit)
    ((legacyRel IP.acceptRelation).const _) where
  claim _ _ := some true
  witness _ _ _ := some ()
  convert _ _ := id

/-- A single legacy extractor also supplies the uniform SR premise of the Fiat–Shamir theorem. -/
example (rel : Set (Unit × Unit)) (error : ℕ → ENNReal)
    (h : ∃ E : IP.SRExtractor Unit Unit srExample (Salt := Unit),
      ∀ Q (P : IP.SRProver Unit srExample (Salt := Unit)),
        P.IsQueryBoundP (publicQuerySelector
          (_root_.Verifier.StateRestoration.isSrChallengeMove (Salt := Unit) (oSpec := []ₒ))) Q →
          IP.srKnowledgeSoundnessFailureProb legacyTable rel verifier E P ≤ error Q) :
    NARG.Verifier.knowledgeSoundness (embedSaltedVerifier Unit verifier).fiatShamir
      (srEmptyWorld.prod (.cached _)) (srCounts Unit Unit srExample)
      (legacyRel rel) ((legacyRel IP.acceptRelation).const _) decoder error := by
  apply (Verifier.fiatShamir_knowledgeSoundness_iff_sr_uniform (s := saltedTree)
    (output := (legacyRel IP.acceptRelation).const _) (Out := fun _ => Unit)
    (Wout := fun _ => Unit) srEmptyWorld (embedSaltedVerifier Unit verifier)
    (srCounts Unit Unit srExample) (legacyRel rel) decoder error).mpr
  exact srKnowledgeSoundness_uniform_of_legacy legacyTable (EvalDistEq.refl _) verifier rel error h

private theorem legacyKnowledge :
    _root_.Verifier.StateRestoration.knowledgeSoundnessQueryBoundedWithExtractor
      legacyTable IP.emptyImpl Set.univ IP.acceptRelation verifier extractor
      (_root_.Verifier.StateRestoration.isSrChallengeMove (Salt := Unit)) 1 0 := by
  intro prover _
  rw [← IP.SRProver.toReduction_ofReduction prover]
  rw [← plainSRExtractor_toReduction extractor, srLegacyKnowledgeExperiment]
  refine (prEvent_eq_zero_of_forall_mem_support _ _ ?_).le
  intro result hresult
  simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hresult
  obtain ⟨_, _, ⟨⟨⟨x, _⟩, _⟩, _, w, _, rfl⟩⟩ := hresult
  change ¬ relationKSFailEvent (Set.univ : Set (Unit × Bool)) IP.acceptRelation
    (x.1, w, some false, ())
  simp [relationKSFailEvent_iff, IP.acceptRelation]

example :
    (embedSaltedVerifier Unit verifier).srKnowledgeSoundnessWith (Out := fun _ _ => Unit)
      srEmptyWorld (srCounts Unit Unit srExample) (legacyRel Set.univ)
      ((legacyRel IP.acceptRelation).const _) SROutcome.verdict
      (fun _ _ _ _ => some ()) (fun _ _ _ => id)
      (embedSRExtractor (plainSRExtractor extractor)) 1 0 := by
  apply srKnowledgeSoundnessWith_of_legacyPlain legacyTable (EvalDistEq.refl _)
  exact legacyKnowledge

example : (raiseSRProver (lowerSRProver prover)).IsQueryBoundP
    (srCounts Unit Unit srExample) 1 := by
  apply raiseSRProver_bound
  apply lowerSRProver_bound
  simpa only [prover, isQueryBoundP_map_iff] using bounded

example : _root_.Verifier.StateRestoration.soundnessQueryBounded
    legacyTable IP.emptyImpl ∅ {true} verifier
    (_root_.Verifier.StateRestoration.isSrChallengeMove (Salt := Unit)) 1 0 :=
  srSoundness_to_legacy legacyTable (EvalDistEq.refl _) verifier ∅ {true} 1 0
    (srSoundness_of_legacy legacyTable (EvalDistEq.refl _) verifier ∅ {true} 1 0 legacySoundness)

example : ∀ P : IP.SRProver Unit srExample (Salt := Unit),
    P.IsQueryBoundP (publicQuerySelector (_root_.Verifier.StateRestoration.isSrChallengeMove
      (pSpec := srExample) (StmtIn := Unit) (Salt := Unit) (oSpec := []ₒ))) 1 →
      IP.srKnowledgeSoundnessFailureProb legacyTable Set.univ verifier
        (plainSRExtractor extractor) P ≤ 0 :=
  srKnowledgeSoundnessWith_to_legacy legacyTable (EvalDistEq.refl _) verifier Set.univ
    (plainSRExtractor extractor) 1 0 (srKnowledgeSoundnessWith_of_legacyPlain
      legacyTable (EvalDistEq.refl _) verifier Set.univ extractor 1 0 legacyKnowledge)

/-- A Boolean challenge followed by a prover message with infinitely many possible values. -/
private abbrev natResponseSpec : ProtocolSpec 2 := ⟨!v[.V_to_P, .P_to_V], !v[Bool, Nat]⟩

private theorem natChallengeIndex (i : natResponseSpec.ChallengeIdx) : i.val = 0 := by
  have h : i.val = 0 ∨ i.val = 1 := by omega
  rcases h with h | h
  · exact h
  · have hd := i.property
    rw [h] at hd
    exact nomatch hd

private instance : ∀ i, SampleableType (natResponseSpec.Challenge i) := fun i => by
  unfold ProtocolSpec.Challenge
  rw [natChallengeIndex i]
  exact inferInstanceAs (SampleableType Bool)

private instance :
    ∀ node, SampleableType (challengeSpec plainSig (saltedProtocol Unit natResponseSpec) node) :=
  srChallengeSampleable Unit natResponseSpec

private noncomputable instance : DecidableEq (ChallengeNode plainSig
    (saltedProtocol Unit natResponseSpec)) := Classical.decEq _

private abbrev NatLegacySpec := srVerifierMessageOracle (Unit × Unit) natResponseSpec

private def natKey : NatLegacySpec.Domain :=
  ⟨⟨0, rfl⟩, ((), ()), fun i => i.val.elim0⟩

private instance : Subsingleton NatLegacySpec.Domain := by
  constructor
  rintro ⟨i, ⟨⟨⟩, ⟨⟩⟩, pre⟩ ⟨j, ⟨⟨⟩, ⟨⟩⟩, other⟩
  have hij : i = j := Subtype.ext ((natChallengeIndex i).trans (natChallengeIndex j).symm)
  subst j
  have hp : pre = other := by
    funext k
    have hk : k.val.val < i.val.val := k.val.isLt
    have hi := congrArg Fin.val (natChallengeIndex i)
    exact False.elim (by omega)
  cases hp
  rfl

private def natAnswerEquiv (q : NatLegacySpec.Domain) : Bool ≃ NatLegacySpec.Range q := by
  change Bool ≃ natResponseSpec.Challenge q.1
  unfold ProtocolSpec.Challenge
  rw [natChallengeIndex q.1]
  exact Equiv.refl Bool

private def natTableEquiv : Bool ≃ QueryImpl NatLegacySpec Id where
  toFun b := ⟨fun q => natAnswerEquiv q b⟩
  invFun t := (natAnswerEquiv natKey).symm (t natKey)
  left_inv b := (natAnswerEquiv natKey).symm_apply_apply b
  right_inv t := by
    apply QueryImpl.ext
    intro q
    rw [Subsingleton.elim q natKey]
    exact (natAnswerEquiv natKey).apply_symm_apply _

private instance natTableSampler : SampleableType (QueryImpl NatLegacySpec Id) :=
  SampleableType.ofEquiv natTableEquiv

private def natInitializer : ProbComp (QueryImpl NatLegacySpec Id) :=
  natTableEquiv <$> ($ᵗ Bool)

private def natVerifier : IP.Verifier Unit natResponseSpec :=
  ⟨fun _ _ => pure false⟩

private theorem natLegacySoundness : _root_.Verifier.StateRestoration.soundnessQueryBounded
    natInitializer IP.emptyImpl ∅ {true} natVerifier
    (_root_.Verifier.StateRestoration.isSrChallengeMove (Salt := Unit)) 1 0 := by
  intro prover _
  rw [srLegacySoundnessExperiment]
  refine (prEvent_eq_zero_of_forall_mem_support _ _ ?_).le
  intro result hresult
  simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hresult
  obtain ⟨_, _, ⟨⟨x, _⟩, _, rfl⟩⟩ := hresult
  change ¬ _root_.Verifier.StateRestoration.soundnessFailureEvent (∅ : Set Unit) {true}
    (x.1, some false)
  simp [_root_.Verifier.StateRestoration.soundnessFailureEvent]

example : (embedSaltedVerifier Unit natVerifier).srSoundness srEmptyWorld
    (srCounts Unit Unit natResponseSpec) (legacyLang ∅) ((legacyLang {true}).const _) 1 0 :=
  srSoundness_of_legacy natInitializer (EvalDistEq.refl _) natVerifier ∅ {true} 1 0
    natLegacySoundness

end Interactive.Legacy.Tests
