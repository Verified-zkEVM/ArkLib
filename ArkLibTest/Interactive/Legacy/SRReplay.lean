/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ArkLib Contributors
-/
import ArkLib.Interactive.Legacy.SRReverse
import VCVio.OracleComp.Constructions.SampleableType.Measure

/-! A final Boolean response can replay a challenge query in the single-salt game. -/

namespace Interactive.Legacy.ReplayTests

open OracleComp OracleSpec ProtocolSpec PFunctor.FreeM
open scoped ENNReal

/-- The verifier sends a Boolean challenge, and the prover responds with a Boolean. -/
abbrev replaySpec : ProtocolSpec 2 := ⟨!v[.V_to_P, .P_to_V], !v[Bool, Bool]⟩

/-- The only challenge node in the salted tree. -/
def replayChallenge : ChallengeNode plainSig (saltedProtocol Unit replaySpec) :=
  ⟨.inr ⟨(), .inl ⟨⟩⟩, rfl⟩

/-- Accept precisely when the prover copies the challenge. -/
def replayVerifier {S : Type} : IP.Verifier S replaySpec :=
  ⟨fun _ tr => pure (decide (Eq (α := Bool) (tr 0) (tr 1)))⟩

private abbrev LegacySpec := srVerifierMessageOracle (Unit × Unit) replaySpec

private def legacyKey : LegacySpec.Domain := ⟨⟨0, rfl⟩, ((), ()), fun i => i.val.elim0⟩

private instance : Unique LegacySpec.Domain where
  default := legacyKey
  uniq := by
    rintro ⟨⟨i, hi⟩, ⟨⟨⟩, ⟨⟩⟩, pre⟩
    obtain rfl : i = 0 := by
      fin_cases i
      · rfl
      · exact nomatch hi
    have hempty : pre = (fun j => j.val.elim0) := funext fun j => j.val.elim0
    cases hempty
    rfl

private instance : Finite LegacySpec.Domain := Finite.of_injective
  (fun _ => ()) (fun _ _ _ => Subsingleton.elim _ _)

private def tableFor (b : Bool) : QueryImpl LegacySpec Id :=
  ⟨fun q => cast (congrArg LegacySpec.Range (Subsingleton.elim legacyKey q)) b⟩

private theorem tableFor_apply (b : Bool) : tableFor b legacyKey = b := rfl

private def tableEquiv : Bool ≃ QueryImpl LegacySpec Id where
  toFun := tableFor
  invFun table := table legacyKey
  left_inv := tableFor_apply
  right_inv table := by
    ext q
    obtain rfl : q = legacyKey := Subsingleton.elim _ _
    rfl

private instance : SampleableType (QueryImpl LegacySpec Id) :=
  SampleableType.ofEquiv tableEquiv

private def init : ProbComp (QueryImpl LegacySpec Id) := tableFor <$> ($ᵗ Bool)

private theorem init_uniform : init =ᵈ ($ᵗ (QueryImpl LegacySpec Id)) :=
  SampleableType.map_uniformSample_evalDistEq_of_bijective tableEquiv.bijective

private abbrev Tree := saltedProtocol Unit replaySpec
private abbrev NativeSpec := keyedChallengeSpec Unit Tree

private noncomputable instance : DecidableEq (ChallengeNode plainSig Tree) := Classical.decEq _

private instance (node : ChallengeNode plainSig Tree) :
    SampleableType (challengeSpec plainSig Tree node) := by
  have h : node = replayChallenge := by
    have h := (srKeyEquiv Unit Unit replaySpec).injective
      (Subsingleton.elim (srKeyEquiv Unit Unit replaySpec ((), node))
        (srKeyEquiv Unit Unit replaySpec ((), replayChallenge)))
    exact congrArg Prod.snd h
  subst node
  exact inferInstanceAs (SampleableType Bool)

private abbrev MoveSpec := unifSpec + ([]ₒ + LegacySpec)

private abbrev legacyMoves :=
  _root_.Verifier.StateRestoration.isSrChallengeMove
    (StmtIn := Unit) (Salt := Unit) (pSpec := replaySpec) (oSpec := []ₒ)

private abbrev moves : MoveSpec.Domain → Prop := publicQuerySelector legacyMoves

private abbrev event :=
  _root_.Verifier.StateRestoration.soundnessFailureEvent (∅ : Set Unit) ({true} : Set Bool)

private theorem pure_outcome_failure (b : Bool) (a : (Unit × Unit) × replaySpec.Messages) :
    event (a.1.1,
      (replayVerifier.verify a.1.1 (a.2.transcriptOfTable a.1 (tableFor b))).run.runEmpty) ↔
      Eq (α := Bool) b (a.2 ⟨1, rfl⟩) := by
  have h₀ := MessagesUpTo.transcriptOfTable_challenge (k := Fin.last 2) a.2 a.1 (tableFor b)
    (0 : Fin 2) (rfl : replaySpec.dir (0 : Fin 2) = .V_to_P)
  have h₁ := MessagesUpTo.transcriptOfTable_message (k := Fin.last 2) a.2 a.1 (tableFor b)
    (1 : Fin 2) (rfl : replaySpec.dir (1 : Fin 2) = .P_to_V)
  have h₀' : (a.2.transcriptOfTable a.1 (tableFor b)) (0 : Fin 2) = b := h₀.trans rfl
  change event (a.1.1, some (decide (Eq (α := Bool)
    ((a.2.transcriptOfTable a.1 (tableFor b)) 0)
    ((a.2.transcriptOfTable a.1 (tableFor b)) 1)))) ↔ _
  erw [h₀']
  unfold Messages.transcriptOfTable
  erw [h₁]
  simp only [_root_.Verifier.StateRestoration.soundnessFailureEvent, Set.mem_singleton_iff,
    Set.notMem_empty, not_false_eq_true, and_true, decide_eq_true_eq]
  rfl

private def reply (a : (Unit × Unit) × replaySpec.Messages) : Bool := a.2 ⟨1, rfl⟩

private noncomputable abbrev legacyFailure (P : IP.SRProver Unit replaySpec (Salt := Unit)) :=
  _root_.Verifier.StateRestoration.soundnessFailureProb init IP.emptyImpl ∅ {true} replayVerifier P

private theorem legacyFailure_eq (P : IP.SRProver Unit replaySpec (Salt := Unit)) :
    legacyFailure P = Pr{let b ← $ᵗ Bool; let a ← simulateQ (srFixedTableImpl (tableFor b)) P}[
      b = reply a] := by
  unfold legacyFailure _root_.Verifier.StateRestoration.soundnessFailureProb
  rw [srLegacySoundnessExperiment]
  simp only [init, bind_map_left, prEvent_norm]
  exact prEvent_bind_congr_of_forall _ _ _ _ _ fun b =>
    prEvent_congr _ _ _ (pure_outcome_failure b)

private theorem table_irrel_without_moves (P : IP.SRProver Unit replaySpec (Salt := Unit))
    (hP : P.IsQueryBoundP moves 0) (b : Bool) :
    simulateQ (srFixedTableImpl (tableFor b)) P =
      simulateQ (srFixedTableImpl (tableFor false)) P := by
  have hNoMoves : P.IsQueryBoundP (fun q => ¬ ¬ moves q) 0 := by simpa only [not_not] using hP
  apply ((isQueryBoundP_zero_iff P (fun q => ¬ moves q)).mp hNoMoves).simulateQ_eq_of_query_eq
  rintro (q | q | q) h
  · rfl
  · exact q.elim
  · exact (h True.intro).elim

private theorem guess_probability (b : Bool) : Pr{let x ← $ᵗ Bool}[x = b] = 1 / 2 := by
  rw [SampleableType.prEvent_uniformSample_eq_singleton]
  simp

private theorem legacyFailure_zero (P : IP.SRProver Unit replaySpec (Salt := Unit))
    (hP : P.IsQueryBoundP moves 0) : legacyFailure P = 1 / 2 := by
  rw [legacyFailure_eq]
  let run := simulateQ (srFixedTableImpl (tableFor false)) P
  calc
    _ = Pr{let b ← $ᵗ Bool; let a ← run}[b = reply a] := by
      apply prEvent_bind_congr_of_forall
      intro b
      rw [table_irrel_without_moves P hP b]
    _ = Pr{let a ← run; let b ← $ᵗ Bool}[b = reply a] := prEvent_bind_map_swap _ _ _
    _ = Pr{let _ ← run; let b ← $ᵗ Bool}[b = false] := by
      apply prEvent_bind_congr_of_forall
      intro a
      rw [guess_probability, guess_probability]
    _ = 1 / 2 := (OracleComp.prEvent_bind_const _ _).trans (guess_probability false)

private theorem messageIdx_eq (i : replaySpec.MessageIdx) : i = ⟨1, rfl⟩ := by
  obtain ⟨j, hj⟩ := i
  apply Subtype.ext
  fin_cases j
  · exact nomatch hj
  · rfl

private def withReply (b : Bool) : (Unit × Unit) × replaySpec.Messages :=
  (((), ()), fun i => cast (congrArg replaySpec.Message (messageIdx_eq i).symm) b)

private def guess : IP.SRProver Unit replaySpec (Salt := Unit) := pure (withReply false)

private def replay : IP.SRProver Unit replaySpec (Salt := Unit) :=
  withReply <$> (liftM (MoveSpec.query (.inr (.inr legacyKey))) : OracleComp MoveSpec Bool)

private theorem guess_bounded : guess.IsQueryBoundP moves 0 := isQueryBoundP_pure _ _ _

private theorem replay_bounded : replay.IsQueryBoundP moves 1 := by
  rw [replay, isQueryBoundP_map_iff]
  erw [isQueryBoundP_query_iff]
  exact fun _ => Nat.one_pos

private theorem legacyFailure_replay : legacyFailure replay = 1 := by
  rw [legacyFailure_eq]
  calc
    _ = Pr{let b ← $ᵗ Bool; let _ ← (pure b : ProbComp Bool)}[True] := by
      apply prEvent_bind_congr_of_forall
      intro b
      unfold replay
      rw [simulateQ_map]
      erw [simulateQ_spec_query]
      change Pr{let a ← withReply <$> (pure b : ProbComp Bool)}[b = reply a] =
        Pr{let _ ← (pure b : ProbComp Bool)}[True]
      rw [LawfulApplicative.map_pure, prEvent_pure, prEvent_pure]
      simp only [reply, withReply, cast_eq, ite_true]
    _ = Pr{let _ ← $ᵗ Bool}[True] := by simp only [prEvent_norm]
    _ = _ := prEvent_eq_one_of_forall_mem_support _ _ (fun _ _ => trivial)

private theorem legacyBoundZero : _root_.Verifier.StateRestoration.soundnessQueryBounded
    init IP.emptyImpl ∅ {true} replayVerifier legacyMoves 0 (1 / 2) := by
  intro P hP
  exact (legacyFailure_zero P hP).le

private theorem legacyBoundOne : _root_.Verifier.StateRestoration.soundnessQueryBounded
    init IP.emptyImpl ∅ {true} replayVerifier legacyMoves 1 1 := by
  intro P _
  exact prEvent_le_one _

/-- A zero-move prover succeeds with probability at most one half. -/
example : (embedSaltedVerifier Unit (replayVerifier (S := Unit))).srSoundness srEmptyWorld
    (srCounts Unit Unit replaySpec) (legacyLang ∅) ((legacyLang {true}).const _) 0 (1 / 2) :=
  srSoundness_of_legacy init init_uniform replayVerifier ∅ {true} 0 (1 / 2) legacyBoundZero

/-- The one-move bound is one. -/
example : (embedSaltedVerifier Unit (replayVerifier (S := Unit))).srSoundness srEmptyWorld
    (srCounts Unit Unit replaySpec) (legacyLang ∅) ((legacyLang {true}).const _) 1 1 :=
  srSoundness_of_legacy init init_uniform replayVerifier ∅ {true} 1 1 legacyBoundOne

private abbrev ReplayProver := SRProver []ₒ Unit Tree (fun _ _ => Unit)

private noncomputable abbrev nativeFailure (adv : ReplayProver) :=
  Pr{let obs ← (experiment (srEmptyWorld.prod (.cached NativeSpec))
    (srGame (embedSaltedVerifier Unit replayVerifier) adv))}[event (obs.stmt, obs.verdict)]

/-- The prover who guesses `false` attains the zero-move bound. -/
example : ∃ adv : ReplayProver, adv.IsQueryBoundP (srCounts Unit Unit replaySpec) 0 ∧
    nativeFailure adv = 1 / 2 := by
  refine ⟨raiseSRProver guess, raiseSRProver_bound guess guess_bounded, ?_⟩
  unfold nativeFailure
  rw [srSoundnessFailure_eq_legacy init init_uniform, lowerSRProver_raiseSRProver]
  exact legacyFailure_zero guess guess_bounded

/-- Querying the challenge and sending its answer attains the one-move bound. -/
example : ∃ adv : ReplayProver, adv.IsQueryBoundP (srCounts Unit Unit replaySpec) 1 ∧
    nativeFailure adv = 1 := by
  refine ⟨raiseSRProver replay, raiseSRProver_bound replay replay_bounded, ?_⟩
  unfold nativeFailure
  rw [srSoundnessFailure_eq_legacy init init_uniform, lowerSRProver_raiseSRProver]
  exact legacyFailure_replay

end Interactive.Legacy.ReplayTests
