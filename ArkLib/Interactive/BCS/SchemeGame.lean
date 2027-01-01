/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import ArkLib.Interactive.BCS.Execution
public import ArkLib.Interactive.BCS.SelectedCheck
public import ArkLib.Interactive.BCS.OpeningPhaseGame

/-!
# From extraction failure in a compiled run to a win in the extraction game

## Main statements

* `extractionFailure_le_advantage` bounds the joint probability of acceptance and
  extraction failure at a given label.

## Implementation notes

After fixing the label, run the prover once. Until verification, both experiments see the
same transcript, checkpoints and final log. The comparison of verdicts is one-sided because
the compiled verifier requires the openings at all other oracle nodes on the path to pass.

## References

* [Chiesa, A., and Yogev, E., *Building Cryptographic Proofs from Hash Functions*][ChiesaYogev2024],
  Lemma 24.3.2.

Parts of this file were produced with Claude (Anthropic) and Codex (OpenAI).
-/

@[expose] public section

namespace Interactive.BCS

open Interaction PFunctor FreeM Interaction.TwoParty.Lens OracleComp OracleSpec
open FunctionalCommitment
open scoped ENNReal

variable {ι : Type} {ambient : OracleSpec.{0, 0} ι} {p : OracleProtocolSpec}
  {S T : Type} {B : OracleBundle} {A Z : Type}

/-- Compare continuations of the same simulated play after erasing the prover's output. -/
private theorem simulatePlay_le (w : StatefulOracle unifSpec ambient)
    (e : A → Prop) (win : Z → Prop) :
    (q : ProtocolSpec) → {F : Transcript q → Type} → (draw : Draw q) → (mem : Memory w) →
    (P : ProverStrategy (unifSpec + ambient) q F) →
    (f : Transcript q → (ℕ → QueryLog ambient) → Memory w → ProbComp A) →
    (g : Transcript q → (ℕ → QueryLog ambient) → Memory w → ProbComp Z) →
    (∀ tr cuts last, Pr{let y ← f tr cuts last}[e y] ≤ Pr{let z ← g tr cuts last}[win z]) →
    Pr{let y ← simulatePlay w q draw mem P (fun tr _ => f tr)}[e y] ≤
      Pr{let z ← (simulatePlay w q draw mem (Strategy.mapOutput (fun _ _ => PUnit.unit) P)
        (fun tr _ => g tr))}[win z]
  | .pure ⟨⟩, _, _, _, _, f, g, h => by
    erw [simulatePlay, simulatePlay, Strategy.mapOutput, PureEnd.mapOutput, simulateQ_map,
      StateT.run_map, bind_map_left]
    exact prEvent_bind_mono_of_forall_le _ _ _ _ _ fun _ => h _ _ _
  | .liftBind (.message X) next, _, draw, mem, P, f, g, h => by
    erw [simulatePlay, simulatePlay, Strategy.mapOutput, PureEnd.mapOutput, simulateQ_map,
      StateT.run_map, bind_map_left]
    refine prEvent_bind_mono_of_forall_le _ _ _ _ _ fun ⟨⟨x, tail⟩, st⟩ => ?_
    exact simulatePlay_le w e win (next x) _ st tail
      (fun tr cuts => f ⟨x, tr⟩ (Nat.casesOn · st.2 cuts))
      (fun tr cuts => g ⟨x, tr⟩ (Nat.casesOn · st.2 cuts)) (fun _ _ _ => h _ _ _)
  | .liftBind (.challenge X) next, _, draw, mem, P, f, g, h => by
    erw [simulatePlay, simulatePlay, Strategy.mapOutput, PureEnd.mapOutput, simulateQ_map,
      StateT.run_map, bind_map_left]
    refine prEvent_bind_mono_of_forall_le _ _ _ _ _ fun ⟨more, st⟩ => ?_
    refine prEvent_bind_mono_of_forall_le _ _ _ _ _ fun x => ?_
    exact simulatePlay_le w e win (next ()) _ st (more x)
      (fun tr => f ⟨x, tr⟩) (fun tr => g ⟨x, tr⟩) (fun _ _ _ => h _ _ _)

variable (s : Schemes ambient p) (d : Budgets s) (world : StatefulOracle unifSpec ambient)
  {O : Transcript (protocol s) → Type} (V : OracleVerifier p S T B .empty)
  [sampleable : ∀ c, SampleableType (challengeSpec plainRoles (protocol s) c)]
  (adv : AdaptiveProver ambient (S × B.Data) (protocol s) O)
  (b : OracleScheme ambient) (m : NodeSelection s b)
  (chal : b.scheme.fc.sequentialBatch.ChallengeSampler)

/-- After the prover stops, the oracle scheme checks only the projected claim, if any. -/
private def projectedCheck (input : S × B.Data) (tr : Transcript (protocol s))
    (cuts : ℕ → QueryLog ambient) (last : Memory world) :
    ProbComp b.scheme.fc.sequentialBatch.OnlineExtractionTranscript :=
  let z := parse s (openingPhase s) tr
  runChecks b world (if (replay s V input z.1 z.2.2.1).isSome then
    selectedClaims b s m z.1.path z.2.2.1 z.2.2.2 else emptyClaims b)
    last (selectedPoints b s m z.1 z.2.1 cuts)

/-- The game collects the claims without any additional publications. -/
private theorem play_eq (pp : b.scheme.fc.sequentialBatch.PP) :
    OnlineAdversary.play _ chal (adversary s V adv b m) pp =
      (adversary s V adv b m pp >>= fun plan => liftCompLeft (collectClaims b chal plan)) := by
  unfold OnlineAdversary.play
  refine bind_congr fun plan => ?_
  simp only [collectClaims, liftCompLeft, liftComp_bind, liftComp_pure]

/-- The extraction game checks the projected claim from the compiled interaction. -/
private theorem oracleScheme_run (setup : b.scheme.fc.setup = pure b.scheme.pp)
    (hc : ∀ qs, IsUniformDraw (chal qs)) :
    runGame world.init world.impl (b.scheme.fc.sequentialBatch.onlineExtractionGame chal
      (adversary s V adv b m)) =ᵈ (do
        let (input, state, mem) ← choose s world adv
        simulatePlay world (protocol s) (challengeQueryImpl plainRoles _) mem
          (Strategy.mapOutput (fun _ _ => PUnit.unit) (adv.prover input state))
          (fun tr _ => projectedCheck s world V b m input tr)) := by
  have hs : b.scheme.fc.sequentialBatch.setup = pure b.scheme.pp := setup
  erw [runGame_eq, onlineExtractionGame, hs, LawfulMonad.pure_bind, choose]
  conv_rhs => rw [bind_assoc]
  refine EvalDistEq.bind_right _ fun st => ?_
  erw [OnlineAdversary.afterSetup, simulateQ_bind, StateT.run'_bind', play_eq]
  let action := adversary s V adv b m b.scheme.pp >>= fun plan =>
    liftCompLeft (extraSpec := b.scheme.fc.sequentialBatch.Cm →ₒ Unit) (collectClaims b chal plan)
  refine EvalDistEq.trans (EvalDistEq.refl (markedRun b world action (st, [])
    (runChecks b world))) ?_
  unfold action adversary
  erw [bind_assoc, markedRun_lift]
  conv_rhs => rw [bind_assoc]
  refine EvalDistEq.bind_right _ fun ⟨⟨input, state⟩, mem⟩ => ?_
  rw [LawfulMonad.pure_bind]
  exact runPublished b world s m (openingPhase s) (challengeQueryImpl plainRoles (protocol s))
    (fun i => ⟨sampleable i, rfl⟩)
    (Strategy.mapOutput (fun _ _ => PUnit.unit) (adv.prover input state)) mem
    (gameOpenings b s m V input) (collectClaims b chal)
    (fun v tr => if (replay s V input v tr.1).isSome then
      selectedClaims b s m v.path tr.1 tr.2 else emptyClaims b)
    (fun v draw P st hu => gameOpenings_run b s m V input v draw P world st chal hu hc)
    (runChecks b world)

variable (C : ExtractionGames s d) (j : C.J)

/-- Test the selected label after the compiled verifier has returned its verdict. -/
private def failureAt (tr : Transcript (protocol s)) (cuts : ℕ → QueryLog ambient)
    (last : QueryLog ambient) (y : Option T) : Prop :=
  let z := parse s (openingPhase s) tr
  y.isSome ∧ ExtractionFailure s d (fun i => C.label i = j) z.1 z.2.1 z.2.2.1 cuts last

omit sampleable in
/-- Compare the two verdicts after conditioning on the complete prover run. -/
private theorem verdict_le (stable : Stable world (C.game j)) (input : S × B.Data)
    (tr : Transcript (protocol s)) (cuts : ℕ → QueryLog ambient) (last : Memory world) :
    Pr{let y ← (simulateQ world.impl ((verifier s V).verify input tr).run).run' last.1}[
      failureAt s d C j tr cuts last.2 y] ≤
    Pr{let z ← projectedCheck s world V (C.game j) (C.mark j) input tr cuts last}[
      Wins (C.budget j).ext z] := by
  rw [verify_eq]
  unfold failureAt projectedCheck
  generalize parse s (openingPhase s) tr = z
  obtain ⟨v, cm, ⟨c, proof⟩⟩ := z
  dsimp only
  cases replay s V input v c with
  | none => simp
  | some y =>
    by_cases hf : ExtractionFailure s d (fun i => C.label i = j) v cm c cuts last.2
    · refine le_trans ?_ (openVerifier_le s d world C j stable v cm c proof cuts last hf)
      dsimp only
      rw [← map_eq_pure_bind, simulateQ_map]
      simp [StateT.run'_eq, StateT.run_map, hf]
    · simp [hf]

/-- The probability of acceptance and extraction failure at a given label is at most the
win probability in the selected game. Stability lets us omit earlier verifier calls. -/
theorem extractionFailure_le_advantage
    [∀ q c, SampleableType
      (challengeSpec plainRoles ((C.game j).scheme.fc.sequentialBatch.openProtocolSpec q) c)]
    (setup : (C.game j).scheme.fc.setup = pure (C.game j).scheme.pp)
    (stable : Stable world (C.game j)) :
    Pr{let z ← traceRun s world V adv}[AcceptedExtractionFailure s d (fun i => C.label i = j) z] ≤
      (C.game j).scheme.fc.sequentialBatch.onlineExtractionAdvantage world.init world.impl
        (ChallengeSampler.uniform _) (C.budget j).ext
        (adversary s V adv (C.game j) (C.mark j)) := by
  have h := traceRun_bind s world V adv (fun _ tr _ cuts last y =>
    pure (failureAt s d C j tr cuts last y))
  rw [← map_eq_pure_bind] at h
  rw [onlineExtractionAdvantage, (oracleScheme_run s world V adv (C.game j) (C.mark j)
    (ChallengeSampler.uniform _) setup (fun qs i => ⟨inferInstance, rfl⟩)).prEvent_eq]
  erw [← prEvent_map (traceRun s world V adv)
    (AcceptedExtractionFailure s d (fun i => C.label i = j)) id]
  erw [h]
  refine prEvent_bind_mono_of_forall_le _ _ _ _ _ fun ⟨input, state, mem⟩ => ?_
  refine simulatePlay_le world id _ _ _ mem (adv.prover input state)
    (fun tr cuts last => do
      let y ← (simulateQ world.impl ((verifier s V).verify input tr).run).run' last.1
      pure (failureAt s d C j tr cuts last.2 y))
    (projectedCheck s world V (C.game j) (C.mark j) input) ?_
  intro tr cuts last
  rw [← map_eq_pure_bind, prEvent_map]
  exact verdict_le s d world V C j stable input tr cuts last

end Interactive.BCS
