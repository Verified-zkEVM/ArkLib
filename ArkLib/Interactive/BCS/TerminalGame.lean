/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import ArkLib.Interactive.BCS.OpeningGame

/-!
# Replay and opening selection in a backend game

After receiving the claims, the reduction decides whether to submit the selected batch to
the backend game. Either way, it runs the remaining prover actions.

## Main definitions

* `terminalPlan` handles the claims message and the remaining openings after publication.

## Main statements

* `terminalPlan_run` identifies the law of the submitted claims and final memory with a
  projection of the complete compiled interaction.

## Implementation notes

A failed replay suppresses the claim submitted to the game. The suffix still runs so that
the adversary produces the same final prover log even if replay rejects. On a successful
replay the challenger supplies uniform draws for the selected opening.

## References

* [Chiesa, A., and Yogev, E., *Building Cryptographic Proofs from Hash Functions*][ChiesaYogev2024],
  Lemma 24.3.2.

Parts of this file were produced with Claude (Anthropic) and Codex (OpenAI).
-/

@[expose] public section

namespace Interactive.BCS

open Interaction PFunctor FreeM Interaction.TwoParty.Lens OracleComp OracleSpec
open FunctionalCommitment

variable {ι : Type} {ambient : OracleSpec.{0, 0} ι} {p : OracleProtocolSpec}
  {S T Z : Type} {B : OracleBundle}

/-- Submit a selected batch only if the verifier can reproduce the decision on the
claimed answers and the claimed domains match the logged reads. -/
def terminalPlan (b : Backend ambient) (s : Schemes ambient p) (m : SlotSelection s b)
    (V : OracleVerifier p S T B .empty) (input : S × B.Data) (v : ViewTranscript p)
    (draw : Draw (terminal s v.path)) (P : OpeningStrategy ambient (terminal s v.path)) :
    OracleComp (unifSpec + ambient) b.slot.fc.sequentialBatch.OnlineOpenings := do
  let ⟨c, more⟩ ← P
  let draws : Draw (openings s v.path c) :=
    ⟨fun i => draw ⟨.inr ⟨c, i.val⟩, i.property⟩⟩
  match replay s V input v c with
  | some _ => selectBatch b s m v.path c draws more
  | none => pure ⟨0, Fin.elim0, runRemainder draws more⟩

/-- Once the claims are fixed, the selected game preserves the logged opening run. -/
private theorem openingPlan_run (b : Backend ambient) (s : Schemes ambient p)
    (m : SlotSelection s b)
    (v : ViewTranscript p) (c : Claims s v.path) (draws : Draw (openings s v.path c))
    (more : OpeningStrategy ambient (openings s v.path c)) (verdict : Option T)
    (w : StatefulOracle unifSpec ambient) (st : Memory w)
    (chal : b.slot.fc.sequentialBatch.ChallengeSampler)
    (hd : UniformDraw draws) (hc : ∀ qs, UniformDraw (chal qs))
    (g : OnlineAdversary.Claims b.slot.fc.sequentialBatch → Memory w → ProbComp Z) :
    (do
      let (cs, last) ← (simulateQ (logging w)
        ((match verdict with
          | some _ => selectBatch b s m v.path c draws more
          | none => pure ⟨0, Fin.elim0, runRemainder draws more⟩) >>= collectPlan b chal)).run st
      g cs last) =ᵈ
    simulatePlay w (openings s v.path c) draws st more (fun tr _ _ last =>
      g (if verdict.isSome then selectedClaims b s m v.path c tr else emptyClaims b) last) := by
  cases verdict with
  | none =>
    erw [LawfulMonad.pure_bind, collectPlan_empty, simulatePlay_ignore_cuts w _ draws st more
      (fun _ _ => g (emptyClaims b))]
    simp only [runRemainder, bind_assoc, LawfulMonad.pure_bind, simulateQ_bind,
      StateT.run_bind, simulateQ_pure, StateT.run_pure]
    exact .refl _
  | some out =>
    erw [collect_selectBatch b chal s m v.path c draws more, simulatePlay_ignore_cuts w _
      draws st more (fun tr _ => g (selectedClaims b s m v.path c tr))]
    rw [simulateQ_bind, StateT.run_bind, bind_assoc]
    refine EvalDistEq.bind (logged_run_eq_dist w _ more _ draws
      (selectedDraw_eq_dist b chal s m v.path c draws hd hc) st) fun ⟨⟨_, _, _⟩, _⟩ => ?_
    rw [simulateQ_pure, StateT.run_pure, LawfulMonad.pure_bind]

/-- The game sees the selected opening on successful replay and no claims on rejection.
In both cases it sees the same final world state and prover log as the complete run. -/
theorem terminalPlan_run (b : Backend ambient) (s : Schemes ambient p) (m : SlotSelection s b)
    (V : OracleVerifier p S T B .empty) (input : S × B.Data) (v : ViewTranscript p)
    (draw : Draw (terminal s v.path)) (P : OpeningStrategy ambient (terminal s v.path))
    (w : StatefulOracle unifSpec ambient) (mem : Memory w)
    (chal : b.slot.fc.sequentialBatch.ChallengeSampler)
    (hu : UniformDraw draw) (hc : ∀ qs, UniformDraw (chal qs))
    (g : OnlineAdversary.Claims b.slot.fc.sequentialBatch → Memory w → ProbComp Z) :
    (do
      let (cs, last) ← (simulateQ (logging w)
        (terminalPlan b s m V input v draw P >>= collectPlan b chal)).run mem
      g cs last) =ᵈ
    simulatePlay w (terminal s v.path) draw mem P (fun tr _ _ last =>
      g (if (replay s V input v tr.1).isSome then selectedClaims b s m v.path tr.1 tr.2
        else emptyClaims b) last) := by
  erw [terminalPlan, bind_assoc, simulateQ_bind, StateT.run_bind, bind_assoc,
    simulatePlay]
  refine EvalDistEq.bind (.refl _) fun ⟨⟨c, more⟩, st⟩ => ?_
  let draws : Draw (openings s v.path c) := ⟨fun i => draw ⟨.inr ⟨c, i.val⟩, i.property⟩⟩
  have hd : UniformDraw draws := fun i => hu ⟨.inr ⟨c, i.val⟩, i.property⟩
  exact openingPlan_run b s m v c draws more (replay s V input v c) w st chal hd hc g

end Interactive.BCS
