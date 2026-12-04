/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen, Yuxi Zheng, Michele Orrù
-/
module

public import ArkLib.Interactive.FiatShamir.DuplexSponge.ZeroKnowledge.ProgrammedSqueeze
public import ArkLib.Interactive.FiatShamir.DuplexSponge.Simulator
public import ArkLib.Interactive.FiatShamir.DuplexSponge.Compiler
public import VCVio.OracleComp.StatefulOracle.Stages

/-!
# Honest interactions

For a static schedule, `interact` runs the source prover against independently drawn
challenges and returns the full transcript. Under a stateless ambient world it is the
transcript law underlying the honest-verifier view (`honestVerifierView_ofStateless`).
-/

@[expose] public section

namespace Interactive.DuplexSponge.HonestInteraction

open Interaction PFunctor FreeM Interaction.TwoParty.Lens OracleComp OracleSpec

variable {ι : Type} {ambient : OracleSpec ι}

/-- Run the source prover against independently drawn challenges, executing every prover step
and its terminal computation, and return the full transcript. -/
def interact (impl : QueryImpl (unifSpec + ambient) ProbComp) :
    (protocol : Protocol) →
    {ProverOut : Transcript plainRoles protocol → Type} →
    Prover plainRoles (unifSpec + ambient) protocol ProverOut →
    (draw : (c : ChallengeNode plainRoles protocol) →
      ProbComp (challengeSpec plainRoles protocol c)) →
    ProbComp (Transcript plainRoles protocol)
  | .pure _, _, prover, _ => do
    let _ ← simulateQ impl prover
    pure ⟨⟩
  | .liftBind (.message _) rest, _, prover, draw => do
    let step ← simulateQ impl prover
    let tail ← interact impl (rest step.1) step.2
      fun c => draw ⟨.inr ⟨step.1, c.val⟩, c.property⟩
    pure ⟨step.1, tail⟩
  | .liftBind (.challenge _) rest, _, prover, draw => do
    let continuations ← simulateQ impl prover
    let challenge ← draw ⟨.inl (), rfl⟩
    let tail ← interact impl (rest ()) (continuations challenge)
      fun c => draw ⟨.inr ⟨(), c.val⟩, c.property⟩
    pure ⟨challenge, tail⟩

/-- The runner against the challenge sampler is the recursive interaction, followed by
any continuation of the transcript. -/
private theorem run_sampler_bind (impl : QueryImpl (unifSpec + ambient) ProbComp) {β : Type} :
    (protocol : Protocol) →
    {ProverOut : Transcript plainRoles protocol → Type} →
    (prover : Prover plainRoles (unifSpec + ambient) protocol ProverOut) →
    (draw : (c : ChallengeNode plainRoles protocol) →
      ProbComp (challengeSpec plainRoles protocol c)) →
    (g : Transcript plainRoles protocol → ProbComp β) →
    (Interaction.TwoParty.Lens.run protocol (prover.simulate impl)
      (sampler plainRoles protocol draw) >>= fun r => g r.1) =
      (interact impl protocol prover draw >>= g)
  | .pure u, _, prover, draw, g => by
    cases u
    rw [Interaction.TwoParty.Lens.run_pure, bind_assoc]
    simp only [interact, bind_assoc]
    refine bind_congr fun _ => ?_
    rfl
  | .liftBind (.message X) rest, _, prover, draw, g => by
    rw [run_sampler_sender (roles := plainRoles) rfl, Prover.simulate_node]
    change (Choice.map .focal .sender (fun _ next => Prover.simulate impl next) <$>
      simulateQ impl prover) >>= _ = _
    rw [bind_map_left]
    simp only [interact, bind_assoc, LawfulMonad.pure_bind]
    refine bind_congr fun v => ?_
    exact run_sampler_bind impl (rest v.1) v.2 _ fun tr => g ⟨v.1, tr⟩
  | .liftBind (.challenge C) rest, _, prover, draw, g => by
    rw [run_sampler_receiver (roles := plainRoles) rfl, Prover.simulate_node]
    change (Choice.map .focal .receiver (fun _ next => Prover.simulate impl next) <$>
      simulateQ impl prover) >>= _ = _
    rw [bind_map_left]
    simp only [interact, bind_assoc, LawfulMonad.pure_bind]
    refine bind_congr fun f => bind_congr fun x => ?_
    exact run_sampler_bind impl (rest ()) (f x) _ fun tr => g ⟨x, tr⟩

/-- Under a stateless ambient world, the honest-verifier view is the transcript of the
recursive interaction against uniform challenges, presented as a path and its view. -/
theorem honestVerifierView_ofStateless (ambImpl : QueryImpl ambient ProbComp)
    {protocol : Protocol} [∀ c, SampleableType (challengeSpec plainRoles protocol c)]
    {StmtIn : Type} {WitIn : StmtIn → Type} {StmtOut : Path protocol → Type}
    {ProverOut : Transcript plainRoles protocol → Type}
    (R : Interactive.Reduction ambient protocol StmtIn WitIn StmtOut ProverOut)
    (stmt : StmtIn) (wit : WitIn stmt) :
    R.honestVerifierView (StatefulOracle.ofStateless ambImpl) stmt wit =
      (fun tr => ⟨tr.path, toPlainView protocol tr⟩) <$>
        interact (QueryImpl.id' unifSpec + ambImpl) protocol (R.prover stmt wit)
          fun c => $ᵗ (challengeSpec plainRoles protocol c) := by
  unfold Interactive.Reduction.honestVerifierView
  refine (StatefulOracle.experiment_stateless_withImports (pure PUnit.unit) ambImpl
    uniformSampleImpl _).trans ?_
  rw [LawfulMonad.pure_bind, Interactive.Reduction.viewProgram, simulateQ_map,
    simulateQ_run_simulate_sampler]
  have himpl : (⟨fun q => simulateQ (QueryImpl.id' unifSpec + (ambImpl +
      (uniformSampleImpl (spec := challengeSpec plainRoles protocol))))
      (QueryImpl.proverWithCoins q)⟩ : QueryImpl (unifSpec + ambient) ProbComp) =
      QueryImpl.id' unifSpec + ambImpl := by
    ext (q | q) : 1
    · rfl
    · simp [QueryImpl.proverWithCoins, QueryImpl.restrictLeft_apply,
        QueryImpl.reassocRight_apply_inl_inr]
  have hdraw : (fun c => simulateQ (QueryImpl.id' unifSpec + (ambImpl +
      (uniformSampleImpl (spec := challengeSpec plainRoles protocol))))
      (QueryImpl.challengeWithCoins c)) =
      fun c => $ᵗ (challengeSpec plainRoles protocol c) := by
    funext c
    simp [QueryImpl.challengeWithCoins, QueryImpl.restrictRight_apply, uniformSampleImpl]
  rw [himpl, hdraw, map_eq_bind_pure_comp, map_eq_bind_pure_comp]
  exact run_sampler_bind (impl := QueryImpl.id' unifSpec + ambImpl) protocol
    (R.prover stmt wit) _
    (fun tr => (pure (⟨tr.path, toPlainView protocol tr⟩ : HonestVerifierView protocol) :
      ProbComp _))

end Interactive.DuplexSponge.HonestInteraction
