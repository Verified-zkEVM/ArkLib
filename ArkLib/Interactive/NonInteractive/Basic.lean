/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ArkLib Contributors
-/
module

public import ArkLib.Interactive.Security.Model

/-!
# Non-interactive reductions

The prover sends one proof and the verifier decides after receiving it. The verifier's output
type can depend on the proof. With a unit output statement, the verifier only accepts or rejects,
as in the non-interactive arguments of [CO25, Section 3.4] and [ChiesaYogev2024, Section 7.1].
-/

@[expose] public section

namespace Interactive

open PFunctor FreeM Interaction.TwoParty.Lens OracleComp OracleSpec Oracle

/-- The protocol with one prover message of type `ProofType`. -/
@[reducible]
def Protocol.narg (ProofType : Type) : Protocol := .message ProofType fun _ => .done

/-- Identify a path of the one-message protocol with the proof it carries. -/
def Protocol.narg.pathEquiv {ProofType : Type} : Path (Protocol.narg ProofType) ≃ ProofType where
  toFun path := path.1
  invFun proof := ⟨proof, ()⟩
  left_inv := by rintro ⟨proof, ⟨⟩⟩; rfl
  right_inv _ := rfl

/-- The one-message protocol has no nodes at which to draw a challenge. -/
instance Protocol.narg.isEmpty_challengeNode {ProofType : Type} :
    IsEmpty (ChallengeNode plainRoles (Protocol.narg ProofType)) where
  false
    | ⟨.inl _, h⟩ => nomatch h
    | ⟨.inr ⟨_, n⟩, _⟩ => n.elim

/-- Challenge-node equality is decidable because the one-message protocol has no challenge nodes. -/
instance Protocol.narg.decidableEq_challengeNode {ProofType : Type} :
    DecidableEq (ChallengeNode plainRoles (Protocol.narg ProofType)) :=
  fun q => isEmptyElim q

/-- Each challenge type of the one-message protocol is sampleable because there are no challenge
nodes. -/
instance Protocol.narg.sampleableChallenge {ProofType : Type}
    (q : ChallengeNode plainRoles (Protocol.narg ProofType)) :
    SampleableType (challengeSpec plainRoles (Protocol.narg ProofType) q) :=
  isEmptyElim q

/-- Adding an unused challenge oracle with a deterministic initial state preserves the experiment
of a program that queries only the private coins and the world oracle. -/
theorem Protocol.narg.experiment_prod {ι ProofType α : Type} {ambient : OracleSpec ι}
    (world : StatefulOracle unifSpec ambient)
    (challenges : StatefulOracle unifSpec (challengeSpec plainRoles (Protocol.narg ProofType)))
    (initial : challenges.State) (hinit : challenges.init = pure initial)
    (program : OracleComp (unifSpec + ambient) α) :
    (world.prod challenges).experiment (simulateQ QueryImpl.proverWithCoins program) =
      world.experiment program := by
  have initProd : (world.prod challenges).init = (do
      let state ← world.init
      pure (state, initial)) := by
    change (do let state ← world.init; let aux ← challenges.init; pure (state, aux)) = _
    rw [hinit]
    simp only [LawfulMonad.pure_bind]
  unfold StatefulOracle.experiment StatefulOracle.runGame
  rw [initProd, bind_assoc]
  refine bind_congr fun state => ?_
  erw [LawfulMonad.pure_bind]
  rw [← QueryImpl.simulateQ_compose]
  refine run'_simulateQ_eq_of_query_map_eq (m := ProbComp)
    (σ₁ := world.State × challenges.State) (σ₂ := world.State) _ _ Prod.fst ?_
      program (state, initial)
  rintro (q | q) ⟨st, cache⟩ <;>
    simp only [QueryImpl.apply_compose, QueryImpl.proverWithCoins, QueryImpl.restrictLeft_apply,
      QueryImpl.reassocRight]
  · change Prod.map id Prod.fst <$> ((fun a => (a, (st, cache))) <$>
      (liftM (unifSpec.query q) : ProbComp _)) = _
    simp [Functor.map_map, QueryImpl.liftTarget_apply, StateT.liftM_def]
  · let spec := unifSpec + (ambient + challengeSpec plainRoles (Protocol.narg ProofType))
    let impl := (world.prod challenges).withImports.impl
    change (Prod.map id Prod.fst <$>
      (simulateQ impl (liftM (spec.query (.inr (.inl q))))).run (st, cache)) = _
    rw [simulateQ_spec_query impl (.inr (.inl q))]
    change Prod.map id Prod.fst <$> (Prod.map id (·, cache) <$>
      (world.impl q).run st) = (world.impl q).run st
    rw [Functor.map_map]
    exact LawfulFunctor.id_map _

/-- The cached and fresh modes agree on every program in the one-message protocol's interface.
Programs in this interface have no challenge keys to query. -/
theorem Protocol.narg.experiment_cached_eq_fresh
    {ι ProofType α : Type} {ambient : OracleSpec ι} (world : StatefulOracle unifSpec ambient)
    (program : OracleComp (unifSpec + (ambient + challengeSpec plainRoles (narg ProofType))) α) :
    (world.prod (.cached _)).experiment program = (world.prod (.fresh _)).experiment program := by
  let erase : QueryImpl (unifSpec + (ambient + challengeSpec plainRoles (narg ProofType)))
      (OracleComp (unifSpec + ambient)) :=
    ⟨fun
      | .inl q => liftM ((unifSpec + ambient).query (.inl q))
      | .inr (.inl q) => liftM ((unifSpec + ambient).query (.inr q))
      | .inr (.inr q) => isEmptyElim q⟩
  have routed : simulateQ QueryImpl.proverWithCoins (simulateQ erase program) = program := by
    conv_rhs => rw [← simulateQ_id' program]
    apply QueryImpl.simulateQ_simulateQ_eq_of_apply
    rintro (q | q | q)
    · exact simulateQ_spec_query (QueryImpl.proverWithCoins (ambient := ambient)) (Sum.inl q)
    · exact simulateQ_spec_query (QueryImpl.proverWithCoins (ambient := ambient)) (Sum.inr q)
    · exact isEmptyElim q
  rw [← routed, experiment_prod world (.cached _)
      (∅ : (challengeSpec plainRoles (narg ProofType)).QueryCache) rfl,
    experiment_prod world (.fresh _) PUnit.unit rfl]

namespace NARG

/-- A non-interactive verifier over `ambient`. Its output statement type may depend on the
proof it receives. -/
abbrev Verifier {ι : Type} (ambient : OracleSpec ι) (StmtIn ProofType : Type)
    (StmtOut : ProofType → Type) :=
  Interactive.Verifier ambient (Protocol.narg ProofType) StmtIn
    (fun path => StmtOut (Protocol.narg.pathEquiv path))

/-- A reduction in which the honest prover uses private coins and `ambient` to send one proof.
The verifier's output statement and the prover's local output may depend on the proof. A unit
output statement makes the verifier's verdict an accept-or-reject decision. -/
abbrev Reduction {ι : Type} (ambient : OracleSpec ι) (StmtIn : Type)
    (WitIn : StmtIn → Type) (ProofType : Type) (StmtOut : ProofType → Type)
    (ProverOut : Generic.Transcript plainRoles (Protocol.narg ProofType) → Type) :=
  Interactive.Reduction ambient (Protocol.narg ProofType) StmtIn WitIn
    (fun path => StmtOut (Protocol.narg.pathEquiv path)) ProverOut

variable {ι StmtIn ProofType : Type} {ambient : OracleSpec ι}
  {StmtOut : ProofType → Type} {ProverOut : Generic.Transcript plainRoles (Protocol.narg ProofType)
      → Type}

/-- A run sends the proof, finishes the prover's output and calls the decision in that order.
The program uses only the private coins and the world. -/
theorem Verifier.runWithCoins_eq (V : Verifier ambient StmtIn ProofType StmtOut) (stmt : StmtIn)
    (p : Generic.Prover plainRoles (unifSpec + ambient) (Protocol.narg ProofType) ProverOut) :
    V.runWithCoins stmt p = simulateQ QueryImpl.proverWithCoins (do
      let ⟨proof, finish⟩ ← p
      let out ← finish
      let tr : Generic.Transcript plainRoles (Protocol.narg ProofType) := ⟨proof, ()⟩
      let verdict ← liftComp (V.decide stmt tr.path (toPlainView _ tr)).run (unifSpec + ambient)
      pure ⟨tr, out, verdict⟩) := by
  unfold Interactive.Verifier.runWithCoins
  rw [Interactive.Verifier.liftWorld_self]
  simp only [Protocol.narg, Protocol.message]
  erw [run_sampler_sender (roles := plainRoles) (a := PlainPos.message ProofType)
    (next := fun _ => Protocol.done) (ProverOut := ProverOut) rfl]
  let spec := unifSpec + (ambient + challengeSpec plainRoles (Protocol.narg ProofType))
  change (((fun v => (⟨v.1, simulateQ QueryImpl.proverWithCoins v.2⟩ :
    (proof : ProofType) × OracleComp spec (ProverOut ⟨proof, ()⟩))) <$>
    simulateQ QueryImpl.proverWithCoins p) >>= _) = _
  dsimp only [spec]
  erw [bind_map_left]
  simp only [simulateQ_bind]
  refine bind_congr fun ⟨proof, finish⟩ => ?_
  rw [Interaction.TwoParty.Lens.run_pure]
  change ((simulateQ QueryImpl.proverWithCoins finish >>= fun out =>
    pure ((⟨(), out, ()⟩ : (tr : Generic.Transcript plainRoles Protocol.done) × ProverOut ⟨proof,
      tr⟩ × Unit)))
      >>=
      _) = _
  simp only [bind_assoc, LawfulMonad.pure_bind, simulateQ_bind, simulateQ_pure]
  apply bind_congr
  intro out
  congr 1
  exact (QueryImpl.simulateQ_liftComp_right_eq_of_apply
    QueryImpl.proverWithCoins QueryImpl.verifierWithCoins (fun _ => rfl) _).symm

/-- A one-message run has the same distribution with cached and fresh challenge oracles. -/
theorem Verifier.experiment_cached_eq_fresh (V : Verifier ambient StmtIn ProofType StmtOut)
    (world : StatefulOracle unifSpec ambient) (stmt : StmtIn)
    (p : Generic.Prover plainRoles (unifSpec + ambient) (Protocol.narg ProofType) ProverOut) :
    (world.prod (.cached _)).experiment (V.runWithCoins stmt p) =
      (world.prod (.fresh _)).experiment (V.runWithCoins stmt p) :=
  Protocol.narg.experiment_cached_eq_fresh world _

end NARG

end Interactive
