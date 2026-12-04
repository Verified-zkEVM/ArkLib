/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen, Yuxi Zheng, Michele Orrù
-/
module

public import ArkLib.Interactive.FiatShamir.DuplexSponge.ZeroKnowledge.TaggedProver
public import ArkLib.Security.PermutationProgramming.Comparison
public import ArkLib.Interactive.NonInteractive.ZeroKnowledge

/-!
# Routing the zero-knowledge prefix into the programming game

The chooser and the tagged honest prover, routed into the generic dual-table programming game.
Erasing the programming tags recovers the executable real game.
-/

@[expose] public section

/-!
## Route DSFS calls to the generic dual-table programming game

The generic comparison separates total auxiliary calls, bidirectional normal permutation
calls, and forward programming calls. The actual compiler sends salt/message absorption
to normal and challenge squeezing to programming; the chooser retains both public directions.
-/

namespace Interactive.DuplexSponge.ProgrammingRoute

open OracleComp OracleSpec

variable {ι StmtIn U : Type} {ambient : OracleSpec ι}
  [SpongeUnit U] [SpongeSize U]

/-- Private draws, ambient queries, and the public statement hash share one auxiliary slot. -/
abbrev Auxiliary := unifSpec + (ambient + (StmtIn →ₒ Vector U (SpongeSize.C U)))

/-- The shared generic source has bidirectional normal and forward programming queries. -/
abbrev Source := OracleComp.PermutationProgramming.KilledProgramming.source
  (CanonicalSpongeState U)

abbrev Target := Auxiliary (ambient := ambient) (StmtIn := StmtIn) (U := U) + Source (U := U)

/-- Preserve every query answer while relabeling its tag for the generic dual-table game. -/
def route : QueryImpl
    (CapacityMonitor.HonestSpec (TaggedProver.Full ambient StmtIn U)
      (CanonicalSpongeState U))
    (OracleComp (Target (ambient := ambient) (StmtIn := StmtIn) (U := U))) where
  toFun
  | .inl (.inl q) => query (spec := Target (ambient := ambient) (StmtIn := StmtIn) (U := U))
      (.inl (.inl q))
  | .inl (.inr (.inl q)) => query (spec := Target (ambient := ambient) (StmtIn := StmtIn)
      (U := U)) (.inl (.inr (.inl q)))
  | .inl (.inr (.inr (.inl q))) => query (spec := Target (ambient := ambient)
      (StmtIn := StmtIn) (U := U)) (.inl (.inr (.inr q)))
  | .inl (.inr (.inr (.inr (.inl q)))) => query (spec := Target (ambient := ambient)
      (StmtIn := StmtIn) (U := U)) (.inr (.inl (.inl q)))
  | .inl (.inr (.inr (.inr (.inr q)))) => query (spec := Target (ambient := ambient)
      (StmtIn := StmtIn) (U := U)) (.inr (.inl (.inr q)))
  | .inr (.normal, q) => query (spec := Target (ambient := ambient) (StmtIn := StmtIn)
      (U := U)) (.inr (.inl (.inl q)))
  | .inr (.program, q) => query (spec := Target (ambient := ambient) (StmtIn := StmtIn)
      (U := U)) (.inr (.inr q))

/-- Public calls use normal bidirectional permutation slots; all other calls retain
their auxiliary labels. -/
def routePublic : QueryImpl (TaggedProver.Full ambient StmtIn U)
    (OracleComp (Target (ambient := ambient) (StmtIn := StmtIn) (U := U))) where
  toFun
  | .inl q => query (spec := Target (ambient := ambient) (StmtIn := StmtIn) (U := U))
      (.inl (.inl q))
  | .inr (.inl q) => query (spec := Target (ambient := ambient) (StmtIn := StmtIn)
      (U := U)) (.inl (.inr (.inl q)))
  | .inr (.inr (.inl q)) => query (spec := Target (ambient := ambient)
      (StmtIn := StmtIn) (U := U)) (.inl (.inr (.inr q)))
  | .inr (.inr (.inr (.inl q))) => query (spec := Target (ambient := ambient)
      (StmtIn := StmtIn) (U := U)) (.inr (.inl (.inl q)))
  | .inr (.inr (.inr (.inr q))) => query (spec := Target (ambient := ambient)
      (StmtIn := StmtIn) (U := U)) (.inr (.inl (.inr q)))

end Interactive.DuplexSponge.ProgrammingRoute

/-!
## Erasing the generic programming tags

The generic dual-table source replays exactly the public oracle interface when normal
and programming calls are both interpreted by the same forward permutation. This identifies
the routed chooser and tagged honest compiler with the executable real game.
-/

namespace Interactive.DuplexSponge.ProgrammingRoute

open OracleComp OracleSpec

variable {ι StmtIn U : Type} {ambient : OracleSpec ι}
  [SpongeUnit U] [SpongeSize U]

/-- Interpret all generic permutation slots in the actual public interface. -/
def eraseRoute : QueryImpl
    (ProgrammingRoute.Target (ambient := ambient) (StmtIn := StmtIn) (U := U))
    (OracleComp (TaggedProver.Full ambient StmtIn U)) where
  toFun
  | .inl (.inl q) => query (spec := TaggedProver.Full ambient StmtIn U) (.inl q)
  | .inl (.inr (.inl q)) => query (spec := TaggedProver.Full ambient StmtIn U)
      (.inr (.inl q))
  | .inl (.inr (.inr q)) => query (spec := TaggedProver.Full ambient StmtIn U)
      (.inr (.inr (.inl q)))
  | .inr (.inl (.inl q)) => query (spec := TaggedProver.Full ambient StmtIn U)
      (.inr (.inr (.inr (.inl q))))
  | .inr (.inl (.inr q)) => query (spec := TaggedProver.Full ambient StmtIn U)
      (.inr (.inr (.inr (.inr q))))
  | .inr (.inr q) => query (spec := TaggedProver.Full ambient StmtIn U)
      (.inr (.inr (.inr (.inl q))))

omit [SpongeUnit U] in
/-- Routing a public computation to the generic game and back is the identity. -/
theorem public_roundtrip {α : Type}
    (program : OracleComp (TaggedProver.Full ambient StmtIn U) α) :
    simulateQ (eraseRoute (ambient := ambient) (StmtIn := StmtIn) (U := U))
      (simulateQ (ProgrammingRoute.routePublic (ambient := ambient)
        (StmtIn := StmtIn) (U := U)) program) = program := by
  calc
    _ = simulateQ (QueryImpl.id' _) program := by
      apply QueryImpl.simulateQ_simulateQ_eq_of_apply
      intro q
      rcases q with priv | amb | hash | forward | inverse <;> rfl
    _ = program := simulateQ_id' program

omit [SpongeUnit U] in
/-- Routing a tagged honest computation to the generic game and erasing it gives exactly
the tagged compiler's real eraseRoute. -/
private theorem tagged_roundtrip {α : Type}
    (program : OracleComp
      (CapacityMonitor.HonestSpec (TaggedProver.Full ambient StmtIn U)
        (CanonicalSpongeState U)) α) :
    simulateQ (eraseRoute (ambient := ambient) (StmtIn := StmtIn) (U := U))
      (simulateQ (ProgrammingRoute.route (ambient := ambient)
        (StmtIn := StmtIn) (U := U)) program) =
    simulateQ (TaggedProver.realRoute (ambient := ambient)
      (StmtIn := StmtIn) (U := U)) program := by
  apply QueryImpl.simulateQ_simulateQ_eq_of_apply
  intro q
  rcases q with (priv | amb | hash | forward | inverse) | ⟨kind, input⟩
  all_goals try rfl
  cases kind <;> rfl

/-- The generic real endpoint executes precisely the original salted prover. -/
private theorem routedProver_real {δ : Nat} (schedule : StaticProtocol)
    (codec : Codec schedule.toProtocol U)
    (sampleSalt : OracleComp (unifSpec + ambient) (Vector U δ)) (stmt : StmtIn)
    {ProverOut : Transcript plainRoles schedule.toProtocol → Type}
    (prover : Prover plainRoles (unifSpec + ambient) schedule.toProtocol ProverOut) :
    simulateQ (eraseRoute (ambient := ambient) (StmtIn := StmtIn) (U := U))
      (simulateQ (ProgrammingRoute.route (ambient := ambient)
        (StmtIn := StmtIn) (U := U))
        (TaggedProver.runProverFromStartTagged
          schedule codec sampleSalt stmt prover)) =
      runProverFromStart schedule codec sampleSalt stmt prover := by
  rw [tagged_roundtrip, TaggedProver.runProverFromStartTagged_real]

end Interactive.DuplexSponge.ProgrammingRoute

/-!
## The routed zero-knowledge prefix

The chooser uses the normal public permutation interface, and the honest prover retains the
compiler's exact program tags. The second adversarial stage runs after this prefix in a common
continuation, so it does not contribute to the bad-table event.
-/

namespace Interactive.DuplexSponge.ProgrammingRoute

open Interaction PFunctor FreeM Interaction.TwoParty.Lens OracleComp OracleSpec Oracle
  Interactive.NARG

variable {ι StmtIn U Output : Type} {ambient : OracleSpec ι}
  [SpongeUnit U] [SpongeSize U]

/-- The chooser and honest prover in the shared generic source. -/
def routedProgram {δ : Nat} (schedule : StaticProtocol)
    (codec : Codec schedule.toProtocol U)
    (sampleSalt : OracleComp (unifSpec + ambient) (Vector U δ))
    {WitIn : StmtIn → Type} {StmtOut : Path schedule.toProtocol → Type}
    {ProverOut : Transcript plainRoles schedule.toProtocol → Type}
    (R : Interactive.Reduction ambient schedule.toProtocol StmtIn WitIn StmtOut ProverOut)
    {inputRelation : PromiseRelation StmtIn}
    (witness : ∀ stmt, inputRelation.Witness stmt → WitIn stmt)
    (adv : ZKDistinguisher (ambient + duplexSpongeOracle StmtIn U) inputRelation
      (Proof U δ schedule.toProtocol) Output) :
    OracleComp (ProgrammingRoute.Target (ambient := ambient) (StmtIn := StmtIn) (U := U))
      (adv.State × Proof U δ schedule.toProtocol) := do
  let ⟨⟨stmt, wit⟩, aux⟩ ← simulateQ ProgrammingRoute.routePublic adv.choose
  let proof ← simulateQ ProgrammingRoute.route
    (TaggedProver.runProverFromStartTagged schedule codec sampleSalt stmt
      (R.prover stmt (witness stmt wit.val)))
  pure (aux, proof)

/-- The routed prefix erases to the actual chooser and prover. -/
theorem routedProgram_real {δ : Nat} (schedule : StaticProtocol)
    (codec : Codec schedule.toProtocol U)
    (sampleSalt : OracleComp (unifSpec + ambient) (Vector U δ))
    {WitIn : StmtIn → Type} {StmtOut : Path schedule.toProtocol → Type}
    {ProverOut : Transcript plainRoles schedule.toProtocol → Type}
    (R : Interactive.Reduction ambient schedule.toProtocol StmtIn WitIn StmtOut ProverOut)
    {inputRelation : PromiseRelation StmtIn}
    (witness : ∀ stmt, inputRelation.Witness stmt → WitIn stmt)
    (adv : ZKDistinguisher (ambient + duplexSpongeOracle StmtIn U) inputRelation
      (Proof U δ schedule.toProtocol) Output) :
    simulateQ ProgrammingRoute.eraseRoute
      (routedProgram schedule codec sampleSalt R witness adv) =
    (do
      let ⟨⟨stmt, wit⟩, aux⟩ ← adv.choose
      let proof ← runProverFromStart schedule codec sampleSalt stmt
        (R.prover stmt (witness stmt wit.val))
      pure (aux, proof)) := by
  simp only [routedProgram, simulateQ_bind, ProgrammingRoute.public_roundtrip,
    ProgrammingRoute.routedProver_real, simulateQ_pure]

end Interactive.DuplexSponge.ProgrammingRoute
