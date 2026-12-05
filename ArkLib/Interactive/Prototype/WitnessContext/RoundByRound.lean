/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ArkLib Contributors
-/
module

public import ArkLib.Interactive.Prototype.WitnessContext.StateRestoration
public import ArkLib.Interactive.Security.StateRestoration.OfRoundByRound

/-! # Round-by-round knowledge and the state-restoration transfer -/

@[expose] public section

namespace Interactive.WitnessContext

open PFunctor FreeM Oracle OracleComp Interaction.TwoParty.Lens
open scoped ENNReal

variable {ι X A : Type} {ambient : OracleSpec ι} {s : Protocol} {T : Path s → Type}
  (rin : X → A → Prop) (O : CtxRelation (Path s) T)

/-- The terminal round-by-round predicate uses the public witness against an accepted verdict. -/
abbrev rbrKnowledgeSoundness {σ : Type} [Nonempty σ] (V : Verifier ambient s X T)
    (impl : QueryImpl ambient (StateT σ ProbComp)) (draw : PrefixDraw plainRoles ProbComp s)
    (ε : PrefixError plainRoles s) : Prop :=
  V.rbrKnowledgeSoundness impl rin (fun _ tr t w => O.rel tr.path t w) draw ε

/-- Backward extraction casts the witness to the path of the completed transcript. -/
def srExtractorDirect
    {validOutput : (x : X) → (tr : Transcript plainRoles s) → Submitted O tr → Prop}
    (F : KnowledgeStateFunction plainRoles s X (fun _ => Submitted O) (fun _ => A) rin
      validOutput) : SRExtractor ambient X s (fun _ => A) (SRSubmitted O) :=
  F.srExtractor (fun _ _ w => some w)

variable (V : Verifier ambient s X T) (world : StatefulOracle unifSpec ambient)
  [DecidableEq X] [DecidableEq (ChallengeNode plainRoles s)]
  [∀ q, SampleableType (challengeSpec plainRoles s q)]
  (counts : ℕ ⊕ (ι ⊕ (X × ChallengeNode plainRoles s)) → Prop) [DecidablePred counts]

/-- Bound the SR knowledge error at every budget using the same round-by-round certificate. -/
theorem srKnowledgeSoundnessWith_of_rbr
    {ε : ChallengeNode plainRoles s → ℝ≥0∞}
    (F : KnowledgeStateFunction plainRoles s X (fun _ => Submitted O) (fun _ => A) rin
      (fun x tr w => V.validAcceptance world.impl x tr {t | O.rel tr.path t w}))
    (bounded : F.LocallyBoundedOfNodes (challengeQueryImpl plainRoles s) ε)
    (hcounts : ∀ key, counts (.inr (.inr key))) (Q : ℕ) :
    srKnowledgeSoundnessWith O V world counts rin (srExtractorDirect rin O F) Q
      (Q * (⨆ c, ε c) + ⨆ p, ∑ c ∈ challengeNodesOn plainRoles s p, ε c) := by
  apply (srKnowledgeSoundnessWith_iff ..).mpr
  exact Verifier.srKnowledgeSoundnessWith_of_rbrKnowledgeSoundness
    (inputRelation := Relation.ofRel rin) (outputRelation := O.toFamily)
    (witness := fun _ _ _ _ w => some w) (readWitness := fun _ _ _ w => w)
    F bounded (fun _ _ w => some w) (fun _ _ _ w _ h => ⟨w, rfl, h⟩) hcounts Q

end Interactive.WitnessContext
