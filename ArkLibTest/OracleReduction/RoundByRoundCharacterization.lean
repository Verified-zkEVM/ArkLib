/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/
import ArkLib.OracleReduction.Security.RoundByRound

/-!
# Round-by-round soundness and knowledge soundness without input witnesses

A zero-round verifier that rejects every transcript, with an input statement and an output
witness but no input witnesses, separates the two notions for every output relation.
Round-by-round soundness holds, while no round-by-round extractor exists, because extraction must
also map the rejected transcript. Knowledge soundness therefore fails for every pair of relations
and every error.
-/

open OracleComp OracleSpec ProtocolSpec
open scoped NNReal

namespace RoundByRoundCharacterization

/-- A zero-round verifier that rejects every statement. -/
def rejectAll : Verifier emptySpec0 Unit Unit !p[] := ⟨fun _ _ => failure⟩

variable {σ : Type} (init : ProbComp σ) (impl : QueryImpl emptySpec0 (StateT σ ProbComp))

/-- No round-by-round extractor has an empty input-witness type here. -/
example (WitMid : Fin 1 → Type) :
    IsEmpty (Extractor.RoundByRound emptySpec0 Unit Empty Unit !p[] WitMid) :=
  Extractor.RoundByRound.isEmpty_of_isEmpty_witIn () default ()

/-- The rejecting verifier outputs no statement. -/
theorem rejectAll_prEvent_eq_zero (langOut : Set Unit) (stmt : Unit) (tr : !p[].FullTranscript) :
    Pr{let stmtOut ← (OptionT.mk do
      (simulateQ impl (rejectAll.run stmt tr)).run' (← init))}[stmtOut ∈ langOut] = 0 := by
  rw [OracleComp.OptionT.prEvent_mk_eq_zero_iff]
  intro x hx
  change some x ∈ support (do
    let s ← init
    (simulateQ impl (pure none : OracleComp emptySpec0 (Option Unit))).run' s) at hx
  simp at hx

private theorem rejectAll_sound (langIn langOut : Set Unit) (ε : !p[].ChallengeIdx → ℝ≥0) :
    rejectAll.rbrSoundness init impl langIn langOut ε :=
  ⟨{ toFun := fun _ _ _ => False
     toFun_empty := fun _ h => h.elim
     toFun_next := fun _ _ _ _ _ _ h => h
     toFun_full := fun stmt tr _ => rejectAll_prEvent_eq_zero init impl langOut stmt tr },
   fun _ _ i => i.val.elim0⟩

/-- For every output relation, round-by-round soundness holds and round-by-round knowledge
soundness fails. -/
example (relOut : Set (Unit × Unit)) :
    rejectAll.rbrSoundness init impl (∅ : Set (Unit × Empty)).language
        relOut.language 0 ∧
      ¬ rejectAll.rbrKnowledgeSoundness init impl (∅ : Set (Unit × Empty)) relOut 0 :=
  ⟨rejectAll_sound init impl _ _ _, fun ⟨_, E, _⟩ =>
    (Extractor.RoundByRound.isEmpty_of_isEmpty_witIn () default ()).false E⟩

/-- The equivalence fails for some relations and error. -/
example : ¬ ∀ (relIn : Set (Unit × Empty)) (relOut : Set (Unit × Unit))
      (ε : !p[].ChallengeIdx → ℝ≥0),
    rejectAll.rbrSoundness init impl relIn.language relOut.language ε ↔
      rejectAll.rbrKnowledgeSoundness init impl relIn relOut ε := fun h =>
  let hks := (h ∅ ∅ 0).mp (rejectAll_sound init impl _ _ _)
  hks.elim fun _ hE => hE.elim fun E _ =>
    (Extractor.RoundByRound.isEmpty_of_isEmpty_witIn () default ()).false E

/-- With an empty output-witness type the two notions coincide again, without input witnesses. -/
example (relIn : Set (Unit × Empty)) (relOut : Set (Unit × Empty))
    (ε : !p[].ChallengeIdx → ℝ≥0) :
    rejectAll.rbrSoundness init impl relIn.language relOut.language ε ↔
      rejectAll.rbrKnowledgeSoundness init impl relIn relOut ε :=
  ⟨fun _ => ⟨_, _, Verifier.KnowledgeStateFunction.ofIsEmpty init impl, fun _ i => i.val.elim0⟩,
    fun _ => rejectAll_sound init impl _ _ _⟩

end RoundByRoundCharacterization
