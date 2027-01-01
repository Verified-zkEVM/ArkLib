/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks, Quang Dao
-/
module

public import ArkLib.Interactive.Choreo.Draw
public import ArkLib.Interactive.Choreo.KnowledgeBadEvents
public import ArkLib.ProofSystem.ToyProblem.Protocol

/-!
# Round-by-round knowledge soundness of the toy-problem protocols ([ABF26] §6)

This module proves round-by-round knowledge soundness of Constructions 6.2 and 6.9 with a given
deterministic extractor. The extractor is a *transition* `transition x γ g`: it reads the input
`x`, the challenge `γ` and a message `g : Fin k → F`, and returns a pair of messages. For
Construction 6.2, `g` is the prover's message. For Construction 6.9, `g` is the output witness,
the claimed combined message.

Both proofs go through bad events (`Choreo.oracleVerifier_rbrKnowledgeSoundnessUsing_of_badEvents`).

* **Construction 6.9** has one bad event, at `γ`: some `g` satisfies `GammaState` at `γ` while
  `transition x γ g` is not a witness of the input relation. Its probability is at most
  `gammaError` by hypothesis (`SimplifiedIOR.combinationRound_rbrKnowledgeSoundness`).
* **Construction 6.2** has the same bad event at `γ`, and a second one at the positions `xs`: the
  prover's message `g` does not satisfy `GammaState` at `γ`, yet the checks pass. A uniform `xs`
  makes the second event occur with probability at most `(1 - δ)^t`
  (`Spec.spotcheck_round_game_bound`). This gives the node errors `gammaError` at `γ` and
  `(1 - δ)^t` at `xs` (`Spec.combineAndSpotCheck_rbrKnowledgeSoundness`).

On an accepted transcript where no bad event occurs, the extracted witness satisfies the input
relation, the relaxed two-word relation `Spec.outputRelationFor encode δ`.

The choice transition `Spec.choiceTransition` returns some witness of the input relation when one
exists. It gives the classical statements with the certified error.
`Spec.oracleVerifier_rbrKnowledgeSoundness` is the round-by-round knowledge soundness of
Construction 6.2 ([ABF26] Lemma 6.8). `SimplifiedIOR.oracleVerifier_rbrKnowledgeSoundness` is the
round-by-round form of the knowledge soundness of Construction 6.9 ([ABF26] Lemma 6.10).
`Impl/IRS.lean` instantiates the same theorems with an executable transition.

These theorems bound probabilities only. The paper's lemmas also state that the extractor runs in
time `O(enc_C + ecor_C)`; no theorem here makes a claim about extraction time.

## Main definitions

* `ToyProblem.Spec.knowledgeError`: the node errors of Construction 6.2.
* `ToyProblem.Spec.knowledgeBadEvents`, `ToyProblem.Spec.rbrKnowledgeStateFunction`: the bad
  events and the knowledge state function of Construction 6.2.
* `ToyProblem.SimplifiedIOR.knowledgeBadEvents`,
  `ToyProblem.SimplifiedIOR.rbrKnowledgeStateFunction`: the same for Construction 6.9.

## Main statements

* `ToyProblem.Spec.rbrKnowledgeStateFunction_extractAlong`,
  `ToyProblem.SimplifiedIOR.rbrKnowledgeStateFunction_extractAlong`: the state functions extract
  with the transition.
* `ToyProblem.Spec.locallyBounded_rbrKnowledgeStateFunction`,
  `ToyProblem.Spec.combineAndSpotCheck_rbrKnowledgeSoundness`: round-by-round knowledge soundness
  of Construction 6.2 with a transition whose failure at `γ` has probability at most `gammaError`.
* `ToyProblem.Spec.oracleVerifier_rbrKnowledgeSoundness`: the classical statement, with error
  `certifiedGammaError C δ` at `γ`.
* `ToyProblem.SimplifiedIOR.locallyBounded_rbrKnowledgeStateFunction`,
  `ToyProblem.SimplifiedIOR.combinationRound_rbrKnowledgeSoundness`,
  `ToyProblem.SimplifiedIOR.oracleVerifier_rbrKnowledgeSoundness`: the same for
  Construction 6.9.

## Implementation notes

* **Uniform challenges.** Every theorem uses the uniform draw of the protocol
  (`OracleVerifier.rbrKnowledgeSoundness`).
* **The extractor is a parameter.** The bound at `γ` is a hypothesis on the transition, so the
  same theorems serve the noncomputable choice transition and the executable transition of
  `Impl/IRS.lean`.

## References

* [Arnon, G., Boneh, D., and Fenzi, G., *Open Problems in List Decoding and Correlated
  Agreement*][ABF26], Constructions 6.2 and 6.9, Lemmas 6.8 and 6.10.
* [Bünz, B., Chiesa, A., Fenzi, G., Wang, W., *Linear-Time Accumulation Schemes*, ePrint
  2025/753][BCFW25]
-/

@[expose] public section

namespace ToyProblem

open Interactive Interactive.Choreo Interaction OracleComp
open Code InterleavedCode ProximityGap
open scoped NNReal ENNReal ProbabilityTheory

namespace Spec

variable {ι F A : Type} [Fintype ι] [Field F] [AddCommGroup A] [Module F A]
  [DecidableEq F] [DecidableEq A] {k t : ℕ}

variable (ι F k t) in
/-- **The node errors of Construction 6.2**: `e₁` at the challenge `γ`, the root, and `e₂` at the
positions `xs`. -/
def knowledgeError (e₁ e₂ : ℝ≥0∞) : ChallengeNode oracleRoles (toyProtocolSpec ι F k t) → ℝ≥0∞ :=
  fun c => Sum.elim (fun _ => e₁) (fun _ => e₂) c.val

/-- **The bad events of Construction 6.2** with the transition `transition`, from the input `x`.
At `γ`: some message `g` satisfies `GammaState` at `γ`, but `transition x γ g` is not a witness of
the input relation. At `xs`: the prover's message `g` does not satisfy `GammaState` at `γ`, yet
`Accepts` holds. -/
def knowledgeBadEvents (encode : (Fin k → F) → (ι → A)) (δ : ℝ≥0)
    (transition : (Statement (F := F) k × (∀ i, OracleStatement ι A i)) →
      F → (Fin k → F) → Witness (F := F) k)
    (x : Statement (F := F) k × (∀ i, OracleStatement ι A i)) :
    BadEventTree oracleRoles (toyProtocolSpec ι F k t) :=
  .oracleChallenge
    (fun γ => ∃ g, (x, transition x γ g) ∉ outputRelationFor k encode δ ∧
      GammaState k encode δ x.1.1 x.1.2.1 x.1.2.2 (x.2 0) (x.2 1) γ g) fun γ =>
  .message fun g =>
  .oracleChallenge
    (fun xs => ¬ GammaState k encode δ x.1.1 x.1.2.1 x.1.2.2 (x.2 0) (x.2 1) γ g ∧
      Accepts k t encode x.1 x.2 γ g xs) fun _ =>
  .done

omit [DecidableEq F] [DecidableEq A] in
/-- **The transition is a witness unless a bad event occurs.** On an accepted transcript
`(γ, g, xs)`, either `transition x γ g` is a witness of the input relation or a bad event of
`knowledgeBadEvents` occurs. If `GammaState` holds at `(γ, g)`, a failure of the transition is the
bad event at `γ`. Otherwise the passing checks are the bad event at `xs`. -/
theorem mem_or_occurs_of_accepts (encode : (Fin k → F) → (ι → A)) (δ : ℝ≥0)
    (transition : (Statement (F := F) k × (∀ i, OracleStatement ι A i)) →
      F → (Fin k → F) → Witness (F := F) k)
    (x : Statement (F := F) k × (∀ i, OracleStatement ι A i)) (γ : F) (g : Fin k → F)
    (xs : Fin t → ι) (hacc : Accepts k t encode x.1 x.2 γ g xs) :
    (x, transition x γ g) ∈ outputRelationFor k encode δ ∨
      (knowledgeBadEvents (t := t) encode δ transition x).Occurs ⟨γ, ⟨g, ⟨xs, ⟨⟩⟩⟩⟩ := by
  by_cases hmem : (x, transition x γ g) ∈ outputRelationFor k encode δ
  · exact .inl hmem
  refine .inr ?_
  by_cases hstate : GammaState k encode δ x.1.1 x.1.2.1 x.1.2.2 (x.2 0) (x.2 1) γ g
  · exact .inl ⟨g, hmem, hstate⟩
  · exact .inr (.inl ⟨hstate, hacc⟩)

omit [Fintype ι] in
/-- The checks of Construction 6.2 all hold exactly when `Accepts` holds. -/
theorem forall_holds_iff_accepts (encode : (Fin k → F) → (ι → A))
    (x : Statement (F := F) k × (∀ i, OracleStatement ι A i)) (γ : F) (g : Fin k → F)
    (xs : Fin t → ι) :
    (∀ chk ∈ ((combineAndSpotCheck k t encode x.1).eval x.2 ⟨γ, ⟨g, ⟨xs, ⟨⟩⟩⟩⟩).1,
      chk.holds = true) ↔ Accepts k t encode x.1 x.2 γ g xs := by
  rw [eval_combineAndSpotCheck]
  simp [Accepts]

/-- **The knowledge state function of Construction 6.2** with the transition `transition`: the
bad-event state function (`Choreo.badEventsKnowledgeStateFunction`) of `knowledgeBadEvents`, whose
leaf map applies `transition` to the input, `γ` and the prover's message. Its input relation is
the relaxed two-word relation `outputRelationFor encode δ`, and its output relation is trivial. -/
def rbrKnowledgeStateFunction (encode : (Fin k → F) → (ι → A)) (δ : ℝ≥0)
    (transition : (Statement (F := F) k × (∀ i, OracleStatement ι A i)) →
      F → (Fin k → F) → Witness (F := F) k) :
    (oracleVerifier k t encode).KnowledgeStateFunction (outputRelationFor k encode δ)
      (Set.univ : Set (OracleVerifier.Output OutputStatement OracleBundle.empty × OutputWitness)) :=
  badEventsKnowledgeStateFunction (combineAndSpotCheck k t encode) _ _
    (knowledgeBadEvents encode δ transition) (fun x tr _ => transition x tr.1 tr.2.1)
    fun x tr _ hchecks _ => by
      obtain ⟨γ, ⟨g, ⟨xs, ⟨⟩⟩⟩⟩ := tr
      exact mem_or_occurs_of_accepts encode δ transition x γ g xs
        ((forall_holds_iff_accepts encode x γ g xs).1 hchecks)

/-- **The state function of Construction 6.2 extracts with the transition**: along the transcript
`(γ, g, xs)`, it returns `transition x γ g`. -/
theorem rbrKnowledgeStateFunction_extractAlong (encode : (Fin k → F) → (ι → A)) (δ : ℝ≥0)
    (transition : (Statement (F := F) k × (∀ i, OracleStatement ι A i)) →
      F → (Fin k → F) → Witness (F := F) k)
    (x : Statement (F := F) k × (∀ i, OracleStatement ι A i)) (γ : F) (g : Fin k → F)
    (xs : Fin t → ι) (w : OutputWitness) :
    (rbrKnowledgeStateFunction (t := t) encode δ transition).extractAlong x
      ⟨γ, ⟨g, ⟨xs, ⟨⟩⟩⟩⟩ w = some (transition x γ g) := by
  rw [rbrKnowledgeStateFunction, badEventsKnowledgeStateFunction_extractAlong]

variable [SampleableType F] [SampleableType ι]

omit [DecidableEq F] [DecidableEq A] in
/-- **The bad events of Construction 6.2 are bounded**, with the uniform draw, by `gammaError`
at `γ` and `(1 - δ)^t` at `xs`, when the transition fails at `γ` with probability at most
`gammaError`. The bound at `xs` is `spotcheck_round_game_bound`. -/
theorem knowledgeBadEvents_bounded (encode : (Fin k → F) → (ι → A)) (δ gammaError : ℝ≥0)
    (transition : (Statement (F := F) k × (∀ i, OracleStatement ι A i)) →
      F → (Fin k → F) → Witness (F := F) k)
    (hgamma : ∀ x, Pr{let γ ← $ᵗ F}[∃ g, (x, transition x γ g) ∉ outputRelationFor k encode δ ∧
      GammaState k encode δ x.1.1 x.1.2.1 x.1.2.2 (x.2 0) (x.2 1) γ g] ≤ (gammaError : ℝ≥0∞))
    (x : Statement (F := F) k × (∀ i, OracleStatement ι A i)) :
    (knowledgeBadEvents (t := t) encode δ transition x).Bounded
      (challengeQueryImpl oracleRoles (toyProtocolSpec ι F k t))
      (knowledgeError ι F k t gammaError (((1 - δ) ^ t : ℝ≥0) : ℝ≥0∞)) := by
  refine ⟨hgamma x, fun γ _ g => ⟨?_, fun _ _ => trivial⟩⟩
  refine le_trans (le_of_eq ?_) (spotcheck_round_game_bound k t encode δ x γ g)
  exact prEvent_congr _ _ _ fun _ => ⟨fun h => ⟨(PUnit.unit : PUnit.{1}), h⟩, fun ⟨_, h⟩ => h⟩

/-- **The state function of Construction 6.2 is locally bounded**, with the uniform draw, by
`gammaError` at `γ` and `(1 - δ)^t` at `xs`, when the transition fails at `γ` with probability at
most `gammaError`. -/
theorem locallyBounded_rbrKnowledgeStateFunction (encode : (Fin k → F) → (ι → A))
    (δ gammaError : ℝ≥0)
    (transition : (Statement (F := F) k × (∀ i, OracleStatement ι A i)) →
      F → (Fin k → F) → Witness (F := F) k)
    (hgamma : ∀ x, Pr{let γ ← $ᵗ F}[∃ g, (x, transition x γ g) ∉ outputRelationFor k encode δ ∧
      GammaState k encode δ x.1.1 x.1.2.1 x.1.2.2 (x.2 0) (x.2 1) γ g] ≤ (gammaError : ℝ≥0∞)) :
    (rbrKnowledgeStateFunction (t := t) encode δ transition).LocallyBounded
      (challengeQueryImpl oracleRoles (toyProtocolSpec ι F k t))
      (knowledgeError ι F k t gammaError (((1 - δ) ^ t : ℝ≥0) : ℝ≥0∞)) :=
  locallyBounded_badEventsKnowledgeStateFunction _ _ _ _ _
    (knowledgeBadEvents_bounded encode δ gammaError transition hgamma) _

/-- **Round-by-round knowledge soundness of Construction 6.2** with a transition, from the relaxed
two-word relation `outputRelationFor encode δ` to the trivial output relation, with uniform
challenges. The error is `gammaError` at `γ` and `(1 - δ)^t` at `xs`, where `gammaError` bounds the
probability that the transition fails at `γ`. The state function is `rbrKnowledgeStateFunction`,
which extracts with the transition (`rbrKnowledgeStateFunction_extractAlong`). -/
theorem combineAndSpotCheck_rbrKnowledgeSoundness (encode : (Fin k → F) → (ι → A))
    (δ gammaError : ℝ≥0)
    (transition : (Statement (F := F) k × (∀ i, OracleStatement ι A i)) →
      F → (Fin k → F) → Witness (F := F) k)
    (hgamma : ∀ x, Pr{let γ ← $ᵗ F}[∃ g, (x, transition x γ g) ∉ outputRelationFor k encode δ ∧
      GammaState k encode δ x.1.1 x.1.2.1 x.1.2.2 (x.2 0) (x.2 1) γ g] ≤ (gammaError : ℝ≥0∞)) :
    (oracleVerifier k t encode).rbrKnowledgeSoundness (outputRelationFor k encode δ)
      (Set.univ : Set (OracleVerifier.Output OutputStatement OracleBundle.empty × OutputWitness))
      (knowledgeError ι F k t gammaError (((1 - δ) ^ t : ℝ≥0) : ℝ≥0∞)) :=
  (OracleVerifier.rbrKnowledgeSoundnessUsing_iff_exists_locallyBounded ..).mpr
    ⟨_, locallyBounded_rbrKnowledgeStateFunction encode δ gammaError transition hgamma⟩

/-- **Round-by-round knowledge soundness of Construction 6.2**, with the
choice transition `choiceTransition encode δ` and uniform challenges. If `encode` is an injective
linear map onto the code `C` and `δ` is below the minimum relative distance of `C`, the error is
`certifiedGammaError C δ` at `γ` and `(1 - δ)^t` at `xs`. The transition is noncomputable; the
executable instance for interleaved Reed–Solomon codes is in `Impl/IRS.lean`. -/
theorem oracleVerifier_rbrKnowledgeSoundness [Fintype F] [Finite A]
    (C : ModuleCode ι F A) (δ : ℝ≥0) (encode : (Fin k → F) →ₗ[F] (ι → A))
    (hinj : Function.Injective encode) (hC : Set.range encode = (C : Set (ι → A)))
    (hδ_lt_min : δ < (minRelHammingDistCode (C : Set (ι → A)) : ℝ≥0)) :
    (oracleVerifier k t (encode : (Fin k → F) → (ι → A))).rbrKnowledgeSoundness
      (outputRelationFor k (encode : (Fin k → F) → (ι → A)) δ)
      (Set.univ : Set (OracleVerifier.Output OutputStatement OracleBundle.empty × OutputWitness))
      (knowledgeError ι F k t (certifiedGammaError C δ) (((1 - δ) ^ t : ℝ≥0) : ℝ≥0∞)) := by
  classical
  let _ := Fintype.ofFinite A
  exact combineAndSpotCheck_rbrKnowledgeSoundness _ δ _ (choiceTransition _ δ)
    (gamma_round_game_bound k C δ encode hinj hC hδ_lt_min)

end Spec

namespace SimplifiedIOR

open ToyProblem.Spec (Statement OracleStatement Witness GammaState)

variable {ι F A : Type} [Fintype ι] [Field F] [AddCommGroup A] [Module F A] {k : ℕ}

/-- **The bad event of Construction 6.9** with the transition `transition`, from the input `x`,
at `γ`: some message `g` satisfies `GammaState` at `γ`, but `transition x γ g` is not a witness of
the relaxed two-word relation. -/
def knowledgeBadEvents (encode : (Fin k → F) → (ι → A)) (δ : ℝ≥0)
    (transition : (Statement (F := F) k × (∀ i, OracleStatement ι A i)) →
      F → (Fin k → F) → Witness (F := F) k)
    (x : Statement (F := F) k × (∀ i, OracleStatement ι A i)) :
    BadEventTree oracleRoles (combinationProtocolSpec F) :=
  .oracleChallenge
    (fun γ => ∃ g, (x, transition x γ g) ∉ Spec.outputRelationFor k encode δ ∧
      GammaState k encode δ x.1.1 x.1.2.1 x.1.2.2 (x.2 0) (x.2 1) γ g) fun _ =>
  .done

/-- **The transition is a witness unless the bad event occurs.** If the output `derivedOutput` of
Construction 6.9 at `γ` with the witness `g` lies in the relaxed one-word relation, then `g`
satisfies `GammaState` at `γ`. Either `transition x γ g` is a witness of the relaxed two-word
relation, or the bad event occurs at `γ`. -/
theorem mem_or_occurs_of_mem_outputRelationFor (encode : (Fin k → F) → (ι → A)) (δ : ℝ≥0)
    (transition : (Statement (F := F) k × (∀ i, OracleStatement ι A i)) →
      F → (Fin k → F) → Witness (F := F) k)
    (x : Statement (F := F) k × (∀ i, OracleStatement ι A i)) (γ : F) (g : Fin k → F)
    (hout : (derivedOutput k x γ, g) ∈ outputRelationFor k encode δ) :
    (x, transition x γ g) ∈ Spec.outputRelationFor k encode δ ∨
      (knowledgeBadEvents encode δ transition x).Occurs ⟨γ, ⟨⟩⟩ := by
  by_cases hmem : (x, transition x γ g) ∈ Spec.outputRelationFor k encode δ
  · exact .inl hmem
  obtain ⟨hlin, S, hS, hagree⟩ := hout
  exact .inr (.inl ⟨g, hmem, hlin, S, hS, hagree⟩)

/-- **The knowledge state function of Construction 6.9** with the transition `transition`: the
bad-event state function of `knowledgeBadEvents`, whose leaf map applies `transition` to the
input, `γ` and the output witness. Its input relation is the relaxed two-word relation and its
output relation the relaxed one-word relation. -/
def rbrKnowledgeStateFunction (encode : (Fin k → F) → (ι → A)) (δ : ℝ≥0)
    (transition : (Statement (F := F) k × (∀ i, OracleStatement ι A i)) →
      F → (Fin k → F) → Witness (F := F) k) :
    (oracleVerifier (ι := ι) (F := F) (A := A) k).KnowledgeStateFunction
      (Spec.outputRelationFor k encode δ) (outputRelationFor k encode δ) :=
  badEventsKnowledgeStateFunction (combinationRound k) _ _
    (knowledgeBadEvents encode δ transition) (fun x tr w => transition x tr.1 w)
    fun x tr w _ hout => by
      obtain ⟨γ, ⟨⟩⟩ := tr
      exact mem_or_occurs_of_mem_outputRelationFor encode δ transition x γ w hout

/-- **The state function of Construction 6.9 extracts with the transition**: along the transcript
`γ`, from the output witness `w`, it returns `transition x γ w`. -/
theorem rbrKnowledgeStateFunction_extractAlong (encode : (Fin k → F) → (ι → A)) (δ : ℝ≥0)
    (transition : (Statement (F := F) k × (∀ i, OracleStatement ι A i)) →
      F → (Fin k → F) → Witness (F := F) k)
    (x : Statement (F := F) k × (∀ i, OracleStatement ι A i)) (γ : F) (w : Fin k → F) :
    (rbrKnowledgeStateFunction encode δ transition).extractAlong x ⟨γ, ⟨⟩⟩ w =
      some (transition x γ w) := by
  rw [rbrKnowledgeStateFunction, badEventsKnowledgeStateFunction_extractAlong]

variable [SampleableType F]

/-- **The bad event of Construction 6.9 is bounded**, with the uniform draw, by `gammaError` at
`γ`, when the transition fails at `γ` with probability at most `gammaError`. -/
theorem knowledgeBadEvents_bounded (encode : (Fin k → F) → (ι → A)) (δ gammaError : ℝ≥0)
    (transition : (Statement (F := F) k × (∀ i, OracleStatement ι A i)) →
      F → (Fin k → F) → Witness (F := F) k)
    (hgamma : ∀ x, Pr{let γ ← $ᵗ F}[∃ g, (x, transition x γ g) ∉
      Spec.outputRelationFor k encode δ ∧
      GammaState k encode δ x.1.1 x.1.2.1 x.1.2.2 (x.2 0) (x.2 1) γ g] ≤ (gammaError : ℝ≥0∞))
    (x : Statement (F := F) k × (∀ i, OracleStatement ι A i)) :
    (knowledgeBadEvents encode δ transition x).Bounded
      (challengeQueryImpl oracleRoles (combinationProtocolSpec F)) (fun _ => gammaError) :=
  ⟨hgamma x, fun _ _ => trivial⟩

/-- **The state function of Construction 6.9 is locally bounded**, with the uniform draw, by
`gammaError` at `γ`, when the transition fails at `γ` with probability at most `gammaError`. -/
theorem locallyBounded_rbrKnowledgeStateFunction (encode : (Fin k → F) → (ι → A))
    (δ gammaError : ℝ≥0)
    (transition : (Statement (F := F) k × (∀ i, OracleStatement ι A i)) →
      F → (Fin k → F) → Witness (F := F) k)
    (hgamma : ∀ x, Pr{let γ ← $ᵗ F}[∃ g, (x, transition x γ g) ∉
      Spec.outputRelationFor k encode δ ∧
      GammaState k encode δ x.1.1 x.1.2.1 x.1.2.2 (x.2 0) (x.2 1) γ g] ≤ (gammaError : ℝ≥0∞)) :
    (rbrKnowledgeStateFunction (ι := ι) encode δ transition).LocallyBounded
      (challengeQueryImpl oracleRoles (combinationProtocolSpec F)) (fun _ => gammaError) :=
  locallyBounded_badEventsKnowledgeStateFunction _ _ _ _ _
    (knowledgeBadEvents_bounded encode δ gammaError transition hgamma) _

/-- **Round-by-round knowledge soundness of Construction 6.9** with a transition, from the relaxed
two-word relation to the relaxed one-word relation, with uniform challenges and error `gammaError`
at `γ`, where `gammaError` bounds the probability that the transition fails at `γ`. -/
theorem combinationRound_rbrKnowledgeSoundness (encode : (Fin k → F) → (ι → A))
    (δ gammaError : ℝ≥0)
    (transition : (Statement (F := F) k × (∀ i, OracleStatement ι A i)) →
      F → (Fin k → F) → Witness (F := F) k)
    (hgamma : ∀ x, Pr{let γ ← $ᵗ F}[∃ g, (x, transition x γ g) ∉
      Spec.outputRelationFor k encode δ ∧
      GammaState k encode δ x.1.1 x.1.2.1 x.1.2.2 (x.2 0) (x.2 1) γ g] ≤ (gammaError : ℝ≥0∞)) :
    (oracleVerifier (ι := ι) (F := F) (A := A) k).rbrKnowledgeSoundness
      (Spec.outputRelationFor k encode δ) (outputRelationFor k encode δ)
      (fun _ => gammaError) :=
  (OracleVerifier.rbrKnowledgeSoundnessUsing_iff_exists_locallyBounded ..).mpr
    ⟨_, locallyBounded_rbrKnowledgeStateFunction encode δ gammaError transition hgamma⟩

/-- **Round-by-round knowledge soundness of Construction 6.9**, with the
choice transition `Spec.choiceTransition encode δ` and uniform challenges. If `encode` is an
injective linear map onto the code `C` and `δ` is below the minimum relative distance of `C`, the
error at `γ` is `certifiedGammaError C δ`. -/
theorem oracleVerifier_rbrKnowledgeSoundness [DecidableEq A] [Fintype F] [Finite A]
    (C : ModuleCode ι F A) (δ : ℝ≥0) (encode : (Fin k → F) →ₗ[F] (ι → A))
    (hinj : Function.Injective encode) (hC : Set.range encode = (C : Set (ι → A)))
    (hδ_lt_min : δ < (minRelHammingDistCode (C : Set (ι → A)) : ℝ≥0)) :
    (oracleVerifier (ι := ι) (F := F) (A := A) k).rbrKnowledgeSoundness
      (Spec.outputRelationFor k (encode : (Fin k → F) → (ι → A)) δ)
      (outputRelationFor k (encode : (Fin k → F) → (ι → A)) δ)
      (fun _ => (certifiedGammaError C δ : ℝ≥0∞)) := by
  classical
  let _ := Fintype.ofFinite A
  exact combinationRound_rbrKnowledgeSoundness _ δ _ (Spec.choiceTransition _ δ)
    (Spec.gamma_round_game_bound k C δ encode hinj hC hδ_lt_min)

end SimplifiedIOR

end ToyProblem
