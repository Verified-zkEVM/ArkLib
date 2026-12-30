/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/
import ArkLib.ProofSystem.Fri.Spec.KnowledgeSoundness
import ArkLib.ProofSystem.Fri.Spec.Extraction.ClosedCost
import ArkLib.ProofSystem.Fri.Spec.MeasuredKnowledgeSoundness
import Mathlib.Tactic.ComputeDegree

/-!
# Certified FRI extractor acceptance checks

Classic clients inspect proof dependencies for the concrete extractor, its recovery guarantees,
its all-input logged knowledge game, its complete-program resource bounds, and the game packaged
with those bounds. Compiled small histories are checked separately by
`scripts/FriExtractorRuntime.lean`.
-/

/--
info: 'Fri.Spec.Extractor.extract' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Fri.Spec.Extractor.extract

/--
info: 'Fri.Spec.Extractor.extractHistory_eq_profile' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Fri.Spec.Extractor.extractHistory_eq_profile

/--
info: 'Fri.Spec.Extractor.extract_eq_of_queryPrefix_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Fri.Spec.Extractor.extract_eq_of_queryPrefix_eq

/--
info: 'Fri.Spec.Extractor.extractHistory_eq_some_of_safeHistory' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Fri.Spec.Extractor.extractHistory_eq_some_of_safeHistory

/--
info: 'Fri.Spec.Extractor.extractHistory_eq_some_of_density' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Fri.Spec.Extractor.extractHistory_eq_some_of_density

/--
info: 'Fri.Spec.knowledge_soundness_with' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Fri.Spec.knowledge_soundness_with

/--
info: 'Fri.Spec.knowledge_soundness' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Fri.Spec.knowledge_soundness

/--
info: 'Verifier.knowledgeSoundnessWithExtractor_of_transcript_event' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Verifier.knowledgeSoundnessWithExtractor_of_transcript_event

/--
info: 'Fri.Spec.Extractor.profile_extractProgram_word_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Fri.Spec.Extractor.profile_extractProgram_word_le

/--
info: 'Fri.Spec.Extractor.profile_extractProgram_apply_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Fri.Spec.Extractor.profile_extractProgram_apply_le

/--
info: 'Fri.Spec.Extractor.profile_extractProgram_inv_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Fri.Spec.Extractor.profile_extractProgram_inv_le

/--
info: 'Fri.Spec.Extractor.profile_extractProgram_domainRead_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Fri.Spec.Extractor.profile_extractProgram_domainRead_le

/--
info: 'Fri.Spec.Extractor.profile_extractProgram_challengeRead_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Fri.Spec.Extractor.profile_extractProgram_challengeRead_le

/--
info: 'Fri.Spec.Extractor.profile_extractProgram_finalPolynomialRead' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Fri.Spec.Extractor.profile_extractProgram_finalPolynomialRead

/--
info: 'Fri.Spec.Extractor.profile_extractProgram_add_sub_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Fri.Spec.Extractor.profile_extractProgram_add_sub_le

/--
info: 'Fri.Spec.Extractor.profile_extractProgram_mul_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Fri.Spec.Extractor.profile_extractProgram_mul_le

/--
info: 'Fri.Spec.Extractor.profile_extractProgram_eq_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Fri.Spec.Extractor.profile_extractProgram_eq_le

/--
info: 'Fri.Spec.knowledgeSoundnessWithResources_extract_nodal' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Fri.Spec.knowledgeSoundnessWithResources_extract_nodal

/-! Take eight binary folds with terminal degree bound one on a domain of size `2 ^ 9`. Then
there are `D = 256` final nodes and the rate is `1 / 2`, so `hrate` allows `min θ δ ≤ 1 / 2`.
The nodal budgets charge far fewer additions than the Lagrange-basis ones. -/

example : CompPoly.Arithmetic.nodalInterpolationProfileBound 256 .add = 327936 := by
  decide

example : CompPoly.Arithmetic.interpolationProfileBound 256 .add = 17169152 := by
  decide

example : Fri.Spec.Extractor.extractorNodalProfileBound 9 (fun _ : Fin 8 ↦ (1 : ℕ+)) 1
    (.inl .add) = 426752 := by
  decide

example : Fri.Spec.Extractor.extractorProfileBound 9 (fun _ : Fin 8 ↦ (1 : ℕ+)) 1
    (.inl .add) = 17267968 := by
  decide

/--
info: 'Fri.Spec.knowledgeSoundnessWithResources_extract' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Fri.Spec.knowledgeSoundnessWithResources_extract

/--
info: 'Fri.Spec.Extractor.extractorProfileBound_le_domainEnvelope' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Fri.Spec.Extractor.extractorProfileBound_le_domainEnvelope

/--
info: 'Fri.Spec.knowledgeSoundnessWithResources_extract_domainEnvelope' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Fri.Spec.knowledgeSoundnessWithResources_extract_domainEnvelope

open Fri.Spec.Extractor in
example (N : ℕ) : extractorDomainEnvelope N (.inr .wordRead) = 2 * N ^ 2 + N := by
  simp [extractorDomainEnvelope, extractorDomainPolynomial]

/--
info: 'Fri.Spec.Extractor.natDegree_extractorDomainPolynomial_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Fri.Spec.Extractor.natDegree_extractorDomainPolynomial_le

/-! The degree bound of four is attained in the multiplication coordinate. Retained-word reads
grow only quadratically. -/

open Fri.Spec.Extractor in
example : (extractorDomainPolynomial (.inl .mul)).natDegree = 4 := by
  simp only [extractorDomainPolynomial]
  compute_degree!

open Fri.Spec.Extractor in
example : (extractorDomainPolynomial (.inr .wordRead)).natDegree = 2 := by
  simp only [extractorDomainPolynomial]
  compute_degree!

/-! The envelope covers every schedule at once. At `N = 2 ^ 9` its addition coordinate is far
above the budget of eight binary folds checked above. -/

open Fri.Spec.Extractor in
example : extractorDomainEnvelope (2 ^ 9) (.inl .add) = 688402989056 := by
  norm_num [extractorDomainEnvelope, extractorDomainPolynomial]
