/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/

import ArkLib.Interactive.Security.RoundByRound.Tree
import ArkLib.ProofSystem.Sumcheck.Indexed
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.Roots

/-!
# Acceptance tests for `RBRTree`

1. Re-proves `Sumcheck.indexedVerifier_rbrSoundness` (all `n` rounds over an indexed domain) via
   `RBRTree.oracleVerifier_rbrSoundness`, replacing cursor/prefix boilerplate with a direct
   recursive `RBRTree`.
2. Proves round-by-round soundness of a plain 1-round polynomial-claim verifier via
   `RBRTree.verifier_rbrSoundness` (`PlainPoly`, `plainRoles`).
3. Checks that the main soundness theorems and test theorems depend only on standard axioms.
-/

open scoped ENNReal NNReal
open Polynomial PFunctor FreeM Interactive Interaction Interaction.TwoParty.Lens
  OracleComp OracleSpec MeasureTheory

namespace Security.RoundByRoundTreeTests

/-! ### Sumcheck indexed RBR soundness via `RBRTree` -/

section SumcheckIndexed

open MvPolynomial

variable {R : Type} [CommSemiring R] [IsDomain R] [Fintype R] [DecidableEq R] [SampleableType R]
  {deg n d : ℕ} (D : Fin d → R)

/-- Recursive `RBRTree` witness for `n`-round indexed Sumcheck over `D`, without `foldPrefix` or
`Cursor.Spine` boilerplate. -/
noncomputable def buildIndexedRBR (p : R⦃≤ deg⦄[X Fin n]) :
    (k : ℕ) → (st : Option (Sumcheck.IndexedClaim R n k)) →
    RBRTree oracleRoles (Sumcheck.protocol R deg k) (Sumcheck.indexedGood D p k st)
      (fun tr => ∃ t,
        Sumcheck.indexedVerdict D k st tr = some t ∧ p.val.eval t.challenges = t.target)
      (Sumcheck.indexedDraw (R := R) (deg := deg) k)
      (fun _ => (((deg : ℝ≥0) / Fintype.card R : ℝ≥0) : ℝ≥0∞))
  | 0, st => .done fun hfalse hacc => by
      have h0 : ∃ t, st.map Sumcheck.IntervalClaim.finish = some t ∧
          p.val.eval t.challenges = t.target := by
        cases st with
        | none => rcases hacc with ⟨_, h, _⟩; simp at h
        | some st => exact hacc
      exact hfalse ((Sumcheck.indexedGood_zero D p st).mpr h0)
  | k + 1, st =>
      .oracleKeep fun msg =>
      .oracleChallenge (fun r => Sumcheck.indexedGood D p k (Sumcheck.indexedNext D st msg r))
        (fun hfalse => by
          have hs : drawChild oracleRoles (Sumcheck.indexedDraw (R := R) (deg := deg) (k + 1))
              msg ⟨.inl ⟨⟩, rfl⟩ = ($ᵗ R) :=
            rfl
          rw [hs]
          let _ : MeasurableSpace R := ⊤
          rw [← prEvent_eq_evalDist_of_discrete]
          have hsub :
              (fun r : R => Sumcheck.indexedGood D p k (Sumcheck.indexedNext D st msg r)) =
              (fun r : R => ¬ Sumcheck.indexedGood D p (k + 1) st ∧
                Sumcheck.indexedGood D p k (Sumcheck.indexedNext D st msg r)) := by
            funext r
            simp only [hfalse, not_false_eq_true, true_and]
          rw [hsub]
          exact Sumcheck.indexedGood_flip_le D p st msg)
        fun r =>
          (buildIndexedRBR p k (Sumcheck.indexedNext D st msg r)).weaken (fun h => h)
            (fun tail hacc => by rw [Sumcheck.indexedVerdict_succ] at hacc; exact hacc)

/-- Re-proof of `Sumcheck.indexedVerifier_rbrSoundness` via
`RBRTree.oracleVerifier_rbrSoundness`. -/
theorem indexedVerifier_rbrSoundness_via_RBRTree :
    (Sumcheck.indexedVerifier R deg n D).rbrSoundness
      (Sumcheck.indexedInputRelation D).language
      (Sumcheck.indexedOutputRelation (R := R) (deg := deg) (n := n)).language
      (Sumcheck.indexedDraw (R := R) (deg := deg) n)
      (fun _ => (((deg : ℝ≥0) / Fintype.card R : ℝ≥0) : ℝ≥0∞)) := by
  refine RBRTree.oracleVerifier_rbrSoundness (Sumcheck.indexedVerifier R deg n D) _ _ _ _ ?_
  rintro ⟨stmt, data⟩ hnotIn
  refine (buildIndexedRBR D (data ()) n (some (Sumcheck.IndexedClaim.initial stmt))).weaken
    ?_ (fun tr hacc => Sumcheck.indexed_validAcceptance D ⟨stmt, data⟩ tr hacc)
  intro _ ⟨cur, hcur, hrel⟩
  apply hnotIn
  refine (Set.mem_language_iff _ _).mpr ⟨(), ?_⟩
  cases hcur
  exact hrel

end SumcheckIndexed

/-! ### Plain-mode RBR test -/

section PlainRBR

/-- Plain 1-round protocol: prover sends a degree-`deg` univariate polynomial `g`, verifier sends a
challenge `r`. -/
abbrev plainPolyProto (R : Type) [Semiring R] (deg : ℕ) : Protocol :=
  Protocol.message R⦃≤ deg⦄[X] fun _ => Protocol.challenge R Protocol.done

/-- Plain 1-round verifier checking `g(0) + g(1) = claim` and outputting `(f, r, g(r))`. -/
def plainSumcheckVerifier (R : Type) [CommRing R] [DecidableEq R] (deg : ℕ) :
    Verifier ([]ₒ : OracleSpec PEmpty.{1}) (plainPolyProto R deg)
      (R⦃≤ deg⦄[X] × R) (R⦃≤ deg⦄[X] × R × R) where
  verify stmt tr := OptionT.mk (pure (
    let g := tr.1
    let r := tr.2.1
    if g.1.eval 0 + g.1.eval 1 = stmt.2 then some (stmt.1, r, g.1.eval r) else none))

/-- Input language: `f(0) + f(1) = claim`. -/
def plainInLang (R : Type) [CommRing R] (deg : ℕ) : Set (R⦃≤ deg⦄[X] × R) :=
  {x | x.1.1.eval 0 + x.1.1.eval 1 = x.2}

/-- Output language: `f(r) = val`. -/
def plainOutLang (R : Type) [CommRing R] (deg : ℕ) : Set (R⦃≤ deg⦄[X] × R × R) :=
  {y | y.1.1.eval y.2.1 = y.2.2}

/-- Uniform challenge draw for `plainPolyProto`. -/
def plainUniformDraw (R : Type) [Semiring R] [SampleableType R] (deg : ℕ) :
    QueryImpl (challengeSpec plainRoles (plainPolyProto R deg)) ProbComp :=
  ⟨fun
    | ⟨.inl ⟨⟩, h⟩ => nomatch h
    | ⟨.inr ⟨_, .inl ⟨⟩⟩, _⟩ => (SampleableType.selectElem : ProbComp R)
    | ⟨.inr ⟨_, .inr ⟨⟨⟩, n⟩⟩, _⟩ => n.elim⟩

/-- Plain-mode RBR soundness proved via `RBRTree.verifier_rbrSoundness` and `RBRTree.plain*`
smart constructors. -/
theorem plainSumcheckVerifier_rbrSoundness {R : Type} [Field R] [Fintype R] [DecidableEq R]
    [SampleableType R] (deg : ℕ) :
    (plainSumcheckVerifier R deg).rbrSoundness (σ := Unit) QueryImpl.empty
      (plainInLang R deg) (plainOutLang R deg)
      (plainUniformDraw R deg)
      (fun _ => (((deg : ℝ≥0) / Fintype.card R : ℝ≥0) : ℝ≥0∞)) := by
  refine RBRTree.verifier_rbrSoundness (plainSumcheckVerifier R deg) QueryImpl.empty _ _ _ _ ?_
  rintro ⟨f, claim⟩ hnotIn
  refine .plainMessageKeep fun g => ?_
  let bad : R → Prop := fun r =>
    g.1.eval 0 + g.1.eval 1 = claim ∧ f.1.eval r = g.1.eval r
  refine .plainChallenge bad ?_ fun r => .done ?_
  · intro _
    let _ : MeasurableSpace R := ⊤
    by_cases hsum : g.1.eval 0 + g.1.eval 1 = claim
    · have hne : f.1 - g.1 ≠ 0 := by
        intro hz
        have heq : f.1 = g.1 := sub_eq_zero.mp hz
        exact hnotIn (by change f.1.eval 0 + f.1.eval 1 = claim; rw [heq, hsum])
      have hdeg : (f.1 - g.1).natDegree ≤ deg :=
        le_trans (Polynomial.natDegree_sub_le _ _)
          (max_le (Polynomial.mem_degreeLE.mp f.2 |> Polynomial.natDegree_le_of_degree_le)
                  (Polynomial.mem_degreeLE.mp g.2 |> Polynomial.natDegree_le_of_degree_le))
      have hsub : {r : R | bad r} ⊆ ((f.1 - g.1).roots.toFinset : Set R) := by
        intro r ⟨_, hr⟩
        simp only [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hne,
          Polynomial.IsRoot.def, Polynomial.eval_sub, sub_eq_zero]
        exact hr
      change 𝒟[(SampleableType.selectElem : ProbComp R)] {r | bad r} ≤ _
      calc 𝒟[(SampleableType.selectElem : ProbComp R)] {r | bad r}
          ≤ 𝒟[(SampleableType.selectElem : ProbComp R)]
              {r : R | r ∈ (f.1 - g.1).roots.toFinset} := measure_mono hsub
        _ = ((f.1 - g.1).roots.toFinset.card : ℝ≥0∞) / Fintype.card R := by
            rw [SampleableType.evalDist_selectElem_eq_uniform,
              ProbabilityTheory.uniformOn_univ_apply_setOf]
            congr 3
            ext x
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        _ ≤ (((deg : ℝ≥0) / Fintype.card R : ℝ≥0) : ℝ≥0∞) := by
            rw [ENNReal.coe_div (Nat.cast_ne_zero.mpr Fintype.card_ne_zero),
              ENNReal.coe_natCast, ENNReal.coe_natCast]
            gcongr
            exact_mod_cast le_trans (Multiset.toFinset_card_le _)
              (le_trans (Polynomial.card_roots' _) hdeg)
    · have hempty : {r : R | bad r} = ∅ := by
        ext r
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        rintro ⟨hs, _⟩
        exact hsum hs
      change 𝒟[(SampleableType.selectElem : ProbComp R)] {r | bad r} ≤ _
      rw [hempty, measure_empty]
      exact zero_le
  · intro hnotBad hacc
    rw [Verifier.validAcceptance_iff_support] at hacc
    rcases hacc with ⟨_, ⟨f', r', v'⟩, _, hsup, hout⟩
    dsimp only [plainSumcheckVerifier, OptionT.run, OptionT.mk] at hsup
    simp only [simulateQ_pure, StateT.run_pure, support_pure,
      Set.mem_singleton_iff, Prod.mk.injEq] at hsup
    obtain ⟨hsome, _⟩ := hsup
    by_cases hsum : g.1.eval 0 + g.1.eval 1 = claim
    · simp only [hsum, ↓reduceIte, Option.some.injEq] at hsome
      rcases hsome with ⟨rfl, rfl, rfl⟩
      exact hnotBad ⟨hsum, hout⟩
    · simp only [hsum, ↓reduceIte, reduceCtorEq] at hsome

private instance : Fact (Nat.Prime 5) := ⟨by decide⟩

/-- Executable caller exercising `plainSumcheckVerifier` code generation over `ZMod 5`. -/
def runPlainSumcheckVerifierZMod5 (stmt : (ZMod 5)⦃≤ 1⦄[X] × ZMod 5)
    (tr : Transcript (plainPolyProto (ZMod 5) 1)) :
    Option ((ZMod 5)⦃≤ 1⦄[X] × ZMod 5 × ZMod 5) :=
  simulateQ (QueryImpl.empty : QueryImpl []ₒ Id)
    (((plainSumcheckVerifier (ZMod 5) 1).verify stmt tr).run)

example (g : (ZMod 5)⦃≤ 1⦄[X]) (r : ZMod 5) (h : g.1.eval 0 + g.1.eval 1 = 0) :
    (runPlainSumcheckVerifierZMod5 (g, 0) ⟨g, ⟨r, ⟨⟩⟩⟩).isSome = true := by
  simp [runPlainSumcheckVerifierZMod5, plainSumcheckVerifier, h]
  rfl

example (g : (ZMod 5)⦃≤ 1⦄[X]) (r : ZMod 5) (h : g.1.eval 0 + g.1.eval 1 ≠ 0) :
    runPlainSumcheckVerifierZMod5 (g, 0) ⟨g, ⟨r, ⟨⟩⟩⟩ = none := by
  simp [runPlainSumcheckVerifierZMod5, plainSumcheckVerifier, h]
  rfl

/-- Concrete instance of `plainSumcheckVerifier_rbrSoundness` with error bound `1 / 5 < 1`. -/
theorem plainSumcheckVerifier_rbrSoundness_zmod5 :
    (plainSumcheckVerifier (ZMod 5) 1).rbrSoundness (σ := Unit) QueryImpl.empty
      (plainInLang (ZMod 5) 1) (plainOutLang (ZMod 5) 1)
      (plainUniformDraw (ZMod 5) 1)
      (fun _ => (((1 : ℝ≥0) / 5 : ℝ≥0) : ℝ≥0∞)) := by
  simpa using plainSumcheckVerifier_rbrSoundness (R := ZMod 5) 1

example : (((1 : ℝ≥0) / 5 : ℝ≥0) : ℝ≥0∞) < 1 := by norm_num

end PlainRBR

end Security.RoundByRoundTreeTests

/-! ### Axiom checks -/

run_cmd do
  for decl in [``Interactive.RBRTree.stateAt_proverMove,
      ``Interactive.RBRTree.stateAt_fullTranscript,
      ``Interactive.RBRTree.stateAt_challengeBound,
      ``Interactive.RBRTree.toRbrSoundness,
      ``Interactive.RBRTree.verifier_rbrSoundness,
      ``Interactive.RBRTree.oracleVerifier_rbrSoundness,
      ``Security.RoundByRoundTreeTests.indexedVerifier_rbrSoundness_via_RBRTree,
      ``Security.RoundByRoundTreeTests.plainSumcheckVerifier_rbrSoundness,
      ``Security.RoundByRoundTreeTests.plainSumcheckVerifier_rbrSoundness_zmod5] do
    for ax in ← Lean.collectAxioms decl do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax} in {decl}"
