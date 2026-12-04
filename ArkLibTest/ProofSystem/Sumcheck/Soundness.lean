/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
import ArkLib.ProofSystem.Sumcheck.LegacySoundness
import ArkLibTest.ProofSystem.Sumcheck.SingleRound
import Mathlib.Algebra.Field.ZMod

/-!
# Soundness of Sumcheck in the interaction layer

Exact probabilities of one-round runs against committed provers, and instances of the
transferred soundness theorem: committed, randomized and adaptive provers on false claims.
-/

namespace Sumcheck.SoundnessTest

open Polynomial PFunctor Interactive Interaction Interaction.TwoParty.Lens Interactive.Oracle
  OracleComp OracleSpec ProtocolSpec MeasureTheory Interactive.Legacy
  Sumcheck.SingleRoundTest
open scoped ENNReal NNReal

noncomputable section

/-- The event that the verifier accepts a statement of the final Sumcheck language. -/
def accepted {R : Type} [CommSemiring R] {deg n : ℕ} {d : ℕ} (D : Fin d ↪ R)
    {Out : Transcript oracleRoles (protocol R deg n) → Type} :
    Set (Outcome oracleRoles (protocol R deg n) Out
      (fun _ => Spec.StatementRound R n (Fin.last n) × (∀ i, Spec.OracleStatement R n deg i))) :=
  {⟨_, _, decision⟩ |
    ∃ t, decision = some t ∧ t ∈ (Spec.relationRound R n deg D (Fin.last n)).language}

/-- The soundness event of the Sumcheck languages is the acceptance event. -/
theorem soundnessEvent_eq {R : Type} [CommSemiring R] {deg n : ℕ} {d : ℕ} (D : Fin d ↪ R)
    {Out : Transcript oracleRoles (protocol R deg n) → Type} :
    {⟨_, _, decision⟩ : Outcome oracleRoles (protocol R deg n) Out
        (fun _ => Spec.StatementRound R n (Fin.last n) × (∀ i, Spec.OracleStatement R n deg i)) |
      ∃ t, decision = some t ∧
        t ∈ (legacyLang (Spec.relationRound R n deg D (Fin.last n)).language).language} =
      accepted D := by
  ext obs
  exact exists_congr fun t => and_congr_right fun _ => legacyLang_language _ t

/-! ## Rejection -/

section Rejection

variable {R : Type} [CommSemiring R] [DecidableEq R] [SampleableType R] {deg : ℕ} {d : ℕ}
  (D : Fin d ↪ R) {ι : Type} (amb : OracleSpec ι) (world : StatefulOracle unifSpec amb)

omit [SampleableType R] in
/-- A committed message whose sum over the domain misses the target is rejected with probability
one, for every challenge implementation. -/
theorem rejection_one {Out : Type}
    (ch : QueryImpl (challengeSpec oracleRoles (protocol R deg 1)) ProbComp)
    (q : R⦃≤ deg⦄[X]) (finish : R → Out) (c₀ : R)
    (stmt : Spec.StatementRound R 1 0) (oStmt : ∀ i, Spec.OracleStatement R 1 deg i)
    (h : ∑ x ∈ Finset.univ.map D, q.val.eval x ≠ stmt.target) :
    letI : MeasurableSpace (Outcome1 (R := R) (deg := deg) Out) := ⊤
    𝒟[(world.prod (.ofStateless ch)).experiment
      (liftComp ((verifier R deg 1 D amb).run stmt oStmt
        (oneRound amb q finish c₀)) _)] {obs | obs.2.2 = none} = 1 := by
  let : MeasurableSpace R := ⊤
  rw [outcome_oneRound]
  have hall : outcome1 amb D q finish stmt oStmt ⁻¹' {obs | obs.2.2 = none} = Set.univ := by
    refine Set.eq_univ_of_forall fun c => ?_
    change Option.map _ _ = none
    rw [verdict_fail amb D stmt q c h]
    rfl
  erw [hall]
  exact OracleComp.evalDist_apply_univ_eq_one _

end Rejection

/-! ## Universal one-round soundness -/

-- Migration rows: Sumcheck Interactive/Soundness #25–#28.

section Universal

variable {R : Type} [Field R] [Fintype R] [DecidableEq R] [SampleableType R] {deg : ℕ} {d : ℕ}
  (D : Fin d ↪ R) {ι : Type} (amb : OracleSpec ι) {σ : Type}
  (init : ProbComp σ) (impl : QueryImpl amb (StateT σ ProbComp))

/-- Against every prover, a false one-round claim is accepted into the final language with
probability at most `deg / |R|`. -/
theorem oneRound_soundness {Out : Transcript oracleRoles (protocol R deg 1) → Type}
    (P : Prover oracleRoles amb (protocol R deg 1) Out)
    (stmt : Spec.StatementRound R 1 0) (oStmt : ∀ i, Spec.OracleStatement R 1 deg i)
    (hfalse : (stmt, oStmt) ∉ (Spec.relationRound R 1 deg D 0).language) :
    letI : MeasurableSpace (Outcome oracleRoles (protocol R deg 1) Out
      (fun _ => Spec.StatementRound R 1 (Fin.last 1) × (∀ i, Spec.OracleStatement R 1 deg i))) := ⊤
    𝒟[((StatefulOracle.mk _ init impl).prod
      (@StatefulOracle.fresh _ _ (challengeSampleable R deg 1))).experiment
        (liftComp ((verifier R deg 1 D amb).run stmt oStmt P) _)] (accepted D) ≤
      (((deg : ℝ≥0) / Fintype.card R : ℝ≥0) : ℝ≥0∞) := by
  let : MeasurableSpace (Outcome oracleRoles (protocol R deg 1) Out
      (fun _ => Spec.StatementRound R 1 (Fin.last 1) × (∀ i, Spec.OracleStatement R 1 deg i))) := ⊤
  let : MeasurableSpace (Spec.StatementRound R 1 0 × ∀ i, Spec.OracleStatement R 1 deg i) := ⊤
  have hs := verifier_soundness_rounds_of_legacy R deg 1 D amb ⟨_, init, impl⟩ Out
  rw [Interactive.OracleVerifier.classicalModel, AdversaryModel.soundness_ofFamily_iff] at hs
  have h := hs (stmt, oStmt) hfalse
    (P.simulate (QueryImpl.ofLift amb (OracleComp (unifSpec + amb))))
  rw [OracleVerifier.runWithCoins_liftProver] at h
  rw [Nat.cast_one, one_mul] at h
  exact h

/-- A committed message obeys the one-round bound. -/
theorem committed_soundness {Out : Type} (q : R⦃≤ deg⦄[X]) (finish : R → Out) (c₀ : R)
    (stmt : Spec.StatementRound R 1 0) (oStmt : ∀ i, Spec.OracleStatement R 1 deg i)
    (hfalse : (stmt, oStmt) ∉ (Spec.relationRound R 1 deg D 0).language) :
    letI : MeasurableSpace (Outcome1 (R := R) (deg := deg) Out) := ⊤
    𝒟[((StatefulOracle.mk _ init impl).prod
      (@StatefulOracle.fresh _ _ (challengeSampleable R deg 1))).experiment
        (liftComp ((verifier R deg 1 D amb).run stmt oStmt (oneRound amb q finish c₀)) _)]
      (accepted D) ≤
      (((deg : ℝ≥0) / Fintype.card R : ℝ≥0) : ℝ≥0∞) :=
  oneRound_soundness D amb init impl _ stmt oStmt hfalse

/-- The prover that obtains its message from an ambient computation and commits to it. -/
def randomCommitted {Out : Type} (commit : OracleComp amb (R⦃≤ deg⦄[X])) (finish : R → Out)
    (c₀ : R) : Prover oracleRoles amb (protocol R deg 1) (fun _ => Out) :=
  show OracleComp amb _ from commit >>= fun q => oneRound amb q finish c₀

/-- A message committed by an arbitrary ambient computation, sampled before the round, obeys
the same bound. -/
theorem randomCommitment_soundness {Out : Type} (commit : OracleComp amb (R⦃≤ deg⦄[X]))
    (finish : R → Out) (c₀ : R)
    (stmt : Spec.StatementRound R 1 0) (oStmt : ∀ i, Spec.OracleStatement R 1 deg i)
    (hfalse : (stmt, oStmt) ∉ (Spec.relationRound R 1 deg D 0).language) :
    letI : MeasurableSpace (Outcome1 (R := R) (deg := deg) Out) := ⊤
    𝒟[((StatefulOracle.mk _ init impl).prod
      (@StatefulOracle.fresh _ _ (challengeSampleable R deg 1))).experiment
        (liftComp ((verifier R deg 1 D amb).run stmt oStmt
          (randomCommitted amb commit finish c₀)) _)] (accepted D) ≤
      (((deg : ℝ≥0) / Fintype.card R : ℝ≥0) : ℝ≥0∞) :=
  oneRound_soundness D amb init impl _ stmt oStmt hfalse

end Universal

/-! ## A cheating committed message over `ZMod 17` -/

-- Migration row: Sumcheck Interactive/Soundness #3.

/-- Seventeen is prime. -/
instance : Fact (Nat.Prime 17) := ⟨by decide⟩

/-- The field with seventeen elements. -/
abbrev K := ZMod 17

/-- The domain `{0}`. -/
def D₀₁₇ : Fin 1 ↪ K := ⟨fun _ => 0, fun _ _ _ => Subsingleton.elim _ _⟩

@[simp] theorem D₀₁₇_apply (i : Fin 1) : D₀₁₇ i = 0 := rfl

/-- The polynomial `X₀` in one variable over `ZMod 17`. -/
def polyXK : Spec.OracleStatement K 1 1 () :=
  ⟨MvPolynomial.X 0, by
    rw [MvPolynomial.mem_restrictDegree]
    intro s hs i
    rw [MvPolynomial.support_X, Finset.mem_singleton] at hs
    subst hs
    rw [Finsupp.single_apply]
    split_ifs <;> omega⟩

/-- The constant cheating message one. -/
def cheating : K⦃≤ 1⦄[X] := ⟨1, Polynomial.mem_degreeLE.mpr (by
  rw [← C_1]; exact degree_C_le.trans (by exact_mod_cast Nat.zero_le _))⟩

/-- The claim that `X₀` sums to one over `{0}` is false: the sum is zero. -/
theorem claim_false :
    ((⟨1, Fin.elim0⟩, fun _ => polyXK) : Spec.StatementRound K 1 0 × _) ∉
      (Spec.relationRound K 1 1 D₀₁₇ 0).language := by
  simp [Set.language, Spec.relationRound, polyXK, D₀₁₇_apply]

/-- The committed cheating message on the false claim is accepted into the final language with
probability at most `1/17`. -/
example {σ Out : Type} (init : ProbComp σ) (impl : QueryImpl ambient (StateT σ ProbComp))
    (finish : K → Out) (c₀ : K) :
    letI : MeasurableSpace (Outcome1 (R := K) (deg := 1) Out) := ⊤
    𝒟[((StatefulOracle.mk _ init impl).prod
      (@StatefulOracle.fresh _ _ (challengeSampleable K 1 1))).experiment
        (liftComp ((verifier K 1 1 D₀₁₇ ambient).run ⟨1, Fin.elim0⟩ (fun _ => polyXK)
          (oneRound ambient cheating finish c₀)) _)] (accepted D₀₁₇) ≤ 1 / 17 := by
  refine (committed_soundness D₀₁₇ ambient init impl cheating finish c₀ _ _ claim_false).trans ?_
  rw [ZMod.card]
  norm_num

/-! ## Exact probabilities over `ZMod 5` -/

section Exact

open Sumcheck.CompletenessTest

/-- Five is prime. -/
instance : Fact (Nat.Prime 5) := ⟨by decide⟩

variable {Out : Type} (finish : F → Out) (c₀ : F)

/-- The zero message. -/
def msgZero (deg : ℕ) : F⦃≤ deg⦄[X] := ⟨0, Polynomial.mem_degreeLE.mpr (by simp)⟩

-- Migration rows: Sumcheck Interactive/Soundness #5, #15.

/-- A failed sum check rejects with probability one: the zero message on the false claim that
the zero polynomial sums to one over `{0, 1}`. -/
theorem rejection_probability {σ : Type} (init : ProbComp σ)
    (impl : QueryImpl ambient (StateT σ ProbComp)) :
    letI : MeasurableSpace (Outcome1 (R := F) (deg := 1) Out) := ⊤
    𝒟[((StatefulOracle.mk _ init impl).prod
      (@StatefulOracle.fresh _ _ (challengeSampleable F 1 1))).experiment
        (liftComp ((verifier F 1 1 D₂ ambient).run (claim 1) (fun _ => poly0 1)
          (oneRound ambient (msgZero 1) finish c₀)) _)] {obs | obs.2.2 = none} = 1 :=
  rejection_one D₂ ambient ⟨_, init, impl⟩ (@challengeQueryImpl _ oracleRoles (protocol F 1 1)
    (challengeSampleable F 1 1)) (msgZero 1)
    finish c₀ (claim 1) (fun _ => poly0 1) (by
    simp [msgZero, claim])

-- Migration rows: Sumcheck Interactive/Soundness #6, #16.

/-- Exactly the challenge zero repairs the false claim that the zero polynomial sums to one over
`{0, 1}` with the message `X`: the final language is reached with probability exactly `1/5`. -/
theorem exact_repair_probability (impl : QueryImpl ambient (StateT Unit ProbComp)) :
    letI : MeasurableSpace (Outcome1 (R := F) (deg := 1) Out) := ⊤
    𝒟[((StatefulOracle.mk _ (pure ()) impl).prod
      (@StatefulOracle.fresh _ _ (challengeSampleable F 1 1))).experiment
        (liftComp ((verifier F 1 1 D₂ ambient).run (claim 1) (fun _ => poly0 1)
          (oneRound ambient msgX finish c₀)) _)] (accepted D₂) = 1 / 5 := by
  let : MeasurableSpace F := ⊤
  have : MeasurableSingletonClass F := ⟨fun _ => MeasurableSpace.measurableSet_top⟩
  rw [StatefulOracle.fresh, outcome_oneRound]
  have hpass (c : F) := verdict_pass ambient D₂ (claim 1) msgX c (by
    simp [msgX, D₂, claim, Fin.sum_univ_two])
  have h : outcome1 ambient D₂ msgX finish (claim 1) (fun _ => poly0 1) ⁻¹' accepted D₂ =
      {0} := by
    ext c
    change (∃ t, Option.map _ _ = some t ∧ _) ↔ _
    rw [hpass c]
    simp only [Option.map_some, Option.some.injEq, exists_eq_left']
    have hch : Fin.snoc (claim 1).challenges c = fun _ : Fin 1 => c :=
      funext fun i => by fin_cases i; rfl
    have hX : msgX.val.eval c = c := by simp [msgX]
    have hiff := relationLast_iff D₂ (poly0 1) (msgX.val.eval c) c
    rw [eval_poly0] at hiff
    rw [hch, Set.mem_singleton_iff]
    constructor
    · rintro ⟨⟨a, ⟨⟩⟩, hw, rfl⟩
      exact ((hiff.1 hw).trans hX).symm
    · rintro rfl
      exact ⟨(_, ()), hiff.2 hX.symm, rfl⟩
  rw [h]
  change 𝒟[($ᵗ F : ProbComp F)] _ = _
  rw [SampleableType.evalDist_uniformSample_eq_encard_div, Set.encard_singleton, ZMod.card]
  norm_num

-- Migration rows: Sumcheck Interactive/Soundness #12, #23.

/-- Over the empty domain every message sums to zero, so every message rejects the target one
with probability one. -/
theorem empty_domain_rejection {σ : Type} (init : ProbComp σ)
    (impl : QueryImpl ambient (StateT σ ProbComp)) (p : Spec.OracleStatement F 1 1 ())
    (q : F⦃≤ 1⦄[X]) :
    letI : MeasurableSpace (Outcome1 (R := F) (deg := 1) Out) := ⊤
    𝒟[((StatefulOracle.mk _ init impl).prod
      (@StatefulOracle.fresh _ _ (challengeSampleable F 1 1))).experiment
        (liftComp ((verifier F 1 1 D₀ ambient).run (claim 1) (fun _ => p)
          (oneRound ambient q finish c₀)) _)] {obs | obs.2.2 = none} = 1 :=
  rejection_one D₀ ambient ⟨_, init, impl⟩ (@challengeQueryImpl _ oracleRoles (protocol F 1 1)
    (challengeSampleable F 1 1)) q finish c₀
    (claim 1) (fun _ => p) (by
    rw [Finset.univ_eq_empty, Finset.map_empty, Finset.sum_empty]
    exact (by decide : (0 : F) ≠ 1))

-- Migration rows: Sumcheck Interactive/Soundness #10, #21.


-- Migration rows: Sumcheck Interactive/Soundness #7, #8, #9, #11.

/-- The degree-one message carrier excludes `X ^ 2`. -/
theorem excludes_quadratic : (X ^ 2 : F[X]) ∉ Polynomial.degreeLE F 1 := by
  rw [Polynomial.mem_degreeLE, Polynomial.degree_X_pow]
  decide

/-- A degree-two message chosen with knowledge of the challenge `r`: it passes the false claim
that the zero polynomial sums to one over `{0, 1}` and vanishes at `r`. -/
def adaptive (r : F) : F⦃≤ 2⦄[X] :=
  if r = 1 then ⟨1 - X, Polynomial.mem_degreeLE.mpr (by
    apply Polynomial.degree_le_of_natDegree_le
    exact (Polynomial.natDegree_sub_le _ _).trans (by simp))⟩
  else ⟨C (1 - r)⁻¹ * (X * (X - C r)), Polynomial.mem_degreeLE.mpr (by
    apply Polynomial.degree_le_of_natDegree_le
    apply (Polynomial.natDegree_mul_le).trans
    simp only [Polynomial.natDegree_C, zero_add]
    apply (Polynomial.natDegree_mul_le).trans
    simp)⟩

/-- The adaptive polynomial has endpoint sum one. -/
theorem adaptive_endpoints (r : F) :
    (adaptive r).val.eval 0 + (adaptive r).val.eval 1 = 1 := by
  by_cases h : r = 1
  · simp [adaptive, h]
  · simp [adaptive, h, sub_ne_zero.mpr (Ne.symm h)]

/-- The adaptive polynomial vanishes at the selected challenge. -/
theorem adaptive_hits (r : F) : (adaptive r).val.eval r = 0 := by
  by_cases h : r = 1 <;> simp [adaptive, h]

open Classical in
/-- The challenge implementation that answers the challenge of a one-round run with `r`. -/
def fixedAt (r : F) : QueryImpl (challengeSpec oracleRoles (protocol F 2 1)) ProbComp where
  toFun c :=
    if h : c = headNode 0 then
      h ▸ (pure r : ProbComp ((challengeSpec oracleRoles (protocol F 2 1)).Range (headNode 0)))
    else @challengeQueryImpl _ oracleRoles (protocol F 2 1) (challengeSampleable F 2 1) c

/-- If the challenge is sampled before the message, the adaptive message reaches the final
language with probability one: the order of sampling matters. -/
theorem challenge_first_probability (impl : QueryImpl ambient (StateT Unit ProbComp)) :
    letI : MeasurableSpace (Outcome1 (R := F) (deg := 2) Out) := ⊤
    𝒟[($ᵗ F) >>= fun r => ((StatefulOracle.mk _ (pure ()) impl).prod
      (.ofStateless (fixedAt r))).experiment
        (liftComp ((verifier F 2 1 D₂ ambient).run (claim 1) (fun _ => poly0 2)
          (oneRound ambient (adaptive r) finish c₀)) _)] (accepted D₂) = 1 := by
  let : MeasurableSpace (Outcome1 (R := F) (deg := 2) Out) := ⊤
  let : MeasurableSpace F := ⊤
  have hprog : (($ᵗ F) >>= fun r => ((StatefulOracle.mk _ (pure ()) impl).prod
    (.ofStateless (fixedAt r))).experiment
      (liftComp ((verifier F 2 1 D₂ ambient).run (claim 1) (fun _ => poly0 2)
        (oneRound ambient (adaptive r) finish c₀)) _)) =
      (fun r => outcome1 ambient D₂ (adaptive r) finish (claim 1) (fun _ => poly0 2) r) <$>
        ($ᵗ F) := by
    rw [map_eq_bind_pure_comp]
    refine bind_congr fun r => ?_
    rw [run_oneRound, experiment_drawOne]
    simp only [fixedAt, dite_true]
    rfl
  rw [hprog, evalDist_map _ measurable_from_top,
    Measure.map_apply measurable_from_top MeasurableSpace.measurableSet_top]
  have hall : (fun r => outcome1 ambient D₂ (adaptive r) finish (claim 1) (fun _ => poly0 2) r) ⁻¹'
      accepted D₂ = Set.univ := by
    refine Set.eq_univ_of_forall fun r => ?_
    change ∃ t, Option.map _ _ = some t ∧ _
    rw [verdict_pass ambient D₂ (claim 1) (adaptive r) r (by
      simpa [D₂, claim, Fin.sum_univ_two] using adaptive_endpoints r)]
    have hch : Fin.snoc (claim 1).challenges r = fun _ : Fin 1 => r :=
      funext fun i => by fin_cases i; rfl
    have hrel : (((⟨(adaptive r).val.eval r, fun _ => r⟩ : Spec.StatementRound F 1 (Fin.last 1)),
        fun _ => poly0 2), ()) ∈ Spec.relationRound F 1 2 D₂ (Fin.last 1) := by
      rw [relationLast_iff, eval_poly0, adaptive_hits]
    rw [hch]
    exact ⟨_, rfl, _, hrel, rfl⟩
  rw [hall]
  exact OracleComp.evalDist_apply_univ_eq_one _

/-- The challenge-first success exceeds the fresh-challenge bound `2 / 5` of one round with
degree-two messages over `F`. -/
theorem fresh_bound_lt_one : (2 : ℝ≥0∞) / 5 < 1 := by
  rw [ENNReal.div_lt_iff (by norm_num) (by norm_num)]
  norm_num

end Exact

end

end Sumcheck.SoundnessTest

-- Migration rows: Sumcheck Interactive/Soundness #13, #14, #15, #16, #17–#23, #25–#28.
run_cmd do
  for decl in [``Sumcheck.SoundnessTest.oneRound_soundness,
      ``Sumcheck.SoundnessTest.committed_soundness,
      ``Sumcheck.SoundnessTest.randomCommitment_soundness,
      ``Sumcheck.SoundnessTest.rejection_one,
      ``Sumcheck.SoundnessTest.rejection_probability,
      ``Sumcheck.SoundnessTest.exact_repair_probability,
      ``Sumcheck.SoundnessTest.empty_domain_rejection,
      ``Sumcheck.SoundnessTest.challenge_first_probability,
      ``Sumcheck.SoundnessTest.fresh_bound_lt_one,
      ``Sumcheck.SoundnessTest.excludes_quadratic,
      ``Sumcheck.SoundnessTest.adaptive, ``Sumcheck.SoundnessTest.adaptive_endpoints,
      ``Sumcheck.SoundnessTest.adaptive_hits, ``Sumcheck.SingleRoundTest.poly0,
      ``Sumcheck.CompletenessTest.polyX, ``Sumcheck.SoundnessTest.polyXK,
      ``Sumcheck.verifier_soundness_of_legacy,
      ``Sumcheck.verifier_soundness_rounds_of_legacy,
      ``Sumcheck.card_challengeIdx] do
    for ax in ← Lean.collectAxioms decl do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax} in {decl}"

namespace Sumcheck.IndexedSoundnessTest
open Polynomial MvPolynomial PFunctor FreeM Interactive Interaction Interactive.Oracle
  OracleComp OracleSpec
open scoped ENNReal NNReal

variable {R : Type} [CommSemiring R] [DecidableEq R] [Fintype R] [SampleableType R]
  [IsDomain R] {n deg d : ℕ} {ι σ : Type} (ambient : OracleSpec ι)
  (init : ProbComp σ) (impl : QueryImpl ambient (StateT σ ProbComp))

/-- The interaction layer's headline includes every prover over an arbitrary indexed domain. -/
example (D : Fin d → R) :
    (indexedVerifier R deg n D ambient).soundness ((StatefulOracle.mk _ init impl).prod
      (.ofStateless (indexedDraw (R := R) (deg := deg) n)))
      (indexedInputRelation D).language
        (Relation.Family.language (indexedOutputRelation (R := R) (deg := deg) (n := n)))
      ((n : ℝ≥0∞) * (((deg : ℝ≥0) / Fintype.card R : ℝ≥0) : ℝ≥0∞)) :=
  indexedVerifier_soundness D ambient ⟨_, init, impl⟩

/-- List domains, including repeated points, use the soundness theorem for the actual run in the
interaction layer. -/
example (domain : List R) :
    (indexedVerifier R deg n domain.get ambient).soundness ((StatefulOracle.mk _ init impl).prod
      (.ofStateless (indexedDraw (R := R) (deg := deg) n)))
        (indexedInputRelation domain.get).language
      (Relation.Family.language (indexedOutputRelation (R := R) (deg := deg) (n := n)))
      ((n : ℝ≥0∞) * (((deg : ℝ≥0) / Fintype.card R : ℝ≥0) : ℝ≥0∞)) :=
  indexedVerifier_soundness_list ambient ⟨_, init, impl⟩ domain

/-- A committed message is bounded on the actual run in the interaction layer over any list, with
repetitions. -/
example (domain : List R) (msg : R⦃≤ deg⦄[X]) (stmt : RoundStatement R 1 0)
    (data : ∀ i, PolynomialData R 1 deg i)
    (hfalse : ¬ indexedRelation domain.get 0 stmt (data ())) :
    Pr{let obs ← (((StatefulOracle.mk _ init impl).prod (.ofStateless
      (indexedDraw (R := R) (deg := deg) 1))).experiment
      (liftComp ((indexedVerifier R deg 1 domain.get ambient).run stmt data
        (committedProver ambient msg (fun r => r))) _))}[
      ∃ t, obs.2.2 = some t ∧ (t.2 ()).val.eval t.1.challenges = t.1.target] ≤
      (((deg : ℝ≥0) / Fintype.card R : ℝ≥0) : ℝ≥0∞) :=
  indexedVerifier_committed_soundness domain.get ambient ⟨_, init, impl⟩ msg (fun r => r) stmt data
    hfalse

/-- An ambient randomized commitment is also bounded before the receiver samples its challenge. -/
example (domain : List R) (commit : OracleComp ambient (R⦃≤ deg⦄[X]))
    (stmt : RoundStatement R 1 0) (data : ∀ i, PolynomialData R 1 deg i)
    (hfalse : ¬ indexedRelation domain.get 0 stmt (data ())) :
    Pr{let obs ← (((StatefulOracle.mk _ init impl).prod (.ofStateless
      (indexedDraw (R := R) (deg := deg) 1))).experiment
      (liftComp ((indexedVerifier R deg 1 domain.get ambient).run stmt data
        (randomizedProver ambient commit (fun r => r))) _))}[
      ∃ t, obs.2.2 = some t ∧ (t.2 ()).val.eval t.1.challenges = t.1.target] ≤
      (((deg : ℝ≥0) / Fintype.card R : ℝ≥0) : ℝ≥0∞) :=
  indexedVerifier_randomized_soundness domain.get ambient ⟨_, init, impl⟩ commit (fun r => r)
    stmt data hfalse

/-- The constant round message one has degree zero. -/
noncomputable def oneMessage : (ZMod 5)⦃≤ 0⦄[X] := ⟨1, Polynomial.mem_degreeLE.mpr (by simp)⟩

/-- The constant multivariate polynomial one also has individual degree zero. -/
noncomputable def oneInput : (ZMod 5)⦃≤ 0⦄[X Fin 1] :=
  ⟨1, by rw [MvPolynomial.mem_restrictDegree_iff_degreeOf_le]; intro i; simp⟩

/-- The actual final decision accepts target two on `[0, 0]` when the sent message is one. -/
example {ι : Type} (amb : OracleSpec ι) (impl : QueryImpl amb ProbComp) :
    let tr := consTranscript (n := 0) oneMessage (0 : ZMod 5) ⟨⟩
    simulateQ (QueryImpl.addLift impl ((pathBundle (polynomialFamily (ZMod 5) 1 0)
      (protocol (ZMod 5) 0 1) tr.path).answer
        ((fun _ => oneInput), oracleMessages _ tr)))
      ((indexedVerifier (ZMod 5) 0 1 ([0, 0] : List (ZMod 5)).get amb).decide
        ⟨2, Fin.elim0⟩ _ (toView _ tr)).run =
      (pure (some ⟨1, Fin.snoc Fin.elim0 0⟩) :
        ProbComp (Option (RoundStatement (ZMod 5) 1 (Fin.last 1)))) := by
  intro tr
  refine (simulateQ_indexedVerifier_decide ([0, 0] : List (ZMod 5)).get impl
    ⟨2, Fin.elim0⟩ (fun _ => oneInput) tr).trans ?_
  congr 1
  rw [indexedVerdict_succ]
  simp [indexedVerdict, intervalVerdict, Interpreted.verdict, indexedNext, Interpreted.message,
    Interpreted.challenge, tr, consTranscript, oneMessage, IndexedClaim.initial,
    IntervalClaim.next, IntervalClaim.index, IntervalClaim.finish]


/-- Constant one over `[0, 0]` gives an accepting actual run with final target one. -/
theorem repeated_run {ι : Type} (amb : OracleSpec ι) :
    (indexedVerifier (ZMod 5) 0 1 ([0, 0] : List (ZMod 5)).get amb).run
      ⟨2, Fin.elim0⟩ (fun _ => oneInput) (committedProver amb oneMessage id) =
      (fun r => ⟨consTranscript (n := 0) oneMessage r ⟨⟩, r,
        some (⟨1, Fin.snoc Fin.elim0 r⟩, fun _ => oneInput)⟩) <$>
        (liftM ((amb + challengeSpec oracleRoles (protocol (ZMod 5) 0 1)).query
          (.inr (roundChallengeNode (R := ZMod 5) (deg := 0))))) := by
  rw [indexedVerifier_run]
  change (do
    let ⟨tr, out, _⟩ ← Interaction.TwoParty.Lens.run (round (ZMod 5) 0)
      (roundProver (Out := fun _ => ZMod 5) oneMessage (fun r => r))
      (sampler oracleRoles (round (ZMod 5) 0) (fun c =>
        liftM ((amb + challengeSpec oracleRoles (protocol (ZMod 5) 0 1)).query (.inr c))))
    pure (⟨tr, out, (indexedVerdict ([0, 0] : List (ZMod 5)).get 1
      (some (IndexedClaim.initial ⟨2, Fin.elim0⟩)) tr).map
        (fun t => (t, fun _ => oneInput))⟩ :
      Outcome oracleRoles (protocol (ZMod 5) 0 1) (fun _ => ZMod 5)
        (fun _ => RoundStatement (ZMod 5) 1 (Fin.last 1) ×
          (∀ i, PolynomialData (ZMod 5) 1 0 i)))) = _
  rw [run_roundProver]
  simp only [bind_map_left, LawfulMonad.pure_bind]
  rw [map_eq_bind_pure_comp]
  refine bind_congr fun r => ?_
  change ZMod 5 at r
  congr 2
  rw [indexedVerdict_succ]
  simp [indexedVerdict, intervalVerdict, Interpreted.verdict, indexedNext, Interpreted.message,
    Interpreted.challenge, roundTranscript, oneMessage, IndexedClaim.initial,
    IntervalClaim.next, IntervalClaim.index, IntervalClaim.finish]

/-! ## A passed sum check with a false returned claim over `ZMod 5`

The input polynomial is zero, the domain is `[0, 0]`, the target is two and the prover commits to
`X + 1`. The message sums to two over the domain, so the sum check passes at every challenge and
the run returns the claim `r + 1` at challenge `r`. That claim satisfies the final evaluation
relation only at `r = -1`, so the success event of `indexedVerifier_run_soundness` has probability
exactly `1/5`. A returned claim alone is not the success event. -/

/-- The round message `X + 1`. -/
noncomputable def shiftMessage : (ZMod 5)⦃≤ 1⦄[X] :=
  ⟨Polynomial.X + 1, Polynomial.mem_degreeLE.mpr (by compute_degree!)⟩

/-- The zero input polynomial in one variable. -/
noncomputable def zeroInput : (ZMod 5)⦃≤ 1⦄[X Fin 1] := ⟨0, Submodule.zero_mem _⟩

/-- The message `X + 1` sums to the target two over the domain `[0, 0]`. -/
theorem shiftMessage_sum :
    (([0, 0] : List (ZMod 5)).map (fun x => shiftMessage.val.eval x)).sum = 2 := by
  simp only [shiftMessage, List.map_cons, List.map_nil, Polynomial.eval_add, Polynomial.eval_X,
    Polynomial.eval_one, List.sum_cons, List.sum_nil]
  decide

/-- At challenge zero, the actual run returns the claim that the input polynomial is one at
zero. -/
theorem verdict_at_zero {ι : Type} (amb : OracleSpec ι) :
    indexedExecute ([0, 0] : List (ZMod 5)).get amb (QueryImpl.id' amb) (pure 0)
        (fun _ => zeroInput) shiftMessage 2 =
      pure ⟨roundTranscript shiftMessage 0, (shiftMessage.val.eval 0, 0),
        some (⟨1, Fin.snoc Fin.elim0 0⟩, fun _ => zeroInput)⟩ := by
  rw [indexedExecuteAt_list_accepted amb _ _ _ _ _ shiftMessage_sum]
  simp [shiftMessage]

/-- The claim returned at challenge zero fails the final evaluation relation. -/
theorem claim_at_zero_false :
    MvPolynomial.eval (Fin.snoc Fin.elim0 0 : Fin 1 → ZMod 5) zeroInput.val ≠ 1 := by
  simp [zeroInput]

/-- The one-round outcome at challenge `r` satisfies the final evaluation relation exactly when
`r = -1`. -/
theorem success_iff (r : ZMod 5) :
    (∃ t, (indexedRoundResult ([0, 0] : List (ZMod 5)).get (fun _ => zeroInput) shiftMessage 2
        r).2.2 = some t ∧ (t.2 ()).val.eval t.1.challenges = t.1.target) ↔ r = -1 := by
  have hsum : (∑ a : Fin ([0, 0] : List (ZMod 5)).length,
      shiftMessage.val.eval (([0, 0] : List (ZMod 5)).get a)) = 2 := by
    exact (sum_domain_list _ (fun x => shiftMessage.val.eval x)).trans shiftMessage_sum
  simp only [indexedRoundResult, hsum, ite_true, Option.some.injEq, exists_eq_left']
  simp only [zeroInput, shiftMessage, map_zero, Polynomial.eval_add, Polynomial.eval_X,
    Polynomial.eval_one]
  constructor
  · intro h; linear_combination -h
  · intro h; rw [h]; ring

/-- In an experiment with uniform challenges, the one-round challenge query is a uniform
sample. -/
theorem experiment_challenge {ι : Type} (amb : OracleSpec ι) {α : Type}
    (impl : QueryImpl amb (StateT Unit ProbComp)) (f : ZMod 5 → α) :
    ((StatefulOracle.mk _ (pure ()) impl).prod (.ofStateless
      (indexedDraw (R := ZMod 5) (deg := 1) 1))).experiment
        (liftComp (f <$> (liftM ((amb + challengeSpec oracleRoles (protocol (ZMod 5) 1 1)).query
          (.inr (roundChallengeNode (R := ZMod 5) (deg := 1)))) :
            OracleComp (amb + challengeSpec oracleRoles (protocol (ZMod 5) 1 1)) (ZMod 5))) _) =
      f <$> ($ᵗ ZMod 5 : ProbComp (ZMod 5)) := by
  rw [StatefulOracle.experiment_prod_ofStateless, StatefulOracle.runGame,
    LawfulMonad.pure_bind, simulateQ_map]
  erw [simulateQ_spec_query, StateT.run'_eq, StateT.run_map, Functor.map_map]

/-- On the false claim that zero sums to two over `[0, 0]`, the committed message `X + 1` makes
the actual run return a claim satisfying the final evaluation relation with probability exactly
`1/5`. -/
theorem exact_success_probability {ι : Type} (amb : OracleSpec ι)
    (impl : QueryImpl amb (StateT Unit ProbComp)) :
    Pr{let obs ← (((StatefulOracle.mk _ (pure ()) impl).prod (.ofStateless
      (indexedDraw (R := ZMod 5) (deg := 1) 1))).experiment
      (liftComp ((indexedVerifier (ZMod 5) 1 1 ([0, 0] : List (ZMod 5)).get amb).run ⟨2, Fin.elim0⟩
        (fun _ => zeroInput)
        (committedProver amb shiftMessage (fun r => (shiftMessage.val.eval r, r)))) _))}[
      ∃ t, obs.2.2 = some t ∧ (t.2 ()).val.eval t.1.challenges = t.1.target] = 1 / 5 := by
  rw [indexedVerifier_run_one, experiment_challenge]
  change Pr{let r ← ($ᵗ ZMod 5 : ProbComp (ZMod 5))}[
    ∃ t, (indexedRoundResult ([0, 0] : List (ZMod 5)).get (fun _ => zeroInput) shiftMessage 2
      r).2.2 = some t ∧ (t.2 ()).val.eval t.1.challenges = t.1.target] = _
  rw [prEvent_congr _ _ _ success_iff, SampleableType.prEvent_uniformSample_eq_singleton, ZMod.card]
  norm_num

run_cmd
  for decl in [``Sumcheck.indexed_round_soundness,
      ``Sumcheck.indexedVerifier_rbrSoundness,
      ``Sumcheck.indexedVerifier_soundness,
      ``Sumcheck.indexedVerifier_soundness_nsmul,
      ``Sumcheck.indexedVerifier_soundness_list,
      ``Sumcheck.indexedVerifier_soundness_injective,
      ``Sumcheck.indexedVerifier_run_soundness,
      ``Sumcheck.indexedVerifier_committed_soundness,
      ``Sumcheck.indexedVerifier_randomized_soundness,
      ``Sumcheck.indexedVerifier_run, ``Sumcheck.IndexedSoundnessTest.repeated_run,
      ``Sumcheck.indexedVerifier_committed_measureSoundness,
      ``Sumcheck.indexedVerifier_randomized_measureSoundness,
      ``Sumcheck.IndexedSoundnessTest.shiftMessage_sum,
      ``Sumcheck.IndexedSoundnessTest.verdict_at_zero,
      ``Sumcheck.IndexedSoundnessTest.claim_at_zero_false,
      ``Sumcheck.IndexedSoundnessTest.success_iff,
      ``Sumcheck.IndexedSoundnessTest.experiment_challenge,
      ``Sumcheck.IndexedSoundnessTest.exact_success_probability] do
    for ax in ← Lean.collectAxioms decl do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax} in {decl}"

end Sumcheck.IndexedSoundnessTest

-- The separate Simple-protocol checks do not require finite or sampleable semirings.
run_cmd
  for decl in [``Sumcheck.simpleLegacyProver_run,
      ``Sumcheck.simpleLegacyVerifier_correspondence] do
    for ax in ← Lean.collectAxioms decl do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax} in {decl}"
