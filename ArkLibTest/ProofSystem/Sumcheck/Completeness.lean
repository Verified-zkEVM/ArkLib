/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
import ArkLib.ProofSystem.Sumcheck.Completeness
import Mathlib.Algebra.Field.ZMod

/-!
# Perfect completeness of Sumcheck in the interaction layer

The completeness theorem applies with uniform challenges over a concrete field, the honest
event has mass one, and on a satisfied claim the honest verdict accepts the prover's output on
every challenge. On the explicit polynomial `X₀` with target `1`, the run accepts with the
expected final target, challenge history and output oracle.
-/

namespace Sumcheck.CompletenessTest

open Polynomial PFunctor FreeM Interactive Interaction Interaction.TwoParty.Lens OracleComp
open OracleSpec
open scoped ENNReal

abbrev F := ZMod 5

/-- The evaluation domain `{0, 1}`. -/
def D₂ : Fin 2 ↪ F := ⟨fun i => (i.val : F), by decide⟩

variable {ι : Type} (ambient : OracleSpec ι) {σ : Type} (init : ProbComp σ)
  (impl : QueryImpl ambient (StateT σ ProbComp))

/-- Three rounds of degree two over `ZMod 5` with uniform challenges. -/
example :
    letI : MeasurableSpace (HonestOutcome F 2 3) := ⊤
    Interactive.completeness (roundRelation F 2 3 D₂ 0)
      (roundRelation F 2 3 D₂ (Fin.last 3)) (judgement F 2 3)
      (fun x _ => 𝒟[((StatefulOracle.mk _ init impl).prod
        (@StatefulOracle.fresh _ _ (challengeSampleable F 2 3))).experiment
        (liftComp ((verifier F 2 3 D₂ ambient).run x.1 x.2 (honestProver D₂ x.1 x.2)) _)]) 0 := by
  simpa only [OracleVerifier.runWithCoins_liftProver] using
    perfectCompleteness_uniform D₂ ambient ⟨_, init, impl⟩

/-- On a satisfied claim the honest event has mass one in the uniform-challenge experiment. -/
example (stmt : Spec.StatementRound F 2 0) (oStmt : ∀ i, Spec.OracleStatement F 2 1 i)
    (h : ((stmt, oStmt), ()) ∈ Spec.relationRound F 2 1 D₂ 0) :
    letI : MeasurableSpace (HonestOutcome F 1 2) := ⊤
    1 ≤ 𝒟[((StatefulOracle.mk _ init impl).prod
      (@StatefulOracle.fresh _ _ (challengeSampleable F 1 2))).experiment
      (liftComp ((verifier F 1 2 D₂ ambient).run stmt oStmt (honestProver D₂ stmt oStmt)) _)]
        {obs | (judgement F 1 2).honest (roundRelation F 1 2 D₂ (Fin.last 2)) obs} := by
  let : MeasurableSpace (HonestOutcome F 1 2) := ⊤
  have hmass := (perfectCompleteness_uniform D₂ ambient ⟨_, init, impl⟩) (stmt, oStmt) () h
  simp only [tsub_zero, OracleVerifier.runWithCoins_liftProver] at hmass
  exact hmass

/-- On a satisfied claim the legacy verdict accepts the honest output statement and the output
oracle is the input polynomial, for every choice of challenges. -/
example (stmt : Spec.StatementRound F 2 0) (oStmt : ∀ i, Spec.OracleStatement F 2 1 i)
    (h : ((stmt, oStmt), ()) ∈ Spec.relationRound F 2 1 D₂ 0) (chals : Fin 2 → F) :
    legacyVerdict F 1 2 D₂ ambient stmt (decodeTranscript 2 (honestTranscript D₂ stmt oStmt chals))
        = some (honestOutput D₂ stmt oStmt chals).1.1 ∧
      (honestOutput D₂ stmt oStmt chals).1.2 = oStmt :=
  ⟨(legacyVerdict_honestTranscript D₂ ambient stmt oStmt h chals).1,
    (legacyVerdict_honestTranscript D₂ ambient stmt oStmt h chals).2.1⟩

/-- The zero-polynomial claim with target zero satisfies the round-`0` relation, so the theorem
is not vacuous on it. -/
example (stmt : Spec.StatementRound F 2 0) (htarget : stmt.target = 0) :
    ((stmt, fun _ => 0), ()) ∈ roundRelation F 1 2 D₂ 0 := by
  obtain ⟨target, chs⟩ := stmt
  change target = 0 at htarget
  subst htarget
  simp [roundRelation, Spec.relationRound]

/-! ## A concrete accepting run

The polynomial `X₀` in one variable over `ZMod 5`, summed over the domain `{0, 1}`, has target
`0 + 1 = 1`. Its honest round polynomial is `X`, so on the challenge `c` the run accepts with
final target `c`, challenge history `c` and the output oracle `X₀`.
-/

/-- The polynomial `X₀` in one variable, of individual degree at most one. -/
noncomputable def polyX : Spec.OracleStatement F 1 1 () :=
  ⟨MvPolynomial.X 0, by
    have : Nontrivial F := ⟨⟨0, 1, by decide⟩⟩
    rw [MvPolynomial.mem_restrictDegree]
    intro s hs i
    rw [MvPolynomial.support_X, Finset.mem_singleton] at hs
    subst hs
    rw [Finsupp.single_apply]
    split_ifs <;> omega⟩

/-- The claim that `X₀` sums to `0 + 1 = 1` over `{0, 1}`. -/
def stmtX : Spec.StatementRound F 1 0 := ⟨1, Fin.elim0⟩

/-- The honest round polynomial of `X₀` is the identity: it evaluates every challenge to
itself. -/
theorem honestMessage_X_eval (c : F) :
    (honestMessage D₂ 0 (initState stmtX fun _ => polyX)).val.eval c = c := by
  change (∑ x ∈ Fintype.piFinset (fun _ : Fin 0 => Finset.univ.map D₂),
    (MvPolynomial.X 0 : MvPolynomial (Fin 1) F).evalExcept 0
      (Spec.SingleRound.roundSuffix F 1 0 Fin.elim0 x)).eval c = c
  simp only [Fintype.piFinset_of_isEmpty, Fintype.sum_unique]
  rw [MvPolynomial.eval_evalExcept, MvPolynomial.eval_X, Fin.insertNth_apply_same]

/-- The claim `(stmtX, X₀)` lies in the round-`0` Sumcheck relation. -/
theorem relation_X : ((stmtX, fun _ => polyX), ()) ∈ roundRelation F 1 1 D₂ 0 := by
  refine (Spec.SingleRound.projected_sum_iff_relationRound F 1 1 D₂ 0 stmtX polyX).1 ?_
  rw [Finset.sum_map_toList]
  change ∑ x ∈ Finset.univ.map D₂,
    (honestMessage D₂ 0 (initState stmtX fun _ => polyX)).val.eval x = 1
  simp only [honestMessage_X_eval, Finset.sum_map, Fin.sum_univ_two]
  rfl

/-- The honest prover's output on `X₀` with challenge `c`: target `c`, challenge history `c`,
and the input polynomial. -/
theorem honestOutput_X (c : F) :
    honestOutput D₂ stmtX (fun _ => polyX) (fun _ => c) =
      ((⟨c, fun _ => c⟩, fun _ => polyX), ()) := by
  change (((⟨(honestMessage D₂ 0 (initState stmtX fun _ => polyX)).val.eval c, _⟩ :
    Spec.StatementRound F 1 (Fin.last 1)), fun _ => polyX), ()) = _
  rw [honestMessage_X_eval]
  rfl

/-- On `X₀` with challenge `c`, the completeness lemma gives acceptance of the statement with
target `c` and challenge history `c`, which lies in the final relation. -/
theorem legacyVerdict_honest_X (c : F) :
    legacyVerdict F 1 1 D₂ ambient stmtX
        (decodeTranscript 1 (honestTranscript D₂ stmtX (fun _ => polyX) fun _ => c)) =
      some ⟨c, fun _ => c⟩ ∧
      (((⟨c, fun _ => c⟩, fun _ => polyX), ()) ∈ Spec.relationRound F 1 1 D₂ (Fin.last 1)) := by
  obtain ⟨hv, -, hr⟩ := legacyVerdict_honestTranscript D₂ ambient stmtX _ relation_X fun _ => c
  rw [honestOutput_X] at hv hr
  exact ⟨hv, hr⟩

/-- The honest execution on `X₀`: after the challenge `c` is drawn, the prover outputs target
`c`, challenge history `c` and the oracle `X₀`, and the verifier accepts exactly that statement
with the oracle `X₀`. -/
theorem run_honest_X :
    (verifier F 1 1 D₂ ambient).run stmtX (fun _ => polyX)
        (honestProver D₂ stmtX fun _ => polyX) =
      (fun chals => (⟨honestTranscript D₂ stmtX (fun _ => polyX) chals,
        ((⟨chals 0, fun _ => chals 0⟩, fun _ => polyX), ()),
        some (⟨chals 0, fun _ => chals 0⟩, fun _ => polyX)⟩ : HonestOutcome F 1 1)) <$>
        drawChallenges 1 (fun c =>
          liftM ((ambient + challengeSpec oracleRoles (protocol F 1 1)).query (.inr c))) := by
  rw [run_verifier_honestProver]
  refine congrArg (· <$> _) (funext fun chals => ?_)
  have hc : chals = fun _ => chals 0 := funext fun j => by rw [Subsingleton.elim j 0]
  have hv := (legacyVerdict_honest_X ambient (chals 0)).1
  have ho := honestOutput_X (chals 0)
  rw [← hc] at hv ho
  simp only [hv, ho, Option.map_some]

/-- Perfect completeness applies to the claim `(stmtX, X₀)`: the honest event has mass one in
the uniform-challenge experiment. -/
example :
    letI : MeasurableSpace (HonestOutcome F 1 1) := ⊤
    1 ≤ 𝒟[((StatefulOracle.mk _ init impl).prod
      (@StatefulOracle.fresh _ _ (challengeSampleable F 1 1))).experiment
      (liftComp ((verifier F 1 1 D₂ ambient).run stmtX (fun _ => polyX)
        (honestProver D₂ stmtX fun _ => polyX)) _)]
        {obs | (judgement F 1 1).honest (roundRelation F 1 1 D₂ (Fin.last 1)) obs} := by
  let : MeasurableSpace (HonestOutcome F 1 1) := ⊤
  have hmass := (perfectCompleteness_uniform D₂ ambient ⟨_, init, impl⟩)
    (stmtX, fun _ => polyX) () relation_X
  simp only [tsub_zero, OracleVerifier.runWithCoins_liftProver] at hmass
  exact hmass

end Sumcheck.CompletenessTest

run_cmd do
  for decl in [``Sumcheck.verdict_foldTranscript, ``Sumcheck.honestRel_step,
      ``Sumcheck.legacyVerdict_honestTranscript, ``Sumcheck.perfectCompleteness,
      ``Sumcheck.perfectCompleteness_uniform,
      ``Sumcheck.CompletenessTest.relation_X, ``Sumcheck.CompletenessTest.honestOutput_X,
      ``Sumcheck.CompletenessTest.legacyVerdict_honest_X,
      ``Sumcheck.CompletenessTest.run_honest_X] do
    for ax in ← Lean.collectAxioms decl do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax} in {decl}"
