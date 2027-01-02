/-
Copyright (c) 2024-2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pablo Martín Vinuelas, Tobias Rothmann, Quang Dao
-/
module

public import ArkLib.Commitments.Functional.Hachi.Sumcheck.Rounds

/-!
# The final evaluation of Hachi's sum-check

The step that closes Hachi's sum-check [NOZ26, §4.3]. The prover sends the claimed evaluation
`y′ := w̃(a₁, …, a_{m₀})`. The verifier evaluates the public factors `eq̃(τ₀, a)` and `Ã(a)` at the
challenge point and checks both final targets against `y′`:
`eq̃(τ₀, a)·P_b(y′) = target₀` and `y′·Ã(a) = target_α`, together with the bound conjunct. The
output is the evaluation claim `WEvalStatement`: the commitment `t`, the point `a` and the value
`y′`, which the end piece closes (`EndPiece/Reduction.lean`).

## Main definitions

* `WEvalStatement`: the evaluation claim.
* `finalCheck`: the verifier's check.
* `relWEvalClaim`: the evaluation-claim relation.
* `honestComputeY`: the honest evaluation `mle[w̃](a)`.
* `finalEvalProtocolSpec`, `finalEval`: the step as a `Choreo.PlainScript`.

## Main statements

* `finalCheck_honestComputeY`: the honest evaluation passes the check.
* `mem_relWEvalClaim_of_nestedRoundRel`: the honest claim satisfies `relWEvalClaim`.
* `finalEval_perfectlyComplete`: the step is perfectly complete from `nestedRoundRel m₀` to
  `relWEvalClaim`.

## Implementation notes

The statement, the check, the relation and the honest evaluation come from the legacy
`Sumcheck/FinalEval.lean`, which now imports this file. The script replaces the legacy
`finalEvalReduction`, and its completeness theorem replaces
`finalEvalReduction_perfectCompleteness`.

## References

* [Nguyen, N. K., O'Rourke, G., and Zhang, J., *Hachi: Efficient Lattice-Based Multilinear
    Polynomial Commitments over Extension Fields*][NOZ26]
-/

@[expose] public section

namespace ArkLib.Lattices.Ajtai.InnerOuter

open CompPoly ArkLib.Lattices.CyclotomicModulus
open RingSwitching RingSwitching.Lift
open OracleComp Interactive

/-- The evaluation-claim statement, output of the sumcheck and input of the recursion: the
`w̃`-commitment `t`, the sumcheck point `a ∈ F^{m₀}`, and the claimed multilinear evaluation
`y′`. Everything else (the `R^lin` data, `α`, the seeds, the targets) is dropped. -/
structure WEvalStatement (TCom F : Type) (m₀ : ℕ) where
  /-- The `w̃`-commitment from the lift stage. -/
  t : TCom
  /-- The sumcheck challenge point `a = (a₁, …, a_{m₀})`. -/
  point : Fin m₀ → F
  /-- The claimed evaluation `y′ = mle[w̃](a)`. -/
  value : F

section Protocol

variable {q : ℕ} [NeZero q] [Fact (Nat.Prime q)] [BEq (ZMod q)] [LawfulBEq (ZMod q)]
  (Φ : CyclotomicModulus (ZMod q)) [IsCyclotomic Φ]
variable {n μ : ℕ} {F : Type} [Field F] [BEq F] [LawfulBEq F]
variable (m₀ m₁ : ℕ) (bound bDig : ℕ) (b : ℕ)

/-- The final check: both final sumcheck targets against the public factors evaluated at the
challenge point, with the claimed `y′` in place of `w̃(a)`, plus the bound-sanity conjunct
`bound ≤ rlin.bound`:

* `eq̃(τ₀, a) · P_b(y′) = target₀` — the range claim;
* `y′ · Ã(a) = target_α` — the linear claim, where `Ã` is the multilinear extension of the
  public table `alphaPublicEvals`.

These are the two claims of `nestedRoundRel m₀` once the sumcheck has consumed every cube
coordinate (`hypercubeSum_of_le`), each factored into a public factor times a function of
`mle[w̃](a)` alone (`eval_sumcheckPolyZero` / `eval_sumcheckPolyAlpha`). -/
def finalCheck {TCom : Type} (m₁ bound b : ℕ) (φF : ZMod q →+* F)
    (stmt : NestedRoundStatement Φ TCom F n μ m₀ m₁ m₀) (y' : F) : Bool :=
  ((cEqualityPolynomial m₀ stmt.zc.τ₀).eval stmt.challenges * rangeProduct b y'
      == stmt.target₀) &&
    (y' * (cMultilinearExtension m₀
        (alphaPublicEvals Φ m₀ m₁ φF b stmt.zc.rlin stmt.zc.α stmt.zc.τα)).eval stmt.challenges
      == stmt.targetα) &&
    decide (bound ≤ stmt.zc.rlin.bound)

/-- The evaluation-claim relation, the sumcheck chain's output relation and the recursion's
input: `w̃` is a *short* opening of `t` and its table's multilinear extension evaluates to
the claimed value at the point. The shortness conjunct lives in the relation because the
verifier never sees `w̃`, so no check can supply it. -/
def relWEvalClaim (K : LiftCom (LiftedWitness Φ μ n) (liftShort Φ bound bDig))
    (φF : ZMod q →+* F) :
    Set (WEvalStatement K.TCom F m₀ × (LiftedWitness Φ μ n)) :=
  {p |
    K.com p.2 = p.1.t ∧
    liftShort Φ bound bDig p.2 ∧
    wTableMleEval Φ m₀ φF b p.2 p.1.point = p.1.value}

/-- The honest claimed evaluation: the committed table's multilinear extension at the sumcheck
point, `y′ := mle[w̃](a)`. This is `finalEvalProver`'s `computeY` parameter at its intended
value. -/
def honestComputeY {TCom : Type} (φF : ZMod q →+* F)
    (stmt : NestedRoundStatement Φ TCom F n μ m₀ m₁ m₀) (w : LiftedWitness Φ μ n) : F :=
  wTableMleEval Φ m₀ φF b w stmt.challenges

omit [NeZero q] [IsCyclotomic Φ] in
/-- **The honest claim passes the guard.** At `i = m₀` the two round claims are plain evaluations
(`hypercubeSum_of_le`) which factor as `eq̃(τ₀,a)·P_b(mle[w̃](a))` and `mle[w̃](a)·Ã(a)`
(`eval_sumcheckPolyZero` / `eval_sumcheckPolyAlpha`) — so with `y′ = mle[w̃](a)` they are literally
`finalCheck`'s two equations. The third conjunct is the bound-sanity fact carried by the round
relation.

As for the preceding paired sumcheck rounds, completeness requires this honest guard to be
proved because the verifier can reject. -/
theorem finalCheck_honestComputeY
    (K : LiftCom (LiftedWitness Φ μ n) (liftShort Φ bound bDig)) (φF : ZMod q →+* F)
    (stmt : NestedRoundStatement Φ K.TCom F n μ m₀ m₁ m₀) (w : LiftedWitness Φ μ n)
    (h : (stmt, w) ∈ nestedRoundRel Φ m₀ m₁ bound bDig K φF b m₀) :
    finalCheck Φ m₀ m₁ bound b φF stmt (honestComputeY Φ m₀ m₁ b φF stmt w) = true := by
  obtain ⟨-, -, hZero, hAlpha, hBound⟩ := h
  change hypercubeSum m₀ (sumcheckPolyZero Φ m₀ φF b stmt.zc.τ₀ w) m₀ stmt.challenges
    = stmt.target₀ at hZero
  change hypercubeSum m₀
    (sumcheckPolyAlpha Φ m₀ m₁ φF b stmt.zc.rlin stmt.zc.α stmt.zc.τα w) m₀ stmt.challenges
    = stmt.targetα at hAlpha
  rw [hypercubeSum_of_le m₀ _ le_rfl stmt.challenges] at hZero hAlpha
  simp only [Fin.eta] at hZero hAlpha
  rw [eval_sumcheckPolyZero] at hZero
  rw [eval_sumcheckPolyAlpha] at hAlpha
  rw [finalCheck, Bool.and_eq_true, Bool.and_eq_true, beq_iff_eq, beq_iff_eq,
    decide_eq_true_iff]
  exact ⟨⟨hZero, hAlpha⟩, hBound⟩

omit [NeZero q] [IsCyclotomic Φ] in
/-- **Relation preservation of the final-evaluation step.** An honest witness for the round-`m₀`
relation makes the emitted evaluation claim `⟨t, a, mle[w̃](a)⟩` satisfy `relWEvalClaim`: the
commitment and shortness conjuncts are carried over verbatim, and the value conjunct holds by
definition of `honestComputeY`. -/
theorem mem_relWEvalClaim_of_nestedRoundRel
    (K : LiftCom (LiftedWitness Φ μ n) (liftShort Φ bound bDig)) (φF : ZMod q →+* F)
    (stmt : NestedRoundStatement Φ K.TCom F n μ m₀ m₁ m₀) (w : LiftedWitness Φ μ n)
    (h : (stmt, w) ∈ nestedRoundRel Φ m₀ m₁ bound bDig K φF b m₀) :
    ((⟨stmt.zc.t, stmt.challenges, honestComputeY Φ m₀ m₁ b φF stmt w⟩ :
        WEvalStatement K.TCom F m₀), w) ∈ relWEvalClaim Φ m₀ bound bDig b K φF :=
  ⟨h.1, h.2.1, rfl⟩

/-! ## The step as a native script -/

variable (F) in
/-- **The protocol spec of the final evaluation**: one prover message, the claimed value. -/
abbrev finalEvalProtocolSpec : ProtocolSpec :=
  ProtocolSpec.message F fun _ => ProtocolSpec.done

open scoped Interactive.Choreo.ProtocolNotation in
/-- **The final evaluation**: the prover sends `y′ := mle[w̃](a)`, the verifier runs `finalCheck`,
and the script outputs the evaluation claim `⟨t, a, y′⟩`. The prover keeps its witness. -/
def finalEval {TCom : Type} (φF : ZMod q →+* F) :
    Choreo.PlainScript (NestedRoundStatement Φ TCom F n μ m₀ m₁ m₀) (WEvalStatement TCom F m₀)
      (finalEvalProtocolSpec F) (LiftedWitness Φ μ n) (LiftedWitness Φ μ n) :=
  protocol
    input stmt, witness w
    prover sends y : F := honestComputeY Φ m₀ m₁ b φF stmt w
    verifier checks "final" : finalCheck Φ m₀ m₁ bound b φF stmt y = true
    output WEvalStatement.mk stmt.zc.t stmt.challenges y

omit [NeZero q] [IsCyclotomic Φ] in
/-- **Perfect completeness of the final evaluation.** Every honest run accepts, since the honest
value passes the check (`finalCheck_honestComputeY`), and the output claim satisfies
`relWEvalClaim` (`mem_relWEvalClaim_of_nestedRoundRel`). -/
theorem finalEval_perfectlyComplete
    (K : LiftCom (LiftedWitness Φ μ n) (liftShort Φ bound bDig)) (φF : ZMod q →+* F) :
    Choreo.PerfectlyComplete (finalEval (TCom := K.TCom) Φ m₀ m₁ bound b φF)
      (plainRel (nestedRoundRel Φ m₀ m₁ bound bDig K φF b m₀))
      (plainRel (relWEvalClaim Φ m₀ bound bDig b K φF)) := by
  rintro ⟨stmt, u⟩ w hIn obs hobs
  have hc := finalCheck_honestComputeY Φ m₀ m₁ bound bDig b K φF stmt w hIn
  simp only [Choreo.jointRun, finalEval, Choreo.jointRunAux, Choreo.liftUnif_pure, pure_bind,
    simulateQ_pure, mem_support_pure_iff] at hobs
  subst hobs
  exact ⟨by simp [hc], mem_relWEvalClaim_of_nestedRoundRel Φ m₀ m₁ bound bDig b K φF stmt w hIn⟩

end Protocol

end ArkLib.Lattices.Ajtai.InnerOuter
