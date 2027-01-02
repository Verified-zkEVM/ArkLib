/-
Copyright (c) 2024-2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pablo Martín Vinuelas, Tobias Rothmann, Quang Dao
-/
module

public import ArkLib.Commitments.Functional.Hachi.Sumcheck.Bridge
public import ArkLib.Commitments.Functional.Hachi.Sumcheck.RoundPoly
public import CompPoly.Univariate.Linear

/-!
# The sum-check rounds of Hachi

Hachi's paired sum-check [NOZ26, §4.3] reduces the two partial-hypercube-sum claims
(`nestedRoundRel i`, `ZeroCheck/Constraints.lean`) by one variable per round. In round `i` the
prover sends the pair of univariate round polynomials `(g_i^{(0)}, g_i^{(α)})`, of degrees at most
`2b` and `2`. The verifier checks that each sums to its current target over `{0, 1}`, sends a
challenge `a_i`, and replaces the targets by the two polynomials' values at `a_i`.

## Main definitions

* `RoundMsg`: a round message, the pair of computable round polynomials.
* `sumcheckRoundProtocolSpec`: one round, a message and a challenge.
* `roundCheck`, `roundOut`: the round check and the round's output statement.
* `honestComputeG`: the honest round message, the partial hypercube sums in the free coordinate.
* `sumcheckRound`: one round as a `Choreo.PlainScript`.

## Main statements

* `roundCheck_honestComputeG`: the honest message passes the round check.
* `mem_nestedRoundRel_roundOut_honestComputeG`: the honest round keeps the round relation at every
  challenge.
* `sumcheckRound_perfectlyComplete`: a round is perfectly complete from `nestedRoundRel i` to
  `nestedRoundRel (i + 1)`.

## Implementation notes

`RoundMsg`, `roundCheck` and `roundOut` come from the legacy `Sumcheck/Rounds.lean`, and the honest
message and its lemmas from the legacy `Sumcheck/Completeness.lean`. Both legacy files now import
this file. The honest message is stated at arity `M + 1`, since a round exists only while a cube
coordinate is left. The script replaces the legacy `roundReduction`, and its completeness theorem
replaces `roundReduction_perfectCompleteness`.

## References

* [Nguyen, N. K., O'Rourke, G., and Zhang, J., *Hachi: Efficient Lattice-Based Multilinear
    Polynomial Commitments over Extension Fields*][NOZ26]
-/

@[expose] public section

namespace ArkLib.Lattices.Ajtai.InnerOuter

open CompPoly ArkLib.Lattices.CyclotomicModulus
open RingSwitching RingSwitching.Lift
open OracleComp Interactive

section Wire

variable (F : Type) [Field F] (b : ℕ)

/-- A round message: the pair of computable univariate round polynomials
`(g_i^{(0)}, g_i^{(α)})`, of degree `≤ roundDegZero b = 2b` resp. `≤ roundDegAlpha = 2`.
`CPolynomial.degreeLE_toPoly` connects each component to Mathlib's `Polynomial.degreeLE`
when a proof needs the Mathlib API. -/
@[reducible] def RoundMsg : Type :=
  ↥(CPolynomial.degreeLE (R := F) (roundDegZero b : ℕ)) ×
    ↥(CPolynomial.degreeLE (R := F) (roundDegAlpha : ℕ))

/-- **The protocol spec of a sum-check round**: the prover sends a `RoundMsg`, and the verifier
sends a challenge. -/
abbrev sumcheckRoundProtocolSpec : ProtocolSpec :=
  ProtocolSpec.message (RoundMsg F b) fun _ => ProtocolSpec.challenge F ProtocolSpec.done

end Wire

section Check

variable {q : ℕ} [NeZero q] [Fact (Nat.Prime q)] [BEq (ZMod q)] [LawfulBEq (ZMod q)]
  (Φ : CyclotomicModulus (ZMod q)) [IsCyclotomic Φ]
variable {n μ : ℕ} {F : Type} [Field F] [DecidableEq F] [BEq F] [LawfulBEq F]
variable (m₀ m₁ : ℕ) (bound bDig : ℕ) (b : ℕ)

/-- The round check: both round polynomials sum to the current targets over `{0, 1}`.
`Bool`-valued and phrased with `==` (as `finalCheck` in `Sumcheck/FinalEval.lean`), so a
passed check unpacks with `beq_iff_eq`. -/
def roundCheck {TCom : Type} {i : ℕ}
    (stmt : NestedRoundStatement Φ TCom F n μ m₀ m₁ i)
    (g : RoundMsg F b) : Bool :=
  (g.1.val.eval 0 + g.1.val.eval 1 == stmt.target₀) &&
    (g.2.val.eval 0 + g.2.val.eval 1 == stmt.targetα)

/-- The `i`-th round's output map: extend the challenge prefix by `a_i` and replace the two
targets by the round polynomials' values there. Named once so that the verifier, its guard
witness, the escape event and the extractor all refer to the same map. -/
def roundOut {TCom : Type} {i : ℕ}
    (stmt : NestedRoundStatement Φ TCom F n μ m₀ m₁ i) (g : RoundMsg F b) (a : F) :
    NestedRoundStatement Φ TCom F n μ m₀ m₁ (i + 1) :=
  ⟨stmt.zc, Fin.snoc stmt.challenges a, g.1.val.eval a, g.2.val.eval a⟩

end Check

section Rounds

variable {q : ℕ} [NeZero q] [Fact (Nat.Prime q)] [BEq (ZMod q)] [LawfulBEq (ZMod q)]
  (Φ : CyclotomicModulus (ZMod q)) [IsCyclotomic Φ]
variable {n μ M : ℕ} {F : Type} [Field F] [DecidableEq F] [BEq F] [LawfulBEq F]
variable (m₁ : ℕ) (bound bDig : ℕ) (b : ℕ)

/-- **The honest round message.** Both components are the computable partial hypercube sum of the
corresponding summand in the free coordinate `i` (`computableRoundPoly`), paired with its degree
membership — the first at `roundDegZero b = 2b`, the second at `roundDegAlpha = 2`.

This is `roundProver`'s `computeG` parameter at its intended value. Stated at arity `M + 1`
because a round only exists when a cube coordinate is left to fold, exactly as in
`Sumcheck/RoundPoly.lean` and in `round_coordinateWiseSpecialSoundWithEscape`. The `0 < b`
hypothesis is the range factor's degree condition, carried by
`computableRoundPoly_sumcheckPolyZero_mem_degreeLE`. -/
def honestComputeG {TCom : Type} (hb : 0 < b) (φF : ZMod q →+* F) (i : ℕ) (hi : i < M + 1)
    (stmt : NestedRoundStatement Φ TCom F n μ (M + 1) m₁ i) (w : LiftedWitness Φ μ n) :
    RoundMsg F b :=
  (⟨computableRoundPoly (sumcheckPolyZero Φ (M + 1) φF b stmt.zc.τ₀ w) ⟨i, hi⟩ stmt.challenges,
      computableRoundPoly_sumcheckPolyZero_mem_degreeLE Φ hb φF stmt.zc.τ₀ w ⟨i, hi⟩
        stmt.challenges⟩,
    ⟨computableRoundPoly
        (sumcheckPolyAlpha Φ (M + 1) m₁ φF b stmt.zc.rlin stmt.zc.α stmt.zc.τα w) ⟨i, hi⟩
        stmt.challenges,
      computableRoundPoly_sumcheckPolyAlpha_mem_degreeLE Φ φF b stmt.zc.rlin stmt.zc.α m₁
        stmt.zc.τα w ⟨i, hi⟩ stmt.challenges⟩)

omit [NeZero q] [IsCyclotomic Φ] [DecidableEq F] in
/-- The honest range component's values are the round-`(i+1)` partial sums of `F_{0,τ₀}`. -/
theorem honestComputeG_fst_eval {TCom : Type} (hb : 0 < b) (φF : ZMod q →+* F)
    (i : ℕ) (hi : i < M + 1)
    (stmt : NestedRoundStatement Φ TCom F n μ (M + 1) m₁ i) (w : LiftedWitness Φ μ n) (T : F) :
    (honestComputeG Φ m₁ b hb φF i hi stmt w).1.val.eval T
      = hypercubeSum (M + 1) (sumcheckPolyZero Φ (M + 1) φF b stmt.zc.τ₀ w) (i + 1)
          (Fin.snoc stmt.challenges T) :=
  computableRoundPoly_eval _ _ _ T

omit [NeZero q] [IsCyclotomic Φ] [DecidableEq F] in
/-- The honest linear component's values are the round-`(i+1)` partial sums of `F_{α,τα}`. -/
theorem honestComputeG_snd_eval {TCom : Type} (hb : 0 < b) (φF : ZMod q →+* F)
    (i : ℕ) (hi : i < M + 1)
    (stmt : NestedRoundStatement Φ TCom F n μ (M + 1) m₁ i) (w : LiftedWitness Φ μ n) (T : F) :
    (honestComputeG Φ m₁ b hb φF i hi stmt w).2.val.eval T
      = hypercubeSum (M + 1)
          (sumcheckPolyAlpha Φ (M + 1) m₁ φF b stmt.zc.rlin stmt.zc.α stmt.zc.τα w) (i + 1)
          (Fin.snoc stmt.challenges T) :=
  computableRoundPoly_eval _ _ _ T

omit [NeZero q] [IsCyclotomic Φ] [DecidableEq F] in
/-- **The honest round message passes the round check.** For each summand the round-`i` claim of
`nestedRoundRel` *is* the partial cube sum, which splits into its two Boolean extensions
(`MvPolynomial.hypercubeSum_succ`); those two are the honest polynomial's values at `0` and `1`
(`computableRoundPoly_eval`). So `g(0) + g(1) = targetᵢ` for both components, which is exactly
`roundCheck`.

Holds for every statement in the round-`i` relation, with no condition beyond `0 < b` (needed
only to *type* the message). -/
theorem roundCheck_honestComputeG
    (K : LiftCom (LiftedWitness Φ μ n) (liftShort Φ bound bDig))
    (hb : 0 < b) (φF : ZMod q →+* F) (i : ℕ) (hi : i < M + 1)
    (stmt : NestedRoundStatement Φ K.TCom F n μ (M + 1) m₁ i) (w : LiftedWitness Φ μ n)
    (h : (stmt, w) ∈ nestedRoundRel Φ (M + 1) m₁ bound bDig K φF b i) :
    roundCheck Φ (M + 1) m₁ b stmt (honestComputeG Φ m₁ b hb φF i hi stmt w) = true := by
  obtain ⟨-, -, hZero, hAlpha, -⟩ := h
  change hypercubeSum (M + 1) (sumcheckPolyZero Φ (M + 1) φF b stmt.zc.τ₀ w) i
    stmt.challenges = stmt.target₀ at hZero
  change hypercubeSum (M + 1)
    (sumcheckPolyAlpha Φ (M + 1) m₁ φF b stmt.zc.rlin stmt.zc.α stmt.zc.τα w) i
    stmt.challenges = stmt.targetα at hAlpha
  simp only [roundCheck, Bool.and_eq_true, beq_iff_eq, honestComputeG,
    CPolynomial.eval_toPoly, computableRoundPoly_toPoly, roundPoly_sum]
  exact ⟨hZero, hAlpha⟩

omit [NeZero q] [IsCyclotomic Φ] [DecidableEq F] in
/-- **Relation preservation of one honest round.** At *every* challenge `a`, the round-`(i+1)`
relation holds at the honest output statement: the commitment, shortness and bound-sanity
conjuncts are carried over from the round-`i` relation, and the two new targets are by
construction the honest polynomials' values at `a`, which are the round-`(i+1)` partial sums at
the extended prefix (`computableRoundPoly_eval`).

That this holds for *every* `a` — no property of the challenge distribution — is why the round's
completeness error is exactly `0`. -/
theorem mem_nestedRoundRel_roundOut_honestComputeG
    (K : LiftCom (LiftedWitness Φ μ n) (liftShort Φ bound bDig))
    (hb : 0 < b) (φF : ZMod q →+* F) (i : ℕ) (hi : i < M + 1)
    (stmt : NestedRoundStatement Φ K.TCom F n μ (M + 1) m₁ i) (w : LiftedWitness Φ μ n)
    (h : (stmt, w) ∈ nestedRoundRel Φ (M + 1) m₁ bound bDig K φF b i) (a : F) :
    (roundOut Φ (M + 1) m₁ b stmt (honestComputeG Φ m₁ b hb φF i hi stmt w) a, w) ∈
      nestedRoundRel Φ (M + 1) m₁ bound bDig K φF b (i + 1) := by
  obtain ⟨hcom, hshort, -, -, hbound⟩ := h
  refine ⟨hcom, hshort, ?_, ?_, hbound⟩
  · exact (honestComputeG_fst_eval Φ m₁ b hb φF i hi stmt w a).symm
  · exact (honestComputeG_snd_eval Φ m₁ b hb φF i hi stmt w a).symm

/-! ## A round as a native script -/

open scoped Interactive.Choreo.ProtocolNotation in
/-- **Round `i` of the sum-check**: the prover sends the honest round message `g`, the verifier
checks that both components sum to the current targets over `{0, 1}` (`roundCheck`), sends a
challenge `a`, and the script outputs `roundOut stmt g a`. The prover keeps its witness. -/
def sumcheckRound {TCom : Type} (hb : 0 < b) (φF : ZMod q →+* F) (i : ℕ) (hi : i < M + 1) :
    Choreo.PlainScript (NestedRoundStatement Φ TCom F n μ (M + 1) m₁ i)
      (NestedRoundStatement Φ TCom F n μ (M + 1) m₁ (i + 1)) (sumcheckRoundProtocolSpec F b)
      (LiftedWitness Φ μ n) (LiftedWitness Φ μ n) :=
  protocol
    input stmt, witness w
    prover sends g : RoundMsg F b := honestComputeG Φ m₁ b hb φF i hi stmt w
    verifier checks "round" : roundCheck Φ (M + 1) m₁ b stmt g = true
    verifier sends challenge a : F
    output roundOut Φ (M + 1) m₁ b stmt g a

omit [NeZero q] [IsCyclotomic Φ] [DecidableEq F] in
/-- **Perfect completeness of a sum-check round.** Every honest run accepts, since the honest
message passes the round check (`roundCheck_honestComputeG`), and the output satisfies the next
round relation at every challenge (`mem_nestedRoundRel_roundOut_honestComputeG`). -/
theorem sumcheckRound_perfectlyComplete
    (K : LiftCom (LiftedWitness Φ μ n) (liftShort Φ bound bDig))
    (hb : 0 < b) (φF : ZMod q →+* F) (i : ℕ) (hi : i < M + 1) :
    Choreo.PerfectlyComplete (sumcheckRound (TCom := K.TCom) Φ m₁ b hb φF i hi)
      (plainRel (nestedRoundRel Φ (M + 1) m₁ bound bDig K φF b i))
      (plainRel (nestedRoundRel Φ (M + 1) m₁ bound bDig K φF b (i + 1))) := by
  rintro ⟨stmt, u⟩ w hIn obs hobs
  have hc := roundCheck_honestComputeG Φ m₁ bound bDig b K hb φF i hi stmt w hIn
  simp only [Choreo.jointRun, sumcheckRound, Choreo.jointRunAux, Choreo.jointRunAux_check,
    Choreo.liftUnif_pure, pure_bind, simulateQ_pure, mem_support_bind_iff,
    Choreo.support_simulateQ_liftChalMessage, Choreo.support_drawRootChal, Set.mem_univ,
    true_and, mem_support_pure_iff, hc, decide_true, Bool.true_and] at hobs
  obtain ⟨res, ⟨a, rfl⟩, rfl⟩ := hobs
  exact ⟨by simp, mem_nestedRoundRel_roundOut_honestComputeG Φ m₁ bound bDig b K hb φF i hi stmt
    w hIn a⟩

end Rounds

end ArkLib.Lattices.Ajtai.InnerOuter
