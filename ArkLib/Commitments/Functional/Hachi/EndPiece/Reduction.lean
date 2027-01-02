/-
Copyright (c) 2024-2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tobias Rothmann, Pablo Martin, Quang Dao
-/
module

public import ArkLib.Commitments.Functional.Hachi.Sumcheck.FinalEval

/-!
# The end piece of Hachi

The last step of Hachi's evaluation protocol [NOZ26, §4.3]. The nonrecursive chain ends at the
evaluation claim `relWEvalClaim`: a table `w̃` opens the commitment `t`, and its multilinear
extension takes the value `y′` at the sum-check point `a`. The prover sends `w̃`, and the verifier
checks the claim directly: it recomputes `K.com w̃`, checks that `w̃` is short, and evaluates the
extension at `a`. Nothing remains, so the output statement is `Unit` and the output relation is
everything.

## Main definitions

* `rhoDigitsShortCheck`, `liftShortCheck`: decision procedures for the digit bound and for
  `liftShort`.
* `endPieceCheck`: the verifier's check, a decision procedure for `relWEvalClaim`.
* `endPieceProtocolSpec`, `endPieceReveal`: the step as a `Choreo.PlainScript`.

## Main statements

* `rhoDigitsShortCheck_eq_true_iff`, `liftShortCheck_eq_true_iff`: the checks decide their
  predicates.
* `endPieceCheck_eq_true_iff`: `endPieceCheck` decides `relWEvalClaim`.
* `endPieceReveal_perfectlyComplete`: the step is perfectly complete from `relWEvalClaim`.

## Implementation notes

The checks and their reflection lemmas come from the legacy `EndPiece/Reduction.lean`, which now
imports this file. The legacy name `endPiece` is the legacy `CWSSPackage`, so the script is
`endPieceReveal`. It replaces the legacy `endPieceReduction`, and its completeness theorem
replaces `endPieceReduction_perfectCompleteness`.

## References

* [Nguyen, N. K., O'Rourke, G., and Zhang, J., *Hachi: Efficient Lattice-Based Multilinear
    Polynomial Commitments over Extension Fields*][NOZ26]
-/

@[expose] public section

namespace ArkLib.Lattices.Ajtai.InnerOuter

open CompPoly ArkLib.Lattices.CyclotomicModulus
open RingSwitching RingSwitching.Lift
open OracleComp Interactive

variable {q : ℕ} [NeZero q] [Fact (Nat.Prime q)] [BEq (ZMod q)] [LawfulBEq (ZMod q)]
  (Φ : CyclotomicModulus (ZMod q)) [IsCyclotomic Φ]
variable {n μ : ℕ} {F : Type} [Field F] [BEq F] [LawfulBEq F]
variable (m₀ : ℕ) (bound bDig : ℕ) (b : ℕ)

/-- Decides `RhoDigitsShort` by checking only the `δ` digit indices and the `d` coefficient
positions a digit actually occupies: `rhoDigits` truncates at `deg φ`, so every coefficient beyond
it is `0` and satisfies the bound vacuously (`rhoDigitsShortCheck_eq_true_iff`).

It range-checks the committed digits rather than the raw quotient rows, which is what lets it pass
at a small bound: a raw quotient is only `q/2`-bounded (`rhoShort_half`). -/
def rhoDigitsShortCheck (ρ : Fin n → CPolynomial (ZMod q)) : Bool :=
  decide (∀ i, ∀ u < rhoDigitCount q bDig, ∀ k < Φ.φ.natDegree,
    ((rhoDigits Φ bDig (ρ i) u).coeff k).valMinAbs.natAbs ≤ bound)

omit [NeZero q] [IsCyclotomic Φ] [Field F] [BEq F] [LawfulBEq F] in
/-- The truncated check decides exactly `RhoDigitsShort`: `rhoDigits` is supported below `deg φ`
(`rhoDigits_coeff`), and `0` satisfies any bound. -/
theorem rhoDigitsShortCheck_eq_true_iff (ρ : Fin n → CPolynomial (ZMod q)) :
    rhoDigitsShortCheck Φ bound bDig ρ = true ↔ RhoDigitsShort Φ bound bDig ρ := by
  rw [rhoDigitsShortCheck, decide_eq_true_iff]
  constructor
  · intro h i u k
    by_cases hk : k < Φ.φ.natDegree
    · exact h i u u.isLt k hk
    · rw [rhoDigits_coeff, ite_eq_right hk]
      simp
  · exact fun h i u hu k _ => h i ⟨u, hu⟩ k

/-- Decides `liftShort`: the `ℓ∞` bound on `z` plus the truncated digit check. -/
def liftShortCheck (w : LiftedWitness Φ μ n) : Bool :=
  decide (vecLInftyNorm Φ w.z ≤ bound) && rhoDigitsShortCheck Φ bound bDig w.ρ

omit [NeZero q] [IsCyclotomic Φ] in
/-- `liftShortCheck` decides exactly `liftShort`. -/
theorem liftShortCheck_eq_true_iff (w : LiftedWitness Φ μ n) :
    liftShortCheck Φ bound bDig w = true ↔ liftShort Φ bound bDig w := by
  rw [liftShortCheck, Bool.and_eq_true, decide_eq_true_iff, rhoDigitsShortCheck_eq_true_iff]
  rfl

/-- Decides `relWEvalClaim` on the witness the prover sent: the commitment recomputes to the
claimed `t`, the opening is short (`liftShortCheck`), and the table's multilinear extension takes
the claimed value at the sumcheck point. -/
def endPieceCheck (K : LiftCom (LiftedWitness Φ μ n) (liftShort Φ bound bDig))
    [BEq K.TCom] (φF : ZMod q →+* F)
    (stmt : WEvalStatement K.TCom F m₀) (w : LiftedWitness Φ μ n) : Bool :=
  (K.com w == stmt.t) && liftShortCheck Φ bound bDig w &&
    (wTableMleEval Φ m₀ φF b w stmt.point == stmt.value)

omit [NeZero q] [IsCyclotomic Φ] in
/-- **Full reflection**: `endPieceCheck` decides exactly `relWEvalClaim`. This is the *single*
decision procedure of the terminal claim: the guarded soundness verifier (`endPieceVerifier`)
guards on it, and the nonrecursive scheme's verdict-returning terminal verifier
(`Correctness.lean`) returns it — so the two security directions of the closing link cannot
drift onto different checks. -/
theorem endPieceCheck_eq_true_iff
    (K : LiftCom (LiftedWitness Φ μ n) (liftShort Φ bound bDig))
    [BEq K.TCom] [LawfulBEq K.TCom] (φF : ZMod q →+* F)
    (stmt : WEvalStatement K.TCom F m₀) (w : LiftedWitness Φ μ n) :
    endPieceCheck Φ m₀ bound bDig b K φF stmt w = true ↔
      (stmt, w) ∈ relWEvalClaim Φ m₀ bound bDig b K φF := by
  rw [endPieceCheck, Bool.and_eq_true, Bool.and_eq_true, beq_iff_eq, beq_iff_eq,
    liftShortCheck_eq_true_iff]
  constructor
  · rintro ⟨⟨hcom, hshort⟩, hval⟩
    exact ⟨hcom, hshort, hval⟩
  · rintro ⟨hcom, hshort, hval⟩
    exact ⟨⟨hcom, hshort⟩, hval⟩

/-! ## The step as a native script -/

/-- **The protocol spec of the end piece**: one prover message, the witness. -/
abbrev endPieceProtocolSpec (Wit : Type) : ProtocolSpec :=
  ProtocolSpec.message Wit fun _ => ProtocolSpec.done

open scoped Interactive.Choreo.ProtocolNotation in
/-- **The end piece**: the prover sends its witness `w̃` in the clear, the verifier runs
`endPieceCheck`, and the script outputs `()`. -/
def endPieceReveal (K : LiftCom (LiftedWitness Φ μ n) (liftShort Φ bound bDig))
    [BEq K.TCom] (φF : ZMod q →+* F) :
    Choreo.PlainScript (WEvalStatement K.TCom F m₀) Unit
      (endPieceProtocolSpec (LiftedWitness Φ μ n)) (LiftedWitness Φ μ n) Unit :=
  protocol
    input stmt, witness w
    prover sends v : LiftedWitness Φ μ n := w
    verifier checks "end piece" : endPieceCheck Φ m₀ bound bDig b K φF stmt v = true
    output (), witness ()

omit [NeZero q] [IsCyclotomic Φ] in
/-- **Perfect completeness of the end piece.** From a valid evaluation claim, every honest run
accepts: the check decides `relWEvalClaim` (`endPieceCheck_eq_true_iff`). The output relation is
everything. -/
theorem endPieceReveal_perfectlyComplete
    (K : LiftCom (LiftedWitness Φ μ n) (liftShort Φ bound bDig))
    [BEq K.TCom] [LawfulBEq K.TCom] (φF : ZMod q →+* F) :
    Choreo.PerfectlyComplete (endPieceReveal Φ m₀ bound bDig b K φF)
      (plainRel (relWEvalClaim Φ m₀ bound bDig b K φF)) Set.univ := by
  rintro ⟨stmt, u⟩ w hIn obs hobs
  have hc := (endPieceCheck_eq_true_iff Φ m₀ bound bDig b K φF stmt w).2 hIn
  simp only [Choreo.jointRun, endPieceReveal, Choreo.jointRunAux, Choreo.liftUnif_pure, pure_bind,
    simulateQ_pure, mem_support_pure_iff] at hobs
  subst hobs
  exact ⟨by simp [hc], Set.mem_univ _⟩

end ArkLib.Lattices.Ajtai.InnerOuter
