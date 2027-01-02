/-
Copyright (c) 2024-2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tobias Rothmann, Pablo Martín Vinuelas, Quang Dao
-/
module

public import ArkLib.Commitments.Functional.Hachi.ZeroCheck.Batch
public import ArkLib.Interactive.Choreo.Repeat
public import ArkLib.ToCompPoly.Multilinear.Basic

/-!
# The zero-check of Hachi, Figure 5

Hachi's zero-check [NOZ26, §4.3, Figure 5] reduces the batched identities `H₀ ≡ 0 ∧ H_α ≡ 0`
(`relBatched`, `ZeroCheck/Batch.lean`) to evaluations at direct points, which seed the sum-check
(`Sumcheck/Bridge.lean`). This file writes it as a native script.

The verifier sends `m₀ + m₁` scalar challenges, one per round, and the prover sends nothing. The
first `m₀` challenges form the point `τ₀` of the range polynomial `H₀`, and the last `m₁` form the
point `τα` of the linear polynomial `H_α`. The scalar rounds follow the legacy
`pSpecNestedZeroCheck`, whose soundness needs one coordinate per round (see the legacy
`ZeroCheck/Reduction.lean` for the deviation from the paper's Lemma 10).

## Main definitions

* `nestedZcMapStmt`: the lift statement extended by the two direct points.
* `relNestedZeroCheck`: an opening of the commitment with both batched polynomials zero at the
  statement's points.
* `nestedZeroCheckRound`: one scalar round, which appends a challenge to the prefix.
* `nestedZeroCheckSplit`: the script with no moves that splits the `m₀ + m₁` challenges into `τ₀`
  and `τα`.
* `nestedZeroCheckProtocolSpec`: the protocol spec of the zero-check, `m₀ + m₁` scalar challenges.
* `nestedZeroCheck`: the zero-check as one script, the loop of rounds followed by the split.
* `relBatchedPrefix`: `relBatched` on the statement and its challenge prefix, the relation at each
  boundary of the loop.

## Main statements

* `mem_relNestedZeroCheck_of_relBatched`: a witness for the batched identities satisfies the point
  relation at every pair of points.
* `nestedZeroCheckRound_perfectlyComplete`, `nestedZeroCheckSplit_perfectlyComplete`: completeness
  of the round and of the split.
* `nestedZeroCheck_perfectlyComplete`: the zero-check is perfectly complete from `relBatched` to
  `relNestedZeroCheck`.

## Implementation notes

`nestedZcMapStmt`, `relNestedZeroCheck` and `mem_relNestedZeroCheck_of_relBatched` come from the
legacy `ZeroCheck/Reduction.lean` and `ZeroCheck/Completeness.lean`, which now import this file.
The split uses `Fin.castAdd m₁` and `Fin.natAdd m₀`, as the legacy prover and verifier do. The
script replaces the legacy `nestedZeroCheckReduction`, and its completeness theorem replaces
`nestedZeroCheckReduction_perfectCompleteness`.

## References

* [Nguyen, N. K., O'Rourke, G., and Zhang, J., *Hachi: Efficient Lattice-Based Multilinear
    Polynomial Commitments over Extension Fields*][NOZ26]
-/

@[expose] public section

namespace ArkLib.Lattices.Ajtai.InnerOuter

open CompPoly CPoly ArkLib.Lattices.CyclotomicModulus
open RingSwitching RingSwitching.Lift
open OracleComp Interactive

variable {q : ℕ} [NeZero q] [Fact (Nat.Prime q)] [BEq (ZMod q)] [LawfulBEq (ZMod q)]
  (Φ : CyclotomicModulus (ZMod q)) [IsCyclotomic Φ]
variable {n μ : ℕ} {F : Type} [Field F] [BEq F] [LawfulBEq F]
variable (m₀ m₁ : ℕ) (bound bDig : ℕ)

/-! ## Statements and relations -/

/-- Extend the lift statement by the direct evaluation points assembled from the
scalar-round transcript. -/
def nestedZcMapStmt {TCom : Type} (stmt : LiftStatement Φ TCom F n μ)
    (τ₀ : Fin m₀ → F) (τα : Fin m₁ → F) :
  NestedZeroCheckStatement Φ TCom F n μ m₀ m₁ :=
  ⟨stmt.1, stmt.2.1, stmt.2.2, τ₀, τα⟩

/-- An opening of the statement's commitment satisfying `liftShort`, with both batching
polynomials zero at the statement's evaluation points and `bound ≤ stmt.rlin.bound`.

The shortness conjunct ensures that distinct valid openings of the same commitment form a
`K.Collision`. This relation asserts evaluations at the statement's points, not zero-polynomial
identities. -/
def relNestedZeroCheck (K : LiftCom (LiftedWitness Φ μ n) (liftShort Φ bound bDig))
    (φF : ZMod q →+* F) (b : ℕ) :
    Set (NestedZeroCheckStatement Φ K.TCom F n μ m₀ m₁ × LiftedWitness Φ μ n) :=
  {p |
    K.com p.2 = p.1.t ∧
    liftShort Φ bound bDig p.2 ∧
    CMlPolynomialEval.eval (hZero Φ m₀ φF b p.2) (Vector.ofFn p.1.τ₀) = 0 ∧
    CMlPolynomialEval.eval
        (hAlpha Φ m₁ φF b p.1.rlin p.1.α p.2) (Vector.ofFn p.1.τα) = 0 ∧
    bound ≤ p.1.rlin.bound}

-- `[IsCyclotomic Φ]` is needed only to synthesize the `Rq`/`wTable` instances inside the `hZero`
-- term carried by the relations, which the linter's usage analysis misses.
omit [NeZero q] [IsCyclotomic Φ] [BEq F] [LawfulBEq F] in
/-- **The relation-preservation step of the zero-check.** An honest witness for the batched
identities satisfies the point relation at *every* pair of evaluation points, so no property of
the challenges is used.

This is the relation obligation of completeness. `nestedZeroCheckSplit_perfectlyComplete`
applies it at the points that the challenges assemble, so it is stated for arbitrary `τ₀`, `τα`. -/
theorem mem_relNestedZeroCheck_of_relBatched
    (K : LiftCom (LiftedWitness Φ μ n) (liftShort Φ bound bDig))
    (φF : ZMod q →+* F) (b : ℕ)
    (hμn : (μ + n * rhoDigitCount q b) * Φ.φ.natDegree ≤ 2 ^ m₀)
    (hbound : b - 1 ≤ bound) (hdig : DigitBaseOk q bound bDig)
    (X : LiftStatement Φ K.TCom F n μ) (w : LiftedWitness Φ μ n)
    (h : (X, w) ∈ relBatched Φ m₀ m₁ bound bDig K φF b)
    (τ₀ : Fin m₀ → F) (τα : Fin m₁ → F) :
    (nestedZcMapStmt Φ m₀ m₁ X τ₀ τα, w)
      ∈ relNestedZeroCheck Φ m₀ m₁ bound bDig K φF b := by
  simp only [relBatched, Set.mem_ofPred_eq] at h
  obtain ⟨hcom, hZeroZ, hAlphaZ, hbound'⟩ := h
  refine ⟨hcom, ?_, ?_, ?_, hbound'⟩
  · exact ⟨(hZero_eq_zero_imp_liftShort Φ m₀ φF b bound hμn hbound w hZeroZ).1,
      rhoDigitsShort_of_digitBaseOk Φ hdig w.ρ⟩
  · rw [hZeroZ, CMlPolynomialEval.eval_zero]
  · simp only [nestedZcMapStmt]
    rw [hAlphaZ, CMlPolynomialEval.eval_zero]


/-! ## The zero-check as a native script -/

variable (F) in
/-- **The protocol spec of the zero-check**: `m₀ + m₁` rounds, each a single scalar challenge. -/
abbrev nestedZeroCheckProtocolSpec : ProtocolSpec :=
  Choreo.repeatProtocolSpec (fun _ => ProtocolSpec.challenge F ProtocolSpec.done) (m₀ + m₁)
    ProtocolSpec.done

open scoped Interactive.Choreo.ProtocolNotation in
/-- **One scalar round of the zero-check**: the verifier sends a challenge `c`, and the script
appends it to the challenge prefix. The prover keeps its witness. -/
def nestedZeroCheckRound {TCom : Type} (i : ℕ) :
    Choreo.PlainScript (LiftStatement Φ TCom F n μ × (Fin i → F))
      (LiftStatement Φ TCom F n μ × (Fin (i + 1) → F))
      (ProtocolSpec.challenge F ProtocolSpec.done) (LiftedWitness Φ μ n)
      (LiftedWitness Φ μ n) :=
  protocol
    input x
    verifier sends challenge c : F
    output (x.1, Fin.snoc x.2 c)

open scoped Interactive.Choreo.ProtocolNotation in
/-- **The split of the zero-check's challenges**: a script with no moves that reads the first `m₀`
challenges as `τ₀` and the last `m₁` as `τα`, and extends the lift statement by them. -/
def nestedZeroCheckSplit {TCom : Type} :
    Choreo.PlainScript (LiftStatement Φ TCom F n μ × (Fin (m₀ + m₁) → F))
      (NestedZeroCheckStatement Φ TCom F n μ m₀ m₁) ProtocolSpec.done (LiftedWitness Φ μ n)
      (LiftedWitness Φ μ n) :=
  protocol
    input x
    output nestedZcMapStmt Φ m₀ m₁ x.1 (fun i => x.2 (Fin.castAdd m₁ i))
      (fun i => x.2 (Fin.natAdd m₀ i))

open scoped Interactive.Choreo.ProtocolNotation in
/-- **The zero-check**: `m₀ + m₁` scalar rounds from the empty prefix,
then the split of the challenges into the direct points `τ₀` and `τα`. -/
def nestedZeroCheck {TCom : Type} :
    Choreo.PlainScript (LiftStatement Φ TCom F n μ) (NestedZeroCheckStatement Φ TCom F n μ m₀ m₁)
      (nestedZeroCheckProtocolSpec F m₀ m₁) (LiftedWitness Φ μ n) (LiftedWitness Φ μ n) :=
  protocol
    input s
    repeat i < m₀ + m₁ from (s, Fin.elim0), statement (LiftStatement Φ TCom F n μ × (Fin i → F))
      run nestedZeroCheckRound Φ i
    run nestedZeroCheckSplit Φ m₀ m₁

/-- **The relation at a boundary of the zero-check's loop**: `relBatched` on the lift statement,
whatever the challenge prefix. -/
def relBatchedPrefix (K : LiftCom (LiftedWitness Φ μ n) (liftShort Φ bound bDig))
    (φF : ZMod q →+* F) (b : ℕ) (i : ℕ) :
    Set (((LiftStatement Φ K.TCom F n μ × (Fin i → F)) × Unit) × LiftedWitness Φ μ n) :=
  {x | (x.1.1.1, x.2) ∈ relBatched Φ m₀ m₁ bound bDig K φF b}

omit [NeZero q] [IsCyclotomic Φ] [BEq F] [LawfulBEq F] in
/-- **Perfect completeness of a scalar round.** Every honest run accepts, and the round keeps the
lift statement and the witness, so `relBatchedPrefix` holds before and after it. -/
theorem nestedZeroCheckRound_perfectlyComplete
    (K : LiftCom (LiftedWitness Φ μ n) (liftShort Φ bound bDig))
    (φF : ZMod q →+* F) (b : ℕ) (i : ℕ) :
    Choreo.PerfectlyComplete (nestedZeroCheckRound (TCom := K.TCom) (F := F) Φ i)
      (relBatchedPrefix Φ m₀ m₁ bound bDig K φF b i)
      (relBatchedPrefix Φ m₀ m₁ bound bDig K φF b (i + 1)) := by
  rintro ⟨x, u⟩ w hIn obs hobs
  simp only [Choreo.jointRun, nestedZeroCheckRound, Choreo.jointRunAux, pure_bind, simulateQ_pure,
    mem_support_bind_iff, Choreo.support_drawRootChal, Set.mem_univ, true_and,
    mem_support_pure_iff] at hobs
  obtain ⟨res, ⟨c, rfl⟩, rfl⟩ := hobs
  exact ⟨rfl, hIn⟩

omit [NeZero q] [IsCyclotomic Φ] [BEq F] [LawfulBEq F] in
/-- **Perfect completeness of the split.** Every honest run accepts, and the extended statement
satisfies the point relation (`mem_relNestedZeroCheck_of_relBatched`). -/
theorem nestedZeroCheckSplit_perfectlyComplete
    (K : LiftCom (LiftedWitness Φ μ n) (liftShort Φ bound bDig))
    (φF : ZMod q →+* F) (b : ℕ)
    (hμn : (μ + n * rhoDigitCount q b) * Φ.φ.natDegree ≤ 2 ^ m₀)
    (hbound : b - 1 ≤ bound) (hdig : DigitBaseOk q bound bDig) :
    Choreo.PerfectlyComplete (nestedZeroCheckSplit (TCom := K.TCom) (F := F) Φ m₀ m₁)
      (relBatchedPrefix Φ m₀ m₁ bound bDig K φF b (m₀ + m₁))
      (plainRel (relNestedZeroCheck Φ m₀ m₁ bound bDig K φF b)) := by
  rintro ⟨x, u⟩ w hIn obs hobs
  simp only [Choreo.jointRun, nestedZeroCheckSplit, Choreo.jointRunAux_finish,
    mem_support_pure_iff] at hobs
  subst hobs
  exact ⟨rfl, mem_relNestedZeroCheck_of_relBatched Φ m₀ m₁ bound bDig K φF b hμn hbound hdig
    x.1 w hIn _ _⟩

omit [NeZero q] [IsCyclotomic Φ] [BEq F] [LawfulBEq F] in
/-- **Perfect completeness of the zero-check.** From a witness for the batched identities, every
honest run of `nestedZeroCheck` accepts, and the witness satisfies the point relation at the
points that the challenges assemble. `Choreo.PerfectlyComplete.repeatUp` composes the rounds
through `relBatchedPrefix`, and the split ends the loop. The hypotheses are those of
`mem_relNestedZeroCheck_of_relBatched`. -/
theorem nestedZeroCheck_perfectlyComplete
    (K : LiftCom (LiftedWitness Φ μ n) (liftShort Φ bound bDig))
    (φF : ZMod q →+* F) (b : ℕ)
    (hμn : (μ + n * rhoDigitCount q b) * Φ.φ.natDegree ≤ 2 ^ m₀)
    (hbound : b - 1 ≤ bound) (hdig : DigitBaseOk q bound bDig) :
    Choreo.PerfectlyComplete (nestedZeroCheck (TCom := K.TCom) (F := F) Φ m₀ m₁)
      (plainRel (relBatched Φ m₀ m₁ bound bDig K φF b))
      (plainRel (relNestedZeroCheck Φ m₀ m₁ bound bDig K φF b)) := by
  rintro ⟨s, u⟩ w hIn
  exact Choreo.PerfectlyComplete.repeatUp (m := .plain)
    (T := fun i => LiftStatement Φ K.TCom F n μ × (Fin i → F)) (B := Function.const ℕ _)
    (W := Function.const ℕ _) (p := Function.const ℕ _) (m₀ + m₁)
    (body := fun i y => nestedZeroCheckRound Φ i y)
    (tail := fun y => nestedZeroCheckSplit Φ m₀ m₁ y)
    (relBatchedPrefix Φ m₀ m₁ bound bDig K φF b)
    (fun i => nestedZeroCheckRound_perfectlyComplete Φ m₀ m₁ bound bDig K φF b i)
    (nestedZeroCheckSplit_perfectlyComplete Φ m₀ m₁ bound bDig K φF b hμn hbound hdig)
    ((s, Fin.elim0), u) w hIn

end ArkLib.Lattices.Ajtai.InnerOuter
