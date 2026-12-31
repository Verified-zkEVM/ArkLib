/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Julian Sutherland
-/
import ArkLib.ProofSystem.Zook.Interaction.Completeness
import ArkLib.ProofSystem.Zook.Interaction.ProtocolKnowledge
import ArkLib.ProofSystem.Zook.CompPoly
import ArkLib.ProofSystem.Zook.Interaction.ErrorBound
import Mathlib.Algebra.Field.ZMod

/-!
# Runs of the ZOOK scripts

These checks evaluate the explicit round polynomials of ZOOK [CFW26] and run its `Choreo` scripts
on small instances. The honest prover runs against the verifier, deterministic handlers answer the
challenges with fixed values, and every expected value below was computed by hand.

## The explicit polynomials over `ZMod 7`

* **Claim.** For the form `sl = (1, 2 | 3, 4)` and the message `w = (2, 0 | 1, 3)` in two rows,
  `P₀₀ = 2`, `P₀₁ = 0`, `P₁₀ = 6`, `P₁₁ = 1`, so `claimRoundPoly` is
  `2 (1 - X)² + 6 X (1 - X) + X² = 2 + 2 X + 4 X²`. It is the product of the folded form
  `(1 + 2 X, 2 + 2 X)` with the folded message `(2 - X, 3 X)`. Its values at `0` and `1` are `2`
  and `1`, and their sum is the claim `⟨sl, w⟩ = 3`.
* **Mask.** For `m = (2)` and the mask `σ = ((1, 2), (3, 4), (5, 6))` of two variables,
  `U(X₁, X₂) = 2 (ŝ₀ + ŝ₁ (X₁ + X₂))` with `ŝₑ = σ₀ₑ X₁ X₂ + σ₁ₑ X₂ + σ₂ₑ`. The first round
  polynomial `U(X, 0) + U(X, 1)` is `2 (23 + 19 X + 2 X²) = 4 + 3 X + 4 X²`. Its values at `0` and
  `1` are both `4`, and their sum is the sum `1` of `U` over the hypercube. After the challenge
  `2` the mask is `((5, 1), (5, 6))` and the round polynomial is `6 + 5 X + 2 X²`, whose values at
  `0` and `1` add up to `5`, the value of the first one at `2`.

## The zero-knowledge sumcheck over `ZMod 7`

The instance has `K = 2`, `ℓ = a = 1`, `dₘ = 1`, `dₛ = 3`, the forms `(1, 2, 3, 4)` and
`(2, 0, 1, 5)`, the message `(1, 3, 0, 2 | 4, 1, 6, 5)` and the mask `σ` above. The claim is
`μ = 5`, and the mask sum is `μ̃ = 1`. With `ε = 3`, the round polynomial of the claim on the
message is `3 (1 + 3 X) = 3 + 2 X`, so the honest first message is `5 X + 4 X²`, with
`ĥ₁(0) + ĥ₁(1) = 2 = μ̃ + μ ε`. With `γ₁ = 2`, the folded message is `(6, 1 | 1, 2)`, the claim
part of the second round is `3 (2 + 5 X + 5 X²) = 6 + X + X²`, and the honest second message is
`5 + 6 X + 3 X²`, with `ĥ₂(0) + ĥ₂(1) = 5 = ĥ₁(2)`. With `γ₂ = 3`, the output claim is
`ĥ₂(3) = 1`.

The verifier accepts this run, and the output claim is the value of the output form
`sumcheckForm` on the prover's final state (Theorem 6.3 of [CFW26]). It rejects the claim `6`.
On hand-made transcripts, it rejects a first message with a wrong sum, and it rejects
`1 + 3 X + 4 X²`, which has the right sum, against the honest second message. Followed by the
consistent second message `6 X + 3 X²`, that first message is accepted with the output claim `3`,
which is false: the sumcheck reduces the claim and does not decide it.

## The zero-knowledge sumcheck over a noncommutative ring

The same harness runs over `R = M = Matrix (Fin 2) (Fin 2) (ZMod 5)`. For the form `(E₁₂, 1)` and
the message `(E₂₁, D)` with `D = (1, 2; 3, 4)`, the products are `P₀₀ = E₁₂ E₂₁ = E₁₁`,
`P₀₁ = E₁₂ D = (3, 4; 0, 0)`, `P₁₀ = E₂₁` and `P₁₁ = D`, so `claimRoundPoly` has the coefficients
`(1, 0; 0, 0)`, `(1, 4; 1, 0)` and `(4, 3; 2, 4)`, and its values at `0` and `1` add up to
`E₁₁ + D = (2, 2; 3, 4)`. The polynomial `E₁₂ + E₂₁ X + X²` takes the value
`E₁₂ + E₂₁ D + D² = (2, 1; 1, 4)` at `D`; the scalar acts on the right, and `D E₂₁ ≠ E₂₁ D`.
CompPoly's `CPolynomial.eval` gives the same value (`UniPoly.eval_eq_cpolynomial_eval`).

The sumcheck run uses matrices that do not commute. With scalar challenges, which are central,
the verifier accepts the true claim, the output claim holds, and the claim plus `1` is rejected.
The values of this run were not computed by hand: the verifier's checks and the output form
check them. With the challenge set of all matrices and the challenge `D`, the honest run fails:
the verifier rejects when `γ₁ = D`, and when `γ₂ = D` it accepts with an output claim that is
false. Completeness needs central challenges.

## ZOOK with one stage over `ZMod 7`

`zook` runs with `N = 1`: one sumcheck round, a code switch between two Reed–Solomon codes on the
seven points of `ZMod 7`, and the base case on the second code with two rows. The honest prover
draws `1 + 6` private coins in the code switch and `6 + 6` in the base case, `19` in all. The
verifier accepts the true claim `2` and rejects the claim `3`. It rejects a word changed at the
position `5` that the code switch queries, and accepts a word changed at the position `4`, which
no query reads. The examples instantiate `zook_perfectlyComplete` at this fixture and show that
the input of the honest run lies in its relation. Two more examples instantiate
`zook_rbrSoundness` and `zook_rbrKnowledgeSoundness` at the fixture, to show that their
hypotheses hold together.

A check with `Lean.collectAxioms` confirms that the security theorems of ZOOK and the CompPoly
bridge use no axiom beyond `propext`, `Classical.choice` and `Quot.sound`.

## Correspondence with [CFW26]

* `outputHolds`: Theorem 6.3.

## References

* [Chiesa, A., Fenzi, G., and Weissenberg, G., *Zero-Knowledge IOPPs for Constrained
    Interleaved Codes*][CFW26]
-/

namespace Zook.ProtocolTest

open Interactive Interaction OracleComp OracleSpec
open scoped RightActions

/-- The test field `ZMod 7`. -/
abbrev F := ZMod 7

/-- The challenge set: every element of `F`. -/
abbrev Ch : Set F := Set.univ

/-- An element of `F` as a challenge. -/
def ch (x : F) : Ch := ⟨x, Set.mem_univ x⟩

/-! ### The explicit polynomials -/

/-- The linear form `(1, 2, 3, 4)` on two rows of length `2`. -/
def sl₂ : ⟨F{4}|(Unit) := fun _ ↦ Matrix.of fun _ ↦ ![1, 2, 3, 4]

/-- The message with the rows `(2, 0)` and `(1, 3)`. -/
def w₂ : Fin (2 ^ (0 + 1) * 2) → F := ![2, 0, 1, 3]

/-- The round polynomial of the claim `⟨sl₂, w₂⟩`. -/
def claimPoly₂ : UniPoly F 3 :=
  claimRoundPoly (j := 0) (k := 0) (n := 2) (N := 4) rfl sl₂ () Fin.elim0 w₂

/-- info: [2, 2, 4] -/
#guard_msgs in
#eval List.ofFn claimPoly₂

/-- info: (2, 1, 3) -/
#guard_msgs in
#eval (claimPoly₂.eval (0 : F), claimPoly₂.eval (1 : F), ⟪sl₂ () 0, w₂⟫)

/-- The weights `m = (2)` of the mask polynomial, of degree `dₘ = 1`. -/
def m : Fin 1 → F := ![2]

/-- The mask `σ = ((1, 2), (3, 4), (5, 6))` of two variables, with `dₘ = 1` and `dₛ = 3`. -/
def σ : Mask F 2 1 3 := ![![1, 2], ![3, 4], ![5, 6]]

/-- info: [4, 3, 4] -/
#guard_msgs in
#eval List.ofFn (maskStepPoly (k := 1) 3 m σ (Fin.elim0 : Fin 0 → F))

/-- info: (4, 4, 1) -/
#guard_msgs in
#eval ((maskStepPoly (k := 1) 3 m σ (Fin.elim0 : Fin 0 → F)).eval (0 : F),
  (maskStepPoly (k := 1) 3 m σ (Fin.elim0 : Fin 0 → F)).eval (1 : F),
  ∑ b : BHypercube 2, U σ m (b : Fin 2 → F))

/-- info: [[5, 1], [5, 6]] -/
#guard_msgs in
#eval List.ofFn fun i ↦ List.ofFn (maskFix σ 2 i)

/-- info: [6, 5, 2] -/
#guard_msgs in
#eval List.ofFn (maskStepPoly (k := 0) 3 m (maskFix σ 2) (![2] : Fin 1 → F))

/-- info: [6, 5, 2] -/
#guard_msgs in
#eval List.ofFn (maskRoundPoly (d := 1) 0 (maskCols m (maskFix σ 2)) (![2] : Fin 1 → F))

/-! ### The harness of the zero-knowledge sumcheck

The harness is generic in the ring `R`, with `M = Σ = R`, the right regular module. The instance
has `K = 2` variables, rows of length `ℓ = 1` and `a = 1`, a mask of degree `dₘ = 1` and `dₛ = 3`,
and seeds of length `r = 1`. -/

section Harness

variable {R : Type} [Ring R] [DecidableEq R] {Ch : Set R} {m' : Type → Type} [Monad m']

/-- The challenge handler of the mask sum, which answers `ε`. -/
def maskChallenge (ε : Ch) (c : ChallengeNode oracleRoles (maskProtocolSpec R Ch)) :
    m' (challengeSpec oracleRoles (maskProtocolSpec R Ch) c) :=
  match c with
  | ⟨.inl ⟨⟩, h⟩ => nomatch h
  | ⟨.inr ⟨_, .inl ⟨⟩⟩, _⟩ => pure ε
  | ⟨.inr ⟨_, .inr ⟨_, n⟩⟩, _⟩ => n.elim

/-- The challenge handler of a sumcheck round, which answers `γ`. -/
def roundChallenge (γ : Ch) (c : ChallengeNode oracleRoles (roundProtocolSpec R Ch 3)) :
    m' (challengeSpec oracleRoles (roundProtocolSpec R Ch 3) c) :=
  match c with
  | ⟨.inl ⟨⟩, h⟩ => nomatch h
  | ⟨.inr ⟨_, .inl ⟨⟩⟩, _⟩ => pure γ
  | ⟨.inr ⟨_, .inr ⟨_, n⟩⟩, _⟩ => n.elim

/-- The challenge handler of the protocol with no message. -/
def noChallenge (c : ChallengeNode oracleRoles OracleProtocolSpec.done) :
    m' (challengeSpec oracleRoles OracleProtocolSpec.done c) :=
  nomatch c.val

/-- The challenge handler of the sumcheck with two rounds: it answers `ε`, `γ₁` and `γ₂`. -/
def challenges (ε γ₁ γ₂ : Ch) :
    QueryImpl (challengeSpec oracleRoles (sumcheckProtocolSpec R Ch 2 3)) Id where
  toFun := combineDraw oracleRoles (maskProtocolSpec R Ch) _ (maskChallenge ε) fun _ ↦
    combineDraw oracleRoles (roundProtocolSpec R Ch 3)
      (fun _ ↦ (roundProtocolSpec R Ch 3).append fun _ ↦ OracleProtocolSpec.done)
      (roundChallenge γ₁) fun _ ↦
        combineDraw oracleRoles (roundProtocolSpec R Ch 3) (fun _ ↦ OracleProtocolSpec.done)
          (roundChallenge γ₂) fun _ ↦ noChallenge

/-- The private coins. Every draw answers `0`. The honest prover of the sumcheck draws none. -/
def coins : QueryImpl unifSpec Id where
  toFun n := pure ⟨0, Nat.zero_lt_succ n⟩

variable (Ch) in
/-- The sumcheck script of the harness. -/
def script (m : Fin 1 → R) (sl slₐ : ⟨R{2 ^ 2 * 1}|(Unit)) :=
  sumcheck (R := R) (M := R) («Σ» := R) (ι := Fin 1) (St := Unit) (k := 2) (ℓ := 1) (a := 1)
    (dₘ := 1) (dₛ := 3) (r := 1) (Ch := Ch) m sl slₐ

/-- The input oracle. The sumcheck does not query it. -/
def word : InterleavedWord (Fin 1) R (2 + 0) := fun _ _ ↦ 0

/-- Run the honest prover of the sumcheck against its verifier on the claim `μ`, with the
challenges `ε`, `γ₁` and `γ₂`. -/
def run (m : Fin 1 → R) (sl slₐ : ⟨R{2 ^ 2 * 1}|(Unit)) (wit : MaskedWitness R 2 1 1 1 3 1)
    (μ : R) (ε γ₁ γ₂ : Ch) :=
  simulateQ (coins + challenges ε γ₁ γ₂)
    ((Choreo.oracleReduction (script Ch m sl slₐ)).runOutcome (μ, ()) word wit)

/-- The verifier's output claim `μ'` of a run, or `none` if it rejects. -/
def verdict (m : Fin 1 → R) (sl slₐ : ⟨R{2 ^ 2 * 1}|(Unit)) (wit : MaskedWitness R 2 1 1 1 3 1)
    (μ : R) (ε γ₁ γ₂ : Ch) : Option R :=
  (run m sl slₐ wit μ ε γ₁ γ₂).2.2.map fun out ↦ out.1.1

/-- The output claim of a run holds: `μ'` is the value of the output form `sumcheckForm` at the
message and the mask that the honest prover holds after the run. -/
def outputHolds (m : Fin 1 → R) (sl slₐ : ⟨R{2 ^ 2 * 1}|(Unit))
    (wit : MaskedWitness R 2 1 1 1 3 1) (μ : R) (ε γ₁ γ₂ : Ch) : Bool :=
  let out := run m sl slₐ wit μ ε γ₁ γ₂
  out.2.2.any fun v ↦
    decide (⟪sumcheckForm m sl slₐ v.1.2 0, (plusWitness out.2.1.2).1⟫ = v.1.1)

variable (R Ch) in
/-- The protocol of the sumcheck with two rounds, written out. -/
abbrev flatSpec : OracleProtocolSpec :=
  .message R fun _ ↦ .challenge Ch <| .message (UniPoly R 3) fun _ ↦ .challenge Ch <|
    .message (UniPoly R 3) fun _ ↦ .challenge Ch .done

/-- The prover's messages `(μ̃, ĥ₁, ĥ₂)` of a run. -/
def messages (m : Fin 1 → R) (sl slₐ : ⟨R{2 ^ 2 * 1}|(Unit))
    (wit : MaskedWitness R 2 1 1 1 3 1) (μ : R) (ε γ₁ γ₂ : Ch) : R × List R × List R :=
  match (show OracleTranscript (flatSpec R Ch) from (run m sl slₐ wit μ ε γ₁ γ₂).1) with
  | ⟨μt, _, h₁, _, h₂, _, _⟩ => (μt, List.ofFn h₁, List.ofFn h₂)

/-- The verifier's output claim `μ'` on the claim `μ` and the transcript
`(μ̃, ε, ĥ₁, γ₁, ĥ₂, γ₂)`, or `none` if it rejects. -/
def decision (m : Fin 1 → R) (sl slₐ : ⟨R{2 ^ 2 * 1}|(Unit)) (μ μt : R) (ε : Ch)
    (h₁ : UniPoly R 3) (γ₁ : Ch) (h₂ : UniPoly R 3) (γ₂ : Ch) : Option R :=
  ((Choreo.oracleVerifier (script Ch m sl slₐ)).decisionOn ((μ, ()), word)
    (show OracleTranscript (flatSpec R Ch) from ⟨μt, ε, h₁, γ₁, h₂, γ₂, ⟨⟩⟩)).map fun out ↦ out.1.1

end Harness

/-! ### The zero-knowledge sumcheck over `ZMod 7` -/

/-- The linear form `(1, 2, 3, 4)` on the main block: four rows of length `ℓ = 1`. -/
def sl : ⟨F{2 ^ 2 * 1}|(Unit) := fun _ ↦ Matrix.of fun _ ↦ ![1, 2, 3, 4]

/-- The linear form `(2, 0, 1, 5)` on the auxiliary block: four rows of length `a = 1`. -/
def slₐ : ⟨F{2 ^ 2 * 1}|(Unit) := fun _ ↦ Matrix.of fun _ ↦ ![2, 0, 1, 5]

/-- The message: the main block `(1, 3, 0, 2)`, then the auxiliary block `(4, 1, 6, 5)`. -/
def msg : Fin (2 ^ 2 * 1 + 2 ^ 2 * 1) → F := ![1, 3, 0, 2, 4, 1, 6, 5]

/-- The randomness: the mask `σ`, then the seeds `(1, 1, 2, 3)` of the four rows. -/
def rand : Fin ((2 + 1) * p 1 3 + 2 ^ 2 * 1) → F := ![1, 2, 3, 4, 5, 6, 1, 1, 2, 3]

/-- The honest witness of the sumcheck. -/
def wit : MaskedWitness F 2 1 1 1 3 1 := (msg, rand)

/-- info: ([[1, 2], [3, 4], [5, 6]], 5) -/
#guard_msgs in
#eval ((List.ofFn fun i ↦ List.ofFn (witnessMask wit i)), ⟪slsla sl slₐ () 0, msg⟫)

/-- info: [3, 2, 0] -/
#guard_msgs in
#eval List.ofFn (claimStepPoly (j := 0) (k := 1) (ℓ := 1) (a := 1) (dₛ := 3) rfl rfl sl slₐ ()
  (3 : F) Fin.elim0 msg)

/-- info: [6, 1, 1, 2] -/
#guard_msgs in
#eval List.ofFn (foldMsg (k := 1) (ℓ := 1) (a := 1) msg (2 : F))

/-- info: (1, [0, 5, 4], [5, 6, 3]) -/
#guard_msgs in
#eval messages m sl slₐ wit 5 (ch 3) (ch 2) (ch 3)

/-- info: (some 1, true) -/
#guard_msgs in
#eval (verdict m sl slₐ wit 5 (ch 3) (ch 2) (ch 3), outputHolds m sl slₐ wit 5 (ch 3) (ch 2) (ch 3))

/-- info: none -/
#guard_msgs in
#eval verdict m sl slₐ wit 6 (ch 3) (ch 2) (ch 3)

/-- info: (some 1, none, none, some 3) -/
#guard_msgs in
#eval (decision m sl slₐ 5 1 (ch 3) ![0, 5, 4] (ch 2) ![5, 6, 3] (ch 3),
  decision m sl slₐ 5 1 (ch 3) ![0, 5, 5] (ch 2) ![5, 6, 3] (ch 3),
  decision m sl slₐ 5 1 (ch 3) ![1, 3, 4] (ch 2) ![5, 6, 3] (ch 3),
  decision m sl slₐ 5 1 (ch 3) ![1, 3, 4] (ch 2) ![0, 6, 3] (ch 3))

/-! ### The zero-knowledge sumcheck over a noncommutative ring -/

/-- The ring of `2 × 2` matrices over `ZMod 5`, which is not commutative. -/
abbrev Mat := Matrix (Fin 2) (Fin 2) (ZMod 5)

/-- The challenge set: the scalar matrices, which are central. -/
abbrev Scalars : Set Mat := Set.range fun c : ZMod 5 ↦ Matrix.scalar (Fin 2) c

/-- The scalar matrix of `c` as a challenge. -/
def sc (c : ZMod 5) : Scalars := ⟨Matrix.scalar (Fin 2) c, c, rfl⟩

/-- A matrix as a challenge of the set of all matrices. -/
def anyMat (A : Mat) : (Set.univ : Set Mat) := ⟨A, Set.mem_univ A⟩

/-- The entries of a matrix, row by row. -/
def entries (A : Mat) : List (ZMod 5) := [A 0 0, A 0 1, A 1 0, A 1 1]

/-- The linear form `(E₁₂, 1)` on two rows of length `1`. -/
def slMat₂ : ⟨Mat{2}|(Unit) := fun _ ↦ Matrix.of fun _ ↦ ![!![0, 1; 0, 0], 1]

/-- The message with the rows `E₂₁` and `D = (1, 2; 3, 4)`. -/
def wMat₂ : Fin (2 ^ (0 + 1) * 1) → Mat := ![!![0, 0; 1, 0], !![1, 2; 3, 4]]

/-- The round polynomial of the claim `⟨slMat₂, wMat₂⟩`. -/
def claimPolyMat₂ : UniPoly Mat 3 :=
  claimRoundPoly (j := 0) (k := 0) (n := 1) (N := 2) rfl slMat₂ () Fin.elim0 wMat₂

/-- info: [[1, 0, 0, 0], [1, 4, 1, 0], [4, 3, 2, 4]] -/
#guard_msgs in
#eval (List.ofFn claimPolyMat₂).map entries

/-- info: ([2, 2, 3, 4], [2, 2, 3, 4]) -/
#guard_msgs in
#eval (entries (claimPolyMat₂.eval (0 : Mat) + claimPolyMat₂.eval (1 : Mat)),
  entries ⟪slMat₂ () 0, wMat₂⟫)

/-- The polynomial `E₁₂ + E₂₁ X + X²` over the matrices. -/
def hMat : UniPoly Mat 3 := ![!![0, 1; 0, 0], !![0, 0; 1, 0], 1]

/-- info: ([2, 1, 1, 4], [2, 1, 1, 4]) -/
#guard_msgs in
#eval (entries (hMat.eval (!![1, 2; 3, 4] : Mat)),
  entries ((CompPoly.CPolynomial.ofFn hMat).eval (!![1, 2; 3, 4] : Mat)))

/-- info: (2, 2) -/
#guard_msgs in
#eval (claimPoly₂.eval (3 : F), (CompPoly.CPolynomial.ofFn claimPoly₂).eval (3 : F))

example (x : Mat) : hMat.eval x = (CompPoly.CPolynomial.ofFn hMat).eval x :=
  UniPoly.eval_eq_cpolynomial_eval hMat x

example (x : Mat) : hMat.eval x = Polynomial.eval x (CompPoly.CPolynomial.ofFn hMat).toPoly :=
  UniPoly.eval_eq_polynomial_eval hMat x

/-- The weight `(1, 1; 0, 1)` of the mask polynomial. -/
def mMat : Fin 1 → Mat := ![!![1, 1; 0, 1]]

/-- The linear form on the main block. -/
def slMat : ⟨Mat{2 ^ 2 * 1}|(Unit) := fun _ ↦ Matrix.of fun _ ↦
  ![!![0, 1; 0, 0], 1, !![1, 2; 3, 4], !![2, 0; 1, 1]]

/-- The linear form on the auxiliary block. -/
def slₐMat : ⟨Mat{2 ^ 2 * 1}|(Unit) := fun _ ↦ Matrix.of fun _ ↦
  ![!![0, 0; 1, 0], !![1, 1; 1, 1], 2, !![3, 1; 4, 1]]

/-- The message: the entry `i` is `(i, 1; 2 i, i + 3)`. -/
def msgMat : Fin (2 ^ 2 * 1 + 2 ^ 2 * 1) → Mat :=
  fun i ↦ !![(i.val : ZMod 5), 1; 2 * (i.val : ZMod 5), (i.val : ZMod 5) + 3]

/-- The randomness: the entry `i` is `(1, i; i², 2)`. -/
def randMat : Fin ((2 + 1) * p 1 3 + 2 ^ 2 * 1) → Mat :=
  fun i ↦ !![1, (i.val : ZMod 5); (i.val : ZMod 5) * (i.val : ZMod 5), 2]

/-- The honest witness of the sumcheck over the matrices. -/
def witMat : MaskedWitness Mat 2 1 1 1 3 1 := (msgMat, randMat)

/-- The true claim `⟨sl ‖ slₐ, f⟩`. -/
def μMat : Mat := ⟪slsla slMat slₐMat () 0, msgMat⟫

/-- info: false -/
#guard_msgs in
#eval decide (msgMat 0 * msgMat 1 = msgMat 1 * msgMat 0)

/-- info: (true, true) -/
#guard_msgs in
#eval ((verdict mMat slMat slₐMat witMat μMat (sc 3) (sc 2) (sc 4)).isSome,
  outputHolds mMat slMat slₐMat witMat μMat (sc 3) (sc 2) (sc 4))

/-- info: false -/
#guard_msgs in
#eval (verdict mMat slMat slₐMat witMat (μMat + 1) (sc 3) (sc 2) (sc 4)).isSome

/-- info: (false, true, false) -/
#guard_msgs in
#eval ((verdict mMat slMat slₐMat witMat μMat (anyMat 3) (anyMat !![1, 2; 3, 4])
    (anyMat 4)).isSome,
  (verdict mMat slMat slₐMat witMat μMat (anyMat 3) (anyMat 2) (anyMat !![1, 2; 3, 4])).isSome,
  outputHolds mMat slMat slₐMat witMat μMat (anyMat 3) (anyMat 2) (anyMat !![1, 2; 3, 4]))

/-! ### ZOOK with one stage over `ZMod 7`

The first code has `2 ^ 1` rows with `ℓ = 1`, `a = 1`, a mask of length `p = 2` and a seed of
length `r = 1`. The stage runs one sumcheck round and switches to the second code, whose message
has the `1 + 1 + 2 + 1 + 1 = 6` entries of the folded message, the mask, the seed and the
out-of-domain randomness, in `2 ^ 1` rows with `ℓ = 2` and `a = 1`. Both codes are Reed–Solomon
codes on all `7` points of `ZMod 7`, of dimensions `5` and `6`. -/

/-- The numbers of variables of the codes. Only the first two are used. -/
def dimK : ℕ → ℕ
  | 0 => 1
  | 1 => 1
  | _ + 2 => 0

/-- The lengths of the main blocks of the codes. Only the first two are used. -/
def dimℓ : ℕ → ℕ
  | 0 => 1
  | 1 => 2
  | i + 2 => 4 * i + 7

/-- The lengths of the auxiliary blocks of the codes. Only the first two are used. -/
def dimA : ℕ → ℕ
  | 0 => 1
  | 1 => 1
  | _ + 2 => 0

/-- The message of each code switch has the length of the message of the next code. -/
theorem dim_eq : ∀ i, dimℓ i + dimA i + p 1 3 + 1 + 1 =
    2 ^ dimK (i + 1) * dimℓ (i + 1) + 2 ^ dimK (i + 1) * dimA (i + 1)
  | 0 => rfl
  | 1 => rfl
  | i + 2 => by
    simp only [dimℓ, dimA, dimK, p]
    omega

/-- The coefficients of a message with its randomness: main, auxiliary, mask, seed. -/
def coefficients {q n a r : ℕ} (x : MessageWithRandomness (ZMod q) n a (p 1 3) r) :
    Fin (n + a + (p 1 3 + r)) → ZMod q :=
  Fin.append (Fin.append x.main x.aux) (Fin.append x.mask x.seed)

/-- The Reed–Solomon encoding over `ZMod q` on the points `0, …, 6`: the value at `z` of the
polynomial with the coefficients of the message and its randomness. -/
def rsOver (q n a r : ℕ) :
    MessageWithRandomness (ZMod q) n a (p 1 3) r →ₗ[(ZMod q)ᵐᵒᵖ] (Fin 7 → Fin 1 → ZMod q) where
  toFun x := fun z _ ↦ ∑ j, coefficients x j * (z.val : ZMod q) ^ j.val
  map_add' x y := by
    have h : coefficients (x + y) = coefficients x + coefficients y := by
      change Fin.append (Fin.append (x.main + y.main) (x.aux + y.aux))
        (Fin.append (x.mask + y.mask) (x.seed + y.seed)) = _
      rw [append_add, append_add, append_add]
      rfl
    funext z c
    simp [h, add_mul, Finset.sum_add_distrib]
  map_smul' c x := by
    have h : coefficients (c • x) = c • coefficients x := by
      change Fin.append (Fin.append (c • x.main) (c • x.aux))
        (Fin.append (c • x.mask) (c • x.seed)) = _
      rw [append_smul, append_smul, append_smul]
      rfl
    funext z k
    simp [h, Finset.sum_mul, mul_right_comm]

/-- The Reed–Solomon encoding on the `7` points of `F`. -/
abbrev rs (n a r : ℕ) : MessageWithRandomness F n a (p 1 3) r →ₗ[Fᵐᵒᵖ] (Fin 7 → Fin 1 → F) :=
  rsOver 7 n a r

/-- The input linear form `(1, 2, 3, 4)` on the main and the auxiliary block. -/
def S₀ : ⟨F{2 ^ dimK 0 * dimℓ 0 + 2 ^ dimK 0 * dimA 0}|(Unit) :=
  fun _ ↦ Matrix.of fun _ ↦ ![1, 2, 3, 4]

/-- The input message: the main block `(1, 3)`, then the auxiliary block `(4, 1)`. -/
def msg₀ : Fin (2 ^ dimK 0 * dimℓ 0 + 2 ^ dimK 0 * dimA 0) → F := ![1, 3, 4, 1]

/-- The input randomness: the mask `((1, 2), (3, 4))`, then the seeds `(5, 6)` of the rows. -/
def rand₀ : Fin ((dimK 0 + 1) * p 1 3 + 2 ^ dimK 0 * 1) → F := ![1, 2, 3, 4, 5, 6]

/-- The input word: the rows are the values of `1 + 4 z + 3 z² + 4 z³ + 5 z⁴` and of
`3 + z + 4 z² + 6 z³ + 6 z⁴`. -/
def word₀ : InterleavedWord (Fin 7) (Fin 1 → F) (dimK 0 + 0) :=
  Enc_C_flat' (k := dimK 0) (rs (dimℓ 0) (dimA 0) 1) msg₀ rand₀

/-- info: ([[1, 3], [3, 6], [0, 4]], 2) -/
#guard_msgs in
#eval (([0, 1, 2] : List (Fin 7)).map fun z ↦ [word₀ z ![0] 0, word₀ z ![1] 0], ⟪S₀ () 0, msg₀⟫)

/-- The out-of-domain zero-evader: the row `(1, ρ, ρ², …)`. -/
def zeood {q : ℕ} (i : ℕ) (ρ : ZMod q) :
    Matrix (Fin 1) (Fin (dimℓ i + dimA i + p 1 3 + 1 + 1)) (ZMod q) :=
  Matrix.of fun _ j ↦ ρ ^ j.val

/-- The batching zero-evader: the column `(1, ρ, ρ²)`. -/
def ze {q : ℕ} (_ : ℕ) (ρ : ZMod q) : Matrix (Fin (1 + 1 + 1 * 1)) (Fin 1) (ZMod q) :=
  Matrix.of fun j _ ↦ ρ ^ j.val

/-- ZOOK with one stage on the fixture. -/
def zookScript :=
  zook (R := F) (M := F) (St₀ := Unit) (Ch := Ch) (dₘ := 1) (dₛ := 3) (w := 1)
    (ι := fun _ ↦ Fin 7) (Dood := fun _ ↦ F) (Dze := fun _ ↦ F) (K := dimK) (ℓ := dimℓ)
    (a := dimA) (r := fun _ ↦ 1) (rood := fun _ ↦ 1) (tood := fun _ ↦ 1) (t := fun _ ↦ 1)
    1 m (fun i ↦ rs (dimℓ i) (dimA i) 1) dim_eq zeood ze S₀

/-- The protocol spec of the code switch of the stage. -/
abbrev switchSpec : OracleProtocolSpec :=
  codeSwitchProtocolSpec F (BHypercube (dimK 1) → Fin 1 → F) (Fin 7) (Fin 7) F F 1 1

/-- The protocol spec of the base case. -/
abbrev baseSpec : OracleProtocolSpec :=
  baseProtocolSpec F F (BHypercube (dimK 1) → Fin 1 → F) (Fin 7) Ch
    (2 ^ dimK 1 * dimℓ 1 + 2 ^ dimK 1 * dimA 1) (2 ^ dimK 1 * (p 1 3 + 1)) 1

/-- The challenge handler of the code switch: the out-of-domain sample `ρood`, then the queried
position `x` with the batching randomness `ρ`. -/
def switchChallenge (ρood : F) (x : Fin 7) (ρ : F) (c : ChallengeNode oracleRoles switchSpec) :
    StateM ℕ (challengeSpec oracleRoles switchSpec c) :=
  match c with
  | ⟨.inl ⟨⟩, h⟩ => nomatch h
  | ⟨.inr ⟨_, .inl ⟨⟩⟩, _⟩ => pure ρood
  | ⟨.inr ⟨_, .inr ⟨_, .inl ⟨⟩⟩⟩, h⟩ => nomatch h
  | ⟨.inr ⟨_, .inr ⟨_, .inr ⟨_, .inl ⟨⟩⟩⟩⟩, _⟩ => pure (fun _ ↦ x, ρ)
  | ⟨.inr ⟨_, .inr ⟨_, .inr ⟨_, .inr ⟨_, n⟩⟩⟩⟩, _⟩ => n.elim

/-- The challenge handler of the base case: the combination randomness `γ`, then the spot-check
position `x`. -/
def baseChallenge (γ : F) (x : Fin 7) (c : ChallengeNode oracleRoles baseSpec) :
    StateM ℕ (challengeSpec oracleRoles baseSpec c) :=
  match c with
  | ⟨.inl ⟨⟩, h⟩ => nomatch h
  | ⟨.inr ⟨_, .inl ⟨⟩⟩, h⟩ => nomatch h
  | ⟨.inr ⟨_, .inr ⟨_, .inl ⟨⟩⟩⟩, _⟩ => pure (ch γ)
  | ⟨.inr ⟨_, .inr ⟨_, .inr ⟨_, .inl ⟨⟩⟩⟩⟩, h⟩ => nomatch h
  | ⟨.inr ⟨_, .inr ⟨_, .inr ⟨_, .inr ⟨_, .inl ⟨⟩⟩⟩⟩⟩, _⟩ => pure fun _ ↦ x
  | ⟨.inr ⟨_, .inr ⟨_, .inr ⟨_, .inr ⟨_, .inr ⟨_, n⟩⟩⟩⟩⟩, _⟩ => n.elim

/-- The challenges of a run of ZOOK with one stage: `ε` and `γ` of the sumcheck, `ρood`, the
position `x` and `ρ` of the code switch, `γb` and the position `xb` of the base case. -/
structure Challenges where
  /-- The combination randomness of the sumcheck. -/
  ε : F
  /-- The challenge of the sumcheck round. -/
  γ : F
  /-- The out-of-domain sample. -/
  ρood : F
  /-- The position that the code switch queries. -/
  x : Fin 7
  /-- The batching randomness. -/
  ρ : F
  /-- The combination randomness of the base case. -/
  γb : F
  /-- The position of the spot check. -/
  xb : Fin 7

/-- The challenge handler of ZOOK with one stage. -/
def zookChallenges (c : Challenges) :
    QueryImpl (challengeSpec oracleRoles
      (zookProtocolSpec F F Ch (fun _ ↦ Fin 7) (fun _ ↦ F) (fun _ ↦ F) dimK dimℓ dimA
        (fun _ ↦ 1) 1 3 1 (fun _ ↦ 1) (fun _ ↦ 1) 1)) (StateM ℕ) where
  toFun := combineDraw oracleRoles
    (stageProtocolSpec F (Fin 1 → F) (Fin 7) (Fin 7) Ch F F (dimK 0) (dimK 1) 3 1 1)
    (fun _ ↦ baseSpec)
    (combineDraw oracleRoles (maskProtocolSpec F Ch) _ (maskChallenge (ch c.ε)) fun _ ↦
      combineDraw oracleRoles (roundProtocolSpec F Ch 3) (fun _ ↦ switchSpec)
        (roundChallenge (ch c.γ)) fun _ ↦ switchChallenge c.ρood c.x c.ρ)
    fun _ ↦ baseChallenge c.γb c.xb

/-- The private coins: the draw number `s` from `Fin (n + 1)` answers `s % (n + 1)`, and the
state counts the draws. -/
def countingCoins : QueryImpl unifSpec (StateM ℕ) where
  toFun n := modifyGet fun s ↦ (⟨s % (n + 1), Nat.mod_lt s (Nat.succ_pos n)⟩, s + 1)

/-- Run the honest prover of ZOOK against its verifier on the claim `μ` and the word `y`. The
result is whether the verifier accepts, and the number of private coins that the prover drew. -/
def zookRun (μ : F) (y : InterleavedWord (Fin 7) (Fin 1 → F) (dimK 0 + 0)) (c : Challenges) :
    Bool × ℕ :=
  let out := (simulateQ (countingCoins + zookChallenges c)
    ((Choreo.oracleReduction zookScript).runOutcome (μ, ()) y (msg₀, rand₀))).run 0
  (out.1.2.2.isSome, out.2)

/-- The challenges of the runs below. -/
def challenges₀ : Challenges := ⟨3, 2, 4, 5, 6, 2, 3⟩

/-- info: (true, 19) -/
#guard_msgs in
#eval zookRun 2 word₀ challenges₀

/-- info: (false, 19) -/
#guard_msgs in
#eval zookRun 3 word₀ challenges₀

/-- info: ((false, 19), true, 19) -/
#guard_msgs in
#eval (zookRun 2 (Function.update word₀ 5 fun _ _ ↦ 1) challenges₀,
  zookRun 2 (Function.update word₀ 4 fun _ _ ↦ 1) challenges₀)

example : Choreo.PerfectlyComplete zookScript
    (exactRelation (Function.uncurry (Enc_C_flat' (k := dimK 0) (rs (dimℓ 0) (dimA 0) 1))) S₀)
    Set.univ :=
  zook_perfectlyComplete 1 (fun _ _ ↦ mul_comm _ _) (by norm_num) m _ dim_eq zeood ze
    (fun _ _ _ _ ↦ Commute.all _ _) S₀

example : (((2, ()), word₀), (msg₀, rand₀)) ∈
    exactRelation (Function.uncurry (Enc_C_flat' (k := dimK 0) (rs (dimℓ 0) (dimA 0) 1))) S₀ :=
  ⟨rfl, by decide⟩

/-! ### The hypotheses of the soundness theorems hold together

`zook_rbrSoundness` and `zook_rbrKnowledgeSoundness` apply to the fixture at the distance `1 / 8`.
The encodings are injective. Two distinct words of seven positions differ at one position at
least, so both codes have relative minimum distance `1 / 7` or more. The zero-evaders are the row
`(1, ρ, …, ρ⁵)` of the first code switch, with error `5 / 7`, and the column `(1, ρ, ρ²)`, with
error `2 / 7`. -/

/-- The seven evaluation points are distinct in `ZMod q` when `7 ≤ q`. -/
theorem point_injective {q : ℕ} (h_q : 7 ≤ q) :
    Function.Injective fun z : Fin 7 ↦ ((z.val : ℕ) : ZMod q) := by
  intro z z' h
  have h' : ((z.val : ℕ) : ZMod q) = ((z'.val : ℕ) : ZMod q) := h
  have h_val := congrArg ZMod.val h'
  rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at h_val
  exact Fin.ext h_val

/-- The Reed–Solomon encoding over a prime field with seven elements or more is injective when
the polynomial has at most seven coefficients: a nonzero polynomial of degree below seven has
fewer than seven roots. -/
theorem rsOver_injective {q : ℕ} [Fact (Nat.Prime q)] (h_q : 7 ≤ q) (n a r : ℕ)
    (h : n + a + (p 1 3 + r) ≤ 7) : Function.Injective (rsOver q n a r) := by
  intro x y h_xy
  let P : Polynomial (ZMod q) :=
    ∑ j, Polynomial.C (coefficients x j - coefficients y j) * Polynomial.X ^ j.val
  have h_eval (z : Fin 7) : P.eval (z.val : ZMod q) = 0 := by
    have := congrFun (congrFun h_xy z) 0
    simp only [rsOver, LinearMap.coe_mk, AddHom.coe_mk] at this
    simp only [P, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X, sub_mul, Finset.sum_sub_distrib, this, sub_self]
  have h_deg : P.natDegree < Fintype.card (Fin 7) := by
    have h_le : P.natDegree ≤ n + a + (p 1 3 + r) - 1 :=
      Polynomial.natDegree_sum_le_of_forall_le _ _ fun j _ ↦
        (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (Nat.le_sub_one_of_lt j.isLt)
    have : 0 < n + a + (p 1 3 + r) := by simp [p]
    simp only [Fintype.card_fin]
    omega
  have h_P : P = 0 := Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero P
    (f := fun z : Fin 7 ↦ (z.val : ZMod q)) (point_injective h_q) h_eval h_deg
  have h_c (j) : coefficients x j = coefficients y j := by
    have := congrArg (fun q ↦ q.coeff j.val) h_P
    simp only [P, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow, Fin.val_inj,
      Polynomial.coeff_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true] at this
    exact sub_eq_zero.mp this
  obtain ⟨ma, au, mk, sd⟩ := x
  obtain ⟨ma', au', mk', sd'⟩ := y
  have h1 : ma = ma' := funext fun i ↦ by
    simpa [coefficients] using h_c (Fin.castAdd _ (Fin.castAdd _ i))
  have h2 : au = au' := funext fun i ↦ by
    simpa [coefficients] using h_c (Fin.castAdd _ (Fin.natAdd _ i))
  have h3 : mk = mk' := funext fun i ↦ by
    simpa [coefficients] using h_c (Fin.natAdd _ (Fin.castAdd _ i))
  have h4 : sd = sd' := funext fun i ↦ by
    simpa [coefficients] using h_c (Fin.natAdd _ (Fin.natAdd _ i))
  rw [h1, h2, h3, h4]

/-- The Reed–Solomon encoding of the fixture is injective when the polynomial has at most seven
coefficients. -/
theorem rs_injective (n a r : ℕ) (h : n + a + (p 1 3 + r) ≤ 7) :
    Function.Injective (rs n a r) :=
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  rsOver_injective le_rfl n a r h

/-- The two codes of the one-stage fixture have injective encodings. -/
theorem rs_injective_fixture : ∀ i ≤ 1, Function.Injective (rs (dimℓ i) (dimA i) 1)
  | 0, _ => rs_injective _ _ _ (by decide)
  | 1, _ => rs_injective _ _ _ (by decide)

/-- The distance of the examples: below `1 / 7`. -/
noncomputable def δ₀ : ℕ → ℝ := fun _ ↦ 1 / 8

/-- The error of the out-of-domain zero-evader of code switch `i`. -/
noncomputable def εood (i : ℕ) : ENNReal :=
  ((dimℓ i + dimA i + p 1 3 + 1 + 1 - 1 : ℕ) : ENNReal) / Fintype.card F

/-- The error of the batching zero-evader. -/
noncomputable def εzero (_ : ℕ) : ENNReal := ((1 + 1 + 1 * 1 - 1 : ℕ) : ENNReal) / Fintype.card F

/-- The code of the stage has relative minimum distance above `1 / 8`. -/
theorem distance_fixture :
    ∀ i < 1, δ₀ i < (Code.minRelHammingDistCode (Set.range (rs (dimℓ i) (dimA i) 1)) : ℝ)
  | 0, _ => lt_minRelHammingDistCode_range _ (rs_injective _ _ _ (by decide))
      (x := ⟨0, 0, 0, 0⟩) (y := ⟨1, 0, 0, 0⟩)
      (fun h ↦ (by decide : (0 : F) ≠ 1)
        (congrFun (congrArg MessageWithRandomness.main h) ⟨0, by decide⟩))
      (by norm_num [δ₀])

/-- The flat code of the base case has relative minimum distance above `1 / 8`. -/
theorem distance_base_fixture : δ₀ 1 < (Code.minRelHammingDistCode
    (Set.range (Enc_C_flatₗ (k := dimK 1) (rs (dimℓ 1) (dimA 1) 1))) : ℝ) :=
  lt_minRelHammingDistCode_range _
    (fun x x' h_eq ↦ Prod.ext (Enc_C_flat_injective _ (rs_injective _ _ _ (by decide)) h_eq).1
      (Enc_C_flat_injective _ (rs_injective _ _ _ (by decide)) h_eq).2)
    (x := (0, 0)) (y := (1, 0))
    (fun h ↦ (by decide : (0 : F) ≠ 1) (congrFun (congrArg Prod.fst h) ⟨0, by decide⟩))
    (by norm_num [δ₀])

/-- The out-of-domain zero-evader has the error `εood`. -/
theorem zeood_isZeroEvader (i : ℕ) : IsZeroEvaderR F (zeood (q := 7) i) (εood i) := by
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  exact isZeroEvaderR_pow _

/-- The batching zero-evader has the error `εzero`. -/
theorem ze_isZeroEvader (i : ℕ) : IsZeroEvaderM F (ze (q := 7) i) (εzero i) := by
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  exact isZeroEvaderM_pow _

example : (Choreo.oracleVerifier zookScript).rbrSoundness
    (inputLanguage (rs (dimℓ 0) (dimA 0) 1) (leftForm S₀) (rightForm S₀) (1 / 8)) Set.univ
    (zookError 1 (fun i ↦ rs (dimℓ i) (dimA i) 1) δ₀ εood εzero) :=
  zook_rbrSoundness (Ch := Ch) 1 (fun _ _ ↦ mul_comm _ _) (by norm_num) m _ rs_injective_fixture
    δ₀ distance_fixture distance_base_fixture dim_eq zeood ze εood εzero
    (fun _ _ _ _ _ ↦ Commute.all _ _) (fun _ _ ↦ zeood_isZeroEvader _)
    (fun _ _ ↦ ze_isZeroEvader _) S₀

example : (Choreo.oracleVerifier zookScript).rbrKnowledgeSoundness
    {p | inputRelation (rs (dimℓ 0) (dimA 0) 1) (leftForm S₀) (rightForm S₀) (1 / 8) p.1 p.2}
    (Set.univ : Set (_ × Unit))
    (zookError 1 (fun i ↦ rs (dimℓ i) (dimA i) 1) δ₀ εood εzero) :=
  zook_rbrKnowledgeSoundness (Ch := Ch) 1 (fun _ _ ↦ mul_comm _ _) (by norm_num) m _
    rs_injective_fixture δ₀ distance_fixture distance_base_fixture dim_eq zeood ze εood εzero
    (fun _ _ _ _ _ ↦ Commute.all _ _) (fun _ _ ↦ zeood_isZeroEvader _)
    (fun _ _ ↦ ze_isZeroEvader _) S₀

/-! ### An instance with every error below one

The same dimensions and Reed–Solomon codes over `ZMod 17`, at the distance `1 / 8`, with one query
per spot check. The distance is below `1 / 7`, so `zookError_le` applies: a word is close to a
codeword only when it is one. The seven-element field is too small for this, because the error
`7 / 8 + 2 / 7` at the queries of the code switch is above one. -/

/-- The field of the instance with errors below one. -/
abbrev G := ZMod 17

/-- The error of the out-of-domain zero-evader of code switch `i` over `G`. -/
noncomputable def εoodG (i : ℕ) : ENNReal :=
  ((dimℓ i + dimA i + p 1 3 + 1 + 1 - 1 : ℕ) : ENNReal) / Fintype.card G

/-- The error of the batching zero-evader over `G`. -/
noncomputable def εzeroG (_ : ℕ) : ENNReal := ((1 + 1 + 1 * 1 - 1 : ℕ) : ENNReal) / Fintype.card G

/-- Every round-by-round error of the instance over `G` is below one: the bounds are `3 / 17` at
the sumcheck and the base case, `5 / 34` at the out-of-domain sample, and `7 / 8 + 2 / 17` at the
queries of the code switch. -/
theorem zookError_lt_one
    (c : ChallengeNode oracleRoles (zookProtocolSpec G G (Set.univ : Set G) (fun _ ↦ Fin 7)
      (fun _ ↦ G) (fun _ ↦ G) dimK dimℓ dimA (fun _ ↦ 1) 1 3 1 (fun _ ↦ 1) (fun _ ↦ 1) 1)) :
    zookError 1 (fun i ↦ rsOver 17 (dimℓ i) (dimA i) 1) δ₀ εoodG εzeroG c < 1 := by
  have : Fact (Nat.Prime 17) := ⟨by decide⟩
  refine lt_of_le_of_lt (zookError_le (q := ENNReal.ofReal (7 / 8)) (eo := 5 / 17) (ez := 2 / 17)
    1 _ δ₀ _ _ (by norm_num) (fun i _ ↦ by norm_num [δ₀]) (fun i _ ↦ by norm_num [δ₀])
    (fun i h ↦ ?_) (fun i _ ↦ ?_) c) ?_
  · obtain rfl : i = 0 := by omega
    simp [εoodG, dimℓ, dimA, p]
  · simp [εzeroG]
  · have h : (2 : ENNReal) / 17 = ENNReal.ofReal (2 / 17) := by
      rw [ENNReal.ofReal_div_of_pos (by norm_num)]; simp
    refine max_lt ?_ (max_lt ?_ ?_)
    · exact ENNReal.div_lt_of_lt_mul (by simp; norm_num)
    · exact ENNReal.div_lt_of_lt_mul (ENNReal.div_lt_of_lt_mul (by norm_num))
    · rw [h, ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
      exact ENNReal.ofReal_lt_one.mpr (by norm_num)


/-- The two Reed–Solomon codes over `G` have injective encodings. -/
theorem rsG_injective : ∀ i ≤ 1, Function.Injective (rsOver 17 (dimℓ i) (dimA i) 1) :=
  have : Fact (Nat.Prime 17) := ⟨by decide⟩
  fun
  | 0, _ => rsOver_injective (by norm_num) _ _ _ (by decide)
  | 1, _ => rsOver_injective (by norm_num) _ _ _ (by decide)

/-- The code of the stage over `G` has relative minimum distance above `1 / 8`. -/
theorem distanceG : ∀ i < 1,
    δ₀ i < (Code.minRelHammingDistCode (Set.range (rsOver 17 (dimℓ i) (dimA i) 1)) : ℝ)
  | 0, _ => lt_minRelHammingDistCode_range _ (rsG_injective 0 (by norm_num))
      (x := ⟨0, 0, 0, 0⟩) (y := ⟨1, 0, 0, 0⟩)
      (fun h ↦ (by decide : (0 : G) ≠ 1)
        (congrFun (congrArg MessageWithRandomness.main h) ⟨0, by decide⟩))
      (by norm_num [δ₀])

/-- The flat code of the base case over `G` has relative minimum distance above `1 / 8`. -/
theorem distance_baseG : δ₀ 1 < (Code.minRelHammingDistCode
    (Set.range (Enc_C_flatₗ (k := dimK 1) (rsOver 17 (dimℓ 1) (dimA 1) 1))) : ℝ) :=
  lt_minRelHammingDistCode_range _
    (fun x x' h_eq ↦ Prod.ext (Enc_C_flat_injective _ (rsG_injective 1 le_rfl) h_eq).1
      (Enc_C_flat_injective _ (rsG_injective 1 le_rfl) h_eq).2)
    (x := (0, 0)) (y := (1, 0))
    (fun h ↦ (by decide : (0 : G) ≠ 1) (congrFun (congrArg Prod.fst h) ⟨0, by decide⟩))
    (by norm_num [δ₀])

/-- The out-of-domain zero-evader over `G` has the error `εoodG`. -/
theorem zeoodG_isZeroEvader (i : ℕ) : IsZeroEvaderR G (zeood (q := 17) i) (εoodG i) := by
  have : Fact (Nat.Prime 17) := ⟨by decide⟩
  exact isZeroEvaderR_pow _

/-- The batching zero-evader over `G` has the error `εzeroG`. -/
theorem zeG_isZeroEvader (i : ℕ) : IsZeroEvaderM G (ze (q := 17) i) (εzeroG i) := by
  have : Fact (Nat.Prime 17) := ⟨by decide⟩
  exact isZeroEvaderM_pow _

/-- Round-by-round soundness of ZOOK on the instance over `G`, for every mask vector `m` and every
input form `S₀`. Its error function is the one that `zookError_lt_one` bounds. -/
example (m : Fin 1 → G) (S₀ : ⟨G{2 ^ dimK 0 * dimℓ 0 + 2 ^ dimK 0 * dimA 0}|(Unit)) :
    (Choreo.oracleVerifier (zook (R := G) (M := G) (St₀ := Unit) (Ch := (Set.univ : Set G))
      (dₘ := 1) (dₛ := 3) (w := 1) (ι := fun _ ↦ Fin 7) (Dood := fun _ ↦ G) (Dze := fun _ ↦ G)
      (K := dimK) (ℓ := dimℓ) (a := dimA) (r := fun _ ↦ 1) (rood := fun _ ↦ 1)
      (tood := fun _ ↦ 1) (t := fun _ ↦ 1) 1 m (fun i ↦ rsOver 17 (dimℓ i) (dimA i) 1) dim_eq
      zeood ze S₀)).rbrSoundness
    (inputLanguage (rsOver 17 (dimℓ 0) (dimA 0) 1) (leftForm S₀) (rightForm S₀) (1 / 8)) Set.univ
    (zookError 1 (fun i ↦ rsOver 17 (dimℓ i) (dimA i) 1) δ₀ εoodG εzeroG) :=
  zook_rbrSoundness 1 (fun _ _ ↦ mul_comm _ _) (by norm_num) m _ rsG_injective δ₀ distanceG
    distance_baseG dim_eq zeood ze εoodG εzeroG (fun _ _ _ _ _ ↦ Commute.all _ _)
    (fun _ _ ↦ zeoodG_isZeroEvader _) (fun _ _ ↦ zeG_isZeroEvader _) S₀

/-! ### Axioms -/

run_cmd do
  for decl in [``Zook.zook_rbrSoundness, ``Zook.zook_perfectlyComplete,
      ``Zook.zook_rbrKnowledgeSoundness, ``Zook.zookError_le,
      ``Zook.UniPoly.eval_eq_cpolynomial_eval,
      ``Zook.UniPoly.eval_eq_polynomial_eval] do
    for ax in ← Lean.collectAxioms decl do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax} in {decl}"

end Zook.ProtocolTest
