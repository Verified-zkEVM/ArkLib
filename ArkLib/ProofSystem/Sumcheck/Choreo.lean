/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import ArkLib.Interactive.Choreo.Projection
public import ArkLib.Interactive.Security.RoundByRound.Tree
public import ArkLib.Interactive.Security.Composition.RoundByRoundSoundness
public import ArkLib.Interactive.Security.Composition.ChainCompleteness
public import ArkLib.Interactive.Security.Implications.RoundByRound
public import ArkLib.Data.Probability.Instances
public import ArkLib.Data.MvPolynomial.EvalExcept
public import ArkLib.Data.MvPolynomial.RestrictDegree
public import Mathlib.Algebra.Polynomial.OfFn

/-!
# Relative Sumcheck via `Choreo` and `StageChain.Composed.consFree`

This module expresses Sumcheck as a single relative one-round choreography (`sumcheckRoundChoreo`)
reducing a claim over `k + 1` variables to a claim over `k` variables via a virtual oracle
`MvPolyFamily.fixFirstVar` that binds the first coordinate to the verifier's challenge `r`, and
iterates it `n` times via `StageChain.Composed.consFree` (`iterateFree`, matching
`StageChain.Composed.iterate` on `.chain`).

## Main definitions

* `UniPolyCarrier`, `PolyVec`, `polyVecCarrier`, `mathlibUniPolyCarrier`: univariate
  round-polynomial carriers (`PolyVec R deg` for computable execution, `R⦃≤ deg⦄[X]` for
  Mathlib proofs).
* `PolyVec.toPoly`, `PolyVec.ofPoly`, `polyVecToPolyMap`, `polyToPolyVecMap`: oracle-interface
  refinement between `PolyVec R deg` and `R⦃≤ deg⦄[X]`.
* `MvPolyFamily`, `EvalFn`, `evalFnFamily`, `mvPolyFamily`, `MvPolyFamily.fixFirstVar`:
  carrier-generic multivariate polynomial oracle families with first-coordinate specialization.
* `sumcheckRoundChoreo`, `sumcheckRoundBoolChoreo`: relative one-round Sumcheck choreography.
* `sumcheckIteratedChain`, `sumcheckIteratedChain_free`: `n`-round statement-free iterated Sumcheck
  chain built with `StageChain.Composed.consFree` (matching `StageChain.Composed.iterate`).

## Main statements

* `PolyVec.toPoly_eval`, `PolyVec.toPoly_ofPoly`, `PolyVec.ofPoly_toPoly`: refinement between
  computable `PolyVec R deg` and `R⦃≤ deg⦄[X]`.
* `sumcheckRound_completeness`: perfect completeness (`ε = 0`) of one relative round.
* `sumcheckRound_rbrSoundness`: round-by-round soundness (`deg / |R|`) of one relative round via
  `RBRSoundnessTree.oracleVerifier_rbrSoundness`.
* `sumcheckIteratedChain_chain_eq`: identification of `sumcheckIteratedChain.chain` with
  `StageChain.Composed.iterate`.
* `sumcheckIteratedChain_completeness`: `n`-round completeness (`ε = 0`) via
  `StageChain.Provers.iterate` and `StageChain.Provers.completeness`.
* `sumcheckIteratedChain_rbrSoundness`, `sumcheckIteratedChain_error_le`,
  `sumcheckIteratedChain_rbrSoundness_uniform`: `n`-round RBR soundness via
  `StageChain.RbrSoundnessStages.iterate` and its uniform `deg / |R|` bound.
* `sumcheckIteratedChain_soundness`: full `n`-round classical soundness (`n * deg / |R|`) via
  `OracleVerifier.soundness_of_rbrSoundness_uniform`.

## Computability

`PolyVec`, `polyVecToPolyMap`, `polyToPolyVecMap`, `EvalFn`, `mvPolyToEvalFnMap`,
`sumcheckRoundChoreo`, `sumcheckIteratedChain`, and `sumcheckIteratedProversFor` are executable.
The security theorems (`sumcheckRound_completeness`, `sumcheckRound_rbrSoundness`,
`sumcheckIteratedChain_completeness`, `sumcheckIteratedChain_rbrSoundness`,
`sumcheckIteratedChain_soundness`) are stated for the Mathlib carriers. `mvPolyFamily`
(`MvPolynomial.fixPrefix`) and `relRoundPoly` (`MvPolynomial.evalExcept`,
`AddMonoidAlgebra.instAddCommMonoid`) are `noncomputable`, while the refinement maps prove
single-query evaluation agreement rather than protocol-level security transfer to the computable
`EvalFn` / `PolyVec` instantiation.

## References

* [Lund, C., Fortnow, L., Karloff, H., and Nisan, N., *Algebraic methods for interactive proof
  systems*][LFKN92]
* [Thaler, J., *Proofs, Arguments, and Zero-Knowledge*][Thaler2023]
-/

@[expose] public section

namespace Sumcheck.Choreo

open scoped ENNReal NNReal
open Polynomial MvPolynomial PFunctor FreeM Interactive Interaction Interaction.TwoParty.Lens
  OracleComp OracleSpec MeasureTheory
open Interactive.Choreo (OracleSlot OracleScope OracleHandle VerifierComp VerifierCheck)

/-! ### Univariate carriers and `PolyVec` / `R⦃≤ deg⦄[X]` refinement -/

/-- Abstract univariate evaluation carrier over `R`. -/
structure UniPolyCarrier (R : Type) : Type 1 where
  /-- Representation type for univariate round polynomials. -/
  U : Type
  /-- Evaluation of a representation at a point. -/
  evalAt : U → R → R

/-- Turn a `UniPolyCarrier R` into an `OracleInterface` answering evaluation queries. -/
@[reducible]
def UniPolyCarrier.toInterface {R : Type} (C : UniPolyCarrier R) : OracleInterface C.U where
  Query := R
  spec := R →ₒ R
  answer u r := C.evalAt u r

/-- Computable univariate polynomial carrier represented as a coefficient vector. -/
structure PolyVec (R : Type) (deg : ℕ) where
  /-- Coefficients `c₀, ..., c_deg`. -/
  coeffs : Fin (deg + 1) → R

/-- Evaluate a `PolyVec` at a point `x : R`. -/
def PolyVec.eval {R : Type} [CommSemiring R] {deg : ℕ} (p : PolyVec R deg) (x : R) : R :=
  ∑ i : Fin (deg + 1), p.coeffs i * x ^ (i : ℕ)

/-- Computable `UniPolyCarrier` backed by `PolyVec R deg`. -/
@[reducible]
def polyVecCarrier (R : Type) [CommSemiring R] (deg : ℕ) : UniPolyCarrier R where
  U := PolyVec R deg
  evalAt := PolyVec.eval

/-- Mathematical `UniPolyCarrier` backed by Mathlib's `R⦃≤ deg⦄[X]`. -/
@[reducible]
def mathlibUniPolyCarrier (R : Type) [CommSemiring R] (deg : ℕ) : UniPolyCarrier R where
  U := R⦃≤ deg⦄[X]
  evalAt p r := p.1.eval r

/-- Interpret a coefficient vector `PolyVec R deg` as Mathlib's `R⦃≤ deg⦄[X]` using
`Polynomial.ofFn`, which is executable when `[DecidableEq R]` is available. -/
def PolyVec.toPoly {R : Type} [CommSemiring R] [DecidableEq R] {deg : ℕ}
    (p : PolyVec R deg) : R⦃≤ deg⦄[X] :=
  ⟨Polynomial.ofFn (deg + 1) p.coeffs, by
    rw [Polynomial.mem_degreeLE, Polynomial.degree_le_iff_coeff_zero]
    intro m hm
    exact Polynomial.ofFn_coeff_eq_zero_of_ge p.coeffs
      (Nat.succ_le_of_lt (Nat.cast_lt.mp hm))⟩

/-- Evaluation of `PolyVec.toPoly` agrees pointwise with `PolyVec.eval`. -/
@[simp]
theorem PolyVec.toPoly_eval {R : Type} [CommSemiring R] [DecidableEq R] {deg : ℕ}
    (p : PolyVec R deg) (x : R) :
    p.toPoly.1.eval x = p.eval x := by
  dsimp only [PolyVec.toPoly, PolyVec.eval]
  rw [Polynomial.ofFn_eq_sum_monomial, Polynomial.eval_finsetSum]
  simp only [Polynomial.eval_monomial]

/-- Extract coefficient vector `PolyVec R deg` from Mathlib's `R⦃≤ deg⦄[X]`. -/
def PolyVec.ofPoly {R : Type} [CommSemiring R] {deg : ℕ}
    (p : R⦃≤ deg⦄[X]) : PolyVec R deg where
  coeffs i := p.1.coeff i

/-- `PolyVec.toPoly` is a left inverse of `PolyVec.ofPoly`. -/
theorem PolyVec.toPoly_ofPoly {R : Type} [CommSemiring R] [DecidableEq R] {deg : ℕ}
    (p : R⦃≤ deg⦄[X]) :
    (PolyVec.ofPoly p).toPoly = p := by
  apply Subtype.ext
  exact Polynomial.ofFn_comp_toFn_eq_id_of_natDegree_lt
    (Nat.lt_succ_of_le (Polynomial.natDegree_le_of_degree_le (Polynomial.mem_degreeLE.mp p.2)))

/-- `PolyVec.ofPoly` is a left inverse of `PolyVec.toPoly`. -/
theorem PolyVec.ofPoly_toPoly {R : Type} [CommSemiring R] [DecidableEq R] {deg : ℕ}
    (p : PolyVec R deg) :
    PolyVec.ofPoly p.toPoly = p := by
  cases p with
  | mk coeffs =>
      exact congrArg PolyVec.mk (Polynomial.toFn_comp_ofFn_eq_id (deg + 1) coeffs)

/-- Oracle-map refinement from computable `PolyVec R deg` to `R⦃≤ deg⦄[X]`: every evaluation
query to `R⦃≤ deg⦄[X]` is answered directly by forwarding to `PolyVec.eval`. -/
def polyVecToPolyMap (R : Type) [CommSemiring R] [DecidableEq R] (deg : ℕ) :
    OracleMap (OracleBundle.of (PolyVec R deg) (polyVecCarrier R deg).toInterface)
      (OracleBundle.of (R⦃≤ deg⦄[X]) inferInstance) where
  f := PolyVec.toPoly
  impl.toFun x := liftM ((OracleBundle.of (PolyVec R deg)
    (polyVecCarrier R deg).toInterface).spec.query x)
  law p x := (PolyVec.toPoly_eval p x).symm

/-- Inverse oracle-map refinement from `R⦃≤ deg⦄[X]` to computable `PolyVec R deg`. -/
def polyToPolyVecMap (R : Type) [CommSemiring R] (deg : ℕ) :
    OracleMap (OracleBundle.of (R⦃≤ deg⦄[X]) inferInstance)
      (OracleBundle.of (PolyVec R deg) (polyVecCarrier R deg).toInterface) where
  f := PolyVec.ofPoly
  impl.toFun x := liftM ((OracleBundle.of (R⦃≤ deg⦄[X]) inferInstance).spec.query x)
  law p x := by
    classical
    change p.1.eval x = (PolyVec.ofPoly p).eval x
    rw [← PolyVec.toPoly_eval, PolyVec.toPoly_ofPoly]

/-! ### Multivariate polynomial families and `fixFirstVar` -/

/-- A carrier family `k ↦ Carrier k` of `k`-variable functions over `R` equipped with a
first-coordinate restriction operation `fixFirst`. -/
structure MvPolyFamily (R : Type) : Type 1 where
  /-- Representation of a `k`-variable polynomial or evaluation table. -/
  Carrier : ℕ → Type
  /-- Evaluate at a point in `Fin k → R`. -/
  eval : {k : ℕ} → Carrier k → (Fin k → R) → R
  /-- Specialize variable `0` to `r : R`, leaving `k` remaining variables. -/
  fixFirst : {k : ℕ} → Carrier (k + 1) → R → Carrier k
  /-- Evaluation of `fixFirst f r` at `x` equals evaluation of `f` at `Fin.cons r x`. -/
  eval_fixFirst : ∀ {k : ℕ} (f : Carrier (k + 1)) (r : R) (x : Fin k → R),
    eval (fixFirst f r) x = eval f (Fin.cons r x)

namespace MvPolyFamily

/-- Oracle slot for `k` remaining variables in `M`. -/
@[reducible]
def slot {R : Type} (M : MvPolyFamily R) (k : ℕ) : OracleSlot where
  X := M.Carrier k
  I :=
    { Query := Fin k → R
      spec := (Fin k → R) →ₒ R
      answer := M.eval }

/-- Virtual oracle binding variable `0` of `M.slot (k + 1)` to the scalar `r : R`, exposing an
oracle of `M.slot k`. -/
def fixFirstVar {R : Type} (M : MvPolyFamily R) (k : ℕ) (r : R) :
    OracleMap (M.slot (k + 1)).bundle (M.slot k).bundle where
  f p := M.fixFirst p r
  impl.toFun x := liftM ((M.slot (k + 1)).bundle.spec.query (Fin.cons r x))
  law p x := (M.eval_fixFirst p r x).symm

/-- Transport a bundle along a variable-count equality `a = b`. -/
def castMap {R : Type} (M : MvPolyFamily R) {a b : ℕ} (h : a = b) :
    OracleMap (M.slot a).bundle (M.slot b).bundle := by
  subst h
  exact OracleMap.id _

/-- Canonical adapter from the countdown endpoint `M.slot (n - Fin.last n)` back to `M.slot 0`. -/
def zeroEndpointMap {R : Type} (M : MvPolyFamily R) (n : ℕ) :
    OracleMap (M.slot (n - Fin.last n)).bundle (M.slot 0).bundle :=
  M.castMap (by simp)

/-- Evaluate a terminal `M.Carrier (n - Fin.last n)` value at `Fin.elim0`, hiding the countdown
index `n - Fin.last n = 0` from callers at symbolic `n`. -/
def evalAtZero {R : Type} (M : MvPolyFamily R) {n : ℕ} (p : M.Carrier (n - Fin.last n)) : R :=
  M.eval ((M.zeroEndpointMap n).f p) Fin.elim0

/-- Evaluate `M.zeroEndpointMap` at `Fin.elim0` as `M.evalAtZero`. -/
@[simp]
theorem eval_zeroEndpointMap {R : Type} (M : MvPolyFamily R) {n : ℕ}
    (p : M.Carrier (n - Fin.last n)) :
    M.eval ((M.zeroEndpointMap n).f p) Fin.elim0 = M.evalAtZero p := rfl

end MvPolyFamily

/-- Computable multivariate evaluation table on `Fin k → R`. -/
structure EvalFn (R : Type) (k : ℕ) where
  /-- Evaluation function. -/
  eval : (Fin k → R) → R

/-- Computable `MvPolyFamily` backed by `EvalFn R k` (executable under `#guard` and `#eval`). -/
@[reducible]
def evalFnFamily (R : Type) : MvPolyFamily R where
  Carrier := EvalFn R
  eval f x := f.eval x
  fixFirst f r := ⟨fun x => f.eval (Fin.cons r x)⟩
  eval_fixFirst _ _ _ := rfl

/-- Mathematical `MvPolyFamily` backed by Mathlib's `R⦃≤ deg⦄[X Fin k]`. -/
@[reducible]
noncomputable def mvPolyFamily (R : Type) [CommSemiring R] (deg : ℕ) : MvPolyFamily R where
  Carrier k := R⦃≤ deg⦄[X Fin k]
  eval p x := p.1.eval x
  fixFirst {k} p r := MvPolynomial.fixPrefix (k + 1) ⟨1, by omega⟩ p (fun _ => r)
  eval_fixFirst {k} p r x := by
    simpa [MvPolynomial.fixPrefix] using
      MvPolynomial.eval_fixFirstVariablesOfMQP_cons r p.1 x

/-- Oracle-map refinement from `R⦃≤ deg⦄[X Fin k]` to computable `EvalFn R k`. -/
def mvPolyToEvalFnMap (R : Type) [CommSemiring R] (k deg : ℕ) :
    OracleMap ((mvPolyFamily R deg).slot k).bundle ((evalFnFamily R).slot k).bundle where
  f p := ⟨fun x => p.1.eval x⟩
  impl.toFun x := liftM (((mvPolyFamily R deg).slot k).bundle.spec.query x)
  law _ _ := rfl

/-! ### Relative 1-round Sumcheck choreography (`sumcheckRoundChoreo`) -/

/-- Protocol shape for one relative Sumcheck round over univariate carrier `C`. -/
abbrev sumcheckRoundProto (R : Type) (C : UniPolyCarrier R) : OracleProtocol :=
  OracleProtocol.oracle C.U C.toInterface (OracleProtocol.challenge R OracleProtocol.done)

/-- Unique challenge node of `sumcheckRoundProto R C`. -/
abbrev sumcheckRoundChallengeNode (R : Type) (C : UniPolyCarrier R) :
    ChallengeNode oracleRoles (sumcheckRoundProto R C) :=
  ⟨.inr ⟨⟨⟩, .inl ⟨⟩⟩, rfl⟩

/-- Event-probability uniformity for a one-round challenge sampler at
`sumcheckRoundChallengeNode R C`. -/
abbrev IsUniformRoundDraw {R : Type} [SampleableType R] (C : UniPolyCarrier R)
    (draw : (c : ChallengeNode oracleRoles (sumcheckRoundProto R C)) →
      ProbComp (challengeSpec oracleRoles (sumcheckRoundProto R C) c)) : Prop :=
  ∀ P : R → Prop,
    Pr{let x ← draw (sumcheckRoundChallengeNode R C)}[P x] = Pr{let x ← ($ᵗ R)}[P x]

/-- Sum a `Fin d`-indexed family of `VerifierComp c R` computations left-to-right in linear
time. -/
def verifierSumFin {c : OracleScope} {R : Type} [AddCommMonoid R]
    (d : ℕ) (f : Fin d → VerifierComp c R) : VerifierComp c R :=
  (List.finRange d).foldlM (fun acc i => do
    let val ← f i
    pure (acc + val)) 0

private theorem eval_verifierFoldl {c : OracleScope} {R : Type} [AddCommMonoid R] {α : Type}
    (l : List α) (g : α → VerifierComp c R) (data : c.bundle.Data)
    (hcs : ∀ a ∈ l, ((g a).eval data).1 = []) (init : R) :
    (l.foldlM (fun acc a => do let val ← g a; pure (acc + val)) init).eval data =
      ([], init + (l.map fun a => ((g a).eval data).2).sum) := by
  induction l generalizing init with
  | nil => simp
  | cons a l ih =>
      have ha : ((g a).eval data).1 = [] := hcs a (by simp)
      have hl : ∀ b ∈ l, ((g b).eval data).1 = [] := fun b hb => hcs b (by simp [hb])
      simp only [List.foldlM_cons, VerifierComp.eval_monadBind, ha, List.nil_append,
        List.map_cons, List.sum_cons]
      exact (ih hl (init + ((g a).eval data).2)).trans (by simp [add_assoc])

/-- Pure evaluation of `verifierSumFin` when each summand emits no named checks. -/
theorem eval_verifierSumFin {c : OracleScope} {R : Type} [AddCommMonoid R]
    (d : ℕ) (f : Fin d → VerifierComp c R) (data : c.bundle.Data)
    (hcs : ∀ i, ((f i).eval data).1 = []) :
    (verifierSumFin d f).eval data = ([], ∑ i : Fin d, ((f i).eval data).2) := by
  dsimp only [verifierSumFin]
  rw [eval_verifierFoldl (List.finRange d) f data (fun i _ => hcs i) 0, zero_add,
    ← Fin.sum_univ_def]

/-- Shared verifier-check program for one relative Sumcheck round at challenge `r`. -/
def sumcheckRoundBody {R : Type} [AddCommMonoid R] [DecidableEq R]
    (M : MvPolyFamily R) (C : UniPolyCarrier R) {d : ℕ} (D : Fin d → R) (k : ℕ)
    (stmt r : R) :
    VerifierComp (.extend (.base (M.slot (k + 1)).bundle) (OracleBundle.of C.U C.toInterface)) R :=
  let h_g : OracleHandle
      (.extend (.base (M.slot (k + 1)).bundle) (OracleBundle.of C.U C.toInterface))
      ⟨C.U, C.toInterface⟩ :=
    OracleMap.snd (M.slot (k + 1)).bundle (OracleBundle.of C.U C.toInterface)
  do
    let sum ← verifierSumFin d fun i => VerifierComp.ask h_g (D i)
    VerifierComp.check "sum_eq_claim" (decide (sum = stmt))
    VerifierComp.ask h_g r

/-- Route the round oracle transcript bundle to `(M.slot (k + 1)).bundle` and the sent
univariate polynomial oracle. -/
def sumcheckRoundRoute {R : Type} (M : MvPolyFamily R) (C : UniPolyCarrier R) (k : ℕ)
    (v : ViewTranscript (sumcheckRoundProto R C)) :
    OracleMap ((M.slot (k + 1)).bundle.sum (oracleMessageBundle (sumcheckRoundProto R C) v.path))
      ((M.slot (k + 1)).bundle.sum (OracleBundle.of C.U C.toInterface)) :=
  match v with
  | ⟨⟨⟩, ⟨_, ⟨⟩⟩⟩ =>
      let hMsg := (OracleMap.fst (OracleBundle.of C.U C.toInterface) _).comp (OracleMap.snd _ _)
      (OracleMap.fst (M.slot (k + 1)).bundle _).pair hMsg

/-- Carrier-generic relative one-round Sumcheck choreography:
reduces `stmt` over `M.slot (k + 1)` to `g(r)` over `M.slot k` (using `M.fixFirstVar k r`). -/
def sumcheckRoundChoreo {R : Type} [AddCommMonoid R] [DecidableEq R]
    (M : MvPolyFamily R) (C : UniPolyCarrier R) {d : ℕ} (D : Fin d → R) (k : ℕ)
    (roundFn : M.Carrier (k + 1) → C.U) (stmt : R) :
    Choreo .oracle (.base (M.slot (k + 1)).bundle) (M.slot k).bundle Unit Unit R
      (sumcheckRoundProto R C) :=
  .sendOracleInterface C.U C.toInterface (fun () f => pure (roundFn f, ())) fun _ =>
  .challenge R fun r =>
  .finish ((M.fixFirstVar k r).comp
    (OracleMap.fst (M.slot (k + 1)).bundle (OracleBundle.of C.U C.toInterface)))
    (sumcheckRoundBody M C D k stmt r)

/-- Pure evaluation of `sumcheckRoundBody`. -/
@[simp]
theorem eval_sumcheckRoundBody {R : Type} [AddCommMonoid R] [DecidableEq R]
    (M : MvPolyFamily R) (C : UniPolyCarrier R) {d : ℕ} (D : Fin d → R) (k : ℕ)
    (stmt r : R)
    (data : ((OracleScope.extend (.base (M.slot (k + 1)).bundle)
      (OracleBundle.of C.U C.toInterface))).bundle.Data) :
    (sumcheckRoundBody M C D k stmt r).eval data =
      ([⟨"sum_eq_claim", decide ((∑ i : Fin d, C.evalAt data.2 (D i)) = stmt)⟩],
        C.evalAt data.2 r) := by
  dsimp only [sumcheckRoundBody]
  rw [VerifierComp.eval_monadBind, eval_verifierSumFin d _ _ (fun _ => rfl)]
  rfl

/-- Boolean-hypercube specialization (`D = ![0, 1]`) of `sumcheckRoundChoreo`. -/
abbrev sumcheckRoundBoolChoreo {R : Type} [AddCommMonoid R] [One R] [DecidableEq R]
    (M : MvPolyFamily R) (C : UniPolyCarrier R) (k : ℕ)
    (roundFn : M.Carrier (k + 1) → C.U) (stmt : R) :
    Choreo .oracle (.base (M.slot (k + 1)).bundle) (M.slot k).bundle Unit Unit R
      (sumcheckRoundProto R C) :=
  sumcheckRoundChoreo M C ![0, 1] k roundFn stmt

/-- Closed-form pure evaluation of `sumcheckRoundChoreo`. -/
@[simp]
theorem eval_sumcheckRoundChoreo {R : Type} [AddCommMonoid R] [DecidableEq R]
    (M : MvPolyFamily R) (C : UniPolyCarrier R) {d : ℕ} (D : Fin d → R) (k : ℕ)
    (roundFn : M.Carrier (k + 1) → C.U) (stmt : R)
    (f : M.Carrier (k + 1)) (g : C.U) (r : R) :
    (sumcheckRoundChoreo M C D k roundFn stmt).eval f ⟨g, ⟨r, ⟨⟩⟩⟩ =
      ([⟨"sum_eq_claim", decide ((∑ i : Fin d, C.evalAt g (D i)) = stmt)⟩],
        C.evalAt g r, M.fixFirst f r) := by
  dsimp only [sumcheckRoundChoreo, Choreo.eval]
  rw [eval_sumcheckRoundBody]
  rfl

/-- Executable projected verifier for one relative Sumcheck round; independent of the honest
prover's `roundFn`. -/
def sumcheckRoundVerifier {R : Type} [AddCommMonoid R] [DecidableEq R]
    (M : MvPolyFamily R) (C : UniPolyCarrier R) {d : ℕ} (D : Fin d → R) (k : ℕ) :
    OracleVerifier (sumcheckRoundProto R C) R R (M.slot (k + 1)).bundle (M.slot k).bundle where
  verify stmt v := match v with
    | ⟨⟨⟩, ⟨r, ⟨⟩⟩⟩ => (sumcheckRoundBody M C D k stmt r).run (sumcheckRoundRoute M C k v)
  outputMap _ v := match v with
    | ⟨⟨⟩, ⟨r, ⟨⟩⟩⟩ =>
        ((M.fixFirstVar k r).comp (OracleMap.fst _ _)).comp (sumcheckRoundRoute M C k v)

/-- `Choreo.oracleVerifier (sumcheckRoundChoreo M C D k roundFn)` equals
`sumcheckRoundVerifier M C D k` regardless of `roundFn`. -/
theorem sumcheckRoundVerifier_eq {R : Type} [AddCommMonoid R] [DecidableEq R]
    (M : MvPolyFamily R) (C : UniPolyCarrier R) {d : ℕ} (D : Fin d → R) (k : ℕ)
    (roundFn : M.Carrier (k + 1) → C.U) :
    Choreo.oracleVerifier (sumcheckRoundChoreo M C D k roundFn) =
      sumcheckRoundVerifier M C D k := by
  dsimp only [Choreo.oracleVerifier, sumcheckRoundVerifier]
  congr 1

/-- Projected `OracleVerifier.Accepts` certificate for `sumcheckRoundVerifier`. -/
def sumcheckRoundAccepts {R : Type} [AddCommMonoid R] [DecidableEq R]
    (M : MvPolyFamily R) (C : UniPolyCarrier R) {d : ℕ} (D : Fin d → R) (k : ℕ) :
    (sumcheckRoundVerifier M C D k).Accepts where
  out stmt v data := match v with
    | ⟨⟨⟩, ⟨r, ⟨⟩⟩⟩ =>
        let ctxData : (OracleScope.extend (.base (M.slot (k + 1)).bundle)
            (OracleBundle.of C.U C.toInterface)).bundle.Data :=
          (sumcheckRoundRoute M C k ⟨⟨⟩, ⟨r, ⟨⟩⟩⟩).f data
        ((sumcheckRoundBody M C D k stmt r).eval ctxData).2
  outQ stmt v := match v with
    | ⟨⟨⟩, ⟨r, ⟨⟩⟩⟩ =>
        (sumcheckRoundBody M C D k stmt r).value (sumcheckRoundRoute M C k ⟨⟨⟩, ⟨r, ⟨⟩⟩⟩)
  simulateQ_outQ stmt v data := by
    rcases v with ⟨⟨⟩, ⟨r, ⟨⟩⟩⟩
    exact VerifierComp.simulate_value (sumcheckRoundRoute M C k ⟨⟨⟩, ⟨r, ⟨⟩⟩⟩) data
      (sumcheckRoundBody M C D k stmt r)
  accepted stmt v data t h := by
    rcases v with ⟨⟨⟩, ⟨r, ⟨⟩⟩⟩
    have hs := VerifierComp.simulate_run (sumcheckRoundRoute M C k ⟨⟨⟩, ⟨r, ⟨⟩⟩⟩) data
      (sumcheckRoundBody M C D k stmt r)
    rw [OracleVerifier.verifyWith] at h
    dsimp only [sumcheckRoundVerifier] at h
    rw [hs] at h
    split_ifs at h
    exact (Option.some.inj h).symm

/-- Projected oracle reduction for one relative Sumcheck round. -/
abbrev sumcheckRoundReduction {R : Type} [AddCommMonoid R] [DecidableEq R]
    (M : MvPolyFamily R) (C : UniPolyCarrier R) {d : ℕ} (D : Fin d → R) (k : ℕ)
    (roundFn : M.Carrier (k + 1) → C.U) :
    OracleReduction (sumcheckRoundProto R C) R (M.slot (k + 1)).bundle Unit R
      (M.slot k).bundle Unit :=
  Choreo.oracleReduction (sumcheckRoundChoreo M C D k roundFn)

/-! ### Relative Sumcheck algebra, 1-round completeness, and 1-round RBR soundness -/

/-- Relative Sumcheck language for `k` remaining variables over indexed domain `D`: the sum of
`p` over `D ^ k` equals the claimed scalar `stmt`. -/
def sumcheckLang {R : Type} [CommSemiring R] {d deg : ℕ}
    (D : Fin d → R) (k : ℕ) : Set (R × R⦃≤ deg⦄[X Fin k]) :=
  {q | (∑ x : Fin k → Fin d, q.2.1.eval (D ∘ x)) = q.1}

/-- Honest relative round polynomial obtained by summing `p.evalExcept 0` over all assignments of
the `k` remaining variables. -/
noncomputable def relRoundPoly {R : Type} [CommSemiring R] {d k deg : ℕ}
    (D : Fin d → R) (p : R⦃≤ deg⦄[X Fin (k + 1)]) : R⦃≤ deg⦄[X] :=
  ⟨∑ x : Fin k → Fin d, p.1.evalExcept (0 : Fin (k + 1)) (D ∘ x),
    Submodule.sum_mem _ fun _ _ =>
      MvPolynomial.evalExcept_mem_degreeLE (0 : Fin (k + 1)) _ p.property⟩

/-- Summing `relRoundPoly D p` over `D` equals the full `(k + 1)`-variable sum of `p`. -/
theorem sum_relRoundPoly {R : Type} [CommSemiring R] {d k deg : ℕ}
    (D : Fin d → R) (p : R⦃≤ deg⦄[X Fin (k + 1)]) :
    (∑ a : Fin d, (relRoundPoly D p).1.eval (D a)) =
      ∑ x : Fin (k + 1) → Fin d, p.1.eval (D ∘ x) := by
  simp only [relRoundPoly, Polynomial.eval_finsetSum, MvPolynomial.eval_evalExcept,
    Fin.insertNth_zero]
  rw [← Fintype.sum_prod_type']
  refine Fintype.sum_equiv (Fin.consEquiv (fun _ => Fin d)) _ _ fun ⟨a, x⟩ => ?_
  simp only [Fin.consEquiv_apply, Fin.comp_cons]
  rfl

/-- Evaluating `relRoundPoly D p` at `r` equals the `k`-variable sum of `fixFirst p r`. -/
theorem eval_relRoundPoly {R : Type} [CommSemiring R] {d k deg : ℕ}
    (D : Fin d → R) (p : R⦃≤ deg⦄[X Fin (k + 1)]) (r : R) :
    (relRoundPoly D p).1.eval r =
      ∑ x : Fin k → Fin d,
        (MvPolynomial.fixPrefix (k + 1) ⟨1, by omega⟩ p (fun _ => r)).1.eval (D ∘ x) := by
  simp only [relRoundPoly, Polynomial.eval_finsetSum, MvPolynomial.eval_evalExcept,
    Fin.insertNth_zero, MvPolynomial.fixPrefix, MvPolynomial.eval_fixFirstVariablesOfMQP_cons]
  rfl

/-- Perfect completeness (`ε = 0`) of one relative Sumcheck round under every challenge
implementation `challenges`. -/
theorem sumcheckRound_completeness {R : Type} [CommSemiring R] [DecidableEq R]
    {d deg k : ℕ} (D : Fin d → R)
    (challenges : QueryImpl (challengeSpec oracleRoles
      (sumcheckRoundProto R (mathlibUniPolyCarrier R deg))) ProbComp) :
    (sumcheckRoundReduction (mvPolyFamily R deg) (mathlibUniPolyCarrier R deg) D k
      (relRoundPoly D)).completeness
      (.ofStateless challenges)
      {q | q.1 ∈ sumcheckLang (deg := deg) D (k + 1)}
      {q | q.1 ∈ sumcheckLang (deg := deg) D k} 0 := by
  intro ⟨stmt, p⟩ () hrel
  change (∑ x : Fin (k + 1) → Fin d, p.1.eval (D ∘ x)) = stmt at hrel
  rw [tsub_zero]
  have hproj :
      (sumcheckRoundReduction (mvPolyFamily R deg) (mathlibUniPolyCarrier R deg) D k
          (relRoundPoly D)).runOutcome stmt p () =
        Choreo.jointRun (sumcheckRoundChoreo (mvPolyFamily R deg) (mathlibUniPolyCarrier R deg) D
          k (relRoundPoly D)) stmt p () :=
    Choreo.oracleReduction_runOutcome_eq_jointRun _ stmt p ()
  dsimp only [OracleReduction.completeness, completeness]
  rw [hproj]
  let proto := sumcheckRoundProto R (mathlibUniPolyCarrier R deg)
  let mkOut (r : R) :
      Outcome oracleRoles proto
        (fun _ => OracleVerifier.Output R ((mvPolyFamily R deg).slot k).bundle × Unit)
        (OracleVerifier.Output R ((mvPolyFamily R deg).slot k).bundle) :=
    ⟨⟨relRoundPoly D p, ⟨r, ⟨⟩⟩⟩,
      (((relRoundPoly D p).1.eval r,
        (mvPolyFamily R deg).fixFirst p r), ()),
      some ((relRoundPoly D p).1.eval r, (mvPolyFamily R deg).fixFirst p r)⟩
  have hsum : (∑ i : Fin d, (relRoundPoly D p).1.eval (D i)) = stmt :=
    (sum_relRoundPoly D p).trans hrel
  have hcent :
      Choreo.jointRun (sumcheckRoundChoreo (mvPolyFamily R deg) (mathlibUniPolyCarrier R deg) D k
          (relRoundPoly D)) stmt p () =
        (do
          let r : R ← liftM ((unifSpec + challengeSpec oracleRoles proto).query
            (.inr (sumcheckRoundChallengeNode R (mathlibUniPolyCarrier R deg))))
          pure (mkOut r)) := by
    dsimp only [Choreo.jointRun, Choreo.jointRunAux, sumcheckRoundChoreo,
      Choreo.liftUnif, Choreo.liftChalOracle, Choreo.liftChalChallenge]
    simp only [simulateQ_pure, LawfulMonad.pure_bind]
    erw [simulateQ_bind]
    have hdrawRoot :
        (Choreo.drawRootChal .oracle (C := R) (rest := OracleProtocol.done)) =
          liftM ((unifSpec + challengeSpec oracleRoles
            (OracleProtocol.challenge R OracleProtocol.done)).query (.inr ⟨.inl ⟨⟩, rfl⟩)) :=
      rfl
    erw [hdrawRoot, simulateQ_query]
    simp only [simulateQ_pure, LawfulMonad.pure_bind, bind_assoc, Choreo.liftChalChild,
      ChallengeNode.child]
    congr 1
    funext r
    have hbody := eval_sumcheckRoundBody (mvPolyFamily R deg) (mathlibUniPolyCarrier R deg)
      D k stmt r (p, relRoundPoly D p)
    simp only [hbody]
    dsimp only [OracleMap.comp, UniPolyCarrier.toInterface, OracleInterface.answer,
      Function.comp_apply, MvPolyFamily.fixFirstVar, MvPolyFamily.fixFirst, mvPolyFamily,
      mathlibUniPolyCarrier, MvPolyFamily.slot, OracleSlot.bundle, OracleBundle.of, proto, mkOut,
      OracleMap.fst]
    simp only [List.all_cons, List.all_nil, Bool.and_true, hsum, decide_true, ↓reduceIte]
  rw [hcent]
  let chalNode : ChallengeNode oracleRoles proto :=
    sumcheckRoundChallengeNode R (mathlibUniPolyCarrier R deg)
  let drawR : ProbComp R := challenges chalNode
  have hprob :
      (StatefulOracle.ofStateless challenges).experiment
        (do
          let r : R ← liftM ((unifSpec + challengeSpec oracleRoles proto).query
            (.inr chalNode))
          pure (mkOut r)) =
      mkOut <$> drawR := by
    rw [experiment_ofStateless, ← LawfulMonad.bind_pure_comp, simulateQ_bind]
    simp only [simulateQ_pure]
    congr 1
    erw [simulateQ_query]
    exact LawfulFunctor.id_map _
  rw [hprob]
  let _ : MeasurableSpace (Outcome oracleRoles proto
    (fun _ => OracleVerifier.Output R ((mvPolyFamily R deg).slot k).bundle × Unit)
    (OracleVerifier.Output R ((mvPolyFamily R deg).slot k).bundle)) := ⊤
  rw [← prEvent_eq_evalDist_of_discrete, prEvent_eq_one_of_forall_mem_support]
  intro obs hobs
  rw [_root_.support_map] at hobs
  rcases hobs with ⟨r, -, rfl⟩
  rw [OutputJudgement.ofPair_honest_iff]
  exact ⟨_, rfl, rfl, (eval_relRoundPoly D p r).symm⟩

/-- Round-by-round soundness (`deg / |R|`) of one relative Sumcheck round, proved via
`RBRSoundnessTree.oracleVerifier_rbrSoundness`. -/
theorem sumcheckRound_rbrSoundness {R : Type} [CommSemiring R] [IsDomain R]
    [Fintype R] [DecidableEq R] [SampleableType R]
    {d deg k : ℕ} (D : Fin d → R)
    (draw : QueryImpl (challengeSpec oracleRoles
      (sumcheckRoundProto R (mathlibUniPolyCarrier R deg))) ProbComp)
    (hdraw : IsUniformRoundDraw (mathlibUniPolyCarrier R deg) draw) :
    (sumcheckRoundVerifier (mvPolyFamily R deg) (mathlibUniPolyCarrier R deg) D k).rbrSoundness
      (sumcheckLang (deg := deg) D (k + 1)) (sumcheckLang (deg := deg) D k) draw
      (fun _ => (((deg : ℝ≥0) / Fintype.card R : ℝ≥0) : ℝ≥0∞)) := by
  refine RBRSoundnessTree.oracleVerifier_rbrSoundness _ _ _ _ _ ?_
  rintro ⟨stmt, p⟩ hnotIn
  refine .oracleKeep fun q => ?_
  let good : R → Prop := fun r =>
    decide ((∑ a : Fin d, q.1.eval (D a)) = stmt) = true ∧
      ((q.1.eval r, (mvPolyFamily R deg).fixFirst p r) ∈ sumcheckLang (deg := deg) D k)
  refine .oracleChallenge good ?_ fun r => .done ?_
  · intro _
    change
      Pr{let x ← draw (sumcheckRoundChallengeNode R (mathlibUniPolyCarrier R deg))}[good x] ≤ _
    rw [hdraw good]
    by_cases hsum : (∑ a : Fin d, q.1.eval (D a)) = stmt
    · have hne : ∃ a : Fin d, (relRoundPoly D p).1.eval (D a) ≠ q.1.eval (D a) := by
        by_contra! h
        apply hnotIn
        change (∑ x : Fin (k + 1) → Fin d, p.1.eval (D ∘ x)) = stmt
        rw [← sum_relRoundPoly D p]
        exact (Finset.sum_congr rfl fun a _ => h a).trans hsum
      obtain ⟨a, ha⟩ := hne
      have bound := Probability.prob_agreement_of_sum_ne ({D a}) (relRoundPoly D p) q
        (by simpa using ha)
      have hsub : ∀ r : R, good r →
          (relRoundPoly D p).1.eval r = q.1.eval r := by
        rintro r ⟨_, hr⟩
        change (∑ x : Fin k → Fin d,
            (MvPolynomial.fixPrefix (k + 1) ⟨1, by omega⟩ p (fun _ => r)).1.eval (D ∘ x)) =
          q.1.eval r at hr
        rw [← eval_relRoundPoly D p r] at hr
        exact hr
      exact le_trans (prEvent_mono _ _ _ fun r hr => hsub r hr) bound
    · have hemp : ∀ r : R, ¬ good r := by
        rintro r ⟨hs, _⟩
        exact hsum (of_decide_eq_true hs)
      change Pr{let x ← ($ᵗ R)}[good x] ≤ _
      rw [prEvent_eq_zero_of_forall_not _ _ hemp]
      exact bot_le
  · intro hnotBad hacc
    rw [← sumcheckRoundVerifier_eq (mvPolyFamily R deg) (mathlibUniPolyCarrier R deg) D k
        (relRoundPoly D),
      Choreo.oracleVerifier_validAcceptance_iff] at hacc
    rw [eval_sumcheckRoundChoreo] at hacc
    simp only [List.mem_singleton, forall_eq] at hacc
    exact hnotBad ⟨hacc.1, hacc.2⟩

/-! ### `n`-round iteration via `StageChain.Composed.consFree` -/

section Iterated

variable {R : Type} [AddCommMonoid R] [DecidableEq R]

/-- Statement-free iteration combinator mirroring `StageChain.Composed.iterate` while threading
`StageChain.Composed.Free` certificates. -/
def iterateFree {StmtOut : Type} {outputOracles : OracleBundle} :
    (n : ℕ) → {StmtIn : Fin (n + 1) → Type} → {B : Fin (n + 1) → OracleBundle} →
    ((i : Fin n) →
      (t : StageChain.Composed (StmtIn i.succ) (B i.succ) StmtOut outputOracles) → t.Free →
      Σ c : StageChain.Composed (StmtIn i.castSucc) (B i.castSucc) StmtOut outputOracles,
        c.Free) →
    (tail : Σ c : StageChain.Composed (StmtIn (Fin.last n)) (B (Fin.last n))
      StmtOut outputOracles, c.Free) →
    Σ c : StageChain.Composed (StmtIn 0) (B 0) StmtOut outputOracles, c.Free
  | 0, _, _, _, tail => tail
  | n + 1, StmtIn, B, seg, tail =>
      let rest := iterateFree n (StmtIn := StmtIn ∘ Fin.succ) (B := B ∘ Fin.succ)
        (fun i => seg i.succ) tail
      seg 0 rest.1 rest.2

/-- Identify the `.chain` field of `iterateFree` with `StageChain.Composed.iterate`. -/
theorem iterateFree_chain_eq {StmtOut : Type} {outputOracles : OracleBundle} :
    (n : ℕ) → {StmtIn : Fin (n + 1) → Type} → {B : Fin (n + 1) → OracleBundle} →
    (segF : (i : Fin n) →
      (t : StageChain.Composed (StmtIn i.succ) (B i.succ) StmtOut outputOracles) → t.Free →
      Σ c : StageChain.Composed (StmtIn i.castSucc) (B i.castSucc) StmtOut outputOracles,
        c.Free) →
    (seg : (i : Fin n) →
      StageChain.Composed (StmtIn i.succ) (B i.succ) StmtOut outputOracles →
      StageChain.Composed (StmtIn i.castSucc) (B i.castSucc) StmtOut outputOracles) →
    (hseg : ∀ i t ht t', t.chain = t'.chain → (segF i t ht).1.chain = (seg i t').chain) →
    (tailF : Σ c : StageChain.Composed (StmtIn (Fin.last n)) (B (Fin.last n))
      StmtOut outputOracles, c.Free) →
    (tail : StageChain.Composed (StmtIn (Fin.last n)) (B (Fin.last n))
      StmtOut outputOracles) →
    (htail : tailF.1.chain = tail.chain) →
    (iterateFree n segF tailF).1.chain = (StageChain.Composed.iterate n seg tail).chain
  | 0, _, _, _, _, _, _, _, htail => htail
  | n + 1, StmtIn, B, segF, seg, hseg, tailF, tail, htail =>
      hseg 0 _ _ _ (iterateFree_chain_eq n (StmtIn := StmtIn ∘ Fin.succ) (B := B ∘ Fin.succ)
        (fun i => segF i.succ) (fun i => seg i.succ) (fun i => hseg i.succ) tailF tail htail)

/-- Single round-`i` segment for `StageChain.Composed.iterate` over `M : MvPolyFamily R`. -/
@[reducible]
def sumcheckIteratedSeg (M : MvPolyFamily R) (C : UniPolyCarrier R) {d : ℕ} (D : Fin d → R)
    (draw : (c : ChallengeNode oracleRoles (sumcheckRoundProto R C)) →
      ProbComp (challengeSpec oracleRoles (sumcheckRoundProto R C) c))
    (n : ℕ) (i : Fin n)
    (tail : StageChain.Composed R ((M.slot (n - i.succ)).bundle) R
      ((M.slot (n - Fin.last n)).bundle)) :
    StageChain.Composed R ((M.slot (n - i.castSucc)).bundle) R
      ((M.slot (n - Fin.last n)).bundle) :=
  let hdim : n - (i.castSucc : ℕ) = (n - (i.succ : ℕ)) + 1 := by
    simp only [Fin.val_castSucc, Fin.val_succ]
    omega
  let rMap := M.castMap hdim
  let V := (sumcheckRoundVerifier M C D (n - i.succ)).comapInputs rMap
  let acc := OracleVerifier.Accepts.comapInputs
    (sumcheckRoundAccepts M C D (n - i.succ)) rMap
  .cons (sumcheckRoundProto R C) V draw acc fun _ => tail

/-- Statement-free round-`i` segment built with `StageChain.Composed.consFree`. Querying the
final virtual oracle makes one underlying query instead of re-evaluating intermediate statements. -/
@[reducible]
def sumcheckIteratedFreeSeg (M : MvPolyFamily R) (C : UniPolyCarrier R) {d : ℕ} (D : Fin d → R)
    (draw : (c : ChallengeNode oracleRoles (sumcheckRoundProto R C)) →
      ProbComp (challengeSpec oracleRoles (sumcheckRoundProto R C) c))
    (n : ℕ) (i : Fin n)
    (tail : StageChain.Composed R ((M.slot (n - i.succ)).bundle) R
      ((M.slot (n - Fin.last n)).bundle))
    (htail : tail.Free) :
    Σ c : StageChain.Composed R ((M.slot (n - i.castSucc)).bundle) R
      ((M.slot (n - Fin.last n)).bundle), c.Free :=
  let hdim : n - (i.castSucc : ℕ) = (n - (i.succ : ℕ)) + 1 := by
    simp only [Fin.val_castSucc, Fin.val_succ]
    omega
  let rMap := M.castMap hdim
  let V := (sumcheckRoundVerifier M C D (n - i.succ)).comapInputs rMap
  let acc := OracleVerifier.Accepts.comapInputs
    (sumcheckRoundAccepts M C D (n - i.succ)) rMap
  ⟨StageChain.Composed.consFree (sumcheckRoundProto R C) V draw acc
      (V.outputMap 0) (fun _ => rfl) (fun _ => tail) (fun _ => htail),
    StageChain.Composed.consFree_free (sumcheckRoundProto R C) V draw acc
      (V.outputMap 0) (fun _ => rfl) (fun _ => tail) (fun _ => htail)⟩

/-- Full `n`-round relative Sumcheck chain built with statement-free `StageChain.Composed.consFree`
composition (matching `StageChain.Composed.iterate` on `.chain`). -/
@[reducible]
def sumcheckIteratedChain (M : MvPolyFamily R) (C : UniPolyCarrier R) {d : ℕ} (D : Fin d → R)
    (draw : (c : ChallengeNode oracleRoles (sumcheckRoundProto R C)) →
      ProbComp (challengeSpec oracleRoles (sumcheckRoundProto R C) c))
    (n : ℕ) :
    StageChain.Composed R ((M.slot n).bundle) R ((M.slot (n - Fin.last n)).bundle) :=
  (iterateFree n
    (StmtIn := fun _ : Fin (n + 1) => R)
    (B := fun i : Fin (n + 1) => (M.slot (n - i)).bundle)
    (sumcheckIteratedFreeSeg M C D draw n)
    ⟨.nil ((M.slot (n - Fin.last n)).bundle), StageChain.Composed.nil_free _⟩).1

/-- Statement-freedom witness for `sumcheckIteratedChain`. -/
def sumcheckIteratedChain_free (M : MvPolyFamily R) (C : UniPolyCarrier R) {d : ℕ} (D : Fin d → R)
    (draw : (c : ChallengeNode oracleRoles (sumcheckRoundProto R C)) →
      ProbComp (challengeSpec oracleRoles (sumcheckRoundProto R C) c))
    (n : ℕ) :
    (sumcheckIteratedChain M C D draw n).Free :=
  (iterateFree n
    (StmtIn := fun _ : Fin (n + 1) => R)
    (B := fun i : Fin (n + 1) => (M.slot (n - i)).bundle)
    (sumcheckIteratedFreeSeg M C D draw n)
    ⟨.nil ((M.slot (n - Fin.last n)).bundle), StageChain.Composed.nil_free _⟩).2

/-- The underlying `StageChain` of `sumcheckIteratedChain` coincides with
`StageChain.Composed.iterate`. -/
theorem sumcheckIteratedChain_chain_eq (M : MvPolyFamily R) (C : UniPolyCarrier R) {d : ℕ}
    (D : Fin d → R)
    (draw : (c : ChallengeNode oracleRoles (sumcheckRoundProto R C)) →
      ProbComp (challengeSpec oracleRoles (sumcheckRoundProto R C) c))
    (n : ℕ) :
    (sumcheckIteratedChain M C D draw n).chain =
      (StageChain.Composed.iterate n
        (StmtIn := fun _ : Fin (n + 1) => R)
        (B := fun i : Fin (n + 1) => (M.slot (n - i)).bundle)
        (sumcheckIteratedSeg M C D draw n)
        (.nil ((M.slot (n - Fin.last n)).bundle))).chain :=
  iterateFree_chain_eq n
    (StmtIn := fun _ : Fin (n + 1) => R)
    (B := fun i : Fin (n + 1) => (M.slot (n - i)).bundle)
    (sumcheckIteratedFreeSeg M C D draw n)
    (sumcheckIteratedSeg M C D draw n)
    (fun _ _ _ _ ht => by
      dsimp only [sumcheckIteratedFreeSeg, sumcheckIteratedSeg]
      unfold StageChain.Composed.consFree StageChain.Composed.cons
      dsimp only
      congr 1
      funext _
      exact ht)
    ⟨.nil ((M.slot (n - Fin.last n)).bundle), StageChain.Composed.nil_free _⟩
    (.nil ((M.slot (n - Fin.last n)).bundle))
    rfl

end Iterated

section IteratedSecurity

/-- `sumcheckLang` membership is invariant under `MvPolyFamily.castMap`. -/
theorem castMap_mem_sumcheckLang_iff {R : Type} [CommSemiring R] {d deg a b : ℕ}
    (D : Fin d → R) (h : a = b) (stmt : R)
    (p : ((mvPolyFamily R deg).slot a).bundle.Data) :
    (stmt, ((mvPolyFamily R deg).castMap h).f p) ∈ sumcheckLang (deg := deg) D b ↔
      (stmt, p) ∈ sumcheckLang (deg := deg) D a := by
  cases h
  rfl

/-- Terminal Sumcheck language membership at symbolic `n`: `(stmt, p)` lies in
`sumcheckLang D (n - Fin.last n)` iff `p` evaluates to `stmt` at `Fin.elim0`. -/
theorem mem_sumcheckLang_sub_finLast_iff {R : Type} [CommSemiring R] {d deg : ℕ}
    (D : Fin d → R) (n : ℕ) (stmt : R)
    (p : ((mvPolyFamily R deg).slot (n - Fin.last n)).bundle.Data) :
    (stmt, p) ∈ sumcheckLang (deg := deg) D (n - Fin.last n) ↔
      (mvPolyFamily R deg).evalAtZero p = stmt := by
  have h : n - (Fin.last n : ℕ) = 0 := by simp
  rw [← castMap_mem_sumcheckLang_iff D h stmt p]
  change (∑ x : Fin 0 → Fin d,
    (((mvPolyFamily R deg).zeroEndpointMap n).f p).1.eval (D ∘ x)) = stmt ↔ _
  rw [Fintype.sum_unique]
  have hzero : D ∘ (default : Fin 0 → Fin d) = Fin.elim0 := Subsingleton.elim _ _
  rw [hzero]
  rfl

/-- Transport `StageChain.Provers` along a chain equality `c₁ = c₂`. -/
def proversCastChain {StmtOut : Type} {outputOracles : OracleBundle}
    {final : Set (OracleVerifier.Output StmtOut outputOracles × Unit)}
    {StmtIn : Type} {B : OracleBundle} {c₁ c₂ : StageChain StmtIn B StmtOut outputOracles}
    (h : c₁ = c₂) {Win : Type} {rel : Set ((StmtIn × B.Data) × Win)}
    (P : StageChain.Provers final c₁ Win rel) :
    StageChain.Provers final c₂ Win rel := by
  subst h
  exact P

/-- Transport `StageChain.Provers.Complete` along a chain equality `c₁ = c₂`. -/
theorem proversCastChain_complete {StmtOut : Type} {outputOracles : OracleBundle}
    {final : Set (OracleVerifier.Output StmtOut outputOracles × Unit)}
    {StmtIn : Type} {B : OracleBundle} {c₁ c₂ : StageChain StmtIn B StmtOut outputOracles}
    (h : c₁ = c₂) {Win : Type} {rel : Set ((StmtIn × B.Data) × Win)}
    (P : StageChain.Provers final c₁ Win rel) (hc : P.Complete) :
    (proversCastChain h P).Complete := by
  subst h
  exact hc

/-- Completeness error is invariant under `proversCastChain`. -/
theorem proversCastChain_error {StmtOut : Type} {outputOracles : OracleBundle}
    {final : Set (OracleVerifier.Output StmtOut outputOracles × Unit)}
    {StmtIn : Type} {B : OracleBundle} {c₁ c₂ : StageChain StmtIn B StmtOut outputOracles}
    (h : c₁ = c₂) {Win : Type} {rel : Set ((StmtIn × B.Data) × Win)}
    (P : StageChain.Provers final c₁ Win rel) :
    (proversCastChain h P).error = P.error := by
  subst h
  rfl

/-- Per-stage prover extension used in `sumcheckIteratedProversAuxFor` and
`sumcheckIteratedChain_completeness`. -/
@[reducible]
def sumcheckIteratedProverSeg {R : Type} [AddCommMonoid R] [DecidableEq R]
    (M : MvPolyFamily R) (C : UniPolyCarrier R) {d : ℕ} (D : Fin d → R)
    (roundFn : {k : ℕ} → M.Carrier (k + 1) → C.U)
    (draw : (c : ChallengeNode oracleRoles (sumcheckRoundProto R C)) →
      ProbComp (challengeSpec oracleRoles (sumcheckRoundProto R C) c))
    (rel : (k : ℕ) → Set ((R × (M.slot k).bundle.Data) × Unit)) (n : ℕ) (i : Fin n)
    (t : StageChain.Composed R ((M.slot (n - i.succ)).bundle) R
      ((M.slot (n - Fin.last n)).bundle))
    (nextP : StageChain.Provers (rel (n - Fin.last n)) t.chain Unit (rel (n - i.succ))) :
    StageChain.Provers (rel (n - Fin.last n))
      (sumcheckIteratedSeg M C D draw n i t).chain Unit (rel (n - i.castSucc)) :=
  let hdim : n - (i.castSucc : ℕ) = (n - (i.succ : ℕ)) + 1 := by
    simp only [Fin.val_castSucc, Fin.val_succ]
    omega
  let rMap := M.castMap hdim
  let P : OracleProver (sumcheckRoundProto R C) R
      (M.slot (n - i.castSucc)).bundle Unit R
      (M.slot (n - i.succ)).bundle Unit :=
    fun stmt data w =>
      Choreo.oracleProver (sumcheckRoundChoreo M C D (n - i.succ) roundFn) stmt (rMap.f data) w
  .cons (rel (n - i.castSucc)) P 0 fun _ => nextP

/-- Carrier-generic per-stage provers for `StageChain.Composed.iterate` over `sumcheckIteratedSeg`,
executable whenever `M`, `C`, `roundFn`, and `draw` are computable. -/
@[reducible]
def sumcheckIteratedProversAuxFor {R : Type} [AddCommMonoid R] [DecidableEq R]
    (M : MvPolyFamily R) (C : UniPolyCarrier R) {d : ℕ}
    (D : Fin d → R) (roundFn : {k : ℕ} → M.Carrier (k + 1) → C.U)
    (draw : (c : ChallengeNode oracleRoles (sumcheckRoundProto R C)) →
      ProbComp (challengeSpec oracleRoles (sumcheckRoundProto R C) c))
    (rel : (k : ℕ) → Set ((R × (M.slot k).bundle.Data) × Unit)) (n : ℕ) :
    StageChain.Provers (rel (n - Fin.last n))
      (StageChain.Composed.iterate n
        (StmtIn := fun _ : Fin (n + 1) => R)
        (B := fun i : Fin (n + 1) => (M.slot (n - i)).bundle)
        (sumcheckIteratedSeg M C D draw n)
        (.nil ((M.slot (n - Fin.last n)).bundle))).chain
      Unit (rel n) :=
  StageChain.Provers.iterate n
    (S := fun _ : Fin (n + 1) => R)
    (B := fun i : Fin (n + 1) => (M.slot (n - i)).bundle)
    (W := fun _ => Unit)
    (R := fun i => rel (n - i))
    (sumcheckIteratedSeg M C D draw n)
    (sumcheckIteratedProverSeg M C D roundFn draw rel n)
    (.nil _) .nil

/-- Carrier-generic per-stage provers for `sumcheckIteratedChain`. -/
@[reducible]
def sumcheckIteratedProversFor {R : Type} [AddCommMonoid R] [DecidableEq R]
    (M : MvPolyFamily R) (C : UniPolyCarrier R) {d : ℕ}
    (D : Fin d → R) (roundFn : {k : ℕ} → M.Carrier (k + 1) → C.U)
    (draw : (c : ChallengeNode oracleRoles (sumcheckRoundProto R C)) →
      ProbComp (challengeSpec oracleRoles (sumcheckRoundProto R C) c))
    (rel : (k : ℕ) → Set ((R × (M.slot k).bundle.Data) × Unit)) (n : ℕ) :
    StageChain.Provers (rel (n - Fin.last n))
      (sumcheckIteratedChain M C D draw n).chain Unit (rel n) :=
  proversCastChain (sumcheckIteratedChain_chain_eq M C D draw n).symm
    (sumcheckIteratedProversAuxFor M C D roundFn draw rel n)

/-- Per-stage provers for the `StageChain.Composed.iterate` presentation of `n`-round Sumcheck. -/
@[reducible]
noncomputable def sumcheckIteratedProversAux {R : Type} [CommSemiring R] [DecidableEq R]
    {d deg : ℕ} (D : Fin d → R)
    (draw : (c : ChallengeNode oracleRoles (sumcheckRoundProto R (mathlibUniPolyCarrier R deg))) →
      ProbComp (challengeSpec oracleRoles (sumcheckRoundProto R (mathlibUniPolyCarrier R deg)) c))
    (n : ℕ) :
    StageChain.Provers
      {q : (R × ((mvPolyFamily R deg).slot (n - Fin.last n)).bundle.Data) × Unit |
        q.1 ∈ sumcheckLang (deg := deg) D (n - Fin.last n)}
      (StageChain.Composed.iterate n
        (StmtIn := fun _ : Fin (n + 1) => R)
        (B := fun i : Fin (n + 1) => ((mvPolyFamily R deg).slot (n - i)).bundle)
        (sumcheckIteratedSeg (mvPolyFamily R deg) (mathlibUniPolyCarrier R deg) D draw n)
        (.nil ((mvPolyFamily R deg).slot (n - Fin.last n)).bundle)).chain
      Unit
      {q | q.1 ∈ sumcheckLang (deg := deg) D n} :=
  sumcheckIteratedProversAuxFor (mvPolyFamily R deg) (mathlibUniPolyCarrier R deg) D
    (fun p => relRoundPoly D p) draw (fun k => {q | q.1 ∈ sumcheckLang (deg := deg) D k}) n

/-- Per-stage provers for `sumcheckIteratedChain` matching `StageChain.Provers.iterate`. -/
@[reducible]
noncomputable def sumcheckIteratedProvers {R : Type} [CommSemiring R] [DecidableEq R]
    {d deg : ℕ} (D : Fin d → R)
    (draw : (c : ChallengeNode oracleRoles (sumcheckRoundProto R (mathlibUniPolyCarrier R deg))) →
      ProbComp (challengeSpec oracleRoles (sumcheckRoundProto R (mathlibUniPolyCarrier R deg)) c))
    (n : ℕ) :
    StageChain.Provers
      {q : (R × ((mvPolyFamily R deg).slot (n - Fin.last n)).bundle.Data) × Unit |
        q.1 ∈ sumcheckLang (deg := deg) D (n - Fin.last n)}
      (sumcheckIteratedChain (mvPolyFamily R deg) (mathlibUniPolyCarrier R deg) D draw n).chain
      Unit
      {q | q.1 ∈ sumcheckLang (deg := deg) D n} :=
  sumcheckIteratedProversFor (mvPolyFamily R deg) (mathlibUniPolyCarrier R deg) D
    (fun p => relRoundPoly D p) draw (fun k => {q | q.1 ∈ sumcheckLang (deg := deg) D k}) n

/-- Full `n`-round completeness (`ε = 0`) of `sumcheckIteratedChain`, proved via
`StageChain.Provers.iterate_induction` and `StageChain.Provers.completeness`. -/
theorem sumcheckIteratedChain_completeness {R : Type} [CommSemiring R] [DecidableEq R]
    {d deg : ℕ} (D : Fin d → R)
    (draw : (c : ChallengeNode oracleRoles (sumcheckRoundProto R (mathlibUniPolyCarrier R deg))) →
      ProbComp (challengeSpec oracleRoles (sumcheckRoundProto R (mathlibUniPolyCarrier R deg)) c))
    (n : ℕ)
    (challenges : QueryImpl (challengeSpec oracleRoles
      (sumcheckIteratedChain (mvPolyFamily R deg) (mathlibUniPolyCarrier R deg) D
        draw n).chain.protocol) ProbComp) :
    ((sumcheckIteratedProvers D draw n).reduction
        (sumcheckIteratedChain (mvPolyFamily R deg) (mathlibUniPolyCarrier R deg) D
          draw n).compatibility).completeness
      (.ofStateless challenges)
      {q | q.1 ∈ sumcheckLang (deg := deg) D n}
      {q | q.1 ∈ sumcheckLang (deg := deg) D (n - Fin.last n)} 0 := by
  let Ps := sumcheckIteratedProvers D draw n
  let PsAux := sumcheckIteratedProversAux D draw n
  dsimp only [sumcheckIteratedProvers, sumcheckIteratedProversFor] at Ps
  dsimp only [sumcheckIteratedProversAux, sumcheckIteratedProversAuxFor] at PsAux
  have hAux : PsAux.Complete ∧ PsAux.error = 0 :=
    StageChain.Provers.iterate_induction n
      (S := fun _ : Fin (n + 1) => R)
      (B := fun i : Fin (n + 1) => ((mvPolyFamily R deg).slot (n - i)).bundle)
      (W := fun _ => Unit)
      (R := fun i => {q : (R × ((mvPolyFamily R deg).slot (n - i)).bundle.Data) × Unit |
        q.1 ∈ sumcheckLang (deg := deg) D (n - i)})
      (sumcheckIteratedSeg (mvPolyFamily R deg) (mathlibUniPolyCarrier R deg) D draw n)
      (sumcheckIteratedProverSeg (mvPolyFamily R deg) (mathlibUniPolyCarrier R deg) D
        (fun p => relRoundPoly D p) draw
        (fun k => {q | q.1 ∈ sumcheckLang (deg := deg) D k}) n)
      (fun _ _ Pt => Pt.Complete ∧ Pt.error = 0)
      (fun i _ Pt hPt => by
        refine ⟨?_, ?_⟩
        · refine StageChain.Provers.complete_cons _ _ _ _ ?_ (fun _ => hPt.1)
          intro chal
          rw [← sumcheckRoundVerifier_eq (mvPolyFamily R deg) (mathlibUniPolyCarrier R deg) D
            (n - i.succ) (relRoundPoly D)]
          exact OracleReduction.comapInputs_completeness _ _ _
            (fun stmt _ hmem => (castMap_mem_sumcheckLang_iff D _ stmt.1 stmt.2).mpr hmem)
            (sumcheckRound_completeness D chal)
        · change 0 + ⨆ (_ : Path _), Pt.error = 0
          rw [hPt.2, zero_add]
          exact le_antisymm (iSup_le fun _ => le_rfl) bot_le)
      (.nil _) .nil ⟨trivial, rfl⟩
  have hcomp : Ps.Complete := proversCastChain_complete _ PsAux hAux.1
  have herr : Ps.error = 0 := (proversCastChain_error _ PsAux).trans hAux.2
  rw [← herr]
  exact Ps.completeness _ hcomp challenges

/-- Transport `StageChain.RbrSoundnessStages` along a chain equality `c₁ = c₂`. -/
def rbrStagesCastChain {StmtOut : Type} {outputOracles : OracleBundle}
    {finalLang : Set (OracleVerifier.Output StmtOut outputOracles)}
    {StmtIn : Type} {B : OracleBundle} {c₁ c₂ : StageChain StmtIn B StmtOut outputOracles}
    (h : c₁ = c₂) {L : Set (StmtIn × B.Data)}
    (S : StageChain.RbrSoundnessStages finalLang c₁ L) :
    StageChain.RbrSoundnessStages finalLang c₂ L := by
  subst h
  exact S

/-- RBR soundness error is invariant under `rbrStagesCastChain`. -/
theorem rbrStagesCastChain_error {StmtOut : Type} {outputOracles : OracleBundle}
    {finalLang : Set (OracleVerifier.Output StmtOut outputOracles)}
    {StmtIn : Type} {B : OracleBundle} {c₁ c₂ : StageChain StmtIn B StmtOut outputOracles}
    (h : c₁ = c₂) {L : Set (StmtIn × B.Data)}
    (S : StageChain.RbrSoundnessStages finalLang c₁ L) (c : ChallengeNode oracleRoles c₂.protocol) :
    (rbrStagesCastChain h S).error c = S.error (h ▸ c) := by
  subst h
  rfl

/-- Per-round RBR soundness stage segment for `StageChain.RbrSoundnessStages.iterate`. -/
noncomputable def sumcheckIteratedRbrSeg {R : Type} [CommSemiring R] [IsDomain R]
    [Fintype R] [DecidableEq R] [SampleableType R]
    {d deg : ℕ} (D : Fin d → R)
    (draw : (c : ChallengeNode oracleRoles (sumcheckRoundProto R (mathlibUniPolyCarrier R deg))) →
      ProbComp (challengeSpec oracleRoles (sumcheckRoundProto R (mathlibUniPolyCarrier R deg)) c))
    (hdraw : IsUniformRoundDraw (mathlibUniPolyCarrier R deg) draw)
    (n : ℕ) (i : Fin n)
    (t : StageChain.Composed R (((mvPolyFamily R deg).slot (n - i.succ)).bundle) R
      (((mvPolyFamily R deg).slot (n - Fin.last n)).bundle))
    (nextS : StageChain.RbrSoundnessStages (sumcheckLang (deg := deg) D (n - Fin.last n))
      t.chain (sumcheckLang (deg := deg) D (n - i.succ))) :
    StageChain.RbrSoundnessStages (sumcheckLang (deg := deg) D (n - Fin.last n))
      (sumcheckIteratedSeg (mvPolyFamily R deg) (mathlibUniPolyCarrier R deg) D draw n i t).chain
      (sumcheckLang (deg := deg) D (n - i.castSucc)) :=
  let hdim : n - (i.castSucc : ℕ) = (n - (i.succ : ℕ)) + 1 := by
    simp only [Fin.val_castSucc, Fin.val_succ]
    omega
  let rMap := (mvPolyFamily R deg).castMap hdim
  let acc := OracleVerifier.Accepts.comapInputs
    (sumcheckRoundAccepts (mvPolyFamily R deg) (mathlibUniPolyCarrier R deg) D (n - i.succ)) rMap
  let hsound := OracleVerifier.comapInputs_rbrSoundness
    (sumcheckRoundVerifier (mvPolyFamily R deg) (mathlibUniPolyCarrier R deg) D (n - i.succ))
    rMap
    (fun stmt hmem => (castMap_mem_sumcheckLang_iff D hdim stmt.1 stmt.2).mp hmem)
    (sumcheckRound_rbrSoundness D ⟨draw⟩ hdraw)
  .cons (sumcheckLang (deg := deg) D (n - i.castSucc)) acc
    (fun _ => (((deg : ℝ≥0) / Fintype.card R : ℝ≥0) : ℝ≥0∞)) hsound fun _ => nextS

/-- Per-stage RBR soundness certificates for `StageChain.Composed.iterate` over `n` rounds. -/
noncomputable def sumcheckIteratedRbrStagesAux {R : Type} [CommSemiring R] [IsDomain R]
    [Fintype R] [DecidableEq R] [SampleableType R]
    {d deg : ℕ} (D : Fin d → R)
    (draw : (c : ChallengeNode oracleRoles (sumcheckRoundProto R (mathlibUniPolyCarrier R deg))) →
      ProbComp (challengeSpec oracleRoles (sumcheckRoundProto R (mathlibUniPolyCarrier R deg)) c))
    (hdraw : IsUniformRoundDraw (mathlibUniPolyCarrier R deg) draw)
    (n : ℕ) :
    StageChain.RbrSoundnessStages
      (sumcheckLang (deg := deg) D (n - Fin.last n))
      (StageChain.Composed.iterate n
        (StmtIn := fun _ : Fin (n + 1) => R)
        (B := fun i : Fin (n + 1) => ((mvPolyFamily R deg).slot (n - i)).bundle)
        (sumcheckIteratedSeg (mvPolyFamily R deg) (mathlibUniPolyCarrier R deg) D draw n)
        (.nil ((mvPolyFamily R deg).slot (n - Fin.last n)).bundle)).chain
      (sumcheckLang (deg := deg) D n) :=
  StageChain.RbrSoundnessStages.iterate n
    (S := fun _ : Fin (n + 1) => R)
    (B := fun i : Fin (n + 1) => ((mvPolyFamily R deg).slot (n - i)).bundle)
    (L := fun i => sumcheckLang (deg := deg) D (n - i))
    (sumcheckIteratedSeg (mvPolyFamily R deg) (mathlibUniPolyCarrier R deg) D draw n)
    (sumcheckIteratedRbrSeg D draw hdraw n)
    (.nil _) .nil

/-- Per-stage RBR soundness certificates for `sumcheckIteratedChain`. -/
noncomputable def sumcheckIteratedRbrStages {R : Type} [CommSemiring R] [IsDomain R]
    [Fintype R] [DecidableEq R] [SampleableType R]
    {d deg : ℕ} (D : Fin d → R)
    (draw : (c : ChallengeNode oracleRoles (sumcheckRoundProto R (mathlibUniPolyCarrier R deg))) →
      ProbComp (challengeSpec oracleRoles (sumcheckRoundProto R (mathlibUniPolyCarrier R deg)) c))
    (hdraw : IsUniformRoundDraw (mathlibUniPolyCarrier R deg) draw)
    (n : ℕ) :
    StageChain.RbrSoundnessStages
      (sumcheckLang (deg := deg) D (n - Fin.last n))
      (sumcheckIteratedChain (mvPolyFamily R deg) (mathlibUniPolyCarrier R deg) D draw n).chain
      (sumcheckLang (deg := deg) D n) :=
  rbrStagesCastChain
    (sumcheckIteratedChain_chain_eq (mvPolyFamily R deg) (mathlibUniPolyCarrier R deg) D
      draw n).symm
    (sumcheckIteratedRbrStagesAux D draw hdraw n)

/-- `n`-round RBR soundness of `sumcheckIteratedChain` via
`StageChain.RbrSoundnessStages.composed`. -/
theorem sumcheckIteratedChain_rbrSoundness {R : Type} [CommSemiring R] [IsDomain R]
    [Fintype R] [DecidableEq R] [SampleableType R]
    {d deg : ℕ} (D : Fin d → R)
    (draw : (c : ChallengeNode oracleRoles (sumcheckRoundProto R (mathlibUniPolyCarrier R deg))) →
      ProbComp (challengeSpec oracleRoles (sumcheckRoundProto R (mathlibUniPolyCarrier R deg)) c))
    (hdraw : IsUniformRoundDraw (mathlibUniPolyCarrier R deg) draw)
    (n : ℕ) :
    (sumcheckIteratedChain (mvPolyFamily R deg) (mathlibUniPolyCarrier R deg) D draw
        n).verifier.rbrSoundness
      (sumcheckLang (deg := deg) D n)
      (sumcheckLang (deg := deg) D (n - Fin.last n))
      ⟨(sumcheckIteratedChain (mvPolyFamily R deg) (mathlibUniPolyCarrier R deg) D
        draw n).chain.draw⟩
      (sumcheckIteratedRbrStages D draw hdraw n).error :=
  (sumcheckIteratedRbrStages D draw hdraw n).composed _

private theorem combineDraw_le_aux {P : PFunctor.{1, 0}} (roles : PFunctor.Lens P rolePoly0)
    {protocol₁ : FreeM P Unit} {e : ℝ≥0∞} :
    ∀ (protocol₂ : Path protocol₁ → FreeM P Unit)
      (ε₁ : ChallengeNode roles protocol₁ → ℝ≥0∞)
      (ε₂ : (path : Path protocol₁) → ChallengeNode roles (protocol₂ path) → ℝ≥0∞),
      (∀ c, ε₁ c ≤ e) → (∀ path c, ε₂ path c ≤ e) →
      ∀ c, combineDraw (m := fun _ => ℝ≥0∞) roles protocol₁ protocol₂ ε₁ ε₂ c ≤ e := by
  induction protocol₁ using FreeM.rec with
  | pure u =>
      cases u
      intro protocol₂ ε₁ ε₂ h₁ h₂ c
      exact h₂ ⟨⟩ c
  | liftBind a next ih =>
      intro protocol₂ ε₁ ε₂ h₁ h₂ ⟨c, hc⟩
      cases c with
      | inl x => exact h₁ ⟨.inl x, hc⟩
      | inr p =>
        exact ih p.1 (fun q => protocol₂ ⟨p.1, q⟩)
          (fun c' => ε₁ ⟨.inr ⟨p.1, c'.val⟩, c'.property⟩)
          (fun q => ε₂ ⟨p.1, q⟩)
          (fun c' => h₁ ⟨.inr ⟨p.1, c'.val⟩, c'.property⟩)
          (fun q => h₂ ⟨p.1, q⟩) ⟨p.2, hc⟩

private theorem combineDraw_le {P : PFunctor.{1, 0}} (roles : PFunctor.Lens P rolePoly0)
    {protocol₁ : FreeM P Unit} {protocol₂ : Path protocol₁ → FreeM P Unit}
    {ε₁ : ChallengeNode roles protocol₁ → ℝ≥0∞}
    {ε₂ : (path : Path protocol₁) → ChallengeNode roles (protocol₂ path) → ℝ≥0∞} {e : ℝ≥0∞}
    (h₁ : ∀ c, ε₁ c ≤ e) (h₂ : ∀ path c, ε₂ path c ≤ e) :
    ∀ c, combineDraw (m := fun _ => ℝ≥0∞) roles protocol₁ protocol₂ ε₁ ε₂ c ≤ e :=
  combineDraw_le_aux roles protocol₂ ε₁ ε₂ h₁ h₂

private theorem card_challengeNodesOn_round_append {R : Type} (C : UniPolyCarrier R)
    (s : OracleProtocol) (path : Path ((sumcheckRoundProto R C).append fun _ => s)) :
    (challengeNodesOn oracleRoles ((sumcheckRoundProto R C).append fun _ => s) path).card =
      (challengeNodesOn oracleRoles s path.2.2).card + 1 := by
  rcases path with ⟨⟨⟩, ⟨⟨⟩, tail⟩⟩
  change (challengeNodesOn oracleRoles
    (OracleProtocol.oracle C.U C.toInterface (OracleProtocol.challenge R s))
    ⟨(), ⟨(), tail⟩⟩).card = (challengeNodesOn oracleRoles s tail).card + 1
  rw [challengeNodesOn]
  split
  · rename_i h
    cases h
  · rw [Finset.card_map, challengeNodesOn]
    split
    · rw [Finset.card_cons, Finset.card_map]
    · rename_i h
      cases h

private theorem iterate_rbrStages_error_le {StmtOut : Type} {outputOracles : OracleBundle}
    {finalLang : Set (OracleVerifier.Output StmtOut outputOracles)} {e : ℝ≥0∞} :
    (k : ℕ) → {S : Fin (k + 1) → Type} → {B : Fin (k + 1) → OracleBundle} →
    {L : (i : Fin (k + 1)) → Set (S i × (B i).Data)} →
    (seg : (i : Fin k) →
      StageChain.Composed (S i.succ) (B i.succ) StmtOut outputOracles →
      StageChain.Composed (S i.castSucc) (B i.castSucc) StmtOut outputOracles) →
    (segS : (i : Fin k) →
      (t : StageChain.Composed (S i.succ) (B i.succ) StmtOut outputOracles) →
      StageChain.RbrSoundnessStages finalLang t.chain (L i.succ) →
      StageChain.RbrSoundnessStages finalLang (seg i t).chain (L i.castSucc)) →
    (hseg : ∀ i t St, (∀ c, St.error c ≤ e) → ∀ c, (segS i t St).error c ≤ e) →
    (tail : StageChain.Composed (S (Fin.last k)) (B (Fin.last k)) StmtOut outputOracles) →
    (tailS : StageChain.RbrSoundnessStages finalLang tail.chain (L (Fin.last k))) →
    (htail : ∀ c, tailS.error c ≤ e) →
    ∀ c, (StageChain.RbrSoundnessStages.iterate k seg segS tail tailS).error c ≤ e
  | 0, _, _, _, _, _, _, _, _, htail, c => htail c
  | k + 1, S, B, L, seg, segS, hseg, tail, tailS, htail, c =>
      hseg 0 _ _ (iterate_rbrStages_error_le k (S := S ∘ Fin.succ) (B := B ∘ Fin.succ)
        (L := fun i => L i.succ) (fun i => seg i.succ) (fun i => segS i.succ)
        (fun i => hseg i.succ) tail tailS htail) c

private theorem card_challengeNodesOn_eq_of_eq {p q : OracleProtocol} (h : p = q)
    (path : Path p) :
    (challengeNodesOn oracleRoles p path).card =
      (challengeNodesOn oracleRoles q (h ▸ path)).card := by
  subst h
  rfl

private theorem card_challengeNodesOn_pure (path : Path (OracleProtocol.done)) :
    (challengeNodesOn oracleRoles OracleProtocol.done path).card = 0 := by
  cases path
  simp [challengeNodesOn]

private theorem iterate_round_card_le {R StmtOut : Type} {outputOracles : OracleBundle}
    (C : UniPolyCarrier R) :
    (k : ℕ) → {S : Fin (k + 1) → Type} → {B : Fin (k + 1) → OracleBundle} →
    (seg : (i : Fin k) →
      StageChain.Composed (S i.succ) (B i.succ) StmtOut outputOracles →
      StageChain.Composed (S i.castSucc) (B i.castSucc) StmtOut outputOracles) →
    (hseg : ∀ i t, (seg i t).chain.protocol =
      (sumcheckRoundProto R C).append fun _ => t.chain.protocol) →
    (tail : StageChain.Composed (S (Fin.last k)) (B (Fin.last k)) StmtOut outputOracles) →
    (htail : tail.chain.protocol = .pure ⟨⟩) →
    ∀ path, (challengeNodesOn oracleRoles
      (StageChain.Composed.iterate k seg tail).chain.protocol path).card ≤ k
  | 0, _, _, _, _, tail, htail, path => by
      dsimp only [StageChain.Composed.iterate]
      rw [card_challengeNodesOn_eq_of_eq htail path, card_challengeNodesOn_pure]
  | k + 1, S, B, seg, hseg, tail, htail, path => by
      have ih := iterate_round_card_le C k
        (S := S ∘ Fin.succ) (B := B ∘ Fin.succ)
        (fun i => seg i.succ) (fun i => hseg i.succ) tail htail
      have hproto : (StageChain.Composed.iterate (k + 1) seg tail).chain.protocol =
          (sumcheckRoundProto R C).append fun _ =>
            (StageChain.Composed.iterate k (StmtIn := S ∘ Fin.succ) (B := B ∘ Fin.succ)
              (fun i => seg i.succ) tail).chain.protocol :=
        hseg 0 _
      have hstep := card_challengeNodesOn_round_append C
        (StageChain.Composed.iterate k (StmtIn := S ∘ Fin.succ) (B := B ∘ Fin.succ)
          (fun i => seg i.succ) tail).chain.protocol
        (hproto ▸ path)
      rw [card_challengeNodesOn_eq_of_eq hproto path, hstep]
      exact Nat.succ_le_succ (ih (hproto ▸ path).2.2)

/-- Every per-challenge RBR soundness error of `sumcheckIteratedRbrStages` is at most
`deg / |R|`. -/
theorem sumcheckIteratedChain_error_le {R : Type} [CommSemiring R] [IsDomain R]
    [Fintype R] [DecidableEq R] [SampleableType R]
    {d deg : ℕ} (D : Fin d → R)
    (draw : (c : ChallengeNode oracleRoles (sumcheckRoundProto R (mathlibUniPolyCarrier R deg))) →
      ProbComp (challengeSpec oracleRoles (sumcheckRoundProto R (mathlibUniPolyCarrier R deg)) c))
    (hdraw : IsUniformRoundDraw (mathlibUniPolyCarrier R deg) draw) (n : ℕ) :
    ∀ c, (sumcheckIteratedRbrStages D draw hdraw n).error c ≤
      (((deg : ℝ≥0) / Fintype.card R : ℝ≥0) : ℝ≥0∞) := by
  intro c
  dsimp only [sumcheckIteratedRbrStages]
  erw [rbrStagesCastChain_error]
  exact iterate_rbrStages_error_le
    (StmtOut := R) (outputOracles := ((mvPolyFamily R deg).slot (n - Fin.last n)).bundle)
    (finalLang := sumcheckLang (deg := deg) D (n - Fin.last n))
    (e := (((deg : ℝ≥0) / Fintype.card R : ℝ≥0) : ℝ≥0∞))
    n
    (S := fun _ : Fin (n + 1) => R)
    (B := fun i : Fin (n + 1) => ((mvPolyFamily R deg).slot (n - i)).bundle)
    (L := fun i => sumcheckLang (deg := deg) D (n - i))
    (sumcheckIteratedSeg (mvPolyFamily R deg) (mathlibUniPolyCarrier R deg) D draw n)
    (sumcheckIteratedRbrSeg D draw hdraw n)
    (fun _ _ _ hSt c => by
      dsimp only [sumcheckIteratedRbrSeg, StageChain.RbrSoundnessStages.error]
      exact combineDraw_le oracleRoles (fun _ => le_rfl) (fun _ => hSt) c)
    (.nil _) .nil (fun c => nomatch c.val) _

/-- Uniform constant-bound (`deg / |R|` at every challenge) `n`-round RBR soundness of
`sumcheckIteratedChain`. -/
theorem sumcheckIteratedChain_rbrSoundness_uniform {R : Type} [CommSemiring R] [IsDomain R]
    [Fintype R] [DecidableEq R] [SampleableType R]
    {d deg : ℕ} (D : Fin d → R)
    (draw : (c : ChallengeNode oracleRoles (sumcheckRoundProto R (mathlibUniPolyCarrier R deg))) →
      ProbComp (challengeSpec oracleRoles (sumcheckRoundProto R (mathlibUniPolyCarrier R deg)) c))
    (hdraw : IsUniformRoundDraw (mathlibUniPolyCarrier R deg) draw)
    (n : ℕ) :
    (sumcheckIteratedChain (mvPolyFamily R deg) (mathlibUniPolyCarrier R deg) D draw
        n).verifier.rbrSoundness
      (sumcheckLang (deg := deg) D n)
      (sumcheckLang (deg := deg) D (n - Fin.last n))
      ⟨(sumcheckIteratedChain (mvPolyFamily R deg) (mathlibUniPolyCarrier R deg) D
        draw n).chain.draw⟩
      (fun _ => (((deg : ℝ≥0) / Fintype.card R : ℝ≥0) : ℝ≥0∞)) :=
  OracleVerifier.rbrSoundness_mono _
    (sumcheckIteratedChain_error_le D draw hdraw n)
    (sumcheckIteratedChain_rbrSoundness D draw hdraw n)

private theorem sumcheckIteratedChain_card_le {R : Type} [AddCommMonoid R] [DecidableEq R]
    (M : MvPolyFamily R) (C : UniPolyCarrier R) {d : ℕ} (D : Fin d → R)
    (draw : (c : ChallengeNode oracleRoles (sumcheckRoundProto R C)) →
      ProbComp (challengeSpec oracleRoles (sumcheckRoundProto R C) c)) (n : ℕ) :
    ∀ path, (challengeNodesOn oracleRoles
      (sumcheckIteratedChain M C D draw n).chain.protocol path).card ≤ n := by
  intro path
  have hchain := sumcheckIteratedChain_chain_eq M C D draw n
  have hproto : (sumcheckIteratedChain M C D draw n).chain.protocol =
      (StageChain.Composed.iterate n
        (StmtIn := fun _ : Fin (n + 1) => R)
        (B := fun i : Fin (n + 1) => (M.slot (n - i)).bundle)
        (sumcheckIteratedSeg M C D draw n)
        (.nil ((M.slot (n - Fin.last n)).bundle))).chain.protocol :=
    congrArg StageChain.protocol hchain
  rw [card_challengeNodesOn_eq_of_eq hproto path]
  exact iterate_round_card_le C n _ (fun _ _ => rfl) (.nil _) rfl (hproto ▸ path)

/-- Full `n`-round classical soundness (`n * deg / |R|`) of `sumcheckIteratedChain`, derived from
`sumcheckIteratedChain_rbrSoundness` via `OracleVerifier.soundness_of_rbrSoundness_uniform`. -/
theorem sumcheckIteratedChain_soundness {R : Type} [CommSemiring R] [IsDomain R]
    [Fintype R] [DecidableEq R] [SampleableType R]
    {d deg : ℕ} (D : Fin d → R)
    (draw : (c : ChallengeNode oracleRoles (sumcheckRoundProto R (mathlibUniPolyCarrier R deg))) →
      ProbComp (challengeSpec oracleRoles (sumcheckRoundProto R (mathlibUniPolyCarrier R deg)) c))
    (hdraw : IsUniformRoundDraw (mathlibUniPolyCarrier R deg) draw)
    (n : ℕ) :
    (sumcheckIteratedChain (mvPolyFamily R deg) (mathlibUniPolyCarrier R deg) D draw
        n).verifier.soundness
      (.ofStateless ⟨(sumcheckIteratedChain (mvPolyFamily R deg) (mathlibUniPolyCarrier R deg) D
        draw n).chain.draw⟩)
      (sumcheckLang (deg := deg) D n)
      (sumcheckLang (deg := deg) D (n - Fin.last n))
      ((((n * deg : ℕ) : ℝ≥0) / Fintype.card R : ℝ≥0) : ℝ≥0∞) := by
  have hs := OracleVerifier.soundness_of_rbrSoundness_uniform
    (sumcheckIteratedChain_rbrSoundness D draw hdraw n)
    (sumcheckIteratedChain_error_le D draw hdraw n)
    (sumcheckIteratedChain_card_le (mvPolyFamily R deg) (mathlibUniPolyCarrier R deg) D draw n)
  have heq : (n • (((deg : ℝ≥0) / Fintype.card R : ℝ≥0) : ℝ≥0∞)) =
      ((((n * deg : ℕ) : ℝ≥0) / Fintype.card R : ℝ≥0) : ℝ≥0∞) := by
    have hcard : (Fintype.card R : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    rw [nsmul_eq_mul, ENNReal.coe_div hcard, ENNReal.coe_div hcard, ENNReal.coe_natCast,
      ENNReal.coe_natCast, ENNReal.coe_natCast, div_eq_mul_inv, div_eq_mul_inv, Nat.cast_mul]
    ring
  simpa only [heq] using hs

end IteratedSecurity

end Sumcheck.Choreo
