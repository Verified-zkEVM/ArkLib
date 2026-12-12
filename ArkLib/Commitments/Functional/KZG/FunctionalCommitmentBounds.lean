/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import ArkLib.Commitments.Functional.KZG.FunctionalCommitment
public import ArkLib.Commitments.Functional.KZG.Generic.Security

/-!
# KZG fixed-claim binding in group models

This file transfers the algebraic group model (AGM) and generic group model bounds for KZG
function binding to the fixed-claim binding game of `KZG.functionalCommitment`. Every bound
requires that the pairing `e g₁ g₂` is nonzero. The `_ofSampler` variants state each bound for
`KZG.functionalCommitmentOfSampler` with any trapdoor sampler whose values have the distribution
of `SDH.sampleTrapdoor`, such as the executable `KZG.trapdoorSampler`.

The adversaries are executable programs. The advantages and the bounds are mathematical. Each
bound holds for one adversary at fixed parameters. It does not bound the cost of the reduction,
and the quantification of [CGKY25] over size-bounded circuits and auxiliary input is not
formalized.

## Main definitions

* `KZG.ofAGM L M` is the functional commitment adversary that runs the algebraic adversary `M`
  once and drops its explanations.
* `KZG.padClaims L d` keeps the first `L` claims of `d` and pads a shorter list with `(0, 0)`.

## Main statements

* `KZG.functionBindingExperiment_prEvent_congr`: adversaries that are equal in distribution
  on every pair of keys win the function-binding game with the same probability.
* `KZG.toKZGAdversary_ofAGM`: the KZG projection of `ofAGM L M` runs `M` once and returns the
  openings of the claims that `padClaims L` reads from `M`'s output.
* `KZG.fixedClaimBindingAdvantage_ofAGM_le_agm` and
  `KZG.fixedClaimBindingAdvantage_ofAGM_le_agmFirst` bound the advantage of `ofAGM L M` by the
  PairingDLog success probability of the AGM reductions on `M` plus `1 / |F|`. They need no
  hypothesis on `M`.
* `KZG.fixedClaimBindingAdvantage_le_agm` and `KZG.fixedClaimBindingAdvantage_le_agmFirst` give
  the same PairingDLog bounds plus `1 / |F|` for any adversary `A` whose KZG projection is equal
  in distribution to the adversary that an algebraic strategy `M` induces.
* `KZG.fixedClaimBindingAdvantage_le_generic` bounds the advantage of any adversary `A` whose
  KZG projection is equal in distribution to the adversary that a generic strategy `M` induces.
  If `M` makes at most `q` group operations, the bound is the closed expression
  `((n + 1) * (q + 2 * n + 3) * (q + 2 * n + 4) + 2) / |F|`.
* `KZG.fixedClaimBindingAdvantage_le_agm_ofSampler` and the other `_ofSampler` theorems state
  the five bounds for every trapdoor sampler with the distribution of `SDH.sampleTrapdoor`.

## Implementation notes

Algebraicity is a property of a strategy, not of a probabilistic program. It cannot be read
off an arbitrary adversary `A`. The bounds for `ofAGM L M` therefore start from the algebraic
adversary `M` and derive the functional commitment adversary from it. The fixed-claim game
needs exactly `L` claims, while `M` may output a list of any length. The reductions for
`ofAGM L M` read `M`'s claims with `padClaims L`, as `ofAGM L M` does. Hence the bounds hold
for every `M`. A missing proof point also has a default: `AGM.point` returns the group zero for
a group output that `M` does not supply. The bounds for a given `A` ask only that its
projection and the induced adversary have the same output distribution. The two need not be the
same program.

## References

* [Chiesa, A., Guan, Z., Knabenhans, C., and Yu, Z.,
  *On the Fiat–Shamir Security of Succinct Arguments from Functional Commitments*][CGKY25]
-/

@[expose] public section

open OracleComp OracleSpec FunctionalCommitment GroupModel CompPoly
open scoped ENNReal

namespace KZG

variable {F G₁ G₂ Gₜ : Type} [Field F] [Fintype F] [DecidableEq F] [SampleableType F]
  [AddCommGroup G₁] [Module F G₁] [AddCommGroup G₂] [Module F G₂]
  [AddCommGroup Gₜ] [Module F Gₜ] [DecidableEq G₂] [DecidableEq Gₜ]
  {n L : ℕ} (e : G₁ →ₗ[F] G₂ →ₗ[F] Gₜ) (g₁ : G₁) (g₂ : G₂) (he : e g₁ g₂ ≠ 0)
  {σ : Type} (init : ProbComp σ) (impl : QueryImpl emptySpec0 (StateT σ ProbComp))
  (chal : (functionalCommitment e g₁ g₂ n).ChallengeSampler)
  (A : (functionalCommitment e g₁ g₂ n).FixedClaimAdversary L)

omit [SampleableType F] [DecidableEq G₂] in
/-- Function-binding adversaries that are equal in distribution on every pair of keys win
`functionBindingExperiment` with the same probability. -/
theorem functionBindingExperiment_prEvent_congr {A₁ A₂ : FunctionBindingAdversary F G₁ G₂ n}
    (h : ∀ ck vk, A₁ ck vk =ᵈ A₂ ck vk) :
    Pr{let b ← functionBindingExperiment e g₁ g₂ A₁}[b = true] =
      Pr{let b ← functionBindingExperiment e g₁ g₂ A₂}[b = true] := by
  unfold functionBindingExperiment
  exact (EvalDistEq.bind_right _ fun _ => (h _ _).bind_left _).prEvent_eq _

/-! ### Adversaries derived from algebraic adversaries -/

/-- The first `L` claims of `d`. If `d` has fewer than `L` claims, the missing claims are
`(0, 0)`. -/
def padClaims (L : ℕ) (d : List (F × F)) : List (F × F) :=
  List.ofFn fun i : Fin L => d.getD i.val (0, 0)

/-- The functional commitment adversary that runs the algebraic adversary `M` once on the keys
and drops its explanations. It commits to `M`'s first `G₁` output, and opens claim `i` at
`M`'s `i`-th claimed point and value with the proof point `AGM.point out (i + 1)`. A claim
index beyond the end of `M`'s list gets the point and value `(0, 0)`. `AGM.point` returns the
group zero for a group output that `M` does not supply. A missing commitment or proof point is
therefore zero. -/
def ofAGM (L : ℕ) (M : AGM.Adversary F G₁ G₂ (List (F × F))) :
    OneMessageAdversary emptySpec0 ((Fin (n + 1) → G₁) × (Fin 2 → G₂)) G₁
      (I := oracleInterface F n) (fun _ => G₁) L := fun pp => do
  let out ← liftComp (AGM.run M pp.1 pp.2) (unifSpec + emptySpec0)
  pure (AGM.point out 0, fun i =>
    ⟨(out.value.data.getD i.val (0, 0)).1, (out.value.data.getD i.val (0, 0)).2,
      oneMessageProver (pure (AGM.point out (i.val + 1)))⟩)

omit [Fintype F] [SampleableType F] [DecidableEq G₂] in
/-- The KZG projection of `ofAGM L M` runs `M` once and returns `M`'s commitment with the
openings of the claims `padClaims L` reads from `M`'s output. -/
theorem toKZGAdversary_ofAGM (L : ℕ) (M : AGM.Adversary F G₁ G₂ (List (F × F))) :
    toKZGAdversary (ofAGM (n := n) L M) = fun ck vk =>
      (fun out => (AGM.point out 0, AGM.openings (padClaims L) out)) <$> AGM.run M ck vk := by
  funext ck vk
  simp only [toKZGAdversary, ofAGM, toPlainAdversary, oneMessageProof_oneMessageProver,
    piMOfFn_pure, bind_assoc, LawfulMonad.pure_bind, simulateQ_bind, simulateQ_pure, coinsImpl,
    QueryImpl.simulateQ_add_liftComp_left, simulateQ_ofLift_eq_self, map_bind, map_pure]
  rw [map_eq_bind_pure_comp]
  refine bind_congr fun out => ?_
  rw [Function.comp_apply]
  refine congrArg (fun l => pure (AGM.point out 0, l)) (List.ext_getElem (by simp [AGM.openings,
    padClaims]) fun i _ _ => ?_)
  simp only [AGM.openings, padClaims, List.getElem_ofFn, Fin.getElem_fin]

include he in
/-- An algebraic adversary's fixed-claim binding advantage is at most the PairingDLog success
probability of `AGM.reduction` plus `1 / |F|`. The hypothesis `h` says that the KZG projection
of `A` has the same output distribution as the adversary that `M` induces, on every pair of
keys. `h` is stronger than needed in requiring equality on every key pair, where equality on the
keys that honest setup produces would suffice, but it must equate the joint law of the
commitment, claims and proofs: equal separate marginals would not be enough. The proof applies
`AGM.functionBinding_le_pairingDLog`. -/
theorem fixedClaimBindingAdvantage_le_agm (M : AGM.Adversary F G₁ G₂ (List (F × F)))
    (h : ∀ ck vk, toKZGAdversary A ck vk =ᵈ AGM.toFunctionBindingAdversary M ck vk)
    (roots : CPolynomial F → List F)
    (complete : ∀ p, p ≠ 0 → ∀ a, p.eval a = 0 → a ∈ roots p) :
    (functionalCommitment e g₁ g₂ n).fixedClaimBindingAdvantage init impl chal L A ≤
      Pr{let b ← PairingDLog.experiment g₁ g₂ (AGM.reduction (n := n) g₂ roots id M)}[b = true]
        + 1 / (Fintype.card F : ℝ≥0∞) := by
  rw [fixedClaimBindingAdvantage_eq, functionBindingExperiment_prEvent_congr e g₁ g₂ h]
  exact AGM.functionBinding_le_pairingDLog he roots complete M

include he in
/-- An algebraic adversary's fixed-claim binding advantage is at most the PairingDLog success
probability of the first-claim reduction `AGM.reductionFirst` plus `1 / |F|`. The hypothesis
`h` is as in `fixedClaimBindingAdvantage_le_agm`. `h` is stronger than needed in requiring
equality on every key pair, where equality on the keys that honest setup produces would suffice,
but it must equate the joint law of the commitment, claims and proofs: equal separate marginals
would not be enough. The proof applies `AGM.functionBinding_le_pairingDLog_first`. -/
theorem fixedClaimBindingAdvantage_le_agmFirst (M : AGM.Adversary F G₁ G₂ (List (F × F)))
    (h : ∀ ck vk, toKZGAdversary A ck vk =ᵈ AGM.toFunctionBindingAdversary M ck vk)
    (roots : CPolynomial F → List F)
    (complete : ∀ p, p ≠ 0 → ∀ a, p.eval a = 0 → a ∈ roots p) :
    (functionalCommitment e g₁ g₂ n).fixedClaimBindingAdvantage init impl chal L A ≤
      Pr{let b ← PairingDLog.experiment g₁ g₂ (AGM.reductionFirst (n := n) g₂ roots id M)}[b = true]
        + 1 / (Fintype.card F : ℝ≥0∞) := by
  rw [fixedClaimBindingAdvantage_eq, functionBindingExperiment_prEvent_congr e g₁ g₂ h]
  exact AGM.functionBinding_le_pairingDLog_first he roots complete M

include he in
/-- The fixed-claim binding advantage of `ofAGM L M` is at most the PairingDLog success
probability of `AGM.reduction` on `M` plus `1 / |F|`. The reduction reads `M`'s claims with
`padClaims L`, as `ofAGM L M` does. -/
theorem fixedClaimBindingAdvantage_ofAGM_le_agm (M : AGM.Adversary F G₁ G₂ (List (F × F)))
    (roots : CPolynomial F → List F)
    (complete : ∀ p, p ≠ 0 → ∀ a, p.eval a = 0 → a ∈ roots p) :
    (functionalCommitment e g₁ g₂ n).fixedClaimBindingAdvantage init impl chal L (ofAGM L M) ≤
      Pr{let b ← (PairingDLog.experiment g₁ g₂
        (AGM.reduction (n := n) g₂ roots (padClaims L) M))}[b = true]
        + 1 / (Fintype.card F : ℝ≥0∞) := by
  rw [fixedClaimBindingAdvantage_eq, toKZGAdversary_ofAGM]
  refine le_trans ?_ (AGM.extract_le_pairingDLog he roots complete (padClaims L) M)
  unfold functionBindingExperiment AGM.extractExperiment
  simp only [bind_map_left]
  refine prEvent_bind_mono_of_forall_le _ _ _ (· = true) (· = true) fun τ => ?_
  refine prEvent_bind_mono_of_forall_le _ _ _ (· = true) (· = true) fun out => ?_
  exact prEvent_pure_le_pure _ _ _ _
    (AGM.functionBindingWins_implies_extract (n := n) (padClaims L) _ out)

include he in
/-- The fixed-claim binding advantage of `ofAGM L M` is at most the PairingDLog success
probability of the first-claim reduction `AGM.reductionFirst` on `M` plus `1 / |F|`. The
reduction reads `M`'s claims with `padClaims L`, as `ofAGM L M` does. -/
theorem fixedClaimBindingAdvantage_ofAGM_le_agmFirst
    (M : AGM.Adversary F G₁ G₂ (List (F × F)))
    (roots : CPolynomial F → List F)
    (complete : ∀ p, p ≠ 0 → ∀ a, p.eval a = 0 → a ∈ roots p) :
    (functionalCommitment e g₁ g₂ n).fixedClaimBindingAdvantage init impl chal L (ofAGM L M) ≤
      Pr{let b ← (PairingDLog.experiment g₁ g₂
        (AGM.reductionFirst (n := n) g₂ roots (padClaims L) M))}[b = true]
        + 1 / (Fintype.card F : ℝ≥0∞) := by
  rw [fixedClaimBindingAdvantage_eq, toKZGAdversary_ofAGM]
  simpa only [functionBindingExperiment, bind_map_left] using
    AGM.binding_le_pairingDLog_first he roots complete (padClaims L) M
      (fun vk out => functionBindingWins (n := n) e g₁ vk
        (AGM.point out 0, AGM.openings (padClaims L) out))
      (AGM.functionBindingWins_bindingWitness (n := n) (padClaims L))

include he in
/-- A generic adversary with at most `q` group operations has fixed-claim binding advantage
at most `((n + 1) * (q + 2 * n + 3) * (q + 2 * n + 4) + 2) / |F|`. The hypothesis `h` says
that the KZG projection of `A` has the same output distribution as the adversary that `M`
induces, on every pair of keys. `h` is stronger than needed in requiring equality on every key
pair, where equality on the keys that honest setup produces would suffice, but it must equate the
joint law of the commitment, claims and proofs: equal separate marginals would not be enough.
The proof applies `Generic.functionBinding_le_generic`. -/
theorem fixedClaimBindingAdvantage_le_generic [DecidableEq G₁]
    (M : Generic.Adversary F (List (F × F)))
    (h : ∀ ck vk, toKZGAdversary A ck vk =ᵈ M.toFunctionBindingAdversary e ck vk)
    (q : ℕ) (hq : IsQueryBoundP (M (Generic.input n)) (fun i => isGroupOp i = true) q) :
    (functionalCommitment e g₁ g₂ n).fixedClaimBindingAdvantage init impl chal L A ≤
      (((n + 1) * (q + 2 * n + 3) * (q + 2 * n + 4) + 2 : ℕ) : ℝ≥0∞) / Fintype.card F := by
  rw [fixedClaimBindingAdvantage_eq, functionBindingExperiment_prEvent_congr e g₁ g₂ h]
  exact Generic.functionBinding_le_generic n M e g₁ g₂ he q hq

/-! ### Bounds for every sampler with the distribution of `SDH.sampleTrapdoor` -/

section OfSampler

variable {s : ProbComp {x : F // x ≠ 0}} (hs : Subtype.val <$> s =ᵈ SDH.sampleTrapdoor F)
  (chal' : (functionalCommitmentOfSampler e g₁ g₂ n s).ChallengeSampler)
  (A' : (functionalCommitmentOfSampler e g₁ g₂ n s).FixedClaimAdversary L)

include he hs in
/-- `fixedClaimBindingAdvantage_le_agm` for every trapdoor sampler whose values have the
distribution of `SDH.sampleTrapdoor`. -/
theorem fixedClaimBindingAdvantage_le_agm_ofSampler (M : AGM.Adversary F G₁ G₂ (List (F × F)))
    (h : ∀ ck vk, toKZGAdversary A' ck vk =ᵈ AGM.toFunctionBindingAdversary M ck vk)
    (roots : CPolynomial F → List F)
    (complete : ∀ p, p ≠ 0 → ∀ a, p.eval a = 0 → a ∈ roots p) :
    (functionalCommitmentOfSampler e g₁ g₂ n s).fixedClaimBindingAdvantage init impl chal' L A' ≤
      Pr{let b ← PairingDLog.experiment g₁ g₂ (AGM.reduction (n := n) g₂ roots id M)}[b = true]
        + 1 / (Fintype.card F : ℝ≥0∞) := by
  rw [fixedClaimBindingAdvantage_ofSampler_eq e g₁ g₂ hs]
  exact fixedClaimBindingAdvantage_le_agm e g₁ g₂ he init impl chal' A' M h roots complete

include he hs in
/-- `fixedClaimBindingAdvantage_le_agmFirst` for every trapdoor sampler whose values have the
distribution of `SDH.sampleTrapdoor`. -/
theorem fixedClaimBindingAdvantage_le_agmFirst_ofSampler
    (M : AGM.Adversary F G₁ G₂ (List (F × F)))
    (h : ∀ ck vk, toKZGAdversary A' ck vk =ᵈ AGM.toFunctionBindingAdversary M ck vk)
    (roots : CPolynomial F → List F)
    (complete : ∀ p, p ≠ 0 → ∀ a, p.eval a = 0 → a ∈ roots p) :
    (functionalCommitmentOfSampler e g₁ g₂ n s).fixedClaimBindingAdvantage init impl chal' L A' ≤
      Pr{let b ← PairingDLog.experiment g₁ g₂ (AGM.reductionFirst (n := n) g₂ roots id M)}[b = true]
        + 1 / (Fintype.card F : ℝ≥0∞) := by
  rw [fixedClaimBindingAdvantage_ofSampler_eq e g₁ g₂ hs]
  exact fixedClaimBindingAdvantage_le_agmFirst e g₁ g₂ he init impl chal' A' M h roots complete

include he hs in
/-- `fixedClaimBindingAdvantage_ofAGM_le_agm` for every trapdoor sampler whose values have the
distribution of `SDH.sampleTrapdoor`. -/
theorem fixedClaimBindingAdvantage_ofAGM_le_agm_ofSampler
    (M : AGM.Adversary F G₁ G₂ (List (F × F))) (roots : CPolynomial F → List F)
    (complete : ∀ p, p ≠ 0 → ∀ a, p.eval a = 0 → a ∈ roots p) :
    (functionalCommitmentOfSampler e g₁ g₂ n s).fixedClaimBindingAdvantage init impl chal' L
        (ofAGM L M) ≤
      Pr{let b ← (PairingDLog.experiment g₁ g₂
        (AGM.reduction (n := n) g₂ roots (padClaims L) M))}[b = true]
        + 1 / (Fintype.card F : ℝ≥0∞) := by
  rw [fixedClaimBindingAdvantage_ofSampler_eq e g₁ g₂ hs]
  exact fixedClaimBindingAdvantage_ofAGM_le_agm e g₁ g₂ he init impl chal' M roots complete

include he hs in
/-- `fixedClaimBindingAdvantage_ofAGM_le_agmFirst` for every trapdoor sampler whose values have
the distribution of `SDH.sampleTrapdoor`. -/
theorem fixedClaimBindingAdvantage_ofAGM_le_agmFirst_ofSampler
    (M : AGM.Adversary F G₁ G₂ (List (F × F))) (roots : CPolynomial F → List F)
    (complete : ∀ p, p ≠ 0 → ∀ a, p.eval a = 0 → a ∈ roots p) :
    (functionalCommitmentOfSampler e g₁ g₂ n s).fixedClaimBindingAdvantage init impl chal' L
        (ofAGM L M) ≤
      Pr{let b ← (PairingDLog.experiment g₁ g₂
        (AGM.reductionFirst (n := n) g₂ roots (padClaims L) M))}[b = true]
        + 1 / (Fintype.card F : ℝ≥0∞) := by
  rw [fixedClaimBindingAdvantage_ofSampler_eq e g₁ g₂ hs]
  exact fixedClaimBindingAdvantage_ofAGM_le_agmFirst e g₁ g₂ he init impl chal' M roots complete

include he hs in
/-- `fixedClaimBindingAdvantage_le_generic` for every trapdoor sampler whose values have the
distribution of `SDH.sampleTrapdoor`. -/
theorem fixedClaimBindingAdvantage_le_generic_ofSampler [DecidableEq G₁]
    (M : Generic.Adversary F (List (F × F)))
    (h : ∀ ck vk, toKZGAdversary A' ck vk =ᵈ M.toFunctionBindingAdversary e ck vk)
    (q : ℕ) (hq : IsQueryBoundP (M (Generic.input n)) (fun i => isGroupOp i = true) q) :
    (functionalCommitmentOfSampler e g₁ g₂ n s).fixedClaimBindingAdvantage init impl chal' L A' ≤
      (((n + 1) * (q + 2 * n + 3) * (q + 2 * n + 4) + 2 : ℕ) : ℝ≥0∞) / Fintype.card F := by
  rw [fixedClaimBindingAdvantage_ofSampler_eq e g₁ g₂ hs]
  exact fixedClaimBindingAdvantage_le_generic e g₁ g₂ he init impl chal' A' M h q hq

end OfSampler

end KZG
