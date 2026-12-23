/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dom Henderson, František Silváši, Julian Sutherland
-/
module

public import ArkLib.Data.Probability.Instances
public import ArkLib.ProofSystem.Whir.Spec.Interaction.Basic
public import ArkLib.ProofSystem.Whir.Spec.Shared.SumcheckRound

/-!
# WHIR: the languages of round-by-round soundness

`roundLanguage` and `language` are the sets of claims that are `δ`-close to the constrained
Reed–Solomon code, after some sumcheck rounds and between iterations. The four `*_challenge_spec`
theorems bound the probability that one verifier challenge moves a claim outside the language to a
claim inside it (Theorem 5.2 of [ACFY24]). They are stated on Mathlib polynomials and do not
depend on the scripts.

## Correspondence with [ACFY24]

* `sumcheck_challenge_spec`: Theorem 5.2, items 1 and 4 of its proof, and Claim 5.3.
* `outOfDomain_challenge_spec`: Theorem 5.2, item 2 of its proof, and Lemma 4.25.
* `shift_challenge_spec`: Theorem 5.2, item 3 of its proof, and Claim 5.4.
* `final_challenge_spec`: Theorem 5.2, item 5 of its proof.

## References

* [Arnon, G., Chiesa, A., Fenzi, G., and Yogev, E., *WHIR: Reed–Solomon Proximity Testing
    with Super-Fast Verification*][ACFY24]
-/

@[expose]
public section

namespace Whir

namespace Spec

open Interactive Interactive.Choreo Interaction OracleComp LinearMvExtension Polynomial MvPolynomial
open PFunctor FreeM
open scoped NNReal ENNReal

variable {F : Type} [Field F] [DecidableEq F]
  {log_order : ℕ}
  {num_vars degZ degX : ℕ}

section Projections

omit [DecidableEq F] in
/-- The statement of a claim after `k` sumcheck rounds. -/
abbrev roundStatement {k : ℕ}
    (x : SumcheckStatement F num_vars degZ degX k × (wordSlot F log_order).bundle.Data) :
    Statement F num_vars degZ degX :=
  x.1.1

omit [DecidableEq F] in
/-- The sumcheck challenges `α` of a claim after `k` sumcheck rounds. -/
abbrev roundChallenges {k : ℕ}
    (x : SumcheckStatement F num_vars degZ degX k × (wordSlot F log_order).bundle.Data) :
    Fin k → F :=
  x.1.2

omit [DecidableEq F] in
/-- The word `f` of a claim after `k` sumcheck rounds. -/
abbrev roundWord {k : ℕ}
    (x : SumcheckStatement F num_vars degZ degX k × (wordSlot F log_order).bundle.Data) :
    Fin (2 ^ log_order) → F :=
  x.2

omit [DecidableEq F] in
/-- The statement of a claim. -/
abbrev claimStatement
    (x : Statement F num_vars degZ degX × (wordSlot F log_order).bundle.Data) :
    Statement F num_vars degZ degX :=
  x.1

omit [DecidableEq F] in
/-- The word `f` of a claim. -/
abbrev claimWord
    (x : Statement F num_vars degZ degX × (wordSlot F log_order).bundle.Data) :
    Fin (2 ^ log_order) → F :=
  x.2

end Projections

section Definitions

/-- `Δ(Fold(f, α), CRS[F, L^(2^k), m - k, ŵ(Z, α, ·), σ]) ≤ δ`. -/
def roundLanguage
    (domain : Domain.SmoothCosetFftDomain log_order F)
    (δ : ℝ≥0)
    (k : ℕ) :
    Set (SumcheckStatement F num_vars degZ degX k × (wordSlot F log_order).bundle.Data) :=
  { x |
    δᵣ(
      ProximityGap.iteratedFoldWord domain (roundWord x) k (roundChallenges x),
      ReedSolomon.constrainedCode
        (domain.subdomain k)
        (num_vars - k)
        (Utils.foldWeight (roundStatement x).weightPolynomial.val (roundChallenges x))
        (roundStatement x).target
    ) ≤ δ }

/-- `Δ(f, CRS[F, L, m, ŵ, σ]) ≤ δ`. -/
def language
    (domain : Domain.SmoothCosetFftDomain log_order F)
    (δ : ℝ≥0) :
    Set (Statement F num_vars degZ degX × (wordSlot F log_order).bundle.Data) :=
  { x |
    δᵣ(claimWord x,
      ReedSolomon.constrainedCode domain num_vars (claimStatement x).weightPolynomial.val
        (claimStatement x).target) ≤ δ }

end Definitions

section Challenges

variable [Fintype F] [SampleableType F]

/-- Sumcheck challenge. Let the Reed–Solomon code on `L^(2^j)` be `(δ, ℓ)`-list decodable, and let
the code on `L^(2^(j+1))` have rate `ρ` with `δ < 1 - ρ` and mutual correlated agreement error at
most `err` at `δ`. Take a claim outside `roundLanguage` after `j` rounds and a round polynomial `h`.
With probability at most `sumcheckError F degZ degX ℓ err` over the challenge `a`, `h(0) + h(1)` is
the target and the claim after the round, with target `h(a)`, is in `roundLanguage`. -/
theorem sumcheck_challenge_spec
    (domain : Domain.SmoothCosetFftDomain log_order F)
    (j : ℕ)
    (δ ℓ err : ℝ≥0)
    (h_domain : num_vars ≤ log_order)
    (h_j : j < num_vars)
    (h_list : Code.IsListDecodable
      (ReedSolomon.code (domain.subdomain j : Fin (2 ^ (log_order - j)) ↪ F) (2 ^ (num_vars - j)) :
        Set (Fin (2 ^ (log_order - j)) → F)) δ ℓ)
    (h_mca : CoreDefinitions.mcaError (CoreDefinitions.univariatePowersGenerator F 1)
      (ReedSolomon.code (domain.subdomain (j + 1) : Fin (2 ^ (log_order - (j + 1))) ↪ F)
        (2 ^ (num_vars - (j + 1)))) δ ≤ err)
    (h_rate : δ < 1 - (LinearCode.rate
      (ReedSolomon.code (domain.subdomain (j + 1) : Fin (2 ^ (log_order - (j + 1))) ↪ F)
        (2 ^ (num_vars - (j + 1)))) : ℝ≥0))
    (statement : Statement F num_vars degZ degX)
    (α : Fin j → F)
    (f : Fin (2 ^ log_order) → F)
    (h : Polynomial.degreeLE F (degZ + degX : ℕ))
    (h_state : ((statement, α), f) ∉ roundLanguage domain δ j) :
    Pr{let a ← $ᵗ F}[
      h.val.eval 0 + h.val.eval 1 = statement.target ∧
      (({ statement with target := h.val.eval a }, Fin.snoc α a), f) ∈
        roundLanguage domain δ (j + 1)] ≤
      (sumcheckError F degZ degX ℓ err : ℝ≥0) := by
  have : Inhabited F := ⟨0⟩
  rw [← Domain.CosetFftDomain.subdomain_subdomain_one] at h_mca h_rate
  refine prEvent_uniformSample_le_of_mass _ _
    (le_trans (uniformMass_mono fun a h_a ↦ ?_)
      (sumcheckRound_mass (domain.subdomain j) (num_vars - j) δ ℓ err (by omega) (by omega)
        h_list h_mca h_rate (Utils.foldWeight statement.weightPolynomial.val α)
        (Utils.foldWeight_degreeOf_le statement.weightPolynomial.2 α) statement.target
        (ProximityGap.iteratedFoldWord domain f j α) h_state h))
  obtain ⟨h_sum, h_a⟩ := h_a
  refine ⟨h_sum, ?_⟩
  change δᵣ(ProximityGap.iteratedFoldWord domain f (j + 1) (Fin.snoc α a),
    ReedSolomon.constrainedCode (domain.subdomain (j + 1)) (num_vars - (j + 1))
      (Utils.foldWeight statement.weightPolynomial.val (Fin.snoc α a)) (h.val.eval a)) ≤ δ at h_a
  rw [ProximityGap.iteratedFoldWord_succ', ← foldWeight_foldWeight,
    ← Domain.CosetFftDomain.subdomain_subdomain_one] at h_a
  simp only [Fin.snoc_castSucc, Fin.snoc_last] at h_a
  exact h_a

/-- Out-of-domain sample. If the Reed–Solomon code of degree less than `2 ^ m` on `L` is
`(δ, ℓ)`-list decodable, then for every word `f` a uniform point `z` satisfies
`OodCollision domain m f δ z` with probability at most `outOfDomainError F m ℓ`. -/
theorem outOfDomain_challenge_spec
    (domain : Domain.SmoothCosetFftDomain log_order F)
    (m : ℕ)
    (δ ℓ : ℝ≥0)
    (h_domain : m ≤ log_order)
    (h_list : Code.IsListDecodable
      (ReedSolomon.code (domain : Fin (2 ^ log_order) ↪ F) (2 ^ m) :
        Set (Fin (2 ^ log_order) → F)) δ ℓ)
    (f : Fin (2 ^ log_order) → F) :
    Pr{let z ← $ᵗ F}[OodCollision domain m f δ z] ≤
      (outOfDomainError F m ℓ : ℝ≥0) := by
  have : Inhabited F := ⟨0⟩
  exact prEvent_uniformSample_le_of_mass _ _ (oodCollision_mass domain m δ ℓ h_domain h_list f)

/-- Shift queries and combination randomness. Let the Reed–Solomon code on `L'` be `(δ', ℓ)`-list
decodable. Take a claim outside `language domain δ` and a word `g` on `L'` without an `OodCollision`
at radius `δ'` at the out-of-domain point `z₀`. The claim on `g` with statement `nextStatement` is
in `roundLanguage domain' δ' 0` with probability at most `shiftError F t δ ℓ` over the `t` queries
and the combination randomness. -/
theorem shift_challenge_spec
    [NeZero degZ] [NeZero degX]
    (domain : Domain.SmoothCosetFftDomain log_order F)
    {log_order' : ℕ}
    (domain' : Domain.SmoothCosetFftDomain log_order' F)
    (t : ℕ)
    (δ δ' ℓ : ℝ≥0)
    (h_domain : num_vars ≤ log_order)
    (h_list : Code.IsListDecodable
      (ReedSolomon.code (domain' : Fin (2 ^ log_order') ↪ F) (2 ^ num_vars) :
        Set (Fin (2 ^ log_order') → F)) δ' ℓ)
    (statement : Statement F num_vars degZ degX)
    (f : Fin (2 ^ log_order) → F)
    (g : Fin (2 ^ log_order') → F)
    (z0 y0 : F)
    (h_state : (statement, f) ∉ language domain δ)
    (h_ood : ¬ OodCollision domain' num_vars g δ' z0) :
    Pr{let c ← $ᵗ ((Fin t → Fin (2 ^ log_order)) × F)}[
      ((nextStatement domain statement.weightPolynomial statement.target z0 y0 c.1 c.2
          (fun j ↦ f (c.1 j)),
        (Fin.elim0 : Fin 0 → F)), g) ∈
        roundLanguage domain' δ' 0] ≤
      (shiftError F t δ ℓ : ℝ≥0) := by
  have : Inhabited F := ⟨0⟩
  refine prEvent_uniformSample_le_of_mass _ _
    (le_trans (uniformMass_mono fun c h_c ↦ ?_)
      (shift_mass domain domain' t δ δ' ℓ h_domain h_list statement.weightPolynomial
        statement.target f g z0 y0 h_state h_ood))
  have h : δᵣ(g, ReedSolomon.constrainedCode (domain'.subdomain 0) num_vars
      (Utils.foldWeight (nextStatement domain statement.weightPolynomial statement.target z0 y0
        c.1 c.2 (fun j ↦ f (c.1 j))).weightPolynomial.val (Fin.elim0 : Fin 0 → F))
      (nextStatement domain statement.weightPolynomial statement.target z0 y0 c.1 c.2
        (fun j ↦ f (c.1 j))).target) ≤ δ' := h_c
  rwa [Utils.foldWeight_elim0, Domain.CosetFftDomain.subdomain_zero_eq_self] at h

omit [Fintype F] [SampleableType F] in
/-- Final queries. For a claim outside `language` and every final polynomial `f̂`, `finalCheck`
passes with probability at most `finalError` over the `t` queries. -/
theorem final_challenge_spec
    (domain : Domain.SmoothCosetFftDomain log_order F)
    (t : ℕ)
    (δ : ℝ≥0)
    (h_domain : num_vars ≤ log_order)
    (statement : Statement F num_vars degZ degX)
    (f : Fin (2 ^ log_order) → F)
    (f_hat : F⦃≤ 1⦄[X Fin num_vars])
    (h_state : (statement, f) ∉ language domain δ) :
    Pr{let rs ← $ᵗ (Fin t → Fin (2 ^ log_order))}[
      finalCheck domain statement.weightPolynomial statement.target f_hat rs
        (fun ℓ ↦ f (rs ℓ))] ≤
      (finalError t δ : ℝ≥0) :=
  prEvent_uniformSample_le_of_mass _ _
    (finalCheck_mass domain δ h_domain statement.weightPolynomial statement.target f f_hat h_state)

end Challenges

end Spec

end Whir

end
