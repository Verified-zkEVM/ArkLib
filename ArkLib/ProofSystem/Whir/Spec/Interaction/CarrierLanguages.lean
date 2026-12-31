/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Julian Sutherland
-/
module

public import ArkLib.ProofSystem.Whir.Spec.Interaction.Carrier
public import ArkLib.ProofSystem.Whir.Spec.Interaction.Languages

/-!
# WHIR: the languages of round-by-round soundness on carriers

`cRoundLanguage` and `cLanguage` are the preimages of `roundLanguage` and `language` under
`toSpec`. Every statement of the specification is the denotation of a carrier statement
(`CStatement.toSpec_surjective`), so the preimages leave out no claim. The three
`c*_challenge_spec` theorems are the bounds of `Languages.lean` stated on the carriers, with the
verifier's checks as the scripts compute them. The out-of-domain bound
`outOfDomain_challenge_spec` mentions only words and needs no carrier form.

## Correspondence with [ACFY24]

* `cSumcheck_challenge_spec`: Theorem 5.2, items 1 and 4 of its proof, and Claim 5.3.
* `cShift_challenge_spec`: Theorem 5.2, item 3 of its proof, and Claim 5.4.
* `cFinal_challenge_spec`: Theorem 5.2, item 5 of its proof.

## References

* [Arnon, G., Chiesa, A., Fenzi, G., and Yogev, E., *WHIR: Reed–Solomon Proximity Testing
    with Super-Fast Verification*][ACFY24]
-/

@[expose]
public section

namespace Whir

namespace Spec

open Interactive Interactive.Choreo Interaction OracleComp PFunctor FreeM
open scoped NNReal ENNReal
open Sumcheck.Impl.Representation (evaluate toMessage evaluate_eq)

variable {F : Type} [Field F] [DecidableEq F]
  {logOrder numVars degZ degX : ℕ}

/-- The claims on carriers after `k` sumcheck rounds whose denotation is in `roundLanguage`. -/
def cRoundLanguage (domain : Domain.SmoothCosetFftDomain logOrder F) (δ : ℝ≥0) (k : ℕ) :
    Set (CSumcheckStatement F numVars degZ degX k × (wordSlot F logOrder).bundle.Data) :=
  {x | ((x.1.1.toSpec, x.1.2), x.2) ∈ roundLanguage domain δ k}

/-- The claims on carriers whose denotation is in `language`. -/
def cLanguage (domain : Domain.SmoothCosetFftDomain logOrder F) (δ : ℝ≥0) :
    Set (CStatement F numVars degZ degX × (wordSlot F logOrder).bundle.Data) :=
  {x | (x.1.toSpec, x.2) ∈ language domain δ}

/-- Before the first sumcheck round the round language is the language: no challenge has been
sent, so the word and the weight are unfolded. -/
theorem mem_cRoundLanguage_zero_iff (domain : Domain.SmoothCosetFftDomain logOrder F) (δ : ℝ≥0)
    (statement : CStatement F numVars degZ degX) (α : Fin 0 → F)
    (f : (wordSlot F logOrder).bundle.Data) :
    ((statement, α), f) ∈ cRoundLanguage domain δ 0 ↔ (statement, f) ∈ cLanguage domain δ := by
  obtain rfl : α = Fin.elim0 := Subsingleton.elim _ _
  simp only [cRoundLanguage, cLanguage, roundLanguage, language, Set.mem_ofPred_eq, roundWord,
    roundChallenges, roundStatement, claimWord, claimStatement,
    ProximityGap.iteratedFoldWord_zero, Utils.foldWeight_elim0,
    Domain.CosetFftDomain.subdomain_zero_eq_self]
  exact Iff.rfl

section Challenges

variable [Fintype F] [SampleableType F]

/-- Sumcheck challenge on carriers: the bound of `sumcheck_challenge_spec` for `cRoundLanguage`. -/
theorem cSumcheck_challenge_spec
    (domain : Domain.SmoothCosetFftDomain logOrder F) (j : ℕ) (δ ℓ err : ℝ≥0)
    (h_domain : numVars ≤ logOrder) (h_j : j < numVars)
    (h_list : Code.IsListDecodable
      (ReedSolomon.code (domain.subdomain j : Fin (2 ^ (logOrder - j)) ↪ F) (2 ^ (numVars - j)) :
        Set (Fin (2 ^ (logOrder - j)) → F)) δ ℓ)
    (h_mca : CoreDefinitions.mcaError (CoreDefinitions.univariatePowersGenerator F 1)
      (ReedSolomon.code (domain.subdomain (j + 1) : Fin (2 ^ (logOrder - (j + 1))) ↪ F)
        (2 ^ (numVars - (j + 1)))) δ ≤ err)
    (h_rate : δ < 1 - (LinearCode.rate
      (ReedSolomon.code (domain.subdomain (j + 1) : Fin (2 ^ (logOrder - (j + 1))) ↪ F)
        (2 ^ (numVars - (j + 1)))) : ℝ≥0))
    (statement : CStatement F numVars degZ degX) (α : Fin j → F)
    (f : Fin (2 ^ logOrder) → F) (h : CRoundMessage F (degZ + degX))
    (h_state : ((statement, α), f) ∉ cRoundLanguage domain δ j) :
    Pr{let a ← $ᵗ F}[
      evaluate F (degZ + degX) h 0 + evaluate F (degZ + degX) h 1 = statement.target ∧
      (({ statement with target := evaluate F (degZ + degX) h a }, Fin.snoc α a), f) ∈
        cRoundLanguage domain δ (j + 1)] ≤
      (sumcheckError F degZ degX ℓ err : ℝ≥0) := by
  have h_spec := sumcheck_challenge_spec domain j δ ℓ err h_domain h_j h_list h_mca
    h_rate statement.toSpec α f (toMessage F (degZ + degX) h) h_state
  simp only [← evaluate_eq] at h_spec
  exact h_spec

/-- Shift queries and combination randomness on carriers: the bound of `shift_challenge_spec` for
`cLanguage`, `cRoundLanguage` and `cNextStatement`. -/
theorem cShift_challenge_spec [NeZero degZ] [NeZero degX]
    (domain : Domain.SmoothCosetFftDomain logOrder F) {logOrder' : ℕ}
    (domain' : Domain.SmoothCosetFftDomain logOrder' F) (t : ℕ) (δ δ' ℓ : ℝ≥0)
    (h_domain : numVars ≤ logOrder)
    (h_list : Code.IsListDecodable
      (ReedSolomon.code (domain' : Fin (2 ^ logOrder') ↪ F) (2 ^ numVars) :
        Set (Fin (2 ^ logOrder') → F)) δ' ℓ)
    (statement : CStatement F numVars degZ degX) (f : Fin (2 ^ logOrder) → F)
    (g : Fin (2 ^ logOrder') → F) (z0 y0 : F)
    (h_state : (statement, f) ∉ cLanguage domain δ)
    (h_ood : ¬ OodCollision domain' numVars g δ' z0) :
    Pr{let c ← $ᵗ ((Fin t → Fin (2 ^ logOrder)) × F)}[
      ((cNextStatement domain statement.weightPolynomial statement.target z0 y0 c.1 c.2
          (fun j ↦ f (c.1 j)),
        (Fin.elim0 : Fin 0 → F)), g) ∈
        cRoundLanguage domain' δ' 0] ≤
      (shiftError F t δ ℓ : ℝ≥0) := by
  simp only [cRoundLanguage, Set.mem_ofPred_eq, toSpec_cNextStatement]
  exact shift_challenge_spec domain domain' t δ δ' ℓ h_domain h_list statement.toSpec f g z0 y0
    h_state h_ood

omit [Fintype F] [SampleableType F] in
/-- Final queries on carriers: the bound of `final_challenge_spec` for `cLanguage` and
`cFinalCheck`. -/
theorem cFinal_challenge_spec (domain : Domain.SmoothCosetFftDomain logOrder F) (t : ℕ)
    (δ : ℝ≥0) (h_domain : numVars ≤ logOrder)
    (statement : CStatement F numVars degZ degX) (f : Fin (2 ^ logOrder) → F)
    (fHat : CMultilinear F numVars) (h_state : (statement, f) ∉ cLanguage domain δ) :
    Pr{let rs ← $ᵗ (Fin t → Fin (2 ^ logOrder))}[
      cFinalCheck domain statement.weightPolynomial statement.target fHat rs
        (fun ℓ ↦ f (rs ℓ))] ≤
      (finalError t δ : ℝ≥0) := by
  simp only [cFinalCheck_iff]
  exact final_challenge_spec domain t δ h_domain statement.toSpec f fHat.toSpec h_state

end Challenges

end Spec

end Whir

end
