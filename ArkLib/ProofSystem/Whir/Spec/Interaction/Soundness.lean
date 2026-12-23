/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dom Henderson, František Silváši, Julian Sutherland
-/
module

public import ArkLib.Data.Probability.Instances
public import ArkLib.Interactive.Choreo.Soundness
public import ArkLib.Interactive.Security.Implications.BadEvents
public import ArkLib.ProofSystem.Whir.Spec.Interaction.CarrierLanguages
public import ArkLib.ProofSystem.Whir.Spec.Interaction.Protocol

/-!
# WHIR: round-by-round soundness

Round-by-round soundness of the computable WHIR scripts. The languages are `cRoundLanguage` and
`cLanguage`, the preimages under `toSpec` of the languages of the specification, and the errors
are those of Theorem 5.2 of [ACFY24].

## Correspondence with [ACFY24]

* `sumcheckRound_rbrSoundness`: Theorem 5.2, items 1 and 4 of its proof.
* `codeSwitch_rbrSoundness`: Theorem 5.2, items 2 and 3 of its proof.
* `finalRound_rbrSoundness`: Theorem 5.2, item 5 of its proof.
* `whir_rbrSoundness`: Theorem 5.2.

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
open Sumcheck.Impl.Representation (evaluate toMessage evaluate_eq)

variable {F : Type} [Field F] [DecidableEq F]
  {log_order : ℕ}
  {num_vars degZ degX : ℕ}

section Verifier

/-- On the transcript `(h, a)`, sumcheck round `j` checks `h(0) + h(1) = σ` and outputs the target
`h(a)` and the challenges with `a` appended. -/
@[simp]
theorem eval_sumcheckRound {k : Fin (num_vars + 1)} (j : Fin k)
    (statement : CStatement F num_vars degZ degX) (α : Fin j → F)
    (f : Fin (2 ^ log_order) → F) (h : CRoundMessage F (degZ + degX)) (a : F) :
    (sumcheckRound (log_order := log_order) j (statement, α)).eval f ⟨h, a, ⟨⟩⟩ =
      ([⟨"sum", decide (evaluate F (degZ + degX) h 0 + evaluate F (degZ + degX) h 1 =
          statement.target)⟩],
        ({ statement with target := evaluate F (degZ + degX) h a }, Fin.snoc α a), f) :=
  rfl

/-- `foldOracle` makes no checks and outputs the claim on `Fold(f, α)`. -/
theorem eval_foldOracle (domain : Domain.SmoothCosetFftDomain log_order F)
    (k : Fin (num_vars + 1)) (h_domain : num_vars ≤ log_order)
    (statement : CStatement F num_vars degZ degX) (α : Fin k → F)
    (f : Fin (2 ^ log_order) → F) :
    (foldOracle domain k h_domain (statement, α)).eval f ⟨⟩ =
      ([], ⟨statement.target, statement.weightPolynomial.fold α⟩,
        ProximityGap.iteratedFoldWord domain f k α) := by
  rw [← foldAtPointRec_eq_iteratedFoldWord domain f α (by omega)]
  rfl

/-- On the transcript `(g, z₀, y₀, c)`, the code switch makes no checks and outputs
`cNextStatement` with the values of `f` at the shift queries, and the word `g`. -/
theorem eval_codeSwitch [NeZero degZ] [NeZero degX]
    (domain : Domain.SmoothCosetFftDomain log_order F) {log_order' : ℕ}
    (domain' : Domain.SmoothCosetFftDomain log_order' F) (t : ℕ)
    (statement : CStatement F num_vars degZ degX) (f : Fin (2 ^ log_order) → F)
    (g : Fin (2 ^ log_order') → F) (z0 y0 : F) (c : (Fin t → Fin (2 ^ log_order)) × F) :
    (codeSwitch domain domain' t statement).eval f ⟨g, z0, y0, c, ⟨⟩⟩ =
      ([],
        (cNextStatement domain statement.weightPolynomial statement.target z0 y0 c.1 c.2
          (fun j ↦ f (c.1 j)), Fin.elim0),
        g) := by
  simp only [codeSwitch, withInputOracles, Choreo.eval, VerifierComp.eval_monadBind,
    VerifierComp.eval_monadPure, List.append_nil]
  rw [VerifierComp.eval_ofFn_of_checks_eq_nil _ _ _ fun _ ↦ rfl]
  rfl

/-- On the transcript `(f̂, rs)`, the final round makes the one check `cFinalCheck` on the values
of `f` at the final queries. -/
theorem eval_finalRound (domain : Domain.SmoothCosetFftDomain log_order F) (t : ℕ)
    (statement : CStatement F num_vars degZ degX) (f : Fin (2 ^ log_order) → F)
    (f_hat : CMultilinear F num_vars) (rs : Fin t → Fin (2 ^ log_order)) :
    ((finalRound domain t statement).eval f ⟨f_hat, rs, ⟨⟩⟩).1 =
      [⟨"final", decide (cFinalCheck domain statement.weightPolynomial statement.target f_hat rs
        (fun ℓ ↦ f (rs ℓ)))⟩] := by
  simp only [finalRound, withInputOracles, Choreo.eval, VerifierComp.eval_monadBind,
    VerifierComp.eval_monadPure, List.append_nil]
  rw [VerifierComp.eval_ofFn_of_checks_eq_nil _ _ _ fun _ ↦ rfl]
  rfl

end Verifier

section Rounds

variable [Fintype F] [SampleableType F]

/-- The errors of the code switch: `ε^out` at the out-of-domain sample and `ε^shift` at the shift
queries. -/
noncomputable def codeSwitchError (log_order log_order' t m : ℕ) (δ ℓ : ℝ≥0) :
    ChallengeNode oracleRoles (codeSwitchProtocolSpec F log_order log_order' t) → ℝ≥0∞
  | ⟨.inr ⟨_, .inl _⟩, _⟩ => (outOfDomainError F m ℓ : ℝ≥0)
  | _ => (shiftError F t δ ℓ : ℝ≥0)

/-- Round-by-round soundness of sumcheck round `j`. -/
theorem sumcheckRound_rbrSoundness
    (domain : Domain.SmoothCosetFftDomain log_order F)
    {k : Fin (num_vars + 1)} (j : Fin k) (δ ℓ err : ℝ≥0)
    (h_domain : num_vars ≤ log_order)
    (h_list : Code.IsListDecodable
      (ReedSolomon.code (domain.subdomain j : Fin (2 ^ (log_order - j)) ↪ F) (2 ^ (num_vars - j)) :
        Set (Fin (2 ^ (log_order - j)) → F)) δ ℓ)
    (h_mca : CoreDefinitions.mcaError (CoreDefinitions.univariatePowersGenerator F 1)
      (ReedSolomon.code (domain.subdomain (j + 1) : Fin (2 ^ (log_order - (j + 1))) ↪ F)
        (2 ^ (num_vars - (j + 1)))) δ ≤ err)
    (h_rate : δ < 1 - (LinearCode.rate
      (ReedSolomon.code (domain.subdomain (j + 1) : Fin (2 ^ (log_order - (j + 1))) ↪ F)
        (2 ^ (num_vars - (j + 1)))) : ℝ≥0)) :
    (oracleVerifier
      (sumcheckRound (degZ := degZ) (degX := degX) (log_order := log_order) j)).rbrSoundness
      (cRoundLanguage domain δ j) (cRoundLanguage domain δ (j + 1))
      (fun _ ↦ (sumcheckError F degZ degX ℓ err : ℝ≥0)) := by
  refine oracleVerifier_rbrSoundnessUsing_of_badEvents _ _ _ _ _
    (fun x ↦ .message fun h ↦ .oracleChallenge
      (fun a ↦ evaluate F (degZ + degX) h 0 + evaluate F (degZ + degX) h 1 = x.1.1.target ∧
        (({ x.1.1 with target := evaluate F (degZ + degX) h a }, Fin.snoc x.1.2 a), x.2) ∈
          cRoundLanguage domain δ (j + 1))
      fun _ ↦ .done)
    (fun x h_x ↦ by
      intro h
      exact ⟨cSumcheck_challenge_spec domain j δ ℓ err h_domain (by omega) h_list h_mca h_rate
        x.1.1 x.1.2 x.2 h h_x, fun _ _ ↦ trivial⟩)
    fun x _ tr h_checks h_out ↦ ?_
  obtain ⟨⟨statement, α⟩, f⟩ := x
  obtain ⟨h, a, ⟨⟩⟩ := tr
  rw [eval_sumcheckRound] at h_checks h_out
  exact Or.inl ⟨by simpa using h_checks _ List.mem_cons_self, h_out⟩

omit [Fintype F] [SampleableType F] in
/-- Round-by-round soundness of `foldOracle`, which has no challenge. -/
theorem foldOracle_rbrSoundness (domain : Domain.SmoothCosetFftDomain log_order F)
    (k : Fin (num_vars + 1)) (δ : ℝ≥0) (h_domain : num_vars ≤ log_order) :
    (oracleVerifier (foldOracle (degZ := degZ) (degX := degX) domain k h_domain)).rbrSoundness
      (cRoundLanguage domain δ k) (cLanguage (domain.subdomain k) δ)
      (fun _ ↦ 0) := by
  refine oracleVerifier_rbrSoundnessUsing_of_badEvents _ _ _ _ _ (fun _ ↦ .done)
    (fun _ _ ↦ trivial) fun x h_x tr _ h_out ↦ h_x ?_
  obtain ⟨⟨statement, α⟩, f⟩ := x
  obtain ⟨⟩ := tr
  rw [eval_foldOracle domain k h_domain] at h_out
  change (_, _) ∈ language (domain.subdomain k) δ at h_out
  simp only [CStatement.toSpec, CWeightPolynomial.toSpec_fold] at h_out
  exact h_out

/-- Round-by-round soundness of the code switch. -/
theorem codeSwitch_rbrSoundness [NeZero degZ] [NeZero degX]
    (domain : Domain.SmoothCosetFftDomain log_order F) {log_order' : ℕ}
    (domain' : Domain.SmoothCosetFftDomain log_order' F) (t : ℕ) (δ δ' ℓ : ℝ≥0)
    (h_domain : num_vars ≤ log_order) (h_domain' : num_vars ≤ log_order')
    (h_list : Code.IsListDecodable
      (ReedSolomon.code (domain' : Fin (2 ^ log_order') ↪ F) (2 ^ num_vars) :
        Set (Fin (2 ^ log_order') → F)) δ' ℓ) :
    (oracleVerifier
      (codeSwitch (num_vars := num_vars) (degZ := degZ) (degX := degX) domain domain'
        t)).rbrSoundness
      (cLanguage domain δ) (cRoundLanguage domain' δ' 0)
      (codeSwitchError log_order log_order' t num_vars δ ℓ) := by
  refine oracleVerifier_rbrSoundnessUsing_of_badEvents _ _ _ _ _
    (fun x ↦ .oracle fun g ↦ .oracleChallenge
      (fun z0 ↦ OodCollision domain' num_vars g δ' z0)
      fun z0 ↦ .message fun y0 ↦ .oracleChallenge
        (fun c ↦
          ((cNextStatement domain x.1.weightPolynomial x.1.target
              z0 y0 c.1 c.2 (fun j ↦ x.2 (c.1 j)),
            (Fin.elim0 : Fin 0 → F)), g) ∈ cRoundLanguage domain' δ' 0)
        fun _ ↦ .done)
    (fun x h_x ↦ by
      intro g
      refine ⟨outOfDomain_challenge_spec domain' num_vars δ' ℓ h_domain' h_list g,
        fun z0 h_ood ↦ ?_⟩
      intro y0
      exact ⟨cShift_challenge_spec domain domain' t δ δ' ℓ h_domain h_list x.1 x.2 g z0 y0 h_x
        h_ood, fun _ _ ↦ trivial⟩)
    fun x _ tr _ h_out ↦ ?_
  obtain ⟨statement, f⟩ := x
  obtain ⟨g, z0, y0, c, ⟨⟩⟩ := tr
  rw [eval_codeSwitch domain domain' t] at h_out
  exact Or.inr (Or.inl h_out)

omit [Fintype F] [SampleableType F] in
/-- Round-by-round soundness of the final round. -/
theorem finalRound_rbrSoundness (domain : Domain.SmoothCosetFftDomain log_order F) (t : ℕ)
    (δ : ℝ≥0) (h_domain : num_vars ≤ log_order) :
    (oracleVerifier
      (finalRound (num_vars := num_vars) (degZ := degZ) (degX := degX) domain t)).rbrSoundness
      (cLanguage domain δ) Set.univ
      (fun _ ↦ (finalError t δ : ℝ≥0)) := by
  refine oracleVerifier_rbrSoundnessUsing_of_badEvents _ _ _ _ _
    (fun x ↦ .message fun f_hat ↦ .oracleChallenge
      (fun rs ↦ cFinalCheck domain x.1.weightPolynomial x.1.target
        f_hat rs (fun ℓ ↦ x.2 (rs ℓ)))
      fun _ ↦ .done)
    (fun x h_x ↦ by
      intro f_hat
      exact ⟨cFinal_challenge_spec domain t δ h_domain x.1 x.2 f_hat h_x, fun _ _ ↦ trivial⟩)
    fun x _ tr h_checks _ ↦ ?_
  obtain ⟨statement, f⟩ := x
  obtain ⟨f_hat, rs, ⟨⟩⟩ := tr
  rw [eval_finalRound domain t] at h_checks
  exact Or.inl (by simpa using h_checks _ List.mem_cons_self)

end Rounds

section Protocol

variable [Fintype F] [SampleableType F]

variable (F degZ degX) in
/-- The errors of a WHIR iteration. -/
noncomputable def iterationError (log_order log_order' k t m : ℕ) (δ ℓ err ℓ' : ℝ≥0) :
    ChallengeNode oracleRoles (iterationProtocolSpec F log_order degZ degX log_order' k t) →
      ℝ≥0∞ :=
  repeatNodes (M := fun _ ↦ ℝ≥0∞) k _ (fun _ _ ↦ (sumcheckError F degZ degX ℓ err : ℝ≥0))
    (codeSwitchError (log_order - k) log_order' t m δ ℓ')

variable (F degZ degX) in
/-- The errors of the last WHIR iteration. -/
noncomputable def lastIterationError (log_order m k t : ℕ) (δ ℓ err : ℝ≥0) :
    ChallengeNode oracleRoles (lastIterationProtocolSpec F log_order degZ degX m k t) → ℝ≥0∞ :=
  repeatNodes (M := fun _ ↦ ℝ≥0∞) k _ (fun _ _ ↦ (sumcheckError F degZ degX ℓ err : ℝ≥0))
    (fun _ ↦ (finalError t δ : ℝ≥0))

variable (degZ degX) in
/-- The errors of WHIR. -/
noncomputable def whirError (params : FoldingParams num_vars) (domains : Domains F params)
    (δ ℓ err : ℕ → ℝ≥0) :
    ChallengeNode oracleRoles (whirProtocolSpec degZ degX params domains) → ℝ≥0∞ :=
  repeatNodes (M := fun _ ↦ ℝ≥0∞) params.num_whir_rounds _
    (fun i ↦
      iterationError F degZ degX (domains.log_order i) (domains.log_order (i + 1))
        (params.num_sumcheck_rounds i) (params.num_queries i)
        (numVarsRec num_vars params.num_sumcheck_rounds (i + 1))
        (δ i) (ℓ i) (err i) (ℓ (i + 1)))
    (lastIterationError F degZ degX
      (domains.log_order params.num_whir_rounds)
      (numVarsRec num_vars params.num_sumcheck_rounds params.num_whir_rounds)
      (params.num_sumcheck_rounds params.num_whir_rounds)
      (params.num_queries params.num_whir_rounds)
      (δ params.num_whir_rounds) (ℓ params.num_whir_rounds) (err params.num_whir_rounds))

/-- Round-by-round soundness of a WHIR iteration. -/
theorem iteration_rbrSoundness [NeZero degZ] [NeZero degX]
    (domain : Domain.SmoothCosetFftDomain log_order F) {log_order' : ℕ}
    (domain' : Domain.SmoothCosetFftDomain log_order' F) (k : Fin (num_vars + 1)) (t : ℕ)
    (δ δ' ℓ ℓ' err : ℝ≥0)
    (h_domain : num_vars ≤ log_order) (h_domain' : num_vars - k ≤ log_order')
    (h_list : ∀ j : Fin k, Code.IsListDecodable
      (ReedSolomon.code (domain.subdomain j : Fin (2 ^ (log_order - j)) ↪ F) (2 ^ (num_vars - j)) :
        Set (Fin (2 ^ (log_order - j)) → F)) δ ℓ)
    (h_mca : ∀ j : Fin k, CoreDefinitions.mcaError (CoreDefinitions.univariatePowersGenerator F 1)
      (ReedSolomon.code (domain.subdomain (j + 1) : Fin (2 ^ (log_order - (j + 1))) ↪ F)
        (2 ^ (num_vars - (j + 1)))) δ ≤ err)
    (h_rate : ∀ j : Fin k, δ < 1 - (LinearCode.rate
      (ReedSolomon.code (domain.subdomain (j + 1) : Fin (2 ^ (log_order - (j + 1))) ↪ F)
        (2 ^ (num_vars - (j + 1)))) : ℝ≥0))
    (h_list' : Code.IsListDecodable
      (ReedSolomon.code (domain' : Fin (2 ^ log_order') ↪ F) (2 ^ (num_vars - k)) :
        Set (Fin (2 ^ log_order') → F)) δ' ℓ') :
    (oracleVerifier
      (iteration (degZ := degZ) (degX := degX) domain domain' k t h_domain)).rbrSoundness
      (cRoundLanguage domain δ 0) (cRoundLanguage domain' δ' 0)
      (iterationError F degZ degX log_order log_order' k t (num_vars - k) δ ℓ err ℓ') :=
  rbrSoundness_repeatUp
    (T := fun j ↦ CSumcheckStatement F num_vars degZ degX j)
    (B := fun _ ↦ (wordSlot F log_order).bundle)
    (W := fun _ ↦ CMultilinear F num_vars)
    (p := fun _ ↦ sumcheckProtocolSpec F degZ degX)
    k (fun j x ↦ sumcheckRound j x)
    (fun x ↦ (foldOracle domain k h_domain x).bind fun y ↦
      codeSwitch (domain.subdomain k) domain' t y)
    (cRoundLanguage domain δ) (fun _ _ ↦ (sumcheckError F degZ degX ℓ err : ℝ≥0))
    (εTail := codeSwitchError (log_order - k) log_order' t (num_vars - k) δ ℓ')
    (fun j ↦ sumcheckRound_rbrSoundness domain j δ ℓ err h_domain (h_list j) (h_mca j)
      (h_rate j))
    (rbrSoundnessUsing_bind _ _ (foldOracle_rbrSoundness domain k δ h_domain)
      (codeSwitch_rbrSoundness (domain.subdomain k) domain' t δ δ' ℓ' (by omega) h_domain'
        h_list'))

/-- Round-by-round soundness of the last WHIR iteration. -/
theorem lastIteration_rbrSoundness (domain : Domain.SmoothCosetFftDomain log_order F)
    (k : Fin (num_vars + 1)) (t : ℕ) (δ ℓ err : ℝ≥0) (h_domain : num_vars ≤ log_order)
    (h_list : ∀ j : Fin k, Code.IsListDecodable
      (ReedSolomon.code (domain.subdomain j : Fin (2 ^ (log_order - j)) ↪ F) (2 ^ (num_vars - j)) :
        Set (Fin (2 ^ (log_order - j)) → F)) δ ℓ)
    (h_mca : ∀ j : Fin k, CoreDefinitions.mcaError (CoreDefinitions.univariatePowersGenerator F 1)
      (ReedSolomon.code (domain.subdomain (j + 1) : Fin (2 ^ (log_order - (j + 1))) ↪ F)
        (2 ^ (num_vars - (j + 1)))) δ ≤ err)
    (h_rate : ∀ j : Fin k, δ < 1 - (LinearCode.rate
      (ReedSolomon.code (domain.subdomain (j + 1) : Fin (2 ^ (log_order - (j + 1))) ↪ F)
        (2 ^ (num_vars - (j + 1)))) : ℝ≥0)) :
    (oracleVerifier (lastIteration (degZ := degZ) (degX := degX) domain k t h_domain)).rbrSoundness
      (cRoundLanguage domain δ 0) Set.univ
      (lastIterationError F degZ degX log_order num_vars k t δ ℓ err) :=
  rbrSoundness_repeatUp
    (T := fun j ↦ CSumcheckStatement F num_vars degZ degX j)
    (B := fun _ ↦ (wordSlot F log_order).bundle)
    (W := fun _ ↦ CMultilinear F num_vars)
    (p := fun _ ↦ sumcheckProtocolSpec F degZ degX)
    k (fun j x ↦ sumcheckRound j x)
    (fun x ↦ (foldOracle domain k h_domain x).bind fun y ↦ finalRound (domain.subdomain k) t y)
    (cRoundLanguage domain δ) (fun _ _ ↦ (sumcheckError F degZ degX ℓ err : ℝ≥0))
    (εTail := fun _ ↦ (finalError t δ : ℝ≥0))
    (fun j ↦ sumcheckRound_rbrSoundness domain j δ ℓ err h_domain (h_list j) (h_mca j)
      (h_rate j))
    (rbrSoundnessUsing_bind _ _ (foldOracle_rbrSoundness domain k δ h_domain)
      (finalRound_rbrSoundness (domain.subdomain k) t δ (by omega)))

/-- Round-by-round soundness of WHIR. The script is computable, and the languages are the preimages
under `toSpec` of the languages of the specification. -/
theorem whir_rbrSoundness [NeZero degZ] [NeZero degX]
    (params : FoldingParams num_vars) (domains : Domains F params) (δ ℓ err : ℕ → ℝ≥0)
    (h_list : ∀ i ≤ params.num_whir_rounds, ∀ j < params.num_sumcheck_rounds i,
      Code.IsListDecodable
        (ReedSolomon.code
          ((domains.domain i).subdomain j : Fin (2 ^ (domains.log_order i - j)) ↪ F)
          (2 ^ (numVarsRec num_vars params.num_sumcheck_rounds i - j)) :
          Set (Fin (2 ^ (domains.log_order i - j)) → F))
        (δ i) (ℓ i))
    (h_mca : ∀ i ≤ params.num_whir_rounds, ∀ j < params.num_sumcheck_rounds i,
      CoreDefinitions.mcaError (CoreDefinitions.univariatePowersGenerator F 1)
        (ReedSolomon.code
          ((domains.domain i).subdomain (j + 1) :
            Fin (2 ^ (domains.log_order i - (j + 1))) ↪ F)
          (2 ^ (numVarsRec num_vars params.num_sumcheck_rounds i - (j + 1))))
        (δ i) ≤ err i)
    (h_rate : ∀ i ≤ params.num_whir_rounds, ∀ j < params.num_sumcheck_rounds i,
      δ i < 1 - (LinearCode.rate
        (ReedSolomon.code
          ((domains.domain i).subdomain (j + 1) :
            Fin (2 ^ (domains.log_order i - (j + 1))) ↪ F)
          (2 ^ (numVarsRec num_vars params.num_sumcheck_rounds i - (j + 1)))) : ℝ≥0))
    (h_list' : ∀ i < params.num_whir_rounds,
      Code.IsListDecodable
        (ReedSolomon.code
          (domains.domain (i + 1) : Fin (2 ^ domains.log_order (i + 1)) ↪ F)
          (2 ^ numVarsRec num_vars params.num_sumcheck_rounds (i + 1)) :
          Set (Fin (2 ^ domains.log_order (i + 1)) → F))
        (δ (i + 1)) (ℓ (i + 1))) :
    (oracleVerifier (whir (degZ := degZ) (degX := degX) params domains)).rbrSoundness
      (cRoundLanguage (domains.domain 0) (δ 0) 0) Set.univ
      (whirError degZ degX params domains δ ℓ err) :=
  rbrSoundness_repeatUp
    (T := fun i ↦
      CSumcheckStatement F (numVarsRec num_vars params.num_sumcheck_rounds i) degZ degX 0)
    (B := fun i ↦ (wordSlot F (domains.log_order i)).bundle)
    (W := fun i ↦ CMultilinear F (numVarsRec num_vars params.num_sumcheck_rounds i))
    (p := fun i ↦
      iterationProtocolSpec F (domains.log_order i) degZ degX (domains.log_order (i + 1))
        (params.num_sumcheck_rounds i) (params.num_queries i))
    params.num_whir_rounds
    (fun i x ↦
      iteration (domains.domain i) (domains.domain (i + 1))
        ⟨params.num_sumcheck_rounds i, params.num_sumcheck_rounds_lt (round := i.castSucc)⟩
        (params.num_queries i) (domains.numVarsRec_le i) x)
    (fun x ↦
      lastIteration (domains.domain params.num_whir_rounds)
        ⟨params.num_sumcheck_rounds params.num_whir_rounds,
          params.num_sumcheck_rounds_lt (round := Fin.last _)⟩
        (params.num_queries params.num_whir_rounds) (domains.numVarsRec_le _) x)
    (fun i ↦ cRoundLanguage (domains.domain i) (δ i) 0)
    (fun i ↦
      iterationError F degZ degX (domains.log_order i) (domains.log_order (i + 1))
        (params.num_sumcheck_rounds i) (params.num_queries i)
        (numVarsRec num_vars params.num_sumcheck_rounds (i + 1))
        (δ i) (ℓ i) (err i) (ℓ (i + 1)))
    (fun i ↦
      iteration_rbrSoundness (domains.domain i) (domains.domain (i + 1))
        ⟨params.num_sumcheck_rounds i, params.num_sumcheck_rounds_lt (round := i.castSucc)⟩
        (params.num_queries i) (δ i) (δ (i + 1)) (ℓ i) (ℓ (i + 1)) (err i)
        (domains.numVarsRec_le i) (domains.numVarsRec_le (i + 1))
        (fun j ↦ h_list i i.isLt.le j j.isLt) (fun j ↦ h_mca i i.isLt.le j j.isLt)
        (fun j ↦ h_rate i i.isLt.le j j.isLt)
        (h_list' i i.isLt))
    (lastIteration_rbrSoundness
      (domains.domain params.num_whir_rounds)
      ⟨params.num_sumcheck_rounds params.num_whir_rounds,
        params.num_sumcheck_rounds_lt (round := Fin.last _)⟩
      (params.num_queries params.num_whir_rounds)
      (δ params.num_whir_rounds) (ℓ params.num_whir_rounds) (err params.num_whir_rounds)
      (domains.numVarsRec_le _)
      (fun j ↦ h_list _ le_rfl j j.isLt) (fun j ↦ h_mca _ le_rfl j j.isLt)
      (fun j ↦ h_rate _ le_rfl j j.isLt))

end Protocol

end Spec

end Whir

end
