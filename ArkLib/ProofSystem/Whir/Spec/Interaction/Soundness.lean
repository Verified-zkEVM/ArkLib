/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dom Henderson, František Silváši, Julian Sutherland
-/
module

public import ArkLib.Data.Probability.Instances
public import ArkLib.Interactive.Choreo.Soundness
public import ArkLib.Interactive.Security.Implications.BadEvents
public import ArkLib.ProofSystem.Whir.Spec.Interaction.Protocol
public import ArkLib.ProofSystem.Whir.Spec.Shared.Soundness

/-! # WHIR: round-by-round soundness -/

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

section Definitions

/-- `Δ(Fold(f, α), CRS[F, L^(2^k), m - k, ŵ(Z, α, ·), σ]) ≤ δ`. -/
def roundLanguage
    (domain : Domain.SmoothCosetFftDomain log_order F)
    (δ : ℝ≥0)
    (k : ℕ) :
    Set (SumcheckStatement F num_vars degZ degX k × (wordSlot F log_order).bundle.Data) :=
  { x |
    δᵣ(
      ProximityGap.iteratedFoldWord domain x.2 k x.1.2,
      ReedSolomon.constrainedCode
        (domain.subdomain k)
        (num_vars - k)
        (Utils.foldWeight x.1.1.weightPolynomial.val x.1.2)
        x.1.1.target
    ) ≤ δ }

end Definitions

section Challenges

variable [Fintype F] [SampleableType F]

/-- Sumcheck challenge (Theorem 5.2 items 1 and 4, Claim 5.3 of [ACFY24b]). -/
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
  sorry

omit [DecidableEq F] in
/-- Out-of-domain sample (Theorem 5.2 item 2, Lemma 4.25 of [ACFY24b]). -/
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
  sorry

/-- Shift queries and combination randomness (Theorem 5.2 item 3, Claim 5.4 of [ACFY24b]). -/
theorem shift_challenge_spec
    [NeZero degZ] [NeZero degX]
    (domain : Domain.SmoothCosetFftDomain log_order F)
    (k : Fin (num_vars + 1))
    (t : ℕ)
    (δ δ' ℓ : ℝ≥0)
    (h_domain : num_vars ≤ log_order)
    (h_list : Code.IsListDecodable
      (ReedSolomon.code (domain.subdomain k : Fin (2 ^ (log_order - k)) ↪ F) (2 ^ (num_vars - k)) :
        Set (Fin (2 ^ (log_order - k)) → F)) δ' ℓ)
    (statement : Statement F num_vars degZ degX)
    (α : Fin k → F)
    (f : Fin (2 ^ log_order) → F)
    (g : Fin (2 ^ (log_order - k)) → F)
    (z0 y0 : F)
    (h_state : ((statement, α), f) ∉ roundLanguage domain δ k)
    (h_ood : ¬ OodCollision (domain.subdomain k) (num_vars - k) g δ' z0) :
    Pr{let c ← $ᵗ ((Fin t → Fin (2 ^ (log_order - k))) × F)}[
      ((nextStatement domain k statement statement.target α z0 y0 c.1 c.2
          (fun j ↦ ProximityGap.iteratedFoldWord domain f k α (c.1 j)),
        (Fin.elim0 : Fin 0 → F)), g) ∈
        roundLanguage (domain.subdomain k) δ' 0] ≤
      (shiftError F t δ ℓ : ℝ≥0) := by
  sorry

omit [Fintype F] in
/-- Final queries (Theorem 5.2 item 5 of [ACFY24b]). -/
theorem final_challenge_spec
    (domain : Domain.SmoothCosetFftDomain log_order F)
    (k : Fin (num_vars + 1))
    (t : ℕ)
    (δ : ℝ≥0)
    (h_domain : num_vars ≤ log_order)
    (statement : Statement F num_vars degZ degX)
    (α : Fin k → F)
    (f : Fin (2 ^ log_order) → F)
    (f_hat : F⦃≤ 1⦄[X Fin (num_vars - k)])
    (h_state : ((statement, α), f) ∉ roundLanguage domain δ k) :
    Pr{let rs ← $ᵗ (Fin t → Fin (2 ^ (log_order - k)))}[
      finalCheck domain k statement statement.target α f_hat rs
        (fun ℓ ↦ ProximityGap.iteratedFoldWord domain f k α (rs ℓ))] ≤
      (finalError t δ : ℝ≥0) := by
  sorry

end Challenges

section Verifier

omit [DecidableEq F] in
/-- `foldAtPoint` over verifier computations with no checks is the pure fold. -/
theorem eval_foldAtPoint
    {c : OracleScope}
    (domain : Domain.SmoothCosetFftDomain log_order F)
    (g : Fin (2 ^ log_order) → VerifierComp c F)
    (w : Fin (2 ^ log_order) → F)
    (d : c.bundle.Data)
    (h_g : ∀ i, (g i).eval d = ([], w i))
    (a : F)
    (j : Fin (2 ^ (log_order - 1))) :
    (foldAtPoint domain g a j).eval d = ([], foldAtPoint (m := Id) domain w a j) := by
  simp only [foldAtPoint, VerifierComp.eval_monadBind, h_g, VerifierComp.eval_monadPure,
    List.append_nil]
  rfl

omit [DecidableEq F] in
/-- `foldAtPointRec` over verifier computations with no checks is the pure fold. -/
theorem eval_foldAtPointRec
    {c : OracleScope}
    (domain : Domain.SmoothCosetFftDomain log_order F)
    (g : Fin (2 ^ log_order) → VerifierComp c F)
    (w : Fin (2 ^ log_order) → F)
    (d : c.bundle.Data)
    (h_g : ∀ i, (g i).eval d = ([], w i))
    {k : ℕ}
    (α : Fin k → F)
    (j : Fin (2 ^ (log_order - k))) :
    (foldAtPointRec domain g α j).eval d = ([], foldAtPointRec (m := Id) domain w α j) := by
  induction k with
  | zero => exact h_g j
  | succ k ih =>
    exact eval_foldAtPoint (domain.subdomain k) _ _ d (fun i ↦ ih (Fin.init α) i) _ _

/-- `readFold` makes no checks and returns `Fold(f, α)` at the points `zs`. -/
theorem eval_readFold
    {c₀ c : OracleScope} [inst : PrefixOf c₀ c]
    (domain : Domain.SmoothCosetFftDomain log_order F)
    (f : OracleHandle c₀ (wordSlot F log_order))
    {k : ℕ}
    (h_domain : k ≤ log_order)
    (α : Fin k → F)
    {t : ℕ}
    (zs : Fin t → Fin (2 ^ (log_order - k)))
    (d : c.bundle.Data) :
    (readFold domain f α zs : VerifierComp c (Fin t → F)).eval d =
      ([], fun j ↦ ProximityGap.iteratedFoldWord domain (f.f (inst.map.f d)) k α (zs j)) := by
  have h_eval (j : Fin t) :=
    eval_foldAtPointRec domain (fun i ↦ VerifierComp.query f i) (f.f (inst.map.f d)) d
      (fun _ ↦ rfl) α (zs j)
  rw [readFold, VerifierComp.eval_ofFn_of_checks_eq_nil d _ _ fun j ↦ by rw [h_eval]]
  simp only [h_eval, foldAtPointRec_eq_iteratedFoldWord domain _ α h_domain]

/-- On the transcript `(h, a)`, sumcheck round `j` checks `h(0) + h(1) = σ` and outputs the target
`h(a)` and the challenges with `a` appended. -/
@[simp]
theorem eval_sumcheckRound
    {k : Fin (num_vars + 1)}
    (j : Fin k)
    (statement : Statement F num_vars degZ degX)
    (α : Fin j → F)
    (f : Fin (2 ^ log_order) → F)
    (h : Polynomial.degreeLE F (degZ + degX : ℕ))
    (a : F) :
    (sumcheckRound (log_order := log_order) j (statement, α)).eval f ⟨h, a, ⟨⟩⟩ =
      ([⟨"sum", decide (h.val.eval 0 + h.val.eval 1 = statement.target)⟩],
        ({ statement with target := h.val.eval a }, Fin.snoc α a), f) :=
  rfl

/-- On the transcript `(g, z₀, y₀, c)`, the fold round makes no checks and outputs `nextStatement`
with the values of `Fold(f, α)` at the shift queries, and the word `g`. -/
theorem eval_foldRound
    [NeZero degZ] [NeZero degX]
    (domain : Domain.SmoothCosetFftDomain log_order F)
    (k : Fin (num_vars + 1))
    (t : ℕ)
    (h_domain : k.val ≤ log_order)
    (statement : Statement F num_vars degZ degX)
    (α : Fin k → F)
    (f : Fin (2 ^ log_order) → F)
    (g : Fin (2 ^ (log_order - k)) → F)
    (z0 y0 : F)
    (c : (Fin t → Fin (2 ^ (log_order - k))) × F) :
    (foldRound domain k t (statement, α)).eval f ⟨g, z0, y0, c, ⟨⟩⟩ =
      ([],
        (nextStatement domain k statement statement.target α z0 y0 c.1 c.2
          (fun j ↦ ProximityGap.iteratedFoldWord domain f k α (c.1 j)), Fin.elim0),
        g) := by
  simp only [foldRound, withInputOracles, Choreo.eval, VerifierComp.eval_monadBind,
    eval_readFold domain _ h_domain, VerifierComp.eval_monadPure, List.append_nil]
  rfl

/-- On the transcript `(f̂, rs)`, the final round makes the one check `finalCheck` on the values
of `Fold(f, α)` at the final queries. -/
theorem eval_finalRound
    (domain : Domain.SmoothCosetFftDomain log_order F)
    (k : Fin (num_vars + 1))
    (t : ℕ)
    (h_domain : k.val ≤ log_order)
    (statement : Statement F num_vars degZ degX)
    (α : Fin k → F)
    (f : Fin (2 ^ log_order) → F)
    (f_hat : F⦃≤ 1⦄[X Fin (num_vars - k)])
    (rs : Fin t → Fin (2 ^ (log_order - k))) :
    ((finalRound domain k t (statement, α)).eval f ⟨f_hat, rs, ⟨⟩⟩).1 =
      [⟨"final", decide (finalCheck domain k statement statement.target α f_hat rs
        (fun ℓ ↦ ProximityGap.iteratedFoldWord domain f k α (rs ℓ)))⟩] := by
  simp only [finalRound, withInputOracles, Choreo.eval, VerifierComp.eval_monadBind,
    eval_readFold domain _ h_domain, VerifierComp.eval_monadPure, List.append_nil]
  rfl

end Verifier

section Rounds

variable [Fintype F] [SampleableType F]

/-- The errors of the fold round: `ε^out` at the out-of-domain sample and `ε^shift` at the shift
queries. -/
noncomputable def foldError (log_order k t m : ℕ) (δ ℓ : ℝ≥0) :
    ChallengeNode oracleRoles (foldProtocolSpec F log_order k t) → ℝ≥0∞
  | ⟨.inr ⟨_, .inl _⟩, _⟩ => (outOfDomainError F m ℓ : ℝ≥0)
  | _ => (shiftError F t δ ℓ : ℝ≥0)

/-- Round-by-round soundness of sumcheck round `j` (Theorem 5.2 items 1 and 4 of [ACFY24b]). -/
theorem sumcheckRound_rbrSoundness
    (domain : Domain.SmoothCosetFftDomain log_order F)
    {k : Fin (num_vars + 1)}
    (j : Fin k)
    (δ ℓ err : ℝ≥0)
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
      (roundLanguage domain δ j) (roundLanguage domain δ (j + 1))
      ⟨uniformDraw (sumcheckProtocolSpec F degZ degX)⟩
      (fun _ ↦ (sumcheckError F degZ degX ℓ err : ℝ≥0)) := by
  refine oracleVerifier_rbrSoundness_of_badEvents _ _ _ _ _
    (fun x ↦ .message fun h ↦ .oracleChallenge
      (fun a ↦ h.val.eval 0 + h.val.eval 1 = x.1.1.target ∧
        (({ x.1.1 with target := h.val.eval a }, Fin.snoc x.1.2 a), x.2) ∈
          roundLanguage domain δ (j + 1))
      fun _ ↦ .done)
    (fun x h_x ↦ by
      intro h
      exact ⟨sumcheck_challenge_spec domain j δ ℓ err h_domain (by omega) h_list h_mca
        h_rate x.1.1 x.1.2 x.2 h h_x, fun _ _ ↦ trivial⟩)
    fun x _ tr h_checks h_out ↦ ?_
  obtain ⟨⟨statement, α⟩, f⟩ := x
  obtain ⟨h, a, ⟨⟩⟩ := tr
  rw [eval_sumcheckRound] at h_checks h_out
  exact Or.inl ⟨by simpa using h_checks _ List.mem_cons_self, h_out⟩

/-- Round-by-round soundness of the fold round (Theorem 5.2 items 2 and 3 of [ACFY24b]). -/
theorem foldRound_rbrSoundness
    [NeZero degZ] [NeZero degX]
    (domain : Domain.SmoothCosetFftDomain log_order F)
    (k : Fin (num_vars + 1))
    (t : ℕ)
    (δ δ' ℓ : ℝ≥0)
    (h_domain : num_vars ≤ log_order)
    (h_list : Code.IsListDecodable
      (ReedSolomon.code (domain.subdomain k : Fin (2 ^ (log_order - k)) ↪ F) (2 ^ (num_vars - k)) :
        Set (Fin (2 ^ (log_order - k)) → F)) δ' ℓ) :
    (oracleVerifier (foldRound (degZ := degZ) (degX := degX) domain k t)).rbrSoundness
      (roundLanguage domain δ k) (roundLanguage (domain.subdomain k) δ' 0)
      ⟨uniformDraw (foldProtocolSpec F log_order k t)⟩
      (foldError log_order k t (num_vars - k) δ ℓ) := by
  refine oracleVerifier_rbrSoundness_of_badEvents _ _ _ _ _
    (fun x ↦ .oracle fun g ↦ .oracleChallenge
      (fun z0 ↦ OodCollision (domain.subdomain k) (num_vars - k) g δ' z0)
      fun z0 ↦ .message fun y0 ↦ .oracleChallenge
        (fun c ↦
          ((nextStatement domain k x.1.1 x.1.1.target x.1.2 z0 y0 c.1 c.2
              (fun j ↦ ProximityGap.iteratedFoldWord domain x.2 k x.1.2 (c.1 j)),
            (Fin.elim0 : Fin 0 → F)), g) ∈ roundLanguage (domain.subdomain k) δ' 0)
        fun _ ↦ .done)
    (fun x h_x ↦ by
      intro g
      refine ⟨outOfDomain_challenge_spec (domain.subdomain k) (num_vars - k) δ' ℓ
        (Nat.sub_le_sub_right h_domain _) h_list g, fun z0 h_ood ↦ ?_⟩
      intro y0
      exact ⟨shift_challenge_spec domain k t δ δ' ℓ h_domain h_list x.1.1 x.1.2 x.2 g z0 y0
        h_x h_ood, fun _ _ ↦ trivial⟩)
    fun x _ tr _ h_out ↦ ?_
  obtain ⟨⟨statement, α⟩, f⟩ := x
  obtain ⟨g, z0, y0, c, ⟨⟩⟩ := tr
  rw [eval_foldRound domain k t (by omega)] at h_out
  exact Or.inr (Or.inl h_out)

omit [Fintype F] in
/-- Round-by-round soundness of the final round (Theorem 5.2 item 5 of [ACFY24b]). -/
theorem finalRound_rbrSoundness
    (domain : Domain.SmoothCosetFftDomain log_order F)
    (k : Fin (num_vars + 1))
    (t : ℕ)
    (δ : ℝ≥0)
    (h_domain : num_vars ≤ log_order) :
    (oracleVerifier (finalRound (degZ := degZ) (degX := degX) domain k t)).rbrSoundness
      (roundLanguage domain δ k) Set.univ
      ⟨uniformDraw (finalProtocolSpec F log_order (num_vars - k) k t)⟩
      (fun _ ↦ (finalError t δ : ℝ≥0)) := by
  refine oracleVerifier_rbrSoundness_of_badEvents _ _ _ _ _
    (fun x ↦ .message fun f_hat ↦ .oracleChallenge
      (fun rs ↦ finalCheck domain k x.1.1 x.1.1.target x.1.2 f_hat rs
        (fun ℓ ↦ ProximityGap.iteratedFoldWord domain x.2 k x.1.2 (rs ℓ)))
      fun _ ↦ .done)
    (fun x h_x ↦ by
      intro f_hat
      exact ⟨final_challenge_spec domain k t δ h_domain x.1.1 x.1.2 x.2 f_hat h_x,
        fun _ _ ↦ trivial⟩)
    fun x _ tr h_checks _ ↦ ?_
  obtain ⟨⟨statement, α⟩, f⟩ := x
  obtain ⟨f_hat, rs, ⟨⟩⟩ := tr
  rw [eval_finalRound domain k t (by omega)] at h_checks
  exact Or.inl (by simpa using h_checks _ List.mem_cons_self)

end Rounds

section Protocol

variable [Fintype F] [SampleableType F]

variable (F degZ degX) in
/-- The errors of a WHIR iteration. -/
noncomputable def iterationError (log_order k t m : ℕ) (δ ℓ err ℓ' : ℝ≥0) :
    ChallengeNode oracleRoles (iterationProtocolSpec F log_order degZ degX k t) → ℝ≥0∞ :=
  repeatNodes (M := fun _ ↦ ℝ≥0∞) k _ (fun _ _ ↦ (sumcheckError F degZ degX ℓ err : ℝ≥0))
    (foldError log_order k t m δ ℓ')

variable (F degZ degX) in
/-- The errors of the last WHIR iteration. -/
noncomputable def lastIterationError (log_order m k t : ℕ) (δ ℓ err : ℝ≥0) :
    ChallengeNode oracleRoles (lastIterationProtocolSpec F log_order degZ degX m k t) → ℝ≥0∞ :=
  repeatNodes (M := fun _ ↦ ℝ≥0∞) k _ (fun _ _ ↦ (sumcheckError F degZ degX ℓ err : ℝ≥0))
    (fun _ ↦ (finalError t δ : ℝ≥0))

variable (F log_order degZ degX) in
/-- The errors of WHIR. -/
noncomputable def whirError (params : FoldingParams num_vars) (δ ℓ err : ℕ → ℝ≥0) :
    ChallengeNode oracleRoles (whirProtocolSpec F log_order degZ degX params) → ℝ≥0∞ :=
  repeatNodes (M := fun _ ↦ ℝ≥0∞) params.num_whir_rounds _
    (fun i ↦
      iterationError F degZ degX (subdomainRec_aux log_order params.num_sumcheck_rounds i)
        (params.num_sumcheck_rounds i) (params.num_queries i)
        (numVarsRec num_vars params.num_sumcheck_rounds (i + 1))
        (δ i) (ℓ i) (err i) (ℓ (i + 1)))
    (lastIterationError F degZ degX
      (subdomainRec_aux log_order params.num_sumcheck_rounds params.num_whir_rounds)
      (numVarsRec num_vars params.num_sumcheck_rounds params.num_whir_rounds)
      (params.num_sumcheck_rounds params.num_whir_rounds)
      (params.num_queries params.num_whir_rounds)
      (δ params.num_whir_rounds) (ℓ params.num_whir_rounds) (err params.num_whir_rounds))

/-- Round-by-round soundness of a WHIR iteration. -/
theorem iteration_rbrSoundness
    [NeZero degZ] [NeZero degX]
    (domain : Domain.SmoothCosetFftDomain log_order F)
    (k : Fin (num_vars + 1))
    (t : ℕ)
    (δ δ' ℓ ℓ' err : ℝ≥0)
    (h_domain : num_vars ≤ log_order)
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
      (ReedSolomon.code (domain.subdomain k : Fin (2 ^ (log_order - k)) ↪ F) (2 ^ (num_vars - k)) :
        Set (Fin (2 ^ (log_order - k)) → F)) δ' ℓ') :
    (oracleVerifier (iteration (degZ := degZ) (degX := degX) domain k t)).rbrSoundness
      (roundLanguage domain δ 0) (roundLanguage (domain.subdomain k) δ' 0)
      ⟨uniformDraw (iterationProtocolSpec F log_order degZ degX k t)⟩
      (iterationError F degZ degX log_order k t (num_vars - k) δ ℓ err ℓ') :=
  rbrSoundness_repeatUp_uniform
    (T := fun j ↦ SumcheckStatement F num_vars degZ degX j)
    (B := fun _ ↦ (wordSlot F log_order).bundle)
    (W := fun _ ↦ WitnessPreSumcheck F num_vars)
    (p := fun _ ↦ sumcheckProtocolSpec F degZ degX)
    k (fun j x ↦ sumcheckRound j x) (fun x ↦ foldRound domain k t x)
    (roundLanguage domain δ) (fun _ _ ↦ (sumcheckError F degZ degX ℓ err : ℝ≥0))
    (εTail := foldError log_order k t (num_vars - k) δ ℓ')
    (fun j ↦ sumcheckRound_rbrSoundness domain j δ ℓ err h_domain (h_list j) (h_mca j)
      (h_rate j))
    (foldRound_rbrSoundness domain k t δ δ' ℓ' h_domain h_list')

/-- Round-by-round soundness of the last WHIR iteration. -/
theorem lastIteration_rbrSoundness
    (domain : Domain.SmoothCosetFftDomain log_order F)
    (k : Fin (num_vars + 1))
    (t : ℕ)
    (δ ℓ err : ℝ≥0)
    (h_domain : num_vars ≤ log_order)
    (h_list : ∀ j : Fin k, Code.IsListDecodable
      (ReedSolomon.code (domain.subdomain j : Fin (2 ^ (log_order - j)) ↪ F) (2 ^ (num_vars - j)) :
        Set (Fin (2 ^ (log_order - j)) → F)) δ ℓ)
    (h_mca : ∀ j : Fin k, CoreDefinitions.mcaError (CoreDefinitions.univariatePowersGenerator F 1)
      (ReedSolomon.code (domain.subdomain (j + 1) : Fin (2 ^ (log_order - (j + 1))) ↪ F)
        (2 ^ (num_vars - (j + 1)))) δ ≤ err)
    (h_rate : ∀ j : Fin k, δ < 1 - (LinearCode.rate
      (ReedSolomon.code (domain.subdomain (j + 1) : Fin (2 ^ (log_order - (j + 1))) ↪ F)
        (2 ^ (num_vars - (j + 1)))) : ℝ≥0)) :
    (oracleVerifier (lastIteration (degZ := degZ) (degX := degX) domain k t)).rbrSoundness
      (roundLanguage domain δ 0) Set.univ
      ⟨uniformDraw (lastIterationProtocolSpec F log_order degZ degX num_vars k t)⟩
      (lastIterationError F degZ degX log_order num_vars k t δ ℓ err) :=
  rbrSoundness_repeatUp_uniform
    (T := fun j ↦ SumcheckStatement F num_vars degZ degX j)
    (B := fun _ ↦ (wordSlot F log_order).bundle)
    (W := fun _ ↦ WitnessPreSumcheck F num_vars)
    (p := fun _ ↦ sumcheckProtocolSpec F degZ degX)
    k (fun j x ↦ sumcheckRound j x) (fun x ↦ finalRound domain k t x)
    (roundLanguage domain δ) (fun _ _ ↦ (sumcheckError F degZ degX ℓ err : ℝ≥0))
    (εTail := fun _ ↦ (finalError t δ : ℝ≥0))
    (fun j ↦ sumcheckRound_rbrSoundness domain j δ ℓ err h_domain (h_list j) (h_mca j)
      (h_rate j))
    (finalRound_rbrSoundness domain k t δ h_domain)

/-- Round-by-round soundness of WHIR (Theorem 5.2 of [ACFY24b]). -/
theorem whir_rbrSoundness
    [NeZero degZ] [NeZero degX]
    (domain : Domain.SmoothCosetFftDomain log_order F)
    (params : FoldingParams num_vars)
    (δ ℓ err : ℕ → ℝ≥0)
    (h_domain : num_vars ≤ log_order)
    (h_list : ∀ i ≤ params.num_whir_rounds, ∀ j < params.num_sumcheck_rounds i,
      Code.IsListDecodable
        (ReedSolomon.code
          ((subdomainRec domain params.num_sumcheck_rounds i).subdomain j :
            Fin (2 ^ (subdomainRec_aux log_order params.num_sumcheck_rounds i - j)) ↪ F)
          (2 ^ (numVarsRec num_vars params.num_sumcheck_rounds i - j)) :
          Set (Fin (2 ^ (subdomainRec_aux log_order params.num_sumcheck_rounds i - j)) → F))
        (δ i) (ℓ i))
    (h_mca : ∀ i ≤ params.num_whir_rounds, ∀ j < params.num_sumcheck_rounds i,
      CoreDefinitions.mcaError (CoreDefinitions.univariatePowersGenerator F 1)
        (ReedSolomon.code
          ((subdomainRec domain params.num_sumcheck_rounds i).subdomain (j + 1) :
            Fin (2 ^ (subdomainRec_aux log_order params.num_sumcheck_rounds i - (j + 1))) ↪ F)
          (2 ^ (numVarsRec num_vars params.num_sumcheck_rounds i - (j + 1))))
        (δ i) ≤ err i)
    (h_rate : ∀ i ≤ params.num_whir_rounds, ∀ j < params.num_sumcheck_rounds i,
      δ i < 1 - (LinearCode.rate
        (ReedSolomon.code
          ((subdomainRec domain params.num_sumcheck_rounds i).subdomain (j + 1) :
            Fin (2 ^ (subdomainRec_aux log_order params.num_sumcheck_rounds i - (j + 1))) ↪ F)
          (2 ^ (numVarsRec num_vars params.num_sumcheck_rounds i - (j + 1)))) : ℝ≥0))
    (h_list' : ∀ i < params.num_whir_rounds,
      Code.IsListDecodable
        (ReedSolomon.code
          (subdomainRec domain params.num_sumcheck_rounds (i + 1) :
            Fin (2 ^ subdomainRec_aux log_order params.num_sumcheck_rounds (i + 1)) ↪ F)
          (2 ^ numVarsRec num_vars params.num_sumcheck_rounds (i + 1)) :
          Set (Fin (2 ^ subdomainRec_aux log_order params.num_sumcheck_rounds (i + 1)) → F))
        (δ (i + 1)) (ℓ (i + 1))) :
    (oracleVerifier (whir (degZ := degZ) (degX := degX) domain params)).rbrSoundness
      (roundLanguage domain (δ 0) 0) Set.univ
      ⟨uniformDraw (whirProtocolSpec F log_order degZ degX params)⟩
      (whirError F log_order degZ degX params δ ℓ err) := by
  have h_round (i : ℕ) :
      numVarsRec num_vars params.num_sumcheck_rounds i ≤
        subdomainRec_aux log_order params.num_sumcheck_rounds i := by
    rw [numVarsRec_eq, subdomainRec_aux_eq]
    exact Nat.sub_le_sub_right h_domain _
  exact rbrSoundness_repeatUp_uniform
    (T := fun i ↦
      SumcheckStatement F (numVarsRec num_vars params.num_sumcheck_rounds i) degZ degX 0)
    (B := fun i ↦ (wordSlot F (subdomainRec_aux log_order params.num_sumcheck_rounds i)).bundle)
    (W := fun i ↦ WitnessPreSumcheck F (numVarsRec num_vars params.num_sumcheck_rounds i))
    (p := fun i ↦
      iterationProtocolSpec F (subdomainRec_aux log_order params.num_sumcheck_rounds i) degZ degX
        (params.num_sumcheck_rounds i) (params.num_queries i))
    params.num_whir_rounds
    (fun i x ↦
      iteration (subdomainRec domain params.num_sumcheck_rounds i)
        ⟨params.num_sumcheck_rounds i, params.num_sumcheck_rounds_lt (round := i.castSucc)⟩
        (params.num_queries i) x)
    (fun x ↦
      lastIteration (subdomainRec domain params.num_sumcheck_rounds params.num_whir_rounds)
        ⟨params.num_sumcheck_rounds params.num_whir_rounds,
          params.num_sumcheck_rounds_lt (round := Fin.last _)⟩
        (params.num_queries params.num_whir_rounds) x)
    (fun i ↦ roundLanguage (subdomainRec domain params.num_sumcheck_rounds i) (δ i) 0)
    (fun i ↦
      iterationError F degZ degX (subdomainRec_aux log_order params.num_sumcheck_rounds i)
        (params.num_sumcheck_rounds i) (params.num_queries i)
        (numVarsRec num_vars params.num_sumcheck_rounds (i + 1))
        (δ i) (ℓ i) (err i) (ℓ (i + 1)))
    (fun i ↦
      iteration_rbrSoundness (subdomainRec domain params.num_sumcheck_rounds i)
        ⟨params.num_sumcheck_rounds i, params.num_sumcheck_rounds_lt (round := i.castSucc)⟩
        (params.num_queries i) (δ i) (δ (i + 1)) (ℓ i) (ℓ (i + 1)) (err i) (h_round i)
        (fun j ↦ h_list i i.isLt.le j j.isLt) (fun j ↦ h_mca i i.isLt.le j j.isLt)
        (fun j ↦ h_rate i i.isLt.le j j.isLt)
        (h_list' i i.isLt))
    (lastIteration_rbrSoundness
      (subdomainRec domain params.num_sumcheck_rounds params.num_whir_rounds)
      ⟨params.num_sumcheck_rounds params.num_whir_rounds,
        params.num_sumcheck_rounds_lt (round := Fin.last _)⟩
      (params.num_queries params.num_whir_rounds)
      (δ params.num_whir_rounds) (ℓ params.num_whir_rounds) (err params.num_whir_rounds)
      (h_round _)
      (fun j ↦ h_list _ le_rfl j j.isLt) (fun j ↦ h_mca _ le_rfl j j.isLt)
      (fun j ↦ h_rate _ le_rfl j j.isLt))

end Protocol

end Spec

end Whir

end
