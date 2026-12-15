/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dom Henderson, František Silváši, Julian Sutherland
-/
module

public import ArkLib.Data.CodingTheory.ListDecodability
public import ArkLib.Data.CodingTheory.ProximityGenerator.Basic
public import ArkLib.ProofSystem.Whir.Spec.Legacy.Relations
public import ArkLib.ProofSystem.Whir.Spec.Shared.Soundness

/-! # WHIR: soundness specifications -/

@[expose]
public section

namespace Whir

namespace Spec

namespace Soundness

open NNReal ENNReal OracleComp OracleSpec ProtocolSpec LinearMvExtension

variable {F : Type} [Field F] [DecidableEq F] [Fintype F] [SampleableType F]
  {log_order : ℕ}
  {num_vars degZ degX : ℕ}

section Definitions

/-- The statement output by `foldVerifier`, with `g = Fold(f, α)`. -/
noncomputable abbrev foldOutputStatement
    [NeZero degZ] [NeZero degX]
    (domain : Domain.SmoothCosetFftDomain log_order F)
    (k : Fin (num_vars + 1))
    {t : ℕ}
    (statement : Statement F num_vars degZ degX)
    (sumcheckStatement : Sumcheck.Spec.StatementRound F num_vars k)
    (g : Fin (2 ^ (log_order - k)) → F)
    (z0 y0 : F)
    (shiftPoints : Fin t → Fin (2 ^ (log_order - k)))
    (γ : F) :
    Statement F (num_vars - k) degZ degX :=
  nextStatement domain k statement sumcheckStatement.target sumcheckStatement.challenges
    z0 y0 shiftPoints γ (g ∘ shiftPoints)

/-- The checks of `verifierFinal`, with `g = Fold(f, α)`. -/
abbrev finalChecks
    (domain : Domain.SmoothCosetFftDomain log_order F)
    (k : Fin (num_vars + 1))
    {t : ℕ}
    (statement : Statement F num_vars degZ degX)
    (sumcheckStatement : Sumcheck.Spec.StatementRound F num_vars k)
    (g : Fin (2 ^ (log_order - k)) → F)
    (f_hat : MvPolynomial.restrictDegree (Fin (num_vars - k)) F 1)
    (rs : Fin t → Fin (2 ^ (log_order - k))) :
    Prop :=
  finalCheck domain k statement sumcheckStatement.target sumcheckStatement.challenges
    f_hat rs (g ∘ rs)

end Definitions

section Challenges

/-- Sumcheck challenge (Theorem 5.2 items 1 and 4, Claim 5.3 of [ACFY24b]). -/
theorem sumcheck_challenge_spec
    (domain : Domain.SmoothCosetFftDomain log_order F)
    (j : Fin num_vars)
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
        (2 ^ (num_vars - (j + 1)))) : ℝ≥0))
    (statement : Statement F num_vars degZ degX)
    (oracleStatement : ∀ i, OracleStatementPre domain i)
    (sumcheckStatement : Sumcheck.Spec.StatementRound F num_vars j.castSucc)
    (h : Polynomial.degreeLE F (degZ + degX : ℕ))
    (h_valid : ∑ x ∈ Finset.univ.map (booleanDomain F), h.val.eval x = sumcheckStatement.target)
    (h_state : ((statement, sumcheckStatement), oracleStatement) ∉
      (relationMid domain num_vars j.castSucc δ).language) :
    Pr{let α ← $ᵗ F}[
      ((statement,
          (⟨h.val.eval α, Fin.snoc sumcheckStatement.challenges α⟩ :
            Sumcheck.Spec.StatementRound F num_vars j.succ)),
        oracleStatement) ∈ (relationMid domain num_vars j.succ δ).language] ≤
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
    (sumcheckStatement : Sumcheck.Spec.StatementRound F num_vars k)
    (oracleStatement : ∀ i, OracleStatementPre domain i)
    (oracleStatement' : ∀ i, OracleStatementPre (domain.subdomain k) i)
    (z0 y0 : F)
    (h_state : ((statement, sumcheckStatement), oracleStatement) ∉
      (relationMid domain num_vars k δ).language)
    (h_ood : ¬ OodCollision (domain.subdomain k) (num_vars - k)
      (OracleStatement.codewordWord (domain.subdomain k) (oracleStatement' .CodeWord)) δ' z0) :
    Pr{let c ← $ᵗ ((Fin t → Fin (2 ^ (log_order - k))) × F)}[
      (foldOutputStatement domain k statement sumcheckStatement
          (ProximityGap.iteratedFoldWord domain
            (OracleStatement.codewordWord domain (oracleStatement .CodeWord))
            k sumcheckStatement.challenges)
          z0 y0 c.1 c.2,
        oracleStatement') ∈
        (relationPre (domain.subdomain k) (num_vars - k) δ').language] ≤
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
    (sumcheckStatement : Sumcheck.Spec.StatementRound F num_vars k)
    (oracleStatement : ∀ i, OracleStatementPre domain i)
    (f_hat : MvPolynomial.restrictDegree (Fin (num_vars - k)) F 1)
    (h_state : ((statement, sumcheckStatement), oracleStatement) ∉
      (relationMid domain num_vars k δ).language) :
    Pr{let rs ← $ᵗ (Fin t → Fin (2 ^ (log_order - k)))}[
      finalChecks domain k statement sumcheckStatement
        (ProximityGap.iteratedFoldWord domain
          (OracleStatement.codewordWord domain (oracleStatement .CodeWord))
          k sumcheckStatement.challenges)
        f_hat rs] ≤
      (finalError t δ : ℝ≥0) := by
  sorry

end Challenges

section Verifiers

variable {ι : Type} {oSpec : OracleSpec ι} {σ : Type}
  (init : ProbComp σ) (impl : QueryImpl oSpec (StateT σ ProbComp))

omit [Fintype F] in
/-- `foldVerifier` outputs `foldOutputStatement` and the folded function. -/
theorem foldVerifier_spec
    [Inhabited F] [NeZero degZ] [NeZero degX]
    (domain : Domain.SmoothCosetFftDomain log_order F)
    (k : Fin (num_vars + 1))
    (t : ℕ)
    (h_domain : num_vars ≤ log_order)
    (statement : Statement F num_vars degZ degX)
    (sumcheckStatement : Sumcheck.Spec.StatementRound F num_vars k)
    (oracleStatement : ∀ i, OracleStatementPre domain i)
    (transcript : FullTranscript (foldPSpec domain k t)) :
    Pr{let out ← (OptionT.mk do
      (simulateQ impl ((foldVerifier oSpec domain num_vars k t).toVerifier.run
        ((statement, sumcheckStatement), oracleStatement) transcript)).run' (← init))}[
      out ≠
        (foldOutputStatement domain k statement sumcheckStatement
          (ProximityGap.iteratedFoldWord domain
            (OracleStatement.codewordWord domain (oracleStatement .CodeWord))
            k sumcheckStatement.challenges)
          (transcript.challenges foldPSpec.outOfDomainSample)
          (transcript.messages foldPSpec.outOfDomainAnswer)
          (transcript.challenges foldPSpec.shiftQueriesAndCombinationRandomness).1
          (transcript.challenges foldPSpec.shiftQueriesAndCombinationRandomness).2,
        (fun i : OracleIdxPre ↦ match i with
          | .CodeWord => transcript.messages foldPSpec.foldedFunction :
          ∀ i, OracleStatementPre (domain.subdomain k) i))] = 0 := by
  sorry

omit [Fintype F] in
/-- `verifierFinal` accepts only if `finalChecks` holds, and outputs its input. -/
theorem verifierFinal_spec
    [Inhabited F]
    (domain : Domain.SmoothCosetFftDomain log_order F)
    (params : FoldingParams num_vars)
    (h_domain : num_vars ≤ log_order)
    (statement :
      StatementRound F num_vars degZ degX params.num_sumcheck_rounds
        (Fin.last params.num_whir_rounds))
    (sumcheckStatement :
      Sumcheck.Spec.StatementRound F
        (numVarsRec num_vars params.num_sumcheck_rounds params.num_whir_rounds)
        ⟨params.num_sumcheck_rounds params.num_whir_rounds,
          params.num_sumcheck_rounds_lt (round := Fin.last _)⟩)
    (oracleStatement :
      ∀ i, OracleStatementPre
        (subdomainRec domain params.num_sumcheck_rounds params.num_whir_rounds) i)
    (transcript :
      FullTranscript
        (pSpecFinal F
          (numVarsRec num_vars params.num_sumcheck_rounds params.num_whir_rounds -
            params.num_sumcheck_rounds params.num_whir_rounds)
          (params.num_queries params.num_whir_rounds)
          (params.num_sumcheck_rounds params.num_whir_rounds)
          (subdomainRec domain params.num_sumcheck_rounds params.num_whir_rounds))) :
    Pr{let out ← (OptionT.mk do
      (simulateQ impl ((verifierFinal oSpec domain params).toVerifier.run
        ((statement, sumcheckStatement), oracleStatement) transcript)).run' (← init))}[
      ¬ (finalChecks
          (subdomainRec domain params.num_sumcheck_rounds params.num_whir_rounds)
          ⟨params.num_sumcheck_rounds params.num_whir_rounds,
            params.num_sumcheck_rounds_lt (round := Fin.last _)⟩
          statement sumcheckStatement
          (ProximityGap.iteratedFoldWord
            (subdomainRec domain params.num_sumcheck_rounds params.num_whir_rounds)
            (OracleStatement.codewordWord
              (subdomainRec domain params.num_sumcheck_rounds params.num_whir_rounds)
              (oracleStatement .CodeWord))
            (params.num_sumcheck_rounds params.num_whir_rounds)
            sumcheckStatement.challenges)
          (transcript.messages ⟨0, rfl⟩)
          (transcript.challenges ⟨1, rfl⟩) ∧
        out = ((statement, sumcheckStatement), oracleStatement))] = 0 := by
  sorry

end Verifiers

section RoundByRound

variable {ι : Type} {oSpec : OracleSpec ι} {σ : Type}
  (init : ProbComp σ) (impl : QueryImpl oSpec (StateT σ ProbComp))

/-- Round-by-round soundness of the sumcheck step (Theorem 5.2 items 1 and 4 of [ACFY24b]). -/
theorem sumcheckReduction_rbrSoundness
    (domain : Domain.SmoothCosetFftDomain log_order F)
    (k : Fin (num_vars + 1))
    (δ ℓ err : ℝ≥0)
    (h_domain : num_vars ≤ log_order)
    (h_list : ∀ j < k.val, Code.IsListDecodable
      (ReedSolomon.code (domain.subdomain j : Fin (2 ^ (log_order - j)) ↪ F)
        (2 ^ (num_vars - j)) : Set (Fin (2 ^ (log_order - j)) → F)) δ ℓ)
    (h_mca : ∀ j < k.val, CoreDefinitions.mcaError (CoreDefinitions.univariatePowersGenerator F 1)
      (ReedSolomon.code (domain.subdomain (j + 1) : Fin (2 ^ (log_order - (j + 1))) ↪ F)
        (2 ^ (num_vars - (j + 1)))) δ ≤ err)
    (h_rate : ∀ j < k.val, δ < 1 - (LinearCode.rate
      (ReedSolomon.code (domain.subdomain (j + 1) : Fin (2 ^ (log_order - (j + 1))) ↪ F)
        (2 ^ (num_vars - (j + 1)))) : ℝ≥0)) :
    (sumcheckReduction oSpec domain num_vars (degZ := degZ) (degX := degX) k).verifier.rbrSoundness
      init impl
      (relationPre domain num_vars δ).language
      (relationMid domain num_vars k δ).language
      (fun _ ↦ sumcheckError F degZ degX ℓ err) := by
  sorry

/-- Round-by-round soundness of the fold step (Theorem 5.2 items 2 and 3 of [ACFY24b]). -/
theorem foldReduction_rbrSoundness
    [Inhabited F] [NeZero degZ] [NeZero degX]
    (domain : Domain.SmoothCosetFftDomain log_order F)
    (k : Fin (num_vars + 1))
    (t : ℕ)
    (δ δ' ℓ : ℝ≥0)
    (h_domain : num_vars ≤ log_order)
    (h_list : Code.IsListDecodable
      (ReedSolomon.code (domain.subdomain k : Fin (2 ^ (log_order - k)) ↪ F)
        (2 ^ (num_vars - k)) : Set (Fin (2 ^ (log_order - k)) → F)) δ' ℓ) :
    (foldReduction oSpec domain num_vars (degZ := degZ) (degX := degX) k t).verifier.rbrSoundness
      init impl
      (relationMid domain num_vars k δ).language
      (relationPre (domain.subdomain k) (num_vars - k) δ').language
      (fun i ↦
        if i = foldPSpec.outOfDomainSample
        then outOfDomainError F (num_vars - k) ℓ
        else shiftError F t δ ℓ) := by
  refine Verifier.rbrSoundness_of_badEvents (pSpec := foldPSpec domain k t)
    (relationMid (degZ := degZ) (degX := degX) domain num_vars k δ).language
    (fun i stmt tr ↦
      (∃ h : i.val.val = 1,
        OodCollision (domain.subdomain k) (num_vars - k)
          (OracleStatement.codewordWord (domain.subdomain k) (tr.read 0 (by simp)))
          δ' (tr.read 1 (by simp [h]))) ∨
      (∃ h : i.val.val = 3,
        (foldOutputStatement domain k stmt.1.1 stmt.1.2
            (ProximityGap.iteratedFoldWord domain
              (OracleStatement.codewordWord domain (stmt.2 .CodeWord))
              k stmt.1.2.challenges)
            (tr.read 1 (by simp [h])) (tr.read 2 (by simp [h]))
            (tr.read 3 (by simp [h])).1 (tr.read 3 (by simp [h])).2,
          (fun i : OracleIdxPre ↦ match i with
            | .CodeWord => tr.read 0 (by simp) :
            ∀ i, OracleStatementPre (domain.subdomain k) i)) ∈
          (relationPre (domain.subdomain k) (num_vars - k) δ').language))
    init impl _ _ ?_ _ ?_
  · rintro ⟨⟨statement, sumcheckStatement⟩, oracleStatement⟩ tr _ h_bad
    have h_spec :=
      foldVerifier_spec init impl domain k t h_domain statement sumcheckStatement
        oracleStatement tr
    refine le_antisymm (le_trans (prEvent_mono _ _ _ ?_) h_spec.le) bot_le
    rintro out h_out rfl
    exact h_bad ⟨3, rfl⟩ (Or.inr ⟨rfl, h_out⟩)
  · rintro ⟨⟨statement, sumcheckStatement⟩, oracleStatement⟩ h_stmt ⟨⟨i, h_i⟩, h_dir⟩ tr h_state
    interval_cases i
    · exact nomatch h_dir
    · refine le_trans (prEvent_mono _ _ _ ?_)
        (outOfDomain_challenge_spec (domain.subdomain k) (num_vars - k) δ' ℓ
          (Nat.sub_le_sub_right h_domain _) h_list
          (OracleStatement.codewordWord (domain.subdomain k) (tr.read 0 (by simp))))
      rintro c (⟨_, h_ood⟩ | ⟨h, _⟩)
      · simpa using h_ood
      · exact absurd h (by simp)
    · exact nomatch h_dir
    · refine le_trans (prEvent_mono _ _ _ ?_)
        (shift_challenge_spec domain k t δ δ' ℓ h_domain h_list statement sumcheckStatement
          oracleStatement
          (fun i : OracleIdxPre ↦ match i with
            | .CodeWord => tr.read 0 (by simp))
          (tr.read 1 (by simp)) (tr.read 2 (by simp)) h_stmt
          (fun h_ood ↦ h_state (Or.inr ⟨⟨1, rfl⟩, by simp, Or.inl ⟨rfl, h_ood⟩⟩)))
      rintro c (⟨h, _⟩ | ⟨_, h_out⟩)
      · exact absurd h (by simp)
      · simpa using h_out

omit [Fintype F] in
/-- Round-by-round soundness of the final step (Theorem 5.2 item 5 of [ACFY24b]). -/
theorem reductionFinal_rbrSoundness
    [Inhabited F]
    (domain : Domain.SmoothCosetFftDomain log_order F)
    (params : FoldingParams num_vars)
    (δ : ℕ → ℝ≥0)
    (h_domain : num_vars ≤ log_order) :
    (reductionFinal (degZ := degZ) (degX := degX) oSpec domain params).verifier.rbrSoundness
      init impl
      (relationLastRound domain params δ).language
      (relationFinal domain params).language
      (fun _ ↦
        finalError (params.num_queries params.num_whir_rounds) (δ params.num_whir_rounds)) := by
  refine Verifier.rbrSoundness_of_badEvents
    (relationLastRound (degZ := degZ) (degX := degX) domain params δ).language
    (fun i stmt tr ↦ ∃ h : i.val.val = 1,
      finalChecks
        (subdomainRec domain params.num_sumcheck_rounds params.num_whir_rounds)
        ⟨params.num_sumcheck_rounds params.num_whir_rounds,
          params.num_sumcheck_rounds_lt (round := Fin.last _)⟩
        stmt.1.1 stmt.1.2
        (ProximityGap.iteratedFoldWord
          (subdomainRec domain params.num_sumcheck_rounds params.num_whir_rounds)
          (OracleStatement.codewordWord
            (subdomainRec domain params.num_sumcheck_rounds params.num_whir_rounds)
            (stmt.2 .CodeWord))
          (params.num_sumcheck_rounds params.num_whir_rounds)
          stmt.1.2.challenges)
        (tr.read 0 (by simp))
        (tr.read 1 (by simp [h])))
    init impl _ _ ?_ _ ?_
  · rintro ⟨⟨statement, sumcheckStatement⟩, oracleStatement⟩ tr _ h_bad
    have h_spec :=
      verifierFinal_spec init impl domain params h_domain statement sumcheckStatement
        oracleStatement tr
    refine le_antisymm (le_trans (prEvent_mono _ _ _ ?_) h_spec.le) bot_le
    intro out _ h_checks
    exact h_bad ⟨1, rfl⟩ ⟨rfl, h_checks.1⟩
  · rintro ⟨⟨statement, sumcheckStatement⟩, oracleStatement⟩ h_stmt ⟨⟨i, h_i⟩, h_dir⟩ tr _
    interval_cases i
    · exact nomatch h_dir
    · refine le_trans (prEvent_mono _ _ _ ?_)
        (final_challenge_spec
          (subdomainRec domain params.num_sumcheck_rounds params.num_whir_rounds)
          ⟨params.num_sumcheck_rounds params.num_whir_rounds,
            params.num_sumcheck_rounds_lt (round := Fin.last _)⟩
          (params.num_queries params.num_whir_rounds)
          (δ params.num_whir_rounds)
          (by rw [numVarsRec_eq, subdomainRec_aux_eq]; exact Nat.sub_le_sub_right h_domain _)
          statement sumcheckStatement oracleStatement (tr.read 0 (by simp)) h_stmt)
      rintro c ⟨_, h_checks⟩
      simpa using h_checks

/-- Round-by-round soundness of one WHIR iteration. -/
theorem oracleReduction_rbrSoundness
    [Inhabited F] [NeZero degZ] [NeZero degX]
    (domain : Domain.SmoothCosetFftDomain log_order F)
    (k : Fin (num_vars + 1))
    (t : ℕ)
    (δ δ' ℓ ℓ' err : ℝ≥0)
    (h_domain : num_vars ≤ log_order)
    (h_list : ∀ j < k.val, Code.IsListDecodable
      (ReedSolomon.code (domain.subdomain j : Fin (2 ^ (log_order - j)) ↪ F)
        (2 ^ (num_vars - j)) : Set (Fin (2 ^ (log_order - j)) → F)) δ ℓ)
    (h_mca : ∀ j < k.val, CoreDefinitions.mcaError (CoreDefinitions.univariatePowersGenerator F 1)
      (ReedSolomon.code (domain.subdomain (j + 1) : Fin (2 ^ (log_order - (j + 1))) ↪ F)
        (2 ^ (num_vars - (j + 1)))) δ ≤ err)
    (h_rate : ∀ j < k.val, δ < 1 - (LinearCode.rate
      (ReedSolomon.code (domain.subdomain (j + 1) : Fin (2 ^ (log_order - (j + 1))) ↪ F)
        (2 ^ (num_vars - (j + 1)))) : ℝ≥0))
    (h_list' : Code.IsListDecodable
      (ReedSolomon.code (domain.subdomain k : Fin (2 ^ (log_order - k)) ↪ F)
        (2 ^ (num_vars - k)) : Set (Fin (2 ^ (log_order - k)) → F)) δ' ℓ') :
    (oracleReduction oSpec domain num_vars (degZ := degZ) (degX := degX) k t).verifier.rbrSoundness
      init impl
      (relationPre domain num_vars δ).language
      (relationPre (domain.subdomain k) (num_vars - k) δ').language
      (Sum.elim
        (fun _ ↦ sumcheckError F degZ degX ℓ err)
        (fun i ↦
          if i = foldPSpec.outOfDomainSample
          then outOfDomainError F (num_vars - k) ℓ'
          else shiftError F t δ ℓ') ∘
        ChallengeIdx.sumEquiv.symm) := by
  sorry

/-- The errors of WHIR iteration `i`. -/
noncomputable def roundError
    (domain : Domain.SmoothCosetFftDomain log_order F)
    (degZ degX : ℕ)
    (params : FoldingParams num_vars)
    (δ ℓ err : ℕ → ℝ≥0)
    (i : Fin params.num_whir_rounds) :
    (pSpecDefeqViable domain num_vars degZ degX params.num_sumcheck_rounds
      (params.num_queries i.1) i
      (params.num_sumcheck_rounds_lt (round := i.castSucc))).ChallengeIdx → ℝ≥0 :=
  Sum.elim
    (fun _ ↦ sumcheckError F degZ degX (ℓ i) (err i))
    (fun c ↦
      if c = foldPSpec.outOfDomainSample
      then outOfDomainError F (numVarsRec num_vars params.num_sumcheck_rounds (i + 1)) (ℓ (i + 1))
      else shiftError F (params.num_queries i) (δ i) (ℓ (i + 1))) ∘
    ChallengeIdx.sumEquiv.symm

/-- The errors of the WHIR protocol. -/
noncomputable def fullError
    (domain : Domain.SmoothCosetFftDomain log_order F)
    (degZ degX : ℕ)
    (params : FoldingParams num_vars)
    (δ ℓ err : ℕ → ℝ≥0) :
    (pSpecFull domain degZ degX params).ChallengeIdx → ℝ≥0 :=
  Sum.elim
    (Sum.elim
      (fun c ↦
        letI ij := seqComposeChallengeIdxToSigma c
        roundError domain degZ degX params δ ℓ err ij.1 ij.2)
      (fun _ ↦
        sumcheckError F degZ degX (ℓ params.num_whir_rounds) (err params.num_whir_rounds)) ∘
      ChallengeIdx.sumEquiv.symm)
    (fun _ ↦
      finalError (params.num_queries params.num_whir_rounds) (δ params.num_whir_rounds)) ∘
    ChallengeIdx.sumEquiv.symm

/-- Round-by-round soundness of WHIR (Theorem 5.2 of [ACFY24b]). -/
theorem reductionFinalFull_rbrSoundness
    [Inhabited F] [NeZero degZ] [NeZero degX]
    (domain : Domain.SmoothCosetFftDomain log_order F)
    (params : FoldingParams num_vars)
    (δ ℓ err : ℕ → ℝ≥0)
    (h_domain : num_vars ≤ log_order)
    (h_list : ∀ i ≤ params.num_whir_rounds, ∀ j ≤ params.num_sumcheck_rounds i,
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
          (2 ^ (numVarsRec num_vars params.num_sumcheck_rounds i - (j + 1)))) : ℝ≥0)) :
    (reductionFinalFull (degZ := degZ) (degX := degX) oSpec domain params).verifier.rbrSoundness
      init impl
      (relationRound domain params δ 0).language
      (relationFinal domain params).language
      (fullError domain degZ degX params δ ℓ err) := by
  sorry

end RoundByRound

end Soundness

end Spec

end Whir

end
