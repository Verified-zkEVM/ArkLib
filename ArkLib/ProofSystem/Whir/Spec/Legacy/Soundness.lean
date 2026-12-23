/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dom Henderson, František Silváši, Julian Sutherland
-/
module

public import ArkLib.Data.CodingTheory.ListDecodability
public import ArkLib.Data.CodingTheory.ProximityGenerator.Basic
public import ArkLib.ProofSystem.Whir.Spec.Legacy.Relations
public import ArkLib.ProofSystem.Whir.Spec.Shared.SumcheckRound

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
  nextStatement (domain.subdomain k) (statement.weightPolynomial.fold sumcheckStatement.challenges)
    sumcheckStatement.target z0 y0 shiftPoints γ (g ∘ shiftPoints)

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
  finalCheck (domain.subdomain k) (statement.weightPolynomial.fold sumcheckStatement.challenges)
    sumcheckStatement.target f_hat rs (g ∘ rs)

end Definitions

section Challenges

/-- Sumcheck challenge (Theorem 5.2 items 1 and 4, Claim 5.3 of [ACFY24]). -/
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
    (oracleStatement : ∀ i, OracleStatement domain i)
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
  have : Inhabited F := ⟨0⟩
  have h_far : ¬ δᵣ(
      ProximityGap.iteratedFoldWord domain (oracleStatement OracleIdx.CodeWord) j
        sumcheckStatement.challenges,
      ReedSolomon.constrainedCode (domain.subdomain j) (num_vars - j)
        (Utils.foldWeight statement.weightPolynomial.val sumcheckStatement.challenges)
        sumcheckStatement.target) ≤ δ :=
    fun h ↦ h_state ((Set.mem_language_iff _ _).mpr ⟨⟨⟨0, zero_mem _⟩⟩, h⟩)
  have h_sum : h.val.eval 0 + h.val.eval 1 = sumcheckStatement.target := by
    simpa [Fin.sum_univ_two, booleanDomain] using h_valid
  rw [← Domain.CosetFftDomain.subdomain_subdomain_one] at h_mca h_rate
  refine prEvent_uniformSample_le_of_mass _ _
    (le_trans (uniformMass_mono fun a h_a ↦ ?_)
      (sumcheckRound_mass (domain.subdomain j) (num_vars - j) δ ℓ err (by omega) (by omega)
        h_list h_mca h_rate (Utils.foldWeight statement.weightPolynomial.val
          sumcheckStatement.challenges)
        (Utils.foldWeight_degreeOf_le statement.weightPolynomial.2 sumcheckStatement.challenges)
        sumcheckStatement.target _ h_far h))
  obtain ⟨_, h_a⟩ := (Set.mem_language_iff _ _).mp h_a
  refine ⟨h_sum, ?_⟩
  change δᵣ(ProximityGap.iteratedFoldWord domain (oracleStatement OracleIdx.CodeWord) (j + 1)
      (Fin.snoc sumcheckStatement.challenges a),
    ReedSolomon.constrainedCode (domain.subdomain (j + 1)) (num_vars - (j + 1))
      (Utils.foldWeight statement.weightPolynomial.val (Fin.snoc sumcheckStatement.challenges a))
      (h.val.eval a)) ≤ δ at h_a
  rw [ProximityGap.iteratedFoldWord_succ', ← foldWeight_foldWeight,
    ← Domain.CosetFftDomain.subdomain_subdomain_one] at h_a
  simp only [Fin.snoc_castSucc, Fin.snoc_last] at h_a
  exact h_a

/-- Out-of-domain sample (Theorem 5.2 item 2, Lemma 4.25 of [ACFY24]). -/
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

/-- Shift queries and combination randomness (Theorem 5.2 item 3, Claim 5.4 of [ACFY24]). -/
theorem shift_challenge_spec
    [NeZero degZ] [NeZero degX]
    (domain : Domain.SmoothCosetFftDomain log_order F)
    {log_order' : ℕ}
    (domain' : Domain.SmoothCosetFftDomain log_order' F)
    (k : Fin (num_vars + 1))
    (t : ℕ)
    (δ δ' ℓ : ℝ≥0)
    (h_domain : num_vars ≤ log_order)
    (h_list : Code.IsListDecodable
      (ReedSolomon.code (domain' : Fin (2 ^ log_order') ↪ F) (2 ^ (num_vars - k)) :
        Set (Fin (2 ^ log_order') → F)) δ' ℓ)
    (statement : Statement F num_vars degZ degX)
    (sumcheckStatement : Sumcheck.Spec.StatementRound F num_vars k)
    (oracleStatement : ∀ i, OracleStatement domain i)
    (oracleStatement' : ∀ i, OracleStatement domain' i)
    (z0 y0 : F)
    (h_state : ((statement, sumcheckStatement), oracleStatement) ∉
      (relationMid domain num_vars k δ).language)
    (h_ood : ¬ OodCollision domain' (num_vars - k)
      (oracleStatement' OracleIdx.CodeWord) δ' z0) :
    Pr{let c ← $ᵗ ((Fin t → Fin (2 ^ (log_order - k))) × F)}[
      (foldOutputStatement domain k statement sumcheckStatement
          (ProximityGap.iteratedFoldWord domain
            (oracleStatement OracleIdx.CodeWord)
            k sumcheckStatement.challenges)
          z0 y0 c.1 c.2,
        oracleStatement') ∈
        (relationPre domain' (num_vars - k) δ').language] ≤
      (shiftError F t δ ℓ : ℝ≥0) := by
  have : Inhabited F := ⟨0⟩
  have h_far : ¬ δᵣ(
      ProximityGap.iteratedFoldWord domain (oracleStatement OracleIdx.CodeWord) k
        sumcheckStatement.challenges,
      ReedSolomon.constrainedCode (domain.subdomain k) (num_vars - k)
        (statement.weightPolynomial.fold sumcheckStatement.challenges).val
        sumcheckStatement.target) ≤ δ :=
    fun h ↦ h_state ((Set.mem_language_iff _ _).mpr ⟨⟨⟨0, zero_mem _⟩⟩, h⟩)
  refine prEvent_uniformSample_le_of_mass _ _
    (le_trans (uniformMass_mono fun c h_c ↦ ?_)
      (shift_mass (domain.subdomain k) domain' t δ δ' ℓ (by omega) h_list
        (statement.weightPolynomial.fold sumcheckStatement.challenges) sumcheckStatement.target
        _ (oracleStatement' OracleIdx.CodeWord) z0 y0 h_far h_ood))
  obtain ⟨_, h_w⟩ := (Set.mem_language_iff _ _).mp h_c
  exact h_w

omit [Fintype F] [SampleableType F] in
/-- Final queries (Theorem 5.2 item 5 of [ACFY24]). -/
theorem final_challenge_spec
    (domain : Domain.SmoothCosetFftDomain log_order F)
    (k : Fin (num_vars + 1))
    (t : ℕ)
    (δ : ℝ≥0)
    (h_domain : num_vars ≤ log_order)
    (statement : Statement F num_vars degZ degX)
    (sumcheckStatement : Sumcheck.Spec.StatementRound F num_vars k)
    (oracleStatement : ∀ i, OracleStatement domain i)
    (f_hat : MvPolynomial.restrictDegree (Fin (num_vars - k)) F 1)
    (h_state : ((statement, sumcheckStatement), oracleStatement) ∉
      (relationMid domain num_vars k δ).language) :
    Pr{let rs ← $ᵗ (Fin t → Fin (2 ^ (log_order - k)))}[
      finalChecks domain k statement sumcheckStatement
        (ProximityGap.iteratedFoldWord domain
          (oracleStatement OracleIdx.CodeWord)
          k sumcheckStatement.challenges)
        f_hat rs] ≤
      (finalError t δ : ℝ≥0) := by
  have h_far : ¬ δᵣ(
      ProximityGap.iteratedFoldWord domain (oracleStatement OracleIdx.CodeWord) k
        sumcheckStatement.challenges,
      ReedSolomon.constrainedCode (domain.subdomain k) (num_vars - k)
        (statement.weightPolynomial.fold sumcheckStatement.challenges).val
        sumcheckStatement.target) ≤ δ :=
    fun h ↦ h_state ((Set.mem_language_iff _ _).mpr ⟨⟨⟨0, zero_mem _⟩⟩, h⟩)
  exact prEvent_uniformSample_le_of_mass _ _
    (finalCheck_mass (domain.subdomain k) δ (by omega) _ _ _ f_hat h_far)

end Challenges

section Verifiers

variable {ι : Type} {oSpec : OracleSpec ι} {σ : Type}
  (init : ProbComp σ) (impl : QueryImpl oSpec (StateT σ ProbComp))

omit [Fintype F] in
/-- The run of `foldVerifier` on a transcript returns `foldOutputStatement` and the folded
function: each read of `f` simulates to its value, so the folds are the pure folds
(`simulateQ_foldAtPointRec`). -/
theorem foldVerifier_run
    [NeZero degZ] [NeZero degX]
    (domain : Domain.SmoothCosetFftDomain log_order F)
    {log_order' : ℕ}
    (domain' : Domain.SmoothCosetFftDomain log_order' F)
    (k : Fin (num_vars + 1))
    (t : ℕ)
    (h_domain : num_vars ≤ log_order)
    (statement : Statement F num_vars degZ degX)
    (sumcheckStatement : Sumcheck.Spec.StatementRound F num_vars k)
    (oracleStatement : ∀ i, OracleStatement domain i)
    (transcript : FullTranscript (foldPSpec domain domain' k t)) :
    (foldVerifier oSpec domain domain' num_vars k t h_domain).toVerifier.run
        ((statement, sumcheckStatement), oracleStatement) transcript =
      pure (foldOutputStatement domain k statement sumcheckStatement
          (ProximityGap.iteratedFoldWord domain
            (oracleStatement OracleIdx.CodeWord)
            k sumcheckStatement.challenges)
          (transcript.challenges foldPSpec.outOfDomainSample)
          (transcript.messages foldPSpec.outOfDomainAnswer)
          (transcript.challenges foldPSpec.shiftQueriesAndCombinationRandomness).1
          (transcript.challenges foldPSpec.shiftQueriesAndCombinationRandomness).2,
        (fun i : OracleIdx ↦ match i with
          | OracleIdx.CodeWord => transcript.messages foldPSpec.foldedFunction :
          ∀ i, OracleStatement domain' i)) := by
  have h_word (i : Fin (2 ^ log_order)) :
      simulateQ (OracleInterface.simOracle2 oSpec oracleStatement transcript.messages)
        (Oracle.codeWord (oSpec := oSpec) (domain := domain) (domain' := domain')
          (num_sumcheck_rounds := k) (num_queries := t) i) =
        pure (oracleStatement OracleIdx.CodeWord i) :=
    rfl
  have h_fold (j : Fin (2 ^ (log_order - k))) :=
    simulateQ_foldAtPointRec
      (OracleInterface.simOracle2 oSpec oracleStatement transcript.messages) domain _
      (oracleStatement OracleIdx.CodeWord) h_word sumcheckStatement.challenges (by omega) j
  have h_vals :
      (Vector.map
        (fun j ↦ foldAtPointRec (m := Id) domain (oracleStatement OracleIdx.CodeWord)
          sumcheckStatement.challenges (by omega)
          (Challenges.shiftQueries transcript.challenges j))
        (Vector.finRange t)).get =
      ProximityGap.iteratedFoldWord domain (oracleStatement OracleIdx.CodeWord) k
        sumcheckStatement.challenges ∘ Challenges.shiftQueries transcript.challenges := by
    funext j
    simp [Vector.get_eq_getElem, ← foldAtPointRec_eq_iteratedFoldWord domain
      (oracleStatement OracleIdx.CodeWord) sumcheckStatement.challenges (by omega)]
  simp only [Verifier.run, OracleVerifier.toVerifier, foldVerifier]
  rw [Utils.simulateQ_run_bind_of_pure _ _ _ _
    (Utils.simulateQ_run_vector_mapM_of_pure _ _
      (fun j ↦ foldAtPointRec (m := Id) domain (oracleStatement OracleIdx.CodeWord)
        sumcheckStatement.challenges (by omega)
        (Challenges.shiftQueries transcript.challenges j))
      (fun j ↦ by simp [h_fold]) _)]
  erw [Utils.simulateQ_run_bind_of_pure _ _ _ (transcript.messages foldPSpec.outOfDomainAnswer)
    (by simp; rfl)]
  rw [OptionT.run_pure, simulateQ_pure, map_pure, Option.map_some, h_vals]
  rfl

omit [Fintype F] in
/-- `foldVerifier` outputs `foldOutputStatement` and the folded function. -/
theorem foldVerifier_spec
    [Inhabited F] [NeZero degZ] [NeZero degX]
    (domain : Domain.SmoothCosetFftDomain log_order F)
    {log_order' : ℕ}
    (domain' : Domain.SmoothCosetFftDomain log_order' F)
    (k : Fin (num_vars + 1))
    (t : ℕ)
    (h_domain : num_vars ≤ log_order)
    (statement : Statement F num_vars degZ degX)
    (sumcheckStatement : Sumcheck.Spec.StatementRound F num_vars k)
    (oracleStatement : ∀ i, OracleStatement domain i)
    (transcript : FullTranscript (foldPSpec domain domain' k t)) :
    Pr{let out ← (OptionT.mk do
      (simulateQ impl ((foldVerifier oSpec domain domain' num_vars k t h_domain).toVerifier.run
        ((statement, sumcheckStatement), oracleStatement) transcript)).run' (← init))}[
      out ≠
        (foldOutputStatement domain k statement sumcheckStatement
          (ProximityGap.iteratedFoldWord domain
            (oracleStatement OracleIdx.CodeWord)
            k sumcheckStatement.challenges)
          (transcript.challenges foldPSpec.outOfDomainSample)
          (transcript.messages foldPSpec.outOfDomainAnswer)
          (transcript.challenges foldPSpec.shiftQueriesAndCombinationRandomness).1
          (transcript.challenges foldPSpec.shiftQueriesAndCombinationRandomness).2,
        (fun i : OracleIdx ↦ match i with
          | OracleIdx.CodeWord => transcript.messages foldPSpec.foldedFunction :
          ∀ i, OracleStatement domain' i))] = 0 := by
  have : Inhabited σ := ⟨init.defaultResult⟩
  rw [foldVerifier_run]
  exact Foxglove.prEvent_mk_bind_pure_eq_zero init (some _) _ fun a h_a h_ne ↦
    h_ne (Option.some.inj h_a).symm

omit [Fintype F] in
/-- The run of `verifierFinal` on a transcript returns its input if `finalChecks` holds on the
folds of `f`, and fails otherwise. -/
theorem verifierFinal_run
    [Inhabited F]
    (params : FoldingParams num_vars)
    (domains : Domains F params)
    (statement :
      StatementRound F num_vars degZ degX params.num_sumcheck_rounds
        (Fin.last params.num_whir_rounds))
    (sumcheckStatement :
      Sumcheck.Spec.StatementRound F
        (numVarsRec num_vars params.num_sumcheck_rounds params.num_whir_rounds)
        ⟨params.num_sumcheck_rounds params.num_whir_rounds,
          params.num_sumcheck_rounds_lt (round := Fin.last _)⟩)
    (oracleStatement :
      ∀ i, OracleStatement
        (domains.domain params.num_whir_rounds) i)
    (transcript :
      FullTranscript
        (pSpecFinal F
          (numVarsRec num_vars params.num_sumcheck_rounds params.num_whir_rounds -
            params.num_sumcheck_rounds params.num_whir_rounds)
          (params.num_queries params.num_whir_rounds)
          (params.num_sumcheck_rounds params.num_whir_rounds)
          (domains.domain params.num_whir_rounds))) :
    (verifierFinal oSpec params domains).toVerifier.run
        ((statement, sumcheckStatement), oracleStatement) transcript =
      if finalChecks
          (domains.domain params.num_whir_rounds)
          ⟨params.num_sumcheck_rounds params.num_whir_rounds,
            params.num_sumcheck_rounds_lt (round := Fin.last _)⟩
          statement sumcheckStatement
          (ProximityGap.iteratedFoldWord
            (domains.domain params.num_whir_rounds)
            (oracleStatement OracleIdx.CodeWord)
            (params.num_sumcheck_rounds params.num_whir_rounds)
            sumcheckStatement.challenges)
          (transcript.messages ⟨0, rfl⟩)
          (transcript.challenges ⟨1, rfl⟩)
      then pure ((statement, sumcheckStatement), oracleStatement) else failure := by
  have h_k : params.num_sumcheck_rounds params.num_whir_rounds ≤
      domains.log_order params.num_whir_rounds :=
    Nat.lt_succ_iff.mp
      ((params.num_sumcheck_rounds_lt (round := Fin.last _)).trans_le
        (Nat.succ_le_succ (domains.numVarsRec_le _)))
  have h_fold (j : Fin (2 ^ (domains.log_order params.num_whir_rounds -
      params.num_sumcheck_rounds params.num_whir_rounds))) :=
    congrArg OptionT.run (foldAtPointRec_hom
      (m := OptionT (OracleComp _)) (n := OptionT (OracleComp oSpec))
      (fun x ↦ OptionT.mk
        (simulateQ (OracleInterface.simOracle2 oSpec oracleStatement transcript.messages) x.run))
      (fun b ↦ Utils.simulateQ_run_pure _ b) (fun x g ↦ Utils.simulateQ_run_bind _ x g)
      (domains.domain params.num_whir_rounds)
      (fun i ↦ OptionT.mk (OracleComp.queryBind
        (Sum.inr (Sum.inl ⟨OracleIdx.CodeWord, i⟩)) (fun y ↦ pure (some y))))
      (oracleStatement OracleIdx.CodeWord) (fun _ ↦ rfl) sumcheckStatement.challenges h_k j)
  simp only [Verifier.run, OracleVerifier.toVerifier, verifierFinal]
  erw [Utils.simulateQ_run_bind_of_pure _ _ _ (transcript.messages ⟨0, rfl⟩) rfl]
  erw [Utils.simulateQ_run_bind_of_pure _ _ _ _
    (Utils.simulateQ_run_vector_mapM_of_pure _ _
      (fun ℓ ↦ foldAtPointRec (m := Id) (domains.domain params.num_whir_rounds)
        (oracleStatement OracleIdx.CodeWord) sumcheckStatement.challenges h_k
        (transcript.challenges ⟨1, rfl⟩ ℓ))
      (fun ℓ ↦ h_fold _) _)]
  have h_vals :
      (Vector.map
        (fun ℓ ↦ foldAtPointRec (m := Id) (domains.domain params.num_whir_rounds)
          (oracleStatement OracleIdx.CodeWord) sumcheckStatement.challenges h_k
          (transcript.challenges ⟨1, rfl⟩ ℓ))
        (Vector.finRange (params.num_queries params.num_whir_rounds))).get =
      ProximityGap.iteratedFoldWord (domains.domain params.num_whir_rounds)
        (oracleStatement OracleIdx.CodeWord) (params.num_sumcheck_rounds params.num_whir_rounds)
        sumcheckStatement.challenges ∘ transcript.challenges ⟨1, rfl⟩ := by
    funext ℓ
    simp [Vector.get_eq_getElem, ← foldAtPointRec_eq_iteratedFoldWord
      (domains.domain params.num_whir_rounds) (oracleStatement OracleIdx.CodeWord)
      sumcheckStatement.challenges h_k]
  rw [h_vals]
  split_ifs with h_c
  · rw [guard, ite_eq_left h_c, pure_bind, OptionT.run_pure, simulateQ_pure, map_pure,
      Option.map_some]
    rfl
  · rw [guard, ite_eq_right h_c, failure_bind, OptionT.run_failure, simulateQ_pure, map_pure,
      Option.map_none]
    rfl

omit [Fintype F] in
/-- `verifierFinal` accepts only if `finalChecks` holds, and outputs its input. -/
theorem verifierFinal_spec
    [Inhabited F]
    (params : FoldingParams num_vars)
    (domains : Domains F params)
    (statement :
      StatementRound F num_vars degZ degX params.num_sumcheck_rounds
        (Fin.last params.num_whir_rounds))
    (sumcheckStatement :
      Sumcheck.Spec.StatementRound F
        (numVarsRec num_vars params.num_sumcheck_rounds params.num_whir_rounds)
        ⟨params.num_sumcheck_rounds params.num_whir_rounds,
          params.num_sumcheck_rounds_lt (round := Fin.last _)⟩)
    (oracleStatement :
      ∀ i, OracleStatement
        (domains.domain params.num_whir_rounds) i)
    (transcript :
      FullTranscript
        (pSpecFinal F
          (numVarsRec num_vars params.num_sumcheck_rounds params.num_whir_rounds -
            params.num_sumcheck_rounds params.num_whir_rounds)
          (params.num_queries params.num_whir_rounds)
          (params.num_sumcheck_rounds params.num_whir_rounds)
          (domains.domain params.num_whir_rounds))) :
    Pr{let out ← (OptionT.mk do
      (simulateQ impl ((verifierFinal oSpec params domains).toVerifier.run
        ((statement, sumcheckStatement), oracleStatement) transcript)).run' (← init))}[
      ¬ (finalChecks
          (domains.domain params.num_whir_rounds)
          ⟨params.num_sumcheck_rounds params.num_whir_rounds,
            params.num_sumcheck_rounds_lt (round := Fin.last _)⟩
          statement sumcheckStatement
          (ProximityGap.iteratedFoldWord
            (domains.domain params.num_whir_rounds)
            (oracleStatement OracleIdx.CodeWord)
            (params.num_sumcheck_rounds params.num_whir_rounds)
            sumcheckStatement.challenges)
          (transcript.messages ⟨0, rfl⟩)
          (transcript.challenges ⟨1, rfl⟩) ∧
        out = ((statement, sumcheckStatement), oracleStatement))] = 0 := by
  have : Inhabited σ := ⟨init.defaultResult⟩
  rw [verifierFinal_run]
  split_ifs with h_c
  · exact Foxglove.prEvent_mk_bind_pure_eq_zero init (some _) _ fun a h_a h_p ↦
      h_p ⟨h_c, (Option.some.inj h_a).symm⟩
  · exact Foxglove.prEvent_mk_bind_pure_eq_zero init none _ fun a h_a ↦ nomatch h_a

end Verifiers

section RoundByRound

variable {ι : Type} {oSpec : OracleSpec ι} {σ : Type}
  (init : ProbComp σ) (impl : QueryImpl oSpec (StateT σ ProbComp))

/-- Round-by-round soundness of the sumcheck step (Theorem 5.2 items 1 and 4 of [ACFY24]). -/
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

/-- Round-by-round soundness of the fold step (Theorem 5.2 items 2 and 3 of [ACFY24]). -/
theorem foldReduction_rbrSoundness
    [Inhabited F] [NeZero degZ] [NeZero degX]
    (domain : Domain.SmoothCosetFftDomain log_order F)
    {log_order' : ℕ}
    (domain' : Domain.SmoothCosetFftDomain log_order' F)
    (k : Fin (num_vars + 1))
    (t : ℕ)
    (δ δ' ℓ : ℝ≥0)
    (h_domain : num_vars ≤ log_order)
    (h_domain' : num_vars - k ≤ log_order')
    (h_list : Code.IsListDecodable
      (ReedSolomon.code (domain' : Fin (2 ^ log_order') ↪ F)
        (2 ^ (num_vars - k)) : Set (Fin (2 ^ log_order') → F)) δ' ℓ) :
    (foldReduction (degZ := degZ) (degX := degX)
      oSpec domain domain' num_vars k t h_domain).verifier.rbrSoundness
      init impl
      (relationMid domain num_vars k δ).language
      (relationPre domain' (num_vars - k) δ').language
      (fun i ↦
        if i = foldPSpec.outOfDomainSample
        then outOfDomainError F (num_vars - k) ℓ
        else shiftError F t δ ℓ) := by
  refine Verifier.rbrSoundness_of_badEvents (pSpec := foldPSpec domain domain' k t)
    (relationMid (degZ := degZ) (degX := degX) domain num_vars k δ).language
    (fun i stmt tr ↦
      (∃ h : i.val.val = 1,
        OodCollision domain' (num_vars - k)
          (tr.read 0 (by simp))
          δ' (tr.read 1 (by simp [h]))) ∨
      (∃ h : i.val.val = 3,
        (foldOutputStatement domain k stmt.1.1 stmt.1.2
            (ProximityGap.iteratedFoldWord domain
              (stmt.2 OracleIdx.CodeWord)
              k stmt.1.2.challenges)
            (tr.read 1 (by simp [h])) (tr.read 2 (by simp [h]))
            (tr.read 3 (by simp [h])).1 (tr.read 3 (by simp [h])).2,
          (fun i : OracleIdx ↦ match i with
            | OracleIdx.CodeWord => tr.read 0 (by simp) :
            ∀ i, OracleStatement domain' i)) ∈
          (relationPre domain' (num_vars - k) δ').language))
    init impl _ _ ?_ _ ?_
  · rintro ⟨⟨statement, sumcheckStatement⟩, oracleStatement⟩ tr _ h_bad
    have h_spec :=
      foldVerifier_spec init impl domain domain' k t h_domain statement sumcheckStatement
        oracleStatement tr
    refine le_antisymm (le_trans (prEvent_mono _ _ _ ?_) h_spec.le) bot_le
    rintro out h_out rfl
    exact h_bad ⟨3, rfl⟩ (Or.inr ⟨rfl, h_out⟩)
  · rintro ⟨⟨statement, sumcheckStatement⟩, oracleStatement⟩ h_stmt ⟨⟨i, h_i⟩, h_dir⟩ tr h_state
    interval_cases i
    · exact nomatch h_dir
    · refine le_trans (prEvent_mono _ _ _ ?_)
        (outOfDomain_challenge_spec domain' (num_vars - k) δ' ℓ
          h_domain' h_list
          (tr.read 0 (by simp)))
      rintro c (⟨_, h_ood⟩ | ⟨h, _⟩)
      · simpa using h_ood
      · exact absurd h (by simp)
    · exact nomatch h_dir
    · refine le_trans (prEvent_mono _ _ _ ?_)
        (shift_challenge_spec domain domain' k t δ δ' ℓ h_domain h_list
          statement sumcheckStatement oracleStatement
          (fun i : OracleIdx ↦ match i with
            | OracleIdx.CodeWord => tr.read 0 (by simp))
          (tr.read 1 (by simp)) (tr.read 2 (by simp)) h_stmt
          (fun h_ood ↦ h_state (Or.inr ⟨⟨1, rfl⟩, by simp, Or.inl ⟨rfl, h_ood⟩⟩)))
      rintro c (⟨h, _⟩ | ⟨_, h_out⟩)
      · exact absurd h (by simp)
      · exact h_out

omit [Fintype F] in
/-- Round-by-round soundness of the final step (Theorem 5.2 item 5 of [ACFY24]). -/
theorem reductionFinal_rbrSoundness
    [Inhabited F]
    (params : FoldingParams num_vars)
    (domains : Domains F params)
    (δ : ℕ → ℝ≥0) :
    (reductionFinal
      (degZ := degZ) (degX := degX) oSpec params domains).verifier.rbrSoundness
      init impl
      (relationLastRound params domains δ).language
      (relationFinal params domains).language
      (fun _ ↦
        finalError (params.num_queries params.num_whir_rounds) (δ params.num_whir_rounds)) := by
  refine Verifier.rbrSoundness_of_badEvents
    (relationLastRound (degZ := degZ) (degX := degX) params domains δ).language
    (fun i stmt tr ↦ ∃ h : i.val.val = 1,
      finalChecks
        (domains.domain params.num_whir_rounds)
        ⟨params.num_sumcheck_rounds params.num_whir_rounds,
          params.num_sumcheck_rounds_lt (round := Fin.last _)⟩
        stmt.1.1 stmt.1.2
        (ProximityGap.iteratedFoldWord
          (domains.domain params.num_whir_rounds)
          (stmt.2 OracleIdx.CodeWord)
          (params.num_sumcheck_rounds params.num_whir_rounds)
          stmt.1.2.challenges)
        (tr.read 0 (by simp))
        (tr.read 1 (by simp [h])))
    init impl _ _ ?_ _ ?_
  · rintro ⟨⟨statement, sumcheckStatement⟩, oracleStatement⟩ tr _ h_bad
    have h_spec :=
      verifierFinal_spec init impl params domains statement sumcheckStatement
        oracleStatement tr
    refine le_antisymm (le_trans (prEvent_mono _ _ _ ?_) h_spec.le) bot_le
    intro out _ h_checks
    exact h_bad ⟨1, rfl⟩ ⟨rfl, h_checks.1⟩
  · rintro ⟨⟨statement, sumcheckStatement⟩, oracleStatement⟩ h_stmt ⟨⟨i, h_i⟩, h_dir⟩ tr _
    interval_cases i
    · exact nomatch h_dir
    · refine le_trans (prEvent_mono _ _ _ ?_)
        (final_challenge_spec
          (domains.domain params.num_whir_rounds)
          ⟨params.num_sumcheck_rounds params.num_whir_rounds,
            params.num_sumcheck_rounds_lt (round := Fin.last _)⟩
          (params.num_queries params.num_whir_rounds)
          (δ params.num_whir_rounds)
          (domains.numVarsRec_le _)
          statement sumcheckStatement oracleStatement (tr.read 0 (by simp)) h_stmt)
      rintro c ⟨_, h_checks⟩
      simpa using h_checks

/-- Round-by-round soundness of one WHIR iteration. -/
theorem oracleReduction_rbrSoundness
    [Inhabited F] [NeZero degZ] [NeZero degX]
    (domain : Domain.SmoothCosetFftDomain log_order F)
    {log_order' : ℕ}
    (domain' : Domain.SmoothCosetFftDomain log_order' F)
    (k : Fin (num_vars + 1))
    (t : ℕ)
    (δ δ' ℓ ℓ' err : ℝ≥0)
    (h_domain : num_vars ≤ log_order)
    (h_domain' : num_vars - k ≤ log_order')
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
      (ReedSolomon.code (domain' : Fin (2 ^ log_order') ↪ F)
        (2 ^ (num_vars - k)) : Set (Fin (2 ^ log_order') → F)) δ' ℓ') :
    (oracleReduction (degZ := degZ) (degX := degX)
      oSpec domain domain' num_vars k t h_domain).verifier.rbrSoundness
      init impl
      (relationPre domain num_vars δ).language
      (relationPre domain' (num_vars - k) δ').language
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
    (degZ degX : ℕ)
    (params : FoldingParams num_vars)
    (domains : Domains F params)
    (δ ℓ err : ℕ → ℝ≥0)
    (i : Fin params.num_whir_rounds) :
    (pSpecDefeqViable (domains.domain i) (domains.domain (i + 1)) num_vars degZ degX
      params.num_sumcheck_rounds (params.num_queries i.1) i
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
    (degZ degX : ℕ)
    (params : FoldingParams num_vars)
    (domains : Domains F params)
    (δ ℓ err : ℕ → ℝ≥0) :
    (pSpecFull degZ degX params domains).ChallengeIdx → ℝ≥0 :=
  Sum.elim
    (Sum.elim
      (fun c ↦
        letI ij := seqComposeChallengeIdxToSigma c
        roundError degZ degX params domains δ ℓ err ij.1 ij.2)
      (fun _ ↦
        sumcheckError F degZ degX (ℓ params.num_whir_rounds) (err params.num_whir_rounds)) ∘
      ChallengeIdx.sumEquiv.symm)
    (fun _ ↦
      finalError (params.num_queries params.num_whir_rounds) (δ params.num_whir_rounds)) ∘
    ChallengeIdx.sumEquiv.symm

/-- Round-by-round soundness of WHIR (Theorem 5.2 of [ACFY24]). -/
theorem reductionFinalFull_rbrSoundness
    [Inhabited F] [NeZero degZ] [NeZero degX]
    (params : FoldingParams num_vars)
    (domains : Domains F params)
    (δ ℓ err : ℕ → ℝ≥0)
    (h_list : ∀ i ≤ params.num_whir_rounds, ∀ j ≤ params.num_sumcheck_rounds i,
      Code.IsListDecodable
        (ReedSolomon.code
          ((domains.domain i).subdomain j :
            Fin (2 ^ (domains.log_order i - j)) ↪ F)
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
          (2 ^ (numVarsRec num_vars params.num_sumcheck_rounds i - (j + 1)))) : ℝ≥0)) :
    (reductionFinalFull
      (degZ := degZ) (degX := degX) oSpec params domains).verifier.rbrSoundness
      init impl
      (relationRound params domains δ 0).language
      (relationFinal params domains).language
      (fullError degZ degX params domains δ ℓ err) := by
  sorry

end RoundByRound

end Soundness

end Spec

end Whir

end
