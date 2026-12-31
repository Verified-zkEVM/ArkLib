/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dom Henderson, František Silváši, Julian Sutherland
-/
module

public import ArkLib.Interactive.Choreo.Completeness
public import ArkLib.ProofSystem.Whir.Spec.Interaction.CarrierHonest
public import ArkLib.ProofSystem.Whir.Spec.Interaction.Protocol

/-!
# WHIR: perfect completeness

Perfect completeness of the computable WHIR scripts. The relations are `cRoundRelation` and
`cRelation`, the preimages under `toSpec` of the relations of the specification.

## References

* [Arnon, G., Chiesa, A., Fenzi, G., and Yogev, E., *WHIR: Reed–Solomon Proximity Testing
    with Super-Fast Verification*][ACFY24]
-/

@[expose]
public section

namespace Whir

namespace Spec

open Interactive Interactive.Choreo OracleComp Polynomial MvPolynomial
open Sumcheck.Impl.Representation (evaluate toMessage evaluate_eq)

variable {F : Type} [Field F] [DecidableEq F]
  {logOrder : ℕ}
  {numVars degZ degX : ℕ}

section Rounds

/-- Perfect completeness of sumcheck round `j`. -/
theorem sumcheckRound_perfectlyComplete (domain : Domain.SmoothCosetFftDomain logOrder F)
    {k : Fin (numVars + 1)} (j : Fin k) :
    PerfectlyComplete (sumcheckRound (degZ := degZ) (degX := degX) (logOrder := logOrder) j)
      (cRoundRelation domain j) (cRoundRelation domain (j + 1)) := by
  rintro ⟨⟨statement, α⟩, f⟩ w h_rel obs h_obs
  obtain ⟨h_sum, h_next⟩ := cHonest_sumcheckRound domain j statement α f w h_rel
  simp only [Choreo.jointRun, sumcheckRound, withInputOracles, Choreo.jointRunAux_send,
    Choreo.jointRunAux_check, Choreo.jointRunAux_challenge, Choreo.jointRunAux_proverUpdate,
    Choreo.jointRunAux_finish, Choreo.liftUnif_pure, pure_bind, simulateQ_pure, support_bind,
    support_pure, Set.mem_iUnion, Set.mem_singleton_iff, exists_prop,
    Choreo.support_simulateQ_liftChalMessage, Choreo.support_drawRootChal, Set.mem_univ,
    true_and, VerifierComp.eval_monadPure] at h_obs
  obtain ⟨_, ⟨a, rfl⟩, rfl⟩ := h_obs
  exact ⟨by simpa using h_sum, h_next a⟩

/-- Perfect completeness of `foldOracle`. -/
theorem foldOracle_perfectlyComplete (domain : Domain.SmoothCosetFftDomain logOrder F)
    (k : Fin (numVars + 1)) (h_domain : numVars ≤ logOrder) :
    PerfectlyComplete (foldOracle (degZ := degZ) (degX := degX) domain k h_domain)
      (cRoundRelation domain k) (cRelation (domain.subdomain k)) := by
  classical
  rintro ⟨⟨statement, α⟩, f⟩ w h_rel obs h_obs
  simp only [Choreo.jointRun, foldOracle, withInputOracles, Choreo.jointRunAux_proverUpdate,
    Choreo.jointRunAux_finish, Choreo.liftUnif_pure, pure_bind, support_pure,
    Set.mem_singleton_iff, VerifierComp.eval_monadPure] at h_obs
  subst h_obs
  refine ⟨rfl, ?_⟩
  have h := cHonest_foldOracle domain k h_domain statement α f w h_rel
  rwa [← foldAtPointRec_eq_iteratedFoldWord domain f α (by omega)] at h

/-- Perfect completeness of the code switch. -/
theorem codeSwitch_perfectlyComplete [NeZero degZ] [NeZero degX]
    (domain : Domain.SmoothCosetFftDomain logOrder F) {logOrder' : ℕ}
    (domain' : Domain.SmoothCosetFftDomain logOrder' F) (t : ℕ) :
    PerfectlyComplete
      (codeSwitch (numVars := numVars) (degZ := degZ) (degX := degX) domain domain' t)
      (cRelation domain) (cRoundRelation domain' 0) := by
  classical
  rintro ⟨statement, f⟩ w h_rel obs h_obs
  simp only [Choreo.jointRun, codeSwitch, withInputOracles, Choreo.jointRunAux_send,
    Choreo.jointRunAux_sendOracle, Choreo.jointRunAux_challenge,
    Choreo.jointRunAux_proverUpdate, Choreo.jointRunAux_finish, Choreo.liftUnif_pure, pure_bind,
    simulateQ_pure, support_bind, support_pure, Set.mem_iUnion, Set.mem_singleton_iff,
    exists_prop, Choreo.support_simulateQ_liftChalMessage,
    Choreo.support_simulateQ_liftChalChallenge, Choreo.support_simulateQ_liftChalOracle,
    Choreo.support_drawRootChal, Set.mem_univ, true_and, VerifierComp.eval_monadBind,
    VerifierComp.eval_monadPure] at h_obs
  obtain ⟨_, ⟨z0, _, ⟨_, ⟨c, rfl⟩, rfl⟩, rfl⟩, rfl⟩ := h_obs
  rw [VerifierComp.eval_ofFn_of_checks_eq_nil _ _ _ fun _ ↦ rfl]
  exact ⟨rfl, cHonest_codeSwitch domain domain' statement f w h_rel z0 c⟩

/-- Perfect completeness of the final round. -/
theorem finalRound_perfectlyComplete (domain : Domain.SmoothCosetFftDomain logOrder F)
    (t : ℕ) :
    PerfectlyComplete
      (finalRound (numVars := numVars) (degZ := degZ) (degX := degX) domain t)
      (cRelation domain) Set.univ := by
  rintro ⟨statement, f⟩ w h_rel obs h_obs
  simp only [Choreo.jointRun, finalRound, withInputOracles, Choreo.jointRunAux_send,
    Choreo.jointRunAux_challenge, Choreo.jointRunAux_finish, Choreo.liftUnif_pure, pure_bind,
    simulateQ_pure, support_bind, support_pure, Set.mem_iUnion, Set.mem_singleton_iff,
    exists_prop, Choreo.support_simulateQ_liftChalMessage, Choreo.support_drawRootChal,
    Set.mem_univ, true_and, VerifierComp.eval_monadBind, VerifierComp.eval_check,
    VerifierComp.eval_monadPure] at h_obs
  obtain ⟨_, ⟨rs, rfl⟩, rfl⟩ := h_obs
  refine ⟨?_, Set.mem_univ _⟩
  rw [VerifierComp.eval_ofFn_of_checks_eq_nil _ _ _ fun _ ↦ rfl]
  simp only [List.append_nil, List.nil_append, List.all_cons, List.all_nil, Bool.and_true,
    Bool.true_and, decide_eq_true_eq, ite_eq_left_iff, reduceCtorEq, imp_false, Decidable.not_not]
  exact cHonest_finalRound domain statement f w h_rel rs

end Rounds

section Protocol

/-- Perfect completeness of a WHIR iteration. -/
theorem iteration_perfectlyComplete [NeZero degZ] [NeZero degX]
    (domain : Domain.SmoothCosetFftDomain logOrder F) {logOrder' : ℕ}
    (domain' : Domain.SmoothCosetFftDomain logOrder' F) (k : Fin (numVars + 1)) (t : ℕ)
    (h_domain : numVars ≤ logOrder) :
    PerfectlyComplete (iteration (degZ := degZ) (degX := degX) domain domain' k t h_domain)
      (cRoundRelation domain 0) (cRoundRelation domain' 0) :=
  PerfectlyComplete.repeatUp (m := .oracle)
    (T := fun j ↦ CSumcheckStatement F numVars degZ degX j)
    (B := fun _ ↦ (wordSlot F logOrder).bundle)
    (W := fun _ ↦ CMultilinear F numVars)
    (p := fun _ ↦ sumcheckProtocolSpec F degZ degX)
    k (body := fun j x ↦ sumcheckRound j x)
    (tail := fun x ↦ (foldOracle domain k h_domain x).bind fun y ↦
      codeSwitch (domain.subdomain k) domain' t y)
    (cRoundRelation domain)
    (fun j ↦ sumcheckRound_perfectlyComplete domain j)
    ((foldOracle_perfectlyComplete domain k h_domain).bind
      (codeSwitch_perfectlyComplete (domain.subdomain k) domain' t))

/-- Perfect completeness of the last WHIR iteration. -/
theorem lastIteration_perfectlyComplete (domain : Domain.SmoothCosetFftDomain logOrder F)
    (k : Fin (numVars + 1)) (t : ℕ) (h_domain : numVars ≤ logOrder) :
    PerfectlyComplete (lastIteration (degZ := degZ) (degX := degX) domain k t h_domain)
      (cRoundRelation domain 0) Set.univ :=
  PerfectlyComplete.repeatUp (m := .oracle)
    (T := fun j ↦ CSumcheckStatement F numVars degZ degX j)
    (B := fun _ ↦ (wordSlot F logOrder).bundle)
    (W := fun _ ↦ CMultilinear F numVars)
    (p := fun _ ↦ sumcheckProtocolSpec F degZ degX)
    k (body := fun j x ↦ sumcheckRound j x)
    (tail := fun x ↦ (foldOracle domain k h_domain x).bind fun y ↦
      finalRound (domain.subdomain k) t y)
    (cRoundRelation domain)
    (fun j ↦ sumcheckRound_perfectlyComplete domain j)
    ((foldOracle_perfectlyComplete domain k h_domain).bind
      (finalRound_perfectlyComplete (domain.subdomain k) t))

/-- Perfect completeness of WHIR. -/
theorem whir_perfectlyComplete [NeZero degZ] [NeZero degX]
    (params : FoldingParams numVars) (domains : Domains F params) :
    PerfectlyComplete (whir (degZ := degZ) (degX := degX) params domains)
      (cRoundRelation (domains.domain 0) 0) Set.univ :=
  PerfectlyComplete.repeatUp (m := .oracle)
    (T := fun i ↦
      CSumcheckStatement F (numVarsRec numVars params.numSumcheckRounds i) degZ degX 0)
    (B := fun i ↦ (wordSlot F (domains.logOrder i)).bundle)
    (W := fun i ↦ CMultilinear F (numVarsRec numVars params.numSumcheckRounds i))
    (p := fun i ↦
      iterationProtocolSpec F (domains.logOrder i) degZ degX (domains.logOrder (i + 1))
        (params.numSumcheckRounds i) (params.numQueries i))
    params.numWhirRounds
    (body := fun i x ↦
      iteration (domains.domain i) (domains.domain (i + 1))
        ⟨params.numSumcheckRounds i, params.numSumcheckRounds_lt (round := i.castSucc)⟩
        (params.numQueries i) (domains.numVarsRec_le i) x)
    (tail := fun x ↦
      lastIteration (domains.domain params.numWhirRounds)
        ⟨params.numSumcheckRounds params.numWhirRounds,
          params.numSumcheckRounds_lt (round := Fin.last _)⟩
        (params.numQueries params.numWhirRounds) (domains.numVarsRec_le _) x)
    (fun i ↦ cRoundRelation (domains.domain i) 0)
    (fun i ↦
      iteration_perfectlyComplete _ _ _ _ (domains.numVarsRec_le i))
    (lastIteration_perfectlyComplete _ _ _ (domains.numVarsRec_le _))

/-- Completeness of WHIR with error `0`, for every challenge oracle. -/
theorem whir_completeness [NeZero degZ] [NeZero degX]
    (params : FoldingParams numVars) (domains : Domains F params)
    (oracle : StatefulOracle unifSpec
      (challengeSpec oracleRoles (whirProtocolSpec degZ degX params domains))) :
    (Choreo.oracleReduction
      (whir (degZ := degZ) (degX := degX) params domains)).completenessWithOracle
      oracle (cRoundRelation (domains.domain 0) 0) Set.univ 0 :=
  (whir_perfectlyComplete params domains).completeness oracle

end Protocol

end Spec

end Whir

end
