/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dom Henderson, František Silváši, Julian Sutherland
-/
module

public import ArkLib.ProofSystem.Whir.Spec.Shared.FoldingParams
public import ArkLib.ProofSystem.Whir.Spec.Interaction.Rounds

/-! # WHIR as one `Choreo` script -/

@[expose]
public section

namespace Whir

namespace Spec

open Interactive Interactive.Choreo PFunctor
open scoped Interactive.Choreo.ProtocolNotation

variable {F : Type} [Field F] [DecidableEq F]
  {log_order : ℕ}
  {num_vars degZ degX : ℕ}

variable (F log_order degZ degX) in
/-- The protocol spec of a WHIR iteration: `k` sumcheck rounds, then the fold round. -/
abbrev iterationProtocolSpec (k t : ℕ) : OracleProtocolSpec :=
  repeatProtocolSpec (fun _ ↦ sumcheckProtocolSpec F degZ degX) k (foldProtocolSpec F log_order k t)

variable (F log_order degZ degX) in
/-- The protocol spec of the last WHIR iteration: `k` sumcheck rounds, then the final round. -/
abbrev lastIterationProtocolSpec (m k t : ℕ) : OracleProtocolSpec :=
  repeatProtocolSpec (fun _ ↦ sumcheckProtocolSpec F degZ degX) k
    (finalProtocolSpec F log_order (m - k) k t)

variable (F log_order degZ degX) in
/-- The protocol spec of WHIR. -/
abbrev whirProtocolSpec (params : FoldingParams num_vars) : OracleProtocolSpec :=
  repeatProtocolSpec
    (fun i ↦
      iterationProtocolSpec F (subdomainRec_aux log_order params.num_sumcheck_rounds i) degZ degX
        (params.num_sumcheck_rounds i) (params.num_queries i))
    params.num_whir_rounds
    (lastIterationProtocolSpec F
      (subdomainRec_aux log_order params.num_sumcheck_rounds params.num_whir_rounds) degZ degX
      (numVarsRec num_vars params.num_sumcheck_rounds params.num_whir_rounds)
      (params.num_sumcheck_rounds params.num_whir_rounds)
      (params.num_queries params.num_whir_rounds))

/-- A WHIR iteration. -/
noncomputable def iteration
    [NeZero degZ] [NeZero degX]
    (domain : Domain.SmoothCosetFftDomain log_order F)
    (k : Fin (num_vars + 1))
    (t : ℕ) :
    OracleScript
      (SumcheckStatement F num_vars degZ degX 0) (wordSlot F log_order).bundle
      (SumcheckStatement F (num_vars - k) degZ degX 0) (wordSlot F (log_order - k)).bundle
      (iterationProtocolSpec F log_order degZ degX k t)
      (WitnessPreSumcheck F num_vars) (WitnessPreSumcheck F (num_vars - k)) :=
  protocol
    input statement
    repeat j < k, statement (SumcheckStatement F num_vars degZ degX j)
      run sumcheckRound j
    run foldRound domain k t

/-- The last WHIR iteration. -/
noncomputable def lastIteration
    (domain : Domain.SmoothCosetFftDomain log_order F)
    (k : Fin (num_vars + 1))
    (t : ℕ) :
    OracleScript
      (SumcheckStatement F num_vars degZ degX 0) (wordSlot F log_order).bundle
      Unit OracleBundle.empty
      (lastIterationProtocolSpec F log_order degZ degX num_vars k t)
      (WitnessPreSumcheck F num_vars) (WitnessPreSumcheck F num_vars) :=
  protocol
    input statement
    repeat j < k, statement (SumcheckStatement F num_vars degZ degX j)
      run sumcheckRound j
    run finalRound domain k t

/-- WHIR (Construction 5.1 of [ACFY24b]). -/
noncomputable def whir
    [NeZero degZ] [NeZero degX]
    (domain : Domain.SmoothCosetFftDomain log_order F)
    (params : FoldingParams num_vars) :
    OracleScript
      (SumcheckStatement F num_vars degZ degX 0) (wordSlot F log_order).bundle
      Unit OracleBundle.empty
      (whirProtocolSpec F log_order degZ degX params)
      (WitnessPreSumcheck F num_vars)
      (WitnessPreSumcheck F
        (numVarsRec num_vars params.num_sumcheck_rounds params.num_whir_rounds)) :=
  protocol
    input statement
    repeat i < params.num_whir_rounds,
        statement
          (SumcheckStatement F (numVarsRec num_vars params.num_sumcheck_rounds i) degZ degX 0),
        oracles (wordSlot F (subdomainRec_aux log_order params.num_sumcheck_rounds i)).bundle,
        witness (WitnessPreSumcheck F (numVarsRec num_vars params.num_sumcheck_rounds i)),
        protocol
          iterationProtocolSpec F (subdomainRec_aux log_order params.num_sumcheck_rounds i)
            degZ degX (params.num_sumcheck_rounds i) (params.num_queries i)
      run iteration
        (subdomainRec domain params.num_sumcheck_rounds i)
        ⟨params.num_sumcheck_rounds i, params.num_sumcheck_rounds_lt (round := i.castSucc)⟩
        (params.num_queries i)
    run lastIteration
      (subdomainRec domain params.num_sumcheck_rounds params.num_whir_rounds)
      ⟨params.num_sumcheck_rounds params.num_whir_rounds,
        params.num_sumcheck_rounds_lt (round := Fin.last _)⟩
      (params.num_queries params.num_whir_rounds)

end Spec

end Whir

end
