/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dom Henderson, František Silváši, Julian Sutherland
-/
module

public import ArkLib.ProofSystem.Whir.Spec.Shared.FoldingParams
public import ArkLib.ProofSystem.Whir.Spec.Interaction.Rounds

/-! # WHIR as one `Choreo` script

## Correspondence with [ACFY24]

* `whir`: Construction 5.1.

## References

* [Arnon, G., Chiesa, A., Fenzi, G., and Yogev, E., *WHIR: Reed–Solomon Proximity Testing
    with Super-Fast Verification*][ACFY24]
-/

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
/-- The protocol spec of a WHIR iteration: `k` sumcheck rounds, then the code switch. -/
abbrev iterationProtocolSpec (log_order' k t : ℕ) : OracleProtocolSpec :=
  repeatProtocolSpec (fun _ ↦ sumcheckProtocolSpec F degZ degX) k
    (codeSwitchProtocolSpec F (log_order - k) log_order' t)

variable (F log_order degZ degX) in
/-- The protocol spec of the last WHIR iteration: `k` sumcheck rounds, then the final round. -/
abbrev lastIterationProtocolSpec (m k t : ℕ) : OracleProtocolSpec :=
  repeatProtocolSpec (fun _ ↦ sumcheckProtocolSpec F degZ degX) k
    (finalProtocolSpec F (log_order - k) (m - k) t)

variable (degZ degX) in
/-- The protocol spec of WHIR. -/
abbrev whirProtocolSpec (params : FoldingParams num_vars) (domains : Domains F params) :
    OracleProtocolSpec :=
  repeatProtocolSpec
    (fun i ↦
      iterationProtocolSpec F (domains.log_order i) degZ degX (domains.log_order (i + 1))
        (params.num_sumcheck_rounds i) (params.num_queries i))
    params.num_whir_rounds
    (lastIterationProtocolSpec F (domains.log_order params.num_whir_rounds) degZ degX
      (numVarsRec num_vars params.num_sumcheck_rounds params.num_whir_rounds)
      (params.num_sumcheck_rounds params.num_whir_rounds)
      (params.num_queries params.num_whir_rounds))

/-- A WHIR iteration, from a word on `L` to a word on `L'`. -/
def iteration
    [NeZero degZ] [NeZero degX]
    (domain : Domain.SmoothCosetFftDomain log_order F)
    {log_order' : ℕ}
    (domain' : Domain.SmoothCosetFftDomain log_order' F)
    (k : Fin (num_vars + 1))
    (t : ℕ)
    (h_domain : num_vars ≤ log_order) :
    OracleScript
      (CSumcheckStatement F num_vars degZ degX 0) (wordSlot F log_order).bundle
      (CSumcheckStatement F (num_vars - k) degZ degX 0) (wordSlot F log_order').bundle
      (iterationProtocolSpec F log_order degZ degX log_order' k t)
      (CMultilinear F num_vars) (CMultilinear F (num_vars - k)) :=
  protocol
    input statement
    repeat j < k, statement (CSumcheckStatement F num_vars degZ degX j)
      run sumcheckRound j
    run foldOracle domain k h_domain
    run codeSwitch (domain.subdomain k) domain' t

/-- The last WHIR iteration. -/
def lastIteration
    (domain : Domain.SmoothCosetFftDomain log_order F)
    (k : Fin (num_vars + 1))
    (t : ℕ)
    (h_domain : num_vars ≤ log_order) :
    OracleScript
      (CSumcheckStatement F num_vars degZ degX 0) (wordSlot F log_order).bundle
      Unit OracleBundle.empty
      (lastIterationProtocolSpec F log_order degZ degX num_vars k t)
      (CMultilinear F num_vars) (CMultilinear F (num_vars - k)) :=
  protocol
    input statement
    repeat j < k, statement (CSumcheckStatement F num_vars degZ degX j)
      run sumcheckRound j
    run foldOracle domain k h_domain
    run finalRound (domain.subdomain k) t

/-- WHIR on the domains `Lᵢ`: one iteration from `Lᵢ` to `Lᵢ₊₁` for each
`i < params.num_whir_rounds`, then the last iteration on the last domain. -/
def whir
    [NeZero degZ] [NeZero degX]
    (params : FoldingParams num_vars)
    (domains : Domains F params) :
    OracleScript
      (CSumcheckStatement F num_vars degZ degX 0) (wordSlot F (domains.log_order 0)).bundle
      Unit OracleBundle.empty
      (whirProtocolSpec degZ degX params domains)
      (CMultilinear F num_vars)
      (CMultilinear F
        (numVarsRec num_vars params.num_sumcheck_rounds (params.num_whir_rounds + 1))) :=
  protocol
    input statement
    repeat i < params.num_whir_rounds,
        statement
          (CSumcheckStatement F (numVarsRec num_vars params.num_sumcheck_rounds i) degZ degX 0),
        oracles (wordSlot F (domains.log_order i)).bundle,
        witness (CMultilinear F (numVarsRec num_vars params.num_sumcheck_rounds i)),
        protocol
          iterationProtocolSpec F (domains.log_order i) degZ degX (domains.log_order (i + 1))
            (params.num_sumcheck_rounds i) (params.num_queries i)
      run iteration
        (domains.domain i)
        (domains.domain (i + 1))
        ⟨params.num_sumcheck_rounds i, params.num_sumcheck_rounds_lt (round := i.castSucc)⟩
        (params.num_queries i)
        (domains.numVarsRec_le i)
    run lastIteration
      (domains.domain params.num_whir_rounds)
      ⟨params.num_sumcheck_rounds params.num_whir_rounds,
        params.num_sumcheck_rounds_lt (round := Fin.last _)⟩
      (params.num_queries params.num_whir_rounds)
      (domains.numVarsRec_le _)

end Spec

end Whir

end
