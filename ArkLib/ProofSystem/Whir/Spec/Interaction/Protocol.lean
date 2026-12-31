/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dom Henderson, František Silváši, Julian Sutherland
-/
module

public import ArkLib.ProofSystem.Whir.Spec.FoldingParams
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
  {logOrder : ℕ}
  {numVars degZ degX : ℕ}

variable (F logOrder degZ degX) in
/-- The protocol spec of a WHIR iteration: `k` sumcheck rounds, then the code switch. -/
abbrev iterationProtocolSpec (logOrder' k t : ℕ) : OracleProtocolSpec :=
  repeatProtocolSpec (fun _ ↦ sumcheckProtocolSpec F degZ degX) k
    (codeSwitchProtocolSpec F (logOrder - k) logOrder' t)

variable (F logOrder degZ degX) in
/-- The protocol spec of the last WHIR iteration: `k` sumcheck rounds, then the final round. -/
abbrev lastIterationProtocolSpec (m k t : ℕ) : OracleProtocolSpec :=
  repeatProtocolSpec (fun _ ↦ sumcheckProtocolSpec F degZ degX) k
    (finalProtocolSpec F (logOrder - k) (m - k) t)

variable (degZ degX) in
/-- The protocol spec of WHIR. -/
abbrev whirProtocolSpec (params : FoldingParams numVars) (domains : Domains F params) :
    OracleProtocolSpec :=
  repeatProtocolSpec
    (fun i ↦
      iterationProtocolSpec F (domains.logOrder i) degZ degX (domains.logOrder (i + 1))
        (params.numSumcheckRounds i) (params.numQueries i))
    params.numWhirRounds
    (lastIterationProtocolSpec F (domains.logOrder params.numWhirRounds) degZ degX
      (numVarsRec numVars params.numSumcheckRounds params.numWhirRounds)
      (params.numSumcheckRounds params.numWhirRounds)
      (params.numQueries params.numWhirRounds))

/-- A WHIR iteration, from a word on `L` to a word on `L'`. -/
def iteration
    [NeZero degZ] [NeZero degX]
    (domain : Domain.SmoothCosetFftDomain logOrder F)
    {logOrder' : ℕ}
    (domain' : Domain.SmoothCosetFftDomain logOrder' F)
    (k : Fin (numVars + 1))
    (t : ℕ)
    (h_domain : numVars ≤ logOrder) :
    OracleScript
      (CSumcheckStatement F numVars degZ degX 0) (wordSlot F logOrder).bundle
      (CSumcheckStatement F (numVars - k) degZ degX 0) (wordSlot F logOrder').bundle
      (iterationProtocolSpec F logOrder degZ degX logOrder' k t)
      (CMultilinear F numVars) (CMultilinear F (numVars - k)) :=
  protocol
    input statement
    repeat j < k, statement (CSumcheckStatement F numVars degZ degX j)
      run sumcheckRound j
    run foldOracle domain k h_domain
    run codeSwitch (domain.subdomain k) domain' t

/-- The last WHIR iteration. -/
def lastIteration
    (domain : Domain.SmoothCosetFftDomain logOrder F)
    (k : Fin (numVars + 1))
    (t : ℕ)
    (h_domain : numVars ≤ logOrder) :
    OracleScript
      (CSumcheckStatement F numVars degZ degX 0) (wordSlot F logOrder).bundle
      Unit OracleBundle.empty
      (lastIterationProtocolSpec F logOrder degZ degX numVars k t)
      (CMultilinear F numVars) (CMultilinear F (numVars - k)) :=
  protocol
    input statement
    repeat j < k, statement (CSumcheckStatement F numVars degZ degX j)
      run sumcheckRound j
    run foldOracle domain k h_domain
    run finalRound (domain.subdomain k) t

/-- WHIR on the domains `Lᵢ`: one iteration from `Lᵢ` to `Lᵢ₊₁` for each
`i < params.numWhirRounds`, then the last iteration on the last domain. -/
def whir
    [NeZero degZ] [NeZero degX]
    (params : FoldingParams numVars)
    (domains : Domains F params) :
    OracleScript
      (CSumcheckStatement F numVars degZ degX 0) (wordSlot F (domains.logOrder 0)).bundle
      Unit OracleBundle.empty
      (whirProtocolSpec degZ degX params domains)
      (CMultilinear F numVars)
      (CMultilinear F
        (numVarsRec numVars params.numSumcheckRounds (params.numWhirRounds + 1))) :=
  protocol
    input statement
    repeat i < params.numWhirRounds,
        statement
          (CSumcheckStatement F (numVarsRec numVars params.numSumcheckRounds i) degZ degX 0),
        oracles (wordSlot F (domains.logOrder i)).bundle,
        witness (CMultilinear F (numVarsRec numVars params.numSumcheckRounds i)),
        protocol
          iterationProtocolSpec F (domains.logOrder i) degZ degX (domains.logOrder (i + 1))
            (params.numSumcheckRounds i) (params.numQueries i)
      run iteration
        (domains.domain i)
        (domains.domain (i + 1))
        ⟨params.numSumcheckRounds i, params.numSumcheckRounds_lt (round := i.castSucc)⟩
        (params.numQueries i)
        (domains.numVarsRec_le i)
    run lastIteration
      (domains.domain params.numWhirRounds)
      ⟨params.numSumcheckRounds params.numWhirRounds,
        params.numSumcheckRounds_lt (round := Fin.last _)⟩
      (params.numQueries params.numWhirRounds)
      (domains.numVarsRec_le _)

end Spec

end Whir

end
