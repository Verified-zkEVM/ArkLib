/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dom Henderson, František Silváši, Julian Sutherland
-/
module

public import ArkLib.Interactive.Choreo.Notation
public import ArkLib.ProofSystem.Sumcheck.Spec.SingleRound
public import ArkLib.ProofSystem.Whir.Spec.Shared.Folding
public import ArkLib.ProofSystem.Whir.Spec.Shared.Transition

/-! # WHIR: the rounds as `Choreo` scripts -/

@[expose]
public section

namespace Whir

namespace Spec

open Interactive Interactive.Choreo Polynomial MvPolynomial
open scoped Interactive.Choreo.ProtocolNotation

variable {F : Type} [Field F] [DecidableEq F]
  {log_order : ℕ}
  {num_vars degZ degX : ℕ}

variable (F) in
/-- A word on a domain of size `2 ^ log_order`, queried by index. -/
@[reducible]
def wordSlot (log_order : ℕ) : OracleSlot :=
  ⟨Fin (2 ^ log_order) → F, OracleInterface.instFunction⟩

variable (F) in
/-- A WHIR statement after `k` sumcheck rounds, with their challenges. -/
abbrev SumcheckStatement (num_vars degZ degX k : ℕ) : Type :=
  Statement F num_vars degZ degX × (Fin k → F)

/-- `Fold(f, α)` at the points `zs`, read from the oracle `f`. -/
def readFold
    {c₀ c : OracleScope} [PrefixOf c₀ c]
    (domain : Domain.SmoothCosetFftDomain log_order F)
    (f : OracleHandle c₀ (wordSlot F log_order))
    {k : ℕ}
    (α : Fin k → F)
    {t : ℕ}
    (zs : Fin t → Fin (2 ^ (log_order - k))) :
    VerifierComp c (Fin t → F) :=
  VerifierComp.ofFn t fun j ↦ foldAtPointRec domain (fun i ↦ VerifierComp.query f i) α (zs j)

variable (F degZ degX) in
/-- The protocol spec of a sumcheck round: the round polynomial, then a challenge. -/
abbrev sumcheckProtocolSpec : OracleProtocolSpec :=
  OracleProtocolSpec.message (Polynomial.degreeLE F (degZ + degX : ℕ)) fun _ ↦
    OracleProtocolSpec.challenge F OracleProtocolSpec.done

variable (F log_order) in
/-- The protocol spec of a fold round: the folded word, the out-of-domain sample and its answer,
then the shift queries and the combination randomness. -/
abbrev foldProtocolSpec (k t : ℕ) : OracleProtocolSpec :=
  OracleProtocolSpec.oracle (Fin (2 ^ (log_order - k)) → F) OracleInterface.instFunction <|
    OracleProtocolSpec.challenge F <|
      OracleProtocolSpec.message F fun _ ↦
        OracleProtocolSpec.challenge ((Fin t → Fin (2 ^ (log_order - k))) × F)
          OracleProtocolSpec.done

variable (F log_order) in
/-- The protocol spec of the final round: the final polynomial, then the final queries. -/
abbrev finalProtocolSpec (m k t : ℕ) : OracleProtocolSpec :=
  OracleProtocolSpec.message (F⦃≤ 1⦄[X Fin m]) fun _ ↦
    OracleProtocolSpec.challenge (Fin t → Fin (2 ^ (log_order - k))) OracleProtocolSpec.done

/-- Sumcheck round `j` of `k`. -/
noncomputable def sumcheckRound
    {k : Fin (num_vars + 1)}
    (j : Fin k) :
    OracleScript
      (SumcheckStatement F num_vars degZ degX j) (wordSlot F log_order).bundle
      (SumcheckStatement F num_vars degZ degX (j + 1)) (wordSlot F log_order).bundle
      (sumcheckProtocolSpec F degZ degX)
      (WitnessPreSumcheck F num_vars) (WitnessPreSumcheck F num_vars) :=
  protocol
    input (statement, α), oracles f, witness w
    prover sends h : Polynomial.degreeLE F (degZ + degX : ℕ) :=
      Sumcheck.Spec.SingleRound.projectedRoundPolynomial F num_vars (degZ + degX)
        (booleanDomain F) (j.castLE (by omega)) α
        (Witness.composePolynomials w.f_hat statement.weightPolynomial)
    verifier checks "sum" : h.val.eval 0 + h.val.eval 1 = statement.target
    verifier sends challenge a : F
    output ({ statement with target := h.val.eval a }, Fin.snoc α a), oracles f, witness w

/-- The fold round. -/
noncomputable def foldRound
    [NeZero degZ] [NeZero degX]
    (domain : Domain.SmoothCosetFftDomain log_order F)
    (k : Fin (num_vars + 1))
    (t : ℕ) :
    OracleScript
      (SumcheckStatement F num_vars degZ degX k) (wordSlot F log_order).bundle
      (SumcheckStatement F (num_vars - k) degZ degX 0) (wordSlot F (log_order - k)).bundle
      (foldProtocolSpec F log_order k t)
      (WitnessPreSumcheck F num_vars) (WitnessPreSumcheck F (num_vars - k)) :=
  protocol
    input (statement, α), oracles f, witness w
    prover sends oracle g : Fin (2 ^ (log_order - k)) → F :=
      encode (domain.subdomain k) (foldMle k w.f_hat α)
    verifier sends challenge z0 : F
    prover sends y0 : F := (foldMle k w.f_hat α).val.eval (powPoint (num_vars - k) z0)
    verifier sends challenge c : (Fin t → Fin (2 ^ (log_order - k))) × F
    verifier runs vals := readFold domain f α c.1
    output (nextStatement domain k statement statement.target α z0 y0 c.1 c.2 vals, Fin.elim0),
      oracles g, witness ⟨foldMle k w.f_hat α⟩

/-- The final round. -/
noncomputable def finalRound
    (domain : Domain.SmoothCosetFftDomain log_order F)
    (k : Fin (num_vars + 1))
    (t : ℕ) :
    OracleScript
      (SumcheckStatement F num_vars degZ degX k) (wordSlot F log_order).bundle
      Unit OracleBundle.empty
      (finalProtocolSpec F log_order (num_vars - k) k t)
      (WitnessPreSumcheck F num_vars) (WitnessPreSumcheck F num_vars) :=
  protocol
    input (statement, α), oracles f, witness w
    prover sends f_hat : F⦃≤ 1⦄[X Fin (num_vars - k)] := foldMle k w.f_hat α
    verifier sends challenge rs : Fin t → Fin (2 ^ (log_order - k))
    verifier runs vals := readFold domain f α rs
    verifier checks "final" : finalCheck domain k statement statement.target α f_hat rs vals
    output ()

end Spec

end Whir

end
