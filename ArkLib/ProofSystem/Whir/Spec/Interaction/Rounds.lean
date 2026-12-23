/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dom Henderson, František Silváši, Julian Sutherland
-/
module

public import ArkLib.Interactive.Choreo.Notation
public import ArkLib.ProofSystem.Whir.Spec.Interaction.Basic
public import ArkLib.ProofSystem.Whir.Spec.Interaction.Carrier

/-!
# WHIR: the rounds as `Choreo` scripts

The four rounds of WHIR compute on the carriers of `Carrier.lean`: the statement holds a
`CWeightPolynomial`, the witness and the final message are `CMultilinear`s, and the sumcheck
message is a `CRoundMessage`. The scripts are computable.
-/

@[expose]
public section

namespace Whir

namespace Spec

open Interactive Interactive.Choreo Polynomial MvPolynomial
open scoped Interactive.Choreo.ProtocolNotation
open Sumcheck.Impl.Representation (evaluate)

variable {F : Type} [Field F] [DecidableEq F]
  {log_order : ℕ}
  {num_vars degZ degX : ℕ}

variable (F degZ degX) in
/-- The protocol spec of a sumcheck round: the round polynomial, then a challenge. -/
abbrev sumcheckProtocolSpec : OracleProtocolSpec :=
  OracleProtocolSpec.message (CRoundMessage F (degZ + degX)) fun _ ↦
    OracleProtocolSpec.challenge F OracleProtocolSpec.done

variable (F log_order) in
/-- The protocol spec of a code switch: the new word, the out-of-domain sample and its answer,
then the shift queries and the combination randomness. -/
abbrev codeSwitchProtocolSpec (log_order' t : ℕ) : OracleProtocolSpec :=
  OracleProtocolSpec.oracle (Fin (2 ^ log_order') → F) OracleInterface.instFunction <|
    OracleProtocolSpec.challenge F <|
      OracleProtocolSpec.message F fun _ ↦
        OracleProtocolSpec.challenge ((Fin t → Fin (2 ^ log_order)) × F)
          OracleProtocolSpec.done

variable (F log_order) in
/-- The protocol spec of the final round: the final polynomial, then the final queries. -/
abbrev finalProtocolSpec (m t : ℕ) : OracleProtocolSpec :=
  OracleProtocolSpec.message (CMultilinear F m) fun _ ↦
    OracleProtocolSpec.challenge (Fin t → Fin (2 ^ log_order)) OracleProtocolSpec.done

/-- Sumcheck round `j` of `k`. The prover computes the round polynomial of `ŵ(f̂(X), X)` in
coefficient form, and the verifier evaluates it. -/
def sumcheckRound {k : Fin (num_vars + 1)} (j : Fin k) :
    OracleScript
      (CSumcheckStatement F num_vars degZ degX j) (wordSlot F log_order).bundle
      (CSumcheckStatement F num_vars degZ degX (j + 1)) (wordSlot F log_order).bundle
      (sumcheckProtocolSpec F degZ degX)
      (CMultilinear F num_vars) (CMultilinear F num_vars) :=
  protocol
    input (statement, α), oracles f, witness w
    prover sends h : CRoundMessage F (degZ + degX) :=
      roundMessageC j α w statement.weightPolynomial
    verifier checks "sum" :
      evaluate F (degZ + degX) h 0 + evaluate F (degZ + degX) h 1 = statement.target
    verifier sends challenge a : F
    output ({ statement with target := evaluate F (degZ + degX) h a }, Fin.snoc α a),
      oracles f, witness w

/-- The end of the sumcheck: the claim is on the virtual oracle `Fold(f, α)`. -/
def foldOracle (domain : Domain.SmoothCosetFftDomain log_order F) (k : Fin (num_vars + 1))
    (h_domain : num_vars ≤ log_order) :
    OracleScript
      (CSumcheckStatement F num_vars degZ degX k) (wordSlot F log_order).bundle
      (CStatement F (num_vars - k) degZ degX) (wordSlot F (log_order - k)).bundle
      OracleProtocolSpec.done
      (CMultilinear F num_vars) (CMultilinear F (num_vars - k)) :=
  protocol
    input (statement, α), oracles f, witness w
    output ⟨statement.target, statement.weightPolynomial.fold α⟩,
      oracles (foldMap domain α (by omega)).comp f,
      witness w.fixPrefix k α

/-- The code switch, from a word on `L` to a word on `L'`. -/
def codeSwitch [NeZero degZ] [NeZero degX]
    (domain : Domain.SmoothCosetFftDomain log_order F) {log_order' : ℕ}
    (domain' : Domain.SmoothCosetFftDomain log_order' F) (t : ℕ) :
    OracleScript
      (CStatement F num_vars degZ degX) (wordSlot F log_order).bundle
      (CSumcheckStatement F num_vars degZ degX 0) (wordSlot F log_order').bundle
      (codeSwitchProtocolSpec F log_order log_order' t)
      (CMultilinear F num_vars) (CMultilinear F num_vars) :=
  protocol
    input statement, oracles f, witness w
    prover sends oracle g : Fin (2 ^ log_order') → F := w.encode domain'
    verifier sends challenge z0 : F
    prover sends y0 : F := w.evalPow z0
    verifier sends challenge c : (Fin t → Fin (2 ^ log_order)) × F
    verifier queries vals j : F := f (c.1 j) for j < t
    output
      (cNextStatement domain statement.weightPolynomial statement.target z0 y0 c.1 c.2 vals,
        Fin.elim0),
      oracles g, witness w

/-- The final round. -/
def finalRound (domain : Domain.SmoothCosetFftDomain log_order F) (t : ℕ) :
    OracleScript
      (CStatement F num_vars degZ degX) (wordSlot F log_order).bundle
      Unit OracleBundle.empty
      (finalProtocolSpec F log_order num_vars t)
      (CMultilinear F num_vars) (CMultilinear F num_vars) :=
  protocol
    input statement, oracles f, witness w
    prover sends f_hat : CMultilinear F num_vars := w
    verifier sends challenge rs : Fin t → Fin (2 ^ log_order)
    verifier queries vals ℓ : F := f (rs ℓ) for ℓ < t
    verifier checks "final" :
      cFinalCheck domain statement.weightPolynomial statement.target f_hat rs vals
    output ()

end Spec

end Whir

end
