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

## References

* [Arnon, G., Chiesa, A., Fenzi, G., and Yogev, E., *WHIR: Reed–Solomon Proximity Testing
    with Super-Fast Verification*][ACFY24]
-/

@[expose]
public section

namespace Whir

namespace Spec

open Interactive Interactive.Choreo Polynomial MvPolynomial
open scoped Interactive.Choreo.ProtocolNotation
open Sumcheck.Impl.Representation (evaluate)

variable {F : Type} [Field F] [DecidableEq F]
  {logOrder : ℕ}
  {numVars degZ degX : ℕ}

variable (F degZ degX) in
/-- The protocol spec of a sumcheck round: the round polynomial, then a challenge. -/
abbrev sumcheckProtocolSpec : OracleProtocolSpec :=
  OracleProtocolSpec.message (CRoundMessage F (degZ + degX)) fun _ ↦
    OracleProtocolSpec.challenge F OracleProtocolSpec.done

variable (F logOrder) in
/-- The protocol spec of a code switch: the new word, the out-of-domain sample and its answer,
then the shift queries and the combination randomness. -/
abbrev codeSwitchProtocolSpec (logOrder' t : ℕ) : OracleProtocolSpec :=
  OracleProtocolSpec.oracle (Fin (2 ^ logOrder') → F) OracleInterface.instFunction <|
    OracleProtocolSpec.challenge F <|
      OracleProtocolSpec.message F fun _ ↦
        OracleProtocolSpec.challenge ((Fin t → Fin (2 ^ logOrder)) × F)
          OracleProtocolSpec.done

variable (F logOrder) in
/-- The protocol spec of the final round: the final polynomial, then the final queries. -/
abbrev finalProtocolSpec (m t : ℕ) : OracleProtocolSpec :=
  OracleProtocolSpec.message (CMultilinear F m) fun _ ↦
    OracleProtocolSpec.challenge (Fin t → Fin (2 ^ logOrder)) OracleProtocolSpec.done

/-- Sumcheck round `j` of `k`. The prover computes the round polynomial of `ŵ(f̂(X), X)` in
coefficient form, and the verifier evaluates it. -/
def sumcheckRound {k : Fin (numVars + 1)} (j : Fin k) :
    OracleScript
      (CSumcheckStatement F numVars degZ degX j) (wordSlot F logOrder).bundle
      (CSumcheckStatement F numVars degZ degX (j + 1)) (wordSlot F logOrder).bundle
      (sumcheckProtocolSpec F degZ degX)
      (CMultilinear F numVars) (CMultilinear F numVars) :=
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
def foldOracle (domain : Domain.SmoothCosetFftDomain logOrder F) (k : Fin (numVars + 1))
    (h_domain : numVars ≤ logOrder) :
    OracleScript
      (CSumcheckStatement F numVars degZ degX k) (wordSlot F logOrder).bundle
      (CStatement F (numVars - k) degZ degX) (wordSlot F (logOrder - k)).bundle
      OracleProtocolSpec.done
      (CMultilinear F numVars) (CMultilinear F (numVars - k)) :=
  protocol
    input (statement, α), oracles f, witness w
    output ⟨statement.target, statement.weightPolynomial.fold α⟩,
      oracles (foldMap domain α (by omega)).comp f,
      witness w.fixPrefix k α

/-- The code switch, from a word on `L` to a word on `L'`. -/
def codeSwitch [NeZero degZ] [NeZero degX]
    (domain : Domain.SmoothCosetFftDomain logOrder F) {logOrder' : ℕ}
    (domain' : Domain.SmoothCosetFftDomain logOrder' F) (t : ℕ) :
    OracleScript
      (CStatement F numVars degZ degX) (wordSlot F logOrder).bundle
      (CSumcheckStatement F numVars degZ degX 0) (wordSlot F logOrder').bundle
      (codeSwitchProtocolSpec F logOrder logOrder' t)
      (CMultilinear F numVars) (CMultilinear F numVars) :=
  protocol
    input statement, oracles f, witness w
    prover sends oracle g : Fin (2 ^ logOrder') → F := w.encode domain'
    verifier sends challenge z0 : F
    prover sends y0 : F := w.evalPow z0
    verifier sends challenge c : (Fin t → Fin (2 ^ logOrder)) × F
    verifier queries vals j : F := f (c.1 j) for j < t
    output
      (cNextStatement domain statement.weightPolynomial statement.target z0 y0 c.1 c.2 vals,
        Fin.elim0),
      oracles g, witness w

/-- The final round. -/
def finalRound (domain : Domain.SmoothCosetFftDomain logOrder F) (t : ℕ) :
    OracleScript
      (CStatement F numVars degZ degX) (wordSlot F logOrder).bundle
      Unit OracleBundle.empty
      (finalProtocolSpec F logOrder numVars t)
      (CMultilinear F numVars) (CMultilinear F numVars) :=
  protocol
    input statement, oracles f, witness w
    prover sends fHat : CMultilinear F numVars := w
    verifier sends challenge rs : Fin t → Fin (2 ^ logOrder)
    verifier queries vals ℓ : F := f (rs ℓ) for ℓ < t
    verifier checks "final" :
      cFinalCheck domain statement.weightPolynomial statement.target fHat rs vals
    output ()

end Spec

end Whir

end
