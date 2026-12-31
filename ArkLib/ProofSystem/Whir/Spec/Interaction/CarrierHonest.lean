/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Julian Sutherland
-/
module

public import ArkLib.ProofSystem.Whir.Spec.Interaction.Carrier
public import ArkLib.ProofSystem.Whir.Spec.Interaction.Honest

/-!
# WHIR: the relations of completeness on carriers

`cRoundRelation` and `cRelation` are the preimages of `roundRelation` and `relation` under
`toSpec`. The `cHonest_*` theorems are the theorems of `Honest.lean` stated on the carriers, with
the prover's moves as the scripts compute them.

## Correspondence with [ACFY24]

* `cHonest_foldOracle`: Claim 4.15.

## References

* [Arnon, G., Chiesa, A., Fenzi, G., and Yogev, E., *WHIR: Reed–Solomon Proximity Testing
    with Super-Fast Verification*][ACFY24]
-/

@[expose]
public section

namespace Whir

namespace Spec

open Interactive Interactive.Choreo OracleComp
open Sumcheck.Impl.Representation (evaluate toMessage evaluate_eq)

variable {F : Type} [Field F] [DecidableEq F]
  {logOrder numVars degZ degX : ℕ}

/-- The honest claims on carriers after `k` sumcheck rounds: the denotation is in
`roundRelation`. -/
def cRoundRelation (domain : Domain.SmoothCosetFftDomain logOrder F) (k : ℕ) :
    Set ((CSumcheckStatement F numVars degZ degX k × (wordSlot F logOrder).bundle.Data) ×
      CMultilinear F numVars) :=
  {x | (((x.1.1.1.toSpec, x.1.1.2), x.1.2), x.2.toWitness) ∈ roundRelation domain k}

/-- The honest claims on carriers: the denotation is in `relation`. -/
def cRelation (domain : Domain.SmoothCosetFftDomain logOrder F) :
    Set ((CStatement F numVars degZ degX × (wordSlot F logOrder).bundle.Data) ×
      CMultilinear F numVars) :=
  {x | ((x.1.1.toSpec, x.1.2), x.2.toWitness) ∈ relation domain}

/-- The computed honest round polynomial passes the sumcheck check and keeps the relation. -/
theorem cHonest_sumcheckRound (domain : Domain.SmoothCosetFftDomain logOrder F)
    {k : Fin (numVars + 1)} (j : Fin k) (statement : CStatement F numVars degZ degX)
    (α : Fin j → F) (f : Fin (2 ^ logOrder) → F) (w : CMultilinear F numVars)
    (h_rel : (((statement, α), f), w) ∈ cRoundRelation domain j) :
    letI h := roundMessageC j α w statement.weightPolynomial
    evaluate F (degZ + degX) h 0 + evaluate F (degZ + degX) h 1 = statement.target ∧
    ∀ a, ((({ statement with target := evaluate F (degZ + degX) h a }, Fin.snoc α a), f), w) ∈
      cRoundRelation domain (j + 1) := by
  have h := honest_sumcheckRound domain j statement.toSpec α f w.toWitness h_rel
  simp only [CMultilinear.toWitness, CStatement.toSpec, ← toMessage_roundMessageC,
    ← evaluate_eq] at h
  exact h

/-- The fold of the honest word is the encoding of `f̂(α, ·)`, on carriers. -/
theorem cHonest_foldOracle (domain : Domain.SmoothCosetFftDomain logOrder F)
    (k : Fin (numVars + 1)) (h_domain : numVars ≤ logOrder)
    (statement : CStatement F numVars degZ degX) (α : Fin k → F)
    (f : Fin (2 ^ logOrder) → F) (w : CMultilinear F numVars)
    (h_rel : (((statement, α), f), w) ∈ cRoundRelation domain k) :
    (((⟨statement.target, statement.weightPolynomial.fold α⟩ :
          CStatement F (numVars - k) degZ degX),
        ProximityGap.iteratedFoldWord domain f k α), w.fixPrefix k α) ∈
      cRelation (domain.subdomain k) := by
  have h := honest_foldOracle domain k h_domain statement.toSpec α f w.toWitness h_rel
  simp only [cRelation, Set.mem_ofPred_eq, CStatement.toSpec, CMultilinear.toWitness,
    CWeightPolynomial.toSpec_fold, CMultilinear.toSpec_fixPrefix]
  exact h

/-- The honest code switch on carriers keeps the relation. -/
theorem cHonest_codeSwitch [NeZero degZ] [NeZero degX]
    (domain : Domain.SmoothCosetFftDomain logOrder F) {logOrder' : ℕ}
    (domain' : Domain.SmoothCosetFftDomain logOrder' F) {t : ℕ}
    (statement : CStatement F numVars degZ degX) (f : Fin (2 ^ logOrder) → F)
    (w : CMultilinear F numVars) (h_rel : ((statement, f), w) ∈ cRelation domain)
    (z0 : F) (c : (Fin t → Fin (2 ^ logOrder)) × F) :
    (((cNextStatement domain statement.weightPolynomial statement.target z0 (w.evalPow z0)
          c.1 c.2 (fun j ↦ f (c.1 j)),
        (Fin.elim0 : Fin 0 → F)),
      w.encode domain'), w) ∈ cRoundRelation domain' 0 := by
  have h := honest_codeSwitch domain domain' statement.toSpec f w.toWitness h_rel z0 c
  simp only [cRoundRelation, Set.mem_ofPred_eq, toSpec_cNextStatement, CMultilinear.evalPow_eq,
    CMultilinear.encode_eq]
  exact h

omit [DecidableEq F] in
/-- The honest final polynomial passes the final checks on carriers. -/
theorem cHonest_finalRound (domain : Domain.SmoothCosetFftDomain logOrder F) {t : ℕ}
    (statement : CStatement F numVars degZ degX) (f : Fin (2 ^ logOrder) → F)
    (w : CMultilinear F numVars) (h_rel : ((statement, f), w) ∈ cRelation domain)
    (rs : Fin t → Fin (2 ^ logOrder)) :
    cFinalCheck domain statement.weightPolynomial statement.target w rs (fun ℓ ↦ f (rs ℓ)) :=
  (cFinalCheck_iff domain statement.weightPolynomial statement.target w rs _).mpr
    (honest_finalRound domain statement.toSpec f w.toWitness h_rel rs)

end Spec

end Whir

end
