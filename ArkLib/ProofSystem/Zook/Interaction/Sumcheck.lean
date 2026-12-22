/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Julian Sutherland
-/
module

public import ArkLib.Interactive.Choreo.Notation
public import ArkLib.ProofSystem.Zook.Shared.Fold

/-! # ZOOK: the zero-knowledge sumcheck as a `Choreo` script

Construction 6.4 of [CFW26]: the mask sum and the combination randomness, `k` sumcheck rounds,
and the output claim on the virtual oracle `Fold(f, γ)`.

The prover's state is the message and the randomness of the interleaved code. Each round folds it
once (`FoldedWitness`). The honest round polynomial is `stepPoly`, which is chosen, not computed, so
the scripts that send it are noncomputable. -/

@[expose] public section

namespace Whir

namespace Zook

open Interactive Interactive.Choreo
open scoped Interactive.Choreo.ProtocolNotation RightActions

variable {R M «Σ» ι St : Type} [Ring R] [AddCommGroup M] [Module Rᵐᵒᵖ M] [DecidableEq M]
  [AddCommMonoid «Σ»] [Module Rᵐᵒᵖ «Σ»]
  {k ℓ a dₘ dₛ r : ℕ}

/-- An interleaved word with `2 ^ k` rows, queried by position. -/
@[reducible]
def interleavedSlot (ι «Σ» : Type) (k : ℕ) : OracleSlot :=
  ⟨InterleavedWord ι «Σ» k, OracleInterface.instFunction⟩

/-- The message and the randomness of the interleaved code with `2 ^ k` rows. -/
abbrev FlatWitness (R : Type) (k ℓ a p r : ℕ) : Type :=
  (Fin (2 ^ k * ℓ + 2 ^ k * a) → R) × (Fin (2 ^ k * (p + r)) → R)

/-- The prover's state during the sumcheck: the number `k` of variables left, and the message and
the randomness folded down to `2 ^ k` rows. -/
abbrev FoldedWitness (R : Type) (ℓ a p r : ℕ) : Type :=
  Σ k, FlatWitness R k ℓ a p r

/-- One fold of the prover's state. A state with no variable left is unchanged. -/
def foldWitness {p : ℕ} (g : R) : FoldedWitness R ℓ a p r → FoldedWitness R ℓ a p r
  | ⟨0, w⟩ => ⟨0, w⟩
  | ⟨k + 1, w⟩ => ⟨k, foldMsg w.1 g, foldFlat w.2 g⟩

variable (M St) in
/-- The claim after `j` sumcheck rounds: the current sum `μ⁽ʲ⁾`, the state of the linear form,
the combination randomness `ε` and the challenges `γ`. -/
abbrev RoundStatement (Ch : Type) (j : ℕ) : Type :=
  (M × St × Ch) × (Fin j → Ch)

variable (M St) in
/-- The output claim: `μ'`, the state `((st, γ), ε)` of the fixed linear form and the state
`(γ, m)` of the mask form. -/
abbrev OutputStatement (R : Type) (Ch : Type) (k dₘ : ℕ) : Type :=
  M × ((St × (Fin k → Ch)) × Ch) × ((Fin k → R) × (Fin dₘ → M))

variable (M) in
/-- The protocol spec of the mask sum: `μ̃`, then the combination randomness `ε`. -/
abbrev maskProtocolSpec (Ch : Type) : OracleProtocolSpec :=
  OracleProtocolSpec.message M fun _ ↦ OracleProtocolSpec.challenge Ch OracleProtocolSpec.done

variable (M) in
/-- The protocol spec of a sumcheck round: `ĥ_j`, then the challenge `γ_j`. -/
abbrev roundProtocolSpec (Ch : Type) (dₛ : ℕ) : OracleProtocolSpec :=
  OracleProtocolSpec.message (UniPoly M dₛ) fun _ ↦
    OracleProtocolSpec.challenge Ch OracleProtocolSpec.done

/-- The virtual oracle `Fold(f, γ)`: a query reads `f` at the same position and folds it. -/
def foldMap (γ : Fin k → R) :
    OracleMap (interleavedSlot ι «Σ» (k + 0)).bundle (interleavedSlot ι «Σ» 0).bundle where
  f y := fold k y γ
  impl.toFun z := do
    let column ← liftM ((interleavedSlot ι «Σ» (k + 0)).bundle.spec.query z)
    return fun c ↦ ∑ b : BHypercube k, column (Fin.append b c) <• eq (b : Fin k → R) γ
  law _ _ := rfl

variable {Ch : Set R}

/-- The honest round polynomial at round `j` of `k`: `stepPoly` on the folded state. It is `0` on
a state whose number of variables left does not match the round. -/
noncomputable def honestRoundPoly
    (m : Fin dₘ → M)
    (sl : ⟨M{2 ^ k * ℓ}|(St)) (slₐ : ⟨M{2 ^ k * a}|(St))
    (st : St) (ε : R) {j : ℕ} (γ : Fin j → R) :
    FoldedWitness R ℓ a (p dₘ dₛ) r → UniPoly M dₛ
  | ⟨0, _⟩ => 0
  | ⟨k' + 1, w⟩ =>
    if h : k = j + (k' + 1) then
      stepPoly
        (two_pow_split (K := k) (j := j + 1) (k := k') (by omega) ℓ) (two_pow_split h ℓ)
        (two_pow_split (K := k) (j := j + 1) (k := k') (by omega) a) (two_pow_split h a)
        sl slₐ m st ε γ w.1 w.2
    else 0

/-- The mask sum and the combination randomness. -/
def maskRound
    (m : Fin dₘ → M) :
    OracleScript
      (M × St) (interleavedSlot ι «Σ» (k + 0)).bundle
      (RoundStatement M St Ch 0) (interleavedSlot ι «Σ» (k + 0)).bundle
      (maskProtocolSpec M Ch)
      (FlatWitness R k ℓ a (p dₘ dₛ) r) (FoldedWitness R ℓ a (p dₘ dₛ) r) :=
  protocol
    input (μ, st), oracles f, witness w
    prover sends μt : M := Ψ 0 m (Fin.elim0 : Fin 0 → R) (rowMasks w.2)
    verifier sends challenge ε : Ch
    output ((μt + μ <• (ε : R), st, ε), Fin.elim0), oracles f, witness ⟨k, w⟩

/-- Sumcheck round `j`. -/
noncomputable def sumcheckRound
    (m : Fin dₘ → M)
    (sl : ⟨M{2 ^ k * ℓ}|(St)) (slₐ : ⟨M{2 ^ k * a}|(St))
    (j : ℕ) :
    OracleScript
      (RoundStatement M St Ch j) (interleavedSlot ι «Σ» (k + 0)).bundle
      (RoundStatement M St Ch (j + 1)) (interleavedSlot ι «Σ» (k + 0)).bundle
      (roundProtocolSpec M Ch dₛ)
      (FoldedWitness R ℓ a (p dₘ dₛ) r) (FoldedWitness R ℓ a (p dₘ dₛ) r) :=
  protocol
    input ((μ, st, ε), γ), oracles f, witness w
    prover sends h : UniPoly M dₛ :=
      honestRoundPoly m sl slₐ st (ε : R) (fun i ↦ (γ i : R)) w
    verifier checks "sum" : h.eval (0 : R) + h.eval (1 : R) = μ
    verifier sends challenge g : Ch
    output ((h.eval (g : R), st, ε), Fin.snoc γ g), oracles f, witness foldWitness (g : R) w

/-- The output claim on the virtual oracle `Fold(f, γ)`. -/
def foldOutput
    (m : Fin dₘ → M) :
    OracleScript
      (RoundStatement M St Ch k) (interleavedSlot ι «Σ» (k + 0)).bundle
      (OutputStatement M St R Ch k dₘ) (interleavedSlot ι «Σ» 0).bundle
      OracleProtocolSpec.done
      (FoldedWitness R ℓ a (p dₘ dₛ) r) (FoldedWitness R ℓ a (p dₘ dₛ) r) :=
  protocol
    input ((μ, st, ε), γ), oracles f, witness w
    output (μ, ((st, γ), ε), (fun i ↦ (γ i : R), m)),
      oracles (foldMap (fun i ↦ (γ i : R))).comp f, witness w

variable (M) in
/-- The protocol spec of the zero-knowledge sumcheck: the mask sum, then `k` rounds. -/
abbrev sumcheckProtocolSpec (Ch : Type) (k dₛ : ℕ) : OracleProtocolSpec :=
  (maskProtocolSpec M Ch).append fun _ ↦
    repeatProtocolSpec (fun _ ↦ roundProtocolSpec M Ch dₛ) k OracleProtocolSpec.done

/-- The zero-knowledge sumcheck (Construction 6.4 of [CFW26]). -/
noncomputable def sumcheck
    (m : Fin dₘ → M)
    (sl : ⟨M{2 ^ k * ℓ}|(St)) (slₐ : ⟨M{2 ^ k * a}|(St)) :
    OracleScript
      (M × St) (interleavedSlot ι «Σ» (k + 0)).bundle
      (OutputStatement M St R Ch k dₘ) (interleavedSlot ι «Σ» 0).bundle
      (sumcheckProtocolSpec M Ch k dₛ)
      (FlatWitness R k ℓ a (p dₘ dₛ) r) (FoldedWitness R ℓ a (p dₘ dₛ) r) :=
  protocol
    input statement
    run maskRound m
    repeat j < k, statement (RoundStatement M St Ch j)
      run sumcheckRound m sl slₐ j
    run foldOutput m

end Zook

end Whir

end
