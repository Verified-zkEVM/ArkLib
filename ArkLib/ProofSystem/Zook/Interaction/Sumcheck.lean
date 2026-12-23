/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Julian Sutherland
-/
module

public import ArkLib.Interactive.Choreo.Notation
public import ArkLib.ProofSystem.Zook.Shared.HonestRound

/-! # ZOOK: the zero-knowledge sumcheck as a `Choreo` script

Construction 6.4 of [CFW26]: the mask sum and the combination randomness, `k` sumcheck rounds,
and the output claim on the virtual oracle `Fold(f, γ)`.

The honest prover's witness is the message and the randomness of the interleaved code, and the
randomness is a mask `σ` and the seeds of the rows: the mask of the row `b` is `s_b(σ)`
(`MaskedWitness`). Its state is the message, the mask and the seeds, and each round folds the
message and the seeds and fixes one variable of the mask (`FoldedWitness`). The honest round
polynomial is `honestStepPoly`, so the scripts are computable.

## Correspondence with [CFW26]

* `MaskedWitness`, `honestRoundPoly`, `sumcheck`: Construction 6.4.

## References

* [Chiesa, A., Fenzi, G., and Weissenberg, G., *Zero-Knowledge IOPPs for Constrained
    Interleaved Codes*][CFW26]
-/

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

/-- The message and the randomness of the interleaved code with `2 ^ k` rows, with the randomness
read as a mask and the seeds of the rows. -/
abbrev MaskedWitness (R : Type) (k ℓ a dₘ dₛ r : ℕ) : Type :=
  (Fin (2 ^ k * ℓ + 2 ^ k * a) → R) × (Fin ((k + 1) * p dₘ dₛ + 2 ^ k * r) → R)

/-- The mask of a witness. -/
def witnessMask (w : MaskedWitness R k ℓ a dₘ dₛ r) : Mask R k dₘ dₛ :=
  blocks R (k + 1) (p dₘ dₛ) fun i ↦ w.2 (Fin.castAdd _ i)

/-- The seeds of the rows of a witness. -/
def witnessSeed (w : MaskedWitness R k ℓ a dₘ dₛ r) : Rows R k r :=
  rowBlocks R k r fun i ↦ w.2 (Fin.natAdd _ i)

/-- The prover's state during the sumcheck: the number `k` of variables left, the folded message,
the mask with the first variables fixed, and the folded seeds. -/
abbrev FoldedWitness (R : Type) (ℓ a dₘ dₛ r : ℕ) : Type :=
  Σ k, (Fin (2 ^ k * ℓ + 2 ^ k * a) → R) × Mask R k dₘ dₛ × Rows R k r

/-- The prover's state before the first round. -/
abbrev initWitness (w : MaskedWitness R k ℓ a dₘ dₛ r) : FoldedWitness R ℓ a dₘ dₛ r :=
  ⟨k, w.1, witnessMask w, witnessSeed w⟩

/-- One fold of the prover's state. A state with no variable left is unchanged. -/
def foldWitness (g : R) : FoldedWitness R ℓ a dₘ dₛ r → FoldedWitness R ℓ a dₘ dₛ r
  | ⟨0, w⟩ => ⟨0, w⟩
  | ⟨k + 1, f, σ, seed⟩ => ⟨k, foldMsg f g, maskFix σ g, foldRows seed g⟩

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

/-- The honest round polynomial at round `j` of `k`: `honestStepPoly` on the folded state. It is `0`
on a state whose number of variables left does not match the round. -/
def honestRoundPoly
    (m : Fin dₘ → M)
    (sl : ⟨M{2 ^ k * ℓ}|(St)) (slₐ : ⟨M{2 ^ k * a}|(St))
    (st : St) (ε : R) {j : ℕ} (γ : Fin j → R) :
    FoldedWitness R ℓ a dₘ dₛ r → UniPoly M dₛ
  | ⟨0, _⟩ => 0
  | ⟨k' + 1, f, σ, _⟩ =>
    if h : k = j + (k' + 1) then
      honestStepPoly (two_pow_split h ℓ) (two_pow_split h a) sl slₐ m st ε γ f σ
    else 0

/-- The mask sum `∑_b U_{σ,m}(b)` and the combination randomness. -/
def maskRound
    (m : Fin dₘ → M) :
    OracleScript
      (M × St) (interleavedSlot ι «Σ» (k + 0)).bundle
      (RoundStatement M St Ch 0) (interleavedSlot ι «Σ» (k + 0)).bundle
      (maskProtocolSpec M Ch)
      (MaskedWitness R k ℓ a dₘ dₛ r) (FoldedWitness R ℓ a dₘ dₛ r) :=
  protocol
    input (μ, st), oracles f, witness w
    prover sends μt : M := ∑ b : BHypercube k, U (witnessMask w) m (b : Fin k → R)
    verifier sends challenge ε : Ch
    output ((μt + μ <• (ε : R), st, ε), Fin.elim0), oracles f, witness initWitness w

/-- Sumcheck round `j`. -/
def sumcheckRound
    (m : Fin dₘ → M)
    (sl : ⟨M{2 ^ k * ℓ}|(St)) (slₐ : ⟨M{2 ^ k * a}|(St))
    (j : ℕ) :
    OracleScript
      (RoundStatement M St Ch j) (interleavedSlot ι «Σ» (k + 0)).bundle
      (RoundStatement M St Ch (j + 1)) (interleavedSlot ι «Σ» (k + 0)).bundle
      (roundProtocolSpec M Ch dₛ)
      (FoldedWitness R ℓ a dₘ dₛ r) (FoldedWitness R ℓ a dₘ dₛ r) :=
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
      (FoldedWitness R ℓ a dₘ dₛ r) (FoldedWitness R ℓ a dₘ dₛ r) :=
  protocol
    input ((μ, st, ε), γ), oracles f, witness w
    output (μ, ((st, γ), ε), (fun i ↦ (γ i : R), m)),
      oracles (foldMap (fun i ↦ (γ i : R))).comp f, witness w

variable (M) in
/-- The protocol spec of the zero-knowledge sumcheck: the mask sum, then `k` rounds. -/
abbrev sumcheckProtocolSpec (Ch : Type) (k dₛ : ℕ) : OracleProtocolSpec :=
  (maskProtocolSpec M Ch).append fun _ ↦
    repeatProtocolSpec (fun _ ↦ roundProtocolSpec M Ch dₛ) k OracleProtocolSpec.done

/-- The zero-knowledge sumcheck: the mask sum and the combination randomness, then `k` sumcheck
rounds, then the output claim on the virtual oracle `Fold(f, γ)`. -/
def sumcheck
    (m : Fin dₘ → M)
    (sl : ⟨M{2 ^ k * ℓ}|(St)) (slₐ : ⟨M{2 ^ k * a}|(St)) :
    OracleScript
      (M × St) (interleavedSlot ι «Σ» (k + 0)).bundle
      (OutputStatement M St R Ch k dₘ) (interleavedSlot ι «Σ» 0).bundle
      (sumcheckProtocolSpec M Ch k dₛ)
      (MaskedWitness R k ℓ a dₘ dₛ r) (FoldedWitness R ℓ a dₘ dₛ r) :=
  protocol
    input statement
    run maskRound m
    repeat j < k, statement (RoundStatement M St Ch j)
      run sumcheckRound m sl slₐ j
    run foldOutput m

end Zook

end Whir

end
