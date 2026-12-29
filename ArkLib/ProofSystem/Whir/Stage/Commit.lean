/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tom Wambsgans, scaraven, Quang Dao

Derived-source notice:
Copyright (c) 2026 leanEthereum
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tom Wambsgans, scaraven
Modified for ArkLib: expressing the overflow transcript with finite tables and an ArkLib oracle
script
Source: https://github.com/leanEthereum/leanVM/tree/273ee9794677b73d2051d8882ae478e30afbd937
formal/lean_vm/LeanVM/Protocol/Whir/Complete/Levels.lean
formal/lean_vm/LeanVM/Protocol/Whir/Sound/Spec.lean
-/
module

public import ArkLib.Interactive.Choreo.Completeness
public import ArkLib.ProofSystem.Whir.Stage.State

/-!
# The commit stage of WHIR

`commit C' k'` sends the interleaved word of the current message under the next evaluable code `C'`
as an oracle. The word lives on the domain `ι'` of the next commitment, which is separate from
the domain of the old word that a later stage reads. The current message has `k' + c'` bits, the
evaluable code `C'` has messages of `c'` bits, and the word has `k'` row bits.

## Overflow

A folding round with headroom (`FoldingRound.growth`) works on row messages of `c ≥ c₀` bits, so
the message has coefficients at indices `≥ 2 ^ c₀`, the overflow coefficients. There are two ways
to commit such a message.

* `commit` is the headroom-only stage. The committed oracle is the interleaved word of the whole
  message, and the code `C'` has room for every coefficient. No coefficient is sent in the clear.
* `commitOverflow` is the stage of the leanVM reference (`Complete/Levels.lean:655-669`, with the
  matching soundness statement at `Sound/Spec.lean:1415-1426`, and D22 §4). The prover commits
  the interleaved word of the first `2 ^ (k' + c')` coefficients, the low part, and sends the
  remaining `ℓ` coefficients, the high part, to the verifier in the clear right after the oracle.
  The verifier reads the high part before it draws the out-of-domain points. The output statement
  carries the high part, the new oracle is the word of the low part, and the prover's state is the
  low part. The column correction that the reference applies for the high part is a later stage
  (`Complete/Levels.lean:405-411`), not a part of this one.

## Main definitions

* `Whir.commitSpec F ι' k'`: the protocol spec of the stage, one oracle message.
* `Whir.commit C' k'`: the stage. It passes the statement on and adds the word of the message.
* `Whir.lowPart`, `Whir.highPart`: the first `n` and the last `ℓ` coefficients of a message with
  `n + ℓ` coefficients.
* `Whir.commitOverflowSpec F ι' k' ℓ`: the protocol spec of the overflow stage, one oracle message
  and one clear message.
* `Whir.commitOverflow C' k' ℓ`: the stage with overflow. It commits the word of the low part and
  sends the high part in the clear.

## Main statements

* `Whir.appendEquiv_symm_eq_lowPart_highPart`: `lowPart` and `highPart` are the two components of
  `(Fin.appendEquiv n ℓ).symm`.
* `Whir.commit_perfectlyComplete`: the oracle that the prover sends is the interleaved word of its
  message.
* `Whir.eval_commitOverflow`: the stage makes no check and outputs the statement with the high
  part.
* `Whir.commitOverflow_perfectlyComplete`: the oracle is the word of the low part of the prover's
  message, the clear message is its high part, and the new state is its low part.

## References

* [Arnon, G., Chiesa, A., Fenzi, G., and Yogev, E., *WHIR: Reed–Solomon Proximity Testing
    with Super-Fast Verification*][ACFY24]
-/

@[expose] public section

namespace Whir

open Interactive Interactive.Choreo OracleComp
open scoped Interactive.Choreo.ProtocolNotation

variable {F : Type} [Field F] {ι' : Type} {c' : ℕ}

/-- **The protocol spec of `commit`**: one oracle message, the interleaved word with `k'` row
bits. -/
abbrev commitSpec (F : Type) (ι' : Type) (k' : ℕ) : OracleProtocolSpec :=
  OracleProtocolSpec.oracle (ι' → Fin (2 ^ k') → F) (wordInterface F ι' k')
    OracleProtocolSpec.done

/-- **The commit stage.** The prover sends the interleaved word `C'.interleavedWord k' m` of its
message `m` as an oracle. The statement and the earlier oracles pass through, the word is a new
oracle after them, and the message stays the prover's state. -/
def commit {X : Type} {B : OracleBundle} (C' : EvaluableCode F c' ι') (k' : ℕ) :
    Choreo.OracleScript X B X (B.sum (wordSlot F ι' k').bundle) (commitSpec F ι' k')
      (Fin (2 ^ (k' + c')) → F) (Fin (2 ^ (k' + c')) → F) :=
  protocol
    input x, oracles o, witness m
    prover sends oracle w : ι' → Fin (2 ^ k') → F using wordInterface F ι' k' :=
      C'.interleavedWord k' m
    output x, oracles (o, w)

/-- On the transcript `w`, `commit` makes no check, passes the statement on, and outputs the
earlier oracle data with the word `w`. -/
@[simp]
theorem eval_commit {X : Type} {B : OracleBundle} (C' : EvaluableCode F c' ι') (k' : ℕ) (x : X)
    (o : B.Data) (w : ι' → Fin (2 ^ k') → F) :
    (commit (B := B) C' k' x).eval o ⟨w, ⟨⟩⟩ = ([], x, (o, w)) :=
  rfl

/-- **Perfect completeness of `commit`**, for every invariant `inv` of the statement, the old
oracle data and the message. The word that the prover sends is `C'.interleavedWord k' m`, and the
invariant still holds. -/
theorem commit_perfectlyComplete {X : Type} {B : OracleBundle} (C' : EvaluableCode F c' ι') (k' : ℕ)
    (inv : X → B.Data → (Fin (2 ^ (k' + c')) → F) → Prop) :
    Choreo.PerfectlyComplete (commit (B := B) C' k')
      {x | inv x.1.1 x.1.2 x.2}
      {x | inv x.1.1 x.1.2.1 x.2 ∧ x.1.2.2 = C'.interleavedWord k' x.2} := by
  rintro ⟨x, o⟩ m hin obs hobs
  simp only [jointRun, commit, withInputOracles, jointRunAux_sendOracle, liftUnif_pure,
    pure_bind, jointRunAux_finish, simulateQ_pure, mem_support_pure_iff] at hobs
  subst obs
  exact ⟨rfl, hin, rfl⟩

/-! ## Commit with overflow -/

/-- The first `n` coefficients of a message with `n + ℓ` coefficients. -/
def lowPart {n ℓ : ℕ} (m : Fin (n + ℓ) → F) : Fin n → F :=
  fun i => m (Fin.castAdd ℓ i)

/-- The last `ℓ` coefficients of a message with `n + ℓ` coefficients. -/
def highPart {n ℓ : ℕ} (m : Fin (n + ℓ) → F) : Fin ℓ → F :=
  fun j => m (Fin.natAdd n j)

omit [Field F] in
/-- `lowPart` and `highPart` are the two components of `(Fin.appendEquiv n ℓ).symm`. -/
theorem appendEquiv_symm_eq_lowPart_highPart {n ℓ : ℕ} (m : Fin (n + ℓ) → F) :
    (Fin.appendEquiv n ℓ).symm m = (lowPart m, highPart m) := rfl

/-- **The protocol spec of `commitOverflow`**: one oracle message, the interleaved word with `k'`
row bits, then one clear message of `ℓ` coefficients. -/
abbrev commitOverflowSpec (F : Type) (ι' : Type) (k' ℓ : ℕ) : OracleProtocolSpec :=
  OracleProtocolSpec.oracle (ι' → Fin (2 ^ k') → F) (wordInterface F ι' k')
    (OracleProtocolSpec.message (Fin ℓ → F) fun _ => OracleProtocolSpec.done)

/-- **The commit stage with overflow.** The prover holds a message of `2 ^ (k' + c') + ℓ`
coefficients. It sends the interleaved word of the low part, the first `2 ^ (k' + c')`
coefficients, as an oracle, and then the high part, the last `ℓ` coefficients, in the clear. The
output statement is the input statement with the high part, the new oracle follows the earlier
ones, and the prover's state is the low part. In the notation:

```
protocol
  input x, oracles o, witness m
  prover sends oracle w : ι' → Fin (2 ^ k') → F using wordInterface F ι' k' :=
    C'.interleavedWord k' (lowPart m)
  prover sends high : Fin ℓ → F := highPart m
  output (x, high), oracles (o, w), witness lowPart m
```
-/
def commitOverflow {X : Type} {B : OracleBundle} (C' : EvaluableCode F c' ι') (k' ℓ : ℕ) :
    Choreo.OracleScript X B (X × (Fin ℓ → F)) (B.sum (wordSlot F ι' k').bundle)
      (commitOverflowSpec F ι' k' ℓ) (Fin (2 ^ (k' + c') + ℓ) → F) (Fin (2 ^ (k' + c')) → F) :=
  protocol
    input x, oracles o, witness m
    prover sends oracle w : ι' → Fin (2 ^ k') → F using wordInterface F ι' k' :=
      C'.interleavedWord k' (lowPart m)
    prover sends high : Fin ℓ → F := highPart m
    output (x, high), oracles (o, w), witness lowPart m

/-- On the transcript `(w, high)`, `commitOverflow` makes no check, outputs the statement with the
high part, and outputs the earlier oracle data with the word `w`. -/
@[simp]
theorem eval_commitOverflow {X : Type} {B : OracleBundle} (C' : EvaluableCode F c' ι')
    (k' ℓ : ℕ) (x : X) (o : B.Data) (w : ι' → Fin (2 ^ k') → F) (high : Fin ℓ → F) :
    (commitOverflow (B := B) C' k' ℓ x).eval o ⟨w, ⟨high, ⟨⟩⟩⟩ = ([], (x, high), (o, w)) :=
  rfl

/-- **Perfect completeness of `commitOverflow`**, for every invariant `inv` of the statement, the
old oracle data and the message. Some message `m` that satisfies the invariant gives the run: the
new oracle is the interleaved word of its low part, the clear message is its high part, and the
new state is its low part. -/
theorem commitOverflow_perfectlyComplete {X : Type} {B : OracleBundle}
    (C' : EvaluableCode F c' ι') (k' ℓ : ℕ)
    (inv : X → B.Data → (Fin (2 ^ (k' + c') + ℓ) → F) → Prop) :
    Choreo.PerfectlyComplete (commitOverflow (B := B) C' k' ℓ)
      {x | inv x.1.1 x.1.2 x.2}
      {x | ∃ m, inv x.1.1.1 x.1.2.1 m ∧ x.1.2.2 = C'.interleavedWord k' (lowPart m) ∧
        x.1.1.2 = highPart m ∧ x.2 = lowPart m} := by
  rintro ⟨x, o⟩ m hin obs hobs
  simp only [jointRun, commitOverflow, withInputOracles, jointRunAux_sendOracle,
    jointRunAux_send, jointRunAux_proverUpdate, liftUnif_pure, pure_bind, jointRunAux_finish,
    simulateQ_pure, mem_support_pure_iff] at hobs
  subst obs
  exact ⟨rfl, m, hin, rfl, rfl, rfl⟩

end Whir
