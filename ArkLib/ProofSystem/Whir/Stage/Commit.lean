/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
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
the committed message has coefficients at indices `≥ 2 ^ c₀`, the overflow coefficients. In the
reference implementation of leanVM (`LeanVM/Protocol/Whir/Complete/Rounds.lean`, `mulXA`) the
overflow is not a separate message. It is the extra row coefficients that the fold creates by
multiplying a row by `X`, and it is committed in the same word. `commit` therefore sends the
whole message, overflow included, in one oracle, and no overflow stage exists. A transcript that
sends the overflow coefficients separately would be a different stage.

## Main definitions

* `Whir.commitSpec C' k'`: the protocol spec of the stage, one oracle message.
* `Whir.commit C' k'`: the stage. It passes the statement on and adds the word of the message.

## Main statements

* `Whir.commit_perfectlyComplete`: the oracle that the prover sends is the interleaved word of its
  message.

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

end Whir
