/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import ArkLib.Interactive.Choreo.Completeness
public import ArkLib.ProofSystem.Whir.Stage.State

/-!
# The folding stages of WHIR

`foldRound R j` is one folding round of the folding round `R`, as a script in the `protocol`
notation. It folds `j + 1` lane bits of the message into `j` lane bits: the verifier draws the
pre-challenge, the prover sends the round message, and the verifier draws the challenge. The
statement is the running claim with the challenges so far (`FoldStmt`), the oracles pass through,
and the prover's state is the message, which folds with the challenges.

`foldLoop R k` runs the rounds `k - 1, …, 0` with `repeat downward` and leaves a claim and a
message with no lane bits.

## Main definitions

* `Whir.foldRoundSpec R`: the protocol spec of one round.
* `Whir.foldRound R j`: one folding round, from `j + c + 1` bits to `j + c` bits.
* `Whir.foldRoundOf R j hn`: the same round for a claim whose bit count is `n = j + c + 1`
  by a hypothesis. A loop that counts the lane bits in front needs this form.
* `Whir.foldLoop R k`: `k` folding rounds.

## Main statements

* `Whir.eval_foldRound`: a round makes no check, appends the challenges to the history, and
  outputs the updated claim.
* `Whir.foldRound_perfectlyComplete`: a round is perfectly complete for a folding round that
  satisfies `FoldingRound.Complete`, when the lane bound leaves room for the growth.
* `Whir.foldLoop_perfectlyComplete`: the loop is perfectly complete when the lane bound leaves
  room for `k` rounds of growth.

## References

* [Arnon, G., Chiesa, A., Fenzi, G., and Yogev, E., *WHIR: Reed–Solomon Proximity Testing
    with Super-Fast Verification*][ACFY24]
-/

@[expose] public section

namespace Whir

open Interactive Interactive.Choreo
open scoped Interactive.Choreo.ProtocolNotation

variable {F : Type} [Field F] {ι : Type} {c : ℕ}

/-- **The protocol spec of one folding round.** The verifier draws the pre-challenge, the prover
sends the round message, and the verifier draws the challenge. -/
abbrev foldRoundSpec (R : FoldingRound F ι c) : OracleProtocolSpec :=
  OracleProtocolSpec.challenge R.PreChal
    (OracleProtocolSpec.message R.Msg fun _ =>
      OracleProtocolSpec.challenge R.Chal OracleProtocolSpec.done)

/-- **One folding round**, for a claim and a message whose bit count `n` equals `j + c + 1` by
`hn`. The verifier draws `pre`, the prover sends the honest round message for the claim weight and
the message, and the verifier draws `ch`. The output claim is the update of the claim, the
challenges join the history, and the prover's message folds. The oracles pass through. -/
def foldRoundOf {B : OracleBundle} (R : FoldingRound F ι c) (j : ℕ) {n : ℕ}
    (hn : n = j + c + 1) :
    Choreo.OracleScript (FoldStmt R n) B (FoldStmt R (j + c)) B (foldRoundSpec R)
      (Fin (2 ^ n) → F) (Fin (2 ^ (j + c)) → F) :=
  protocol
    input s, oracles o, witness m
    verifier sends challenge pre : R.PreChal
    prover sends msg : R.Msg := R.honestMsg pre (s.claim.cast hn).weight (castMsg hn m)
    verifier sends challenge ch : R.Chal
    output ⟨R.updateClaim pre ch msg (s.claim.cast hn), s.history ++ [(pre, ch)]⟩, oracles o,
      witness R.foldMessage pre ch (castMsg hn m)

/-- **One folding round** from `j + c + 1` bits to `j + c` bits, the round of `foldRoundOf` with
no cast. In the notation:

```
protocol
  input s, oracles o, witness m
  verifier sends challenge pre : R.PreChal
  prover sends msg : R.Msg := R.honestMsg pre s.claim.weight m
  verifier sends challenge ch : R.Chal
  output ⟨R.updateClaim pre ch msg s.claim, s.history ++ [(pre, ch)]⟩, oracles o,
    witness R.foldMessage pre ch m
```
-/
abbrev foldRound {B : OracleBundle} (R : FoldingRound F ι c) (j : ℕ) :
    Choreo.OracleScript (FoldStmt R (j + c + 1)) B (FoldStmt R (j + c)) B (foldRoundSpec R)
      (Fin (2 ^ (j + c + 1)) → F) (Fin (2 ^ (j + c)) → F) :=
  foldRoundOf R j rfl

/-- **The protocol spec of the folding loop**: `k` copies of `foldRoundSpec R`. -/
abbrev foldLoopSpec (R : FoldingRound F ι c) (k : ℕ) : OracleProtocolSpec :=
  Choreo.repeatDownProtocolSpec (fun _ => foldRoundSpec R) k OracleProtocolSpec.done

/-- **The folding loop**: `k` folding rounds `foldRound R (k - 1), …, foldRound R 0`, from a claim
on `k + c` bits to a claim on `c` bits, with the challenges of all rounds in the history. Each
round starts from a statement on `j + 1 + c` bits, which the loop casts to `j + c + 1` bits. -/
def foldLoop {B : OracleBundle} (R : FoldingRound F ι c) (k : ℕ) :
    Choreo.OracleScript (FoldStmt R (k + c)) B (FoldStmt R c) B (foldLoopSpec R k)
      (Fin (2 ^ (k + c)) → F) (Fin (2 ^ c) → F) :=
  protocol
    input s, witness m
    repeat downward j < k from s, statement FoldStmt R (j + c), oracles B,
        witness (Fin (2 ^ (j + c)) → F), protocol foldRoundSpec R
      run foldRoundOf R j (Nat.add_right_comm j 1 c)
    input s, oracles o, witness m
    output s.cast (Nat.zero_add c), oracles o, witness castMsg (Nat.zero_add c) m

/-! ### The transcript -/

/-- On the transcript `(pre, msg, ch)`, a folding round makes no check, updates the claim with the
challenges and the round message, appends the challenges to the history, and passes the oracle
data on. -/
@[simp]
theorem eval_foldRound {B : OracleBundle} (R : FoldingRound F ι c) (j : ℕ)
    (s : FoldStmt R (j + c + 1)) (o : B.Data) (pre : R.PreChal) (msg : R.Msg) (ch : R.Chal) :
    (foldRound (B := B) R j s).eval o ⟨pre, ⟨msg, ⟨ch, ⟨⟩⟩⟩⟩ =
      ([], ⟨R.updateClaim pre ch msg s.claim, s.history ++ [(pre, ch)]⟩, o) :=
  rfl

/-- The folding rounds of a list of challenges applied to a message with `k` lane bits, oldest
round first. The result is the message with no lane bits. A list that is longer or shorter than
`k` gives junk. An honest transcript has `k` challenges. -/
def FoldingRound.foldMsgs (R : FoldingRound F ι c) :
    List (R.PreChal × R.Chal) → {k : ℕ} → (Fin (2 ^ (k + c)) → F) → Fin (2 ^ c) → F
  | [], k, m => fun w =>
      m ⟨w.val, w.2.trans_le (Nat.pow_le_pow_right two_pos (Nat.le_add_left c k))⟩
  | _ :: _, 0, m => fun w =>
      m ⟨w.val, w.2.trans_le (Nat.pow_le_pow_right two_pos (Nat.le_add_left c 0))⟩
  | p :: hs, k + 1, m =>
      FoldingRound.foldMsgs R hs
        (R.foldMessage p.1 p.2 (castMsg (Nat.add_right_comm k 1 c) m))

/-- **The folded word reads as the encoding of the folded message.** Take `k` lane bits, a message
`m` whose lanes are below `D`, and the lane bound with room for `k` rounds of growth. Folding the
columns of the honest level word by `k` challenges gives the encoding of the message folded by the
same challenges, at every position. This is the relation that the read phase assumes between the
old word and the output of the folding loop (`foldLoop`). -/
theorem FoldingRound.consistent_levelWord (R : FoldingRound F ι c) (E : ProductEncoding F c ι)
    (hC : ∀ j, R.Complete E j) (hist : List (R.PreChal × R.Chal)) (k D : ℕ)
    (hlen : hist.length = k) (hD : D + k * R.growth ≤ 2 ^ c) (m : Fin (2 ^ (k + c)) → F)
    (hm : LanesBelow k D m) :
    R.Consistent E hist (E.toLaneCode.levelWord k m) (R.foldMsgs hist m) :=
  sorry

/-! ### Completeness -/

/-- **Perfect completeness of one folding round**, for a folding round that satisfies the
completeness identity at `j`. If the claim holds on the message and the lanes of the message are
below `D` with room for the growth of the round, then the updated claim holds on the folded
message, whose lanes are below `D + growth`. -/
theorem foldRound_perfectlyComplete {B : OracleBundle} (R : FoldingRound F ι c)
    (E : ProductEncoding F c ι) (j D : ℕ) (hC : R.Complete E j) (hD : D + R.growth ≤ 2 ^ c) :
    Choreo.PerfectlyComplete (foldRound (B := B) R j)
      {x | x.1.1.claim.Holds x.2 ∧ LanesBelow (j + 1) D (asLevel j x.2)}
      {x | x.1.1.claim.Holds x.2 ∧ LanesBelow j (D + R.growth) x.2} :=
  sorry

/-- **Perfect completeness of the folding loop**, for a folding round that satisfies the
completeness identity at every round. If the claim holds on the message and the lanes are below
`D`, with room for `k` rounds of growth, then the final claim holds on the folded message, whose
only lane is below `D + k * growth`. -/
theorem foldLoop_perfectlyComplete {B : OracleBundle} (R : FoldingRound F ι c)
    (E : ProductEncoding F c ι) (hC : ∀ j, R.Complete E j) (k D : ℕ)
    (hD : D + k * R.growth ≤ 2 ^ c) :
    Choreo.PerfectlyComplete (foldLoop (B := B) R k)
      {x | x.1.1.claim.Holds x.2 ∧ LanesBelow k D x.2}
      {x | x.1.1.claim.Holds x.2 ∧
        LanesBelow 0 (D + k * R.growth) (castMsg (Nat.zero_add c).symm x.2)} :=
  sorry

end Whir
