/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen, Quang Dao, Alexander Hicks
-/
module

public import ArkLib.ProofSystem.Binius.BinaryBasefold.Algebra
public import ArkLib.ProofSystem.Binius.BinaryBasefold.Domain
public import ArkLib.ProofSystem.Fri.Rounds

/-!
# Binary Basefold as a protocol block

This file states the evaluation IOP of Binary Basefold ([DP24], Construction 4.12) as one block
in the `protocol` notation (`ArkLib.Interactive.Choreo.Notation`). The prover has committed to the
word `f⁽⁰⁾ = encode β t` of a multilinear `t` in `ℓ` variables and claims `t(r) = s`. Fix the
folding factor `ϑ`, the number `k + 1` of blocks, `ℓ = ϑ · (k + 1)`, the rate parameter `R` and
the number `γ` of query repetitions. Numbered references are to the May 2026 revision of [DP24]
(ePrint 2024/504).

The parties run Sum-check on `h(X) = eq̃(r, X) · t(X)` with the claim `s`, in blocks of `ϑ`
rounds. In round `i` the prover sends `hᵢ(X) = ∑_w h(r'₀, …, r'_{i-1}, X, w)`, the verifier
checks `sᵢ = hᵢ(0) + hᵢ(1)`, sends `r'ᵢ` and sets `s_{i+1} = hᵢ(r'ᵢ)` (`sumcheckRound`). After
each block but the last, the prover commits the folded word `f⁽ⁱ⁾` for the next block start `i`
(`commitBlock`). After the last block it sends `c = f⁽ℓ⁾(0, …, 0)` in the clear (`finalBlock`).
The verifier checks `s_ℓ = eq̃(r, r') · c`, sends the query points and runs the query phase
(`queryPhase`). The block reads

```
-- basefold β R γ
protocol
  input (s, r)
  repeat b < k from (s, ![]), statement (L × (Fin (ϑ * b) → L)), oracles (historySlot L b).bundle
    run commitBlock β r b
  run (s', r', c), oracles w ← finalBlock β r
  verifier checks "claim" : s' = eqTilde r r' * c
  verifier sends challenge v : Fin γ → Fin (ϑ * (k + 1) + R) → Fin 2
  verifier runs _ := queryPhase β w r' c v
  output ()

-- commitBlock β r b
protocol
  input x
  repeat j < ϑ from x, statement (L × (Fin (ϑ * b + j) → L)), oracles (historySlot L b).bundle
    run sumcheckRound r (ϑ * b + j)
  input (s, r'), oracles w, witness t
  prover sends oracle g : L → L := honestWord β t r'
  output (s, r'), oracles appendWord w g

-- sumcheckRound r i
protocol
  input (s, r'), oracles w, witness t
  prover sends h : Message L 2 := honestMessage r t r'
  verifier checks "sum" : evaluate L 2 h 0 + evaluate L 2 h 1 = s
  verifier sends challenge r'ᵢ : L
  output (evaluate L 2 h r'ᵢ, Fin.snoc r' r'ᵢ), oracles w
```

`finalBlock β r` is `commitBlock β r k` with `prover sends c : L := honestWord β t r' 0` and
`output (s, r', c), oracles w` in place of the oracle message.

In [DP24], Construction 4.12, the rounds and the commitments are the loop of step 2. Line 6 of the
loop commits the folded word (`commitTail`), and line 5 sends the final value `c` (`finalTail`).
After the last block, `closingSteps` is the claim check `s_ℓ = eq̃(r, r') · c` of step 3 followed
by the query phase of step 4.

The query phase reads like [DP24], Construction 4.12, step 4. For each of the `γ` points `v`, the
verifier walks the block starts `i = 0, ϑ, …, ϑ · k`. At `i` it reads the committed word `f⁽ⁱ⁾` at
the `2 ^ ϑ` points of the fiber of `v` (`fiberPoint`). When `i > 0` it checks that the value
`cᵢ` folded from the previous word equals `f⁽ⁱ⁾` at the point of `v`. It then folds the values
on the fiber to `c_{i+ϑ}`. At the end it checks `c_ℓ = c`.

## Main definitions

* `roundProtocolSpec`, `blockProtocolSpec`, `finalProtocolSpec`, `queryProtocolSpec`,
  `basefoldProtocolSpec`: the protocol specs of a round, a block with its commitment, the last
  block, the query step and the whole construction.
* `sumcheckRound r i`: round `i` of Sum-check on `eq̃(r, X) · t(X)`.
* `commitBlock β r b`, `finalBlock β r`: block `b` of `ϑ` rounds with its commitment, and the last
  block with the final value `c`.
* `commitTail β b`, `finalTail β`: the commitment at the end of block `b`, the tail of
  `commitBlock`, and the final value `c`, the tail of `finalBlock`.
* `blockChallenges r' b`: the challenges `r'_{ϑb}, …, r'_{ϑb+ϑ-1}` of block `b`.
* `queryPhase β f r' c vs`: the verifier's query phase.
* `blockFold β w r' v b`, `queryChecks β w r' c v`: the value folded from word `b` on the fiber of
  `v`, and the checks of the query phase for the point `v`, on the words themselves.
* `closingSteps β r R γ`: the claim check, the query points and the query phase, the tail of
  `basefold` after `finalBlock`.
* `sumcheckRoundTable A i`, `commitBlockTable β A b`, `finalBlockTable β A`,
  `closingStepsWith β evalA R γ`, `closingStepsTable β A R γ`, `basefoldTable β R γ`: the
  general-multiplier versions taking an arbitrary Boolean multiplier table `A : ℕ → L`.
* `basefold β R γ`: the evaluation IOP of Construction 4.12.

## Main statements

* `eval_sumcheckRound`: what a round checks and outputs on a transcript.
* `eval_queryPhase`: the checks of the query phase, `queryChecks` for each point.
* `all_queryChecks_iff`: the checks `queryChecks` all pass iff each folded value is the next word
  at the point of `v`, and the last one is `c`.
* `commitBlock_eq_repeatUp`, `finalBlock_eq_repeatUp`, `basefold_eq_repeatUp`: the expansions of
  the blocks, by `rfl`. The expansion of `basefold` ends in the closing steps after the last block,
  written as a `protocol` block.
* `finalBlock_eq_repeatUp_finalTail`, `basefold_eq_repeatUp_closingSteps`: the same expansions with
  the tails named, by `rfl`.
* `eval_basefold_closing`, `eval_closingSteps`: the checks of the closing steps,
  `s_ℓ = eq̃(r, r') · c` and then the checks of the query phase.

## Implementation notes

* **Blocks, not a divisibility hypothesis.** The parameters are `ϑ` and `k`, and `ℓ` is
  `ϑ * (k + 1)`, where the paper assumes `ϑ ∣ ℓ`. Block `b` starts at round `ϑ * b`, and the
  challenges after round `ϑ * b + j` have the type `Fin (ϑ * b + j + 1) → L`, grown by `Fin.snoc`.
  The types at block boundaries agree by definition: `ϑ * (b + 1)` unfolds to `ϑ * b + ϑ`.
* **Nested loops.** The outer `repeat` runs the `k` blocks that end in a commitment, and each block
  runs its `ϑ` rounds with an inner `repeat`. The last block is the tail of the outer loop. Its
  rounds are the same `sumcheckRound`, and it ends with the message `c`.
* **The Sum-check round.** `sumcheckRound` is written here and does not reuse
  `Sumcheck.Summand.round`. There, the round message is a function of the statement and
  of the oracle data. Here, the honest round polynomial is a function of the witness `t`, and the
  oracle is a committed word, not the polynomial. The round has the protocol spec of Sum-check,
  `Sumcheck.roundProtocolSpec L 2`, and the same check `"sum"`.
* **One witness.** The prover's witness is the multilinear `t` throughout. It recomputes the round
  polynomials and the folded words from `t` and the challenges (`honestMessage`, `honestWord`).
* **The words.** The committed words are those of FRI (`Fri.historySlot`,
  `Fri.appendWord`, `Fri.readWord`): functions `L → L`, queried pointwise, kept as a
  history `Fin (b + 1) → L → L`. The paper commits a vector indexed by `B_{ℓ+R-i}`. The verifier
  here computes the point of `S⁽ⁱ⁾` from the coordinates (`fiberPoint`) and queries the word
  there.
* **The query phase has no branches.** The paper checks `cᵢ = f⁽ⁱ⁾(vᵢ, …)` only for `i > 0`. The
  program reads word `0` before the loop and runs the loop over the later words. Every loop step
  then makes the same check, and `eval_queryPhase` needs no case split.
* **Parameters.** The construction follows [DP24] when `L` is a finite binary field of degree `d`
  over `F₂`, `β` is an `F₂`-basis `(β₀, …, β_{d-1})` of `L` with `β₀ = 1`, `ϑ > 0`, `R ≥ 1`,
  `ℓ + R ≤ d`, and `γ > 0`. The definitions are total and accept every value of the parameters.
  Outside this range the honest prover need not pass. With `β = 0`, for example, the two points of
  a fiber coincide.
* **Evaluation.** `Choreo.eval` of a whole `repeat` loop needs a decomposition of the transcripts
  of `repeatProtocolSpec`, which `ArkLib.Interactive.Choreo.Repeat` does not provide. The evaluation
  lemmas therefore cover the pieces: a round (`eval_sumcheckRound`), the query phase
  (`eval_queryPhase`) and the closing steps (`eval_basefold_closing`). The expansion lemmas connect
  them to the blocks.
* **Named tails.** `commitTail`, `finalTail` and `closingSteps` name the pieces after the inner
  loops, which the security proofs treat one at a time. `commitBlock_eq_repeatUp` uses
  `commitTail`. `finalBlock_eq_repeatUp` and `basefold_eq_repeatUp` write their tails inline, as the
  scripts read. `finalBlock_eq_repeatUp_finalTail` and `basefold_eq_repeatUp_closingSteps` state
  them with the names.
* **When the verifier decides.** The verifier decides on the completed transcript, not during
  the interaction. Each round check is written before the round's challenge, and the claim check
  before the query points, but a failed check does not stop the run: the later challenges are
  drawn and the prover still sends its later messages and words. Only then does the decision of
  `Choreo.oracleVerifier` run. It rejects at the first failed check and makes no oracle query
  after it (`VerifierComp.run`). [DP24] instead aborts at the first failed check. Acceptance is
  unaffected: a run accepts exactly when every check passes, in both, and the moves before a
  failed check have the same distribution. What differs is the run after a failed check. Its
  transcript contains the later moves, the run pays for them, and a stateful prover or challenge
  oracle composed with the protocol is still called. The pure interpreter `Choreo.eval` records
  every check.

## References

* [Diamond, B. E. and Posen, J., *Polylogarithmic Proofs for Multilinears over Binary Towers*][DP24]
-/

@[expose] public section

namespace Binius.BinaryBasefold

open Interactive Interactive.Choreo PFunctor
open Sumcheck (Input)
open Sumcheck.Impl.Representation (Message evaluate)
open Fri (historySlot appendWord readWord eval_readWord)
open scoped Interactive.Choreo.ProtocolNotation

variable {L : Type} [Field L] [DecidableEq L]

/-! ### Protocols -/

variable (L) in
/-- The protocol spec of a Sum-check round: the round polynomial, a message of degree at most `2`,
then a challenge in `L`. -/
abbrev roundProtocolSpec : OracleProtocolSpec :=
  Sumcheck.roundProtocolSpec L 2

variable (L) in
/-- The protocol spec of a block with its commitment: `ϑ` Sum-check rounds, then a word `L → L`. -/
abbrev blockProtocolSpec (ϑ : ℕ) : OracleProtocolSpec :=
  repeatProtocolSpec (fun _ => roundProtocolSpec L) ϑ
    (OracleProtocolSpec.oracle (L → L) OracleInterface.instFunction OracleProtocolSpec.done)

variable (L) in
/-- The protocol spec of the last block: `ϑ` Sum-check rounds, then the final value `c` in the
clear. -/
abbrev finalProtocolSpec (ϑ : ℕ) : OracleProtocolSpec :=
  repeatProtocolSpec (fun _ => roundProtocolSpec L) ϑ
    (OracleProtocolSpec.message L fun _ => OracleProtocolSpec.done)

/-- The protocol spec of the query step: one challenge, `γ` points of `B_n`. -/
abbrev queryProtocolSpec (n γ : ℕ) : OracleProtocolSpec :=
  OracleProtocolSpec.challenge (Fin γ → Fin n → Fin 2) OracleProtocolSpec.done

variable (L) in
/-- **The protocol spec of Binary Basefold**: `k` blocks with their commitments, the last block,
then the query points. -/
abbrev basefoldProtocolSpec (ϑ k R γ : ℕ) : OracleProtocolSpec :=
  repeatProtocolSpec (fun _ => blockProtocolSpec L ϑ) k
    (FreeM.append (finalProtocolSpec L ϑ) fun _ => queryProtocolSpec (ϑ * (k + 1) + R) γ)

/-! ### The rounds -/

/-- **Round `i` of Sum-check on a general multiplier table `A` and `t`**. The prover sends
`tableHonestMessage A t r'`, the verifier checks `h(0) + h(1) = s`, samples `r'ᵢ`, and outputs
`(h(r'ᵢ), Fin.snoc r' r'ᵢ)`. -/
def sumcheckRoundTable {ℓ : ℕ} (A : ℕ → L) (i : ℕ) {B : OracleBundle} :
    OracleScript (L × (Fin i → L)) B (L × (Fin (i + 1) → L)) B (roundProtocolSpec L)
      (Input L 1 ℓ) (Input L 1 ℓ) :=
  protocol
    input (s, r'), oracles w, witness t
    prover sends h : Message L 2 := tableHonestMessage A t r'
    verifier checks "sum" : evaluate L 2 h 0 + evaluate L 2 h 1 = s
    verifier sends challenge r'ᵢ : L
    output (evaluate L 2 h r'ᵢ, Fin.snoc r' r'ᵢ), oracles w

/-- Evaluation of `sumcheckRoundTable` on a transcript `(h, x)`. -/
@[simp]
theorem eval_sumcheckRoundTable {ℓ : ℕ} (A : ℕ → L) (i : ℕ) {B : OracleBundle} (s : L)
    (r' : Fin i → L) (w : B.Data) (h : Message L 2) (x : L) :
    (sumcheckRoundTable (ℓ := ℓ) A i (B := B) (s, r')).eval w ⟨h, x, ⟨⟩⟩ =
      ([⟨"sum", decide (evaluate L 2 h 0 + evaluate L 2 h 1 = s)⟩],
        (evaluate L 2 h x, Fin.snoc r' x), w) :=
  rfl

/-- **Round `i` of Sum-check on `h(X) = eq̃(r, X) · t(X)`** ([DP24], Construction 4.12, step 2).
The statement is the claim `sᵢ` with the challenges `r'₀, …, r'_{i-1}`, and the witness is `t`.
The prover sends the honest round polynomial `hᵢ` (`honestMessage`). The verifier checks
`hᵢ(0) + hᵢ(1) = sᵢ`, sends `r'ᵢ` and outputs the claim `hᵢ(r'ᵢ)` with `r'ᵢ` appended to the
challenges. The oracles are forwarded. -/
def sumcheckRound {ℓ : ℕ} (r : Fin ℓ → L) (i : ℕ) {B : OracleBundle} :
    OracleScript (L × (Fin i → L)) B (L × (Fin (i + 1) → L)) B (roundProtocolSpec L)
      (Input L 1 ℓ) (Input L 1 ℓ) :=
  sumcheckRoundTable (eqTable r) i

/-- On the transcript `(h, x)`, round `i` checks `h(0) + h(1) = s` and outputs the claim `h(x)`
with `x` appended to the challenges. It forwards the oracles. -/
@[simp]
theorem eval_sumcheckRound {ℓ : ℕ} (r : Fin ℓ → L) (i : ℕ) {B : OracleBundle} (s : L)
    (r' : Fin i → L) (w : B.Data) (h : Message L 2) (x : L) :
    (sumcheckRound r i (B := B) (s, r')).eval w ⟨h, x, ⟨⟩⟩ =
      ([⟨"sum", decide (evaluate L 2 h 0 + evaluate L 2 h 1 = s)⟩],
        (evaluate L 2 h x, Fin.snoc r' x), w) :=
  rfl

/-! ### The blocks -/

variable (β : ℕ → L) {ϑ k : ℕ}

/-- **Block `b` with its commitment for a general multiplier table `A`**: the `ϑ` Sum-check
rounds `ϑ · b, …, ϑ · b + ϑ - 1`, then the prover commits `f⁽ϑ⁽ᵇ⁺¹⁾⁾ = honestWord β t r'`. -/
def commitBlockTable (A : ℕ → L) (b : ℕ) :
    OracleScript (L × (Fin (ϑ * b) → L)) (historySlot L b).bundle
      (L × (Fin (ϑ * (b + 1)) → L)) (historySlot L (b + 1)).bundle (blockProtocolSpec L ϑ)
      (Input L 1 (ϑ * (k + 1))) (Input L 1 (ϑ * (k + 1))) :=
  protocol
    input x
    repeat j < ϑ from x, statement (L × (Fin (ϑ * b + j) → L)), oracles (historySlot L b).bundle
      run sumcheckRoundTable A (ϑ * b + j)
    input (s, r'), oracles w, witness t
    prover sends oracle g : L → L := honestWord β t r'
    output (s, r'), oracles appendWord w g

/-- **The last block for a general multiplier table `A`**: the `ϑ` Sum-check rounds
`ϑ · k, …, ℓ - 1`, then the prover sends `c = f⁽ℓ⁾(0, …, 0)` in the clear. -/
def finalBlockTable (A : ℕ → L) :
    OracleScript (L × (Fin (ϑ * k) → L)) (historySlot L k).bundle
      (L × (Fin (ϑ * (k + 1)) → L) × L) (historySlot L k).bundle (finalProtocolSpec L ϑ)
      (Input L 1 (ϑ * (k + 1))) (Input L 1 (ϑ * (k + 1))) :=
  protocol
    input x
    repeat j < ϑ from x, statement (L × (Fin (ϑ * k + j) → L)), oracles (historySlot L k).bundle
      run sumcheckRoundTable A (ϑ * k + j)
    input (s, r'), oracles w, witness t
    prover sends c : L := honestWord β t r' 0
    output (s, r', c), oracles w

/-- **Block `b` with its commitment**: the `ϑ` Sum-check rounds `ϑ · b, …, ϑ · b + ϑ - 1`, then
the prover commits the folded word `f⁽ϑ⁽ᵇ⁺¹⁾⁾ = honestWord β t r'` ([DP24], Construction 4.12,
step 2 of the evaluation IOP, line 6, with the word folded at line 4). The history of `b + 1`
words becomes the history of `b + 2`. -/
def commitBlock (r : Fin (ϑ * (k + 1)) → L) (b : ℕ) :
    OracleScript (L × (Fin (ϑ * b) → L)) (historySlot L b).bundle
      (L × (Fin (ϑ * (b + 1)) → L)) (historySlot L (b + 1)).bundle (blockProtocolSpec L ϑ)
      (Input L 1 (ϑ * (k + 1))) (Input L 1 (ϑ * (k + 1))) :=
  commitBlockTable β (eqTable r) b

/-- **The last block**: the `ϑ` Sum-check rounds `ϑ · k, …, ℓ - 1`, then the prover sends the
final value `c = f⁽ℓ⁾(0, …, 0)` in the clear ([DP24], Construction 4.12, step 2, line 5). The
output statement is the final claim `s_ℓ`, all `ℓ` challenges and `c`. -/
def finalBlock (r : Fin (ϑ * (k + 1)) → L) :
    OracleScript (L × (Fin (ϑ * k) → L)) (historySlot L k).bundle
      (L × (Fin (ϑ * (k + 1)) → L) × L) (historySlot L k).bundle (finalProtocolSpec L ϑ)
      (Input L 1 (ϑ * (k + 1))) (Input L 1 (ϑ * (k + 1))) :=
  finalBlockTable β (eqTable r)

/-- **The commitment at the end of block `b`**: after the `ϑ` rounds of the block, the prover
sends the folded word `f⁽ϑ⁽ᵇ⁺¹⁾⁾ = honestWord β t r'` as an oracle. The statement passes on, and
the history of `b + 1` words becomes the history of `b + 2`. It is the tail of `commitBlock`
(`commitBlock_eq_repeatUp`). -/
def commitTail (b : ℕ) :
    OracleScript (L × (Fin (ϑ * b + ϑ) → L)) (historySlot L b).bundle
      (L × (Fin (ϑ * (b + 1)) → L)) (historySlot L (b + 1)).bundle
      (OracleProtocolSpec.oracle (L → L) OracleInterface.instFunction OracleProtocolSpec.done)
      (Input L 1 (ϑ * (k + 1))) (Input L 1 (ϑ * (k + 1))) :=
  protocol
    input (s, r'), oracles w, witness t
    prover sends oracle g : L → L := honestWord β t r'
    output ((s, r') : L × (Fin (ϑ * (b + 1)) → L)), oracles appendWord w g

/-- **The final value `c`**: after the `ϑ` rounds of the last block, the prover sends
`c = f⁽ℓ⁾(0, …, 0) = honestWord β t r' 0` in the clear. The output statement is the final claim,
all `ℓ` challenges and `c`. It is the tail of `finalBlock` (`finalBlock_eq_repeatUp_finalTail`). -/
def finalTail :
    OracleScript (L × (Fin (ϑ * k + ϑ) → L)) (historySlot L k).bundle
      (L × (Fin (ϑ * (k + 1)) → L) × L) (historySlot L k).bundle
      (OracleProtocolSpec.message L fun _ => OracleProtocolSpec.done)
      (Input L 1 (ϑ * (k + 1))) (Input L 1 (ϑ * (k + 1))) :=
  protocol
    input (s, r'), oracles w, witness t
    prover sends c : L := honestWord β t r' 0
    output ((s, r', c) : L × (Fin (ϑ * (k + 1)) → L) × L), oracles w

/-- **The expansion of a table block**: `Choreo.repeatUp` of `sumcheckRoundTable` in front of the
commitment. -/
theorem commitBlockTable_eq_repeatUp (A : ℕ → L) (b : ℕ) :
    commitBlockTable β (ϑ := ϑ) (k := k) A b = fun x =>
      Choreo.repeatUp (m := .oracle) (T := fun j => L × (Fin (ϑ * b + j) → L))
        (B := fun _ => (historySlot L b).bundle)
        (W := fun _ => Input L 1 (ϑ * (k + 1))) (p := fun _ => roundProtocolSpec L) ϑ
        (fun j y => sumcheckRoundTable A (ϑ * b + j) y) (commitTail β (k := k) b) x :=
  rfl

/-- **The expansion of the last table block**: `Choreo.repeatUp` of `sumcheckRoundTable` in front
of the final value. -/
theorem finalBlockTable_eq_repeatUp_finalTail (A : ℕ → L) :
    finalBlockTable β (ϑ := ϑ) (k := k) A = fun x =>
      Choreo.repeatUp (m := .oracle) (T := fun j => L × (Fin (ϑ * k + j) → L))
        (B := fun _ => (historySlot L k).bundle)
        (W := fun _ => Input L 1 (ϑ * (k + 1))) (p := fun _ => roundProtocolSpec L) ϑ
        (fun j y => sumcheckRoundTable A (ϑ * k + j) y) (finalTail β) x :=
  rfl

/-- **The expansion of a block**: `Choreo.repeatUp` of the rounds, in front of the commitment. -/
theorem commitBlock_eq_repeatUp (r : Fin (ϑ * (k + 1)) → L) (b : ℕ) :
    commitBlock β r b = fun x =>
      Choreo.repeatUp (m := .oracle) (T := fun j => L × (Fin (ϑ * b + j) → L))
        (B := fun _ => (historySlot L b).bundle)
        (W := fun _ => Input L 1 (ϑ * (k + 1))) (p := fun _ => roundProtocolSpec L) ϑ
        (fun j y => sumcheckRound r (ϑ * b + j) y) (commitTail β (k := k) b) x :=
  rfl

/-- **The expansion of the last block**: `Choreo.repeatUp` of the rounds, in front of the message
`c`. -/
theorem finalBlock_eq_repeatUp (r : Fin (ϑ * (k + 1)) → L) :
    finalBlock β r = fun x =>
      Choreo.repeatUp (m := .oracle) (T := fun j => L × (Fin (ϑ * k + j) → L))
        (B := fun _ => (historySlot L k).bundle)
        (W := fun _ => Input L 1 (ϑ * (k + 1))) (p := fun _ => roundProtocolSpec L) ϑ
        (fun j y => sumcheckRound r (ϑ * k + j) y)
        (protocol
          input (s, r'), oracles w, witness t
          prover sends c : L := honestWord β t r' 0
          output ((s, r', c) : L × (Fin (ϑ * (k + 1)) → L) × L), oracles w) x :=
  rfl

/-- **The expansion of the last block with `finalTail`**: `Choreo.repeatUp` of the rounds, in
front of the final value. -/
theorem finalBlock_eq_repeatUp_finalTail (r : Fin (ϑ * (k + 1)) → L) :
    finalBlock β r = fun x =>
      Choreo.repeatUp (m := .oracle) (T := fun j => L × (Fin (ϑ * k + j) → L))
        (B := fun _ => (historySlot L k).bundle)
        (W := fun _ => Input L 1 (ϑ * (k + 1))) (p := fun _ => roundProtocolSpec L) ϑ
        (fun j y => sumcheckRound r (ϑ * k + j) y) (finalTail β) x :=
  rfl

/-! ### The query phase -/

/-- **The challenges of block `b`**: `r'_{ϑb}, …, r'_{ϑb+ϑ-1}`, by which the verifier folds word
`b`. -/
def blockChallenges (r' : Fin (ϑ * (k + 1)) → L) (b : Fin (k + 1)) : Fin ϑ → L :=
  fun j => r' ⟨ϑ * b + j, by
    have := Nat.mul_le_mul_left ϑ b.isLt
    rw [Nat.mul_add_one] at this
    omega⟩

/-- **The query phase of Binary Basefold** ([DP24], Construction 4.12, step 4). For each point
`v`, in order, the verifier reads word `0` on the fiber of `v` over `ϑ` levels and folds the values
by the challenges of block `0`. For each later block start `i = ϑ · (b + 1)`, it reads word
`b + 1` on the fiber of `v` from level `i`, checks that the folded value `cᵢ` equals the value at
the point of `v` (`blockPos`), and folds the values by the challenges of block `b + 1`. At the end
it checks that the last folded value equals `c`. `eval_queryPhase` states the checks. -/
def queryPhase {σ₀ σ : OracleScope} [PrefixOf σ₀ σ] {n : ℕ}
    (f : OracleHandle σ₀ (historySlot L k)) (r' : Fin (ϑ * (k + 1)) → L) (c : L) {γ : ℕ}
    (vs : Fin γ → Fin n → Fin 2) : VerifierComp σ Unit := do
  for v in List.ofFn vs do
    -- word `0` on the fiber of `v`, folded by the challenges of block `0`
    let ys₀ ← readWord f 0 (fiberPoint β v 0 ϑ)
    let mut cᵢ := iteratedFoldFiber β v 0 (blockChallenges r' 0) ys₀
    for b in List.finRange k do
      -- the next block start
      let i := ϑ * ((b : ℕ) + 1)
      -- word `b + 1` on the fiber of `v` from level `i`
      let ys ← readWord f b.succ (fiberPoint β v i ϑ)
      VerifierComp.check "consistency" (cᵢ == ys (blockPos v i))
      cᵢ := iteratedFoldFiber β v i (blockChallenges r' b.succ) ys
    VerifierComp.check "final" (cᵢ == c)

/-- **The value folded from word `b`** on the fiber of `v`: the iterated fold, by the challenges of
block `b`, of the values of `w b` at the `2 ^ ϑ` points of the fiber of `v` from level `ϑ · b`.
For honest words it is the next word at the point of `v` (`blockFold_honestWord`). -/
def blockFold (w : Fin (k + 1) → L → L) (r' : Fin (ϑ * (k + 1)) → L) {n : ℕ}
    (v : Fin n → Fin 2) (b : Fin (k + 1)) : L :=
  iteratedFoldFiber β v (ϑ * b) (blockChallenges r' b) fun u => w b (fiberPoint β v (ϑ * b) ϑ u)

/-- **The checks of the query phase for the point `v`**, on the words `w`: for each block
`b < k`, the check `"consistency"` that the value folded from word `b` equals word `b + 1` at the
point of `v`. Then the check `"final"` that the value folded from the last word equals `c`. -/
def queryChecks (w : Fin (k + 1) → L → L) (r' : Fin (ϑ * (k + 1)) → L) (c : L) {n : ℕ}
    (v : Fin n → Fin 2) : List VerifierCheck :=
  (List.finRange k).map (fun b => ⟨"consistency", blockFold β w r' v b.castSucc ==
      w b.succ (fiberPoint β v (ϑ * ((b : ℕ) + 1)) ϑ (blockPos v (ϑ * ((b : ℕ) + 1))))⟩) ++
    [⟨"final", blockFold β w r' v (Fin.last k) == c⟩]

variable {β} in
/-- **The checks of the query phase**: they all pass iff the value folded from each word `b < k`
is word `b + 1` at the point of `v` in level `ϑ · (b + 1)`, and the value folded from the last
word is `c`. -/
theorem all_queryChecks_iff {R : ℕ} (w : Fin (k + 1) → L → L) (r' : Fin (ϑ * (k + 1)) → L) (c : L)
    (v : Fin (ϑ * (k + 1) + R) → Fin 2) :
    (queryChecks β w r' c v).all VerifierCheck.holds = true ↔
      (∀ b : Fin k, blockFold β w r' v b.castSucc = w b.succ (domainPoint β (ϑ * (b + 1)) v)) ∧
        blockFold β w r' v (Fin.last k) = c := by
  have hpos : ∀ b : Fin k, fiberPoint β v (ϑ * ((b : ℕ) + 1)) ϑ (blockPos v (ϑ * ((b : ℕ) + 1))) =
      domainPoint β (ϑ * ((b : ℕ) + 1)) v := fun b => by
    refine fiberPoint_blockPos β ?_ v
    have := Nat.mul_le_mul_left ϑ (show (b : ℕ) + 1 + 1 ≤ k + 1 by omega)
    rw [Nat.mul_add_one ϑ ((b : ℕ) + 1)] at this
    omega
  simp only [queryChecks, List.all_append, List.all_map, List.all_cons, List.all_nil,
    Bool.and_true, Bool.and_eq_true, List.all_eq_true, List.mem_finRange, true_implies,
    Function.comp_apply, beq_iff_eq, hpos]

/-- A fold along `List.finRange k` whose state after step `b` is `V b.succ`, whatever the state
before, and whose initial state is `V 0`. It collects the outputs `C b (V b.castSucc)` in order
and ends in `V (Fin.last k)`. -/
theorem foldl_finRange_chain {α S : Type} :
    ∀ {k : ℕ} (V : Fin (k + 1) → S) (C : Fin k → S → List α) (next : Fin k → S → S),
      (∀ b s, next b s = V b.succ) → ∀ (cs : List α) (s₀ : S), s₀ = V 0 →
      (List.finRange k).foldl (fun r b => (r.1 ++ C b r.2, next b r.2)) (cs, s₀) =
        (cs ++ (List.finRange k).flatMap (fun b => C b (V b.castSucc)), V (Fin.last k))
  | 0, V, C, next, _, cs, s₀, h₀ => by simp [h₀]
  | k + 1, V, C, next, hnext, cs, s₀, h₀ => by
    rw [List.finRange_succ, List.foldl_cons, List.foldl_map,
      foldl_finRange_chain (fun b => V b.succ) (fun b => C b.succ) (fun b => next b.succ)
        (fun b s => hnext b.succ s) _ _ (hnext 0 _)]
    simp only [List.flatMap_cons, List.flatMap_map, Fin.succ_castSucc, Fin.castSucc_zero,
      Fin.succ_last, List.append_assoc, h₀]

/-- **The checks of the query phase**: for each point `vs m`, in order, the checks `queryChecks`
on the words that `f` selects. -/
theorem eval_queryPhase {σ₀ σ : OracleScope} [inst : PrefixOf σ₀ σ] {n : ℕ}
    (f : OracleHandle σ₀ (historySlot L k)) (r' : Fin (ϑ * (k + 1)) → L) (c : L) {γ : ℕ}
    (vs : Fin γ → Fin n → Fin 2) (d : σ.bundle.Data) :
    (queryPhase β f r' c vs : VerifierComp σ Unit).eval d =
      ((List.finRange γ).flatMap fun m => queryChecks β (f.f (inst.map.f d)) r' c (vs m), ()) := by
  simp only [queryPhase, bind_pure_comp, id_map', List.mem_ofFn, VerifierComp.eval_monadBind,
    eval_readWord, List.mem_finRange, VerifierComp.eval_map, VerifierComp.eval_check,
    List.nil_append, ForInStep.yield.injEq, exists_eq', implies_true,
    VerifierComp.eval_forIn, ForInStep.value_yield, VerifierComp.eval_forIn_unit, Prod.mk.injEq,
    and_true]
  rw [List.ofFn_eq_map, List.flatMap_map]
  congr 1
  funext m
  rw [foldl_finRange_chain (blockFold β (f.f (inst.map.f d)) r' (vs m))
    (fun b s => [(⟨"consistency", s == f.f (inst.map.f d) b.succ
      (fiberPoint β (vs m) (ϑ * ((b : ℕ) + 1)) ϑ (blockPos (vs m) (ϑ * ((b : ℕ) + 1))))⟩ :
        VerifierCheck)])
    (fun b _ => iteratedFoldFiber β (vs m) (ϑ * ((b : ℕ) + 1)) (blockChallenges r' b.succ) fun t =>
      f.f (inst.map.f d) b.succ (fiberPoint β (vs m) (ϑ * ((b : ℕ) + 1)) ϑ t))
    (fun _ _ => rfl) []
    (iteratedFoldFiber β (vs m) 0 (blockChallenges r' 0) fun t =>
      f.f (inst.map.f d) 0 (fiberPoint β (vs m) 0 ϑ t)) rfl]
  simp only [queryChecks, List.nil_append, ← List.map_eq_flatMap]

/-! ### Binary Basefold -/

/-- **The closing steps of Binary Basefold with a general multiplier evaluator `evalA`**: checks
`s' = evalA r' * c`, sends `γ` query points, and runs `queryPhase`. -/
def closingStepsWith (evalA : (Fin (ϑ * (k + 1)) → L) → L) (R γ : ℕ) :
    OracleScript (L × (Fin (ϑ * (k + 1)) → L) × L) (historySlot L k).bundle Unit
      OracleBundle.empty (queryProtocolSpec (ϑ * (k + 1) + R) γ) (Input L 1 (ϑ * (k + 1)))
      (Input L 1 (ϑ * (k + 1))) :=
  protocol
    input (s', r', c), oracles w
    verifier checks "claim" : s' = evalA r' * c
    verifier sends challenge v : Fin γ → Fin (ϑ * (k + 1) + R) → Fin 2
    verifier runs _ := queryPhase β w r' c v
    output ()

/-- **The closing steps for a general multiplier table `A`**, checking
`s' = foldCoeffs ℓ r' A 0 * c` and running `queryPhase`. -/
def closingStepsTable (A : ℕ → L) (R γ : ℕ) :
    OracleScript (L × (Fin (ϑ * (k + 1)) → L) × L) (historySlot L k).bundle Unit
      OracleBundle.empty (queryProtocolSpec (ϑ * (k + 1) + R) γ) (Input L 1 (ϑ * (k + 1)))
      (Input L 1 (ϑ * (k + 1))) :=
  closingStepsWith β (fun r' => foldCoeffs (ϑ * (k + 1)) r' A 0) R γ

/-- **The closing steps of Binary Basefold**: the final claim check and the query phase. After the
last block, the input is the final claim `s'`, all `ϑ · (k + 1)` challenges `r'` and the final
value `c`, with the `k + 1` committed words `w`. The verifier checks `s' = eq̃(r, r') · c`, sends
`γ` points of `B_{ϑ(k+1)+R}` and runs the query phase on the words. It is the tail of `basefold`
after `finalBlock` (`basefold_eq_repeatUp_closingSteps`). -/
def closingSteps (r : Fin (ϑ * (k + 1)) → L) (R γ : ℕ) :
    OracleScript (L × (Fin (ϑ * (k + 1)) → L) × L) (historySlot L k).bundle Unit
      OracleBundle.empty (queryProtocolSpec (ϑ * (k + 1) + R) γ) (Input L 1 (ϑ * (k + 1)))
      (Input L 1 (ϑ * (k + 1))) :=
  closingStepsWith β (eqTilde r) R γ

/-- **Binary Basefold for a general multiplier table `A : ℕ → L`**: reduces a product-sum claim
`s = ∑_{j < 2^ℓ} A_j · t(j)` on a committed word `f⁽⁰⁾ = encode β t` via `k` commitment blocks,
the last block, the final claim check `s_ℓ = foldCoeffs ℓ r' A 0 · c`, and `γ` query repetitions.
Specializing `A = eqTable r` recovers [DP24], Construction 4.12; taking `A` from
`RingSwitching.PrefixHead.multiplierTable` gives native unrolled FRI-Binius (Construction 5.1). -/
def basefoldTable (R γ : ℕ) :
    OracleScript (L × (ℕ → L)) (historySlot L 0).bundle Unit OracleBundle.empty
      (basefoldProtocolSpec L ϑ k R γ) (Input L 1 (ϑ * (k + 1))) (Input L 1 (ϑ * (k + 1))) :=
  protocol
    input (s, A)
    repeat b < k from (s, ![]), statement (L × (Fin (ϑ * b) → L)), oracles (historySlot L b).bundle
      run commitBlockTable β A b
    run (s', r', c), oracles w ← finalBlockTable β A
    verifier checks "claim" : s' = foldCoeffs (ϑ * (k + 1)) r' A 0 * c
    verifier sends challenge v : Fin γ → Fin (ϑ * (k + 1) + R) → Fin 2
    verifier runs _ := queryPhase β w r' c v
    output ()

/-- **The expansion of `basefoldTable` with `closingStepsTable`**. -/
theorem basefoldTable_eq_repeatUp_closingSteps (R γ : ℕ) :
    basefoldTable β (ϑ := ϑ) (k := k) R γ = fun (s, A) =>
      Choreo.repeatUp (m := .oracle) (T := fun b => L × (Fin (ϑ * b) → L))
        (B := fun b => (historySlot L b).bundle) (W := fun _ => Input L 1 (ϑ * (k + 1)))
        (p := fun _ => blockProtocolSpec L ϑ) k (fun b y => commitBlockTable β A b y)
        (fun y => (finalBlockTable β A y).bind (closingStepsTable β (k := k) A R γ)) (s, ![]) :=
  rfl

/-- **The evaluation IOP of Binary Basefold** ([DP24], Construction 4.12). The input is the
claim `s` and the point `r`, with the oracle `f⁽⁰⁾`, and the witness is `t`. The `k` blocks with
their commitments and the last block run Sum-check on `eq̃(r, X) · t(X)` from the claim `s`. The
verifier then checks `s_ℓ = eq̃(r, r') · c`, sends `γ` points of `B_{ℓ+R}` and runs the query
phase on the committed words.

The construction follows the paper on the parameter range of the module documentation. -/
def basefold (R γ : ℕ) :
    OracleScript (L × (Fin (ϑ * (k + 1)) → L)) (historySlot L 0).bundle Unit OracleBundle.empty
      (basefoldProtocolSpec L ϑ k R γ) (Input L 1 (ϑ * (k + 1))) (Input L 1 (ϑ * (k + 1))) :=
  protocol
    input (s, r)
    repeat b < k from (s, ![]), statement (L × (Fin (ϑ * b) → L)), oracles (historySlot L b).bundle
      run commitBlock β r b
    run (s', r', c), oracles w ← finalBlock β r
    verifier checks "claim" : s' = eqTilde r r' * c
    verifier sends challenge v : Fin γ → Fin (ϑ * (k + 1) + R) → Fin 2
    verifier runs _ := queryPhase β w r' c v
    output ()

/-- **The expansion of Binary Basefold**: `Choreo.repeatUp` of the blocks with their commitments,
from the claim `s` and no challenges, in front of the last block followed by the closing steps. -/
theorem basefold_eq_repeatUp (R γ : ℕ) :
    basefold β (ϑ := ϑ) (k := k) R γ = fun (s, r) =>
      Choreo.repeatUp (m := .oracle) (T := fun b => L × (Fin (ϑ * b) → L))
        (B := fun b => (historySlot L b).bundle) (W := fun _ => Input L 1 (ϑ * (k + 1)))
        (p := fun _ => blockProtocolSpec L ϑ) k (fun b y => commitBlock β r b y)
        (fun y => (finalBlock β r y).bind
          (protocol
            input (s', r', c), oracles w
            verifier checks "claim" : s' = eqTilde r r' * c
            verifier sends challenge v : Fin γ → Fin (ϑ * (k + 1) + R) → Fin 2
            verifier runs _ := queryPhase β w r' c v
            output ()))
        (s, ![]) :=
  rfl

/-- **The expansion of Binary Basefold with `closingSteps`**: `Choreo.repeatUp` of the blocks with
their commitments, in front of the last block followed by the closing steps. -/
theorem basefold_eq_repeatUp_closingSteps (R γ : ℕ) :
    basefold β (ϑ := ϑ) (k := k) R γ = fun (s, r) =>
      Choreo.repeatUp (m := .oracle) (T := fun b => L × (Fin (ϑ * b) → L))
        (B := fun b => (historySlot L b).bundle) (W := fun _ => Input L 1 (ϑ * (k + 1)))
        (p := fun _ => blockProtocolSpec L ϑ) k (fun b y => commitBlock β r b y)
        (fun y => (finalBlock β r y).bind (closingSteps β (k := k) r R γ)) (s, ![]) :=
  rfl

/-- **The checks of `closingStepsWith`**: on the query points `v`, the check `s' = evalA r' * c`,
then `queryChecks` for each point on the words `w`. -/
theorem eval_closingStepsWith (evalA : (Fin (ϑ * (k + 1)) → L) → L) (R γ : ℕ) (s' : L)
    (r' : Fin (ϑ * (k + 1)) → L) (c : L) (w : (historySlot L k).bundle.Data)
    (v : Fin γ → Fin (ϑ * (k + 1) + R) → Fin 2) :
    ((closingStepsWith β (k := k) evalA R γ (s', r', c)).eval w ⟨v, ⟨⟩⟩).1 =
      ⟨"claim", decide (s' = evalA r' * c)⟩ ::
        (List.finRange γ).flatMap fun m => queryChecks β (fun j => w j) r' c (v m) := by
  simp only [closingStepsWith, withInputOracles, Choreo.eval_check, List.cons.injEq, true_and]
  change (VerifierComp.eval (c := OracleScope.base (historySlot L k).bundle) w
    (queryPhase β (σ₀ := OracleScope.base (historySlot L k).bundle)
      (OracleMap.id (historySlot L k).bundle) r' c v >>= fun _ => pure ())).1 = _
  simp only [VerifierComp.eval_monadBind, eval_queryPhase, VerifierComp.eval_monadPure,
    List.append_nil]
  rfl

/-- **The checks after the rounds**: on the query points `v`, the closing steps of `basefold`
check `s_ℓ = eq̃(r, r') · c` and then make the checks of the query phase, `queryChecks` for each
point, on the committed words `w`. -/
theorem eval_basefold_closing (R γ : ℕ) (r : Fin (ϑ * (k + 1)) → L) (s' : L)
    (r' : Fin (ϑ * (k + 1)) → L) (c : L) (w : (historySlot L k).bundle.Data)
    (v : Fin γ → Fin (ϑ * (k + 1) + R) → Fin 2) :
    (((protocol
        input (s', r', c), oracles w
        verifier checks "claim" : s' = eqTilde r r' * c
        verifier sends challenge v : Fin γ → Fin (ϑ * (k + 1) + R) → Fin 2
        verifier runs _ := queryPhase β w r' c v
        output () :
      OracleScript (L × (Fin (ϑ * (k + 1)) → L) × L) (historySlot L k).bundle Unit
        OracleBundle.empty (queryProtocolSpec (ϑ * (k + 1) + R) γ) (Input L 1 (ϑ * (k + 1)))
        (Input L 1 (ϑ * (k + 1)))) (s', r', c)).eval w ⟨v, ⟨⟩⟩).1 =
      ⟨"claim", decide (s' = eqTilde r r' * c)⟩ ::
        (List.finRange γ).flatMap fun m => queryChecks β (fun j => w j) r' c (v m) :=
  eval_closingStepsWith β (eqTilde r) R γ s' r' c w v

/-- **The checks of the closing steps**: on the query points `v`, the check `s' = eq̃(r, r') · c`,
then `queryChecks` for each point on the words `w`. -/
theorem eval_closingSteps (r : Fin (ϑ * (k + 1)) → L) (R γ : ℕ) (s' : L)
    (r' : Fin (ϑ * (k + 1)) → L) (c : L) (w : (historySlot L k).bundle.Data)
    (v : Fin γ → Fin (ϑ * (k + 1) + R) → Fin 2) :
    ((closingSteps β (k := k) r R γ (s', r', c)).eval w ⟨v, ⟨⟩⟩).1 =
      ⟨"claim", decide (s' = eqTilde r r' * c)⟩ ::
        (List.finRange γ).flatMap fun m => queryChecks β (fun j => w j) r' c (v m) :=
  eval_closingStepsWith β (eqTilde r) R γ s' r' c w v

end Binius.BinaryBasefold
