/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao, František Silváši, Julian Sutherland, Ilia Vlasov, Alexander Hicks
-/
module

public import ArkLib.ProofSystem.Fri.Choreo.Rounds

/-!
# The FRI protocol as one script

FRI tests whether a word on a smooth coset FFT domain `ω` of size `2 ^ n` is close to a polynomial
of degree less than `2 ^ (∑ j, s j) * d`. With folding exponents `s : Fin (k + 1) → ℕ+`, a final
degree bound `d` and `l` queries, the protocol has three phases:

1. `k` fold rounds (`foldRound s i`, for `i = 0, …, k - 1`). In round `i` the verifier sends a
   challenge. The prover folds its polynomial with it and commits the evaluations of the fold as
   a new word.
2. The final fold (`finalFold s d`). The verifier sends a last challenge, and the prover sends the
   last fold in the clear. The verifier checks that its degree is less than `d`.
3. The query round (`queryRound ω s hs l`). The verifier sends `l` positions of the initial domain
   and checks every fold along the path of each position.

`fri ω s hs d l` writes this as one script in the `protocol` notation, calling the rounds:

```
protocol
  input α, witness p
  repeat i < k from α, statement (Fin i → F), oracles (historySlot F i).bundle
    run foldRound s i
  run finalFold s d
  run queryRound ω s hs l
```

The script starts from the empty list of challenges `α`, the history of the input word and the
prover's polynomial `p`. The input line does not name the input oracles: the first fold round
reads them, and the block itself never does. Fold round `i` goes from the `i` challenges so far
and the history of `i + 1` words to `i + 1` challenges and `i + 2` words. The final fold outputs
all `k + 1` challenges and the final polynomial (`FinalStatement`), and the query round forwards
them with the history of `k + 1` words. `fri` has the type of a round, `OracleScript`, and a
larger protocol runs it with a `run` line, as batched FRI does (`Fri.Choreo.batchedFri`).

## Main definitions

* `Fri.Choreo.FinalStatement`: the output statement, the `k + 1` challenges and the final
  polynomial.
* `Fri.Choreo.friProtocolSpec`: the protocol of FRI, the fold rounds' protocols, then the final fold's
  and the query round's.
* `Fri.Choreo.fri`: FRI as one script.

## Main statements

* `Fri.Choreo.fri_eq_repeatUp`: the block is `Choreo.repeatUp` of the fold rounds in front of
  `Choreo.bind` of the final fold and the query round, by `rfl`.

## Implementation notes

The `repeat` line expands to `Choreo.repeatUp`, which puts the last fold round in front of the
tail first (see `ArkLib.Interactive.Choreo.Repeat`). With this order, the statement type
`Fin i → F` and the oracles `historySlot F i` at every boundary agree by definition. The query
round is the last `run` line, and the block's decision is therefore the query round's own
decision, not a `Choreo.verifierRun` step. A query to the output history thus makes one read of
the words, as the FRI test `readCounts` checks.
-/

@[expose] public section

namespace Fri.Choreo

open Interactive Interactive.Choreo Domain CompPoly PFunctor
open scoped Interactive.Choreo.ProtocolNotation

variable {F : Type} [Field F] [DecidableEq F] {n k : ℕ}

variable (F k) in
/-- The output statement of FRI: the `k + 1` challenges and the final polynomial. -/
abbrev FinalStatement : Type := (Fin (k + 1) → F) × CPolynomial F

variable (F n k) in
/-- **The protocol of FRI**: `foldProtocolSpec F` for each of the `k` fold rounds, then
`finalProtocolSpec F` for the final fold and `queryProtocolSpec n l` for the query round. -/
abbrev friProtocolSpec (l : ℕ) : OracleProtocolSpec :=
  repeatProtocolSpec (fun _ => foldProtocolSpec F) k
    (FreeM.append (finalProtocolSpec F) fun _ => queryProtocolSpec n l)

variable (ω : SmoothCosetFftDomain n F) (s : Fin (k + 1) → ℕ+) (hs : ∑ j, (s j : ℕ) ≤ n)
  (d : ℕ+) (l : ℕ)

/-- **The FRI protocol**: the `k` fold rounds `foldRound s 0, …, foldRound s (k - 1)`, then the
final fold `finalFold s d` and the query round `queryRound ω s hs l`. It starts from the empty list
of challenges, the history of the input word and the prover's polynomial. It ends with all
`k + 1` challenges, the final polynomial and the history of the `k + 1` committed words. The
schedule must fit in the domain, `hs : ∑ j, s j ≤ n` (see `Fri.Choreo.Rounds`). -/
def fri : OracleScript (Fin 0 → F) (historySlot F 0).bundle (FinalStatement F k)
    (historySlot F k).bundle (friProtocolSpec F n k l) (CPolynomial F) (CPolynomial F) :=
  protocol
    input α, witness p
    repeat i < k from α, statement (Fin i → F), oracles (historySlot F i).bundle
      run foldRound s i
    run finalFold s d
    run queryRound ω s hs l

/-- **The expansion of the FRI block**: `Choreo.repeatUp` of the fold rounds, in front of the final
fold followed by the query round (`Choreo.bind`). The last line is the query round itself. -/
theorem fri_eq_repeatUp :
    fri ω s hs d l = fun α =>
      Choreo.repeatUp (m := .oracle) (T := fun i => Fin i → F)
        (B := fun i => (historySlot F i).bundle) (W := fun _ => CPolynomial F)
        (p := fun _ => foldProtocolSpec F) k
        (fun i x => foldRound s i x)
        (fun x => (finalFold s d x).bind fun y => queryRound ω s hs l y) α :=
  rfl

end Fri.Choreo
