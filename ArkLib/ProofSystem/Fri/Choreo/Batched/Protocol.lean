/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Julian Sutherland, Quang Dao, Alexander Hicks, Devon Tuma, Ilia Vlasov, František Silváši
-/
module

public import ArkLib.Data.CodingTheory.ProximityGenerator.Basic
public import ArkLib.ProofSystem.Fri.Choreo.Protocol

/-!
# Batched FRI as one protocol block

Batched FRI tests whether `m + 1` words on the initial domain `ω` are jointly close to the initial
Reed–Solomon code. It is one batching round in front of FRI (`Fri.Choreo.fri`):

* **The batching round** (`batchRound G`). The verifier sends a seed `x : S`, drawn uniformly.
  The generator `G : CoreDefinitions.Generator S (Fin (m + 1)) F` turns it into the coefficients
  `G x`, and the round outputs the combined word `∑ i, G x i • f i` of the input words `f i`. The
  combined word is a virtual oracle: nobody commits it. A query to it at a point queries every
  input word at that point (`combineWords`). The prover sends nothing. Its witness, the `m + 1`
  polynomials of the input words, becomes the combined polynomial `∑ i, G x i • p i`.
* **FRI** (`Fri.Choreo.fri ω s hs d l`) then runs on the combined word.

Written in the `protocol` notation, the batching round and batched FRI read

```
-- batchRound G
protocol
  input (), oracles f, witness ps
  verifier sends challenge x : S
  output Fin.elim0, oracles (combineWords (G x)).comp f, witness ∑ i, G x i • ps i

-- batchedFri ω s hs d l G
protocol
  input x, witness ps
  run batchRound G
  run fri ω s hs d l
```

The first `run` is `Choreo.bind`: FRI starts from the statement and oracles that the batching
round outputs (`batchedFri_eq_bind`).

## The words

Throughout, `m + 1` is the number of input words. They are held as one oracle of type
`Fin (m + 1) → F → F`, queried pointwise through `batchInput F m`: the query `(i, y)` asks for
`f i y`. `batchInput F m` is the slot of FRI's word history `historySlot F m`, and FRI
starts from the history `historySlot F 0` of one word. The output oracle of the batching round is
that history, and its only word is the combined word.

## The virtual combined word

`combineWords a` is an `OracleMap` from the input words to the history of one word. Its data map
sends the words `w` to the word `y ↦ ∑ i, a i * w i y`. It answers a query `(0, y)` with the
verifier sum `combineQuery a y`, which queries `(i, y)` for `i = 0, …, m` and adds the answers
with the weights `a i` (`VerifierComp.sumFin`). The verifier sum runs as an oracle computation
through `VerifierComp.value`, and its pure interpreter `VerifierComp.eval` gives the law of the
map (`eval_combineQuery`). The output oracles of the batching round are `combineWords (G x)`
composed with the input oracles, as a Sum-check round outputs `S.fixOracle r` composed with its
input oracles.

A query to the exported word `0` of `batchedFri` makes `m + 1` reads of the input words. A query
to a later word makes one read of the prover's message.

## Main definitions

* `Fri.Choreo.batchInput`: the oracle slot of the `m + 1` input words.
* `Fri.Choreo.combineQuery`, `Fri.Choreo.combineWords`: the virtual combined word.
* `Fri.Choreo.batchProtocolSpec`, `Fri.Choreo.batchRound`: the batching round as a `Choreo` script.
* `Fri.Choreo.batchedFriProtocolSpec`, `Fri.Choreo.batchedFri`: batched FRI as one protocol block,
  the batching round followed by `Fri.Choreo.fri`.

## Main results

* `Fri.Choreo.eval_combineQuery`: the combined word answers with the weighted sum of the input
  words.
* `Fri.Choreo.eval_batchRound`: the batching round makes no checks and outputs the combined word.
* `Fri.Choreo.batchedFri_eq_bind`: the block is the batching round bound to FRI, by `rfl`.

## References

* [Ben-Sasson, E., Carmon, D., Ishai, Y., Kopparty, S., and Saraf, S., *Proximity Gaps for
  Reed–Solomon Codes*][BCIKS20]
-/

@[expose] public section

namespace Fri.Choreo

open Interactive Interactive.Choreo Interaction Domain CompPoly OracleComp PFunctor
open scoped Interactive.Choreo.ProtocolNotation

variable {F : Type} [Field F] {m : ℕ}

variable (F m) in
/-- **The input oracle of batched FRI**: the `m + 1` input words `f 0, …, f m`, held as one
function `Fin (m + 1) → F → F` and queried pointwise. The query `(i, y)` asks for `f i y`. It is
the oracle slot of FRI's word history `historySlot F m`. In FRI this slot holds the words of `m`
folds. Here the same slot holds the batch of input words. -/
abbrev batchInput : OracleSlot :=
  historySlot F m

/-! ### The virtual combined word -/

/-- **A query to the combined word at `y`**: the verifier sum over `i = 0, …, m` of `a i` times the
answer to the query `(i, y)` to the input words. It runs over the scope of the input words alone. -/
def combineQuery (a : Fin (m + 1) → F) (y : F) :
    VerifierComp (.base (batchInput F m).bundle) F :=
  VerifierComp.sumFin (m + 1) fun i => do
    let v : F ← VerifierComp.query (c₀ := .base (batchInput F m).bundle) (o := batchInput F m)
      (OracleMap.id _) (i, y)
    pure (a i * v)

/-- Under total evaluation, a query to the combined word at `y` makes no checks and returns
`∑ i, a i * w i y`. -/
theorem eval_combineQuery (a : Fin (m + 1) → F) (y : F) (w : Fin (m + 1) → F → F) :
    (combineQuery a y).eval (c := .base _) w = ([], ∑ i, a i * w i y) := by
  rw [combineQuery, VerifierComp.eval_sumFin_of_checks_eq_nil]
  · rfl
  · exact fun _ => rfl

/-- **The combined word** with the coefficients `a`, as a virtual oracle over the `m + 1` input
words. Its data is the history of the one word `y ↦ ∑ i, a i * w i y`. It answers a query `(0, y)`
with `combineQuery a y`, which makes the `m + 1` queries `(i, y)` to the input words. -/
def combineWords (a : Fin (m + 1) → F) :
    OracleMap (batchInput F m).bundle (historySlot F 0).bundle where
  f w := fun _ y => ∑ i, a i * w i y
  impl.toFun q := (combineQuery a q.2).value (OracleMap.id _)
  law w q := (VerifierComp.simulate_value (c := .base _) _ w _).trans
    (congrArg Prod.snd (eval_combineQuery a q.2 w))

/-- The data of the combined word is the weighted sum of the input words. -/
@[simp]
theorem combineWords_f (a : Fin (m + 1) → F) (w : Fin (m + 1) → F → F) (j : Fin 1) (y : F) :
    (combineWords a).f w j y = ∑ i, a i * w i y :=
  rfl

/-! ### The batching round -/

variable [DecidableEq F] (S : Type)

/-- The protocol of the batching round: one challenge, the seed in `S`. -/
abbrev batchProtocolSpec : OracleProtocolSpec :=
  OracleProtocolSpec.challenge S OracleProtocolSpec.done

variable {S}

/-- **The batching round** with the generator `G`. The input is the `m + 1` words, and the
prover's witness is their polynomials. The verifier sends the seed `x`. The round outputs the
empty list of challenges and the history of the combined word. That word is the virtual oracle
`combineWords (G x)` over the input words. The prover's witness becomes the combined polynomial
`∑ i, G x i • ps i`. The round makes no checks: FRI tests the combined word. -/
def batchRound (G : CoreDefinitions.Generator S (Fin (m + 1)) F) :
    OracleScript Unit (batchInput F m).bundle (Fin 0 → F) (historySlot F 0).bundle
      (batchProtocolSpec S) (Fin (m + 1) → CPolynomial F) (CPolynomial F) :=
  protocol
    input (), oracles f, witness ps
    verifier sends challenge x : S
    output Fin.elim0, oracles (combineWords (G x)).comp f, witness ∑ i, G x i • ps i

/-- On the seed `x`, the batching round makes no checks, outputs the empty list of challenges and
the history of the combined word `y ↦ ∑ i, G x i * w i y`. -/
@[simp]
theorem eval_batchRound (G : CoreDefinitions.Generator S (Fin (m + 1)) F)
    (w : Fin (m + 1) → F → F) (x : S) :
    (batchRound G ()).eval w ⟨x, ⟨⟩⟩ = ([], Fin.elim0, (combineWords (G x)).f w) :=
  rfl

/-! ### Batched FRI -/

section batchedFri

variable (F S) in
/-- The protocol of batched FRI: the seed of the batching round, then FRI's protocol. -/
abbrev batchedFriProtocolSpec (n k l : ℕ) : OracleProtocolSpec :=
  FreeM.append (batchProtocolSpec S) fun _ => friProtocolSpec F n k l

variable {n k : ℕ} (ω : SmoothCosetFftDomain n F) (s : Fin (k + 1) → ℕ+)
  (hs : ∑ j, (s j : ℕ) ≤ n) (d : ℕ+) (l : ℕ) (G : CoreDefinitions.Generator S (Fin (m + 1)) F)

/-- **Batched FRI** with the generator `G`, as one protocol block. From the `m + 1` input words
and their polynomials `ps`:

1. The batching round (`batchRound G`) draws the seed `x` and outputs the history of the combined
   word `∑ i, G x i • f i`, a virtual oracle over the input words. The witness becomes the
   combined polynomial `∑ i, G x i • ps i`.
2. FRI (`fri ω s hs d l`) runs on the combined word.

The output is FRI's: the `k + 1` challenges of the folds, the final polynomial and the history of
`k + 1` words. Word `0` of the history is the combined word. The block is `Choreo.bind` of the two
scripts (`batchedFri_eq_bind`). -/
def batchedFri :
    OracleScript Unit (batchInput F m).bundle (FinalStatement F k) (historySlot F k).bundle
      (batchedFriProtocolSpec F S n k l) (Fin (m + 1) → CPolynomial F) (CPolynomial F) :=
  protocol
    input x, witness ps
    run batchRound G
    run fri ω s hs d l

/-- The block `batchedFri` is the batching round bound to FRI. -/
theorem batchedFri_eq_bind :
    batchedFri ω s hs d l G = fun x => (batchRound G x).bind fun y => fri ω s hs d l y :=
  rfl

end batchedFri

end Fri.Choreo
