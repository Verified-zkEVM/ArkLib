/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen
-/
module

public import ArkLib.ProofSystem.Binius.Binius64.Domain
public import ArkLib.ProofSystem.Binius.Binius64.Opening.Spec
public import ArkLib.ProofSystem.Binius.Binius64.RingSwitch.Table
import Mathlib.Data.Fin.Rev

/-!
# Binius64 public evaluation

The prover ring-switches a claim on the public words, then runs product sumcheck
from the highest packed coordinate to the lowest. The verifier knows the words
and evaluates both terminal factors directly, so this check does not use FRI.

## Main definitions

* `packedLog`
* `Messages`
* `Evaluation`
* `packingPoint`
* `packedPoint`

## Main statements

* `verify_eq_some_iff_factors`

## References

* [Diamond, B. E., and Posen, J., *Polylogarithmic Proofs for Multilinears over
  Binary Towers*][DP24]

Parts of this file were produced with Codex, Antigravity, and Claude.
-/

@[expose] public section

namespace Binius.Binius64.PublicEvaluation

open RingSwitching.Packing.ProductSumcheck.Computable (evalTable)

/-- Binary logarithm of the padded number of pairs of public words. -/
def packedLog (wordCount : ℕ) : ℕ := (wordCount - 1).log2

/-- The local evaluation claim, its ring-switching columns, and the sumcheck messages. -/
structure Messages where
  /-- Evaluation before extension to the full public point. -/
  claim : Ghash
  /-- Columns sent before the row challenge. -/
  columns : RingSwitch.BasisIndex → Ghash
  /-- Sumcheck messages, in high-to-low coordinate order. -/
  rounds : Array (CompressedSumcheck.RoundMessage Ghash)

/-- The terminal factors and the accepted evaluation at the full point. -/
structure Evaluation where
  /-- Evaluation of the packed public words. -/
  packed : Ghash
  /-- Evaluation of the ring-switching multiplier. -/
  multiplier : Ghash
  /-- Local evaluation extended by zero in the remaining coordinates. -/
  extended : Ghash
  deriving BEq, Repr

/-- The low coordinates select the bit within a packed pair of words. -/
def packingPoint (point : Array Ghash) (i : Fin 7) : Ghash := point[i.val]?.getD 0

/-- The following coordinates select the packed word. -/
def packedPoint (n : ℕ) (point : Array Ghash) (i : Fin n) : Ghash :=
  point[7 + i.val]?.getD 0

/-- The packed segment is zero outside its span, giving one factor per surplus coordinate. -/
def extensionFactor (n : ℕ) (point : Array Ghash) : Ghash :=
  (point.extract (7 + n) point.size).foldl (fun acc r => acc * (1 - r)) 1

/-- Generate the public evaluation messages from the public words and supplied challenges. -/
def prove (words : Array UInt64) (point : Array Ghash) (row : Fin 7 → Ghash)
    (challenges : Array Ghash) : Option Messages := do
  let n := packedLog words.size
  if point.size < 7 + n || challenges.size != n then failure
  let packed ← RingSwitch.packWitness n words
  let table := RingSwitch.packedTable (n := n) packed
  let z := packedPoint n point
  let claim := RingSwitch.sourceEvaluation (2 ^ n) (packingPoint point) z Fin.elim0 table
  let columns := RingSwitch.honestColumns (2 ^ n) z Fin.elim0 table
  let multiplier := RingSwitch.multiplierTable (2 ^ n) z Fin.elim0 row
  let rounds := CompressedSumcheck.honestRounds (fun b => multiplier (b ∘ Fin.rev))
    (fun b => table (b ∘ Fin.rev)) challenges
  return ⟨claim, columns, rounds⟩

/-- Verify the public opening using the two factors computed from public data. -/
def verify (words : Array UInt64) (point : Array Ghash) (row : Fin 7 → Ghash)
    (challenges : Array Ghash) (messages : Messages) : Option Evaluation := do
  let n := packedLog words.size
  if point.size < 7 + n || challenges.size != n then failure
  let packed ← RingSwitch.packWitness n words
  let t ← RingSwitch.headVerify (packingPoint point) messages.claim messages.columns row
  let running ← Opening.roundTarget t messages.rounds challenges
  let r : Fin n → Ghash := fun i => challenges[i.rev.val]?.getD 0
  let p := evalTable (RingSwitch.packedTable packed) r
  let a := RingSwitch.evaluateMultiplier (2 ^ n) (packedPoint n point) Fin.elim0 row r
  let _ ← Opening.checkFinal running a p
  return ⟨p, a, extensionFactor n point * messages.claim⟩

/-- The public verifier requires the ring-switching target and the product of the two
terminal evaluations. It returns the supplied local claim with the zero-extension factor. -/
theorem verify_eq_some_iff_factors (words : Array UInt64) (point : Array Ghash)
    (row : Fin 7 → Ghash) (challenges : Array Ghash) (messages : Messages)
    (out : Evaluation) (packed : Array Ghash)
    (hPack : RingSwitch.packWitness (packedLog words.size) words = some packed)
    (hPoint : 7 + packedLog words.size ≤ point.size)
    (hSize : challenges.size = packedLog words.size) :
    let n := packedLog words.size
    let z := packedPoint n point
    let p := RingSwitch.packedTable (n := n) packed
    let a := RingSwitch.multiplierTable (2 ^ n) z Fin.elim0 row
    let r : Fin n → Ghash := fun i => challenges[i.rev.val]?.getD 0
    verify words point row challenges messages = some out ↔
      ∃ target, RingSwitch.headVerify (packingPoint point) messages.claim messages.columns row =
          some target ∧
        Opening.roundTarget target messages.rounds challenges =
          some (evalTable p r * evalTable a r) ∧
        out = ⟨evalTable p r, evalTable a r, extensionFactor n point * messages.claim⟩ := by
  intro n z p a r
  unfold verify
  simp only [not_lt_of_ge hPoint, hSize, bne_self_eq_false, hPack, RingSwitch.evaluateMultiplier]
  change (RingSwitch.headVerify (packingPoint point) messages.claim messages.columns row).bind
      (fun target => (Opening.roundTarget target messages.rounds challenges).bind fun running =>
        (Opening.checkFinal running (evalTable a r) (evalTable p r)).bind fun _ =>
          some ⟨evalTable p r, evalTable a r, extensionFactor n point * messages.claim⟩) =
    some out ↔ _
  simp only [Option.bind_eq_some_iff, Opening.checkFinal_eq_some_iff]
  constructor
  · rintro ⟨target, hHead, running, hRunning, value, ⟨hProduct, _⟩, hOut⟩
    exact ⟨target, hHead, hProduct ▸ hRunning, (Option.some.inj hOut).symm⟩
  · rintro ⟨target, hHead, hRunning, rfl⟩
    exact ⟨target, hHead, _, hRunning, _, ⟨rfl, rfl⟩, rfl⟩

end Binius.Binius64.PublicEvaluation
