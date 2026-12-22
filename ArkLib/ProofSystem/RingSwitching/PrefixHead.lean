/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen
-/
module

public import ArkLib.ProofSystem.RingSwitching.PrefixHead.Basic
public import ArkLib.ProofSystem.RingSwitching.PrefixHead.Protocol
public import ArkLib.ProofSystem.RingSwitching.PrefixHead.Soundness

/-!
# Generic computable prefix-and-surplus ring-switching head

This module re-exports the computable prefix-and-surplus ring-switching head for any degree-`2 ^ κ`
extension `L / K` presented by a `ComputableBasis`. It sits alongside the legacy noncomputable
`RingSwitching.Packing` library and provides:

1. `PrefixHead.Basic`: basis coordinates, prefix-and-surplus weights, honest columns, row batching,
   multiplier table, and algebraic read-back laws (100% computable).
2. `PrefixHead.Protocol`: the `ArkLib.Interactive` oracle protocol, verifier, honest prover, and
   perfect completeness (100% computable definitions).
3. `PrefixHead.Soundness`: the Schwartz–Zippel row-batching collision bound `κ / |L|` and
   headline `OracleVerifier.rbrKnowledgeSoundness`.

## Main definitions

* `RingSwitching.PrefixHead.ComputableBasis`
* `RingSwitching.PrefixHead.prefixWeight`, `RingSwitching.PrefixHead.foldVertical`,
  `RingSwitching.PrefixHead.honestColumns`, `RingSwitching.PrefixHead.batchColumns`,
  `RingSwitching.PrefixHead.reconstruct`, `RingSwitching.PrefixHead.sourceEvaluation`,
  `RingSwitching.PrefixHead.headVerify`, `RingSwitching.PrefixHead.multiplierTable`,
  `RingSwitching.PrefixHead.evaluateMultiplier`
* `RingSwitching.PrefixHead.Statement`, `RingSwitching.PrefixHead.OutputStatement`,
  `RingSwitching.PrefixHead.headProtocolSpec`, `RingSwitching.PrefixHead.headVerifier`,
  `RingSwitching.PrefixHead.headProver`, `RingSwitching.PrefixHead.head`

## Main statements

* `RingSwitching.PrefixHead.headVerify_honestColumns`
* `RingSwitching.PrefixHead.head_perfectCompleteness`
* `RingSwitching.PrefixHead.prob_batchColumns_eq_le`
* `RingSwitching.PrefixHead.head_rbrKnowledgeSoundness`

## References

* [Diamond, B. E., and Posen, J., *Polylogarithmic Proofs for Multilinears over Binary
  Towers*][DP24]

Parts of this file were produced with Codex, Antigravity, and Claude.
-/

@[expose] public section
