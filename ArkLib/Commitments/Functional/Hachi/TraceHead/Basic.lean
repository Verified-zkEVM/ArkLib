/-
Copyright (c) 2024-2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/
module

public import ArkLib.Commitments.Functional.Hachi.TraceHead.Commitment
public import ArkLib.Commitments.Functional.Hachi.Legacy.TraceHead.Completeness
public import ArkLib.Commitments.Functional.Hachi.TraceHead.Conformance
public import ArkLib.Commitments.Functional.Hachi.TraceHead.Protocol

/-!
# Scalar trace head

`Coefficients` packs the final variables' monomial coefficients over the fixed subring and states
that packing in the shared `RingSwitching.Packing` layer: the shared `packedMLE` of a
monomial-coefficient `ClaimLayout` with one opening coordinate. `Coordinates` indexes
`psi` by the monomials and turns the scaled trace equality into a coefficient inner product.
The native `Protocol` (`traceHead`) sends one ring value, checks the scaled trace equality, and
forwards the weak opening to `relPolyEval`; the legacy `Legacy/TraceHead/Protocol` states the
same head on the oracle-reduction layer, with a `CheckedObservation` read-back. The head
exercises only the packing,
evaluation and opening part of the shared layer (no batching, multiplier or sumcheck); its
conformance theorem, stated through the shared `sliceRel`, is in
`TraceHead/Conformance.lean`, so library consumers can import the identification.
`Legacy/TraceHead/Completeness` and `Commitment` supply honest execution and balanced-gadget
commitment coverage, including the additional message bound for the nonrecursive opening chain.

The construction uses the fixed subring as a ring and does not use its field identification
(`Subfield/Field.lean`). The native verifier's check `checkComp` runs through the computable
`traceHComp`, which agrees with the noncomputable `traceH` (`traceHComp_eq`, `checkComp_eq_check`),
so the check evaluates under `#eval`. The trace head is not part of the nonrecursive opening
`hachiOpening`: it composes in front of the bridge into `QuadEval`
(`quadEvalBridge_perfectlyComplete`) at the relation `relPolyEval`. The recursive
trace handoff of [NOZ26] §4.5 has separate proof obligations.

## References

* [Nguyen, N. K., O'Rourke, G., and Zhang, J., *Hachi: Efficient Lattice-Based Multilinear
  Polynomial Commitments over Extension Fields*][NOZ26]
-/

@[expose] public section
