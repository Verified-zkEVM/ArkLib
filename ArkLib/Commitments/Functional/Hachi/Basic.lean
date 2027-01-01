/-
Copyright (c) 2024-2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tobias Rothmann
-/
module

public import ArkLib.Commitments.Functional.Hachi.Commitment
public import ArkLib.Commitments.Functional.Hachi.Legacy.Basic
public import ArkLib.Commitments.Functional.Hachi.TraceHead.Basic
public import ArkLib.Commitments.Functional.Hachi.Gadget.Basic
public import ArkLib.Commitments.Functional.Hachi.InnerOuter.Basic
public import ArkLib.Commitments.Functional.Hachi.QuadEval.Basic
public import ArkLib.Commitments.Functional.Hachi.RingSwitch.Basic
public import ArkLib.Commitments.Functional.Hachi.ZeroCheck.Basic
public import ArkLib.Commitments.Functional.Hachi.Sumcheck.Basic
public import ArkLib.Commitments.Functional.Hachi.Concrete
public import ArkLib.Commitments.Functional.Hachi.Params

/-!
# Hachi: a Lattice-Based Multilinear Polynomial Commitment

Formalization of the Hachi [NOZ26] functional commitment — a lattice-based commitment to
multilinear polynomials with evaluation-opening proofs, built on the Greyhound [NS24]
inner-outer Ajtai commitment over the power-of-two cyclotomic ring `Z_q[X] / (X^{2^α} + 1)`.

An opening is a chain of nine reductions carrying a polynomial-evaluation claim `f(x) = y` down
to a single evaluation claim on the committed table, closed by an end-piece that reveals that
table. Each link is certified in both security directions: coordinate-wise special soundness
(CWSS) — a witness is extracted from a structured tree of accepting transcripts, with the
cryptographic failure modes of extraction appearing as *escape events* rather than as witnesses —
and perfect completeness. The soundness side lives in the legacy oracle-reduction layer
(`Legacy/`). The completeness side has a native interaction-layer implementation: one plain
script per link, composed into `hachiOpening` (`Opening.lean`) and packaged as a
`FunctionalCommitment` with correctness (`Correctness.lean`).

The scheme is nonrecursive: one iteration closed by revealing the reduced witness. The
recursive opening of [NOZ26] §4.5 is not formalized; the reason is recorded in
`docs/kb/audits/noz26-recursion-z-packing.md`.

## Folder structure

The folder is organized by paper section; each subfolder carries a `Basic.lean` umbrella
re-export, and this file is the umbrella for the whole development.

* `Gadget/` (§2.1) — the base-`b` Ajtai gadget matrix `G` and its digit-decomposition inverse
  `G⁻¹` (`Core`), with centered `ℓ∞` / `ℓ₂²` norm bounds for both directions (`Norms`). `Core`
  carries **two** decompositions, deliberately: the full-width `DigitDecomposition` for arbitrary
  residues (message and inner digits, `δ = ⌈log_b q⌉`) and the short-input
  `BoundedDigitDecomposition` for the folded witness `z`, whose digit count `τ` is set by the
  deterministic bound `‖z‖∞ ≤ 2ʳ·ω·⌊b/2⌋` rather than by `q` (`τ = 5` at the `ℓ = 30`
  parameters — see `Params.lean`).
* `TraceHead/` (§3.1) — the one-message scalar trace head, coefficient packing, and
  honest-committer coverage into the message-bounded scalar relation `relScalarEvalMsgShort`.
  The native script `traceHead` is not a link of `hachiOpening`: it composes in front of the
  bridge into `QuadEval` at `relPolyEval` (`quadEvalBridge_perfectlyComplete`).
* `EvalSplit.lean` (§4, Eq. (12)) — multilinear evaluation as the vector–matrix–vector product
  `mb(xl) ⬝ᵥ (toMatrix p *ᵥ mb(xh))`.
* `InnerOuter/` (§4.1) — the inner-outer Ajtai commitment: the scheme with its weak openings
  (`Scheme`), perfect correctness (`Correctness`), the weak-binding reduction to Module-SIS
  (`Security`), and the pinned power-of-two ring (`Arithmetic`).
* `QuadEval/` (§4.2, Figure 3) — the quadratic polynomial-evaluation reduction: gadget algebra
  (`Gadgets`), relations and norm constants (`Relations`), the honest response
  (`HonestResponse`), the native script and its completeness (`Reduction`), and the zero-round
  polynomial-level bridge (`Bridge`). Lemma 8 special soundness and the legacy completeness proofs
  are in `Legacy/QuadEval/Soundness.lean` and `Legacy/QuadEval/Completeness.lean`.
* `RingSwitch/`, `ZeroCheck/`, `Sumcheck/` (§4.3) — the HMZ25 lift, the zero-check, and the
  sumcheck loop, each with its native script and completeness theorem. The legacy completeness
  proofs are in the matching `Legacy/` folders.
* `EndPiece/` (§4.3, closing) — the terminal link: the prover reveals the reduced witness and the
  guarded verifier checks the evaluation claim against it directly.
* `Commitment.lean` — the multilinear evaluation oracle and the honest `keygen` / `commit`.
* `Script.lean`, `CommitInput.lean`, `RangeParams.lean` — the plain-relation view of the native
  scripts, the commitment-input adapter script, and the honest range parameters
  `HonestRangeParams` shared by every link.
* `Opening.lean` — the local sum-check `nestedSumcheck` and the composed nonrecursive opening
  `hachiOpening`, each with perfect completeness.
* `Correctness.lean` — the opening as a `FunctionalCommitment` (`hachiCommitment`), with
  fixed-oracle and random-oracle correctness.
* `Concrete.lean` — the same commitment at the concrete Ajtai lift commitment `D · (z ‖ ρ)`,
  where the whole honest run is computable; `scripts/HachiRuntime.lean` runs it.
* `Legacy/` — the legacy oracle-reduction layer: each link as a `Reduction` with
  coordinate-wise special soundness and completeness, the composed soundness certificate
  (`Composition.lean`), the composed honest chain (`HonestChain.lean`), the nonrecursive
  `Commitment.Scheme` with perfect correctness (`Correctness.lean`, `Concrete.lean`), and the
  profile statements that need this layer (`Params.lean`).
* `Params.lean` — the [NOZ26] Figure 9 `ℓ = 30` parameters (`q = 4294967197`, `b = 16`,
  `δ = 8`, `r = m = 10`, `ω = 16`, `α = 10`) **at `τ = 5`** rather than Figure 9's tabulated
  `τ = 4`, plus the arithmetic facts the chain consumes at them: `16⁵ < q` — five balanced digits
  cannot cover all residues — and `honestZBound ≤ balancedDigitCapacity 16 5`. `τ = 5` is what
  §4.4's own rule ("the smallest `τ` with `b^τ > β`") yields here, under both §4.4's
  `β = 2ʳ·ω·b = 262144` and the sharper `131072` proved in this development, for which `5` digits
  are minimal (`tau_minimal`). Figure 9's tabulated `z = 30583` is exactly four digits' balanced
  capacity; the paper does not derive that entry as a deterministic bound on `z`. See the
  `Params.lean` module docstring and `docs/kb/papers/NOZ26.md`. At this profile the inner-SIS
  target of the weak-binding reduction is trivially solvable for every one-row key
  (`HachiParams.innerSISSolutionAtProfile_valid`), so the reduction gives no concrete binding
  guarantee here. The CWSS, inclusion, and extraction statements are unaffected; a concrete
  binding claim needs a tighter norm analysis or revised parameters.

Importing this file brings in the whole development. A new file joins its folder umbrella; the
umbrella chain carries it here.

Generic infrastructure this builds on: the CWSS notion and its composition in
`OracleReduction/Security/CoordinateWiseSpecialSoundness/`, the cyclotomic-ring norm theory in
`Data/Lattices/CyclotomicRing/`, and the simple Ajtai commitment in
`Commitments/Ordinary/Ajtai/Simple/`.

## References

* [Nguyen, N. K., and Seiler, G., *Greyhound: Fast Polynomial Commitments from Lattices*][NS24]
* [Nguyen, N. K., O'Rourke, G., and Zhang, J., *Hachi: Efficient Lattice-Based Multilinear
    Polynomial Commitments over Extension Fields*][NOZ26]
-/

@[expose] public section
