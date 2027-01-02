/-
Copyright (c) 2024-2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pablo Martín Vinuelas, Quang Dao
-/
module

public import ArkLib.Commitments.Functional.Hachi.RingSwitch.LiftRelations

/-!
# Range parameters of the honest Hachi chain

One numeric quantity of the Hachi opening [NOZ26] appears as the Eq. (20) ball radius, as the
public bound of the `R^lin` statement and as the lift's `bound`. Another appears as the zero-check
range base and as the digit base of the committed quotient. `HonestRangeParams` bundles these
numbers with the inequalities that the honest direction of the chain needs.

## Main definitions

* `HonestRangeParams`: the digit base `b`, the ball radius `γ` and the zero-check range base
  `bZero`, with the inequalities of the honest chain.
* `HonestRangeParams.ofPinnedDigitBase`: the parameters at `γ = b - 1` and `bZero = b`.

## Main statements

* `HonestRangeParams.pinned_of_soundness_orientations`: adding the reverse orientation
  `bZero - 1 ≤ γ` pins `γ = bZero - 1 < q / 2`.
* `HonestRangeParams.digitBaseOk`, `HonestRangeParams.digitBaseOk_range`: the digit base is
  admissible at `γ` and at the range bound `bZero - 1`.

## Implementation notes

The structure and its lemmas were split out of the legacy `Legacy/HonestChain.lean` with unchanged
names and statements, so that the native chain (`Opening.lean`) does not depend on the legacy
protocol layer. The legacy file imports this one.

## References

* [Nguyen, N. K., O'Rourke, G., and Zhang, J., *Hachi: Efficient Lattice-Based Multilinear
  Polynomial Commitments over Extension Fields*][NOZ26]
-/

@[expose] public section

open RingSwitching RingSwitching.Lift

namespace ArkLib.Lattices.Ajtai.InnerOuter

/-- **Range parameters of the honest Hachi chain**, with the relations its seams need — *honest
direction only*.

* `b` — the balanced digit base of the honest committer and of the box `S_b` in `paperRelOut`;
  `hb`/`hbq` are the balanced-digit conditions (`balancedZmodDigit_valMinAbs_mem`).
* `γ` — the ball radius of `relOut`'s range checks, the `R^lin` statement's public bound (`rlinStmt`
  sets `bound := γ`) and, forced by the honest seam, the lift's own `bound`. `hbγ` is the box→ball
  transport condition of `paperRelOut_subset_relOut`.
* `bZero` — the zero-check range base of `relBatched`, and (the same number, deliberately) the
  base of the quotient's hidden gadget decomposition, so that the digits `w̃` range-checks are the
  digits the commitment binds. `hγZero` is the batching bridge's honest `z`-half condition;
  `hbZero`/`hbZeroq`/`hbZeroγ` are the digit-base admissibility triple `DigitBaseOk q γ bZero`,
  satisfiable at `bZero = b`.

Note what is **not** here: the reverse orientation `bZero − 1 ≤ γ`. The batching bridge's honest
direction does not need it (`batchingBridge_perfectlyComplete` uses only `γ ≤ bZero − 1`), so this
structure leaves `γ` free. The nested zero-check's completeness does need it, so the composed
opening takes it as the separate hypothesis `hZeroγ` (`hachiOpening_perfectlyComplete`), and the
batching bridge's pull-back needs it as well. Adding that orientation pins `γ = bZero − 1 < q/2`
(`pinned_of_soundness_orientations`), a point realized by `ofPinnedDigitBase`. -/
structure HonestRangeParams (q : ℕ) where
  /-- Balanced digit base (also the box base `S_b` of `paperRelOut`). -/
  b : ℕ
  /-- `relOut` ball radius = `R^lin` public bound = the lift's `bound`. -/
  γ : ℕ
  /-- Zero-check range base of `relBatched`. -/
  bZero : ℕ
  /-- The digit base is nontrivial. -/
  hb : 1 < b
  /-- Anti-wraparound for balanced digits: they are centered representatives. -/
  hbq : b ≤ q / 2
  /-- Box ⊆ ball: `paperRelOut b ⊆ relOut γ`. -/
  hbγ : b / 2 ≤ γ
  /-- Batching bridge, honest direction, `z` half. -/
  hγZero : γ ≤ bZero - 1
  /-- The quotient's digit base is nontrivial. -/
  hbZero : 1 < bZero
  /-- Anti-wraparound for the quotient digits: they are centered representatives. -/
  hbZeroq : bZero ≤ q / 2
  /-- The quotient digit radius fits the `relOut` ball: `⌊bZero/2⌋ ≤ γ`. -/
  hbZeroγ : bZero / 2 ≤ γ

namespace HonestRangeParams

variable {q : ℕ}

/-- **The parameters are satisfiable at `O(b)`**, at `γ = bZero − 1 = b − 1` and `bZero = b`: the
value the batching bridge's pull-back orientation `bZero − 1 ≤ γ` forces on top of the honest
inequalities. So the pinned point of `pinned_of_soundness_orientations` is not merely consistent —
it is realized, at a `γ` and a range base that are both `O(b)` and, since `b ≤ q/2`, strictly
below `q/2`.

This is what the gadget decomposition of the quotient buys. Range-checking raw quotient rows
instead makes the same demand unsatisfiable below `q/2`: `rhoShort_half` forces
`bZero ≥ q/2 + 1`, hence `γ = q/2`. -/
def ofPinnedDigitBase (b : ℕ) (hb : 1 < b) (hbq : b ≤ q / 2) : HonestRangeParams q where
  b := b
  γ := b - 1
  bZero := b
  hb := hb
  hbq := hbq
  hbγ := by omega
  hγZero := le_refl _
  hbZero := hb
  hbZeroq := hbq
  hbZeroγ := by omega

variable (P : HonestRangeParams q)

/-- **Where the parameters pin, with the digit-committed quotient.** Adding the batching bridge's
*pull-back* orientation `bZero − 1 ≤ γ` — the one `HonestRangeParams` omits, because the batching
bridge's honest direction does not need it — forces `γ = bZero − 1`, and that value is **strictly
below** `q/2`.

Both `γ` and the range box `[−(bZero−1), bZero−1]` are therefore real constraints, and at
`ofPinnedDigitBase b` the pinned point is `γ = b − 1 = O(1)`. Were `w̃` to carry raw quotient
rows, the same step would force `γ = q/2 = bZero − 1`, at which `relOut`'s ball check
`‖·‖∞ ≤ γ` and the range box are both vacuous over `ZMod q`, and `LiftCom.Collision` would place
no effective norm restriction on the quotient block. -/
theorem pinned_of_soundness_orientations (hγ' : P.bZero - 1 ≤ P.γ) :
    P.γ = P.bZero - 1 ∧ P.γ < q / 2 := by
  have h1 := P.hγZero
  have h2 := P.hbZero
  have h3 := P.hbZeroq
  exact ⟨by omega, by omega⟩

/-- The zero-check digit base is greater than one. -/
theorem one_lt_bZero : 1 < P.bZero := P.hbZero

/-- The quotient's digit base is admissible at the chain's own norm bound `γ` — the bundled form
`DigitBaseOk`, which is what the lift and the batching bridge consume. -/
theorem digitBaseOk : DigitBaseOk q P.γ P.bZero :=
  ⟨P.hbZero, P.hbZeroq, P.hbZeroγ⟩

/-- The same admissibility at the *range* bound `bZero − 1`, the form the batching bridge's honest
direction consumes: `⌊bZero/2⌋ ≤ bZero − 1` holds for every base `> 1`. -/
theorem digitBaseOk_range : DigitBaseOk q (P.bZero - 1) P.bZero :=
  ⟨P.hbZero, P.hbZeroq, by have := P.hbZero; omega⟩

end HonestRangeParams

end ArkLib.Lattices.Ajtai.InnerOuter
