/-
Copyright (c) 2024-2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tobias Rothmann, Pablo Martín Vinuelas, Quang Dao
-/
module

public import ArkLib.Commitments.Functional.Hachi.QuadEval.HonestResponse
public import ArkLib.Commitments.Functional.Hachi.Script

/-!
# Hachi's polynomial-evaluation reduction (`QuadEval`) as a native script

This file states Hachi's polynomial-evaluation reduction [NOZ26, §4.2, Figure 3] as a plain script
of the interaction layer and proves that it is perfectly complete. The prover sends the short
commitment `v = D ŵ` of its carrier decomposition. The verifier draws the challenge vector
`c ∈ C^{2^r}` and outputs `(stmt, v, c)`. The verifier makes no check: the Eq. (20) conditions
live in the output relation `relOut`, and the prover's final state is the response `(ŵ, t̂, ẑ)`
of Eq. (20), which is never sent.

## Main definitions

* `quadEvalSpec`: the wire format, one message `v` and one challenge vector `c`.
* `quadEval`: the reduction as a `Choreo.PlainScript`, for given digit decompositions of the
  carrier and of the masked opening `z`.

## Main statements

* `quadEval_perfectlyComplete`: from `relInMsgShort` into the ball-relaxed `relOut`, under the
  digit range bounds and the honest-`z` bound `2ʳ · ω · msgBound ≤ zBound`.
* `quadEval_perfectlyComplete_boundedBalancedDigits`: the same statement at balanced message
  digits and bounded balanced `z` digits.
* `quadEval_perfectlyComplete_paperRelOut`: from `relInBoxMsgShort` into the paper-exact
  `paperRelOut`, whose range checks use the balanced-digit box `S_b` of Eq. (20), under the
  two-sided box bounds on the digits.
* `quadEval_perfectlyComplete_boundedBalancedDigits_paperRelOut`: the paper-exact statement at
  balanced message digits and bounded balanced `z` digits.

## Implementation notes

* The four statements are those of the legacy `quadEvalReduction_perfectCompleteness`,
  `…_boundedBalancedDigits`, `…_paperRelOut` and `…_boundedBalancedDigits_paperRelOut`. The
  ball-relaxed `relOut` relaxes the box `S_b` to the enclosing `ℓ∞` ball, so only the paper-exact
  pair is completeness for the Figure 3 verifier as the paper writes it. The ball-relaxed proof
  is the protocol-free `mem_relOut_of_relIn` of `QuadEval/HonestResponse.lean` at every challenge
  vector, together with the honest-`z` bound `vecLInftyNorm_honestZ_le`; the paper-exact pair uses
  `mem_paperRelOut_of_relIn` instead.
* The script is computable: both honest computations, `honestComputeV` and
  `honestComputeResp`, are computable functions of the statement, the witness and the challenge.

## References

* [Nguyen, N. K., O'Rourke, G., and Zhang, J., *Hachi: Efficient Lattice-Based Multilinear
    Polynomial Commitments over Extension Fields*][NOZ26]
-/

@[expose] public section

namespace ArkLib.Lattices.Ajtai.InnerOuter

open CompPoly ArkLib.Lattices.CyclotomicModulus
open WeakBinding
open OracleComp Interactive

variable {q : ℕ} [NeZero q] [Fact (Nat.Prime q)] [BEq (ZMod q)] [LawfulBEq (ZMod q)]
  (Φ : CyclotomicModulus (ZMod q)) [IsCyclotomic Φ]
variable {innerRows messageDigits outerRows innerDigits dRows zDigits zBound m r : Nat}
variable {ω : ℕ}

/-- **The wire format of `QuadEval`**: the prover sends the carrier commitment `v`, and the
verifier answers with the challenge vector `c ∈ C^{2^r}`. -/
abbrev quadEvalSpec (Φ : CyclotomicModulus (ZMod q)) [IsCyclotomic Φ] (dRows ω r : ℕ) :
    ProtocolSpec :=
  ProtocolSpec.message (CarrierCom Φ dRows) fun _ =>
    ProtocolSpec.challenge (Fin (2 ^ r) → ShortChallenge Φ ω) ProtocolSpec.done

open scoped Interactive.Choreo.ProtocolNotation in
/-- **Hachi's `QuadEval` reduction as a native script.** On the
statement `X`, the prover holds the witness `w` and sends the carrier commitment
`v = honestComputeV X w`. The verifier draws the challenge vector `c` and outputs `(X, v, c)`.
The prover's final state is the response `honestComputeResp X w c`. -/
def quadEval
    (pp : Hachi.PublicParamsD Φ innerRows (2 ^ m) messageDigits outerRows (2 ^ r) innerDigits
      dRows)
    {base : ZMod q} (ddCarrier : DigitDecomposition base messageDigits)
    (ddZ : BoundedDigitDecomposition base zDigits zBound) :
    Choreo.PlainScript
      (QuadEvalStatement Φ innerRows (2 ^ m) messageDigits outerRows (2 ^ r) innerDigits dRows)
      (QuadEvalStatement Φ innerRows (2 ^ m) messageDigits outerRows (2 ^ r) innerDigits dRows ×
        CarrierCom Φ dRows × (Fin (2 ^ r) → ShortChallenge Φ ω))
      (quadEvalSpec Φ dRows ω r)
      (QuadEvalWitness Φ innerRows (2 ^ m) messageDigits (2 ^ r) innerDigits)
      (QuadEvalResponse Φ innerRows (2 ^ m) messageDigits (2 ^ r) innerDigits zDigits) :=
  protocol
    input X, witness w
    prover sends v : CarrierCom Φ dRows := honestComputeV Φ pp ddCarrier X w
    verifier sends challenge c : Fin (2 ^ r) → ShortChallenge Φ ω
    output (X, v, c), witness honestComputeResp Φ ddCarrier ddZ X w c

omit [NeZero q] in
/-- **Perfect completeness of `QuadEval`, ball-relaxed reading.** Every
honest run accepts, and its output lies in `relOut`. The error is `0`: the honest response
satisfies the rows of `relOut` at every challenge vector (`mem_relOut_of_relIn`), and the honest
masked opening is short at every challenge vector (`vecLInftyNorm_honestZ_le`). -/
theorem quadEval_perfectlyComplete
    (pp : Hachi.PublicParamsD Φ innerRows (2 ^ m) messageDigits outerRows (2 ^ r) innerDigits
      dRows)
    {base : ZMod q} (ddCarrier : DigitDecomposition base messageDigits)
    (ddZ : BoundedDigitDecomposition base zDigits zBound)
    (hmul : Rq.HasMulLInftyBound Φ)
    {βSq γ κ msgBound : ℕ} (hzb : 2 ^ r * ω * msgBound ≤ zBound)
    (hddCarrier : ∀ (x : ZMod q) (e : Fin messageDigits),
      (ddCarrier.digit x e).valMinAbs.natAbs ≤ γ)
    (hddZ : ∀ (x : ZMod q) (e : Fin zDigits), (ddZ.digit x e).valMinAbs.natAbs ≤ γ) :
    Choreo.PerfectlyComplete (quadEval (ω := ω) Φ pp ddCarrier ddZ)
      (plainRel (relInMsgShort Φ pp base βSq γ κ msgBound))
      (plainRel (relOut (zDigits := zDigits) Φ pp base ω γ)) := by
  rintro ⟨X, u⟩ w hIn obs hobs
  simp only [Choreo.jointRun, quadEval, Choreo.jointRunAux, Choreo.liftUnif_pure, pure_bind,
    simulateQ_pure, mem_support_bind_iff, Choreo.support_simulateQ_liftChalMessage,
    Choreo.support_drawRootChal, Set.mem_univ, true_and, mem_support_pure_iff] at hobs
  obtain ⟨res, ⟨c, rfl⟩, rfl⟩ := hobs
  exact ⟨rfl, mem_relOut_of_relIn Φ pp ddCarrier ddZ hddCarrier hddZ X w hIn.1 c
    (le_trans (vecLInftyNorm_honestZ_le Φ hmul w c hIn.2) hzb)⟩

/-- **Perfect completeness of `QuadEval` at balanced message digits and bounded balanced `z`
digits.** The message digits are full width (`q ≤ b ^ messageDigits`), and the `z` digits need
only the capacity bound `zBound ≤ balancedDigitCapacity b zDigits` and the honest-`z` bound
`2ʳ · ω · ⌊b/2⌋ ≤ zBound`. No bound `q ≤ b ^ zDigits` appears. -/
theorem quadEval_perfectlyComplete_boundedBalancedDigits
    (pp : Hachi.PublicParamsD Φ innerRows (2 ^ m) messageDigits outerRows (2 ^ r) innerDigits
      dRows)
    (hmul : Rq.HasMulLInftyBound Φ)
    {b : ℕ} (hb : 1 < b) (hqm : q ≤ b ^ messageDigits)
    (hcap : zBound ≤ balancedDigitCapacity b zDigits)
    (hbq : b ≤ q / 2) (hzb : 2 ^ r * ω * (b / 2) ≤ zBound)
    {βSq κ : ℕ} :
    Choreo.PerfectlyComplete
      (quadEval (ω := ω) Φ pp (balancedZmodDigitDecomposition b messageDigits hb hqm)
        (boundedBalancedZmodDigitDecomposition b zDigits zBound hcap))
      (plainRel (relInMsgShort Φ pp (b : ZMod q) βSq b κ (b / 2)))
      (plainRel (relOut (zDigits := zDigits) Φ pp (b : ZMod q) ω b)) :=
  quadEval_perfectlyComplete Φ pp _ _ hmul hzb
    (fun x e => le_trans (balancedZmodDigit_natAbs_le hb hqm x e) (Nat.div_le_self b 2))
    (fun x e => le_trans (boundedBalancedZmodDigit_natAbs_le hb hbq x e) (Nat.div_le_self b 2))

omit [NeZero q] in
/-- **Perfect completeness of `QuadEval`, paper-exact reading.** Every honest run accepts, and its
output lies in `paperRelOut`, the output relation with the balanced-digit box `S_b` in its range
checks. The digit hypotheses are the two-sided box bounds, and the input relation
`relInBoxMsgShort` adds the box shortness of the input opening's inner decomposition (see
`relInBox`). The error is `0` for the same reason as in the ball-relaxed reading:
`mem_paperRelOut_of_relIn` holds at every challenge vector. -/
theorem quadEval_perfectlyComplete_paperRelOut
    (pp : Hachi.PublicParamsD Φ innerRows (2 ^ m) messageDigits outerRows (2 ^ r) innerDigits
      dRows)
    {base : ZMod q} (ddCarrier : DigitDecomposition base messageDigits)
    (ddZ : BoundedDigitDecomposition base zDigits zBound)
    (hmul : Rq.HasMulLInftyBound Φ)
    {βSq γ κ b msgBound : ℕ} (hzb : 2 ^ r * ω * msgBound ≤ zBound)
    (hddCarrier : ∀ (x : ZMod q) (e : Fin messageDigits),
      -((b / 2 : ℕ) : ℤ) ≤ (ddCarrier.digit x e).valMinAbs ∧
        (ddCarrier.digit x e).valMinAbs ≤ (((b + 1) / 2 : ℕ) : ℤ) - 1)
    (hddZ : ∀ (x : ZMod q) (e : Fin zDigits),
      -((b / 2 : ℕ) : ℤ) ≤ (ddZ.digit x e).valMinAbs ∧
        (ddZ.digit x e).valMinAbs ≤ (((b + 1) / 2 : ℕ) : ℤ) - 1) :
    Choreo.PerfectlyComplete (quadEval (ω := ω) Φ pp ddCarrier ddZ)
      (plainRel (relInBoxMsgShort Φ pp base βSq γ κ b msgBound))
      (plainRel (paperRelOut (zDigits := zDigits) Φ pp base ω b)) := by
  rintro ⟨X, u⟩ w hIn obs hobs
  simp only [Choreo.jointRun, quadEval, Choreo.jointRunAux, Choreo.liftUnif_pure, pure_bind,
    simulateQ_pure, mem_support_bind_iff, Choreo.support_simulateQ_liftChalMessage,
    Choreo.support_drawRootChal, Set.mem_univ, true_and, mem_support_pure_iff] at hobs
  obtain ⟨res, ⟨c, rfl⟩, rfl⟩ := hobs
  exact ⟨rfl, mem_paperRelOut_of_relIn Φ pp ddCarrier ddZ hddCarrier hddZ X w hIn.1 c
    (le_trans (vecLInftyNorm_honestZ_le Φ hmul w c hIn.2) hzb)⟩

/-- **Paper-exact perfect completeness of `QuadEval` at balanced message digits and bounded
balanced `z` digits.** The bounded balanced digits lie in the box `S_b` unconditionally
(`boundedBalancedZmodDigit_valMinAbs_mem`), so the box checks need no hypothesis beyond the
anti-wraparound bound `b ≤ q / 2`. As in the ball-relaxed reading, no bound `q ≤ b ^ zDigits`
appears. -/
theorem quadEval_perfectlyComplete_boundedBalancedDigits_paperRelOut
    (pp : Hachi.PublicParamsD Φ innerRows (2 ^ m) messageDigits outerRows (2 ^ r) innerDigits
      dRows)
    (hmul : Rq.HasMulLInftyBound Φ)
    {b : ℕ} (hb : 1 < b) (hqm : q ≤ b ^ messageDigits)
    (hcap : zBound ≤ balancedDigitCapacity b zDigits)
    (hbq : b ≤ q / 2) (hzb : 2 ^ r * ω * (b / 2) ≤ zBound)
    {βSq γ κ : ℕ} :
    Choreo.PerfectlyComplete
      (quadEval (ω := ω) Φ pp (balancedZmodDigitDecomposition b messageDigits hb hqm)
        (boundedBalancedZmodDigitDecomposition b zDigits zBound hcap))
      (plainRel (relInBoxMsgShort Φ pp (b : ZMod q) βSq γ κ b (b / 2)))
      (plainRel (paperRelOut (zDigits := zDigits) Φ pp (b : ZMod q) ω b)) :=
  quadEval_perfectlyComplete_paperRelOut Φ pp _ _ hmul hzb
    (fun x e => balancedZmodDigit_valMinAbs_mem hb hqm hbq x e)
    (fun x e => boundedBalancedZmodDigit_valMinAbs_mem hb hbq x e)

end ArkLib.Lattices.Ajtai.InnerOuter
