/-
Copyright (c) 2024-2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pablo Martín Vinuelas, Quang Dao
-/
module

public import ArkLib.Commitments.Functional.Hachi.QuadEval.Relations
public import ArkLib.Commitments.Functional.Hachi.Gadget.Norms

/-!
  # Hachi polynomial-evaluation reduction (`QuadEval`): the honest response lands in `relOut`

  The protocol-free half of `QuadEval` completeness (Hachi §4.2, Figure 3): for every challenge
  vector, the honest output witness `honestComputeResp` satisfies the output relation. The
  execution half and the perfect-completeness theorems of the legacy protocol are in
  `QuadEval/Completeness.lean`.

  ## Main definitions

  * `relInBox`: `relIn` plus box shortness of the input opening's inner decomposition, the input
    relation of paper-exact completeness.
  * `relInBoxMsgShort`: `relInBox` plus the committer's message `ℓ∞` bound.

  ## Main statements

  * `vecLInftyNorm_honestZ_le`: the honest folded witness `z = Σᵢ cᵢ sᵢ` is `ℓ∞`-short at
    `2ʳ·ω·msgBound`, deterministically.
  * `honestRows_of_relIn`: the honest response satisfies Eq. (20) rows c1–c5 at every challenge.
  * `mem_relOut_of_relIn`: the honest response lies in the ball-relaxed `relOut`.
  * `mem_paperRelOut_of_relIn`: at balanced digits, it lies in the paper's `paperRelOut`.
  * `relInBoxMsgShort_subset_relInBox`: the forgetful inclusion.

  ## Implementation notes

  These declarations were split out of `QuadEval/Completeness.lean` with unchanged names and
  statements, so that they and the honest committer (`Commitment.lean`) do not depend on the legacy
  protocol layer.

  The deterministic bound `vecLInftyNorm_honestZ_le` is the naive bound `‖z‖∞ ≤ 2ʳ·ω·b` of
  [NOZ26] §4.4, at the tighter honest radius `⌊b/2⌋` of the balanced digits. Its hypothesis
  `Rq.HasMulLInftyBound` is the negacyclic product bound `‖d·w‖∞ ≤ ‖d‖₁·‖w‖∞` of [Mic07],
  inequality (2.7).

  ## References

  * [Nguyen, N. K., O'Rourke, G., and Zhang, J., *Hachi: Efficient Lattice-Based Multilinear
      Polynomial Commitments over Extension Fields*][NOZ26]
  * [Micciancio, D., *Generalized Compact Knapsacks, Cyclic Lattices, and Efficient One-Way
      Functions*][Mic07]
-/

@[expose] public section

namespace ArkLib.Lattices.Ajtai.InnerOuter

open CompPoly ArkLib.Lattices.CyclotomicModulus
open WeakBinding

variable {q : ℕ} [NeZero q] [Fact (Nat.Prime q)] [BEq (ZMod q)] [LawfulBEq (ZMod q)]
  (Φ : CyclotomicModulus (ZMod q)) [IsCyclotomic Φ]
variable {innerRows messageDigits outerRows innerDigits dRows zDigits zBound m r : Nat}
variable {ω : ℕ}

/-! ## The honest folded witness is deterministically short

Hachi's `ẑ = J⁻¹(z)` is decomposed with a `BoundedDigitDecomposition`, so its round-trip needs an
`ℓ∞` bound on `z = Σᵢ cᵢ sᵢ`. That bound is *deterministic*, not probabilistic: it comes from the
two shortness facts the honest side already has — `‖cᵢ‖₁ ≤ ω`, carried by the `ShortChallenge`
type, and `‖sᵢ‖∞ ≤ msgBound`, a property of the honest (balanced) committer's message
decomposition. The bound is `‖z‖∞ ≤ 2ʳ·ω·msgBound`; the balanced digits give the honest radius
`msgBound = ⌊b/2⌋`.

`msgBound` is *not* available from `relIn`, which bounds only `‖cᵢ •ᵥ sᵢ‖₂²` and the flattened
inner decomposition — a legal `relIn` member can have a long message block. So it is carried by the
strengthened correctness-side relation `relInMsgShort` (`QuadEval/Relations.lean`), exactly as
`relInBox` carries the input opening's box shortness; the soundness-side `relIn` is left untouched.
-/

omit [NeZero q] in
/-- **The honest folded witness `z = Σᵢ cᵢ sᵢ` is `ℓ∞`-short**, at `2ʳ·ω·msgBound`, for *every*
challenge vector in `ShortChallenge Φ ω` and every message decomposition within `msgBound`.
Deterministic — no probability, no concentration.

`hmul` is the negacyclic product bound `‖d·w‖∞ ≤ ‖d‖₁·‖w‖∞`, a property of
the modulus rather than a theorem at arbitrary `Φ`; `powTwoCyclotomic_hasMulLInftyBound` supplies it
at the Hachi ring `𝓜(q, α)`. -/
theorem vecLInftyNorm_honestZ_le (hmul : Rq.HasMulLInftyBound Φ) {msgBound : ℕ}
    (wit : QuadEvalWitness Φ innerRows (2 ^ m) messageDigits (2 ^ r) innerDigits)
    (c : Fin (2 ^ r) → ShortChallenge Φ ω)
    (hmsg : ∀ i, vecLInftyNorm Φ (wit.message i) ≤ msgBound) :
    vecLInftyNorm Φ (honestZ Φ wit c) ≤ 2 ^ r * ω * msgBound := by
  rw [honestZ]
  calc vecLInftyNorm Φ (∑ i : Fin (2 ^ r), (c i).val •ᵥ wit.message i)
      ≤ (Finset.univ : Finset (Fin (2 ^ r))).card * (ω * msgBound) :=
        vecLInftyNorm_sum_le_card_mul Φ Finset.univ _
          (fun i _ => vecLInftyNorm_scalarVecMul_le Φ hmul _ _
            (ShortChallenge.l1Norm_le (c i)) (hmsg i))
    _ = 2 ^ r * ω * msgBound := by
        rw [Finset.card_univ, Fintype.card_fin, Nat.mul_assoc]


-- `[IsCyclotomic Φ]` and the `BEq`/`LawfulBEq` instances are needed only to synthesize the `Rq`
-- structures inside the relations and the gadget decompositions, which the linter's usage
-- analysis misses.
omit [NeZero q] in
/-- **The five linear rows of Eq. (20) at the honest values** (c1–c5), shared by the two
range-check readings of the output relation.

`relOut` and `paperRelOut` differ *only* in c6 (symmetric `ℓ∞` ball versus the paper's
balanced-digit box `S_b`), so the linear content is proved once here and both memberships are
assembled from it — `mem_relOut_of_relIn` and `mem_paperRelOut_of_relIn`. No range hypothesis
appears; the rows do not need one.

Row by row, with `w` the carrier (`wᵢ = aᵀ G sᵢ`), `ŵ = G⁻¹(w)`, `z = Σᵢ cᵢ sᵢ`, `ẑ = J⁻¹(z)`:

* c1 `D ŵ = v` — true by construction: `v` *is* `honestComputeV`.
* c2 `B (flatten t̂) = u` — `VerifiedOpening.outer_eq` of the input witness.
* c3 `bᵀ (G ŵ) = y` — the carrier round-trip `w = G ŵ` (`Hachi.carrier_eq_gadget`) plus the fact
  that Eq. (15)'s matrix `M` applied to the inner basis *is* the carrier (`hMa`, one `dot_comm`);
  `evalConsistency` then closes it.
* c4 `(cᵀ ⊗ G₁) ŵ = aᵀ G z` — bilinearity: both sides are `Σᵢ cᵢ (aᵀ G sᵢ)`.
* c5 `(cᵀ ⊗ G_{n_A}) t̂ = A z` — the per-block inner gadget relation `G t̂ᵢ = A sᵢ` pushed through
  `matVecMul_sum` / `matVecMul_scalarVecMul`.

Stated at an arbitrary `c`, which is why the completeness error is `0`. -/
theorem honestRows_of_relIn
    (pp : Hachi.PublicParamsD Φ innerRows (2 ^ m) messageDigits outerRows (2 ^ r) innerDigits
      dRows)
    {base : ZMod q} (ddCarrier : DigitDecomposition base messageDigits)
    (ddZ : BoundedDigitDecomposition base zDigits zBound)
    {βSq γ κ : ℕ}
    (stmt : QuadEvalStatement Φ innerRows (2 ^ m) messageDigits outerRows (2 ^ r) innerDigits
      dRows)
    (wit : QuadEvalWitness Φ innerRows (2 ^ m) messageDigits (2 ^ r) innerDigits)
    (h : (stmt, wit) ∈ relIn Φ pp base βSq γ κ)
    (c : Fin (2 ^ r) → ShortChallenge Φ ω)
    (hzshort : vecLInftyNorm Φ (honestZ Φ wit c) ≤ zBound) :
    (let resp := honestComputeResp Φ ddCarrier ddZ (zDigits := zDigits) stmt wit c
     let cv : PolyVec (Rq Φ) (2 ^ r) := fun i => (c i).val
     let z : PolyVec (Rq Φ) ((2 ^ m) * messageDigits) :=
       Hachi.jMatrix Φ base ((2 ^ m) * messageDigits) zDigits *ᵥ resp.zDec
     Simple.commit Φ pp.dMatrix resp.carrierDec
         = honestComputeV Φ pp ddCarrier stmt wit ∧
       Simple.commit Φ pp.outerMatrix (PolyVec.flattenBlocks resp.innerDec) = stmt.u ∧
       dot stmt.bvec (gadgetMatrix Φ base (2 ^ r) messageDigits *ᵥ resp.carrierDec) = stmt.y ∧
       Hachi.tensorG1 Φ base messageDigits cv resp.carrierDec =
         dot stmt.avec (gadgetMatrix Φ base (2 ^ m) messageDigits *ᵥ z) ∧
       Hachi.tensorG Φ base innerRows innerDigits cv resp.innerDec = pp.innerMatrix *ᵥ z) := by
  obtain ⟨hopen, heval⟩ := h
  -- Figure 3's two gadget round-trips, `w = G ŵ` and `z = J ẑ`.
  have hcarrier : Hachi.carrier Φ base stmt.avec wit.message
      = gadgetMatrix Φ base (2 ^ r) messageDigits *ᵥ
        Hachi.carrierDecomp Φ ddCarrier stmt.avec wit.message :=
    Hachi.carrier_eq_gadget Φ ddCarrier stmt.avec wit.message
  have hz : Hachi.jMatrix Φ base ((2 ^ m) * messageDigits) zDigits *ᵥ
      Hachi.zDecompBounded Φ ddZ (honestZ Φ wit c) = honestZ Φ wit c :=
    (Hachi.z_eq_jMatrix_bounded Φ ddZ (honestZ Φ wit c) hzshort).symm
  -- Eq. (15)'s matrix `M` applied to the inner basis IS the carrier: row `i` of `M` is `G sᵢ`.
  have hMa : derivedMsgMatrix Φ base wit *ᵥ stmt.avec
      = Hachi.carrier Φ base stmt.avec wit.message := by
    funext i
    simp only [matVecMul_apply, Hachi.carrier, Hachi.carrierEntry, splitForm]
    exact dot_comm _ _
  simp only [honestComputeResp]
  refine ⟨rfl, hopen.outer_eq, ?_, ?_, ?_⟩
  · -- c3: `bᵀ (G ŵ) = y` — the carrier round-trip turns Eq. (15) into the row-3 check.
    rw [← hcarrier, ← hMa]
    exact heval
  · -- c4: `(cᵀ ⊗ G₁) ŵ = aᵀ G z`, i.e. bilinearity of `splitForm` in the folded blocks.
    have hsplit : dot stmt.avec (gadgetMatrix Φ base (2 ^ m) messageDigits *ᵥ honestZ Φ wit c)
        = splitForm (gadgetMatrix Φ base (2 ^ m) messageDigits) stmt.avec (honestZ Φ wit c) := rfl
    rw [hz, Hachi.tensorG1, ← hcarrier, hsplit, honestZ, splitForm_sum_right, dot_eq_sum]
    exact Finset.sum_congr rfl fun i _ =>
      (splitForm_smul_right (gadgetMatrix Φ base (2 ^ m) messageDigits) stmt.avec _ _).symm
  · -- c5: `(cᵀ ⊗ G_{n_A}) t̂ = A z`, from the per-block inner gadget relation `G t̂ᵢ = A sᵢ`.
    rw [hz, Hachi.tensorG, honestZ, matVecMul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [matVecMul_scalarVecMul]
    exact congrArg (fun v => (c i).val •ᵥ v) (hopen.block i).inner_eq

omit [NeZero q] in
/-- **The relation-preservation step of `QuadEval`, at ArkLib's ball-relaxed `relOut`.** An honest
weak opening that is eval-consistent (Eq. (15)) makes the honest round-0 commitment and round-1
response satisfy `relOut` at *every* challenge vector, so no property of the challenges is used.

**Exact boundary.** The output relation is `relOut`, which models Eq. (20)'s balanced-digit box
`S_b` by the *larger* symmetric ball `‖·‖∞ ≤ γ` (see `relOut`'s docstring). Membership here is
therefore weaker than what the Figure 3 verifier checks; the paper-exact statement is
`mem_paperRelOut_of_relIn`, and the containment runs `paperRelOut ⊆ relOut`
(`paperRelOut_subset_relOut`) — the direction that helps *soundness*, not completeness.

The linear rows come from `honestRows_of_relIn`; the two decomposition range bounds come from the
digit bound hypotheses `hddCarrier` / `hddZ` via `gadgetDecompose_vecLInftyNorm_le_of_digit_le`, and
the middle one (`flatten t̂`) is the input opening's own `outer_short`. -/
theorem mem_relOut_of_relIn
    (pp : Hachi.PublicParamsD Φ innerRows (2 ^ m) messageDigits outerRows (2 ^ r) innerDigits
      dRows)
    {base : ZMod q} (ddCarrier : DigitDecomposition base messageDigits)
    (ddZ : BoundedDigitDecomposition base zDigits zBound)
    {βSq γ κ : ℕ}
    (hddCarrier : ∀ (x : ZMod q) (e : Fin messageDigits),
      (ddCarrier.digit x e).valMinAbs.natAbs ≤ γ)
    (hddZ : ∀ (x : ZMod q) (e : Fin zDigits), (ddZ.digit x e).valMinAbs.natAbs ≤ γ)
    (stmt : QuadEvalStatement Φ innerRows (2 ^ m) messageDigits outerRows (2 ^ r) innerDigits
      dRows)
    (wit : QuadEvalWitness Φ innerRows (2 ^ m) messageDigits (2 ^ r) innerDigits)
    (h : (stmt, wit) ∈ relIn Φ pp base βSq γ κ)
    (c : Fin (2 ^ r) → ShortChallenge Φ ω)
    (hzshort : vecLInftyNorm Φ (honestZ Φ wit c) ≤ zBound) :
    ((stmt, honestComputeV Φ pp ddCarrier stmt wit, c),
        honestComputeResp Φ ddCarrier ddZ stmt wit c)
      ∈ relOut (zDigits := zDigits) Φ pp base ω γ := by
  obtain ⟨h1, h2, h3, h4, h5⟩ :=
    honestRows_of_relIn Φ pp ddCarrier ddZ stmt wit h c hzshort
  refine ⟨h1, h2, h3, h4, h5, ?_, h.1.outer_short, ?_⟩
  · -- c6, `ŵ`: an honest digit decomposition is `ℓ∞`-bounded by its digit bound.
    exact gadgetDecompose_vecLInftyNorm_le_of_digit_le Φ ddCarrier hddCarrier _
  · -- c6, `ẑ`: likewise for the bounded `J`-decomposition of the masked opening.
    exact boundedGadgetDecompose_vecLInftyNorm_le_of_digit_le Φ ddZ hddZ _

/-! ## The paper-exact reading: Eq. (20)'s balanced-digit box `S_b`

`relOut` relaxes Eq. (20)'s box `S_b` to the enclosing symmetric `ℓ∞` ball, and the containment
`paperRelOut ⊆ relOut` is what makes the *soundness* theorem cover the paper's verifier. For
completeness the containment points the wrong way: landing in `relOut` says nothing about landing in
`paperRelOut`. The results below close that gap.
-/

/-- **`relIn` with the input opening's inner decomposition pinned to the box `S_b`** — the input
relation of the paper-exact honest direction.

The honest response passes the input witness's own `t̂` straight through
(`honestComputeResp.innerDec = wit.innerDecomp`), so Eq. (20)'s middle range check is a property of
the *input* opening, and `relIn` only bounds it by the ball `‖·‖∞ ≤ γ`. Demanding the box of every
`relIn` member is false (a ball-short opening with a coefficient above `⌈b/2⌉−1` is a legal member),
so — exactly as with the lift's image seam `relRlinImage` — the condition belongs in the
relation, where the
layer that *chose* the committer's decomposition establishes it: for an honest committer
instantiated with `balancedZmodDigitDecomposition` (`Decomposition.ofDigits`), box shortness of
`flatten t̂` is `gadgetDecompose_coeff_valMinAbs_mem_of_digit_mem` applied to
`balancedZmodDigit_valMinAbs_mem` — the same two lemmas that discharge the response-side box checks
here. Wiring that in belongs to the commitment layer (`Commitment.lean`), not to this link. -/
def relInBox
    (pp : Hachi.PublicParamsD Φ innerRows (2 ^ m) messageDigits outerRows (2 ^ r) innerDigits
      dRows) (base : ZMod q) (βSq γ κ b : ℕ) :
    Set (QuadEvalStatement Φ innerRows (2 ^ m) messageDigits outerRows (2 ^ r) innerDigits dRows ×
         QuadEvalWitness Φ innerRows (2 ^ m) messageDigits (2 ^ r) innerDigits) :=
  { p | p ∈ relIn Φ pp base βSq γ κ ∧
      vecInSb Φ b (PolyVec.flattenBlocks p.2.innerDecomp) }

/-- **`relInBox` with the message decomposition also pinned `ℓ∞`-short** — the correctness-side
input relation of the *paper-exact* bounded-`z` reading. `relInBox` supplies Eq. (20)'s middle box
check (a property of the input opening), `relInMsgShort`'s conjunct supplies the honest-`z` bound;
both are properties the honest balanced committer has and `relIn` alone cannot express.
`relInBoxMsgShort_subset_relInBox` is the forgetful inclusion. -/
def relInBoxMsgShort
    (pp : Hachi.PublicParamsD Φ innerRows (2 ^ m) messageDigits outerRows (2 ^ r) innerDigits
      dRows) (base : ZMod q) (βSq γ κ b msgBound : ℕ) :
    Set (QuadEvalStatement Φ innerRows (2 ^ m) messageDigits outerRows (2 ^ r) innerDigits dRows ×
         QuadEvalWitness Φ innerRows (2 ^ m) messageDigits (2 ^ r) innerDigits) :=
  { p | p ∈ relInBox Φ pp base βSq γ κ b ∧
      ∀ i, vecLInftyNorm Φ (p.2.message i) ≤ msgBound }

omit [NeZero q] in
/-- **The forgetful inclusion `relInBoxMsgShort ⊆ relInBox`.** -/
theorem relInBoxMsgShort_subset_relInBox
    (pp : Hachi.PublicParamsD Φ innerRows (2 ^ m) messageDigits outerRows (2 ^ r) innerDigits
      dRows) (base : ZMod q) (βSq γ κ b msgBound : ℕ) :
    relInBoxMsgShort Φ pp base βSq γ κ b msgBound ⊆ relInBox Φ pp base βSq γ κ b :=
  fun _ h => h.1

omit [NeZero q] in
/-- **The relation-preservation step at the paper's exact Eq. (20)** (`paperRelOut`): with
balanced digits, the honest response's three range checks are the paper's box `S_b`, not merely the
enclosing ball.

The linear rows are `honestRows_of_relIn`; each box check is `S_b`-membership of a gadget
decomposition's coefficients, which is one application of
`gadgetDecompose_coeff_valMinAbs_mem_of_digit_mem` per decomposition — and for the middle one the
input opening's own box shortness, carried by `relInBox`. The digit hypotheses are the two-sided box
bounds (`balancedZmodDigit_valMinAbs_mem` supplies them for the balanced decomposition), *not* the
one-sided `ℓ∞` bounds of `mem_relOut_of_relIn`. -/
theorem mem_paperRelOut_of_relIn
    (pp : Hachi.PublicParamsD Φ innerRows (2 ^ m) messageDigits outerRows (2 ^ r) innerDigits
      dRows)
    {base : ZMod q} (ddCarrier : DigitDecomposition base messageDigits)
    (ddZ : BoundedDigitDecomposition base zDigits zBound)
    {βSq γ κ b : ℕ}
    (hddCarrier : ∀ (x : ZMod q) (e : Fin messageDigits),
      -((b / 2 : ℕ) : ℤ) ≤ (ddCarrier.digit x e).valMinAbs ∧
        (ddCarrier.digit x e).valMinAbs ≤ (((b + 1) / 2 : ℕ) : ℤ) - 1)
    (hddZ : ∀ (x : ZMod q) (e : Fin zDigits),
      -((b / 2 : ℕ) : ℤ) ≤ (ddZ.digit x e).valMinAbs ∧
        (ddZ.digit x e).valMinAbs ≤ (((b + 1) / 2 : ℕ) : ℤ) - 1)
    (stmt : QuadEvalStatement Φ innerRows (2 ^ m) messageDigits outerRows (2 ^ r) innerDigits
      dRows)
    (wit : QuadEvalWitness Φ innerRows (2 ^ m) messageDigits (2 ^ r) innerDigits)
    (h : (stmt, wit) ∈ relInBox Φ pp base βSq γ κ b)
    (c : Fin (2 ^ r) → ShortChallenge Φ ω)
    (hzshort : vecLInftyNorm Φ (honestZ Φ wit c) ≤ zBound) :
    ((stmt, honestComputeV Φ pp ddCarrier stmt wit, c),
        honestComputeResp Φ ddCarrier ddZ stmt wit c)
      ∈ paperRelOut (zDigits := zDigits) Φ pp base ω b := by
  obtain ⟨h1, h2, h3, h4, h5⟩ :=
    honestRows_of_relIn Φ pp ddCarrier ddZ stmt wit h.1 c hzshort
  refine ⟨h1, h2, h3, h4, h5, ?_, h.2, ?_⟩
  · exact fun j k hk =>
      gadgetDecompose_coeff_valMinAbs_mem_of_digit_mem Φ ddCarrier hddCarrier _ j hk
  · exact fun j k hk =>
      boundedGadgetDecompose_coeff_valMinAbs_mem_of_digit_mem Φ ddZ hddZ _ j hk

end ArkLib.Lattices.Ajtai.InnerOuter
