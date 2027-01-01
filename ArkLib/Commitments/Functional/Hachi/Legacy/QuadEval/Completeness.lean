/-
Copyright (c) 2024-2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pablo Martín Vinuelas
-/
module

public import ArkLib.Commitments.Functional.Hachi.Legacy.QuadEval.Reduction
public import ArkLib.Commitments.Functional.Hachi.QuadEval.HonestResponse
public import VCVio.OracleComp.QueryTracking.ProgrammingOracle

/-!
  # Hachi polynomial-evaluation reduction (`QuadEval`) — completeness (Hachi §4.2, Figure 3)

  The honest side of the polynomial-evaluation link; `QuadEval/Soundness.lean` carries Lemma 8.
  Each theorem states its own boundary — in particular **which** output relation it reaches, since
  ArkLib's `relOut` deliberately relaxes Eq. (20)'s balanced-digit box `S_b` to the enclosing
  symmetric `ℓ∞` ball (see `relOut`), and for the honest direction that difference is not cosmetic.

  Two readings, both proved:

  * **Ball-relaxed** (`relInMsgShort → relOut`): `quadEvalReduction_perfectCompleteness`,
    concretely `…_boundedBalancedDigits`. Reaches `relOut`, not Eq. (20).
  * **Paper-exact** (`relInBoxMsgShort → paperRelOut`):
    `quadEvalReduction_perfectCompleteness_paperRelOut`, concretely
    `…_boundedBalancedDigits_paperRelOut` at the **balanced** base-`b` digits, whose range is
    exactly `S_b` (`boundedBalancedZmodDigit_valMinAbs_mem`). This is completeness for the Figure 3
    verifier as the paper writes it. Its input relation adds the box shortness of the input
    opening's own inner decomposition — a property of the committer, which the honest committer
    supplies and which `relIn` alone cannot (see `relInBox`). `paperRelOut ⊆ relOut`
    (`paperRelOut_subset_relOut`) transports completeness *out of* the paper relation, never into
    it.

  **The `z` digit count `τ` is not `δ = ⌈log_b q⌉`.** The `ẑ = J⁻¹(z)` step uses a
  `BoundedDigitDecomposition` (`Gadget/Core.lean`), whose reconstruction law holds on short inputs
  only. What makes that enough is `vecLInftyNorm_honestZ_le`: the honest folded witness satisfies
  `‖z‖∞ ≤ 2ʳ·ω·msgBound` *deterministically*, from the `ℓ₁` bound the `ShortChallenge` type carries
  and an `ℓ∞` bound on the committer's message decomposition. The latter is not a consequence of
  `relIn`, so it is carried by the correctness-only strengthenings `relInMsgShort` /
  `relInBoxMsgShort`, with forgetful inclusions back into `relIn` / `relInBox` — the soundness-side
  relations are untouched. No theorem here carries `q ≤ b ^ zDigits`.

  The protocol-free pieces (the honest-`z` bound, `honestRows_of_relIn`, `mem_relOut_of_relIn`,
  `relInBox` and `mem_paperRelOut_of_relIn`) are in `QuadEval/HonestResponse.lean`. Everything
  rests on four pieces: `honestRows_of_relIn` (Eq. (20) rows c1–c5, shared by both
  readings and valid at *every* challenge, which is why the error is `0`), the honest-`z` bound
  above, the range steps (`…_vecLInftyNorm_le_of_digit_le` for the ball,
  `…_coeff_valMinAbs_mem_of_digit_mem` for the box), and the execution half
  `quadEvalReduction_run_support`, joined by `Reduction.perfectCompleteness_of_run_support`.

  Hypotheses throughout are the digit range bounds and — on the `z` side —
  `hzb : 2ʳ·ω·msgBound ≤ zBound`
  together with the modulus' product bound `Rq.HasMulLInftyBound`
  (`powTwoCyclotomic_hasMulLInftyBound` at the Hachi ring). `relIn`'s `βSq` and `κ` play no part in
  the honest direction. `SampleableType` is needed only so that execution can draw the challenge.

  ## References

  * [Nguyen, N. K., O'Rourke, G., and Zhang, J., *Hachi: Efficient Lattice-Based Multilinear
      Polynomial Commitments over Extension Fields*][NOZ26]
-/

@[expose] public section

namespace ArkLib.Lattices.Ajtai.InnerOuter

open CompPoly ArkLib.Lattices.CyclotomicModulus
open WeakBinding
open OracleComp OracleSpec ProtocolSpec CoordinateWise CoordinateWise.SingleRound

variable {q : ℕ} [NeZero q] [Fact (Nat.Prime q)] [BEq (ZMod q)] [LawfulBEq (ZMod q)]
  (Φ : CyclotomicModulus (ZMod q)) [IsCyclotomic Φ]
variable {innerRows messageDigits outerRows innerDigits dRows zDigits zBound m r : Nat}
variable {ι : Type} {oSpec : OracleSpec ι} {ω : ℕ} {σ : Type}

/-- Abbreviation for this reduction's two-round `ProtocolSpec`, kept local so the round-unfolding
lemmas below stay readable. -/
abbrev qePSpec (Φ : CyclotomicModulus (ZMod q)) (dRows ω r : ℕ) : ProtocolSpec 2 :=
  pSpec (CarrierCom Φ dRows) (ShortChallenge Φ ω) r

-- v4.33 respects transparency when matching implicit arguments: `rw` no longer unifies
-- `Prover.processRound 0` against a target whose transcript is already reduced to `Fin 0`, and
-- the closing `rfl` no longer sees `Transcript.concat`/`Fin.snoc` and `FullTranscript.mk2`'s
-- match form as definitionally equal.
omit [NeZero q] [IsCyclotomic Φ] in
set_option backward.isDefEq.respectTransparency false in
/-- **Honest execution of both rounds.** Running the Figure-3 prover to the last round draws the
challenge vector `c` and ends with the transcript `⟨v, c⟩` (`FullTranscript.mk2`) and the state
`((X, w), c)`: round 0 appends the carrier commitment `v = computeV X w` and leaves the state
untouched, round 1 appends `c` and stores it.

Proved by the two framework round-unfoldings rather than by induction — the protocol has only two
rounds. The `hdir` hypothesis is `pSpec.dir 1 = .V_to_P`, passed as a named argument rather than
`rfl` so that the round-1 challenge index stays type-correct under the reduced transparency `rw`
uses. -/
lemma prover_runToRound_last {WitIn : Type}
    (computeV :
      QuadEvalStatement Φ innerRows (2 ^ m) messageDigits outerRows (2 ^ r) innerDigits dRows →
      WitIn → CarrierCom Φ dRows)
    (computeResp :
      QuadEvalStatement Φ innerRows (2 ^ m) messageDigits outerRows (2 ^ r) innerDigits dRows →
      WitIn → (Fin (2 ^ r) → ShortChallenge Φ ω) →
      QuadEvalResponse Φ innerRows (2 ^ m) messageDigits (2 ^ r) innerDigits zDigits)
    (stmt : QuadEvalStatement Φ innerRows (2 ^ m) messageDigits outerRows (2 ^ r) innerDigits dRows)
    (wit : WitIn) (hdir : (qePSpec Φ dRows ω r).dir 1 = .V_to_P) :
    (InnerOuter.prover (oSpec := oSpec) Φ WitIn computeV computeResp).runToRound
        (Fin.last 2) stmt wit
      = (do
          let ch ← (qePSpec Φ dRows ω r).getChallenge ⟨1, hdir⟩
          pure (FullTranscript.mk2 (computeV stmt wit) ch, ((stmt, wit), ch))) := by
  -- `Fin.last 2 = Fin.succ 1` and `Fin.succ 0 = Fin.castSucc 1` only after `Fin.val` arithmetic,
  -- so the two round unfoldings are ascribed at the indices that actually occur.
  have step2 : (InnerOuter.prover (oSpec := oSpec) Φ WitIn computeV computeResp).runToRound
        (Fin.last 2) stmt wit
      = (InnerOuter.prover (oSpec := oSpec) Φ WitIn computeV computeResp).processRound (1 : Fin 2)
          ((InnerOuter.prover (oSpec := oSpec) Φ WitIn computeV computeResp).runToRound
            ((1 : Fin 2).castSucc) stmt wit) :=
    Prover.runToRound_succ (1 : Fin 2) stmt wit _
  have step1 : (InnerOuter.prover (oSpec := oSpec) Φ WitIn computeV computeResp).runToRound
        ((1 : Fin 2).castSucc) stmt wit
      = (InnerOuter.prover (oSpec := oSpec) Φ WitIn computeV computeResp).processRound (0 : Fin 2)
          ((InnerOuter.prover (oSpec := oSpec) Φ WitIn computeV computeResp).runToRound
            ((0 : Fin 2).castSucc) stmt wit) :=
    Prover.runToRound_succ (0 : Fin 2) stmt wit _
  have step0 : (InnerOuter.prover (oSpec := oSpec) Φ WitIn computeV computeResp).runToRound
        ((0 : Fin 2).castSucc) stmt wit
      = pure ((fun i => Fin.elim0 i), (stmt, wit)) := rfl
  refine step2.trans ?_
  rw [step1, step0, Prover.processRound_of_dir_eq_P_to_V (0 : Fin 2) rfl,
    Prover.processRound_of_dir_eq_V_to_P (1 : Fin 2) hdir]
  simp only [InnerOuter.prover, liftM, monadLift, MonadLift.monadLift,
    OracleComp.liftComp_pure, monad_norm, FullTranscript.mk2_eq_snoc_snoc]
  rfl

omit [NeZero q] [IsCyclotomic Φ] in
/-- **The honest prover's run in closed form.** `prover_runToRound_last` followed by `output`: the
prover's whole execution is "draw `c`, then emit the transcript `⟨v, c⟩`, the output statement
`(X, v, c)`, and the response `computeResp X w c`". Everything about the run is a function of the
one challenge vector. -/
lemma prover_run_eq {WitIn : Type}
    (computeV :
      QuadEvalStatement Φ innerRows (2 ^ m) messageDigits outerRows (2 ^ r) innerDigits dRows →
      WitIn → CarrierCom Φ dRows)
    (computeResp :
      QuadEvalStatement Φ innerRows (2 ^ m) messageDigits outerRows (2 ^ r) innerDigits dRows →
      WitIn → (Fin (2 ^ r) → ShortChallenge Φ ω) →
      QuadEvalResponse Φ innerRows (2 ^ m) messageDigits (2 ^ r) innerDigits zDigits)
    (stmt : QuadEvalStatement Φ innerRows (2 ^ m) messageDigits outerRows (2 ^ r) innerDigits dRows)
    (wit : WitIn) (hdir : (qePSpec Φ dRows ω r).dir 1 = .V_to_P) :
    (InnerOuter.prover (oSpec := oSpec) Φ WitIn computeV computeResp).run stmt wit
      = (do
          let ch ← (qePSpec Φ dRows ω r).getChallenge ⟨1, hdir⟩
          pure (FullTranscript.mk2 (computeV stmt wit) ch,
            (stmt, computeV stmt wit, ch), computeResp stmt wit ch)) := by
  unfold Prover.run
  rw [prover_runToRound_last Φ computeV computeResp stmt wit hdir]
  simp only [InnerOuter.prover, liftM, monadLift, MonadLift.monadLift]
  rfl

omit [NeZero q] in
/-- **Honest-run characterization.** Every element of the support of an honest execution of
`quadEvalReduction` is a success, and it is determined by the drawn challenge vector alone: prover
and verifier both output `(X, v, c)` with `v` the honest carrier commitment, and the prover hands
on the honest response.

This is the whole execution content of completeness. Failure is impossible because the only
`OptionT` layer in `Reduction.run` comes from the verifier, and `verifier` is a `pure`
pass-through with no acceptance test to fail — the Eq.-(20) checks live in `relOut`, which
`mem_relOut_of_relIn` discharges. -/
lemma quadEvalReduction_run_support
    (pp : Hachi.PublicParamsD Φ innerRows (2 ^ m) messageDigits outerRows (2 ^ r) innerDigits
      dRows)
    {base : ZMod q} (ddCarrier : DigitDecomposition base messageDigits)
    (ddZ : BoundedDigitDecomposition base zDigits zBound)
    (X : QuadEvalStatement Φ innerRows (2 ^ m) messageDigits outerRows (2 ^ r) innerDigits dRows)
    (w : QuadEvalWitness Φ innerRows (2 ^ m) messageDigits (2 ^ r) innerDigits) :
    ∀ x ∈ support ((quadEvalReduction (oSpec := oSpec) (zDigits := zDigits) Φ pp
        ddCarrier ddZ).run X w).run,
      ∃ ch : Fin (2 ^ r) → ShortChallenge Φ ω,
        x = some ((FullTranscript.mk2 (honestComputeV Φ pp ddCarrier X w) ch,
              (X, honestComputeV Φ pp ddCarrier X w, ch),
              honestComputeResp Φ ddCarrier ddZ X w ch),
            (X, honestComputeV Φ pp ddCarrier X w, ch)) := by
  simp only [Reduction.run_run_eq_bind, quadEvalReduction, InnerOuter.verifier, Verifier.run,
    OptionT.run_pure]
  rw [prover_run_eq Φ _ _ X w rfl]
  simp [liftComp_eq_liftM]

omit [NeZero q] in
/-- **Perfect completeness of the polynomial-evaluation reduction (Hachi §4.2, Figure 3) at
ArkLib's ball-relaxed output relation.** An honest prover holding an eval-consistent weak opening of
`u` *whose message decomposition is `ℓ∞`-short* is accepted with probability one and the response it
hands on lies in `relOut`, with the prover's and the verifier's output statements equal.

**Exact boundary — the input relation.** The input relation is `relInMsgShort`, i.e. `relIn` plus
`‖sᵢ‖∞ ≤ msgBound`. That conjunct is what makes the honest `z = Σᵢ cᵢ sᵢ` short
(`vecLInftyNorm_honestZ_le`) and hence `J`-reconstructible from a `zDigits`-digit *bounded*
decomposition — the mechanism that decouples `τ = zDigits` from `δ = ⌈log_b q⌉`. It is a property
of the honest committer, not of `relIn` (see `relInMsgShort`), and `relInMsgShort_subset_relIn`
keeps the soundness-side relation untouched. `hzb : 2ʳ·ω·msgBound ≤ zBound` is where `τ` is sized:
the paper's naive bound must fit the bounded decomposition's capacity.

**Exact boundary — the output relation.** `relOut` is Eq. (20) rows c1–c5 verbatim, but with the
balanced-digit box `S_b` of the c6 range checks replaced by the enclosing symmetric ball
`‖·‖∞ ≤ γ` (see `relOut`). So this is *not* completeness for the Figure 3 verifier as the paper
writes it; that is `quadEvalReduction_perfectCompleteness_paperRelOut`, concretely
`…_boundedBalancedDigits`.

The completeness error is `0` rather than something in `1 / |C|`: the honest masked opening
`z = Σᵢ cᵢ sᵢ` satisfies Eq. (20)'s folded rows c4/c5 identically in the challenge vector *and* the
shortness bound holds at every challenge, so `mem_relOut_of_relIn` holds at every `c` and the proof
quantifies over the whole support of the run. The `SampleableType` instance is required only so
that execution can draw the challenge, not for any property of its distribution. -/
theorem quadEvalReduction_perfectCompleteness
    [∀ i, SampleableType ((qePSpec Φ dRows ω r).Challenge i)]
    (init : ProbComp σ) (impl : QueryImpl oSpec (StateT σ ProbComp))
    (pp : Hachi.PublicParamsD Φ innerRows (2 ^ m) messageDigits outerRows (2 ^ r) innerDigits
      dRows)
    {base : ZMod q} (ddCarrier : DigitDecomposition base messageDigits)
    (ddZ : BoundedDigitDecomposition base zDigits zBound)
    (hmul : Rq.HasMulLInftyBound Φ)
    {βSq γ κ msgBound : ℕ} (hzb : 2 ^ r * ω * msgBound ≤ zBound)
    (hddCarrier : ∀ (x : ZMod q) (e : Fin messageDigits),
      (ddCarrier.digit x e).valMinAbs.natAbs ≤ γ)
    (hddZ : ∀ (x : ZMod q) (e : Fin zDigits), (ddZ.digit x e).valMinAbs.natAbs ≤ γ) :
    (quadEvalReduction (oSpec := oSpec) (zDigits := zDigits) (ω := ω)
        Φ pp ddCarrier ddZ).perfectCompleteness init impl
      (relInMsgShort Φ pp base βSq γ κ msgBound) (relOut (zDigits := zDigits) Φ pp base ω γ) := by
  apply Reduction.perfectCompleteness_of_run_support
  intro X w hIn x hx
  obtain ⟨ch, rfl⟩ := quadEvalReduction_run_support Φ pp ddCarrier ddZ X w x hx
  exact ⟨_, rfl,
    mem_relOut_of_relIn Φ pp ddCarrier ddZ hddCarrier hddZ X w hIn.1 ch
      (le_trans (vecLInftyNorm_honestZ_le Φ hmul w ch hIn.2) hzb), rfl⟩

/-- **Ball-relaxed completeness at the τ = 5 parameterization**: balanced message digits (full
width `δ`, since message coefficients are arbitrary residues) together with the **bounded** balanced
`z` digits at an independent digit count `zDigits = τ`.

This is the statement the concrete Hachi profile uses, and the point of the whole separation: the
`z` side needs only `2ʳ·ω·⌊b/2⌋ ≤ balancedDigitCapacity b zDigits` (`hcap` inside `bddZ`, plus
`hzb`), **never** `q ≤ b ^ zDigits`. The message side keeps `q ≤ b ^ messageDigits`, which is
correct and necessary there. -/
theorem quadEvalReduction_perfectCompleteness_boundedBalancedDigits
    [∀ i, SampleableType ((qePSpec Φ dRows ω r).Challenge i)]
    (init : ProbComp σ) (impl : QueryImpl oSpec (StateT σ ProbComp))
    (pp : Hachi.PublicParamsD Φ innerRows (2 ^ m) messageDigits outerRows (2 ^ r) innerDigits
      dRows)
    (hmul : Rq.HasMulLInftyBound Φ)
    {b : ℕ} (hb : 1 < b) (hqm : q ≤ b ^ messageDigits)
    (hcap : zBound ≤ balancedDigitCapacity b zDigits)
    (hbq : b ≤ q / 2) (hzb : 2 ^ r * ω * (b / 2) ≤ zBound)
    {βSq κ : ℕ} :
    (quadEvalReduction (oSpec := oSpec) (zDigits := zDigits) (ω := ω) Φ pp
        (balancedZmodDigitDecomposition b messageDigits hb hqm)
        (boundedBalancedZmodDigitDecomposition b zDigits zBound
          hcap)).perfectCompleteness init impl
      (relInMsgShort Φ pp (b : ZMod q) βSq b κ (b / 2))
      (relOut (zDigits := zDigits) Φ pp (b : ZMod q) ω b) :=
  quadEvalReduction_perfectCompleteness Φ init impl pp _ _ hmul hzb
    (fun x e => le_trans (balancedZmodDigit_natAbs_le hb hqm x e) (Nat.div_le_self b 2))
    (fun x e => le_trans (boundedBalancedZmodDigit_natAbs_le hb hbq x e) (Nat.div_le_self b 2))

omit [NeZero q] in
/-- **Paper-exact perfect completeness of Figure 3** (Hachi Eq. (20) verbatim, box `S_b` and all):
the honest prover of Figure 3 is accepted with probability one and its response lies in
`paperRelOut`, the relation the paper's verifier actually checks.

Everything is as in the ball-relaxed theorem except the range readings: the digit hypotheses are
the two-sided box bounds and the input relation is `relInBoxMsgShort` (see `relInBox` for why the
input opening's box shortness has to be part of the relation, and `relInMsgShort` for why the
message bound does). For the concrete instance at the bounded balanced base-`b` digits — where the
hypotheses are discharged — see `…_boundedBalancedDigits_paperRelOut`. -/
theorem quadEvalReduction_perfectCompleteness_paperRelOut
    [∀ i, SampleableType ((qePSpec Φ dRows ω r).Challenge i)]
    (init : ProbComp σ) (impl : QueryImpl oSpec (StateT σ ProbComp))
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
    (quadEvalReduction (oSpec := oSpec) (zDigits := zDigits) (ω := ω)
        Φ pp ddCarrier ddZ).perfectCompleteness init impl
      (relInBoxMsgShort Φ pp base βSq γ κ b msgBound)
      (paperRelOut (zDigits := zDigits) Φ pp base ω b) := by
  apply Reduction.perfectCompleteness_of_run_support
  intro X w hIn x hx
  obtain ⟨ch, rfl⟩ := quadEvalReduction_run_support Φ pp ddCarrier ddZ X w x hx
  exact ⟨_, rfl,
    mem_paperRelOut_of_relIn Φ pp ddCarrier ddZ hddCarrier hddZ X w hIn.1 ch
      (le_trans (vecLInftyNorm_honestZ_le Φ hmul w ch hIn.2) hzb), rfl⟩

/-- **Paper-exact perfect completeness at the τ = 5 parameterization** — Figure 3's honest prover,
accepted by the paper's own Eq. (20) verifier, with the `z` digit count `τ = zDigits` chosen from
the honest shortness bound instead of from `q`.

`boundedBalancedZmodDigitDecomposition`'s digits lie in `[⌈−b/2⌉, ⌈b/2⌉−1]`, which *is* the box
`S_b` (`boundedBalancedZmodDigit_valMinAbs_mem`) — unconditionally, so the box checks cost nothing
extra — while its reconstruction law needs only `‖z‖∞ ≤ zBound`, supplied by
`vecLInftyNorm_honestZ_le` under `hzb`. The anti-wraparound condition is `b ≤ q/2`. **No
`q ≤ b ^ zDigits` hypothesis appears.** -/
theorem quadEvalReduction_perfectCompleteness_boundedBalancedDigits_paperRelOut
    [∀ i, SampleableType ((qePSpec Φ dRows ω r).Challenge i)]
    (init : ProbComp σ) (impl : QueryImpl oSpec (StateT σ ProbComp))
    (pp : Hachi.PublicParamsD Φ innerRows (2 ^ m) messageDigits outerRows (2 ^ r) innerDigits
      dRows)
    (hmul : Rq.HasMulLInftyBound Φ)
    {b : ℕ} (hb : 1 < b) (hqm : q ≤ b ^ messageDigits)
    (hcap : zBound ≤ balancedDigitCapacity b zDigits)
    (hbq : b ≤ q / 2) (hzb : 2 ^ r * ω * (b / 2) ≤ zBound)
    {βSq γ κ : ℕ} :
    (quadEvalReduction (oSpec := oSpec) (zDigits := zDigits) (ω := ω) Φ pp
        (balancedZmodDigitDecomposition b messageDigits hb hqm)
        (boundedBalancedZmodDigitDecomposition b zDigits zBound
          hcap)).perfectCompleteness init impl
      (relInBoxMsgShort Φ pp (b : ZMod q) βSq γ κ b (b / 2))
      (paperRelOut (zDigits := zDigits) Φ pp (b : ZMod q) ω b) :=
  quadEvalReduction_perfectCompleteness_paperRelOut Φ init impl pp _ _ hmul hzb
    (fun x e => balancedZmodDigit_valMinAbs_mem hb hqm hbq x e)
    (fun x e => boundedBalancedZmodDigit_valMinAbs_mem hb hbq x e)

end ArkLib.Lattices.Ajtai.InnerOuter
