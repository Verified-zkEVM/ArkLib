/-
Copyright (c) 2024-2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pablo Martín Vinuelas, Quang Dao
-/
module

public import ArkLib.Commitments.Functional.Hachi.CommitInput
public import ArkLib.Commitments.Functional.Hachi.RangeParams
public import ArkLib.Commitments.Functional.Hachi.QuadEval.Bridge
public import ArkLib.Commitments.Functional.Hachi.QuadEval.Reduction
public import ArkLib.Commitments.Functional.Hachi.RingSwitch.Rlin
public import ArkLib.Commitments.Functional.Hachi.RingSwitch.Reduction
public import ArkLib.Commitments.Functional.Hachi.ZeroCheck.Reduction
public import ArkLib.Commitments.Functional.Hachi.Sumcheck.Rounds
public import ArkLib.Commitments.Functional.Hachi.EndPiece.Reduction

/-!
# The nonrecursive Hachi opening as one native script

This file composes the link scripts of Hachi's opening ([NOZ26], §4) into one plain script, from
the commitment API's claim to the terminal reveal-and-check:

```
commitInput → quadEvalBridge → quadEval → rlin → cyclotomicLift → batchingBridge
  → nestedZeroCheck → nestedSumcheck → endPieceReveal
```

The local sum-check `nestedSumcheck` ([NOZ26], §4.3) is itself composed: the bridge
`sumcheckBridge`, a loop of `M + 1` rounds `sumcheckRound`, and the final evaluation `finalEval`.
The chain is closed by
revealing the lifted witness, so the verifier decides the whole evaluation claim `relWEvalClaim`
on it and can reject.

## Main definitions

* `nestedSumcheckProtocolSpec`, `nestedSumcheck`: the local sum-check from the nested zero-check
  statement to the evaluation claim on the committed table.
* `hachiOpeningProtocolSpec`, `hachiOpening`: the whole nonrecursive opening.

## Main statements

* `nestedSumcheck_perfectlyComplete`: the local sum-check is perfectly complete from
  `relNestedZeroCheck` to `relWEvalClaim`.
* `hachiOpening_perfectlyComplete`: the nonrecursive opening is perfectly complete from the
  honest commitment-input relation `relCommitInput`.

## Implementation notes

Both completeness theorems compose the per-link theorems with `Choreo.PerfectlyComplete.bind` and,
for the sum-check rounds, `Choreo.PerfectlyComplete.repeatUp`. The parameters and hypotheses are
those of the legacy `hachiNonrecursiveOpening_perfectCompleteness` (`Legacy/Correctness.lean`).
`nestedSumcheck` replaces the legacy `sumcheckReduction`, and `hachiOpening` replaces
`hachiNonrecursiveOpening`. Their completeness theorems replace
`sumcheckReduction_perfectCompleteness` and `hachiNonrecursiveOpening_perfectCompleteness`. The
legacy layer also states the completeness of two reusable partial chains,
`completePrefixReduction_perfectCompleteness` (through the nested zero-check) and
`completeThroughSumcheckReduction_perfectCompleteness` (through the sum-check). This file has no
counterpart theorems for those partial chains: `hachiOpening_perfectlyComplete` composes the
per-link theorems directly.

**Row coverage.** The batching bridge's relation `relBatched` reads the linear constraints of all
`n₀` rows of `R^lin` only when `n₀ ≤ 2 ^ m₁` (`hAlpha_eq_zero_iff_alphaDefect`). For larger `n₀`
the nested zero-check ignores the rows `i ≥ 2 ^ m₁`, so a false claim that only breaks such a row
can be accepted. The completeness theorem holds for every `m₁` and does not assume row coverage;
a parameter choice that wants the verifier to check every row must satisfy `n₀ ≤ 2 ^ m₁`. The
legacy soundness composition assumes it (`hn` in `Legacy/Composition.lean`).

The message and inner digit counts are `δ = ⌈log_b q⌉` (`Nat.clog`), and the folded-witness digit
count `τ` is a separate parameter, sized by the honest bound `zBound` (`hcap`, `hzb`).

## References

* [Nguyen, N. K., O'Rourke, G., and Zhang, J., *Hachi: Efficient Lattice-Based Multilinear
  Polynomial Commitments over Extension Fields*][NOZ26]
-/

@[expose] public section

open CompPoly ArkLib.Lattices ArkLib.Lattices.CyclotomicModulus
open RingSwitching RingSwitching.Lift
open OracleComp Interactive

namespace ArkLib.Lattices.Ajtai.InnerOuter

/-! ## The local sum-check -/

section Sumcheck

variable {q : ℕ} [NeZero q] [Fact (Nat.Prime q)] [BEq (ZMod q)] [LawfulBEq (ZMod q)]
  (Φ : CyclotomicModulus (ZMod q)) [IsCyclotomic Φ]
variable {n μ M : ℕ} {F : Type} [Field F] [BEq F] [LawfulBEq F]
variable (m₁ : ℕ) (bound bDig : ℕ) (b : ℕ)

variable (F) in
/-- **The protocol spec of the local sum-check**: `M + 1` rounds of `sumcheckRoundProtocolSpec`,
then the final evaluation's one message. The bridge before the rounds has no moves. -/
abbrev nestedSumcheckProtocolSpec (b M : ℕ) : ProtocolSpec :=
  Choreo.repeatProtocolSpec (fun _ => sumcheckRoundProtocolSpec F b) (M + 1)
    (finalEvalProtocolSpec F)

open scoped Interactive.Choreo.ProtocolNotation in
/-- **The local sum-check**: the bridge `sumcheckBridge` to the round
statement, `M + 1` rounds `sumcheckRound`, and the final evaluation `finalEval`. It reduces the
nested zero-check statement to an evaluation claim on the committed table. -/
def nestedSumcheck {TCom : Type} (hb : 0 < b) (φF : ZMod q →+* F) :
    Choreo.PlainScript (NestedZeroCheckStatement Φ TCom F n μ (M + 1) m₁)
      (WEvalStatement TCom F (M + 1)) (nestedSumcheckProtocolSpec F b M)
      (LiftedWitness Φ μ n) (LiftedWitness Φ μ n) :=
  protocol
    input s
    run y ← sumcheckBridge Φ (M + 1) m₁ φF
    repeat i < M + 1 from y, statement (NestedRoundStatement Φ TCom F n μ (M + 1) m₁ i)
      run sumcheckRound Φ m₁ b hb φF i i.isLt
    run finalEval Φ (M + 1) m₁ bound b φF

omit [NeZero q] in
/-- **Perfect completeness of the local sum-check**, from `relNestedZeroCheck` to
`relWEvalClaim`. The bridge, each round and the final evaluation are perfectly complete
(`sumcheckBridge_perfectlyComplete`, `sumcheckRound_perfectlyComplete`,
`finalEval_perfectlyComplete`), so the composition is. -/
theorem nestedSumcheck_perfectlyComplete
    (K : LiftCom (LiftedWitness Φ μ n) (liftShort Φ bound bDig))
    (hb : 1 < b) (hd : 0 < Φ.φ.natDegree)
    (hμn : (μ + n * rhoDigitCount q b) * Φ.φ.natDegree ≤ 2 ^ (M + 1)) (φF : ZMod q →+* F) :
    Choreo.PerfectlyComplete
      (nestedSumcheck (TCom := K.TCom) Φ m₁ bound b (Nat.zero_lt_of_lt hb) φF)
      (plainRel (relNestedZeroCheck Φ (M + 1) m₁ bound bDig K φF b))
      (plainRel (relWEvalClaim Φ (M + 1) bound bDig b K φF)) :=
  Choreo.PerfectlyComplete.bind
    (sumcheckBridge_perfectlyComplete Φ (M + 1) m₁ bound bDig K φF b hb hd hμn)
    (Choreo.PerfectlyComplete.repeatUp (m := .plain)
      (T := fun i => NestedRoundStatement Φ K.TCom F n μ (M + 1) m₁ i)
      (B := Function.const ℕ _) (W := Function.const ℕ _) (p := Function.const ℕ _) (M + 1)
      (body := fun i => sumcheckRound (TCom := K.TCom) Φ m₁ b (Nat.zero_lt_of_lt hb) φF i i.isLt)
      (tail := finalEval (TCom := K.TCom) Φ (M + 1) m₁ bound b φF)
      (fun i => plainRel (nestedRoundRel Φ (M + 1) m₁ bound bDig K φF b i))
      (fun i => sumcheckRound_perfectlyComplete Φ m₁ bound bDig b K (Nat.zero_lt_of_lt hb) φF
        i i.isLt)
      (finalEval_perfectlyComplete Φ (M + 1) m₁ bound bDig b K φF))

end Sumcheck

/-! ## The whole opening -/

section Opening

variable {q : ℕ} [NeZero q] [Fact (Nat.Prime q)] [BEq (ZMod q)] [LawfulBEq (ZMod q)] {α : ℕ}
variable {innerRows outerRows dRows m r M m₁ : ℕ} {ω τ zBound : ℕ}
variable {F : Type} [Field F] [BEq F] [LawfulBEq F]

local notation "δ" P => Nat.clog (HonestRangeParams.b P) q
local notation "μ₀" P =>
  rlinCols innerRows (Nat.clog (HonestRangeParams.b P) q) (Nat.clog (HonestRangeParams.b P) q)
    τ m r
local notation "n₀" => rlinRows innerRows outerRows dRows

variable (F) in
/-- **The protocol spec of the nonrecursive opening**: `QuadEval`'s two moves, the lift's two
moves, the nested zero-check's challenges, the local sum-check, and the reveal of the lifted
witness. The links without moves (`commitInput`, the bridges and `rlin`) contribute a
`ProtocolSpec.done` node each. The nodes are kept, in the bracketing of `Choreo.bind`, so that
the spec is syntactically the spec of `hachiOpening`'s sequential composition. -/
abbrev hachiOpeningProtocolSpec (Φ : CyclotomicModulus (ZMod q)) [IsCyclotomic Φ]
    (dRows ω r : ℕ) (TCom : Type) (M m₁ bZero μ n : ℕ) : ProtocolSpec :=
  PFunctor.FreeM.append ProtocolSpec.done fun _ =>
  PFunctor.FreeM.append ProtocolSpec.done fun _ =>
  PFunctor.FreeM.append (quadEvalSpec Φ dRows ω r) fun _ =>
  PFunctor.FreeM.append ProtocolSpec.done fun _ =>
  PFunctor.FreeM.append (liftSpec TCom F) fun _ =>
  PFunctor.FreeM.append ProtocolSpec.done fun _ =>
  PFunctor.FreeM.append (nestedZeroCheckProtocolSpec F (M + 1) m₁) fun _ =>
  PFunctor.FreeM.append (nestedSumcheckProtocolSpec F bZero M) fun _ =>
  endPieceProtocolSpec (LiftedWitness Φ μ n)

open scoped Interactive.Choreo.ProtocolNotation in
/-- **The nonrecursive Hachi opening**: the commitment-input adapter, the polynomial bridge,
`QuadEval`, the `R^lin` adapter, the ring-switching lift, the batching bridge, the nested
zero-check, the local sum-check, and the reveal of the lifted witness. It opens the commitment in
the statement `(cm, x, y)` to the claim `f(x) = y`, for the honest prover that holds the data `f`
and its decommitment.

The nested zero-check checks the `R^lin` rows `i < 2 ^ m₁` only. The verifier therefore checks all
`n₀` rows only under the row coverage `n₀ ≤ 2 ^ m₁`; see the module docstring. -/
def hachiOpening (P : HonestRangeParams q)
    (pp : Hachi.PublicParamsD 𝓜(q, α) innerRows (2 ^ m) (δ P) outerRows (2 ^ r) (δ P) dRows)
    (hcap : zBound ≤ balancedDigitCapacity P.b τ)
    (K : LiftCom (LiftedWitness 𝓜(q, α) (μ₀ P) n₀) (liftShort 𝓜(q, α) P.γ P.bZero))
    [BEq K.TCom] (hd : 0 < 𝓜(q, α).φ.natDegree) (φF : ZMod q →+* F) :
    Choreo.PlainScript (CommitInputStatement q α outerRows m r) Unit
      (hachiOpeningProtocolSpec F 𝓜(q, α) dRows ω r K.TCom M m₁ P.bZero (μ₀ P) n₀)
      (CommitInputWitness P.b q α innerRows m r) Unit :=
  protocol
    input s
    run commitInput (innerRows := innerRows) (dRows := dRows) P.b
    run quadEvalBridge 𝓜(q, α)
    run quadEval (zDigits := τ) (ω := ω) 𝓜(q, α) pp
      (balancedZmodDigitDecomposition P.b (δ P) P.hb (Nat.le_pow_clog P.hb q))
      (boundedBalancedZmodDigitDecomposition P.b τ zBound hcap)
    run rlin (zDigits := τ) 𝓜(q, α) pp (P.b : ZMod q) ω P.γ
    run cyclotomicLift (F := F) 𝓜(q, α) P.γ P.bZero K hd
    run batchingBridge (F := F) 𝓜(q, α) P.γ P.bZero K
    run nestedZeroCheck (TCom := K.TCom) (F := F) 𝓜(q, α) (M + 1) m₁
    run nestedSumcheck (TCom := K.TCom) 𝓜(q, α) m₁ P.γ P.bZero
      (Nat.zero_lt_of_lt P.one_lt_bZero) φF
    run endPieceReveal 𝓜(q, α) (M + 1) P.γ P.bZero P.bZero K φF

/-- **Perfect completeness of the nonrecursive Hachi opening.** On an honestly generated
commitment with a true evaluation claim (`relCommitInput`), every honest run of `hachiOpening`
passes every check. Each link is perfectly complete into the next link's input relation, at the
parameters `HonestRangeParams` bundles, so the composition is.

The hypotheses are those of the legacy `hachiNonrecursiveOpening_perfectCompleteness`: `hcap` and
`hzb` size the folded-witness digits, `hμn` makes the sum-check cube cover the committed table,
and `hZeroγ : bZero − 1 ≤ γ` is the reverse range orientation the nested zero-check needs (the
batching bridge alone needs only `γ ≤ bZero − 1`, which `HonestRangeParams` carries). The theorem
holds for every `m₁`: completeness does not need row coverage. -/
theorem hachiOpening_perfectlyComplete (P : HonestRangeParams q)
    (pp : Hachi.PublicParamsD 𝓜(q, α) innerRows (2 ^ m) (δ P) outerRows (2 ^ r) (δ P) dRows)
    (hcap : zBound ≤ balancedDigitCapacity P.b τ) (hzb : 2 ^ r * ω * (P.b / 2) ≤ zBound)
    (K : LiftCom (LiftedWitness 𝓜(q, α) (μ₀ P) n₀) (liftShort 𝓜(q, α) P.γ P.bZero))
    [BEq K.TCom] [LawfulBEq K.TCom] (hd : 0 < 𝓜(q, α).φ.natDegree) (φF : ZMod q →+* F)
    (hμn : ((μ₀ P) + n₀ * rhoDigitCount q P.bZero) * 𝓜(q, α).φ.natDegree ≤ 2 ^ (M + 1))
    (hZeroγ : P.bZero - 1 ≤ P.γ) :
    Choreo.PerfectlyComplete
      (hachiOpening (F := F) (ω := ω) (M := M) (m₁ := m₁) P pp hcap K hd φF)
      (plainRel (relCommitInput P.b P.hb pp)) Set.univ := by
  refine Choreo.PerfectlyComplete.bind
    (commitInput_perfectlyComplete (γ := P.γ) (κ := 1) P.b P.hb le_rfl le_rfl P.hbγ pp) ?_
  refine Choreo.PerfectlyComplete.bind
    (quadEvalBridge_perfectlyComplete_msgShort 𝓜(q, α) pp (P.b : ZMod q) _ P.γ 1 (P.b / 2)) ?_
  refine Choreo.PerfectlyComplete.bind
    (quadEval_perfectlyComplete (zDigits := τ) (ω := ω) 𝓜(q, α) pp _ _
      (powTwoCyclotomic_hasMulLInftyBound α) hzb
      (fun x e => le_trans (balancedZmodDigit_natAbs_le P.hb (Nat.le_pow_clog P.hb q) x e) P.hbγ)
      (fun x e => le_trans (boundedBalancedZmodDigit_natAbs_le P.hb P.hbq x e) P.hbγ)) ?_
  refine Choreo.PerfectlyComplete.bind
    (rlin_perfectlyComplete (zDigits := τ) 𝓜(q, α) pp (P.b : ZMod q) ω P.γ) ?_
  refine Choreo.PerfectlyComplete.bind
    (cyclotomicLift_perfectlyComplete 𝓜(q, α) P.hbZeroγ K φF hd pp (P.b : ZMod q) ω) ?_
  refine Choreo.PerfectlyComplete.bind
    (batchingBridge_perfectlyComplete 𝓜(q, α) (M + 1) m₁ P.γ P.bZero K φF P.bZero hd P.hγZero
      P.digitBaseOk_range) ?_
  refine Choreo.PerfectlyComplete.bind
    (nestedZeroCheck_perfectlyComplete 𝓜(q, α) (M + 1) m₁ P.γ P.bZero K φF P.bZero hμn hZeroγ
      P.digitBaseOk) ?_
  refine Choreo.PerfectlyComplete.bind
    (nestedSumcheck_perfectlyComplete 𝓜(q, α) m₁ P.γ P.bZero P.bZero K P.one_lt_bZero hd hμn
      φF) ?_
  exact endPieceReveal_perfectlyComplete 𝓜(q, α) (M + 1) P.γ P.bZero P.bZero K φF

end Opening

end ArkLib.Lattices.Ajtai.InnerOuter
