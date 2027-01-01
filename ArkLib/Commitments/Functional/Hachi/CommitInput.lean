/-
Copyright (c) 2024-2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pablo Martín Vinuelas, Quang Dao
-/
module

public import ArkLib.Commitments.Functional.Hachi.Commitment
public import ArkLib.Commitments.Functional.Hachi.QuadEval.PolyEval
public import ArkLib.Commitments.Functional.Hachi.Script

/-!
# The Hachi commitment-input relation

The commitment API opens on the statement `Commitment × (x : Query) × Response` with witness
`Data × Decommitment`. The Hachi opening chain starts at `PolyEvalStatement × QuadEvalWitness` and
`relPolyEvalMsgShort`. This file defines the two maps between these shapes and proves that the
honest committer's output lands in the chain's input relation. The evaluation query splits into
the low and high point halves, the claimed response becomes the claimed evaluation, the commitment
passes through, and the decommitment becomes the honest weak opening at the trivial challenge.

The native script `commitInput` applies these maps with no moves. The legacy zero-round reduction
`commitInputReduction` (`Legacy/Correctness.lean`) does the same in the oracle-reduction layer.
This file does not depend on that layer.

## Main definitions

* `CommitInputStatement`, `CommitInputWitness`: the commitment API's statement and witness.
* `commitInputStmtMap`, `commitInputWitMap`: the statement and witness maps into the chain.
* `relCommitInput`: the honest commitment-input relation.
* `commitInput`: the native script that applies the two maps.

## Main statements

* `mem_relPolyEvalMsgShort_of_relCommitInput`: the honest commitment input satisfies
  `relPolyEvalMsgShort`.
* `mem_relPolyEval_of_relCommitInput`: its corollary for `relPolyEval`.
* `commitInput_perfectlyComplete`: `commitInput` is perfectly complete from `relCommitInput` to
  `relPolyEvalMsgShort`.

## References

* [Nguyen, N. K., O'Rourke, G., and Zhang, J., *Hachi: Efficient Lattice-Based Multilinear
  Polynomial Commitments over Extension Fields*][NOZ26]
-/

@[expose] public section

namespace ArkLib.Lattices.Ajtai.InnerOuter

open CompPoly ArkLib.Lattices ArkLib.Lattices.CyclotomicModulus
open WeakBinding
open OracleComp Interactive

section InputAdapter


/-- Upstreamable `Vector` helper: `take`/`drop` at the split point recover the vector. -/
private theorem Vector.cast_take_append_cast_drop {γ : Type*} {r m : ℕ}
    (v : Vector γ (r + m)) :
    (v.take r).cast (by omega) ++ (v.drop r).cast (by omega) = v := by
  ext i hi
  simp only [Vector.getElem_append, Vector.getElem_cast, Vector.getElem_take,
    Vector.getElem_drop]
  split
  · rfl
  · congr 1; omega

variable {q : ℕ} [NeZero q] [Fact (Nat.Prime q)] [BEq (ZMod q)] [LawfulBEq (ZMod q)] {α : ℕ}
variable {innerRows outerRows dRows m r : Nat}
variable (b : ℕ)

/-- The commitment API's input statement: the commitment, the evaluation query, and the claimed
response — `Commitment × (q : O.Query) × O.Response q` at the multilinear evaluation oracle. -/
@[reducible] def CommitInputStatement (q : ℕ) [Fact (Nat.Prime q)] [BEq (ZMod q)]
    [LawfulBEq (ZMod q)] (α outerRows m r : ℕ) : Type :=
  Commitment 𝓜(q, α) outerRows ×
    (_x : Vector (Rq 𝓜(q, α)) (r + m)) × Rq 𝓜(q, α)

/-- The commitment API's input witness: the committed polynomial and the decommitment. -/
@[reducible] def CommitInputWitness (b q : ℕ) [Fact (Nat.Prime q)] [BEq (ZMod q)]
    [LawfulBEq (ZMod q)] (α innerRows m r : ℕ) : Type :=
  CMlPolynomial (Rq 𝓜(q, α)) (r + m) ×
    Decomp 𝓜(q, α) innerRows (2 ^ m) (Nat.clog b q) (2 ^ r) (Nat.clog b q)

/-- Statement map of the adapter: the query splits into the low (first `r`) and high (last `m`)
point halves, the claimed response is the claimed evaluation, the commitment passes through. -/
def commitInputStmtMap (s : CommitInputStatement q α outerRows m r) :
    PolyEvalStatement 𝓜(q, α) innerRows (Nat.clog b q) outerRows (Nat.clog b q) dRows m r where
  u := s.1
  xl := (s.2.1.take r).cast (by omega)
  xh := (s.2.1.drop r).cast (by omega)
  y := s.2.2

/-- Witness map of the adapter: the decommitment's decompositions with the trivial challenge
`cᵢ = 1` — the honest weak opening shape of `honestOpening`. -/
def commitInputWitMap (w : CommitInputWitness b q α innerRows m r) :
    QuadEvalWitness 𝓜(q, α) innerRows (2 ^ m) (Nat.clog b q) (2 ^ r) (Nat.clog b q) where
  toDecomp := w.2
  challenge := fun _ => 1

/-- **The honest commitment-input relation**: the commitment and decommitment are the honest
committer's output on the data, and the claimed response is the data's actual evaluation at the
query — the commitment API's opening relation, specialized to the deterministic `commit`. -/
def relCommitInput (hb : 1 < b)
    (pp : Hachi.PublicParamsD 𝓜(q, α) innerRows (2 ^ m) (Nat.clog b q) outerRows (2 ^ r)
      (Nat.clog b q) dRows) :
    Set (CommitInputStatement q α outerRows m r × CommitInputWitness b q α innerRows m r) :=
  {p | (p.1.1, p.2.2) = commit b hb pp p.2.1 ∧
    CMlPolynomial.eval p.2.1 p.1.2.1 = p.1.2.2}

/-- **The honest commitment input satisfies `relPolyEvalMsgShort`** — the forward relation lemma
of the input adapter, and the only direction correctness needs.

Three conjuncts. The `VerifiedOpening` one is `verifiedOpening_honestOpening` with the two norm
side conditions discharged for the balanced digits (short at radius `⌊b/2⌋`, relaxed into the
target parameters by `hβSq`/`hγ`). The **message
`ℓ∞` bound** `⌊b/2⌋` is the same balanced-digit fact read through
`gadgetDecompose_vecLInftyNorm_le_of_digit_le`; it is what the honest-`z` shortness bound
downstream consumes, and hence what lets the folded-witness digit count `τ` be sized from
`2ʳ·ω·⌊b/2⌋` rather than from `q`. The evaluation conjunct is the reconstruction chain: the
derived message matrix of the honest opening *is* the
committed coefficient matrix (`generateDecomps_derivedMessage`), whose polynomial is the data
(`toPolynomial_toMatrix`), evaluated at the recombined query point
(`Vector.cast_take_append_cast_drop`). -/
theorem mem_relPolyEvalMsgShort_of_relCommitInput {βSq γ κ : ℕ} (hb : 1 < b) (hκ : 1 ≤ κ)
    (hβSq : (2 ^ m) * Nat.clog b q * (𝓜(q, α).φ.natDegree * (b / 2) ^ 2) ≤ βSq)
    (hγ : b / 2 ≤ γ)
    (pp : Hachi.PublicParamsD 𝓜(q, α) innerRows (2 ^ m) (Nat.clog b q) outerRows (2 ^ r)
      (Nat.clog b q) dRows)
    (s : CommitInputStatement q α outerRows m r) (w : CommitInputWitness b q α innerRows m r)
    (h : (s, w) ∈ relCommitInput b hb pp) :
    (commitInputStmtMap (innerRows := innerRows) (dRows := dRows) b s,
      commitInputWitMap b w)
      ∈ relPolyEvalMsgShort 𝓜(q, α) pp (b : ZMod q) βSq γ κ (b / 2) := by
  obtain ⟨hcm, heval⟩ := h
  set dd := balancedZmodDigitDecomposition b (Nat.clog b q) hb (Nat.le_pow_clog hb q) with hdd
  -- The two components of the honest committer's output.
  have hu : s.1 = commitWithDecomps 𝓜(q, α) pp.toPublicParams
      (generateDecomps 𝓜(q, α) (Decomposition.ofDigits 𝓜(q, α) dd dd)
        pp.toPublicParams (Hachi.toMatrix w.1)) :=
    (congrArg Prod.fst hcm).trans (commit_fst b hb pp w.1)
  have hdc : w.2 = generateDecomps 𝓜(q, α) (Decomposition.ofDigits 𝓜(q, α) dd dd)
      pp.toPublicParams (Hachi.toMatrix w.1) :=
    (congrArg Prod.snd hcm).trans (commit_snd b hb pp w.1)
  -- The adapter's witness is the honest opening.
  have hwit : commitInputWitMap b w = honestOpening 𝓜(q, α)
      (Decomposition.ofDigits 𝓜(q, α) dd dd) pp.toPublicParams (Hachi.toMatrix w.1) := by
    unfold commitInputWitMap honestOpening
    rw [hdc]
  rw [hwit]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · -- `VerifiedOpening`, with the balanced-digit norm bounds relaxed into the parameters.
    have hβ : ∀ i, ‖(generateDecomps 𝓜(q, α) (Decomposition.ofDigits 𝓜(q, α) dd dd)
        pp.toPublicParams (Hachi.toMatrix w.1)).message i‖₂² ≤ βSq := by
      intro i
      refine le_trans ?_ hβSq
      change ‖gadgetDecompose 𝓜(q, α) dd _‖₂² ≤ _
      exact gadgetDecompose_vecL2NormSq_le_of_digit_le 𝓜(q, α) dd
        (fun c e => balancedZmodDigit_natAbs_le hb (Nat.le_pow_clog hb q) c e) _
    have hγ' : vecLInftyNorm 𝓜(q, α) (PolyVec.flattenBlocks (generateDecomps 𝓜(q, α)
        (Decomposition.ofDigits 𝓜(q, α) dd dd) pp.toPublicParams
        (Hachi.toMatrix w.1)).innerDecomp) ≤ γ := by
      refine le_trans (vecLInftyNorm_flattenBlocks_le 𝓜(q, α) _ fun i => ?_) hγ
      change vecLInftyNorm 𝓜(q, α) (gadgetDecompose 𝓜(q, α) dd _) ≤ b / 2
      exact gadgetDecompose_vecLInftyNorm_le_of_digit_le 𝓜(q, α) dd
        (fun c e => balancedZmodDigit_natAbs_le hb (Nat.le_pow_clog hb q) c e) _
    have hκle : ‖(1 : Rq 𝓜(q, α))‖₁ ≤ κ := by
      rw [Rq.l1Norm_one 𝓜(q, α) (by rw [hachiModulus_natDegree]; exact Nat.one_le_two_pow)]
      exact hκ
    change VerifiedOpening 𝓜(q, α) (b : ZMod q) βSq γ κ pp.toPublicParams
      (commitInputStmtMap (innerRows := innerRows) (dRows := dRows) b s).u _
    rw [show (commitInputStmtMap (innerRows := innerRows) (dRows := dRows) b s).u = s.1
      from rfl, hu]
    exact verifiedOpening_honestOpening 𝓜(q, α) (b : ZMod q) βSq γ κ
      (Decomposition.ofDigits 𝓜(q, α) dd dd)
      (gadgetDecompose_lawful 𝓜(q, α) dd) hκle pp.toPublicParams
      (Hachi.toMatrix w.1) hβ hγ'
  · -- Evaluation consistency: reconstruction, then the query split round-trip.
    change CMlPolynomial.eval (extractedPoly 𝓜(q, α) (b : ZMod q)
      (honestOpening 𝓜(q, α) (Decomposition.ofDigits 𝓜(q, α) dd dd)
        pp.toPublicParams (Hachi.toMatrix w.1))) _ = _
    rw [extractedPoly_honestOpening 𝓜(q, α) (b : ZMod q) _
      (gadgetDecompose_lawful 𝓜(q, α) dd)]
    change CMlPolynomial.eval w.1
      ((s.2.1.take r).cast (by omega) ++ (s.2.1.drop r).cast (by omega)) = s.2.2
    rw [Vector.cast_take_append_cast_drop]
    exact heval
  · -- The honest message decomposition is `ℓ∞`-short at the balanced radius `⌊b/2⌋`: the input
    -- to the honest-`z` bound (`vecLInftyNorm_honestZ_le`), and the reason `τ` may sit below `δ`.
    intro i
    change vecLInftyNorm 𝓜(q, α) (gadgetDecompose 𝓜(q, α) dd _) ≤ b / 2
    exact gadgetDecompose_vecLInftyNorm_le_of_digit_le 𝓜(q, α) dd
      (fun c e => balancedZmodDigit_natAbs_le hb (Nat.le_pow_clog hb q) c e) _

/-- **The honest commitment input satisfies `relPolyEval`** — the old, weaker form of
`mem_relPolyEvalMsgShort_of_relCommitInput`, through the forgetful inclusion
`relPolyEvalMsgShort ⊆ relPolyEval`. Kept because it is the statement any consumer of the
unstrengthened relation wants. -/
theorem mem_relPolyEval_of_relCommitInput {βSq γ κ : ℕ} (hb : 1 < b)
    (hκ : 1 ≤ κ)
    (hβSq : (2 ^ m) * Nat.clog b q * (𝓜(q, α).φ.natDegree * (b / 2) ^ 2) ≤ βSq)
    (hγ : b / 2 ≤ γ)
    (pp : Hachi.PublicParamsD 𝓜(q, α) innerRows (2 ^ m) (Nat.clog b q) outerRows (2 ^ r)
      (Nat.clog b q) dRows)
    (s : CommitInputStatement q α outerRows m r) (w : CommitInputWitness b q α innerRows m r)
    (h : (s, w) ∈ relCommitInput b hb pp) :
    (commitInputStmtMap (innerRows := innerRows) (dRows := dRows) b s,
      commitInputWitMap b w) ∈ relPolyEval 𝓜(q, α) pp (b : ZMod q) βSq γ κ :=
  relPolyEvalMsgShort_subset_relPolyEval 𝓜(q, α) pp (b : ZMod q) βSq γ κ (b / 2)
    (mem_relPolyEvalMsgShort_of_relCommitInput b hb hκ hβSq hγ pp s w h)

open scoped Interactive.Choreo.ProtocolNotation in
/-- **The commitment-input adapter as a native script.** It has no moves: the verifier outputs the
chain's statement `commitInputStmtMap b s`, and the prover turns the data and its decommitment
into the weak opening `commitInputWitMap b w`. It replaces the legacy `commitInputReduction`. -/
def commitInput :
    Choreo.PlainScript (CommitInputStatement q α outerRows m r)
      (PolyEvalStatement 𝓜(q, α) innerRows (Nat.clog b q) outerRows (Nat.clog b q) dRows m r)
      ProtocolSpec.done (CommitInputWitness b q α innerRows m r)
      (QuadEvalWitness 𝓜(q, α) innerRows (2 ^ m) (Nat.clog b q) (2 ^ r) (Nat.clog b q)) :=
  protocol
    input s, witness w
    output commitInputStmtMap (innerRows := innerRows) (dRows := dRows) b s,
      witness commitInputWitMap b w

/-- **Perfect completeness of the commitment-input adapter**, from `relCommitInput` to
`relPolyEvalMsgShort` (`mem_relPolyEvalMsgShort_of_relCommitInput`). It replaces the legacy
`commitInputReduction_perfectCompleteness`. -/
theorem commitInput_perfectlyComplete {βSq γ κ : ℕ} (hb : 1 < b) (hκ : 1 ≤ κ)
    (hβSq : (2 ^ m) * Nat.clog b q * (𝓜(q, α).φ.natDegree * (b / 2) ^ 2) ≤ βSq)
    (hγ : b / 2 ≤ γ)
    (pp : Hachi.PublicParamsD 𝓜(q, α) innerRows (2 ^ m) (Nat.clog b q) outerRows (2 ^ r)
      (Nat.clog b q) dRows) :
    Choreo.PerfectlyComplete (commitInput (innerRows := innerRows) (dRows := dRows) b)
      (plainRel (relCommitInput b hb pp))
      (plainRel (relPolyEvalMsgShort 𝓜(q, α) pp (b : ZMod q) βSq γ κ (b / 2))) := by
  rintro ⟨s, u⟩ w hIn obs hobs
  simp only [Choreo.jointRun, commitInput, Choreo.jointRunAux_proverUpdate, Choreo.liftUnif_pure,
    pure_bind, Choreo.jointRunAux_finish, mem_support_pure_iff] at hobs
  subst hobs
  exact ⟨rfl, mem_relPolyEvalMsgShort_of_relCommitInput b hb hκ hβSq hγ pp s w hIn⟩

end InputAdapter

end ArkLib.Lattices.Ajtai.InnerOuter
