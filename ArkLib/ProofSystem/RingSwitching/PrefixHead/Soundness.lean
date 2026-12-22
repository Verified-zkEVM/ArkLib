/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen
-/
module

public import ArkLib.Data.Probability.Instances
public import ArkLib.Interactive.Security.RoundByRound.KnowledgeSoundness
public import ArkLib.ProofSystem.RingSwitching.PrefixHead.Protocol
import ArkLib.Interactive.Security.RoundByRound.KnowledgeTree
import ArkLib.ProofSystem.RingSwitching.Packing.Batching

/-!
# Collision bound and round-by-round knowledge soundness for `RingSwitching.PrefixHead`

Distinct column vectors `Fin (2 ^ κ) → L` transpose to distinct row tables `Cube κ → L`
because `ComputableBasis` laws make the basis `K`-linearly independent and reconstructive. By
equality-fold Schwartz–Zippel separation (`RingSwitching.Packing.BatchingStrategy.eqFold`), row
batching of distinct column vectors collides with probability at most `κ / |L|` under a uniform row
challenge.

For any input oracle bundle `I` equipped with a unique witness-binding predicate `bind`, the head
verifier satisfies round-by-round knowledge soundness (`OracleVerifier.rbrKnowledgeSoundness`)
with error `κ / |L|` at its single row-challenge node.

## Main definitions

* `RingSwitching.PrefixHead.transposeColumns`: the row table obtained by transposing the
  `K`-coordinate matrix of the received columns.
* `RingSwitching.PrefixHead.headError`: error profile assigning `κ / |L|` to the row challenge.

## Main statements

* `RingSwitching.PrefixHead.batchColumns_eq_sum_transpose`: row batching equals the equality-kernel
  sum of the transposed row table.
* `RingSwitching.PrefixHead.transposeColumns_injective`: transposing columns is injective.
* `RingSwitching.PrefixHead.prob_batchColumns_eq_le`: distinct column vectors collide with
  probability at most `κ / |L|`.
* `RingSwitching.PrefixHead.prob_headVerify_target_collision_le`: for a false claim and fixed
  packed witness, acceptance with the honest product-sum target happens with probability at most
  `κ / |L|`.
* `RingSwitching.PrefixHead.head_rbrKnowledgeSoundness`: headline round-by-round knowledge
  soundness of `headVerifier` under uniform challenge sampling.

## References

* [Diamond, B. E., and Posen, J., *Polylogarithmic Proofs for Multilinears over Binary
  Towers*][DP24]

Parts of this file were produced with Codex, Antigravity, and Claude.
-/

@[expose] public section

namespace RingSwitching.PrefixHead

open Interactive Interaction OracleComp Probability
open RingSwitching.Packing.TensorPrefix.Computable (Cube eqWeight_eq)
open scoped BigOperators NNReal ENNReal

variable {K L : Type} [Field K] [Field L] [Algebra K L] {κ m s : ℕ}

/-! ### Transpose and collision bound -/

/-- Transpose the `K`-coordinate matrix of the received columns into a row table indexed by
`Cube κ`. -/
def transposeColumns (B : ComputableBasis K L κ) (columns : Fin (2 ^ κ) → L)
    (row : Cube κ) : L :=
  ∑ v : Fin (2 ^ κ), algebraMap K L (B.coord (columns v) (finFunctionFinEquiv row)) * B.basis v

/-- Row batching is the equality-kernel sum of the transposed row table. -/
theorem batchColumns_eq_sum_transpose (B : ComputableBasis K L κ) (columns : Fin (2 ^ κ) → L)
    (point : Fin κ → L) :
    batchColumns B columns point =
      ∑ row : Cube κ, MvPolynomial.eqTilde (row : Fin κ → L) point *
        transposeColumns B columns row := by
  unfold batchColumns foldVertical
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Fintype.sum_equiv (finFunctionFinEquiv (m := 2) (n := κ)).symm _ _ fun row => ?_
  rw [transposeColumns, Finset.mul_sum, ← eqWeight_eq, Equiv.apply_symm_apply]
  refine Finset.sum_congr rfl fun v _ => ?_
  ring

private theorem coord_transposeColumns (B : ComputableBasis K L κ) (columns : Fin (2 ^ κ) → L)
    (u v : Fin (2 ^ κ)) :
    B.coord (transposeColumns B columns (finFunctionFinEquiv.symm u)) v =
      B.coord (columns v) u := by
  simp only [transposeColumns, Equiv.apply_symm_apply, ComputableBasis.coord_sum,
    B.coord_smul, B.coord_basis]
  rw [Finset.sum_eq_single v]
  · simp
  · intro j _ hj
    simp [hj.symm]
  · simp

/-- The transposed row table determines all columns uniquely. -/
theorem transposeColumns_injective (B : ComputableBasis K L κ) :
    Function.Injective (transposeColumns B) := by
  intro lhs rhs h
  funext v
  rw [← B.reconstruct (lhs v), ← B.reconstruct (rhs v)]
  refine Finset.sum_congr rfl fun u _ => ?_
  have hc : B.coord (lhs v) u = B.coord (rhs v) u := by
    rw [← coord_transposeColumns B lhs u v, ← coord_transposeColumns B rhs u v]
    exact congrArg (fun t => B.coord (t (finFunctionFinEquiv.symm u)) v) h
  rw [hc]

/-- Distinct column vectors collide under a uniform row challenge with probability at most
`κ / |L|`. -/
theorem prob_batchColumns_eq_le [Fintype L] [SampleableType L] (B : ComputableBasis K L κ)
    {columns other : Fin (2 ^ κ) → L} (h : columns ≠ other) :
    Pr{let row ← $ᵗ (Fin κ → L)}[batchColumns B columns row = batchColumns B other row] ≤
      ((κ : ℝ≥0) / (Fintype.card L : ℝ≥0) : ℝ≥0) := by
  let bat := RingSwitching.Packing.BatchingStrategy.eqFold L κ
  have hSep := bat.separates (transposeColumns B columns) (transposeColumns B other)
    ((transposeColumns_injective B).ne h)
  change Pr{let row ← $ᵗ (Fin κ → L)}[
      (∑ i : Cube κ, MvPolynomial.eqTilde (i : Fin κ → L) row *
        transposeColumns B columns i) =
      (∑ i : Cube κ, MvPolynomial.eqTilde (i : Fin κ → L) row *
        transposeColumns B other i)] ≤
      (((κ : ℝ≥0) / (Fintype.card L : ℝ≥0) : ℝ≥0) : ℝ≥0∞) at hSep
  simp_rw [batchColumns_eq_sum_transpose]
  exact hSep

/-- For a false source claim and a fixed packed witness, the verifier accepts a fixed column
message with the honest product-sum target with probability at most `κ / |L|`. -/
theorem prob_headVerify_target_collision_le [DecidableEq L] [Fintype L] [SampleableType L]
    (B : ComputableBasis K L κ) (nPack : ℕ) (zLow : Fin κ → L) (z : Fin m → L)
    (surplus : Fin s → L) (claim : L) (packed : Cube m → L) (columns : Fin (2 ^ κ) → L)
    (hFalse : claim ≠ sourceEvaluation B nPack zLow z surplus packed) :
    Pr{let row ← $ᵗ (Fin κ → L)}[
      headVerify B zLow claim columns row =
        some (∑ y, packed y * multiplierTable B nPack z surplus row y)] ≤
      ((κ : ℝ≥0) / (Fintype.card L : ℝ≥0) : ℝ≥0) := by
  by_cases hReadback : claim = reconstruct B zLow columns
  · let honest := honestColumns B nPack z surplus packed
    have hNe : columns ≠ honest := by
      intro hEq
      apply hFalse
      rw [hEq, reconstruct_honestColumns] at hReadback
      exact hReadback
    refine (prEvent_mono _ _ _ fun row hEvent => ?_).trans (prob_batchColumns_eq_le B hNe)
    rw [batchColumns_honestColumns]
    simpa [headVerify, hReadback] using hEvent
  · apply le_of_eq_of_le _ bot_le
    apply prEvent_eq_zero_of_forall_not
    intro row
    simp [headVerify, hReadback]

/-! ### Round-by-round knowledge soundness -/

/-- Uniform challenge-node sampling instance for `headProtocolSpec`. -/
instance instSampleableChallengeNode [SampleableType L] :
    ∀ c, SampleableType (challengeSpec oracleRoles (headProtocolSpec κ L) c)
  | ⟨.inr ⟨_, .inl ⟨⟩⟩, _⟩ => (inferInstance : SampleableType (Fin κ → L))
  | ⟨.inr ⟨_, .inr ⟨_, impossible⟩⟩, _⟩ => impossible.elim

/-- Error profile assigning `κ / |L|` to the single row-challenge node and `0` elsewhere. -/
noncomputable def headError (κ : ℕ) (L : Type) [Fintype L] :
    ChallengeNode oracleRoles (headProtocolSpec κ L) → ℝ≥0∞
  | ⟨.inr ⟨_, .inl _⟩, _⟩ => ((κ : ℝ≥0) / (Fintype.card L : ℝ≥0) : ℝ≥0)
  | _ => 0

private def goodAfterRow (B : ComputableBasis K L κ) [DecidableEq L] {I : OracleBundle}
    (bind : I.Data → (Cube m → L) → Prop) (claim : Statement L κ m s × I.Data)
    (columns : Fin (2 ^ κ) → L) (row : Fin κ → L) (packed : Cube m → L) : Prop :=
  bind claim.2 packed ∧
    headVerify B claim.1.zLow claim.1.value columns row =
      some (∑ y, packed y * multiplierTable B claim.1.nPack claim.1.z claim.1.surplus row y)

private theorem badRows_bound (B : ComputableBasis K L κ) [DecidableEq L] [Fintype L]
    [SampleableType L] {I : OracleBundle} (bind : I.Data → (Cube m → L) → Prop)
    (hUnique : ∀ d w₁ w₂, bind d w₁ → bind d w₂ → w₁ = w₂)
    (claim : Statement L κ m s × I.Data) (columns : Fin (2 ^ κ) → L) :
    Pr{let row ← $ᵗ (Fin κ → L)}[∃ w,
      ¬ (bind claim.2 w ∧
          claim.1.value = sourceEvaluation B claim.1.nPack claim.1.zLow
            claim.1.z claim.1.surplus w) ∧
        goodAfterRow B bind claim columns row w] ≤
      ((κ : ℝ≥0) / (Fintype.card L : ℝ≥0) : ℝ≥0) := by
  by_cases hExists : ∃ w, bind claim.2 w
  · obtain ⟨w₀, h₀⟩ := hExists
    by_cases hVal : claim.1.value =
        sourceEvaluation B claim.1.nPack claim.1.zLow claim.1.z claim.1.surplus w₀
    · rw [prEvent_eq_zero_of_forall_not]
      · exact zero_le
      · intro row ⟨w, hBad, hBind, _⟩
        have hw := hUnique claim.2 w w₀ hBind h₀
        exact hBad ⟨hBind, hw ▸ hVal⟩
    · refine (prEvent_mono _ _ _ ?_).trans
        (prob_headVerify_target_collision_le B claim.1.nPack claim.1.zLow claim.1.z
          claim.1.surplus claim.1.value w₀ columns hVal)
      rintro row ⟨w, _, hBind, hTarget⟩
      obtain rfl := hUnique claim.2 w w₀ hBind h₀
      exact hTarget
  · rw [prEvent_eq_zero_of_forall_not]
    · exact zero_le
    · intro row ⟨w, _, hBind, _⟩
      exact hExists ⟨w, hBind⟩

private theorem validAcceptance_goodAfterRow (B : ComputableBasis K L κ) [DecidableEq L]
    (I : OracleBundle) (bind : I.Data → (Cube m → L) → Prop)
    (claim : Statement L κ m s × I.Data) (columns : Fin (2 ^ κ) → L) (row : Fin κ → L)
    (packed : Cube m → L)
    (h : (headVerifier B I).validAcceptance claim ⟨columns, row, ⟨⟩⟩
      {out | bind out.2 packed ∧
        out.1.1 = ∑ y, packed y *
          multiplierTable B claim.1.nPack claim.1.z claim.1.surplus out.1.2 y}) :
    goodAfterRow B bind claim columns row packed := by
  obtain ⟨out, hVerify, hOut⟩ := (OracleVerifier.validAcceptance_iff_verifyWith _ _ _ _).mp h
  change (headVerifier B I).verifyWith claim.1 ⟨columns, row, ⟨⟩⟩ (claim.2, ()) =
    some out at hVerify
  change bind (((headVerifier B I).outputMap claim.1 ⟨columns, row, ⟨⟩⟩).f (claim.2, ()))
      packed ∧
    out.1 = ∑ y, packed y *
      multiplierTable B claim.1.nPack claim.1.z claim.1.surplus out.2 y at hOut
  rw [headVerifier_output_input] at hOut
  rw [headVerifier_verifyWith] at hVerify
  simp only [Option.map_eq_some_iff] at hVerify
  obtain ⟨target, hTarget, rfl⟩ := hVerify
  exact ⟨hOut.1, hTarget.trans (congrArg some hOut.2)⟩

private noncomputable def headCert (B : ComputableBasis K L κ) [DecidableEq L] [Fintype L]
    [SampleableType L] (I : OracleBundle) (bind : I.Data → (Cube m → L) → Prop)
    (hUnique : ∀ d w₁ w₂, bind d w₁ → bind d w₂ → w₁ = w₂)
    (claim : Statement L κ m s × I.Data) :
    RBRKnowledgeCert oracleRoles (headProtocolSpec κ L) (Cube m → L)
      (fun w => bind claim.2 w ∧
        claim.1.value = sourceEvaluation B claim.1.nPack claim.1.zLow
          claim.1.z claim.1.surplus w)
      (fun _ => Cube m → L)
      (fun tr w => (headVerifier B I).validAcceptance claim tr
        {out | bind out.2 w ∧
          out.1.1 = ∑ y, w y *
            multiplierTable B claim.1.nPack claim.1.z claim.1.surplus out.1.2 y})
      (challengeQueryImpl oracleRoles (headProtocolSpec κ L)) (headError κ L) := by
  apply RBRKnowledgeCert.ofTree
  change RBRKnowledgeTree oracleRoles
    (OracleProtocolSpec.message (Fin (2 ^ κ) → L) fun _ =>
      OracleProtocolSpec.challenge (Fin κ → L) .done)
    _ _ _ _ _ _
  refine .messageKeep fun columns => ?_
  refine .oracleChallenge (fun _ => Cube m → L) (goodAfterRow B bind claim columns)
    (fun _ => id) ?_ ?_
  · change Pr{let row ← $ᵗ (Fin κ → L)}[∃ w,
      ¬ (bind claim.2 w ∧
          claim.1.value = sourceEvaluation B claim.1.nPack claim.1.zLow
            claim.1.z claim.1.surplus w) ∧
        goodAfterRow B bind claim columns row w] ≤
      ((κ : ℝ≥0) / (Fintype.card L : ℝ≥0) : ℝ≥0)
    exact badRows_bound B bind hUnique claim columns
  · exact fun row => .done id fun w => validAcceptance_goodAfterRow B I bind claim columns row w

/-- Headline round-by-round knowledge soundness of the prefix-and-surplus ring-switching head
under uniform row-challenge sampling. For any input oracle bundle `I` with a unique binding
predicate `bind`, the head reduces the source evaluation claim to the product-sum claim with error
`κ / |L|` at the single row challenge. -/
theorem head_rbrKnowledgeSoundness (B : ComputableBasis K L κ) [DecidableEq L] [Fintype L]
    [SampleableType L] (I : OracleBundle) (bind : I.Data → (Cube m → L) → Prop)
    (hUnique : ∀ d w₁ w₂, bind d w₁ → bind d w₂ → w₁ = w₂) :
    (headVerifier B I (m := m) (s := s)).rbrKnowledgeSoundness
      (fun claim packed => bind claim.2 packed ∧
        claim.1.value = sourceEvaluation B claim.1.nPack claim.1.zLow
          claim.1.z claim.1.surplus packed)
      (fun claim _ out packed => bind out.2 packed ∧
        out.1.1 = ∑ y, packed y *
          multiplierTable B claim.1.nPack claim.1.z claim.1.surplus out.1.2 y)
      (headError κ L) :=
  (OracleVerifier.rbrKnowledgeSoundness_iff_using _ _ _ _).mpr <|
    RBRKnowledgeCert.oracleVerifier_rbrKnowledgeSoundnessUsing _ _ _ _ _
      (headCert B I bind hUnique)

end RingSwitching.PrefixHead
