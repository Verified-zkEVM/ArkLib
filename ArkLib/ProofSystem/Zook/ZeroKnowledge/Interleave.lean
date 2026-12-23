/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Julian Sutherland
-/
module

public import ArkLib.ProofSystem.Zook.Interaction.Stage
public import ArkLib.ProofSystem.Zook.ZeroKnowledge.Encoding

/-! # ZOOK: interleaved zero-knowledge encodings

Claims 3.24 and 3.26 of [CFW26]. If an encoding is zero-knowledge with `p` spare coordinates and
error `ζ`, then its `2^k`-interleaving is zero-knowledge with error `2^k ζ` for every choice of
the masks of its rows. The simulator runs the simulator of the encoding once per row.

## Correspondence with [CFW26]

* `prodAns_tvDist_le`: the hybrid argument of Claim 3.24.
* `rowsEnc`: Claim 3.26.
* `rowsSim`: Claim 3.24.
* `maskSeed`: the randomness of the interleaved encoding of Construction 6.4.
* `Enc_C_flat'_eq_rowsEnc`: the interleaved encoding of Construction 6.4.
* `IsZKEncoding.rows`: Claims 3.24 and 3.26.
* `IsZKEncoding.flat'`: Claim 3.26, with the mask of Construction 6.4.

## References

* [Chiesa, A., Fenzi, G., and Weissenberg, G., *Zero-Knowledge IOPPs for Constrained
    Interleaved Codes*][CFW26]
-/

@[expose] public section

namespace Whir

namespace Zook

open OracleComp
open scoped RightActions

section Product

variable {Q A Rn : Type}

/-- The answers of `n` kernels on a common input, drawn independently. -/
def prodAns : (n : ℕ) → (Fin n → Q → ProbComp A) → Q → ProbComp (Fin n → A)
  | 0, _, _ => pure Fin.elim0
  | n + 1, F, q => do
    let a ← F 0 q
    let as ← prodAns n (fun i ↦ F i.succ) q
    pure (Fin.cons a as)

/-- A hybrid argument. Replace `n` kernels on a common random input one at a time: the distances add
up. -/
theorem prodAns_tvDist_le (μ : ProbComp Q) :
    ∀ (n : ℕ) (F G : Fin n → Q → ProbComp A) (ζ : Fin n → ℝ),
      (∀ b, discreteTVDist (do let q ← μ; let a ← F b q; pure (q, a))
        (do let q ← μ; let a ← G b q; pure (q, a)) ≤ ζ b) →
      discreteTVDist (do let q ← μ; let a ← prodAns n F q; pure (q, a))
        (do let q ← μ; let a ← prodAns n G q; pure (q, a)) ≤ ∑ b, ζ b
  | 0, F, G, ζ, _ => by simp [prodAns]
  | n + 1, F, G, ζ, h => by
    rw [Fin.sum_univ_succ]
    refine (discreteTVDist.triangle _ (do
      let q ← μ
      let a ← G 0 q
      let as ← prodAns n (fun i ↦ F i.succ) q
      pure (q, (Fin.cons a as : Fin (n + 1) → A))) _).trans (add_le_add ?_ ?_)
    · have h_eq (H : Q → ProbComp A) : (do
          let q ← μ
          let a ← H q
          let as ← prodAns n (fun i ↦ F i.succ) q
          pure (q, (Fin.cons a as : Fin (n + 1) → A))) =
          ((do let q ← μ; let a ← H q; pure (q, a)) >>= fun x ↦ (do
            let as ← prodAns n (fun i ↦ F i.succ) x.1
            pure (x.1, (Fin.cons x.2 as : Fin (n + 1) → A)))) := by
        simp only [bind_assoc, pure_bind]
      simp only [prodAns, bind_assoc, pure_bind]
      rw [h_eq, h_eq]
      exact (discreteTVDist.bind_le _ _ _).trans (h 0)
    · have h_eq (H : Fin n → Q → ProbComp A) : (do
          let q ← μ
          let a ← G 0 q
          let as ← prodAns n H q
          pure (q, (Fin.cons a as : Fin (n + 1) → A))) =ᵈ
          ((do let q ← μ; let as ← prodAns n H q; pure (q, as)) >>= fun x ↦ (do
            let a ← G 0 x.1
            pure (x.1, (Fin.cons a x.2 : Fin (n + 1) → A)))) := by
        simp only [bind_assoc, pure_bind]
        exact EvalDistEq.bind_right _ fun q ↦ EvalDistEq.bind_bind_swap _ _ _
      simp only [prodAns, bind_assoc, pure_bind]
      rw [discreteTVDist.congr_evalDistEq (h_eq _) (h_eq _)]
      exact (discreteTVDist.bind_le _ _ _).trans
        (prodAns_tvDist_le μ n _ _ (fun b ↦ ζ b.succ) fun b ↦ h b.succ)

/-- A function of a uniform table that acts on each entry separately is an independent family of
answers. -/
theorem uniform_evalDistEq_prodAns [SampleableType Rn] :
    ∀ (n : ℕ) (g : Fin n → Q → Rn → A) (q : Q),
      (do let rnd ← $ᵗ (Fin n → Rn); pure fun b ↦ g b q (rnd b)) =ᵈ
        prodAns n (fun b q ↦ do let x ← $ᵗ Rn; pure (g b q x)) q
  | 0, g, q => by
    have h : (fun (rnd : Fin 0 → Rn) ↦ (pure fun b ↦ g b q (rnd b) : ProbComp (Fin 0 → A))) =
        fun _ ↦ pure Fin.elim0 := by
      funext rnd
      congr 1
      exact funext fun b ↦ b.elim0
    rw [h]
    exact EvalDistEq.bind_const _ _
  | n + 1, g, q => by
    have h_cons : (do
        let x ← $ᵗ Rn
        let xs ← $ᵗ (Fin n → Rn)
        pure (Fin.cons x xs : Fin (n + 1) → Rn)) =ᵈ ($ᵗ (Fin (n + 1) → Rn) : ProbComp _) :=
      SampleableType.evalDistEq_uniformSample_pair_of_bijective
        (f := fun x xs ↦ (Fin.cons x xs : Fin (n + 1) → Rn))
        (Fin.consEquiv fun _ ↦ Rn).bijective
    refine (h_cons.symm.bind_left _).trans ?_
    simp only [prodAns, bind_assoc, pure_bind]
    refine EvalDistEq.bind_right _ fun x ↦ ?_
    have h_fun (xs : Fin n → Rn) :
        (fun b ↦ g b q ((Fin.cons x xs : Fin (n + 1) → Rn) b)) =
          (Fin.cons (g 0 q x) fun b ↦ g b.succ q (xs b) : Fin (n + 1) → A) := by
      funext b
      refine Fin.cases ?_ (fun b ↦ ?_) b <;> simp
    simp only [h_fun]
    have h_ih := uniform_evalDistEq_prodAns n (fun b ↦ g b.succ) q
    refine EvalDistEq.trans ?_ (h_ih.bind_left _)
    simp only [bind_assoc, pure_bind]
    exact EvalDistEq.rfl

end Product

section Rows

variable {R «Σ» ι : Type} [Ring R] {k ℓ a dₘ dₛ r t : ℕ}

/-- The message of row `b` of an interleaved word, as a message of `C^{+p}`: the main and the
auxiliary block of the row, then its mask. -/
def rowMessage (f : Fin (2 ^ k * ℓ + 2 ^ k * a) → R) (s : Rows R k (p dₘ dₛ)) (b : BHypercube k) :
    Fin (ℓ + a + p dₘ dₛ) → R :=
  Fin.append
    (Fin.append (rowBlocks R k ℓ (fun i ↦ f (Fin.castAdd _ i)) b)
      (rowBlocks R k a (fun i ↦ f (Fin.natAdd _ i)) b))
    (s b)

/-- The encoding of `(C^{+p})^{≡2^k}`: the masks of the rows are part of the message, and the seeds
of the rows are the randomness. -/
def rowsEnc (Enc_C : MessageWithRandomness R ℓ a (p dₘ dₛ) r → ι → «Σ») :
    ((Fin (2 ^ k * ℓ + 2 ^ k * a) → R) × Rows R k (p dₘ dₛ)) × Rows R k r →
      ι → BHypercube k → «Σ» :=
  fun x ↦ Enc_C_flat Enc_C x.1.1
    ((rowBlocks R k (p dₘ dₛ + r)).symm fun b ↦ Fin.append (x.1.2 b) (x.2 b))

/-- Each row of the interleaved encoding is the encoding of its message under its seed. -/
theorem rowsEnc_apply (Enc_C : MessageWithRandomness R ℓ a (p dₘ dₛ) r → ι → «Σ»)
    (f : Fin (2 ^ k * ℓ + 2 ^ k * a) → R) (s : Rows R k (p dₘ dₛ)) (seed : Rows R k r)
    (z : ι) (b : BHypercube k) :
    rowsEnc Enc_C ((f, s), seed) z b = Enc_C (plusMessage (rowMessage f s b, seed b)) z := by
  rw [rowsEnc, Enc_C_flat_eq, Equiv.apply_symm_apply]
  congr 1
  change (equivAppend R ℓ a (p dₘ dₛ) r).symm _ = MessageWithRandomness.mk _ _ _ _
  simp [equivAppend, equivProd, rowMessage, Fin.appendEquiv]

/-- The simulator of the interleaved encoding: one independent run of the simulator of the encoding
for each row. -/
def rowsSim (sim : (Fin t → ι) → ProbComp (Fin t → «Σ»)) (Q : Fin t → ι) :
    ProbComp (Fin t → BHypercube k → «Σ») := do
  let a ← prodAns (2 ^ k) (fun _ ↦ sim) Q
  pure fun i b ↦ a (binaryOrder k b) i

variable (R k dₘ dₛ r) in
/-- The randomness of `Enc_C_flat'`, the interleaved encoding of the zero-knowledge sumcheck, as a
mask and the seeds of the rows. -/
def maskSeed : (Fin ((k + 1) * p dₘ dₛ + 2 ^ k * r) → R) ≃ Mask R k dₘ dₛ × Rows R k r :=
  (Fin.appendEquiv _ _).symm.trans ((blocks R (k + 1) (p dₘ dₛ)).prodCongr (rowBlocks R k r))

/-- The interleaved encoding of the zero-knowledge sumcheck is the encoding of `(C^{+p})^{≡2^k}`
whose rows have the masks that the mask `σ` determines. -/
theorem Enc_C_flat'_eq_rowsEnc (Enc_C : MessageWithRandomness R ℓ a (p dₘ dₛ) r → ι → «Σ»)
    (f : Fin (2 ^ k * ℓ + 2 ^ k * a) → R) (rand : Fin ((k + 1) * p dₘ dₛ + 2 ^ k * r) → R) :
    Enc_C_flat' Enc_C f rand = rowsEnc Enc_C
      ((f, fun b ↦ s_b (maskSeed R k dₘ dₛ r rand).1 b), (maskSeed R k dₘ dₛ r rand).2) :=
  rfl

variable [SampleableType R] [SampleableType ι] [SampleableType (Rows R k r)]

/-- **The interleaving of a zero-knowledge encoding with spare coordinates.** If `Enc_C^{+p}` is
zero-knowledge with error `ζ`, then for every message and every choice of the masks of the rows, the
`2^k`-interleaved word under uniform seeds is zero-knowledge with error `2^k ζ`. -/
theorem IsZKEncoding.rows {Enc_C : MessageWithRandomness R ℓ a (p dₘ dₛ) r → ι → «Σ»}
    {sim : (Fin t → ι) → ProbComp (Fin t → «Σ»)} {ζ : ℝ}
    (h : IsZKEncoding (fun x : (Fin (ℓ + a + p dₘ dₛ) → R) × (Fin r → R) ↦ Enc_C (plusMessage x))
      t sim ζ) :
    IsZKEncoding (rowsEnc (k := k) Enc_C) t (rowsSim sim) (2 ^ k * ζ) := by
  rintro ⟨f, s⟩
  let g : Fin (2 ^ k) → (Fin t → ι) → (Fin r → R) → Fin t → «Σ» := fun j Q x i ↦
    Enc_C (plusMessage (rowMessage f s ((binaryOrder k).symm j), x)) (Q i)
  let tr : (Fin t → ι) × (Fin (2 ^ k) → Fin t → «Σ») →
      (Fin t → ι) × (Fin t → BHypercube k → «Σ») :=
    fun x ↦ (x.1, fun i b ↦ x.2 (binaryOrder k b) i)
  have h_seed : (fun (sd : Fin (2 ^ k) → Fin r → R) (b : BHypercube k) ↦ sd (binaryOrder k b)) <$>
      ($ᵗ (Fin (2 ^ k) → Fin r → R) : ProbComp _) =ᵈ ($ᵗ (Rows R k r) : ProbComp _) :=
    SampleableType.map_uniformSample_evalDistEq_of_bijective
      ((binaryOrder k).symm.arrowCongr (Equiv.refl (Fin r → R))).bijective
  have h_real : encAnswers (rowsEnc Enc_C) t (f, s) =ᵈ tr <$> (do
      let Q ← $ᵗ (Fin t → ι)
      let a ← prodAns (2 ^ k) (fun j Q ↦ do let x ← $ᵗ (Fin r → R); pure (g j Q x)) Q
      pure (Q, a)) := by
    have h_row (seed : Rows R k r) (z : ι) : rowsEnc Enc_C ((f, s), seed) z =
        fun b ↦ Enc_C (plusMessage (rowMessage f s b, seed b)) z :=
      funext fun b ↦ rowsEnc_apply Enc_C f s seed z b
    simp only [encAnswers, map_bind, map_pure]
    refine EvalDistEq.bind_right _ fun Q ↦ ?_
    refine ((h_seed.symm.bind_left _).trans ?_).trans
      ((uniform_evalDistEq_prodAns (2 ^ k) g Q).bind_left _)
    simp only [bind_map_left, bind_assoc, pure_bind, h_row, tr, g,
      Equiv.symm_apply_apply]
    exact EvalDistEq.refl _
  have h_sim : simAnswers (rowsSim (k := k) sim) = tr <$> (do
      let Q ← $ᵗ (Fin t → ι)
      let a ← prodAns (2 ^ k) (fun _ ↦ sim) Q
      pure (Q, a)) := by
    simp only [simAnswers, rowsSim, map_bind, map_pure, bind_assoc, pure_bind, tr]
  rw [discreteTVDist.congr_evalDistEq h_real EvalDistEq.rfl, h_sim]
  refine (discreteTVDist.map_le _ _ _).trans ?_
  refine (prodAns_tvDist_le _ (2 ^ k) _ _ (fun _ ↦ ζ) fun j ↦ ?_).trans (by simp)
  simpa only [encAnswers, simAnswers, bind_assoc, pure_bind, g] using
    h (rowMessage f s ((binaryOrder k).symm j))

/-- **The interleaved encoding with structured masks is zero-knowledge.** The randomness is the mask
`σ` of the zero-knowledge sumcheck and the seeds of the rows. -/
theorem IsZKEncoding.flat' {Enc_C : MessageWithRandomness R ℓ a (p dₘ dₛ) r → ι → «Σ»}
    {sim : (Fin t → ι) → ProbComp (Fin t → «Σ»)} {ζ : ℝ}
    (h : IsZKEncoding (fun x : (Fin (ℓ + a + p dₘ dₛ) → R) × (Fin r → R) ↦ Enc_C (plusMessage x))
      t sim ζ) :
    IsZKEncoding (Function.uncurry (Enc_C_flat' (k := k) Enc_C)) t (rowsSim sim) (2 ^ k * ζ) :=
  ((h.rows (k := k)).comp_message
    fun x : (Fin (2 ^ k * ℓ + 2 ^ k * a) → R) × Mask R k dₘ dₛ ↦
      (x.1, fun b ↦ s_b x.2 b)).comap (maskSeed R k dₘ dₛ r)

end Rows

end Zook


end Whir
