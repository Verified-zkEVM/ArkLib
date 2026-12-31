/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: František Silváši
-/
module

public import ArkLib.ProofSystem.Zook.Defs

/-! # ZOOK: the relations of the zero-knowledge sumcheck

The relations of the interleaved code in [CFW26]: `relationPre` before the zero-knowledge sumcheck,
`relationMid` after `j` of its rounds, and `relationPreZK`, the exact relation with the masks of the
honest prover. Messages and randomness are flat vectors, which `rowBlocks` reads as rows. The mask
of `relationPreZK` is read by `blocks`.

## Correspondence with [CFW26]

* `relationPre`: Definition 5.7, for the interleaved code. Theorem 10.2 writes messages and linear
  forms as pairs, which are flattened here.
* `relationMid`: the conditions of the state function at round `j` of the sumcheck in the proof of
  Lemma 6.6, without the checks on the round polynomials.

## References

* [Chiesa, A., Fenzi, G., and Weissenberg, G., *Zero-Knowledge IOPPs for Constrained
    Interleaved Codes*][CFW26]
-/

@[expose] public section

namespace Zook

variable {R M St : Type} {ℓ a : ℕ}

section

open scoped RightActions

section Shuffle

/-- The pair of a linear form on the main blocks and a linear form on the auxiliary blocks, as one
linear form on the appended message. -/
def slsla (sl : ⟨M{ℓ}|(St)) (slₐ : ⟨M{a}|(St)) : ⟨M{ℓ + a}|(St) :=
  fun st ↦ Matrix.of fun i ↦ Fin.append (sl st i) (slₐ st i)

/-- A vector of length `K * ℓ` as `K` blocks of length `ℓ`. -/
def blocks (R : Type) (K ℓ : ℕ) : (Fin (K * ℓ) → R) ≃ (Fin K → Fin ℓ → R) :=
  (finProdFinEquiv.symm.arrowCongr (Equiv.refl R)).trans (Equiv.curry _ _ _)

/-- A vector of length `2^k * ℓ` as a table of rows, with the blocks in binary order. -/
def rowBlocks (R : Type) (k ℓ : ℕ) : (Fin (2 ^ k * ℓ) → R) ≃ Rows R k ℓ :=
  (blocks R (2 ^ k) ℓ).trans ((binaryOrder k).symm.arrowCongr (Equiv.refl _))

section

variable [Semiring R] {ι «Σ» : Type} {k dₘ dₛ r : ℕ}

/-- The masks of the rows, when every row of the randomness is a mask followed by a seed. -/
def rowMasks (randomness : Fin (2 ^ k * (p dₘ dₛ + r)) → R) : Rows R k (p dₘ dₛ) :=
  fun b i ↦ rowBlocks R k (p dₘ dₛ + r) randomness b (Fin.castAdd r i)

/-- The interleaved encoding on flat vectors, where every row has its own mask: the message is the
main blocks followed by the auxiliary blocks, and the randomness is one mask and one seed for each
row. -/
def Enc_C_flat
    (Enc_C : MessageWithRandomness R ℓ a (p dₘ dₛ) r → ι → «Σ»)
    (message : Fin (2 ^ k * ℓ + 2 ^ k * a) → R)
    (randomness : Fin (2 ^ k * (p dₘ dₛ + r)) → R) :
    InterleavedWord ι «Σ» k :=
  let main := rowBlocks R k ℓ fun i ↦ message (Fin.castAdd _ i)
  let aux := rowBlocks R k a fun i ↦ message (Fin.natAdd _ i)
  let rand := rowBlocks R k (p dₘ dₛ + r) randomness
  let s := rowMasks randomness
  let seed := fun b i ↦ rand b (Fin.natAdd (p dₘ dₛ) i)
  interleavedEncoding' Enc_C main aux s seed

/-- The randomness of the honest prover, a mask `σ` followed by the seeds of the rows, as the
randomness of `Enc_C_flat`: the mask of the row `b` is `s_b σ b`. -/
def interpretRandomness
    (randomness : Fin ((k + 1) * p dₘ dₛ + 2 ^ k * r) → R) : Fin (2 ^ k * (p dₘ dₛ + r)) → R :=
  let mask := blocks R (k + 1) (p dₘ dₛ) fun i ↦ randomness (Fin.castAdd _ i)
  let seed := rowBlocks R k r fun i ↦ randomness (Fin.natAdd _ i)
  (rowBlocks R k (p dₘ dₛ + r)).symm fun b ↦ Fin.append (s_b mask b) (seed b)

/-- The interleaved encoding on flat vectors whose row masks come from one mask `σ`. -/
def Enc_C_flat'
    (Enc_C : MessageWithRandomness R ℓ a (p dₘ dₛ) r → ι → «Σ»)
    (message : Fin (2 ^ k * ℓ + 2 ^ k * a) → R)
    (randomness : Fin ((k + 1) * p dₘ dₛ + 2 ^ k * r) → R) :
    InterleavedWord ι «Σ» k :=
  Enc_C_flat Enc_C message (interpretRandomness randomness)

end

end Shuffle

section ShuffleLemmas

section

variable {K : ℕ} {x : Fin (K * ℓ) → R} {b : Fin K} {c : Fin ℓ} {i : Fin (K * ℓ)}

theorem blocks_apply (hi : (i : ℕ) = b * ℓ + c) : blocks R K ℓ x b c = x i := by
  obtain rfl : i = finProdFinEquiv (b, c) := Fin.ext (by simp [hi]; ring)
  rfl

end

section

variable {k : ℕ} {x : Fin (2 ^ k * ℓ) → R} {b : BHypercube k} {c : Fin ℓ} {i : Fin (2 ^ k * ℓ)}

theorem rowBlocks_apply (hi : (i : ℕ) = binaryOrder k b * ℓ + c) : rowBlocks R k ℓ x b c = x i :=
  blocks_apply (by simpa using hi)

end

section

variable [Semiring R] [AddCommMonoid M] [Module Rᵐᵒᵖ M]
         {sl : ⟨M{ℓ}|(St)} {slₐ : ⟨M{a}|(St)} {st : St} {f : Fin ℓ → R} {v : Fin a → R}
         {ι «Σ» : Type} {k dₘ dₛ r : ℕ}
         {Enc_C : MessageWithRandomness R ℓ a (p dₘ dₛ) r → ι → «Σ»}
         {main : Rows R k ℓ} {aux : Rows R k a}
         {mask : Mask R k dₘ dₛ} {s : Rows R k (p dₘ dₛ)} {seed : Rows R k r}
         {i : ι} {b : BHypercube k}

theorem slsla_apply :
    ⟪slsla sl slₐ st 0, Fin.append f v⟫ = ⟪sl st 0, f⟫ + ⟪slₐ st 0, v⟫ := by
  simp [slsla, innerProd, Fin.sum_univ_add]

omit [Semiring R] in
theorem Enc_C_flat_apply :
    Enc_C_flat Enc_C
      (Fin.append ((rowBlocks R k ℓ).symm main) ((rowBlocks R k a).symm aux))
      ((rowBlocks R k (p dₘ dₛ + r)).symm fun b ↦ Fin.append (s b) (seed b)) i b =
    Enc_C ⟨main b, aux b, s b, seed b⟩ i := by
  simp [Enc_C_flat, rowMasks, interleavedEncoding', interleavedEncoding, equivAppend, equivProd]

end

end ShuffleLemmas

section Relations

variable [Semiring R] [AddCommMonoid M] [Module Rᵐᵒᵖ M] {ι «Σ» : Type} {k dₘ dₛ r : ℕ}

/-- The relaxed relation `R̃^δ_{C^{≡2^k}, sl}` of the interleaved code with `2^k` rows, for linear
forms `sl` on the main blocks and `slₐ` on the auxiliary blocks: `R_tilde_C_sl` for the flat
interleaved encoding `Enc_C_flat` and the form `slsla sl slₐ`. -/
def relationPre [Fintype ι] [Nonempty ι] [DecidableEq «Σ»]
    (Enc_C : MessageWithRandomness R ℓ a (p dₘ dₛ) r → ι → «Σ») -- row encoding `Enc_{Cᵢ}`
    (sl : ⟨M{2 ^ k * ℓ}|(St)) -- linear form for main
    (slₐ : ⟨M{2 ^ k * a}|(St)) -- linear form for auxiliary
    (δ : ℝ) :=
  R_tilde_C_sl (Function.uncurry (Enc_C_flat Enc_C)) (slsla sl slₐ) δ

/-- The exact relation `R_{C^{≡2^k}, sl}` of the interleaved code whose rows have the masks
`s_b(σ)` of one mask `σ`. -/
def relationPreZK
    (Enc_C : MessageWithRandomness R ℓ a (p dₘ dₛ) r → ι → «Σ»)
    (sl : ⟨M{2 ^ k * ℓ}|(St))
    (slₐ : ⟨M{2 ^ k * a}|(St)) :=
  R_C_sl (Function.uncurry (Enc_C_flat' Enc_C)) (slsla sl slₐ)

end Relations

variable [Ring R] [AddCommMonoid M] [Module Rᵐᵒᵖ M]
         {ι «Σ» : Type} [Fintype ι] [Nonempty ι]
         [AddCommMonoid «Σ»] [Module Rᵐᵒᵖ «Σ»] [DecidableEq «Σ»]
         {k dₘ dₛ r : ℕ}

/-- The relation after `j` sumcheck rounds, with `k` variables left. The witness codeword `fbar` is
the encoding of the witness, the fold of the oracle at `γ` is `δ`-close to it, and the sum `Ψ` of
the masks plus the folded forms at the message, times `ε`, is the claim `μ`. -/
def relationMid
    (Enc_C : MessageWithRandomness R ℓ a (p dₘ dₛ) r → ι → «Σ») -- row encoding `Enc_{Cᵢ}`
    (j : ℕ) -- sumcheck round; `k` variables are left
    (sl : ⟨M{2 ^ j * (2 ^ k * ℓ)}|(St)) -- linear form for main
    (slₐ : ⟨M{2 ^ j * (2 ^ k * a)}|(St)) -- linear form for auxiliary
    (m : Fin dₘ → M)
    (δ : ℝ)
    (μ : M) -- current claim
    (st : St) -- state of the linear form
    (ε : R)
    (γ : Fin j → R) -- sumcheck challenges up to `j`
    (y : InterleavedWord ι «Σ» (j + k)) -- input oracle
    (f : Fin (2 ^ k * ℓ + 2 ^ k * a) → R) -- current witness message
    (rand : Fin (2 ^ k * (p dₘ dₛ + r)) → R)
    (fbar : InterleavedWord ι «Σ» k) : Prop := -- `fbar` is the witness codeword at `j`
  fbar = Enc_C_flat Enc_C f rand ∧ -- f = encode domain fbar (from Transition.lean I see)
  δᵣ(fold j y γ, fbar) ≤ δ ∧
  Ψ j m γ (rowMasks rand) + ⟪slsla (⊙[j] sl) (⊙[j] slₐ) (st, γ) 0, f⟫ <• ε = μ

end

end Zook

end
