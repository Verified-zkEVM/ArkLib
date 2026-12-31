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

namespace Whir

namespace Zook

variable {R M St : Type} {ℓ a : ℕ}

section

open scoped RightActions

/-
NB the paper loves splitting the message into these 'paired' forms,
e.g. viz. definition 5.7.

So we'll need to combine and uncombine.
-/

section Shuffle

/--
We write the messages of Cin,i as
pairs (f , v) ∈ R2ki ℓi × R2ki ai whose b-th blocks (fb, vb)
form the message of the b-th row, and linear forms on them as pairs
of linear forms.
-/
def slsla (sl : ⟨M{ℓ}|(St)) (slₐ : ⟨M{a}|(St)) : ⟨M{ℓ + a}|(St) :=
  fun st ↦ Matrix.of fun i ↦ Fin.append (sl st i) (slₐ st i)

/--
... whose b-th blocks (fb, vb) form the message of the b-th row
-/
def blocks (R : Type) (K ℓ : ℕ) : (Fin (K * ℓ) → R) ≃ (Fin K → Fin ℓ → R) :=
  (finProdFinEquiv.symm.arrowCongr (Equiv.refl R)).trans (Equiv.curry _ _ _)

/--
... whose blocks we index by {0,1}^k in binary order....
-/
def rowBlocks (R : Type) (k ℓ : ℕ) : (Fin (2 ^ k * ℓ) → R) ≃ Rows R k ℓ :=
  (blocks R (2 ^ k) ℓ).trans ((binaryOrder k).symm.arrowCongr (Equiv.refl _))

section

variable [Semiring R] {ι «Σ» : Type} {k dₘ dₛ r : ℕ}

def rowMasks (randomness : Fin (2 ^ k * (p dₘ dₛ + r)) → R) : Rows R k (p dₘ dₛ) :=
  fun b i ↦ rowBlocks R k (p dₘ dₛ + r) randomness b (Fin.castAdd r i)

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

def interpretRandomness
    (randomness : Fin ((k + 1) * p dₘ dₛ + 2 ^ k * r) → R) : Fin (2 ^ k * (p dₘ dₛ + r)) → R :=
  let mask := blocks R (k + 1) (p dₘ dₛ) fun i ↦ randomness (Fin.castAdd _ i)
  let seed := rowBlocks R k r fun i ↦ randomness (Fin.natAdd _ i)
  (rowBlocks R k (p dₘ dₛ + r)).symm fun b ↦ Fin.append (s_b mask b) (seed b)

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

/-
I had Claude prove some characterisations of these shuffles so it's (hopefully)
clearer how these combine.
-/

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

theorem Enc_C_flat'_apply :
    Enc_C_flat' Enc_C
      (Fin.append ((rowBlocks R k ℓ).symm main) ((rowBlocks R k a).symm aux))
      (Fin.append ((blocks R (k + 1) (p dₘ dₛ)).symm mask) ((rowBlocks R k r).symm seed)) i b =
    Enc_C ⟨main b, aux b, s_b mask b, seed b⟩ i := by
  simp [Enc_C_flat', interpretRandomness, Enc_C_flat_apply]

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

/--
ZK variant (+ completness it seems)
-/
def relationPreZK
    (Enc_C : MessageWithRandomness R ℓ a (p dₘ dₛ) r → ι → «Σ»)
    (sl : ⟨M{2 ^ k * ℓ}|(St))
    (slₐ : ⟨M{2 ^ k * a}|(St)) :=
  R_C_sl (Function.uncurry (Enc_C_flat' Enc_C)) (slsla sl slₐ)

end Relations

/-
def relationMid
    (domain : Domain.SmoothCosetFftDomain log_order F)
    (num_vars : ℕ)
    (num_sumcheck_rounds : Fin (num_vars + 1))
    (δ : ℝ≥0) :
    Set
      (
        (
          (Statement F num_vars degZ degX ×
            Sumcheck.Spec.StatementRound F num_vars num_sumcheck_rounds) ×
          ∀ i, OracleStatementPre domain i
        ) ×
        WitnessPreSumcheck F num_vars
      ) :=
  { ⟨⟨⟨statement, sumcheckStatement⟩, oracleStatement⟩, _⟩ |
    δᵣ(
      ProximityGap.iteratedFoldWord
        domain
        (OracleStatement.codewordWord domain (oracleStatement .CodeWord))
        num_sumcheck_rounds
        sumcheckStatement.challenges,
      ReedSolomon.constrainedCode
        (domain.subdomain num_sumcheck_rounds)
        (num_vars - num_sumcheck_rounds)
        (Utils.foldWeight statement.weightPolynomial.val sumcheckStatement.challenges)
        sumcheckStatement.target
    ) ≤ δ }
-/

-- lemma 6.6 - RBR security
-- ∆(f (j), ¯f (j)) ≤ δ,
-- ˆh1(0) + ˆh1(1) = μ(0) and ˆhj′+1(0) + ˆhj′+1(1) = μ(j′) for every j′ ∈ [j − 1]
-- Ψj (γ(j), s(j)) + ⟨⊙j sl(st, γ(j)), f (j)⟩ · ε = μ(j).

variable [Ring R] [AddCommMonoid M] [Module Rᵐᵒᵖ M]
         {ι «Σ» : Type} [Fintype ι] [Nonempty ι]
         [AddCommMonoid «Σ»] [Module Rᵐᵒᵖ «Σ»] [DecidableEq «Σ»]
         {k dₘ dₛ r : ℕ}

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

end Whir

end
