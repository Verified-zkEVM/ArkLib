module

public import ArkLib.ProofSystem.Whir.Zook.Defs

@[expose] public section

namespace Whir

namespace Zook

variable {R M St : Type} {ℓ a : ℕ}

section

/-
NB the paper loves splitting the message into these 'paired' forms,
e.g. viz. definition 5.7.

So we'll need to combine and uncombine.
-/

section Shuffle

/--
We write the messages of Cin,i as
pairs (f , v) ∈ R2ki ℓi × R2ki ai whose b-th blocks (fb, vb) form the message of the b-th row, and linear
forms on them as pairs of linear forms.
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
def rowBlocks (R : Type) (k ℓ : ℕ) : (Fin (2 ^ k * ℓ) → R) ≃ (BHypercube k → Fin ℓ → R) :=
  (blocks R (2 ^ k) ℓ).trans ((binaryOrder k).symm.arrowCongr (Equiv.refl _))

def Enc_C_flat [Semiring R] {ι «Σ» : Type} {k dₘ dₛ r : ℕ}
  (Enc_C : (Fin (ℓ + a) → R) × (Fin (p dₘ dₛ + r) → R) → ι → «Σ») :
  (Fin (2 ^ k * ℓ + 2 ^ k * a) → R) × (Fin ((k + 1) * p dₘ dₛ + 2 ^ k * r) → R) →
  ι → BHypercube k → «Σ» :=
  fun (message, randomness) ↦
    let main := rowBlocks R k ℓ fun i ↦ message (Fin.castAdd _ i)
    let aux := rowBlocks R k a fun i ↦ message (Fin.natAdd _ i)
    let mask := blocks R (k + 1) (p dₘ dₛ) fun i ↦ randomness (Fin.castAdd _ i)
    let seed := rowBlocks R k r fun i ↦ randomness (Fin.natAdd _ i)
    interleavedEncoding' Enc_C (fun b ↦ Fin.append (main b) (aux b)) mask seed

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
         {Enc_C : (Fin (ℓ + a) → R) × (Fin (p dₘ dₛ + r) → R) → ι → «Σ»}
         {main : BHypercube k → Fin ℓ → R} {aux : BHypercube k → Fin a → R}
         {mask : Fin (k + 1) → Fin (p dₘ dₛ) → R} {seed : BHypercube k → Fin r → R}
         {i : ι} {b : BHypercube k}

theorem slsla_apply :
  (slsla sl slₐ st ⋆ᵥ Fin.append f v) 0 = (sl st ⋆ᵥ f) 0 + (slₐ st ⋆ᵥ v) 0 := by
  simp [slsla, lcMatVec, Fintype.linearCombination_apply, Fin.sum_univ_add]

theorem Enc_C_flat_apply :
  Enc_C_flat Enc_C 
    (
      Fin.append ((rowBlocks R k ℓ).symm main) ((rowBlocks R k a).symm aux),
      Fin.append ((blocks R (k + 1) (p dₘ dₛ)).symm mask) ((rowBlocks R k r).symm seed)
    ) i b =
  Enc_C (Fin.append (main b) (aux b), Fin.append (s_b mask b) (seed b)) i := by
  simp [Enc_C_flat, interleavedEncoding', interleavedEncoding]

end

end ShuffleLemmas

/--
`def relationPre`
`    (domain : Domain.SmoothCosetFftDomain log_order F)`
`    (num_vars : ℕ)`
`    (δ : ℝ≥0) :`
`    Set ((Statement F num_vars degZ degX × ∀ i, OracleStatementPre domain i) ×`
`         WitnessPreSumcheck F num_vars) :=`
`  { ⟨⟨statement, oracleStatement⟩, _⟩ |`
`    δᵣ(OracleStatement.codewordWord domain (oracleStatement .CodeWord), code domain statement) ≤ δ`
`}`

We introduce the main relation that we use in this work. -
Definition 5.7 (Rδ C,sl)

NB 10.2. writes everything in pairs, so we flatten to use in `R_tilde_C_sl`.
-/
def relationPre
  [Semiring R]
  [AddCommMonoid M] [Module Rᵐᵒᵖ M]
  {ι : Type} [Fintype ι] [Nonempty ι]
  {«Σ»} [DecidableEq «Σ»]
  {k dₘ dₛ r : ℕ}
  (Enc_C : (Fin (ℓ + a) → R) × (Fin (p dₘ dₛ + r) → R) → ι → «Σ»)
  (sl : ⟨M{2 ^ k * ℓ}|(St))
  (slₐ : ⟨M{2 ^ k * a}|(St))
  (δ : ℝ) :=
  R_tilde_C_sl (Enc_C_flat Enc_C) (slsla sl slₐ) δ

/--
ZK variant (+ completness it seems)
-/
def relationPreZK
  [Semiring R]
  [AddCommMonoid M] [Module Rᵐᵒᵖ M]
  {ι «Σ» : Type}
  {k dₘ dₛ r : ℕ}
  (Enc_C : (Fin (ℓ + a) → R) × (Fin (p dₘ dₛ + r) → R) → ι → «Σ»)
  (sl : ⟨M{2 ^ k * ℓ}|(St))
  (slₐ : ⟨M{2 ^ k * a}|(St)) :=
  R_C_sl (Enc_C_flat Enc_C) (slsla sl slₐ)

end

end Zook

end Whir

end
