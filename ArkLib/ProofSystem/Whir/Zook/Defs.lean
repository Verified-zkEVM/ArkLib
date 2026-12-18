module

public import ArkLib.Data.CodingTheory.Basic.LinearCode
public import ArkLib.Data.CodingTheory.InterleavedCode
public import ArkLib.Data.CodingTheory.ListDecodability
public import ArkLib.Data.Probability.Instances

@[expose] public section

namespace Whir

namespace Zook

open scoped ENNReal

/-
Stating 10.2-ish
-/

/-
whose `Message`s consist of a `main` block of length `ℓᵢ` followed by an auxiliary block of length
`aᵢ`, and whose randomness consists of a mask of length `pᵢ` and a seed of length `rᵢ`
-/
structure MessageWithRandomness (R : Type) (ℓ a p r : ℕ) where
  -- Message
  main : Fin ℓ → R
  aux  : Fin a → R

  -- Randomness
  mask : Fin p → R
  seed : Fin r → R

/-
- Definition 3.21
Let C be an (R,Σ)-additive code with message size ℓ + r. For message length
ℓ and randomess length r, a t-query zero-knowledge encoding for C with error ζC
is an
injective R-module homomorphism EncC: Rℓ×Rr → Σm with im(EncC) = C and a polynomial-time
computable inverse

So we need:
1. (R,Σ)-additive code (seems to be just the `ModuleCode`, see defs 3.12, 3.13)
2. 'injective R-module homomorphism... with (computable) inverse'
-/

section

/--
Re 1.
- (R,Σ)-additive code (seems to be just the `ModuleCode`, see defs 3.12, 3.13)
-/
abbrev RSigmaAdditiveCode (ι R «Σ» : Type) [Semiring R] [AddCommMonoid «Σ»] [Module Rᵐᵒᵖ «Σ»] :=
  ModuleCode ι Rᵐᵒᵖ «Σ»

section

variable {R : Type} {ι : Type} {«Σ» : Type}
         [Semiring R] [AddCommMonoid «Σ»] [Module Rᵐᵒᵖ «Σ»]
         {ℓ a p r : ℕ}

section

/-
We pretend `MessageWithRandomness` is just a product to get free goodies:
- `AddCommMonoid`
- `Module`
-/

def equivProd (R : Type) (ℓ a p r : ℕ) :
  MessageWithRandomness R ℓ a p r ≃ ((Fin ℓ → R) × (Fin a → R)) × ((Fin p → R) × (Fin r → R)) where
  toFun w     := ((w.main, w.aux), (w.mask, w.seed))
  invFun x    := ⟨x.1.1, x.1.2, x.2.1, x.2.2⟩
  left_inv _  := rfl
  right_inv _ := rfl

instance {R : Type} [AddCommMonoid R] :
  AddCommMonoid (MessageWithRandomness R ℓ a p r) :=
    (equivProd R ℓ a p r).addCommMonoid

instance {R : Type} [Semiring R] :
  Module Rᵐᵒᵖ (MessageWithRandomness R ℓ a p r) :=
    AddEquiv.module Rᵐᵒᵖ {equivProd R ℓ a p r with map_add' := fun _ _ ↦ rfl}

end

/--
Re 2.
- 'injective R-module homomorphism... with (computable) inverse'
-/
abbrev Enc_C (ℓ a p r : ℕ) (C : RSigmaAdditiveCode ι R «Σ») :=
  MessageWithRandomness R ℓ a p r ≃ₗ[Rᵐᵒᵖ] C

end

/-
sl0 = (sl, sla), where sl ∈ ⟨M2k1 ℓ1 | and sla ∈ ⟨M2k1 a1 |

So we need:
- ⟨M2k1 ℓ1 | and sla ∈ ⟨M2k1 a1 |
-/

/-
Definition 5.1. A succinct linear form sl is a map from a state st to a matrix sl(st) ∈ Mt×ℓ.
We use the notation sl ∈ ⟨Mt×ℓ| to indicate the dimensions of the matrix, and sl ∈ ⟨Mℓ| when
t = 1. The maximum number (over the choice of st) of ring operations for computing sl(st) is
denoted tsl

So we need:
1. 'a map from a state st to a matrix sl(st) ∈ Mt×ℓ'
   (the notation ⟨Mℓ| is the case t = 1)
-/

/--
Re Definition 5.1.
- 'a map from a state st to a matrix sl(st) ∈ Mt×ℓ'
-/
abbrev SuccinctLinearForm (St : Type) (t ℓ : ℕ) (M : Type) :=
  St → Matrix (Fin t) (Fin ℓ) M

/--
Succinct linear form
-/
scoped notation (name := slfNotation) "⟨" M:max "{" t:36 " × " ℓ:36 "}" "|" "(" St ")" =>
  SuccinctLinearForm St t ℓ M

@[inherit_doc slfNotation]
scoped notation "⟨" M:max "{" ℓ:36 "}" "|" "(" St ")" => SuccinctLinearForm St 1 ℓ M

/-
... for every i ∈ [n − 1], a zero-evader zei : Dze,i → Z(R)1+tood,i+ti over M with error εzero,i,
and a zero-evader

So we need:
1. zero-evader(s)?
-/

variable {R M ι «Σ» St D Row Col : Type} {ℓ r t k dₘ dₛ : ℕ}

section ZeroEvaders

variable [Semiring R] [AddCommMonoid M] [Module Rᵐᵒᵖ M]

def lcMatVec [Fintype Col] (W : Matrix Row Col M) (vec : Col → R) : Row → M :=
  fun j ↦ Fintype.linearCombination Rᵐᵒᵖ (W j) (MulOpposite.op ∘ vec)

scoped infixl:73 " ⋆ᵥ " => lcMatVec

/--
Definition 3.5. A zero-evader over R
-/
def IsZeroEvaderR (R : Type) [Semiring R] [Module Rᵐᵒᵖ M] [SampleableType D]
                  (ze : D → Matrix (Fin t) (Fin ℓ) M) (ε : ℝ≥0∞) : Prop :=
  ∀ v : Fin ℓ → R, v ≠ 0 → Pr{let ρ ←$ᵗ D}[ze ρ ⋆ᵥ v = 0] ≤ ε

def lcVecMat [Fintype Row] (vec : Row → M) (Z : Matrix Row Col R) : Col → M :=
  Fintype.linearCombination Rᵐᵒᵖ vec ∘ Function.swap (Z.map MulOpposite.op)

scoped infixl:73 " ᵥ⋆ " => lcVecMat

/--
Definition 3.6. A zero-evader over M

- NB: I didn't forget to transpose, see `ᵥ⋆`.
-/
def IsZeroEvaderM (M : Type) [AddCommMonoid M] [Module Rᵐᵒᵖ M] [SampleableType D]
                  (ze : D → Matrix (Fin ℓ) (Fin t) R) (ε : ℝ≥0∞) : Prop :=
  ∀ v : Fin ℓ → M, v ≠ 0 → Pr{let ρ ←$ᵗ D}[v ᵥ⋆ ze ρ = 0] ≤ ε

end ZeroEvaders

/-
Let Cin,i := C≡2ki
i for i ∈ [n], with the interleaved encodings, whose randomness is interpreted as in

So we need:
- interleaved encodings
-/

abbrev BHypercube (k : ℕ) : Type := Fin k → Fin 2

/--
Definition 3.31. (we need C≡2ki encoding, which is... a special case I guess for
the general thing in Claim 3.24 which gives a more general definition?)

- NB the definition is fine without the binary order nonsense for now. We can choose one
  if we need to in the future.

- `m` is just `|ι|`, not relevant for the def but we'll need `Finite ι` (or stronger) somewhere
-/
def interleavedEncoding (Enc_C : (Fin ℓ → R) × (Fin r → R) → ι → «Σ»)
                        (rows : BHypercube k → Fin ℓ → R)
                        (rand : BHypercube k → Fin r → R) :
                        ι → BHypercube k → «Σ» :=
  fun i b ↦ Enc_C (rows b, rand b) i

/--
... whose blocks we index by {0,1}^k in binary order....
-/
def binaryOrder (k : ℕ) : BHypercube k ≃ Fin (2 ^ k) :=
  Equiv.trans
    (Equiv.arrowCongr
      Fin.revPerm       -- (for n)` does `i ↦ n-(i+1)` before we `finFunctionFinEquiv`
      (Equiv.refl _))   -- don't touch the range
    finFunctionFinEquiv -- `∑ i, f i * m ^ (i : ℕ)`

section

lemma dontWantThis :
  (List.finRange 8).map (fun i : Fin (2 ^ 3) ↦ List.ofFn (finFunctionFinEquiv.symm i)) =
  [[0,0,0], [1,0,0], [0,1,0], [1,1,0], [0,0,1], [1,0,1], [0,1,1], [1,1,1]] := by decide

lemma wantThis :
  (List.finRange 8).map (fun i ↦ List.ofFn ((binaryOrder 3).symm i)) =
  [[0,0,0], [0,0,1], [0,1,0], [0,1,1], [1,0,0], [1,0,1], [1,1,0], [1,1,1]] := by decide

end

/-
...whose randomness is interpreted as in Construction 6.4,
-/

section

variable [Semiring R] [AddCommMonoid M] [Module Rᵐᵒᵖ M]

/-
Definition(s???) 6.1.
-/
section MaskPolynomial

open scoped RightActions

abbrev p (dₘ dₛ : ℕ) : ℕ := dₘ * (dₛ - 1)

/--
- NB. we can't bigop prod here because I don't want to overspecialise to commutativity.
-/
def s_hat (σ : Fin (k + 1) → Fin (p dₘ dₛ) → R) (X : Fin k → R) : Fin (p dₘ dₛ) → R :=
  fun ue ↦ ∑ i, σ i ue * (List.finRange k |>.filter (fun j ↦ i.val ≤ j.val) |>.map X |>.prod)

def pow_e (e : ℕ) (X : Fin k → R) : R :=
  if e = 0 then 1 else ∑ j, X j ^ e

def U (σ : Fin (k + 1) → Fin (p dₘ dₛ) → R) (m : Fin dₘ → M) (X : Fin k → R) : M :=
  ∑ u, m u <• ∑ e, s_hat σ X (finProdFinEquiv (u, e)) * pow_e e X

def slᵤ (k dₘ dₛ : ℕ) : ⟨M{p dₘ dₛ}|((Fin k → R) × (Fin dₘ → M)) :=
  fun (γ, m) ↦ Matrix.of fun _ ue ↦
    let (u, e) := finProdFinEquiv.symm ue
    m u <• pow_e e γ

end MaskPolynomial

/--
Construction 6.4.
-/
def s_b (σ : Fin (k + 1) → Fin (p dₘ dₛ) → R) (b : BHypercube k) : Fin (p dₘ dₛ) → R :=
  s_hat σ fun j ↦ (b j : R)

/--
... whose randomness is interpreted as in Construciton 6.4.... (somewhat unnecessary)
-/
def interleavedEncoding' (Enc_C : (Fin ℓ → R) × (Fin (p dₘ dₛ + r) → R) → ι → «Σ»)
                         (f : BHypercube k → Fin ℓ → R)
                         (σ : Fin (k + 1) → Fin (p dₘ dₛ) → R)
                         (seed : BHypercube k → Fin r → R) :
                         ι → BHypercube k → «Σ» :=
  interleavedEncoding Enc_C f fun b ↦ Fin.append (s_b σ b) (seed b)

section

/-
Definition(s) 5.7.
-/

def R_C_sl (Enc_C : (Fin ℓ → R) × (Fin r → R) → ι → «Σ»)
           (sl : ⟨M{ℓ}|(St)) :
           ((M × St) × (ι → «Σ»)) → (Fin ℓ → R) × (Fin r → R) → Prop :=
  fun ((μ, st), y) (f, r) ↦ y = Enc_C (f, r) ∧ (sl st ⋆ᵥ f) 0 = μ

/--
1. statement (M × St)
2. oracle (ι → «Σ»)
3. witness ((Fin ℓ → R) × (Fin r → R)) × (ι → «Σ»)
-/
def R_tilde_C_sl [Fintype ι] [Nonempty ι] [DecidableEq «Σ»]
                 (Enc_C : (Fin ℓ → R) × (Fin r → R) → ι → «Σ»)
                 (sl : ⟨M{ℓ}|(St))
                 (δ : ℝ) :
                 ((M × St) × (ι → «Σ»)) → ((Fin ℓ → R) × (Fin r → R)) × (ι → «Σ») → Prop :=
  fun (x, y) (w, y') ↦ δᵣ(y, y') ≤ δ ∧ R_C_sl Enc_C sl (x, y') w

/-
he protocol has RBR knowledge soundness with relaxation ˜Rδ1
Cin,1,sl0 , errors ϵ1∥ · · · ∥ϵn−1∥ϵbase defined below, and total extraction time

1. so I guess we need the error function(s)?
-/

section

open scoped RightActions

/--
I guess I have to write this?????????? (TODO: Check I am not tripping.)

Can't even Π because no commutativity...
-/
def eval {n d : ℕ} (P : (Fin n → Fin d) → M) (τ : Fin n → R) : M :=
  ∑ e, P e <• (List.finRange n |>.map (fun j ↦ τ j ^ (e j : ℕ)) |>.prod)

/--
Definition 3.7.
-/
noncomputable def ϵ_pil (M : Type) [AddCommMonoid M] [Module Rᵐᵒᵖ M]
                        (C : Set R) [SampleableType C] (n d : ℕ) : ℝ≥0∞ :=
  ⨆ (p : (Fin n → Fin d) → M) (_ : p ≠ 0),
    Pr{let τ ←$ᵗ (Fin n → C)}[eval p (fun j ↦ (τ j : R)) = 0]

/--
Definition 3.19. - I simply fix the PG here to `γ ↦ (1, γ)` (I chose arbitrarily, because:
'hese two have the same error,...'), because 10.2. doesn't even bother to fill it in anyway.
-/
noncomputable def ϵ_mca [Fintype ι] (Ch : Set R) [SampleableType Ch] (C : Set (ι → M))
                        (δ : ℝ) : ℝ≥0∞ :=
  ⨆ f : Fin 2 → ι → M,
    Pr{let γ ←$ᵗ Ch}[
      ∃ S : Finset ι,
        (1 - δ) * Fintype.card ι ≤ S.card ∧
        (∃ u ∈ C, ∀ x ∈ S, f 0 x + f 1 x <• (γ : R) = u x) ∧
        (∃ i, ∀ u ∈ C, ∃ x ∈ S, f i x ≠ u x)
    ]

/--
Definition 3.16.
-/
abbrev ic (C : Set (ι → M)) (κ : Type) : Set (ι → κ → M) :=
  Code.interleavedCodeSet C

section

/--
Definition 3.17.
-/
scoped notation "Λ(" C ", " δ ")" => Code.Lambda C δ

/-
error terms from page 74
-/

variable [Fintype ι]
         {ι' : Type} [Fintype ι']
         {k' : ℕ}

variable (Ch : Set R) [SampleableType Ch]

noncomputable def ϵᵢ₁ (C : Set (ι → M)) (k : ℕ) (δ : ℝ) : ℝ≥0∞ :=
  Λ(ic C (BHypercube k), δ) * ϵ_pil M Ch 1 2

noncomputable def ϵᵢ₂ (C : Set (ι → M)) (k dₛ : ℕ) (δ : ℝ) (j : Fin k) : ℝ≥0∞ :=
  ϵ_mca Ch
    (ic C (BHypercube (k - (j + 1)))) δ +
    Λ(ic C (BHypercube (k - j)), δ) * ϵ_pil M Ch 1 dₛ

/-
Everything `<_>'` is in `ᵢ₊₁`.
-/

noncomputable def ϵᵢ₃
  (C_in' : Set (ι' → BHypercube k' → M)) (δ' : ℝ) (ε_ood : ℝ≥0∞) : ℝ≥0∞ :=
  (Λ(C_in', δ') ^ 2 / 2) * ε_ood

noncomputable def ϵᵢ₄
  (C_in' : Set (ι' → BHypercube k' → M)) (t : ℕ) (δ δ' : ℝ) (ε_zero : ℝ≥0∞) : ℝ≥0∞ :=
  ENNReal.ofReal ((1 - δ) ^ t) + Λ(C_in', δ') * ε_zero

noncomputable def ϵ_base₁ (C : Set (ι → M)) (δ : ℝ) : ℝ≥0∞ :=
  ϵ_mca Ch C δ + Λ(ic C (BHypercube 1), δ) * ϵ_pil M Ch 1 2

noncomputable def ϵ_base₂ (t : ℕ) (δ : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal ((1 - δ) ^ t)

end

end

end

end

end

end Zook

end Whir
