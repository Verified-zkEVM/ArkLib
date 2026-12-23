module

public import ArkLib.Data.CodingTheory.Basic.LinearCode
public import ArkLib.Data.CodingTheory.InterleavedCode
public import ArkLib.Data.CodingTheory.ListDecodability
public import ArkLib.Data.Probability.Instances

/-! # ZOOK: definitions

The definitions of [CFW26] behind the statement of Theorem 10.2 and the zero-knowledge sumcheck of
Section 6: additive codes and their encodings, succinct linear forms, zero-evaders, interleaved
encodings and folds, the mask polynomial and the sum `Ψ` of its form, the relations `R_C_sl` and
`R_tilde_C_sl`, and the error terms.

## Correspondence with [CFW26]

* `RSigmaAdditiveCode`: Definitions 3.12 and 3.13, with the code as its image, a submodule.
* `Enc_C`: the encoding of Definition 3.21, a linear equivalence onto the code, without the
  zero-knowledge condition. Its messages and randomness have the four blocks of Theorem 10.2.
* `SuccinctLinearForm`: Definition 5.1.
* `IsZeroEvaderR`: Definition 3.5.
* `IsZeroEvaderM`: Definition 3.6. The product `vᵀ · ze(ρ)` is `ᵥ⋆`, which takes the vector on the
  left.
* `interleavedEncoding`: Definition 3.31, the case `K = 2^k` of Claim 3.24. The block length `m` is
  `|ι|`.
* `fold`: Definition 3.32. The proof of Lemma 6.6 writes `f^{(j)}` for `Fold(f, γ^{(j)})`.
* `fixing`: Definition 5.6, in its extension to the widths `2^i · ℓ`. Definition 5.6 applies `Fold`
  to a row and writes the sum out. Here the row is read as an interleaved word with positions
  `Fin ℓ` and `i` variables, and `fold` fixes all of them. The blocks of the row are in the binary
  order (`binaryOrder`) of Definitions 2.6 and 3.31.
* `p`, `Mask`, `s_hat`, `pow_e`, `U`, `slᵤ`: Definition 6.1.
* `s_b`: Construction 6.4.
* `interleavedEncoding'`: the rows `Enc_C(f_b, (s_b, r_b))` of the interleaved encoding in
  Construction 6.4, with the main and auxiliary blocks of Theorem 10.2. Every row has its own mask,
  as for the witnesses in the proof of Lemma 6.6. Construction 6.4 takes the masks of the rows from
  one mask `σ` (`s_b`).
* `R_C_sl`, `R_tilde_C_sl`: Definition 5.7.
* `Ψ`: the proof of Lemma 6.6.
* `ϵ_pil`: Definition 3.7.
* `ϵ_mca`: Definition 3.19, for the function `PG : γ ↦ (1, γ)`. Theorem 10.2 does not name the
  function, and the function `γ ↦ (1 - γ, γ)` has the same error.
* `ic`: Definition 3.16.
* `Λ(C, δ)`: Definition 3.17.

## References

* [Chiesa, A., Fenzi, G., and Weissenberg, G., *Zero-Knowledge IOPPs for Constrained
    Interleaved Codes*][CFW26]
-/

@[expose] public section

namespace Whir

namespace Zook

open scoped ENNReal
open scoped RightActions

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

/-- An `(R, Σ)`-additive code with positions `ι`: a submodule of the words `ι → Σ`, where `Σ` is a
right `R`-module. -/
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


/-
The paper hates us and shuffles interpretations back and forth.
-/

def equivAppend (R : Type) (ℓ a p r : ℕ) :
  MessageWithRandomness R ℓ a p r ≃ (Fin (ℓ + a) → R) × (Fin (p + r) → R) :=
  (equivProd R ℓ a p r).trans ((Fin.appendEquiv ℓ a).prodCongr (Fin.appendEquiv p r))

end

/-- An encoding of the additive code `C`: an `R`-linear equivalence from the messages with
randomness onto the code. -/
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

/-- A succinct linear form: a map from a state to a `t × ℓ` matrix over `M`. -/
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

section

/-
Section 3.2.
-/

variable [Semiring R] [AddCommMonoid M] [Module Rᵐᵒᵖ M]

def innerProd [Fintype Col] (w : Col → M) (v : Col → R) : M :=
  ∑ i, w i <• v i

scoped notation "⟪" w ", " v "⟫" => innerProd w v

def lcMatVec [Fintype Col] (W : Matrix Row Col M) (vec : Col → R) : Row → M :=
  fun j ↦ ⟪W j, vec⟫

scoped infixl:73 " ⋆ᵥ " => lcMatVec

/-- A zero-evader over `R` with error `ε`: for every nonzero vector `v` over `R`, the matrix of a
uniform sample `ρ` maps `v` to `0` with probability at most `ε`. -/
def IsZeroEvaderR (R : Type) [Semiring R] [Module Rᵐᵒᵖ M] [SampleableType D]
                  (ze : D → Matrix (Fin t) (Fin ℓ) M) (ε : ℝ≥0∞) : Prop :=
  ∀ v : Fin ℓ → R, v ≠ 0 → Pr{let ρ ←$ᵗ D}[ze ρ ⋆ᵥ v = 0] ≤ ε

def lcVecMat [Fintype Row] (vec : Row → M) (Z : Matrix Row Col R) : Col → M :=
  Fintype.linearCombination Rᵐᵒᵖ vec ∘ Function.swap (Z.map MulOpposite.op)

scoped infixl:73 " ᵥ⋆ " => lcVecMat

/-- A zero-evader over `M` with error `ε`: for every nonzero vector `v` over `M`, the product
`v ᵥ⋆ ze ρ` of the row vector `v` with the matrix of a uniform sample `ρ` is `0` with probability at
most `ε`. -/
def IsZeroEvaderM (M : Type) [AddCommMonoid M] [Module Rᵐᵒᵖ M] [SampleableType D]
                  (ze : D → Matrix (Fin ℓ) (Fin t) R) (ε : ℝ≥0∞) : Prop :=
  ∀ v : Fin ℓ → M, v ≠ 0 → Pr{let ρ ←$ᵗ D}[v ᵥ⋆ ze ρ = 0] ≤ ε

end

/-
Let Cin,i := C≡2ki
i for i ∈ [n], with the interleaved encodings, whose randomness is interpreted as in

So we need:
- interleaved encodings
-/

abbrev BHypercube (k : ℕ) : Type := Fin k → Fin 2

scoped instance [NatCast R] : Coe (BHypercube k) (Fin k → R) := ⟨fun b x ↦ b x⟩

abbrev InterleavedWord (ι «Σ» : Type) (k : ℕ) : Type := ι → BHypercube k → «Σ»

abbrev Encoding (R : Type) (ℓ r : ℕ) (ι «Σ» : Type) : Type := (Fin ℓ → R) × (Fin r → R) → ι → «Σ»

abbrev Rows (R : Type) (k n : ℕ) : Type := BHypercube k → Fin n → R

/-- The `2^k`-interleaved encoding: row `b` of the word is the encoding of row `b` of the message
with row `b` of the randomness. The rows are indexed by `{0,1}^k`, so no order of the rows is
chosen. -/
def interleavedEncoding (Enc_C : Encoding R ℓ r ι «Σ»)
                        (rows : Rows R k ℓ)
                        (rand : Rows R k r) :
                        InterleavedWord ι «Σ» k :=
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

section

/-
In order to avoid making `Fin (j + (k - j))`s and other silly dependent types,
we instead use `k` for `k - j` and then we _add_ instead of subtract, which has better definitional
behaviour. (see e.g. `Ψ`).
-/

variable [Ring R]

/--
Oh my god why did they hide this?

- NB bigops want commutatuve, we technically don't need to
-/
def eq {n : ℕ} (X Y : Fin n → R) : R :=
  (List.ofFn fun i ↦ X i * Y i + (1 - X i) * (1 - Y i)).prod

/-- The interleaved fold of `f` at `γ`, which fixes the first `i` interleaving variables:
`Fold(f, γ)(z)(c) = ∑_{b ∈ {0,1}^i} f(z)(b, c) · eq(b, γ)`. -/
def fold [AddCommMonoid «Σ»] [Module Rᵐᵒᵖ «Σ»]
  (i : ℕ) (f : InterleavedWord ι «Σ» (i + k)) (γ : Fin i → R) : InterleavedWord ι «Σ» k :=
  fun z c ↦ ∑ b : BHypercube i, f z (Fin.append b c) <• eq (b : Fin i → R) γ

/-- The `i`-fixing linear form `⊙[i] sl`: at `(st, γ)`, every row of `sl st`, read as `2^i` blocks
of length `ℓ` in binary order, is folded at `γ`. -/
def fixing [AddCommMonoid M] [Module Rᵐᵒᵖ M]
  (i : ℕ) (sl : ⟨M{t × 2 ^ i * ℓ}|(St)) : ⟨M{t × ℓ}|(St × (Fin i → R)) :=
  fun (st, γ) ↦
    letI V := sl st
    Matrix.of fun j c ↦
      letI v : InterleavedWord (Fin ℓ) M i :=
        fun c b ↦ V j (finProdFinEquiv (binaryOrder i b, c))
      letI v' : InterleavedWord (Fin ℓ) M 0 :=
        fold i v γ
      v' c Fin.elim0

@[inherit_doc]
scoped notation:max "⊙[" i "] " sl:max => fixing i sl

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

abbrev p (dₘ dₛ : ℕ) : ℕ := dₘ * (dₛ - 1)

abbrev Mask (R : Type) (k dₘ dₛ : ℕ) : Type := Fin (k + 1) → Fin (p dₘ dₛ) → R

/--
- NB. we can't bigop prod here because I don't want to overspecialise to commutativity.
-/
def s_hat (σ : Mask R k dₘ dₛ) (X : Fin k → R) : Fin (p dₘ dₛ) → R :=
  fun ue ↦ ∑ i, σ i ue * (List.finRange k |>.filter (fun j ↦ i.val ≤ j.val) |>.map X |>.prod)

def pow_e (e : ℕ) (X : Fin k → R) : R :=
  if e = 0 then 1 else ∑ j, X j ^ e

def U (σ : Mask R k dₘ dₛ) (m : Fin dₘ → M) (X : Fin k → R) : M :=
  ∑ u, m u <• ∑ e, s_hat σ X (finProdFinEquiv (u, e)) * pow_e e X

def slᵤ (k dₘ dₛ : ℕ) : ⟨M{p dₘ dₛ}|((Fin k → R) × (Fin dₘ → M)) :=
  fun (γ, m) ↦ Matrix.of fun _ ue ↦
    let (u, e) := finProdFinEquiv.symm ue
    m u <• pow_e e γ

end MaskPolynomial

/-- The mask of row `b` of the interleaved code: the values at `b` of the polynomials `ŝ` of the
mask `σ`. -/
def s_b (σ : Mask R k dₘ dₛ) (b : BHypercube k) : Fin (p dₘ dₛ) → R :=
  s_hat σ b

/-- The interleaved encoding of an encoding whose messages have a main and an auxiliary block and
whose randomness has a mask and a seed: row `b` is the encoding of
`(main b, aux b, s b, seed b)`. -/
def interleavedEncoding' {a : ℕ}
                         (Enc_C : MessageWithRandomness R ℓ a (p dₘ dₛ) r → ι → «Σ»)
                         (main : Rows R k ℓ)
                         (aux : Rows R k a)
                         (s : Rows R k (p dₘ dₛ))
                         (seed : Rows R k r) :
                         InterleavedWord ι «Σ» k :=
  interleavedEncoding
    (Enc_C ∘ (equivAppend R ℓ a (p dₘ dₛ) r).symm)
    (fun b ↦ Fin.append (main b) (aux b))
    (fun b ↦ Fin.append (s b) (seed b))

section

/-
Definition(s) 5.7.
-/

def R_C_sl (Enc_C : Encoding R ℓ r ι «Σ»)
           (sl : ⟨M{ℓ}|(St))
           (μ : M)
           (st : St)
           (y : ι → «Σ»)
           (f : Fin ℓ → R)
           (rand : Fin r → R) : Prop :=
  y = Enc_C (f, rand) ∧ ⟪sl st 0, f⟫ = μ

/--
1. statement (M × St)
2. oracle (ι → «Σ»)
3. witness ((Fin ℓ → R) × (Fin r → R)) × (ι → «Σ»)
-/
def R_tilde_C_sl [Fintype ι] [Nonempty ι] [DecidableEq «Σ»]
                 (Enc_C : Encoding R ℓ r ι «Σ»)
                 (sl : ⟨M{ℓ}|(St))
                 (δ : ℝ)
                 (μ : M)
                 (st : St)
                 (y : ι → «Σ»)
                 (f : Fin ℓ → R)
                 (rand : Fin r → R)
                 (ybar : ι → «Σ») : Prop :=
  δᵣ(y, ybar) ≤ δ ∧ R_C_sl Enc_C sl μ st ybar f rand

/-- The sum `Ψ_j(γ, v) = ∑_{b ∈ {0,1}^k} ⟨slᵤ((γ, b), m), v_b⟩` of the mask form over the rows `v_b`
of a table of masks, after `j` challenges `γ`. -/
def Ψ (j : ℕ) (m : Fin dₘ → M) (γ : Fin j → R) (v : Rows R k (p dₘ dₛ)) : M :=
  ∑ b : BHypercube k, ⟪slᵤ (j + k) dₘ dₛ (Fin.append γ b, m) 0, v b⟫

/-
he protocol has RBR knowledge soundness with relaxation ˜Rδ1
Cin,1,sl0 , errors ϵ1∥ · · · ∥ϵn−1∥ϵbase defined below, and total extraction time

1. so I guess we need the error function(s)?
-/

section

/--
I guess I have to write this?????????? (TODO: Check I am not tripping.)

Can't even Π because no commutativity...
-/
def eval {n d : ℕ} (P : (Fin n → Fin d) → M) (τ : Fin n → R) : M :=
  ∑ e, P e <• (List.finRange n |>.map (fun j ↦ τ j ^ (e j : ℕ)) |>.prod)

/-- The polynomial-identity error of `C` over `M`: the supremum, over the nonzero polynomials over
`M` in `n` variables of degree below `d` in each, of the probability that the polynomial vanishes at
a uniform point of `Cⁿ`. -/
noncomputable def ϵ_pil (M : Type) [AddCommMonoid M] [Module Rᵐᵒᵖ M]
                        (C : Set R) [SampleableType C] (n d : ℕ) : ℝ≥0∞ :=
  ⨆ (p : (Fin n → Fin d) → M) (_ : p ≠ 0),
    Pr{let τ ←$ᵗ (Fin n → C)}[eval p (fun j ↦ (τ j : R)) = 0]

/-- The mutual correlated agreement error of the code `C` at distance `δ`, for the combinations
`f₀ + f₁ · γ` with `γ` uniform in `Ch`. It is the supremum, over the pairs `(f₀, f₁)`, of the
probability that the combination agrees with a codeword on a set of at least `(1 - δ) · |ι|`
positions on which `f₀` or `f₁` agrees with no codeword. -/
noncomputable def ϵ_mca [Fintype ι] (Ch : Set R) [SampleableType Ch] (C : Set (ι → M))
                        (δ : ℝ) : ℝ≥0∞ :=
  ⨆ f : Fin 2 → ι → M,
    Pr{let γ ←$ᵗ Ch}[
      ∃ S : Finset ι,
        (1 - δ) * Fintype.card ι ≤ S.card ∧
        (∃ u ∈ C, ∀ x ∈ S, f 0 x + f 1 x <• (γ : R) = u x) ∧
        (∃ i, ∀ u ∈ C, ∃ x ∈ S, f i x ≠ u x)
    ]

/-- The interleaved code of `C` with rows indexed by `κ`: the words all of whose rows are codewords
of `C`. -/
abbrev ic (C : Set (ι → M)) (κ : Type) : Set (ι → κ → M) :=
  Code.interleavedCodeSet C

section

/-- The worst-case list size `Λ(C, δ)` of the code `C`: the supremum, over the words, of the number
of codewords of `C` within relative Hamming distance `δ`. -/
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
  (C_in' : Set (InterleavedWord ι' M k')) (δ' : ℝ) (ε_ood : ℝ≥0∞) : ℝ≥0∞ :=
  (Λ(C_in', δ') ^ 2 / 2) * ε_ood

noncomputable def ϵᵢ₄
  (C_in' : Set (InterleavedWord ι' M k')) (t : ℕ) (δ δ' : ℝ) (ε_zero : ℝ≥0∞) : ℝ≥0∞ :=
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
