module

public import ArkLib.Data.CodingTheory.Basic.LinearCode

@[expose] public section

namespace Whir

namespace Zook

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
abbrev RSigmaAdditiveCode (ι R «Σ» : Type) [Semiring R] [AddCommMonoid «Σ»] [Module R «Σ»] :=
  ModuleCode ι R «Σ»

section

variable {R : Type} {ι : Type} {«Σ» : Type}
         [Semiring R] [AddCommMonoid «Σ»] [Module R «Σ»]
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
  Module R (MessageWithRandomness R ℓ a p r) :=
    AddEquiv.module R {equivProd R ℓ a p r with map_add' := fun _ _ ↦ rfl}

end

/--
Re 2.
- 'injective R-module homomorphism... with (computable) inverse'
-/
abbrev Enc_C (ℓ a p r : ℕ) (C : RSigmaAdditiveCode ι R «Σ») :=
  MessageWithRandomness R ℓ a p r ≃ₗ[R] C

end

end

end Zook

end Whir
