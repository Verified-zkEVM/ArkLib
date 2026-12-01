/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import Mathlib.Basic.Logic.Basic

/-!
# Casting along an equality of dependent pairs

`sigmaCast F h` transports a value of a two-index family `F a b` along an equality `h` of index
pairs `⟨a, b⟩ : (a : A) × B a`. Such equalities arise when a dependent index is recomputed in a
form that is only propositionally equal to the original, for example the split of an appended
transcript.

## Main definitions

* `sigmaCast`: the transport.

## Main statements

* `sigmaCast_rfl`: along `rfl`, the transport is the identity.
* `sigmaCast_heq`, `option_map_sigmaCast_heq`: a transported value, or optional value, is
  heterogeneously equal to the original.
* `sigmaCast_prod`: transporting a pair transports each component.
-/

@[expose] public section

/-- Transport a value of a two-index family along an equality of index pairs. -/
def sigmaCast {A : Type _} {B : A → Type _} (F : (a : A) → B a → Type _)
    {x y : (a : A) × B a} (h : x = y) (v : F x.1 x.2) : F y.1 y.2 :=
  cast (congrArg (fun z => F z.1 z.2) h) v

/-- Along a reflexive equation, `sigmaCast` is the identity. -/
@[simp] theorem sigmaCast_rfl {A : Type _} {B : A → Type _} (F : (a : A) → B a → Type _)
    (x : (a : A) × B a) (v : F x.1 x.2) : sigmaCast F rfl v = v := rfl

/-- A transported value is heterogeneously equal to the original value. -/
theorem sigmaCast_heq {A : Type _} {B : A → Type _} (F : (a : A) → B a → Type _)
    {x y : (a : A) × B a} (h : x = y) (v : F x.1 x.2) : HEq (sigmaCast F h v) v := by
  subst h
  rfl

/-- Transporting an optional value is heterogeneously equal to the original value. -/
theorem option_map_sigmaCast_heq {A : Type _} {B : A → Type _} (F : (a : A) → B a → Type _)
    {x y : (a : A) × B a} (h : x = y) (v : Option (F x.1 x.2)) :
    HEq (v.map (sigmaCast F h)) v := by
  subst h
  cases v <;> rfl

/-- Casting a pair along an equality of indices casts each component. -/
theorem sigmaCast_prod {A : Type _} {B : A → Type _} (F G : (a : A) → B a → Type _)
    {x y : (a : A) × B a} (h : x = y) (a : F x.1 x.2) (b : G x.1 x.2) :
    sigmaCast (fun a b => F a b × G a b) h (a, b) = (sigmaCast F h a, sigmaCast G h b) := by
  subst h
  rfl
