/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/

import ArkLib.Interactive.Oracle.Verifier
import ArkLib.Relation.OracleBundle
import ArkLib.ProofSystem.ToyProblem.Protocol

/-!
# Derived oracles as oracle maps

A derived scalar oracle combines two source queries. Composing it with a map that also reads a
separate suffix oracle keeps both source routes and the suffix answer. Reindexing an indexed
bundle does not identify independently supplied data.
-/

open Interactive Interaction OracleComp OracleSpec

namespace Interactive.DerivedOraclesTests

section ToyProblem

variable {ι F A : Type} [Field F] [AddCommGroup A] [Module F A]

/-- The derived output oracle of the toy protocol's Construction 6.9: the combined word
`f₀ + γ • f₁`, an oracle map over the two input words. -/
abbrev toyMap (γ : F) :
    OracleMap (ToyProblem.Spec.codewordPairSlot ι A).bundle
      (ToyProblem.SimplifiedIOR.combinedSlot ι A).bundle :=
  ToyProblem.SimplifiedIOR.combinedWord γ

-- Virtual V1, restated: the old-layer `outputSimulation` becomes the native oracle map
-- `combinedWord`. Arbitrary pure handlers remain arbitrary, and no materialized input data is
-- assumed: a query at `x` reads both input words at `x` through the handler.
/-- Under every pure handler of the input words, the query at `x` returns
`impl (0, x) + γ • impl (1, x)`. -/
example (γ : F)
    (impl : QueryImpl (ToyProblem.Spec.codewordPairSlot ι A).bundle.spec Id) (x : ι) :
    (simulateQ impl ((toyMap (ι := ι) (A := A) γ).impl x) : A) =
      (show A from impl (0, x)) + γ • (show A from impl (1, x)) :=
  rfl

/-- Answering the input queries from the data `w` agrees with the materialized combined word:
both give `w 0 x + γ • w 1 x`. -/
example (γ : F) (w : ∀ i, ToyProblem.Spec.OracleStatement ι A i) (x : ι) :
    simulateQ ((ToyProblem.Spec.codewordPairSlot ι A).bundle.answer w)
        ((toyMap (ι := ι) (A := A) γ).impl x) = w 0 x + γ • w 1 x :=
  (toyMap γ).law w x

/-- Wrapping the query program of `combinedWord` with `OracleMap.ofImpl` over arbitrary pure
handlers gives a map whose output handler answers `x` with `impl (0, x) + γ • impl (1, x)`. -/
example (γ : F)
    (impl : QueryImpl (ToyProblem.Spec.codewordPairSlot ι A).bundle.spec Id) (x : ι) :
    ((OracleBundle.ofSpec (ToyProblem.SimplifiedIOR.combinedSlot ι A).bundle.spec).answer
        ((OracleMap.ofImpl
          (OracleBundle.ofSpec (ToyProblem.Spec.codewordPairSlot ι A).bundle.spec)
          (ToyProblem.SimplifiedIOR.combinedSlot ι A).bundle.spec
          (toyMap (ι := ι) (A := A) γ).impl).f impl) x : A) =
      (show A from impl (0, x)) + γ • (show A from impl (1, x)) :=
  rfl

end ToyProblem

/-- A scalar oracle whose only query reveals its natural-number data. -/
abbrev scalarSlot (_ : Unit) : OracleBundle := OracleBundle.of Nat OracleInterface.instDefault

/-- A scalar source oracle at each Boolean index. -/
abbrev sourceSlot (_ : Bool) : OracleBundle := OracleBundle.of Nat OracleInterface.instDefault

/-- The scalar oracle of the suffix. -/
abbrev suffixSlot (_ : Unit) : OracleBundle := OracleBundle.of Nat OracleInterface.instDefault

/-- One scalar oracle. -/
def scalarFamily : OracleBundle := OracleBundle.indexed scalarSlot

/-- Two scalar source oracles. -/
def source : OracleBundle := OracleBundle.indexed sourceSlot

/-- The separate suffix oracle. -/
def suffix : OracleBundle := OracleBundle.indexed suffixSlot

/-- Both source queries matter, with different coefficients. -/
def weightedQueries : OracleMap source scalarFamily where
  f x _ := 2 * x false + x true
  impl.toFun _ := do
    let x : Nat ← liftM (source.spec.query ⟨false, ()⟩)
    let y : Nat ← liftM (source.spec.query ⟨true, ()⟩)
    pure (2 * x + y)
  law _ _ := rfl

/-- The downstream map consumes the derived scalar and the suffix oracle. -/
def withSuffix : OracleMap
    (scalarFamily.sum (OracleBundle.indexed (suffixSlot ∘ id)))
    scalarFamily where
  f x _ := 10 * (show Nat from x.1 ()) + (show Nat from x.2 ())
  impl.toFun _ := do
    let x : Nat ← liftM ((scalarFamily.sum
      (OracleBundle.indexed (suffixSlot ∘ id))).spec.query (.inl ⟨(), ()⟩))
    let y : Nat ← liftM ((scalarFamily.sum
      (OracleBundle.indexed (suffixSlot ∘ id))).spec.query (.inr ⟨(), ()⟩))
    pure (10 * x + y)
  law _ _ := rfl

/-- Substitute the derived scalar, and pass the suffix oracle through unchanged. -/
def substituted :
    OracleMap (source.sum suffix) scalarFamily :=
  withSuffix.comp (weightedQueries.par (OracleMap.reindex suffixSlot id))

/-- Source oracle `false` holds 3, oracle `true` holds 7, and the suffix holds 5. -/
def data : (source.sum suffix).Data :=
  (fun bit => if bit then 7 else 3, fun _ => 5)

-- Virtual V2, restated: the old-layer `substWithSuffix` becomes `OracleMap.comp` with
-- `OracleMap.par` of the derived map and the identity reindexing of the suffix; the map also
-- supplies the materialized data. Both the simulated query and the data give
-- `10 * (2 * 3 + 7) + 5 = 135`. Not weaker.
example :
    simulateQ ((source.sum suffix).answer data)
      (substituted.impl ⟨(), ()⟩) = (135 : Nat) := rfl

example : substituted.f data () = 135 := rfl

-- Virtual V3, restated: reindexing is the indexed bundle of the renamed slots, and the bundle's
-- `answer` reads its data.
/-- Reindexing oracle slots does not identify independently supplied data. -/
example :
    let repeated := OracleBundle.indexed (scalarSlot ∘ fun _ : Bool => ())
    let behavior := repeated.answer (fun bit => (if bit then 7 else 3 : Nat))
    (behavior ⟨false, ()⟩, behavior ⟨true, ()⟩) = ((3 : Nat), (7 : Nat)) := rfl

end Interactive.DerivedOraclesTests
