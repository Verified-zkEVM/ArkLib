/-
Copyright (c) 2027 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks, Quang Dao
-/
module

public import ArkLib.Interactive.Choreo.Notation
public import ArkLib.Interactive.Choreo.Projection
public import ArkLib.ProofSystem.ToyProblem.Relations

/-!
# The toy-problem protocols of [ABF26] §6 as `protocol` scripts

This module writes Constructions 6.2 and 6.9 of [ABF26] as oracle scripts in the `protocol`
notation. Both take the statement `(v, μ₁, μ₂)` and the two input words `f₀, f₁ : ι → A`, held as
one oracle `Fin 2 → ι → A` and queried pointwise. The prover's witness is the pair of messages
`M₀, M₁ : Fin k → F`.

* **Construction 6.2** (`Spec.combineAndSpotCheck encode`). The verifier sends `γ : F`. The
  prover sends the combined message `g = M₀ + γ M₁` in the clear. The verifier sends `t` positions
  `xs : Fin t → ι`, reads both words at each position, and checks the linear constraint
  `⟨g, v⟩ = μ₁ + γ μ₂` and the spot checks `encode g (xs j) = f₀ (xs j) + γ f₁ (xs j)`:

  ```
  protocol
    input stmt, oracles f, witness M
    verifier sends challenge γ : F
    prover sends g : Fin k → F := fun j => M 0 j + γ * M 1 j
    verifier sends challenge xs : Fin t → ι
    verifier queries a j : A := f (0, xs j) for j < t
    verifier queries b j : A := f (1, xs j) for j < t
    verifier checks "linear constraint" : ∑ j, g j * stmt.1 j = stmt.2.1 + γ * stmt.2.2
    verifier checks "spot check" : ∀ j, encode g (xs j) = a j + γ • b j
    output (), witness ()
  ```

* **Construction 6.9** (`SimplifiedIOR.combinationRound`). The verifier sends `γ : F` and the
  round outputs the claim `(v, μ₁ + γ μ₂)` about the combined word `f₀ + γ f₁`. The combined word
  is a virtual oracle: a query to it at `x` queries both input words at `x`
  (`SimplifiedIOR.combinedWord`). The witness becomes `M₀ + γ M₁`:

  ```
  protocol
    input stmt, oracles f, witness M
    verifier sends challenge γ : F
    output (stmt.1, stmt.2.1 + γ * stmt.2.2), oracles (combinedWord γ).comp f,
      witness fun j => M 0 j + γ * M 1 j
  ```

## Main definitions

* `ToyProblem.Spec.codewordPairSlot`: the oracle slot of the two input words.
* `ToyProblem.Spec.toyProtocolSpec`, `ToyProblem.Spec.combineAndSpotCheck`: Construction 6.2.
* `ToyProblem.Spec.oracleProver`, `ToyProblem.Spec.oracleVerifier`,
  `ToyProblem.Spec.oracleReduction`: its projections.
* `ToyProblem.SimplifiedIOR.combinedSlot`, `ToyProblem.SimplifiedIOR.combinedWord`: the virtual
  combined word.
* `ToyProblem.SimplifiedIOR.combinationProtocolSpec`,
  `ToyProblem.SimplifiedIOR.combinationRound`: Construction 6.9, with its projections
  `ToyProblem.SimplifiedIOR.oracleProver`, `ToyProblem.SimplifiedIOR.oracleVerifier` and
  `ToyProblem.SimplifiedIOR.oracleReduction`.
* `ToyProblem.SimplifiedIOR.derivedOutput`: the statement and word that Construction 6.9
  outputs.

## Main statements

* `ToyProblem.Spec.eval_combineAndSpotCheck`: Construction 6.2 makes the two checks of
  `Spec.Accepts` and outputs `()`.
* `ToyProblem.Spec.decisionOn_combineAndSpotCheck`: its verifier accepts exactly when
  `Spec.Accepts` holds.
* `ToyProblem.SimplifiedIOR.eval_combineQuery`: the combined word answers with
  `f₀ x + γ f₁ x`.
* `ToyProblem.SimplifiedIOR.eval_combinationRound`,
  `ToyProblem.SimplifiedIOR.decisionOn_combinationRound`: Construction 6.9 makes no checks and
  outputs `derivedOutput`.

## Implementation notes

* **The two words are one oracle.** The input oracle of both constructions is the family
  `∀ i : Fin 2, OracleStatement ι A i`, queried at `(i, x)`. This keeps the statement and relation
  types of `Relations.lean`, which the implementations in `Impl/` and the external leaderboard
  use.
* **One check per kind.** Construction 6.2 makes two named checks, the linear constraint and the
  conjunction of the `t` spot checks. Their conjunction is `Spec.Accepts`, the decision predicate
  shared with the completeness and soundness proofs.
* **The combined word is virtual.** `SimplifiedIOR.combinedWord γ` is an `OracleMap` from the two
  input words to one word. Its data map gives the word `x ↦ f₀ x + γ • f₁ x`, and a query at `x`
  makes the two queries `(0, x)` and `(1, x)` (`SimplifiedIOR.combineQuery`). Batched FRI builds
  its combined word the same way.

## References

* [Arnon, G., Boneh, D., and Fenzi, G., *Open Problems in List Decoding and Correlated
  Agreement*][ABF26], Constructions 6.2 and 6.9.
-/

@[expose] public section

namespace ToyProblem

open Interactive Interactive.Choreo OracleComp
open scoped Interactive.Choreo.ProtocolNotation

namespace Spec

variable {ι F A : Type} [Field F] [AddCommGroup A] [Module F A]

variable (ι A) in
/-- **The query interface of the two input words.** The data is the family
`f : ∀ i : Fin 2, ι → A`, and the query `(i, x)` asks for `f i x`. -/
@[reducible]
def codewordPairInterface : OracleInterface (∀ i, OracleStatement ι A i) where
  Query := Fin 2 × ι
  spec := (Fin 2 × ι) →ₒ A
  answer f q := f q.1 q.2

variable (ι A) in
/-- **The oracle slot of the two input words** `f₀, f₁ : ι → A` of Constructions 6.2 and 6.9,
queried pointwise through `codewordPairInterface`. -/
@[reducible]
def codewordPairSlot : OracleSlot :=
  ⟨∀ i, OracleStatement ι A i, codewordPairInterface ι A⟩

variable (ι F) in
/-- **The protocol of Construction 6.2**: the challenge `γ : F`, the prover's message
`g : Fin k → F` in the clear, and the challenge `xs : Fin t → ι` of the spot-check positions. -/
abbrev toyProtocolSpec (k t : ℕ) : OracleProtocolSpec :=
  .challenge F (.message (Fin k → F) fun _ => .challenge (Fin t → ι) .done)

variable [DecidableEq F] [DecidableEq A] (k t : ℕ)

/-- **Construction 6.2**, with the encoding `encode`. On the statement
`(v, μ₁, μ₂)`, the input words `f` and the messages `M`:

1. The verifier sends `γ : F`.
2. The prover sends the combined message `g = M₀ + γ M₁`.
3. The verifier sends the positions `xs : Fin t → ι` and reads `f₀` and `f₁` at each of them.
4. The verifier checks the linear constraint `⟨g, v⟩ = μ₁ + γ μ₂` and the spot checks
   `encode g (xs j) = f₀ (xs j) + γ • f₁ (xs j)` for every `j`.

The output statement, the output witness and the output oracles are empty. The two checks
together are `Accepts` (`decisionOn_combineAndSpotCheck`).

**Query schedule.** The verifier reads all `2t` symbols before it checks anything: first `f₀` at
every position of `xs`, then `f₁` at every position. The legacy verifier checked the linear
constraint first, then read `f₀ (xs j)` and `f₁ (xs j)` position by position and stopped at the
first failing spot check. The two verifiers make the same decision on every input, but their
query traces differ: on a rejected input the legacy verifier could stop after fewer reads. -/
def combineAndSpotCheck (encode : (Fin k → F) → (ι → A)) :
    OracleScript (Statement (F := F) k) (codewordPairSlot ι A).bundle OutputStatement
      OracleBundle.empty (toyProtocolSpec ι F k t) (Witness (F := F) k) OutputWitness :=
  protocol
    input stmt, oracles f, witness M
    verifier sends challenge γ : F
    prover sends g : Fin k → F := fun j => M 0 j + γ * M 1 j
    verifier sends challenge xs : Fin t → ι
    verifier queries a j : A := f (0, xs j) for j < t
    verifier queries b j : A := f (1, xs j) for j < t
    verifier checks "linear constraint" : ∑ j, g j * stmt.1 j = stmt.2.1 + γ * stmt.2.2
    verifier checks "spot check" : ∀ j, encode g (xs j) = a j + γ • b j
    output (), witness ()

/-- **The honest prover of Construction 6.2.** -/
abbrev oracleProver (encode : (Fin k → F) → (ι → A)) :=
  Choreo.oracleProver (combineAndSpotCheck k t encode)

/-- **The oracle verifier of Construction 6.2.** -/
abbrev oracleVerifier (encode : (Fin k → F) → (ι → A)) :=
  Choreo.oracleVerifier (combineAndSpotCheck k t encode)

/-- **The oracle reduction of Construction 6.2**: `oracleProver` with `oracleVerifier`. -/
abbrev oracleReduction (encode : (Fin k → F) → (ι → A)) :=
  Choreo.oracleReduction (combineAndSpotCheck k t encode)

variable {k t}

/-- On the words `f` and the transcript `(γ, g, xs)`, Construction 6.2 makes two checks: the
linear constraint `⟨g, v⟩ = μ₁ + γ μ₂`, and the spot checks
`encode g (xs j) = f₀ (xs j) + γ • f₁ (xs j)` for every `j`. It outputs `()` with no oracle
data. -/
theorem eval_combineAndSpotCheck (encode : (Fin k → F) → (ι → A)) (stmt : Statement (F := F) k)
    (f : ∀ i, OracleStatement ι A i) (γ : F) (g : Fin k → F) (xs : Fin t → ι) :
    (combineAndSpotCheck k t encode stmt).eval f ⟨γ, ⟨g, ⟨xs, ⟨⟩⟩⟩⟩ =
      ([⟨"linear constraint", decide (∑ j, g j * stmt.1 j = stmt.2.1 + γ * stmt.2.2)⟩,
        ⟨"spot check", decide (∀ j, encode g (xs j) = f 0 (xs j) + γ • f 1 (xs j))⟩],
        (), ()) := by
  simp only [combineAndSpotCheck, Choreo.eval, VerifierComp.eval_monadBind,
    VerifierComp.eval_check, VerifierComp.eval_monadPure]
  rw [VerifierComp.eval_ofFn_of_checks_eq_nil _ _ _ fun _ => rfl,
    VerifierComp.eval_ofFn_of_checks_eq_nil _ _ _ fun _ => rfl]
  rfl

/-- **The decision of Construction 6.2.** On the statement `stmt`, the words `f` and the
transcript `(γ, g, xs)`, the verifier accepts exactly when `Accepts` holds, and then outputs `()`
with no oracle data. -/
theorem decisionOn_combineAndSpotCheck (encode : (Fin k → F) → (ι → A))
    (stmt : Statement (F := F) k) (f : ∀ i, OracleStatement ι A i) (γ : F) (g : Fin k → F)
    (xs : Fin t → ι) :
    (oracleVerifier k t encode).decisionOn (stmt, f) ⟨γ, ⟨g, ⟨xs, ⟨⟩⟩⟩⟩ =
      if Accepts k t encode stmt f γ g xs then some ((), ()) else none := by
  rw [oracleVerifier_decisionOn_eq, eval_combineAndSpotCheck]
  by_cases h : Accepts k t encode stmt f γ g xs
  · obtain ⟨h₁, h₂⟩ := h
    simp [Accepts, h₁, h₂]
  · simp only [Accepts, not_and_or] at h
    rcases h with h | h <;> simp [Accepts, h]

end Spec

namespace SimplifiedIOR

open ToyProblem.Spec (Statement OracleStatement Witness codewordPairSlot)

variable {ι F A : Type} [Field F] [AddCommGroup A] [Module F A]

variable (ι A) in
/-- **The query interface of the combined word.** The data is a family
`w : ∀ i : Fin 1, ι → A` of one word, and the query `x` asks for `w 0 x`. -/
@[reducible]
def combinedInterface : OracleInterface (∀ i, OutputOracleStatement ι A i) where
  Query := ι
  spec := ι →ₒ A
  answer w x := w 0 x

variable (ι A) in
/-- **The oracle slot of the combined word** of Construction 6.9: one word `ι → A`, queried
pointwise through `combinedInterface`. -/
@[reducible]
def combinedSlot : OracleSlot :=
  ⟨∀ i, OutputOracleStatement ι A i, combinedInterface ι A⟩

/-- **A query to the combined word at `x`**: query the two input words at `x` and return
`f₀ x + γ • f₁ x`. It runs over the scope of the input words alone. -/
def combineQuery (γ : F) (x : ι) : VerifierComp (.base (codewordPairSlot ι A).bundle) A := do
  let a : A ← VerifierComp.query (c₀ := .base (codewordPairSlot ι A).bundle)
    (o := codewordPairSlot ι A) (OracleMap.id _) (0, x)
  let b : A ← VerifierComp.query (c₀ := .base (codewordPairSlot ι A).bundle)
    (o := codewordPairSlot ι A) (OracleMap.id _) (1, x)
  pure (a + γ • b)

/-- Under total evaluation, a query to the combined word at `x` makes no checks and returns
`f₀ x + γ • f₁ x`. -/
theorem eval_combineQuery (γ : F) (x : ι) (f : ∀ i, OracleStatement ι A i) :
    (combineQuery γ x).eval (c := .base _) f = ([], f 0 x + γ • f 1 x) :=
  rfl

/-- **The combined word** `f₀ + γ f₁`, as a virtual oracle over the two input words. Its data is
the word `x ↦ f₀ x + γ • f₁ x`. It answers a query at `x` with `combineQuery γ x`, which makes
the two queries `(0, x)` and `(1, x)` to the input words. -/
def combinedWord (γ : F) :
    OracleMap (codewordPairSlot ι A).bundle (combinedSlot ι A).bundle where
  f w := fun _ x => w 0 x + γ • w 1 x
  impl.toFun x := (combineQuery γ x).value (OracleMap.id _)
  law w x := (VerifierComp.simulate_value (c := .base _) _ w _).trans
    (congrArg Prod.snd (eval_combineQuery γ x w))

/-- The data of the combined word is `f₀ + γ • f₁`. -/
@[simp]
theorem combinedWord_f (γ : F) (w : ∀ i, OracleStatement ι A i) (i : Fin 1) (x : ι) :
    (combinedWord γ).f w i x = w 0 x + γ • w 1 x :=
  rfl

variable (F) in
/-- **The protocol of Construction 6.9**: the one challenge `γ : F`. -/
abbrev combinationProtocolSpec : OracleProtocolSpec :=
  OracleProtocolSpec.challenge F OracleProtocolSpec.done

variable (k : ℕ)

/-- **Construction 6.9**, the combination round. On the statement `(v, μ₁, μ₂)`, the
input words `f` and the messages `M`, the verifier sends `γ : F`. The round outputs the claim
`(v, μ₁ + γ μ₂)` about the combined word `f₀ + γ f₁`, a virtual oracle over the input words
(`combinedWord γ`), and the prover's witness becomes `M₀ + γ M₁`. The round makes no checks. -/
def combinationRound :
    OracleScript (Statement (F := F) k) (codewordPairSlot ι A).bundle
      (OutputStatement (F := F) k) (combinedSlot ι A).bundle (combinationProtocolSpec F)
      (Witness (F := F) k) (OutputWitness (F := F) k) :=
  protocol
    input stmt, oracles f, witness M
    verifier sends challenge γ : F
    output (stmt.1, stmt.2.1 + γ * stmt.2.2), oracles (combinedWord γ).comp f,
      witness fun j => M 0 j + γ * M 1 j

/-- **The honest prover of Construction 6.9.** -/
abbrev oracleProver :=
  Choreo.oracleProver (combinationRound (ι := ι) (F := F) (A := A) k)

/-- **The oracle verifier of Construction 6.9.** -/
abbrev oracleVerifier :=
  Choreo.oracleVerifier (combinationRound (ι := ι) (F := F) (A := A) k)

/-- **The oracle reduction of Construction 6.9**: `oracleProver` with `oracleVerifier`. -/
abbrev oracleReduction :=
  Choreo.oracleReduction (combinationRound (ι := ι) (F := F) (A := A) k)

/-- **The output of Construction 6.9** on the input `(stmt, f)` and the challenge `γ`: the claim
`(v, μ₁ + γ μ₂)` and the combined word `f₀ + γ • f₁`. -/
def derivedOutput (stmtIn : Statement (F := F) k × (∀ i, OracleStatement ι A i)) (γ : F) :
    OutputStatement (F := F) k × (∀ i, OutputOracleStatement ι A i) :=
  ((stmtIn.1.1, stmtIn.1.2.1 + γ * stmtIn.1.2.2), fun _ j => stmtIn.2 0 j + γ • stmtIn.2 1 j)

variable {k}

/-- On the words `f` and the challenge `γ`, Construction 6.9 makes no checks and outputs
`derivedOutput`. -/
@[simp]
theorem eval_combinationRound (stmt : Statement (F := F) k) (f : ∀ i, OracleStatement ι A i)
    (γ : F) :
    (combinationRound (ι := ι) (A := A) k stmt).eval f ⟨γ, ⟨⟩⟩ =
      ([], derivedOutput k (stmt, f) γ) :=
  rfl

/-- **The decision of Construction 6.9.** The verifier always accepts, and outputs
`derivedOutput`. -/
theorem decisionOn_combinationRound (stmt : Statement (F := F) k)
    (f : ∀ i, OracleStatement ι A i) (γ : F) :
    (oracleVerifier (ι := ι) (F := F) (A := A) k).decisionOn (stmt, f) ⟨γ, ⟨⟩⟩ =
      some (derivedOutput k (stmt, f) γ) := by
  rw [oracleVerifier_decisionOn_eq, eval_combinationRound]
  rfl

end SimplifiedIOR

end ToyProblem
