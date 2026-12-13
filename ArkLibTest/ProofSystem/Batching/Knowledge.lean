/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
import ArkLib.ProofSystem.Batching.Knowledge
import Mathlib.Algebra.Field.ZMod

/-!
# Knowledge soundness of batching by powers over `ZMod 7`

These checks test `ArkLib.ProofSystem.Batching.Knowledge`. They run `Batching.combineByPowers`
over `F = ZMod 7` with claims about one oracle that holds the true values `t : Fin k → F`, and
with a prover state of type `Bool`. The input relation holds when every target is the true value,
and the output relation holds when the combined target is the combination of the true values.

* **`k = 0`.** There are no claims, so the family is true. The verifier outputs the target `0` and
  no weights, the step has no bad seed, and the error `(0 - 1) / 7` is `0`.
* **`k = 1`.** The weight is `1` at every seed. A false target is never hidden: no seed is bad.
* **`k = 3`.** The targets `(1, 2, 3)` against the true values `(0, 2, 4)` differ by the nonzero
  vector `(1, 0, -1)`, which the weights `(1, σ, σ²)` annihilate at the seeds `1` and `6`. This is
  at most `k - 1 = 2` seeds, and the error `2 / 7` is attained.

The identity extractor of the knowledge state function returns the state it is given.
-/

namespace Batching.KnowledgeTest

open scoped ENNReal
open Interactive Interactive.Choreo Interaction OracleComp CoreDefinitions

/-- The test field `ZMod 7`. -/
abbrev F := ZMod 7

/-- `7` is prime, which gives `ZMod 7` its field structure. -/
instance : Fact (Nat.Prime 7) := ⟨by decide⟩

/-- The uniform sampler of `ZMod 7`, the one of `Fin 7`. -/
instance : SampleableType F := inferInstanceAs (SampleableType (Fin 7))

/-- The input oracle: the vector of `k` true values, read whole by one query. -/
abbrev ValuesOracle (k : ℕ) : OracleBundle :=
  OracleBundle.of (Fin k → F) OracleInterface.instDefault

/-- The true value of claim `i` is entry `i` of the oracle. The claims have no statement. -/
def value (k : ℕ) (i : Fin k) (_ : Unit) (t : (ValuesOracle k).Data) : F := t i

/-- The family of claims with targets `targets` and no statements. -/
def claims {k : ℕ} (targets : Fin k → F) : (i : Fin k) → F × Unit := fun i => (targets i, ())

/-- The input relation: every target is the true value, at every prover state. -/
def relIn (k : ℕ) :
    Set ((((i : Fin k) → F × Unit) × (ValuesOracle k).Data) × Bool) :=
  {q | q.1 ∈ Batching.claimsLanguage (value k)}

/-- The output relation: the combined target is the combination of the true values, at every
prover state. -/
def relOut (k : ℕ) :
    Set (((F × (Fin k → F) × ((i : Fin k) → Unit)) × (ValuesOracle k).Data) × Bool) :=
  {q | q.1 ∈ Batching.combinedLanguage (value k)}

/-- The `7` field elements. -/
def elements : List F := (List.finRange 7).map fun a => (a.val : F)

/-- Whether the output of batching by powers at the seed `σ` is a true combined claim. -/
def accepts {k : ℕ} (targets t : Fin k → F) (σ : F) : Bool :=
  let out := ((Batching.combineByPowers (Stmt := fun _ => Unit) (B := ValuesOracle k) F k Bool
    (claims targets)).eval t ⟨σ, ⟨⟩⟩).2
  out.1.1 == out.1.2.1 ⬝ᵥ fun i => value k i (out.1.2.2 i) out.2

/-! ### The script -/

-- With no claims, the verifier outputs the target `0` and no weights, and makes no check.
/-- info: true -/
#guard_msgs in
#eval
  let (checks, (target, _, _), _) :=
    (Batching.combineByPowers (Stmt := fun _ => Unit) (B := ValuesOracle 0) F 0 Bool
      (claims ![])).eval ![] ⟨(3 : F), ⟨⟩⟩
  checks.isEmpty && target == 0

-- With one claim, the weight is `1` at every seed, so the combined target is the target.
/-- info: true -/
#guard_msgs in
#eval
  let (_, (target, weights, _), _) :=
    (Batching.combineByPowers (Stmt := fun _ => Unit) (B := ValuesOracle 1) F 1 Bool
      (claims ![5])).eval ![2] ⟨(4 : F), ⟨⟩⟩
  target == 5 && weights 0 == 1

-- With three claims at the seed `2`, the weights are `(1, 2, 4)` and the combined target is `3`.
/-- info: true -/
#guard_msgs in
#eval
  let (_, (target, weights, _), _) :=
    (Batching.combineByPowers (Stmt := fun _ => Unit) (B := ValuesOracle 3) F 3 Bool
      (claims ![1, 2, 3])).eval ![0, 2, 4] ⟨(2 : F), ⟨⟩⟩
  target == 3 && weights 0 == 1 && weights 1 == 2 && weights 2 == 4

/-! ### Bad seeds -/

-- `k = 0`: a true family is accepted at every seed, so no false claim is hidden.
/-- info: 7 -/
#guard_msgs in
#eval (elements.filter fun σ => accepts (k := 0) ![] ![] σ).length

-- `k = 1`: the false target `5` for the true value `2` is accepted at no seed.
/-- info: [] -/
#guard_msgs in
#eval elements.filter fun σ => accepts ![5] ![2] σ

-- `k = 1`: the true target `2` is accepted at every seed.
/-- info: 7 -/
#guard_msgs in
#eval (elements.filter fun σ => accepts ![2] ![2] σ).length

-- `k = 3`: the false family is accepted at the two roots `1` and `6` of `1 - σ²`, so there are
-- at most `k - 1 = 2` bad seeds, and the bound is attained.
/-- info: [1, 6] -/
#guard_msgs in
#eval elements.filter fun σ => accepts ![1, 2, 3] ![0, 2, 4] σ

-- `k = 3`: a second false family, with the difference `(1, 1, 0)`, is accepted at the one root
-- `6` of `1 + σ`. The bad seeds depend on the family, and there are at most `2` of them.
/-- info: [6] -/
#guard_msgs in
#eval elements.filter fun σ => accepts ![1, 3, 4] ![0, 2, 4] σ

/-! ### The extractor -/

-- The extractor of the knowledge state function keeps the prover state, here `true`, at the
-- transcript of the seed `2`.
/-- info: some true -/
#guard_msgs in
#eval
  (Batching.combineClaimsKnowledgeStateFunction (Stmt := fun _ => Unit) (B := ValuesOracle 3)
    (powerBatchGenerator F 3) (relIn 3) (relOut 3)).extractAlong
    (claims ![1, 2, 3], ![0, 2, 4]) ⟨(2 : F), ⟨⟩⟩ true

/-! ### The true vector and the error -/

/-- The empty output relation at `k = 0`: no combined claim is accepted. -/
def relNone :
    Set (((F × (Fin 0 → F) × ((i : Fin 0) → Unit)) × (ValuesOracle 0).Data) × Bool) := ∅

/-- At `k = 0`, the empty output relation has a true vector: no pair is bad. -/
theorem hasTrueVector_zero :
    Batching.HasTrueVector (Stmt := fun _ => Unit) (B := ValuesOracle 0) (W := Bool)
      (powerBatchGenerator F 0) (relIn 0) relNone :=
  fun _ _ => ⟨0, fun _ _ _ h => h.elim⟩

/-- At `k = 0`, batching by powers is knowledge sound with error `0`: the bound is `(0 - 1) / 7`
in the natural numbers. -/
example :
    (oracleVerifier (Batching.combineByPowers (Stmt := fun _ => Unit) (B := ValuesOracle 0) F 0
      Bool)).rbrKnowledgeSoundnessOfNodes
      (fun x (w : Bool) => (x, w) ∈ relIn 0) (fun _ _ o (w : Bool) => (o, w) ∈ relNone)
      ⟨uniformDraw (Batching.combineClaimsProtocolSpec F)⟩
      (fun _ => ((0 - 1 : ℕ) : ℝ≥0∞) / (Nat.card F : ℝ≥0∞)) :=
  Batching.combineByPowers_rbrKnowledgeSoundness hasTrueVector_zero

/-- The claim languages have a true vector: the true values of the oracle, at every state. -/
example (k : ℕ) :
    Batching.HasTrueVector (Stmt := fun _ => Unit) (B := ValuesOracle k) (W := Bool)
      (powerBatchGenerator F k) (relIn k) (relOut k) :=
  Batching.hasTrueVector_claimsLanguage (value k) _

/-- **Knowledge soundness of batching three claims by powers**, at the error `(3 - 1) / 7`
and at every prover state. -/
example :
    (oracleVerifier (Batching.combineByPowers (Stmt := fun _ => Unit) (B := ValuesOracle 3) F 3
      Bool)).rbrKnowledgeSoundnessOfNodes
      (fun x (w : Bool) => (x, w) ∈ relIn 3) (fun _ _ o w => (o, w) ∈ relOut 3)
      ⟨uniformDraw (Batching.combineClaimsProtocolSpec F)⟩
      (fun _ => ((3 - 1 : ℕ) : ℝ≥0∞) / (Nat.card F : ℝ≥0∞)) :=
  Batching.combineByPowers_rbrKnowledgeSoundness_claimsLanguage (value 3)

/-- At most `k - 1 = 2` seeds are bad at the false family of three claims. -/
example :
    Nat.card {σ : F // Batching.BadSeed (powerBatchGenerator F 3) (relIn 3) (relOut 3)
      (claims ![1, 2, 3]) ![0, 2, 4] σ} ≤ 3 - 1 :=
  Batching.card_badSeed_combineByPowers_le (Batching.hasTrueVector_claimsLanguage (value 3) _) _ _

/-! ### Axioms of the main theorems -/

/--
info: 'Batching.combineClaims_rbrKnowledgeSoundness' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Batching.combineClaims_rbrKnowledgeSoundness

/--
info: 'Batching.combineByPowers_rbrKnowledgeSoundness' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Batching.combineByPowers_rbrKnowledgeSoundness

/--
info: 'Batching.card_badSeed_combineByPowers_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Batching.card_badSeed_combineByPowers_le

/--
info: 'Batching.combineClaims_perfectlyComplete_of_forall' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Batching.combineClaims_perfectlyComplete_of_forall

/--
info: 'Batching.hasTrueVector_claimsLanguage' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Batching.hasTrueVector_claimsLanguage

/--
info: 'Batching.exists_orthogonal_of_badSeed' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Batching.exists_orthogonal_of_badSeed

/--
info: 'Batching.prEvent_badSeed_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Batching.prEvent_badSeed_le

/--
info: 'Batching.combineClaims_extractAlong' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Batching.combineClaims_extractAlong

/--
info: 'Batching.combineClaimsKnowledgeStateFunction_locallyBounded' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Batching.combineClaimsKnowledgeStateFunction_locallyBounded

/--
info: 'Batching.combineClaims_rbrKnowledgeSoundness_of_isZeroEvading' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Batching.combineClaims_rbrKnowledgeSoundness_of_isZeroEvading

/--
info: 'Batching.combineByPowers_perfectlyComplete' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Batching.combineByPowers_perfectlyComplete

/--
info: 'Batching.combineByPowers_rbrKnowledgeSoundness_claimsLanguage' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Batching.combineByPowers_rbrKnowledgeSoundness_claimsLanguage

end Batching.KnowledgeTest
