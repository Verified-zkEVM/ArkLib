/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
import ArkLib.ProofSystem.Plonk.Security
import Mathlib.Algebra.Field.ZMod

/-!
# PLONK as a protocol block, run over `ZMod 17` and `ZMod 13`

These checks run the honest prover of `Plonk.plonk` against its verifier with `#eval`, read back
the transcript, log the queries of the compiled decision program, and run the sign fixture of
design record D20, section 3.5. They also read the composed node error `Plonk.plonkError` of
`Plonk.plonk_rbrSoundness` at each challenge node of the protocol over `ZMod 17`, and check that
the security theorems of `ArkLib.ProofSystem.Plonk.Security` use only the standard axioms. Every
expected value below is computed by hand in the comments, independently of the prover.

## The circuit over `ZMod 17`

The index has one public input and one gate, `x₀ + x₀ = x₁`, with `x₀ = 1` and `x₁ = 2`. With
`ℓ = 1` the prepared system has `N = 2` rows on `H = {1, -1}`, where `ω = 16 = -1`: row `0` binds
the public input `x₀`, and row `1` is the addition gate. The coset multipliers are `1, 2, 3`.

* **Wires.** The left and right wires are `1` on both rows. The output wire is `1` at `1` and `2`
  at `-1`, which interpolates to `10 + 8X`.
* **Labels and permutation.** Position `i + 2c` of column `c` at row `i` has the label
  `k_c ω^i`, giving `1, 16, 2, 15, 3, 14`. The positions `0, …, 4` hold `x₀`, and
  `ConstraintSystem.perm` rotates them as `0 → 1 → 2 → 3 → 4 → 0`. Position `5` holds `x₁` and is
  fixed. The permutation polynomials are `S₀ = 9 + 7X`, `S₁ = 9 + 6X` and `S₂ = 16 + 2X`.
* **Accumulator.** At `(β, γ) = (1, 4)` the numerator is
  `(5 + X)(5 + 2X)(14 + 11X) = 10 + 9X + 6X² + 5X³` and the denominator is
  `(14 + 7X)(14 + 6X)(13 + 10X) = 15 + 8X + 3X² + 12X³`. Their values at `1` are `13` and `4`,
  hence `Z(-1) = 13 / 4 = 16` and `Z = X`.
* **Batch and quotient.** The selectors are `qL = 1`, `qR = 9 + 8X`, `qO = 8 + 9X`, and the public
  input polynomial is `PI = 8 + 8X`. The gate residual is `4X² - 4`. With `Z = X` the paper's
  permutation residual `Z · num - Z(ωX) · den` is `X (num + den) = 8X + 9X³`, and the boundary
  residual `L₀ (Z - 1) = (9 + 9X)(X - 1)` is `9X² - 9`. At `α = 3` the batch is
  `(4X² - 4) + 3 (8X + 9X³) + 9 (9X² - 9) = 10X³ + 7X = 10X (X² - 1)`. The quotient is `10X`.
* **Queries.** At `ζ = 5` the decision program reads the three wires at `5`, the accumulator at
  `5` and at `ωζ = 12`, and the quotient at `5`, in that order.

## The sign fixture over `ZMod 13`

The index has `N = 2` rows on `H = {1, -1}` with `ω = 12 = -1`, no public input, zero selectors,
coset multipliers `1, 2, 3` and zero wires. The two gates read the variables `(0, 1, 2)` and
`(0, 1, 3)`. The permutation therefore swaps the two rows within the left column and within the
right column. At `(β, γ, α, ζ) = (1, 4, 1, 2)` the honest accumulator is `Z = 3 + 11X`, with
`Z(-1) = 5`. The paper's permutation residual is `1` at `2`, the boundary term is `10`, and the
batch is `B(2) = 11`. The quotient is `t = 2X² + 7X - 1`, with coefficients `12, 7, 2`. The
verifier accepts because `t(2) · (2² - 1) = 8 · 3 = 11`. A verifier with the legacy sign of the
permutation residual computes `0 - 1 + 10 = 9` and rejects.

## Implementation notes

The challenges come from the sampler `Choreo.uniformDraw (plonkProtocol ix)`. Its calls to the
uniform-selection oracle are answered from a fixed list of numbers, `listCoins`. Each field
challenge is then the next number of the list. The decision log interprets the compiled program of
`Choreo.oracleVerifier (plonk ix)` with a handler that records each query before it answers it
from the transcript.
-/

namespace ArkLibTest.PlonkProtocol

open CompPoly Interactive Interaction OracleComp OracleSpec Plonk

/-- Answer each call to the uniform-selection oracle with the next number of the list, reduced
into range, and with `0` once the list is empty. -/
def listCoins : QueryImpl unifSpec (StateM (List ℕ)) where
  toFun n := do
    match ← get with
    | [] => pure ⟨0, Nat.succ_pos n⟩
    | c :: rest => do
      set rest
      pure ⟨c % (n + 1), Nat.mod_lt _ (Nat.succ_pos n)⟩

/-! ### The circuit over `ZMod 17` -/

/-- The field `ZMod 17` of the circuit. -/
abbrev F := ZMod 17

/-- `17` is prime, which gives `ZMod 17` its field structure. -/
instance : Fact (Nat.Prime 17) := ⟨by decide⟩

/-- The uniform sampler of `ZMod 17`, the one of `Fin 17`. -/
instance : SampleableType F := inferInstanceAs (SampleableType (Fin 17))

/-- `16 = -1` is a primitive square root of unity in `ZMod 17`. -/
theorem primitive : IsPrimitiveRoot (16 : F) (1 + 1) := by
  apply (IsPrimitiveRoot.iff (by decide)).mpr
  constructor
  · decide
  · intro l hl hlt
    have h : l = 1 := by omega
    subst l
    decide

/-- The coset multipliers `1, 2, 3` over `{1, -1}`. -/
def labels : CosetLabels (EvaluationDomain.primitiveRoot (16 : F) primitive) where
  k₁ := 2
  k₂ := 3
  k₁_ne_zero := by decide
  k₂_ne_zero := by decide
  disjoint_left_right := Set.disjoint_range_iff.mpr (by decide)
  disjoint_left_output := Set.disjoint_range_iff.mpr (by decide)
  disjoint_right_output := Set.disjoint_range_iff.mpr (by decide)

/-- The index of the circuit `x₀ + x₀ = x₁` with one public input. -/
def ix : Index F where
  m := 2
  n := 1
  ℓ := 1
  cs := ![Gate.add 0 0 1]
  hℓ := by decide
  ω := 16
  hω := primitive
  labels := labels
  two_le := le_refl 2

/-- The public input `x₀ = 1`. -/
def x : Fin 1 → F := fun _ => 1

/-- The honest wires of the assignment `x₀ = 1`, `x₁ = 2`. -/
def wires : Wires ix := Plonk.Assembly.honestWires ix.domain ix.cs ix.hℓ x fun _ => 2

/-- Run the honest prover of `plonk ix` against its verifier on `x` and `wires`, with the
challenges drawn by `Choreo.uniformDraw` from the numbers `coins`. -/
def outcome (coins : List ℕ) :=
  (simulateQ listCoins
    (simulateQ (QueryImpl.id' unifSpec + QueryImpl.mk (Choreo.uniformDraw (plonkProtocol ix)))
      ((Choreo.oracleReduction (plonk ix)).runOutcome x () wires))).run' coins

-- The challenges are `(β, γ) = (1, 4)`, `α = 3` and `ζ = 5`, and the verifier accepts.
/-- info: ((1, 4), 3, 5, true) -/
#guard_msgs in
#eval let run := outcome [1, 4, 3, 5]
  (run.1.2.1, run.1.2.2.2.1, run.1.2.2.2.2.2.1, run.2.2.isSome)

-- The transcript holds the wires `1`, `1`, `10 + 8X`, the accumulator `Z = X` and the quotient
-- `10X`, as coefficient arrays.
/-- info: ([#[1], #[1], #[10, 8]], #[0, 1], #[0, 10]) -/
#guard_msgs in
#eval let tr := (outcome [1, 4, 3, 5]).1
  ((List.finRange 3).map fun c => (tr.1 c).1.val, tr.2.2.1.1.val, tr.2.2.2.2.1.1.val)

/-! ### The decision program and its queries -/

/-- One query of the decision program: a wire column at a point, the accumulator at a point, or
the quotient at a point. -/
inductive Read where
  /-- The wire column `c` at `z`. -/
  | wire (c : Fin 3) (z : F)
  /-- The accumulator `Z` at `z`. -/
  | acc (z : F)
  /-- The quotient `t` at `z`. -/
  | quotient (z : F)
  deriving DecidableEq, Repr

/-- The oracle bundle that the decision program of `plonk ix` queries on the path of `v`. -/
abbrev viewBundle (v : ViewTranscript (plonkProtocol ix)) : OracleBundle :=
  pathBundle OracleBundle.empty (plonkProtocol ix) v.path

/-- Answer the queries of the decision program from `data` and record each one. -/
def loggingAnswer (v : ViewTranscript (plonkProtocol ix)) (data : (viewBundle v).Data) :
    QueryImpl (viewBundle v).spec (StateM (List Read)) where
  toFun
  | .inl q => nomatch q
  | .inr (.inl ⟨c, z⟩) => do
    modify (· ++ [.wire c z])
    pure ((viewBundle v).answer data (.inr (.inl ⟨c, z⟩)))
  | .inr (.inr (.inl z)) => do
    modify (· ++ [.acc z])
    pure ((viewBundle v).answer data (.inr (.inr (.inl z))))
  | .inr (.inr (.inr (.inl z))) => do
    modify (· ++ [.quotient z])
    pure ((viewBundle v).answer data (.inr (.inr (.inr (.inl z)))))
  | .inr (.inr (.inr (.inr q))) => nomatch q

/-- Interpret the compiled decision program of `plonk ix` on the view of `tr`, answering its
queries from the oracle messages of `tr`. The result is the verdict and the query log. -/
def decisionLog (tr : OracleTranscript (plonkProtocol ix)) :=
  let v := toView (plonkProtocol ix) tr
  ((simulateQ (loggingAnswer v ((), viewMessages (plonkProtocol ix) tr))
    ((Choreo.oracleVerifier (plonk ix)).verify x v)).run [] : Id _)

-- At `ζ = 5` the program reads the three wires at `5`, then `Z` at `5` and at `ωζ = 12`, then the
-- quotient at `5`, and it accepts.
/-- info: (true, true) -/
#guard_msgs in
#eval let run := decisionLog (outcome [1, 4, 3, 5]).1
  (run.1.isSome, run.2 == [.wire 0 5, .wire 1 5, .wire 2 5, .acc 5, .acc 12, .quotient 5])

/-! ### The sign fixture over `ZMod 13` -/

/-- The field `ZMod 13` of the sign fixture. -/
abbrev K := ZMod 13

/-- `13` is prime, which gives `ZMod 13` its field structure. -/
instance : Fact (Nat.Prime 13) := ⟨by decide⟩

/-- The uniform sampler of `ZMod 13`, the one of `Fin 13`. -/
instance : SampleableType K := inferInstanceAs (SampleableType (Fin 13))

/-- `12 = -1` is a primitive square root of unity in `ZMod 13`. -/
theorem primitiveK : IsPrimitiveRoot (12 : K) (0 + 2) := by
  apply (IsPrimitiveRoot.iff (by decide)).mpr
  constructor
  · decide
  · intro l hl hlt
    have h : l = 1 := by omega
    subst l
    decide

/-- The coset multipliers `1, 2, 3` over `{1, -1}` in `ZMod 13`. -/
def labelsK : CosetLabels (EvaluationDomain.primitiveRoot (12 : K) primitiveK) where
  k₁ := 2
  k₂ := 3
  k₁_ne_zero := by decide
  k₂_ne_zero := by decide
  disjoint_left_right := Set.disjoint_range_iff.mpr (by decide)
  disjoint_left_output := Set.disjoint_range_iff.mpr (by decide)
  disjoint_right_output := Set.disjoint_range_iff.mpr (by decide)

/-- The index of the sign fixture: two rows with zero selectors, whose left and right wires are
shared across the rows and whose output wires are distinct. -/
def signIndex : Index K where
  m := 4
  n := 2
  ℓ := 0
  cs := ![{ qL := 0, qR := 0, qO := 0, qM := 0, qC := 0, a := 0, b := 1, c := 2 },
    { qL := 0, qR := 0, qO := 0, qM := 0, qC := 0, a := 0, b := 1, c := 3 }]
  hℓ := by decide
  ω := 12
  hω := primitiveK
  labels := labelsK
  two_le := le_refl 2

/-- The zero wires. -/
def zeroWires : Wires signIndex := fun _ => 0

/-- Run the honest prover of `plonk signIndex` against its verifier on the zero wires, with the
challenges drawn from the numbers `coins`. -/
def signOutcome (coins : List ℕ) :=
  (simulateQ listCoins
    (simulateQ
      (QueryImpl.id' unifSpec + QueryImpl.mk (Choreo.uniformDraw (plonkProtocol signIndex)))
      ((Choreo.oracleReduction (plonk signIndex)).runOutcome Fin.elim0 () zeroWires))).run'
    coins

/-- The transcript of the sign fixture at `(β, γ, α, ζ) = (1, 4, 1, 2)`. -/
def signTranscript : OracleTranscript (plonkProtocol signIndex) := (signOutcome [1, 4, 1, 2]).1

/-- The honest accumulator of the sign fixture. -/
def signZ : CPolynomial.DegreeLT K signIndex.N := signTranscript.2.2.1

-- The challenges are `(β, γ) = (1, 4)`, `α = 1` and `ζ = 2`. The accumulator is `3 + 11X`, with
-- `Z(-1) = 5`, the honest quotient is `t = 2X² + 7X - 1`, and the verifier accepts.
/-- info: ((1, 4), 1, 2, #[3, 11], 5, true, true) -/
#guard_msgs in
#eval let tr := signTranscript
  (tr.2.1, tr.2.2.2.1, tr.2.2.2.2.2.1, signZ.1.val, signZ.1.eval (-1),
    tr.2.2.2.2.1.1.val == #[12, 7, 2], (signOutcome [1, 4, 1, 2]).2.2.isSome)

-- `plonkBatch` evaluates to `11` at `2`, and so does `t(2) · (2² - 1) = 8 · 3`.
/-- info: (11, 8, 11) -/
#guard_msgs in
#eval let t := signTranscript.2.2.2.2.1
  (((plonkBatch signIndex).poly ((Fin.elim0, (1, 4)), 1) (((), zeroWires), signZ)).1.eval 2,
    t.1.eval 2, t.1.eval 2 * (2 ^ 2 - 1))

-- The paper's permutation residual is `1` at `2` and the boundary term is `10`. A verifier with
-- the legacy sign computes the batch `0 - 1 + 10 = 9`, which differs from `11`.
/-- info: (1, 10, 9) -/
#guard_msgs in
#eval let a : Fin 3 → K := fun _ => 0
  let perm := permValue signIndex 1 4 2 a (signZ.1.eval 2) (signZ.1.eval (12 * 2))
  (perm, boundaryValue signIndex 2 (signZ.1.eval 2),
    gateValue signIndex Fin.elim0 2 a - perm + boundaryValue signIndex 2 (signZ.1.eval 2))

-- The verifier rejects the honest quotient when the transcript carries `α = 2`: the batch is then
-- `0 + 2 · 1 + 4 · 10 = 42 = 3`, not `11`.
/-- info: (true, false) -/
#guard_msgs in
#eval let tr := signTranscript
  let verdict (α : K) := (Choreo.oracleVerifier (plonk signIndex)).decisionOn (Fin.elim0, ())
    (plonkTranscript signIndex zeroWires (1, 4) signZ α tr.2.2.2.2.1 2)
  ((verdict 1).isSome, (verdict 2).isSome)

/-! ### The node errors of `ZMod 17` -/

/-- The challenge node `(β, γ)` of `plonkProtocol ix`. A node records the position of a move,
not its value, and the branch after an oracle message or a challenge is `()`. -/
def βγNode : ChallengeNode oracleRoles (plonkProtocol ix) :=
  ⟨.inr ⟨(), .inl ⟨⟩⟩, rfl⟩

/-- The challenge node `α` of `plonkProtocol ix`, after the wires, `(β, γ)` and `Z`. -/
def αNode : ChallengeNode oracleRoles (plonkProtocol ix) :=
  ⟨.inr ⟨(), .inr ⟨(), .inr ⟨(), .inl ⟨⟩⟩⟩⟩, rfl⟩

/-- The challenge node `ζ` of `plonkProtocol ix`, after the wires, `(β, γ)`, `Z`, `α` and `t`. -/
def ζNode : ChallengeNode oracleRoles (plonkProtocol ix) :=
  ⟨.inr ⟨(), .inr ⟨(), .inr ⟨(), .inr ⟨(), .inr ⟨(), .inl ⟨⟩⟩⟩⟩⟩⟩, rfl⟩

-- With `N = 2` and `|F| = 17`, the composed error of `plonk_rbrSoundness` is
-- `(3 · 2 - 1) / 17 = 5 / 17` at `(β, γ)`, `2 / 17` at `α` and `4 · (2 - 1) / 17 = 4 / 17` at
-- `ζ` (D20, section 6.4). They sum to `11 / 17 = (7 · 2 - 3) / 17`. Each `change` reads the
-- error of the node off `plonkError` by unfolding `combineDraw`.
example : plonkError ix βγNode = 5 / 17 := by
  change ((3 * ix.N - 1 : ℕ) : ENNReal) / Fintype.card F = 5 / 17
  simp only [ZMod.card, show 3 * ix.N - 1 = 5 from rfl, Nat.cast_ofNat]

example : plonkError ix αNode = 2 / 17 := by
  change (2 : ENNReal) / Fintype.card F = 2 / 17
  simp only [ZMod.card, Nat.cast_ofNat]

example : plonkError ix ζNode = 4 / 17 := by
  change ((4 * (ix.N - 1) : ℕ) : ENNReal) / Fintype.card F = 4 / 17
  simp only [ZMod.card, show 4 * (ix.N - 1) = 4 from rfl, Nat.cast_ofNat]

-- The security theorems rest on the standard axioms only. The check accepts any subset of them.
run_cmd do
  for decl in [``Plonk.copyFingerprint_rbrSoundness, ``Plonk.grandProduct_outLanguage_eq,
      ``Plonk.sum_plonkError_le, ``Plonk.plonkAfterWitness_rbrSoundness,
      ``Plonk.plonk_rbrSoundness, ``Plonk.plonk_soundness, ``Plonk.plonk_extractAlong,
      ``Plonk.plonk_rbrKnowledgeSoundness] do
    for ax in ← Lean.collectAxioms decl do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax} in {decl}"

end ArkLibTest.PlonkProtocol
