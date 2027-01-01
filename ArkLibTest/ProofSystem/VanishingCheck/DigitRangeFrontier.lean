/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nico Arqueros
-/

import ArkLib.ProofSystem.VanishingCheck.DigitRangeFrontier

/-!
# Batching the children of a digit range stage

Over `ZMod 17`, the digit table `(2, 5)` gives two base-sixteen child tables
`(0, 15)` and `(8, 0)`. Their interpolants at `3` are `11` and `1`. The root polynomial
is `X - X²`. Its value at `3` gives the next target `11`.

The swapped report `(1, 11)` passes the product check. Its weighted sum agrees with
the true one only at seed `1`. The report `(11, 2)` fails the product check even at
seed `0`, where the second value carries no weight.

For the false incoming target `5`, the report `(11, 2)` passes. In `forgedOutput` the
prover changes the honest polynomial by `6ρ(X - 1)(X - 2)(X - 3)(X - 4)`. At the
preceding point `3`, its weighted Boolean sum changes by `ρ`, as the report requires.
Every round challenge works at seed zero. At each other seed exactly four work.

With two quaternary parents, a false report changes the target from `1` to `13`.
Its error polynomial is `∏ j ∈ {0,…,6}, (X - j)`, so exactly seven seeds work.

For base 64 over `ZMod 97`, the table `(3, 25)` has root target `15` at challenge `3`.
The first transition uses seed `2` and challenge `5`. Its target and weights feed
the second transition at seed `7` and challenge `8`. Resetting the weights to ones
breaks the product check.

For a table over `ZMod q` embedded in a challenge field, the base-64 examples
characterize both transitions on arbitrary transcripts. The first identifies the weights
for the next level. The second uses the interpolant of the paired table.

Parts of this file were produced with OpenAI Codex.
-/

open CPoly Sumcheck Interactive Interaction VanishingCheck.DigitRange
open VanishingCheck.DigitRange.Frontier

/--
info: 'VanishingCheck.DigitRange.Frontier.transition_rbrKnowledgeSoundness' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms VanishingCheck.DigitRange.Frontier.transition_rbrKnowledgeSoundness

/--
info: 'VanishingCheck.DigitRange.Frontier.transition_nonAdaptiveSoundness' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms VanishingCheck.DigitRange.Frontier.transition_nonAdaptiveSoundness

namespace DigitRangeFrontierTest

private instance : Fact (Nat.Prime 17) := ⟨by decide⟩
private abbrev F := ZMod 17
private def field := (List.range 17).map fun i ↦ (i : F)

private def w (x : Fin 1 → Fin 2) : F := if x 0 = 0 then 2 else 5
private def root := childOracles 2 (.quaternary .leaf) w (fun _ : Fin 1 ↦ 0)
private def leaves := childOracles 4 .leaf w
  (childStarts 2 (.quaternary .leaf) (fun _ : Fin 1 ↦ 0))

private def first : OracleTranscript ((Codec.omitCoeff 0 : Codec F 2).sumcheckProtocolSpec 1) :=
  ⟨![1, -1], (3 : F), ⟨⟩⟩

/-- info: true -/
#guard_msgs in
#eval
  let s := stage 2 (fun _ : Fin 1 ↦ (1 : F))
  let c := ((0 : F), (fun _ : Fin 1 ↦ ()), (![7] : Fin 1 → F))
  let full := s.decodeTranscript (.omitCoeff 0) 1 c first
  let r := sumcheckChallenges F 2 1 full
  let target := sumcheckTarget F 2 1 0 full
  let v := values r leaves
  let sent := (Codec.omitCoeff 0 : Codec F 2).encode (s.honestMessage c.2 root)
  List.ofFn sent == [1, -1] && List.ofFn r == [3] && target == 11 &&
    List.ofFn v == [11, 1] && combine 2 ![1] v == target

private def message (ρ : F) : Fin 4 → F :=
  ![12 - ρ, 4 + 4 * ρ, 12 + 2 * ρ, 4 + 4 * ρ]

/-- info: true -/
#guard_msgs in
#eval
  field.all fun ρ ↦
    let st := ((![1, ρ], fun _ : Fin 2 ↦ ()), (![3] : Fin 1 → F))
    let h := (products F 2).eqFactored.honestMessage st leaves
    let msg := (Codec.omitCoeff 0 : Codec F 4).encode h
    List.ofFn msg == List.ofFn (message ρ)

private def runStep (target : F) (v : Fin 2 → F) (ρ x : F) : Bool × F :=
  let tr : OracleTranscript (transitionProtocolSpec F 2 1) := ⟨v, ρ, message ρ, x, ⟨⟩⟩
  let out := (transition 2 ![(1 : F)] 1 (target, ![3])).eval leaves tr
  (out.1.all (·.holds), out.2.1.1)

/-- info: true -/
#guard_msgs in
#eval
  let expected := ∑ i : Fin 2, (2 : F) ^ i.val * ∏ j : Fin 4, (leaves i j).val.eval ![4]
  let swapped := runStep 11 ![1, 11] 2 4
  expected == 9 && runStep 11 ![11, 1] 2 4 == (true, expected) &&
    runStep 11 ![11, 2] 0 4 == (false, 0) &&
    swapped == (true, 2) && swapped.2 != expected

/-- info: true -/
#guard_msgs in
#eval
  field.filter (fun ρ ↦ runStep 11 ![1, 11] ρ 4 == runStep 11 ![11, 1] ρ 4) == [1] &&
    field.filter (fun ρ ↦ runStep 5 ![11, 2] ρ 4 == runStep 11 ![11, 1] ρ 4) == [0]

private def forgedOutput (ρ x : F) : Bool :=
  let msg := ![12 + 5 * ρ, 4 + 10 * ρ, 12 + 10 * ρ, 4 + 10 * ρ]
  let tr : OracleTranscript (transitionProtocolSpec F 2 1) := ⟨![11, 2], ρ, msg, x, ⟨⟩⟩
  let out := (transition 2 ![(1 : F)] 1 (5, ![3])).eval leaves tr
  let s := 6 + 7 * x
  let left := s * (s - 2) * (s - 6) * (s - 12)
  let right := (s - 20) * (s - 30) * (s - 42) * (s - 56)
  out.1.all (·.holds) && out.2.1.1 == left + ρ * right

/-- info: true -/
#guard_msgs in
#eval
  field.all fun ρ ↦
    let hits := field.filter (forgedOutput ρ)
    if ρ == 0 then hits == field else hits == [1, 2, 3, 4]

private def constants (i : Fin 8) (j : Fin 4) : Input F 1 0 :=
  let table := fun _ : Fin 0 → Fin 2 ↦ if j = 0 then (i.val : F) + 1 else 1
  ⟨CMvPolynomial.MLE table, CMvPolynomial.degreeOf_MLE_le table⟩

private def acceptsAt (v : Fin 8 → F) (target ρ : F) : Bool :=
  let tr : OracleTranscript (transitionProtocolSpec F 8 0) := ⟨v, ρ, ⟨⟩⟩
  let out := (transition 4 ![(1 : F), 2] 0 (target, Fin.elim0)).eval constants tr
  out.1.all (·.holds) &&
    out.2.1.1 == ∑ i : Fin 8, ρ ^ i.val * ((i.val : F) + 1)

/-- info: true -/
#guard_msgs in
#eval
  let honest := ![1, 2, 3, 4, 5, 6, 7, 8]
  let changed := ![1, 8, 7, 13, 1, 11, 3, 9]
  field.all (acceptsAt honest 1) && !(field.any (acceptsAt changed 1)) &&
    field.filter (acceptsAt changed 13) == [0, 1, 2, 3, 4, 5, 6]

private instance : Fact (Nat.Prime 97) := ⟨by decide⟩
private abbrev E := ZMod 97

private def digits (x : Fin 1 → Fin 2) : E := if x 0 = 0 then 3 else 25

private def honestStep {m d : ℕ} (a : Fin m → E) (target r ρ x : E)
    (o : Fin (m * d) → Fin 4 → Input E 1 1) : Bool × E × (Fin (m * d) → E) :=
  let b := fun i : Fin (m * d) ↦ ρ ^ i.val
  let st := ((b, fun _ : Fin (m * d) ↦ ()), ![r])
  let h := (products E (m * d)).eqFactored.honestMessage st o
  let msg := (Codec.omitCoeff 0 : Codec E 4).encode h
  let tr : OracleTranscript (transitionProtocolSpec E (m * d) 1) := ⟨values ![r] o, ρ, msg, x, ⟨⟩⟩
  let out := (transition d a 1 (target, ![r])).eval o tr
  (out.1.all (·.holds), out.2.1.1, out.2.1.2.1.1)

/-- info: true -/
#guard_msgs in
#eval
  let rootStart := fun _ : Fin 1 ↦ 0
  let midStart := childStarts 2 Base.b64.rootChild rootStart
  let leafStart := childStarts 4 (.quaternary .leaf) midStart
  let mid := childOracles 4 (.quaternary .leaf) digits midStart
  let last := childOracles 4 .leaf digits leafStart
  let s := stage 2 ![(1 : E)]
  let c := ((0 : E), (fun _ : Fin 1 ↦ ()), (![7] : Fin 1 → E))
  let codec := (Codec.omitCoeff 0 : Codec E 2)
  let o := childOracles 2 Base.b64.rootChild digits rootStart
  let msg := codec.encode (s.honestMessage c.2 o)
  let rootOut := (s.sumcheckWith codec 1 Unit c).eval o ⟨msg, (3 : E), ⟨⟩⟩
  let (ok, target, weights) := honestStep (d := 2) ![1] rootOut.2.1.1 3 2 5 mid
  let (ok', finalTarget, _) := honestStep (d := 4) weights target 5 7 8 last
  rootOut.1.all (·.holds) && rootOut.2.1.1 == 15 && ok && ok' &&
    target == 83 && List.ofFn weights == [1, 2] && finalTarget == 73 &&
    !(honestStep (d := 4) ![1, 1] target 5 7 8 last).1

open scoped ENNReal
open OracleComp Probability ProbabilityTheory

example (tr : OracleTranscript ((Codec.omitCoeff 0 : Codec F 2).sumcheckProtocolSpec 1)) :
    let S := stage 2 ![(1 : F)]
    let C := (Codec.omitCoeff 0 : Codec F 2)
    let c := ((0 : F), (fun _ : Fin 1 ↦ (), (![7] : Fin 1 → F)))
    let full := S.decodeTranscript C 1 c tr
    let next := (sumcheckTarget F 2 1 0 full, sumcheckChallenges F 2 1 full)
    (Choreo.oracleVerifier (S.sumcheckWith C 1)).validAcceptance (c, root) tr (S.language 0) →
      ∀ obs ∈ support (Choreo.jointRun (transition 2 ![(1 : F)] 1) next leaves ()),
        obs.2.2 = some obs.2.1.1 ∧ obs.2.1.1 ∈ (products F 2).eqFactored.language 0 := by
  intro S C c full next h
  have hin := (validAcceptance_stage_iff_mem 2 ![(1 : F)] .leaf w (fun _ ↦ 0) ![7] 0 tr).mp h
  exact transition_perfectlyComplete 2 ![(1 : F)] 1 (next, leaves) () hin

section ExtensionField

variable {q k : ℕ} [Fact (Nat.Prime q)] {K : Type} [Field K] [DecidableEq K]
    (φ : ZMod q →+* K) (table : (Fin k → Fin 2) → ZMod q)

example (target : K) (r : Fin k → K) (v : Fin 2 → K) (ρ : K)
    (tr : OracleTranscript ((Codec.omitCoeff 0 : Codec K 4).sumcheckProtocolSpec k)) :
    let mid := childStarts 2 Base.b64.rootChild (fun _ : Fin 1 ↦ 0)
    let last := childStarts 4 (.quaternary .leaf) mid
    let S := (products K 2).eqFactored
    let b := fun i : Fin 2 ↦ ρ ^ i.val
    let c := (b ⬝ᵥ v, (b, fun _ : Fin 2 ↦ ()), r)
    let full := S.decodeTranscript (.omitCoeff 0) k c tr
    (Choreo.oracleVerifier (transition 2 ![(1 : K)] k)).validAcceptance
        ((target, r), childOracles 4 (.quaternary .leaf) (φ ∘ table) mid)
        ⟨v, ρ, tr⟩ (S.language 0) ↔
      combine 2 ![(1 : K)] v = target ∧
      ((sumcheckTarget K 4 k c.1 full, sumcheckChallenges K 4 k full),
        childOracles 4 .leaf (φ ∘ table) last) ∈ language 4 b k := by
  intro mid last S b c full
  exact validAcceptance_transition_iff_mem 2 ![(1 : K)] target r .leaf (φ ∘ table) mid v ρ tr

example (target : K) (r : Fin k → K) (prev : K) (v : Fin 8 → K) (ρ : K)
    (tr : OracleTranscript ((Codec.omitCoeff 0 : Codec K 4).sumcheckProtocolSpec k)) :
    let mid := childStarts 2 Base.b64.rootChild (fun _ : Fin 1 ↦ 0)
    let last := childStarts 4 (.quaternary .leaf) mid
    let a := CoreDefinitions.powerBatchGenerator K 2 prev
    let S := (products K 8).eqFactored
    let b := CoreDefinitions.powerBatchGenerator K 8 ρ
    let c := (b ⬝ᵥ v, (b, fun _ : Fin 8 ↦ ()), r)
    let full := S.decodeTranscript (.omitCoeff 0) k c tr
    let u := sumcheckChallenges K 4 k full
    let s := (CMvPolynomial.MLE (paired ∘ (φ ∘ table))).eval u
    (Choreo.oracleVerifier (transition 4 a k)).validAcceptance
        ((target, r), childOracles 4 .leaf (φ ∘ table) last) ⟨v, ρ, tr⟩ (S.language 0) ↔
      combine 4 a v = target ∧
      ∑ i, b i * ∏ j : Fin 4, (s - paired ((last i + j.val : ℕ) : K)) =
        sumcheckTarget K 4 k c.1 full := by
  intro mid last a S b c full u s
  refine (validAcceptance_transition_iff 4 a target r
    (childOracles 4 .leaf (φ ∘ table) last) v ρ tr).trans ?_
  simp only [childOracles, eval_MLE_leaf, Tree.width, Nat.mul_one]
  rfl

end ExtensionField

example :
    (Choreo.oracleVerifier (transition 1 ![(1 : F)] 0)).rbrKnowledgeSoundness
      (language 1 ![(1 : F)] 0).unitRelation ((products F 1).eqFactored.language 0).unitRelation
      (Frontier.error F 1 0) :=
  transition_rbrKnowledgeSoundness 1 ![(1 : F)] 0

example (path : PFunctor.FreeM.Path (transitionProtocolSpec F 1 0)) :
    ∑ c ∈ challengeNodesOn oracleRoles (transitionProtocolSpec F 1 0) path,
      Frontier.error F 1 0 c ≤ 0 := by
  simpa using sum_error_le (F := F) 1 0 path

private def zeros : Fin 2 → Fin 4 → Input F 1 1 := fun _ _ ↦ ⟨0, by decide +kernel⟩

example {P : OracleTranscript (transitionProtocolSpec F 2 1) → Type}
    (prover : OracleProverStrategy unifSpec _ P) :
    let V := Choreo.oracleVerifier (transition 2 ![(1 : F)] 1)
    let oracle := StatefulOracle.fresh (challengeSpec oracleRoles (transitionProtocolSpec F 2 1))
    Pr{let ⟨_, _, decision⟩ ← oracle.experiment (V.run (1, ![3]) zeros prover)}[
      ∃ out, decision = some out ∧ out ∈ (products F 2).eqFactored.language 0] ≤
      (5 : ℝ≥0∞) / 17 := by
  intro V oracle
  have h : (((1 : F), ![3]), zeros) ∉ language 2 ![1] 1 := by
    change combine 2 ![(1 : F)] (values ![3] zeros) ≠ 1
    simp [combine, values, zeros]
  let S := (products F 2).eqFactored
  let : MeasurableSpace (Outcome oracleRoles (transitionProtocolSpec F 2 1) P
      (OracleVerifier.Output (F × S.Stmt 0) (S.Oracle 0))) := ⊤
  rw [prEvent_eq_evalDist_of_discrete]
  refine ((V.nonAdaptiveSoundness_iff oracle _ _ _).mp
    (transition_nonAdaptiveSoundness 2 ![(1 : F)] 1) P ((1, ![3]), zeros) h prover).trans_eq ?_
  change ((5 : ℕ) : ℝ≥0∞) / Fintype.card F = 5 / 17
  norm_num [F, ZMod.card]

end DigitRangeFrontierTest
