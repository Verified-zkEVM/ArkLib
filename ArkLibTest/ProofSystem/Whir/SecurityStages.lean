/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
import ArkLib.ProofSystem.Whir.Security
import Mathlib.Algebra.Field.ZMod

/-!
# Tests of the WHIR security statements for the position, read, batch and closing stages

Checks of `ArkLib.ProofSystem.Whir.Security.Positions`, `.Read`, `.Batch` and `.Final` over
`ZMod 17`.

* **A far candidate that a position catches.** The word `w` of `Security.lean` has the line
  `1 + 2 * x` as its only candidate at threshold `4`. A virtual old word that agrees with that line
  at two positions is not close at threshold `3`. A position sample that falls inside the agreement
  set is a bad challenge of `positions` (`positionsChalBad`). A sample at a position outside the
  agreement set is not bad. `PositionSampler.missCount` of the agreement set is `2`.
* **The read relations.** The new claims of the read columns say that a message encodes to the
  folded old word at the positions of the statement, which is why `readInRel` has the equation at
  the positions and `readOutRel` does not. `readOutRel` is `batchInRel` for the claims of the
  statement (`readOutRel_eq_batchInRel`).
* **A seed that evades.** The powers schedule combines two claims with the coefficients `(1, ρ)`.
  One claim fails with error `1` and the other with error `-1`, so the seed `ρ = 1` is the one seed
  at which the combined claim holds (`CombinedFails`). Every other seed catches the failure.
* **Both modes of `terminal`.** For a claim that fails on the message, the direct mode records a
  failing check and its output relation asks only `Q`. The deferred mode records a passing check
  and its output relation also asks the claim, which fails.
* **The statements.** `#print axioms` of every public theorem in the four modules is guarded.
  The guards allow only `propext`, `Classical.choice` and `Quot.sound`.

## References

* `ArkLib.ProofSystem.Whir.Security.Positions`, `.Read`, `.Batch` and `.Final`: the statements
  under test.
-/

namespace WhirSecurityStagesTest

open Whir Interactive

private instance : Fact (Nat.Prime 17) := ⟨by decide⟩

/-- The test field. -/
abbrev F17 := ZMod 17

/-- A six-point domain `{1, …, 6}`. -/
def dom17 : Fin 6 ↪ F17 := ⟨fun i => (i.val : F17) + 1, by decide⟩

/-- The monomial encoding of messages of length `2 ^ 1`: the line `m 0 + m 1 * x`. -/
def E1 : ProductEncoding F17 1 (Fin 6) := ProductEncoding.monomial dom17 1

/-- The message of the line `a + b * x`. -/
def line (a b : F17) : Fin (2 ^ (0 + 1)) → F17 := ![a, b]

/-- A word with one row. It follows the line `1 + 2 * x` on the first three positions and the line
`3 + 5 * x` on the other three. -/
def w : Fin 6 → Fin (2 ^ 0) → F17 := fun x _ =>
  if x.val < 3 then 1 + 2 * dom17 x else 3 + 5 * dom17 x

/-! ## A far candidate that a position catches -/

/-- The line `1 + 2 * x` is the only candidate of `w` at threshold `4`. -/
theorem candidates_w : candidates E1.toEvaluableCode 0 4 w = {line 1 2} := by decide

/-- The virtual old word. It agrees with the line `1 + 2 * x` at the positions `0` and `1`. -/
def vw : Fin 6 → F17 := fun p => if p.val < 2 then 1 + 2 * dom17 p else 0

/-- The challenges of one independent position. -/
abbrev S1 : PositionSampler (Fin 6) (Fin 1 → Fin 6) := PositionSampler.iid (Fin 6) 1

/-- The order of the positions of `S1`: the list of the one position. -/
def O1 : PositionOrder S1 := ⟨fun c => List.ofFn c, fun _ => rfl⟩

/-- The positions that agree with the line `1 + 2 * x` are `0` and `1`. -/
example : S1.missCount {0, 1} = 2 := by decide

/-- The line `1 + 2 * x` agrees with `vw` at two positions, so it is not close at threshold `3`. -/
theorem not_closeTo : ¬ CloseTo E1.toEvaluableCode 3 vw (line 1 2) := by
  unfold CloseTo
  decide

/-- The position `0` is inside the agreement set, so the challenge `0` is bad. -/
theorem positionsChalBad_inside :
    positionsChalBad (X := Unit) (B := OracleBundle.empty) O1 E1.toEvaluableCode 0 4
      (fun _ => w) (fun _ => []) E1.toEvaluableCode 3 (fun _ => vw) ((), ()) (fun _ => 0) := by
  refine ⟨line 1 2, ?_, ?_, not_closeTo, ?_⟩
  · refine ⟨?_, by simp [AllHold]⟩
    simp only [candidates_w]
    simp
  · intro m hm
    have h := hm.1
    simp only [candidates_w] at h
    simpa using h
  · intro p hp
    have hp0 : p = 0 := by simpa [O1] using hp
    subst hp0
    decide

/-- The position `5` is outside the agreement set, so the challenge `5` is not bad. -/
theorem not_positionsChalBad_outside :
    ¬ positionsChalBad (X := Unit) (B := OracleBundle.empty) O1 E1.toEvaluableCode 0 4
      (fun _ => w) (fun _ => []) E1.toEvaluableCode 3 (fun _ => vw) ((), ()) (fun _ => 5) := by
  rintro ⟨m, hm, huniq, -, hall⟩
  have hmem := hm.1
  simp only [candidates_w, Finset.mem_singleton] at hmem
  subst hmem
  have h5 := hall 5 (by simp [O1])
  revert h5
  decide

/-- The only candidate `line 1 2` is far from `vw`, and it is the only candidate, so the input
relation of `positions` (with the order `C₀ A vword`) fails at `line 1 2`. -/
theorem not_positionsInRel :
    ¬ positionsInRel (X := Unit) (B := OracleBundle.empty) E1.toEvaluableCode 0 4 (fun _ => w)
      (fun _ => []) E1.toEvaluableCode 3 (fun _ => vw) ((), ()) (line 1 2) := by
  rintro (⟨-, hc⟩ | ⟨m₁, m₂, hne, h₁, h₂⟩)
  · exact not_closeTo hc
  · have e₁ := h₁.1
    have e₂ := h₂.1
    simp only [candidates_w, Finset.mem_singleton] at e₁ e₂
    exact hne (e₁.trans e₂.symm)

/-- The batching relation reads the new word at the whole input `(cls, o)`: here the accessor
ignores the input and returns `w`, and `line 1 2` is a candidate with no pending claims. -/
example :
    batchInRel (O := OracleBundle.empty) E1.toEvaluableCode 0 4
      (fun _ : Unit × Unit => w) (fun _ => []) ((), ()) (line 1 2) := by
  refine Or.inl ⟨?_, by simp [AllHold]⟩
  simp only [candidates_w]
  simp

/-! ## The read relations -/

/-- A message that satisfies the claims of the read columns encodes to the folded old word at every
position of the statement. This is the step from `readOutRel` to the equation of `readInRel`. -/
example (R : FoldingRound F17 (Fin 6) 1) (dom : Fin 6 → F17) (st : ReadStmt R) (k : ℕ)
    (col : Fin st.positions.length → Fin (2 ^ k) → F17) (m : Fin (2 ^ 1) → F17)
    (h : AllHold (readClaims E1.toEvaluableCode st (readValues dom st col)) m)
    (i : Fin st.positions.length) :
    E1.toEvaluableCode.enc m (st.positions.get i) =
      R.foldList (dom (st.positions.get i)) st.history (col i) := by
  have hmem : (⟨E1.toEvaluableCode.colWeight (st.positions.get i),
      R.foldList (dom (st.positions.get i)) st.history (col i)⟩ : LinearClaim F17 1) ∈
        readClaims E1.toEvaluableCode st (readValues dom st col) := by
    unfold readClaims
    rw [List.mem_map]
    refine ⟨(st.positions.get i, R.foldList (dom (st.positions.get i)) st.history (col i)),
      ?_, rfl⟩
    rw [List.mem_iff_getElem]
    refine ⟨i.val, ?_, ?_⟩
    · simp [readValues]
    · simp [readValues]
  have hi := h _ hmem
  rw [EvaluableCode.enc_apply]
  exact hi

/-- **The read relations differ on the sampled position.** Let the statement have no history, the
one position `5`, no announced values and no claims, over the empty oracle bundle. The only
candidate of `w` is `line 1 2`, which encodes to `1 + 2 * 6 = 13` at position `5`, while the old
word `vw` is `0` there. So `readOutRel` holds at `line 1 2`, and `readInRel` fails at it: its
equation at the positions fails, and the candidate is unique, which rules out `MultiCandidate`. -/
theorem readOutRel_not_readInRel (R : FoldingRound F17 (Fin 6) (0 + 1)) :
    readOutRel (B := OracleBundle.empty) R E1.toEvaluableCode 4 (fun _ => w)
      ((⟨[], [5], none, []⟩ : ReadStmt R), ()) (line 1 2) ∧
    ¬ readInRel (B := OracleBundle.empty) R E1.toEvaluableCode 4 (fun _ => w) E1.toEvaluableCode
      (fun _ => vw) ((⟨[], [5], none, []⟩ : ReadStmt R), ()) (line 1 2) := by
  refine ⟨Or.inl ⟨?_, by simp [AllHold]⟩, ?_⟩
  · simp only [candidates_w]
    simp
  · rintro (⟨-, h⟩ | ⟨m₁, m₂, hne, h₁, h₂⟩)
    · have h5 : E1.toEvaluableCode.enc (line 1 2) 5 = vw 5 := h 5 (by simp)
      revert h5
      decide
    · have e₁ := h₁.1
      have e₂ := h₂.1
      simp only [candidates_w, Finset.mem_singleton] at e₁ e₂
      exact hne (e₁.trans e₂.symm)

/-- The output relation of the read stage is the input relation of the batching stage. -/
example (R : FoldingRound F17 (Fin 6) (0 + 1)) (A' : ℕ) (B : OracleBundle)
    (gword : ReadStmt R × B.Data → Fin 6 → Fin (2 ^ 0) → F17) :
    readOutRel R E1.toEvaluableCode A' gword =
      batchInRel E1.toEvaluableCode 0 A' gword (fun y => y.1.claims) :=
  readOutRel_eq_batchInRel R E1.toEvaluableCode A' gword

/-! ## A seed that evades -/

/-- A claim that the message `m` has `m 0 = 0`. -/
def cl0 : LinearClaim F17 1 :=
  ⟨EvaluableWeight.dense fun j => if j = 0 then 1 else 0, 0⟩

/-- A claim that the message `m` has `m 1 = 3`. -/
def cl1 : LinearClaim F17 1 :=
  ⟨EvaluableWeight.dense fun j => if j = 1 then 1 else 0, 3⟩

/-- The two claims, which both fail on `line 1 2` with errors `1` and `-1`. -/
def cls : Fin 2 → LinearClaim F17 1 := ![cl0, cl1]

/-- The error of the first claim on `line 1 2` is `1`. -/
theorem error_cl0 : cl0.error (line 1 2) = 1 := by
  simp [LinearClaim.error, cl0, EvaluableWeight.inner_dense, line]

/-- The error of the second claim on `line 1 2` is `-1`. -/
theorem error_cl1 : cl1.error (line 1 2) = -1 := by
  simp [LinearClaim.error, cl1, EvaluableWeight.inner_dense, line]
  ring

/-- The combined error at the seed `ρ` is `1 - ρ`. -/
theorem error_combine_cls (ρ : F17) :
    (LinearClaim.combine ((BatchSchedule.power F17 2).coeffs ρ) cls).error (line 1 2) = 1 - ρ := by
  rw [LinearClaim.error_combine]
  simp [Fin.sum_univ_two, cls, BatchSchedule.power, error_cl0, error_cl1, sub_eq_add_neg]

/-- At the seed `1` the combined claim holds on `line 1 2`, though the message fails the first
claim. -/
theorem combinedFails_one :
    CombinedFails (List.ofFn cls)
      (LinearClaim.combine ((BatchSchedule.power F17 2).coeffs 1) cls) (line 1 2) := by
  refine ⟨fun h => ?_, ?_⟩
  · have h0 := h cl0 (by simp [cls])
    rw [LinearClaim.holds_iff_error_eq_zero, error_cl0] at h0
    exact one_ne_zero h0
  · rw [LinearClaim.holds_iff_error_eq_zero, error_combine_cls]
    exact sub_self 1

/-- At the seed `2` the combined claim fails, so the failure is caught. -/
theorem not_combinedFails_two :
    ¬ CombinedFails (List.ofFn cls)
      (LinearClaim.combine ((BatchSchedule.power F17 2).coeffs 2) cls) (line 1 2) := by
  rintro ⟨-, h⟩
  rw [LinearClaim.holds_iff_error_eq_zero, error_combine_cls] at h
  revert h
  decide

/-- The evasion bound of the powers schedule on two claims is `1 / 17`. -/
example : (BatchSchedule.power F17 2).evasionProbBound = 1 / 17 := by
  rw [BatchSchedule.power_evasionProbBound]
  simp

/-! ## The stage theorems applied -/

/-- For any fixed set of fewer than three positions, a uniform draw from the six positions lands in
that set with probability at most `2 / 6`. -/
theorem S1_miss_le : ∀ good : Finset (Fin 6), good.card < 3 →
    (S1.missCount good : ENNReal) / Fintype.card (Fin 1 → Fin 6) ≤
      ENNReal.ofReal (((2 / 6 : ℚ)) : ℝ) :=
  PositionSampler.MissBound.miss_div_le_ofReal S1 (PositionSampler.iid_missBound 1) 3 fun g hg => by
    interval_cases g <;> norm_num [S1, PositionSampler.iid, PositionSampler.densityPow]

/-- **`positions_rbrKnowledgeSoundness` applies** to the word `w`, the old word `vw`, the thresholds
`4` and `3`, no pending claims and the sampler `S1`, with error `2 / 6` at the challenge. -/
example :
    (Choreo.oracleVerifier (positions (X := Unit) (B := OracleBundle.empty)
      (W := Fin (2 ^ (0 + 1)) → F17) O1)).rbrKnowledgeSoundnessOfNodes
      (positionsInRel E1.toEvaluableCode 0 4 (fun _ => w) (fun _ => []) E1.toEvaluableCode 3
        (fun _ => vw))
      (fun _ _ => positionsOutRel E1.toEvaluableCode 0 4 (fun _ => w) (fun _ => [])
        E1.toEvaluableCode (fun _ => vw))
      ⟨Choreo.uniformDraw (positionsSpec (Fin 1 → Fin 6))⟩
      (fun _ => ENNReal.ofReal (((2 / 6 : ℚ)) : ℝ)) :=
  positions_rbrKnowledgeSoundness O1 E1.toEvaluableCode 0 4 (fun _ => w) (fun _ => [])
    E1.toEvaluableCode 3 (fun _ => vw) S1_miss_le

/-- The batching error of one candidate under the powers schedule on two claims is `1 / 17`. -/
theorem batchError_power : batchError (BatchSchedule.power F17 2) 1 =
    ENNReal.ofReal (((1 / 17 : ℚ)) : ℝ) := by
  have h : (BatchSchedule.power F17 2).evasionProbBound = 1 / 17 := by
    rw [BatchSchedule.power_evasionProbBound]
    simp
  simp [batchError, evasionError, h]

/-- **`batchSeed_rbrKnowledgeSoundness` applies** to the powers schedule on two claims and the word
`w`, whose only candidate is `line 1 2` (`candidates_w`), so `L = 1` and the error is
`batchError _ 1 = 1 / 17` (`batchError_power`). -/
example :
    (Choreo.oracleVerifier (batchSeed (n := 0 + 1) (O := OracleBundle.empty)
      (W := Fin (2 ^ (0 + 1)) → F17) (BatchSchedule.power F17 2))).rbrKnowledgeSoundnessOfNodes
      (batchInRel E1.toEvaluableCode 0 4 (fun _ => w) (fun y => List.ofFn y.1))
      (fun _ _ => batchOutRel E1.toEvaluableCode 0 4 (fun _ => w))
      ⟨Choreo.uniformDraw (batchSeedSpec F17)⟩
      (fun _ => batchError (BatchSchedule.power F17 2) 1) :=
  batchSeed_rbrKnowledgeSoundness (BatchSchedule.power F17 2) E1.toEvaluableCode 0 4
    (fun _ => w) (fun _ => w) (BatchSchedule.power_isZeroEvading 2)
    (fun _ _ _ => rfl) (fun _ _ _ => trivial)
    (fun _ => by simp only [candidates_w]; simp)

/-- The relation of the final message stage: no condition. -/
def finalRel : Unit × OracleBundle.empty.Data → (Fin (2 ^ 1) → F17) → Prop := fun _ _ => True

-- The extractor of the final message stage is computable. Along the transcript that sends
-- `line 1 2`, it returns that message, whatever the output witness is.
/-- info: some [1, 2] -/
#guard_msgs in
#eval ((finalMessageKnowledgeStateFunction (c := 1) (B := OracleBundle.empty) finalRel).extractAlong
  ((), ()) ⟨line 1 2, ⟨⟩⟩ (line 3 5)).map List.ofFn

/-! ## Both modes of `terminal` -/

/-- The claim `cl1` fails on `line 1 2`. -/
theorem not_holds_cl1 : ¬ cl1.Holds (line 1 2) := by
  rw [LinearClaim.holds_iff_error_eq_zero, error_cl1]
  decide

/-- In the direct mode, the check of `terminal` fails on the failing claim. -/
theorem terminal_direct_check :
    ∀ chk ∈ ((terminal (B := OracleBundle.empty) (W := Unit) TerminalMode.direct
      (cl1, line 1 2)).eval () ⟨⟩).1, chk.holds = false := by
  intro chk hchk
  have h : chk ∈ [Choreo.VerifierCheck.mk "direct sum"
      (decide (TerminalMode.direct = TerminalMode.deferred ∨ cl1.Holds (line 1 2)))] := hchk
  simp [not_holds_cl1] at h
  simp [h]

/-- In the deferred mode, the check of `terminal` passes on the failing claim. -/
theorem terminal_deferred_check :
    ∀ chk ∈ ((terminal (B := OracleBundle.empty) (W := Unit) TerminalMode.deferred
      (cl1, line 1 2)).eval () ⟨⟩).1, chk.holds = true := by
  intro chk hchk
  have h : chk ∈ [Choreo.VerifierCheck.mk "direct sum"
      (decide (TerminalMode.deferred = TerminalMode.deferred ∨ cl1.Holds (line 1 2)))] := hchk
  simp at h
  simp [h]

/-- The output relation of the direct mode asks only `Q`. -/
theorem terminalOutRel_direct :
    terminalOutRel (B := OracleBundle.empty) (W := Unit) TerminalMode.direct
      (fun _ _ _ _ => True) ((cl1, line 1 2), ()) () := by
  simp [terminalOutRel]

/-- The output relation of the deferred mode also asks the claim, which fails. -/
theorem not_terminalOutRel_deferred :
    ¬ terminalOutRel (B := OracleBundle.empty) (W := Unit) TerminalMode.deferred
      (fun _ _ _ _ => True) ((cl1, line 1 2), ()) () := by
  simp [terminalOutRel, not_holds_cl1]

/-! ## Axioms of the statements -/

/-- info: 'Whir.closeTo_iff_mem_candidates' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Whir.closeTo_iff_mem_candidates

/-- info: 'Whir.positionsInRel_eq_oodOutRel' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Whir.positionsInRel_eq_oodOutRel

/-- info: 'Whir.positions_knowledgeTerminal' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Whir.positions_knowledgeTerminal

/-- info: 'Whir.positionsKnowledgeStateFunction_extractAlong' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Whir.positionsKnowledgeStateFunction_extractAlong

/-- info: 'Whir.prob_positionsBad_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Whir.prob_positionsBad_le

/-- info: 'Whir.positionsKnowledgeStateFunction_locallyBounded' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Whir.positionsKnowledgeStateFunction_locallyBounded

/-- info: 'Whir.positions_rbrKnowledgeSoundness' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Whir.positions_rbrKnowledgeSoundness

/-- info: 'Whir.PositionSampler.MissBound.miss_div_le_ofReal' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Whir.PositionSampler.MissBound.miss_div_le_ofReal

/-- info: 'Whir.replyKnowledgeStateFunction_extractAlong' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Whir.replyKnowledgeStateFunction_extractAlong

/-- info: 'Whir.replyKnowledgeStateFunction_locallyBounded' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Whir.replyKnowledgeStateFunction_locallyBounded

/-- info: 'Whir.reply_rbrKnowledgeSoundness' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Whir.reply_rbrKnowledgeSoundness

/-- info: 'Whir.readColumns_knowledgeTerminal' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Whir.readColumns_knowledgeTerminal

/-- info: 'Whir.readColumnsKnowledgeStateFunction_extractAlong' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Whir.readColumnsKnowledgeStateFunction_extractAlong

/-- info: 'Whir.readColumnsKnowledgeStateFunction_locallyBounded' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Whir.readColumnsKnowledgeStateFunction_locallyBounded

/-- info: 'Whir.readColumns_rbrKnowledgeSoundness' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Whir.readColumns_rbrKnowledgeSoundness

/-- info: 'Whir.allHold_or_combinedBad' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Whir.allHold_or_combinedBad

/-- info: 'Whir.readOutRel_eq_batchInRel' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Whir.readOutRel_eq_batchInRel

/-- info: 'Whir.LinearClaim.exists_nth_eq_of_mem' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Whir.LinearClaim.exists_nth_eq_of_mem

/-- info: 'Whir.prob_combinedFails_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Whir.prob_combinedFails_le

/-- info: 'Whir.batchSeed_knowledgeTerminal' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Whir.batchSeed_knowledgeTerminal

/-- info: 'Whir.batchSeedKnowledgeStateFunction_extractAlong' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Whir.batchSeedKnowledgeStateFunction_extractAlong

/-- info: 'Whir.prob_batchSeedBad_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Whir.prob_batchSeedBad_le

/-- info: 'Whir.batchSeedKnowledgeStateFunction_locallyBounded' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Whir.batchSeedKnowledgeStateFunction_locallyBounded

/-- info: 'Whir.batchSeed_rbrKnowledgeSoundness' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Whir.batchSeed_rbrKnowledgeSoundness

/-- info: 'Whir.batchSeedOfList_knowledgeTerminal' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Whir.batchSeedOfList_knowledgeTerminal

/-- info: 'Whir.batchSeedOfListKnowledgeStateFunction_extractAlong' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Whir.batchSeedOfListKnowledgeStateFunction_extractAlong

/-- info: 'Whir.prob_batchSeedOfListBad_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Whir.prob_batchSeedOfListBad_le

/-- info: 'Whir.batchSeedOfListKnowledgeStateFunction_locallyBounded' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Whir.batchSeedOfListKnowledgeStateFunction_locallyBounded

/-- info: 'Whir.batchSeedOfList_rbrKnowledgeSoundness' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Whir.batchSeedOfList_rbrKnowledgeSoundness

/-- info: 'Whir.batchSeedFor_knowledgeTerminal' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Whir.batchSeedFor_knowledgeTerminal

/-- info: 'Whir.batchSeedForKnowledgeStateFunction_extractAlong' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Whir.batchSeedForKnowledgeStateFunction_extractAlong

/-- info: 'Whir.prob_batchSeedForBad_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Whir.prob_batchSeedForBad_le

/-- info: 'Whir.batchSeedForKnowledgeStateFunction_locallyBounded' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Whir.batchSeedForKnowledgeStateFunction_locallyBounded

/-- info: 'Whir.batchSeedFor_rbrKnowledgeSoundness' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Whir.batchSeedFor_rbrKnowledgeSoundness

/-- info: 'Whir.finalMessageKnowledgeStateFunction_extractAlong' depends on axioms:
[propext, Quot.sound] -/
#guard_msgs in
#print axioms Whir.finalMessageKnowledgeStateFunction_extractAlong

/-- info: 'Whir.finalMessageKnowledgeStateFunction_locallyBounded' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Whir.finalMessageKnowledgeStateFunction_locallyBounded

/-- info: 'Whir.finalMessage_rbrKnowledgeSoundness' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Whir.finalMessage_rbrKnowledgeSoundness

/-- info: 'Whir.finalCheck_knowledgeTerminal' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Whir.finalCheck_knowledgeTerminal

/-- info: 'Whir.finalCheckKnowledgeStateFunction_extractAlong' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Whir.finalCheckKnowledgeStateFunction_extractAlong

/-- info: 'Whir.finalCheckKnowledgeStateFunction_locallyBounded' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Whir.finalCheckKnowledgeStateFunction_locallyBounded

/-- info: 'Whir.finalCheck_rbrKnowledgeSoundness' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Whir.finalCheck_rbrKnowledgeSoundness

/-- info: 'Whir.finalCheckBatched_knowledgeTerminal' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Whir.finalCheckBatched_knowledgeTerminal

/-- info: 'Whir.finalCheckBatchedKnowledgeStateFunction_extractAlong' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Whir.finalCheckBatchedKnowledgeStateFunction_extractAlong

/-- info: 'Whir.prob_finalCheckBatchedBad_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Whir.prob_finalCheckBatchedBad_le

/-- info: 'Whir.finalCheckBatchedKnowledgeStateFunction_locallyBounded' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Whir.finalCheckBatchedKnowledgeStateFunction_locallyBounded

/-- info: 'Whir.finalCheckBatched_rbrKnowledgeSoundness' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Whir.finalCheckBatched_rbrKnowledgeSoundness

/-- info: 'Whir.finalCheckBatchedOfList_knowledgeTerminal' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Whir.finalCheckBatchedOfList_knowledgeTerminal

/-- info: 'Whir.finalCheckBatchedOfListKnowledgeStateFunction_extractAlong' depends on axioms:
[propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Whir.finalCheckBatchedOfListKnowledgeStateFunction_extractAlong

/-- info: 'Whir.prob_finalCheckBatchedOfListBad_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Whir.prob_finalCheckBatchedOfListBad_le

/-- info: 'Whir.finalCheckBatchedOfListKnowledgeStateFunction_locallyBounded' depends on axioms:
[propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Whir.finalCheckBatchedOfListKnowledgeStateFunction_locallyBounded

/-- info: 'Whir.finalCheckBatchedOfList_rbrKnowledgeSoundness' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Whir.finalCheckBatchedOfList_rbrKnowledgeSoundness

/-- info: 'Whir.finalCheckBatchedFor_knowledgeTerminal' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Whir.finalCheckBatchedFor_knowledgeTerminal

/-- info: 'Whir.finalCheckBatchedForKnowledgeStateFunction_extractAlong' depends on axioms:
[propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Whir.finalCheckBatchedForKnowledgeStateFunction_extractAlong

/-- info: 'Whir.prob_finalCheckBatchedForBad_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Whir.prob_finalCheckBatchedForBad_le

/-- info: 'Whir.finalCheckBatchedForKnowledgeStateFunction_locallyBounded' depends on axioms:
[propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Whir.finalCheckBatchedForKnowledgeStateFunction_locallyBounded

/-- info: 'Whir.finalCheckBatchedFor_rbrKnowledgeSoundness' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Whir.finalCheckBatchedFor_rbrKnowledgeSoundness

/-- info: 'Whir.tail_rbrKnowledgeSoundness' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Whir.tail_rbrKnowledgeSoundness

/-- info: 'Whir.tailKnowledgeStateFunction_extractAlong' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Whir.tailKnowledgeStateFunction_extractAlong

/-- info: 'Whir.tailRoundKnowledgeStateFunction_locallyBounded' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Whir.tailRoundKnowledgeStateFunction_locallyBounded

/-- info: 'Whir.tailKnowledgeStateFunction_locallyBounded' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Whir.tailKnowledgeStateFunction_locallyBounded

/-- info: 'Whir.terminal_knowledgeTerminal' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Whir.terminal_knowledgeTerminal

/-- info: 'Whir.terminalKnowledgeStateFunction_extractAlong' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Whir.terminalKnowledgeStateFunction_extractAlong

/-- info: 'Whir.terminalKnowledgeStateFunction_locallyBounded' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Whir.terminalKnowledgeStateFunction_locallyBounded

/-- info: 'Whir.terminal_rbrKnowledgeSoundness' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Whir.terminal_rbrKnowledgeSoundness

end WhirSecurityStagesTest
