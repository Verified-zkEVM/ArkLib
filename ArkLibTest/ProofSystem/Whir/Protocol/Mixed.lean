/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
import ArkLibTest.ProofSystem.Whir.Protocol

/-!
# A WHIR telescope with an ordinary level and an overflow level

Tests of `ArkLib.ProofSystem.Whir.Protocol.Chain` and
`ArkLib.ProofSystem.Whir.Protocol.OverflowSecurity` on the telescope
`.cons first (.overflow split (.nil OnePoint.code))`. The ordinary level folds the eight-entry
message of `whir17` once and commits two rows on the two points of `Overflow.dom`. The overflow
level folds the row bit, commits the low coefficient on one point and sends the high coefficient
in the clear. The one-point stage closes the run.

* The verifier accepts the honest run. It rejects a transcript with a changed high coefficient
  and the honest run on a false claim.
* `complete` proves `WhirComplete`, and `whir_perfectlyComplete` applies.
* `split_secure` proves `OverflowSecurity` for the overflow level, which has one fold, and
  `split_rbrKnowledgeSoundness` applies `overflowStep_rbrKnowledgeSoundness` to it.

## References

* `ArkLibTest.ProofSystem.Whir.Protocol` supplies the first level, the two-point overflow level
  with no fold, and the one-point closing stage.
-/

namespace WhirProtocolTest.Mixed

open Whir Interactive Interactive.Choreo Interaction OracleComp ReedSolomon
open scoped ENNReal

private instance : Fact (Nat.Prime 17) := ⟨by decide⟩

/-- The level of `whir17`, committing to two rows on the two points of `Overflow.dom`. -/
abbrev first : LevelSpec F17 1 1 C2 Overflow.E.toEvaluableCode := { level17 with }

/-- The overflow level of `Overflow.level` with one fold. It folds the row bit of the two-point
word, commits the low coefficient on one point and sends the high coefficient. -/
abbrev split : OverflowSpec F17 1 0 1 Overflow.E.toEvaluableCode OnePoint.code :=
  { Overflow.level with }

/-- The one-point instance with the ordinary level and the overflow level in front. -/
abbrev mixed : WhirSpec F17 D6 1 C2 :=
  { OnePoint.config with levels := .cons first (.overflow split (.nil OnePoint.code)) }

/-- The scalar round of the overflow level draws no pre-challenge. -/
instance : SampleableType split.R.PreChal := inferInstanceAs (SampleableType PUnit.{1})
/-- The scalar round of the overflow level draws a field element. -/
instance : SampleableType split.R.Chal := inferInstanceAs (SampleableType F17)

/-- The levels of `mixed` have uniform challenges. This instance unfolds the recursion of
`whirLevelsSpec`, which instance search does not unfold. -/
instance : HasUniformChallenges (whirLevelsSpec mixed.levels) :=
  inferInstanceAs (HasUniformChallenges
    (PFunctor.FreeM.append (levelSpec first) fun _ =>
      PFunctor.FreeM.append (overflowSpec split) fun _ => OracleProtocolSpec.done))

/-- The honest run of `whir mixed` on the claim `cl`, the word `word8` and the message `m8`, with
the coins of `run17`. -/
def run (cl : LinearClaim F17 (1 + (1 + 1))) :=
  let draw : QueryImpl (challengeSpec oracleRoles (whirSpec mixed)) Id :=
    ⟨fun c => simulateQ verifierCoins17 (uniformDraw (whirSpec mixed) c)⟩
  simulateQ (coins17 + draw) ((Choreo.oracleReduction (whir mixed)).runOutcome cl word8 m8)

/-- The names of the checks that fail when the verifier replays `t` on `cl`. -/
def failed (cl : LinearClaim F17 (1 + (1 + 1))) (t : OracleTranscript (whirSpec mixed)) :
    List String :=
  (((whir mixed cl).eval word8 t).1.filter (!·.holds)).map (·.name)

/-- The transcript `t` with the high coefficient of the overflow level increased by one. -/
def withHigh (t : OracleTranscript (whirSpec mixed)) : OracleTranscript (whirSpec mixed) :=
  let ⟨p₁, m₁, c₁, w₁, q₁, s₁, pad, p₂, m₂, c₂, low, high, rest⟩ := t
  ⟨p₁, m₁, c₁, w₁, q₁, s₁, pad, p₂, m₂, c₂, low, (show Fin 1 → F17 from high) + 1, rest⟩

/-! ## Runs -/

-- The verifier accepts the honest run and no check fails.
/-- info: ([], true) -/
#guard_msgs in
#eval (failed cl8 (run cl8).1, (run cl8).2.2.isSome)

-- A changed high coefficient fails a check. The verifier rejects the honest run on a false claim.
/-- info: (["direct sum"], ["direct sum"], false) -/
#guard_msgs in
#eval (failed cl8 (withHigh (run cl8).1), failed bad8 (run bad8).1, (run bad8).2.2.isSome)

/-! ## Completeness -/

/-- The first level maps rows of four coefficients to two rows of two, and its four claims fit the
arity. -/
private theorem first_complete : LevelComplete first 4 2 where
  encoding := ⟨ProductEncoding.monomial dom17 2, rfl, rfl, FoldingRound.scalar_complete _⟩
  headroom := le_rfl
  rows _ _ := rowsSupportLT_two_pow (c := 1) 1 _
  arity ch := by
    change 1 + 0 * 1 + (List.ofFn ch).length ≤ 4
    simp

/-- The overflow level maps rows of two coefficients to the one-point rows. -/
private theorem split_complete : OverflowComplete split 2 1 where
  encoding := extendZero_monomial le_rfl Overflow.dom
  complete := FoldingRound.scalar_complete Overflow.E
  headroom := le_rfl
  rows _ _ := rowsSupportLT_two_pow (c := 0) 0 _
  arity _ := le_rfl

/-- The mixed telescope is complete on every message. -/
theorem complete : WhirComplete mixed 4 :=
  ⟨1, ⟨2, first_complete, ⟨1, split_complete, rfl⟩⟩,
    ⟨⟨OnePoint.E, rfl, rfl, FoldingRound.scalar_complete OnePoint.E⟩, le_rfl,
      by intro h; cases h⟩⟩

/-- The composed completeness theorem applies to the mixed telescope. -/
example : PerfectlyComplete (whir mixed) (honestRel C2 1 4) closeHonestOut :=
  whir_perfectlyComplete mixed complete

/-! ## Security of the overflow level with one fold -/

/-- Every threshold is two: the working code has two points and the scalar fold loses
nothing. -/
def splitBounds : OverflowBounds split 2 1 where
  d := 1
  padList := 1
  foldList _ := 1
  listSize := 1

/-- The scalar agreement error at the fold. The fixed read misses nothing. -/
noncomputable def splitErrors : StageErrors where
  foldErr _ := scalarMcaError Overflow.dom 1 2 0
  missErr := 0

/-- Agreement on both points determines the rows of a two-point word. -/
private theorem unique2 (k : ℕ) (f : Fin 2 → Fin (2 ^ k) → F17) :
    (candidates Overflow.E.toEvaluableCode k 2 f).card ≤ 1 := by
  have eq (m) (hm : m ∈ candidates Overflow.E.toEvaluableCode k 2 f) :
      Overflow.E.toEvaluableCode.interleavedWord k m = f := by
    have h := (mem_candidates ..).mp hm
    let good := Finset.univ.filter fun x => Overflow.E.toEvaluableCode.interleavedWord k m x = f x
    have he := Finset.eq_univ_of_card good (le_antisymm (Finset.card_le_univ good)
      (by simpa [Overflow.D] using (show 2 ≤ good.card from h)))
    funext x
    have hx : x ∈ good := by rw [he]; exact Finset.mem_univ _
    exact (Finset.mem_filter.mp hx).2
  exact Finset.card_le_one.mpr fun a ha b hb =>
    Overflow.E.toEvaluableCode.interleavedWord_injective
      (Overflow.E.enc_injective (by simp [Overflow.D])) k ((eq a ha).trans (eq b hb).symm)

/-- The overflow level with one fold satisfies the hypotheses of its soundness theorem. Every
candidate list has at most one entry, the fold has the scalar agreement error, and the fixed read
of both points misses no set below the threshold. -/
theorem split_secure : OverflowSecurity split splitBounds splitErrors where
  threshold j hj := by
    obtain rfl : j = 0 := by omega
    decide
  encoding := extendZero_monomial le_rfl Overflow.dom
  padList _ f := unique2 1 f
  initialSupport h := nomatch h
  claimSoundness j _ := FoldingRound.scalar_claimSoundness j
  mca j _ := by
    let : Subsingleton split.R.PreChal := inferInstanceAs (Subsingleton PUnit.{1})
    exact FoldingRound.McaBoundAt.of_subsingleton split.R
      (FoldingRound.scalar_mcaBound_scalarMcaError (c := 1) Overflow.dom j 1 2)
  lift j _ := FoldingRound.SupportedLift.full split.R Overflow.E j 1 2 rfl (by decide)
    (FoldingRound.RowLiftCompat.of_growth_zero (FoldingRound.scalar_complete Overflow.E j) rfl)
    (FoldingRound.scalar_nonExceptionalWitnessLift Overflow.dom j 1 2)
  foldList j _ _ := unique2 (j + 1) _
  newList := OnePoint.unique 0
  unique _ := le_rfl
  coversIdx h := nomatch h
  collision h := nomatch h
  miss good h := by
    have hlt : good.card < Fintype.card (Fin 2) := by simpa using (show good.card < 2 from h)
    change ((PositionSampler.full (Fin 2)).missCount good : ℝ≥0∞) / Fintype.card Unit ≤ 0
    rw [PositionSampler.full_miss_eq_zero good (good.card_lt_iff_ne_univ.mp hlt)]
    simp
  zeroEvading := BatchSchedule.power_isZeroEvading 3
  reachable := by intros; trivial

/-- Round-by-round knowledge soundness of the overflow level with one fold, from the two-point
word to the one-point word. -/
theorem split_rbrKnowledgeSoundness :
    (oracleVerifier (overflowStep split)).rbrKnowledgeSoundness
      (wordRel Overflow.E.toEvaluableCode 1 2) (fun _ _ => wordRel OnePoint.code 0 1)
      (overflowRbrError split splitBounds splitErrors) :=
  overflowStep_rbrKnowledgeSoundness split splitBounds splitErrors split_secure

/--
info: 'WhirProtocolTest.Mixed.complete' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms complete

/--
info: 'WhirProtocolTest.Mixed.split_secure' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms split_secure

/--
info: 'WhirProtocolTest.Mixed.split_rbrKnowledgeSoundness' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms split_rbrKnowledgeSoundness

end WhirProtocolTest.Mixed
