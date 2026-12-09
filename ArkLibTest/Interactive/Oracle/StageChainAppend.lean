/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
import ArkLib.ProofSystem.Sumcheck.Relative
import Mathlib.Algebra.Field.ZMod

/-!
# Appending composed stage chains

These tests split the relative Sum-check (`Sumcheck.Relative`) into chains and append them with
`StageChain.Composed.appendFree` and `StageChain.Composed.append`. `head m k` runs the first `k`
rounds on a polynomial in `m + k` variables and stops at a claim with `m` variables, and
`Sumcheck.Relative.chain` runs the remaining `m` rounds.

The symbolic tests derive the security of the appended chains from that of the parts, with no
transcript or index arithmetic:

* `twoPart m k`, `head m k` then `chain m`, is perfectly complete by
  `StageChain.Provers.completeness_append`, and sound with error `(k + m) • (deg / |R|)` by
  `StageChain.RbrSoundnessStages.soundness_append`.
* `threePart m k₂ k₁`, `head (m + k₂) k₁` then `head m k₂` then `chain m`, gets its provers,
  stages, error bounds and challenge counts by applying the `append` lemmas part by part, then
  `StageChain.Provers.completeness` and `StageChain.RbrSoundnessStages.soundness` once.

The concrete tests run the appended honest prover against the appended verifier over `ZMod 7` on
the polynomial `1 + 2x₀ + 3x₁ + x₀x₁` from the Sum-check tests, with challenges `3` and `5`. The
appended chain accepts the true claim `1` with the final claim `f(3, 5) = 2` and rejects `2`. A
query to the final oracle of the `appendFree` chain makes one query, to `f` at `(3, 5)`. Through
`append` the same query first runs the accepted-statement program of the head, which queries the
head's round message.
-/

namespace Interactive.StageChainAppendTests

open CPoly Interactive Interaction OracleComp OracleSpec Sumcheck.Relative
open scoped ENNReal NNReal

/-! ### Chains that stop early -/

section Chains

variable {R : Type} [CommSemiring R] [DecidableEq R] [Nontrivial R] [SampleableType R]
  (deg : ℕ) {d : ℕ} (D : Fin d → R)

/-- One Sum-check round as a segment of a chain that stops at `m` variables: `round` from
`m + (k + 1)` variables, in front of a `Free` chain from `m + k` variables. -/
def headSegment (m k : ℕ) (t : StageChain.Composed R (input R deg (m + k)) R (input R deg m))
    (ht : t.Free) :
    (c : StageChain.Composed R (input R deg (m + (k + 1))) R (input R deg m)) × c.Free :=
  StageChain.Composed.consFreeSeg (roundProtocol R deg)
    (Choreo.oracleVerifier (round deg D (m + k))) (draw R deg)
    (Choreo.oracleAccepts (round deg D (m + k)))
    ((Choreo.oracleVerifier (round deg D (m + k))).outputMap 0) (fun _ => rfl) t ht

/-- The count-down iteration of `headSegment`, with the chain and its `Free` evidence. -/
def headFree (m k : ℕ) :
    (c : StageChain.Composed R (input R deg (m + k)) R (input R deg m)) × c.Free :=
  StageChain.Composed.iterateDownFree (StmtIn := fun _ => R) (B := fun k => input R deg (m + k))
    (headSegment deg D m) (.nil _) (StageChain.Composed.nil_free _) k

/-- **The first `k` Sum-check rounds** on a polynomial in `m + k` variables, from claims with
`m + k` variables to claims with `m`. -/
def head (m k : ℕ) : StageChain.Composed R (input R deg (m + k)) R (input R deg m) :=
  (headFree deg D m k).1

/-- The `Free` evidence of `chain`, which `iterateDownFree` returns with it. -/
def chainFree (m : ℕ) : (chain deg D m).Free :=
  (StageChain.Composed.iterateDownFree (StmtIn := fun _ => R) (B := input R deg)
    (roundSegment deg D) (.nil _) (StageChain.Composed.nil_free _) m).2

/-- **Sum-check in two chains**: the first `k` rounds, then `chain` on the remaining `m`
variables, appended with `appendFree`. -/
def twoPart (m k : ℕ) : StageChain.Composed R (input R deg (m + k)) R (input R deg 0) :=
  (head deg D m k).appendFree (headFree deg D m k).2 (chain deg D m) (chainFree deg D m)

/-- `twoPart` appended with `append`, whose output map reruns the head's accepted-statement
program. -/
def twoPartQueried (m k : ℕ) : StageChain.Composed R (input R deg (m + k)) R (input R deg 0) :=
  (head deg D m k).append (chain deg D m)

/-- **Sum-check in three chains**: `k₁` rounds, then `k₂` rounds, then `chain` on the remaining
`m` variables. The inner `appendFree` is `Free` by `appendFree_free`, which lets `appendFree`
append it again. -/
def threePart (m k₂ k₁ : ℕ) :
    StageChain.Composed R (input R deg (m + k₂ + k₁)) R (input R deg 0) :=
  (head deg D (m + k₂) k₁).appendFree (headFree deg D (m + k₂) k₁).2
    ((head deg D m k₂).appendFree (headFree deg D m k₂).2 (chain deg D m) (chainFree deg D m))
    (StageChain.Composed.appendFree_free _ _ _ _)

/-! ### Completeness -/

/-- The honest provers of `head`, one `round` prover per stage, each with error `0`. -/
def headProvers (m k : ℕ) :
    StageChain.Provers {q : (R × Input R deg m) × Unit | q.1 ∈ sumcheckLang deg D m}
      (head deg D m k).chain Unit {q | q.1 ∈ sumcheckLang deg D (m + k)} :=
  StageChain.Provers.iterateDown (c := fun k => (head deg D m k).chain) (W := fun _ => Unit)
    (R := fun k => {q | q.1 ∈ sumcheckLang deg D (m + k)})
    (fun k Ps => .cons _ (Choreo.oracleProver (round deg D (m + k))) 0 fun _ => Ps) .nil k

theorem headProvers_complete (m k : ℕ) : (headProvers deg D m k).Complete :=
  StageChain.Provers.iterateDown_complete _ _ (fun k _ hPs => by
    exact StageChain.Provers.complete_cons _ _ _ _ (round_completeness deg D (m + k))
      fun _ => hPs) (by exact trivial) k

theorem headProvers_error (m k : ℕ) : (headProvers deg D m k).error = 0 := by
  have h : (headProvers deg D m k).error ≤ k • 0 + 0 :=
    StageChain.Provers.iterateDown_error_le _ _ (fun _ _ => by
      exact (StageChain.Provers.error_cons _ _ _ _).trans_le
        (add_le_add le_rfl (iSup_le fun _ => le_rfl))) k
  simpa using h

theorem provers_complete (m : ℕ) : (provers deg D m).Complete :=
  StageChain.Provers.iterateDown_complete _ _ (fun k _ hPs => by
    exact StageChain.Provers.complete_cons _ _ _ _ (round_completeness deg D k)
      fun _ => hPs) (by exact trivial) m

theorem provers_error (m : ℕ) : (provers deg D m).error = 0 := by
  have h : (provers deg D m).error ≤ m • 0 + 0 :=
    StageChain.Provers.iterateDown_error_le _ _ (fun _ _ => by
      exact (StageChain.Provers.error_cons _ _ _ _).trans_le
        (add_le_add le_rfl (iSup_le fun _ => le_rfl))) m
  simpa using h

/-- **Perfect completeness of `twoPart`**, from that of its parts by
`StageChain.Provers.completeness_append`. -/
theorem twoPart_completeness (m k : ℕ)
    (challenges : QueryImpl (challengeSpec oracleRoles (twoPart deg D m k).chain.protocol)
      ProbComp) :
    (((headProvers deg D m k).append (provers deg D m)).reduction
        (twoPart deg D m k).compatibility).completeness (.ofStateless challenges)
      {q | q.1 ∈ sumcheckLang deg D (m + k)} {q | q.1 ∈ sumcheckLang deg D 0} 0 := by
  have h := StageChain.Provers.completeness_append (headProvers deg D m k) (provers deg D m)
    (headProvers_complete deg D m k) (provers_complete deg D m)
    (twoPart deg D m k).compatibility challenges
  rwa [headProvers_error, provers_error, add_zero] at h

/-- The same provers serve `twoPartQueried`, which has the same chain. -/
theorem twoPartQueried_completeness (m k : ℕ)
    (challenges : QueryImpl (challengeSpec oracleRoles (twoPartQueried deg D m k).chain.protocol)
      ProbComp) :
    (((headProvers deg D m k).append (provers deg D m)).reduction
        (twoPartQueried deg D m k).compatibility).completeness (.ofStateless challenges)
      {q | q.1 ∈ sumcheckLang deg D (m + k)} {q | q.1 ∈ sumcheckLang deg D 0} 0 := by
  have h := StageChain.Provers.completeness_append (headProvers deg D m k) (provers deg D m)
    (headProvers_complete deg D m k) (provers_complete deg D m)
    (twoPartQueried deg D m k).compatibility challenges
  rwa [headProvers_error, provers_error, add_zero] at h

/-- The honest provers of `threePart`, appended part by part. -/
noncomputable def threePartProvers (m k₂ k₁ : ℕ) :
    StageChain.Provers {q : (R × Input R deg 0) × Unit | q.1 ∈ sumcheckLang deg D 0}
      (threePart deg D m k₂ k₁).chain Unit {q | q.1 ∈ sumcheckLang deg D (m + k₂ + k₁)} :=
  (headProvers deg D (m + k₂) k₁).append ((headProvers deg D m k₂).append (provers deg D m))

/-- **Perfect completeness of `threePart`.** `complete_append` and `error_append_le` give
completeness and the error part by part, and `StageChain.Provers.completeness` applies once. -/
theorem threePart_completeness (m k₂ k₁ : ℕ)
    (challenges : QueryImpl (challengeSpec oracleRoles (threePart deg D m k₂ k₁).chain.protocol)
      ProbComp) :
    ((threePartProvers deg D m k₂ k₁).reduction
        (threePart deg D m k₂ k₁).compatibility).completeness (.ofStateless challenges)
      {q | q.1 ∈ sumcheckLang deg D (m + k₂ + k₁)} {q | q.1 ∈ sumcheckLang deg D 0} 0 := by
  have hcomplete : (threePartProvers deg D m k₂ k₁).Complete :=
    StageChain.Provers.complete_append _ _ (headProvers_complete deg D (m + k₂) k₁)
      (StageChain.Provers.complete_append _ _ (headProvers_complete deg D m k₂)
        (provers_complete deg D m))
  have herror : (threePartProvers deg D m k₂ k₁).error ≤ 0 + (0 + 0) :=
    (StageChain.Provers.error_append_le _ _).trans <| add_le_add
      (headProvers_error deg D (m + k₂) k₁).le
      ((StageChain.Provers.error_append_le _ _).trans <| add_le_add
        (headProvers_error deg D m k₂).le (provers_error deg D m).le)
  exact OracleReduction.completeness_mono
    ((threePartProvers deg D m k₂ k₁).completeness _ hcomplete challenges)
    (by simpa using herror)

/-! ### Challenge counts -/

/-- Every path of `head m k` meets at most `k` challenges, one per round. -/
theorem card_challengeNodesOn_head (m k : ℕ)
    (path : PFunctor.FreeM.Path (head deg D m k).chain.protocol) :
    (challengeNodesOn oracleRoles (head deg D m k).chain.protocol path).card ≤ k := by
  simpa using card_challengeNodesOn_countdown_le (fun k => (head deg D m k).chain.protocol)
    (fun _ => roundProtocol R deg) (fun _ => rfl) (fun _ => 1) 0
    (fun _ path => by
      rcases path with ⟨g, r, ⟨⟩⟩
      rw [card_challengeNodesOn_sender rfl, card_challengeNodesOn_receiver rfl,
        challengeNodesOn_pure, Finset.card_empty])
    (fun _ => Nat.le_of_eq rfl) k path

end Chains

/-! ### Soundness -/

section Soundness

variable {R : Type} [CommSemiring R] [DecidableEq R] [IsDomain R] [Fintype R] [SampleableType R]
  (deg : ℕ) {d : ℕ} (D : Fin d → R)

/-- The round-by-round soundness certificate of `head`: `round_rbrSoundness` at every stage. -/
noncomputable def headStages (m k : ℕ) :
    StageChain.RbrSoundnessStages (sumcheckLang deg D m) (head deg D m k).chain
      (sumcheckLang deg D (m + k)) :=
  StageChain.RbrSoundnessStages.iterateDown (c := fun k => (head deg D m k).chain)
    (L := fun k => sumcheckLang deg D (m + k))
    (fun k T => .cons _ (Choreo.oracleAccepts (round deg D (m + k))) _
      (round_rbrSoundness deg D (m + k)) fun _ => T) .nil k

theorem headStages_errorsLE (m k : ℕ) :
    (headStages deg D m k).StageErrorsLE (((deg : ℝ≥0) / Fintype.card R : ℝ≥0) : ℝ≥0∞) :=
  StageChain.RbrSoundnessStages.iterateDown_errorsLE _ _
    (fun _ _ hT => by exact ⟨fun _ => le_rfl, fun _ => hT⟩) (by exact trivial) k

theorem rbrStages_errorsLE (m : ℕ) :
    (rbrStages deg D m).StageErrorsLE (((deg : ℝ≥0) / Fintype.card R : ℝ≥0) : ℝ≥0∞) :=
  StageChain.RbrSoundnessStages.iterateDown_errorsLE _ _
    (fun _ _ hT => by exact ⟨fun _ => le_rfl, fun _ => hT⟩) (by exact trivial) m

/-- **Round-by-round soundness of `twoPart`**, where every challenge keeps the error of its round
(`StageChain.RbrSoundnessStages.error_append`). -/
theorem twoPart_rbrSoundness (m k : ℕ) :
    (twoPart deg D m k).verifier.rbrSoundness (sumcheckLang deg D (m + k)) (sumcheckLang deg D 0)
      ⟨(twoPart deg D m k).chain.draw⟩
      ((headStages deg D m k).append (rbrStages deg D m)).error :=
  StageChain.RbrSoundnessStages.rbrSoundness_append (headStages deg D m k) (rbrStages deg D m)
    (twoPart deg D m k).compatibility

/-- **Soundness of `twoPart`** with error `(k + m) • (deg / |R|)`, from the stages, error bounds
and challenge counts of its two parts. -/
theorem twoPart_soundness (m k : ℕ) :
    (twoPart deg D m k).verifier.soundness (.ofStateless ⟨(twoPart deg D m k).chain.draw⟩)
      (sumcheckLang deg D (m + k)) (sumcheckLang deg D 0)
      ((k + m) • (((deg : ℝ≥0) / Fintype.card R : ℝ≥0) : ℝ≥0∞)) :=
  StageChain.RbrSoundnessStages.soundness_append (headStages deg D m k) (rbrStages deg D m)
    (headStages_errorsLE deg D m k) (rbrStages_errorsLE deg D m)
    (card_challengeNodesOn_head deg D m k) (card_challengeNodesOn_chain deg D m)
    (twoPart deg D m k).compatibility

/-- **Soundness of `threePart`** with error `(k₁ + (k₂ + m)) • (deg / |R|)`. The stages, the
error bounds and the challenge counts are appended part by part, and
`StageChain.RbrSoundnessStages.soundness` applies once. -/
theorem threePart_soundness (m k₂ k₁ : ℕ) :
    (threePart deg D m k₂ k₁).verifier.soundness
      (.ofStateless ⟨(threePart deg D m k₂ k₁).chain.draw⟩) (sumcheckLang deg D (m + k₂ + k₁))
      (sumcheckLang deg D 0)
      ((k₁ + (k₂ + m)) • (((deg : ℝ≥0) / Fintype.card R : ℝ≥0) : ℝ≥0∞)) :=
  StageChain.RbrSoundnessStages.soundness (threePart deg D m k₂ k₁)
    ((headStages deg D (m + k₂) k₁).append ((headStages deg D m k₂).append (rbrStages deg D m)))
    (StageChain.RbrSoundnessStages.stageErrorsLE_append _ _ (headStages_errorsLE deg D _ _)
      (StageChain.RbrSoundnessStages.stageErrorsLE_append _ _ (headStages_errorsLE deg D _ _)
        (rbrStages_errorsLE deg D m)))
    (StageChain.Composed.card_challengeNodesOn_append_le _ _ (card_challengeNodesOn_head deg D _ _)
      (StageChain.Composed.card_challengeNodesOn_append_le _ _
        (card_challengeNodesOn_head deg D _ _) (card_challengeNodesOn_chain deg D m)))

end Soundness

/-! ### Running the appended chain -/

section Run

/-- The test field `ZMod 7`. -/
abbrev F := ZMod 7

/-- `7` is prime, which gives `ZMod 7` its field structure. -/
instance : Fact (Nat.Prime 7) := ⟨by decide⟩

/-- The evaluation domain `{0, 1}`. -/
def D : Fin 2 → F := ![0, 1]

/-- The polynomial `1 + 2x₀ + 3x₁ + x₀x₁`, with sum `1` over `{0, 1}²`. -/
def f : Input F 1 2 :=
  ⟨1 + CMvPolynomial.C 2 * CMvPolynomial.X 0 + CMvPolynomial.C 3 * CMvPolynomial.X 1 +
    CMvPolynomial.X 0 * CMvPolynomial.X 1, by decide +kernel⟩

/-- The challenge handler of one round, which answers `r`. -/
def roundChallenge (r : F) (c : ChallengeNode oracleRoles (roundProtocol F 1)) :
    Id (challengeSpec oracleRoles (roundProtocol F 1) c) :=
  match c with
  | ⟨.inl ⟨⟩, h⟩ => nomatch h
  | ⟨.inr ⟨_, .inl ⟨⟩⟩, _⟩ => pure r
  | ⟨.inr ⟨_, .inr ⟨⟨⟩, n⟩⟩, _⟩ => n.elim

/-- The challenge handler of one round followed by no stages, which answers `r`. -/
def oneRoundChallenges (r : F)
    (c : ChallengeNode oracleRoles ((roundProtocol F 1).append fun _ => .pure ⟨⟩)) :
    Id (challengeSpec oracleRoles ((roundProtocol F 1).append fun _ => .pure ⟨⟩) c) :=
  combineDraw oracleRoles (roundProtocol F 1) (fun _ => .pure ⟨⟩) (roundChallenge r)
    (fun _ c => nomatch c.val) c

/-- The challenge handler of `twoPart 1 1`, which answers `r₀` in the head and `r₁` in the
chain, combined as `StageChain.Composed.draw_append` combines the draws. -/
def twoPartChallenges (r₀ r₁ : F) :
    QueryImpl (challengeSpec oracleRoles (twoPart 1 D 1 1).chain.protocol) Id where
  toFun := combineDraw oracleRoles (head 1 D 1 1).chain.protocol _ (oneRoundChallenges r₀)
    fun _ => oneRoundChallenges r₁

/-- The public coins, which the honest prover never reads. -/
def coins : QueryImpl unifSpec Id where
  toFun n := pure ⟨0, Nat.zero_lt_succ n⟩

/-- The appended honest prover of `twoPart 1 1`, written as `StageChain.Provers.prover_append`
states it: the head's chain prover, then the chain's prover from the claim it hands over.
`StageChain.Provers.append` itself is noncomputable because it stores the error. -/
def twoPartProver : OracleProver (twoPart 1 D 1 1).chain.protocol F (input F 1 2) Unit F
    (input F 1 0) Unit := fun t g w =>
  Generic.ProverStrategy.append (s₂ := fun _ => (chain 1 D 1).chain.protocol)
    ((headProvers 1 D 1 1).prover t g w) fun _ mid =>
      pure ((provers 1 D 1).prover mid.1.1 mid.1.2 mid.2)

/-- `twoPartProver` is the prover of the appended provers. -/
theorem twoPartProver_eq :
    twoPartProver = ((headProvers 1 D 1 1).append (provers 1 D 1)).prover :=
  funext fun t => funext fun g => funext fun w =>
    (StageChain.Provers.prover_append (headProvers 1 D 1 1) (provers 1 D 1) t g w).symm

/-- Run the appended honest prover against the appended verifier on the claim `t` about `f`,
with challenges `3` and `5`. -/
def runTwoPart (t : F) :=
  simulateQ (coins + twoPartChallenges 3 5)
    ((⟨twoPartProver, (twoPart 1 D 1 1).verifier⟩ :
      OracleReduction (twoPart 1 D 1 1).chain.protocol F (input F 1 2) Unit F (input F 1 0)
        Unit).runOutcome t f ())

-- The appended chain accepts, and the final claim is `f(3, 5) = 2`, the value of the final
-- oracle.
/-- info: true -/
#guard_msgs in
#eval
  match (runTwoPart 1).2.2 with
  | some (claim, final) =>
    claim == 2 && claim == f.val.eval ![3, 5] && final.val.eval Fin.elim0 == claim
  | none => false

-- The appended chain rejects the wrong claim `2`.
/-- info: true -/
#guard_msgs in
#eval (runTwoPart 2).2.2.isNone

/-- The honest transcript of `twoPart 1 1` on `f`, with challenges `3` and `5`. -/
def honestTranscript : OracleTranscript (twoPart 1 D 1 1).chain.protocol :=
  ⟨roundMessage 1 D f, (3 : F), roundMessage 1 D ((fixFirstVar (3 : F)).f f), (5 : F), ⟨⟩⟩

/-- Answer one query to the final oracle of an appended chain from `f` and the honest messages,
and log every query it makes: `some x` for the input query at `x`, `none` for a query to a round
message. -/
def finalQueryLog (c : StageChain.Composed F (input F 1 2) F (input F 1 0))
    (tr : OracleTranscript c.chain.protocol) : F × List (Option (F × F)) :=
  let data : (pathBundle (input F 1 2) c.chain.protocol (toView _ tr).path).Data :=
    (f, viewMessages _ tr)
  let log : QueryImpl (pathBundle (input F 1 2) c.chain.protocol (toView _ tr).path).spec
      (StateM (List (Option (F × F)))) := ⟨fun q => do
    modify (· ++ [match q with | .inl x => some (x 0, x 1) | .inr _ => none])
    pure (OracleBundle.answer _ data q)⟩
  (simulateQ log ((c.verifier.outputMap 1 (toView _ tr)).impl Fin.elim0)).run []

-- Through `appendFree`, the final oracle answers `f(3, 5) = 2` with one query, to the input
-- oracle at `(3, 5)`.
/-- info: true -/
#guard_msgs in
#eval finalQueryLog (twoPart 1 D 1 1) honestTranscript == (2, [some (3, 5)])

-- Through `append`, the same answer first runs the head's accepted-statement program, which
-- queries the head's round message before the input oracle.
/-- info: true -/
#guard_msgs in
#eval
  let (answer, log) := finalQueryLog (twoPartQueried 1 D 1 1) honestTranscript
  answer == 2 && log.contains none && log.getLast? == some (some (3, 5))

end Run

end Interactive.StageChainAppendTests
