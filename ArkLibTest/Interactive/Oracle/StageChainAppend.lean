/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
import ArkLib.ProofSystem.Sumcheck.Round
import ArkLib.Interactive.Security.Composition.RoundByRoundSoundness
import ArkLib.Interactive.Security.Composition.ChainCompleteness
import ArkLib.Interactive.Security.Implications.RoundByRound
import ArkLibTest.Interactive.Security.RoundByRoundComposition
import Mathlib.Algebra.Field.ZMod

/-!
# Appending composed stage chains

These tests build the Sum-check over a summand `S` as stage chains of `Sumcheck.Summand.round` and
append them with `StageChain.Composed.appendFree` and `StageChain.Composed.append`. `chain S D m`
runs `m` rounds from a claim with `m` variables left down to none, as a `StageChain.Composed` built
with `StageChain.Composed.iterateDownFree`. It is a test fixture: the library builds Sum-check as
the `Choreo` loop `Summand.sumcheck`. `head S D m k` runs the first `k` rounds from a claim with
`m + k` variables left and stops at a claim with `m`, and `chain S D m` runs the remaining
`m` rounds.

The symbolic tests derive the security of the appended chains from that of the parts, with no
transcript or index arithmetic:

* `twoPart S D m k`, `head S D m k` then `chain S D m`, is perfectly complete by
  `StageChain.Provers.completeness_append`, and sound with error `(k + m) • (deg / |R|)` by
  `StageChain.RbrSoundnessStages.nonAdaptiveSoundness_append`.
* `threePart S D m k₂ k₁`, `head S D (m + k₂) k₁` then `head S D m k₂` then `chain S D m`, gets
  its provers, stages, error bounds and challenge counts by applying the `append` lemmas part by
  part, then `StageChain.Provers.completeness` and
  `StageChain.RbrSoundnessStages.nonAdaptiveSoundness` once.

The concrete tests run plain Sum-check (`oracleSummand`) over `ZMod 7` on the polynomial
`1 + 2x₀ + 3x₁ + x₀x₁` from the Sum-check tests, with challenges `3` and `5`. They run the appended
honest prover `(Ps₁.append Ps₂).prover` against the appended verifier under `#eval`. The appended
chain accepts the true claim `1` with the final claim `f(3, 5) = 2` and rejects `2`. A query to the
final oracle makes one query, to `f` at `(3, 5)`, through `appendFree` and through `append` alike,
since the accepted-statement program of a round reads its public message and queries no oracle.

A second concrete chain has a suffix whose output map reads its statement. The prefix reads that
statement from the input oracle, and the tests check which input query the final oracle makes for
two different prefix answers.

The last tests append two tagged guessing games from
`ArkLibTest.Interactive.Security.RoundByRoundComposition`, over `Fin 2` and `Fin 3`, with
different witness types before, between and after them. They derive round-by-round knowledge
soundness of the appended chain with
`StageChain.RbrKnowledgeStages.rbrKnowledgeSoundnessUsing_append` and check that the two challenges
keep the errors `1 / 2` and `1 / 3`.
-/

namespace Interactive.StageChainAppendTests

open CPoly Interactive Interaction OracleComp OracleSpec Sumcheck
open scoped ENNReal NNReal

/-! ### Chains that stop early -/

section Chains

variable {R : Type} [CommSemiring R] [DecidableEq R] [Nontrivial R] [SampleableType R]
  {deg : ℕ} (S : Summand R deg) {d : ℕ} (D : Fin d → R)

/-- One Sum-check round as a chain segment: `S.round D k` in front of a `Free` chain `t` from `k`
variables left, with the challenge drawn by `draw`. Since the output oracles of the round do not
depend on the claim (`outputMap_round`), the round is a `consFree` stage and the result is again
`Free`. -/
def roundSegment (k : ℕ)
    (t : StageChain.Composed (R × S.Stmt k) (S.Oracle k) (R × S.Stmt 0) (S.Oracle 0))
    (ht : t.Free) :
    (c : StageChain.Composed (R × S.Stmt (k + 1)) (S.Oracle (k + 1)) (R × S.Stmt 0)
      (S.Oracle 0)) × c.Free :=
  StageChain.Composed.consFreeSeg (roundProtocolSpec R deg) (Choreo.oracleVerifier (S.round D k))
    (draw R deg) (Choreo.oracleAccepts (S.round D k)) (S.roundOutputMap k)
    (S.outputMap_round D k) t ht

/-- The count-down iteration of `roundSegment`, with the chain and its `Free` evidence. -/
def chainFree' (m : ℕ) :
    (c : StageChain.Composed (R × S.Stmt m) (S.Oracle m) (R × S.Stmt 0) (S.Oracle 0)) × c.Free :=
  StageChain.Composed.iterateDownFree (StmtIn := fun k => R × S.Stmt k) (B := S.Oracle)
    (roundSegment S D) (.nil _) (StageChain.Composed.nil_free _) m

/-- **Sum-check as a stage chain**: `m` copies of `S.round D`, from claims with `m` variables left
to claims with none, each drawing its challenge with `$ᵗ R`. -/
def chain (m : ℕ) :
    StageChain.Composed (R × S.Stmt m) (S.Oracle m) (R × S.Stmt 0) (S.Oracle 0) :=
  (chainFree' S D m).1

/-- The honest provers of `chain`, one round prover per stage. -/
def chainProvers (m : ℕ) :
    StageChain.Provers {q : ((R × S.Stmt 0) × (S.Oracle 0).Data) × Unit | q.1 ∈ S.language D 0}
      (chain S D m).chain Unit {q | q.1 ∈ S.language D m} :=
  StageChain.Provers.iterateDown (c := fun k => (chain S D k).chain) (W := fun _ => Unit)
    (R := fun k => {q | q.1 ∈ S.language D k})
    (fun k Ps => .cons _ (Choreo.oracleProver (S.round D k)) fun _ => Ps) .nil m

/-- The provers of `chain` are complete with error `0`, from `round_completeness` at every
stage. -/
theorem chainProvers_complete (m : ℕ) : (chainProvers S D m).Complete 0 :=
  (StageChain.Provers.iterateDown_complete (e := 0) (ε := 0) _ _
    (fun k _ _ hPs => by
      exact StageChain.Provers.complete_cons _ _ _
        (fun challenges => S.relation_top D (W := Unit) (k + 1) ▸ S.relation_top D k ▸
          S.round_completeness D k ⊤ Summand.IsFixInvariant.top (.ofStateless challenges))
        fun _ => hPs)
    (by exact trivial) m).mono (by simp)

/-- Every path of `chain S D m` meets at most `m` challenges, one per round. -/
theorem card_challengeNodesOn_chain (m : ℕ)
    (path : PFunctor.FreeM.Path (chain S D m).chain.protocolSpec) :
    (challengeNodesOn oracleRoles (chain S D m).chain.protocolSpec path).card ≤ m := by
  simpa using card_challengeNodesOn_countdown_le (fun k => (chain S D k).chain.protocolSpec)
    (fun _ => roundProtocolSpec R deg) (fun _ => rfl) (fun _ => 1) 0
    (fun _ path => by
      rcases path with ⟨g, r, ⟨⟩⟩
      rw [card_challengeNodesOn_sender rfl, card_challengeNodesOn_receiver rfl,
        challengeNodesOn_pure, Finset.card_empty])
    (fun _ => Nat.le_of_eq rfl) m path

/-- One Sum-check round as a segment of a chain that stops at `m` variables: `S.round D` from
`m + (k + 1)` variables, in front of a `Free` chain from `m + k` variables. -/
def headSegment (m k : ℕ)
    (t : StageChain.Composed (R × S.Stmt (m + k)) (S.Oracle (m + k)) (R × S.Stmt m) (S.Oracle m))
    (ht : t.Free) :
    (c : StageChain.Composed (R × S.Stmt (m + (k + 1))) (S.Oracle (m + (k + 1))) (R × S.Stmt m)
      (S.Oracle m)) × c.Free :=
  StageChain.Composed.consFreeSeg (roundProtocolSpec R deg)
    (Choreo.oracleVerifier (S.round D (m + k))) (draw R deg)
    (Choreo.oracleAccepts (S.round D (m + k))) (S.roundOutputMap (m + k))
    (S.outputMap_round D (m + k)) t ht

/-- The count-down iteration of `headSegment`, with the chain and its `Free` evidence. -/
def headFree (m k : ℕ) :
    (c : StageChain.Composed (R × S.Stmt (m + k)) (S.Oracle (m + k)) (R × S.Stmt m)
      (S.Oracle m)) × c.Free :=
  StageChain.Composed.iterateDownFree (StmtIn := fun k => R × S.Stmt (m + k))
    (B := fun k => S.Oracle (m + k)) (headSegment S D m) (.nil _)
    (StageChain.Composed.nil_free _) k

/-- **The first `k` Sum-check rounds** over `S`, from claims with `m + k` variables left to
claims with `m`. -/
def head (m k : ℕ) :
    StageChain.Composed (R × S.Stmt (m + k)) (S.Oracle (m + k)) (R × S.Stmt m) (S.Oracle m) :=
  (headFree S D m k).1

/-- The `Free` evidence of `chain S D m`, which `iterateDownFree` returns with it. -/
def chainFree (m : ℕ) : (chain S D m).Free :=
  (chainFree' S D m).2

/-- **Sum-check in two chains**: the first `k` rounds, then `chain S D m` on the remaining `m`
variables, appended with `appendFree`. -/
def twoPart (m k : ℕ) :
    StageChain.Composed (R × S.Stmt (m + k)) (S.Oracle (m + k)) (R × S.Stmt 0) (S.Oracle 0) :=
  (head S D m k).appendFree (headFree S D m k).2 (chain S D m) (chainFree S D m)

/-- `twoPart` appended with `append`, whose output map reruns the head's accepted-statement
program. -/
def twoPartQueried (m k : ℕ) :
    StageChain.Composed (R × S.Stmt (m + k)) (S.Oracle (m + k)) (R × S.Stmt 0) (S.Oracle 0) :=
  (head S D m k).append (chain S D m)

/-- **Sum-check in three chains**: `k₁` rounds, then `k₂` rounds, then `chain S D m` on the
remaining `m` variables. The inner `appendFree` is `Free` by `appendFree_free`, which lets
`appendFree` append it again. -/
def threePart (m k₂ k₁ : ℕ) :
    StageChain.Composed (R × S.Stmt (m + k₂ + k₁)) (S.Oracle (m + k₂ + k₁)) (R × S.Stmt 0)
      (S.Oracle 0) :=
  (head S D (m + k₂) k₁).appendFree (headFree S D (m + k₂) k₁).2
    ((head S D m k₂).appendFree (headFree S D m k₂).2 (chain S D m) (chainFree S D m))
    (StageChain.Composed.appendFree_free _ _ _ _)

/-! ### Completeness -/

/-- The honest provers of `head`, one round prover per stage. -/
def headProvers (m k : ℕ) :
    StageChain.Provers {q : ((R × S.Stmt m) × (S.Oracle m).Data) × Unit | q.1 ∈ S.language D m}
      (head S D m k).chain Unit {q | q.1 ∈ S.language D (m + k)} :=
  StageChain.Provers.iterateDown (c := fun k => (head S D m k).chain) (W := fun _ => Unit)
    (R := fun k => {q | q.1 ∈ S.language D (m + k)})
    (fun k Ps => .cons _ (Choreo.oracleProver (S.round D (m + k))) fun _ => Ps) .nil k

/-- The provers of `head` are complete with error `0`, from `round_completeness` at every
stage. -/
theorem headProvers_complete (m k : ℕ) : (headProvers S D m k).Complete 0 :=
  (StageChain.Provers.iterateDown_complete (e := 0) (ε := 0) _ _
    (fun k _ _ hPs => by
      exact StageChain.Provers.complete_cons _ _ _
        (fun challenges => S.relation_top D (W := Unit) (m + k + 1) ▸ S.relation_top D (m + k) ▸
          S.round_completeness D (m + k) ⊤ Summand.IsFixInvariant.top (.ofStateless challenges))
        fun _ => hPs)
    (by exact trivial) k).mono (by simp)

/-- **Perfect completeness of `twoPart`**, from that of its parts by
`StageChain.Provers.completeness_append`. -/
theorem twoPart_completeness (m k : ℕ)
    (challenges : QueryImpl (challengeSpec oracleRoles (twoPart S D m k).chain.protocolSpec)
      ProbComp) :
    (((headProvers S D m k).append (chainProvers S D m)).reduction
        (twoPart S D m k).compatibility).completeness (.ofStateless challenges)
      {q | q.1 ∈ S.language D (m + k)} {q | q.1 ∈ S.language D 0} 0 :=
  OracleReduction.completeness_mono
    (StageChain.Provers.completeness_append (headProvers S D m k) (chainProvers S D m)
      (headProvers_complete S D m k) (chainProvers_complete S D m)
      (twoPart S D m k).compatibility challenges)
    (add_zero 0).le

/-- The same provers serve `twoPartQueried`, which has the same chain. -/
theorem twoPartQueried_completeness (m k : ℕ)
    (challenges : QueryImpl (challengeSpec oracleRoles (twoPartQueried S D m k).chain.protocolSpec)
      ProbComp) :
    (((headProvers S D m k).append (chainProvers S D m)).reduction
        (twoPartQueried S D m k).compatibility).completeness (.ofStateless challenges)
      {q | q.1 ∈ S.language D (m + k)} {q | q.1 ∈ S.language D 0} 0 :=
  OracleReduction.completeness_mono
    (StageChain.Provers.completeness_append (headProvers S D m k) (chainProvers S D m)
      (headProvers_complete S D m k) (chainProvers_complete S D m)
      (twoPartQueried S D m k).compatibility challenges)
    (add_zero 0).le

/-- The honest provers of `threePart`, appended part by part. -/
def threePartProvers (m k₂ k₁ : ℕ) :
    StageChain.Provers {q : ((R × S.Stmt 0) × (S.Oracle 0).Data) × Unit | q.1 ∈ S.language D 0}
      (threePart S D m k₂ k₁).chain Unit {q | q.1 ∈ S.language D (m + k₂ + k₁)} :=
  (headProvers S D (m + k₂) k₁).append ((headProvers S D m k₂).append (chainProvers S D m))

/-- **Perfect completeness of `threePart`.** `complete_append` gives completeness with the sum of
the errors part by part, and `StageChain.Provers.completeness` applies once. -/
theorem threePart_completeness (m k₂ k₁ : ℕ)
    (challenges : QueryImpl (challengeSpec oracleRoles (threePart S D m k₂ k₁).chain.protocolSpec)
      ProbComp) :
    ((threePartProvers S D m k₂ k₁).reduction
        (threePart S D m k₂ k₁).compatibility).completeness (.ofStateless challenges)
      {q | q.1 ∈ S.language D (m + k₂ + k₁)} {q | q.1 ∈ S.language D 0} 0 := by
  have hcomplete : (threePartProvers S D m k₂ k₁).Complete (0 + (0 + 0)) :=
    StageChain.Provers.complete_append _ _ (headProvers_complete S D (m + k₂) k₁)
      (StageChain.Provers.complete_append _ _ (headProvers_complete S D m k₂)
        (chainProvers_complete S D m))
  exact (threePartProvers S D m k₂ k₁).completeness _ (hcomplete.mono (by simp)) challenges

/-! ### Challenge counts -/

/-- Every path of `head S D m k` meets at most `k` challenges, one per round. -/
theorem card_challengeNodesOn_head (m k : ℕ)
    (path : PFunctor.FreeM.Path (head S D m k).chain.protocolSpec) :
    (challengeNodesOn oracleRoles (head S D m k).chain.protocolSpec path).card ≤ k := by
  simpa using card_challengeNodesOn_countdown_le (fun k => (head S D m k).chain.protocolSpec)
    (fun _ => roundProtocolSpec R deg) (fun _ => rfl) (fun _ => 1) 0
    (fun _ path => by
      rcases path with ⟨g, r, ⟨⟩⟩
      rw [card_challengeNodesOn_sender rfl, card_challengeNodesOn_receiver rfl,
        challengeNodesOn_pure, Finset.card_empty])
    (fun _ => Nat.le_of_eq rfl) k path

end Chains

/-! ### Soundness -/

section Soundness

variable {R : Type} [CommSemiring R] [DecidableEq R] [IsDomain R] [Fintype R] [SampleableType R]
  {deg : ℕ} (S : Summand R deg) {d : ℕ} (D : Fin d → R)

/-- The round-by-round soundness certificate of `head`: `round_rbrSoundnessUsing` at every stage. It
is noncomputable because the error `deg / |R|` is a real number. -/
noncomputable def headStages (m k : ℕ) :
    StageChain.RbrSoundnessStages (S.language D m) (head S D m k).chain
      (S.language D (m + k)) :=
  StageChain.RbrSoundnessStages.iterateDown (c := fun k => (head S D m k).chain)
    (L := fun k => S.language D (m + k))
    (fun k T => .cons _ (Choreo.oracleAccepts (S.round D (m + k))) _
      (S.round_rbrSoundnessUsing D (m + k)) fun _ => T) .nil k

theorem headStages_errorsLE (m k : ℕ) :
    (headStages S D m k).StageErrorsLE (((deg : ℝ≥0) / Fintype.card R : ℝ≥0) : ℝ≥0∞) :=
  StageChain.RbrSoundnessStages.iterateDown_errorsLE _ _
    (fun _ _ hT => by exact ⟨fun _ => le_rfl, fun _ => hT⟩) (by exact trivial) k

/-- The round-by-round soundness certificate of `chain`: `round_rbrSoundnessUsing` at every stage.
-/
noncomputable def chainStages (m : ℕ) :
    StageChain.RbrSoundnessStages (S.language D 0) (chain S D m).chain (S.language D m) :=
  StageChain.RbrSoundnessStages.iterateDown (c := fun k => (chain S D k).chain)
    (L := S.language D)
    (fun k T => .cons _ (Choreo.oracleAccepts (S.round D k)) _ (S.round_rbrSoundnessUsing D k)
      fun _ => T) .nil m

theorem chainStages_errorsLE (m : ℕ) :
    (chainStages S D m).StageErrorsLE (((deg : ℝ≥0) / Fintype.card R : ℝ≥0) : ℝ≥0∞) :=
  StageChain.RbrSoundnessStages.iterateDown_errorsLE _ _
    (fun _ _ hT => by exact ⟨fun _ => le_rfl, fun _ => hT⟩) (by exact trivial) m

/-- **Round-by-round soundness of `twoPart`**, where every challenge keeps the error of its round
(`StageChain.RbrSoundnessStages.error_append`). -/
theorem twoPart_rbrSoundnessUsing (m k : ℕ) :
    (twoPart S D m k).verifier.rbrSoundnessUsing (S.language D (m + k)) (S.language D 0)
      ⟨(twoPart S D m k).chain.draw⟩
      ((headStages S D m k).append (chainStages S D m)).error :=
  StageChain.RbrSoundnessStages.rbrSoundnessUsing_append (headStages S D m k) (chainStages S D m)
    (twoPart S D m k).compatibility

/-- **Soundness of `twoPart`** with error `(k + m) • (deg / |R|)`, from the stages, error bounds
and challenge counts of its two parts. -/
theorem twoPart_nonAdaptiveSoundness (m k : ℕ) :
    (twoPart S D m k).verifier.nonAdaptiveSoundness (.ofStateless ⟨(twoPart S D m k).chain.draw⟩)
      (S.language D (m + k)) (S.language D 0)
      ((k + m) • (((deg : ℝ≥0) / Fintype.card R : ℝ≥0) : ℝ≥0∞)) :=
  StageChain.RbrSoundnessStages.nonAdaptiveSoundness_append (headStages S D m k) (chainStages S D m)
    (headStages_errorsLE S D m k) (chainStages_errorsLE S D m)
    (card_challengeNodesOn_head S D m k) (card_challengeNodesOn_chain S D m)
    (twoPart S D m k).compatibility

/-- **Soundness of `threePart`** with error `(k₁ + (k₂ + m)) • (deg / |R|)`. The stages, the
error bounds and the challenge counts are appended part by part, and
`StageChain.RbrSoundnessStages.nonAdaptiveSoundness` applies once. -/
theorem threePart_nonAdaptiveSoundness (m k₂ k₁ : ℕ) :
    (threePart S D m k₂ k₁).verifier.nonAdaptiveSoundness
      (.ofStateless ⟨(threePart S D m k₂ k₁).chain.draw⟩) (S.language D (m + k₂ + k₁))
      (S.language D 0)
      ((k₁ + (k₂ + m)) • (((deg : ℝ≥0) / Fintype.card R : ℝ≥0) : ℝ≥0∞)) :=
  StageChain.RbrSoundnessStages.nonAdaptiveSoundness (threePart S D m k₂ k₁)
    ((headStages S D (m + k₂) k₁).append
      ((headStages S D m k₂).append (chainStages S D m)))
    (StageChain.RbrSoundnessStages.stageErrorsLE_append _ _ (headStages_errorsLE S D _ _)
      (StageChain.RbrSoundnessStages.stageErrorsLE_append _ _ (headStages_errorsLE S D _ _)
        (chainStages_errorsLE S D m)))
    (StageChain.Composed.card_challengeNodesOn_append_le _ _
      (card_challengeNodesOn_head S D _ _)
      (StageChain.Composed.card_challengeNodesOn_append_le _ _
        (card_challengeNodesOn_head S D _ _) (card_challengeNodesOn_chain S D m)))

end Soundness

/-! ### Running the appended chain -/

section Run

/-- The test field `ZMod 7`. -/
abbrev F := ZMod 7

/-- `7` is prime, which gives `ZMod 7` its field structure. -/
instance : Fact (Nat.Prime 7) := ⟨by decide⟩

/-- The evaluation domain `{0, 1}`. -/
def D : Fin 2 → F := ![0, 1]

/-- Plain Sum-check over `F` with degree bound `1`: the oracle holds the summand. -/
abbrev S : Summand F 1 := oracleSummand F 1

/-- The polynomial `1 + 2x₀ + 3x₁ + x₀x₁`, with sum `1` over `{0, 1}²`. -/
def f : Input F 1 2 :=
  ⟨1 + CMvPolynomial.C 2 * CMvPolynomial.X 0 + CMvPolynomial.C 3 * CMvPolynomial.X 1 +
    CMvPolynomial.X 0 * CMvPolynomial.X 1, by decide +kernel⟩

/-- The challenge handler of one round, which answers `r`. -/
def roundChallenge (r : F) (c : ChallengeNode oracleRoles (roundProtocolSpec F 1)) :
    Id (challengeSpec oracleRoles (roundProtocolSpec F 1) c) :=
  match c with
  | ⟨.inl ⟨⟩, h⟩ => nomatch h
  | ⟨.inr ⟨_, .inl ⟨⟩⟩, _⟩ => pure r
  | ⟨.inr ⟨_, .inr ⟨⟨⟩, n⟩⟩, _⟩ => n.elim

/-- The challenge handler of one round followed by no stages, which answers `r`. -/
def oneRoundChallenges (r : F)
    (c : ChallengeNode oracleRoles ((roundProtocolSpec F 1).append fun _ => .pure ⟨⟩)) :
    Id (challengeSpec oracleRoles ((roundProtocolSpec F 1).append fun _ => .pure ⟨⟩) c) :=
  combineDraw oracleRoles (roundProtocolSpec F 1) (fun _ => .pure ⟨⟩) (roundChallenge r)
    (fun _ c => nomatch c.val) c

/-- The challenge handler of `twoPart 1 1`, which answers `r₀` in the head and `r₁` in the
chain, combined as `StageChain.Composed.draw_append` combines the draws. -/
def twoPartChallenges (r₀ r₁ : F) :
    QueryImpl (challengeSpec oracleRoles (twoPart S D 1 1).chain.protocolSpec) Id where
  toFun := combineDraw oracleRoles (head S D 1 1).chain.protocolSpec _ (oneRoundChallenges r₀)
    fun _ => oneRoundChallenges r₁

/-- The public coins, which the honest prover never reads. -/
def coins : QueryImpl unifSpec Id where
  toFun n := pure ⟨0, Nat.zero_lt_succ n⟩

/-- Run the appended honest prover `(headProvers S D 1 1).append (chainProvers S D 1)` against the
appended verifier on the claim `t` about `f`, with challenges `3` and `5`. -/
def runTwoPart (t : F) :=
  simulateQ (coins + twoPartChallenges 3 5)
    ((((headProvers S D 1 1).append (chainProvers S D 1)).reduction
      (twoPart S D 1 1).compatibility).runOutcome (t, ()) f ())

-- The appended chain accepts, and the final claim is `f(3, 5) = 2`, the value of the final
-- oracle.
/-- info: true -/
#guard_msgs in
#eval
  match (runTwoPart 1).2.2 with
  | some ((claim, ()), final) =>
    claim == 2 && claim == f.val.eval ![3, 5] && final.val.eval Fin.elim0 == claim
  | none => false

-- The appended chain rejects the wrong claim `2`.
/-- info: true -/
#guard_msgs in
#eval (runTwoPart 2).2.2.isNone

/-- The honest transcript of `twoPart 1 1` on `f`, with challenges `3` and `5`. -/
def honestTranscript : OracleTranscript (twoPart S D 1 1).chain.protocolSpec :=
  ⟨roundMessage 1 D f, (3 : F), roundMessage 1 D ((fixFirstVar (3 : F)).f f), (5 : F), ⟨⟩⟩

/-- Answer one query to the final oracle of an appended chain from `f` and the honest messages,
and log every query it makes: `some x` for the input query at `x`, `none` for any other query. -/
def finalQueryLog (c : StageChain.Composed (F × Unit) (input F 1 2) (F × Unit) (input F 1 0))
    (tr : OracleTranscript c.chain.protocolSpec) : F × List (Option (F × F)) :=
  let data : (pathBundle (input F 1 2) c.chain.protocolSpec (toView _ tr).path).Data :=
    (f, viewMessages _ tr)
  let log : QueryImpl (pathBundle (input F 1 2) c.chain.protocolSpec (toView _ tr).path).spec
      (StateM (List (Option (F × F)))) := ⟨fun q => do
    modify (· ++ [match q with | .inl x => some (x 0, x 1) | .inr _ => none])
    pure (OracleBundle.answer _ data q)⟩
  (simulateQ log ((c.verifier.outputMap (1, ()) (toView _ tr)).impl Fin.elim0)).run []

-- Through `appendFree`, the final oracle answers `f(3, 5) = 2` with one query, to the input
-- oracle at `(3, 5)`.
/-- info: true -/
#guard_msgs in
#eval finalQueryLog (twoPart S D 1 1) honestTranscript == (2, [some (3, 5)])

-- Through `append`, the same answer first runs the head's accepted-statement program. It reads
-- the head's public round message and queries no oracle, so the log is the same.
/-- info: true -/
#guard_msgs in
#eval finalQueryLog (twoPartQueried S D 1 1) honestTranscript == (2, [some (3, 5)])

end Run

/-! ### A suffix that reads its statement -/

section StatementDependent

/-- One function oracle `ℕ → ℕ`. -/
abbrev cellSlot (_ : PUnit) : OracleBundle :=
  OracleBundle.of (ℕ → ℕ) OracleInterface.instFunction

/-- The input and output bundle: one function oracle. -/
@[instance_reducible] def cells : OracleBundle := OracleBundle.indexed cellSlot

/-- The protocol with no rounds. -/
abbrev noRounds : OracleProtocolSpec := .pure ⟨⟩

/-- The protocol with no rounds has no challenges. -/
def noRoundsDraw : (c : ChallengeNode oracleRoles noRounds) →
    ProbComp (challengeSpec oracleRoles noRounds c) :=
  fun c => c.val.elim

/-- Read the input oracle at `0`, accept its answer as the intermediate statement, and forward the
inputs. -/
def selectVerifier : OracleVerifier noRounds Unit ℕ cells cells where
  verify _ v := OptionT.mk do
    let y : ℕ ← liftM ((pathBundle cells noRounds v.path).spec.query (.inl ⟨⟨⟩, (0 : ℕ)⟩))
    pure (some y)
  outputMap _ _ := OracleMap.fst _ _

/-- The select decision accepts the answer at `0`, which takes one query to compute. -/
def selectAccepts : OracleVerifier.Accepts selectVerifier where
  out _ _ data := data.1 ⟨⟩ 0
  outQ _ v := liftM ((pathBundle cells noRounds v.path).spec.query (.inl ⟨⟨⟩, (0 : ℕ)⟩))
  simulateQ_outQ _ _ _ := rfl
  accepted _ _ _ t h := by
    simp only [OracleVerifier.verifyWith, selectVerifier, OptionT.run_mk] at h
    exact (Option.some.inj h).symm

/-- The input oracle shifted by `s`: a query at `n` makes one input query, at `s + n`. -/
def shiftMap (s : ℕ) (path : PFunctor.FreeM.Path noRounds) :
    OracleMap (pathBundle cells noRounds path) cells where
  f data := fun _ n => data.1 ⟨⟩ (s + n)
  impl := ⟨fun q =>
    liftM ((pathBundle cells noRounds path).spec.query (.inl ⟨⟨⟩, s + (q.2 : ℕ)⟩))⟩
  law _ _ := rfl

/-- Accept the statement `s`, and output the input oracle shifted by `s`. The output map reads the
statement, so it chooses which input query to make. -/
def shiftVerifier : OracleVerifier noRounds ℕ ℕ cells cells where
  verify s _ := pure s
  outputMap s v := shiftMap s v.path

/-- The shift decision accepts its input statement. -/
def shiftAccepts : OracleVerifier.Accepts shiftVerifier where
  out s _ _ := s
  outQ s _ := pure s
  simulateQ_outQ _ _ _ := rfl
  accepted _ _ _ _ h := (Option.some.inj h).symm

/-- The select stage, then the shift stage, appended with `append`. The boundary certificate
gives the shift stage the statement that the select stage reads from the input oracle. -/
def selectShift : StageChain.Composed Unit cells ℕ cells :=
  (StageChain.Composed.cons noRounds selectVerifier noRoundsDraw selectAccepts fun _ =>
      .nil cells).append
    (.cons noRounds shiftVerifier noRoundsDraw shiftAccepts fun _ => .nil cells)

/-- Answer the query at `n` to the final oracle of `selectShift` from the input oracle `g`, and log
every query it makes: `some m` for the input query at `m`, `none` for any other query. -/
def selectShiftLog (g : ℕ → ℕ) (n : ℕ) : ℕ × List (Option ℕ) :=
  let tr : OracleTranscript selectShift.chain.protocolSpec := ⟨⟩
  let data : (pathBundle cells selectShift.chain.protocolSpec (toView _ tr).path).Data :=
    (fun _ => g, viewMessages _ tr)
  let log : QueryImpl (pathBundle cells selectShift.chain.protocolSpec (toView _ tr).path).spec
      (StateM (List (Option ℕ))) := ⟨fun q => do
    modify (· ++ [match q with | .inl ⟨_, m⟩ => some (m : ℕ) | .inr _ => none])
    pure (OracleBundle.answer _ data q)⟩
  (simulateQ log ((selectShift.verifier.outputMap () (toView _ tr)).impl ⟨⟨⟩, n⟩)).run []

/-- An input oracle whose value at `0` is `sel` and whose value at `n ≠ 0` is `10 * n`. -/
def selectInput (sel : ℕ) (n : ℕ) : ℕ := if n = 0 then sel else 10 * n

-- With `sel = 2` at `0`, the select stage accepts `2`, so the query at `1` reads the input at
-- `2 + 1 = 3` and answers `30`. The two queries at `0` come first: the boundary certificate
-- recomputes the statement `2`, and the output map of the select chain, which answers the shift
-- stage's query, recomputes it again before it forwards the query.
/-- info: true -/
#guard_msgs in
#eval selectShiftLog (selectInput 2) 1 == (30, [some 0, some 0, some 3])

-- With `sel = 5` at `0`, the same query reads the input at `6` and answers `60`.
/-- info: true -/
#guard_msgs in
#eval selectShiftLog (selectInput 5) 1 == (60, [some 0, some 0, some 6])

end StatementDependent

/-! ### Round-by-round knowledge soundness -/

section Knowledge

open Security.RoundByRoundCompositionTests

/-- The tagged guessing game over `R` from `ArkLibTest.Interactive.Security.RoundByRoundComposition`
as a composed chain of one stage. The statement is a flag and a tag. The stage sets the flag if the
challenge equals the prover's guess, and keeps the tag. -/
def taggedGuessChain (R : Type) [DecidableEq R] [SampleableType R] :
    StageChain.Composed (Bool × Bool) OracleBundle.empty (Bool × Bool) OracleBundle.empty :=
  .cons (oracleGuessProtocolSpec R) (taggedGuessVerifier R) (oracleGuessDraw R)
    (taggedGuessAccepts R)
    fun _ => .nil _

/-- The input relation, with witnesses in `Bool × ℕ`: the flag is set and the witness is the tag
with `1`. -/
abbrev guessRelIn : OracleVerifier.Output (Bool × Bool) OracleBundle.empty → Bool × ℕ → Prop :=
  fun stmt w => stmt.1.1 = true ∧ w = (stmt.1.2, 1)

/-- The intermediate relation, with witnesses in `Option Bool`: the flag is set and the witness is
`some` of the tag. -/
abbrev guessRelMid : OracleVerifier.Output (Bool × Bool) OracleBundle.empty → Option Bool → Prop :=
  fun out w => out.1.1 = true ∧ w = some out.1.2

/-- The output relation, with witnesses in `Bool × Unit`: the flag is set and the witness is the
tag with `()`. -/
abbrev guessRelOut : OracleVerifier.Output (Bool × Bool) OracleBundle.empty → Bool × Unit → Prop :=
  fun out w => out.1.1 = true ∧ w = (out.1.2, ())

/-- The knowledge stages of the `Fin 2` game, from `guessRelIn` to `guessRelMid`, with error
`1 / |Fin 2|` at its challenge. -/
noncomputable def guessFin2Stages :
    StageChain.RbrKnowledgeStages guessRelMid (taggedGuessChain (Fin 2)).chain (Bool × ℕ)
      guessRelIn :=
  .cons guessRelIn (taggedGuessAccepts (Fin 2))
    (fun _ => ((1 : ℝ≥0) / Fintype.card (Fin 2) : ℝ≥0∞))
    (taggedGuess_rbrKnowledgeSoundnessUsing (fun b => (b, 1)) (fun b w => w = (b, 1)) (fun _ => rfl)
      (fun b w => w = some b) (fun w => w.getD false) fun _ _ h => by subst h; rfl)
    fun _ => .nil

/-- The knowledge stages of the `Fin 3` game, from `guessRelMid` to `guessRelOut`, with error
`1 / |Fin 3|` at its challenge. -/
noncomputable def guessFin3Stages :
    StageChain.RbrKnowledgeStages guessRelOut (taggedGuessChain (Fin 3)).chain (Option Bool)
      guessRelMid :=
  .cons guessRelMid (taggedGuessAccepts (Fin 3))
    (fun _ => ((1 : ℝ≥0) / Fintype.card (Fin 3) : ℝ≥0∞))
    (taggedGuess_rbrKnowledgeSoundnessUsing some (fun b w => w = some b) (fun _ => rfl)
      (fun b w => w = (b, ())) Prod.fst fun _ _ h => congrArg Prod.fst h)
    fun _ => .nil

/-- The `Fin 2` game, then the `Fin 3` game. -/
def guessFin2Fin3 :
    StageChain.Composed (Bool × Bool) OracleBundle.empty (Bool × Bool) OracleBundle.empty :=
  (taggedGuessChain (Fin 2)).append (taggedGuessChain (Fin 3))

/-- **Round-by-round knowledge soundness of `guessFin2Fin3`** from `guessRelIn` to `guessRelOut`,
by `StageChain.RbrKnowledgeStages.rbrKnowledgeSoundnessUsing_append`. The witness types change from
`Bool × ℕ` to `Option Bool` at the seam and to `Bool × Unit` at the end. -/
theorem guessFin2Fin3_rbrKnowledgeSoundnessUsing :
    guessFin2Fin3.verifier.rbrKnowledgeSoundnessUsing
      (WitIn := fun _ => Bool × ℕ) (W := fun _ _ => Bool × Unit)
      (fun stmt w => guessRelIn stmt w) (fun _ _ out w => guessRelOut out w)
      ⟨guessFin2Fin3.chain.draw⟩ (guessFin2Stages.append guessFin3Stages).error :=
  StageChain.RbrKnowledgeStages.rbrKnowledgeSoundnessUsing_append guessFin2Stages guessFin3Stages
    guessFin2Fin3.compatibility

-- The challenge of the `Fin 2` game keeps its error `1 / 2`.
example (x₁ : Fin 2) :
    (guessFin2Stages.append guessFin3Stages).error ⟨.inr ⟨x₁, .inl ⟨⟩⟩, rfl⟩ =
      ((1 : ℝ≥0) / 2 : ℝ≥0∞) := by
  change ((1 : ℝ≥0) / Fintype.card (Fin 2) : ℝ≥0∞) = _
  simp

-- The challenge of the `Fin 3` game keeps its error `1 / 3`.
example (x₁ : Fin 2) (x₂ : Fin 3) :
    (guessFin2Stages.append guessFin3Stages).error
      ⟨.inr ⟨x₁, .inr ⟨(), .inr ⟨x₂, .inl ⟨⟩⟩⟩⟩, rfl⟩ = ((1 : ℝ≥0) / 3 : ℝ≥0∞) := by
  change ((1 : ℝ≥0) / Fintype.card (Fin 3) : ℝ≥0∞) = _
  simp

end Knowledge

end Interactive.StageChainAppendTests
