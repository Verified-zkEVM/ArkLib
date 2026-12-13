/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
import ArkLib.ProofSystem.Sumcheck.InvariantRound
import Mathlib.Algebra.Field.ZMod

/-!
# Sum-check rounds that preserve an invariant

These checks exercise `Sumcheck.InvariantFamily` from `ArkLib.ProofSystem.Sumcheck.InvariantRound`
on the two-round Sum-check of `f = 1 + 2x₀ + 3x₁ + x₀x₁` over `ZMod 7` and the Boolean domain.

* **The family `Φ`.** The statement at `k` variables left lists the challenges drawn so far, the
  honest polynomials are the partial sums of `f`, and the invariant says that the list has
  `2 - k` challenges. The claim is `1` at the start, `5 + 5r₀` after the challenge `r₀`, and
  `f(r₀, r₁)` at the end. The family is consistent, honest and sound for the two rounds.
* **The honest run.** With the challenges `3` and `5` and the message of `Codec.coeffs`, the
  prover sends `(5, 5)` and then `(0, 6)`, and the verifier outputs the claim `f(3, 5) = 2`.
* **A wrong claim.** The check of the first round rejects the claim `2`, since the honest
  polynomial sums to `1`.
* **The error bound.** The knowledge error of every round is `1 / 7`, one `d / |F|` for each
  challenge, and the loop sums to at most `2 / 7` along every path.

## Main definitions

* `f₇`, `Φ`: the polynomial and the family.
* `runRound` and `runLoop`: the honest prover against the verifier of one round and of the loop.

## Main results

* `Φ_honest`, `Φ_sound`: the laws of the family, as examples of `Honest` and `Sound`.
* `round_error`, `rounds_error`: the knowledge error `1 / 7` of a round and of the loop.
-/

namespace Sumcheck.InvariantRoundTest

open scoped ENNReal NNReal Interactive.Choreo.ProtocolNotation
open CPoly Interactive Interaction OracleComp OracleSpec PFunctor FreeM Sumcheck
open Sumcheck.Impl.Representation (Message evaluate)

/-- The test field `ZMod 7`. -/
abbrev F := ZMod 7

/-- `7` is prime, which gives `ZMod 7` its field structure. -/
instance : Fact (Nat.Prime 7) := ⟨by decide⟩

/-- The polynomial `f(a, b) = 1 + 2a + 3b + ab`. -/
def f₇ (a b : F) : F := 1 + 2 * a + 3 * b + a * b

/-- **The family of the two-round Sum-check of `f₇`.** The statement at `k` variables left lists
the challenges drawn so far, newest first. The polynomial of the first round is
`f(X, 0) + f(X, 1) = 5 + 5X` and that of the second is `f(r₀, X)`. -/
def Φ : InvariantFamily F (fun _ => List F) OracleBundle.empty Unit 1 where
  claim k x _ _ := match k with
    | 0 => f₇ (x.getD 1 0) (x.headD 0)
    | 1 => 5 + 5 * x.headD 0
    | 2 => 1
    | _ => 0
  poly k x _ _ := match k with
    | 0 => Message.ofFn ![1 + 2 * x.headD 0, 3 + x.headD 0]
    | 1 => Message.ofFn ![5, 5]
    | _ => Message.ofFn ![0, 0]
  domain _ _ := WeightedDomain.plain
  fix _ r x := r :: x
  inv k x _ _ := x.length + k = 2

/-- **The family is honest for two rounds**: the honest polynomials sum to the claim and evaluate
to the next one, and the length of the list of challenges keeps pace with the stage. -/
theorem Φ_honest : Φ.Honest 2 := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro k hk x o w
    rcases (show k = 0 ∨ k = 1 by omega) with rfl | rfl
    · simp [Φ, WeightedDomain.sum_plain, Impl.Representation.evaluate_ofFn, Fin.sum_univ_two]
      ring
    · simp only [Φ, WeightedDomain.sum_plain, Impl.Representation.evaluate_ofFn]
      decide
  · intro k hk x o w r
    rcases (show k = 0 ∨ k = 1 by omega) with rfl | rfl
    · simp [Φ, f₇, Impl.Representation.evaluate_ofFn, Fin.sum_univ_two, List.head?_eq_getElem?]
      ring
    · simp [Φ, Impl.Representation.evaluate_ofFn, Fin.sum_univ_two]
  · intro k hk x o w r h
    change x.length + (k + 1) = 2 at h
    change (r :: x).length + k = 2
    simp only [List.length_cons]
    omega

/-- **The family is sound for two rounds**: a broken invariant is never restored by a challenge,
so there are no bad challenges, and `0 ≤ 1`. -/
theorem Φ_sound : Φ.Sound 2 := by
  intro k hk x o w h
  have : IsEmpty {r // Φ.inv k (Φ.fix k r x) o w} := by
    refine ⟨fun ⟨r, hr⟩ => h ?_⟩
    change (r :: x).length + k = 2 at hr
    change x.length + (k + 1) = 2
    simp only [List.length_cons] at hr
    omega
  simp

/-! ### The honest run -/

/-- The codec that sends the coefficients. -/
abbrev C : Codec F 1 := Codec.coeffs

/-- The challenge handler of one round with the codec `C`, which answers `r`. -/
def roundChallenge (r : F) (c : ChallengeNode oracleRoles C.roundProtocolSpec) :
    Id (challengeSpec oracleRoles C.roundProtocolSpec c) :=
  match c with
  | ⟨.inl ⟨⟩, h⟩ => nomatch h
  | ⟨.inr ⟨_, .inl ⟨⟩⟩, _⟩ => pure r
  | ⟨.inr ⟨_, .inr ⟨⟨⟩, n⟩⟩, _⟩ => n.elim

/-- The challenge handler of the two-round loop, which answers `r₀` and then `r₁`. -/
def loopChallenges (r₀ r₁ : F) :
    QueryImpl (challengeSpec oracleRoles (C.sumcheckProtocolSpec 2)) Id where
  toFun := combineDraw oracleRoles C.roundProtocolSpec _ (roundChallenge r₀) fun _ =>
    combineDraw oracleRoles C.roundProtocolSpec _ (roundChallenge r₁) fun _ c => nomatch c.val

/-- The public coins, which the honest prover never reads. -/
def coins : QueryImpl unifSpec Id where
  toFun n := pure ⟨0, Nat.zero_lt_succ n⟩

/-- Run the honest prover of the first round (`k = 1`) on the claim `t`, with challenge `r`. -/
def runRound (t r : F) :=
  simulateQ (coins + (⟨roundChallenge r⟩ :
      QueryImpl (challengeSpec oracleRoles C.roundProtocolSpec) Id))
    ((Choreo.oracleReduction (Φ.round C 1)).runOutcome (t, []) () ())

/-- Run the honest prover of the two-round loop on the claim `t`, with challenges `3` and `5`. -/
def runLoop (t : F) :=
  simulateQ (coins + loopChallenges 3 5)
    ((Choreo.oracleReduction (Φ.rounds C 2)).runOutcome (t, []) () ())

-- The first round sends `(5, 5)`, the verifier reads `5 + 5X`, the sum `15 = 1` is the claim, and
-- the challenge `3` gives the claim `20 = 6` about `[3]`, as `Φ.claim 1 [3] = 5 + 15`.
/-- info: true -/
#guard_msgs in
#eval match (runRound 1 3).2.2 with
  | some ((claim, stmt), _) => claim == 6 && stmt == [3] && claim == Φ.claim 1 stmt () ()
  | none => false

-- The loop accepts, and the final claim is `f(3, 5) = 2` about `[5, 3]`.
/-- info: true -/
#guard_msgs in
#eval match (runLoop 1).2.2 with
  | some ((claim, stmt), _) => claim == 2 && claim == f₇ 3 5 && stmt == [5, 3]
  | none => false

-- The family's own claims along the run: `1`, `5 + 5 · 3 = 6`, and `f(3, 5) = 2`.
/-- info: true -/
#guard_msgs in
#eval Φ.claim 2 [] () () == 1 && Φ.claim 1 [3] () () == 6 && Φ.claim 0 [5, 3] () () == 2

-- The honest polynomials sum to the claims: `5 + 10 = 1`, and `(1 + 6) + (1 + 6 + 3 + 3) = 6`.
/-- info: true -/
#guard_msgs in
#eval
  let g₁ := Φ.poly 1 [] () ()
  let g₀ := Φ.poly 0 [3] () ()
  (Φ.domain 1 []).sum g₁ == Φ.claim 2 [] () () &&
    (Φ.domain 0 [3]).sum g₀ == Φ.claim 1 [3] () ()

-- A wrong claim: the honest polynomial `5 + 5X` sums to `1`, so the check rejects the claim `2`.
/-- info: true -/
#guard_msgs in
#eval (runRound 2 3).2.2.isNone && (runLoop 2).2.2.isNone

-- The check of the verifier on the first round: the honest message passes at the claim `1`, and
-- a message that sums to another value fails.
/-- info: true -/
#guard_msgs in
#eval Φ.passes C 1 (((1, []), C.encode (Φ.poly 1 [] () ()))) &&
  !Φ.passes C 1 (((2, []), C.encode (Φ.poly 1 [] () ()))) &&
  !Φ.passes C 1 (((1, []), ![5, 4]))

/-! ### The literal coefficient wire -/

-- The wire message is the list of coefficients, and decoding it reads the polynomial back, at
-- any claim and any rule.
/-- info: true -/
#guard_msgs in
#eval
  let g := Φ.poly 0 [3] () ()
  C.encode g 0 == 0 && C.encode g 1 == 6 &&
    (C.decode (Φ.domain 0 [3]).toRule 4 (C.encode g)).val.coeff 1 == 6

/-- The wire round trip over every commutative semiring, from `Codec.coeffs_lawful`. -/
example : (Codec.coeffs : Codec F 1).Lawful (Φ.domain 1 []).toRule :=
  Codec.coeffs_lawful _

/-- The wire message reads back as the polynomial that it lists, at every claim. -/
example (t : F) (c : Fin 2 → F) (x : F) :
    evaluate F 1 (C.decode (Φ.domain 1 []).toRule t c) x = c 0 + c 1 * x := by
  rw [Codec.evaluate_coeffs_decode, Fin.sum_univ_two]
  simp

/-! ### The error bound -/

/-- **A round has knowledge error `1 / 7`**, one `d / |F|` for its challenge, with `d = 1`. The
check is part of the round, so the bound holds for every codec. -/
theorem round_error :
    (Choreo.oracleVerifier (Φ.round C 1)).rbrKnowledgeSoundnessOfNodes
      (fun c (w : Unit) => (c, w) ∈ Φ.rel 2) (fun _ _ o (w : Unit) => (o, w) ∈ Φ.rel 1)
      ⟨Choreo.uniformDraw C.roundProtocolSpec⟩
      (fun _ => (((1 : ℝ≥0) / Fintype.card F : ℝ≥0) : ℝ≥0∞)) :=
  Φ.round_rbrKnowledgeSoundness C 1 (n := 2) (by norm_num) Φ_honest.toConsistent Φ_sound

/-- **The loop has knowledge error at most `1 / 7` at every challenge**, from the bound of
`Codec.sumcheckRbrError_le`. -/
theorem rounds_error_node (c : ChallengeNode oracleRoles (C.sumcheckProtocolSpec 2)) :
    C.sumcheckRbrError 2 c ≤ (((1 : ℝ≥0) / Fintype.card F : ℝ≥0) : ℝ≥0∞) :=
  C.sumcheckRbrError_le 2 c

/-- **The loop has knowledge error at most `2 / 7` along every path**: the two challenges cost
`1 / 7` each. -/
theorem rounds_error_path (path : Path (C.sumcheckProtocolSpec 2)) :
    ∑ c ∈ challengeNodesOn oracleRoles (C.sumcheckProtocolSpec 2) path, C.sumcheckRbrError 2 c ≤
      (2 : ℝ≥0∞) * (((1 : ℝ≥0) / Fintype.card F : ℝ≥0) : ℝ≥0∞) := by
  exact_mod_cast C.sum_challengeNodesOn_sumcheckRbrError_le 2 path

/-- **The loop is knowledge sound**, at the error `C.sumcheckRbrError 2`. -/
theorem rounds_error :
    (Choreo.oracleVerifier (Φ.rounds C 2)).rbrKnowledgeSoundnessOfNodes
      (fun c (w : Unit) => (c, w) ∈ Φ.rel 2) (fun _ _ o (w : Unit) => (o, w) ∈ Φ.rel 0)
      ⟨Choreo.uniformDraw (C.sumcheckProtocolSpec 2)⟩ (C.sumcheckRbrError 2) :=
  Φ.rounds_rbrKnowledgeSoundness C 2 Φ_honest.toConsistent Φ_sound

/-- **The loop is perfectly complete**, with the lawful codec `Codec.coeffs`. -/
theorem rounds_complete :
    Choreo.PerfectlyComplete (Φ.rounds C 2) (Φ.rel 2) (Φ.rel 0) :=
  Φ.rounds_perfectlyComplete C 2 Φ_honest fun _ _ _ => Codec.coeffs_lawful _

/-! ### Axioms of the main theorems -/

/--
info: 'Sumcheck.InvariantFamily.card_sampleBadChallenge_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Sumcheck.InvariantFamily.card_sampleBadChallenge_le

/--
info: 'Sumcheck.InvariantFamily.round_perfectlyComplete' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Sumcheck.InvariantFamily.round_perfectlyComplete

/--
info: 'Sumcheck.InvariantRoundTest.round_error' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Sumcheck.InvariantRoundTest.round_error

/--
info: 'Sumcheck.InvariantRoundTest.rounds_error' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Sumcheck.InvariantRoundTest.rounds_error

/--
info: 'Sumcheck.InvariantRoundTest.rounds_complete' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Sumcheck.InvariantRoundTest.rounds_complete

/--
info: 'Sumcheck.InvariantFamily.round_rbrKnowledgeSoundness' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Sumcheck.InvariantFamily.round_rbrKnowledgeSoundness

/--
info: 'Sumcheck.InvariantFamily.rounds_rbrKnowledgeSoundness' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Sumcheck.InvariantFamily.rounds_rbrKnowledgeSoundness

/--
info: 'Sumcheck.InvariantFamily.roundKnowledgeStateFunction_extractAlong' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Sumcheck.InvariantFamily.roundKnowledgeStateFunction_extractAlong

end Sumcheck.InvariantRoundTest
