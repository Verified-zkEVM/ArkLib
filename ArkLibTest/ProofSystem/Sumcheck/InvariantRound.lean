/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
import ArkLib.ProofSystem.Sumcheck.CodecField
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
* **A wrong claim.** The verifier rejects the claim `2` with the honest polynomial, which sums
  to `1`. With `5 + 6X`, the same claim passes and only the challenge `0` gives a true next claim.
* **The error bound.** The knowledge error of every round is `1 / 7`, one `d / |F|` for each
  challenge, and the loop sums to at most `2 / 7` along every path.

## Main definitions

* `f₇`, `Φ`: the polynomial and the family.
* `runRound` and `runLoop`: the honest prover against the verifier of one round and of the loop.
* `Ψ`: a one-round family over `ZMod 7` whose domain `[(0, 1), (1, x)]` depends on the public
  statement `x`, and whose invariant `x = 0` is restored by exactly one challenge.
* `Ω`: a one-round family over `ZMod 7` with unit statements and witness, the claim `1` and the
  honest polynomial `0`, which is inconsistent for every positive number of rounds.

## Main results

* `Φ_honest`, `Φ_sound`: the laws of the family, as examples of `Honest` and `Sound`.
* `round_error`, `rounds_error`: the knowledge error `1 / 7` of a round and of the loop.
* `Ψ_honest`, `Ψ_sound`, `Ψ_round_error`: the laws of `Ψ` and the bound `1 / 7` for its round.
* `Ω_not_consistent`, `Ω_sendMsg_complete`: `Ω` is inconsistent for every positive number of
  rounds, yet its literal message step is complete (`sendMsg_coeffs_perfectlyComplete`).

## References

* `ArkLib.ProofSystem.Sumcheck.InvariantRound`: the module under test.
* `ArkLibTest.ProofSystem.Sumcheck.CodecField` tests a zero weight and an unchecked round.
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

/-- **The family is sound for two rounds**: no challenge restores a broken length invariant, so
the restoring set is empty and `0 ≤ 1`. -/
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

-- A wrong claim that passes the check, and the tight one-point bound. At the first round, with
-- history `[]`, the claim `2` and the message `![5, 6]` pass: the polynomial `5 + 6X` sums to
-- `5 + 11 = 2`, while the true claim is `1`. The next claim `5 + 6r` is the true claim `5 + 5r`
-- about `[r]` only at `r = 0`. So exactly one challenge is bad, and `d = 1` is tight.
/-- info: true -/
#guard_msgs in
#eval
  let s : InvariantFamily.MidStmt (fun _ => List F) C 1 := ((2, []), ![5, 6])
  Φ.passes C 1 s &&
    ((List.finRange 7).filter fun r =>
      (Φ.advance C 1 s (r : F)).1 == Φ.claim 1 (Φ.advance C 1 s (r : F)).2 () ()) ==
      [0]

/-- The polynomial `5 + 6X` attains the bound of one bad challenge at claim `2`. -/
example : Nat.card {r // Choreo.sampleBadChallenge (Φ.relMid C 1) (Φ.rel 1)
    (Φ.advance C 1) ((2, []), ![5, 6]) () r} = 1 := by
  refine le_antisymm (Φ.card_sampleBadChallenge_le C 1 (n := 2) (by decide)
    Φ_honest.toConsistent Φ_sound ((2, []), ![5, 6]) () ?_) ?_
  · apply decide_eq_true
    change WeightedDomain.plain.sum (Message.ofFn ![(5 : F), 6]) = 2
    simp only [WeightedDomain.sum_plain, Impl.Representation.evaluate_ofFn]
    decide
  refine Nat.card_pos_iff.mpr ⟨⟨⟨0, (), ?_, rfl, ?_⟩⟩, inferInstance⟩
  · exact fun h => (show (2 : F) ≠ 1 by decide) h.1.2
  · change evaluate F 1 (Message.ofFn ![5, 6]) 0 = 5 + 5 * 0
    simp [Impl.Representation.evaluate_ofFn, Fin.sum_univ_two]

/-! ### The literal coefficient wire -/

-- The wire message is the list of coefficients, and decoding it reads the polynomial back, at
-- any claim and any rule.
/-- info: true -/
#guard_msgs in
#eval
  let g := Φ.poly 0 [3] () ()
  C.encode g 0 == 0 && C.encode g 1 == 6 &&
    (C.decode (Φ.domain 0 [3]).toRule 4 (C.encode g)).val.coeff 1 == 6

/-- The literal wire is lawful for the rule of the Boolean domain of the `ZMod 7` family, from
`Codec.coeffs_lawful`. -/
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

/-! ### Extracting the prover state -/

/-- With no rounds left, extraction keeps the state at the final claim. -/
example : (Φ.roundsKnowledgeStateFunction C 0).extractAlong ((2, [5, 3]), ()) ⟨⟩ () = some () :=
  Φ.roundsKnowledgeStateFunction_extractAlong C 0 _ _ _

/-- The two messages and challenges of the honest loop leave the state unchanged. -/
example : (Φ.roundsKnowledgeStateFunction C 2).extractAlong ((1, []), ())
    ⟨![5, 5], (3 : F), ![0, 6], (5 : F), ⟨⟩⟩ () = some () :=
  Φ.roundsKnowledgeStateFunction_extractAlong C 2 _ _ _

/-- info: true -/
#guard_msgs in
#eval (Φ.roundsKnowledgeStateFunction C 0).extractAlong ((2, [5, 3]), ()) ⟨⟩ () == some ()

/-- info: true -/
#guard_msgs in
#eval (Φ.roundsKnowledgeStateFunction C 2).extractAlong ((1, []), ())
  ⟨![5, 5], (3 : F), ![0, 6], (5 : F), ⟨⟩⟩ () == some ()

/-! ### Extracting a coefficient omitted from the wire -/

/-- The literal extractor returns the constant coefficient of the prover's message. -/
private def readConstant :
    (Choreo.oracleVerifier (Φ.round C 1)).KnowledgeStateFunction
      (W := fun _ _ => F) (fun _ (_ : F) => True) (fun _ _ _ _ => True) :=
  RBRKnowledgeCert.toKnowledgeStateFunction (draw := ⟨Choreo.uniformDraw C.roundProtocolSpec⟩)
    (ε := fun _ => 0) _ _ fun _ => .ofTree <| .messageKeep fun m =>
      .oracleChallenge (fun _ => F) (fun _ _ => True) (fun _ => id)
        (le_of_eq (prEvent_eq_zero_of_forall_not _ _ fun _ ⟨_, h, _⟩ => h trivial))
        fun _ => .done (fun _ => m 0) fun _ _ => trivial

-- The Boolean sum of a + bX is 2a + b. Varying t and b separately checks that the
-- transported extractor reads the recovered coefficient a = (t - b) / 2.
/-- info: true -/
#guard_msgs in
#eval
  let G := Φ.roundTransportKnowledgeStateFunction (Codec.divCoeff 0) 1 readConstant
  let extract (t b : F) := G.extractAlong ((t, []), ()) ⟨![b], (4 : F), ⟨⟩⟩ (0 : F)
  extract 1 2 == some 3 && extract 1 4 == some 2 && extract 3 2 == some 4

/-! ### A domain that depends on the statement -/

/-- **A one-round family whose domain depends on the public statement `x`.** The domain is
`[(0, 1), (1, x)]`, the honest polynomial is `x X`, the claim is `x ^ 2`, the statement after the
challenge `r` is `x * r`, and the next claim is that statement. The invariant is that the current
statement is `0`. -/
def Ψ : InvariantFamily F (fun _ => F) OracleBundle.empty Unit 1 where
  claim k x _ _ := match k with
    | 0 => x
    | _ + 1 => x ^ 2
  poly _ x _ _ := Message.ofFn ![0, x]
  domain _ x := [(0, 1), (1, x)]
  fix _ r x := x * r
  inv _ x _ _ := x = 0

/-- **`Ψ` is honest for one round**: the polynomial `x X` sums to `x ^ 2` over the domain, it
evaluates to `x r` at `r`, and the statement `x * r` is `0` when `x` is. -/
theorem Ψ_honest : Ψ.Honest 1 := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro k hk x o w
    obtain rfl : k = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hk)
    simp [Ψ, WeightedDomain.sum, Impl.Representation.evaluate_ofFn, Fin.sum_univ_two, sq]
  · intro k hk x o w r
    obtain rfl : k = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hk)
    simp [Ψ, Impl.Representation.evaluate_ofFn, Fin.sum_univ_two]
  · intro k hk x o w r h
    change x = 0 at h
    change x * r = 0
    rw [h, zero_mul]

/-- **`Ψ` is sound for one round**: if the statement `x` is not `0`, the statement `x * r` is `0`
only at `r = 0`, which is one challenge, and `d = 1`. -/
theorem Ψ_sound : Ψ.Sound 1 := by
  intro k hk x o w h
  have hx : x ≠ 0 := h
  have : Subsingleton {r : F // Ψ.inv k (Ψ.fix k r x) o w} := by
    refine ⟨fun a b => Subtype.ext ?_⟩
    have ha : x * a.val = 0 := a.property
    have hb : x * b.val = 0 := b.property
    rw [(mul_eq_zero.mp ha).resolve_left hx, (mul_eq_zero.mp hb).resolve_left hx]
  exact Finite.card_le_one_iff_subsingleton.mpr this

/-- **A round of `Ψ` has knowledge error `1 / 7`**, one `d / |F|` for its challenge. -/
theorem Ψ_round_error :
    (Choreo.oracleVerifier (Ψ.round C 0)).rbrKnowledgeSoundnessOfNodes
      (fun c (w : Unit) => (c, w) ∈ Ψ.rel 1) (fun _ _ o (w : Unit) => (o, w) ∈ Ψ.rel 0)
      ⟨Choreo.uniformDraw C.roundProtocolSpec⟩
      (fun _ => (((1 : ℝ≥0) / Fintype.card F : ℝ≥0) : ℝ≥0∞)) :=
  Ψ.round_rbrKnowledgeSoundness C 0 (n := 1) (by norm_num) Ψ_honest.toConsistent Ψ_sound

/-- Run the honest prover of the round of `Ψ` on the claim `t` about the statement `x`, with
challenge `r`. -/
def runΨ (t x r : F) :=
  simulateQ (coins + (⟨roundChallenge r⟩ :
      QueryImpl (challengeSpec oracleRoles C.roundProtocolSpec) Id))
    ((Choreo.oracleReduction (Ψ.round C 0)).runOutcome (t, x) () ())

-- At `x = 2`, the polynomial is `2X`, the domain is `[(0, 1), (1, 2)]`, and the weighted sum is
-- `1 · 0 + 2 · 2 = 4 = x ^ 2`. The message passes at the claim `4` and fails at the claim `2`,
-- which is the sum over the Boolean domain `[(0, 1), (1, 1)]`.
/-- info: true -/
#guard_msgs in
#eval
  let msg := C.encode (Ψ.poly 0 2 () ())
  Ψ.passes C 0 ((4, 2), msg) && !Ψ.passes C 0 ((2, 2), msg) &&
    WeightedDomain.plain.sum (Ψ.poly 0 2 () ()) == 2 && (Ψ.domain 0 2).sum (Ψ.poly 0 2 () ()) == 4

-- The invariant `x = 0` fails at `x = 2` and is restored by exactly one challenge, `r = 0`, which
-- makes the statement `2 * r = 0`. The next claim is `2 r`.
/-- info: true -/
#guard_msgs in
#eval
  let s : InvariantFamily.MidStmt (fun _ => F) C 0 := ((4, 2), C.encode (Ψ.poly 0 2 () ()))
  !decide ((2 : F) = 0) &&
    ((List.range 7).filter fun r => decide ((Ψ.advance C 0 s (r : F)).2 = 0)) == [0] &&
    (List.range 7).all fun r => (Ψ.advance C 0 s (r : F)).1 == 2 * (r : F)

/-- At `x = 2`, challenge `0` restores the invariant and attains the bound. -/
example : Nat.card {r // Choreo.sampleBadChallenge (Ψ.relMid C 0) (Ψ.rel 0)
    (Ψ.advance C 0) ((4, 2), ![0, 2]) () r} = 1 := by
  refine le_antisymm (Ψ.card_sampleBadChallenge_le C 0 (n := 1) (by decide)
    Ψ_honest.toConsistent Ψ_sound ((4, 2), ![0, 2]) () ?_) ?_
  · apply decide_eq_true
    exact Ψ_honest.check 0 (by decide) 2 () ()
  refine Nat.card_pos_iff.mpr ⟨⟨⟨0, (), ?_, ?_, ?_⟩⟩, inferInstance⟩
  · exact fun h => (show (2 : F) ≠ 0 by decide) h.1.1
  · exact mul_zero (2 : F)
  · change evaluate F 1 (Message.ofFn ![0, 2]) 0 = 2 * 0
    simp [Impl.Representation.evaluate_ofFn, Fin.sum_univ_two]

-- The honest run at `x = 2`, the claim `4` and the challenge `0` accepts and outputs the claim
-- `0` about the statement `0`. A wrong claim `3` is rejected.
/-- info: true -/
#guard_msgs in
#eval match (runΨ 4 2 0).2.2 with
  | some ((claim, stmt), _) => claim == 0 && stmt == 0
  | none => false

/-- info: true -/
#guard_msgs in
#eval (runΨ 3 2 0).2.2.isNone

/-! ### A literal message step that is complete without consistency -/

/-- **A family with a false claim**: unit statements and witness, no oracles, the plain domain,
the invariant `True`, the claim `1` and the honest polynomial `0`, which sums to `0` over the
plain domain. -/
def Ω : InvariantFamily F (fun _ => Unit) OracleBundle.empty Unit 1 where
  claim _ _ _ _ := 1
  poly _ _ _ _ := Message.ofFn ![0, 0]
  domain _ _ := WeightedDomain.plain
  fix _ _ _ := ()
  inv _ _ _ _ := True

/-- **`Ω` is consistent for no positive number of rounds**: its first check would need
`0 = 1`. -/
theorem Ω_not_consistent (n : ℕ) (hn : 0 < n) : ¬ Ω.Consistent n := by
  intro H
  have h := H.check 0 hn () () ()
  simp [Ω, WeightedDomain.sum_plain, Impl.Representation.evaluate_ofFn, Fin.sum_univ_two] at h

/-- **The literal message step of `Ω` is perfectly complete at `k = 0`**, although `Ω` is not
consistent, so `sendMsg_perfectlyComplete` does not apply. -/
theorem Ω_sendMsg_complete :
    Choreo.PerfectlyComplete (Ω.sendMsg Codec.coeffs 0) (Ω.rel 1) (Ω.relMid Codec.coeffs 0) :=
  Ω.sendMsg_coeffs_perfectlyComplete 0

/-! ### Axioms of the main theorems -/

/--
info: 'Interactive.Choreo.bindKnowledgeStateFunction_extractAlong' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Interactive.Choreo.bindKnowledgeStateFunction_extractAlong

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

/--
info: 'Sumcheck.InvariantRoundTest.Ψ_round_error' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Sumcheck.InvariantRoundTest.Ψ_round_error

/--
info: 'Sumcheck.InvariantFamily.rounds_perfectlyComplete' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Sumcheck.InvariantFamily.rounds_perfectlyComplete

/--
info: 'Sumcheck.Codec.coeffs_decode_encode' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Sumcheck.Codec.coeffs_decode_encode

/--
info: 'Sumcheck.Codec.coeffs_lawful' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Sumcheck.Codec.coeffs_lawful

/--
info: 'Sumcheck.InvariantFamily.roundKnowledgeStateFunction_locallyBounded' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Sumcheck.InvariantFamily.roundKnowledgeStateFunction_locallyBounded

/--
info: 'Sumcheck.InvariantFamily.roundsZeroKnowledgeStateFunction_locallyBounded' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Sumcheck.InvariantFamily.roundsZeroKnowledgeStateFunction_locallyBounded

/--
info: 'Sumcheck.InvariantFamily.roundsKnowledgeStateFunction_extractAlong' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Sumcheck.InvariantFamily.roundsKnowledgeStateFunction_extractAlong

/--
info: 'Sumcheck.InvariantFamily.roundsKnowledgeStateFunction_locallyBounded' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Sumcheck.InvariantFamily.roundsKnowledgeStateFunction_locallyBounded

/--
info: 'Sumcheck.InvariantFamily.validAcceptance_round_decode' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Sumcheck.InvariantFamily.validAcceptance_round_decode

/--
info: 'Sumcheck.InvariantFamily.roundTransportKnowledgeStateFunction_extractAlong'
depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Sumcheck.InvariantFamily.roundTransportKnowledgeStateFunction_extractAlong

/--
info: 'Sumcheck.InvariantFamily.roundTransportKnowledgeStateFunction_locallyBounded'
depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Sumcheck.InvariantFamily.roundTransportKnowledgeStateFunction_locallyBounded

/--
info: 'Sumcheck.InvariantFamily.round_rbrKnowledgeSoundness_transport' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Sumcheck.InvariantFamily.round_rbrKnowledgeSoundness_transport

/--
info: 'Interactive.Choreo.locallyBoundedOfNodes_repeatDownKnowledgeStateFunction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Interactive.Choreo.locallyBoundedOfNodes_repeatDownKnowledgeStateFunction

/--
info: 'Interactive.Choreo.locallyBoundedOfNodes_repeatDownKnowledgeStateFunction_uniform'
depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Interactive.Choreo.locallyBoundedOfNodes_repeatDownKnowledgeStateFunction_uniform

/--
info: 'Sumcheck.InvariantFamily.sendMsg_coeffs_perfectlyComplete' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Sumcheck.InvariantFamily.sendMsg_coeffs_perfectlyComplete

/--
info: 'Interactive.Choreo.rbrKnowledgeSoundness_repeatDown' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Interactive.Choreo.rbrKnowledgeSoundness_repeatDown

end Sumcheck.InvariantRoundTest
