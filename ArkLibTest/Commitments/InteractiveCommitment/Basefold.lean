/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
import ArkLib.Commitments.InteractiveCommitment.Basefold
import ArkLibTest.ProofSystem.Binius.BinaryBasefold.Protocol
import ArkLibTest.ProofSystem.Binius.BinaryBasefold.Bridge

/-!
# Tests of Binary Basefold as an interactive commitment

Checks of `ArkLib.Commitments.InteractiveCommitment.Basefold` over the binary tower field
`GF(2^8)`, with the basis, the polynomials, the points and the coins of
`ArkLibTest.ProofSystem.Binius.BinaryBasefold.Protocol`.

* The honest commit phase and the honest opening run on the two instances of that file:
  `ϑ = 1` with three blocks and `ϑ = 2` with two blocks, both with rate `R = 1` and `γ = 2` query
  repetitions. The verifier accepts two true evaluation claims and the empty list of claims, and
  it rejects a false claim.
* `GF(2^8)` has characteristic `2`, from its `2^8` elements. The correctness theorem applies to
  the first instance. One hypothesis stays open there: `Wⱼ(βⱼ) ≠ 0` for `j < 3`, which the test
  of the protocol checks by evaluation for `j < 7`. A kernel proof would split into the three
  cases with `subspaceVanishing_succ` and `subspaceVanishing_zero`, which leaves seven packed
  elements to show nonzero; this file does not attempt it, and the closed instances below use
  `GF(16)` instead.
* The closed instances use the field `GF(16)` with the normalized basis `β'` of
  `ArkLibTest.ProofSystem.Binius.BinaryBasefold.Bridge`, with `ϑ = 1`, two blocks, `R = 1` and
  `γ = 2`. There the correctness theorem, the security theorem and the transfer theorem apply
  with no open hypothesis: `𝔽q` is `ZMod 2`, `d = 4`, `β` agrees with `β'`, the rate bound
  `2 + 1 < 4` holds, and `Wⱼ(βⱼ) ≠ 0` follows from the linear independence of `β'`.
* The main statements depend only on the standard axioms.

Parts of this file were produced with Claude (Anthropic).
-/

namespace Binius.BinaryBasefold.CommitmentTest

open Interactive Interactive.Choreo Interactive.BCS.General Interaction OracleComp OracleSpec
open Binius.BinaryBasefold Binius.BinaryBasefold.ProtocolTest
open Sumcheck (Input)
open Fri (historySlot)

/-- `GF(2^8)` is finite, through `bt8Equiv`. -/
instance : Fintype L := Fintype.ofEquiv (Fin 256) bt8Equiv

/-- `GF(2^8)` has characteristic `2`, because it has `2^8` elements. -/
instance : CharP L 2 :=
  charP_of_card_eq_prime_pow (f := 8)
    ((Fintype.card_congr bt8Equiv.symm).trans (Fintype.card_fin _))

/-- The table of the empty ambient oracle, which has no query. -/
def noAmbient : QueryImpl []ₒ (StateM ℕ) := ⟨fun t => PEmpty.elim t⟩

/-! ### Runs -/

section Runs

variable (ϑ k R γ : ℕ)

/-- The claims that a polynomial has the values `a` at the points `rs`. -/
def claimsAt (rs : List (Fin (ϑ * (k + 1)) → L)) (a : Fin rs.length → L) :
    BCS.Claim (evaluationInterface L (ϑ * (k + 1))) :=
  ⟨rs, a⟩

/-- The true claims about `t` at the points `rs`. -/
def trueClaims (t : Input L 1 (ϑ * (k + 1))) (rs : List (Fin (ϑ * (k + 1)) → L)) :
    BCS.Claim (evaluationInterface L (ϑ * (k + 1))) :=
  ⟨rs, (evaluationInterface L (ϑ * (k + 1))).batch.answer t rs⟩

/-- Commit to `t` honestly, open the claims `c` honestly, and return whether the verifier accepts.
The challenges are drawn uniformly on the coins `coins`. -/
def verdict (t : Input L 1 (ϑ * (k + 1)))
    (c : BCS.Claim (evaluationInterface L (ϑ * (k + 1)))) : Bool :=
  letI : HasUniformChallenges (ClaimOpening.claimsSpec
      (basefoldClaimOpening (ambient := []ₒ) β (ϑ := ϑ) (k := k) R γ) (fun _ => 0) c.1 c.2) :=
    ClaimOpening.claimsSpec_hasUniformChallenges
      (basefoldClaimOpening (ambient := []ₒ) β (ϑ := ϑ) (k := k) R γ) (fun _ => 0)
      (h := fun _ _ => inferInstanceAs (HasUniformChallenges (basefoldProtocolSpec L ϑ k R γ)))
      c.1 c.2
  Option.isSome <| (simulateQ (coins + noAmbient)
    ((basefoldCommitment (ambient := []ₒ) β (ϑ := ϑ) (k := k) R γ).commitThenOpen t c
      ⟨uniformDraw (OracleProtocolSpec.oracle (historySlot L 0).X (historySlot L 0).I .done)⟩
      fun _ _ => ⟨uniformDraw (ClaimOpening.claimsSpec
        (basefoldClaimOpening (ambient := []ₒ) β (ϑ := ϑ) (k := k) R γ) (fun _ => 0)
        c.1 c.2)⟩)).run' 0

/-- A second evaluation point. -/
def point' (n : ℕ) : Fin n → L := fun i => el (5 * i + 101)

/-- The verdicts on two true claims, on no claims, and on a false claim. -/
def verdicts : List Bool :=
  let t := tOf (ϑ * (k + 1))
  [verdict ϑ k R γ t (trueClaims ϑ k t [point _, point' _]),
    verdict ϑ k R γ t (trueClaims ϑ k t []),
    verdict ϑ k R γ t (claimsAt ϑ k [point _] fun _ => t.val.eval (point _) + 1)]

end Runs

-- `ϑ = 1`, three blocks (`ℓ = 3`), `R = 1`, `γ = 2`.
/-- info: [true, true, false] -/
#guard_msgs in
#eval verdicts 1 2 1 2

-- `ϑ = 2`, two blocks (`ℓ = 4`), `R = 1`, `γ = 2`.
/-- info: [true, true, false] -/
#guard_msgs in
#eval verdicts 2 1 1 2

/-! ### Correctness over `GF(2^8)` -/

/-- The commitment with `ϑ = 1`, three blocks, `R = 1` and `γ = 2` is correct with error zero,
for every table of ambient answers, given `Wⱼ(βⱼ) ≠ 0` for `j < 3`. -/
example {ι : Type} {ambient : OracleSpec.{0, 0} ι} (table : QueryImpl ambient Id)
    (hβ : ∀ j < 1 * (2 + 1), subspaceVanishing β j (β j) ≠ 0) :
    (basefoldCommitment (ambient := ambient) β (ϑ := 1) (k := 2) 1 2).Correct table 0 :=
  basefoldCommitment_correct β 1 2 hβ table

/-! ### Closed instances over `GF(16)` -/

noncomputable section GF16

/-- `GF(16)` is finite. -/
local instance : Fintype BridgeTest.L := Fintype.ofFinite _

/-- Equality in `GF(16)` is decidable. -/
local instance : DecidableEq BridgeTest.L := Classical.decEq _

/-- The uniform sampler of `GF(16)`, through an enumeration. -/
local instance : SampleableType BridgeTest.L := SampleableType.ofFintype _

/-- `ZMod 2` has two elements. -/
local instance : Fact (Fintype.card (ZMod 2) = 2) := ⟨by simp⟩

/-- `Wⱼ(βⱼ) ≠ 0` for `j < 2`, from the linear independence of `β'`. -/
theorem gf16_subspaceVanishing_self_ne_zero :
    ∀ j < 1 * (1 + 1), subspaceVanishing BridgeTest.β j (BridgeTest.β j) ≠ 0 :=
  fun _ hj => subspaceVanishing_self_ne_zero (ZMod 2) BridgeTest.hb (hj.trans (by decide))

/-- Over `GF(16)`, the commitment with `ϑ = 1`, two blocks, `R = 1` and `γ = 2` is correct with
error zero, for every table of ambient answers. -/
example {ι : Type} {ambient : OracleSpec.{0, 0} ι} (table : QueryImpl ambient Id) :
    (basefoldCommitment (ambient := ambient) BridgeTest.β (ϑ := 1) (k := 1) 1 2).Correct
      table 0 :=
  basefoldCommitment_correct BridgeTest.β 1 2 gf16_subspaceVanishing_self_ne_zero table

/-- Over `GF(16)`, the commitment with `ϑ = 1`, two blocks, `R = 1` and `γ = 2` is round-by-round
secure, with zero binding error. -/
example :
    (basefoldCommitment (ambient := []ₒ) BridgeTest.β (ϑ := 1) (k := 1) 1 2).RbrSecure
      (basefoldRelation BridgeTest.β 1 2 (ZMod 2) BridgeTest.β' BridgeTest.h) 0
      (fun _ c => basefoldOpeningError BridgeTest.β 1 2 c) :=
  basefoldCommitment_rbrSecure BridgeTest.β 1 2 (ZMod 2) BridgeTest.β' BridgeTest.h BridgeTest.hb

/-- Over `GF(16)`, compiling with this commitment keeps the round-by-round knowledge soundness of
every source verifier whose first oracle message is a multilinear polynomial in two variables. -/
example {rest : OracleProtocolSpec} {S T WitIn WitOut : Type} {B : OracleBundle}
    (V : OracleVerifier (OracleProtocolSpec.oracle (Input BridgeTest.L 1 (1 * (1 + 1)))
      (evaluationInterface BridgeTest.L (1 * (1 + 1))) rest) S T B .empty)
    (queryEq : DecidableEq (Fin (1 * (1 + 1)) → BridgeTest.L))
    {relIn : Set ((S × B.Data) × WitIn)} {relOut : Set (OracleVerifier.Output T .empty × WitOut)}
    {εV : ChallengeNode oracleRoles
      (OracleProtocolSpec.oracle (Input BridgeTest.L 1 (1 * (1 + 1)))
        (evaluationInterface BridgeTest.L (1 * (1 + 1))) rest) → ENNReal}
    {dV : ChallengeDraw
      (OracleProtocolSpec.oracle (Input BridgeTest.L 1 (1 * (1 + 1)))
        (evaluationInterface BridgeTest.L (1 * (1 + 1))) rest)}
    (hdV : dV.IsUniform) (hV : V.rbrKnowledgeSoundnessUsing dV relIn relOut εV)
    {draw : ChallengeDraw (protocolWith
      (CommitPlan.commitFirst (basefoldCommitment BridgeTest.β (ϑ := 1) (k := 1) 1 2) queryEq rest)
      (sequentialOpeningPhase
        (CommitPlan.commitFirst (basefoldCommitment BridgeTest.β (ϑ := 1) (k := 1) 1 2) queryEq
          rest)))}
    (hdraw : draw.IsUniform) :
    (verifier
      (CommitPlan.commitFirst (basefoldCommitment BridgeTest.β (ϑ := 1) (k := 1) 1 2) queryEq rest)
      (sequentialOpeningPhase _) V).toOracleVerifier.rbrKnowledgeSoundnessUsing draw relIn relOut
        (commitFirstError (basefoldCommitment BridgeTest.β (ϑ := 1) (k := 1) 1 2) queryEq rest εV 0
          (fun _ c => basefoldOpeningError BridgeTest.β 1 2 c)) :=
  compileWithBasefold_rbrKnowledgeSoundness BridgeTest.β 1 2 (ZMod 2) BridgeTest.β' BridgeTest.h
    BridgeTest.hb V queryEq hdV hV hdraw

end GF16

/-! ### Axioms -/

/--
info: 'Binius.BinaryBasefold.basefoldCommitment_rbrSecure' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms basefoldCommitment_rbrSecure

/--
info: 'Binius.BinaryBasefold.basefoldCommitment_correct' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms basefoldCommitment_correct

/--
info: 'Binius.BinaryBasefold.compileWithBasefold_rbrKnowledgeSoundness' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms compileWithBasefold_rbrKnowledgeSoundness

end Binius.BinaryBasefold.CommitmentTest
