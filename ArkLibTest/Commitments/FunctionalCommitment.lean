/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/

import ArkLib.Commitments.FunctionalCommitment.Merkle
import ArkLib.Commitments.Functional.KZG.FunctionalCommitment
import ArkLib.Commitments.Functional.KZG.FunctionalCommitmentBounds
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.NormNum.Prime
import VCVio.OracleComp.RunIO

/-!
# Functional commitment checks

The first examples check that the KZG and Merkle functional commitments have the intended public
parameters, commitments, answers and opening proof types. One example restates the AGM bound for
the adversary `KZG.ofAGM L M` built from any algebraic adversary `M`. It checks only that the
bound elaborates at these types, and it does not build a concrete algebraic adversary.

The executable checks run the executable KZG scheme over `ZMod 101`, with multiplication as the
pairing and generators `1`, and a Merkle tree with the asymmetric hash `H (l, r) = l && !r`.
Each run samples setup, commits, runs the honest prover against the verifier through
`FunctionalCommitment.interact`, and reports the decision. An honest opening is accepted, and an
opening of a wrong claimed value is rejected. The KZG trapdoor comes from the executable sampler
`KZG.trapdoorSampler`, and every trapdoor gives the same decisions.

The next example instantiates the generic group bound at a concrete adversary that makes no
group operation. Its hypotheses are satisfied, and the bound evaluates to `62 / 101`.

The last checks run `correctnessExperiment` on a scheme whose opening draws one Boolean challenge
and whose verifier accepts exactly when the challenge is `false`. With a constant chooser, the
sampler that always draws `false` gives acceptance and the sampler that always draws `true`
gives rejection. These checks protect the contract that the experiment calls the chooser and
draws each challenge with the supplied sampler.
-/

open OracleComp OracleSpec Interactive Interaction FunctionalCommitment BinaryTree

section KZG

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]
  {G₁ G₂ Gₜ : Type} [AddCommGroup G₁] [Module F G₁] [AddCommGroup G₂] [Module F G₂]
  [AddCommGroup Gₜ] [Module F Gₜ] [DecidableEq Gₜ]
  (e : G₁ →ₗ[F] G₂ →ₗ[F] Gₜ) (g₁ : G₁) (g₂ : G₂) (n : ℕ)

/-- The KZG public parameters are the committer key and the verifier key. -/
example : (KZG.functionalCommitment e g₁ g₂ n).PP = ((Fin (n + 1) → G₁) × (Fin 2 → G₂)) := rfl

/-- A KZG commitment is one group element. -/
example : (KZG.functionalCommitment e g₁ g₂ n).Cm = G₁ := rfl

/-- The KZG opening protocol spec at `q` is one message carrying a group element. -/
example (q : F) :
    (KZG.functionalCommitment e g₁ g₂ n).openProtocolSpec q = oneMessageProtocolSpec G₁ :=
  rfl

/-- The KZG answer to a query is the evaluation of the polynomial. -/
example (c : Fin (n + 1) → F) (q : F) :
    (KZG.oracleInterface F n).answer c q = KZG.evaluate c q := rfl

/-- The AGM bound applies to `KZG.ofAGM L M` for every algebraic adversary `M`, with no
hypothesis on `M`. The example reapplies `KZG.fixedClaimBindingAdvantage_ofAGM_le_agm`. It
checks only that the statement elaborates at these types. -/
example [SampleableType F] [DecidableEq G₂] (he : e g₁ g₂ ≠ 0) {σ : Type} (init : ProbComp σ)
    (impl : QueryImpl emptySpec0 (StateT σ ProbComp))
    (chal : (KZG.functionalCommitment e g₁ g₂ n).ChallengeSampler) (L : ℕ)
    (M : KZG.AGM.Adversary F G₁ G₂ (List (F × F))) (roots : CompPoly.CPolynomial F → List F)
    (complete : ∀ p, p ≠ 0 → ∀ a, p.eval a = 0 → a ∈ roots p) :
    (KZG.functionalCommitment e g₁ g₂ n).fixedClaimBindingAdvantage init impl chal L
        (KZG.ofAGM L M) ≤
      Pr{let b ← (PairingDLog.experiment g₁ g₂
        (KZG.AGM.reduction (n := n) g₂ roots (KZG.padClaims L) M))}[b = true]
        + 1 / (Fintype.card F : ENNReal) :=
  KZG.fixedClaimBindingAdvantage_ofAGM_le_agm e g₁ g₂ he init impl chal M roots complete

end KZG

section Merkle

variable (α : Type) [DecidableEq α] (s : Skeleton)

/-- The Merkle public parameters are trivial: setup returns `()`. -/
example : (Merkle.functionalCommitment α s).PP = PUnit := rfl

/-- A Merkle commitment is a root hash. -/
example : (Merkle.functionalCommitment α s).Cm = α := rfl

/-- The Merkle answer to a leaf index is the leaf value at that index. -/
example (d : LeafData α s) (idx : SkeletonLeafIndex s) :
    (Merkle.leafInterface α s).answer d idx = d.get idx := rfl

/-- The Merkle opening protocol spec at a leaf index carries an authentication path. -/
example (idx : SkeletonLeafIndex s) :
    (Merkle.functionalCommitment α s).openProtocolSpec idx =
      oneMessageProtocolSpec (List.Vector α idx.depth) :=
  rfl

end Merkle

namespace FunctionalCommitmentTest

/-! ### KZG over `ZMod 101` -/

private instance : Fact (Nat.Prime 101) := ⟨by norm_num⟩

private abbrev F := ZMod 101

private def e : F →ₗ[F] F →ₗ[F] F :=
  LinearMap.mk₂ F (· * ·) add_mul (fun _ _ _ => mul_assoc _ _ _) mul_add
    (fun _ _ _ => mul_left_comm _ _ _)

/-- The executable KZG scheme for polynomials of degree at most `2` over `ZMod 101`. -/
private abbrev kzg := KZG.functionalCommitmentOfSampler e 1 1 2 (KZG.trapdoorSampler F)

/-- Run setup, commit to `c`, and open the commitment at `q` to the claimed value `r`. The
prover is the honest prover for `c`. The run returns the verifier's decision. -/
private def kzgOpening (c : Fin 3 → F) (q r : F) : ProbComp Bool :=
  simulateQ coinsImpl do
    let pp ← kzg.setup
    let (cm, aux) ← kzg.commit pp c
    let decision ← kzg.interact (ChallengeSampler.uniform kzg) q (pp, cm, r)
      (kzg.prover q pp cm r c aux)
    decision

-- The honest value `c(2) = 1 + 2 * 2 + 3 * 2 ^ 2 = 17` is accepted, and `18` is rejected.
/-- info: (17, true, false) -/
#guard_msgs in
#eval do
  let c : Fin 3 → F := ![1, 2, 3]
  let honest ← OracleComp.runIO (kzgOpening c 2 17)
  let wrong ← OracleComp.runIO (kzgOpening c 2 18)
  return (KZG.evaluate c 2, honest, wrong)

-- `padClaims` truncates a long claim list and pads a short one with `(0, 0)`.
/-- info: ([(3, 4)], [(3, 4), (0, 0), (0, 0)]) -/
#guard_msgs in
#eval (KZG.padClaims 1 [((3 : F), (4 : F)), (0, 0)], KZG.padClaims 3 [((3 : F), (4 : F))])

/-! ### Merkle tree with an asymmetric hash -/

/-- The hash `H (l, r) = l && !r`. It is not symmetric and detects swapped children. -/
private def hash : QueryImpl (InductiveMerkleTree.spec Bool) Id :=
  ⟨fun x => x.1 && !x.2⟩

private abbrev merkle := Merkle.functionalCommitment Bool (.internal .leaf .leaf)

/-- The leaves `true` and `false`. The root is `H (true, false) = true`. -/
private def leaves : LeafData Bool (.internal .leaf .leaf) :=
  .internal (.leaf true) (.leaf false)

/-- Commit to `leaves` and open the leaf `idx` to the claimed value `r` with the honest
authentication path. The run returns the verifier's decision. -/
private def merkleOpening (idx : SkeletonLeafIndex (.internal .leaf .leaf)) (r : Bool) :
    ProbComp Bool :=
  simulateQ (unifFwdAnswerImpl hash) do
    let pp ← merkle.setup
    let (cm, aux) ← merkle.commit pp leaves
    let decision ← merkle.interact (ChallengeSampler.uniform merkle) idx (pp, cm, r)
      (merkle.prover idx pp cm r leaves aux)
    decision

-- Each leaf opens to its value, and the altered value is rejected.
/-- info: [(true, false), (true, false)] -/
#guard_msgs in
#eval do
  let left : SkeletonLeafIndex (.internal .leaf .leaf) := .ofLeft .ofLeaf
  let right : SkeletonLeafIndex (.internal .leaf .leaf) := .ofRight .ofLeaf
  let leftHonest ← OracleComp.runIO (merkleOpening left true)
  let leftWrong ← OracleComp.runIO (merkleOpening left false)
  let rightHonest ← OracleComp.runIO (merkleOpening right false)
  let rightWrong ← OracleComp.runIO (merkleOpening right true)
  return [(leftHonest, leftWrong), (rightHonest, rightWrong)]

/-! ### A concrete generic group bound -/

open GroupModel in
/-- A generic strategy without group operations. It claims the values `0` and `1` at the point
`0`, outputs the handle of `ck 0` as the commitment and the first proof, and omits the second
proof, which defaults to zero. -/
private def genericForgery : KZG.Generic.Adversary F (List (F × F)) := fun _ =>
  pure ⟨[(0, 0), (0, 1)], fun | .g₁ => [0, 0] | .g₂ => [] | .gₜ => []⟩

/-- The executable KZG scheme for polynomials of degree at most `1` over `ZMod 101`. -/
private abbrev kzg₁ := KZG.functionalCommitmentOfSampler e 1 1 1 (KZG.trapdoorSampler F)

/-- The functional commitment adversary that makes the same two claims as `genericForgery`. It
commits to `ck 0`, opens `(0, 0)` with the proof `ck 0` and `(0, 1)` with the proof `0`. -/
private def forgery : kzg₁.FixedClaimAdversary 2 :=
  ofPlainAdversary fun pp => pure (pp.1 0, ![⟨(0 : F), (0 : F), pp.1 0⟩, ⟨(0 : F), (1 : F), 0⟩])

/-- The KZG projection of `forgery` is the adversary that `genericForgery` induces. -/
private theorem toKZGAdversary_forgery (ck vk : Fin 2 → F) :
    KZG.toKZGAdversary forgery ck vk = genericForgery.toFunctionBindingAdversary e ck vk := by
  simp only [KZG.toKZGAdversary, forgery, toPlainAdversary_ofPlainAdversary, simulateQ_pure,
    map_pure, KZG.Generic.Adversary.toFunctionBindingAdversary, KZG.Generic.Adversary.run,
    GroupModel.HandleAdversary.run, GroupModel.run, genericForgery, StateT.run_pure]
  rfl

private theorem e_one_one : e 1 1 ≠ 0 := by
  change (1 : F) * 1 ≠ 0
  decide

/-- The executable KZG scheme against `forgery`: the generic group bound with `n = 1` and
`q = 0` is `((1 + 1) * (0 + 2 + 3) * (0 + 2 + 4) + 2) / 101 = 62 / 101`. -/
example : kzg₁.fixedClaimBindingAdvantage (pure ()) ⟨fun t => PEmpty.elim t⟩
      (ChallengeSampler.uniform kzg₁) 2 forgery ≤ 62 / 101 := by
  refine (KZG.fixedClaimBindingAdvantage_le_generic_ofSampler e 1 1 e_one_one
    (pure ()) ⟨fun t => PEmpty.elim t⟩ KZG.map_val_trapdoorSampler_evalDistEq _ forgery
    genericForgery (fun ck vk => ?_) 0 (isQueryBoundP_pure _ _ 0)).trans_eq ?_
  · rw [toKZGAdversary_forgery]
  · rw [ZMod.card]
    norm_num

/-! ### A Boolean challenge through the correctness experiment

The KZG and Merkle openings above have no challenges, and their runs call `interact` directly.
This scheme has an opening with one Boolean challenge, and its verifier accepts exactly when the
challenge is `false`. The checks run `correctnessExperiment` with a constant chooser and two
constant challenge samplers, one that always draws `false` and one that always draws `true`.
The kernel checks by `rfl` that the first run returns `true` and the second returns `false`.
The checks fail if the experiment ignores the supplied sampler or bypasses the chooser. -/

/-- The trivial interface: unit data, unit queries and unit answers. -/
private abbrev unitInterface : OracleInterface Unit where
  Query := Unit
  spec := Unit →ₒ Unit
  answer _ _ := ()

/-- The opening protocol spec with one Boolean challenge and no prover message. -/
private abbrev coinSpec : ProtocolSpec := ProtocolSpec.challenge Bool ProtocolSpec.done

/-- A functional commitment with trivial setup and commitments whose opening draws one Boolean
challenge. The verifier accepts exactly when the challenge is `false`. -/
private def coinFC : FunctionalCommitment emptySpec0 Unit unitInterface where
  PP := Unit
  Cm := Unit
  Aux := Unit
  setup := pure ()
  commit _ _ := pure ((), ())
  openProtocolSpec _ := coinSpec
  prover _ _ _ _ _ _ := (pure fun _ => pure ⟨⟩ : OracleComp _ (Bool → OracleComp _ PUnit))
  verifier _ := ⟨fun _ tr => OptionT.mk (pure (cond (show Bool from tr.1) none (some ⟨⟩)))⟩

/-- The challenge sampler that always draws `b`. -/
private def constChallenge (b : Bool) : coinFC.ChallengeSampler :=
  fun _ => ⟨fun | ⟨.inl _, _⟩ => (pure b : ProbComp Bool)⟩

/-- The chooser that picks the unit data and the unit query. -/
private def unitChooser : coinFC.DataChooser :=
  fun _ => pure ((), fun _ => pure ())

/-- Run the correctness experiment of `coinFC` with the challenge sampler that always draws
`b`. -/
private def coinRun (b : Bool) : ProbComp Bool :=
  coinFC.correctnessExperiment (pure ()) ⟨fun t => PEmpty.elim t⟩ (constChallenge b) unitChooser

/-- With the sampler that always draws `false`, the correctness experiment is the computation
that returns `true`: the verifier accepts. The kernel checks the equation by unfolding. -/
example : coinRun false = pure true := by rfl

/-- With the sampler that always draws `true`, the correctness experiment is the computation
that returns `false`: the verifier rejects. -/
example : coinRun true = pure false := by rfl

end FunctionalCommitmentTest
