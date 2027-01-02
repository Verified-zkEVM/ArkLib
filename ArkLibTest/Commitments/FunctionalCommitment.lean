/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/

import ArkLib.Commitments.FunctionalCommitment.Merkle
import ArkLib.Commitments.FunctionalCommitment.PlainScript
import ArkLib.Commitments.Functional.KZG.FunctionalCommitment
import ArkLib.Commitments.Functional.KZG.FunctionalCommitmentBounds
import ArkLib.Interactive.Choreo.Notation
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

The last checks run `correctnessExperiment` on a one-bit scheme whose opening draws one Boolean
challenge. The verifier accepts exactly when the challenge equals a function of the query, the
commitment and the claimed answer. Two choosers with different data and two constant samplers
give four runs, and the kernel checks each decision by `rfl`. Under one sampler the two choosers
give different decisions, and under one chooser the two samplers do. The checks fail if the
experiment skips the chooser or its continuation and uses default values, passes the wrong
commitment to the continuation, or ignores the supplied sampler. They do not test the order of
effects.

The final section builds a scheme with `FunctionalCommitment.ofPlainScript`. The data is a pair of
naturals, the commitment is the data itself, and the opening is a plain script in the `protocol`
notation: the prover sends the data, and the verifier checks that it equals the commitment and
answers the query with the claimed value. The script is perfectly complete, so
`fixedOracleCorrectness_ofPlainScript_of_perfectlyComplete` gives the scheme's correctness. A run
of setup, commit and the opening accepts an honest claim and rejects a wrong one.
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
The scheme `bitFC` commits to one bit by publishing it, answers every query with the data bit,
and opens with one Boolean challenge and no prover message. Its verifier accepts exactly when
the challenge equals `q && cm && r` for the query `q`, the commitment `cm` and the claimed answer
`r`. The chooser `bitChooser d` picks the data `d`, and its continuation chooses the commitment
it sees as the query. The checks run `correctnessExperiment` with the choosers for `d = true`
and `d = false` and with the constant samplers that always draw `true` and `false`. The kernel
checks all four decisions by `rfl`.

Under one sampler the two choosers give different decisions. A run that skips the chooser and
uses the default data and query `false`, or that uses the chooser's data and the default query,
reaches the decision `true` only under the sampler that draws `false`. It therefore fails the
check for `d = true` under the sampler that draws `true`. The same check fails if the run
passes a wrong commitment to the continuation or a wrong answer to the verifier. Under one
chooser the two samplers also give different decisions, which a run that ignores the supplied
sampler cannot reproduce. The checks do not test the order of effects, since every computation
in this scheme is deterministic. -/

/-- The bit interface: the data is a bit, a query is a bit, and the answer is the data bit. -/
private abbrev bitInterface : OracleInterface Bool where
  Query := Bool
  spec := Bool →ₒ Bool
  answer d _ := d

/-- The opening protocol spec with one Boolean challenge and no prover message. -/
private abbrev coinProtocolSpec : ProtocolSpec := ProtocolSpec.challenge Bool ProtocolSpec.done

/-- A functional commitment to one bit whose opening draws one Boolean challenge. The commitment
is the data bit. The verifier at the query `q` accepts the statement `(pp, cm, r)` exactly when
the challenge equals `q && cm && r`. -/
private def bitFC : FunctionalCommitment emptySpec0 Bool bitInterface where
  PP := Unit
  Cm := Bool
  Aux := Unit
  setup := pure ()
  commit _ d := pure (d, ())
  openProtocolSpec _ := coinProtocolSpec
  prover _ _ _ _ _ _ := (pure fun _ => pure ⟨⟩ : OracleComp _ (Bool → OracleComp _ PUnit))
  verifier q := ⟨fun stmt tr => OptionT.mk (pure
    (if (show Bool from tr.1) =
        ((show Bool from q) && (show Bool from stmt.2.1) && (show Bool from stmt.2.2))
      then some ⟨⟩ else none))⟩

/-- The challenge sampler that always draws `b`. -/
private def constChallenge (b : Bool) : bitFC.ChallengeSampler :=
  fun _ => ⟨fun | ⟨.inl _, _⟩ => (pure b : ProbComp Bool)⟩

/-- The chooser that picks the data `d` and then chooses the commitment it sees as the query. -/
private def bitChooser (d : Bool) : bitFC.DataChooser :=
  fun _ => pure (d, fun cm => pure (show Bool from cm))

/-- Run the correctness experiment of `bitFC` with the chooser `bitChooser d` and the challenge
sampler that always draws `b`. -/
private def bitRun (d b : Bool) : ProbComp Bool :=
  bitFC.correctnessExperiment (pure ()) ⟨fun t => PEmpty.elim t⟩ (constChallenge b)
    (bitChooser d)

/-- With the data `true` and the challenge `true`, the query, commitment and answer are `true`,
and the verifier accepts. The kernel checks the equation by unfolding. -/
example : bitRun true true = pure true := by rfl

/-- With the data `false` and the challenge `true`, the verifier expects the challenge `false`
and rejects. -/
example : bitRun false true = pure false := by rfl

/-- With the data `true` and the challenge `false`, the verifier expects the challenge `true`
and rejects. -/
example : bitRun true false = pure false := by rfl

/-- With the data `false` and the challenge `false`, the verifier accepts. -/
example : bitRun false false = pure true := by rfl

/-! ### An opening given by a plain script -/

/-- The pair interface: the data is a pair of naturals, a query picks a coordinate, and the
answer is that coordinate. -/
private abbrev pairInterface : OracleInterface (Fin 2 → ℕ) where
  Query := Fin 2
  spec := Fin 2 →ₒ ℕ
  answer d i := d i

/-- The opening protocol spec: the prover sends one pair. -/
private abbrev sendPairSpec : ProtocolSpec :=
  ProtocolSpec.message (Fin 2 → ℕ) fun _ => ProtocolSpec.done

open scoped Interactive.Choreo.ProtocolNotation in
/-- The opening script at the query `i`. The statement is `(pp, cm, r)` and the prover holds the
data and the committer's state. The prover sends the data `d`, and the verifier checks
`d = cm` and `d i = r`. -/
private def sendPairScript (i : Fin 2) :
    Choreo.PlainScript (Unit × (Fin 2 → ℕ) × ℕ) ℕ sendPairSpec ((Fin 2 → ℕ) × Unit)
      ((Fin 2 → ℕ) × Unit) :=
  protocol
    input (_pp, cm, r), witness w
    prover sends d : Fin 2 → ℕ := w.1
    verifier checks "opens" : d = cm ∧ d i = r
    output r

/-- The commitment publishes the pair, and the opening for each query is `sendPairScript`. -/
private abbrev pairFC : FunctionalCommitment emptySpec0 (Fin 2 → ℕ) pairInterface :=
  ofPlainScript (pure ()) (fun _ d => pure (d, ())) (fun _ => sendPairSpec) sendPairScript

/-- The input relation of the opening at `i`: the prover's data is the commitment, and its
coordinate `i` is the claimed answer. -/
private def pairRel (i : Fin 2) :
    Set (((Unit × (Fin 2 → ℕ) × ℕ) × Unit) × ((Fin 2 → ℕ) × Unit)) :=
  {x | x.2.1 = x.1.1.2.1 ∧ x.2.1 i = x.1.1.2.2}

/-- The opening script is perfectly complete from `pairRel i`. -/
private theorem sendPairScript_perfectlyComplete (i : Fin 2) :
    Choreo.PerfectlyComplete (sendPairScript i) (pairRel i) Set.univ := by
  rintro ⟨⟨pp, cm, r⟩, u⟩ w ⟨hcm, hr⟩ obs hobs
  refine ⟨?_, Set.mem_univ _⟩
  simp only at hcm hr
  subst hcm hr
  simp only [Choreo.jointRun, sendPairScript, Choreo.jointRunAux, Choreo.liftUnif] at hobs
  rw [mem_support_bind_iff] at hobs
  obtain ⟨x, hx, hobs⟩ := hobs
  rw [mem_support_bind_iff] at hobs
  obtain ⟨res, hres, hobs⟩ := hobs
  replace hx := support_simulateQ_subset _ _ hx
  replace hres := support_simulateQ_subset _ _ hres
  rw [mem_support_pure_iff] at hx hres hobs
  subst hx hres hobs
  simp

/-- Honest commitment puts every opening claim into `pairRel`, so the scheme is correct under
every fixed answer table and every challenge sampler. -/
private theorem pairFC_fixedOracleCorrectness (chal : pairFC.ChallengeSampler) :
    pairFC.FixedOracleCorrectness chal :=
  fixedOracleCorrectness_ofPlainScript_of_perfectlyComplete pairRel
    (fun _ _ _ data committed hcommitted _ => by
      change committed ∈ support (pure (data, ()) : ProbComp ((Fin 2 → ℕ) × Unit)) at hcommitted
      rw [mem_support_pure_iff] at hcommitted
      subst hcommitted
      exact ⟨rfl, rfl⟩)
    sendPairScript_perfectlyComplete chal

/-- The opening has no challenges, so the sampler eliminates every challenge node: the root is a
prover move, and `ProtocolSpec.done` has no nodes. -/
private def noPairChallenge : pairFC.ChallengeSampler :=
  fun _ => ⟨fun
    | ⟨.inl ⟨⟩, h⟩ => nomatch h
    | ⟨.inr ⟨_, n⟩, _⟩ => n.elim⟩

/-- Run setup, commit to `d`, and open the commitment at `i` to the claimed value `r` with the
honest prover. The run returns the verifier's decision. -/
private def pairOpening (d : Fin 2 → ℕ) (i : Fin 2) (r : ℕ) : ProbComp Bool :=
  simulateQ coinsImpl do
    let pp ← pairFC.setup
    let (cm, aux) ← pairFC.commit pp d
    let decision ← pairFC.interact noPairChallenge i (pp, cm, r)
      (pairFC.prover i pp cm r d aux)
    decision

-- The coordinate `1` of `(3, 5)` opens to `5`, and the claim `4` is rejected.
/-- info: (true, false) -/
#guard_msgs in
#eval do
  let honest ← OracleComp.runIO (pairOpening ![3, 5] 1 5)
  let wrong ← OracleComp.runIO (pairOpening ![3, 5] 1 4)
  return (honest, wrong)

end FunctionalCommitmentTest
