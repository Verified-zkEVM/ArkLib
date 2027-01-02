/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen, Quang Dao, Alexander Hicks
-/
module

public import ArkLib.Interactive.Choreo.Completeness
public import ArkLib.Interactive.Choreo.Knowledge
public import ArkLib.Interactive.Choreo.Notation
public import ArkLib.ProofSystem.Binius.BinaryBasefold.Completeness
public import ArkLib.ProofSystem.Binius.BinaryBasefold.Knowledge
public import ArkLib.ProofSystem.RingSwitching.PrefixHead

/-!
# Native unrolled FRI-Binius as a protocol block

This module composes the computable ring-switching head (`RingSwitching.PrefixHead`) in front of
the general-multiplier Binary Basefold evaluation IOP (`Binius.BinaryBasefold.basefoldTable`) to
give the native `ArkLib.Interactive` unrolled FRI-Binius polynomial commitment evaluation protocol
([DP24], Construction 5.1) in `protocol` notation, with zero legacy `OracleReduction` imports.

Given a witness polynomial `t` over a degree-`2 ^ κ` binary extension `L / K` (presented by a
`ComputableBasis K L κ`) committed as `f⁽⁰⁾ = encode β t`:

1. **Ring-switching head (`fribiniusHeadScript`):** the prover sends the `2 ^ κ` component
   evaluations of `t`, the verifier checks reconstruction against `stmt.zLow`, draws a row
   challenge `row : Fin κ → L`, and outputs a batched product-sum target together with the public
   multiplier table `multiplierSeq B out`.
2. **Binary Basefold (`fribiniusTailScript`):** runs `BinaryBasefold.basefoldTable` on that
   product-sum claim against the committed word `f⁽⁰⁾` over `k + 1` blocks of `ϑ` rounds and `γ`
   query repetitions.

When `stmt.nPack = 2 ^ (ϑ * (k + 1))` and `s = 0`, `PrefixHead.prefixWeight_fullCube` recovers
the full-cube Construction 5.1 statement of [DP24]. General `nPack` and `s` also cover the
truncated-prefix and surplus-coordinate ring switching used by Binius64.

## Main definitions

* `Binius.FRIBinius.Protocol.packedOfInput`: the Boolean-cube table of a multilinear witness
  `t : Sumcheck.Input L 1 m`.
* `Binius.FRIBinius.Protocol.multiplierSeq`: the `ℕ → L` multiplier sequence induced by
  `RingSwitching.PrefixHead.multiplierTable`.
* `Binius.FRIBinius.Protocol.fribiniusProtocolSpec`: the composed `OracleProtocolSpec` of the
  ring-switching head followed by `BinaryBasefold`.
* `Binius.FRIBinius.Protocol.fribiniusHeadScript`, `Binius.FRIBinius.Protocol.fribiniusTailScript`,
  `Binius.FRIBinius.Protocol.fribiniusScript`: the head, Basefold tail, and composed native
  unrolled FRI-Binius `protocol` block.
* `Binius.FRIBinius.Protocol.fribiniusInputRel`, `Binius.FRIBinius.Protocol.fribiniusKnowledgeRel`:
  the completeness and knowledge-soundness input relations.
* `Binius.FRIBinius.Protocol.fribiniusKnowledgeError`: the round-by-round knowledge error profile
  combining `headError κ L` and `basefoldKnowledgeError L ϑ k R γ`.

## Main statements

* `Binius.FRIBinius.Protocol.tableInnerProduct_multiplierSeq`: agreement between
  `BinaryBasefold.tableInnerProduct` on `multiplierSeq` and the `Cube m` product sum of
  `PrefixHead.multiplierTable`.
* `Binius.FRIBinius.Protocol.fribinius_perfectlyComplete`,
  `Binius.FRIBinius.Protocol.fribinius_completeness`: perfect completeness
  (`completenessWithOracle`, error `0`) for every challenge oracle.
* `Binius.FRIBinius.Protocol.fribinius_rbrKnowledgeSoundness`: end-to-end
  `OracleVerifier.rbrKnowledgeSoundness` under uniform challenge sampling.
* `Binius.FRIBinius.Protocol.sum_challengeNodesOn_fribiniusKnowledgeError_le`: along every path,
  the round-by-round knowledge errors sum to at most
  `κ / |L| + ℓ · 2 / |L| + ∑_{b ≤ k} ϑ · 2 ^ (ℓ + R - ϑ(b + 1)) / |L| + (1/2 + 1/(2 · 2^R))^γ`.

## References

* [Diamond, B. E., and Posen, J., *Polylogarithmic Proofs for Multilinears over Binary
  Towers*][DP24], Constructions 3.1, 4.12, and 5.1.

Parts of this file were produced with Antigravity, Claude, and Codex.
-/

@[expose] public section

namespace Binius.FRIBinius.Protocol

open Interactive Interactive.Choreo Interaction OracleComp PFunctor
open Binius.BinaryBasefold
open RingSwitching.PrefixHead
open RingSwitching.Packing.TensorPrefix.Computable (Cube)
open Sumcheck (Input)
open Fri (historySlot)
open scoped BigOperators ENNReal NNReal Interactive.Choreo.ProtocolNotation

/-! ### Boolean-table bridge between `PrefixHead` and `BinaryBasefold` -/

section Bridge

variable {K L : Type} [Field K] [Field L] [Algebra K L] {κ m s : ℕ}

/-- The Boolean-cube evaluation table of a multilinear witness `t : Input L 1 m`. -/
def packedOfInput (t : Input L 1 m) : Cube m → L :=
  fun y => t.val.eval fun i => if y i = 1 then 1 else 0

/-- The `ℕ → L` multiplier table induced by `RingSwitching.PrefixHead.multiplierTable` on
`Fin (2 ^ m)` in little-endian bit order, extended by `0` outside `2 ^ m`. -/
def multiplierSeq (B : ComputableBasis K L κ) (out : OutputStatement L κ m s) (j : ℕ) : L :=
  if h : j < 2 ^ m then
    multiplierTable B out.nPack out.z out.surplus out.row (finFunctionFinEquiv.symm ⟨j, h⟩)
  else 0

private theorem finFunctionFinEquiv_symm_eq_one_iff {j : Fin (2 ^ m)} (i : Fin m) :
    finFunctionFinEquiv.symm j i = 1 ↔ (j : ℕ).testBit (i : ℕ) = true := by
  have hval : (finFunctionFinEquiv.symm j i : ℕ) = (j : ℕ) / 2 ^ (i : ℕ) % 2 := by
    simp [finFunctionFinEquiv_symm_apply_val]
  rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_iff, ← hval]
  exact ⟨fun h => by simp [h], fun h => Fin.ext h⟩

/-- `lagrangeCoeffs t j` agrees with `packedOfInput t` at `finFunctionFinEquiv.symm ⟨j, hj⟩`. -/
theorem lagrangeCoeffs_eq_packedOfInput (t : Input L 1 m) (j : Fin (2 ^ m)) :
    lagrangeCoeffs t (j : ℕ) = packedOfInput t (finFunctionFinEquiv.symm j) := by
  simp only [lagrangeCoeffs, packedOfInput]
  congr 1
  funext i
  by_cases h : (j : ℕ).testBit (i : ℕ) = true
  · rw [h, (finFunctionFinEquiv_symm_eq_one_iff i).mpr h]
    rfl
  · have hne : finFunctionFinEquiv.symm j i ≠ 1 := fun h1 =>
      h ((finFunctionFinEquiv_symm_eq_one_iff i).mp h1)
    simp [h, hne]

/-- The `BinaryBasefold` inner product of `multiplierSeq B out` with `t` equals the `PrefixHead`
product sum of `packedOfInput t` with `multiplierTable`. -/
theorem tableInnerProduct_multiplierSeq (B : ComputableBasis K L κ)
    (out : OutputStatement L κ m s) (t : Input L 1 m) :
    tableInnerProduct m (multiplierSeq B out) t =
      ∑ y : Cube m, packedOfInput t y *
        multiplierTable B out.nPack out.z out.surplus out.row y := by
  rw [tableInnerProduct, Finset.sum_range]
  refine (Fintype.sum_equiv (finFunctionFinEquiv (m := 2) (n := m)).symm _ _ fun j => ?_)
  simp only [multiplierSeq, j.isLt, ↓reduceDIte, lagrangeCoeffs_eq_packedOfInput]
  ring

end Bridge

/-! ### Protocol specification and script -/

section Script

variable {K L : Type} [Field K] [Field L] [Algebra K L] [DecidableEq L] {κ : ℕ}

/-- The protocol specification of native unrolled FRI-Binius: the two-move ring-switching head
followed by Binary Basefold. -/
abbrev fribiniusProtocolSpec (κ : ℕ) (L : Type) [Field L] (ϑ k R γ : ℕ) : OracleProtocolSpec :=
  FreeM.append (headProtocolSpec κ L) fun _ => basefoldProtocolSpec L ϑ k R γ

/-- The ring-switching head of native unrolled FRI-Binius, carrying the packed multilinear witness
`t : Input L 1 m` and forwarding the initial commitment oracle `historySlot L 0`. -/
def fribiniusHeadScript (B : ComputableBasis K L κ) {m s : ℕ} :
    OracleScript (Statement L κ m s) (historySlot L 0).bundle
      (OutputStatement L κ m s) (historySlot L 0).bundle (headProtocolSpec κ L)
      (Input L 1 m) (Input L 1 m) :=
  protocol
    input stmt, oracles o, witness t
    prover sends columns : Fin (2 ^ κ) → L :=
      honestColumns B stmt.nPack stmt.z stmt.surplus (packedOfInput t)
    verifier checks "reconstruct" : stmt.value = reconstruct B stmt.zLow columns
    verifier sends challenge row : Fin κ → L
    output ⟨stmt.z, stmt.surplus, stmt.nPack, batchColumns B columns row, row⟩, oracles o

/-- The oracle verifier of `fribiniusHeadScript` is definitionally `PrefixHead.headVerifier`. -/
theorem oracleVerifier_fribiniusHeadScript (B : ComputableBasis K L κ) {m s : ℕ} :
    oracleVerifier (fribiniusHeadScript B (m := m) (s := s)) =
      headVerifier B (historySlot L 0).bundle :=
  rfl

/-- The Binary Basefold tail of native unrolled FRI-Binius, running `basefoldTable` on the target
and multiplier table produced by the ring-switching head. -/
def fribiniusTailScript (B : ComputableBasis K L κ) (β : ℕ → L) {ϑ k s : ℕ} (R γ : ℕ) :
    OracleScript (OutputStatement L κ (ϑ * (k + 1)) s) (historySlot L 0).bundle
      Unit OracleBundle.empty (basefoldProtocolSpec L ϑ k R γ)
      (Input L 1 (ϑ * (k + 1))) (Input L 1 (ϑ * (k + 1))) :=
  fun out => basefoldTable β (ϑ := ϑ) (k := k) R γ (out.target, multiplierSeq B out)

/-- **Native unrolled FRI-Binius** ([DP24], Construction 5.1) in `protocol` notation: the
computable ring-switching head followed by general-multiplier Binary Basefold. -/
def fribiniusScript (B : ComputableBasis K L κ) (β : ℕ → L) {ϑ k s : ℕ} (R γ : ℕ) :
    OracleScript (Statement L κ (ϑ * (k + 1)) s) (historySlot L 0).bundle
      Unit OracleBundle.empty (fribiniusProtocolSpec κ L ϑ k R γ)
      (Input L 1 (ϑ * (k + 1))) (Input L 1 (ϑ * (k + 1))) :=
  protocol
    input stmt
    run out ← fribiniusHeadScript B
    run fribiniusTailScript B β R γ

/-- `fribiniusScript` is definitionally `Choreo.bind` of `fribiniusHeadScript` and
`fribiniusTailScript`. -/
theorem fribiniusScript_eq_bind (B : ComputableBasis K L κ) (β : ℕ → L) {ϑ k s : ℕ} (R γ : ℕ) :
    fribiniusScript B β (ϑ := ϑ) (k := k) (s := s) R γ =
      fun stmt => (fribiniusHeadScript B stmt).bind (fribiniusTailScript B β R γ) :=
  rfl

end Script

/-! ### Perfect completeness -/

section Completeness

variable {K L : Type} [Field K] [Field L] [Algebra K L] [DecidableEq L] {κ : ℕ}

/-- The completeness input relation of native unrolled FRI-Binius: the claimed source evaluation
matches `packedOfInput t` and the committed word `w 0` is `encode β t`. -/
def fribiniusInputRel (B : ComputableBasis K L κ) (β : ℕ → L) {m s : ℕ} :
    Set ((Statement L κ m s × (historySlot L 0).bundle.Data) × Input L 1 m) :=
  {((stmt, w), t) |
    stmt.value = sourceEvaluation B stmt.nPack stmt.zLow stmt.z stmt.surplus (packedOfInput t) ∧
    w 0 = encode β t}

/-- The intermediate completeness relation after the ring-switching head. -/
def fribiniusMidInputRel (B : ComputableBasis K L κ) (β : ℕ → L) {m s : ℕ} :
    Set ((OutputStatement L κ m s × (historySlot L 0).bundle.Data) × Input L 1 m) :=
  {((out, w), t) |
    out.target = tableInnerProduct m (multiplierSeq B out) t ∧
    w 0 = encode β t}

/-- Perfect completeness of the ring-switching head carrying `t : Input L 1 m`. -/
theorem fribiniusHead_perfectlyComplete (B : ComputableBasis K L κ) (β : ℕ → L) {m s : ℕ} :
    PerfectlyComplete (fribiniusHeadScript B (m := m) (s := s))
      (fribiniusInputRel B β) (fribiniusMidInputRel B β) := by
  rintro ⟨stmt, w⟩ t ⟨hval, hw⟩ obs hobs
  have hrec : stmt.value = reconstruct B stmt.zLow
      (honestColumns B stmt.nPack stmt.z stmt.surplus (packedOfInput t)) :=
    hval.trans (reconstruct_honestColumns B stmt.nPack stmt.zLow stmt.z stmt.surplus
      (packedOfInput t)).symm
  simp only [Choreo.jointRun, fribiniusHeadScript, withInputOracles] at hobs
  rw [Choreo.jointRunAux_send, Choreo.liftUnif_pure, pure_bind] at hobs
  dsimp only at hobs
  rw [Choreo.jointRunAux_check, Choreo.jointRunAux_challenge] at hobs
  simp only [Choreo.jointRunAux_finish, simulateQ_bind, simulateQ_pure, support_bind,
    support_pure, Set.mem_iUnion, Set.mem_singleton_iff, exists_prop, exists_eq_left,
    VerifierComp.eval_monadPure] at hobs
  obtain ⟨_, ⟨row, -, rfl⟩, rfl⟩ := hobs
  simp only [hrec, decide_true, List.all_nil, Bool.and_true, ite_true]
  refine ⟨trivial, ?_, hw⟩
  rw [batchColumns_honestColumns, tableInnerProduct_multiplierSeq]

/-- Perfect completeness of the Binary Basefold tail for native unrolled FRI-Binius. -/
theorem fribiniusTail_perfectlyComplete [CharP L 2] (B : ComputableBasis K L κ) (β : ℕ → L)
    {ϑ k s : ℕ} (hβ : ∀ j < ϑ * (k + 1), subspaceVanishing β j (β j) ≠ 0) (R γ : ℕ) :
    PerfectlyComplete (fribiniusTailScript B β (ϑ := ϑ) (k := k) (s := s) R γ)
      (fribiniusMidInputRel B β) Set.univ := by
  rintro ⟨out, w⟩ t ⟨htarget, hw⟩ obs hobs
  exact basefoldTable_perfectlyComplete hβ R γ ((out.target, multiplierSeq B out), w) t
    ⟨htarget, hw⟩ obs hobs

/-- **Perfect completeness of native unrolled FRI-Binius** ([DP24], Construction 5.1): every
honest run from `fribiniusInputRel` accepts. -/
theorem fribinius_perfectlyComplete [CharP L 2] (B : ComputableBasis K L κ) (β : ℕ → L)
    {ϑ k s : ℕ} (hβ : ∀ j < ϑ * (k + 1), subspaceVanishing β j (β j) ≠ 0) (R γ : ℕ) :
    PerfectlyComplete (fribiniusScript B β (ϑ := ϑ) (k := k) (s := s) R γ)
      (fribiniusInputRel B β) Set.univ := by
  rw [fribiniusScript_eq_bind]
  exact (fribiniusHead_perfectlyComplete B β).bind (fribiniusTail_perfectlyComplete B β hβ R γ)

/-- **Completeness of native unrolled FRI-Binius**: for every challenge oracle, the projected
oracle reduction is complete with error `0` from `fribiniusInputRel`. -/
theorem fribinius_completeness [CharP L 2] (B : ComputableBasis K L κ) (β : ℕ → L)
    {ϑ k s : ℕ} (hβ : ∀ j < ϑ * (k + 1), subspaceVanishing β j (β j) ≠ 0) (R γ : ℕ)
    (oracle : StatefulOracle unifSpec
      (challengeSpec oracleRoles (fribiniusProtocolSpec κ L ϑ k R γ))) :
    (Choreo.oracleReduction (fribiniusScript B β (ϑ := ϑ) (k := k) (s := s) R γ))
      |>.completenessWithOracle oracle (fribiniusInputRel B β) Set.univ 0 :=
  (fribinius_perfectlyComplete B β hβ R γ).completeness oracle

end Completeness

/-! ### Round-by-round knowledge soundness -/

section Soundness

/-- Uniform challenge sampler synthesis for `headProtocolSpec`. -/
instance instHasUniformChallengesHeadProtocolSpec {L : Type} [SampleableType L] {κ : ℕ} :
    HasUniformChallenges (headProtocolSpec κ L) :=
  HasUniformChallenges.message (Fin (2 ^ κ) → L)
    (fun _ => OracleProtocolSpec.challenge (Fin κ → L) .done)

/-- Uniform challenge sampler synthesis for `fribiniusProtocolSpec`. -/
instance instHasUniformChallengesFribiniusProtocolSpec {L : Type} [Field L] [SampleableType L]
    {κ ϑ k R γ : ℕ} :
    HasUniformChallenges (fribiniusProtocolSpec κ L ϑ k R γ) :=
  HasUniformChallenges.append (headProtocolSpec κ L) fun _ => basefoldProtocolSpec L ϑ k R γ

variable {K L : Type} [Field K] [Field L] [Algebra K L] [Fintype L] {κ : ℕ}

/-- **The round-by-round knowledge errors of native unrolled FRI-Binius**: `κ / |L|` at the
ring-switching row challenge, followed by `basefoldKnowledgeError L ϑ k R γ` at the Sum-check
and query challenges. -/
noncomputable def fribiniusKnowledgeError (κ : ℕ) (L : Type) [Field L] [Fintype L]
    (ϑ k R γ : ℕ) :
    ChallengeNode oracleRoles (fribiniusProtocolSpec κ L ϑ k R γ) → ℝ≥0∞ :=
  combineDraw (m := fun _ => ℝ≥0∞) oracleRoles (headProtocolSpec κ L)
    (fun _ => basefoldProtocolSpec L ϑ k R γ)
    (headError κ L) (fun _ => basefoldKnowledgeError L ϑ k R γ)

/-- The sum of `headError` along any path of `headProtocolSpec` is at most `κ / |L|`. -/
theorem sum_challengeNodesOn_headError_le (κ : ℕ) (L : Type) [Fintype L]
    (path : FreeM.Path (headProtocolSpec κ L)) :
    ∑ c ∈ challengeNodesOn oracleRoles (headProtocolSpec κ L) path, headError κ L c ≤
      ((κ : ℝ≥0) / (Fintype.card L : ℝ≥0) : ℝ≥0) := by
  rcases path with ⟨cols, row, ⟨⟩⟩
  rw [sum_challengeNodesOn_sender (h := rfl), sum_challengeNodesOn_receiver (h := rfl),
    challengeNodesOn_pure, Finset.sum_empty, add_zero]
  exact le_rfl

/-- **Path error sum of native unrolled FRI-Binius**: along every run, the round-by-round
knowledge errors sum to at most `κ / |L|` plus the Binary Basefold path error bound. -/
theorem sum_challengeNodesOn_fribiniusKnowledgeError_le (κ : ℕ) (L : Type) [Field L] [Fintype L]
    (ϑ k R γ : ℕ) (path : FreeM.Path (fribiniusProtocolSpec κ L ϑ k R γ)) :
    ∑ c ∈ challengeNodesOn oracleRoles (fribiniusProtocolSpec κ L ϑ k R γ) path,
        fribiniusKnowledgeError κ L ϑ k R γ c ≤
      (((κ : ℝ≥0) / (Fintype.card L : ℝ≥0) : ℝ≥0) : ℝ≥0∞) +
        (((ϑ * (k + 1) : ℕ) : ℝ≥0∞) * (2 / Fintype.card L) +
          ∑ b : Fin (k + 1),
            (ϑ : ℝ≥0∞) * (2 ^ (ϑ * (k + 1) + R - ϑ * (b + 1)) / Fintype.card L) +
          ((1 / 2 : ℝ≥0∞) + 1 / (2 * 2 ^ R)) ^ γ) := by
  rw [fribiniusKnowledgeError, sum_challengeNodesOn_combineDraw]
  exact add_le_add (sum_challengeNodesOn_headError_le κ L _)
    (sum_challengeNodesOn_basefoldKnowledgeError_le ϑ k R γ _)

variable [DecidableEq L] [SampleableType L]
variable (𝔽q : Type) [Field 𝔽q] [Fintype 𝔽q] [Fact (Fintype.card 𝔽q = 2)] [Algebra 𝔽q L]
variable {d : ℕ} [NeZero d] (β' : Fin d → L) [Fact (LinearIndependent 𝔽q β')]
variable [Fact (β' 0 = 1)] {ϑ k R : ℕ} [NeZero ϑ] [NeZero R] (hrate : ϑ * (k + 1) + R < d)

/-- The input relation for round-by-round knowledge soundness of native unrolled FRI-Binius:
the claimed source evaluation holds for `packedOfInput t` and `w 0` is within unique-decoding
distance of `encode β t`. -/
def fribiniusKnowledgeRel (B : ComputableBasis K L κ) (β : ℕ → L) {s : ℕ} :
    Set ((Statement L κ (ϑ * (k + 1)) s × (historySlot L 0).bundle.Data) ×
      Input L 1 (ϑ * (k + 1))) :=
  {((stmt, w), t) |
    CloseToCommitment 𝔽q β' hrate β (w 0) t ∧
    stmt.value = sourceEvaluation B stmt.nPack stmt.zLow stmt.z stmt.surplus (packedOfInput t)}

/-- The intermediate knowledge relation between `PrefixHead` and `BinaryBasefold.basefoldTable`. -/
def fribiniusMidKnowledgeRel (B : ComputableBasis K L κ) (β : ℕ → L) {s : ℕ} :
    Set ((OutputStatement L κ (ϑ * (k + 1)) s × (historySlot L 0).bundle.Data) ×
      Input L 1 (ϑ * (k + 1))) :=
  {((out, w), t) |
    CloseToCommitment 𝔽q β' hrate β (w 0) t ∧
    out.target = tableInnerProduct (ϑ * (k + 1)) (multiplierSeq B out) t}

/-- Round-by-round knowledge soundness of the ring-switching head carrying `t : Input L 1 ℓ`. -/
theorem fribiniusHead_rbrKnowledgeSoundness (B : ComputableBasis K L κ) (β : ℕ → L) {s : ℕ}
    (hbasis : ∀ j : Fin d, β j = β' j) :
    (oracleVerifier (fribiniusHeadScript B (m := ϑ * (k + 1)) (s := s)))
      |>.rbrKnowledgeSoundness
        (fribiniusKnowledgeRel 𝔽q β' hrate B β)
        (fribiniusMidKnowledgeRel 𝔽q β' hrate B β)
        (headError κ L) := by
  refine RBRKnowledgeCert.oracleVerifier_rbrKnowledgeSoundnessUsing _ _ _ _ _ fun claim => ?_
  obtain ⟨stmt, w⟩ := claim
  refine .ofTree ?_
  change RBRKnowledgeTree oracleRoles
    (OracleProtocolSpec.message (Fin (2 ^ κ) → L) fun _ =>
      OracleProtocolSpec.challenge (Fin κ → L) .done)
    _ _ _ _ _ _
  refine .messageKeep fun columns => ?_
  refine .oracleChallenge (fun _ => Input L 1 (ϑ * (k + 1)))
    (fun row t => CloseToCommitment 𝔽q β' hrate β (w 0) t ∧
      headVerify B stmt.zLow stmt.value columns row =
        some (∑ y, packedOfInput t y *
          multiplierTable B stmt.nPack stmt.z stmt.surplus row y))
    (fun _ => id) ?_ fun row => .done id ?_
  · change Pr{let row ← $ᵗ (Fin κ → L)}[∃ t,
      ¬ (CloseToCommitment 𝔽q β' hrate β (w 0) t ∧
          stmt.value = sourceEvaluation B stmt.nPack stmt.zLow stmt.z stmt.surplus
            (packedOfInput t)) ∧
        (CloseToCommitment 𝔽q β' hrate β (w 0) t ∧
          headVerify B stmt.zLow stmt.value columns row =
            some (∑ y, packedOfInput t y *
              multiplierTable B stmt.nPack stmt.z stmt.surplus row y))] ≤
      ((κ : ℝ≥0) / (Fintype.card L : ℝ≥0) : ℝ≥0)
    by_cases hExists : ∃ t, CloseToCommitment 𝔽q β' hrate β (w 0) t
    · obtain ⟨t₀, ht₀⟩ := hExists
      by_cases hVal : stmt.value =
          sourceEvaluation B stmt.nPack stmt.zLow stmt.z stmt.surplus (packedOfInput t₀)
      · rw [prEvent_eq_zero_of_forall_not]
        · exact zero_le
        · rintro row ⟨t, hBad, hClose, -⟩
          have ht := closeToCommitment_unique 𝔽q β' hrate hbasis (Nat.pos_of_neZero ϑ) hClose ht₀
          exact hBad ⟨hClose, ht ▸ hVal⟩
      · refine (prEvent_mono _ _ _ ?_).trans
          (prob_headVerify_target_collision_le B stmt.nPack stmt.zLow stmt.z stmt.surplus
            stmt.value (packedOfInput t₀) columns hVal)
        rintro row ⟨t, -, hClose, hVerify⟩
        obtain rfl := closeToCommitment_unique 𝔽q β' hrate hbasis (Nat.pos_of_neZero ϑ) hClose ht₀
        exact hVerify
    · rw [prEvent_eq_zero_of_forall_not]
      · exact zero_le
      · rintro row ⟨t, -, hClose, -⟩
        exact hExists ⟨t, hClose⟩
  · intro t ht
    obtain ⟨out, hVerify, hOut⟩ := (OracleVerifier.validAcceptance_iff_verifyWith _ _ _ _).mp ht
    change (headVerifier B (historySlot L 0).bundle).verifyWith stmt ⟨columns, row, ⟨⟩⟩ (w, ()) =
      some out at hVerify
    change CloseToCommitment 𝔽q β' hrate β
        (((headVerifier B (historySlot L 0).bundle).outputMap stmt ⟨columns, row, ⟨⟩⟩).f (w, ()) 0)
        t ∧
      out.target = tableInnerProduct (ϑ * (k + 1)) (multiplierSeq B out) t at hOut
    rw [headVerifier_output_input] at hOut
    rw [headVerifier_verifyWith] at hVerify
    simp only [Option.map_eq_some_iff] at hVerify
    obtain ⟨target, hTarget, rfl⟩ := hVerify
    refine ⟨hOut.1, hTarget.trans (congrArg some ?_)⟩
    dsimp only at hOut ⊢
    rw [hOut.2, tableInnerProduct_multiplierSeq]
    rfl

/-- Round-by-round knowledge soundness of `fribiniusTailScript` from `fribiniusMidKnowledgeRel`. -/
theorem fribiniusTail_rbrKnowledgeSoundness (B : ComputableBasis K L κ) (β : ℕ → L) {s : ℕ}
    (hbasis : ∀ j : Fin d, β j = β' j) (γ : ℕ) :
    (oracleVerifier (fribiniusTailScript B β (ϑ := ϑ) (k := k) (s := s) R γ))
      |>.rbrKnowledgeSoundness
        (fribiniusMidKnowledgeRel 𝔽q β' hrate B β) Set.univ.unitRelation
        (basefoldKnowledgeError L ϑ k R γ) := by
  have h := Choreo.rbrKnowledgeSoundnessUsing_comap
    (s := basefoldTable β (ϑ := ϑ) (k := k) R γ)
    (fun out : OutputStatement L κ (ϑ * (k + 1)) s => (out.target, multiplierSeq B out))
    (basefoldTable_rbrKnowledgeSoundness 𝔽q β' hrate β hbasis γ)
  have hrel : (fun p : (OutputStatement L κ (ϑ * (k + 1)) s × (historySlot L 0).bundle.Data) ×
        Input L 1 (ϑ * (k + 1)) =>
      (((p.1.1.target, multiplierSeq B p.1.1), p.1.2), p.2)) ⁻¹'
        knowledgeRelTable 𝔽q β' hrate β =
      fribiniusMidKnowledgeRel 𝔽q β' hrate B β := by
    apply Set.ext
    rintro ⟨⟨out, w⟩, t⟩
    simp only [Set.mem_preimage, knowledgeRelTable, fribiniusMidKnowledgeRel, Set.mem_ofPred_eq,
      and_comm]
  rw [hrel] at h
  exact h

/-- **End-to-end round-by-round knowledge soundness of native unrolled FRI-Binius** ([DP24],
Construction 5.1): composing `PrefixHead` and `BinaryBasefold.basefoldTable` gives round-by-round
knowledge soundness from `fribiniusKnowledgeRel` to `Set.univ.unitRelation` with error
`fribiniusKnowledgeError κ L ϑ k R γ`. -/
theorem fribinius_rbrKnowledgeSoundness (B : ComputableBasis K L κ) (β : ℕ → L) {s : ℕ}
    (hbasis : ∀ j : Fin d, β j = β' j) (γ : ℕ) :
    (oracleVerifier (fribiniusScript B β (ϑ := ϑ) (k := k) (s := s) R γ))
      |>.rbrKnowledgeSoundness
        (fribiniusKnowledgeRel 𝔽q β' hrate B β) Set.univ.unitRelation
        (fribiniusKnowledgeError κ L ϑ k R γ) := by
  rw [fribiniusScript_eq_bind, Choreo.rbrKnowledgeSoundness_iff_uniformDraw, uniformDraw_append]
  have hhead : (oracleVerifier (fribiniusHeadScript B (m := ϑ * (k + 1)) (s := s)))
      |>.rbrKnowledgeSoundnessUsing ⟨uniformDraw (headProtocolSpec κ L)⟩
        (fribiniusKnowledgeRel 𝔽q β' hrate B β)
        (fribiniusMidKnowledgeRel 𝔽q β' hrate B β)
        (headError κ L) := by
    have hdraw : (⟨uniformDraw (headProtocolSpec κ L)⟩ :
        QueryImpl (challengeSpec oracleRoles (headProtocolSpec κ L)) ProbComp) =
        challengeQueryImpl oracleRoles (headProtocolSpec κ L) := by
      ext c
      rcases c with ⟨node, hnode⟩
      rcases node with ⟨⟩ | ⟨cols, node⟩
      · exact nomatch hnode
      · rcases node with ⟨⟩ | ⟨_, impossible⟩
        · rfl
        · exact impossible.elim
    rw [hdraw]
    exact fribiniusHead_rbrKnowledgeSoundness 𝔽q β' hrate B β hbasis
  exact rbrKnowledgeSoundnessUsing_bind
    (fribiniusHeadScript B (m := ϑ * (k + 1)) (s := s))
    (fribiniusTailScript B β (ϑ := ϑ) (k := k) (s := s) R γ)
    hhead
    (fribiniusTail_rbrKnowledgeSoundness 𝔽q β' hrate B β hbasis γ)

end Soundness

end Binius.FRIBinius.Protocol
