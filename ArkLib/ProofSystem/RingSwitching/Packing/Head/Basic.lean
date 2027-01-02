/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks, Quang Dao
-/
module

public import ArkLib.ProofSystem.RingSwitching.Packing.ProductSumcheck.Basic
public import ArkLib.ProofSystem.RingSwitching.Packing.Multiplier
public import ArkLib.ProofSystem.RingSwitching.Packing.ClaimLayout
public import ArkLib.ProofSystem.RingSwitching.Packing.DerivedBatching

/-!
# The ring-switching head: check, output claim and collision bounds

Let `p = ∑ᵢ βᵢ pᵢ` be the packed source, and let `x(q)` and `λᵢ(q)` describe a scalar query.
The head's prover sends component values `αᵢ`; the honest values are `partials`,
`αᵢ = pᵢ(x(q))`. The verifier checks `s = ∑ᵢ λᵢ(q) αᵢ` (`check`), samples a batching challenge
`c`, and outputs the product-sumcheck claim `nextStatement` with target
`∑ᵤ wᵤ(c) · ∑ᵢ repr_E(αᵢ)ᵤ βᵢ` and the public multiplier whose Boolean values are
`A_c(y) = ∑ᵤ wᵤ(c) · repr_E(eq(x(q), y))ᵤ`. At points of the challenge algebra the multiplier is
the multilinear extension of that table.

This file holds the mathematics of the head, without a protocol: the check, the output claim,
the input and output relations, and the probability of the bad event at the batching challenge.

## Main definitions

* `RingSwitching.Packing.Head.partials`: the honest component values.
* `RingSwitching.Packing.Head.check`: the scalar reconstruction check `s = ∑ᵢ λᵢ(q) αᵢ`.
* `RingSwitching.Packing.Head.nextStatement`: the product-sumcheck claim after the challenge.
* `RingSwitching.Packing.Head.relIn`, `RingSwitching.Packing.Head.relOut`: the scalar claim on the
  committed source, and the product-sumcheck claim on the same commitment.
* `RingSwitching.Packing.Head.beforeChallenge`, `RingSwitching.Packing.Head.afterChallenge`: the
  predicates before and after the batching challenge that the head's knowledge states use.

## Main statements

* `RingSwitching.Packing.Head.relOut_iff`: the output relation is the derived-slice sumcheck claim.
* `RingSwitching.Packing.Head.check_partials_of_mem_relIn`,
  `RingSwitching.Packing.Head.nextStatement_mem_relOut`: honest values pass the check and give a
  valid output for every challenge.
* `RingSwitching.Packing.Head.mem_relIn_of_check_of_openingClaimRel`: correct component values and
  the check read the source witness back.
* `RingSwitching.Packing.Head.pr_exists_derivedTarget_le_of_partials_eq`,
  `RingSwitching.Packing.Head.bad_event_le`,
  `RingSwitching.Packing.Head.bad_event_le_of_fixed_candidates`: the bad event at the batching
  challenge has probability at most the batching strategy's error, or `L` times it for a list of
  `L` candidates fixed before the challenge.

## Implementation notes

The protocol of the head (its message, challenge, prover, verifier and round-by-round knowledge
soundness) is in `Packing.Head`, which uses the definitions here.

## References

* [Diamond, B. E., and Posen, J., *Polylogarithmic Proofs for Multilinears over Binary
  Towers*][DP24], §3.
-/

@[expose] public section

noncomputable section

namespace RingSwitching.Packing.Head

open MvPolynomial Probability ProbabilityTheory
open scoped NNReal ENNReal

variable {B : Type} [CommRing B] (data : PackingData B) (m : ℕ)
  (layout : ClaimLayout data m)
  {C : Type} [CommRing C] [Algebra B C] [Algebra data.P C] [IsScalarTower B data.P C]

section Program
variable (rule : BatchingRule C data.ιE) (pc : PackedCommitment data.P m)

/-- The original scalar evaluation query and claimed value. -/
abbrev Input := layout.Query × data.E

/-- The original query, batching challenge and batched target at the empty prefix. -/
abbrev Output := ProductSumcheck.Statement (layout.Query × rule.Challenge) C (0 : Fin (m + 1))

/-- Component evaluations sent by the honest prover. -/
def partials (q : layout.Query) (p : layout.Source) : data.ιP → data.E :=
  fun i => aeval (layout.point q) (layout.components p i).val

/-- The message must reconstruct the claimed scalar value under the chosen layout. -/
def check (stmt : Input data m layout) (α : data.ιP → data.E) : Prop :=
  stmt.2 = ∑ i, layout.weight stmt.1 i * α i

/-- The output is computed from the public transpose, without another prover message. -/
def nextStatement (stmt : Input data m layout) (α : data.ιP → data.E)
    (c : rule.Challenge) : Output data m layout rule :=
  ⟨(stmt.1, c), Fin.elim0, data.derivedTarget α (rule.weight c)⟩

/-- The input anchors the scalar claim to this commitment's packed source. -/
def relIn : Set (((Input data m layout) × (∀ j, pc.OStmt j)) × layout.Source) :=
  { ⟨⟨⟨query, claimedValue⟩, oStmtIn⟩, witIn⟩ |
    claimedValue = layout.eval query witIn ∧
      pc.commitsTo oStmtIn (data.packedMLE (layout.components witIn)) }

open scoped Classical in
/-- The multiplier polynomial and its read-once matrix evaluator. -/
def multiplier : Sumcheck.Structured.Multiplier (layout.Query × rule.Challenge) C m where
  polynomial ctx := data.multiplier (layout.point ctx.1) (rule.weight ctx.2)
  evaluate ctx r := data.evaluateMultiplier (layout.point ctx.1) (rule.weight ctx.2) r
  evaluate_eq ctx r := data.evaluateMultiplier_eq (layout.point ctx.1) (rule.weight ctx.2) r

/-- The output is the initial sumcheck relation on the same committed polynomial. -/
abbrev relOut := ProductSumcheck.rel (multiplier data m layout rule) pc 0

omit [IsScalarTower B data.P C] in
/-- The initial residual-sum relation is the derived-slice sumcheck claim. -/
theorem relOut_iff (stmt : Output data m layout rule) (ost : ∀ j, pc.OStmt j)
    (p : data.P⦃≤ 1⦄[X Fin m]) :
    ((stmt, ost), p) ∈ relOut data m layout rule pc ↔
      (stmt.target, p) ∈ data.sumcheckClaimRel m (layout.point stmt.ctx.1)
        (rule.weight stmt.ctx.2) ∧ pc.commitsTo ost p := by
  have hempty : stmt.challenges = Fin.elim0 := by
    funext i
    exact Fin.elim0 i
  change (stmt.target = hypercubeSum m (ProductSumcheck.productPoly
      (multiplier data m layout rule stmt.ctx) p).val 0 stmt.challenges ∧
    pc.commitsTo ost p) ↔ _
  rw [hempty, hypercubeSum_zero]
  have heval (y : Fin m → Fin 2) : aeval (y : Fin m → C) p.val =
      algebraMap data.P C (p.val.eval (y : Fin m → data.P)) := by
    simpa only [MvPolynomial.aeval_def, Function.comp_def, map_natCast] using
      (MvPolynomial.eval₂_comp (algebraMap data.P C) (y : Fin m → data.P) p.val).symm
  simp only [ProductSumcheck.productPoly_eval, heval]
  rfl

/-- Honest commitments and exact scalar claims always inhabit the input relation. -/
theorem mem_relIn_commit (honest : pc.Honest) (q : layout.Query) (p : layout.Source) :
    (((q, layout.eval q p), honest.commit (data.packedMLE (layout.components p))), p) ∈
      relIn data m layout pc := ⟨rfl, honest.commitsTo_commit _⟩

/-- The honest scalar check is exactly the layout's reconstruction identity. -/
theorem check_partials_of_mem_relIn {stmt : Input data m layout} {ost : ∀ j, pc.OStmt j} {p :
    layout.Source}
    (h : ((stmt, ost), p) ∈ relIn data m layout pc) :
    check data m layout stmt (partials data m layout stmt.1 p) :=
  h.1.trans (layout.reconstruct stmt.1 p)

/-- Every batching challenge gives a valid honest output on the original commitment. -/
theorem nextStatement_mem_relOut {stmt : Input data m layout} {ost : ∀ j, pc.OStmt j} {p :
    layout.Source}
    (h : ((stmt, ost), p) ∈ relIn data m layout pc) (c : rule.Challenge) :
    ((nextStatement data m layout rule stmt (partials data m layout stmt.1 p) c, ost),
      data.packedMLE (layout.components p)) ∈ relOut data m layout rule pc := by
  rw [relOut_iff]
  refine ⟨data.sumcheckClaimRel_derivedTarget_of_openingClaimRel _ _ _ _ ?_, h.2⟩
  rw [data.unpack_packedMLE]
  exact fun _ => rfl

/--
Correct component values plus the scalar check read the source witness back deterministically.
-/
theorem mem_relIn_of_check_of_openingClaimRel (stmt : Input data m layout) (ost : ∀ j, pc.OStmt j)
    (α : data.ιP → data.E) (p : data.P⦃≤ 1⦄[X Fin m])
    (hc : check data m layout stmt α)
    (hα : ((α, layout.point stmt.1), data.unpack p) ∈ data.openingClaimRel m)
    (hcommit : pc.commitsTo ost p) :
    ((stmt, ost), layout.components.symm (data.unpack p)) ∈ relIn data m layout pc := by
  constructor
  · rw [layout.reconstruct, Equiv.apply_symm_apply]
    exact hc.trans (Finset.sum_congr rfl fun i _ => congrArg (layout.weight stmt.1 i * ·) (hα i))
  · simpa only [Equiv.apply_symm_apply, data.packedMLE_unpack] using hcommit

/-- Before the fresh challenge, the sent family must equal the committed component evaluations. -/
def beforeChallenge (stmt : Input data m layout) (ost : ∀ j, pc.OStmt j)
    (α : data.ιP → data.E) (p : data.P⦃≤ 1⦄[X Fin m]) : Prop :=
  check data m layout stmt α ∧ pc.commitsTo ost p ∧
    ((α, layout.point stmt.1), data.unpack p) ∈ data.openingClaimRel m

/-- After the challenge, retain acceptance and the derived product-sumcheck relation. -/
def afterChallenge (stmt : Input data m layout) (ost : ∀ j, pc.OStmt j)
    (α : data.ιP → data.E) (c : rule.Challenge) (p : data.P⦃≤ 1⦄[X Fin m]) : Prop :=
  check data m layout stmt α ∧
    ((nextStatement data m layout rule stmt α c, ost), p) ∈ relOut data m layout rule pc

end Program

section Security
variable (bat : BatchingStrategy C data.ιE) (pc : PackedCommitment data.P m)

/-- Equal component evaluations among compatible polynomials fix the collision family before
sampling and suffice to bound the existential collision event. -/
theorem pr_exists_derivedTarget_le_of_partials_eq
    (hinj : Function.Injective (algebraMap data.P C))
    (q : layout.Query) (ost : ∀ j, pc.OStmt j) (α : data.ιP → data.E)
    (hpartials : ∀ p p' : data.P⦃≤ 1⦄[X Fin m],
      pc.commitsTo ost p → pc.commitsTo ost p' → ∀ i,
        aeval (layout.point q) (data.unpack p i).val =
          aeval (layout.point q) (data.unpack p' i).val) :
    Pr{let c ← $ᵗ bat.Challenge}[∃ p,
      pc.commitsTo ost p ∧ ((α, layout.point q), data.unpack p) ∉ data.openingClaimRel m ∧
        (data.derivedTarget α (bat.weight c), p) ∈
          data.sumcheckClaimRel m (layout.point q) (bat.weight c)] ≤
      (bat.error : ℝ≥0∞) := by
  classical
  by_cases hex : ∃ p, pc.commitsTo ost p ∧
      ((α, layout.point q), data.unpack p) ∉ data.openingClaimRel m
  · obtain ⟨p₀, hp₀, hwrong⟩ := hex
    refine (prEvent_mono _ _ (fun c => (data.derivedTarget α (bat.weight c), p₀) ∈
      data.sumcheckClaimRel m (layout.point q) (bat.weight c)) fun c h => ?_).trans
      (data.pr_derivedTarget_of_not_openingClaimRel_le bat hinj _ _ p₀ hwrong)
    obtain ⟨p, hp, _, hsum⟩ := h
    let values : data.ιP → data.E := fun i => aeval (layout.point q) (data.unpack p i).val
    have hself : ((values, layout.point q), data.unpack p) ∈
        data.openingClaimRel m := fun _ => rfl
    have hother : ((values, layout.point q), data.unpack p₀) ∈
        data.openingClaimRel m := hpartials p p₀ hp hp₀
    have hslices : data.actualSlices (layout.point q) p = data.actualSlices (layout.point q) p₀ :=
      ((data.openingClaimRel_iff_transpose_actualSlices _ values p).mp hself).symm.trans
        ((data.openingClaimRel_iff_transpose_actualSlices _ values p₀).mp hother)
    simpa only [data.sumcheckClaimRel_iff_actualSlices, hslices] using hsum
  · rw [prEvent_eq_zero_of_forall_not _ _ fun c ⟨p, hp, hwrong, _⟩ =>
      hex ⟨p, hp, hwrong⟩]
    exact _root_.zero_le

/-- Compatible packed polynomials need only have equal component evaluations at the fixed query
for the guarded head's bad event to obey the batching bound. -/
theorem bad_event_le_of_partials_eq
    (hinj : Function.Injective (algebraMap data.P C))
    (stmt : Input data m layout) (ost : ∀ j, pc.OStmt j) (α : data.ιP → data.E)
    (hpartials : ∀ p p' : data.P⦃≤ 1⦄[X Fin m],
      pc.commitsTo ost p → pc.commitsTo ost p' → ∀ i,
        aeval (layout.point stmt.1) (data.unpack p i).val =
          aeval (layout.point stmt.1) (data.unpack p' i).val) :
    Pr{let c ← $ᵗ bat.Challenge}[∃ p,
      ¬ beforeChallenge data m layout pc stmt ost α p ∧
        afterChallenge data m layout bat.toBatchingRule pc stmt ost α c p] ≤
      (bat.error : ℝ≥0∞) := by
  refine (prEvent_mono _ _ _ fun c h => ?_).trans
    (pr_exists_derivedTarget_le_of_partials_eq data m layout bat pc hinj stmt.1 ost α hpartials)
  obtain ⟨p, hbefore, hc, hrel⟩ := h
  obtain ⟨hsum, hcommit⟩ := (relOut_iff data m layout bat.toBatchingRule pc _ _ p).mp hrel
  exact ⟨p, hcommit, fun hα => hbefore ⟨hc, hcommit, hα⟩, hsum⟩

/-- A fixed commitment fixes the candidate before the challenge; only a batching collision
survives. -/
theorem bad_event_le (hfunctional : pc.Functional)
    (hinj : Function.Injective (algebraMap data.P C))
    (stmt : Input data m layout) (ost : ∀ j, pc.OStmt j) (α : data.ιP → data.E) :
    Pr{let c ← $ᵗ bat.Challenge}[∃ p,
      ¬ beforeChallenge data m layout pc stmt ost α p ∧
        afterChallenge data m layout bat.toBatchingRule pc stmt ost α c p] ≤
      (bat.error : ℝ≥0∞) :=
  bad_event_le_of_partials_eq data m layout bat pc hinj stmt ost α
    (fun p p' hp hp' _ => by rw [hfunctional hp hp'])

/-- A finite list covering the compatible packed candidates is fixed before this challenge.
Correct candidates are excluded from the collision event; no commitment functionality is needed. -/
theorem bad_event_le_of_fixed_candidates
    (hinj : Function.Injective (algebraMap data.P C))
    (stmt : Input data m layout) (ost : ∀ j, pc.OStmt j) (α : data.ιP → data.E)
    (S : Finset data.P⦃≤ 1⦄[X Fin m])
    (hcover : ∀ p, pc.commitsTo ost p → p ∈ S) {L : ℕ} (hcard : S.card ≤ L) :
    Pr{let c ← $ᵗ bat.Challenge}[∃ p,
      ¬ beforeChallenge data m layout pc stmt ost α p ∧
        afterChallenge data m layout bat.toBatchingRule pc stmt ost α c p] ≤
      L * (bat.error : ℝ≥0∞) := by
  refine (prEvent_mono _ _ _ fun c h => ?_).trans
    (data.pr_exists_derivedTarget_not_openingClaimRel_le bat hinj
      (layout.point stmt.1) α S hcard)
  obtain ⟨p, hbefore, hc, hrel⟩ := h
  obtain ⟨hsum, hcommit⟩ := (relOut_iff data m layout bat.toBatchingRule pc _ _ p).mp hrel
  exact ⟨p, hcover p hcommit, fun hα => hbefore ⟨hc, hcommit, hα⟩, hsum⟩

end Security

end RingSwitching.Packing.Head

end
