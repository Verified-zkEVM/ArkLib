/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import ArkLib.Interactive.Security.Implications.KnowledgeSoundness
public import ArkLib.ProofSystem.Spartan.Protocol
public import ArkLib.ProofSystem.Spartan.Error

/-!
# Security of Spartan

This file proves that `Spartan.spartan` is perfectly complete and round-by-round knowledge sound
for R1CS, and that it is sound and knowledge sound with error
`(4 ℓ_m + 2 ℓ_n + 1) / |R|`. Every proof composes the
theorems of the stages with `Choreo.PerfectlyComplete.bind`, `Choreo.rbrSoundnessUsing_bind` and
`Choreo.attachWitness_bind_extractAlong`. No proof unfolds the whole script.

The input relation `Spartan.r1csRelation` holds at `((x, M), w)` when the witness `w` satisfies
the R1CS instance with public input `x` and the matrices that the tables `M` present. The proof
splits Spartan after step 1, in which the prover sends its witness as an oracle:

* Step 1 is knowledge sound with error `0` (`Choreo.attachWitness_rbrKnowledgeSoundnessUsing`). Its
  extractor reads the witness from the oracle message.
* Steps 2 to 7 have no private witness. They are round-by-round sound from `r1csLanguage` to
  acceptance (`Spartan.spartanAfterWitness_rbrSoundness`). The errors are those of the stages:
  `ℓ_m / |R|` at the zero-check challenge `τ`, `3 / |R|` at each challenge of the first Sum-check,
  `1 / |R|` at the batching challenge `ρ` and `2 / |R|` at each challenge of the second
  Sum-check. With witness `Unit`, this soundness gives knowledge soundness with the same errors
  (`StateFunction.toKnowledgeStateFunction`).

`Choreo.attachWitness_bind_extractAlong` composes the two parts into one named knowledge state
function. Its extractor is `Spartan.spartanExtract`, which reads the witness table from the first
message (`Spartan.spartan_extractAlong`).

Along every path the errors sum to `(4 ℓ_m + 2 ℓ_n + 1) / |R|`, the bound of `Spartan.totalError`
(`Spartan.error_ledger`). Soundness follows by
`Choreo.nonAdaptiveSoundness_of_rbrSoundnessUsing_le`. Knowledge soundness follows by
`OracleVerifier.nonAdaptiveKnowledgeSoundnessWithExtractor_of_rbrKnowledgeSoundnessUsing`, with the
straight-line extractor `Spartan.spartanStraightLineExtractor`, which returns
`Spartan.spartanExtract`.

## Main definitions

* `Spartan.r1csRelation`: the input relation of Spartan.
* `Spartan.spartanAfterWitnessError`, `Spartan.spartanError`: the round-by-round errors of the
  part after step 1 and of the whole protocol.
* `Spartan.spartanStraightLineExtractor`: the straight-line extractor, which draws no coins and
  returns the witness table sent in step 1.

## Main statements

* `Spartan.spartan_perfectlyComplete`: perfect completeness from `r1csRelation`.
* `Spartan.spartanAfterWitness_rbrSoundness`: round-by-round soundness of steps 2 to 7, from
  `r1csLanguage`.
* `Spartan.spartan_rbrSoundness`: round-by-round soundness of the whole protocol, from the
  claims that have a witness in `r1csRelation`.
* `Spartan.spartan_extractAlong`: a locally bounded knowledge state function from
  `r1csRelation` whose extractor is `Spartan.spartanExtract`, the witness table sent in step 1.
* `Spartan.spartan_rbrKnowledgeSoundness`: round-by-round knowledge soundness from
  `r1csRelation`, as a corollary.
* `Spartan.sum_spartanError_le`: the errors along a path sum to `(4 ℓ_m + 2 ℓ_n + 1) / |R|`.
* `Spartan.spartan_nonAdaptiveSoundness`: soundness with that error.
* `Spartan.spartan_nonAdaptiveKnowledgeSoundness`: knowledge soundness with the unit decoder
  and the same error.
* `Spartan.spartan_nonAdaptiveKnowledgeSoundnessWithExtractor`: non-adaptive knowledge soundness
  with that error and the extractor `Spartan.spartanStraightLineExtractor`.

## Implementation notes

* **Soundness over a field.** The batching bound (`Spartan.batch_rbrSoundnessUsing`) needs a field,
  so the soundness theorems assume `[Field R]` with `R` finite and challenges drawn uniformly.
* **The errors follow the composition.** `spartanAfterWitnessError` nests `combineDraw` in the
  order of the binds in `spartanAfterWitness_eq_bind`. With this nesting the composed theorem of
  `Choreo.rbrSoundnessUsing_bind` has exactly this error, and no rewriting of errors is needed.
* **Completeness with the trivial invariant.** The Sum-check stages are complete for any
  invariant of the summand. Spartan uses the invariant `⊤`, and a private monotonicity lemma
  drops the `True` conjunct between the stages.
-/

@[expose] public section

namespace Spartan

open scoped ENNReal NNReal
open CPoly Interactive Interaction OracleComp PFunctor FreeM Sumcheck
  Sumcheck.Summand

/-! ### The input relation -/

section Relation

variable (R : Type) [CommRing R] [DecidableEq R] (pp : PublicParams)

/-- **The input relation of Spartan** is the set of pairs `((x, M), w)` where `w` satisfies the
R1CS instance with public input `x` and matrices `decodeMatrices M`. -/
def r1csRelation :
    Set ((R1CS.Statement R pp.toSizeR1CS × (matrixOracle R pp pp.ℓ_m).Data) ×
      R1CS.Witness R pp.toSizeR1CS) :=
  {q | R1CS.relation R pp.toSizeR1CS q.1.1 (decodeMatrices q.1.2) q.2}

variable {R pp}

omit [DecidableEq R] in
/-- A witness belongs to the input relation exactly when it satisfies the decoded instance. -/
@[simp] theorem mem_r1csRelation_iff (x : R1CS.Statement R pp.toSizeR1CS)
    (M : (matrixOracle R pp pp.ℓ_m).Data) (w : R1CS.Witness R pp.toSizeR1CS) :
    ((x, M), w) ∈ r1csRelation R pp ↔ R1CS.relation R pp.toSizeR1CS x (decodeMatrices M) w :=
  Iff.rfl

/-- **The relation on encoded matrices.** For the tables `encodeMatrices M` of given matrices `M`,
`r1csRelation` is the R1CS relation of `M`. -/
theorem r1csRelation_encodeMatrices (x : R1CS.Statement R pp.toSizeR1CS)
    (M : ∀ i, R1CS.OracleStatement R pp.toSizeR1CS i) (w : R1CS.Witness R pp.toSizeR1CS) :
    ((x, encodeMatrices M), w) ∈ r1csRelation R pp ↔ R1CS.relation R pp.toSizeR1CS x M w := by
  rw [mem_r1csRelation_iff, decodeMatrices_encodeMatrices]

end Relation

/-! ### The errors -/

section Error

variable (R : Type) [CommRing R] [DecidableEq R] [Fintype R] (pp : PublicParams)

/-- **The round-by-round error of Spartan after step 1**: `ℓ_m / |R|` at the zero-check challenge
`τ`, the error `sumcheckRbrError` of the first Sum-check (`3 / |R|` at each challenge), nothing
for the row values, `1 / |R|` at the batching challenge `ρ`, and the error
`checkedSumcheckRbrError` of the second Sum-check (`2 / |R|` at each challenge). It is
noncomputable only because the error is a real number. -/
noncomputable def spartanAfterWitnessError :
    ChallengeNode oracleRoles (spartanAfterWitnessProtocolSpec R pp) → ℝ≥0∞ :=
  combineDraw (m := fun _ => ℝ≥0∞) oracleRoles (eqPointProtocolSpec R pp.ℓ_m)
    (fun _ => FreeM.append (sumcheckProtocolSpec R (2 + 1) pp.ℓ_m) fun _ =>
      FreeM.append (rowValuesProtocolSpec R) fun _ =>
        FreeM.append (batchProtocolSpec R) fun _ => checkedSumcheckProtocolSpec R 2 pp.ℓ_n)
    (fun _ => (((pp.ℓ_m : ℝ≥0) / Fintype.card R : ℝ≥0) : ℝ≥0∞)) fun _ =>
  combineDraw (m := fun _ => ℝ≥0∞) oracleRoles (sumcheckProtocolSpec R (2 + 1) pp.ℓ_m)
    (fun _ => FreeM.append (rowValuesProtocolSpec R) fun _ =>
      FreeM.append (batchProtocolSpec R) fun _ => checkedSumcheckProtocolSpec R 2 pp.ℓ_n)
    (sumcheckRbrError R (2 + 1) pp.ℓ_m) fun _ =>
  combineDraw (m := fun _ => ℝ≥0∞) oracleRoles (rowValuesProtocolSpec R)
    (fun _ => FreeM.append (batchProtocolSpec R) fun _ => checkedSumcheckProtocolSpec R 2 pp.ℓ_n)
    (fun _ => 0) fun _ =>
  combineDraw (m := fun _ => ℝ≥0∞) oracleRoles (batchProtocolSpec R)
    (fun _ => checkedSumcheckProtocolSpec R 2 pp.ℓ_n)
    (fun _ => (((1 : ℝ≥0) / Fintype.card R : ℝ≥0) : ℝ≥0∞))
    fun _ => checkedSumcheckRbrError R 2 pp.ℓ_n

/-- **The round-by-round error of Spartan**: nothing for step 1, which has no challenge, then the
error `spartanAfterWitnessError` of the later steps. It is noncomputable only because the error is
a real number. -/
noncomputable def spartanError : ChallengeNode oracleRoles (spartanProtocolSpec R pp) → ℝ≥0∞ :=
  combineDraw (m := fun _ => ℝ≥0∞) oracleRoles
    (OracleProtocolSpec.oracle (R1CS.Witness R pp.toSizeR1CS) (witnessInterface R pp)
      OracleProtocolSpec.done)
    (fun _ => spartanAfterWitnessProtocolSpec R pp) 0 fun _ => spartanAfterWitnessError R pp

omit [CommRing R] [DecidableEq R] [Fintype R] in
/-- A path through one challenge and no other move meets that challenge once. -/
private theorem sum_challengeNodesOn_challenge {C : Type} (e : ℝ≥0∞)
    (path : Path (OracleProtocolSpec.challenge C OracleProtocolSpec.done)) :
    ∑ _c ∈ challengeNodesOn oracleRoles (OracleProtocolSpec.challenge C OracleProtocolSpec.done)
      path,
      e = e := by
  obtain ⟨_, ⟨⟩⟩ := path
  rw [sum_challengeNodesOn_receiver (h := rfl), challengeNodesOn_pure, Finset.sum_empty, add_zero]

omit [DecidableEq R] in
/-- **The error along a path of Spartan after step 1.** Every path meets `τ`, the `ℓ_m`
challenges of the first Sum-check, `ρ` and the `ℓ_n` challenges of the second Sum-check once
each, and the errors along it sum to at most `(4 ℓ_m + 2 ℓ_n + 1) / |R|`
(`Spartan.error_ledger`). -/
theorem sum_spartanAfterWitnessError_le (path : Path (spartanAfterWitnessProtocolSpec R pp)) :
    ∑ c ∈ challengeNodesOn oracleRoles (spartanAfterWitnessProtocolSpec R pp) path,
        spartanAfterWitnessError R pp c ≤
      (((4 * pp.ℓ_m + 2 * pp.ℓ_n + 1 : ℝ≥0) / Fintype.card R : ℝ≥0) : ℝ≥0∞) := by
  simp only [spartanAfterWitnessError, sum_challengeNodesOn_combineDraw, Finset.sum_const_zero,
    zero_add]
  refine (add_le_add (sum_challengeNodesOn_challenge _ _).le
    (add_le_add (sum_challengeNodesOn_sumcheckRbrError_le R (2 + 1) pp.ℓ_m _)
      (add_le_add (sum_challengeNodesOn_challenge _ _).le
        (sum_challengeNodesOn_checkedSumcheckRbrError_le R 2 pp.ℓ_n _)))).trans_eq ?_
  rw [show (4 * pp.ℓ_m + 2 * pp.ℓ_n + 1 : ℝ≥0) / Fintype.card R =
      totalError pp.ℓ_m pp.ℓ_n (Fintype.card R) from rfl, ← error_ledger]
  push_cast
  ring

omit [DecidableEq R] in
/-- **The error along a path of Spartan.** Step 1 adds nothing, and the errors along every path
sum to at most `(4 ℓ_m + 2 ℓ_n + 1) / |R|` (`sum_spartanAfterWitnessError_le`). -/
theorem sum_spartanError_le (path : Path (spartanProtocolSpec R pp)) :
    ∑ c ∈ challengeNodesOn oracleRoles (spartanProtocolSpec R pp) path, spartanError R pp c ≤
      (((4 * pp.ℓ_m + 2 * pp.ℓ_n + 1 : ℝ≥0) / Fintype.card R : ℝ≥0) : ℝ≥0∞) := by
  simp only [spartanError, sum_challengeNodesOn_combineDraw, Pi.zero_apply,
    Finset.sum_const_zero, zero_add]
  exact sum_spartanAfterWitnessError_le R pp _

end Error

/-! ### Completeness -/

section Completeness

variable {R : Type} [CommRing R] [DecidableEq R] [Nontrivial R] {pp : PublicParams}

/-- Perfect completeness for a smaller input relation and a larger output relation. -/
private theorem perfectlyComplete_mono {In Out : OracleBundle} {StmtIn P Q StmtOut : Type}
    {p : OracleProtocolSpec} {s : StmtIn → Choreo .oracle (.base In) Out P Q StmtOut p}
    {relIn relIn' : Set ((StmtIn × In.Data) × P)} {relOut relOut' : Set ((StmtOut × Out.Data) × Q)}
    (h : Choreo.PerfectlyComplete s relIn relOut) (hIn : relIn' ⊆ relIn)
    (hOut : relOut ⊆ relOut') : Choreo.PerfectlyComplete s relIn' relOut' :=
  fun stmt w hw obs hobs =>
    let ⟨hacc, hrel⟩ := h stmt w (hIn hw) obs hobs
    ⟨hacc, hOut hrel⟩

variable (R pp)

/-- **Perfect completeness of Spartan after step 1.** From a claim `(x, (M, z))` in which the
witness table `z` satisfies R1CS for `x` and the matrices of `M`, every honest run accepts. It
composes the completeness of the zero-check round, the first Sum-check, `rowValues`, `batch` and
the checked second Sum-check, all with the invariant `⊤`. -/
theorem spartanAfterWitness_perfectlyComplete :
    Choreo.PerfectlyComplete (spartanAfterWitness R pp)
      ((residualSummand R pp).zeroCheckLanguage pp.ℓ_m).unitRelation Set.univ := by
  have h₁ := (residualSummand R pp).drawEqPoint_perfectlyComplete pp.ℓ_m
    (W := Unit) ⊤
  rw [zeroCheckRelation_top] at h₁
  have h₂ := (residualSummand R pp).eqWeighted.sumcheck_perfectlyComplete ![0, 1] pp.ℓ_m
    (fun k x o w => (⊤ : (k : ℕ) → (residualSummand R pp).Stmt k →
      ((residualSummand R pp).Oracle k).Data → Unit → Prop) k x.1 o w)
    (IsFixInvariant.eqWeighted (residualSummand R pp) (inv := ⊤) IsFixInvariant.top)
  have h₃ := perfectlyComplete_mono (rowValues_perfectlyComplete (R := R) (pp := pp))
    (relIn' := (residualSummand R pp).eqWeighted.relation ![0, 1]
      (fun k x o w => (⊤ : (k : ℕ) → (residualSummand R pp).Stmt k →
        ((residualSummand R pp).Oracle k).Data → Unit → Prop) k x.1 o w) 0)
    (fun _ hq => hq.1) le_rfl
  have h₅ := (batchedSummand R pp).checkedSumcheck_perfectlyComplete ![0, 1]
    (batchedFinalEval R pp) pp.ℓ_n (W := Unit) ⊤ IsFixInvariant.top
  rw [relation_top] at h₅
  rw [spartanAfterWitness_eq_bind]
  exact h₁.bind (h₂.bind (h₃.bind (batch_perfectlyComplete.bind h₅)))

/-- **Perfect completeness of Spartan.** From an instance `(x, M)` and a witness `w` in
`r1csRelation`, every honest run of `spartan` makes the verifier accept. Step 1 is complete from
`r1csRelation` to `r1csLanguage` (`mem_zeroCheckLanguage_residualSummand_iff`), and the later
steps by `spartanAfterWitness_perfectlyComplete`. -/
theorem spartan_perfectlyComplete :
    Choreo.PerfectlyComplete (spartan R pp) (r1csRelation R pp) Set.univ := by
  rw [spartan_eq_bind]
  exact (Choreo.attachWitness_perfectlyComplete
    (rel := fun stmt w => (stmt, w) ∈ r1csRelation R pp)
    (L := (residualSummand R pp).zeroCheckLanguage pp.ℓ_m)
    fun x d w h => (mem_zeroCheckLanguage_residualSummand_iff R pp x d w).mpr h).bind
    (spartanAfterWitness_perfectlyComplete R pp)

end Completeness

/-! ### The straight-line extractor -/

section Extractor

variable (R : Type) [CommRing R] (pp : PublicParams)

/-- **The straight-line extractor of Spartan.** On the input `(x, M)`, a full transcript `tr` and
any output witness of the prover, it draws no coins and returns `spartanExtract tr`, the witness
table that the prover sends as an oracle in step 1. It ignores the input and the output witness,
and it returns this table whenever the extraction game calls it. The game calls it only after the
verifier accepts and the output decoder returns an output witness.
`Spartan.spartan_nonAdaptiveKnowledgeSoundnessWithExtractor` bounds the probability that the game
calls the extractor and the returned table fails `r1csRelation`. -/
def spartanStraightLineExtractor {DecodedWit : Type} :
    Extractor.OracleStraightLine (spartanProtocolSpec R pp)
      (R1CS.Statement R pp.toSizeR1CS × (matrixOracle R pp pp.ℓ_m).Data)
      (R1CS.Witness R pp.toSizeR1CS) DecodedWit :=
  fun _ tr _ => OptionT.mk (pure (some (spartanExtract tr)))

end Extractor

/-! ### Soundness and knowledge soundness -/

section Soundness

variable (R : Type) [Field R] [DecidableEq R] [Fintype R] [SampleableType R] (pp : PublicParams)

/-- **Round-by-round soundness of Spartan after step 1**, with the error
`spartanAfterWitnessError`, when `R` is a finite field and the challenges are uniform. From a
claim `(x, (M, z))` in which `z` does not satisfy R1CS for `x` and `M`, the verifier accepts only
after a bad challenge. It composes the round-by-round soundness of the zero-check round, the
first Sum-check, `rowValues`, `batch` and the checked second Sum-check with
`Choreo.rbrSoundnessUsing_bind`. -/
theorem spartanAfterWitness_rbrSoundness :
    (Choreo.oracleVerifier (spartanAfterWitness R pp)).rbrSoundness (r1csLanguage R pp) Set.univ
      (spartanAfterWitnessError R pp) := by
  have h₄ := Choreo.rbrSoundnessUsing_bind (batch R pp)
    ((batchedSummand R pp).checkedSumcheck ![0, 1] (batchedFinalEval R pp) pp.ℓ_n)
    (batch_rbrSoundnessUsing R pp)
    ((Choreo.rbrSoundness_iff_uniformDraw _ _ _ _).1
      ((batchedSummand R pp).checkedSumcheck_rbrSoundness ![0, 1] (batchedFinalEval R pp) pp.ℓ_n))
  have h₃ := Choreo.rbrSoundnessUsing_bind (rowValues R pp)
    (fun c => (batch R pp c).bind
      ((batchedSummand R pp).checkedSumcheck ![0, 1] (batchedFinalEval R pp) pp.ℓ_n))
    ((Choreo.rbrSoundness_iff_uniformDraw _ _ _ _).1 rowValues_rbrSoundness) h₄
  have h₂ := Choreo.rbrSoundnessUsing_bind
    ((residualSummand R pp).eqWeighted.sumcheck ![0, 1] pp.ℓ_m)
    (fun c => (rowValues R pp c).bind fun c => (batch R pp c).bind
      ((batchedSummand R pp).checkedSumcheck ![0, 1] (batchedFinalEval R pp) pp.ℓ_n))
    ((Choreo.rbrSoundness_iff_uniformDraw _ _ _ _).1
      ((residualSummand R pp).eqWeighted.sumcheck_rbrSoundness ![0, 1] pp.ℓ_m)) h₃
  have h₁ := Choreo.rbrSoundnessUsing_bind ((residualSummand R pp).drawEqPoint pp.ℓ_m)
    (fun c => ((residualSummand R pp).eqWeighted.sumcheck ![0, 1] pp.ℓ_m Unit c).bind fun c =>
      (rowValues R pp c).bind fun c => (batch R pp c).bind
        ((batchedSummand R pp).checkedSumcheck ![0, 1] (batchedFinalEval R pp) pp.ℓ_n))
    ((residualSummand R pp).drawEqPoint_rbrSoundnessUsing pp.ℓ_m) h₂
  rw [spartanAfterWitness_eq_bind, ← zeroCheckLanguage_residualSummand]
  refine (Choreo.rbrSoundness_iff_uniformDraw _ _ _ _).2 ?_
  simp only [Choreo.uniformDraw_append, uniformDraw_eqPointProtocolSpec,
    uniformDraw_batchProtocolSpec] at h₁ ⊢
  unfold spartanAfterWitnessError
  exact h₁

omit [Fintype R] [SampleableType R] in
/-- The witness sent in step 1 satisfies R1CS for the input claim when the output claim of step 1
is in `r1csLanguage`. -/
private theorem r1csRelation_of_mem (x : R1CS.Statement R pp.toSizeR1CS)
    (d : (matrixOracle R pp pp.ℓ_m).Data) (w : R1CS.Witness R pp.toSizeR1CS)
    (h : (x, (d, w)) ∈ (residualSummand R pp).zeroCheckLanguage pp.ℓ_m) :
    ((x, d), w) ∈ r1csRelation R pp :=
  (mem_zeroCheckLanguage_residualSummand_iff R pp x d w).mp h

/-- **Round-by-round soundness of Spartan**, with the error `spartanError`, when `R` is a finite
field and the challenges are uniform. From an instance `(x, M)` for which no witness satisfies
R1CS, the verifier accepts only after a bad challenge. Step 1 is sound with error `0`
(`Choreo.attachWitness_rbrSoundnessUsing`), and the later steps by
`spartanAfterWitness_rbrSoundness`. -/
theorem spartan_rbrSoundness :
    (Choreo.oracleVerifier (spartan R pp)).rbrSoundness (r1csRelation R pp).language Set.univ
      (spartanError R pp) := by
  have h₂ := spartanAfterWitness_rbrSoundness R pp
  rw [← zeroCheckLanguage_residualSummand] at h₂
  have h := Choreo.rbrSoundnessUsing_bind (Choreo.attachWitness (witnessInterface R pp))
    (spartanAfterWitness R pp)
    (Choreo.attachWitness_rbrSoundnessUsing (rel := fun stmt w => (stmt, w) ∈ r1csRelation R pp)
      (fun x d w h => ⟨w, r1csRelation_of_mem R pp x d w h⟩)
      ⟨Choreo.uniformDraw _⟩) h₂
  rw [spartan_eq_bind, Choreo.rbrSoundness_iff_uniformDraw, Choreo.uniformDraw_append]
  simp only [← Set.mem_language_iff] at h
  exact h

/-- **Soundness of Spartan**, with error `(4 ℓ_m + 2 ℓ_n + 1) / |R|`, when `R` is a finite field
and the challenges are uniform: on an instance `(x, M)` for which no witness satisfies R1CS,
every prover makes the verifier accept with at most this probability. The errors of
`spartan_rbrSoundness` sum to this bound along every path (`sum_spartanError_le`). -/
theorem spartan_nonAdaptiveSoundness :
    (Choreo.oracleVerifier (spartan R pp)).nonAdaptiveSoundness
      (.ofStateless ⟨Choreo.uniformDraw (spartanProtocolSpec R pp)⟩)
      (r1csRelation R pp).language Set.univ
      (((4 * pp.ℓ_m + 2 * pp.ℓ_n + 1 : ℝ≥0) / Fintype.card R : ℝ≥0) : ℝ≥0∞) :=
  Choreo.nonAdaptiveSoundness_of_rbrSoundnessUsing_le (spartan_rbrSoundness R pp)
    (sum_spartanError_le R pp)

/-- **The certified extractor of Spartan.** When `R` is a finite field and the challenges are
uniform, the verifier of Spartan has a knowledge state function `F` from `r1csRelation` that is
locally bounded with the error `spartanError`, and whose extractor is `spartanExtract`: along every
full transcript `tr`, `F.extractAlong stmt tr ()` is `some (spartanExtract tr)`, the witness
table sent in step 1.

The state function is that of `Choreo.attachWitness_bind_extractAlong`: the certificate of step 1
(`Choreo.attachWitnessCert`) followed by the knowledge state function of the round-by-round
soundness of the later steps (`spartanAfterWitness_rbrSoundness`). -/
theorem spartan_extractAlong :
    ∃ F : (Choreo.oracleVerifier (spartan R pp)).KnowledgeStateFunction
        (WitOut := Unit) (r1csRelation R pp) Set.univ,
      F.LocallyBounded ⟨Choreo.uniformDraw (spartanProtocolSpec R pp)⟩ (spartanError R pp) ∧
      ∀ stmt tr, F.extractAlong stmt tr () = some (spartanExtract tr) := by
  have h₂ := spartanAfterWitness_rbrSoundness R pp
  rw [← zeroCheckLanguage_residualSummand] at h₂
  rw [spartan_eq_bind, Choreo.uniformDraw_append]
  exact Choreo.attachWitness_bind_extractAlong (spartanAfterWitness R pp)
    (rel := fun stmt w => (stmt, w) ∈ r1csRelation R pp) (r1csRelation_of_mem R pp) _ h₂

/-- **Round-by-round knowledge soundness of Spartan**, from `r1csRelation`, with the error
`spartanError`, when `R` is a finite field and the challenges are uniform. Step 1 is knowledge
sound with error `0`, with the extractor that reads the witness from the oracle message
(`Choreo.attachWitness_rbrKnowledgeSoundnessUsing`). The later steps are round-by-round sound
(`spartanAfterWitness_rbrSoundness`), which gives knowledge soundness with witness `Unit`. The
theorem forgets the extractor of `spartan_extractAlong`. -/
theorem spartan_rbrKnowledgeSoundness :
    (Choreo.oracleVerifier (spartan R pp)).rbrKnowledgeSoundness (r1csRelation R pp) Set.univ
      (WitOut := Unit) (spartanError R pp) := by
  obtain ⟨F, hF, -⟩ := spartan_extractAlong R pp
  exact (OracleVerifier.rbrKnowledgeSoundnessUsing_iff _ _ _ _ _).mpr ⟨F, hF⟩

/-- **Knowledge soundness of Spartan.** Over a finite field with fresh uniform challenges,
there is a straight-line extractor such that for every prover and every instance `(x, M)`, the
probability that the verifier accepts but the extractor fails to return a satisfying R1CS
witness is at most `(4 ℓ_m + 2 ℓ_n + 1) / |R|`. The unit decoder calls for extraction on every
accepting run, regardless of the prover's output. -/
theorem spartan_nonAdaptiveKnowledgeSoundness
    {ProverOut : OracleTranscript (spartanProtocolSpec R pp) → Type} :
    (Choreo.oracleVerifier (spartan R pp)).nonAdaptiveKnowledgeSoundness
      (.ofStateless ⟨Choreo.uniformDraw (spartanProtocolSpec R pp)⟩)
      (r1csRelation R pp) Set.univ (Extractor.OutputDecoder.unit (ProverOut := ProverOut))
      (((4 * pp.ℓ_m + 2 * pp.ℓ_n + 1 : ℝ≥0) / Fintype.card R : ℝ≥0) : ℝ≥0∞) := by
  have hF := (Choreo.rbrKnowledgeSoundness_iff_uniformDraw _ _ _ _).mp
    (spartan_rbrKnowledgeSoundness R pp)
  have h := OracleVerifier.nonAdaptiveKnowledgeSoundness_of_rbrKnowledgeSoundnessUsing hF
    (Extractor.OutputDecoder.unit (ProverOut := ProverOut))
  rw [OracleVerifier.nonAdaptiveKnowledgeSoundness_iff] at h ⊢
  exact AdversaryModel.knowledgeSoundness_mono h (iSup_le (sum_spartanError_le R pp))

/-- **Knowledge soundness of Spartan**, with the straight-line extractor
`spartanStraightLineExtractor` and error `(4 ℓ_m + 2 ℓ_n + 1) / |R|`, when `R` is a finite field
and the game draws every challenge fresh and uniformly. Fix any output decoder `D`. The output
relation is `Set.univ`. For every prover and every input `(x, M)`, consider the runs in which the
verifier accepts, `D` returns an output witness, and the witness table of the first message,
`spartanExtract tr`, fails `r1csRelation` for `(x, M)`. These runs have probability at most the
error. With a decoder that returns an output witness on every accepted run, the bound covers every
accepting run whose first-message table fails `r1csRelation`.

The proof applies
`OracleVerifier.nonAdaptiveKnowledgeSoundnessWithExtractor_of_rbrKnowledgeSoundnessUsing` to the
knowledge state function of `spartan_extractAlong` at the output witness type of `D`. The state
function ignores that witness and returns `spartanExtract tr` along every transcript.
The implication therefore gives `spartanStraightLineExtractor`. The lemma `sum_spartanError_le`
bounds the sum of `spartanError` along each path. -/
theorem spartan_nonAdaptiveKnowledgeSoundnessWithExtractor
    {ProverOut : OracleTranscript (spartanProtocolSpec R pp) → Type} {DecodedWit : Type}
    (D : Extractor.OutputDecoder (roles := oracleRoles) (ProverOut := ProverOut)
      (OracleVerifier.Output Unit OracleBundle.empty) DecodedWit) :
    (Choreo.oracleVerifier (spartan R pp)).nonAdaptiveKnowledgeSoundnessWithExtractor
      (.ofStateless ⟨Choreo.uniformDraw (spartanProtocolSpec R pp)⟩)
      (r1csRelation R pp) Set.univ D (spartanStraightLineExtractor R pp)
      (((4 * pp.ℓ_m + 2 * pp.ℓ_n + 1 : ℝ≥0) / Fintype.card R : ℝ≥0) : ℝ≥0∞) := by
  obtain ⟨F, hF, hext⟩ := spartan_extractAlong R pp
  let K : (Choreo.oracleVerifier (spartan R pp)).KnowledgeStateFunction
      (WitOut := DecodedWit) (r1csRelation R pp) Set.univ :=
    (F.comap (W' := fun _ _ => DecodedWit) (WitIn' := fun _ => R1CS.Witness R pp.toSizeR1CS)
      (validOutput' := fun stmt tr _ => (Choreo.oracleVerifier (spartan R pp)).validAcceptance
        stmt tr Set.univ) id (fun _ w => w) (fun _ _ _ => ()) (fun _ _ _ h => h)).weakenInput
      fun _ _ ⟨_, hv, rfl⟩ => hv
  have h := OracleVerifier.nonAdaptiveKnowledgeSoundnessWithExtractor_of_rbrKnowledgeSoundnessUsing
    K hF D
  have hE : K.oracleStraightLineExtractor =
      spartanStraightLineExtractor R pp (DecodedWit := DecodedWit) := by
    funext stmt tr out
    unfold K KnowledgeStateFunction.oracleStraightLineExtractor spartanStraightLineExtractor
    erw [KnowledgeStateFunction.extractAlong_weakenInput, KnowledgeStateFunction.extractAlong_comap,
      hext, Option.map_some]
  rw [hE, OracleVerifier.nonAdaptiveKnowledgeSoundnessWithExtractor_iff] at h
  rw [OracleVerifier.nonAdaptiveKnowledgeSoundnessWithExtractor_iff]
  exact AdversaryModel.knowledgeSoundnessWithExtractor_mono h (iSup_le (sum_spartanError_le R pp))

end Soundness

end Spartan
