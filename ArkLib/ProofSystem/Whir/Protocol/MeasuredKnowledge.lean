/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import ArkLib.Interactive.Choreo.Extraction
public import ArkLib.Interactive.Choreo.FiatShamir
public import ArkLib.Interactive.Choreo.MeasuredKnowledge
public import ArkLib.Interactive.FiatShamir.MeasuredKnowledgeSoundness
public import ArkLib.ProofSystem.Whir.Protocol.Security
public import ArkLib.ProofSystem.Whir.Protocol.SupportedProgram
public import ArkLib.ToCompPoly.Univariate.Primitive

/-!
# Knowledge soundness of the generic WHIR protocol with a measured extractor

This module proves that the verifier of the generic WHIR protocol `whir`
(`ArkLib.ProofSystem.Whir.Protocol.Chain`) is classically knowledge sound with a straight-line
extractor (`OracleVerifier.classicalKnowledgeSoundnessWithResources`), with every challenge drawn
uniformly. It follows the pattern of FRI ([BCFW25]): the extractor is the straight-line extractor
of a measured knowledge state function, and its program runs the stage programs of the state
function along the transcript.

The measured state function `whirMeasuredKnowledgeStateFunction` is `whirKnowledgeStateFunction`
(`ArkLib.ProofSystem.Whir.Protocol.Security`) with stage programs over the arithmetic instruction
set. The stages of each level and of the closing stage are the bad-event stages of their scripts,
and `bindMeasuredStages` composes them. Each seam charges the preceding search and the root
program of the suffix.

The error is the largest sum of the errors `whirRbrError` along a path of `whirSpec`, and the
corollary `whir_classicalKnowledgeSoundnessWithResources_le` bounds it by `whirErrorSum`. The
state-restoration extractor uses the completed view. The Fiat–Shamir extractor obtains that
view from the verifier log and fails when a required entry is missing. The resource bounds
use a uniform limit on transcript moves. Fiat–Shamir also charges one log read per challenge
on the selected path. The declared read price covers one lookup, independent of the log size.

## Main definitions

* `Whir.foldLoopExtractProgram` and `Whir.supportedLoopExtractProgram` measure the searches.
* `Whir.levelStepMeasuredStages`, `Whir.overflowStepMeasuredStages`,
  `Whir.closeStageMeasuredStages`, `Whir.whirLevelsMeasuredStages`, `Whir.whirMeasuredStages`:
  the stage programs.
* `Whir.whirMeasuredKnowledgeStateFunction`: the measured state function of `whir`.
* `Whir.whirStraightLineExtractor`, `Whir.whirStraightLineProgram`: the straight-line extractor
  and the program that realizes it.
* `Whir.whirExtractCostBound` bounds the cost on a transcript.
* `Whir.whirSRProgram` runs the straight-line program on the completed plain view.
* `Whir.whirMoveBudget` gives the corresponding bound for a fixed number of moves.
* `Whir.whirSRExtractor` and `Whir.whirFiatShamirExtractor`: extractors for the plain verifier
  and its Fiat–Shamir transform.

## Main statements

* `Whir.run_whirStraightLineProgram`: the program returns `whirExtract` along the transcript.
* `Whir.whir_classicalKnowledgeSoundnessWithResources`,
  `Whir.whir_classicalKnowledgeSoundnessWithResources_le`: knowledge soundness with the measured
  extractor, with the error given by the path sums and by `whirErrorSum`.
* `Whir.whir_srKnowledgeSoundnessWith`, `Whir.whir_fiatShamir_knowledgeSoundnessWith`:
  state-restoration and Fiat–Shamir knowledge soundness for the named extractors.
* `Whir.whir_srKnowledgeSoundnessWithResources` and
  `Whir.whir_fiatShamir_knowledgeSoundnessWithResources` also bound the costs of their programs.

## Implementation notes

* **Output witness.** The extractor reads the sent message from the transcript and ignores the
  output witness, so the state function has the output witness `Unit`. Every output witness
  decodes to `()` for free. The output relation of the verifier must imply `whirOutRel`, which in
  the deferred terminal mode asks that the final claim holds on the low coefficients.
* **What the budget charges.** Each candidate costs one multiply-add per coefficient, row and
  position, reads of the virtual word and equality tests for agreement and for the folded output.
  The model treats the supplied folding rule as a table with one lookup per output symbol.
  It excludes the cost of implementing that rule and the virtual word, and the cost of list
  construction and control flow. The worst case visits every candidate at each round.
* **Computability.** The extractor `whirExtract` is computable. The state function carries the
  proof `WhirTerminal` and the predicate `Marks`. Lean erases both during compilation. The
  resource theorems use `WhirErrors` for the probability bounds.

## References

* [Arnon, G., Chiesa, A., Fenzi, G., and Yogev, E., *WHIR: Reed–Solomon Proximity Testing
    with Super-Fast Verification*][ACFY24]
* [Bünz, B., Chiesa, A., Fenzi, G., Wang, W., *Linear-Time Accumulation Schemes*, ePrint
  2025/753][BCFW25]
-/

@[expose] public section

namespace Whir

open Interactive Interactive.Choreo Interaction OracleComp PFunctor FreeM CompPoly
open KnowledgeStateFunction (MeasuredStages)
open scoped ENNReal

/-! ## The stage programs of a level and of the closing stage -/

section Stages

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {ι ι' : Type} [Fintype ι]
  [DecidableEq ι] [Fintype ι'] {k k' c' : ℕ}
  {C₀ : EvaluableCode F (k' + c') ι} {C' : EvaluableCode F c' ι'} {Ain Aout : ℕ}

/-- A level recovers its input by searching for preimages of its folded output. -/
def levelExtractProgram (L : LevelSpec F k k' C₀ C') (P : LevelBounds L Ain Aout)
    (elems : List F) (x : LinearClaim F (k + (k' + c')) × (wordSlot F ι k).bundle.Data)
    (tr : OracleTranscript (levelSpec L)) :
    BudgetedProgram (levelExtract L P elems x tr) ArithmeticCost :=
  foldLoopExtractProgram L.R P.E P.thr L.dom elems k (⟨x.1, []⟩, x.2)
    (Generic.Transcript.split (foldLoopSpec L.R k) _ tr).1

/-- The stage programs of a level run the search at the leaf. -/
def levelStepMeasuredStages (L : LevelSpec F k k' C₀ C') (P : LevelBounds L Ain Aout)
    (mark : ℕ → ℝ≥0∞ → Prop) (hsec : ∃ e, LevelSecurity L P e)
    (elems : List F) (helems : ∀ a, a ∈ elems) :
    MeasuredStages (levelStepKnowledgeStateFunction L P mark hsec elems helems) ArithmeticCost :=
  badEventsMeasuredStages (levelStep L) _ _ (levelBadEvents L P mark) (levelExtract L P elems)
    (levelStep_knowledgeTerminal L P mark hsec elems helems)
    (levelExtractProgram L P elems)

/-- Only the leaf of a level charges for the folding loop. -/
theorem budgetAtMost_levelStepMeasuredStages (L : LevelSpec F k k' C₀ C')
    (P : LevelBounds L Ain Aout)
    (mark : ℕ → ℝ≥0∞ → Prop) (hsec : ∃ e, LevelSecurity L P e)
    (elems : List F)
    (helems : ∀ a, a ∈ elems) :
    (levelStepMeasuredStages L P mark hsec elems helems).BudgetAtMost 0 0
      (foldExtractCost elems.length (Fintype.card ι) (k' + c') k) :=
  budgetAtMost_badEventsMeasuredStages (levelStep L) _ _ _ _ _ (levelExtractProgram L P elems)
    fun _ _ => (foldLoopExtractProgram_budget _ _ _ _ _ _ _ _).le

variable {n : ℕ} {C : EvaluableCode F n ι} {A : ℕ}

variable {ℓ : ℕ}

/-- An overflow level rejoins the excess symbols from the transcript before searching. -/
def overflowExtractProgram (L : OverflowSpec F k k' ℓ C C') (P : OverflowBounds L Ain Aout)
    (elems : List F) (x : LinearClaim F (k + n) × (wordSlot F ι k).bundle.Data)
    (tr : OracleTranscript (overflowSpec L)) :
    BudgetedProgram (overflowExtract L P elems x tr) ArithmeticCost :=
  let t := Generic.Transcript.split (paddingSpec F L.padding) _ tr
  let sp := Generic.Transcript.split (foldLoopSpec L.R k) _ t.2
  (BudgetedProgram.ofFun L.trim).comp
    ((supportedLoopExtractProgram L.R L.E P.thr L.E.dom elems (L.support L.padding) k
      (⟨L.initial x.1 L.padding t.1, []⟩, x.2) sp.1).contramap fun w => L.rejoin w sp.2.2.1)

/-- The stage programs of an overflow level run the search at the leaf. -/
def overflowStepMeasuredStages (L : OverflowSpec F k k' ℓ C C') (P : OverflowBounds L Ain Aout)
    (mark : ℕ → ℝ≥0∞ → Prop) (hsec : ∃ e, OverflowSecurity L P e)
    (elems : List F) (helems : ∀ a, a ∈ elems) :
    MeasuredStages (overflowStepKnowledgeStateFunction L P mark hsec elems helems) ArithmeticCost :=
  badEventsMeasuredStages (overflowStep L) _ _ (overflowBadEvents L P mark)
    (overflowExtract L P elems) (overflowStep_knowledgeTerminal L P mark hsec elems helems)
    (overflowExtractProgram L P elems)

/-- Only the leaf of an overflow level charges for the folding loop. -/
theorem budgetAtMost_overflowStepMeasuredStages (L : OverflowSpec F k k' ℓ C C')
    (P : OverflowBounds L Ain Aout)
    (mark : ℕ → ℝ≥0∞ → Prop) (hsec : ∃ e, OverflowSecurity L P e)
    (elems : List F)
    (helems : ∀ a, a ∈ elems) :
    (overflowStepMeasuredStages L P mark hsec elems helems).BudgetAtMost 0 0
      (foldExtractCost elems.length (Fintype.card ι) L.p k) :=
  budgetAtMost_badEventsMeasuredStages (overflowStep L) _ _ _ _ _ (overflowExtractProgram L P elems)
    fun _ _ => by
      simp only [overflowExtractProgram, BudgetedProgram.comp, BudgetedProgram.ofFun,
        BudgetedProgram.contramap, supportedLoopExtractProgram_budget, add_zero, le_refl]

/-- The closing search starts from the message sent after the last folding loop. -/
def closeExtractProgram (S : CloseSpec F k C) (P : CloseBounds S A) (elems : List F)
    (x : LinearClaim F (k + n) × (wordSlot F ι k).bundle.Data)
    (tr : OracleTranscript (closeSpec S)) :
    BudgetedProgram (closeExtract S P elems x tr) ArithmeticCost :=
  let rest := (Generic.Transcript.split OracleProtocolSpec.done _ tr).2
  let sp := Generic.Transcript.split (foldLoopSpec S.R k) _ rest
  let msg := (Generic.Transcript.split (closeMessageSpec S) _ sp.2).1.1
  (BudgetedProgram.ofFun S.trim).comp
    ((supportedLoopExtractProgram S.R P.E P.thr S.dom elems S.support k
      (⟨S.initial x.1, []⟩, x.2) sp.1).contramap fun _ : Unit => S.rejoin msg)

/-- The stage programs of closing run the final search at the leaf. -/
def closeStageMeasuredStages (S : CloseSpec F k C) (P : CloseBounds S A)
    (mark : ℕ → ℝ≥0∞ → Prop) (hsec : ∃ e, CloseSecurity S P e)
    (elems : List F) (helems : ∀ a, a ∈ elems) :
    MeasuredStages (closeStageKnowledgeStateFunction S P mark hsec elems helems) ArithmeticCost :=
  badEventsMeasuredStages (closeStage S) _ _ (closeBadEvents S P mark) (closeExtract S P elems)
    (closeStage_knowledgeTerminal S P mark hsec elems helems)
    (closeExtractProgram S P elems)

/-- The closing leaf charges for the final folding loop. -/
theorem budgetAtMost_closeStageMeasuredStages (S : CloseSpec F k C) (P : CloseBounds S A)
    (mark : ℕ → ℝ≥0∞ → Prop) (hsec : ∃ e, CloseSecurity S P e)
    (elems : List F) (helems : ∀ a, a ∈ elems) :
    (closeStageMeasuredStages S P mark hsec elems helems).BudgetAtMost 0 0
      (foldExtractCost elems.length (Fintype.card ι) S.p k) :=
  budgetAtMost_badEventsMeasuredStages (closeStage S) _ _ _ _ _ (closeExtractProgram S P elems)
    fun _ _ => by
      simp only [closeExtractProgram, BudgetedProgram.comp, BudgetedProgram.ofFun,
        BudgetedProgram.contramap, supportedLoopExtractProgram_budget, add_zero, le_refl]

end Stages

/-! ## The stage programs of the telescope and of WHIR -/

section Composed

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

/-- The sum of all level search bounds. A seam combines the root budget of the suffix
with the leaf budget of the preceding level. -/
def whirLevelsCost (size : ℕ) {D Df : FinDomain} {k kf n nf : ℕ}
    {C : EvaluableCode F n D.carrier} {Cf : EvaluableCode F nf Df.carrier} :
    Levels F D k C Df kf Cf → ArithmeticCost
  | .nil _ => 0
  | @Levels.cons _ _ _ _ _ _ k' c' _ _ _ _ _ _ rest =>
    whirLevelsCost size rest + foldExtractCost size (Fintype.card D.carrier) (k' + c') k
  | .overflow L rest =>
    whirLevelsCost size rest + foldExtractCost size (Fintype.card D.carrier) L.p k

/-- The measured stages of a telescope. Roots and steps may run searches at the seams.
The identity script at the end has a free leaf. -/
def whirLevelsMeasuredStages (elems : List F) (helems : ∀ a, a ∈ elems) {D Df : FinDomain}
    {k kf n nf : ℕ} {C : EvaluableCode F n D.carrier} {Cf : EvaluableCode F nf Df.carrier} :
    (Ls : Levels F D k C Df kf Cf) → (Ain : ℕ) → (Ps : Ls.Bounds Ain) →
    (mark : Marks) → (hs : Ls.Terminal Ain Ps) →
      { S : MeasuredStages (whirLevelsKnowledgeStateFunction elems helems Ls Ain Ps mark hs)
          ArithmeticCost // S.BudgetAtMost (whirLevelsCost elems.length Ls)
          (whirLevelsCost elems.length Ls) 0 }
  | .nil C, Ain, _, _, _ =>
    ⟨badEventsMeasuredStages (whirLevels (.nil C)) (wordRel C k Ain) (wordRel C k Ain)
        (fun _ => .done) (fun _ _ w => w) (fun _ _ _ _ hout => Or.inl hout)
        fun _ _ => BudgetedProgram.ofFun _,
      budgetAtMost_badEventsMeasuredStages _ _ _ _ _ _ (fun _ _ => BudgetedProgram.ofFun _)
        fun _ _ => le_rfl⟩
  | .cons L rest, _, Ps, mark, hs =>
    let S₂ := whirLevelsMeasuredStages elems helems rest Ps.1 Ps.2.2 (mark ∘ Nat.succ) hs.2
    let h₁ := budgetAtMost_levelStepMeasuredStages L Ps.2.1 (mark 0) hs.1 elems helems
    let hs' := OracleVerifier.AppendSeamAtMost.of_budgetAtMost (oracleAccepts (levelStep L))
      h₁ (fun _ => S₂.2)
    ⟨bindMeasuredStages (levelStep L) (whirLevels rest)
        (levelStepMeasuredStages L Ps.2.1 (mark 0) hs.1 elems helems) S₂.1 _ hs',
      (budgetAtMost_bindMeasuredStages (levelStep L) (whirLevels rest) (hseam := hs') h₁ S₂.2
        (add_zero _).le le_self_add).mono (add_zero _).le le_rfl le_rfl⟩
  | .overflow L rest, _, Ps, mark, hs =>
    let S₂ := whirLevelsMeasuredStages elems helems rest Ps.1 Ps.2.2 (mark ∘ Nat.succ) hs.2
    let h₁ := budgetAtMost_overflowStepMeasuredStages L Ps.2.1 (mark 0) hs.1 elems helems
    let hs' := OracleVerifier.AppendSeamAtMost.of_budgetAtMost (oracleAccepts (overflowStep L))
      h₁ (fun _ => S₂.2)
    ⟨bindMeasuredStages (overflowStep L) (whirLevels rest)
        (overflowStepMeasuredStages L Ps.2.1 (mark 0) hs.1 elems helems) S₂.1 _ hs',
      (budgetAtMost_bindMeasuredStages (overflowStep L) (whirLevels rest) (hseam := hs') h₁ S₂.2
        (add_zero _).le le_self_add).mono (add_zero _).le le_rfl le_rfl⟩

variable {D : FinDomain} {k n : ℕ} {C : EvaluableCode F n D.carrier} {A : ℕ}

/-- **The stage programs of WHIR**: the stages of the levels and of the closing stage, composed
with `bindMeasuredStages` at the free seam. -/
def whirMeasuredStages (W : WhirSpec F D k C) (P : WhirBounds W A)
    (mark : Marks) (hsec : WhirTerminal W P)
    (elems : List F) (helems : ∀ a, a ∈ elems) :
    MeasuredStages (whirKnowledgeStateFunction W P mark hsec elems helems) ArithmeticCost :=
  bindMeasuredStages (whirLevels W.levels) (closeStage W.close)
    (whirLevelsMeasuredStages elems helems W.levels A P.levels (mark ∘ Nat.succ) hsec.levels).1
    (closeStageMeasuredStages W.close P.close (mark 0) hsec.close elems helems) _
    (OracleVerifier.AppendSeamAtMost.of_budgetAtMost (oracleAccepts (whirLevels W.levels))
      (whirLevelsMeasuredStages elems helems W.levels A P.levels (mark ∘ Nat.succ) hsec.levels).2
      (fun _ => budgetAtMost_closeStageMeasuredStages W.close P.close (mark 0) hsec.close
        elems helems))

/-- Each root or step charges at most the sum of all level searches. The leaf charges for
the closing search. The bound allows every search to examine its entire candidate list. -/
def whirMoveBudget (W : WhirSpec F D k C) (elems : List F) (moves : ℕ) : ArithmeticCost :=
  foldExtractCost elems.length (Fintype.card W.Df.carrier) W.close.p W.kf +
    moves • whirLevelsCost elems.length W.levels + whirLevelsCost elems.length W.levels

/-- Charge the root, each move of the transcript and the closing search. -/
def whirExtractCostBound (W : WhirSpec F D k C) (elems : List F)
    (tr : OracleTranscript (whirSpec W)) : ArithmeticCost :=
  whirMoveBudget W elems (completeSpine oracleRoles tr).length

/-- The stage bounds separate the searches of the telescope and the closing search. -/
theorem budgetAtMost_whirMeasuredStages (W : WhirSpec F D k C) (P : WhirBounds W A)
    (mark : Marks) (hsec : WhirTerminal W P) (elems : List F) (helems : ∀ a, a ∈ elems) :
    (whirMeasuredStages W P mark hsec elems helems).BudgetAtMost
      (whirLevelsCost elems.length W.levels) (whirLevelsCost elems.length W.levels)
      (foldExtractCost elems.length (Fintype.card W.Df.carrier) W.close.p W.kf) :=
  (budgetAtMost_bindMeasuredStages (whirLevels W.levels) (closeStage W.close)
    (hseam := OracleVerifier.AppendSeamAtMost.of_budgetAtMost (oracleAccepts (whirLevels W.levels))
      (whirLevelsMeasuredStages elems helems W.levels A P.levels (mark ∘ Nat.succ) hsec.levels).2
      (fun _ => budgetAtMost_closeStageMeasuredStages W.close P.close (mark 0) hsec.close
        elems helems))
    (whirLevelsMeasuredStages elems helems W.levels A P.levels (mark ∘ Nat.succ) hsec.levels).2
    (budgetAtMost_closeStageMeasuredStages W.close P.close (mark 0) hsec.close elems helems)
    (by simp) zero_le).mono (by simp) le_rfl le_rfl

/-- **The measured state function of WHIR**: `whirKnowledgeStateFunction` with the stage programs
`whirMeasuredStages`. -/
def whirMeasuredKnowledgeStateFunction (W : WhirSpec F D k C) (P : WhirBounds W A)
    (mark : Marks) (hsec : WhirTerminal W P) (elems : List F) (helems : ∀ a, a ∈ elems) :
    MeasuredKnowledgeStateFunction ArithmeticCostKind oracleRoles (whirSpec W)
      (LinearClaim F (k + n) × (wordSlot F D.carrier k).bundle.Data) (fun _ _ => Unit)
      (fun _ => Fin (2 ^ (k + n)) → F) (whirInRel C k A)
      (fun stmt tr w => (oracleVerifier (whir W)).validAcceptance stmt tr
        {out | whirOutRel W.close.terminalMode out w}) where
  toKnowledgeStateFunction := whirKnowledgeStateFunction W P mark hsec elems helems
  stages := whirMeasuredStages W P mark hsec elems helems

/-! ## The extractor and its program -/

/-- **The straight-line extractor of WHIR.** It decodes every output witness to `()` and runs the
backward extraction of `whirMeasuredKnowledgeStateFunction` along the oracle transcript. -/
def whirStraightLineExtractor (W : WhirSpec F D k C) (P : WhirBounds W A)
    (mark : Marks) (hsec : WhirTerminal W P) (elems : List F) (helems : ∀ a, a ∈ elems)
    {WitOut : OracleTranscript (whirSpec W) → Type} :
    Extractor.OracleStraightLine (whirSpec W)
      (LinearClaim F (k + n) × (wordSlot F D.carrier k).bundle.Data) (Fin (2 ^ (k + n)) → F)
      WitOut :=
  (whirMeasuredKnowledgeStateFunction W P mark hsec elems helems).oracleStraightLineExtractor
    fun _ tr (_ : WitOut tr) => some ()

/-- **The program of the straight-line extractor of WHIR** at an input and an oracle transcript.
It decodes the output witness to `()` without charge, then runs the stage programs
`whirMeasuredStages` along the transcript. -/
def whirStraightLineProgram (W : WhirSpec F D k C) (P : WhirBounds W A)
    (mark : Marks) (hsec : WhirTerminal W P) (elems : List F) (helems : ∀ a, a ∈ elems)
    {WitOut : OracleTranscript (whirSpec W) → Type} :
    Extractor.StraightLineProgram oracleRoles (whirSpec W)
      (LinearClaim F (k + n) × (wordSlot F D.carrier k).bundle.Data) (Fin (2 ^ (k + n)) → F)
      WitOut ArithmeticCost :=
  fun stmt tr =>
    ((whirMeasuredKnowledgeStateFunction W P mark hsec elems helems).straightLineProgram
    (decode := fun _ tr (_ : WitOut tr) => some ()) (fun _ _ => BudgetedProgram.ofFun _) stmt
    tr).program

/-- **The program of the straight-line extractor returns `whirExtract`** along the transcript. -/
theorem run_whirStraightLineProgram (W : WhirSpec F D k C) (P : WhirBounds W A)
    (mark : Marks) (hsec : WhirTerminal W P) (elems : List F) (helems : ∀ a, a ∈ elems)
    {WitOut : OracleTranscript (whirSpec W) → Type}
    (stmt : LinearClaim F (k + n) × (wordSlot F D.carrier k).bundle.Data)
    (tr : OracleTranscript (whirSpec W)) (out : WitOut tr) :
    (whirStraightLineProgram W P mark hsec elems helems (WitOut := WitOut) stmt tr).run out =
      some (whirExtract W P elems stmt tr ()) := by
  rw [whirStraightLineProgram, MeasuredKnowledgeStateFunction.run_straightLineProgram,
    Option.bind_some]
  exact whirKnowledgeStateFunction_extractAlong W P mark hsec elems helems stmt tr ()

/-- Every execution of the straight-line program respects the transcript's search bound. -/
theorem whirStraightLineProgram_costAtMost (W : WhirSpec F D k C) (P : WhirBounds W A)
    (mark : Marks) (hsec : WhirTerminal W P) (elems : List F) (helems : ∀ a, a ∈ elems)
    {WitOut : OracleTranscript (whirSpec W) → Type}
    (stmt : LinearClaim F (k + n) × (wordSlot F D.carrier k).bundle.Data)
    (tr : OracleTranscript (whirSpec W)) :
    (whirStraightLineProgram W P mark hsec elems helems (WitOut := WitOut) stmt tr).CostAtMost
      (whirExtractCostBound W elems tr) := by
  let M := whirMeasuredKnowledgeStateFunction W P mark hsec elems helems
  refine (M.straightLineProgram_costAtMost
    (decode := fun _ tr (_ : WitOut tr) => some ()) (fun _ _ => BudgetedProgram.ofFun _)
    (budgetAtMost_whirMeasuredStages W P mark hsec elems helems) stmt tr).mono ?_
  exact (zero_add _).le

/-! ## Knowledge soundness -/

/-- **Knowledge soundness of WHIR with a measured extractor.** The verifier of `whir`, with every
challenge drawn uniformly, is classically knowledge sound from `whirInRel` to every output relation
that implies `whirOutRel`, for every output decoder `dec`, with the straight-line extractor
`whirStraightLineExtractor`. The error is the largest sum of the errors `whirRbrError` along a path
of `whirSpec`. The extractor returns the run of `whirStraightLineProgram`, and every execution path
of that program costs at most `whirExtractCostBound`. -/
theorem whir_classicalKnowledgeSoundnessWithResources (W : WhirSpec F D k C)
    [HasUniformChallenges (whirSpec W)] (P : WhirBounds W A) (es : WhirErrors)
    (hsec : WhirSecurity W P es)
    (elems : List F) (helems : ∀ a, a ∈ elems)
    {ProverOut WitOut : OracleTranscript (whirSpec W) → Type} {DecodedWit : Type}
    (outputRelation : Set (OracleVerifier.Output (LinearClaim F W.nf × (Fin (2 ^ W.nf) → F))
      (wordSlot F W.Df.carrier W.kf).bundle × DecodedWit))
    (houtRel : ∀ z ∈ outputRelation, whirOutRel W.close.terminalMode z.1 ())
    (dec : Extractor.OutputDecoder (roles := oracleRoles) (ProverOut := ProverOut)
      (WitOut := WitOut) (OracleVerifier.Output (LinearClaim F W.nf × (Fin (2 ^ W.nf) → F))
        (wordSlot F W.Df.carrier W.kf).bundle) DecodedWit) :
    (oracleVerifier (whir W)).classicalKnowledgeSoundnessWithResources
      (.ofStateless ⟨uniformDraw (whirSpec W)⟩) {z | whirInRel C k A z.1 z.2} outputRelation dec
      (whirStraightLineExtractor W P es.mark hsec.terminal elems helems)
      (⨆ path : FreeM.Path (whirSpec W),
        ∑ c ∈ challengeNodesOn oracleRoles (whirSpec W) path, whirRbrError W P es c)
      (whirStraightLineProgram W P es.mark hsec.terminal elems helems)
      (fun _ tr => whirExtractCostBound W elems tr) :=
  (OracleVerifier.classicalKnowledgeSoundnessWithResources_of_rbrKnowledgeSoundness
    (V := oracleVerifier (whir W)) (inputRelation := {z | whirInRel C k A z.1 z.2})
    (outputRelation := outputRelation)
    (relOut := fun _ _ t w => whirOutRel W.close.terminalMode t w)
    (whirMeasuredKnowledgeStateFunction W P es.mark hsec.terminal elems helems)
    (whirKnowledgeStateFunction_locallyBounded W P es hsec _ _)
    (budgetAtMost_whirMeasuredStages W P es.mark hsec.terminal _ _) dec
    (fun _ tr (_ : WitOut tr) => some ())
    (fun _ _ => BudgetedProgram.ofFun _)
    fun _ _ _ _ _ _ _ hz => ⟨(), rfl, houtRel _ hz⟩).mono
    fun _ _ => le_of_eq (by simp [BudgetedProgram.ofFun, whirExtractCostBound, whirMoveBudget])

/-- **Knowledge soundness of WHIR with a measured extractor, summed error.** The statement of
`whir_classicalKnowledgeSoundnessWithResources` holds with the error `whirErrorSum`, the sum of
the errors of the levels and of the closing stage (`whirRbrError_sum_le`), with the same
extractor, program and budget. -/
theorem whir_classicalKnowledgeSoundnessWithResources_le (W : WhirSpec F D k C)
    [HasUniformChallenges (whirSpec W)] (P : WhirBounds W A) (es : WhirErrors)
    (hsec : WhirSecurity W P es)
    (elems : List F) (helems : ∀ a, a ∈ elems)
    {ProverOut WitOut : OracleTranscript (whirSpec W) → Type} {DecodedWit : Type}
    (outputRelation : Set (OracleVerifier.Output (LinearClaim F W.nf × (Fin (2 ^ W.nf) → F))
      (wordSlot F W.Df.carrier W.kf).bundle × DecodedWit))
    (houtRel : ∀ z ∈ outputRelation, whirOutRel W.close.terminalMode z.1 ())
    (dec : Extractor.OutputDecoder (roles := oracleRoles) (ProverOut := ProverOut)
      (WitOut := WitOut) (OracleVerifier.Output (LinearClaim F W.nf × (Fin (2 ^ W.nf) → F))
        (wordSlot F W.Df.carrier W.kf).bundle) DecodedWit) :
    (oracleVerifier (whir W)).classicalKnowledgeSoundnessWithResources
      (.ofStateless ⟨uniformDraw (whirSpec W)⟩) {z | whirInRel C k A z.1 z.2} outputRelation dec
      (whirStraightLineExtractor W P es.mark hsec.terminal elems helems)
      (whirErrorSum W P es)
      (whirStraightLineProgram W P es.mark hsec.terminal elems helems)
      (fun _ tr => whirExtractCostBound W elems tr) :=
  have h := whir_classicalKnowledgeSoundnessWithResources W P es hsec elems helems
    outputRelation houtRel dec
  ⟨AdversaryModel.knowledgeSoundnessWith_mono h.1 (iSup_le (whirRbrError_sum_le W P es)), h.2⟩

/-! ## The plain protocol -/

section Plain

open OracleSpec

variable {X : Type}

/-- For a plain transcript use the bad challenges of the corresponding oracle prefixes.
In particular, each oracle message contributes its actual value to the prefix. -/
def plainBad : {p : OracleProtocolSpec} → {I : X → Type} → {r : ∀ x, I x → Prop} →
    {v : X → OracleTranscript p → Unit → Prop} →
    KnowledgeStateFunction oracleRoles p X (fun _ _ => Unit) I r v → X →
    BadEventTree plainRoles p.toPlain
  | .pure (), _, _, _, _, _ => .done
  | .liftBind (.message _) _, _, _, _, K, x => .proverMove rfl fun a => plainBad (K.child a) x
  | .liftBind (.oracle _ _) _, _, _, _, K, x => .proverMove rfl fun a => plainBad (K.child a) x
  | .liftBind (.challenge _) _, _, _, _, K, x =>
    .challenge rfl (fun a => a ∈ K.badChallenge (.root _) ⟨⟩ x) fun a => plainBad (K.child a) x

variable {p : OracleProtocolSpec} {I : X → Type} {r : ∀ x, I x → Prop}
  {v : X → OracleTranscript p → Unit → Prop}
  (K : KnowledgeStateFunction oracleRoles p X (fun _ _ => Unit) I r v)

/-- A failed backward step of the oracle extractor also counts as a plain bad event. -/
theorem plainBad_occurs (x : X) (tr : Transcript p.toPlain)
    (h : K.BadChallengeAlong x (p.ofPlainTranscript tr) ()) : (plainBad K x).Occurs tr := by
  induction p generalizing I with
  | pure => exact False.elim h
  | liftBind a next ih =>
    cases a <;> obtain ⟨a, tr⟩ := tr <;>
      rw [OracleProtocolSpec.ofPlainTranscript, KnowledgeStateFunction.badChallengeAlong_liftBind]
        at h
    case message => exact ih _ (K.child a) tr (h.resolve_left fun h => by cases h.1)
    case oracle => exact ih _ (K.child a) tr (h.resolve_left fun h => by cases h.1)
    case challenge =>
      rcases h with ⟨_, hn, hy⟩ | h
      · exact Or.inl ⟨_, hn, hy⟩
      · exact Or.inr (ih _ (K.child a) tr h)

/-- The error of a plain bad event is bounded by the error of its oracle challenge node. -/
theorem plainBad_bounded (x : X) (draw : QueryImpl (challengeSpec oracleRoles p) ProbComp)
    (ε : ChallengeNode oracleRoles p → ℝ≥0∞) (h : K.BoundedAtOfNodes draw ε x) :
    (plainBad K x).Bounded (p.plainDrawImpl draw) (fun c => ε c.erase) := by
  induction p generalizing I with
  | pure => trivial
  | liftBind a next ih =>
    cases a
    case message =>
      exact fun a => ih _ (K.child a) (drawChild oracleRoles draw a) (errChild oracleRoles ε a)
        (h.child a)
    case oracle =>
      exact fun a => ih _ (K.child a) (drawChild oracleRoles draw a) (errChild oracleRoles ε a)
        (h.child a)
    case challenge =>
      refine ⟨?_, fun a _ =>
        ih _ (K.child a) (drawChild oracleRoles draw a) (errChild oracleRoles ε a) (h.child a)⟩
      have h₀ := h _ _ (.root _) rfl ⟨⟩
      simp only [prefixSampleAt, PrefixDraw.ofNodes] at h₀
      have hid {T : Type} (d : ProbComp T) (p : T → Prop) :
          Pr{let y ← (fun x => x) <$> d}[p y] = Pr{let y ← d}[p y] := by
        rw [prEvent_map]
      refine le_of_eq_of_le ?_ h₀
      exact (hid _ _).symm

end Plain

section Corollaries

open OracleSpec

/-- The claim and oracle input of the WHIR extractor. -/
abbrev ExtractInput (F : Type) [Field F] (D : FinDomain) (k n : ℕ) :=
  LinearClaim F (k + n) × (wordSlot F D.carrier k).bundle.Data

/-- The plain WHIR verifier has no external oracles. -/
abbrev whirAmbient := ([]ₒ : OracleSpec PEmpty.{1})

variable (W : WhirSpec F D k C) (P : WhirBounds W A)
    (mark : Marks) (hsec : WhirTerminal W P)
  (elems : List F) (helems : ∀ a, a ∈ elems) (world : StatefulOracle unifSpec whirAmbient)
  [Nonempty world.State]

/-- Plain acceptance either gives a correct WHIR preimage or encounters a bad challenge. -/
theorem whirPlain_terminal (x : ExtractInput F D k n)
    (tr : Transcript (whirSpec W).toPlain) (w : Unit)
    (h : (oracleVerifier (whir W)).toPlain.validAcceptance world.impl x tr
      {out | whirOutRel W.close.terminalMode out w}) :
    whirInRel C k A x (whirExtract W P elems x ((whirSpec W).ofPlainTranscript tr) w) ∨
      (plainBad (whirKnowledgeStateFunction W P mark hsec elems helems) x).Occurs tr := by
  apply or_iff_not_imp_left.mpr
  intro hf
  apply plainBad_occurs
  apply KnowledgeStateFunction.extraction_failure_implies_badChallengeAlong
  · exact (OracleVerifier.toPlain_validAcceptance_iff_ofPlainTranscript _ _ x tr _).mp h
  · rw [whirKnowledgeStateFunction_extractAlong]
    intro y hy
    cases hy
    exact hf

/-- The plain knowledge state function keeps the oracle extractor's leaf map. -/
def whirPlainKnowledgeStateFunction (W : WhirSpec F D k C) (P : WhirBounds W A)
    (mark : Marks) (hsec : WhirTerminal W P) (elems : List F) (helems : ∀ a, a ∈ elems)
    (world : StatefulOracle unifSpec whirAmbient) [Nonempty world.State] :
    KnowledgeStateFunction plainRoles (whirSpec W).toPlain (ExtractInput F D k n) (fun _ _ => Unit)
      (fun _ => Fin (2 ^ (k + n)) → F) (whirInRel C k A)
      (fun x tr w => (oracleVerifier (whir W)).toPlain.validAcceptance world.impl x tr
        {out | whirOutRel W.close.terminalMode out w}) :=
  KnowledgeStateFunction.ofBadEvents (whirInRel C k A) _
    (plainBad (whirKnowledgeStateFunction W P mark hsec elems helems))
    (fun x tr => whirExtract W P elems x ((whirSpec W).ofPlainTranscript tr))
    (whirPlain_terminal W P mark hsec elems helems world)

/-- The plain knowledge state function returns the WHIR extractor on the oracle transcript. -/
theorem whirPlainKnowledgeStateFunction_extractAlong (x : ExtractInput F D k n)
    (tr : Transcript (whirSpec W).toPlain) (w : Unit) :
    (whirPlainKnowledgeStateFunction W P mark hsec elems helems world).extractAlong x tr w =
      some (whirExtract W P elems x ((whirSpec W).ofPlainTranscript tr) w) := by
  let K := whirPlainKnowledgeStateFunction W P mark hsec elems helems world
  have aux (t : ProtocolSpec) (path : Cursor.Spine (whirSpec W).toPlain t)
      (hist : PartialTranscriptAt plainRoles path) (rest : Transcript t) :
      K.extractFrom x path hist rest w =
        whirExtract W P elems x ((whirSpec W).ofPlainTranscript
          (PartialTranscriptAt.completeWith plainRoles path hist rest)) w := by
    induction t with
    | pure => rfl
    | liftBind a next ih =>
      obtain ⟨y, rest⟩ := rest
      exact ih _ _ (PartialTranscriptAt.snoc plainRoles path hist y) rest
  have h := aux (whirSpec W).toPlain (.root _) ⟨⟩ tr
  rw [PartialTranscriptAt.completeWith_root] at h
  exact congrArg some h

/-- The plain knowledge state function uses the original WHIR node bounds. -/
theorem whirPlainKnowledgeStateFunction_locallyBounded [HasUniformChallenges (whirSpec W)]
    (es : WhirErrors) (hsec : WhirSecurity W P es)
    [∀ c, SampleableType (challengeSpec plainRoles (whirSpec W).toPlain c)] :
    (whirPlainKnowledgeStateFunction W P es.mark hsec.terminal
        elems helems world).LocallyBoundedOfNodes
      (challengeQueryImpl plainRoles (whirSpec W).toPlain)
      (fun c => whirRbrError W P es c.erase) := by
  have hb : (whirPlainKnowledgeStateFunction W P es.mark hsec.terminal
        elems helems world).LocallyBoundedOfNodes
      ((whirSpec W).plainDrawImpl ⟨uniformDraw (whirSpec W)⟩)
      (fun c => whirRbrError W P es c.erase) :=
    KnowledgeStateFunction.locallyBoundedOfNodes_ofBadEvents _ _ _ _
      (fun x => plainBad_bounded _ x _ _
        (whirKnowledgeStateFunction_locallyBounded W P es hsec elems helems x))
      (whirPlain_terminal W P es.mark hsec.terminal elems helems world)
  intro stmt a next path h hist
  refine le_of_eq_of_le ?_ (hb stmt a next path h hist)
  have hmap (c : ChallengeNode plainRoles (whirSpec W).toPlain) {T : Type}
      (f : challengeSpec plainRoles (whirSpec W).toPlain c → T) (event : T → Prop) :
      Pr{let x ← f <$> challengeQueryImpl plainRoles (whirSpec W).toPlain c}[event x] =
        Pr{let x ← f <$> (whirSpec W).plainDrawImpl ⟨uniformDraw (whirSpec W)⟩ c}[event x] := by
    rw [prEvent_map, prEvent_map]
    exact prEvent_challengeQueryImpl_toPlain (whirSpec W) c (fun x => event (f x))
  simp only [prefixSampleAt_ofNodes, sampleAt]
  exact hmap (spineChallenge plainRoles path h) _ _

variable {Payload : ExtractInput F D k n → FreeM.Path (whirSpec W).toPlain → Type}

/-- The state-restoration extractor runs the WHIR leaf map on the completed view. -/
def whirSRExtractor (W : WhirSpec F D k C) (P : WhirBounds W A)
    (mark : Marks) (hsec : WhirTerminal W P)
    (elems : List F) (helems : ∀ a, a ∈ elems) (world : StatefulOracle unifSpec whirAmbient)
    [Nonempty world.State]
    {Payload : ExtractInput F D k n → FreeM.Path (whirSpec W).toPlain → Type} :
    SRExtractor whirAmbient (ExtractInput F D k n) (whirSpec W).toPlain
      (Fin (2 ^ (k + n)) → F) Payload :=
  (whirPlainKnowledgeStateFunction W P mark hsec elems helems world).srExtractor
    fun _ _ _ => some ()

/-- For any logs, the state-restoration extractor returns `some` of the `whirExtract` result on
the completed view. Under acceptance, see `whirPlain_terminal`. -/
theorem run_whirSRExtractor (x : ExtractInput F D k n) (path : FreeM.Path (whirSpec W).toPlain)
    (view : TranscriptAt plainRoles (whirSpec W).toPlain path) (out : Payload x path)
    (proverLog : QueryLog (whirAmbient +
      keyedChallengeSpec (ExtractInput F D k n) (whirSpec W).toPlain))
    (verifyLog : QueryLog whirAmbient) :
    ((whirSRExtractor W P mark hsec elems helems world (Payload := Payload)).extract
      x path view out proverLog verifyLog).run =
      pure (some (whirExtract W P elems x ((whirSpec W).ofPlainTranscript view.1) ())) :=
  congrArg pure (whirPlainKnowledgeStateFunction_extractAlong W P mark hsec elems helems world x
    view.1 ())

/-- Run the WHIR program on the oracle transcript corresponding to the completed view.
The program ignores the converted output witness and both logs. -/
def whirSRProgram (W : WhirSpec F D k C) (P : WhirBounds W A)
    (mark : Marks) (hsec : WhirTerminal W P) (elems : List F) (helems : ∀ a, a ∈ elems)
    {Payload : ExtractInput F D k n → FreeM.Path (whirSpec W).toPlain → Type} :
    SRExtractor.Program whirAmbient (ExtractInput F D k n) (whirSpec W).toPlain
      (Fin (2 ^ (k + n)) → F) Payload ArithmeticCost :=
  fun x _ view =>
    (whirStraightLineProgram W P mark hsec elems helems (WitOut := fun _ => Unit)
      x ((whirSpec W).ofPlainTranscript view.1)).contramap fun _ => ()

/-- The named state-restoration extractor returns the result of the measured program. -/
theorem whirSRExtractor_realizedBy :
    (whirSRExtractor W P mark hsec elems helems world (Payload := Payload)).RealizedBy
      (whirSRProgram W P mark hsec elems helems) := by
  intro x path view out proverLog verifyLog
  rw [run_whirSRExtractor, whirSRProgram, MeasuredProgram.run_contramap,
    run_whirStraightLineProgram]

/-- A uniform move bound bounds the cost on every completed view, for any log lengths. -/
theorem whirSRProgram_costAtMost {moves : ℕ}
    (hmoves : ∀ tr : OracleTranscript (whirSpec W), (completeSpine oracleRoles tr).length ≤ moves)
    (x : ExtractInput F D k n) (path : FreeM.Path (whirSpec W).toPlain)
    (view : TranscriptAt plainRoles (whirSpec W).toPlain path) :
    (whirSRProgram W P mark hsec elems helems (Payload := Payload) x path view).CostAtMost
      (whirMoveBudget W elems moves) := by
  let tr := (whirSpec W).ofPlainTranscript view.1
  have h := whirStraightLineProgram_costAtMost W P mark hsec elems helems
    (WitOut := fun _ => Unit) x tr
  refine (h.mono ?_).contramap (fun _ => ())
  exact add_le_add (add_le_add le_rfl (nsmul_le_nsmul_left zero_le (hmoves tr))) le_rfl

variable {WitOut : Transcript (ProtocolSpec.narg (FreeM.Path (whirSpec W).toPlain)) → Type}

/-- The Fiat–Shamir extractor reconstructs the completed view from the verifier log. -/
def whirFiatShamirExtractor (W : WhirSpec F D k C) (P : WhirBounds W A)
    (mark : Marks) (hsec : WhirTerminal W P) (elems : List F) (helems : ∀ a, a ∈ elems)
    (world : StatefulOracle unifSpec whirAmbient) [Nonempty world.State]
    [DecidableEq (ExtractInput F D k n)]
    [DecidableEq (ChallengeNode plainRoles (whirSpec W).toPlain)]
    {WitOut : Transcript (ProtocolSpec.narg (FreeM.Path (whirSpec W).toPlain)) → Type} :
    Extractor.StraightLine (whirAmbient +
      keyedChallengeSpec (ExtractInput F D k n) (whirSpec W).toPlain)
      (ProtocolSpec.narg (FreeM.Path (whirSpec W).toPlain)) (ExtractInput F D k n)
      (Fin (2 ^ (k + n)) → F) WitOut :=
  (whirSRExtractor W P mark hsec elems helems world
    (Payload := fun _ path => WitOut ⟨path, ()⟩)).toNARG

/-- If the verifier log reconstructs the view, the Fiat–Shamir extractor returns `some` of the
`whirExtract` result on that view. Under acceptance, see `whirPlain_terminal`. -/
theorem run_whirFiatShamirExtractor
    [DecidableEq (ExtractInput F D k n)]
    [DecidableEq (ChallengeNode plainRoles (whirSpec W).toPlain)]
    (x : ExtractInput F D k n) (path : FreeM.Path (whirSpec W).toPlain)
    (view : TranscriptAt plainRoles (whirSpec W).toPlain path) (out : WitOut ⟨path, ()⟩)
    (proverLog verifyLog : QueryLog (whirAmbient +
      keyedChallengeSpec (ExtractInput F D k n) (whirSpec W).toPlain))
    (h : completeFromLog x path verifyLog = some view) :
    (whirFiatShamirExtractor W P mark hsec elems helems world (WitOut := WitOut)
      x ⟨path, ()⟩ out proverLog verifyLog).run =
      pure (some (whirExtract W P elems x ((whirSpec W).ofPlainTranscript view.1) ())) := by
  simp only [whirFiatShamirExtractor, SRExtractor.toNARG, h]
  exact run_whirSRExtractor W P mark hsec elems helems world
    (Payload := fun _ path => WitOut ⟨path, ()⟩) x path view out proverLog verifyLog.fst

/-- If the verifier log lacks a required entry, the Fiat–Shamir extractor fails. -/
theorem whirFiatShamirExtractor_missing
    [DecidableEq (ExtractInput F D k n)]
    [DecidableEq (ChallengeNode plainRoles (whirSpec W).toPlain)]
    (x : ExtractInput F D k n) (path : FreeM.Path (whirSpec W).toPlain)
    (out : WitOut ⟨path, ()⟩)
    (proverLog verifyLog : QueryLog (whirAmbient +
      keyedChallengeSpec (ExtractInput F D k n) (whirSpec W).toPlain))
    (h : completeFromLog x path verifyLog = none) :
    whirFiatShamirExtractor W P mark hsec elems helems world (WitOut := WitOut)
      x ⟨path, ()⟩ out proverLog verifyLog = failure := by
  simp only [whirFiatShamirExtractor, SRExtractor.toNARG, h]

end Corollaries

/-! ## State restoration and Fiat–Shamir -/

section Transfers

/-- The named state-restoration extractor has error at most `(Q + m) * e` when every node error
is at most `e` and every path meets at most `m` challenges. -/
theorem whir_srKnowledgeSoundnessWith (W : WhirSpec F D k C) [HasUniformChallenges (whirSpec W)]
    [∀ c, SampleableType (challengeSpec plainRoles (whirSpec W).toPlain c)]
    [DecidableEq (ChallengeNode plainRoles (whirSpec W).toPlain)]
    [DecidableEq (LinearClaim F (k + n) × (wordSlot F D.carrier k).bundle.Data)]
    (P : WhirBounds W A) (es : WhirErrors)
    (hsec : WhirSecurity W P es)
    (elems : List F) (helems : ∀ a, a ∈ elems) {DecodedWit : Type}
    {outputRelation : Set (OracleVerifier.Output (LinearClaim F W.nf × (Fin (2 ^ W.nf) → F))
      (wordSlot F W.Df.carrier W.kf).bundle × DecodedWit)}
    (houtRel : ∀ z ∈ outputRelation, whirOutRel W.close.terminalMode z.1 ())
    {counts : ℕ ⊕ (PEmpty.{1} ⊕ ((LinearClaim F (k + n) × (wordSlot F D.carrier k).bundle.Data) ×
      ChallengeNode plainRoles (whirSpec W).toPlain)) → Prop} [DecidablePred counts]
    {Payload : (LinearClaim F (k + n) × (wordSlot F D.carrier k).bundle.Data) →
      FreeM.Path (whirSpec W).toPlain → Type}
    {statement : SROutcome ([]ₒ : OracleSpec PEmpty.{1})
      (LinearClaim F (k + n) × (wordSlot F D.carrier k).bundle.Data) (whirSpec W).toPlain Payload
      (OracleVerifier.Output (LinearClaim F W.nf × (Fin (2 ^ W.nf) → F))
        (wordSlot F W.Df.carrier W.kf).bundle) →
      Option (OracleVerifier.Output (LinearClaim F W.nf × (Fin (2 ^ W.nf) → F))
        (wordSlot F W.Df.carrier W.kf).bundle)}
    {witness : ∀ stmt path, TranscriptAt plainRoles (whirSpec W).toPlain path →
      OracleVerifier.Output (LinearClaim F W.nf × (Fin (2 ^ W.nf) → F))
        (wordSlot F W.Df.carrier W.kf).bundle → Payload stmt path → Option DecodedWit}
    {WitOut : (LinearClaim F (k + n) × (wordSlot F D.carrier k).bundle.Data) →
      FreeM.Path (whirSpec W).toPlain → Type}
    {readWitness : ∀ stmt path, OracleVerifier.Output (LinearClaim F W.nf × (Fin (2 ^ W.nf) → F))
      (wordSlot F W.Df.carrier W.kf).bundle → DecodedWit → WitOut stmt path}
    (world : StatefulOracle unifSpec ([]ₒ : OracleSpec PEmpty.{1})) [Nonempty world.State]
    (Q : ℕ) {e : ℝ≥0∞} {m : ℕ} (hcounts : ∀ key, counts (.inr (.inr key)))
    (hε : ∀ c, whirRbrError W P es c ≤ e)
    (hcount : ∀ path, (challengeNodesOn oracleRoles (whirSpec W) path).card ≤ m) :
    (oracleVerifier (whir W)).toPlain.srKnowledgeSoundnessWith (Out := Payload) world counts
      {z | whirInRel C k A z.1 z.2} outputRelation statement witness readWitness
      (whirSRExtractor W P es.mark hsec.terminal elems helems world) Q
      ((Q + m : ℕ) * e) := by
  have hs := Verifier.srKnowledgeSoundnessWith_of_rbrKnowledgeSoundness
    (V := (oracleVerifier (whir W)).toPlain) (world := world)
    (inputRelation := {z | whirInRel C k A z.1 z.2}) (outputRelation := outputRelation)
    (relOut := fun _ _ t w => whirOutRel W.close.terminalMode t w)
    (statement := statement) (witness := witness) (readWitness := readWitness)
    (whirPlainKnowledgeStateFunction W P es.mark hsec.terminal elems helems world)
    (whirPlainKnowledgeStateFunction_locallyBounded W P elems helems world es hsec)
    (fun _ _ _ => some ()) (fun _ _ t w _ hz => ⟨(), rfl, houtRel (t, w) hz⟩) hcounts Q
  exact (oracleVerifier (whir W)).toPlain.srKnowledgeSoundnessWith_mono world counts hs le_rfl
    (srError_le_uniform (fun c => hε c.erase) fun path =>
      (OracleProtocolSpec.card_challengeNodesOn_pathOfPlain (whirSpec W) path).trans_le (hcount _))

/-- State-restoration knowledge soundness of WHIR with a uniform node bound. -/
theorem whir_srKnowledgeSoundness (W : WhirSpec F D k C) [HasUniformChallenges (whirSpec W)]
    [∀ c, SampleableType (challengeSpec plainRoles (whirSpec W).toPlain c)]
    [DecidableEq (ChallengeNode plainRoles (whirSpec W).toPlain)]
    [DecidableEq (LinearClaim F (k + n) × (wordSlot F D.carrier k).bundle.Data)]
    (P : WhirBounds W A) (es : WhirErrors)
    (hsec : WhirSecurity W P es) {DecodedWit : Type}
    {outputRelation : Set (OracleVerifier.Output (LinearClaim F W.nf × (Fin (2 ^ W.nf) → F))
      (wordSlot F W.Df.carrier W.kf).bundle × DecodedWit)}
    (houtRel : ∀ z ∈ outputRelation, whirOutRel W.close.terminalMode z.1 ())
    {counts : ℕ ⊕ (PEmpty.{1} ⊕ ((LinearClaim F (k + n) × (wordSlot F D.carrier k).bundle.Data) ×
      ChallengeNode plainRoles (whirSpec W).toPlain)) → Prop} [DecidablePred counts]
    {Payload : (LinearClaim F (k + n) × (wordSlot F D.carrier k).bundle.Data) →
      FreeM.Path (whirSpec W).toPlain → Type}
    {statement : SROutcome ([]ₒ : OracleSpec PEmpty.{1})
      (LinearClaim F (k + n) × (wordSlot F D.carrier k).bundle.Data) (whirSpec W).toPlain Payload
      (OracleVerifier.Output (LinearClaim F W.nf × (Fin (2 ^ W.nf) → F))
        (wordSlot F W.Df.carrier W.kf).bundle) →
      Option (OracleVerifier.Output (LinearClaim F W.nf × (Fin (2 ^ W.nf) → F))
        (wordSlot F W.Df.carrier W.kf).bundle)}
    {witness : ∀ stmt path, TranscriptAt plainRoles (whirSpec W).toPlain path →
      OracleVerifier.Output (LinearClaim F W.nf × (Fin (2 ^ W.nf) → F))
        (wordSlot F W.Df.carrier W.kf).bundle → Payload stmt path → Option DecodedWit}
    (world : StatefulOracle unifSpec ([]ₒ : OracleSpec PEmpty.{1})) [Nonempty world.State]
    (Q : ℕ) {e : ℝ≥0∞} {m : ℕ} (hcounts : ∀ key, counts (.inr (.inr key)))
    (hε : ∀ c, whirRbrError W P es c ≤ e)
    (hcount : ∀ path, (challengeNodesOn oracleRoles (whirSpec W) path).card ≤ m) :
    (oracleVerifier (whir W)).toPlain.srKnowledgeSoundness (Out := Payload) world counts
      {z | whirInRel C k A z.1 z.2} outputRelation statement witness (fun _ _ _ _ => ()) Q
      ((Q + m : ℕ) * e) :=
  ⟨_, whir_srKnowledgeSoundnessWith W P es hsec Finset.univ.toList (by simp) houtRel world Q
    hcounts hε hcount⟩

/-- The same Fiat–Shamir extractor works at every query budget `Q`. -/
theorem whir_fiatShamir_knowledgeSoundnessWith (W : WhirSpec F D k C)
    [HasUniformChallenges (whirSpec W)]
    [∀ c, SampleableType (challengeSpec plainRoles (whirSpec W).toPlain c)]
    [DecidableEq (ChallengeNode plainRoles (whirSpec W).toPlain)]
    [DecidableEq (LinearClaim F (k + n) × (wordSlot F D.carrier k).bundle.Data)]
    (P : WhirBounds W A) (es : WhirErrors)
    (hsec : WhirSecurity W P es)
    (elems : List F) (helems : ∀ a, a ∈ elems) {DecodedWit : Type}
    {outputRelation : Set (OracleVerifier.Output (LinearClaim F W.nf × (Fin (2 ^ W.nf) → F))
      (wordSlot F W.Df.carrier W.kf).bundle × DecodedWit)}
    (houtRel : ∀ z ∈ outputRelation, whirOutRel W.close.terminalMode z.1 ())
    {counts : ℕ ⊕ (PEmpty.{1} ⊕ ((LinearClaim F (k + n) × (wordSlot F D.carrier k).bundle.Data) ×
      ChallengeNode plainRoles (whirSpec W).toPlain)) → Prop} [DecidablePred counts]
    {ProverOut WitOut : Transcript (ProtocolSpec.narg (FreeM.Path (whirSpec W).toPlain)) → Type}
    (world : StatefulOracle unifSpec ([]ₒ : OracleSpec PEmpty.{1})) [Nonempty world.State]
    (dec : LinearClaim F (k + n) × (wordSlot F D.carrier k).bundle.Data →
      Extractor.OutputDecoder (protocol := ProtocolSpec.narg (FreeM.Path (whirSpec W).toPlain))
        (roles := plainRoles) (ProverOut := ProverOut) (WitOut := WitOut)
        (OracleVerifier.Output (LinearClaim F W.nf × (Fin (2 ^ W.nf) → F))
          (wordSlot F W.Df.carrier W.kf).bundle) DecodedWit)
    {e : ℝ≥0∞} {m : ℕ} (hcounts : ∀ key, counts (.inr (.inr key)))
    (hε : ∀ c, whirRbrError W P es c ≤ e)
    (hcount : ∀ path, (challengeNodesOn oracleRoles (whirSpec W) path).card ≤ m) :
    ∀ Q, NARG.Verifier.knowledgeSoundnessWith
      (oracleVerifier (whir W)).toPlain.fiatShamir
      (world.prod (.cached _)) counts {z | whirInRel C k A z.1 z.2} outputRelation Q dec
      (whirFiatShamirExtractor W P es.mark hsec.terminal elems helems world) ((Q + m : ℕ) * e) := by
  intro Q
  apply ((oracleVerifier (whir W)).toPlain.fiatShamir_knowledgeSoundness_iff_sr world counts Q
    {z | whirInRel C k A z.1 z.2} dec _ _).mpr
  rw [whirFiatShamirExtractor, SRExtractor.toSR_toNARG]
  exact whir_srKnowledgeSoundnessWith W P es hsec elems helems houtRel world Q hcounts hε hcount

/-- Fiat–Shamir knowledge soundness of WHIR with a uniform node bound. -/
theorem whir_fiatShamir_knowledgeSoundness (W : WhirSpec F D k C)
    [HasUniformChallenges (whirSpec W)]
    [∀ c, SampleableType (challengeSpec plainRoles (whirSpec W).toPlain c)]
    [DecidableEq (ChallengeNode plainRoles (whirSpec W).toPlain)]
    [DecidableEq (LinearClaim F (k + n) × (wordSlot F D.carrier k).bundle.Data)]
    (P : WhirBounds W A) (es : WhirErrors)
    (hsec : WhirSecurity W P es) {DecodedWit : Type}
    {outputRelation : Set (OracleVerifier.Output (LinearClaim F W.nf × (Fin (2 ^ W.nf) → F))
      (wordSlot F W.Df.carrier W.kf).bundle × DecodedWit)}
    (houtRel : ∀ z ∈ outputRelation, whirOutRel W.close.terminalMode z.1 ())
    {counts : ℕ ⊕ (PEmpty.{1} ⊕ ((LinearClaim F (k + n) × (wordSlot F D.carrier k).bundle.Data) ×
      ChallengeNode plainRoles (whirSpec W).toPlain)) → Prop} [DecidablePred counts]
    {ProverOut WitOut : Transcript (ProtocolSpec.narg (FreeM.Path (whirSpec W).toPlain)) → Type}
    (world : StatefulOracle unifSpec ([]ₒ : OracleSpec PEmpty.{1})) [Nonempty world.State]
    (dec : LinearClaim F (k + n) × (wordSlot F D.carrier k).bundle.Data →
      Extractor.OutputDecoder (protocol := ProtocolSpec.narg (FreeM.Path (whirSpec W).toPlain))
        (roles := plainRoles) (ProverOut := ProverOut) (WitOut := WitOut)
        (OracleVerifier.Output (LinearClaim F W.nf × (Fin (2 ^ W.nf) → F))
          (wordSlot F W.Df.carrier W.kf).bundle) DecodedWit)
    {e : ℝ≥0∞} {m : ℕ} (hcounts : ∀ key, counts (.inr (.inr key)))
    (hε : ∀ c, whirRbrError W P es c ≤ e)
    (hcount : ∀ path, (challengeNodesOn oracleRoles (whirSpec W) path).card ≤ m) :
    NARG.Verifier.knowledgeSoundness (oracleVerifier (whir W)).toPlain.fiatShamir
      (world.prod (.cached _)) counts {z | whirInRel C k A z.1 z.2} outputRelation dec
      (fun q => (q + m : ℕ) * e) :=
  ⟨_, whir_fiatShamir_knowledgeSoundnessWith W P es hsec Finset.univ.toList (by simp) houtRel
    world dec hcounts hε hcount⟩

/-- The terminal claim, its low coefficients and the last committed word. -/
abbrev ExtractOutput (W : WhirSpec F D k C) :=
  OracleVerifier.Output (LinearClaim F W.nf × (Fin (2 ^ W.nf) → F))
    (wordSlot F W.Df.carrier W.kf).bundle

/-- At every query budget `Q`, the named SR extractor has error at most `(Q + m) * e`.
Its measured program costs at most `whirMoveBudget W elems moves` on every completed view. -/
theorem whir_srKnowledgeSoundnessWithResources (W : WhirSpec F D k C)
    [HasUniformChallenges (whirSpec W)]
    [∀ c, SampleableType (challengeSpec plainRoles (whirSpec W).toPlain c)]
    [DecidableEq (ChallengeNode plainRoles (whirSpec W).toPlain)]
    [DecidableEq (ExtractInput F D k n)]
    (P : WhirBounds W A) (es : WhirErrors)
    (hsec : WhirSecurity W P es)
    (elems : List F) (helems : ∀ a, a ∈ elems) {DecodedWit : Type}
    {outputRelation : Set (ExtractOutput W × DecodedWit)}
    (houtRel : ∀ z ∈ outputRelation, whirOutRel W.close.terminalMode z.1 ())
    {counts : ℕ ⊕ (PEmpty.{1} ⊕ (ExtractInput F D k n ×
      ChallengeNode plainRoles (whirSpec W).toPlain)) → Prop} [DecidablePred counts]
    {Payload : ExtractInput F D k n → FreeM.Path (whirSpec W).toPlain → Type}
    {statement : SROutcome whirAmbient (ExtractInput F D k n) (whirSpec W).toPlain
      Payload (ExtractOutput W) → Option (ExtractOutput W)}
    {witness : ∀ stmt path, TranscriptAt plainRoles (whirSpec W).toPlain path →
      ExtractOutput W → Payload stmt path → Option DecodedWit}
    {WitOut : ExtractInput F D k n → FreeM.Path (whirSpec W).toPlain → Type}
    {readWitness : ∀ stmt path, ExtractOutput W → DecodedWit → WitOut stmt path}
    (world : StatefulOracle unifSpec whirAmbient) [Nonempty world.State]
    {e : ℝ≥0∞} {m : ℕ} (hcounts : ∀ key, counts (.inr (.inr key)))
    (hε : ∀ c, whirRbrError W P es c ≤ e)
    (hcount : ∀ path, (challengeNodesOn oracleRoles (whirSpec W) path).card ≤ m)
    {moves : ℕ}
    (hmoves : ∀ tr : OracleTranscript (whirSpec W), (completeSpine oracleRoles tr).length ≤ moves) :
    (oracleVerifier (whir W)).toPlain.srKnowledgeSoundnessWithResources
      (Out := Payload) world counts
      {z | whirInRel C k A z.1 z.2} outputRelation statement witness readWitness
      (whirSRExtractor W P es.mark hsec.terminal elems helems world)
      (fun Q => (Q + m : ℕ) * e)
      (whirSRProgram W P es.mark hsec.terminal elems helems)
      (fun _ _ => whirMoveBudget W elems moves) := by
  refine ⟨fun Q => whir_srKnowledgeSoundnessWith W P es hsec elems helems houtRel world Q
    hcounts hε hcount, whirSRExtractor_realizedBy W P es.mark hsec.terminal elems helems world,
    fun x path view => ?_⟩
  exact (whirSRProgram_costAtMost W P es.mark hsec.terminal elems helems (Payload := WitOut)
    hmoves x path view).costWithin _

/-- The named Fiat–Shamir extractor has the same error as the SR extractor. It charges at
most `m` verifier log reads in addition to the WHIR search budget for `moves` moves. -/
theorem whir_fiatShamir_knowledgeSoundnessWithResources (W : WhirSpec F D k C)
    [HasUniformChallenges (whirSpec W)]
    [∀ c, SampleableType (challengeSpec plainRoles (whirSpec W).toPlain c)]
    [DecidableEq (ChallengeNode plainRoles (whirSpec W).toPlain)]
    [DecidableEq (ExtractInput F D k n)]
    (P : WhirBounds W A) (es : WhirErrors)
    (hsec : WhirSecurity W P es)
    (elems : List F) (helems : ∀ a, a ∈ elems) {DecodedWit : Type}
    {outputRelation : Set (ExtractOutput W × DecodedWit)}
    (houtRel : ∀ z ∈ outputRelation, whirOutRel W.close.terminalMode z.1 ())
    {counts : ℕ ⊕ (PEmpty.{1} ⊕ (ExtractInput F D k n ×
      ChallengeNode plainRoles (whirSpec W).toPlain)) → Prop} [DecidablePred counts]
    {ProverOut WitOut : Transcript (ProtocolSpec.narg (FreeM.Path (whirSpec W).toPlain)) → Type}
    (world : StatefulOracle unifSpec whirAmbient) [Nonempty world.State]
    (dec : ExtractInput F D k n →
      Extractor.OutputDecoder (protocol := ProtocolSpec.narg (FreeM.Path (whirSpec W).toPlain))
        (roles := plainRoles) (ProverOut := ProverOut) (WitOut := WitOut)
        (ExtractOutput W) DecodedWit)
    {e : ℝ≥0∞} {m : ℕ} (hcounts : ∀ key, counts (.inr (.inr key)))
    (hε : ∀ c, whirRbrError W P es c ≤ e)
    (hcount : ∀ path, (challengeNodesOn oracleRoles (whirSpec W) path).card ≤ m)
    {moves : ℕ}
    (hmoves : ∀ tr : OracleTranscript (whirSpec W), (completeSpine oracleRoles tr).length ≤ moves)
    (readCost : ArithmeticCost) :
    NARG.Verifier.knowledgeSoundnessWithResources
      (oracleVerifier (whir W)).toPlain.fiatShamir
      (world.prod (.cached _)) counts {z | whirInRel C k A z.1 z.2} outputRelation dec
      (whirFiatShamirExtractor W P es.mark hsec.terminal elems helems world)
      (fun Q => (Q + m : ℕ) * e)
      (FiatShamir.extractorProgram readCost
        (whirSRProgram W P es.mark hsec.terminal elems helems))
      (fun _ _ => m • readCost + whirMoveBudget W elems moves) := by
  exact (oracleVerifier (whir W)).toPlain.fiatShamir_knowledgeSoundnessWithResources_of_sr
    world counts {z | whirInRel C k A z.1 z.2} dec
    (whir_srKnowledgeSoundnessWithResources W P es hsec elems helems houtRel
      (statement := FiatShamir.srClaim dec) (witness := FiatShamir.srWitness dec)
      (WitOut := fun _ path => WitOut ⟨path, ()⟩) (readWitness := FiatShamir.srReadOut dec)
      world hcounts hε hcount hmoves)
    (fun _ => monotone_const) (fun _ => zero_le) zero_le fun path =>
      (OracleProtocolSpec.card_challengeNodesOn_pathOfPlain (whirSpec W) path).trans_le (hcount _)

end Transfers

end Composed

end Whir
