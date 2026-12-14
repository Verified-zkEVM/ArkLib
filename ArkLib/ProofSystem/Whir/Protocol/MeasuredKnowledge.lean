/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import ArkLib.Interactive.Choreo.Extraction
public import ArkLib.Interactive.Choreo.FiatShamir
public import ArkLib.Interactive.Choreo.MeasuredKnowledge
public import ArkLib.ProofSystem.Whir.Protocol.Security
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
and the stages of the telescope and of the protocol compose them with `bindMeasuredStages` at the
free seam.

The error is the largest sum of the errors `whirRbrError` along a path of `whirSpec`, and the
corollary `whir_classicalKnowledgeSoundnessWithResources_le` bounds it by `whirErrorSum`. The
corollaries `whir_srKnowledgeSoundness` and `whir_fiatShamir_knowledgeSoundness` apply the
state-restoration and Fiat–Shamir transfers of `ArkLib.Interactive.Choreo.FiatShamir` to
`whir_rbrKnowledgeSoundness`.

## Main definitions

* `Whir.levelStepMeasuredStages`, `Whir.closeStageMeasuredStages`, `Whir.whirLevelsMeasuredStages`,
  `Whir.whirMeasuredStages`: the stage programs.
* `Whir.whirMeasuredKnowledgeStateFunction`: the measured state function of `whir`.
* `Whir.whirStraightLineExtractor`, `Whir.whirStraightLineProgram`: the straight-line extractor
  and the program that realizes it.
* `Whir.whirExtractCostBound`: the bound on the cost of the program.

## Main statements

* `Whir.run_whirStraightLineProgram`: the program returns `whirExtract` along the transcript.
* `Whir.whir_classicalKnowledgeSoundnessWithResources`,
  `Whir.whir_classicalKnowledgeSoundnessWithResources_le`: knowledge soundness with the measured
  extractor, with the error given by the path sums and by `whirErrorSum`.
* `Whir.whir_srKnowledgeSoundness`, `Whir.whir_fiatShamir_knowledgeSoundness`: state-restoration
  and Fiat–Shamir knowledge soundness, for a uniform bound on the node errors.

## Implementation notes

* **Output witness.** The extractor reads the sent message from the transcript and ignores the
  output witness, so the state function has the output witness `Unit`. Every output witness
  decodes to `()` for free. The output relation of the verifier must imply `whirOutRel`, which in
  the deferred terminal mode asks that the folded claim holds on the sent message.
* **What the budget charges.** Every stage program is free (`BudgetedProgram.ofFun`), so the
  budget `whirExtractCostBound` is `0`. In particular the candidate search of
  `foldRoundExtract`, which goes through the messages built from a list of field elements, runs as
  uncharged code. Charging it needs a program with declared instructions for the search, and,
  since the leaves of the levels are prefixes of the composition, a seam bound in
  `bindMeasuredStages` instead of the free seam.
* **Computability.** The extractor `whirExtract` is computable. The state function carries the
  proofs of the terminal conditions, and the errors are not computable; they enter only the
  statements.

## References

* [ACFY24] Gal Arnon, Alessandro Chiesa, Giacomo Fenzi, and Eylon Yogev. *WHIR: Reed–Solomon
  Proximity Testing with Super-Fast Verification*.
* [BCFW25] Benedikt Bünz, Alessandro Chiesa, Giacomo Fenzi, and William Wang. *Linear-Time
  Accumulation Schemes*.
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

/-- **The stage programs of a level**: the bad-event stages of `levelStep L` with the free leaf
program of `levelExtract`. -/
def levelStepMeasuredStages (L : LevelSpec F k k' C₀ C') (P : LevelBounds L Ain Aout)
    (hsec : LevelSecurity L P) (elems : List F) (helems : ∀ a, a ∈ elems) :
    MeasuredStages (levelStepKnowledgeStateFunction L P hsec elems helems) ArithmeticCost :=
  badEventsMeasuredStages (levelStep L) _ _ (levelBadEvents L P) (levelExtract L P elems)
    (fun x tr w hchk hout => levelStep_knowledgeTerminal L P hsec elems helems x tr w hchk hout)
    fun _ _ => BudgetedProgram.ofFun _

/-- The stages of a level have zero budgets. -/
theorem budgetAtMost_levelStepMeasuredStages (L : LevelSpec F k k' C₀ C')
    (P : LevelBounds L Ain Aout) (hsec : LevelSecurity L P) (elems : List F)
    (helems : ∀ a, a ∈ elems) :
    (levelStepMeasuredStages L P hsec elems helems).BudgetAtMost 0 0 0 :=
  budgetAtMost_badEventsMeasuredStages (levelStep L) _ _ _ _ _ (fun _ _ => BudgetedProgram.ofFun _)
    fun _ _ => le_rfl

variable {n : ℕ} {C : EvaluableCode F n ι} {A : ℕ}

/-- **The stage programs of the closing stage**: the bad-event stages of `closeStage S` with the
free leaf program of `closeExtract`. -/
def closeStageMeasuredStages (S : CloseSpec F k C) (P : CloseBounds S A)
    (hsec : CloseSecurity S P) (elems : List F) (helems : ∀ a, a ∈ elems) :
    MeasuredStages (closeStageKnowledgeStateFunction S P hsec elems helems) ArithmeticCost :=
  badEventsMeasuredStages (closeStage S) _ _ (closeBadEvents S P) (closeExtract S P elems)
    (fun x tr w hchk hout => closeStage_knowledgeTerminal S P hsec elems helems x tr w hchk hout)
    fun _ _ => BudgetedProgram.ofFun _

/-- The stages of the closing stage have zero budgets. -/
theorem budgetAtMost_closeStageMeasuredStages (S : CloseSpec F k C) (P : CloseBounds S A)
    (hsec : CloseSecurity S P) (elems : List F) (helems : ∀ a, a ∈ elems) :
    (closeStageMeasuredStages S P hsec elems helems).BudgetAtMost 0 0 0 :=
  budgetAtMost_badEventsMeasuredStages (closeStage S) _ _ _ _ _
    (fun _ _ => BudgetedProgram.ofFun _) fun _ _ => le_rfl

end Stages

/-! ## The stage programs of the telescope and of WHIR -/

section Composed

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

/-- **The stage programs of a telescope**, with their zero budgets. With no level they are the
bad-event stages of the identity script. With a level they compose the stages of the level and of
the rest with `bindMeasuredStages` at the free seam. -/
def whirLevelsMeasuredStages (elems : List F) (helems : ∀ a, a ∈ elems) {D Df : FinDomain}
    {k kf n nf : ℕ} {C : EvaluableCode F n D.carrier} {Cf : EvaluableCode F nf Df.carrier} :
    (Ls : Levels F D k C Df kf Cf) → (Ain : ℕ) → (Ps : Ls.Bounds Ain) → (hs : Ls.Secure Ain Ps) →
      { S : MeasuredStages (whirLevelsKnowledgeStateFunction elems helems Ls Ain Ps hs)
          ArithmeticCost // S.BudgetAtMost 0 0 0 }
  | .nil C, Ain, _, _ =>
    ⟨badEventsMeasuredStages (whirLevels (.nil C)) (wordRel C k Ain) (wordRel C k Ain)
        (fun _ => .done) (fun _ _ w => w) (fun _ _ _ _ hout => Or.inl hout)
        fun _ _ => BudgetedProgram.ofFun _,
      budgetAtMost_badEventsMeasuredStages _ _ _ _ _ _ (fun _ _ => BudgetedProgram.ofFun _)
        fun _ _ => le_rfl⟩
  | .cons L rest, _, Ps, hs =>
    let S₂ := whirLevelsMeasuredStages elems helems rest Ps.1 Ps.2.2 hs.2
    ⟨bindMeasuredStages (levelStep L) (whirLevels rest)
        (levelStepMeasuredStages L Ps.2.1 hs.1 elems helems) S₂.1 0
        (appendSeamAtMost_zero _ _
          (budgetAtMost_levelStepMeasuredStages L Ps.2.1 hs.1 elems helems) S₂.2),
      budgetAtMost_bindMeasuredStages_zero _ _
        (budgetAtMost_levelStepMeasuredStages L Ps.2.1 hs.1 elems helems) S₂.2⟩

variable {D : FinDomain} {k n : ℕ} {C : EvaluableCode F n D.carrier} {A : ℕ}

/-- **The stage programs of WHIR**: the stages of the levels and of the closing stage, composed
with `bindMeasuredStages` at the free seam. -/
def whirMeasuredStages (W : WhirSpec F D k C) (P : WhirBounds W A) (hsec : WhirSecurity W P)
    (elems : List F) (helems : ∀ a, a ∈ elems) :
    MeasuredStages (whirKnowledgeStateFunction W P hsec elems helems) ArithmeticCost :=
  bindMeasuredStages (whirLevels W.levels) (closeStage W.close)
    (whirLevelsMeasuredStages elems helems W.levels A P.levels hsec.levels).1
    (closeStageMeasuredStages W.close P.close hsec.close elems helems) 0
    (appendSeamAtMost_zero _ _
      (whirLevelsMeasuredStages elems helems W.levels A P.levels hsec.levels).2
      (budgetAtMost_closeStageMeasuredStages W.close P.close hsec.close elems helems))

/-- **The bound on the cost of WHIR extraction**: every stage program is free, so the bound is
`0` for each kind of instruction. -/
def whirExtractCostBound : ArithmeticCost :=
  0

/-- The stages of WHIR have the budgets `0`, `0` and `whirExtractCostBound`. -/
theorem budgetAtMost_whirMeasuredStages (W : WhirSpec F D k C) (P : WhirBounds W A)
    (hsec : WhirSecurity W P) (elems : List F) (helems : ∀ a, a ∈ elems) :
    (whirMeasuredStages W P hsec elems helems).BudgetAtMost 0 0 whirExtractCostBound :=
  budgetAtMost_bindMeasuredStages_zero _ _
    (whirLevelsMeasuredStages elems helems W.levels A P.levels hsec.levels).2
    (budgetAtMost_closeStageMeasuredStages W.close P.close hsec.close elems helems)

/-- **The measured state function of WHIR**: `whirKnowledgeStateFunction` with the stage programs
`whirMeasuredStages`. -/
def whirMeasuredKnowledgeStateFunction (W : WhirSpec F D k C) (P : WhirBounds W A)
    (hsec : WhirSecurity W P) (elems : List F) (helems : ∀ a, a ∈ elems) :
    MeasuredKnowledgeStateFunction ArithmeticCostKind oracleRoles (whirSpec W)
      (LinearClaim F (k + n) × (wordSlot F D.carrier k).bundle.Data) (fun _ _ => Unit)
      (fun _ => Fin (2 ^ (k + n)) → F) (whirInRel C k A)
      (fun stmt tr w => (oracleVerifier (whir W)).validAcceptance stmt tr
        {out | whirOutRel W.close.terminalMode out w}) where
  toKnowledgeStateFunction := whirKnowledgeStateFunction W P hsec elems helems
  stages := whirMeasuredStages W P hsec elems helems

/-! ## The extractor and its program -/

/-- **The straight-line extractor of WHIR.** It decodes every output witness to `()` and runs the
backward extraction of `whirMeasuredKnowledgeStateFunction` along the oracle transcript. -/
def whirStraightLineExtractor (W : WhirSpec F D k C) (P : WhirBounds W A)
    (hsec : WhirSecurity W P) (elems : List F) (helems : ∀ a, a ∈ elems)
    {WitOut : OracleTranscript (whirSpec W) → Type} :
    Extractor.OracleStraightLine (whirSpec W)
      (LinearClaim F (k + n) × (wordSlot F D.carrier k).bundle.Data) (Fin (2 ^ (k + n)) → F)
      WitOut :=
  (whirMeasuredKnowledgeStateFunction W P hsec elems helems).oracleStraightLineExtractor
    fun _ tr (_ : WitOut tr) => some ()

/-- **The program of the straight-line extractor of WHIR** at an input and an oracle transcript.
It decodes the output witness to `()` without charge, then runs the stage programs
`whirMeasuredStages` along the transcript. -/
def whirStraightLineProgram (W : WhirSpec F D k C) (P : WhirBounds W A)
    (hsec : WhirSecurity W P) (elems : List F) (helems : ∀ a, a ∈ elems)
    {WitOut : OracleTranscript (whirSpec W) → Type} :
    Extractor.StraightLineProgram oracleRoles (whirSpec W)
      (LinearClaim F (k + n) × (wordSlot F D.carrier k).bundle.Data) (Fin (2 ^ (k + n)) → F)
      WitOut ArithmeticCost :=
  fun stmt tr => ((whirMeasuredKnowledgeStateFunction W P hsec elems helems).straightLineProgram
    (decode := fun _ tr (_ : WitOut tr) => some ()) (fun _ _ => BudgetedProgram.ofFun _) stmt
    tr).program

/-- **The program of the straight-line extractor returns `whirExtract`** along the transcript. -/
theorem run_whirStraightLineProgram (W : WhirSpec F D k C) (P : WhirBounds W A)
    (hsec : WhirSecurity W P) (elems : List F) (helems : ∀ a, a ∈ elems)
    {WitOut : OracleTranscript (whirSpec W) → Type}
    (stmt : LinearClaim F (k + n) × (wordSlot F D.carrier k).bundle.Data)
    (tr : OracleTranscript (whirSpec W)) (out : WitOut tr) :
    (whirStraightLineProgram W P hsec elems helems (WitOut := WitOut) stmt tr).run out =
      some (whirExtract W P elems stmt tr ()) := by
  rw [whirStraightLineProgram, MeasuredKnowledgeStateFunction.run_straightLineProgram,
    Option.bind_some]
  exact whirKnowledgeStateFunction_extractAlong W P hsec elems helems stmt tr ()

/-! ## Knowledge soundness -/

/-- **Knowledge soundness of WHIR with a measured extractor.** The verifier of `whir`, with every
challenge drawn uniformly, is classically knowledge sound from `whirInRel` to every output relation
that implies `whirOutRel`, for every output decoder `dec`, with the straight-line extractor
`whirStraightLineExtractor`. The error is the largest sum of the errors `whirRbrError` along a path
of `whirSpec`. The extractor returns the run of `whirStraightLineProgram`, and every execution path
of that program costs at most `whirExtractCostBound`. -/
theorem whir_classicalKnowledgeSoundnessWithResources (W : WhirSpec F D k C)
    [HasUniformChallenges (whirSpec W)] (P : WhirBounds W A) (hsec : WhirSecurity W P)
    {ProverOut WitOut : OracleTranscript (whirSpec W) → Type} {DecodedWit : Type}
    (outputRelation : Set (OracleVerifier.Output (LinearClaim F W.nf × (Fin (2 ^ W.nf) → F))
      (wordSlot F W.Df.carrier W.kf).bundle × DecodedWit))
    (houtRel : ∀ z ∈ outputRelation, whirOutRel W.close.terminalMode z.1 ())
    (dec : Extractor.OutputDecoder (roles := oracleRoles) (ProverOut := ProverOut)
      (WitOut := WitOut) (OracleVerifier.Output (LinearClaim F W.nf × (Fin (2 ^ W.nf) → F))
        (wordSlot F W.Df.carrier W.kf).bundle) DecodedWit) :
    (oracleVerifier (whir W)).classicalKnowledgeSoundnessWithResources
      (.ofStateless ⟨uniformDraw (whirSpec W)⟩) {z | whirInRel C k A z.1 z.2} outputRelation dec
      (whirStraightLineExtractor W P hsec Finset.univ.toList fun a => by simp)
      (⨆ path : FreeM.Path (whirSpec W),
        ∑ c ∈ challengeNodesOn oracleRoles (whirSpec W) path, whirRbrError W P c)
      (whirStraightLineProgram W P hsec Finset.univ.toList fun a => by simp)
      (fun _ _ => whirExtractCostBound) :=
  (OracleVerifier.classicalKnowledgeSoundnessWithResources_of_rbrKnowledgeSoundness
    (V := oracleVerifier (whir W)) (inputRelation := {z | whirInRel C k A z.1 z.2})
    (outputRelation := outputRelation)
    (relOut := fun _ _ t w => whirOutRel W.close.terminalMode t w)
    (whirMeasuredKnowledgeStateFunction W P hsec Finset.univ.toList fun a => by simp)
    (whirKnowledgeStateFunction_locallyBounded W P hsec _ _)
    (budgetAtMost_whirMeasuredStages W P hsec _ _) dec (fun _ tr (_ : WitOut tr) => some ())
    (fun _ _ => BudgetedProgram.ofFun _)
    fun _ _ _ _ _ _ _ hz => ⟨(), rfl, houtRel _ hz⟩).mono
    fun _ _ => le_of_eq (by simp [BudgetedProgram.ofFun, whirExtractCostBound])

/-- **Knowledge soundness of WHIR with a measured extractor, summed error.** The statement of
`whir_classicalKnowledgeSoundnessWithResources` holds with the error `whirErrorSum`, the sum of
the errors of the levels and of the closing stage (`whirRbrError_sum_le`), with the same
extractor, program and budget. -/
theorem whir_classicalKnowledgeSoundnessWithResources_le (W : WhirSpec F D k C)
    [HasUniformChallenges (whirSpec W)] (P : WhirBounds W A) (hsec : WhirSecurity W P)
    {ProverOut WitOut : OracleTranscript (whirSpec W) → Type} {DecodedWit : Type}
    (outputRelation : Set (OracleVerifier.Output (LinearClaim F W.nf × (Fin (2 ^ W.nf) → F))
      (wordSlot F W.Df.carrier W.kf).bundle × DecodedWit))
    (houtRel : ∀ z ∈ outputRelation, whirOutRel W.close.terminalMode z.1 ())
    (dec : Extractor.OutputDecoder (roles := oracleRoles) (ProverOut := ProverOut)
      (WitOut := WitOut) (OracleVerifier.Output (LinearClaim F W.nf × (Fin (2 ^ W.nf) → F))
        (wordSlot F W.Df.carrier W.kf).bundle) DecodedWit) :
    (oracleVerifier (whir W)).classicalKnowledgeSoundnessWithResources
      (.ofStateless ⟨uniformDraw (whirSpec W)⟩) {z | whirInRel C k A z.1 z.2} outputRelation dec
      (whirStraightLineExtractor W P hsec Finset.univ.toList fun a => by simp)
      (whirErrorSum W P)
      (whirStraightLineProgram W P hsec Finset.univ.toList fun a => by simp)
      (fun _ _ => whirExtractCostBound) :=
  have h := whir_classicalKnowledgeSoundnessWithResources W P hsec outputRelation houtRel dec
  ⟨AdversaryModel.knowledgeSoundnessWith_mono h.1 (iSup_le (whirRbrError_sum_le W P)), h.2⟩

/-! ## State restoration and Fiat–Shamir -/

section Corollaries

/-- **State-restoration knowledge soundness of WHIR.** If every node error `whirRbrError` is at
most `e` and every path of `whirSpec` meets at most `m` challenges, then the plain verifier of
`whir` is state-restoration knowledge sound over `world` with error `(Q + m) * e` at budget `Q`,
for every output relation that implies `whirOutRel`. This is
`Choreo.srKnowledgeSoundness_of_rbrKnowledgeSoundness` applied to
`whir_rbrKnowledgeSoundness`. -/
theorem whir_srKnowledgeSoundness (W : WhirSpec F D k C) [HasUniformChallenges (whirSpec W)]
    [∀ c, SampleableType (challengeSpec plainRoles (whirSpec W).toPlain c)]
    [DecidableEq (ChallengeNode plainRoles (whirSpec W).toPlain)]
    [DecidableEq (LinearClaim F (k + n) × (wordSlot F D.carrier k).bundle.Data)]
    (P : WhirBounds W A) (hsec : WhirSecurity W P) {DecodedWit : Type}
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
    (hε : ∀ c, whirRbrError W P c ≤ e)
    (hcount : ∀ path, (challengeNodesOn oracleRoles (whirSpec W) path).card ≤ m) :
    (oracleVerifier (whir W)).toPlain.srKnowledgeSoundness (Out := Payload) world counts
      {z | whirInRel C k A z.1 z.2} outputRelation statement witness (fun _ _ _ _ => ()) Q
      ((Q + m : ℕ) * e) :=
  srKnowledgeSoundness_of_rbrKnowledgeSoundness (W := fun _ _ => Unit)
    (relOut := fun _ _ t w => whirOutRel W.close.terminalMode t w)
    (oracleVerifier (whir W)) world Q (whir_rbrKnowledgeSoundness W P hsec)
    (fun _ _ _ => some ()) (fun _ _ t w _ hz => ⟨(), rfl, houtRel (t, w) hz⟩) hcounts hε hcount

/-- **Fiat–Shamir knowledge soundness of WHIR.** If every node error `whirRbrError` is at most `e`
and every path of `whirSpec` meets at most `m` challenges, then the Fiat–Shamir transform of the
plain verifier of `whir` has one extractor with error `(Q + m) * e` at every budget `Q`, for every
output relation that implies `whirOutRel`. This is
`Choreo.fiatShamir_knowledgeSoundness_of_rbrKnowledgeSoundness` applied to
`whir_rbrKnowledgeSoundness`. -/
theorem whir_fiatShamir_knowledgeSoundness (W : WhirSpec F D k C)
    [HasUniformChallenges (whirSpec W)]
    [∀ c, SampleableType (challengeSpec plainRoles (whirSpec W).toPlain c)]
    [DecidableEq (ChallengeNode plainRoles (whirSpec W).toPlain)]
    [DecidableEq (LinearClaim F (k + n) × (wordSlot F D.carrier k).bundle.Data)]
    (P : WhirBounds W A) (hsec : WhirSecurity W P) {DecodedWit : Type}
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
    (hε : ∀ c, whirRbrError W P c ≤ e)
    (hcount : ∀ path, (challengeNodesOn oracleRoles (whirSpec W) path).card ≤ m) :
    NARG.Verifier.knowledgeSoundness (oracleVerifier (whir W)).toPlain.fiatShamir
      (world.prod (.cached _)) counts {z | whirInRel C k A z.1 z.2} outputRelation dec
      (fun q => (q + m : ℕ) * e) :=
  fiatShamir_knowledgeSoundness_of_rbrKnowledgeSoundness (W := fun _ _ => Unit)
    (relOut := fun _ _ t w => whirOutRel W.close.terminalMode t w)
    (oracleVerifier (whir W)) world dec (whir_rbrKnowledgeSoundness W P hsec)
    (fun _ _ _ => some ()) (fun _ _ t w _ hz => ⟨(), rfl, houtRel (t, w) hz⟩) hcounts hε hcount

end Corollaries

end Composed

end Whir
