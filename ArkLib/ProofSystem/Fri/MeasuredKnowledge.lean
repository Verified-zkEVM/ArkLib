/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks, Quang Dao
-/
module

public import ArkLib.Interactive.Choreo.MeasuredKnowledge
public import ArkLib.ProofSystem.Fri.ExtractionCost
public import ArkLib.ProofSystem.Fri.Knowledge

/-!
# A measured knowledge state function for FRI

This module names a knowledge state function for the verifier of `fri`, proves it locally bounded
with the uniform sampler and the errors `friRbrError`, and gives it stage programs over the
arithmetic instruction set (`KnowledgeStateFunction.MeasuredStages` with costs in
`CompPoly.ArithmeticCost`). Along every transcript, its composed extraction program costs at most
`extractCostBound n s d d`, for each kind of instruction.

The state function is the one of `fri_rbrKnowledgeSoundness`, built from named parts: the
bad-event state functions of the fold rounds, of the final fold and of the query round
(`Choreo.badEventsKnowledgeStateFunction`), composed with `Choreo.bindKnowledgeStateFunction` and
`Choreo.repeatUpKnowledgeStateFunction`. It differs in one place, the leaf of the query round.

## The guarded leaf

The leaf of `queryRound_rbrKnowledgeSoundness` runs `extractPolynomial` on every final statement
`((α, q), w)`. The cost of the extractor grows with the number of coefficients of `q`
(`ExtractionCost.lean`), and a final polynomial that fails the degree check has no bound on it.
The leaf `guardedExtract` runs `extractPolynomial` only if `q` has at most `d` coefficients, and
returns `0` otherwise. The guard does not change the knowledge relation: a polynomial with more
than `d` coefficients has degree at least `d`, and then `finalRelation` holds at every polynomial
through its disjunct `¬ q.natDegree < d` (`finalRelation_guardedExtract_iff`). Every polynomial of
degree less than `d` passes the guard (`CPolynomial.size_le_of_natDegree_lt`).

## What is charged

Only the query round's leaf is charged. Its program `guardedExtractProgram` is
`extractBudgetedProgram ω s hs d d` on the final statement when the guard passes, and the free
program of the constant `0` otherwise. The other stages are free (`BudgetedProgram.ofFun`):

* the root maps `some` and the step maps of every round, which carry the witness back unchanged;
* the leaves of the fold rounds and of the final fold, which return the polynomial witness;
* the seams of the composition, which are free when the parts have zero root and leaf budgets
  (`Choreo.appendSeamAtMost_zero`).

The guard reads the length of the coefficient array of `q`. It is evaluated when the leaf stage is
chosen from the statement, outside the measured program, and it is not charged, as direct access
to the final polynomial and to its length is not charged in `ExtractionCost.lean`. What
`extractProgram` itself leaves uncharged is listed there.

## Main definitions

* `Fri.guardedExtract`, `Fri.guardedExtractProgram`: the guarded leaf and its
  budgeted program.
* `Fri.foldRoundKnowledgeStateFunction`, `Fri.finalFoldKnowledgeStateFunction`,
  `Fri.queryRoundKnowledgeStateFunction`, `Fri.friKnowledgeStateFunction`: the
  knowledge state functions of the rounds and of `fri`.
* `Fri.foldRoundMeasuredStages`, `Fri.finalFoldMeasuredStages`,
  `Fri.queryRoundMeasuredStages`, `Fri.friMeasuredStages`: their stage programs.
* `Fri.friMeasuredKnowledgeStateFunction`: the state function of `fri` with its stage
  programs, as a `MeasuredKnowledgeStateFunction`.

## Main statements

* `Fri.finalRelation_guardedExtract_iff`: the guard does not change `finalRelation`.
* `Fri.locallyBounded_friKnowledgeStateFunction`: the state function of `fri` is
  locally bounded with the uniform sampler and the errors `friRbrError`.
* `Fri.run_friMeasuredStages`: the composed program computes the extraction along the
  transcript.
* `Fri.budgetAtMost_friMeasuredStages`,
  `Fri.programAlong_budget_friMeasuredStages_le`:
  zero root and step budgets, and the leaf budget `extractCostBound n s d d`, which bounds the
  composed budget along every transcript.
* `Fri.programAlong_budget_friMeasuredStages_le_closedForm`: the closed form of the
  field-operation coordinates, from `extractCostBound_le`.

## Implementation notes

* **Relations indexed by `ℕ`.** `Choreo.repeatUpKnowledgeStateFunction` takes relations indexed
  by `ℕ`. The fold rounds and the final fold therefore use `boundaryRelationNat`, and their
  terminal conditions rewrite it to `boundaryRelation` (`boundaryRelationNat_of_lt`). The state
  function of `fri` weakens the input relation `boundaryRelationNat 0` to `proximityRelation`
  (`KnowledgeStateFunction.weakenInput`), which is the same relation.
* **End to end.** `MeasuredKnowledgeSoundness.lean` proves straight-line knowledge soundness of
  `fri` with the extractor of this state function and this budget
  (`fri_nonAdaptiveKnowledgeSoundnessWithResources`). The measured state-restoration and
  Fiat–Shamir transfer for oracle verifiers is
  `Choreo.toPlain_srKnowledgeSoundnessWithResources` and
  `Choreo.toPlain_fiatShamir_knowledgeSoundnessWithResources`
  (`ArkLib.Interactive.Choreo.MeasuredFiatShamir`). WHIR instantiates it
  (`Whir.whir_srKnowledgeSoundnessWithResources`). FRI does not instantiate it yet.

## References

* [Bünz, B., Chiesa, A., Fenzi, G., Wang, W., *Linear-Time Accumulation Schemes*, ePrint
  2025/753][BCFW25]
* [Garreta, A., Mohnblatt, N., Wagner, B., *A Simplified Round-by-round Soundness Proof
  of FRI*][GMW25]
-/

@[expose] public section

namespace Fri

open Interactive Interactive.Choreo Interaction Domain CompPoly OracleComp
open PFunctor FreeM
open KnowledgeStateFunction (MeasuredStages)
open scoped ENNReal

variable {F : Type} [Field F] [DecidableEq F]
variable {n k : ℕ} (ω : SmoothCosetFftDomain n F) (s : Fin (k + 1) → ℕ+)
  (hs : ∑ j, (s j : ℕ) ≤ n) (d : ℕ+) (l : ℕ) (θ δ : ℝ)

/-! ### The guarded leaf -/

/-- **The guarded extractor.** On the final statement `((α, q), w)`, this is
`extractPolynomial ω s hs d w α q` if `q` has at most `d` coefficients, and `0` otherwise. -/
def guardedExtract (x : FinalStatement F k × (Fin (k + 1) → F → F)) : CPolynomial F :=
  if x.1.2.val.size ≤ (d : ℕ) then extractPolynomial ω s hs d x.2 x.1.1 x.1.2 else 0

/-- **The guard does not change `finalRelation`.** If `q` has more than `d` coefficients, its
degree is at least `d`, and `finalRelation` holds at every polynomial. -/
theorem finalRelation_guardedExtract_iff (x : FinalStatement F k × (Fin (k + 1) → F → F)) :
    (x, guardedExtract ω s hs d x) ∈ finalRelation ω s d θ δ ↔
      (x, extractPolynomial ω s hs d x.2 x.1.1 x.1.2) ∈ finalRelation ω s d θ δ := by
  unfold guardedExtract
  split_ifs with h
  · rfl
  · have hdeg : ¬ x.1.2.natDegree < (d : ℕ) := fun hlt =>
      h (CPolynomial.size_le_of_natDegree_lt _ hlt)
    exact ⟨fun _ => .inr (.inr hdeg), fun _ => .inr (.inr hdeg)⟩

/-- **The guarded leaf as a budgeted program**, for every output witness type. If `q` has at most
`d` coefficients, it is `extractBudgetedProgram ω s hs d d` on `(w, α, q)`, with budget
`extractCostBound n s d d`. Otherwise it is the free program of the constant `0`. The guard is
decided from the statement when the program is chosen. -/
def guardedExtractProgram (WitOut : Type) (x : FinalStatement F k × (Fin (k + 1) → F → F)) :
    BudgetedProgram (fun _ : WitOut => guardedExtract ω s hs d x) ArithmeticCost :=
  if h : x.1.2.val.size ≤ (d : ℕ) then
    ((extractBudgetedProgram ω s hs d d).contramap fun _ : WitOut => ⟨(x.2, x.1.1, x.1.2), h⟩).congr
      fun _ => by simp [guardedExtract, h]
  else
    (BudgetedProgram.ofFun fun _ : WitOut => (0 : CPolynomial F)).congr fun _ => by
      simp [guardedExtract, h]

/-- The guarded leaf program costs at most `extractCostBound n s d d`. -/
theorem guardedExtractProgram_budget_le (WitOut : Type)
    (x : FinalStatement F k × (Fin (k + 1) → F → F)) :
    (guardedExtractProgram ω s hs d WitOut x).budget ≤ extractCostBound n s d d := by
  unfold guardedExtractProgram
  split_ifs
  · exact le_rfl
  · exact zero_le

/-! ### The state functions -/

/-- The terminal condition of fold round `i` with the relations `boundaryRelationNat`. -/
theorem foldRound_knowledgeTerminalNat (i : Fin k) (x : (Fin i → F) × (Fin (i + 1) → F → F))
    (tr : OracleTranscript (foldProtocolSpec F)) (p : CPolynomial F)
    (_ : ∀ chk ∈ ((foldRound s i x.1).eval x.2 tr).1, chk.holds = true)
    (hout : (((foldRound s i x.1).eval x.2 tr).2, p) ∈ boundaryRelationNat ω s d θ δ (i + 1)) :
    (x, p) ∈ boundaryRelationNat ω s d θ δ i ∨ (foldBadEvents ω s d θ i x).Occurs tr := by
  rw [boundaryRelationNat_of_lt ω s d θ δ (i + 1) (by omega)] at hout
  rw [boundaryRelationNat_of_lt ω s d θ δ i (by omega)]
  exact foldRound_knowledgeTerminal ω s d θ δ i x tr p hout

/-- The terminal condition of the final fold with the input relation `boundaryRelationNat k`. -/
theorem finalFold_knowledgeTerminalNat (x : (Fin k → F) × (Fin (k + 1) → F → F))
    (tr : OracleTranscript (finalProtocolSpec F)) (p : CPolynomial F)
    (hchecks : ∀ chk ∈ ((finalFold s d x.1).eval x.2 tr).1, chk.holds = true)
    (hout : (((finalFold s d x.1).eval x.2 tr).2, p) ∈ finalRelation ω s d θ δ) :
    (x, p) ∈ boundaryRelationNat ω s d θ δ k ∨ (finalBadEvents ω s d θ x).Occurs tr := by
  rw [boundaryRelationNat_of_lt ω s d θ δ k (by omega)]
  exact finalFold_knowledgeTerminal ω s d θ δ x tr p hchecks hout

/-- The terminal condition of the query round with the guarded leaf `guardedExtract`. -/
theorem queryRound_knowledgeTerminalGuarded {WitOut : Type}
    (relOut : Set (OracleVerifier.Output (FinalStatement F k) (historySlot F k).bundle ×
      WitOut)) (x : FinalStatement F k × (Fin (k + 1) → F → F))
    (tr : OracleTranscript (queryProtocolSpec n l)) (w : WitOut)
    (hchecks : ∀ chk ∈ ((queryRound ω s hs l x.1).eval x.2 tr).1, chk.holds = true)
    (_ : (((queryRound ω s hs l x.1).eval x.2 tr).2, w) ∈ relOut) :
    (x, guardedExtract ω s hs d x) ∈ finalRelation ω s d θ δ ∨
      (queryKnowledgeBadEvents ω s hs d l θ δ x).Occurs tr :=
  (queryRound_knowledgeTerminal ω s hs d l θ δ x tr hchecks).imp_left
    (finalRelation_guardedExtract_iff ω s hs d θ δ x).mpr

/-- **The state function of fold round `i`**, from `boundaryRelationNat i` to
`boundaryRelationNat (i + 1)`: the bad-event state function of `foldBadEvents`, whose leaf keeps
the polynomial. -/
def foldRoundKnowledgeStateFunction (i : Fin k) :
    (oracleVerifier (foldRound s i)).KnowledgeStateFunction
      (boundaryRelationNat ω s d θ δ i)
      (boundaryRelationNat ω s d θ δ (i + 1)) :=
  badEventsKnowledgeStateFunction (foldRound s i)
    (boundaryRelationNat ω s d θ δ i)
    (boundaryRelationNat ω s d θ δ (i + 1)) (foldBadEvents ω s d θ i) (fun _ _ p => p)
    (foldRound_knowledgeTerminalNat ω s d θ δ i)

/-- **The state function of the final fold**, from `boundaryRelationNat k` to `finalRelation`: the
bad-event state function of `finalBadEvents`, whose leaf keeps the polynomial. -/
def finalFoldKnowledgeStateFunction :
    (oracleVerifier (finalFold s d)).KnowledgeStateFunction
      (boundaryRelationNat ω s d θ δ k)
      (finalRelation ω s d θ δ) :=
  badEventsKnowledgeStateFunction (finalFold s d)
    (boundaryRelationNat ω s d θ δ k)
    (finalRelation ω s d θ δ) (finalBadEvents ω s d θ) (fun _ _ p => p)
    (finalFold_knowledgeTerminalNat ω s d θ δ)

/-- **The state function of the query round**, from `finalRelation` to any output relation: the
bad-event state function of `queryKnowledgeBadEvents`, whose leaf is `guardedExtract`. -/
def queryRoundKnowledgeStateFunction {WitOut : Type}
    (relOut : Set (OracleVerifier.Output (FinalStatement F k) (historySlot F k).bundle ×
      WitOut)) :
    (oracleVerifier (queryRound ω s hs l)).KnowledgeStateFunction
      (finalRelation ω s d θ δ)
      relOut :=
  badEventsKnowledgeStateFunction (queryRound ω s hs l)
    (finalRelation ω s d θ δ)
    relOut
    (queryKnowledgeBadEvents ω s hs d l θ δ) (fun x _ _ => guardedExtract ω s hs d x)
    (queryRound_knowledgeTerminalGuarded ω s hs d l θ δ relOut)

/-- **The state function of the final fold and the query round**, composed with
`bindKnowledgeStateFunction`. -/
def finalQueryKnowledgeStateFunction {WitOut : Type}
    (relOut : Set (OracleVerifier.Output (FinalStatement F k) (historySlot F k).bundle ×
      WitOut)) :
    (oracleVerifier fun x => (finalFold s d x).bind (queryRound ω s hs l)).KnowledgeStateFunction
      (boundaryRelationNat ω s d θ δ k) relOut :=
  bindKnowledgeStateFunction _ _ (finalFoldKnowledgeStateFunction ω s d θ δ)
    (queryRoundKnowledgeStateFunction ω s hs d l θ δ relOut)

/-- **The knowledge state function of `fri`**, from `proximityRelation` to any output relation
`relOut`. The fold rounds come first, through `repeatUpKnowledgeStateFunction`, then the final
fold and the query round. Its extraction carries the witness back unchanged from the leaf of the
query round, which is `guardedExtract`. -/
def friKnowledgeStateFunction {WitOut : Type}
    (relOut : Set (OracleVerifier.Output (FinalStatement F k) (historySlot F k).bundle ×
      WitOut)) :
    (oracleVerifier (fri ω s hs d l)).KnowledgeStateFunction
      (proximityRelation ω s d δ)
      relOut :=
  KnowledgeStateFunction.weakenInput
    (repeatUpKnowledgeStateFunction (T := fun i => Fin i → F)
      (B := fun i => (historySlot F i).bundle) (W := fun _ => CPolynomial F)
      (p := fun _ => foldProtocolSpec F) (Wit := fun _ => CPolynomial F)
      (outputRelation := relOut) k
      (fun i x => foldRound s i x) (fun x => (finalFold s d x).bind (queryRound ω s hs l))
      (boundaryRelationNat ω s d θ δ)
      (fun i => foldRoundKnowledgeStateFunction ω s d θ δ i)
      (finalQueryKnowledgeStateFunction ω s hs d l θ δ relOut))
    fun x p h => by
      rw [boundaryRelationNat_of_lt ω s d θ δ 0 (by omega)] at h
      rw [← boundaryRelation_zero ω s d θ δ]
      exact h

/-! ### Local boundedness -/

section LocallyBounded

variable [SampleableType F]

/-- **The state function of `fri` is locally bounded** with the uniform sampler of its protocol and
the errors `friRbrError` of `fri_rbrKnowledgeSoundness`. -/
theorem locallyBounded_friKnowledgeStateFunction {WitOut : Type}
    (relOut : Set (OracleVerifier.Output (FinalStatement F k) (historySlot F k).bundle ×
      WitOut)) :
    KnowledgeStateFunction.LocallyBounded
      (friKnowledgeStateFunction ω s hs d l θ δ relOut) ⟨uniformDraw (friProtocolSpec F n k l)⟩
      (friRbrError ω s d l θ δ) := by
  have hfold : ∀ i : Fin k, KnowledgeStateFunction.LocallyBounded
      (foldRoundKnowledgeStateFunction ω s d θ δ i) ⟨uniformDraw (foldProtocolSpec F)⟩
      (fun _ => foldingError (ω := ω) s d θ i.castSucc) := fun i =>
    locallyBounded_badEventsKnowledgeStateFunction (foldRound s i) _ _
      (foldBadEvents ω s d θ i) _
      (fun _ => ⟨prob_foldBad_le ω s d θ i.castSucc _, fun _ _ _ => trivial⟩)
      (foldRound_knowledgeTerminalNat ω s d θ δ i)
  have hfinal : KnowledgeStateFunction.LocallyBounded
      (finalFoldKnowledgeStateFunction ω s d θ δ) ⟨uniformDraw (finalProtocolSpec F)⟩
      (fun _ => foldingError (ω := ω) s d θ (Fin.last k)) :=
    locallyBounded_badEventsKnowledgeStateFunction (finalFold s d) _ _
      (finalBadEvents ω s d θ) _
      (fun _ => ⟨prob_foldBad_le ω s d θ (Fin.last k) _, fun _ _ _ => trivial⟩)
      (finalFold_knowledgeTerminalNat ω s d θ δ)
  have hquery : KnowledgeStateFunction.LocallyBounded
      (queryRoundKnowledgeStateFunction ω s hs d l θ δ relOut) ⟨uniformDraw (queryProtocolSpec n l)⟩
      (fun _ => ENNReal.ofReal (1 - min θ δ) ^ l) :=
    locallyBounded_badEventsKnowledgeStateFunction (queryRound ω s hs l) _ relOut
      (queryKnowledgeBadEvents ω s hs d l θ δ) _
      (fun x => ⟨prob_queryKnowledgeBad_le ω s hs d l θ δ x, fun _ _ => trivial⟩)
      (queryRound_knowledgeTerminalGuarded ω s hs d l θ δ relOut)
  have htail : KnowledgeStateFunction.LocallyBounded
      (finalQueryKnowledgeStateFunction ω s hs d l θ δ relOut)
      ⟨uniformDraw (FreeM.append (finalProtocolSpec F) fun _ => queryProtocolSpec n l)⟩
      (finalQueryError ω s d l θ δ) := by
    rw [uniformDraw_append]
    exact locallyBounded_bindKnowledgeStateFunction _ _ hfinal hquery
  exact fun stmt => KnowledgeStateFunction.BoundedAt.weakenInput
    (locallyBounded_repeatUpKnowledgeStateFunction_uniform (T := fun i => Fin i → F)
      (B := fun i => (historySlot F i).bundle) (W := fun _ => CPolynomial F)
      (p := fun _ => foldProtocolSpec F) (Wit := fun _ => CPolynomial F)
      (outputRelation := relOut) k
      (fun i x => foldRound s i x) (fun x => (finalFold s d x).bind (queryRound ω s hs l))
      (boundaryRelationNat ω s d θ δ)
      (Fbody := foldRoundKnowledgeStateFunction ω s d θ δ)
      (Ftail := finalQueryKnowledgeStateFunction ω s hs d l θ δ relOut)
      (fun i _ => foldingError (ω := ω) s d θ i.castSucc) hfold htail stmt)

end LocallyBounded

/-! ### The stage programs -/

/-- **The stage programs of fold round `i`.** Every stage is free (`BudgetedProgram.ofFun`): the
root map and the step maps carry the polynomial back unchanged, and the leaf returns it. -/
def foldRoundMeasuredStages (i : Fin k) :
    MeasuredStages (foldRoundKnowledgeStateFunction ω s d θ δ i) ArithmeticCost :=
  badEventsMeasuredStages (foldRound s i) _ _ (foldBadEvents ω s d θ i) (fun _ _ p => p)
    (foldRound_knowledgeTerminalNat ω s d θ δ i) fun _ _ => BudgetedProgram.ofFun _

/-- **The stage programs of the final fold.** Every stage is free, for the reason of
`foldRoundMeasuredStages`. -/
def finalFoldMeasuredStages :
    MeasuredStages (finalFoldKnowledgeStateFunction ω s d θ δ) ArithmeticCost :=
  badEventsMeasuredStages (finalFold s d) _ _ (finalBadEvents ω s d θ) (fun _ _ p => p)
    (finalFold_knowledgeTerminalNat ω s d θ δ) fun _ _ => BudgetedProgram.ofFun _

/-- **The stage programs of the query round.** The root map and the step maps are free, and the
leaf is `guardedExtractProgram`. -/
def queryRoundMeasuredStages {WitOut : Type}
    (relOut : Set (OracleVerifier.Output (FinalStatement F k) (historySlot F k).bundle ×
      WitOut)) :
    MeasuredStages (queryRoundKnowledgeStateFunction ω s hs d l θ δ relOut) ArithmeticCost :=
  badEventsMeasuredStages (queryRound ω s hs l) _ relOut (queryKnowledgeBadEvents ω s hs d l θ δ)
    (fun x _ _ => guardedExtract ω s hs d x)
    (queryRound_knowledgeTerminalGuarded ω s hs d l θ δ relOut)
    fun x _ => guardedExtractProgram ω s hs d WitOut x

/-- The stages of fold round `i` have zero budgets. -/
theorem budgetAtMost_foldRoundMeasuredStages (i : Fin k) :
    (foldRoundMeasuredStages ω s d θ δ i).BudgetAtMost 0 0 0 :=
  budgetAtMost_badEventsMeasuredStages (foldRound s i) _ _ (foldBadEvents ω s d θ i)
    (fun _ _ p => p) (foldRound_knowledgeTerminalNat ω s d θ δ i)
    (fun _ _ => BudgetedProgram.ofFun _) fun _ _ => le_rfl

/-- The stages of the final fold have zero budgets. -/
theorem budgetAtMost_finalFoldMeasuredStages :
    (finalFoldMeasuredStages ω s d θ δ).BudgetAtMost 0 0 0 :=
  budgetAtMost_badEventsMeasuredStages (finalFold s d) _ _ (finalBadEvents ω s d θ)
    (fun _ _ p => p) (finalFold_knowledgeTerminalNat ω s d θ δ)
    (fun _ _ => BudgetedProgram.ofFun _) fun _ _ => le_rfl

/-- The stages of the query round have zero root and step budgets, and the leaf budget
`extractCostBound n s d d`. -/
theorem budgetAtMost_queryRoundMeasuredStages {WitOut : Type}
    (relOut : Set (OracleVerifier.Output (FinalStatement F k) (historySlot F k).bundle ×
      WitOut)) :
    (queryRoundMeasuredStages ω s hs d l θ δ relOut).BudgetAtMost 0 0 (extractCostBound n s d d) :=
  budgetAtMost_badEventsMeasuredStages (queryRound ω s hs l) _ relOut
    (queryKnowledgeBadEvents ω s hs d l θ δ) (fun x _ _ => guardedExtract ω s hs d x)
    (queryRound_knowledgeTerminalGuarded ω s hs d l θ δ relOut)
    (fun x _ => guardedExtractProgram ω s hs d WitOut x) fun x _ =>
      guardedExtractProgram_budget_le ω s hs d WitOut x

/-- **The stage programs of the final fold and the query round**, composed with
`bindMeasuredStages` at the free seam. -/
def finalQueryMeasuredStages {WitOut : Type}
    (relOut : Set (OracleVerifier.Output (FinalStatement F k) (historySlot F k).bundle ×
      WitOut)) :
    MeasuredStages (finalQueryKnowledgeStateFunction ω s hs d l θ δ relOut) ArithmeticCost :=
  bindMeasuredStages (finalFold s d) (queryRound ω s hs l)
    (F₁ := finalFoldKnowledgeStateFunction ω s d θ δ)
    (F₂ := queryRoundKnowledgeStateFunction ω s hs d l θ δ relOut)
    (finalFoldMeasuredStages ω s d θ δ) (queryRoundMeasuredStages ω s hs d l θ δ relOut) 0
    (appendSeamAtMost_zero (finalFold s d) (queryRound ω s hs l)
      (budgetAtMost_finalFoldMeasuredStages ω s d θ δ)
      (budgetAtMost_queryRoundMeasuredStages ω s hs d l θ δ relOut))

/-- The composed stages of the final fold and the query round have zero root and step budgets,
and the leaf budget `extractCostBound n s d d`. -/
theorem budgetAtMost_finalQueryMeasuredStages {WitOut : Type}
    (relOut : Set (OracleVerifier.Output (FinalStatement F k) (historySlot F k).bundle ×
      WitOut)) :
    (finalQueryMeasuredStages ω s hs d l θ δ relOut).BudgetAtMost 0 0
      (extractCostBound n s d d) :=
  budgetAtMost_bindMeasuredStages_zero (finalFold s d) (queryRound ω s hs l)
    (F₁ := finalFoldKnowledgeStateFunction ω s d θ δ)
    (F₂ := queryRoundKnowledgeStateFunction ω s hs d l θ δ relOut)
    (budgetAtMost_finalFoldMeasuredStages ω s d θ δ)
    (budgetAtMost_queryRoundMeasuredStages ω s hs d l θ δ relOut)

/-- **The stage programs of `friKnowledgeStateFunction`**: the stages of the fold rounds and of
the final fold and query round, composed with `repeatUpMeasuredStages`. Only the leaf of the query
round is charged. -/
def friMeasuredStages {WitOut : Type}
    (relOut : Set (OracleVerifier.Output (FinalStatement F k) (historySlot F k).bundle ×
      WitOut)) :
    MeasuredStages (friKnowledgeStateFunction ω s hs d l θ δ relOut) ArithmeticCost :=
  MeasuredStages.weakenInput
    (repeatUpMeasuredStages (T := fun i => Fin i → F) (B := fun i => (historySlot F i).bundle)
      (W := fun _ => CPolynomial F) (p := fun _ => foldProtocolSpec F)
      (Wit := fun _ => CPolynomial F) (outputRelation := relOut) k (fun i x => foldRound s i x)
      (fun x => (finalFold s d x).bind (queryRound ω s hs l))
      (boundaryRelationNat ω s d θ δ)
      (fun i => foldRoundMeasuredStages ω s d θ δ i)
      (finalQueryMeasuredStages ω s hs d l θ δ relOut)
      (budgetAtMost_foldRoundMeasuredStages ω s d θ δ)
      (budgetAtMost_finalQueryMeasuredStages ω s hs d l θ δ relOut)) _

/-- The output language for a fixed witness `w`. The preimage keeps the whole verifier output
and pairs it with `w` to test membership in `relOut`. -/
def outputLanguageForWitness {Out WitOut : Type} (relOut : Set (Out × WitOut)) (w : WitOut) :
    Set Out :=
  (fun out => (out, w)) ⁻¹' relOut

/-- **The measured knowledge state function of `fri`**: `friKnowledgeStateFunction` with the stage
programs `friMeasuredStages`, as a `MeasuredKnowledgeStateFunction` over the kinds of arithmetic
instruction. -/
def friMeasuredKnowledgeStateFunction {WitOut : Type}
    (relOut : Set (OracleVerifier.Output (FinalStatement F k) (historySlot F k).bundle ×
      WitOut)) :
    MeasuredKnowledgeStateFunction ArithmeticCostKind oracleRoles (friProtocolSpec F n k l)
      ((Fin 0 → F) × (historySlot F 0).bundle.Data) (fun _ _ => WitOut) (fun _ => CPolynomial F)
      (fun x p => (x, p) ∈ proximityRelation ω s d δ)
      (fun stmt tr w => (oracleVerifier (fri ω s hs d l)).validAcceptance stmt tr
        (outputLanguageForWitness relOut w)) where
  toKnowledgeStateFunction := friKnowledgeStateFunction ω s hs d l θ δ relOut
  stages := friMeasuredStages ω s hs d l θ δ relOut

/-- **The stage bounds of FRI**: zero root and step budgets, and the leaf budget
`extractCostBound n s d d`. -/
theorem budgetAtMost_friMeasuredStages {WitOut : Type}
    (relOut : Set (OracleVerifier.Output (FinalStatement F k) (historySlot F k).bundle ×
      WitOut)) :
    (friMeasuredStages ω s hs d l θ δ relOut).BudgetAtMost 0 0 (extractCostBound n s d d) :=
  MeasuredStages.BudgetAtMost.weakenInput (budgetAtMost_repeatUpMeasuredStages k _ _ _ _ _ _ _)

/-- **The composed program computes the extraction** of `friKnowledgeStateFunction` along the
transcript. -/
theorem run_friMeasuredStages {WitOut : Type}
    (relOut : Set (OracleVerifier.Output (FinalStatement F k) (historySlot F k).bundle ×
      WitOut)) (stmt : (Fin 0 → F) × (historySlot F 0).bundle.Data)
    (tr : OracleTranscript (friProtocolSpec F n k l)) (w : WitOut) :
    ((friMeasuredStages ω s hs d l θ δ relOut).programAlong stmt tr).program.run w =
      (friKnowledgeStateFunction ω s hs d l θ δ relOut).extractAlong stmt tr w :=
  MeasuredStages.run_programAlong (friMeasuredStages ω s hs d l θ δ relOut) stmt tr w

/-- **The budget of FRI extraction.** Along every transcript, the composed extraction program
costs at most `extractCostBound n s d d`, for each kind of instruction. -/
theorem programAlong_budget_friMeasuredStages_le {WitOut : Type}
    (relOut : Set (OracleVerifier.Output (FinalStatement F k) (historySlot F k).bundle ×
      WitOut)) (stmt : (Fin 0 → F) × (historySlot F 0).bundle.Data)
    (tr : OracleTranscript (friProtocolSpec F n k l)) :
    ((friMeasuredStages ω s hs d l θ δ relOut).programAlong stmt tr).budget ≤
      extractCostBound n s d d := by
  simpa using MeasuredStages.programAlong_budget_le _
    (budgetAtMost_friMeasuredStages ω s hs d l θ δ relOut) stmt tr

/-- **The closed form of the budget of FRI extraction.** Let `M` bound the fiber sizes
`2 ^ s j`. Along every transcript, the composed extraction program makes at most
`2 ^ n * ((k + 1) * (8 * M ^ 2 + M + 1) + d) + 8 * D ^ 2` additions, and as many subtractions,
multiplications, inversions and equality tests, where `D = 2 ^ (∑ j, s j) * d`
(`extractCostBound_le` with `e = d`). -/
theorem programAlong_budget_friMeasuredStages_le_closedForm {WitOut : Type}
    (relOut : Set (OracleVerifier.Output (FinalStatement F k) (historySlot F k).bundle ×
      WitOut)) (stmt : (Fin 0 → F) × (historySlot F 0).bundle.Data)
    (tr : OracleTranscript (friProtocolSpec F n k l)) (M : ℕ) (hM : ∀ j, 2 ^ (s j : ℕ) ≤ M)
    {kind : ArithmeticCostKind} (hkind : kind ∈ [.add, .sub, .mul, .inv, .eq]) :
    ((friMeasuredStages ω s hs d l θ δ relOut).programAlong stmt tr).budget kind ≤
      2 ^ n * ((k + 1) * (8 * M ^ 2 + M + 1) + d) + 8 * (2 ^ (∑ j, (s j : ℕ)) * d) ^ 2 :=
  (programAlong_budget_friMeasuredStages_le ω s hs d l θ δ relOut stmt tr kind).trans
    (extractCostBound_le s d d M hM hkind)

end Fri
