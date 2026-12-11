/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import ArkLib.Interactive.Choreo.Knowledge
public import ArkLib.Interactive.Security.RoundByRound.KnowledgeTree
public import ArkLib.ProofSystem.Binius.BinaryBasefold.Choreo.Knowledge.Relations
public import ArkLib.ProofSystem.Binius.BinaryBasefold.Choreo.BridgeQuery
public import ArkLib.ProofSystem.Binius.BinaryBasefold.Extraction

/-!
# Round-by-round knowledge soundness of the final value of Binary Basefold

This file proves round-by-round knowledge soundness of the final value of Binary Basefold
([DP24], Construction 4.12, step 2, line 5). After the `ϑ` rounds of the last block, the prover
sends `c = f⁽ℓ⁾(0, …, 0)` in the clear (`finalTail`). The relation before it is
`roundKnowledgeRel β r k ϑ`, with the witness `t`. The relation after it is `finalKnowledgeRel r`,
with the witness `Unit`. Numbered references are to the May 2026 revision of [DP24] (ePrint
2024/504). The plan is in `docs/design/interaction-rebuild/D18-binary-basefold.md`, section 7.4,
item 3.

This is the extraction step. The prover node maps the witness `()` after the move back to a
multilinear: the decoded witness `decodeCommitment β (w 0)`, a `t` whose commitment is close to
the input word `w 0`, chosen when one exists. If some block has a folding bad event, the relation
before the move holds for every witness. Otherwise the relation after the move says that the
completed blocks are compliant, that word `k` is compliant with the constant word `c`, and that the
final claim is `s = eq̃(r, r') · c`. The legacy decoding lemmas then give a `t` close to `w 0`
with `t(r') = c` (`exists_closeToCommitment_of_finalConsistent`), and `honestClaim_last` gives
`honestClaim r t r' = eq̃(r, r') · t(r') = s`.

The legacy lemmas are stated on the legacy oracle statements after the last round.
`finalSumcheckOracleConsistent_iff` shows that the legacy `FinalSumcheckOracleConsistent` of the
words is the right disjunct of `finalKnowledgeRel` without its claim. The query phase needs the same
link.

## Main definitions

* `finalTail β`: the final value `c` as an `OracleScript`, the tail of `finalBlock`.
* `ofMultilinearPoly`: a legacy multilinear polynomial as a witness, the inverse of
  `toMultilinearPoly`.
* `decodeCommitment β f`: a witness whose commitment is close to `f`, chosen when one exists, or
  zero if there is none.

## Main statements

* `isCompliant_congr`: `IsCompliant` depends only on the values of its indices and of its words.
* `finalSumcheckOracleConsistent_iff`: the legacy final consistency of oracles whose oracle `j` is
  word `j` is `FoldingConsistent` together with the compliance of word `k` with the constant `c`.
* `exists_closeToCommitment_of_finalConsistent`: under the final consistency, `w 0` is close to
  the commitment of some `t` with `t(r') = c`.
* `roundKnowledgeRel_decodeCommitment_of_finalKnowledgeRel`: the relation after the final value
  gives the relation before it, with the decoded witness.
* `finalTail_rbrKnowledgeSoundness`: the final value is round-by-round knowledge sound from
  `roundKnowledgeRel β r k ϑ` to `finalKnowledgeRel r`, with error `0`.

## Implementation notes

* **The extractor is analysis.** `rbrKnowledgeSoundnessOfNodes` asserts that a knowledge state
  function exists. The extractor is part of that function and does not appear in the statement,
  so `decodeCommitment` is noncomputable, by choice. A polynomial commitment scheme built on
  Basefold needs an efficient extractor, which this file does not provide.
* **Packaging the words.** `finalSumcheckOracleConsistent_iff` takes any legacy oracle statements
  `oStmt` with `oStmt j y = w j y`, so that both the words packaged inside the proof here and the
  bridge's `legacyOracles` apply with `fun _ _ => rfl`. The legacy statements require `[NeZero ϑ]`.
  Instance search then finds `NeZero (ϑ * (k + 1))`, and the bridge's `instFactDvdMulSucc` supplies
  `Fact (ϑ ∣ ϑ * (k + 1))`.
* **`finalTail` repeats the tail of `finalBlock`.** `finalBlock_eq_repeatUp` states the tail
  inline. `finalTail` names it, and `finalBlock_eq_repeatUp_finalTail` holds by `rfl`.

## References

* [Diamond, B. E. and Posen, J., *Polylogarithmic Proofs for Multilinears over Binary Towers*][DP24]
-/

@[expose] public section

namespace Binius.BinaryBasefold.Choreo

open Interactive Interactive.Choreo AdditiveNTT
open Sumcheck.Relative (Input)
open Fri.Choreo (historySlot)
open scoped ENNReal Interactive.Choreo.ProtocolNotation

variable {L : Type} [Field L] [Fintype L] [DecidableEq L]
variable (𝔽q : Type) [Field 𝔽q] [Fintype 𝔽q] [Fact (Fintype.card 𝔽q = 2)] [Algebra 𝔽q L]
variable {d : ℕ} [NeZero d] (β' : Fin d → L) [Fact (LinearIndependent 𝔽q β')]
variable [Fact (β' 0 = 1)] {ϑ k R : ℕ} [NeZero R] (hrate : ϑ * (k + 1) + R < d)

omit [Fintype 𝔽q] [Fact (Fintype.card 𝔽q = 2)] in
/-- The characteristic of `𝔽q` is a prime, as the legacy domains require. -/
local instance instFactPrimeRingCharFinalValue [Finite 𝔽q] : Fact (Nat.Prime (ringChar 𝔽q)) :=
  ⟨CharP.prime_ringChar 𝔽q⟩

/-! ### Legacy indices -/

omit [Fact (Fintype.card 𝔽q = 2)] [Fact (β' 0 = 1)] [NeZero R] in
/-- A point of `S⁽ⁱ⁾` cast to `S⁽ⁱ'⁾` along `i = i'` is the same element of `L`. -/
theorem coe_cast_sDomain {i i' : Fin d} (h : i = i')
    (e : ↥(sDomain 𝔽q β' hrate i) = ↥(sDomain 𝔽q β' hrate i')) (y : sDomain 𝔽q β' hrate i) :
    ((cast e y : sDomain 𝔽q β' hrate i') : L) = y := by
  subst h
  rfl

/-- **`IsCompliant` reads only the values of its words.** For two index pairs with the same
values, `IsCompliant` of the restrictions of the same words `f, g : L → L` to the domains is the
same proposition. -/
theorem isCompliant_congr {i i' dest dest' : Fin d} (hi : (i : ℕ) = i') (hd : (dest : ℕ) = dest')
    {steps : ℕ} (h₁ : (dest : ℕ) = i + steps) (h₁' : (dest' : ℕ) = i' + steps)
    (h₂ : (dest : ℕ) ≤ ϑ * (k + 1)) (h₂' : (dest' : ℕ) ≤ ϑ * (k + 1)) (f g : L → L)
    (fi : sDomain 𝔽q β' hrate i → L) (fi' : sDomain 𝔽q β' hrate i' → L)
    (gi : sDomain 𝔽q β' hrate dest → L) (gi' : sDomain 𝔽q β' hrate dest' → L)
    (hf : ∀ y, fi y = f y) (hf' : ∀ y, fi' y = f y) (hg : ∀ y, gi y = g y)
    (hg' : ∀ y, gi' y = g y) {ch ch' : Fin steps → L} (hch : ch = ch') :
    IsCompliant 𝔽q β' (h_ℓ_add_R_rate := hrate) i steps h₁ h₂ fi gi ch ↔
      IsCompliant 𝔽q β' (h_ℓ_add_R_rate := hrate) i' steps h₁' h₂' fi' gi' ch' := by
  obtain rfl : i = i' := Fin.ext hi
  obtain rfl : dest = dest' := Fin.ext hd
  obtain rfl : fi = fi' := funext fun y => (hf y).trans (hf' y).symm
  obtain rfl : gi = gi' := funext fun y => (hg y).trans (hg' y).symm
  subst hch
  rfl

/-! ### The final consistency on legacy oracles -/

section FinalConsistency

variable [NeZero ϑ]

/-- **The final consistency of the legacy oracles of `w`.** Let `oStmt` be legacy oracle
statements after the last round whose oracle `j` is the restriction of the word `w j`, and let the
legacy final statement have the challenges `r'` and the final constant `c`. The legacy
`FinalSumcheckOracleConsistent` holds iff two conjuncts hold: `FoldingConsistent k ϑ r' w`, that
the completed blocks are compliant, and `BlockCompliant k (w k) (fun _ => c)`, that word `k` is
compliant with the constant word `c` for the challenges of block `k`. Compliance means that the
source word is fiberwise close to the code, the destination word is within unique-decoding distance
of the code, and folding the decoded source codeword by the challenges gives the decoded
destination codeword. The two conjuncts are the right disjunct of
`finalKnowledgeRel` without its claim `s' = eq̃(r, r') · c`. -/
theorem finalSumcheckOracleConsistent_iff (w : Fin (k + 1) → L → L)
    (oStmt : ∀ j, OracleStatement 𝔽q β' (h_ℓ_add_R_rate := hrate) ϑ (Fin.last (ϑ * (k + 1))) j)
    (hw : ∀ j y, oStmt j y = w ⟨j, j.isLt.trans_eq toOutCodewordsCount_last_mul_succ⟩ y)
    (stmt : FinalSumcheckStatementOut (L := L) (ℓ := ϑ * (k + 1))) (r' : Fin (ϑ * (k + 1)) → L)
    (hr : stmt.challenges = r') :
    FinalSumcheckOracleConsistent 𝔽q β' (h_ℓ_add_R_rate := hrate) (stmtOut := stmt)
        (oStmtOut := oStmt) ↔
      FoldingConsistent 𝔽q β' hrate k ϑ r' w ∧
        BlockCompliant 𝔽q β' hrate k (w (Fin.last k)) (fun _ => stmt.finalConstant)
          (challengeSlice r' (ϑ * k) ϑ le_rfl) := by
  have hcount := toOutCodewordsCount_last_mul_succ (ϑ := ϑ) (k := k)
  unfold FinalSumcheckOracleConsistent OracleFoldingConsistent
  simp only
  subst hr
  refine and_congr ⟨fun h c => ?_, fun h j hj => ?_⟩ ?_
  · have hj : (c : ℕ) + 1 < toOutCodewordsCount (ϑ * (k + 1)) ϑ (Fin.last (ϑ * (k + 1))) := by
      omega
    refine ⟨c.isLt.le, (isCompliant_congr 𝔽q β' hrate (by simp [Nat.mul_comm])
      (by simp [Nat.mul_comm]) _ _ _ _ (w c.castSucc) (w c.succ)
      _ _ _ _ (fun y => hw _ y) (fun _ => rfl) (fun y => ?_) (fun _ => rfl) ?_).mp
      (h ⟨c, by omega⟩ hj)⟩
    · exact (hw _ _).trans (congrArg₂ w (Fin.ext rfl)
        (coe_cast_sDomain 𝔽q β' hrate (Fin.ext (by simp [Nat.add_mul])) _ y))
    · funext i
      exact congrArg stmt.challenges (Fin.ext (by simp [Nat.mul_comm]))
  · have hc : (j : ℕ) < k := by omega
    have hcomp := (h ⟨j, hc⟩).2
    have hend := blockEnd_le_of_lt (ϑ := ϑ) hc
    have hend' := blockEnd_le (ϑ := ϑ) (le_refl k)
    refine (isCompliant_congr 𝔽q β' hrate (i' := ⟨ϑ * j, by omega⟩)
      (dest' := ⟨ϑ * j + ϑ, by omega⟩) (by simp [Nat.mul_comm])
      (by simp [Nat.mul_comm]) _ _ _ _ (w ⟨j, by omega⟩)
      (w ⟨j + 1, by omega⟩) _ _ _ _ (fun y => hw _ y) (fun _ => rfl) (fun y => ?_) (fun _ => rfl)
      ?_).mpr hcomp
    · exact (hw _ _).trans (congrArg₂ w (Fin.ext rfl)
        (coe_cast_sDomain 𝔽q β' hrate (Fin.ext (by simp [Nat.add_mul])) _ y))
    · funext i
      exact congrArg stmt.challenges (Fin.ext (by simp [Nat.mul_comm]))
  · have hlast : (getLastOraclePositionIndex (ϑ * (k + 1)) ϑ (Fin.last (ϑ * (k + 1))) : ℕ) = k := by
      rw [getLastOraclePositionIndex_last]
      simp [Nat.mul_div_cancel_left _ (Nat.pos_of_neZero ϑ)]
    have hend := blockEnd_le (ϑ := ϑ) (le_refl k)
    refine (isCompliant_congr 𝔽q β' hrate (i' := ⟨ϑ * k, by omega⟩)
      (dest' := ⟨ϑ * k + ϑ, by omega⟩) ?_ ?_ _ rfl _ (blockEnd_le le_rfl) (w (Fin.last k))
      (fun _ => stmt.finalConstant) _ (fun y => w (Fin.last k) y) _ _ (fun y => ?_)
      (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) ?_).trans
      ⟨fun h => ⟨le_rfl, h⟩, fun ⟨_, h⟩ => h⟩
    · simp only [hlast, Nat.mul_comm]
    · simp only [hlast, Nat.mul_comm]
    · exact (hw _ y).trans (congrArg₂ w (Fin.ext hlast) rfl)
    · funext i
      exact congrArg stmt.challenges (Fin.ext (by simp only [hlast, Nat.mul_comm]))

end FinalConsistency

/-! ### Decoding the input word -/

section Decoding

variable {ℓ : ℕ}

omit [Fintype L] [DecidableEq L] in
/-- **A legacy multilinear polynomial as a witness**: the computable polynomial of
`t : MultilinearPoly L ℓ`, of degree at most `1` in each variable. It inverts `toMultilinearPoly`
(`toMultilinearPoly_ofMultilinearPoly`). -/
noncomputable def ofMultilinearPoly (t : MultilinearPoly L ℓ) : Input L 1 ℓ :=
  ⟨CPoly.toCMvPolynomial t.val, fun i => by
    classical
    rw [congrFun (CPoly.degreeOf_equiv (S := L)) i, CPoly.fromCMvPolynomial_toCMvPolynomial,
      MvPolynomial.degreeOf_def]
    exact (MvPolynomial.mem_restrictDegree_iff_sup _ _ _).mp t.property i⟩

omit [Fintype L] [DecidableEq L] in
/-- The polynomial of `ofMultilinearPoly t` is the computable form of `t`. -/
@[simp]
theorem ofMultilinearPoly_val (t : MultilinearPoly L ℓ) :
    (ofMultilinearPoly t).val = CPoly.toCMvPolynomial t.val :=
  rfl

omit [Fintype L] [DecidableEq L] in
/-- `toMultilinearPoly` inverts `ofMultilinearPoly`. -/
@[simp]
theorem toMultilinearPoly_ofMultilinearPoly (t : MultilinearPoly L ℓ) :
    toMultilinearPoly (ofMultilinearPoly t) = t :=
  Subtype.ext CPoly.fromCMvPolynomial_toCMvPolynomial

variable [NeZero ϑ] (β : ℕ → L)

/-- **The decoded witness of a word**: a `t` whose commitment is close to `f` on `S⁽⁰⁾`
(`CloseToCommitment`), chosen when one exists, and the zero polynomial if there is none. The
definition takes an arbitrary `β`, and for some `β` several witnesses are close: with `β`
identically zero, `0` and `X₁` both encode to the zero word. Under the hypotheses of
`closeToCommitment_unique` (`β` agrees with the basis `β'` and `0 < ϑ`), the close witness is
unique. It is the extractor at the final value `c` (D18, section 7.4,
item 3). It is analysis, not a protocol object: round-by-round knowledge soundness asserts that a
knowledge state function exists, and the extractor is part of it. -/
noncomputable def decodeCommitment (f : L → L) : Input L 1 (ϑ * (k + 1)) := by
  classical
  exact if h : ∃ t, CloseToCommitment 𝔽q β' hrate β f t then h.choose else ofMultilinearPoly 0

/-- The decoded witness of a word that is close to the commitment of `t` is `t`. -/
theorem decodeCommitment_eq (hbasis : ∀ j : Fin d, β j = β' j) {f : L → L}
    {t : Input L 1 (ϑ * (k + 1))} (ht : CloseToCommitment 𝔽q β' hrate β f t) :
    decodeCommitment 𝔽q β' hrate β f = t := by
  have hex : ∃ t, CloseToCommitment 𝔽q β' hrate β f t := ⟨t, ht⟩
  rw [decodeCommitment, dite_eq_left hex]
  exact closeToCommitment_unique 𝔽q β' hrate hbasis (Nat.pos_of_neZero ϑ) hex.choose_spec ht

/-- **Extraction from the final consistency** ([DP24], Construction 4.12, step 2, line 5). If the
completed blocks are compliant and word `k` is compliant with the constant word `c` for the
challenges of block `k`, then the input word `w 0` is close to the commitment of some `t`, and
`t(r') = c`. The proof packages the words as legacy oracles (`finalSumcheckOracleConsistent_iff`)
and applies the legacy decoding lemmas `exists_extractMlp_eq_some_of_finalSumcheckOracleConsistent`
and `eval_eq_final_constant_of_extractMlp_eq_some`. -/
theorem exists_closeToCommitment_of_finalConsistent (hbasis : ∀ j : Fin d, β j = β' j)
    (r' : Fin (ϑ * (k + 1)) → L) (w : Fin (k + 1) → L → L) (c : L)
    (hcons : FoldingConsistent 𝔽q β' hrate k ϑ r' w)
    (hlast : BlockCompliant 𝔽q β' hrate k (w (Fin.last k)) (fun _ => c)
      (challengeSlice r' (ϑ * k) ϑ le_rfl)) :
    ∃ t, CloseToCommitment 𝔽q β' hrate β (w 0) t ∧ c = t.val.eval r' := by
  classical
  let oStmt : ∀ j, OracleStatement 𝔽q β' (h_ℓ_add_R_rate := hrate) ϑ
      (Fin.last (ϑ * (k + 1))) j :=
    fun j y => w ⟨j, j.isLt.trans_eq toOutCodewordsCount_last_mul_succ⟩ y
  let stmt : FinalSumcheckStatementOut (L := L) (ℓ := ϑ * (k + 1)) :=
    { sumcheck_target := 0, challenges := r', finalConstant := c }
  have hfin := (finalSumcheckOracleConsistent_iff 𝔽q β' hrate w oStmt (fun _ _ => rfl) stmt r'
    rfl).mpr ⟨hcons, hlast⟩
  obtain ⟨tpoly, htp⟩ :=
    CoreInteraction.exists_extractMlp_eq_some_of_finalSumcheckOracleConsistent 𝔽q β' stmt oStmt
      hfin
  have hc := CoreInteraction.eval_eq_final_constant_of_extractMlp_eq_some 𝔽q β' stmt oStmt tpoly
    htp hfin
  let tp : MultilinearPoly L (ϑ * (k + 1)) := tpoly
  have hfirst : ∀ y, getFirstOracle 𝔽q β' oStmt y = w 0 y := fun y =>
    congrArg (w 0) (coe_cast_sDomain 𝔽q β' hrate (Fin.ext (by simp)) _ y)
  have hF : FirstOracleWitnessConsistent 𝔽q β' (h_ℓ_add_R_rate := hrate) tp (fun y => w 0 y) := by
    have h := (extractMlp_eq_some_iff_pairUniqueDecodingClose 𝔽q β' (h_ℓ_add_R_rate := hrate) _
      tpoly).mp htp
    rwa [show getFirstOracle 𝔽q β' oStmt =
        fun (y : sDomain 𝔽q β' hrate ⟨0, Nat.pos_of_neZero d⟩) => w 0 y from funext hfirst] at h
  refine ⟨ofMultilinearPoly tp, ?_, ?_⟩
  · rw [closeToCommitment_iff_firstOracleWitnessConsistent 𝔽q β' hrate hbasis,
      toMultilinearPoly_ofMultilinearPoly]
    exact hF
  · rw [CPoly.eval_equiv, ofMultilinearPoly_val, CPoly.fromCMvPolynomial_toCMvPolynomial]
    exact hc

end Decoding

/-! ### The final value -/

section FinalValue

/-- **The final value `c`**: after the `ϑ` rounds of the last block, the prover sends
`c = f⁽ℓ⁾(0, …, 0) = honestWord β t r' 0` in the clear ([DP24], Construction 4.12, step 2,
line 5). The output statement is the final claim, all `ℓ` challenges and `c`. It is the tail of
`finalBlock` (`finalBlock_eq_repeatUp_finalTail`). -/
def finalTail (β : ℕ → L) :
    OracleScript (L × (Fin (ϑ * k + ϑ) → L)) (historySlot L k).bundle
      (L × (Fin (ϑ * (k + 1)) → L) × L) (historySlot L k).bundle
      (OracleProtocol.message L fun _ => OracleProtocol.done)
      (Input L 1 (ϑ * (k + 1))) (Input L 1 (ϑ * (k + 1))) :=
  protocol
    input (s, r'), oracles w, witness t
    prover sends c : L := honestWord β t r' 0
    output ((s, r', c) : L × (Fin (ϑ * (k + 1)) → L) × L), oracles w

omit [Fintype L] in
/-- **The expansion of the last block with `finalTail`**: `Choreo.repeatUp` of the rounds, in
front of the final value. -/
theorem finalBlock_eq_repeatUp_finalTail (β : ℕ → L) (r : Fin (ϑ * (k + 1)) → L) :
    finalBlock β r = fun x =>
      Choreo.repeatUp (m := .oracle) (T := fun j => L × (Fin (ϑ * k + j) → L))
        (B := fun _ => (historySlot L k).bundle)
        (W := fun _ => Input L 1 (ϑ * (k + 1))) (p := fun _ => roundProtocol L) ϑ
        (fun j y => sumcheckRound r (ϑ * k + j) y) (finalTail β) x :=
  rfl

variable [NeZero ϑ] (β : ℕ → L)

/-- **The relation after the final value gives the relation before it**, with the decoded witness
(D18, section 7.4, item 3). If some block has a folding bad event, the relation before holds for
every witness. Otherwise the completed blocks are compliant, word `k` is compliant with `c`, and
the final claim is `s = eq̃(r, r') · c`. Extraction (`exists_closeToCommitment_of_finalConsistent`)
gives a `t` close to `w 0` with `t(r') = c`, which is the decoded witness, and `honestClaim_last`
gives `honestClaim r t r' = eq̃(r, r') · t(r') = s`. -/
theorem roundKnowledgeRel_decodeCommitment_of_finalKnowledgeRel
    (hbasis : ∀ j : Fin d, β j = β' j) (r : Fin (ϑ * (k + 1)) → L) (s : L)
    (r' : Fin (ϑ * k + ϑ) → L) (c : L) (w : Fin (k + 1) → L → L)
    (h : finalKnowledgeRel 𝔽q β' hrate r ((s, r', c), w) ()) :
    roundKnowledgeRel 𝔽q β' hrate β r k ϑ ((s, r'), w) (decodeCommitment 𝔽q β' hrate β (w 0)) := by
  rcases h with hbad | ⟨hs, hcons, hlast⟩
  · exact .inl hbad
  · obtain ⟨t, hclose, hc⟩ :=
      exists_closeToCommitment_of_finalConsistent 𝔽q β' hrate β hbasis r' w c hcons hlast
    rw [decodeCommitment_eq 𝔽q β' hrate β hbasis hclose]
    refine .inr ⟨?_, hclose, hcons⟩
    change s = honestClaim (ℓ := ϑ * (k + 1)) r t r'
    rw [honestClaim_last, foldCoeffs_lagrangeCoeffs, ← hc]
    exact hs

/-- **Round-by-round knowledge soundness of the final value** ([DP24], Construction 4.12, step 2,
line 5; D18, section 7.4, item 3). The final value `c` is round-by-round knowledge sound from
`roundKnowledgeRel β r k ϑ`, after the rounds of the last block, to `finalKnowledgeRel r`, whose
witness is `Unit`, with error `0`. The extractor decodes the input word `w 0`
(`decodeCommitment`). -/
theorem finalTail_rbrKnowledgeSoundness (hbasis : ∀ j : Fin d, β j = β' j)
    (r : Fin (ϑ * (k + 1)) → L) :
    (oracleVerifier (finalTail β (ϑ := ϑ) (k := k)))
      |>.rbrKnowledgeSoundnessOfNodes (roundKnowledgeRel 𝔽q β' hrate β r k ϑ)
        (fun _ _ => finalKnowledgeRel 𝔽q β' hrate r) ⟨uniformDraw _⟩ 0 := by
  refine RBRKnowledgeCert.oracleVerifier_rbrKnowledgeSoundnessOfNodes _ _ _ _ _ fun x => ?_
  obtain ⟨⟨s, r'⟩, w⟩ := x
  refine .ofTree <| .message (fun _ => Unit)
    (fun c _ => finalKnowledgeRel 𝔽q β' hrate r ((s, r', c), w) ())
    (fun _ _ => decodeCommitment 𝔽q β' hrate β (w 0)) ?_ fun c => .done id ?_
  · -- the relation after the final value gives the relation before it, with the decoded witness
    intro c _ h
    exact roundKnowledgeRel_decodeCommitment_of_finalKnowledgeRel 𝔽q β' hrate β hbasis r s r' c w h
  · -- an accepted transcript with a valid output gives the relation after the final value
    intro u hu
    exact ((oracleVerifier_validAcceptance_iff _ _ _ _ _).mp hu).2

end FinalValue

end Binius.BinaryBasefold.Choreo
