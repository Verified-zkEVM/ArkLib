/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
import ArkLibTest.ProofSystem.Whir.Protocol
import ArkLib.ProofSystem.Whir.FoldingRound.Affine

/-!
# An affine closing fold with a nonzero high coefficient

Tests of `ArkLib.ProofSystem.Whir.Protocol.Close` and
`ArkLib.ProofSystem.Whir.Protocol.CloseSecurity`. The last fold maps the even row `X`
and odd row `0` to `X²`. A read at one detects a change to the high coefficient.

This example tests completeness and honest recovery. It cannot satisfy the `SupportedLift`
premise of `CloseSecurity`. For the even row zero and odd row `X²`, every challenge gives
`X²` and the usual affine exceptional predicate allows both witnesses. No two-coefficient
odd row agrees at five of the six points. The test below proves this obstruction.

## References

* `ArkLib.ProofSystem.Whir.FoldingRound.Affine` supplies the folding rule.
-/

namespace WhirProtocolTest.AffineClose

open Whir Interactive Interactive.Choreo

private instance : Fact (Nat.Prime 17) := ⟨by decide⟩

/-- Each committed row has two coefficients. The closing stage sends three after the fold. -/
abbrev stage : CloseSpec F17 1 C1 where
  p := 2
  width := by decide
  ℓ := 1
  size := by decide
  R := FoldingRound.affine F17 (Fin 6) 2 (MulX.monomial F17 2)
  excess := by decide
  work := C2
  compatible := extendZero_monomial (by decide) dom17
  dom := dom17
  PosChal := Fin 3 → Fin 6
  sampler := pos17
  order := order17
  checkMode := .direct
  terminalMode := .direct

/-- Working rows have room for the affine shift even with full committed rows. -/
theorem complete : CloseComplete stage 2 where
  encoding := ⟨ProductEncoding.monomial dom17 2, rfl, rfl,
    FoldingRound.affine_complete _ _ (MulX.monomial_spec dom17)⟩
  headroom := by decide
  arity _ := trivial

/-- The committed rows are the polynomials `X` and `0`. -/
def message : Fin (2 ^ (1 + 1)) → F17 := ![0, 0, 1, 0]

/-- The oracle encodes only the two original entries per row. -/
def word : (wordSlot F17 D6.carrier 1).bundle.Data := C1.interleavedWord 1 message

/-- The working fold with challenge `(0, 1)` multiplies the even polynomial by `X`. -/
def folded : Fin (2 ^ 2) → F17 :=
  stage.R.foldMessage (j := 0) ⟨⟩ (0, 1) (stage.pad message)

/-- Keep the round message and challenges fixed and vary only the last coefficient. -/
def transcript (high : F17) : OracleTranscript (closeSpec stage) :=
  let msg := stage.R.honestMsg (j := 0) ⟨⟩ (stage.initial .zero).weight (stage.pad message)
  ⟨⟨⟩, msg, (0, 1), ![folded 0, folded 1, high], (fun _ => 0), ⟨⟩⟩

/-- The verifier checks the working polynomial before returning the low coefficients. -/
def accepts (high : F17) : Bool :=
  ((closeStage stage .zero).eval word (transcript high)).1.all (·.holds)

/-- info: ([0, 0, 1, 0], true, false) -/
#guard_msgs in
#eval (List.ofFn folded, accepts (folded 2), accepts 0)

-- The correction uses exactly the transmitted high entry, even when the working width is larger.
example (wire : Fin 3 → F17) (cl : LinearClaim F17 2) :
    ((closeLow stage (cl, wire)).eval word ⟨⟩).2.1.1 =
      cl.correct stage.size (highPart wire) := rfl

-- Coordinate two is on the wire. Coordinate three is restored to zero.
/-- info: (4, 7) -/
#guard_msgs in
#eval
  let corrected := fun i : Fin 4 =>
    let cl : LinearClaim F17 2 := ⟨EvaluableWeight.coordinate i, 7⟩
    ((closeLow stage (cl, ![0, 0, 3])).eval word ⟨⟩).2.1.1.value
  (corrected 2, corrected 3)

/-- Parameters for recovering the committed rows from the transmitted coefficients. -/
def bounds : CloseBounds stage 5 where
  E := ProductEncoding.monomial dom17 2
  estimates := ⟨3, fun _ => 1⟩

/-- info: [0, 0, 1, 0] -/
#guard_msgs in
#eval List.ofFn (closeExtract stage 5 bounds.E (.zero, word) (transcript (folded 2)) ())

/-! ## The deployed affine fold does not enforce the committed row support -/

open Finset ReedSolomon Polynomial

/-- An unsupported odd row with a zero even row. -/
private def badRows : Fin (2 ^ (0 + 1)) → Fin 6 → F17 :=
  Fin.interleave (fun _ : Fin (2 ^ 0) => fun _ => 0) (fun _ i => dom17 i ^ 2)

/-- The oracle gives both row values at each point. -/
private def badWord (i : Fin 6) (r : Fin (2 ^ 1)) : F17 := badRows r i

/-- The verifier sees a zero round message followed by the quadratic polynomial. -/
private def acceptsQuadratic (a b : F17) (i : Fin 6) : Bool :=
  let t : OracleTranscript (closeSpec stage) :=
    ⟨⟨⟩, ⟨0, 0, 0, 0⟩, (a, b), ![0, 0, 1], (fun _ => i), ⟨⟩⟩
  ((closeStage stage .zero).eval badWord t).1.all (·.holds)

/-- Both components of the challenge range over all residues. -/
private def challenges : List F17 := (List.range 17).map fun i : ℕ => (i : F17)

example (a : F17) : a ∈ challenges := by
  exact List.mem_map.mpr ⟨a.val, List.mem_range.mpr a.val_lt, ZMod.natCast_zmod_val a⟩

-- Every challenge pair and every constant position draw passes the closing checks.
/-- info: 1734 -/
#guard_msgs in
#eval (challenges.flatMap fun a => challenges.flatMap fun b =>
  (List.finRange 6).filter (acceptsQuadratic a b)).length

/-- Every challenge has an ordinary affine witness with zero loss. -/
private theorem not_exceptional (ch : F17 × F17) :
    ¬ stage.R.exceptional dom17 3 6 badRows (⟨⟩, ch) := by
  change ¬ ∃ P, IsInterleavedAffineExceptional dom17 (Fin.odds badRows) (Fin.evens badRows)
    3 6 1 ch.1 ch.2 P
  rw [badRows, Fin.odds_interleave, Fin.evens_interleave]
  rintro ⟨P, hP, _, h⟩
  apply h P 0 hP
    (fun _ => by simp only [Pi.zero_apply, degree_zero]; exact WithBot.bot_lt_coe _)
  refine ⟨fun _ => by simp, ?_⟩
  have he : interleavedAgreementLoss dom17 (fun _ => fun i => dom17 i ^ 2)
      (fun _ => fun _ => 0) ch.1 ch.2 P P 0 = ∅ := by
    ext i
    simp only [mem_interleavedAgreementLoss, mem_interleavedAgreementSet, notMem_empty,
      iff_false]
    rintro ⟨hi, r, hr⟩
    simp [hi r] at hr
  erw [he]
  decide

/-- A linear polynomial cannot agree with the odd row on even three points. -/
private theorem few_agreements (m : Fin (2 ^ (1 + 1)) → F17)
    (S : Finset (Fin 6)) (agree : ∀ i ∈ S, C1.interleavedWord 1 m i = badWord i) :
    S.card < 3 := by
  obtain ⟨P, hd, he⟩ := mem_code_iff_eval.mp
    ((ProductEncoding.monomial dom17 1).interleavedWord_mem_code 1 m 1)
  by_contra! h
  have hc : ((3 : ℕ) : WithBot ℕ) ≤ S.card := by exact_mod_cast h
  have hp : P = X ^ 2 := by
    refine eq_of_degrees_lt_of_eval_index_eq S dom17.injective.injOn
      (hd.trans_le (le_trans (by norm_num) hc)) (lt_of_lt_of_le (by norm_num) hc) ?_
    intro i hi
    rw [eval_pow, eval_X]
    exact (he i).trans (congrFun (agree i hi) 1)
  rw [hp] at hd
  norm_num at hd

/-- The candidate relation is equivalent to agreement on a set meeting the threshold. -/
private theorem candidate_iff {F ι : Type} [Field F] [Fintype F] [DecidableEq F] [Fintype ι]
    {k c A : ℕ} {C : EvaluableCode F c ι} {m : Fin (2 ^ (k + c)) → F}
    {f : ι → Fin (2 ^ k) → F} :
    m ∈ candidates C k A f ↔
      ∃ S : Finset ι, A ≤ S.card ∧ ∀ i ∈ S, C.interleavedWord k m i = f i := by
  rw [mem_candidates]
  constructor
  · intro h
    exact ⟨_, h, fun _ hi => (mem_filter.mp hi).2⟩
  · rintro ⟨S, h, ha⟩
    exact h.trans (card_le_card fun i hi => mem_filter.mpr ⟨mem_univ _, ha i hi⟩)

/-- Regardless of the challenge, the folded quadratic has no supported preimage. -/
private theorem no_preimage (ch : F17 × F17) :
    ¬ stage.R.HasSupportedPreimages bounds.E 0 6 2 3 badWord ⟨⟩ ch := by
  let w : Fin (2 ^ (0 + 2)) → F17 := ofRows 0 fun _ => ![0, 0, 1, 0]
  have hw : RowsSupportLT 0 3 w := by
    intro u i hi
    rw [show rows 0 w = _ from rows_ofRows _ _]
    have h : i = 3 := by apply Fin.ext; change i.val = 3; omega
    subst i
    rfl
  have hfold (i : Fin 6) : C2.interleavedWord 0 w i =
      stage.R.foldColumn (j := 0) ⟨⟩ ch (dom17 i) (badWord i) := by
    funext u
    have hu : u = 0 := Fin.ext (by omega)
    subst u
    change (ProductEncoding.monomial dom17 2).toEvaluableCode.enc (rows 0 w 0) i =
      dom17 i ^ 2 + (ch.1 + ch.2 * dom17 i) * (0 + 0 * dom17 i ^ 2)
    rw [show rows 0 w = _ from rows_ofRows _ _, ProductEncoding.monomial_enc_apply]
    simp [Fin.sum_univ_four]
  intro h
  obtain ⟨m, hm, hs, _⟩ := h w (by
    rw [candidate_iff]
    exact ⟨univ, by decide, fun i _ => hfold i⟩) hw
  have hm' : stage.pad (stage.trim m) = m := extendZero_rows_restrict stage.width 1 m hs
  have he := extendZero_interleavedWord C1 C2 stage.compatible 1 (stage.trim m)
  change C2.interleavedWord 1 (stage.pad (stage.trim m)) = _ at he
  rw [hm'] at he
  erw [candidate_iff] at hm
  obtain ⟨S, hS, ha⟩ := hm
  refine (not_le.mpr (few_agreements (stage.trim m) S ?_))
    (le_trans (by decide : 3 ≤ 5) hS)
  rw [← he]
  exact ha

/-- The six-point direct closing fixture cannot provide the required supported lift. -/
theorem not_supportedLift :
    ¬ stage.R.SupportedLift bounds.E 0 bounds.estimates.d (bounds.thr 0)
      (stage.support 1) (stage.support 0) := by
  intro h
  exact no_preimage (0, 0) (h badWord ⟨⟩ (0, 0) (not_exceptional _))

/--
info: 'WhirProtocolTest.AffineClose.not_supportedLift' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms not_supportedLift

/--
info: 'Whir.encoding_extend_self' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Whir.encoding_extend_self

/--
info: 'Whir.CloseSpec.initial_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Whir.CloseSpec.initial_iff

/--
info: 'Whir.CloseSpec.correct_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Whir.CloseSpec.correct_iff

/--
info: 'Whir.close_trim_word' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Whir.close_trim_word

/--
info: 'Whir.closeSuffixKnowledgeStateFunction_extractAlong' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Whir.closeSuffixKnowledgeStateFunction_extractAlong

/--
info: 'WhirProtocolTest.AffineClose.complete' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms WhirProtocolTest.AffineClose.complete

/--
info: 'Whir.extendZero_last' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Whir.extendZero_last

/--
info: 'Whir.extendZero_rows_restrict' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Whir.extendZero_rows_restrict

end WhirProtocolTest.AffineClose
