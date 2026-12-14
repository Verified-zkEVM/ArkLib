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
and `bindMeasuredStages` composes them. Each seam charges the preceding search and the root
program of the suffix.

The error is the largest sum of the errors `whirRbrError` along a path of `whirSpec`, and the
corollary `whir_classicalKnowledgeSoundnessWithResources_le` bounds it by `whirErrorSum`. The
state-restoration extractor uses the completed view. The Fiat–Shamir extractor obtains that
view from the verifier log and fails when a required entry is missing.

## Main definitions

* `Whir.CandidateSearch.program`, `Whir.foldLoopExtractProgram`: the measured searches.
* `Whir.levelStepMeasuredStages`, `Whir.overflowStepMeasuredStages`,
  `Whir.closeStageMeasuredStages`, `Whir.whirLevelsMeasuredStages`, `Whir.whirMeasuredStages`:
  the stage programs.
* `Whir.whirMeasuredKnowledgeStateFunction`: the measured state function of `whir`.
* `Whir.whirStraightLineExtractor`, `Whir.whirStraightLineProgram`: the straight-line extractor
  and the program that realizes it.
* `Whir.whirExtractCostBound`: the bound on the cost of the program.
* `Whir.whirSRExtractor` and `Whir.whirFiatShamirExtractor`: extractors for the plain verifier
  and its Fiat–Shamir transform.

## Main statements

* `Whir.run_whirStraightLineProgram`: the program returns `whirExtract` along the transcript.
* `Whir.whir_classicalKnowledgeSoundnessWithResources`,
  `Whir.whir_classicalKnowledgeSoundnessWithResources_le`: knowledge soundness with the measured
  extractor, with the error given by the path sums and by `whirErrorSum`.
* `Whir.whir_srKnowledgeSoundnessWith`, `Whir.whir_fiatShamir_knowledgeSoundnessWith`:
  state-restoration and Fiat–Shamir knowledge soundness for the named extractors.

## Implementation notes

* **Output witness.** The extractor reads the sent message from the transcript and ignores the
  output witness, so the state function has the output witness `Unit`. Every output witness
  decodes to `()` for free. The output relation of the verifier must imply `whirOutRel`, which in
  the deferred terminal mode asks that the final claim holds on the sent message.
* **What the budget charges.** Each candidate costs one multiply-add per coefficient, row and
  position, reads of the virtual word and equality tests for agreement and for the folded output.
  The model treats the supplied folding rule as a table with one lookup per output symbol.
  It excludes the cost of implementing that rule and the virtual word, and the cost of list
  construction and control flow. The worst case visits every candidate at each round.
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

/-! ## Candidate search -/

namespace CandidateSearch

variable {F ι : Type} {j c : ℕ}

/-- A table of field elements with one entry per position and row. -/
abbrev Table (F ι : Type) (j : ℕ) := ι → Fin (2 ^ (j + 1)) → F

/-- The input message of fold round `j`. -/
abbrev Msg (F : Type) (j c : ℕ) := Fin (2 ^ (j + 1 + c)) → F

/-- The folded message of round `j`. -/
abbrev Folded (F : Type) (j c : ℕ) := Fin (2 ^ (j + c)) → F

/-- The vector instructions of one candidate check. Each multiply-add updates all row encodings
at all positions. The agreement test compares the columns with the virtual word. The fold lookup
uses the supplied folding rule. The final comparison tests the result against the witness. -/
inductive Op (F ι : Type) (j c : ℕ)
  /-- Add a rank-one product to the accumulator. -/
  | madd (a : ι → F) (b : Fin (2 ^ (j + 1)) → F) (acc : Table F ι j)
  /-- Check whether the candidate and the virtual word agree at enough positions. -/
  | agree (t : Table F ι j)
  /-- Read the image of the candidate under the folding rule. -/
  | fold (m : Msg F j c)
  /-- Compare the folded candidate with the expected output. -/
  | equal (y : Folded F j c)

/-- The result type of each instruction. -/
def result : Op F ι j c → Type
  | .madd .. => Table F ι j
  | .agree _ => Bool
  | .fold _ => Folded F j c
  | .equal _ => Bool

/-- The interface of the measured candidate search. -/
abbrev sig (F ι : Type) (j c : ℕ) : PFunctor := ⟨Op F ι j c, result⟩

/-- Each multiply-add uses one addition and one multiplication per entry of the table. -/
def maddCost (d j : ℕ) : ArithmeticCost
  | .add | .mul => d * 2 ^ (j + 1)
  | _ => 0

/-- The agreement check reads and compares at most one virtual symbol per table entry. -/
def agreeCost (d j : ℕ) : ArithmeticCost
  | .eq | .valueRead => d * 2 ^ (j + 1)
  | _ => 0

/-- One lookup of the fold rule per output symbol. -/
def foldCost (j c : ℕ) : ArithmeticCost
  | .nodeRead => 2 ^ (j + c)
  | _ => 0

/-- At most one equality test per folded symbol. -/
def equalCost (j c : ℕ) : ArithmeticCost
  | .eq => 2 ^ (j + c)
  | _ => 0

/-- The price of each vector instruction, in scalar operations. -/
def price (d : ℕ) : Op F ι j c → ArithmeticCost
  | .madd .. => maddCost d j
  | .agree _ => agreeCost d j
  | .fold _ => foldCost j c
  | .equal _ => equalCost j c

/-- The cost of encoding, checking agreement, folding and comparing one candidate. -/
def checkCost (d j c : ℕ) : ArithmeticCost :=
  (2 ^ c : ℕ) • maddCost d j + (agreeCost d j + (foldCost j c + equalCost j c))

variable [Field F] [DecidableEq F] [Fintype ι]

/-- The semantics of each instruction for one word, threshold, fold and expected output. -/
def answer (word : Table F ι j) (A : ℕ) (fold : Msg F j c → Folded F j c)
    (w : Folded F j c) : (o : Op F ι j c) → result o
  | .madd a b acc => fun p i => acc p i + a p * b i
  | .agree t => decide (A ≤ (Finset.univ.filter fun p => t p = word p).card)
  | .fold m => fold m
  | .equal y => decide (y = w)

/-- Evaluate all row inner products, then pass the encoded table to the continuation. -/
def encode {Y : Type} : (n : ℕ) → (Fin n → ι → F) → (Fin n → Fin (2 ^ (j + 1)) → F) →
    (Table F ι j → FreeM (sig F ι j c) Y) → FreeM (sig F ι j c) Y
  | 0, _, _, k => k 0
  | n + 1, a, b, k => encode n (a ∘ Fin.castSucc) (b ∘ Fin.castSucc) fun t =>
    .liftBind (.madd (a (Fin.last n)) (b (Fin.last n)) t) k

/-- Try the candidates in order, stopping at the first one that passes both checks. -/
def search (C : EvaluableCode F c ι) :
    List (Msg F j c) → FreeM (sig F ι j c) (Msg F j c)
  | [] => .pure 0
  | m :: ms =>
    encode (2 ^ c) (fun r y => (C.colWeight y).table r) (fun r u => rows (j + 1) m u r) fun t =>
      .liftBind (.agree t) fun ok =>
      .liftBind (.fold m) fun y =>
      .liftBind (.equal y) fun hit =>
      if ok && hit then .pure m else search C ms

variable (word : Table F ι j) (A : ℕ) (fold : Msg F j c → Folded F j c) (w : Folded F j c)

/-- Run the search with the deterministic answers of the specified fold. -/
private def run {Y : Type} (p : FreeM (sig F ι j c) Y) : Y :=
  (p.liftM fun op => (pure (answer word A fold w op) : Id _)).run

/-- The accumulator contains the sum of the products for every lane. -/
private theorem run_encode {Y : Type} (n : ℕ) (a : Fin n → ι → F)
    (b : Fin n → Fin (2 ^ (j + 1)) → F) (k : Table F ι j → FreeM (sig F ι j c) Y) :
    run word A fold w (encode n a b k) =
      run word A fold w (k fun y u => ∑ r, a r y * b r u) := by
  induction n generalizing k with
  | zero =>
    rw [encode]
    simp only [Finset.univ_eq_empty, Finset.sum_empty]
    rfl
  | succ n ih =>
    rw [encode, ih]
    simp_rw [Fin.sum_univ_castSucc]
    rfl

/-- The search returns the same first candidate as the extraction function. -/
private theorem run_search (C : EvaluableCode F c ι) (ms : List (Msg F j c)) :
    run word A fold w (search C ms) =
      (ms.find? fun m => decide (A ≤ (Finset.univ.filter fun p =>
        C.interleavedWord (j + 1) m p = word p).card ∧ fold m = w)).getD 0 := by
  induction ms with
  | nil => rfl
  | cons m ms ih =>
    rw [search, run_encode, List.find?_cons, Bool.decide_and]
    change run word A fold w (if decide (A ≤ (Finset.univ.filter fun p =>
      C.interleavedWord (j + 1) m p = word p).card) && decide (fold m = w) then
        .pure m else search C ms) = _
    cases (decide (A ≤ (Finset.univ.filter fun p =>
      C.interleavedWord (j + 1) m p = word p).card) && decide (fold m = w))
    · exact ih
    · rfl

omit [DecidableEq F] [Fintype ι] in
/-- Encoding uses one multiply-add per entry and coefficient on every path. -/
private theorem charge_encode {Y : Type} (d n : ℕ) (a : Fin n → ι → F)
    (b : Fin n → Fin (2 ^ (j + 1)) → F) (k : Table F ι j → FreeM (sig F ι j c) Y)
    (B : ArithmeticCost) (hk : ∀ t (p : FreeM.Path (k t)), p.charge (price d) _ ≤ B)
    (p : FreeM.Path (encode n a b k)) :
    p.charge (price d) _ ≤ n • maddCost d j + B := by
  induction n generalizing k B with
  | zero => rw [zero_smul, zero_add]; exact hk 0 p
  | succ n ih =>
    rw [succ_nsmul, add_assoc]
    refine ih _ _ _ _ ?_ p
    rintro t ⟨u, tail⟩
    exact add_le_add le_rfl (hk u tail)

omit [DecidableEq F] [Fintype ι] in
/-- The search checks at most the whole list on every execution path. -/
private theorem charge_search (d : ℕ) (C : EvaluableCode F c ι) (ms : List (Msg F j c))
    (p : FreeM.Path (search C ms)) :
    p.charge (price d) _ ≤ ms.length • checkCost d j c := by
  induction ms with
  | nil => exact zero_le
  | cons m ms ih =>
    rw [List.length_cons, succ_nsmul', checkCost, add_assoc]
    refine charge_encode d _ _ _ _ _ ?_ p
    rintro t ⟨ok, y, hit, tail⟩
    rw [add_assoc, add_assoc]
    refine add_le_add le_rfl (add_le_add le_rfl (add_le_add le_rfl ?_))
    change Bool at ok hit
    cases ok <;> cases hit <;> first | exact ih tail | exact zero_le

omit [Field F] [DecidableEq F] in
/-- The enumeration visits one message for each ordered choice of entries. -/
private theorem messageList_length (elems : List F) (n : ℕ) :
    (messageList elems n).length = elems.length ^ n := by
  induction n with
  | zero => simp [messageList]
  | succ n ih =>
    simp [messageList, ih, List.map_const', pow_succ, Nat.mul_comm]

/-- A budgeted program for this search over all messages with entries in `elems`. -/
def program (C : EvaluableCode F c ι) (elems : List F) :
    BudgetedProgram (fun w => ((messageList elems (2 ^ (j + 1 + c))).find? fun m =>
      decide (A ≤ (Finset.univ.filter fun p =>
        C.interleavedWord (j + 1) m p = word p).card ∧ fold m = w)).getD 0) ArithmeticCost where
  program := {
    View := Folded F j c
    view := id
    Op := Op F ι j c
    spec := fun _ => result
    program := fun _ => search C (messageList elems _)
    answer := answer word A fold
    cost := price (Fintype.card ι) }
  budget := (elems.length ^ (2 ^ (j + 1 + c)) : ℕ) • checkCost (Fintype.card ι) j c
  realizes := by exact fun w => (run_search word A fold w C _).symm
  costAtMost := by
    intro v p
    exact (charge_search (Fintype.card ι) C _ p).trans_eq (by rw [messageList_length])

end CandidateSearch

/-! ## The folding loop -/

section MeasuredFold

variable {F ι : Type} [Field F] [Fintype F] [DecidableEq F] [Fintype ι] {k c : ℕ}

/-- The budget for all searches in a folding loop, from the shortest messages to the longest.
The size of the enumeration counts repeated entries in the supplied list. -/
def foldExtractCost (size d c : ℕ) : ℕ → ArithmeticCost
  | 0 => 0
  | j + 1 => foldExtractCost size d c j +
    (size ^ (2 ^ (j + 1 + c)) : ℕ) • CandidateSearch.checkCost d j c

/-- The program for a folding loop undoes the rounds in reverse order. Each round scans
the ordered message list until it finds a candidate that folds to the previous result. -/
def foldLoopExtractProgram (R : FoldingRound F ι c) (E : ProductEncoding F c ι)
    (thr : ℕ → ℕ) (dom : ι → F) (elems : List F) :
    (j : ℕ) → (x : FoldStmt R (j + c) × (wordSlot F ι k).bundle.Data) →
      (tr : OracleTranscript (foldLoopSpec R j)) →
      BudgetedProgram (foldLoopExtract R E thr dom elems j x tr) ArithmeticCost
  | 0, _, _ => BudgetedProgram.ofFun _
  | j + 1, x, tr =>
    let sp := Generic.Transcript.split (foldRoundSpec R) (fun _ => foldLoopSpec R j) tr
    let x' := (((foldRoundAt (B := (wordSlot F ι k).bundle) R j x.1).eval x.2 sp.1).2.1, x.2)
    let search := CandidateSearch.program (foldWord R dom (j + 1) x) (thr j - R.loss)
      (fun m => R.foldMessage sp.1.1 sp.1.2.2.1 (castMsg (Nat.add_right_comm j 1 c) m))
      E.toEvaluableCode elems
    search.comp (foldLoopExtractProgram R E thr dom elems j x' sp.2)

/-- Each search in the folding loop contributes its full enumeration budget. -/
theorem foldLoopExtractProgram_budget (R : FoldingRound F ι c) (E : ProductEncoding F c ι)
    (thr : ℕ → ℕ) (dom : ι → F) (elems : List F) (j : ℕ)
    (x : FoldStmt R (j + c) × (wordSlot F ι k).bundle.Data)
    (tr : OracleTranscript (foldLoopSpec R j)) :
    (foldLoopExtractProgram R E thr dom elems j x tr).budget =
      foldExtractCost elems.length (Fintype.card ι) c j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [foldLoopExtractProgram, foldExtractCost]
    simp only [BudgetedProgram.comp, ih]
    rfl

end MeasuredFold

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
    (hsec : LevelSecurity L P) (elems : List F) (helems : ∀ a, a ∈ elems) :
    MeasuredStages (levelStepKnowledgeStateFunction L P hsec elems helems) ArithmeticCost :=
  badEventsMeasuredStages (levelStep L) _ _ (levelBadEvents L P) (levelExtract L P elems)
    (fun x tr w hchk hout => levelStep_knowledgeTerminal L P hsec elems helems x tr w hchk hout)
    (levelExtractProgram L P elems)

/-- Only the leaf of a level charges for the folding loop. -/
theorem budgetAtMost_levelStepMeasuredStages (L : LevelSpec F k k' C₀ C')
    (P : LevelBounds L Ain Aout) (hsec : LevelSecurity L P) (elems : List F)
    (helems : ∀ a, a ∈ elems) :
    (levelStepMeasuredStages L P hsec elems helems).BudgetAtMost 0 0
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
  let sp := Generic.Transcript.split (foldLoopSpec L.R k) _ tr.2
  (BudgetedProgram.ofFun L.trim).comp
    ((foldLoopExtractProgram L.R L.E P.thr L.E.dom elems k
      (⟨L.initial x.1 tr.1, []⟩, x.2) sp.1).contramap fun w => L.rejoin w sp.2.2.1)

/-- The stage programs of an overflow level run the search at the leaf. -/
def overflowStepMeasuredStages (L : OverflowSpec F k k' ℓ C C') (P : OverflowBounds L Ain Aout)
    (hsec : OverflowSecurity L P) (elems : List F) (helems : ∀ a, a ∈ elems) :
    MeasuredStages (overflowStepKnowledgeStateFunction L P hsec elems helems) ArithmeticCost :=
  badEventsMeasuredStages (overflowStep L) _ _ (overflowBadEvents L P) (overflowExtract L P elems)
    (overflowStep_knowledgeTerminal L P hsec elems helems)
    (overflowExtractProgram L P elems)

/-- Only the leaf of an overflow level charges for the folding loop. -/
theorem budgetAtMost_overflowStepMeasuredStages (L : OverflowSpec F k k' ℓ C C')
    (P : OverflowBounds L Ain Aout) (hsec : OverflowSecurity L P) (elems : List F)
    (helems : ∀ a, a ∈ elems) :
    (overflowStepMeasuredStages L P hsec elems helems).BudgetAtMost 0 0
      (foldExtractCost elems.length (Fintype.card ι) L.p k) :=
  budgetAtMost_badEventsMeasuredStages (overflowStep L) _ _ _ _ _ (overflowExtractProgram L P elems)
    fun _ _ => by
      simp only [overflowExtractProgram, BudgetedProgram.comp, BudgetedProgram.ofFun,
        BudgetedProgram.contramap, foldLoopExtractProgram_budget, add_zero, le_refl]

/-- The closing search starts from the message sent after the last folding loop. -/
def closeExtractProgram (S : CloseSpec F k C) (P : CloseBounds S A) (elems : List F)
    (x : LinearClaim F (k + n) × (wordSlot F ι k).bundle.Data)
    (tr : OracleTranscript (closeSpec S)) :
    BudgetedProgram (closeExtract S P elems x tr) ArithmeticCost :=
  let sp := Generic.Transcript.split (foldLoopSpec S.R k) _ tr
  let msg : Fin (2 ^ n) → F := (Generic.Transcript.split (finalMessageSpec F n) _ sp.2).1.1
  (foldLoopExtractProgram S.R P.E P.thr S.dom elems k (⟨x.1, []⟩, x.2) sp.1).contramap
    fun _ : Unit => msg

/-- The stage programs of closing run the final search at the leaf. -/
def closeStageMeasuredStages (S : CloseSpec F k C) (P : CloseBounds S A)
    (hsec : CloseSecurity S P) (elems : List F) (helems : ∀ a, a ∈ elems) :
    MeasuredStages (closeStageKnowledgeStateFunction S P hsec elems helems) ArithmeticCost :=
  badEventsMeasuredStages (closeStage S) _ _ (closeBadEvents S P) (closeExtract S P elems)
    (fun x tr w hchk hout => closeStage_knowledgeTerminal S P hsec elems helems x tr w hchk hout)
    (closeExtractProgram S P elems)

/-- The closing leaf charges for the final folding loop. -/
theorem budgetAtMost_closeStageMeasuredStages (S : CloseSpec F k C) (P : CloseBounds S A)
    (hsec : CloseSecurity S P) (elems : List F) (helems : ∀ a, a ∈ elems) :
    (closeStageMeasuredStages S P hsec elems helems).BudgetAtMost 0 0
      (foldExtractCost elems.length (Fintype.card ι) n k) :=
  budgetAtMost_badEventsMeasuredStages (closeStage S) _ _ _ _ _ (closeExtractProgram S P elems)
    fun _ _ => (foldLoopExtractProgram_budget _ _ _ _ _ _ _ _).le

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
    (Ls : Levels F D k C Df kf Cf) → (Ain : ℕ) → (Ps : Ls.Bounds Ain) → (hs : Ls.Secure Ain Ps) →
      { S : MeasuredStages (whirLevelsKnowledgeStateFunction elems helems Ls Ain Ps hs)
          ArithmeticCost // S.BudgetAtMost (whirLevelsCost elems.length Ls)
          (whirLevelsCost elems.length Ls) 0 }
  | .nil C, Ain, _, _ =>
    ⟨badEventsMeasuredStages (whirLevels (.nil C)) (wordRel C k Ain) (wordRel C k Ain)
        (fun _ => .done) (fun _ _ w => w) (fun _ _ _ _ hout => Or.inl hout)
        fun _ _ => BudgetedProgram.ofFun _,
      budgetAtMost_badEventsMeasuredStages _ _ _ _ _ _ (fun _ _ => BudgetedProgram.ofFun _)
        fun _ _ => le_rfl⟩
  | .cons L rest, _, Ps, hs =>
    let S₂ := whirLevelsMeasuredStages elems helems rest Ps.1 Ps.2.2 hs.2
    let h₁ := budgetAtMost_levelStepMeasuredStages L Ps.2.1 hs.1 elems helems
    let hs' := OracleVerifier.AppendSeamAtMost.of_budgetAtMost (oracleAccepts (levelStep L))
      h₁ (fun _ => S₂.2)
    ⟨bindMeasuredStages (levelStep L) (whirLevels rest)
        (levelStepMeasuredStages L Ps.2.1 hs.1 elems helems) S₂.1 _ hs',
      (budgetAtMost_bindMeasuredStages (levelStep L) (whirLevels rest) (hseam := hs') h₁ S₂.2
        (add_zero _).le le_self_add).mono (add_zero _).le le_rfl le_rfl⟩
  | .overflow L rest, _, Ps, hs =>
    let S₂ := whirLevelsMeasuredStages elems helems rest Ps.1 Ps.2.2 hs.2
    let h₁ := budgetAtMost_overflowStepMeasuredStages L Ps.2.1 hs.1 elems helems
    let hs' := OracleVerifier.AppendSeamAtMost.of_budgetAtMost (oracleAccepts (overflowStep L))
      h₁ (fun _ => S₂.2)
    ⟨bindMeasuredStages (overflowStep L) (whirLevels rest)
        (overflowStepMeasuredStages L Ps.2.1 hs.1 elems helems) S₂.1 _ hs',
      (budgetAtMost_bindMeasuredStages (overflowStep L) (whirLevels rest) (hseam := hs') h₁ S₂.2
        (add_zero _).le le_self_add).mono (add_zero _).le le_rfl le_rfl⟩

variable {D : FinDomain} {k n : ℕ} {C : EvaluableCode F n D.carrier} {A : ℕ}

/-- **The stage programs of WHIR**: the stages of the levels and of the closing stage, composed
with `bindMeasuredStages` at the free seam. -/
def whirMeasuredStages (W : WhirSpec F D k C) (P : WhirBounds W A) (hsec : WhirSecurity W P)
    (elems : List F) (helems : ∀ a, a ∈ elems) :
    MeasuredStages (whirKnowledgeStateFunction W P hsec elems helems) ArithmeticCost :=
  bindMeasuredStages (whirLevels W.levels) (closeStage W.close)
    (whirLevelsMeasuredStages elems helems W.levels A P.levels hsec.levels).1
    (closeStageMeasuredStages W.close P.close hsec.close elems helems) _
    (OracleVerifier.AppendSeamAtMost.of_budgetAtMost (oracleAccepts (whirLevels W.levels))
      (whirLevelsMeasuredStages elems helems W.levels A P.levels hsec.levels).2
      (fun _ => budgetAtMost_closeStageMeasuredStages W.close P.close hsec.close elems helems))

/-- Each root or step charges at most the sum of all level searches. The leaf charges for
the closing search. The bound allows every search to examine its entire candidate list. -/
def whirExtractCostBound (W : WhirSpec F D k C) (elems : List F)
    (tr : OracleTranscript (whirSpec W)) : ArithmeticCost :=
  foldExtractCost elems.length (Fintype.card W.Df.carrier) W.nf W.kf +
    (completeSpine oracleRoles tr).length • whirLevelsCost elems.length W.levels +
    whirLevelsCost elems.length W.levels

/-- The stage bounds separate the searches of the telescope and the closing search. -/
theorem budgetAtMost_whirMeasuredStages (W : WhirSpec F D k C) (P : WhirBounds W A)
    (hsec : WhirSecurity W P) (elems : List F) (helems : ∀ a, a ∈ elems) :
    (whirMeasuredStages W P hsec elems helems).BudgetAtMost
      (whirLevelsCost elems.length W.levels) (whirLevelsCost elems.length W.levels)
      (foldExtractCost elems.length (Fintype.card W.Df.carrier) W.nf W.kf) :=
  (budgetAtMost_bindMeasuredStages (whirLevels W.levels) (closeStage W.close)
    (hseam := OracleVerifier.AppendSeamAtMost.of_budgetAtMost (oracleAccepts (whirLevels W.levels))
      (whirLevelsMeasuredStages elems helems W.levels A P.levels hsec.levels).2
      (fun _ => budgetAtMost_closeStageMeasuredStages W.close P.close hsec.close elems helems))
    (whirLevelsMeasuredStages elems helems W.levels A P.levels hsec.levels).2
    (budgetAtMost_closeStageMeasuredStages W.close P.close hsec.close elems helems)
    (by simp) zero_le).mono (by simp) le_rfl le_rfl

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
      (whirStraightLineExtractor W P hsec elems helems)
      (⨆ path : FreeM.Path (whirSpec W),
        ∑ c ∈ challengeNodesOn oracleRoles (whirSpec W) path, whirRbrError W P c)
      (whirStraightLineProgram W P hsec elems helems)
      (fun _ tr => whirExtractCostBound W elems tr) :=
  (OracleVerifier.classicalKnowledgeSoundnessWithResources_of_rbrKnowledgeSoundness
    (V := oracleVerifier (whir W)) (inputRelation := {z | whirInRel C k A z.1 z.2})
    (outputRelation := outputRelation)
    (relOut := fun _ _ t w => whirOutRel W.close.terminalMode t w)
    (whirMeasuredKnowledgeStateFunction W P hsec elems helems)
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
      (whirStraightLineExtractor W P hsec elems helems)
      (whirErrorSum W P)
      (whirStraightLineProgram W P hsec elems helems)
      (fun _ tr => whirExtractCostBound W elems tr) :=
  have h := whir_classicalKnowledgeSoundnessWithResources W P hsec elems helems
    outputRelation houtRel dec
  ⟨AdversaryModel.knowledgeSoundnessWith_mono h.1 (iSup_le (whirRbrError_sum_le W P)), h.2⟩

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

variable (W : WhirSpec F D k C) (P : WhirBounds W A) (hsec : WhirSecurity W P)
  (elems : List F) (helems : ∀ a, a ∈ elems) (world : StatefulOracle unifSpec whirAmbient)
  [Nonempty world.State]

/-- Plain acceptance either gives a correct WHIR preimage or encounters a bad challenge. -/
theorem whirPlain_terminal (x : ExtractInput F D k n)
    (tr : Transcript (whirSpec W).toPlain) (w : Unit)
    (h : (oracleVerifier (whir W)).toPlain.validAcceptance world.impl x tr
      {out | whirOutRel W.close.terminalMode out w}) :
    whirInRel C k A x (whirExtract W P elems x ((whirSpec W).ofPlainTranscript tr) w) ∨
      (plainBad (whirKnowledgeStateFunction W P hsec elems helems) x).Occurs tr := by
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
    (hsec : WhirSecurity W P) (elems : List F) (helems : ∀ a, a ∈ elems)
    (world : StatefulOracle unifSpec whirAmbient) [Nonempty world.State] :
    KnowledgeStateFunction plainRoles (whirSpec W).toPlain (ExtractInput F D k n) (fun _ _ => Unit)
      (fun _ => Fin (2 ^ (k + n)) → F) (whirInRel C k A)
      (fun x tr w => (oracleVerifier (whir W)).toPlain.validAcceptance world.impl x tr
        {out | whirOutRel W.close.terminalMode out w}) :=
  KnowledgeStateFunction.ofBadEvents (whirInRel C k A) _
    (plainBad (whirKnowledgeStateFunction W P hsec elems helems))
    (fun x tr => whirExtract W P elems x ((whirSpec W).ofPlainTranscript tr))
    (whirPlain_terminal W P hsec elems helems world)

/-- The plain knowledge state function returns the WHIR extractor on the oracle transcript. -/
theorem whirPlainKnowledgeStateFunction_extractAlong (x : ExtractInput F D k n)
    (tr : Transcript (whirSpec W).toPlain) (w : Unit) :
    (whirPlainKnowledgeStateFunction W P hsec elems helems world).extractAlong x tr w =
      some (whirExtract W P elems x ((whirSpec W).ofPlainTranscript tr) w) := by
  let K := whirPlainKnowledgeStateFunction W P hsec elems helems world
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
    [∀ c, SampleableType (challengeSpec plainRoles (whirSpec W).toPlain c)] :
    (whirPlainKnowledgeStateFunction W P hsec elems helems world).LocallyBoundedOfNodes
      (challengeQueryImpl plainRoles (whirSpec W).toPlain) (fun c => whirRbrError W P c.erase) := by
  have hb : (whirPlainKnowledgeStateFunction W P hsec elems helems world).LocallyBoundedOfNodes
      ((whirSpec W).plainDrawImpl ⟨uniformDraw (whirSpec W)⟩) (fun c => whirRbrError W P c.erase) :=
    KnowledgeStateFunction.locallyBoundedOfNodes_ofBadEvents _ _ _ _
      (fun x => plainBad_bounded _ x _ _ (whirKnowledgeStateFunction_locallyBounded
        W P hsec elems helems x)) (whirPlain_terminal W P hsec elems helems world)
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
def whirSRExtractor (W : WhirSpec F D k C) (P : WhirBounds W A) (hsec : WhirSecurity W P)
    (elems : List F) (helems : ∀ a, a ∈ elems) (world : StatefulOracle unifSpec whirAmbient)
    [Nonempty world.State]
    {Payload : ExtractInput F D k n → FreeM.Path (whirSpec W).toPlain → Type} :
    SRExtractor whirAmbient (ExtractInput F D k n) (whirSpec W).toPlain
      (Fin (2 ^ (k + n)) → F) Payload :=
  (whirPlainKnowledgeStateFunction W P hsec elems helems world).srExtractor fun _ _ _ => some ()

/-- With any logs, the state-restoration extractor returns the WHIR preimage of the view. -/
theorem run_whirSRExtractor (x : ExtractInput F D k n) (path : FreeM.Path (whirSpec W).toPlain)
    (view : TranscriptAt plainRoles (whirSpec W).toPlain path) (out : Payload x path)
    (proverLog : QueryLog (whirAmbient +
      keyedChallengeSpec (ExtractInput F D k n) (whirSpec W).toPlain))
    (verifyLog : QueryLog whirAmbient) :
    ((whirSRExtractor W P hsec elems helems world (Payload := Payload)).extract
      x path view out proverLog verifyLog).run =
      pure (some (whirExtract W P elems x ((whirSpec W).ofPlainTranscript view.1) ())) :=
  congrArg pure (whirPlainKnowledgeStateFunction_extractAlong W P hsec elems helems world x
    view.1 ())

variable {WitOut : Transcript (ProtocolSpec.narg (FreeM.Path (whirSpec W).toPlain)) → Type}

/-- The Fiat–Shamir extractor reconstructs the completed view from the verifier log. -/
def whirFiatShamirExtractor (W : WhirSpec F D k C) (P : WhirBounds W A)
    (hsec : WhirSecurity W P) (elems : List F) (helems : ∀ a, a ∈ elems)
    (world : StatefulOracle unifSpec whirAmbient) [Nonempty world.State]
    [DecidableEq (ExtractInput F D k n)]
    [DecidableEq (ChallengeNode plainRoles (whirSpec W).toPlain)]
    {WitOut : Transcript (ProtocolSpec.narg (FreeM.Path (whirSpec W).toPlain)) → Type} :
    Extractor.StraightLine (whirAmbient +
      keyedChallengeSpec (ExtractInput F D k n) (whirSpec W).toPlain)
      (ProtocolSpec.narg (FreeM.Path (whirSpec W).toPlain)) (ExtractInput F D k n)
      (Fin (2 ^ (k + n)) → F) WitOut :=
  (whirSRExtractor W P hsec elems helems world
    (Payload := fun _ path => WitOut ⟨path, ()⟩)).toNARG

/-- A complete verifier log gives the WHIR preimage of the reconstructed view. -/
theorem run_whirFiatShamirExtractor
    [DecidableEq (ExtractInput F D k n)]
    [DecidableEq (ChallengeNode plainRoles (whirSpec W).toPlain)]
    (x : ExtractInput F D k n) (path : FreeM.Path (whirSpec W).toPlain)
    (view : TranscriptAt plainRoles (whirSpec W).toPlain path) (out : WitOut ⟨path, ()⟩)
    (proverLog verifyLog : QueryLog (whirAmbient +
      keyedChallengeSpec (ExtractInput F D k n) (whirSpec W).toPlain))
    (h : completeFromLog x path verifyLog = some view) :
    (whirFiatShamirExtractor W P hsec elems helems world (WitOut := WitOut)
      x ⟨path, ()⟩ out proverLog verifyLog).run =
      pure (some (whirExtract W P elems x ((whirSpec W).ofPlainTranscript view.1) ())) := by
  simp only [whirFiatShamirExtractor, SRExtractor.toNARG, h]
  exact run_whirSRExtractor W P hsec elems helems world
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
    whirFiatShamirExtractor W P hsec elems helems world (WitOut := WitOut)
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
    (P : WhirBounds W A) (hsec : WhirSecurity W P)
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
    (hε : ∀ c, whirRbrError W P c ≤ e)
    (hcount : ∀ path, (challengeNodesOn oracleRoles (whirSpec W) path).card ≤ m) :
    (oracleVerifier (whir W)).toPlain.srKnowledgeSoundnessWith (Out := Payload) world counts
      {z | whirInRel C k A z.1 z.2} outputRelation statement witness readWitness
      (whirSRExtractor W P hsec elems helems world) Q
      ((Q + m : ℕ) * e) := by
  have hs := Verifier.srKnowledgeSoundnessWith_of_rbrKnowledgeSoundness
    (V := (oracleVerifier (whir W)).toPlain) (world := world)
    (inputRelation := {z | whirInRel C k A z.1 z.2}) (outputRelation := outputRelation)
    (relOut := fun _ _ t w => whirOutRel W.close.terminalMode t w)
    (statement := statement) (witness := witness) (readWitness := readWitness)
    (whirPlainKnowledgeStateFunction W P hsec elems helems world)
    (whirPlainKnowledgeStateFunction_locallyBounded W P hsec elems helems world)
    (fun _ _ _ => some ()) (fun _ _ t w _ hz => ⟨(), rfl, houtRel (t, w) hz⟩) hcounts Q
  exact (oracleVerifier (whir W)).toPlain.srKnowledgeSoundnessWith_mono world counts hs le_rfl
    (srError_le_uniform (fun c => hε c.erase) fun path =>
      (OracleProtocolSpec.card_challengeNodesOn_pathOfPlain (whirSpec W) path).trans_le (hcount _))

/-- State-restoration knowledge soundness of WHIR with a uniform node bound. -/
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
  ⟨_, whir_srKnowledgeSoundnessWith W P hsec Finset.univ.toList (by simp) houtRel world Q
    hcounts hε hcount⟩

/-- The same Fiat–Shamir extractor works at every query budget `Q`. -/
theorem whir_fiatShamir_knowledgeSoundnessWith (W : WhirSpec F D k C)
    [HasUniformChallenges (whirSpec W)]
    [∀ c, SampleableType (challengeSpec plainRoles (whirSpec W).toPlain c)]
    [DecidableEq (ChallengeNode plainRoles (whirSpec W).toPlain)]
    [DecidableEq (LinearClaim F (k + n) × (wordSlot F D.carrier k).bundle.Data)]
    (P : WhirBounds W A) (hsec : WhirSecurity W P)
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
    (hε : ∀ c, whirRbrError W P c ≤ e)
    (hcount : ∀ path, (challengeNodesOn oracleRoles (whirSpec W) path).card ≤ m) :
    ∀ Q, NARG.Verifier.knowledgeSoundnessWith
      (oracleVerifier (whir W)).toPlain.fiatShamir
      (world.prod (.cached _)) counts {z | whirInRel C k A z.1 z.2} outputRelation Q dec
      (whirFiatShamirExtractor W P hsec elems helems world) ((Q + m : ℕ) * e) := by
  intro Q
  apply ((oracleVerifier (whir W)).toPlain.fiatShamir_knowledgeSoundness_iff_sr world counts Q
    {z | whirInRel C k A z.1 z.2} dec _ _).mpr
  rw [whirFiatShamirExtractor, SRExtractor.toSR_toNARG]
  exact whir_srKnowledgeSoundnessWith W P hsec elems helems houtRel world Q hcounts hε hcount

/-- Fiat–Shamir knowledge soundness of WHIR with a uniform node bound. -/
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
  ⟨_, whir_fiatShamir_knowledgeSoundnessWith W P hsec Finset.univ.toList (by simp) houtRel
    world dec hcounts hε hcount⟩

end Transfers

end Composed

end Whir
