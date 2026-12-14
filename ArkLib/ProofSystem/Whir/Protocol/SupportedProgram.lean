/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import ArkLib.Interactive.Choreo.Extraction
public import ArkLib.Interactive.Choreo.MeasuredKnowledge
public import ArkLib.ProofSystem.Whir.Protocol.SupportedFold
public import ArkLib.ToCompPoly.Univariate.Primitive

/-!
# Measured WHIR fold searches

A fold extractor tests candidate messages by encoding, comparing against the virtual word,
and checking the folded message. The supported variant enumerates only messages within the
specified width of each row. Both use the same upper bound on the number of candidates.

## Main definitions

* `Whir.CandidateSearch.program` and `Whir.CandidateSearch.supportedProgram` measure one search.
* `Whir.foldLoopExtractProgram` and `Whir.supportedLoopExtractProgram` compose the searches.

## Main statements

* `Whir.foldLoopExtractProgram_budget` and `Whir.supportedLoopExtractProgram_budget` give
  the cost of searching all rounds.

## References

* [Arnon, G., Chiesa, A., Fenzi, G., and Yogev, E., *WHIR: Reed–Solomon Proximity Testing
    with Super-Fast Verification*][ACFY24]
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

/-- The supported search uses at most the full enumeration budget. -/
def supportedProgram (C : EvaluableCode F c ι) (elems : List F) (D : ℕ) :
    BudgetedProgram (fun w => ((supportedMessages elems (j + 1) c D).find? fun m =>
      decide (A ≤ (Finset.univ.filter fun p =>
        C.interleavedWord (j + 1) m p = word p).card ∧ fold m = w)).getD 0) ArithmeticCost where
  program := {
    View := Folded F j c
    view := id
    Op := Op F ι j c
    spec := fun _ => result
    program := fun _ => search C (supportedMessages elems (j + 1) c D)
    answer := answer word A fold
    cost := price (Fintype.card ι) }
  budget := (elems.length ^ (2 ^ (j + 1 + c)) : ℕ) • checkCost (Fintype.card ι) j c
  realizes := by exact fun w => (run_search word A fold w C _).symm
  costAtMost := by
    intro v p
    refine (charge_search (Fintype.card ι) C _ p).trans (nsmul_le_nsmul_left zero_le ?_)
    cases elems with
    | nil => exact Nat.zero_le _
    | cons a l =>
      simp only [supportedMessages, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte,
        List.length_map, messageList_length]
      apply Nat.pow_le_pow_right (by simp)
      rw [pow_add 2 (j + 1) c]
      exact Nat.mul_le_mul_left _ (min_le_right _ _)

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

/-- The measured program for supported extraction enumerates only the unpadded entries. -/
def supportedLoopExtractProgram (R : FoldingRound F ι c) (E : ProductEncoding F c ι)
    (thr : ℕ → ℕ) (dom : ι → F) (elems : List F) (width : ℕ → ℕ) :
    (j : ℕ) → (x : FoldStmt R (j + c) × (wordSlot F ι k).bundle.Data) →
      (tr : OracleTranscript (foldLoopSpec R j)) →
      BudgetedProgram (supportedLoopExtract R E thr dom elems width j x tr) ArithmeticCost
  | 0, _, _ => BudgetedProgram.ofFun _
  | j + 1, x, tr =>
    let sp := Generic.Transcript.split (foldRoundSpec R) (fun _ => foldLoopSpec R j) tr
    let x' := (((foldRoundAt (B := (wordSlot F ι k).bundle) R j x.1).eval x.2 sp.1).2.1, x.2)
    let search := CandidateSearch.supportedProgram (foldWord R dom (j + 1) x) (thr j - R.loss)
      (fun m => R.foldMessage sp.1.1 sp.1.2.2.1 (castMsg (Nat.add_right_comm j 1 c) m))
      E.toEvaluableCode elems (width (j + 1))
    search.comp (supportedLoopExtractProgram R E thr dom elems width j x' sp.2)

omit [Fintype F] in
/-- The full search budget covers every path through the support-restricted program. -/
theorem supportedLoopExtractProgram_budget (R : FoldingRound F ι c) (E : ProductEncoding F c ι)
    (thr : ℕ → ℕ) (dom : ι → F) (elems : List F) (width : ℕ → ℕ) (j : ℕ)
    (x : FoldStmt R (j + c) × (wordSlot F ι k).bundle.Data)
    (tr : OracleTranscript (foldLoopSpec R j)) :
    (supportedLoopExtractProgram R E thr dom elems width j x tr).budget =
      foldExtractCost elems.length (Fintype.card ι) c j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [supportedLoopExtractProgram, foldExtractCost]
    simp only [BudgetedProgram.comp, ih]
    rfl

end MeasuredFold

end Whir
