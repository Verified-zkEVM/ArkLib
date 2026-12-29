/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import ArkLib.Interactive.Choreo.Extraction
public import ArkLib.Interactive.Choreo.MeasuredKnowledge
public import ArkLib.ProofSystem.Whir.Protocol.SupportedFold
public import ArkLib.ToCompPoly.LinearAlgebra.GaussJordan
import Mathlib.Data.Nat.Choose.Bounds

/-!
# Measured WHIR fold searches

The measured extractor builds the table of encoding weights once per level and shares it among
the fold rounds of the level. Each round encodes the folded witness and finds the positions where
it agrees with the folded word. Each trial drops a subset of the first agreements, reads both
input blocks into vectors and solves one linear system for all input rows. The search checks
agreement and folding, and checks padding for supported rounds. With fixed loss the number of
trials is polynomial in the row width.

The budgets count the instructions of `CandidateSearch.Op` and of the arithmetic instruction set.
They charge each call of the folding rule as one `nodeRead` and do not charge the work inside the
rule. They are operation counts, not running times.

## Main definitions

* `Whir.CandidateSearch.weightTableProgram` builds the shared table of tensor products, and
  `Whir.CandidateSearch.withWeights` pairs it with the input of a level.
* `Whir.CandidateSearch.program` and `Whir.CandidateSearch.supportedProgram` measure one search
  over a prepared table.
* `Whir.foldLoopTableProgram` and `Whir.supportedLoopTableProgram` compose the searches of a level
  over one table.
* `Whir.foldLoopExtractProgram` and `Whir.supportedLoopExtractProgram` build the table and run
  the searches.
* `Whir.foldSearchCost` and `Whir.foldExtractCost` are their budgets.

## Main statements

* `Whir.CandidateSearch.weightTableProgram_cost` gives the exact table cost.
* `Whir.CandidateSearch.roundCost_le` bounds one round by a polynomial at fixed loss.
* `Whir.foldLoopTableProgram_budget` and `Whir.supportedLoopTableProgram_budget` give the cost of
  searching all rounds over one table.
* `Whir.foldLoopExtractProgram_budget` and `Whir.supportedLoopExtractProgram_budget` add the cost
  of the table.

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
abbrev Table (F ι : Type) (j : ℕ) := ι → Fin (2 ^ j) → F

/-- The input message of fold round `j`. -/
abbrev Msg (F : Type) (j c : ℕ) := Fin (2 ^ (j + 1 + c)) → F

/-- The folded message of round `j`. -/
abbrev Folded (F : Type) (j c : ℕ) := Fin (2 ^ (j + c)) → F

/-- The vector instructions of one candidate check. Each multiply-add updates all row encodings
at all positions. The agreement test compares the columns with the virtual word. The fold lookup
uses the supplied folding rule. The final comparison tests the result against the witness. -/
inductive Op (F ι : Type) (j c : ℕ)
  /-- Add a rank-one product to the accumulator. -/
  | madd (r : ℕ) (a : ι → F) (b : Fin (2 ^ r) → F) (acc : Table F ι r)
  /-- Compare the encoded output with the folded columns. -/
  | positions (t folded : Table F ι j)
  /-- Check padding when a width is specified. -/
  | support (width : Option ℕ) (m : Msg F j c)
  /-- Check whether the candidate and the virtual word agree at enough positions. -/
  | agree (t : Table F ι (j + 1))
  /-- Read the image of the candidate under the folding rule. -/
  | fold (m : Msg F j c)
  /-- Compare the folded candidate with the expected output. -/
  | equal (y : Folded F j c)

/-- The result type of each instruction. -/
def result : Op F ι j c → Type
  | .madd r .. => Table F ι r
  | .positions .. => Finset ι
  | .support .. => Bool
  | .agree _ => Bool
  | .fold _ => Folded F j c
  | .equal _ => Bool

/-- The interface of the measured candidate search. -/
abbrev sig (F ι : Type) (j c : ℕ) : PFunctor := ⟨Op F ι j c, result⟩

/-- Each multiply-add uses one addition and one multiplication per entry of the table. -/
def maddCost (d j : ℕ) : ArithmeticCost
  | .add | .mul => d * 2 ^ j
  | _ => 0

/-- The agreement check reads and compares at most one virtual symbol per table entry. -/
def agreeCost (d j : ℕ) : ArithmeticCost
  | .eq | .valueRead => d * 2 ^ (j + 1)
  | _ => 0

/-- One call of the folding rule per output symbol, charged to `nodeRead`. The work inside the
rule is not charged. -/
def foldCost (j c : ℕ) : ArithmeticCost
  | .nodeRead => 2 ^ (j + c)
  | _ => 0

/-- At most one equality test per folded symbol. -/
def equalCost (j c : ℕ) : ArithmeticCost
  | .eq => 2 ^ (j + c)
  | _ => 0

/-- Read the input columns, call the folding rule once per folded symbol (charged to `nodeRead`)
and compare each folded symbol. -/
def positionsCost (d j : ℕ) : ArithmeticCost
  | .valueRead => d * 2 ^ (j + 1)
  | .nodeRead | .eq => d * 2 ^ j
  | _ => 0

/-- The padding test compares at most every input entry with zero. -/
def supportCost (j c : ℕ) (supported : Bool) : ArithmeticCost
  | .eq => if supported then 2 ^ (j + 1 + c) else 0
  | _ => 0

/-- The price of each vector instruction, in scalar operations. -/
def price (d : ℕ) : Op F ι j c → ArithmeticCost
  | .madd r .. => maddCost d r
  | .positions .. => positionsCost d j
  | .support width _ => supportCost j c width.isSome
  | .agree _ => agreeCost d j
  | .fold _ => foldCost j c
  | .equal _ => equalCost j c

/-- The cost of encoding, checking agreement, folding and comparing one candidate. -/
def checkCost (d j c : ℕ) (supported : Bool) : ArithmeticCost :=
  (2 ^ c : ℕ) • maddCost d (j + 1) +
    (agreeCost d j + (supportCost j c supported + (foldCost j c + equalCost j c)))

variable [Field F] [DecidableEq F] [Fintype ι]

/-! ## Materialized arithmetic tables -/

section Materialize

variable {α : Type} {n m : ℕ}

/-- Store each certified response once in a vector, in increasing index order. -/
def collectVec : {n : ℕ} → (f : Fin n → α) →
    ((i : Fin n) → OracleComp (ArithmeticSpec F) {x // x = f i}) →
    OracleComp (ArithmeticSpec F) {v // v = Vector.ofFn f}
  | 0, f, _ => pure ⟨Vector.ofFn f, rfl⟩
  | n + 1, f, cell => do
    let v ← collectVec (fun i : Fin n => f i.castSucc) (fun i => cell i.castSucc)
    let x ← cell (Fin.last n)
    pure ⟨v.val.push x.val, by rw [v.property, x.property, Vector.ofFn_succ (f := f)]; rfl⟩

omit [Fintype ι] in
private theorem collectVec_cost (f : Fin n → α)
    (cell : (i : Fin n) → OracleComp (ArithmeticSpec F) {x // x = f i})
    (cost : ArithmeticCost) (h : ∀ i, (profileArithmetic (cell i)).2 = cost) :
    (profileArithmetic (collectVec f cell)).2 = n • cost := by
  induction n with
  | zero => simp [collectVec]
  | succ n ih =>
    simp only [collectVec, profileArithmetic_bind_certified, profileArithmetic_pure, add_zero,
      succ_nsmul, h]
    rw [ih _ _ (fun i => h i.castSucc)]

/-- The lookup function of a vector of certified responses. -/
def tabulate (f : Fin n → α)
    (cell : (i : Fin n) → OracleComp (ArithmeticSpec F) {x // x = f i}) :
    OracleComp (ArithmeticSpec F) {g // g = f} := do
  let v ← collectVec f cell
  pure ⟨v.val.get, by rw [v.property]; funext i; simp [Vector.get]; rfl⟩

omit [Fintype ι] in
private theorem tabulate_cost (f : Fin n → α)
    (cell : (i : Fin n) → OracleComp (ArithmeticSpec F) {x // x = f i})
    (cost : ArithmeticCost) (h : ∀ i, (profileArithmetic (cell i)).2 = cost) :
    (profileArithmetic (tabulate f cell)).2 = n • cost := by
  simp only [tabulate, profileArithmetic_bind_certified, profileArithmetic_pure, add_zero]
  exact collectVec_cost f cell cost h

/-- A unit charge in a single coordinate of the arithmetic profile. -/
def unitCost (kind : ArithmeticCostKind) : ArithmeticCost :=
  fun q => if q = kind then 1 else 0

/-- Copy a matrix to vectors, charging one tick before reading each entry. -/
def readMatrix (a : Fin m → Fin n → F) :
    OracleComp (ArithmeticSpec F) {b // b = a} :=
  tabulate a fun i => tabulate (a i) fun k => do
    Arithmetic.tick
    pure ⟨a i k, rfl⟩

omit [Fintype ι] in
/-- Reading a block charges exactly its number of entries. -/
theorem readMatrix_cost (a : Fin m → Fin n → F) :
    (profileArithmetic (readMatrix a)).2 = (m * n) • unitCost .metadata := by
  rw [mul_smul]
  refine tabulate_cost _ _ _ fun i => tabulate_cost _ _ _ fun k => ?_
  simp only [profileArithmetic_bind, profileArithmetic_tick, profileArithmetic_pure, add_zero]
  rfl

/-- The product of `n` factors, with `n - 1` scalar multiplications. The empty product is `1`
and a single factor is returned as it is. -/
def productProgram : {n : ℕ} → (a : Fin n → F) →
    OracleComp (ArithmeticSpec F) {x // x = ∏ i, a i}
  | 0, _ => pure ⟨1, by simp⟩
  | 1, a => pure ⟨a 0, by simp⟩
  | n + 2, a => do
    let x ← productProgram (fun i : Fin (n + 1) => a i.castSucc)
    let y ← Arithmetic.mul x.val (a (Fin.last (n + 1)))
    pure ⟨y.val, by rw [y.property, x.property]; exact (Fin.prod_univ_castSucc a).symm⟩

omit [Fintype ι] in
private theorem productProgram_cost : {n : ℕ} → (a : Fin n → F) →
    (profileArithmetic (productProgram a)).2 = (n - 1) • unitCost .mul
  | 0, _ => by simp [productProgram]
  | 1, _ => by simp [productProgram]
  | n + 2, a => by
    have ih := productProgram_cost (fun i : Fin (n + 1) => a i.castSucc)
    simp only [productProgram, profileArithmetic_bind_certified, profileArithmetic_pure, add_zero,
      profileArithmetic_mul, ih]
    rw [show n + 2 - 1 = n + 1 - 1 + 1 by omega, succ_nsmul]
    rfl

/-- Compute both bit factors from a single lookup of the factor polynomial. -/
def bitPairProgram (E : ProductEncoding F c ι) (y : ι) (l : Fin c) :
    OracleComp (ArithmeticSpec F) {b // b = fun e => E.bitFactor e l (E.dom y)} := do
  Arithmetic.tick
  let z := E.factor l (E.dom y)
  let u ← Arithmetic.mul (E.coeff l 0 1) z
  let a ← Arithmetic.add (E.coeff l 0 0) u.val
  let v ← Arithmetic.mul (E.coeff l 1 1) z
  let b ← Arithmetic.add (E.coeff l 1 0) v.val
  pure ⟨![a.val, b.val], by
    rw [a.property, b.property, u.property, v.property]
    funext e
    fin_cases e <;> rfl⟩

/-- One opaque factor lookup, two multiplications and two additions. -/
def bitPairCost : ArithmeticCost :=
  unitCost .metadata + (unitCost .mul + (unitCost .add + (unitCost .mul + unitCost .add)))

omit [Fintype ι] in
private theorem bitPairProgram_cost (E : ProductEncoding F c ι) (y : ι) (l : Fin c) :
    (profileArithmetic (bitPairProgram E y l)).2 = bitPairCost := by
  simp only [bitPairProgram, profileArithmetic_bind,
    profileArithmetic_tick, profileArithmetic_mul, profileArithmetic_add, profileArithmetic_pure,
    add_zero]
  rfl

/-- Expand the tensor products for one point using its cached pairs of bit factors. -/
def weightRowProgram (E : ProductEncoding F c ι) (y : ι) :
    OracleComp (ArithmeticSpec F) {row // row = (E.pointWeight (E.dom y)).table} := do
  let b ← tabulate _ (bitPairProgram E y)
  let row ← tabulate _ fun w : Fin (2 ^ c) =>
    productProgram (fun l => b.val l (finFunctionFinEquiv.symm w l))
  pure ⟨row.val, by rw [row.property, b.property]; rfl⟩

/-- A row requires `c` bit pairs and `2 ^ c` products of `c` factors, each with `c - 1`
multiplications. -/
def weightRowCost (c : ℕ) : ArithmeticCost :=
  c • bitPairCost + (2 ^ c : ℕ) • ((c - 1) • unitCost .mul)

omit [Fintype ι] in
private theorem weightRowProgram_cost (E : ProductEncoding F c ι) (y : ι) :
    (profileArithmetic (weightRowProgram E y)).2 = weightRowCost c := by
  simp only [weightRowProgram, profileArithmetic_bind_certified, profileArithmetic_pure, add_zero]
  exact congrArg₂ (· + ·) (tabulate_cost _ _ _ (bitPairProgram_cost E y))
    (tabulate_cost _ _ _ (fun _ => productProgram_cost _))

/-- A table of weights certified against the product encoding at every position. -/
abbrev Weights (E : ProductEncoding F c ι) :=
  {W : Table F ι c // W = fun y => (E.pointWeight (E.dom y)).table}

/-- Build all rows once and index the resulting vector by the ordered domain. -/
def weightTableProgram [LinearOrder ι] (E : ProductEncoding F c ι) :
    OracleComp (ArithmeticSpec F) (Weights E) := do
  let pos := Fintype.orderIsoFinOfCardEq ι rfl
  let W ← tabulate _ (fun i => weightRowProgram E (pos i))
  pure ⟨fun y => W.val (pos.symm y), by rw [W.property]; simp⟩

/-- The table preparation cost is linear in the number of code positions. -/
theorem weightTableProgram_cost [LinearOrder ι] (E : ProductEncoding F c ι) :
    (profileArithmetic (weightTableProgram E)).2 = Fintype.card ι • weightRowCost c := by
  simp only [weightTableProgram, profileArithmetic_bind_certified, profileArithmetic_pure, add_zero]
  exact tabulate_cost _ _ _ fun _ => weightRowProgram_cost _ _

end Materialize

/-- Unrestricted rounds accept every support. -/
def supported (width : Option ℕ) (m : Msg F j c) : Bool :=
  match width with
  | none => true
  | some D => decide (RowsSupportLT (j + 1) D m)

/-- The semantics of each instruction for one word, threshold, fold and expected output. -/
def answer (word : Table F ι (j + 1)) (A : ℕ) (fold : Msg F j c → Folded F j c)
    (w : Folded F j c) : (o : Op F ι j c) → result o
  | .madd _ a b acc => fun p i => acc p i + a p * b i
  | .positions t folded => Finset.univ.filter fun p => t p = folded p
  | .support width m => supported width m
  | .agree t => decide (A ≤ (Finset.univ.filter fun p => t p = word p).card)
  | .fold m => fold m
  | .equal y => decide (y = w)

/-- Evaluate all row inner products, then pass the encoded table to the continuation. -/
def encode {r : ℕ} {Y : Type} : (n : ℕ) → (Fin n → ι → F) → (Fin n → Fin (2 ^ r) → F) →
    (Table F ι r → FreeM (sig F ι j c) Y) → FreeM (sig F ι j c) Y
  | 0, _, _, k => k 0
  | n + 1, a, b, k => encode n (a ∘ Fin.castSucc) (b ∘ Fin.castSucc) fun t =>
    .liftBind (.madd r (a (Fin.last n)) (b (Fin.last n)) t) k

/-- Try the candidates in order, stopping at the first one that passes all checks. The search
returns `ret` of the first such candidate, or `ret 0` if none passes. -/
def search {Y : Type} (width : Option ℕ) (W : Table F ι c) (ret : Msg F j c → Y) :
    List (Msg F j c) → FreeM (sig F ι j c) Y
  | [] => .pure (ret 0)
  | m :: ms =>
    encode (2 ^ c) (fun r y => W y r) (fun r u => rows (j + 1) m u r) fun t =>
      .liftBind (.agree t) fun ok =>
      .liftBind (.support width m) fun valid =>
      .liftBind (.fold m) fun y =>
      .liftBind (.equal y) fun hit =>
      if ok && (valid && hit) then .pure (ret m) else search width W ret ms

variable (word : Table F ι (j + 1)) (A : ℕ) (fold : Msg F j c → Folded F j c) (w : Folded F j c)

/-- Run the search with the deterministic answers of the specified fold. -/
private def run {Y : Type} (p : FreeM (sig F ι j c) Y) : Y :=
  (p.liftM fun op => (pure (answer word A fold w op) : Id _)).run

/-- The accumulator contains the sum of the products for every lane. -/
private theorem run_encode {r : ℕ} {Y : Type} (n : ℕ) (a : Fin n → ι → F)
    (b : Fin n → Fin (2 ^ r) → F) (k : Table F ι r → FreeM (sig F ι j c) Y) :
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
private theorem run_search {Y : Type} (width : Option ℕ) (E : ProductEncoding F c ι)
    (W : Weights E) (ret : Msg F j c → Y) (ms : List (Msg F j c)) :
    run word A fold w (search width W.val ret ms) =
      ret ((ms.find? fun m => decide (A ≤ (Finset.univ.filter fun p =>
        E.toEvaluableCode.interleavedWord (j + 1) m p = word p).card) &&
        (supported width m && decide (fold m = w))).getD 0) := by
  obtain ⟨W, hW⟩ := W
  subst W
  induction ms with
  | nil => rfl
  | cons m ms ih =>
    rw [search, run_encode, List.find?_cons]
    change run word A fold w (if decide (A ≤ (Finset.univ.filter fun p =>
      E.toEvaluableCode.interleavedWord (j + 1) m p = word p).card) &&
        (supported width m && decide (fold m = w)) then
        .pure (ret m) else search width (fun y => (E.pointWeight (E.dom y)).table) ret ms) = _
    cases (decide (A ≤ (Finset.univ.filter fun p =>
      E.toEvaluableCode.interleavedWord (j + 1) m p = word p).card) &&
        (supported width m && decide (fold m = w)))
    · exact ih
    · rfl

omit [DecidableEq F] [Fintype ι] in
/-- Encoding uses one multiply-add per entry and coefficient on every path. -/
private theorem charge_encode {r : ℕ} {Y : Type} (d n : ℕ) (a : Fin n → ι → F)
    (b : Fin n → Fin (2 ^ r) → F) (k : Table F ι r → FreeM (sig F ι j c) Y)
    (B : ArithmeticCost) (hk : ∀ t (p : FreeM.Path (k t)), p.charge (price d) _ ≤ B)
    (p : FreeM.Path (encode n a b k)) :
    p.charge (price d) _ ≤ n • maddCost d r + B := by
  induction n generalizing k B with
  | zero => rw [zero_smul, zero_add]; exact hk 0 p
  | succ n ih =>
    rw [succ_nsmul, add_assoc]
    refine ih _ _ _ _ ?_ p
    rintro t ⟨u, tail⟩
    exact add_le_add le_rfl (hk u tail)

omit [DecidableEq F] [Fintype ι] in
/-- The search checks at most the whole list on every execution path. -/
private theorem charge_search {Y : Type} (width : Option ℕ) (d : ℕ) (W : Table F ι c)
    (ret : Msg F j c → Y) (ms : List (Msg F j c))
    (p : FreeM.Path (search width W ret ms)) :
    p.charge (price d) _ ≤ ms.length • checkCost d j c width.isSome := by
  induction ms with
  | nil => exact zero_le
  | cons m ms ih =>
    rw [List.length_cons, succ_nsmul', checkCost, add_assoc]
    refine charge_encode d _ _ _ _ _ ?_ p
    rintro t ⟨ok, valid, y, hit, tail⟩
    rw [add_assoc, add_assoc, add_assoc]
    refine add_le_add le_rfl (add_le_add le_rfl (add_le_add le_rfl (add_le_add le_rfl ?_)))
    change Bool at ok valid hit
    cases ok <;> cases valid <;> cases hit <;> first | exact ih tail | exact zero_le

/-- Limit the search to the maximum number of successful decodes. The table stays beside the
result for the next round. -/
def checkProgram (width : Option ℕ) (E : ProductEncoding F c ι) (limit : ℕ) :
    BudgetedProgram (fun x : Weights E × Folded F j c × List (Msg F j c) =>
      (x.1, ((x.2.2.take limit).find? fun m => decide (A ≤ (Finset.univ.filter fun p =>
        E.toEvaluableCode.interleavedWord (j + 1) m p = word p).card) &&
        (supported width m && decide (fold m = x.2.1))).getD 0)) ArithmeticCost where
  program := {
    View := Weights E × Folded F j c × List (Msg F j c)
    view := id
    Op := Op F ι j c
    spec := fun _ => result
    program := fun x => search width x.1.val (Prod.mk x.1) (x.2.2.take limit)
    answer := fun x => answer word A fold x.2.1
    cost := price (Fintype.card ι) }
  budget := limit • checkCost (Fintype.card ι) j c width.isSome
  realizes := by exact fun x => (run_search word A fold x.2.1 width E x.1 (Prod.mk x.1) _).symm
  costAtMost := by
    intro v p
    refine (charge_search width (Fintype.card ι) _ _ _ p).trans (nsmul_le_nsmul_left zero_le ?_)
    rw [List.length_take]
    exact min_le_left _ _

variable (R : FoldingRound F ι c) (E : ProductEncoding F c ι) (pre : R.PreChal) (ch : R.Chal)

/-- Encode the witness and compare its columns with the virtual word after folding. -/
def agreementProgram :
    BudgetedProgram (fun x : Weights E × Folded F j c =>
      (x.1, x.2, agreeSet R E j pre ch word x.2)) ArithmeticCost where
  program := {
    View := Weights E × Folded F j c
    view := id
    Op := Op F ι j c
    spec := fun _ => result
    program := fun x =>
      encode (2 ^ c) (fun r y => x.1.val y r)
        (fun r u => rows j x.2 u r) fun t =>
        .liftBind (.positions t (fun y => R.foldColumn pre ch (E.dom y) (word y))) fun s =>
          .pure (x.1, x.2, s)
    answer := fun x => answer word 0 (fun m =>
      R.foldMessage pre ch (castMsg (Nat.add_right_comm j 1 c) m)) x.2
    cost := price (Fintype.card ι) }
  budget := (2 ^ c : ℕ) • maddCost (Fintype.card ι) j + positionsCost (Fintype.card ι) j
  realizes := by
    rintro ⟨⟨W, hW⟩, w⟩
    subst W
    symm
    exact (run_encode word 0 (fun m =>
      R.foldMessage pre ch (castMsg (Nat.add_right_comm j 1 c) m)) w _ _ _ _).trans rfl
  costAtMost := by
    intro v p
    refine charge_encode _ _ _ _ _ _ ?_ p
    rintro t ⟨s, tail⟩
    exact (add_zero _).le

variable [LinearOrder ι]

/-- Build the weight table and keep the input beside it for all rounds of the level. -/
def prepareProgram {α : Type} (w : α) :
    OracleComp (ArithmeticSpec F) {x : Weights E × α // x = (⟨_, rfl⟩, w)} := do
  let W ← weightTableProgram E
  pure ⟨(W, w), by exact Prod.ext (Subtype.ext W.property) rfl⟩

/-- The table preparation of a level, with the cost of `Fintype.card ι` weight rows. -/
def withWeights (α : Type) :
    BudgetedProgram (fun w : α => ((⟨_, rfl⟩ : Weights E), w)) ArithmeticCost :=
  arithmeticBudgetedProgram _ (prepareProgram E) (Fintype.card ι • weightRowCost c) fun w => by
    simp only [prepareProgram, profileArithmetic_bind_certified, profileArithmetic_pure,
      add_zero, weightTableProgram_cost, le_refl]

/-- The two input blocks cost one tick per entry before elimination. -/
def trialCost (N M : ℕ) : ArithmeticCost :=
  (N * (N + M)) • unitCost .metadata + solveLinearMultiCost N M

/-- A trial uses the same ordered points for every right-hand side. -/
def trial (W : Weights E) (U : Finset ι) :
    OracleComp (ArithmeticSpec F) {m // m = decodeAt E j word U} := do
  if h : U.card = 2 ^ c then
    let pts := U.orderEmbOfFin h
    let A ← readMatrix (fun i => W.val (pts i))
    let B ← readMatrix (fun v i => word (pts i) v)
    let x ← solveLinearMultiProgram A.val B.val
    pure ⟨x.val.map (ofRows (j + 1)), by
      rw [x.property, A.property, B.property, W.property, decodeAt, dite_eq_left h]⟩
  else
    pure ⟨none, by rw [decodeAt, dite_eq_right h]⟩

omit [Fintype ι] in
private theorem trial_bound (W : Weights E) (U : Finset ι) :
    (profileArithmetic (trial word E W U)).2 ≤ trialCost (2 ^ c) (2 ^ (j + 1)) := by
  unfold trial
  split
  · simp only [profileArithmetic_bind_certified, profileArithmetic_pure, add_zero]
    rw [readMatrix_cost, readMatrix_cost, ← add_assoc, ← add_smul, trialCost, Nat.mul_add,
      Nat.mul_comm (2 ^ c) (2 ^ (j + 1))]
    exact add_le_add le_rfl (profileArithmetic_solveLinearMultiProgram_le _ _)
  · simp only [profileArithmetic_pure]
    exact zero_le

/-- Keep the successful solves in the order of the discarded subsets. -/
def solveAll (W : Weights E) (T : List ι) : (ds : List (List ι)) →
    OracleComp (ArithmeticSpec F) {ms // ms = ds.filterMap fun drop =>
      decodeAt E j word (T.toFinset \ drop.toFinset)}
  | [] => pure ⟨[], rfl⟩
  | drop :: ds => do
    let x ← trial word E W (T.toFinset \ drop.toFinset)
    let xs ← solveAll W T ds
    pure ⟨x.val.toList ++ xs.val, by
      rw [x.property, xs.property, List.filterMap_cons]
      split <;> simp_all only [Option.toList_none, Option.toList_some, List.nil_append,
        List.cons_append]⟩

omit [Fintype ι] in
private theorem solveAll_bound (W : Weights E) (T : List ι) (ds : List (List ι)) :
    (profileArithmetic (solveAll word E W T ds)).2 ≤
      ds.length • trialCost (2 ^ c) (2 ^ (j + 1)) := by
  induction ds with
  | nil => simp [solveAll]
  | cons x xs ih =>
    simp only [solveAll, profileArithmetic_bind_certified, profileArithmetic_pure, add_zero,
      List.length_cons, succ_nsmul']
    exact add_le_add (trial_bound word E W _) ih

/-- Decode from an arbitrary set of folded agreements, retaining the witness for checking. -/
def decode (loss : ℕ) (x : Folded F j c × Finset ι) :
    Folded F j c × List (Msg F j c) :=
  let T := (x.2.sort (· ≤ ·)).take (2 ^ c + loss)
  (x.1, if 2 ^ c ≤ T.length then
    (T.sublistsLen (T.length - 2 ^ c)).filterMap fun drop =>
      decodeAt E j word (T.toFinset \ drop.toFinset)
    else [])

/-- Solve once per discarded subset, including subsets yielding singular systems. -/
def decodeProgram (loss : ℕ) (x : Weights E × Folded F j c × Finset ι) :
    OracleComp (ArithmeticSpec F) {y // y = (x.1, decode word E loss x.2)} := do
  let T := (x.2.2.sort (· ≤ ·)).take (2 ^ c + loss)
  if h : 2 ^ c ≤ T.length then
    let xs ← solveAll word E x.1 T (T.sublistsLen (T.length - 2 ^ c))
    pure ⟨(x.1, x.2.1, xs.val), by simp only [decode, T, xs.property, ite_eq_left h]⟩
  else
    pure ⟨(x.1, x.2.1, []), by simp only [decode, T, ite_eq_right h]⟩

omit [Fintype ι] in
/-- The subset count bounds the total charge for simultaneous solves. -/
theorem decode_bound (loss : ℕ) (x : Weights E × Folded F j c × Finset ι) :
    (profileArithmetic (decodeProgram word E loss x)).2 ≤
      (2 ^ c + loss).choose loss • trialCost (2 ^ c) (2 ^ (j + 1)) := by
  unfold decodeProgram
  dsimp only
  split
  · rename_i h
    simp only [profileArithmetic_bind_certified, profileArithmetic_pure, add_zero]
    refine (solveAll_bound word E _ _ _).trans (nsmul_le_nsmul_left zero_le ?_)
    rw [List.length_sublistsLen, Nat.choose_symm h,
      ← Nat.choose_symm_add]
    exact Nat.choose_le_choose _ (by rw [List.length_take]; exact min_le_left _ _)
  · simp only [profileArithmetic_pure]
    exact zero_le

/-- Measure agreement, simultaneous elimination and the checks on the decoded messages. The
round reads the weight table of its level and passes it on unchanged. -/
def roundProgram (width : Option ℕ) :
    BudgetedProgram (fun x : Weights E × Folded F j c =>
      (x.1, ((decodeTrials R E j pre ch word x.2).find? fun m =>
        decide (A - R.loss ≤ (Finset.univ.filter fun p =>
          E.toEvaluableCode.interleavedWord (j + 1) m p = word p).card) &&
        (supported width m && decide
          (R.foldMessage pre ch (castMsg (Nat.add_right_comm j 1 c) m) = x.2))).getD 0))
        ArithmeticCost :=
  let solve := arithmeticBudgetedProgram _ (decodeProgram word E R.loss) _
    (decode_bound word E R.loss)
  let check := checkProgram word (A - R.loss)
    (fun m => R.foldMessage pre ch (castMsg (Nat.add_right_comm j 1 c) m))
    width E ((2 ^ c + R.loss).choose R.loss)
  (check.comp (solve.comp (agreementProgram word R E pre ch))).congr fun x => by
    dsimp only [Function.comp_apply]
    have hd : decode word E R.loss (x.2, agreeSet R E j pre ch word x.2) =
        (x.2, decodeTrials R E j pre ch word x.2) := rfl
    simp only [hd, List.take_of_length_le (decodeTrials_length_le R E j pre ch word x.2)]

/-- The first decoded message passing agreement and folding, or zero on failure, beside the
weight table. -/
def program :
    BudgetedProgram (fun x : Weights E × Folded F j c =>
      (x.1, ((decodeTrials R E j pre ch word x.2).find? fun m =>
        decide (A - R.loss ≤ (Finset.univ.filter fun p =>
          E.toEvaluableCode.interleavedWord (j + 1) m p = word p).card ∧
          R.foldMessage pre ch (castMsg (Nat.add_right_comm j 1 c) m) = x.2)).getD 0))
        ArithmeticCost :=
  (roundProgram word A R E pre ch none).congr fun _ => by
    simp only [supported, Bool.true_and, Bool.decide_and]

/-- The same search with the prescribed support checked on each decoded message. -/
def supportedProgram (D : ℕ) :
    BudgetedProgram (fun x : Weights E × Folded F j c =>
      (x.1, ((decodeTrials R E j pre ch word x.2).find? fun m =>
        decide (A - R.loss ≤ (Finset.univ.filter fun p =>
          E.toEvaluableCode.interleavedWord (j + 1) m p = word p).card ∧
          RowsSupportLT (j + 1) D m ∧
          R.foldMessage pre ch (castMsg (Nat.add_right_comm j 1 c) m) = x.2)).getD 0))
        ArithmeticCost :=
  (roundProgram word A R E pre ch (some D)).congr fun _ => by
    simp only [supported, Bool.decide_and]

/-- Each round encodes the witness once over the weight table of its level. Each discarded subset
costs at most one matrix and right-hand side read, one simultaneous solve and one check. -/
def roundCost (loss d j c : ℕ) (supported : Bool) : ArithmeticCost :=
  let count := (2 ^ c + loss).choose loss
  ((2 ^ c : ℕ) • maddCost d j + positionsCost d j) +
    count • trialCost (2 ^ c) (2 ^ (j + 1)) +
    count • checkCost d j c supported

/-- At fixed loss the number of solves and checks grows at most as the row width plus one
raised to that loss. Each solve processes all rows with the same sequence of pivots. -/
theorem roundCost_le (loss d j c : ℕ) (supported : Bool) :
    roundCost loss d j c supported ≤
      ((2 ^ c : ℕ) • maddCost d j + positionsCost d j) +
      ((2 ^ c + 1) ^ loss : ℕ) •
        (trialCost (2 ^ c) (2 ^ (j + 1)) + checkCost d j c supported) := by
  simp only [roundCost]
  rw [add_assoc (_ + _) (_ • _) (_ • _), ← smul_add]
  have h := Nat.choose_add_le_add_one_pow (2 ^ c) loss
  exact add_le_add le_rfl (nsmul_le_nsmul_left zero_le h)

end CandidateSearch

/-! ## The folding loop -/

section MeasuredFold

variable {F ι : Type} [Field F] [DecidableEq F] [Fintype ι] [LinearOrder ι] {k c : ℕ}

/-- The budget of the searches of `j` rounds over one weight table. At fixed loss each summand is
polynomial in the domain size and input length. It covers reads, solves and candidate checks.
Loss zero gives at most one solve per round and loss one gives at most `2 ^ c + 1`. -/
def foldSearchCost (loss d c : ℕ) (supported : Bool) : ℕ → ArithmeticCost
  | 0 => 0
  | j + 1 => foldSearchCost loss d c supported j +
    CandidateSearch.roundCost loss d j c supported

/-- The total operation-count budget of `j` rounds. A level with at least one round builds its
weight table once, at the cost of `d` weight rows, and then runs the searches. -/
def foldExtractCost (loss d c : ℕ) (supported : Bool) : ℕ → ArithmeticCost
  | 0 => 0
  | j + 1 => d • CandidateSearch.weightRowCost c + foldSearchCost loss d c supported (j + 1)

/-- Undo the folds in reverse order by decoding and checking each preimage over one weight
table, which every round passes on. -/
def foldLoopTableProgram (R : FoldingRound F ι c) (E : ProductEncoding F c ι)
    (thr : ℕ → ℕ) (dom : ι → F) :
    (j : ℕ) → (x : FoldStmt R (j + c) × (wordSlot F ι k).bundle.Data) →
      (tr : OracleTranscript (foldLoopSpec R j)) →
      BudgetedProgram (fun y : CandidateSearch.Weights E × (Fin (2 ^ c) → F) =>
        (y.1, foldLoopExtract R E thr dom j x tr y.2)) ArithmeticCost
  | 0, _, _ => BudgetedProgram.ofFun _
  | j + 1, x, tr =>
    let sp := Generic.Transcript.split (foldRoundSpec R) (fun _ => foldLoopSpec R j) tr
    let x' := (((foldRoundAt (B := (wordSlot F ι k).bundle) R j x.1).eval x.2 sp.1).2.1, x.2)
    let search := CandidateSearch.program (foldWord R dom (j + 1) x) (thr j)
      R E sp.1.1 sp.1.2.2.1
    search.comp (foldLoopTableProgram R E thr dom j x' sp.2)

/-- Each search in the folding loop contributes its decoding and checking budget. -/
theorem foldLoopTableProgram_budget (R : FoldingRound F ι c) (E : ProductEncoding F c ι)
    (thr : ℕ → ℕ) (dom : ι → F) (j : ℕ)
    (x : FoldStmt R (j + c) × (wordSlot F ι k).bundle.Data)
    (tr : OracleTranscript (foldLoopSpec R j)) :
    (foldLoopTableProgram R E thr dom j x tr).budget =
      foldSearchCost R.loss (Fintype.card ι) c false j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [foldLoopTableProgram, foldSearchCost]
    simp only [BudgetedProgram.comp, ih]
    rfl

/-- Build the weight table of the level once, then undo the folds over it. A loop with no round
builds no table. -/
def foldLoopExtractProgram (R : FoldingRound F ι c) (E : ProductEncoding F c ι)
    (thr : ℕ → ℕ) (dom : ι → F) :
    (j : ℕ) → (x : FoldStmt R (j + c) × (wordSlot F ι k).bundle.Data) →
      (tr : OracleTranscript (foldLoopSpec R j)) →
      BudgetedProgram (foldLoopExtract R E thr dom j x tr) ArithmeticCost
  | 0, _, _ => BudgetedProgram.ofFun _
  | j + 1, x, tr =>
    ((foldLoopTableProgram R E thr dom (j + 1) x tr).comp
      (CandidateSearch.withWeights E _)).map Prod.snd

/-- The folding loop costs one weight table and the searches of all rounds. -/
theorem foldLoopExtractProgram_budget (R : FoldingRound F ι c) (E : ProductEncoding F c ι)
    (thr : ℕ → ℕ) (dom : ι → F) (j : ℕ)
    (x : FoldStmt R (j + c) × (wordSlot F ι k).bundle.Data)
    (tr : OracleTranscript (foldLoopSpec R j)) :
    (foldLoopExtractProgram R E thr dom j x tr).budget =
      foldExtractCost R.loss (Fintype.card ι) c false j := by
  cases j with
  | zero => rfl
  | succ j =>
    rw [foldLoopExtractProgram, foldExtractCost, ← foldLoopTableProgram_budget R E thr dom _ x tr]
    rfl

/-- The supported searches of a level over one weight table check each trial for zero
padding. -/
def supportedLoopTableProgram (R : FoldingRound F ι c) (E : ProductEncoding F c ι)
    (thr : ℕ → ℕ) (dom : ι → F) (width : ℕ → ℕ) :
    (j : ℕ) → (x : FoldStmt R (j + c) × (wordSlot F ι k).bundle.Data) →
      (tr : OracleTranscript (foldLoopSpec R j)) →
      BudgetedProgram (fun y : CandidateSearch.Weights E × (Fin (2 ^ c) → F) =>
        (y.1, supportedLoopExtract R E thr dom width j x tr y.2)) ArithmeticCost
  | 0, _, _ => BudgetedProgram.ofFun _
  | j + 1, x, tr =>
    let sp := Generic.Transcript.split (foldRoundSpec R) (fun _ => foldLoopSpec R j) tr
    let x' := (((foldRoundAt (B := (wordSlot F ι k).bundle) R j x.1).eval x.2 sp.1).2.1, x.2)
    let search := CandidateSearch.supportedProgram (foldWord R dom (j + 1) x) (thr j)
      R E sp.1.1 sp.1.2.2.1 (width (j + 1))
    search.comp (supportedLoopTableProgram R E thr dom width j x' sp.2)

/-- The supported searches cover every path through the support-restricted rounds. -/
theorem supportedLoopTableProgram_budget (R : FoldingRound F ι c) (E : ProductEncoding F c ι)
    (thr : ℕ → ℕ) (dom : ι → F) (width : ℕ → ℕ) (j : ℕ)
    (x : FoldStmt R (j + c) × (wordSlot F ι k).bundle.Data)
    (tr : OracleTranscript (foldLoopSpec R j)) :
    (supportedLoopTableProgram R E thr dom width j x tr).budget =
      foldSearchCost R.loss (Fintype.card ι) c true j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [supportedLoopTableProgram, foldSearchCost]
    simp only [BudgetedProgram.comp, ih]
    rfl

/-- The measured program for supported extraction builds the weight table once and checks each
trial for zero padding. -/
def supportedLoopExtractProgram (R : FoldingRound F ι c) (E : ProductEncoding F c ι)
    (thr : ℕ → ℕ) (dom : ι → F) (width : ℕ → ℕ) :
    (j : ℕ) → (x : FoldStmt R (j + c) × (wordSlot F ι k).bundle.Data) →
      (tr : OracleTranscript (foldLoopSpec R j)) →
      BudgetedProgram (supportedLoopExtract R E thr dom width j x tr) ArithmeticCost
  | 0, _, _ => BudgetedProgram.ofFun _
  | j + 1, x, tr =>
    ((supportedLoopTableProgram R E thr dom width (j + 1) x tr).comp
      (CandidateSearch.withWeights E _)).map Prod.snd

/-- The full search budget covers one weight table and every path through the
support-restricted program. -/
theorem supportedLoopExtractProgram_budget (R : FoldingRound F ι c) (E : ProductEncoding F c ι)
    (thr : ℕ → ℕ) (dom : ι → F) (width : ℕ → ℕ) (j : ℕ)
    (x : FoldStmt R (j + c) × (wordSlot F ι k).bundle.Data)
    (tr : OracleTranscript (foldLoopSpec R j)) :
    (supportedLoopExtractProgram R E thr dom width j x tr).budget =
      foldExtractCost R.loss (Fintype.card ι) c true j := by
  cases j with
  | zero => rfl
  | succ j =>
    rw [supportedLoopExtractProgram, foldExtractCost,
      ← supportedLoopTableProgram_budget R E thr dom width _ x tr]
    rfl

end MeasuredFold

end Whir
