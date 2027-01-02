/-
Copyright (c) 2027 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksei Voskresenskii
-/
module

public import ArkLib.Relation.OracleInterface
public import ArkLib.Relation.OracleBundle
public import ArkLib.Interactive.Oracle.ProtocolSpec
public import ArkLib.Interactive.Oracle.Verifier
public import ArkLib.Interactive.Security.RoundByRound.Soundness
public import VCVio.OracleComp.QueryTracking.CostModel
public import Mathlib.Algebra.Field.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi

/-!
# Native `ArkLib.Interactive` STIR Construction 5.2 Protocol & Query Bounds (#1292)

Concrete native-layer (`ArkLib.Interactive.Oracle.*`, zero legacy `OracleReduction` imports)
formalization of STIR Construction 5.2 for arbitrary depth `M` (including `M = 0`), together with:

* `stirSpec` / `stirVerifier`: the exact `OracleProtocolSpec` and `OracleVerifier` enforcing the
  round challenge order `gᵢ → r_out → βᵢ → r_comb → r_shift → ansᵢ → r_fold`;
* `virtualWord` & `empty_quotient`: handling empty interpolation domains cleanly;
* `incidence_bound` & `separate_draws_card`: exact double-counting bound for separate `r_comb`
  and `r_shift` challenges (for separate random draws);
* `stirVerifier_input_cost` & `stirVerifier_proof_cost`: `VCVio.WorstCaseCostBound` on completed
  paths of `OracleVerifier.verify`, tracking all fiber queries cumulatively so rejecting runs
  still execute their full query trace;
* `exhaustiveVerifier0`: the `M = 0` whole-oracle regression verifier from Issue #1292, proved
  complete and sound on `isCode` yet violating `WorstCaseCostBound` whenever
  `r₀.t * 2 ^ r₀.k < 2 ^ r₀.n`.
-/

@[expose] public section

noncomputable section

open Finset Interactive OracleComp OracleSpec

namespace StirNative

/-- Parameters of a single STIR round over a smooth domain of size `2 ^ n`,
degree bound `2 ^ e`, folding factor `2 ^ k`, and repetition count `t`. -/
structure Row (F : Type) where
  n : ℕ
  e : ℕ
  k : ℕ
  t : ℕ
  a : F
  ω : F

variable {F : Type} [Field F] [DecidableEq F]

def point (r : Row F) (i : Fin (2 ^ r.n)) : F :=
  r.a * r.ω ^ i.val

def subpoint (r : Row F) (j : Fin (2 ^ (r.n - r.k))) : F :=
  (r.a * r.ω ^ j.val) ^ (2 ^ r.k : ℕ)

def fiber (r : Row F) (j : Fin (2 ^ (r.n - r.k)))
    (u : Fin (2 ^ r.k)) : Fin (2 ^ r.n) :=
  ⟨(j.val + u.val * 2 ^ (r.n - r.k)) % (2 ^ r.n),
    Nat.mod_lt _ (Nat.pow_pos (by decide))⟩

def foldValue (r : Row F) (j : Fin (2 ^ (r.n - r.k)))
    (v : F → F → F) (α : F) (raw : Fin (2 ^ r.k) → F) : F :=
  let x := fun u => point r (fiber r j u)
  ∑ u : Fin (2 ^ r.k), v (x u) (raw u) *
    ∏ z ∈ univ.erase u, (α - x z) / (x u - x z)

def evalVec {d : ℕ} (p : Fin d → F) (x : F) : F :=
  ∑ j : Fin d, p j * x ^ j.val

def interp (S : Finset F) (f : F → F) (x : F) : F :=
  ∑ z ∈ S, f z * ∏ y ∈ S.erase z, (x - y) / (z - y)

def value (R : Finset (F × F)) (x : F) : F :=
  by
    classical
    exact if h : ∃ y : F, (x, y) ∈ R then Classical.choose h else 0

def consistent (R : Finset (F × F)) : Prop :=
  ∀ p ∈ R, value R p.1 = p.2

/-- Virtual word constructed from constraint pairs `R` and combination randomness `c`. -/
def virtualWord (R : Finset (F × F)) (c x y : F) : F :=
  let S := R.image Prod.fst
  ((y - interp S (value R) x) / (∏ z ∈ S, (x - z))) *
    ∑ j ∈ range (S.card + 1), (c * x) ^ j

/-- Empty interpolation domain reduces to the raw word (empty-domain case). -/
theorem empty_quotient (c x y : F) :
    virtualWord (∅ : Finset (F × F)) c x y = y := by
  simp [virtualWord, interp]

abbrev Outside (r : Row F) :=
  {x : F // x ∉ univ.image (point r)}

def constraints {s : ℕ} (r b : Row F)
    (o : Fin s → Outside b) (β : Fin s → F)
    (z : Fin r.t → Fin (2 ^ (r.n - r.k)))
    (ans : Fin r.t → F) : Finset (F × F) :=
  (univ.image (fun j => ((o j).val, β j))) ∪
    (univ.image (fun j => (subpoint r (z j), ans j)))

def isCode (r : Row F) (f : Fin (2 ^ r.n) → F) : Prop :=
  ∃ p : Fin (2 ^ r.e) → F, ∀ i, f i = evalVec p (point r i)

/-! ### Double-counting bound for separate `r_comb` and `r_shift` challenges (double-counting) -/

/-- Incidence counting with a common exceptional set of columns `A`. -/
theorem incidence_bound {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq Y]
    (R : X → Y → Prop) [∀ x y, Decidable (R x y)]
    (U : Finset X) (A : Finset Y) (L b : ℕ)
    (hrow : ∀ x ∈ U, L + 1 ≤ (univ.filter (R x)).card)
    (hcol : ∀ y ∉ A, (univ.filter (fun x => R x y)).card ≤ b) :
    U.card * (L + 1 - A.card) ≤ (Fintype.card Y - A.card) * b := by
  have smul_eq_mul (m n : ℕ) : m • n = m * n := by
    rw [nsmul_eq_mul, Nat.cast_id]
  let B : Finset Y := univ \ A
  have hr (x : X) (hx : x ∈ U) :
      L + 1 - A.card ≤ ∑ y ∈ B, if R x y then 1 else 0 := by
    have hs : univ.filter (R x) ⊆ A ∪ B.filter (R x) := by
      intro y hy
      by_cases ha : y ∈ A
      · exact mem_union.mpr (Or.inl ha)
      · exact mem_union.mpr (Or.inr (mem_filter.mpr
          ⟨mem_sdiff.mpr ⟨mem_univ _, ha⟩, (mem_filter.mp hy).2⟩))
    have h₁ := hrow x hx
    have h₂ := card_le_card hs
    have h₃ := card_union_le A (B.filter (R x))
    have hcard : (univ.filter (R x)).card ≤ A.card + (B.filter (R x)).card :=
      h₂.trans h₃
    rw [← sum_filter]
    simp only [sum_const, smul_eq_mul, mul_one]
    have heq : (B.filter (fun a => R x a)).card = (B.filter (R x)).card := by
      congr 1
    omega
  have hc (y : Y) (hy : y ∈ B) :
      (∑ x ∈ U, if R x y then 1 else 0) ≤ b := by
    rw [← sum_filter]
    simp only [sum_const, smul_eq_mul, mul_one]
    have hs : U.filter (fun x => R x y) ⊆
        univ.filter (fun x => R x y) := by
      intro x hx
      exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2⟩
    exact (card_le_card hs).trans (hcol y (mem_sdiff.mp hy).2)
  calc
    U.card * (L + 1 - A.card) =
        ∑ _x ∈ U, (L + 1 - A.card) := by
          simp
    _ ≤ ∑ x ∈ U, ∑ y ∈ B, if R x y then 1 else 0 :=
      sum_le_sum hr
    _ = ∑ y ∈ B, ∑ x ∈ U, if R x y then 1 else 0 :=
      sum_comm
    _ ≤ ∑ _y ∈ B, b := sum_le_sum hc
    _ = (Fintype.card Y - A.card) * b := by
      have hb : B.card = Fintype.card Y - A.card := by
        unfold B
        rw [card_sdiff_of_subset (subset_univ A), card_univ]
      rw [sum_const, smul_eq_mul, hb]

/-- Separate `r_comb` and `r_shift` failure count bound via `incidence_bound`. -/
theorem separate_draws_card {C Y : Type} [Fintype C] [Fintype Y] [DecidableEq Y]
    (bad : C → Y → Prop) [∀ c y, Decidable (bad c y)] (A : Finset Y) (L b : ℕ)
    (ha : A.card ≤ L)
    (hc : ∀ y ∉ A, (univ.filter (fun c => bad c y)).card ≤ b) :
    (univ.filter (fun c : C => L < (univ.filter (fun y : Y => bad c y)).card)).card ≤
      ((Fintype.card Y - A.card) * b) / (L + 1 - A.card) := by
  let U : Finset C := univ.filter (fun c => L < (univ.filter (fun y => bad c y)).card)
  have hr (c : C) (h : c ∈ U) : L + 1 ≤ (univ.filter (fun y => bad c y)).card := by
    have hh := (mem_filter.mp h).2
    omega
  have hm := incidence_bound bad U A L b hr hc
  exact (Nat.le_div_iff_mul_le (by omega)).mpr hm

/-! ### Generic `OracleComp` query helpers and `WorstCaseCostBound` lemmas -/

/-- Execute a finite list of typed oracle queries and accumulate results into a vector. -/
def readFin {ι : Type} {spec : OracleSpec.{0, 0} ι} {W : ℕ}
    (read1 : Fin W → OracleComp spec F) :
    List (Fin W) → (Fin W → F) → OracleComp spec (Fin W → F)
  | [], acc => pure acc
  | j :: rest, acc => do
    let y ← read1 j
    readFin read1 rest (Function.update acc j y)

omit [Field F] [DecidableEq F] in
/-- Worst-case cost of `readFin` equals `js.length * c` when each coordinate query costs `≤ c`. -/
theorem readFin_worstCaseCostBound {ι : Type} {spec : OracleSpec.{0, 0} ι} {W : ℕ}
    {cm : spec.Domain → ℕ} {c : ℕ} {read1 : Fin W → OracleComp spec F}
    (h1 : ∀ j, WorstCaseCostBound (read1 j) cm c) :
    ∀ (js : List (Fin W)) (acc : Fin W → F),
      WorstCaseCostBound (readFin read1 js acc) cm (js.length * c)
  | [], acc => by
    simp [readFin]
  | j :: rest, acc => by
    simp only [readFin, List.length_cons, Nat.succ_mul]
    rw [show rest.length * c + c = c + rest.length * c by omega]
    exact (h1 j).bind (fun y => readFin_worstCaseCostBound h1 rest (Function.update acc j y))

omit [DecidableEq F] in
/-- Executing `readFin` over `liftBind` queries followed by a pure leaf produces a
completed path whose exact query charge equals `js.length * c`. -/
theorem readFin_exists_path_charge {ι : Type} {spec : OracleSpec.{0, 0} ι} {W : ℕ}
    {cm : spec.Domain → ℕ} {c : ℕ} {β : Type}
    (idx : Fin W → spec.Domain)
    (hRange : ∀ j, spec.Range (idx j) = F)
    (hcm : ∀ j, cm (idx j) = c)
    (k : (Fin W → F) → β) :
    ∀ (js : List (Fin W)) (acc : Fin W → F),
      ∃ p : PFunctor.FreeM.Path
        (readFin
          (fun j => (PFunctor.FreeM.liftBind (idx j)
            (fun r => .pure (cast (hRange j) r)) : OracleComp spec F))
          js acc >>= fun f => pure (k f)),
        PFunctor.FreeM.Path.charge cm _ p = js.length * c
  | [], acc => by
    simp only [readFin, List.length_nil, zero_mul]
    exact ⟨PUnit.unit, rfl⟩
  | j :: rest, acc => by
    let v₀ : spec.Range (idx j) := cast (hRange j).symm (0 : F)
    obtain ⟨tail, ht⟩ := readFin_exists_path_charge idx hRange hcm k rest
      (Function.update acc j (cast (hRange j) v₀))
    refine ⟨⟨v₀, tail⟩, ?_⟩
    change cm (idx j) + PFunctor.FreeM.Path.charge cm
      (readFin
        (fun i => (PFunctor.FreeM.liftBind (idx i)
          (fun r' => .pure (cast (hRange i) r')) : OracleComp spec F))
        rest (Function.update acc j (cast (hRange j) v₀)) >>= fun f => pure (k f)) tail =
      (j :: rest).length * c
    rw [hcm j, ht, List.length_cons, Nat.succ_mul]
    omega

omit [Field F] [DecidableEq F] in
/-- Reading through a fixed list updates every listed coordinate to the oracle answer. -/
theorem simulateQ_readFin_apply {ι : Type} {spec : OracleSpec.{0, 0} ι} {W : ℕ}
    (ans : QueryImpl spec Id) (read1 : Fin W → OracleComp spec F) :
    ∀ (js : List (Fin W)) (acc : Fin W → F) (j : Fin W),
      simulateQ ans (readFin read1 js acc) j =
        if j ∈ js then simulateQ ans (read1 j) else acc j
  | [], acc, j => by simp only [readFin, List.not_mem_nil, ↓reduceIte]; rfl
  | i :: rest, acc, j => by
    simp only [readFin, simulateQ_bind, List.mem_cons]
    have hstep : (simulateQ ans (read1 i) >>= fun x =>
        simulateQ ans (readFin read1 rest (Function.update acc i x))) j =
      simulateQ ans (readFin read1 rest (Function.update acc i (simulateQ ans (read1 i)))) j := rfl
    rw [hstep, simulateQ_readFin_apply]
    by_cases hmem : j ∈ rest
    · simp [hmem]
    · by_cases hij : j = i
      · subst hij; simp [hmem]
      · simp [hmem, hij]

omit [DecidableEq F] in
/-- Reading all coordinates `0 .. W - 1` recovers the oracle function identically. -/
theorem simulateQ_readAll {ι : Type} {spec : OracleSpec.{0, 0} ι} {W : ℕ}
    (ans : QueryImpl spec Id) (read1 : Fin W → OracleComp spec F) :
    simulateQ ans (readFin read1 (List.finRange W) (fun _ => 0)) =
      fun j => simulateQ ans (read1 j) := by
  funext j
  rw [simulateQ_readFin_apply]
  simp [List.mem_finRange]

/-- Zero-cost bound for `pure`. -/
theorem worstCaseCostBound_pure_zero {ι : Type} {spec : OracleSpec.{0, 0} ι} {α : Type}
    (cm : spec.Domain → ℕ) (x : α) :
    WorstCaseCostBound (pure x : OracleComp spec α) cm 0 := by
  intro p
  cases p
  simp

/-! ### Native `ArkLib.Interactive.Oracle` STIR Construction 5.2 -/

/-- Oracle bundle exposing a word of length `2 ^ r.n` as a point-query oracle. -/
@[reducible]
def wordBundle (r : Row F) : OracleBundle :=
  OracleBundle.of (Fin (2 ^ r.n) → F) OracleInterface.instFunction

/-- Weighted query cost distinguishing input oracle queries (`.inl`) from proof queries (`.inr`). -/
def splitCost {ι₁ ι₂ : Type} {s₁ : OracleSpec.{0, 0} ι₁} {s₂ : OracleSpec.{0, 0} ι₂}
    (wIn wOut : ℕ) : (s₁ + s₂).Domain → ℕ
  | .inl _ => wIn
  | .inr _ => wOut

/-- Field-element cost charging `1` per input oracle query and `0` per proof oracle query. -/
abbrev inputFieldCost {ι₁ ι₂ : Type} {s₁ : OracleSpec.{0, 0} ι₁} {s₂ : OracleSpec.{0, 0} ι₂} :
    (s₁ + s₂).Domain → ℕ := splitCost 1 0

/-- Field-element cost charging `0` per input oracle query and `1` per proof oracle query. -/
abbrev proofFieldCost {ι₁ ι₂ : Type} {s₁ : OracleSpec.{0, 0} ι₁} {s₂ : OracleSpec.{0, 0} ι₂} :
    (s₁ + s₂).Domain → ℕ := splitCost 0 1

/-- Suffix protocol specification for rounds `rs` following head row `r`.
Follows Construction 5.2 challenge order:
`oracle gᵢ → challenge r_out → message βᵢ → challenge r_comb → challenge r_shift → message ans`
`→ challenge r_fold`. -/
def stirTailSpec (s : ℕ) : Row F → List (Row F) → OracleProtocolSpec
  | r, [] =>
    .message (Fin (2 ^ (r.e - r.k)) → F) fun _ =>
    .challenge (Fin r.t → Fin (2 ^ (r.n - r.k))) .done
  | r, b :: bs =>
    .oracle (Fin (2 ^ b.n) → F) OracleInterface.instFunction <|
    .challenge (Fin s → Outside b) <|
    .message (Fin s → F) fun _ =>
    .challenge F <|
    .challenge (Fin r.t → Fin (2 ^ (r.n - r.k))) <|
    .message (Fin r.t → F) fun _ =>
    .challenge F <|
    stirTailSpec s b bs

/-- Full Construction 5.2 `OracleProtocolSpec` for initial row `r₀` and tail rounds `rs`. -/
def stirSpec (s : ℕ) (r₀ : Row F) (rs : List (Row F)) : OracleProtocolSpec :=
  .challenge F (stirTailSpec s r₀ rs)

/-- `M = 0` specialization of Construction 5.2 (`rs = []`). -/
abbrev stirSpec0 (s : ℕ) (r₀ : Row F) : OracleProtocolSpec :=
  stirSpec s r₀ []

/-- Field-element proof query budget for suffix rounds `rs`. -/
def suffixFieldBudget : List (Row F) → ℕ
  | [] => 0
  | b :: bs => b.t * 2 ^ b.k + suffixFieldBudget bs

/-- Scan `js` fiber queries of row `r` using query function `read1`,
tracking cumulative boolean validity `ok` so rejecting runs STILL execute all remaining queries. -/
def scanFibers {ι : Type} {spec : OracleSpec.{0, 0} ι} (r : Row F)
    (read1 : Fin (2 ^ r.n) → OracleComp spec F)
    (v : F → F → F) (α : F)
    (z : Fin r.t → Fin (2 ^ (r.n - r.k)))
    (ans : Fin r.t → F) :
    List (Fin r.t) → Bool → OracleComp spec Bool
  | [], ok => pure ok
  | j :: rest, ok => do
    let u ← readFin (fun t => read1 (fiber r (z j) t)) (List.finRange (2 ^ r.k)) (fun _ => 0)
    let hit : Bool := decide (foldValue r (z j) v α u = ans j)
    scanFibers r read1 v α z ans rest (ok && hit)

/-- `scanFibers` always executes at most `js.length * (2 ^ r.k * c)` query cost. -/
theorem scanFibers_worstCaseCostBound {ι : Type} {spec : OracleSpec.{0, 0} ι}
    {cm : spec.Domain → ℕ} {c : ℕ} (r : Row F)
    {read1 : Fin (2 ^ r.n) → OracleComp spec F}
    (h1 : ∀ i, WorstCaseCostBound (read1 i) cm c)
    (v : F → F → F) (α : F)
    (z : Fin r.t → Fin (2 ^ (r.n - r.k)))
    (ans : Fin r.t → F) :
    ∀ (js : List (Fin r.t)) (ok : Bool),
      WorstCaseCostBound (scanFibers r read1 v α z ans js ok) cm (js.length * (2 ^ r.k * c))
  | [], ok => by
    simp [scanFibers]
  | j :: rest, ok => by
    simp only [scanFibers, List.length_cons, Nat.succ_mul]
    rw [show rest.length * (2 ^ r.k * c) + 2 ^ r.k * c =
        2 ^ r.k * c + rest.length * (2 ^ r.k * c) by omega]
    have hfib : WorstCaseCostBound
        (readFin (fun t => read1 (fiber r (z j) t)) (List.finRange (2 ^ r.k)) (fun _ => 0))
        cm (2 ^ r.k * c) := by
      simpa [List.length_finRange] using
        readFin_worstCaseCostBound (fun t => h1 (fiber r (z j) t))
          (List.finRange (2 ^ r.k)) (fun _ => 0)
    exact hfib.bind fun u =>
      scanFibers_worstCaseCostBound r h1 v α z ans rest
        (ok && decide (foldValue r (z j) v α u = ans j))

/-- Noncomputable Boolean decision helper avoiding file-wide `open scoped Classical`. -/
noncomputable def propDecide (P : Prop) : Bool :=
  @decide P (Classical.propDecidable P)

/-- Recursive verifier decision over `stirTailSpec` parameterized by ambient query routes
`qCur` (current row's oracle) and `qMsgs` (all subsequent prover message oracles). -/
def verifyTail {ι : Type} {ambient : OracleSpec.{0, 0} ι}
    (s : ℕ) : (r : Row F) → (rs : List (Row F)) →
    (view : ViewTranscript (stirTailSpec s r rs)) →
    (qCur : Fin (2 ^ r.n) → OracleComp ambient F) →
    (qMsgs : QueryImpl
      (oracleMessageSpec (stirTailSpec s r rs) (Generic.Transcript.path view))
      (OracleComp ambient)) →
    (v : F → F → F) → (α : F) → (ok : Bool) →
    OracleComp ambient (Option Unit)
  | r, [], ⟨p, ⟨z, ⟨⟩⟩⟩, qCur, _, v, α, ok => do
    let ok' ← scanFibers r qCur v α z
      (fun j => evalVec p (subpoint r (z j))) (List.finRange r.t) ok
    pure (if ok' then some () else none)
  | r, b :: bs, ⟨(), ⟨o, ⟨β, ⟨c, ⟨z, ⟨ans, ⟨α', rest⟩⟩⟩⟩⟩⟩⟩, qCur, qMsgs, v, α, ok => do
    let R := constraints r b o β z ans
    let ok1 := ok && propDecide (consistent R)
    let ok2 ← scanFibers r qCur v α z ans (List.finRange r.t) ok1
    let qNext : Fin (2 ^ b.n) → OracleComp ambient F := fun i => qMsgs (.inl i)
    let qRest : QueryImpl
        (oracleMessageSpec (stirTailSpec s b bs) (Generic.Transcript.path rest))
        (OracleComp ambient) :=
      ⟨fun q => qMsgs (.inr q)⟩
    verifyTail s b bs rest qNext qRest (virtualWord R c) α' ok2

/-- Exact `WorstCaseCostBound` of `verifyTail` for any ambient cost function `cm`. -/
theorem verifyTail_worstCaseCostBound {ι : Type} {ambient : OracleSpec.{0, 0} ι}
    {cm : ambient.Domain → ℕ} {wCur wProof : ℕ} (s : ℕ) :
    ∀ (r : Row F) (rs : List (Row F))
      (view : ViewTranscript (stirTailSpec s r rs))
      (qCur : Fin (2 ^ r.n) → OracleComp ambient F)
      (qMsgs : QueryImpl
        (oracleMessageSpec (stirTailSpec s r rs) (Generic.Transcript.path view))
        (OracleComp ambient))
      (_ : ∀ i, WorstCaseCostBound (qCur i) cm wCur)
      (_ : ∀ q, WorstCaseCostBound (qMsgs q) cm wProof)
      (v : F → F → F) (α : F) (ok : Bool),
      WorstCaseCostBound (verifyTail s r rs view qCur qMsgs v α ok) cm
        (r.t * (2 ^ r.k * wCur) + suffixFieldBudget rs * wProof)
  | r, [], ⟨p, ⟨z, ⟨⟩⟩⟩, qCur, _, hCur, _, v, α, ok => by
    simp only [verifyTail, suffixFieldBudget, zero_mul, add_zero]
    have hscan := scanFibers_worstCaseCostBound r hCur v α z
      (fun j => evalVec p (subpoint r (z j))) (List.finRange r.t) ok
    have hpure : ∀ b : Bool,
        WorstCaseCostBound
          (pure (if b then some () else none) : OracleComp ambient (Option Unit)) cm 0 :=
      fun b => worstCaseCostBound_pure_zero cm _
    simpa [List.length_finRange] using hscan.bind hpure
  | r, b :: bs, ⟨(), ⟨o, ⟨β, ⟨c, ⟨z, ⟨ans, ⟨α', rest⟩⟩⟩⟩⟩⟩⟩, qCur, qMsgs, hCur, hMsgs, v, α, ok =>
    by
    simp only [verifyTail, suffixFieldBudget]
    let R := constraints r b o β z ans
    have hscan : WorstCaseCostBound
        (scanFibers r qCur v α z ans (List.finRange r.t) (ok && propDecide (consistent R)))
        cm (r.t * (2 ^ r.k * wCur)) := by
      simpa [List.length_finRange] using scanFibers_worstCaseCostBound r hCur v α z ans
        (List.finRange r.t) (ok && propDecide (consistent R))
    have ih := verifyTail_worstCaseCostBound s b bs rest
      (fun i => qMsgs (.inl i)) ⟨fun q => qMsgs (.inr q)⟩
      (fun i => hMsgs (.inl i)) (fun q => hMsgs (.inr q))
      (virtualWord R c) α'
    have hbd := hscan.bind ih
    have heq :
        r.t * (2 ^ r.k * wCur) + (b.t * (2 ^ b.k * wProof) + suffixFieldBudget bs * wProof) =
        r.t * (2 ^ r.k * wCur) + (b.t * 2 ^ b.k + suffixFieldBudget bs) * wProof := by
      ring
    rwa [heq] at hbd

/-- Concrete native `OracleVerifier` for STIR Construction 5.2 (arbitrary `M`, including `0`). -/
def stirVerifier (s : ℕ) (r₀ : Row F) (rs : List (Row F)) :
    OracleVerifier (stirSpec s r₀ rs) Unit Unit (wordBundle r₀) OracleBundle.empty where
  verify _ view :=
    match view with
    | ⟨α₀, rest⟩ =>
      let P := ((wordBundle r₀).spec +
        (oracleMessageBundle (stirTailSpec s r₀ rs)
          (Generic.Transcript.path rest)).spec).toPFunctor
      OptionT.mk <|
        verifyTail s r₀ rs rest
          (fun i => PFunctor.FreeM.lift (P := P) (Sum.inl i))
          ⟨fun q => PFunctor.FreeM.lift (P := P) (Sum.inr q)⟩
          (fun _ y => y) α₀ true
  outputMap _ _ := OracleMap.toEmpty _

/-- **Main Input Query Bound (Theorem 5.1 clause, field elements):**
on every view and every completed execution path (accepting OR rejecting),
`stirVerifier` makes at most `r₀.t * 2 ^ r₀.k` queries to the input oracle `f₀`. -/
theorem stirVerifier_input_cost (s : ℕ) (r₀ : Row F) (rs : List (Row F))
    (view : ViewTranscript (stirSpec s r₀ rs)) :
    WorstCaseCostBound ((stirVerifier s r₀ rs).verify () view).run
      inputFieldCost (r₀.t * 2 ^ r₀.k) := by
  rcases view with ⟨α₀, rest⟩
  simp only [stirVerifier, OptionT.run_mk]
  let P := ((wordBundle r₀).spec +
    (oracleMessageBundle (stirTailSpec s r₀ rs)
      (Generic.Transcript.path rest)).spec).toPFunctor
  have h := verifyTail_worstCaseCostBound (wCur := 1) (wProof := 0) (cm := inputFieldCost)
    s r₀ rs rest
    (fun i => PFunctor.FreeM.lift (P := P) (Sum.inl i))
    ⟨fun q => PFunctor.FreeM.lift (P := P) (Sum.inr q)⟩
    (fun i => by
      intro p
      obtain ⟨r, tail⟩ := p
      change inputFieldCost (Sum.inl i) + 0 ≤ 1
      simp [inputFieldCost, splitCost])
    (fun q => by
      intro p
      obtain ⟨r, tail⟩ := p
      change inputFieldCost (Sum.inr q) + 0 ≤ 0
      simp [inputFieldCost, splitCost])
    (fun _ y => y) α₀ true
  have hbd : r₀.t * (2 ^ r₀.k * 1) + suffixFieldBudget rs * 0 = r₀.t * 2 ^ r₀.k := by ring
  rw [hbd] at h
  exact h

/-- **Main Proof Query Bound (Theorem 5.1 clause, field elements):**
on every view and every completed execution path (accepting OR rejecting),
`stirVerifier` makes at most `∑ b ∈ rs, b.t * 2 ^ b.k` queries to the prover message oracles. -/
theorem stirVerifier_proof_cost (s : ℕ) (r₀ : Row F) (rs : List (Row F))
    (view : ViewTranscript (stirSpec s r₀ rs)) :
    WorstCaseCostBound ((stirVerifier s r₀ rs).verify () view).run
      proofFieldCost (suffixFieldBudget rs) := by
  rcases view with ⟨α₀, rest⟩
  simp only [stirVerifier, OptionT.run_mk]
  let P := ((wordBundle r₀).spec +
    (oracleMessageBundle (stirTailSpec s r₀ rs)
      (Generic.Transcript.path rest)).spec).toPFunctor
  have h := verifyTail_worstCaseCostBound (wCur := 0) (wProof := 1) (cm := proofFieldCost)
    s r₀ rs rest
    (fun i => PFunctor.FreeM.lift (P := P) (Sum.inl i))
    ⟨fun q => PFunctor.FreeM.lift (P := P) (Sum.inr q)⟩
    (fun i => by
      intro p
      obtain ⟨r, tail⟩ := p
      change proofFieldCost (Sum.inl i) + 0 ≤ 0
      simp [proofFieldCost, splitCost])
    (fun q => by
      intro p
      obtain ⟨r, tail⟩ := p
      change proofFieldCost (Sum.inr q) + 0 ≤ 1
      simp [proofFieldCost, splitCost])
    (fun _ y => y) α₀ true
  have hbd : r₀.t * (2 ^ r₀.k * 0) + suffixFieldBudget rs * 1 = suffixFieldBudget rs := by ring
  rw [hbd] at h
  exact h

/-! ### Exhaustive Whole-Oracle Verifier Negative Regression Test (`Issue #1292`) -/

/-- The `M = 0` exhaustive whole-oracle verifier from Issue #1292:
it ignores all challenges, reads ALL `2 ^ r₀.n` coordinates of `f₀` via `.inl`,
and accepts iff `f₀ ∈ code(r₀)`. Every path completes returning `some ()` or `none`. -/
def exhaustiveVerifier0 (s : ℕ) (r₀ : Row F) :
    OracleVerifier (stirSpec0 s r₀) Unit Unit (wordBundle r₀) OracleBundle.empty where
  verify _ view :=
    let specAll := (pathBundle (wordBundle r₀) (stirSpec0 s r₀) view.path).spec
    OptionT.mk do
      let f ← readFin (fun i => specAll.query (.inl i)) (List.finRange (2 ^ r₀.n)) (fun _ => 0)
      pure (if propDecide (isCode r₀ f) then some () else none)
  outputMap _ _ := OracleMap.toEmpty _

/-- `exhaustiveVerifier0` achieves exact completeness and zero-error soundness on `isCode`. -/
theorem exhaustiveVerifier0_verifyWith_iff (s : ℕ) (r₀ : Row F)
    (view : ViewTranscript (stirSpec0 s r₀))
    (f₀ : Fin (2 ^ r₀.n) → F) :
    (exhaustiveVerifier0 s r₀).verifyWith () view (f₀, ()) = some () ↔ isCode r₀ f₀ := by
  simp only [OracleVerifier.verifyWith, exhaustiveVerifier0, OptionT.run_mk,
    simulateQ_bind, simulateQ_pure]
  let b := pathBundle (wordBundle r₀) (stirSpec0 s r₀) (Generic.Transcript.path view)
  have hread :
      simulateQ (b.answer (f₀, ()))
        (readFin (fun i => liftM (b.spec.query (.inl i)))
          (List.finRange (2 ^ r₀.n)) (fun _ => 0)) = f₀ := by
    rw [simulateQ_readAll]
    funext i
    rfl
  rw [hread]
  by_cases hc : isCode r₀ f₀ <;> simp [propDecide, hc, pure, bind]

/-- **Regression Separation (Issue #1292 "Done when"):**
whenever `r₀.t * 2 ^ r₀.k < 2 ^ r₀.n`, `exhaustiveVerifier0` VIOLATES the STIR input
query bound `WorstCaseCostBound _ inputFieldCost (r₀.t * 2 ^ r₀.k)`! -/
theorem exhaustiveVerifier0_violates_query_bound (s : ℕ) (r₀ : Row F)
    (view : ViewTranscript (stirSpec0 s r₀))
    (hlt : r₀.t * 2 ^ r₀.k < 2 ^ r₀.n) :
    ¬ WorstCaseCostBound ((exhaustiveVerifier0 s r₀).verify () view).run
        inputFieldCost (r₀.t * 2 ^ r₀.k) := by
  intro hbound
  obtain ⟨p, hch⟩ := readFin_exists_path_charge
    (spec := (pathBundle (wordBundle r₀) (stirSpec0 s r₀) (Generic.Transcript.path view)).spec)
    (cm := inputFieldCost) (c := 1)
    (fun i => (.inl i)) (fun _ => rfl) (fun _ => rfl)
    (fun f => if propDecide (isCode r₀ f) then some () else none)
    (List.finRange (2 ^ r₀.n)) (fun _ => 0)
  have hle := hbound p
  have heq_len : (List.finRange (2 ^ r₀.n)).length * 1 = 2 ^ r₀.n := by simp
  rw [heq_len] at hch
  change PFunctor.FreeM.Path.charge inputFieldCost _ p ≤ r₀.t * 2 ^ r₀.k at hle
  omega

/-! ### `M = 0` Round-by-Round Soundness Challenge-Count Bridge -/

/-- Exact `M = 0` challenge count lemma: if at most `b` points of `Fin (2 ^ (r₀.n - r₀.k))`
accept the folded check, the count of accepting `r₀.t`-tuples is `b ^ r₀.t`. -/
theorem m0_fin_accept_card_eq {N t : ℕ} (good : Fin N → Prop) [DecidablePred good] :
    (univ.filter (fun z : Fin t → Fin N => ∀ j, good (z j))).card =
      (univ.filter good).card ^ t := by
  let S : Finset (Fin N) := univ.filter good
  have hbij : (univ.filter (fun z : Fin t → Fin N => ∀ j, good (z j))) =
      Fintype.piFinset (fun _ : Fin t => S) := by
    ext z
    simp [S, Fintype.mem_piFinset]
  rw [hbij, Fintype.card_piFinset, prod_const, card_fin]

#print axioms empty_quotient
#print axioms incidence_bound
#print axioms separate_draws_card
#print axioms stirVerifier_input_cost
#print axioms stirVerifier_proof_cost
#print axioms exhaustiveVerifier0_verifyWith_iff
#print axioms exhaustiveVerifier0_violates_query_bound
#print axioms m0_fin_accept_card_eq

end StirNative
