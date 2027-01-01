/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks, Quang Dao
-/
module

public import ArkLib.Interactive.Choreo.Completeness
public import ArkLib.ProofSystem.Fri.Protocol

/-!
# Completeness of FRI

This file proves that FRI (`Fri.fri`) is perfectly complete on codewords. Suppose the
input word is the evaluation on `ω` of a polynomial of degree less than `2 ^ (∑ j, s j) * d`, and
the folds fit in the domain (`∑ j, s j ≤ n`). Then every honest run of the block accepts, and the
output satisfies `finalRel`.

The output relation `finalRel` relates the whole word history to a list of folded polynomials.
It also states that the prover's final witness is the public final polynomial. The output oracle
answers every point of `F`, and `finalRel` states that each later word equals its polynomial on all
of `F`. The theorem holds for every challenge oracle, stateful or not, not only for uniform
challenges. The module `ArkLib.ProofSystem.Fri.CloseCompleteness` extends the result to input
words within relative distance `δ` of a codeword, with the completeness error
`completenessError s δ l`.

Each round is proved perfectly complete on its own (`Choreo.PerfectlyComplete`), a statement about
the support of the honest run. `Choreo.PerfectlyComplete.repeatUp` composes the fold rounds,
through the relations `foldRel i`, in front of the final fold and the query round, which
`Choreo.PerfectlyComplete.bind` composes. `Choreo.PerfectlyComplete.completeness` turns the result
into completeness with error `0` of the oracle reduction of `fri`.

## Main definitions

* `Fri.FoldsWith`: a list of polynomials in which each is the fold of the one before it.
* `Fri.foldRel`: the relation after `i` fold rounds. The words are evaluations of a list of
  polynomials that fold into each other, and the prover holds the last one. At boundary `0` it
  says that the input word is a codeword (`mem_foldRel_zero`).
* `Fri.finalRel`: the relation after the final fold, which also fixes the final polynomial
  and bounds its degree by `d`.

## Main results

* `Fri.foldRound_perfectlyComplete`: a fold round takes `foldRel i` to `foldRel (i + 1)`.
* `Fri.finalFold_perfectlyComplete`: the final fold takes `foldRel k` to `finalRel`.
* `Fri.foldConsistent_eq_true_of_fiber`: the fold checks of a query pass when the input word agrees
  with the first polynomial on the fiber that the query reads at level `0`.
* `Fri.foldConsistent_eq_true`: honest words pass every fold check.
* `Fri.queryRound_perfectlyComplete`: the query round keeps `finalRel`.
* `Fri.fri_perfectlyComplete`: every honest run of `fri` from `foldRel 0` accepts and ends
  in `finalRel`.
* `Fri.fri_completeness`: the oracle reduction of `fri` is complete with error `0` from
  `foldRel 0` to `finalRel`, for every challenge oracle.

## Implementation notes

`Choreo.PerfectlyComplete.repeatUp` indexes the relations of a loop by `ℕ`. The wrapper
`foldRelNat` gives it `foldRel i` at the boundaries `i ≤ k`, and the empty relation after them,
where no round of FRI runs (`foldRelNat_of_lt`). The theorems `foldRound_completeness`,
`finalFold_completeness` and `queryRound_completeness` state the completeness of each round alone,
for every stateless challenge implementation.
-/

@[expose] public section

namespace Fri

open Interactive Interactive.Choreo Interaction Domain CompPoly OracleComp
open CompPoly.CPolynomial.FoldingPolynomial (cpolyFold cpolyFold_natDegree_le)

variable {F : Type} [Field F] [DecidableEq F]
variable {n k : ℕ} (ω : SmoothCosetFftDomain n F) (s : Fin (k + 1) → ℕ+)
  (hs : ∑ j, (s j : ℕ) ≤ n) (d : ℕ+)

/-- `FoldsWith s h α Q`: each polynomial of `Q` after the first is the fold of the one before it
with the challenge of its round, `Q (j + 1) = fold s j (Q j) (α j)`. -/
def FoldsWith {i : ℕ} (h : i ≤ k + 1) (α : Fin i → F) (Q : Fin (i + 1) → CPolynomial F) : Prop :=
  ∀ j : Fin i, Q j.succ = fold s (Fin.castLE h j) (Q j.castSucc) (α j)

/-- **The relation at boundary `i`**, after `i` fold rounds, between the challenges `α`, the words
`w` and the prover's polynomial `p`. There are polynomials `Q 0, …, Q i` that meet four
conditions. Each is the fold of the one before it, and the input word `w 0` agrees with `Q 0` on
the domain `ω`. Every later word `w j` is the evaluation map of `Q j`. Finally, `p` is `Q i` and
has degree less than `foldingDegree s d i`. At boundary `0` this says that the input word is the
evaluation of `p` on `ω` and that `p` has degree less than `2 ^ (∑ j, s j) * d`
(`mem_foldRel_zero`). -/
def foldRel (i : Fin (k + 1)) :
    Set (((Fin i → F) × (Fin (i + 1) → F → F)) × CPolynomial F) :=
  {x | ∃ Q : Fin (i + 1) → CPolynomial F, FoldsWith s i.isLt.le x.1.1 Q ∧
    (∀ z, x.1.2 0 (ω z) = (Q 0).eval (ω z)) ∧
    (∀ j : Fin i, x.1.2 j.succ = fun y => (Q j.succ).eval y) ∧
    x.2 = Q (Fin.last i) ∧ x.2.natDegree < foldingDegree s d i.castSucc}

/-- At boundary `0`, the relation says that the input word is the evaluation of `p` on `ω` and
that `p` has degree less than `foldingDegree s d 0 = 2 ^ (∑ j, s j) * d`. -/
theorem mem_foldRel_zero (α : Fin 0 → F) (w : Fin 1 → F → F) (p : CPolynomial F) :
    ((α, w), p) ∈ foldRel ω s d 0 ↔
      (∀ z, w 0 (ω z) = p.eval (ω z)) ∧ p.natDegree < foldingDegree s d 0 := by
  constructor
  · rintro ⟨Q, -, hw, -, rfl, hdeg⟩
    exact ⟨hw, hdeg⟩
  · rintro ⟨hw, hdeg⟩
    exact ⟨fun _ => p, fun j => j.elim0, hw, fun j => j.elim0, rfl, hdeg⟩

/-- Folding in round `j` divides the degree bound by `2 ^ s j`. -/
theorem natDegree_fold_lt (j : Fin (k + 1)) {p : CPolynomial F} (β : F)
    (hp : p.natDegree < foldingDegree s d j.castSucc) :
    (fold s j p β).natDegree < foldingDegree s d j.succ := by
  rw [foldingDegree_castSucc] at hp
  exact cpolyFold_natDegree_le.trans_lt (Nat.div_lt_of_lt_mul hp)

/-- Appending a fold to a list of folds keeps it a list of folds. -/
theorem FoldsWith.snoc {i : ℕ} (h : i + 1 ≤ k + 1) {α : Fin i → F}
    {Q : Fin (i + 1) → CPolynomial F} (hQ : FoldsWith s (Nat.le_of_succ_le h) α Q) (β : F) :
    FoldsWith s h (Fin.snoc α β)
      (Fin.snoc (α := fun _ => CPolynomial F) Q (fold s ⟨i, h⟩ (Q (Fin.last i)) β)) := by
  intro j
  induction j using Fin.lastCases with
  | last => simp only [Fin.succ_last, Fin.snoc_last, Fin.snoc_castSucc]; rfl
  | cast j => simp only [Fin.succ_castSucc, Fin.snoc_castSucc]; exact hQ j

/-- **The honest fold round keeps the relation** from boundary `i` to boundary `i + 1`. With the
challenge `β`, the new word and the new polynomial are both `fold s i p β`. -/
theorem foldRel_succ (i : Fin k) {α : Fin i → F} {w : Fin (i + 1) → F → F} {p : CPolynomial F}
    (h : ((α, w), p) ∈ foldRel ω s d i.castSucc) (β : F) :
    ((Fin.snoc α β, Fin.snoc (α := fun _ => F → F) w fun y => (fold s i.castSucc p β).eval y),
      fold s i.castSucc p β) ∈ foldRel ω s d i.succ := by
  obtain ⟨Q, hQ, hw0, hw, rfl, hdeg⟩ := h
  refine ⟨Fin.snoc (α := fun _ => CPolynomial F) Q (fold s i.castSucc (Q (Fin.last i)) β),
    FoldsWith.snoc s i.succ.isLt.le hQ β, fun z => ?_, fun j => ?_,
    (Fin.snoc_last (α := fun _ => CPolynomial F) (p := Q) _).symm,
    natDegree_fold_lt s d i.castSucc β hdeg⟩
  · change Fin.snoc (α := fun _ => F → F) w (fun y => (fold s i.castSucc (Q (Fin.last i)) β).eval y)
      (Fin.castSucc (0 : Fin (i + 1))) (ω z) = _
    rw [Fin.snoc_castSucc]
    exact hw0 z
  · induction j using Fin.lastCases with
    | last =>
      change Fin.snoc (α := fun _ => F → F) w _ (Fin.last (i + 1)) =
        fun y => (Fin.snoc (α := fun _ => CPolynomial F) (n := i + 1) Q _ (Fin.last (i + 1))).eval y
      rw [Fin.snoc_last, Fin.snoc_last]
      rfl
    | cast j => simp only [Fin.succ_castSucc, Fin.snoc_castSucc]; exact hw j

/-- **Perfect completeness of fold round `i`**: every honest run of the round accepts. The round
takes the relation at boundary `i` to the relation at boundary `i + 1` (`foldRel_succ`). -/
theorem foldRound_perfectlyComplete (i : Fin k) :
    PerfectlyComplete (foldRound s i) (foldRel ω s d i.castSucc) (foldRel ω s d i.succ) := by
  rintro ⟨α, w⟩ p hrel obs hobs
  simp only [Choreo.jointRun, foldRound, withInputOracles, Choreo.jointRunAux_challenge,
    Choreo.jointRunAux_sendOracle, Choreo.jointRunAux_proverUpdate, Choreo.jointRunAux_finish,
    Choreo.liftUnif_pure, pure_bind, simulateQ_pure, support_bind, support_pure,
    Set.mem_iUnion, Set.mem_singleton_iff, exists_prop] at hobs
  obtain ⟨β, -, rfl⟩ := hobs
  exact ⟨rfl, foldRel_succ ω s d i hrel β⟩

/-- **Completeness of fold round `i`**, with error `0` for every stateless challenge
implementation (`foldRound_perfectlyComplete`). -/
theorem foldRound_completeness (i : Fin k)
    (challenges : QueryImpl (challengeSpec oracleRoles (foldProtocolSpec F)) ProbComp) :
    (Choreo.oracleReduction (foldRound s i)).completenessUsing challenges
      (foldRel ω s d i.castSucc) (foldRel ω s d i.succ) 0 :=
  (foldRound_perfectlyComplete ω s d i).completeness _

/-- **The relation after the final fold**, between the statement `(α, q)`, the words `w` and the
prover's polynomial. There are polynomials `Q 0, …, Q (k + 1)` that meet four conditions. Each is
the fold of the one before it, and the input word `w 0` agrees with `Q 0` on the domain `ω`. Every
later word `w j` is the evaluation map of `Q j`. Finally, `q` is `Q (k + 1)` with degree less than
`d`, and the prover holds `q`. The query round keeps this relation (`queryRound_completeness`). -/
def finalRel : Set ((FinalStatement F k × (Fin (k + 1) → F → F)) × CPolynomial F) :=
  {x | ∃ Q : Fin (k + 2) → CPolynomial F, FoldsWith s le_rfl x.1.1.1 Q ∧
    (∀ z, x.1.2 0 (ω z) = (Q 0).eval (ω z)) ∧
    (∀ j : Fin k, x.1.2 j.succ = fun y => (Q j.succ.castSucc).eval y) ∧
    x.1.1.2 = Q (Fin.last (k + 1)) ∧ x.2 = x.1.1.2 ∧ x.1.1.2.natDegree < d}

/-- **Perfect completeness of the final fold**: the honest final polynomial `fold s k p β` has
degree less than `foldingDegree s d (k + 1) = d` (`natDegree_fold_lt`). The degree check therefore
passes, and the relation `finalRel` holds. -/
theorem finalFold_perfectlyComplete :
    PerfectlyComplete (finalFold s d) (foldRel ω s d (Fin.last k)) (finalRel ω s d) := by
  rintro ⟨α, w⟩ p hrel obs hobs
  simp only [Choreo.jointRun, finalFold, withInputOracles, Choreo.jointRunAux_challenge,
    Choreo.jointRunAux_send, Choreo.jointRunAux_proverUpdate, Choreo.jointRunAux_finish,
    Choreo.liftUnif_pure, pure_bind, simulateQ_pure, support_bind, support_pure, Set.mem_iUnion,
    Set.mem_singleton_iff, exists_prop, VerifierComp.eval_monadBind, VerifierComp.eval_check,
    VerifierComp.eval_monadPure] at hobs
  obtain ⟨β, -, rfl⟩ := hobs
  obtain ⟨Q, hQ, hw0, hw, rfl, hdeg⟩ := hrel
  have hq := natDegree_fold_lt s d (Fin.last k) β hdeg
  rw [Fin.succ_last, foldingDegree_last] at hq
  refine ⟨by simpa using hq,
    Fin.snoc (α := fun _ => CPolynomial F) Q (fold s (Fin.last k) (Q (Fin.last k)) β),
    FoldsWith.snoc s le_rfl hQ β, fun z => ?_, fun j => ?_, ?_, rfl, hq⟩
  · change w 0 (ω z) = (Fin.snoc (α := fun _ => CPolynomial F) (n := k + 1) Q _
      (Fin.castSucc 0)).eval (ω z)
    rw [Fin.snoc_castSucc]
    exact hw0 z
  · change w j.succ = fun y => (Fin.snoc (α := fun _ => CPolynomial F) (n := k + 1) Q _
      (Fin.castSucc j.succ)).eval y
    rw [Fin.snoc_castSucc]
    exact hw j
  · change _ = Fin.snoc (α := fun _ => CPolynomial F) (n := k + 1) Q _ (Fin.last (k + 1))
    rw [Fin.snoc_last]
    rfl

/-- **Completeness of the final fold**, with error `0` for every stateless challenge implementation
(`finalFold_perfectlyComplete`). -/
theorem finalFold_completeness
    (challenges : QueryImpl (challengeSpec oracleRoles (finalProtocolSpec F)) ProbComp) :
    (Choreo.oracleReduction (finalFold s d)).completenessUsing challenges
      (foldRel ω s d (Fin.last k)) (finalRel ω s d) 0 :=
  (finalFold_perfectlyComplete ω s d).completeness _

/-- **The fold checks of a query pass when the input word agrees on its first fiber.** Let the
words be the evaluations of polynomials `Q 0, …, Q (k + 1)` that fold into each other with the
challenges `α`, except for the input word `w 0`. Suppose `w 0` agrees with `Q 0` on the `2 ^ s 0`
points that the query `z` reads at level `0`. If the folds fit in the domain, the check of `z` at
every level `i` passes. The check reads the values of `Q i` on the fiber of `z`. The folded value
is the value of `Q (i + 1)` at the next point. `roundConsistencyCheck_eq_true_of_pow_eq` therefore
applies. -/
theorem foldConsistent_eq_true_of_fiber {α : Fin (k + 1) → F}
    {w : Fin (k + 1) → F → F} {Q : Fin (k + 2) → CPolynomial F} (hQ : FoldsWith s le_rfl α Q)
    (hw : ∀ j : Fin k, w j.succ = fun y => (Q j.succ.castSucc).eval y) (z : Fin (2 ^ n))
    (hw0 : ∀ t, w 0 (fiberPoint ω s hs z 0 t) = (Q 0).eval (fiberPoint ω s hs z 0 t))
    (i : Fin (k + 1)) :
    foldConsistent ω s hs w α (Q (Fin.last (k + 1))) z i = true := by
  have hval (t : Fin (2 ^ (s i : ℕ))) :
      w i (fiberPoint ω s hs z i t) = (Q i.castSucc).eval (fiberPoint ω s hs z i t) := by
    cases i using Fin.cases with
    | zero => exact hw0 t
    | succ j => exact congrFun (hw j) _
  have hnext : (if h : (i : ℕ) < k then w ⟨i + 1, by omega⟩ (foldPoint ω s z i)
      else (Q (Fin.last (k + 1))).eval (foldPoint ω s z i)) =
        (Q i.succ).eval (foldPoint ω s z i) := by
    split_ifs with h
    · exact congrFun (hw ⟨i, h⟩) _
    · obtain rfl : i = Fin.last k := Fin.ext (by have := i.isLt; simp only [Fin.val_last]; omega)
      rw [Fin.succ_last]
  have hcheck := RoundConsistency.roundConsistencyCheck_eq_true_of_pow_eq
    ⟨fiberPoint ω s hs z i, fiberPoint_injective ω s hs z i⟩ (Q i.castSucc)
    (fiberPoint ω s hs z i 0) (α i) fun t => by
      simp only [Function.Embedding.coeFn_mk]
      rw [fiberPoint_pow, fiberPoint_pow]
  rw [fiberPoint_pow] at hcheck
  rw [foldConsistent, hnext, hQ i]
  simp only [hval]
  exact hcheck

/-- **Honest words pass every fold check.** Let the words be the evaluations of polynomials
`Q 0, …, Q (k + 1)` that fold into each other with the challenges `α`. If the folds fit in the
domain, the check of every query `z` at every level `i` passes. Each point that `z` reads at level
`0` is a point `ω v` of the domain, where `w 0` agrees with `Q 0`, so
`foldConsistent_eq_true_of_fiber` applies. -/
theorem foldConsistent_eq_true {α : Fin (k + 1) → F}
    {w : Fin (k + 1) → F → F} {Q : Fin (k + 2) → CPolynomial F} (hQ : FoldsWith s le_rfl α Q)
    (hw0 : ∀ z, w 0 (ω z) = (Q 0).eval (ω z))
    (hw : ∀ j : Fin k, w j.succ = fun y => (Q j.succ.castSucc).eval y)
    (z : Fin (2 ^ n)) (i : Fin (k + 1)) :
    foldConsistent ω s hs w α (Q (Fin.last (k + 1))) z i = true := by
  refine foldConsistent_eq_true_of_fiber ω s hs hQ hw z (fun t => ?_) i
  obtain ⟨v, hv⟩ : ∃ v, fiberPoint ω s hs z 0 t = ω v ^ 2 ^ foldingPrefix s (Fin.castSucc 0) :=
    ⟨_, subdomain_apply_eq_pow ω _ _⟩
  rw [Fin.castSucc_zero, foldingPrefix_zero, pow_zero, pow_one] at hv
  rw [hv]
  exact hw0 v

/-- **Perfect completeness of the query round**, when the folds fit in the domain. The honest
words pass every fold check, and the relation `finalRel` holds after the round as before. -/
theorem queryRound_perfectlyComplete (l : ℕ) :
    PerfectlyComplete (queryRound ω s hs l) (finalRel ω s d) (finalRel ω s d) := by
  rintro ⟨⟨α, q⟩, w⟩ p hrel obs hobs
  simp only [Choreo.jointRun, queryRound, withInputOracles, Choreo.jointRunAux_challenge,
    Choreo.jointRunAux_finish, pure_bind, simulateQ_pure, support_bind, support_pure,
    Set.mem_iUnion, Set.mem_singleton_iff, exists_prop, VerifierComp.eval_monadBind,
    eval_checkQueries, VerifierComp.eval_monadPure] at hobs
  obtain ⟨zs, -, rfl⟩ := hobs
  obtain ⟨Q, hQ, hw0, hw, hq, hp, hdeg⟩ := hrel
  dsimp only at hQ hw0 hw hq hp hdeg
  subst hp hq
  refine ⟨?_, Q, hQ, hw0, hw, rfl, rfl, hdeg⟩
  dsimp only
  rw [ite_eq_left]
  simp only [Bool.true_and, List.append_nil, List.all_eq_true, List.mem_flatMap, List.mem_map]
  rintro _ ⟨m, -, i, -, rfl⟩
  exact foldConsistent_eq_true ω s hs hQ hw0 hw (zs m) i

/-- **Completeness of the query round**, with error `0` for every stateless challenge
implementation (`queryRound_perfectlyComplete`). -/
theorem queryRound_completeness (l : ℕ)
    (challenges : QueryImpl (challengeSpec oracleRoles (queryProtocolSpec n l)) ProbComp) :
    (Choreo.oracleReduction (queryRound ω s hs l)).completenessUsing challenges
      (finalRel ω s d) (finalRel ω s d) 0 :=
  (queryRound_perfectlyComplete ω s hs d l).completeness _

/-! ### The whole protocol -/

/-- **The relation at boundary `i`, indexed by `ℕ`**: `foldRel ω s d i` for `i ≤ k`, and the empty
relation after it. The composition theorem `Choreo.PerfectlyComplete.repeatUp` indexes the
boundary relations of a loop by `ℕ`, and this wrapper gives it FRI's relations. Only the
boundaries `0, …, k` occur in FRI (`foldRelNat_of_lt`). -/
def foldRelNat (i : ℕ) : Set (((Fin i → F) × (Fin (i + 1) → F → F)) × CPolynomial F) :=
  if h : i < k + 1 then foldRel ω s d ⟨i, h⟩ else ∅

/-- At a boundary `i ≤ k`, the `ℕ`-indexed relation is `foldRel ω s d i`. -/
theorem foldRelNat_of_lt (i : ℕ) (h : i < k + 1) : foldRelNat ω s d i = foldRel ω s d ⟨i, h⟩ :=
  dite_eq_left h

/-- **Perfect completeness of FRI**: from a codeword (`foldRel ω s d 0`, see `mem_foldRel_zero`),
every honest run of `fri` accepts, and the final relation `finalRel` holds.
`Choreo.PerfectlyComplete.repeatUp` composes the fold rounds (`foldRound_perfectlyComplete`)
through the relations `foldRel ω s d i`. They come before the final fold
(`finalFold_perfectlyComplete`) and the query round (`queryRound_perfectlyComplete`), which
`Choreo.PerfectlyComplete.bind` composes. -/
theorem fri_perfectlyComplete (l : ℕ) :
    PerfectlyComplete (fri ω s hs d l) (foldRel ω s d 0) (finalRel ω s d) := by
  have h := PerfectlyComplete.repeatUp (m := .oracle) (T := fun i => Fin i → F)
    (B := fun i => (historySlot F i).bundle) (W := fun _ => CPolynomial F)
    (p := fun _ => foldProtocolSpec F) k (body := fun i x => foldRound s i x)
    (tail := fun x => (finalFold s d x).bind fun y => queryRound ω s hs l y)
    (foldRelNat ω s d)
    (fun i => by
      rw [foldRelNat_of_lt ω s d i (by omega), foldRelNat_of_lt ω s d (i + 1) (by omega)]
      exact foldRound_perfectlyComplete ω s d i)
    (by
      rw [foldRelNat_of_lt ω s d k (by omega)]
      exact (finalFold_perfectlyComplete ω s d).bind (queryRound_perfectlyComplete ω s hs d l))
  rw [foldRelNat_of_lt ω s d 0 (by omega)] at h
  exact h

/-- **Completeness of FRI**: for every challenge oracle, the oracle reduction of `fri` is complete
with error `0` from a codeword (`foldRel ω s d 0`) to the final relation `finalRel`. The proof is
`fri_perfectlyComplete`. -/
theorem fri_completeness (l : ℕ)
    (oracle : StatefulOracle unifSpec (challengeSpec oracleRoles (friProtocolSpec F n k l))) :
    (Choreo.oracleReduction (fri ω s hs d l)).completenessWithOracle oracle (foldRel ω s d 0)
      (finalRel ω s d) 0 :=
  (fri_perfectlyComplete ω s hs d l).completeness oracle

end Fri
