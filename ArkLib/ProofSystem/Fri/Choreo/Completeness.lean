/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import ArkLib.Interactive.Choreo.Completeness
public import ArkLib.Interactive.Security.Composition.ChainCompleteness
public import ArkLib.ProofSystem.Fri.Choreo.Chain

/-!
# Completeness of FRI

This file proves that FRI (`Fri.Choreo.chain`) is perfectly complete on codewords: if the input
word is the evaluation on `ω` of a polynomial of degree less than `2 ^ (∑ j, s j) * d`, and the
folds fit in the domain (`∑ j, s j ≤ n`), then the honest provers make the verifier accept with
probability one, and the output satisfies `finalRel`. The proof uses no legacy code.

`chain_completeness` is the codeword completeness counterpart of the legacy
`Fri.Spec.perfect_completeness`, not the same statement. The two compare after restricting each
word to its scheduled domain and moving the final polynomial from the legacy oracle slot to the
public statement. They differ as follows:

* **Output relation.** The legacy theorem relates the terminal evaluations at radius zero. Here
  `finalRel` relates the whole word history to a chain of folded polynomials, and it states that
  the prover's final witness is the public final polynomial.
* **Words off their domains.** The output oracle answers every point of `F`, and `finalRel` states
  that each later word equals its polynomial on all of `F`. Two histories that agree on every
  scheduled domain can differ in their exported answers and in membership in `finalRel`.
* **Experiment.** The theorem holds for every stateless challenge implementation
  (`.ofStateless challenges`), not only the uniform draws stored in the chain.
* **Domain size.** The theorem assumes `∑ j, s j ≤ n`. The legacy theorem assumes
  `2 ^ (∑ j, s j) * d ≤ 2 ^ n`, which implies it.

Each stage is proved complete on its own, with `Choreo.oracleReduction_completeness_of_jointRun`.
`provers_complete` composes the stages, and `StageChain.Provers.completeness` turns that into the
completeness of the chain reduction.

## Main definitions

* `Fri.Choreo.FoldsWith`: a list of polynomials in which each is the fold of the one before it.
* `Fri.Choreo.foldRel`: the relation after `i` fold rounds. The words are evaluations of a list of
  polynomials that fold into each other, and the prover holds the last one. At boundary `0` it
  says that the input word is a codeword (`mem_foldRel_zero`).
* `Fri.Choreo.finalRel`: the relation after the final fold, which also fixes the final polynomial
  and bounds its degree by `d`.
* `Fri.Choreo.provers`: the honest provers of the chain.

## Main results

* `Fri.Choreo.foldRound_completeness`: a fold round takes `foldRel i` to `foldRel (i + 1)`.
* `Fri.Choreo.finalFold_completeness`: the final fold takes `foldRel k` to `finalRel`.
* `Fri.Choreo.foldConsistent_eq_true`: honest words pass every fold check.
* `Fri.Choreo.queryRound_completeness`: the query round keeps `finalRel`.
* `Fri.Choreo.provers_complete`: the honest provers are complete with error `0`.
* `Fri.Choreo.chain_completeness`: the chain is perfectly complete from `foldRel 0` to
  `finalRel`.
-/

@[expose] public section

namespace Fri.Choreo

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
`w` and the prover's polynomial `p`. There are polynomials `Q 0, …, Q i` such that each is the fold
of the one before it, the input word `w 0` agrees with `Q 0` on the domain `ω`, every later word
`w j` is the evaluation map of `Q j`, `p` is `Q i`, and `p` has degree less than
`foldingDegree s d i`. At boundary `0` this says that the input word is the evaluation of `p` on `ω`
and that `p` has degree less than `2 ^ (∑ j, s j) * d` (`mem_foldRel_zero`). -/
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

/-- **The honest fold round keeps the relation**: from boundary `i` to boundary `i + 1`, with the
challenge `β`, the new word `fold s i p β` and the new polynomial `fold s i p β`. -/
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

/-- **Perfect completeness of fold round `i`**: every honest run of the round accepts, and it takes
the relation at boundary `i` to the relation at boundary `i + 1` (`foldRel_succ`). -/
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
    (challenges : QueryImpl (challengeSpec oracleRoles (foldProtocol F)) ProbComp) :
    (Choreo.oracleReduction (foldRound s i)).completeness (.ofStateless challenges)
      (foldRel ω s d i.castSucc) (foldRel ω s d i.succ) 0 :=
  (foldRound_perfectlyComplete ω s d i).completeness _

/-- **The relation after the final fold**, between the statement `(α, q)`, the words `w` and the
prover's polynomial. There are polynomials `Q 0, …, Q (k + 1)` such that each is the fold of the one
before it, the input word `w 0` agrees with `Q 0` on the domain `ω`, every later word `w j` is the
evaluation map of `Q j`, `q` is `Q (k + 1)` with degree less than `d`, and the prover holds `q`. The
query round keeps this relation (`queryRound_completeness`). -/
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
    (challenges : QueryImpl (challengeSpec oracleRoles (finalProtocol F)) ProbComp) :
    (Choreo.oracleReduction (finalFold s d)).completeness (.ofStateless challenges)
      (foldRel ω s d (Fin.last k)) (finalRel ω s d) 0 :=
  (finalFold_perfectlyComplete ω s d).completeness _

/-- **Honest words pass every fold check.** If the words are the evaluations of polynomials
`Q 0, …, Q (k + 1)` that fold into each other with the challenges `α`, and the folds fit in the
domain, then the check of every query `z` at every level `i` passes. The values that the check
reads are the values of `Q i` on the fiber of `z`, and the folded value is the value of `Q (i + 1)`
at the next point. `roundConsistencyCheck_eq_true_of_pow_eq` therefore applies. -/
theorem foldConsistent_eq_true {α : Fin (k + 1) → F}
    {w : Fin (k + 1) → F → F} {Q : Fin (k + 2) → CPolynomial F} (hQ : FoldsWith s le_rfl α Q)
    (hw0 : ∀ z, w 0 (ω z) = (Q 0).eval (ω z))
    (hw : ∀ j : Fin k, w j.succ = fun y => (Q j.succ.castSucc).eval y)
    (z : Fin (2 ^ n)) (i : Fin (k + 1)) :
    foldConsistent ω s hs w α (Q (Fin.last (k + 1))) z i = true := by
  have hval (t : Fin (2 ^ (s i : ℕ))) :
      w i (fiberPoint ω s hs z i t) = (Q i.castSucc).eval (fiberPoint ω s hs z i t) := by
    cases i using Fin.cases with
    | zero =>
      obtain ⟨v, hv⟩ : ∃ v, fiberPoint ω s hs z 0 t = ω v ^ 2 ^ foldingPrefix s (Fin.castSucc 0) :=
        ⟨_, subdomain_apply_eq_pow ω _ _⟩
      rw [Fin.castSucc_zero, foldingPrefix_zero, pow_zero, pow_one] at hv
      rw [hv, Fin.castSucc_zero]
      exact hw0 v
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

/-- **Perfect completeness of the query round**: if the folds fit in the domain, the honest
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
    (challenges : QueryImpl (challengeSpec oracleRoles (queryProtocol n l)) ProbComp) :
    (Choreo.oracleReduction (queryRound ω s hs l)).completeness (.ofStateless challenges)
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
every honest run of `fri` accepts, and the final relation `finalRel` holds. The fold rounds
(`foldRound_perfectlyComplete`) compose by `Choreo.PerfectlyComplete.repeatUp` through the
relations `foldRel ω s d i`, in front of the final fold (`finalFold_perfectlyComplete`) and the
query round (`queryRound_perfectlyComplete`), which compose by `Choreo.PerfectlyComplete.bind`. -/
theorem fri_perfectlyComplete (l : ℕ) :
    PerfectlyComplete (fri ω s hs d l) (foldRel ω s d 0) (finalRel ω s d) := by
  have h := PerfectlyComplete.repeatUp (m := .oracle) (T := fun i => Fin i → F)
    (B := fun i => (historySlot F i).bundle) (W := fun _ => CPolynomial F)
    (p := fun _ => foldProtocol F) k (body := fun i x => foldRound s i x)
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

/-- **Completeness of FRI**: the oracle reduction of `fri` is complete with error `0` from a
codeword (`foldRel ω s d 0`) to the final relation `finalRel`, for every challenge oracle
(`fri_perfectlyComplete`). -/
theorem fri_completeness (l : ℕ)
    (oracle : StatefulOracle unifSpec (challengeSpec oracleRoles (friProtocol F n k l))) :
    (Choreo.oracleReduction (fri ω s hs d l)).completeness oracle (foldRel ω s d 0)
      (finalRel ω s d) 0 :=
  (fri_perfectlyComplete ω s hs d l).completeness oracle

/-! ### The chain -/

section Chain

variable [SampleableType F] (l : ℕ)

/-- **The honest provers of `chain`**: the prover of each fold round, of the final fold and of the
query round. The chain prover is `(provers ω s hs d l).prover`. -/
def provers :
    StageChain.Provers (finalRel ω s d) (chain ω s hs d l).chain (CPolynomial F)
      (foldRel ω s d 0) :=
  StageChain.Provers.iterate (final := finalRel ω s d) k (S := fun i => Fin i → F)
    (B := fun i => (historySlot F i).bundle)
    (W := fun _ => CPolynomial F) (R := foldRel ω s d) (foldSegment s)
    (fun i _ Pt => by
      exact .cons (foldRel ω s d i.castSucc) (Choreo.oracleProver (foldRound s i)) fun _ => Pt)
    (tail ω s hs d l)
    (.cons (foldRel ω s d (Fin.last k)) (Choreo.oracleProver (finalFold s d)) fun _ =>
      .cons (finalRel ω s d) (Choreo.oracleProver (queryRound ω s hs l)) fun _ => .nil)

/-- **The honest provers of `chain` are complete with error `0`.** The fold rounds are complete by
`foldRound_completeness`, the final fold by `finalFold_completeness` and the query round by
`queryRound_completeness`, each for every stateless challenge implementation.
`StageChain.Provers.iterate_induction` composes the stages. A protocol that appends `chain` to
other stages with `StageChain.Provers.append` passes this to `StageChain.Provers.complete_append`.
-/
theorem provers_complete : (provers ω s hs d l).Complete 0 :=
  StageChain.Provers.iterate_induction k _ _ (fun _ _ Pt => Pt.Complete 0)
    (fun i _ _ hPt => (StageChain.Provers.complete_cons _ _ _
      (foldRound_completeness ω s d i) fun _ => hPt).mono (add_zero 0).le) _ _
    ((StageChain.Provers.complete_cons _ _ _ (finalFold_completeness ω s d) fun _ =>
      (StageChain.Provers.complete_cons (ε' := 0) _ _ _ (queryRound_completeness ω s hs d l)
        fun _ => by exact trivial).mono (add_zero 0).le).mono (add_zero 0).le)

/-- **Perfect completeness of FRI**, for every stateless challenge implementation: from a
codeword (`foldRel ω s d 0`, see `mem_foldRel_zero`), the honest provers make the chain verifier
accept, and the final relation `finalRel` holds. This is `provers_complete` composed by
`StageChain.Provers.completeness`. The theorem needs `SampleableType F` only because `chain`
stores the uniform samplers; the experiment draws challenges from `challenges`. -/
theorem chain_completeness
    (challenges : QueryImpl (challengeSpec oracleRoles (chain ω s hs d l).chain.protocol)
      ProbComp) :
    ((provers ω s hs d l).reduction (chain ω s hs d l).compatibility).completeness
      (.ofStateless challenges) (foldRel ω s d 0) (finalRel ω s d) 0 :=
  (provers ω s hs d l).completeness _ (provers_complete ω s hs d l) challenges

end Chain

end Fri.Choreo
