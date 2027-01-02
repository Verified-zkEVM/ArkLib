/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksei Voskresenskii
-/
module

public import ArkLib.Commitments.Functional.BitZ.GrandProduct.FinalLinear

/-!
# BitZ grand product: honest transcript, completeness, and exact round count

This file packages the honest prover-verifier transcript of [BGKLSW26, Construction 6.2] for the
layered grand-product GKR reduction and proves:
1. Exact round count:
   `totalRounds r₁ r₂ = 1 + ∑ i ∈ range r₁, (i + r₂ + 1)`
   `= 1 + r₁ * r₂ + r₁ * (r₁ + 1) / 2`,
   together with `sumcheckRounds r₁ r₂ = r₁ * r₂ + r₁ * (r₁ - 1) / 2`.
2. Completeness of a single layer sumcheck walk (`LayerTranscript`): given any sequence of
   challenges `r : Fin m → K`, the honest round polynomials pass every endpoint check, maintain the
   degree bound `≤ 3`, and conclude with `a₀ * a₁ * eqTilde r α = eval_last`.
3. Completeness of the full honest transcript (`HonestTrace`): given arbitrary verifier challenges
   `(α₀, r_0, β_0, …, r_{r₁-1}, β_{r₁-1})`, every layer check passes and the terminal claim reduces
   to the final linear claim `∑ z, finalWeight y α₁ α₂ z * g z = finalClaim - 1`.

## References

* [Bloemen, R., Garreta, A., Kostrzewa, M., Londhe, S., Soukhanov, L., and Wu, J.,
    *BitZ: proofs and commitments in arbitrary rings through binary fields*][BGKLSW26]
-/

@[expose] public section

open Finset MvPolynomial

namespace BitZ.GrandProduct

section RoundCount

/-- Number of rounds in layer `i`: `i + r₂` sumcheck rounds plus `1` unification round. -/
def layerRounds (r₂ i : ℕ) : ℕ := i + r₂ + 1

/-- Total rounds of Construction 6.2: `1` initial batching round plus all layer rounds. -/
def totalRounds (r₁ r₂ : ℕ) : ℕ := 1 + ∑ i ∈ Finset.range r₁, layerRounds r₂ i

/-- Total number of univariate sumcheck rounds across all `r₁` layers. -/
def sumcheckRounds (r₁ r₂ : ℕ) : ℕ := ∑ i ∈ Finset.range r₁, (i + r₂)

/-- Closed form for the sum of `0 + 1 + … + (r₁ - 1)`. -/
private theorem sum_range_id_eq (r₁ : ℕ) :
    2 * ∑ i ∈ Finset.range r₁, i = r₁ * (r₁ - 1) := by
  induction r₁ with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    simp only [Nat.add_sub_cancel]
    cases n with
    | zero => simp
    | succ k => simp only [Nat.add_sub_cancel]; ring

/-- Closed form for `sumcheckRounds r₁ r₂ = r₁ * r₂ + r₁ * (r₁ - 1) / 2`. -/
theorem sumcheckRounds_eq (r₁ r₂ : ℕ) :
    sumcheckRounds r₁ r₂ = r₁ * r₂ + r₁ * (r₁ - 1) / 2 := by
  unfold sumcheckRounds
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul]
  have h2 := sum_range_id_eq r₁
  omega

/-- **Exact round-count identity.**
`1 + ∑ i ∈ Finset.range r₁, (i + r₂ + 1) = 1 + r₁ * r₂ + r₁ * (r₁ + 1) / 2`. -/
theorem totalRounds_eq (r₁ r₂ : ℕ) :
    totalRounds r₁ r₂ = 1 + r₁ * r₂ + r₁ * (r₁ + 1) / 2 := by
  unfold totalRounds layerRounds
  have hsplit : ∑ i ∈ Finset.range r₁, (i + r₂ + 1) =
      sumcheckRounds r₁ r₂ + r₁ := by
    unfold sumcheckRounds
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]
  rw [hsplit, sumcheckRounds_eq]
  cases r₁ with
  | zero => simp
  | succ n =>
    have hdiv : (n + 1) * (n + 1 + 1) = (n + 1) * n + 2 * (n + 1) := by ring
    have heq : (n + 1) * (n + 1 + 1) / 2 = (n + 1) * n / 2 + (n + 1) := by
      rw [hdiv, Nat.add_mul_div_left _ _ (by omega : 0 < 2)]
    simp only [Nat.add_sub_cancel] at *
    omega

/-- Adding the initial batching round and `r₁` unification rounds to `sumcheckRounds` gives
`totalRounds`. -/
theorem totalRounds_eq_one_add_sumcheck_add_layers (r₁ r₂ : ℕ) :
    totalRounds r₁ r₂ = 1 + sumcheckRounds r₁ r₂ + r₁ := by
  unfold totalRounds layerRounds sumcheckRounds
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]
  omega

/-- Note on the upstream prose typo in issue `#1452`: adding an extra `r₁ * r₂` term exceeds
`totalRounds r₁ r₂` by `r₁ * r₂`, so equality holds iff `r₁ * r₂ = 0`. -/
theorem double_counted_rounds_ne {r₁ r₂ : ℕ} (h : 0 < r₁ * r₂) :
    1 + r₁ * r₂ + ∑ i ∈ Finset.range r₁, (i + r₂ + 1) ≠
      1 + r₁ * r₂ + r₁ * (r₁ + 1) / 2 := by
  have heq : 1 + ∑ i ∈ Finset.range r₁, (i + r₂ + 1) = 1 + r₁ * r₂ + r₁ * (r₁ + 1) / 2 :=
    totalRounds_eq r₁ r₂
  omega

end RoundCount

section HonestWalk

variable {K : Type*} [CommRing K]

/-- Honest sumcheck transcript for `m` variables, carrying round polynomials and running claims. -/
structure SumcheckWalk (K : Type*) [Semiring K] (m : ℕ) where
  /-- Round univariate polynomial sent at each variable elimination step. -/
  polys : Fin m → Polynomial K
  /-- Degree of every round polynomial is at most `3`. -/
  deg_le : ∀ k : Fin m, (polys k).natDegree ≤ 3
  /-- Running claim before step `0`, after step `0`, …, after step `m - 1`. -/
  claims : Fin (m + 1) → K

/-- Recursive verification predicate for a sumcheck walk against challenges `r : Fin m → K`. -/
def SumcheckWalk.Valid {m : ℕ} (w : SumcheckWalk K m) (initClaim finalClaim : K)
    (r : Fin m → K) : Prop :=
  w.claims 0 = initClaim ∧
  w.claims (Fin.last m) = finalClaim ∧
  ∀ k : Fin m,
    (w.polys k).eval 0 + (w.polys k).eval 1 = w.claims k.castSucc ∧
    (w.polys k).eval (r k) = w.claims k.succ

/-- Build the honest sumcheck walk for the triple-product sum `∑ x, A x * B x * E x`. -/
noncomputable def honestSumcheckWalk : ∀ {m : ℕ}
    (_A _B _E : (Fin m → Fin 2) → K) (_r : Fin m → K), SumcheckWalk K m
  | 0, A, B, E, _ =>
    { polys := Fin.elim0
      deg_le := fun k => k.elim0
      claims := fun _ => A Fin.elim0 * B Fin.elim0 * E Fin.elim0 }
  | m + 1, A, B, E, r =>
    let g0 := univarStep A B E
    let tail := honestSumcheckWalk (foldAt A (r 0)) (foldAt B (r 0)) (foldAt E (r 0)) (Fin.tail r)
    { polys := Fin.cons g0 tail.polys
      deg_le := fun k => by
        cases k using Fin.cases with
        | zero => exact natDegree_univarStep_le A B E
        | succ j => exact tail.deg_le j
      claims := Fin.cons (∑ x : Fin (m + 1) → Fin 2, A x * B x * E x) tail.claims }

/-- The honest sumcheck walk passes every verifier check and ends at
`eval r (MLE A) * eval r (MLE B) * eval r (MLE E)`. -/
theorem honestSumcheckWalk_valid : ∀ {m : ℕ}
    (A B E : (Fin m → Fin 2) → K) (r : Fin m → K),
    (honestSumcheckWalk A B E r).Valid
      (∑ x : Fin m → Fin 2, A x * B x * E x)
      (foldAll A r * foldAll B r * foldAll E r)
      r
  | 0, A, B, E, _ => by
    have hsum : ∑ x : Fin 0 → Fin 2, A x * B x * E x = A Fin.elim0 * B Fin.elim0 * E Fin.elim0 := by
      rw [Fintype.sum_eq_single Fin.elim0]
      intro x hx; exfalso; exact hx (Subsingleton.elim x Fin.elim0)
    exact ⟨hsum.symm, rfl, fun k => k.elim0⟩
  | m + 1, A, B, E, r => by
    have htail := honestSumcheckWalk_valid
      (foldAt A (r 0)) (foldAt B (r 0)) (foldAt E (r 0)) (Fin.tail r)
    refine ⟨rfl, ?_, ?_⟩
    · rw [show Fin.last (m + 1) = (Fin.last m).succ from rfl]
      simp only [honestSumcheckWalk, Fin.cons_succ, foldAll]
      exact htail.2.1
    · intro k
      cases k using Fin.cases with
      | zero =>
        simp only [honestSumcheckWalk, Fin.cons_zero, Fin.castSucc_zero, Fin.succ_zero_eq_one]
        constructor
        · exact univarStep_eval_zero_add_one A B E
        · rw [univarStep_eval_eq_fold]
          exact htail.1.symm
      | succ j =>
        simp only [honestSumcheckWalk, Fin.cons_succ, Fin.castSucc_succ]
        exact htail.2.2 j

/-- Complete honest trace for layer `i < r₁`, from layer claim at `α` to the unified claim at
`Fin.cons β r` on layer `i + 1`. -/
structure HonestLayerData (K : Type*) [Semiring K] (m : ℕ) where
  /-- Sumcheck walk over the `m = i + r₂` variables. -/
  walk : SumcheckWalk K m
  /-- Prover-sent child evaluation at `(0, r)`. -/
  child0 : K
  /-- Prover-sent child evaluation at `(1, r)`. -/
  child1 : K

/-- Verifier acceptance predicate for one layer transition. -/
def HonestLayerData.Accepts {m : ℕ} (d : HonestLayerData K m)
    (α : Fin m → K) (inClaim : K) (r : Fin m → K) (β : K) (outClaim : K) : Prop :=
  d.walk.Valid inClaim (d.child0 * d.child1 * eqTilde r α) r ∧
  outClaim = (1 - β) * d.child0 + β * d.child1

/-- Build the honest layer transition data from `L_{i+1}` and challenges `(α, r, β)`. -/
noncomputable def honestLayerData {r₁ r₂ : ℕ} (leaf : (Fin (r₁ + r₂) → Fin 2) → K)
    {i : ℕ} (hi : i < r₁) (α r : Fin (i + r₂) → K) : HonestLayerData K (i + r₂) :=
  let nextL : (Fin (i + r₂ + 1) → Fin 2) → K :=
    fun w => prefixLayer leaf (i + 1) hi (castIdx (by omega : i + r₂ + 1 = (i + 1) + r₂) w)
  let A : (Fin (i + r₂) → Fin 2) → K := fun z => nextL (Fin.cons 0 z)
  let B : (Fin (i + r₂) → Fin 2) → K := fun z => nextL (Fin.cons 1 z)
  let E : (Fin (i + r₂) → Fin 2) → K := fun z => eqTilde (z : Fin (i + r₂) → K) α
  { walk := honestSumcheckWalk A B E r
    child0 := MvPolynomial.eval (Fin.cons 0 r) (MLE nextL)
    child1 := MvPolynomial.eval (Fin.cons 1 r) (MLE nextL) }

/-- **Single-layer completeness.** The honest layer data passes every sumcheck and unification
check and produces the exact next-layer MLE claim at `Fin.cons β r`. -/
theorem honestLayerData_accepts {r₁ r₂ : ℕ} (leaf : (Fin (r₁ + r₂) → Fin 2) → K)
    {i : ℕ} (hi : i < r₁) (α r : Fin (i + r₂) → K) (β : K) :
    let nextL : (Fin (i + r₂ + 1) → Fin 2) → K :=
      fun w => prefixLayer leaf (i + 1) hi (castIdx (by omega : i + r₂ + 1 = (i + 1) + r₂) w)
    (honestLayerData leaf hi α r).Accepts α
      (MvPolynomial.eval α (MLE (prefixLayer leaf i (Nat.le_of_lt hi))))
      r β
      (MvPolynomial.eval (Fin.cons β r) (MLE nextL)) := by
  intro nextL
  let A : (Fin (i + r₂) → Fin 2) → K := fun z => nextL (Fin.cons 0 z)
  let B : (Fin (i + r₂) → Fin 2) → K := fun z => nextL (Fin.cons 1 z)
  let E : (Fin (i + r₂) → Fin 2) → K := fun z => eqTilde (z : Fin (i + r₂) → K) α
  have hwalk := honestSumcheckWalk_valid A B E r
  have hinit : ∑ z : Fin (i + r₂) → Fin 2, A z * B z * E z =
      MvPolynomial.eval α (MLE (prefixLayer leaf i (Nat.le_of_lt hi))) :=
    (mle_prefixLayer_eq_sum leaf hi α).symm
  have hA : foldAll A r = MvPolynomial.eval (Fin.cons 0 r) (MLE nextL) := by
    rw [foldAll_eq_mle_eval, MLE_eval, MLE_eval, sum_fin_cons]
    refine sum_congr rfl fun z _ => ?_
    have h0 : eqTilde ((Fin.cons (0 : Fin 2) z : Fin (i + r₂ + 1) → Fin 2) :
        Fin (i + r₂ + 1) → K) (Fin.cons 0 r) = eqTilde (z : Fin (i + r₂) → K) r := by
      have hc : ((Fin.cons (0 : Fin 2) z : Fin (i + r₂ + 1) → Fin 2) :
          Fin (i + r₂ + 1) → K) = Fin.cons (0 : K) (z : Fin (i + r₂) → K) := by
        ext j; cases j using Fin.cases <;> simp
      rw [hc, eqTilde_cons]; simp
    have h1 : eqTilde ((Fin.cons (1 : Fin 2) z : Fin (i + r₂ + 1) → Fin 2) :
        Fin (i + r₂ + 1) → K) (Fin.cons 0 r) = 0 := by
      have hc : ((Fin.cons (1 : Fin 2) z : Fin (i + r₂ + 1) → Fin 2) :
          Fin (i + r₂ + 1) → K) = Fin.cons (1 : K) (z : Fin (i + r₂) → K) := by
        ext j; cases j using Fin.cases <;> simp
      rw [hc, eqTilde_cons]; simp
    rw [h0, h1]; simp [A]
  have hB : foldAll B r = MvPolynomial.eval (Fin.cons 1 r) (MLE nextL) := by
    rw [foldAll_eq_mle_eval, MLE_eval, MLE_eval, sum_fin_cons]
    refine sum_congr rfl fun z _ => ?_
    have h0 : eqTilde ((Fin.cons (0 : Fin 2) z : Fin (i + r₂ + 1) → Fin 2) :
        Fin (i + r₂ + 1) → K) (Fin.cons 1 r) = 0 := by
      have hc : ((Fin.cons (0 : Fin 2) z : Fin (i + r₂ + 1) → Fin 2) :
          Fin (i + r₂ + 1) → K) = Fin.cons (0 : K) (z : Fin (i + r₂) → K) := by
        ext j; cases j using Fin.cases <;> simp
      rw [hc, eqTilde_cons]; simp
    have h1 : eqTilde ((Fin.cons (1 : Fin 2) z : Fin (i + r₂ + 1) → Fin 2) :
        Fin (i + r₂ + 1) → K) (Fin.cons 1 r) = eqTilde (z : Fin (i + r₂) → K) r := by
      have hc : ((Fin.cons (1 : Fin 2) z : Fin (i + r₂ + 1) → Fin 2) :
          Fin (i + r₂ + 1) → K) = Fin.cons (1 : K) (z : Fin (i + r₂) → K) := by
        ext j; cases j using Fin.cases <;> simp
      rw [hc, eqTilde_cons]; simp
    rw [h0, h1]; simp [B]
  have hE : foldAll E r = eqTilde r α := by
    rw [foldAll_eq_mle_eval]
    exact mle_eqTilde_eval α r
  exact ⟨⟨hwalk.1.trans hinit, by dsimp only [honestLayerData]; rw [hwalk.2.1, hA, hB, hE],
    hwalk.2.2⟩,
    (unify_mle_cons nextL β r).symm⟩

/-- Reindex a challenge point across an equality of dimensions. -/
def castPt {m n : ℕ} (h : m = n) (α : Fin m → K) : Fin n → K :=
  fun j => α (Fin.cast h.symm j)

/-- Evaluating `MLE (f ∘ castIdx h)` at `α` equals evaluating `MLE f` at `castPt h α`. -/
theorem mle_comp_castIdx {m n : ℕ} (h : m = n) (f : (Fin n → Fin 2) → K) (α : Fin m → K) :
    MvPolynomial.eval α (MLE fun x => f (castIdx h x)) =
      MvPolynomial.eval (castPt h α) (MLE f) := by
  subst h
  rfl

/-- **Full-tree completeness.** Starting from any initial point `α₀` on the top layer `L₀`,
applying the honest layer transitions inductively produces a sequence of verifier-accepted layers
ending at the exact leaf-layer MLE claim `eval α_last (MLE leaf)`. -/
theorem honest_full_tree_accepts {r₁ r₂ : ℕ} (leaf : (Fin (r₁ + r₂) → Fin 2) → K)
    (α₀ : Fin (0 + r₂) → K)
    (r : ∀ i : Fin r₁, Fin (i.val + r₂) → K)
    (β : Fin r₁ → K) :
    ∃ (α : ∀ i : Fin (r₁ + 1), Fin (i.val + r₂) → K),
      α 0 = α₀ ∧
      (∀ i : Fin r₁,
        (honestLayerData leaf i.isLt (α i.castSucc) (r i)).Accepts
          (α i.castSucc)
          (MvPolynomial.eval (α i.castSucc)
            (MLE (prefixLayer leaf i.val (Nat.le_of_lt i.isLt))))
          (r i) (β i)
          (MvPolynomial.eval (α i.succ)
            (MLE (prefixLayer leaf (i.val + 1) i.isLt)))) ∧
      MvPolynomial.eval (α (Fin.last r₁)) (MLE (prefixLayer leaf r₁ le_rfl)) =
        MvPolynomial.eval (α (Fin.last r₁)) (MLE leaf) := by
  let build : ∀ (k : ℕ), k ≤ r₁ → Fin (k + r₂) → K := fun k hk =>
    match k with
    | 0 => α₀
    | m + 1 =>
      castPt (by omega : m + r₂ + 1 = (m + 1) + r₂)
        (Fin.cons (β ⟨m, hk⟩) (r ⟨m, hk⟩))
  refine ⟨fun i => build i.val (Nat.le_of_lt_succ i.isLt), rfl, ?_, ?_⟩
  · intro i
    have hacc := honestLayerData_accepts leaf i.isLt (build i.val (Nat.le_of_lt i.isLt)) (r i) (β i)
    have hcast : MvPolynomial.eval (Fin.cons (β i) (r i))
        (MLE fun w => prefixLayer leaf (i.val + 1) i.isLt
          (castIdx (by omega : i.val + r₂ + 1 = (i.val + 1) + r₂) w)) =
      MvPolynomial.eval (build (i.val + 1) i.isLt)
        (MLE (prefixLayer leaf (i.val + 1) i.isLt)) :=
      mle_comp_castIdx (by omega : i.val + r₂ + 1 = (i.val + 1) + r₂) _ _
    exact hcast ▸ hacc
  · congr 2
    ext z
    exact prefixLayer_self leaf z

/-- **End-to-end BitZ GKR honest completeness.** Given `α₀` on `L₀` and `leaf = bitzLeaf y g`, the
honest reduction concludes with a claim `(α₁, α₂, μ)` satisfying the exact final linear claim
`∑ z, finalWeight y α₁ α₂ z * g z = μ - 1`. -/
theorem honest_bitz_final_linear {r₁ r₂ : ℕ}
    (y : (Fin r₁ → Fin 2) → K) (g : (Fin (r₁ + r₂) → Fin 2) → K)
    (α₀ : Fin (0 + r₂) → K)
    (r : ∀ i : Fin r₁, Fin (i.val + r₂) → K)
    (β : Fin r₁ → K) :
    ∃ (α₁ : Fin r₁ → K) (α₂ : Fin r₂ → K) (μ : K),
      μ = MvPolynomial.eval (Fin.append α₁ α₂) (MLE (bitzLeaf y g)) ∧
      ∑ z : Fin (r₁ + r₂) → Fin 2, finalWeight y α₁ α₂ z * g z = μ - 1 := by
  obtain ⟨α, _, _, hlast⟩ := honest_full_tree_accepts (bitzLeaf y g) α₀ r β
  let α_end := α (Fin.last r₁)
  let α₁ : Fin r₁ → K := fun j => α_end (Fin.castAdd r₂ j)
  let α₂ : Fin r₂ → K := fun j => α_end (Fin.natAdd r₁ j)
  have happ : Fin.append α₁ α₂ = α_end := by
    ext j
    induction j using Fin.addCases with
    | left i => simp [α₁, Fin.append_left]
    | right i => simp [α₂, Fin.append_right]
  refine ⟨α₁, α₂, MvPolynomial.eval α_end (MLE (bitzLeaf y g)), by rw [happ], ?_⟩
  rw [← happ]
  exact (mle_bitzLeaf_eq_iff_inner_eq_sub_one y g α₁ α₂ _).mp rfl

end HonestWalk

end BitZ.GrandProduct
