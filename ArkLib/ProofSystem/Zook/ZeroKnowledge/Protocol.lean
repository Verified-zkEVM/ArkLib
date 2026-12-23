/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Julian Sutherland
-/
module

public import ArkLib.ProofSystem.Zook.ZeroKnowledge.Base
public import ArkLib.ProofSystem.Zook.ZeroKnowledge.Chain
public import ArkLib.ProofSystem.Zook.ZeroKnowledge.Honest
public import ArkLib.ProofSystem.Zook.ZeroKnowledge.Stage

/-! # ZOOK: zero knowledge of the protocol

Theorem 10.2 of [CFW26]: ZOOK is honest-verifier zero-knowledge on fresh inputs, with error
`∑ᵢ (2^{kᵢ} ζ_{Cᵢ} + 2^{kᵢ₊₁} ζ_{Cᵢ₊₁} + ζ_{ze,i})`.

The honest execution of a stage is `stageExecution` with the transcript of the honest prover of
the scripts: the round polynomials are `honestRounds`, the output witness is the folded state
`foldAll`, and the output oracle is the fold of the input oracle. `stagePre_valid` is completeness
of this execution: it maps a true claim to a true claim. `zookExecution` chains the stages and ends
with the base case, and `zookExecution_hvzk` is the theorem.

## The last code

[CFW26] gives the last code no mask (`p_n := 0`) and no interleaving (`k_n := 0`), and asks that
its encoding is zero-knowledge with no spare coordinate. Here every code has a mask of length `p`,
and the base case runs on the interleaved code of level `N`. The hypothesis `h_zk_base` of
`zookExecution_hvzk` is zero knowledge of this interleaved encoding under a uniform mask and
uniform seeds. For `K N = 0` there is one row and its mask is uniform, so the hypothesis asks for
zero knowledge of `Enc N` under uniform randomness, as [CFW26] does.

## Executions and scripts

`zookExecution` is a probabilistic computation that restates the honest run of the script `zook`
of `Interaction/Protocol.lean`. It calls the prover's functions of the scripts
(`honestRoundPoly`, `foldWitness`), but it is not derived from the script: no theorem relates it
to `Choreo.jointRun`. The witness of an execution holds the randomness as a mask and the seeds of
the rows, and the witness of a script holds it as one vector; `maskSeed` is the bijection.

## Correspondence with [CFW26]

* `sumcheckClaim`: the tuple `u` in the proof of Lemma 6.5.
* `sumcheck_exact`: Construction 6.4.
* `stagePre`, `stagePre_valid`: Theorem 9.12.
* `IsZKEncoding.masked`: Claims 3.24 and 3.26.
* `zookExecution`, `zookSimulator`, `zookZKError`, `zookExecution_hvzk`: Theorem 10.2.

## References

* [Chiesa, A., Fenzi, G., and Weissenberg, G., *Zero-Knowledge IOPPs for Constrained
    Interleaved Codes*][CFW26]
-/

@[expose] public section

namespace Whir

namespace Zook

open OracleComp
open scoped RightActions

section Stage

variable {R M ι St : Type} [Ring R] [AddCommGroup M] [Module Rᵐᵒᵖ M]
  {K ℓ a r dₘ d w : ℕ} {Ch : Set R}

/-- The round polynomials of the claim on the message: those of the honest prover with the mask
`0`. -/
def sumcheckClaim (m : Fin dₘ → M) (sl : ⟨M{2 ^ K * ℓ}|(St)) (slₐ : ⟨M{2 ^ K * a}|(St))
    (x : M × St) (f : Fin (2 ^ K * ℓ + 2 ^ K * a) → R) (ε : Ch) (γ : Fin K → Ch) :
    Fin K → UniPoly M (d + 2) :=
  honestRounds m sl slₐ x.2 ε K (Fin.elim0 : Fin 0 → Ch)
    (⟨K, f, 0, 0⟩ : FoldedWitness R ℓ a dₘ (d + 2) 0) γ

/-- The output statement of the sumcheck, from the view of the verifier: the claim after the
rounds, and the states of the fixed form and of the mask form. -/
def sumcheckStmt (m : Fin dₘ → M) (x : M × St) (v : SumcheckView M Ch K d) :
    M × SumcheckState M St R Ch K dₘ :=
  (finalClaim K (v.1 + x.1 <• (v.2.1 : R)) (fun i ↦ (v.2.2.1 i : R)) v.2.2.2,
    ((x.2, v.2.2.1), v.2.1), (fun i ↦ (v.2.2.1 i : R), m))

/-- The output witness of the honest sumcheck prover: its folded state, as a message of `C^{+p}`
with its seed. -/
def sumcheckWit
    (w : (Fin (2 ^ K * ℓ + 2 ^ K * a) → R) × (Mask R K dₘ (d + 2) × Rows R K r))
    (v : SumcheckView M Ch K d) : (Fin (ℓ + a + p dₘ (d + 2)) → R) × (Fin r → R) :=
  plusWitness (foldAll K (⟨K, w.1, w.2.1, w.2.2⟩ : FoldedWitness R ℓ a dₘ (d + 2) r) v.2.2.1)

/-- A symbol of the output oracle of the sumcheck: the fold of a column of the input oracle. -/
def sumcheckAns (x' : M × SumcheckState M St R Ch K dₘ) (col : BHypercube K → Fin w → M) :
    Fin w → M :=
  ∑ b : BHypercube K, col b <• eq (b : Fin K → R) x'.2.2.1

/-- The columns `0` have total `0`. -/
theorem maskTotal_zero (g : Fin d → R) :
    maskTotal K (0 : Fin (d + 1) → Fin (K + 1) → M) g = 0 := by
  simp [maskTotal, maskSum_zero, maskWeightSum_zero]

/-- The transcript of the honest sumcheck prover is the transcript of the mask polynomial plus
the round polynomials of the claim on the message. -/
theorem maskRounds_add_sumcheckClaim (m : Fin dₘ → M) (sl : ⟨M{2 ^ K * ℓ}|(St))
    (slₐ : ⟨M{2 ^ K * a}|(St)) (x : M × St) (f : Fin (2 ^ K * ℓ + 2 ^ K * a) → R)
    (σ : Mask R K dₘ (d + 2)) (seed : Rows R K r) (ε : Ch) (γ : Fin K → Ch) :
    maskRounds K (maskCols m σ) (0 : Fin d → R) (fun i ↦ (γ i : R)) +
        sumcheckClaim m sl slₐ x f ε γ =
      honestRounds m sl slₐ x.2 ε K (Fin.elim0 : Fin 0 → Ch)
        (⟨K, f, σ, seed⟩ : FoldedWitness R ℓ a dₘ (d + 2) r) γ := by
  have h_pre : (fun i ↦ ((Fin.elim0 : Fin 0 → Ch) i : R)) = (Fin.elim0 : Fin 0 → R) :=
    funext fun i ↦ i.elim0
  rw [honestRounds_eq_maskRounds_add m sl slₐ x.2 ε K 0 (Nat.zero_add K).symm Fin.elim0 f σ seed
    (0 : Rows R K 0) γ, h_pre, roundWeights_elim0]
  rfl

/-- A symbol of the output oracle of the sumcheck is the symbol of the folded word. -/
theorem sumcheckAns_eq_fold (x' : M × SumcheckState M St R Ch K dₘ)
    (y : InterleavedWord ι (Fin w → M) (K + 0)) (z : ι) :
    sumcheckAns x' (y z) = fold K y x'.2.2.1 z Fin.elim0 := by
  have h_b (b : BHypercube K) : (Fin.append b Fin.elim0 : Fin (K + 0) → Fin 2) = b :=
    Fin.append_elim0 b
  simp only [sumcheckAns, fold, h_b]

/-- **Completeness of the honest sumcheck.** On a true claim, the output statement, the fold of the
input oracle and the folded state of the honest prover are in the exact relation of `C^{+p}` for the
form `sl_sc`. -/
theorem sumcheck_exact
    (h_central : ∀ (c : Ch) (x : R), (c : R) * x = x * c) (h_d : 1 ≤ d)
    (Enc_C : MessageWithRandomness R ℓ a (p dₘ (d + 2)) r →ₗ[Rᵐᵒᵖ] (ι → Fin w → M))
    (sl : ⟨M{2 ^ K * ℓ}|(St)) (slₐ : ⟨M{2 ^ K * a}|(St)) (m : Fin dₘ → M)
    (x : M × St) (f : Fin (2 ^ K * ℓ + 2 ^ K * a) → R) (σ : Mask R K dₘ (d + 2))
    (seed : Rows R K r) (h_x : ⟪slsla sl slₐ x.2 0, f⟫ = x.1) (ε : Ch) (γ : Fin K → Ch) :
    ((sumcheckStmt m x (maskView m σ ε γ (sumcheckClaim m sl slₐ x f ε γ)),
        fun z ↦ sumcheckAns (sumcheckStmt m x (maskView m σ ε γ (sumcheckClaim m sl slₐ x f ε γ)))
          (maskedEnc Enc_C (f, (σ, seed)) z)),
      sumcheckWit (f, (σ, seed)) (maskView m σ ε γ (sumcheckClaim m sl slₐ x f ε γ))) ∈
      exactRelation (plusEnc Enc_C) (sumcheckForm m sl slₐ) := by
  obtain ⟨μ, st⟩ := x
  have h_zero := roundRelation_zero (Ch := Ch) (by omega : 3 ≤ d + 2) Enc_C sl slₐ m μ st f σ
    seed h_x ε
  obtain ⟨-, h_fin⟩ := roundRelation_honestRounds h_central (by omega) Enc_C sl slₐ m st ε _ K 0
    (Nat.zero_add K).symm Fin.elim0 _ _ γ h_zero
  rw [append_elim0_cast] at h_fin
  have h_out := outputRelation_exact h_central Enc_C sl slₐ m _ _ _
    (roundRelation_output Enc_C sl slₐ m _ st ε γ _ _ h_fin)
  have h_or (S : M × SumcheckState M St R Ch K dₘ) (h_S : S.2.2.1 = fun i ↦ (γ i : R)) :
      (fun z ↦ sumcheckAns S (maskedEnc Enc_C (f, (σ, seed)) z)) =
        fun z ↦ fold K (Enc_C_flat Enc_C f (flatRand σ seed)) (fun i ↦ (γ i : R)) z Fin.elim0 := by
    funext z
    rw [← h_S]
    exact sumcheckAns_eq_fold S _ z
  rw [h_or _ rfl]
  simp only [sumcheckStmt, maskView, sumcheckWit]
  rw [maskRounds_add_sumcheckClaim m sl slₐ (μ, st) f σ seed ε γ, ← sum_U]
  exact h_out

/-- The round polynomials of the claim on the message are consistent with the claim times `ε`. -/
theorem sumcheckClaim_consistent
    (h_central : ∀ (c : Ch) (x : R), (c : R) * x = x * c) (h_d : 1 ≤ d)
    (sl : ⟨M{2 ^ K * ℓ}|(St)) (slₐ : ⟨M{2 ^ K * a}|(St)) (m : Fin dₘ → M)
    (x : M × St) (f : Fin (2 ^ K * ℓ + 2 ^ K * a) → R) (h_x : ⟪slsla sl slₐ x.2 0, f⟫ = x.1)
    (ε : Ch) (γ : Fin K → Ch) :
    Consistent K (fun i ↦ (γ i : R)) (x.1 <• (ε : R))
      (sumcheckClaim (d := d) m sl slₐ x f ε γ) := by
  let E₀ : MessageWithRandomness R ℓ a (p dₘ (d + 2)) 0 →ₗ[Rᵐᵒᵖ] (Unit → M) := 0
  have h_zero := roundRelation_zero (Ch := Ch) (by omega : 3 ≤ d + 2) E₀ sl slₐ m x.1 x.2 f 0 0
    h_x ε
  have h := (roundRelation_honestRounds h_central (by omega) E₀ sl slₐ m x.2 ε _ K 0
    (Nat.zero_add K).symm Fin.elim0 _ _ γ h_zero).1
  rwa [sum_U, maskCols_zero, maskTotal_zero, zero_add] at h

end Stage

section StagePre

variable {R M ι St Dood Dze N : Type} [Ring R] [AddCommGroup M] [Module Rᵐᵒᵖ M]
  {K ℓ a r dₘ d w rood t tood : ℕ} {Ch : Set R}
  [SampleableType Ch] [SampleableType R] [SampleableType ι] [SampleableType Dood]
  [SampleableType Dze]

/-- The honest execution of a stage of ZOOK up to the randomness of the next encoding: the sumcheck
with the transcript of the honest prover, then the code switch on its output. -/
def stagePre (m : Fin dₘ → M) (sl : ⟨M{2 ^ K * ℓ}|(St)) (slₐ : ⟨M{2 ^ K * a}|(St))
    (toMsg : (Fin (ℓ + a + p dₘ (d + 2) + r + rood) → R) → N)
    (zeood : Dood → Matrix (Fin tood) (Fin (ℓ + a + p dₘ (d + 2) + r + rood)) M)
    (ze : Dze → Matrix (Fin (1 + tood + t * w)) (Fin 1) R)
    (x : M × St) (y : ι → BHypercube K → Fin w → M)
    (wit : (Fin (2 ^ K * ℓ + 2 ^ K * a) → R) × (Mask R K dₘ (d + 2) × Rows R K r)) :
    ProbComp (CompView (SumcheckView M Ch K d) ι (BHypercube K → Fin w → M)
        (SwitchView M Dood Dze tood) t × (Fin 0 → ι) ×
      (M × StageState M St R Ch ι Dood Dze K dₘ t tood w) × N) := do
  let e₁ ← (sumcheckExecution m (sumcheckClaim m sl slₐ) (sumcheckStmt m) (fun _ ↦ sumcheckWit)
    sumcheckAns).run x y wit
  let a ← switchPre toMsg zeood ze e₁.stmt (fun q ↦ sumcheckAns e₁.stmt (e₁.under q)) e₁.wit
  pure ((e₁.view, (a.2.1, fun i ↦ e₁.under (a.2.1 i)), a.1), e₁.queries, a.2.2.1, a.2.2.2)

/-- A stage with the transcript of the honest prover has fresh output. -/
theorem stageExecution_eq_fresh_stagePre {ι' «Σ'» Rn : Type} [SampleableType Rn]
    (m : Fin dₘ → M) (sl : ⟨M{2 ^ K * ℓ}|(St)) (slₐ : ⟨M{2 ^ K * a}|(St))
    (enc : N × Rn → ι' → «Σ'») (toMsg : (Fin (ℓ + a + p dₘ (d + 2) + r + rood) → R) → N)
    (zeood : Dood → Matrix (Fin tood) (Fin (ℓ + a + p dₘ (d + 2) + r + rood)) M)
    (ze : Dze → Matrix (Fin (1 + tood + t * w)) (Fin 1) R) :
    stageExecution (ι := ι) (Ch := Ch) (r := r) m (sumcheckClaim m sl slₐ) (sumcheckStmt m)
        (fun _ ↦ sumcheckWit) sumcheckAns enc toMsg zeood ze =
      Execution.fresh (stagePre m sl slₐ toMsg zeood ze) enc :=
  Execution.comp_fresh _ _ _

/-- **Completeness of a stage.** On a true claim, the honest execution of a stage outputs a true
claim: the output form at the output message is the output claim. -/
theorem stagePre_valid
    (h_central : ∀ (c : Ch) (x : R), (c : R) * x = x * c) (h_d : 1 ≤ d)
    (Enc_C : MessageWithRandomness R ℓ a (p dₘ (d + 2)) r →ₗ[Rᵐᵒᵖ] (ι → Fin w → M))
    (sl : ⟨M{2 ^ K * ℓ}|(St)) (slₐ : ⟨M{2 ^ K * a}|(St)) (m : Fin dₘ → M)
    {n' : ℕ} (h_dim : ℓ + a + p dₘ (d + 2) + r + rood = n')
    (zeood : Dood → Matrix (Fin tood) (Fin (ℓ + a + p dₘ (d + 2) + r + rood)) M)
    (ze : Dze → Matrix (Fin (1 + tood + t * w)) (Fin 1) R)
    (h_central_ze : ∀ ρ i (x : R), Commute (ze ρ i 0) x)
    (x : M × St) (f : Fin (2 ^ K * ℓ + 2 ^ K * a) → R)
    (rnd : Mask R K dₘ (d + 2) × Rows R K r) (h_x : ⟪slsla sl slₐ x.2 0, f⟫ = x.1) :
    ∀ out ∈ support (stagePre (Ch := Ch) m sl slₐ
        (fun (G : Fin (ℓ + a + p dₘ (d + 2) + r + rood) → R) (i : Fin n') ↦
          G (Fin.cast h_dim.symm i)) zeood ze x (maskedEnc Enc_C (f, rnd)) (f, rnd)),
      ⟪castForm h_dim.symm (switchForm (sumcheckForm m sl slₐ) (plusEnc Enc_C) zeood ze)
        out.2.2.1.2 0, out.2.2.2⟫ = out.2.2.1.1 := by
  intro out h_out
  obtain ⟨σ, seed⟩ := rnd
  simp only [stagePre, sumcheckExecution, switchPre, bind_assoc, pure_bind, support_bind,
    support_pure, Set.mem_iUnion, Set.mem_singleton_iff, exists_prop] at h_out
  obtain ⟨ε, -, γ, -, ood, -, ρood, -, Q, -, ρ, -, rfl⟩ := h_out
  obtain ⟨h_y, h_claim⟩ := sumcheck_exact h_central h_d Enc_C sl slₐ m x f σ seed h_x ε γ
  dsimp only at h_y h_claim ⊢
  rw [innerProd_castForm h_dim,
    honest_codeSwitch (plusEnc Enc_C) (sumcheckForm m sl slₐ) zeood ze h_central_ze, h_claim,
    ← h_y]

end StagePre

section Masked

variable {R «Σ» ι : Type} [Ring R] {k ℓ a dₘ d r t : ℕ}
  [SampleableType R] [SampleableType ι] [SampleableType (Rows R k r)]

/-- If `Enc_C` is zero-knowledge with `p` spare coordinates and error `ζ`, the encoding of the input
oracle of the sumcheck is zero-knowledge with error `2^k ζ`. -/
theorem IsZKEncoding.masked {Enc_C : MessageWithRandomness R ℓ a (p dₘ (d + 2)) r → ι → «Σ»}
    {sim : (Fin t → ι) → ProbComp (Fin t → «Σ»)} {ζ : ℝ}
    (h : IsZKEncoding
      (fun x : (Fin (ℓ + a + p dₘ (d + 2)) → R) × (Fin r → R) ↦ Enc_C (plusMessage x)) t sim ζ) :
    IsZKEncoding (maskedEnc (k := k) Enc_C) t (rowsSim sim) (2 ^ k * ζ) :=
  ((h.rows (k := k)).comp_message
    fun x : (Fin (2 ^ k * ℓ + 2 ^ k * a) → R) × Mask R k dₘ (d + 2) ↦
      (x.1, fun b ↦ s_b x.2 b)).comap (Equiv.refl _)

end Masked

section Protocol

variable {R M St₀ S O : Type} [Ring R] [AddCommGroup M] [Module Rᵐᵒᵖ M]
  {Ch : Set R} {dₘ d w td : ℕ}
  {ι Dood Dze : ℕ → Type} {K ℓ a r rood tood t : ℕ → ℕ}
  [SampleableType Ch] [SampleableType R] [∀ i, SampleableType (ι i)]
  [∀ i, SampleableType (Dood i)] [∀ i, SampleableType (Dze i)]
  [∀ i, SampleableType (Rows R (K i) (r i))]

/-- Stage `i` of ZOOK up to the randomness of the next encoding, with the transcript of the honest
prover. -/
def zookPre
    (m : Fin dₘ → M)
    (Enc : ∀ i, MessageWithRandomness R (ℓ i) (a i) (p dₘ (d + 2)) (r i) →ₗ[Rᵐᵒᵖ]
      (ι i → Fin w → M))
    (h_dim : ∀ i, ℓ i + a i + p dₘ (d + 2) + r i + rood i =
      2 ^ K (i + 1) * ℓ (i + 1) + 2 ^ K (i + 1) * a (i + 1))
    (zeood : ∀ i, Dood i →
      Matrix (Fin (tood i)) (Fin (ℓ i + a i + p dₘ (d + 2) + r i + rood i)) M)
    (ze : ∀ i, Dze i → Matrix (Fin (1 + tood i + t i * w)) (Fin 1) R)
    (S₀ : ⟨M{2 ^ K 0 * ℓ 0 + 2 ^ K 0 * a 0}|(St₀)) (i : ℕ) :
    M × zookState M St₀ R Ch ι Dood Dze K dₘ t tood w i →
      (ι i → BHypercube (K i) → Fin w → M) →
      (Fin (2 ^ K i * ℓ i + 2 ^ K i * a i) → R) × (Mask R (K i) dₘ (d + 2) × Rows R (K i) (r i)) →
      ProbComp (CompView (SumcheckView M Ch (K i) d) (ι i) (BHypercube (K i) → Fin w → M)
          (SwitchView M (Dood i) (Dze i) (tood i)) (t i) × (Fin 0 → ι i) ×
        (M × zookState M St₀ R Ch ι Dood Dze K dₘ t tood w (i + 1)) ×
        (Fin (2 ^ K (i + 1) * ℓ (i + 1) + 2 ^ K (i + 1) * a (i + 1)) → R)) :=
  stagePre m (leftForm (zookForm m Enc h_dim zeood ze S₀ i))
    (rightForm (zookForm m Enc h_dim zeood ze S₀ i))
    (fun G j ↦ G (Fin.cast (h_dim i).symm j)) (zeood i) (ze i)

/-- The base case of ZOOK at level `i`, on a witness of the interleaved code whose randomness is a
mask and the seeds of the rows. -/
def zookLast
    (m : Fin dₘ → M)
    (Enc : ∀ i, MessageWithRandomness R (ℓ i) (a i) (p dₘ (d + 2)) (r i) →ₗ[Rᵐᵒᵖ]
      (ι i → Fin w → M))
    (h_dim : ∀ i, ℓ i + a i + p dₘ (d + 2) + r i + rood i =
      2 ^ K (i + 1) * ℓ (i + 1) + 2 ^ K (i + 1) * a (i + 1))
    (zeood : ∀ i, Dood i →
      Matrix (Fin (tood i)) (Fin (ℓ i + a i + p dₘ (d + 2) + r i + rood i)) M)
    (ze : ∀ i, Dze i → Matrix (Fin (1 + tood i + t i * w)) (Fin 1) R)
    (S₀ : ⟨M{2 ^ K 0 * ℓ 0 + 2 ^ K 0 * a 0}|(St₀)) (i : ℕ) :
    Execution (M × zookState M St₀ R Ch ι Dood Dze K dₘ t tood w i) (ι i)
      (BHypercube (K i) → Fin w → M)
      ((Fin (2 ^ K i * ℓ i + 2 ^ K i * a i) → R) × (Mask R (K i) dₘ (d + 2) × Rows R (K i) (r i)))
      (BaseView R M (BHypercube (K i) → Fin w → M) Ch (2 ^ K i * ℓ i + 2 ^ K i * a i)
        (2 ^ K i * (p dₘ (d + 2) + r i)) (t i)) (t i) Unit Unit Unit Unit Unit :=
  (baseExecution (Enc_C_flatₗ (Enc i)) (zookForm m Enc h_dim zeood ze S₀ i)).comapWit
    fun wit ↦ (wit.1, flatRand wit.2.1 wit.2.2)

/-- The honest execution of ZOOK: `N` stages, then the base case. -/
def zookExecution
    (N : ℕ) (m : Fin dₘ → M)
    (Enc : ∀ i, MessageWithRandomness R (ℓ i) (a i) (p dₘ (d + 2)) (r i) →ₗ[Rᵐᵒᵖ]
      (ι i → Fin w → M))
    (h_dim : ∀ i, ℓ i + a i + p dₘ (d + 2) + r i + rood i =
      2 ^ K (i + 1) * ℓ (i + 1) + 2 ^ K (i + 1) * a (i + 1))
    (zeood : ∀ i, Dood i →
      Matrix (Fin (tood i)) (Fin (ℓ i + a i + p dₘ (d + 2) + r i + rood i)) M)
    (ze : ∀ i, Dze i → Matrix (Fin (1 + tood i + t i * w)) (Fin 1) R)
    (S₀ : ⟨M{2 ^ K 0 * ℓ 0 + 2 ^ K 0 * a 0}|(St₀)) :=
  tailExecution (fun i ↦ maskedEnc (k := K i) (Enc i))
    (zookPre (Ch := Ch) m Enc h_dim zeood ze S₀) (zookLast (Ch := Ch) m Enc h_dim zeood ze S₀) N 0

/-- The simulator of ZOOK: the simulator of each stage for the distinguisher that runs the simulator
of the rest, ending with the simulator of the base case. -/
def zookSimulator
    (N : ℕ) (m : Fin dₘ → M)
    (Enc : ∀ i, MessageWithRandomness R (ℓ i) (a i) (p dₘ (d + 2)) (r i) →ₗ[Rᵐᵒᵖ]
      (ι i → Fin w → M))
    (h_dim : ∀ i, ℓ i + a i + p dₘ (d + 2) + r i + rood i =
      2 ^ K (i + 1) * ℓ (i + 1) + 2 ^ K (i + 1) * a (i + 1))
    (zeood : ∀ i, Dood i →
      Matrix (Fin (tood i)) (Fin (ℓ i + a i + p dₘ (d + 2) + r i + rood i)) M)
    (ze : ∀ i, Dze i → Matrix (Fin (1 + tood i + t i * w)) (Fin 1) R)
    (S₀ : ⟨M{2 ^ K 0 * ℓ 0 + 2 ^ K 0 * a 0}|(St₀))
    (simC : ∀ i, (Fin (t i) → ι i) → ProbComp (Fin (t i) → Fin w → M))
    (simze : ∀ i, ProbComp (Dood i × (Fin (tood i) → M)))
    (D : UniformQuery Unit Unit Unit td S O) :=
  tailSimulator (q := t) (bs := fun _ ↦ 0) (bb := t)
    (X := fun i ↦ M × zookState M St₀ R Ch ι Dood Dze K dₘ t tood w i)
    (A := fun i ↦ BHypercube (K i) → Fin w → M)
    (Vs := fun i ↦ CompView (SumcheckView M Ch (K i) d) (ι i) (BHypercube (K i) → Fin w → M)
      (SwitchView M (Dood i) (Dze i) (tood i)) (t i))
    (fun i S' O'
        (D' : UniformQuery (M × StageState M (zookState M St₀ R Ch ι Dood Dze K dₘ t tood w i) R
          Ch (ι i) (Dood i) (Dze i) (K i) dₘ (t i) (tood i) w) (ι (i + 1))
          (BHypercube (K (i + 1)) → Fin w → M) (t (i + 1)) S' O') ↦
      stageSimulator (Ch := Ch) (d := d) (ι := ι i) (Dood := Dood i) (Dze := Dze i) m
        (fun (x : M × zookState M St₀ R Ch ι Dood Dze K dₘ t tood w i) ε γ ↦
          baseRounds (K i) (x.1 <• (ε : R)) fun j ↦ (γ j : R))
        (sumcheckStmt m) sumcheckAns (ze i) (simze i) (rowsSim (k := K (i + 1)) (simC (i + 1)))
        D')
    (fun i ↦ baseSimulator (Ch := Ch) (Enc_C_flatₗ (Enc i))
      (zookForm (Ch := Ch) m Enc h_dim zeood ze S₀ i) D)
    (fun _ ↦ Fin.elim0) (fun _ ↦ id) N 0

/-- The error of the simulator of ZOOK: the sum over the stages `i < N` of
`2^{K_i} ζ_i + 2^{K_{i+1}} ζ_{i+1} + ζ_{ze,i}`. -/
def zookZKError (K : ℕ → ℕ) (ζ ζze : ℕ → ℝ) (N : ℕ) : ℝ :=
  ∑ i ∈ Finset.range N, (2 ^ K i * ζ i + (2 ^ K (i + 1) * ζ (i + 1) + ζze i))

omit [Ring R] [AddCommGroup M] [Module Rᵐᵒᵖ M] [SampleableType Ch] [SampleableType R]
  [∀ i, SampleableType (ι i)] [∀ i, SampleableType (Dood i)] [∀ i, SampleableType (Dze i)]
  [∀ i, SampleableType (Rows R (K i) (r i))] in
/-- The error of a chain whose last reduction is perfect is the sum of the errors of its
stages. -/
theorem tailError_eq_sum (ζs : ℕ → ℝ) : ∀ n i : ℕ,
    tailError ζs (fun _ ↦ 0) n i = ∑ j ∈ Finset.range n, ζs (i + j)
  | 0, _ => by simp [tailError]
  | n + 1, i => by
    rw [tailError, tailError_eq_sum ζs n (i + 1), Finset.sum_range_succ', add_comm]
    simp [add_assoc, add_comm 1]

/-- **Zero knowledge of ZOOK.** Let `m` generate `M` and let the challenges be central. For every
stage `i < N`, let the batching zero-evader be central, let `Enc i` be zero-knowledge with `p` spare
coordinates and error `ζ i`, and let the out-of-domain zero-evader be private with error `ζze i`.
Let the interleaved encoding of the last code, under a uniform mask and uniform seeds, be
zero-knowledge with error `2^{K_N} ζ_N`; it is so when `Enc N` is zero-knowledge with `p` spare
coordinates and error `ζ_N` (`IsZKEncoding.masked`). On a fresh input with a true claim, the
simulated view of `N` stages and the base case is at distance at most
`∑ᵢ (2^{Kᵢ} ζᵢ + 2^{Kᵢ₊₁} ζᵢ₊₁ + ζzeᵢ)` from the extended view. The simulator makes `t 0` uniform
queries to the input oracle. -/
theorem zookExecution_hvzk
    (N : ℕ) (h_Ch : ∀ (c : Ch) (y : R), Commute (c : R) y) (h_d : 1 ≤ d)
    (m : Fin dₘ → M) (h_m : ∀ θ : M, ∃ c : Fin dₘ → R, ∑ u, m u <• c u = θ)
    (Enc : ∀ i, MessageWithRandomness R (ℓ i) (a i) (p dₘ (d + 2)) (r i) →ₗ[Rᵐᵒᵖ]
      (ι i → Fin w → M))
    (h_dim : ∀ i, ℓ i + a i + p dₘ (d + 2) + r i + rood i =
      2 ^ K (i + 1) * ℓ (i + 1) + 2 ^ K (i + 1) * a (i + 1))
    (zeood : ∀ i, Dood i →
      Matrix (Fin (tood i)) (Fin (ℓ i + a i + p dₘ (d + 2) + r i + rood i)) M)
    (ze : ∀ i, Dze i → Matrix (Fin (1 + tood i + t i * w)) (Fin 1) R)
    (h_central_ze : ∀ i < N, ∀ ρ j (x : R), Commute (ze i ρ j 0) x)
    (S₀ : ⟨M{2 ^ K 0 * ℓ 0 + 2 ^ K 0 * a 0}|(St₀))
    (simC : ∀ i, (Fin (t i) → ι i) → ProbComp (Fin (t i) → Fin w → M)) (ζ : ℕ → ℝ)
    (h_zk : ∀ i < N, IsZKEncoding
      (fun x : (Fin (ℓ i + a i + p dₘ (d + 2)) → R) × (Fin (r i) → R) ↦ Enc i (plusMessage x))
      (t i) (simC i) (ζ i))
    (h_zk_base : IsZKEncoding (maskedEnc (k := K N) (Enc N)) (t N) (rowsSim (k := K N) (simC N))
      (2 ^ K N * ζ N))
    (simze : ∀ i, ProbComp (Dood i × (Fin (tood i) → M))) (ζze : ℕ → ℝ)
    (h_ze : ∀ i < N, IsPrivateZeroEvader (R := R) (n := ℓ i + a i + p dₘ (d + 2) + r i)
      (zeood i) (simze i) (ζze i))
    (D : UniformQuery Unit Unit Unit td S O) (x : M × St₀)
    (f : Fin (2 ^ K 0 * ℓ 0 + 2 ^ K 0 * a 0) → R) (h_x : ⟪S₀ x.2 0, f⟫ = x.1) :
    HVZKOn (zookExecution (Ch := Ch) N m Enc h_dim zeood ze S₀) D
      (zookSimulator N m Enc h_dim zeood ze S₀ simC simze D)
      (tailSel (q := t) (bs := fun _ ↦ 0) (bb := t) (fun _ ↦ Fin.elim0) (fun _ ↦ id) N 0) x
      (freshInput (maskedEnc (k := K 0) (Enc 0)) f) (zookZKError K ζ ζze N) := by
  have h_central : ∀ (c : Ch) (y : R), (c : R) * y = y * c := fun c y ↦ (h_Ch c y).eq
  have h_next : ∀ i < N, IsZKEncoding (maskedEnc (k := K (i + 1)) (Enc (i + 1))) (t (i + 1))
      (rowsSim (k := K (i + 1)) (simC (i + 1))) (2 ^ K (i + 1) * ζ (i + 1)) := by
    intro i h_i
    rcases Nat.lt_or_ge (i + 1) N with h | h
    · exact (h_zk (i + 1) h).masked
    · obtain rfl : N = i + 1 := by omega
      exact h_zk_base
  have h := tailExecution_hvzk (q := t) (bs := fun _ ↦ 0) (bb := t)
    (fun i ↦ maskedEnc (k := K i) (Enc i)) (zookPre (Ch := Ch) m Enc h_dim zeood ze S₀)
    (zookLast (Ch := Ch) m Enc h_dim zeood ze S₀) D
    (fun i S' O'
        (D' : UniformQuery (M × StageState M (zookState M St₀ R Ch ι Dood Dze K dₘ t tood w i) R
          Ch (ι i) (Dood i) (Dze i) (K i) dₘ (t i) (tood i) w) (ι (i + 1))
          (BHypercube (K (i + 1)) → Fin w → M) (t (i + 1)) S' O') ↦
      stageSimulator (Ch := Ch) (d := d) (ι := ι i) (Dood := Dood i) (Dze := Dze i) m
        (fun (x : M × zookState M St₀ R Ch ι Dood Dze K dₘ t tood w i) ε γ ↦
          baseRounds (K i) (x.1 <• (ε : R)) fun j ↦ (γ j : R))
        (sumcheckStmt m) sumcheckAns (ze i) (simze i) (rowsSim (k := K (i + 1)) (simC (i + 1)))
        D')
    (fun i ↦ baseSimulator (Ch := Ch) (Enc_C_flatₗ (Enc i))
      (zookForm (Ch := Ch) m Enc h_dim zeood ze S₀ i) D)
    (fun _ ↦ Fin.elim0) (fun _ ↦ id)
    (fun i x msg ↦ ⟪zookForm (Ch := Ch) m Enc h_dim zeood ze S₀ i x.2 0, msg⟫ = x.1)
    (fun i ↦ 2 ^ K i * ζ i + (2 ^ K (i + 1) * ζ (i + 1) + ζze i)) (fun _ ↦ 0) N 0
    (fun i _ x msg h_v ↦ baseExecution_hvzk_fresh (Enc_C_flatₗ (Enc i))
      (zookForm (Ch := Ch) m Enc h_dim zeood ze S₀ i) D (maskedEnc (Enc i))
      (fun wit ↦ (wit.1, flatRand wit.2.1 wit.2.2)) x.1 x.2 msg fun rnd ↦ ⟨rfl, h_v⟩)
    (fun i _ h_i S' O' D' x msg h_v ↦ by
      have h_s := stageExecution_hvzk m (Enc i) h_m h_Ch (h_zk i (by omega))
        (sumcheckClaim m (leftForm (zookForm (Ch := Ch) m Enc h_dim zeood ze S₀ i))
          (rightForm (zookForm (Ch := Ch) m Enc h_dim zeood ze S₀ i)))
        (fun (x : M × zookState M St₀ R Ch ι Dood Dze K dₘ t tood w i) ε γ ↦
          baseRounds (K i) (x.1 <• (ε : R)) fun j ↦ (γ j : R))
        (sumcheckStmt m) (fun _ ↦ sumcheckWit) sumcheckAns
        (maskedEnc (k := K (i + 1)) (Enc (i + 1)))
        (fun G j ↦ G (Fin.cast (h_dim i).symm j)) (zeood i) (ze i) (h_ze i (by omega))
        (h_next i (by omega)) D' x msg fun ε γ ↦ ⟨x.1 <• (ε : R),
          sumcheckClaim_consistent h_central h_d _ _ m x msg
            (by rw [slsla_leftForm_rightForm]; exact h_v) ε γ,
          consistent_baseRounds _ _ _⟩
      rw [stageExecution_eq_fresh_stagePre] at h_s
      exact h_s)
    (fun i _ h_i x msg h_v rnd out h_out ↦ stagePre_valid h_central h_d (Enc i) _ _ m (h_dim i)
      (zeood i) (ze i) (h_central_ze i (by omega)) x msg rnd
      (by rw [slsla_leftForm_rightForm]; exact h_v) out h_out)
    x f h_x
  rw [tailError_eq_sum] at h
  simp only [zero_add] at h
  exact h

end Protocol

end Zook

end Whir
