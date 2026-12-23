/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Julian Sutherland
-/
module

public import ArkLib.ProofSystem.Zook.Interaction.CodeSwitchSoundness
public import ArkLib.ProofSystem.Zook.Interaction.SumcheckSoundness

/-! # ZOOK: a stage

Theorem 9.12 of [CFW26]: the zero-knowledge sumcheck followed by the code switch. The sumcheck
ends with a claim on a word of the code `C^{+p}`, whose messages are a message and a mask of `C`.
The code switch re-encodes that message, its seed and an out-of-domain pad in the next interleaved
code, so a stage goes from the relation of one interleaved code to the relation of the next.

## Correspondence with [CFW26]

* `plusEnc`: Definition 3.25, as used in Theorem 9.12.
* `sumcheckForm`: Theorem 6.3.
* `stage`, `stageError`, `stage_rbrSoundness`: Theorem 9.12.

## References

* [Chiesa, A., Fenzi, G., and Weissenberg, G., *Zero-Knowledge IOPPs for Constrained
    Interleaved Codes*][CFW26]
-/

@[expose] public section

namespace Whir

namespace Zook

open Interactive Interactive.Choreo Interaction OracleComp
open PFunctor FreeM
open scoped Interactive.Choreo.ProtocolNotation ENNReal RightActions

section Reindex

variable {R M A ι St : Type} [Ring R] [AddCommGroup M] [Module Rᵐᵒᵖ M]
  {n n' n₁ n₂ s : ℕ}

/-- An encoding with its message reindexed along `n' = n`. -/
def castEncoding (h : n' = n) (Enc_C : Encoding R n s ι A) : Encoding R n' s ι A :=
  fun x ↦ Enc_C (fun i ↦ x.1 (Fin.cast h.symm i), x.2)

omit [Ring R] in
theorem castEncoding_injective (h : n' = n) (Enc_C : Encoding R n s ι A)
    (h_inj : Function.Injective Enc_C) : Function.Injective (castEncoding h Enc_C) := by
  subst h
  exact h_inj

omit [Ring R] in
theorem range_castEncoding (h : n' = n) (Enc_C : Encoding R n s ι A) :
    Set.range (castEncoding h Enc_C) = Set.range Enc_C := by
  subst h
  rfl

theorem relaxedLanguage_castEncoding [Fintype ι] [Nonempty ι] [DecidableEq A] (h : n' = n)
    (Enc_C : Encoding R n s ι A) (sl : ⟨M{n'}|(St)) (δ : ℝ) :
    relaxedLanguage (castEncoding h Enc_C) sl δ =
      relaxedLanguage Enc_C (castForm h.symm sl) δ := by
  subst h
  rfl

/-- The first `n₁` columns of a linear form. -/
def leftForm (S : ⟨M{n₁ + n₂}|(St)) : ⟨M{n₁}|(St) :=
  fun st ↦ Matrix.of fun i c ↦ S st i (Fin.castAdd n₂ c)

/-- The last `n₂` columns of a linear form. -/
def rightForm (S : ⟨M{n₁ + n₂}|(St)) : ⟨M{n₂}|(St) :=
  fun st ↦ Matrix.of fun i c ↦ S st i (Fin.natAdd n₁ c)

omit [Ring R] [AddCommGroup M] [Module Rᵐᵒᵖ M] in
theorem slsla_leftForm_rightForm (S : ⟨M{n₁ + n₂}|(St)) :
    slsla (leftForm S) (rightForm S) = S := by
  funext st
  ext i c
  simp only [slsla, leftForm, rightForm, Matrix.of_apply]
  exact congrFun (Fin.append_castAdd_natAdd (f := S st i)) c

omit [Ring R] [AddCommGroup M] [Module Rᵐᵒᵖ M] in
theorem leftForm_slsla (sl : ⟨M{n₁}|(St)) (slₐ : ⟨M{n₂}|(St)) : leftForm (slsla sl slₐ) = sl := by
  funext st
  ext i c
  simp [leftForm, slsla]

omit [Ring R] [AddCommGroup M] [Module Rᵐᵒᵖ M] in
theorem rightForm_slsla (sl : ⟨M{n₁}|(St)) (slₐ : ⟨M{n₂}|(St)) :
    rightForm (slsla sl slₐ) = slₐ := by
  funext st
  ext i c
  simp [rightForm, slsla]

end Reindex

section Plus

variable {R M «Σ» ι St : Type} [Ring R] [AddCommGroup M] [Module Rᵐᵒᵖ M]
  [AddCommMonoid «Σ»] [Module Rᵐᵒᵖ «Σ»]
  {K k ℓ a dₘ dₛ r n : ℕ} {Ch : Set R}

/-- A message `(main, aux, mask)` of `C^{+p}` with its seed, as a message with randomness. -/
def plusMessage {p : ℕ} :
    (Fin (ℓ + a + p) → R) × (Fin r → R) →ₗ[Rᵐᵒᵖ] MessageWithRandomness R ℓ a p r where
  toFun x := ⟨fun i ↦ x.1 (Fin.castAdd p (Fin.castAdd a i)),
    fun i ↦ x.1 (Fin.castAdd p (Fin.natAdd ℓ i)), fun i ↦ x.1 (Fin.natAdd (ℓ + a) i), x.2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The encoding of `C^{+p}`: the mask is part of the message, and the seed is the randomness. -/
def plusEnc {p : ℕ} (Enc_C : MessageWithRandomness R ℓ a p r →ₗ[Rᵐᵒᵖ] (ι → «Σ»)) :
    (Fin (ℓ + a + p) → R) × (Fin r → R) →ₗ[Rᵐᵒᵖ] (ι → «Σ») :=
  Enc_C.comp plusMessage

/-- The output linear form `sl_sc` of the sumcheck on the messages of `C^{+p}`: the fixed input
forms times `ε` on the message, and the mask form on the mask. -/
def sumcheckForm (m : Fin dₘ → M) (sl : ⟨M{2 ^ K * ℓ}|(St)) (slₐ : ⟨M{2 ^ K * a}|(St)) :
    ⟨M{ℓ + a + p dₘ dₛ}|(((St × (Fin K → Ch)) × Ch) × ((Fin K → R) × (Fin dₘ → M))) :=
  fun s ↦ Matrix.of fun _ ↦ Fin.append
    (Fin.append
      (fun i ↦ (⊙[K] (castForm (two_pow_split (Nat.add_zero K).symm ℓ) sl))
        (s.1.1.1, fun i ↦ (s.1.1.2 i : R)) 0 (Fin.cast (by simp) i) <• (s.1.2 : R))
      (fun i ↦ (⊙[K] (castForm (two_pow_split (Nat.add_zero K).symm a) slₐ))
        (s.1.1.1, fun i ↦ (s.1.1.2 i : R)) 0 (Fin.cast (by simp) i) <• (s.1.2 : R)))
    (slᵤ (K + 0) dₘ dₛ
      (Fin.append (fun i ↦ (s.1.1.2 i : R)) ((Fin.elim0 : BHypercube 0) : Fin 0 → R), m) 0)

omit [AddCommGroup M] in
theorem innerProd_rowBlocks_zero [AddCommMonoid M] [Module Rᵐᵒᵖ M] (h : n = 2 ^ 0 * n)
    (w : Fin (2 ^ 0 * n) → M) (v : Fin n → R) :
    ⟪w, (rowBlocks R 0 n).symm fun _ ↦ v⟫ = ∑ i : Fin n, w (Fin.cast h i) <• v i := by
  unfold innerProd
  rw [← (finCongr h).sum_comp]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have h_v := rowBlocks_apply (x := (rowBlocks R 0 n).symm fun _ ↦ v) (b := default) (c := i)
    (i := Fin.cast h i) (by simp)
  rw [Equiv.apply_symm_apply] at h_v
  simp [h_v]

variable [DecidableEq M] [DecidableEq «Σ»] [Fintype ι] [Nonempty ι]

omit [DecidableEq M] in
/-- A claim of the code switch on `C^{+p}` gives the output claim of the sumcheck. -/
theorem mem_outputLanguage_of_relaxedLanguage
    (h_central : ∀ (c : Ch) (x : R), (c : R) * x = x * c)
    (Enc_C : MessageWithRandomness R ℓ a (p dₘ dₛ) r →ₗ[Rᵐᵒᵖ] (ι → «Σ»))
    (sl : ⟨M{2 ^ K * ℓ}|(St)) (slₐ : ⟨M{2 ^ K * a}|(St)) (m : Fin dₘ → M) (δ : ℝ)
    (x : OutputStatement M St R Ch K dₘ) (y : InterleavedWord ι «Σ» 0)
    (h : ((x.1, x.2), fun z ↦ y z Fin.elim0) ∈
      relaxedLanguage (plusEnc Enc_C) (sumcheckForm m sl slₐ) δ) :
    (x, y) ∈ outputLanguage Enc_C sl slₐ m δ := by
  obtain ⟨F, seed, ybar, h_d, rfl, h_claim⟩ := h
  let main : Fin ℓ → R := fun i ↦ F (Fin.castAdd _ (Fin.castAdd a i))
  let aux : Fin a → R := fun i ↦ F (Fin.castAdd _ (Fin.natAdd ℓ i))
  let mask : Fin (p dₘ dₛ) → R := fun i ↦ F (Fin.natAdd (ℓ + a) i)
  refine ⟨Fin.append ((rowBlocks R 0 ℓ).symm fun _ ↦ main) ((rowBlocks R 0 a).symm fun _ ↦ aux),
    (rowBlocks R 0 (p dₘ dₛ + r)).symm fun _ ↦ Fin.append mask seed, ?_, ?_⟩
  · obtain ⟨S, h_S, h_agree⟩ := (relHammingDist_le_iff_exists_agree _ _ δ).mp h_d
    refine (relHammingDist_le_iff_exists_agree _ _ δ).mpr ⟨S, h_S, fun z h_z ↦ funext fun b ↦ ?_⟩
    rw [Enc_C_flat_apply, Subsingleton.elim b Fin.elim0]
    exact h_agree z h_z
  · have h_comm (w : M) (c : R) : (w <• (x.2.1.2 : R)) <• c = (w <• c) <• (x.2.1.2 : R) := by
      rw [← mul_smul, ← mul_smul, ← MulOpposite.op_mul, ← MulOpposite.op_mul,
        h_central x.2.1.2 c]
    have h_masks : rowMasks ((rowBlocks R 0 (p dₘ dₛ + r)).symm fun _ ↦ Fin.append mask seed) =
        fun _ ↦ mask := by
      funext b i
      simp [rowMasks]
    rw [h_masks, slsla_apply, innerProd_rowBlocks_zero (by simp),
      innerProd_rowBlocks_zero (by simp), ← h_claim, Ψ,
      Fintype.sum_subsingleton _ (Fin.elim0 : BHypercube 0)]
    simp only [innerProd, sumcheckForm, Matrix.of_apply, Fin.sum_univ_add, Fin.append_left,
      Fin.append_right, h_comm, ← Finset.smul_sum, smul_add, main, aux, mask]
    abel

end Plus

section Flat

variable {R «Σ» ι : Type} [Ring R] [AddCommMonoid «Σ»] [Module Rᵐᵒᵖ «Σ»]
  {k ℓ a dₘ dₛ r : ℕ}

theorem append_add {α : Type} [Add α] {m n : ℕ} (u u' : Fin m → α) (v v' : Fin n → α) :
    Fin.append (u + u') (v + v') = Fin.append u v + Fin.append u' v' := by
  funext i
  refine Fin.addCases (fun i ↦ ?_) (fun i ↦ ?_) i <;> simp

theorem append_smul {S α : Type} [SMul S α] {m n : ℕ} (c : S) (u : Fin m → α) (v : Fin n → α) :
    Fin.append (c • u) (c • v) = c • Fin.append u v := by
  funext i
  refine Fin.addCases (fun i ↦ ?_) (fun i ↦ ?_) i <;> simp

theorem equivAppend_symm_add {p : ℕ} (u u' : Fin (ℓ + a) → R) (v v' : Fin (p + r) → R) :
    (equivAppend R ℓ a p r).symm (u + u', v + v') =
      (equivAppend R ℓ a p r).symm (u, v) + (equivAppend R ℓ a p r).symm (u', v') :=
  rfl

theorem equivAppend_symm_smul {p : ℕ} (c : Rᵐᵒᵖ) (u : Fin (ℓ + a) → R) (v : Fin (p + r) → R) :
    (equivAppend R ℓ a p r).symm (c • u, c • v) = c • (equivAppend R ℓ a p r).symm (u, v) :=
  rfl

/-- The flat interleaved encoding of a linear encoding, as a linear map. -/
def Enc_C_flatₗ (Enc_C : MessageWithRandomness R ℓ a (p dₘ dₛ) r →ₗ[Rᵐᵒᵖ] (ι → «Σ»)) :
    (Fin (2 ^ k * ℓ + 2 ^ k * a) → R) × (Fin (2 ^ k * (p dₘ dₛ + r)) → R) →ₗ[Rᵐᵒᵖ]
      (ι → BHypercube k → «Σ») where
  toFun x := Enc_C_flat Enc_C x.1 x.2
  map_add' x y := by
    funext z b
    have h_arg : (equivAppend R ℓ a (p dₘ dₛ) r).symm
        (Fin.append (rowBlocks R k ℓ (fun i ↦ (x + y).1 (Fin.castAdd _ i)) b)
          (rowBlocks R k a (fun i ↦ (x + y).1 (Fin.natAdd _ i)) b),
          rowBlocks R k (p dₘ dₛ + r) (x + y).2 b) =
        (equivAppend R ℓ a (p dₘ dₛ) r).symm
          (Fin.append (rowBlocks R k ℓ (fun i ↦ x.1 (Fin.castAdd _ i)) b)
            (rowBlocks R k a (fun i ↦ x.1 (Fin.natAdd _ i)) b),
            rowBlocks R k (p dₘ dₛ + r) x.2 b) +
        (equivAppend R ℓ a (p dₘ dₛ) r).symm
          (Fin.append (rowBlocks R k ℓ (fun i ↦ y.1 (Fin.castAdd _ i)) b)
            (rowBlocks R k a (fun i ↦ y.1 (Fin.natAdd _ i)) b),
            rowBlocks R k (p dₘ dₛ + r) y.2 b) := by
      rw [← equivAppend_symm_add, ← append_add]
      rfl
    simp only [Enc_C_flat_eq, Pi.add_apply]
    rw [h_arg, map_add]
    rfl
  map_smul' c x := by
    funext z b
    have h_arg : (equivAppend R ℓ a (p dₘ dₛ) r).symm
        (Fin.append (rowBlocks R k ℓ (fun i ↦ (c • x).1 (Fin.castAdd _ i)) b)
          (rowBlocks R k a (fun i ↦ (c • x).1 (Fin.natAdd _ i)) b),
          rowBlocks R k (p dₘ dₛ + r) (c • x).2 b) =
        c • (equivAppend R ℓ a (p dₘ dₛ) r).symm
          (Fin.append (rowBlocks R k ℓ (fun i ↦ x.1 (Fin.castAdd _ i)) b)
            (rowBlocks R k a (fun i ↦ x.1 (Fin.natAdd _ i)) b),
            rowBlocks R k (p dₘ dₛ + r) x.2 b) := by
      rw [← equivAppend_symm_smul, ← append_smul]
      rfl
    simp only [Enc_C_flat_eq, Pi.smul_apply, RingHom.id_apply]
    rw [h_arg, map_smul]
    rfl

end Flat


section Stage

variable {R M «Σ₂» ι ι' St Dood Dze : Type} [Ring R] [AddCommGroup M] [Module Rᵐᵒᵖ M]
  [DecidableEq M] [DecidableEq «Σ₂»]
  [Fintype ι] [Nonempty ι] [Fintype ι'] [Nonempty ι']
  {K ℓ a r K' ℓ' a' r' dₘ dₛ rood w t tood : ℕ} {Ch : Set R}

omit [DecidableEq M] in
theorem inputLanguage_leftForm_rightForm
    (Enc_C₂ : MessageWithRandomness R ℓ' a' (p dₘ dₛ) r' → ι' → «Σ₂»)
    (S : ⟨M{2 ^ K' * ℓ' + 2 ^ K' * a'}|(St)) (δ : ℝ) :
    inputLanguage Enc_C₂ (leftForm S) (rightForm S) δ =
      relaxedLanguage (Function.uncurry (Enc_C_flat Enc_C₂)) S δ := by
  unfold inputLanguage relationPre
  rw [slsla_leftForm_rightForm]
  rfl

/-- The virtual oracle that reads a word with one row as a plain word. -/
def unitRowsMap {A : Type} :
    OracleMap (interleavedSlot ι A 0).bundle (wordSlot ι A).bundle where
  f y := fun z ↦ y z Fin.elim0
  impl.toFun z := do
    let column ← liftM ((interleavedSlot ι A 0).bundle.spec.query z)
    return column Fin.elim0
  law _ _ := rfl

/-- The state of the claim after the sumcheck: `((st, γ), ε)` and `(γ, m)`. -/
abbrev SumcheckState (M St R Ch : Type) (K dₘ : ℕ) : Type :=
  ((St × (Fin K → Ch)) × Ch) × ((Fin K → R) × (Fin dₘ → M))

/-- The state of the claim after a stage: the state after the sumcheck, the out-of-domain sample,
the queried positions and the batching randomness. -/
abbrev StageState (M St R Ch ι Dood Dze : Type) (K dₘ t tood w : ℕ) : Type :=
  SwitchState (SumcheckState M St R Ch K dₘ) Dood ι Dze t tood w

/-- The folded state of the sumcheck as a message of `C^{+p}` with its seed: the message, the mask
of the only row, and its seed. A state with a variable left gives `0`. -/
def plusWitness : FoldedWitness R ℓ a dₘ dₛ r → (Fin (ℓ + a + p dₘ dₛ) → R) × (Fin r → R)
  | ⟨0, f, σ, seed⟩ =>
    (Fin.append
      (Fin.append (rowBlocks R 0 ℓ (fun i ↦ f (Fin.castAdd _ i)) Fin.elim0)
        (rowBlocks R 0 a (fun i ↦ f (Fin.natAdd _ i)) Fin.elim0))
      (s_b σ Fin.elim0), seed Fin.elim0)
  | ⟨_ + 1, _⟩ => 0

/-- The output of the sumcheck read as an input of the code switch on `C^{+p}`. -/
def toSwitch :
    OracleScript
      (OutputStatement M St R Ch K dₘ) (interleavedSlot ι (Fin w → M) 0).bundle
      (M × SumcheckState M St R Ch K dₘ) (wordSlot ι (Fin w → M)).bundle
      OracleProtocolSpec.done
      (FoldedWitness R ℓ a dₘ dₛ r) ((Fin (ℓ + a + p dₘ dₛ) → R) × (Fin r → R)) :=
  protocol
    input x, oracles f, witness wit
    output x, oracles unitRowsMap.comp f, witness plusWitness wit

/-- Round-by-round soundness of `toSwitch`, which has no challenge. -/
theorem toSwitch_rbrSoundness
    (h_central : ∀ (c : Ch) (x : R), (c : R) * x = x * c)
    (Enc_C : MessageWithRandomness R ℓ a (p dₘ dₛ) r →ₗ[Rᵐᵒᵖ] (ι → Fin w → M))
    (sl : ⟨M{2 ^ K * ℓ}|(St)) (slₐ : ⟨M{2 ^ K * a}|(St)) (m : Fin dₘ → M) (δ : ℝ) :
    (oracleVerifier (toSwitch (ι := ι) (w := w) (K := K) (ℓ := ℓ) (a := a) (dₘ := dₘ) (dₛ := dₛ)
      (r := r) (M := M) (St := St) (Ch := Ch))).rbrSoundness
      (outputLanguage Enc_C sl slₐ m δ)
      (relaxedLanguage (plusEnc Enc_C) (sumcheckForm m sl slₐ) δ)
      (fun _ ↦ 0) := by
  refine oracleVerifier_rbrSoundnessUsing_of_badEvents _ _ _ _ _ (fun _ ↦ .done)
    (fun _ _ ↦ trivial) fun x h_x tr _ h_out ↦ h_x ?_
  obtain ⟨x, y⟩ := x
  obtain ⟨⟩ := tr
  exact mem_outputLanguage_of_relaxedLanguage h_central Enc_C sl slₐ m δ x y h_out

omit [DecidableEq «Σ₂»] [Fintype ι'] [Nonempty ι'] in
/-- The flat interleaved encoding has the interleaved code as its range. -/
theorem range_uncurry_Enc_C_flat {R : Type}
    (Enc_C₂ : MessageWithRandomness R ℓ' a' (p dₘ dₛ) r' → ι' → «Σ₂») :
    Set.range (Function.uncurry (Enc_C_flat (k := K') Enc_C₂)) =
      ic (Set.range Enc_C₂) (BHypercube K') := by
  ext v
  constructor
  · rintro ⟨x, rfl⟩
    exact Enc_C_flat_mem_ic Enc_C₂ x.1 x.2
  · intro h_v
    obtain ⟨f, rand, h_eq⟩ := exists_Enc_C_flat_eq Enc_C₂ v h_v
    exact ⟨(f, rand), h_eq⟩

variable (M «Σ₂» ι ι') in
/-- The protocol spec of a stage: the mask sum, `K` sumcheck rounds, then the code switch. -/
abbrev stageProtocolSpec (Ch Dood Dze : Type) (K K' dₛ t tood : ℕ) : OracleProtocolSpec :=
  (maskProtocolSpec M Ch).append fun _ ↦
    repeatProtocolSpec (fun _ ↦ roundProtocolSpec M Ch dₛ) K
      (codeSwitchProtocolSpec M (BHypercube K' → «Σ₂») ι ι' Dood Dze t tood)

/-- A stage of ZOOK: the zero-knowledge sumcheck on the interleaved code, then the code switch from
`C^{+p}` to the next interleaved code. The message of the new code is the message of the code
switch, reindexed along `h_dim`, and its randomness is a mask and the seeds of the rows. -/
def stage
    [SampleableType R]
    (m : Fin dₘ → M)
    (sl : ⟨M{2 ^ K * ℓ}|(St)) (slₐ : ⟨M{2 ^ K * a}|(St))
    (Enc_C₂ : MessageWithRandomness R ℓ' a' (p dₘ dₛ) r' → ι' → «Σ₂»)
    (h_dim : ℓ + a + p dₘ dₛ + r + rood = 2 ^ K' * ℓ' + 2 ^ K' * a')
    (zeood : Dood → Matrix (Fin tood) (Fin (ℓ + a + p dₘ dₛ + r + rood)) M)
    (ze : Dze → Matrix (Fin (1 + tood + t * w)) (Fin 1) R) :
    OracleScript
      (M × St) (interleavedSlot ι (Fin w → M) (K + 0)).bundle
      (M × StageState M St R Ch ι Dood Dze K dₘ t tood w) (interleavedSlot ι' «Σ₂» (K' + 0)).bundle
      (stageProtocolSpec M «Σ₂» ι ι' Ch Dood Dze K K' dₛ t tood)
      (MaskedWitness R K ℓ a dₘ dₛ r) (MaskedWitness R K' ℓ' a' dₘ dₛ r') :=
  protocol
    input statement
    run maskRound m
    repeat j < K, statement (RoundStatement M St Ch j)
      run sumcheckRound m sl slₐ j
    run foldOutput m
    run toSwitch
    run codeSwitch (castEncoding h_dim (Function.uncurry (Enc_C_flat' Enc_C₂))) zeood ze
      (fun x ↦ (fun i ↦ x.1 (Fin.cast h_dim.symm i), x.2))

variable [SampleableType Ch] [SampleableType ι] [SampleableType Dood] [SampleableType Dze]

variable (M «Σ₂» ι ι' Dood Dze Ch) in
/-- The errors of a stage: those of the sumcheck, then those of the code switch. -/
noncomputable def stageError (C : Set (ι → Fin w → M)) (C' : Set (ι' → BHypercube K' → «Σ₂»))
    (K dₛ t tood : ℕ) (δ δ' : ℝ) (εood εzero : ℝ≥0∞) :
    ChallengeNode oracleRoles (stageProtocolSpec M «Σ₂» ι ι' Ch Dood Dze K K' dₛ t tood) → ℝ≥0∞ :=
  combineDraw (m := fun _ ↦ ℝ≥0∞) oracleRoles (maskProtocolSpec M Ch)
    (fun _ ↦ repeatProtocolSpec (fun _ ↦ roundProtocolSpec M Ch dₛ) K
      (codeSwitchProtocolSpec M (BHypercube K' → «Σ₂») ι ι' Dood Dze t tood))
    (fun _ ↦ maskError M Ch C K δ)
    fun _ ↦ repeatNodes (M := fun _ ↦ ℝ≥0∞) K _ (fun j _ ↦ roundError M Ch C K dₛ δ j)
      (codeSwitchError M (BHypercube K' → «Σ₂») ι ι' Dood Dze C' t tood δ δ' εood εzero)

/-- Round-by-round soundness of a stage, from the relation of the interleaved code to the relation
of the next one. -/
theorem stage_rbrSoundness
    [Finite Ch] [SampleableType R]
    (h_central : ∀ (c : Ch) (x : R), (c : R) * x = x * c)
    (Enc_C : MessageWithRandomness R ℓ a (p dₘ dₛ) r →ₗ[Rᵐᵒᵖ] (ι → Fin w → M))
    (h_inj : Function.Injective Enc_C)
    (sl : ⟨M{2 ^ K * ℓ}|(St)) (slₐ : ⟨M{2 ^ K * a}|(St)) (m : Fin dₘ → M) (δ δ' : ℝ)
    (h_δ : δ < (Code.minRelHammingDistCode (Set.range Enc_C) : ℝ))
    (h_d : 3 ≤ dₛ)
    (sl' : ⟨M{2 ^ K * ℓ}|(St)) (slₐ' : ⟨M{2 ^ K * a}|(St))
    (Enc_C₂ : MessageWithRandomness R ℓ' a' (p dₘ dₛ) r' → ι' → «Σ₂»)
    (h_inj₂ : Function.Injective Enc_C₂)
    (h_dim : ℓ + a + p dₘ dₛ + r + rood = 2 ^ K' * ℓ' + 2 ^ K' * a')
    (zeood : Dood → Matrix (Fin tood) (Fin (ℓ + a + p dₘ dₛ + r + rood)) M)
    (ze : Dze → Matrix (Fin (1 + tood + t * w)) (Fin 1) R)
    (εood εzero : ℝ≥0∞)
    (h_central_ze : ∀ ρ i (x : R), Commute (ze ρ i 0) x)
    (h_ood : IsZeroEvaderR R zeood εood)
    (h_ze : IsZeroEvaderM M ze εzero) :
    (oracleVerifier (stage m sl' slₐ' Enc_C₂ h_dim zeood ze)).rbrSoundness
      (inputLanguage Enc_C sl slₐ δ)
      (inputLanguage Enc_C₂
        (leftForm (castForm h_dim.symm
          (switchForm (sumcheckForm m sl slₐ) (plusEnc Enc_C) zeood ze)))
        (rightForm (castForm h_dim.symm
          (switchForm (sumcheckForm m sl slₐ) (plusEnc Enc_C) zeood ze))) δ')
      (stageError M «Σ₂» ι ι' Dood Dze Ch (Set.range Enc_C)
        (ic (Set.range Enc_C₂) (BHypercube K')) K dₛ t tood δ δ' εood εzero) := by
  have h_cs := codeSwitch_rbrSoundness (plusEnc Enc_C)
    (castEncoding h_dim (Function.uncurry (Enc_C_flat Enc_C₂)))
    (castEncoding h_dim (Function.uncurry (Enc_C_flat' Enc_C₂)))
    (sumcheckForm (Ch := Ch) m sl slₐ) zeood ze
    (fun x ↦ (fun i ↦ x.1 (Fin.cast h_dim.symm i), x.2)) δ δ' εood εzero
    (castEncoding_injective h_dim _ fun x x' h_eq ↦
      Prod.ext (Enc_C_flat_injective Enc_C₂ h_inj₂ h_eq).1
        (Enc_C_flat_injective Enc_C₂ h_inj₂ h_eq).2)
    h_central_ze h_ood h_ze
  rw [range_castEncoding, range_uncurry_Enc_C_flat] at h_cs
  have h_tail := rbrSoundnessUsing_bind _ _ (foldOutput_rbrSoundness Enc_C sl slₐ m δ)
    (rbrSoundnessUsing_bind _ _
      (toSwitch_rbrSoundness h_central Enc_C sl slₐ m δ) h_cs)
  have h_loop := rbrSoundness_repeatUp
      (T := fun j ↦ RoundStatement M St Ch j)
      (B := fun _ ↦ (interleavedSlot ι (Fin w → M) (K + 0)).bundle)
      (W := fun _ ↦ FoldedWitness R ℓ a dₘ dₛ r)
      (p := fun _ ↦ roundProtocolSpec M Ch dₛ)
      K (fun j x ↦ sumcheckRound m sl' slₐ' j x)
      (fun x ↦ (foldOutput m x).bind fun y ↦ (toSwitch y).bind fun z ↦
        codeSwitch (castEncoding h_dim (Function.uncurry (Enc_C_flat' Enc_C₂))) zeood ze
          (fun x ↦ (fun i ↦ x.1 (Fin.cast h_dim.symm i), x.2)) z)
      (midLanguage Enc_C sl slₐ m δ) (fun j _ ↦ roundError M Ch (Set.range Enc_C) K dₛ δ j)
      (fun j ↦ sumcheckRound_rbrSoundness Enc_C sl slₐ m δ h_central h_inj h_δ h_d sl' slₐ' j
        j.isLt)
      h_tail
  rw [inputLanguage_leftForm_rightForm, ← relaxedLanguage_castEncoding h_dim,
    Choreo.rbrSoundness_iff_uniformDraw, uniformDraw_append]
  exact rbrSoundnessUsing_bind _ _ (maskRound_rbrSoundness Enc_C sl slₐ m δ h_inj) h_loop

end Stage

end Zook

end Whir

end
