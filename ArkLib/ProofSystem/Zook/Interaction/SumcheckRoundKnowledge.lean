/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Julian Sutherland
-/
module

public import ArkLib.ProofSystem.Zook.Interaction.SumcheckKnowledge
public import ArkLib.ProofSystem.Zook.Shared.RoundCoreKnowledge

/-! # ZOOK: knowledge soundness of a sumcheck round, and of the sumcheck

The sumcheck rounds of Lemma 6.6 of [CFW26]: the extractor of a round and item 2 of the error
bounds in its proof. The extractor `unfoldWitness` takes a witness after the challenge of
round `j`, reads the agreement set of its codeword with the fold of the oracle, and decodes the
fold before the challenge on this set. The bad event `RoundBadEvent` is `RoundBad` for the two
halves of the fold before the challenge, with the claim polynomials of the candidate pairs
(`candidatePoly`). The event is bounded by `roundError` for every input
(`round_challenge_knowledge`), and outside it the extractor is correct
(`midRelation_unfoldWitness`). `sumcheck_rbrKnowledgeSoundness` composes the mask round, the
rounds and the output step.

## Definitions that are not computed

`unfoldWitness` chooses the decoded witness; an erasure-correction algorithm for the code would
compute it. `agreementSet` decides the equality of two symbols classically, so that the statements
on the extractors fix no decision procedure. `claimPoly` chooses the round polynomial of a witness
whose rows have their own masks: only its existence is proved (`claim_step`), and the explicit
polynomial `honestStepPoly` is for the masks of the honest prover. `candidatePoly` chooses the
witness of a pair of words. The three occur only in the extractors that decode and in the bad
event of a round. No script calls them.

## Correspondence with [CFW26]

* `unfoldWitness`: Lemma 6.6, the extractor of a sumcheck round.
* `claimPoly`: the polynomial of equation (8) plus the term of the message, as in item 2 of the
  error bounds in the proof of Lemma 6.6.
* `RoundBadEvent`, `round_challenge_knowledge`, `midRelation_unfoldWitness`,
  `sumcheckRound_rbrKnowledgeSoundness`: Lemma 6.6, item 2 of the error bounds in its proof.
* `sumcheck_rbrKnowledgeSoundness`: Lemma 6.6.

## References

* [Chiesa, A., Fenzi, G., and Weissenberg, G., *Zero-Knowledge IOPPs for Constrained
    Interleaved Codes*][CFW26]
-/

@[expose] public section

namespace Whir

namespace Zook

open Interactive Interactive.Choreo Interaction OracleComp
open PFunctor FreeM
open scoped ENNReal RightActions

variable {R M «Σ» ι St : Type} [Ring R] [AddCommGroup M] [Module Rᵐᵒᵖ M] [DecidableEq M]
  [AddCommMonoid «Σ»] [Module Rᵐᵒᵖ «Σ»] [DecidableEq «Σ»] [Fintype ι] [Nonempty ι]
  {K ℓ a dₘ dₛ r : ℕ}
  {Ch : Set R}

section Extractor

/-- The positions at which two words agree. -/
noncomputable def agreementSet {A : Type} (u v : ι → A) : Finset ι :=
  open Classical in Finset.univ.filter fun z ↦ u z = v z

omit [Nonempty ι] in
/-- A position is in the agreement set exactly when the two words agree there. -/
theorem mem_agreementSet {A : Type} (u v : ι → A) (z : ι) : z ∈ agreementSet u v ↔ u z = v z := by
  simp [agreementSet]

/-- The agreement set of two `δ`-close words has relative size at least `1 - δ`. -/
theorem le_card_agreementSet {A : Type} [DecidableEq A] (u v : ι → A) (δ : ℝ)
    (h : (δᵣ(u, v) : ℝ) ≤ δ) : (1 - δ) * Fintype.card ι ≤ (agreementSet u v).card := by
  obtain ⟨S, h_S, h_agree⟩ := (relHammingDist_le_iff_exists_agree u v δ).mp h
  refine h_S.trans ?_
  exact_mod_cast Finset.card_le_card fun z h_z ↦ (mem_agreementSet u v z).mpr (h_agree z h_z)

/-- The extractor of a sumcheck round. Let `⟨k, f', rand'⟩` be a witness after the challenge `g` of
round `j`, and let `S` be the agreement set of its codeword with the fold of the oracle `y` at
`(γ, g)`. The extractor returns a witness with `2 ^ (k + 1)` rows whose codeword agrees on `S` with
the fold of `y` at `γ`. It returns the zero witness if there is none, or if the numbers of rows do
not match.

This is erasure correction of the fold of `y` at `γ` on the set `S`. The definition chooses the
witness and does not compute it: an erasure-correction algorithm for the code would compute it. -/
noncomputable def unfoldWitness (Enc_C : MessageWithRandomness R ℓ a (p dₘ dₛ) r → ι → «Σ»)
    (j : ℕ) (y : InterleavedWord ι «Σ» (K + 0)) (γ : Fin j → Ch) (g : Ch)
    (w : MidWitness R ℓ a (p dₘ dₛ) r) : MidWitness R ℓ a (p dₘ dₛ) r :=
  open Classical in
  if h : K = j + 1 + w.1 then
    if h_ex : ∃ w' : FlatWitness R (w.1 + 1) ℓ a (p dₘ dₛ) r,
        ∀ z ∈ agreementSet
          (fold (j + 1) (splitRows h y) fun i ↦ ((Fin.snoc γ g : Fin (j + 1) → Ch) i : R))
          (Enc_C_flat Enc_C w.2.1 w.2.2),
        fold j (splitRows (show K = j + (w.1 + 1) by omega) y) (fun i ↦ (γ i : R)) z =
          Enc_C_flat Enc_C w'.1 w'.2 z then
      ⟨w.1 + 1, h_ex.choose⟩
    else ⟨w.1 + 1, 0⟩
  else ⟨w.1 + 1, 0⟩

end Extractor

section ClaimPoly

variable (h_d : 3 ≤ dₛ) (j : ℕ) {k : ℕ} (h₁ : K = j + (k + 1))
  (sl : ⟨M{2 ^ K * ℓ}|(St)) (slₐ : ⟨M{2 ^ K * a}|(St)) (m : Fin dₘ → M)
  (st : St) (ε : R) (γ : Fin j → R)

/-- The claim polynomial of a witness with `2 ^ (k + 1)` rows in round `j`: a polynomial of degree
below `dₛ` chosen from `claim_step`. -/
noncomputable def claimPoly (f : Fin (2 ^ (k + 1) * ℓ + 2 ^ (k + 1) * a) → R)
    (rand : Fin (2 ^ (k + 1) * (p dₘ dₛ + r)) → R) : UniPoly M dₛ :=
  (claim_step h_d (two_pow_split (show K = j + 1 + k by omega) ℓ) (two_pow_split h₁ ℓ)
    (two_pow_split (show K = j + 1 + k by omega) a) (two_pow_split h₁ a) sl slₐ m st ε γ f
    rand).choose

omit [DecidableEq M] in
/-- The values of the claim polynomial at `0` and `1` add up to the claim before the round. -/
theorem claimPoly_sum (f : Fin (2 ^ (k + 1) * ℓ + 2 ^ (k + 1) * a) → R)
    (rand : Fin (2 ^ (k + 1) * (p dₘ dₛ + r)) → R) :
    (claimPoly h_d j h₁ sl slₐ m st ε γ f rand).eval (0 : R) +
        (claimPoly h_d j h₁ sl slₐ m st ε γ f rand).eval (1 : R) =
      Ψ j m γ (rowMasks rand) +
        ⟪slsla (⊙[j] (castForm (two_pow_split h₁ ℓ) sl)) (⊙[j] (castForm (two_pow_split h₁ a) slₐ))
          (st, γ) 0, f⟫ <• ε :=
  (claim_step h_d (two_pow_split (show K = j + 1 + k by omega) ℓ) (two_pow_split h₁ ℓ)
    (two_pow_split (show K = j + 1 + k by omega) a) (two_pow_split h₁ a) sl slₐ m st ε γ f
    rand).choose_spec.1

omit [DecidableEq M] in
/-- The value of the claim polynomial at a central point is the claim of the folded witness. -/
theorem claimPoly_eval (h₂ : K = j + 1 + k) (f : Fin (2 ^ (k + 1) * ℓ + 2 ^ (k + 1) * a) → R)
    (rand : Fin (2 ^ (k + 1) * (p dₘ dₛ + r)) → R) (x : R) (h_x : ∀ y, Commute x y) :
    (claimPoly h_d j h₁ sl slₐ m st ε γ f rand).eval x =
      Ψ (j + 1) m (Fin.snoc γ x) (rowMasks (foldFlat rand x)) +
        ⟪slsla (⊙[j + 1] (castForm (two_pow_split h₂ ℓ) sl))
          (⊙[j + 1] (castForm (two_pow_split h₂ a) slₐ)) (st, Fin.snoc γ x) 0,
          foldMsg f x⟫ <• ε :=
  (claim_step h_d (two_pow_split (show K = j + 1 + k by omega) ℓ) (two_pow_split h₁ ℓ)
    (two_pow_split (show K = j + 1 + k by omega) a) (two_pow_split h₁ a) sl slₐ m st ε γ f
    rand).choose_spec.2 x h_x

variable (Enc_C : MessageWithRandomness R ℓ a (p dₘ dₛ) r → ι → «Σ»)

/-- The claim polynomial of a pair of words with `2 ^ k` rows: that of a witness whose codeword
has the two words as its halves, and zero if there is no such witness. -/
noncomputable def candidatePoly
    (c : (ι → BHypercube k → «Σ») × (ι → BHypercube k → «Σ»)) : UniPoly M dₛ :=
  open Classical in
  if h_c : ∃ w : FlatWitness R (k + 1) ℓ a (p dₘ dₛ) r,
      Enc_C_flat Enc_C w.1 w.2 = joinHalves c then
    claimPoly h_d j h₁ sl slₐ m st ε γ h_c.choose.1 h_c.choose.2
  else 0

omit [DecidableEq M] [AddCommMonoid «Σ»] [Module Rᵐᵒᵖ «Σ»] [DecidableEq «Σ»] [Fintype ι]
  [Nonempty ι] in
/-- For an injective encoding, the claim polynomial of a pair is that of the witness whose
codeword has the pair as its halves. -/
theorem candidatePoly_eq (h_inj : Function.Injective Enc_C)
    (c : (ι → BHypercube k → «Σ») × (ι → BHypercube k → «Σ»))
    (f : Fin (2 ^ (k + 1) * ℓ + 2 ^ (k + 1) * a) → R)
    (rand : Fin (2 ^ (k + 1) * (p dₘ dₛ + r)) → R)
    (h_enc : Enc_C_flat Enc_C f rand = joinHalves c) :
    candidatePoly h_d j h₁ sl slₐ m st ε γ Enc_C c = claimPoly h_d j h₁ sl slₐ m st ε γ f rand := by
  have h_c : ∃ w : FlatWitness R (k + 1) ℓ a (p dₘ dₛ) r,
      Enc_C_flat Enc_C w.1 w.2 = joinHalves c := ⟨(f, rand), h_enc⟩
  obtain ⟨h_f, h_r⟩ := Enc_C_flat_injective Enc_C h_inj (h_c.choose_spec.trans h_enc.symm)
  rw [candidatePoly, dite_eq_left h_c, h_f, h_r]

end ClaimPoly

section Round

variable [SampleableType Ch]
  (Enc_C : MessageWithRandomness R ℓ a (p dₘ dₛ) r →ₗ[Rᵐᵒᵖ] (ι → «Σ»))
  (sl : ⟨M{2 ^ K * ℓ}|(St)) (slₐ : ⟨M{2 ^ K * a}|(St)) (m : Fin dₘ → M) (δ : ℝ)

/-- The bad event of sumcheck round `j`: `RoundBad` for the two halves of the fold of the oracle at
`γ` and the claim polynomials of the candidate pairs. Mutual correlated agreement fails at `g` for
the two halves, or a pair of codewords close to the halves has a claim polynomial with a wrong sum
that agrees with the prover's polynomial `h` at `g`. -/
def RoundBadEvent (h_d : 3 ≤ dₛ) (j : ℕ) {k : ℕ} (h₁ : K = j + (k + 1))
    (μ : M) (st : St) (ε : Ch) (γ : Fin j → Ch) (y : InterleavedWord ι «Σ» (K + 0))
    (h : UniPoly M dₛ) (g : Ch) : Prop :=
  letI : AddCommGroup «Σ» := Module.addCommMonoidToAddCommGroup Rᵐᵒᵖ
  RoundBad (ic (Set.range Enc_C) (BHypercube k)) δ
    (fun z c ↦ fold j (splitRows h₁ y) (fun i ↦ (γ i : R)) z (Fin.cons 0 c))
    (fun z c ↦ fold j (splitRows h₁ y) (fun i ↦ (γ i : R)) z (Fin.cons 1 c))
    (candidatePoly h_d j h₁ sl slₐ m st (ε : R) (fun i ↦ (γ i : R)) Enc_C) h μ g

omit [DecidableEq M] [DecidableEq «Σ»] in
/-- Sumcheck challenge, for every input. The bad event of round `j` has probability at most
`roundError`: the candidate pairs are the halves of the codewords in the list around the fold of the
oracle. -/
theorem round_challenge_knowledge
    [Finite Ch]
    (h_d : 3 ≤ dₛ) (j : ℕ) {k : ℕ} (h₁ : K = j + (k + 1))
    (μ : M) (st : St) (ε : Ch) (γ : Fin j → Ch) (y : InterleavedWord ι «Σ» (K + 0))
    (h : UniPoly M dₛ) :
    Pr{let g ← $ᵗ Ch}[RoundBadEvent Enc_C sl slₐ m δ h_d j h₁ μ st ε γ y h g] ≤
      roundError M Ch (Set.range Enc_C) K dₛ δ j := by
  classical
  let : AddCommGroup «Σ» := Module.addCommMonoidToAddCommGroup Rᵐᵒᵖ
  let C : Set (ι → BHypercube k → «Σ») := ic (Set.range Enc_C) (BHypercube k)
  let Fj : InterleavedWord ι «Σ» (k + 1) := fold j (splitRows h₁ y) fun i ↦ (γ i : R)
  let F₀ : ι → BHypercube k → «Σ» := fun z c ↦ Fj z (Fin.cons 0 c)
  let F₁ : ι → BHypercube k → «Σ» := fun z c ↦ Fj z (Fin.cons 1 c)
  have h_list : ((halfCandidates C δ F₀ F₁).encard : ℝ≥0∞) ≤
      (Λ(ic (Set.range Enc_C) (BHypercube (k + 1)), δ) : ℝ≥0∞) := by
    have h_sub : joinHalves '' halfCandidates C δ F₀ F₁ ⊆
        Code.closeCodewordsRel (ic (Set.range Enc_C) (BHypercube (k + 1))) Fj δ := by
      rintro _ ⟨c, ⟨h_c₁, h_c₂, S, h_S, h_agree⟩, rfl⟩
      exact Code.mem_closeCodewordsRel_iff.mpr ⟨joinHalves_mem_ic _ c h_c₁ h_c₂,
        (relHammingDist_le_iff_exists_agree _ _ δ).mpr ⟨S, h_S, fun x h_x ↦
          eq_joinHalves Fj c x (h_agree x h_x).1 (h_agree x h_x).2⟩⟩
    have h_le := (Set.encard_le_encard h_sub).trans
      (Code.encard_closeCodewordsRel_le_Lambda _ δ Fj)
    rw [joinHalves_injective.encard_image] at h_le
    exact_mod_cast ENat.toENNReal_le.mpr h_le
  unfold RoundBadEvent
  refine (prEvent_roundBad_le C δ F₀ F₁ _ h μ).trans ?_
  unfold roundError
  rw [show K - (j + 1) = k by omega, show K - j = k + 1 by omega]
  exact add_le_add le_rfl (mul_le_mul' h_list le_rfl)

omit [DecidableEq M] [SampleableType Ch] in
/-- The extractor of a sumcheck round is correct unless the bad event occurs. Let `w` be a witness
of the state after the challenge `g`, for a polynomial `h` that passes the check `h(0) + h(1) = μ`.
Outside the bad event both halves of the fold before the challenge agree with codewords on the
agreement set of `w`. Their join is the codeword that the extractor decodes, its fold is the
codeword of `w`, and its claim polynomial agrees with `h` at `g`, so its claim before the round is
`μ`. -/
theorem midRelation_unfoldWitness
    (h_central : ∀ (c : Ch) (x : R), (c : R) * x = x * c)
    (h_inj : Function.Injective Enc_C)
    (h_δ : δ < (Code.minRelHammingDistCode (Set.range Enc_C) : ℝ))
    (h_d : 3 ≤ dₛ) (j : ℕ) {k : ℕ} (h₁ : K = j + (k + 1))
    (μ : M) (st : St) (ε : Ch) (γ : Fin j → Ch) (y : InterleavedWord ι «Σ» (K + 0))
    (h : UniPoly M dₛ) (g : Ch) (w : MidWitness R ℓ a (p dₘ dₛ) r)
    (h_sum : h.eval (0 : R) + h.eval (1 : R) = μ)
    (h_w : midRelation Enc_C sl slₐ m δ (j + 1)
      (((h.eval (g : R), st, ε), Fin.snoc γ g), y) w) :
    midRelation Enc_C sl slₐ m δ j (((μ, st, ε), γ), y) (unfoldWitness Enc_C j y γ g w) ∨
      RoundBadEvent Enc_C sl slₐ m δ h_d j h₁ μ st ε γ y h g := by
  classical
  let : AddCommGroup «Σ» := Module.addCommMonoidToAddCommGroup Rᵐᵒᵖ
  by_cases h_bad : RoundBadEvent Enc_C sl slₐ m δ h_d j h₁ μ st ε γ y h g
  · exact Or.inr h_bad
  refine Or.inl ?_
  obtain ⟨k', f', rand'⟩ := w
  obtain ⟨h', -, h_dist, h_claim⟩ := h_w
  change K = j + 1 + k' at h'
  obtain rfl : k = k' := by omega
  let γR : Fin j → R := fun i ↦ (γ i : R)
  have h_snoc : (fun i ↦ ((Fin.snoc γ g : Fin (j + 1) → Ch) i : R)) = Fin.snoc γR (g : R) := by
    funext i
    refine Fin.lastCases ?_ (fun i ↦ ?_) i <;> simp [γR]
  change δᵣ(fold (j + 1) (splitRows h' y) (fun i ↦ ((Fin.snoc γ g : Fin (j + 1) → Ch) i : R)),
    Enc_C_flat Enc_C f' rand') ≤ δ at h_dist
  change Ψ (j + 1) m (fun i ↦ ((Fin.snoc γ g : Fin (j + 1) → Ch) i : R)) (rowMasks rand') +
    ⟪slsla (⊙[j + 1] (castForm (two_pow_split h' ℓ) sl))
      (⊙[j + 1] (castForm (two_pow_split h' a) slₐ))
      (st, fun i ↦ ((Fin.snoc γ g : Fin (j + 1) → Ch) i : R)) 0, f'⟫ <• (ε : R) =
    h.eval (g : R) at h_claim
  let C : Set (ι → BHypercube k → «Σ») := ic (Set.range Enc_C) (BHypercube k)
  let Fj : InterleavedWord ι «Σ» (k + 1) := fold j (splitRows h₁ y) γR
  let F₀ : ι → BHypercube k → «Σ» := fun z c ↦ Fj z (Fin.cons 0 c)
  let F₁ : ι → BHypercube k → «Σ» := fun z c ↦ Fj z (Fin.cons 1 c)
  let S : Finset ι := agreementSet
    (fold (j + 1) (splitRows h' y) fun i ↦ ((Fin.snoc γ g : Fin (j + 1) → Ch) i : R))
    (Enc_C_flat Enc_C f' rand')
  have h_S : (1 - δ) * Fintype.card ι ≤ S.card := le_card_agreementSet _ _ δ h_dist
  have h_agree : ∀ z ∈ S,
      F₀ z <• (1 - (g : R)) + F₁ z <• (g : R) = Enc_C_flat Enc_C f' rand' z := fun z h_z ↦ by
    rw [← (mem_agreementSet _ _ z).mp h_z, h_snoc]
    funext c
    exact (fold_succ (show j + 1 + k = j + (k + 1) by omega) (splitRows h' y) γR (g : R) z
      c).symm
  let claim : R → (Fin (2 ^ k * ℓ + 2 ^ k * a) → R) → (Fin (2 ^ k * (p dₘ dₛ + r)) → R) → M :=
    fun x f rand ↦ Ψ (j + 1) m (Fin.snoc γR x) (rowMasks rand) +
      ⟪slsla (⊙[j + 1] (castForm (two_pow_split h' ℓ) sl))
        (⊙[j + 1] (castForm (two_pow_split h' a) slₐ)) (st, Fin.snoc γR x) 0, f⟫ <• (ε : R)
  let T : (ι → BHypercube k → «Σ») → Ch → M := fun u g ↦
    if h_u : ∃ w : (Fin (2 ^ k * ℓ + 2 ^ k * a) → R) × (Fin (2 ^ k * (p dₘ dₛ + r)) → R),
        Enc_C_flat Enc_C w.1 w.2 = u then
      claim (g : R) h_u.choose.1 h_u.choose.2
    else 0
  have h_T (f : Fin (2 ^ k * ℓ + 2 ^ k * a) → R) (rand : Fin (2 ^ k * (p dₘ dₛ + r)) → R)
      (g : Ch) : T (Enc_C_flat Enc_C f rand) g = claim (g : R) f rand := by
    have h_u : ∃ w : (Fin (2 ^ k * ℓ + 2 ^ k * a) → R) × (Fin (2 ^ k * (p dₘ dₛ + r)) → R),
        Enc_C_flat Enc_C w.1 w.2 = Enc_C_flat Enc_C f rand := ⟨(f, rand), rfl⟩
    obtain ⟨h_f, h_r⟩ := Enc_C_flat_injective Enc_C h_inj h_u.choose_spec
    simp only [T, h_u, ↓reduceDIte]
    rw [h_f, h_r]
  let q : (ι → BHypercube k → «Σ») × (ι → BHypercube k → «Σ») → UniPoly M dₛ :=
    candidatePoly h_d j h₁ sl slₐ m st (ε : R) γR Enc_C
  have h_q : ∀ c ∈ halfCandidates C δ F₀ F₁, ∀ g : Ch,
      T (fun x ↦ c.1 x <• (1 - (g : R)) + c.2 x <• (g : R)) g = (q c).eval (g : R) := by
    rintro c ⟨h_c₁, h_c₂, -⟩ g
    obtain ⟨f, rand, h_enc⟩ := exists_Enc_C_flat_eq Enc_C (joinHalves c)
      (joinHalves_mem_ic _ c h_c₁ h_c₂)
    have h_comb : (fun x ↦ c.1 x <• (1 - (g : R)) + c.2 x <• (g : R)) =
        Enc_C_flat Enc_C (foldMsg f (g : R)) (foldFlat rand (g : R)) := by
      funext z b
      rw [Enc_C_flat_fold, h_enc, joinHalves_cons_zero, joinHalves_cons_one]
      rfl
    rw [h_comb, h_T]
    simp only [q]
    rw [candidatePoly_eq h_d j h₁ sl slₐ m st (ε : R) γR Enc_C h_inj c f rand h_enc]
    exact (claimPoly_eval h_d j h₁ sl slₐ m st (ε : R) γR h' f rand (g : R) (h_central g)).symm
  obtain ⟨c, ⟨h_c₁, h_c₂, -⟩, h_halves, -, h_qsum⟩ :=
    exists_halfCandidate_of_not_roundBad C δ F₀ F₁ T q h μ
      (fun u h_u v h_v ↦ add_mem_ic_range Enc_C u v h_u h_v)
      (fun u h_u v h_v g ↦ comb_mem_ic_range Enc_C u v h_u h_v _ _)
      (fun u h_u v h_v ↦ eq_of_agree_of_lt_minDist _ δ h_δ u v h_u h_v) h_q g h_bad h_sum
      (Enc_C_flat Enc_C f' rand') (Enc_C_flat_mem_ic _ f' rand') S h_S h_agree
      (by rw [h_T, ← h_claim, h_snoc])
  obtain ⟨f, rand, h_enc⟩ := exists_Enc_C_flat_eq Enc_C (joinHalves c)
    (joinHalves_mem_ic _ c h_c₁ h_c₂)
  have h_Fj : ∀ z ∈ S, Fj z = Enc_C_flat Enc_C f rand z := fun z h_z ↦ by
    rw [h_enc]
    exact eq_joinHalves Fj c z (h_halves z h_z).1 (h_halves z h_z).2
  have h_ex : ∃ w' : FlatWitness R (k + 1) ℓ a (p dₘ dₛ) r,
      ∀ z ∈ S, Fj z = Enc_C_flat Enc_C w'.1 w'.2 z := ⟨(f, rand), h_Fj⟩
  have h_choose : h_ex.choose = (f, rand) := by
    obtain ⟨h_f, h_r⟩ := Enc_C_flat_injective Enc_C h_inj
      (eq_of_agree_of_lt_minDist _ δ h_δ _ _ (Enc_C_flat_mem_ic _ h_ex.choose.1 h_ex.choose.2)
        (Enc_C_flat_mem_ic _ f rand) S h_S
        fun z h_z ↦ (h_ex.choose_spec z h_z).symm.trans (h_Fj z h_z))
    exact Prod.ext h_f h_r
  have h_unfold : unfoldWitness Enc_C j y γ g ⟨k, f', rand'⟩ = ⟨k + 1, h_ex.choose⟩ :=
    (dite_eq_left h').trans (dite_eq_left h_ex)
  rw [h_unfold, h_choose]
  refine ⟨h₁, rfl, (relHammingDist_le_iff_exists_agree _ _ δ).mpr ⟨S, h_S, h_Fj⟩, ?_⟩
  rw [← h_qsum]
  simp only [q]
  rw [candidatePoly_eq h_d j h₁ sl slₐ m st (ε : R) γR Enc_C h_inj c f rand h_enc]
  exact (claimPoly_sum h_d j h₁ sl slₐ m st (ε : R) γR f rand).symm

/-- Round-by-round knowledge soundness of sumcheck round `j`, with the extractor `unfoldWitness`,
which decodes the fold of the oracle on the agreement set of the witness after the challenge. -/
theorem sumcheckRound_rbrKnowledgeSoundness
    [Finite Ch]
    (h_central : ∀ (c : Ch) (x : R), (c : R) * x = x * c)
    (h_inj : Function.Injective Enc_C)
    (h_δ : δ < (Code.minRelHammingDistCode (Set.range Enc_C) : ℝ))
    (h_d : 3 ≤ dₛ)
    (sl' : ⟨M{2 ^ K * ℓ}|(St)) (slₐ' : ⟨M{2 ^ K * a}|(St))
    (j : ℕ)
    (h_j : j < K) :
    (oracleVerifier
      (sumcheckRound (ι := ι) («Σ» := «Σ») (Ch := Ch) (dₛ := dₛ) (r := r) m sl' slₐ'
        j)).rbrKnowledgeSoundness
      {p | midRelation Enc_C sl slₐ m δ j p.1 p.2}
      {p | midRelation Enc_C sl slₐ m δ (j + 1) p.1 p.2}
      (fun _ ↦ roundError M Ch (Set.range Enc_C) K dₛ δ j) := by
  obtain ⟨k, h₁⟩ : ∃ k, K = j + (k + 1) := ⟨K - (j + 1), by omega⟩
  refine oracleVerifier_rbrKnowledgeSoundnessUsing_of_badEvents _ _ _ _ _
    (fun x ↦ .message fun h ↦ .oracleChallenge
      (fun g ↦ RoundBadEvent Enc_C sl slₐ m δ h_d j h₁ x.1.1.1 x.1.1.2.1 x.1.1.2.2 x.1.2 x.2 h g)
      fun _ ↦ .done)
    (fun x tr w ↦ unfoldWitness Enc_C j x.2 x.1.2 tr.2.1 w)
    (fun x ↦ by
      intro h
      exact ⟨round_challenge_knowledge Enc_C sl slₐ m δ h_d j h₁ x.1.1.1 x.1.1.2.1 x.1.1.2.2
        x.1.2 x.2 h, fun _ _ ↦ trivial⟩)
    fun x tr w h_checks h_out ↦ ?_
  obtain ⟨⟨⟨μ, st, ε⟩, γ⟩, y⟩ := x
  obtain ⟨h, g, ⟨⟩⟩ := tr
  exact (midRelation_unfoldWitness Enc_C sl slₐ m δ h_central h_inj h_δ h_d j h₁ μ st ε γ y h g w
    (by simpa using h_checks _ List.mem_cons_self) h_out).imp id Or.inl

end Round

section Protocol

variable [SampleableType Ch]
  (Enc_C : MessageWithRandomness R ℓ a (p dₘ dₛ) r →ₗ[Rᵐᵒᵖ] (ι → «Σ»))
  (sl : ⟨M{2 ^ K * ℓ}|(St)) (slₐ : ⟨M{2 ^ K * a}|(St)) (m : Fin dₘ → M) (δ : ℝ)

/-- Round-by-round knowledge soundness of the zero-knowledge sumcheck. -/
theorem sumcheck_rbrKnowledgeSoundness
    [Finite Ch]
    (h_central : ∀ (c : Ch) (x : R), (c : R) * x = x * c)
    (h_inj : Function.Injective Enc_C)
    (h_δ : δ < (Code.minRelHammingDistCode (Set.range Enc_C) : ℝ))
    (h_d : 3 ≤ dₛ)
    (sl' : ⟨M{2 ^ K * ℓ}|(St)) (slₐ' : ⟨M{2 ^ K * a}|(St)) :
    (oracleVerifier
      (sumcheck (ι := ι) («Σ» := «Σ») (Ch := Ch) (dₛ := dₛ) (r := r) m sl'
        slₐ')).rbrKnowledgeSoundness
      {p | inputRelation Enc_C sl slₐ δ p.1 p.2} {p | foldedRelation Enc_C sl slₐ m δ p.1 p.2}
      (sumcheckError M Ch (Set.range Enc_C) K dₛ δ) := by
  rw [Choreo.rbrKnowledgeSoundness_iff_uniformDraw, uniformDraw_append]
  exact rbrKnowledgeSoundnessUsing_bind _ _
    (maskRound_rbrKnowledgeSoundness Enc_C sl slₐ m δ h_inj)
    (rbrKnowledgeSoundness_repeatUp
      (T := fun j ↦ RoundStatement M St Ch j)
      (B := fun _ ↦ (interleavedSlot ι «Σ» (K + 0)).bundle)
      (W := fun _ ↦ FoldedWitness R ℓ a dₘ dₛ r)
      (p := fun _ ↦ roundProtocolSpec M Ch dₛ)
      (Wit := fun _ ↦ MidWitness R ℓ a (p dₘ dₛ) r)
      (outputRelation := {p | foldedRelation Enc_C sl slₐ m δ p.1 p.2})
      K (fun j x ↦ sumcheckRound m sl' slₐ' j x) (fun x ↦ foldOutput m x)
      (fun j ↦ {p | midRelation Enc_C sl slₐ m δ j p.1 p.2})
      (fun j _ ↦ roundError M Ch (Set.range Enc_C) K dₛ δ j)
      (εTail := fun _ ↦ 0)
      (fun j ↦ sumcheckRound_rbrKnowledgeSoundness Enc_C sl slₐ m δ h_central h_inj h_δ h_d sl'
        slₐ' j j.isLt)
      (foldOutput_rbrKnowledgeSoundness Enc_C sl slₐ m δ))

end Protocol

end Zook

end Whir

end
