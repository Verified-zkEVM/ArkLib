/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen
-/
module

public import ArkLib.Data.CodingTheory.ReedSolomon.Interleaved.TensorFoldAgreement
public import ArkLib.ProofSystem.Binius.Binius64.Encoding.Evaluation
public import VCVio.OracleComp.Constructions.SampleableType.Measure
import ArkLib.Data.CodingTheory.ProximityGap.BCIKS20.CurveUniqueAgreement

/-!
# Proximity under a lane contraction

Fix the residual interleaved word before sampling a lane challenge. Outside a single
exceptional set, every nearby codeword of the contracted word lifts to a codeword of the
original word with exactly the same column distance. Within the Reed–Solomon
unique-decoding radius, the exceptional set has cardinality at most the domain size,
regardless of how many lanes remain.

## Main definitions

* `contractLaneWord`
* `LaneCompatible`
* `residualLaneWord`

## Main statements

* `contractLaneWord_eq_evalMleLayer`
* `eval_mle_contractLaneWord`
* `contractLaneWord_mem_code`
* `hammingDist_contractLaneWord_le`
* `exists_contract_lane_exceptional`

## References

* [Diamond, B. E., and Posen, J., *Polylogarithmic Proofs for Multilinears over
  Binary Towers*][DP24]

Parts of this file were produced with Codex, Antigravity, and Claude.
-/

@[expose] public section

namespace Binius.Binius64.Encoding

open Code CoreDefinitions TensorMCA CompPoly NNReal

variable {ι F : Type} [Field F] {n : ℕ}

/-- Bind the lowest remaining lane bit at every domain point. The other lane bits still
index the symbols at that point. -/
def contractLaneWord (r : F) (u : ι → Fin (2 ^ (n + 1)) → F) : ι → Fin (2 ^ n) → F :=
  fun i j => AdditiveFri.evalBooleanPair r (u i (pairIndex j 0)) (u i (pairIndex j 1))

/-- The low-bit contraction is the first layer of the multilinear evaluator used to
characterize the executable lane fold. -/
theorem contractLaneWord_eq_evalMleLayer (r : F) (u : ι → Fin (2 ^ (n + 1)) → F)
    (i : ι) (j : Fin (2 ^ n)) :
    contractLaneWord r u i j = (CMlPolynomialEval.evalMleLayer (Vector.ofFn (u i)) r).get j := by
  rw [CMlPolynomialEval.evalMleLayer_get]
  simp only [contractLaneWord, AdditiveFri.evalBooleanPair, Vector.get_ofFn, pairIndex,
    Fin.val_zero,
    Fin.val_one, Nat.add_zero]
  ring

/-- Evaluating the original lanes at a fresh challenge followed by the remaining challenges
is the same as evaluating the contracted lanes at just the remaining challenges. -/
theorem eval_mle_contractLaneWord (r : F) (u : ι → Fin (2 ^ (n + 1)) → F)
    (rest : Vector F n) (i : ι) :
    CMlPolynomialEval.evalMle (Vector.ofFn (u i)) (Vector.cons r rest) =
      CMlPolynomialEval.evalMle (Vector.ofFn (contractLaneWord r u i)) rest := by
  rw [CMlPolynomialEval.evalMle_succ, Vector.head_cons, Vector.tail_cons]
  congr 1
  apply Vector.ext
  intro j hj
  simpa only [Vector.get_eq_getElem, Vector.getElem_ofFn] using
    (contractLaneWord_eq_evalMleLayer r u i ⟨j, hj⟩).symm

private theorem contractLaneWord_eq_line_fold (r : F) (u : ι → Fin (2 ^ (n + 1)) → F)
    (j : Fin (2 ^ n)) :
    (fun i => contractLaneWord r u i j) =
      binaryLineFold r (fun i => u i (pairIndex j 0)) (fun i => u i (pairIndex j 1)) := by
  funext i
  simp only [contractLaneWord, AdditiveFri.evalBooleanPair, binaryLineFold, smul_eq_mul]
  ring

/-- Contracting a lane bit of a codeword preserves membership in the interleaved code. -/
theorem contractLaneWord_mem_code {C : ModuleCode ι F F} (r : F)
    (u : ι → Fin (2 ^ (n + 1)) → F) (hu : ∀ j, (fun i => u i j) ∈ C)
    (j : Fin (2 ^ n)) : (fun i => contractLaneWord r u i j) ∈ C := by
  rw [contractLaneWord_eq_line_fold]
  exact C.add_mem (C.smul_mem (1 - r) (hu (pairIndex j 0))) (C.smul_mem r (hu (pairIndex j 1)))

private def lanePairEquiv (n : ℕ) : Fin (2 ^ n) × Fin 2 ≃ Fin (2 ^ (n + 1)) :=
  finProdFinEquiv.trans (finCongr (pow_succ 2 n).symm)

private theorem lanePairEquiv_apply (j : Fin (2 ^ n)) (b : Fin 2) :
    lanePairEquiv n (j, b) = pairIndex j b := by
  apply Fin.ext
  change b.val + 2 * j.val = 2 * j.val + b.val
  exact Nat.add_comm _ _

variable [Fintype ι] [DecidableEq F]

/-- Contracting both words cannot increase their column distance. -/
theorem hammingDist_contractLaneWord_le (r : F) (u v : ι → Fin (2 ^ (n + 1)) → F) :
    hammingDist (contractLaneWord r u) (contractLaneWord r v) ≤ hammingDist u v :=
  hammingDist_comp_le_hammingDist (γ := fun _ : ι => Fin (2 ^ (n + 1)) → F)
    (β := fun _ : ι => Fin (2 ^ n) → F)
    (fun _ lane j => AdditiveFri.evalBooleanPair r (lane (pairIndex j 0)) (lane (pairIndex j 1)))

omit [Field F] in
private theorem card_familyAgreementSet_eq_agree {κ : Type} [Fintype κ]
    (c u : ι → κ → F) :
    (familyAgreementSet (fun j i => c i j) (fun j i => u i j)).card = Code.agree c u := by
  unfold familyAgreementSet Code.agree
  congr 1

variable [DecidableEq ι] in
/-- For a fixed word `u`, one exceptional set works for every contracted codeword `c`
within the agreement threshold `L`. Outside that set, the codeword lifts without changing
the column distance. The distance here counts domain points, not individual lanes. -/
theorem exists_contract_lane_exceptional {C : ModuleCode ι F F} {L e : ℕ}
    (hlevel : FullSetLevelWitness C L e) (u : ι → Fin (2 ^ (n + 1)) → F) :
    ∃ bad : Finset F, bad.card ≤ e ∧
      ∀ r ∉ bad, ∀ c : ι → Fin (2 ^ n) → F,
        (∀ j, (fun i => c i j) ∈ C) →
        L + hammingDist (contractLaneWord r u) c ≤ Fintype.card ι →
        ∃ d : ι → Fin (2 ^ (n + 1)) → F, (∀ j, (fun i => d i j) ∈ C) ∧
          contractLaneWord r d = c ∧ hammingDist u d = hammingDist (contractLaneWord r u) c := by
  classical
  let u₀ : Fin (2 ^ n) → ι → F := fun j i => u i (pairIndex j 0)
  let u₁ : Fin (2 ^ n) → ι → F := fun j i => u i (pairIndex j 1)
  refine ⟨levelExceptional hlevel u₀ u₁, levelExceptional_card_le hlevel u₀ u₁, ?_⟩
  intro r hr c hc hClose
  have hFold (j : Fin (2 ^ n)) :
      binaryLineFold r (u₀ j) (u₁ j) = fun i => contractLaneWord r u i j :=
    (contractLaneWord_eq_line_fold r u j).symm
  have hAgree : L ≤ (familyAgreementSet (fun j i => c i j)
      (fun j => binaryLineFold r (u₀ j) (u₁ j))).card := by
    simp_rw [hFold]
    rw [card_familyAgreementSet_eq_agree]
    have hCard := Code.agree_add_hammingDist (u := c) (v := contractLaneWord r u)
    rw [hammingDist_comm] at hCard
    omega
  obtain ⟨d₀, d₁, hd₀, hd₁, hContract, hSet⟩ :=
    levelExceptional_good hlevel u₀ u₁ hr hc hAgree
  let d : ι → Fin (2 ^ (n + 1)) → F := fun i k =>
    let (j, b) := (lanePairEquiv n).symm k
    if b = 0 then d₀ j i else d₁ j i
  have hD (j : Fin (2 ^ n)) (b : Fin 2) (i : ι) :
      d i (pairIndex j b) = if b = 0 then d₀ j i else d₁ j i := by
    rw [← lanePairEquiv_apply]
    simp [d]
  have hMembership (k : Fin (2 ^ (n + 1))) : (fun i => d i k) ∈ C := by
    obtain ⟨⟨j, b⟩, rfl⟩ := (lanePairEquiv n).surjective k
    rw [lanePairEquiv_apply]
    simp_rw [hD]
    by_cases hb : b = 0 <;> simp [hb, hd₀, hd₁]
  refine ⟨d, hMembership, ?_, ?_⟩
  · funext i j
    have hOne : (1 : Fin 2) ≠ 0 := by decide
    simp only [contractLaneWord, hD, ↓reduceIte, ite_eq_right hOne]
    rw [show c i j = binaryLineFold r (d₀ j) (d₁ j) i from congrFun (hContract j) i]
    simp only [AdditiveFri.evalBooleanPair, binaryLineFold, smul_eq_mul]
    ring
  · have hLiftSet : familyAgreementSet (fun j i => d i j) (fun j i => u i j) =
        familyAgreementSet d₀ u₀ ∩ familyAgreementSet d₁ u₁ := by
      ext i
      simp only [Finset.mem_inter, mem_familyAgreementSet]
      constructor
      · intro hi
        exact ⟨fun j => by simpa [u₀, hD] using hi (pairIndex j 0),
          fun j => by simpa [u₁, hD] using hi (pairIndex j 1)⟩
      · rintro ⟨h₀, h₁⟩ k
        obtain ⟨⟨j, b⟩, rfl⟩ := (lanePairEquiv n).surjective k
        rw [lanePairEquiv_apply, hD]
        fin_cases b
        · simpa [u₀] using h₀ j
        · simpa [u₁] using h₁ j
    rw [← hLiftSet] at hSet
    simp_rw [hFold] at hSet
    have hCount := congrArg Finset.card hSet
    rw [card_familyAgreementSet_eq_agree, card_familyAgreementSet_eq_agree] at hCount
    have hSource := Code.agree_add_hammingDist (u := d) (v := u)
    have hTarget := Code.agree_add_hammingDist (u := c) (v := contractLaneWord r u)
    rw [hammingDist_comm d u] at hSource
    rw [hammingDist_comm c (contractLaneWord r u)] at hTarget
    omega

private theorem unique_decoding_agreement_le (domain : ι ↪ F) {k : ℕ}
    (hk : 0 < k) (hLength : k ≤ Fintype.card ι) :
    ⌈(Fintype.card ι : ℝ) *
      (1 - (relativeUniqueDecodingRadius
        (ReedSolomon.code domain k : Set (ι → F)) : ℝ))⌉₊ ≤
      Fintype.card ι - (Fintype.card ι - k) / 2 := by
  let : NeZero k := ⟨hk.ne'⟩
  have hPos : (0 : ℝ) < Fintype.card ι := by exact_mod_cast hk.trans_le hLength
  have hNN : (k : ℝ≥0) / Fintype.card ι ≤ 1 := by
    apply (div_le_iff₀ ?_).mpr
    · simpa using (show (k : ℝ≥0) ≤ Fintype.card ι by exact_mod_cast hLength)
    · exact_mod_cast hk.trans_le hLength
  rw [ReedSolomon.relativeUniqueDecodingRadius_RS_eq hLength, NNReal.coe_div,
    NNReal.coe_sub hNN, NNReal.coe_div, NNReal.coe_one, NNReal.coe_natCast,
    NNReal.coe_natCast, NNReal.coe_ofNat, Nat.ceil_le]
  have hThreshold : (Fintype.card ι + k) ≤
      2 * (Fintype.card ι - (Fintype.card ι - k) / 2) := by omega
  have hThresholdReal : ((Fintype.card ι : ℝ) + k) ≤
      2 * ((Fintype.card ι - (Fintype.card ι - k) / 2 : ℕ) : ℝ) := by
    exact_mod_cast hThreshold
  have hMul : (Fintype.card ι : ℝ) * (1 - (1 - k / Fintype.card ι) / 2) =
      ((Fintype.card ι : ℝ) + k) / 2 := by
    field_simp
    ring
  rw [hMul]
  linarith

/-- For an interleaved Reed–Solomon word fixed before the next low-bit challenge, there
are at most `|ι|` challenges at which a codeword within the unique-decoding radius of the
contracted word might fail to lift to one at the same distance from the input word. -/
theorem exists_contract_lane_exceptional_rs [Finite F] (domain : ι ↪ F) {k : ℕ}
    (hk : 0 < k) (hLength : k ≤ Fintype.card ι) (u : ι → Fin (2 ^ (n + 1)) → F) :
    ∃ bad : Finset F, bad.card ≤ Fintype.card ι ∧
      ∀ r ∉ bad, ∀ c : ι → Fin (2 ^ n) → F,
        (∀ j, (fun i => c i j) ∈ ReedSolomon.code domain k) →
        2 * hammingDist (contractLaneWord r u) c < Fintype.card ι - k + 1 →
        ∃ d : ι → Fin (2 ^ (n + 1)) → F,
          (∀ j, (fun i => d i j) ∈ ReedSolomon.code domain k) ∧
          contractLaneWord r d = c ∧ hammingDist u d = hammingDist (contractLaneWord r u) c := by
  classical
  let L := Fintype.card ι - (Fintype.card ι - k) / 2
  have hLine (w : Fin 2 → ι → F) :
      ReedSolomon.UniformExactPowerAgreement domain w k L (Fintype.card ι) := by
    let δ := relativeUniqueDecodingRadius (ReedSolomon.code domain k : Set (ι → F))
    obtain ⟨bad, hBad, hGood⟩ := ProximityGap.exists_exactPowerAgreement_unique
      domain w hLength δ le_rfl
    exact ⟨bad, by simpa using hBad, fun z hz Q hQ hA =>
      hGood z hz Q hQ ((unique_decoding_agreement_le domain hk hLength).trans hA)⟩
  have hDim : k ≤ L := by dsimp [L]; omega
  obtain ⟨bad, hCard, hGood⟩ := exists_contract_lane_exceptional
    (ReedSolomon.fullSetLevelWitness_code domain hLine hDim) u
  exact ⟨bad, hCard, fun r hr c hc hClose => hGood r hr c hc (by dsimp [L]; omega)⟩

/-- A compatible lane word is an interleaved Reed–Solomon codeword within the
unique-decoding radius of the received word in the column metric. -/
def LaneCompatible (domain : ι ↪ F) (k : ℕ) (u c : ι → Fin (2 ^ n) → F) : Prop :=
  (∀ j, (fun i => c i j) ∈ ReedSolomon.code domain k) ∧
  2 * hammingDist u c < Fintype.card ι - k + 1

/-! ### Lane uniqueness and bad-event bounds -/
/-- The received word determines its compatible codeword, independently of any
claimed evaluation or later lane challenges. -/
theorem LaneCompatible.unique {domain : ι ↪ F} {k : ℕ} (hk : 0 < k)
    (hLength : k ≤ Fintype.card ι) {u c d : ι → Fin (2 ^ n) → F}
    (hc : LaneCompatible domain k u c) (hd : LaneCompatible domain k u d) : c = d := by
  classical
  let : NeZero k := ⟨hk.ne'⟩
  let : Nonempty (Fin (2 ^ n)) := ⟨⟨0, by positivity⟩⟩
  let C := Code.interleavedCodeSet (κ := Fin (2 ^ n))
    (ReedSolomon.code domain k : Set (ι → F))
  have hDist : Code.dist C = Fintype.card ι - k + 1 := by
    exact (Code.dist_eq_minDist C).trans ((Code.minDist_interleavedCodeSet
      (κ := Fin (2 ^ n)) _).trans (ReedSolomon.minDist_of_le hLength))
  apply Code.eq_of_lt_dist (C := C) hc.1 hd.1
  rw [hDist]
  have hTriangle := hammingDist_triangle c u d
  rw [hammingDist_comm c u] at hTriangle
  have hC := hc.2
  have hD := hd.2
  omega

/-- Each column of a compatible word is within the scalar unique-decoding radius. -/
theorem LaneCompatible.column_close {domain : ι ↪ F} {k : ℕ}
    {received coded : ι → Fin (2 ^ n) → F} (hNear : LaneCompatible domain k received coded)
    (lane : Fin (2 ^ n)) :
    2 * hammingDist (fun i => received i lane) (fun i => coded i lane) < Fintype.card ι - k + 1 :=
  (Nat.mul_le_mul_left 2 (hammingDist_comp_le_hammingDist (fun _ row => row lane)
    (x := received) (y := coded))).trans_lt hNear.2

/-- A scalar codeword close to a received column equals the corresponding column
of the compatible interleaved word. -/
theorem LaneCompatible.column_unique {domain : ι ↪ F} {k : ℕ}
    {received coded : ι → Fin (2 ^ n) → F} (hNear : LaneCompatible domain k received coded)
    (hk : 0 < k) (hLength : k ≤ Fintype.card ι) (lane : Fin (2 ^ n)) {v : ι → F}
    (hv : v ∈ ReedSolomon.code domain k)
    (hClose : 2 * hammingDist (fun i => received i lane) v < Fintype.card ι - k + 1) :
    (fun i => coded i lane) = v := by
  let C : Set (ι → F) := ReedSolomon.code domain k
  let : NeZero k := ⟨hk.ne'⟩
  have hMin : Code.dist C = Fintype.card ι - k + 1 :=
    (Code.dist_eq_minDist C).trans (ReedSolomon.minDist_of_le hLength)
  apply Code.eq_of_lt_dist (C := C) (hNear.1 lane) hv
  rw [hMin]
  have hTriangle := hammingDist_triangle (fun i => coded i lane) (fun i => received i lane) v
  rw [hammingDist_comm (fun i => coded i lane) (fun i => received i lane)] at hTriangle
  have hColumn := hNear.column_close lane
  omega

/-- Received columns that coincide have identical compatible decoded columns. -/
theorem LaneCompatible.column_eq_of_received_eq {domain : ι ↪ F} {k : ℕ}
    {received coded : ι → Fin (2 ^ n) → F} (hNear : LaneCompatible domain k received coded)
    (hk : 0 < k) (hLength : k ≤ Fintype.card ι) {a b : Fin (2 ^ n)}
    (hReceived : ∀ i, received i a = received i b) :
    (fun i => coded i a) = (fun i => coded i b) := by
  refine hNear.column_unique hk hLength a (hNear.1 b) ?_
  rw [funext hReceived]
  exact hNear.column_close b

/-- A zero received column has a zero column in its compatible interleaved codeword. -/
theorem LaneCompatible.column_eq_zero_of_received_eq_zero {domain : ι ↪ F} {k : ℕ}
    {received coded : ι → Fin (2 ^ n) → F} (hNear : LaneCompatible domain k received coded)
    (hk : 0 < k) (hLength : k ≤ Fintype.card ι) {lane : Fin (2 ^ n)}
    (hReceived : ∀ i, received i lane = 0) : (fun i => coded i lane) = 0 := by
  refine hNear.column_unique hk hLength lane (ReedSolomon.code domain k).zero_mem ?_
  have hZero : (fun i => received i lane) = 0 := funext hReceived
  rw [hZero, hammingDist_self, Nat.mul_zero]
  omega

/-- A compatible witness stays compatible after every challenge. -/
theorem LaneCompatible.contract {domain : ι ↪ F} {k : ℕ}
    {u c : ι → Fin (2 ^ (n + 1)) → F} (hc : LaneCompatible domain k u c) (r : F) :
    LaneCompatible domain k (contractLaneWord r u) (contractLaneWord r c) := by
  refine ⟨contractLaneWord_mem_code r c hc.1, ?_⟩
  exact (Nat.mul_le_mul_left 2 (hammingDist_contractLaneWord_le r u c)).trans_lt hc.2

/-- Outside the exceptional set, the compatible witness after the challenge is
exactly the contraction of a compatible witness before it. -/
theorem exists_lane_compatibility_exceptional [Finite F] (domain : ι ↪ F) {k : ℕ}
    (hk : 0 < k) (hLength : k ≤ Fintype.card ι) (u : ι → Fin (2 ^ (n + 1)) → F) :
    ∃ bad : Finset F, bad.card ≤ Fintype.card ι ∧
      ∀ r ∉ bad, ∀ c : ι → Fin (2 ^ n) → F,
        LaneCompatible domain k (contractLaneWord r u) c ↔
          ∃ d, LaneCompatible domain k u d ∧ contractLaneWord r d = c := by
  obtain ⟨bad, hCard, hLift⟩ := exists_contract_lane_exceptional_rs domain hk hLength u
  refine ⟨bad, hCard, fun r hr c => ⟨?_, ?_⟩⟩
  · intro hc
    obtain ⟨d, hd, hFold, hDist⟩ := hLift r hr c hc.1 hc.2
    exact ⟨d, ⟨hd, hDist.symm ▸ hc.2⟩, hFold⟩
  · rintro ⟨d, hd, rfl⟩
    exact hd.contract r

open scoped Binius.Binius64

/-- The executable restriction of each lane block at the already sampled challenges.
Lanes remain in low-bit order; a valid prefix leaves
`remaining + laneChallenges.size = config.logBatchSize`. -/
def residualLaneWord (config : AdditiveFri.Config) (word laneChallenges : Array Ghash)
    (remaining : ℕ) :
    Fin (2 ^ config.logLength) → Fin (2 ^ remaining) → Ghash :=
  let width := 2 ^ config.logBatchSize
  fun i => contractLanes remaining
    (word.extract (i.val * width) ((i.val + 1) * width)) laneChallenges

/-- Appending the next challenge to the fixed prefix contracts the lowest remaining
lane bit of its residual word. -/
theorem residualLaneWord_push (config : AdditiveFri.Config) (word laneChallenges : Array Ghash)
    (r : Ghash) :
    residualLaneWord config word (laneChallenges.push r) n =
      contractLaneWord r (residualLaneWord config word laneChallenges (n + 1)) := by
  funext i j
  exact contractLanes_push _ laneChallenges r j

/-- An initially compatible codeword stays compatible after any prefix of the lane
challenges. Both words are restricted by the same executable lane contraction. -/
theorem LaneCompatible.residual (config : AdditiveFri.Config)
    {domain : Fin (2 ^ config.logLength) ↪ Ghash} {k : ℕ} {word coded : Array Ghash}
    (hBefore : LaneCompatible domain k (residualLaneWord config word #[] config.logBatchSize)
      (residualLaneWord config coded #[] config.logBatchSize))
    (laneChallenges : Array Ghash) (hWidth : n + laneChallenges.size = config.logBatchSize) :
    LaneCompatible domain k (residualLaneWord config word laneChallenges n)
      (residualLaneWord config coded laneChallenges n) := by
  rw [← Array.toArray_toList (xs := laneChallenges)] at hWidth ⊢
  generalize laneChallenges.toList = rs at hWidth ⊢
  induction rs using List.reverseRecOn generalizing n with
  | nil =>
    have hn : n = config.logBatchSize := by simpa using hWidth
    exact hn.symm ▸ hBefore
  | append_singleton rs r ih =>
    rw [← List.push_toArray, residualLaneWord_push, residualLaneWord_push]
    apply (ih (n := n + 1) ?_).contract
    simp only [List.size_toArray, List.length_append, List.length_singleton] at hWidth ⊢
    omega

private theorem lane_block_end_le (config : AdditiveFri.Config) (word : Array Ghash)
    (hWord : word.size = 2 ^ config.logInputLength) (i : Fin (2 ^ config.logLength)) :
    (i.val + 1) * 2 ^ config.logBatchSize ≤ word.size := by
  rw [hWord, AdditiveFri.Config.logInputLength, pow_add]
  exact Nat.mul_le_mul_right _ i.isLt

private theorem size_lane_block (config : AdditiveFri.Config) (word : Array Ghash)
    (hWord : word.size = 2 ^ config.logInputLength) (i : Fin (2 ^ config.logLength)) :
    (word.extract (i.val * 2 ^ config.logBatchSize) ((i.val + 1) * 2 ^ config.logBatchSize)).size =
      2 ^ config.logBatchSize := by
  rw [Array.size_extract_of_le (lane_block_end_le config word hWord i), Nat.add_mul,
    Nat.one_mul, Nat.add_sub_cancel_left]

/-- Before sampling any lane challenges, the residual word is the original oracle
read one lane tuple per domain point. -/
theorem residualLaneWord_empty (config : AdditiveFri.Config) (word : Array Ghash)
    (hWord : word.size = 2 ^ config.logInputLength)
    (i : Fin (2 ^ config.logLength)) (j : Fin (2 ^ config.logBatchSize)) :
    residualLaneWord config word #[] config.logBatchSize i j =
      word.getD (i.val * 2 ^ config.logBatchSize + j.val) 0 := by
  let width := 2 ^ config.logBatchSize
  let block := word.extract (i.val * width) ((i.val + 1) * width)
  have hEnd : (i.val + 1) * width ≤ word.size := lane_block_end_le config word hWord i
  have hSize : block.size = width := size_lane_block config word hWord i
  have hBlock : j.val < block.size := hSize.symm ▸ j.isLt
  have hRead : i.val * width + j.val < word.size := by
    have hj : j.val < width := j.isLt
    rw [Nat.add_mul, Nat.one_mul] at hEnd
    omega
  have hSymbol : block.getD j.val 0 = word.getD (i.val * width + j.val) 0 := by
    rw [Array.getD_eq_getD_getElem?, Array.getD_eq_getD_getElem?, getElem?_pos block j.val hBlock,
      getElem?_pos word (i.val * width + j.val) hRead, Option.getD_some, Option.getD_some]
    exact Array.getElem_extract hBlock
  have hInitial : contractLanes config.logBatchSize block #[] j = block.getD j.val 0 := by
    simp [contractLanes, AdditiveFri.foldLanes, laneCoefficients, Array.getD_eq_getD_getElem?]
  exact hInitial.trans hSymbol

/-- After all lane challenges, the sole residual lane is the scalar word produced by
the executable interleaving fold. -/
theorem residualLaneWord_full (config : AdditiveFri.Config) (word laneChallenges : Array Ghash)
    (hWord : word.size = 2 ^ config.logInputLength)
    (hPrefix : laneChallenges.size = config.logBatchSize)
    (i : Fin (2 ^ config.logLength)) :
    residualLaneWord config word laneChallenges 0 i 0 =
      (AdditiveFri.foldInterleaved config.logLength word laneChallenges).getD i.val 0 := by
  let width := 2 ^ config.logBatchSize
  let block := word.extract (i.val * width) ((i.val + 1) * width)
  have hSize : block.size = 2 ^ laneChallenges.size := by
    rw [hPrefix]
    exact size_lane_block config word hWord i
  rw [AdditiveFri.foldInterleaved, Array.getD_eq_getD_getElem?, Array.getElem?_ofFn,
    dite_eq_left i.isLt, Option.getD_some, hPrefix]
  change contractLanes 0 block laneChallenges 0 = AdditiveFri.foldLanes block laneChallenges
  unfold contractLanes
  congr 1
  apply Array.ext
  · simp only [Array.size_ofFn, hSize]
  · intro j _ hBlock
    simp only [Array.getElem_ofFn, laneCoefficients, Fin.val_zero, Nat.zero_mul, Nat.zero_add,
      Array.getD_eq_getD_getElem?, getElem?_pos block j hBlock, Option.getD_some]

section Probability

open OracleComp
open scoped ENNReal

/-- A fresh uniform challenge creates a compatible witness from a fixed received
word with no compatible witness with probability at most the length over the field size. -/
theorem prob_contract_lane_creates_compatibility_le [Fintype F] [SampleableType F]
    (domain : ι ↪ F) {k : ℕ} (hk : 0 < k) (hLength : k ≤ Fintype.card ι)
    (u : ι → Fin (2 ^ (n + 1)) → F) (hFar : ¬ ∃ d, LaneCompatible domain k u d) :
    Pr{let r ← $ᵗ F}[∃ c, LaneCompatible domain k (contractLaneWord r u) c] ≤
      (Fintype.card ι : ℝ≥0∞) / Fintype.card F := by
  classical
  obtain ⟨bad, hCard, hLift⟩ := exists_lane_compatibility_exceptional domain hk hLength u
  calc
    _ ≤ Pr{let r ← $ᵗ F}[r ∈ bad] := by
      apply prEvent_mono
      rintro r ⟨c, hc⟩
      by_contra hr
      obtain ⟨d, hd, _⟩ := (hLift r hr c).mp hc
      exact hFar ⟨d, hd⟩
    _ ≤ _ := by
      rw [SampleableType.prEvent_uniformSample, Finset.filter_mem_eq_inter, Finset.univ_inter]
      gcongr

/-- For GHASH and the Binius64 code length `2 ^ (dimension + rate)`, a lane challenge
creates a compatible witness with probability at most `2 ^ (dimension + rate) / 2 ^ 128`. -/
theorem prob_contract_lane_creates_compatibility_ghash_le (sampler : SampleableType Ghash)
    {dimension rate : ℕ} (domain : Fin (2 ^ (dimension + rate)) ↪ Ghash)
    (u : Fin (2 ^ (dimension + rate)) → Fin (2 ^ (n + 1)) → Ghash)
    (hFar : ¬ ∃ d, LaneCompatible domain (2 ^ dimension) u d) :
    Pr{let r ← @uniformSample Ghash sampler}[
      ∃ c, LaneCompatible domain (2 ^ dimension) (contractLaneWord r u) c] ≤
      (2 : ℝ≥0∞) ^ (dimension + rate) / 2 ^ 128 := by
  let := sampler
  have hLength : 2 ^ dimension ≤ Fintype.card (Fin (2 ^ (dimension + rate))) := by
    rw [Fintype.card_fin]
    exact Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ _)
  have hBound := prob_contract_lane_creates_compatibility_le domain
    (by positivity) hLength u hFar
  rw [Fintype.card_fin, Fintype.card_congr BF128Ghash.equivBitVec, Fintype.card_bitVec] at hBound
  simpa only [Nat.cast_pow, Nat.cast_ofNat] using hBound

/-- The probability bound for the next lane challenge from a fixed prefix of a
Binius64 input oracle. The prefix and oracle are both fixed before the fresh sample. -/
theorem prob_residual_lane_creates_compatibility_le (sampler : SampleableType Ghash)
    (config : AdditiveFri.Config) (domain : Fin (2 ^ config.logLength) ↪ Ghash)
    (word laneChallenges : Array Ghash)
    (hFar : ¬ ∃ d, LaneCompatible domain (2 ^ config.logDimension)
      (residualLaneWord config word laneChallenges (n + 1)) d) :
    Pr{let r ← @uniformSample Ghash sampler}[
      ∃ c, LaneCompatible domain (2 ^ config.logDimension)
        (residualLaneWord config word (laneChallenges.push r) n) c] ≤
      (2 : ℝ≥0∞) ^ config.logLength / 2 ^ 128 := by
  simp_rw [residualLaneWord_push]
  exact prob_contract_lane_creates_compatibility_ghash_le sampler domain _ hFar

end Probability

end Binius.Binius64.Encoding
