/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen
-/
module

public import ArkLib.ProofSystem.Binius.Binius64.Domain.TypedFold
public import ArkLib.ProofSystem.Binius.Binius64.Encoding.LaneFolding
public import ArkLib.ProofSystem.Binius.Binius64.Opening.Protocol
public import ArkLib.ProofSystem.Binius.Binius64.Opening.Spec
public import ArkLib.ProofSystem.Binius.BinaryBasefold.Bridge
public import ArkLib.Interactive.Choreo.BindLaws

/-!
# Array-to-protocol bridge for the Binius64 single-oracle opening proof

Provides the bit-index / Gao–Mateer domain correspondence, the array-to-oracle agreement
predicate `OracleAgreesWithArrays`, the lane-fold agreement lemma, and the transcript lift
`arrayTranscript` decoding compressed sum-check messages via `Sumcheck.Codec.omitCoeff 2`
into `openingProtocolSpec`. Used by `Opening.ArrayEquiv` to prove exact verifier-level
equivalence with `Opening.verify`.

## Main definitions

* `Binius.Binius64.Opening.bitsToNat`: little-endian `ℕ` index of `v : Fin n → Fin 2`.
* `Binius.Binius64.Opening.OracleAgreesWithArrays`: pointwise agreement of `(w₀, w)` with
  `(input, folds)` on Gao–Mateer domain points.
* `Binius.Binius64.Opening.decodeCompressedRound`, `runningClaim`, `arrayTranscript`:
  transcript lift from compressed sum-check messages and oracle arrays.

## Main statements

* `Binius.Binius64.Opening.sDomainPoint_eq_finToSDomain`, `domainPoint_gaoMateer_eq`:
  exact index correspondence between `BinaryBasefold.sDomainPoint` and `gaoMateerPoint`.
* `Binius.Binius64.Opening.scheduled_foldLanes_eq_additiveFri`: exact agreement between
  `BinaryBasefold.Scheduled.foldLanes` and `AdditiveFri.foldLanes`.
* `Binius.Binius64.Opening.eval_openingProtocol_arrayTranscript`: reduces `openingProtocol`
  evaluation on `arrayTranscript` to `scheduledClosingSteps` at `runningClaim`.

## References

* [Diamond, B. E., and Posen, J., *Polylogarithmic Proofs for Multilinears over
  Binary Towers*][DP24], Section 4.

Parts of this file were produced with Antigravity, Claude, and Codex.
-/

@[expose] public section

namespace Binius.Binius64.Opening

open AdditiveNTT CompPoly Interactive Interactive.Choreo PFunctor FreeM
open Binius.BinaryBasefold Binius.BinaryBasefold.Scheduled
open Sumcheck (Input)
open Sumcheck.Impl.Representation (Message evaluate)
open scoped Binius.Binius64

/-! ### Bit-vector indexing and domain-point agreement -/

/-- Little-endian natural-number index of a Boolean vector `v : Fin n → Fin 2`. -/
def bitsToNat {n : ℕ} (v : Fin n → Fin 2) : ℕ :=
  (finFunctionFinEquiv v).val

/-- `bitsToNat v` lies strictly below `2 ^ n`. -/
theorem bitsToNat_lt {n : ℕ} (v : Fin n → Fin 2) : bitsToNat v < 2 ^ n :=
  (finFunctionFinEquiv v).isLt

/-- Bit `k` of `bitsToNat v` equals `v k == 1`. -/
theorem testBit_bitsToNat {n : ℕ} (v : Fin n → Fin 2) (k : Fin n) :
    (bitsToNat v).testBit k.val = decide (v k = 1) := by
  have h1 : (finFunctionFinEquiv.symm (finFunctionFinEquiv v) k : Fin 2) = v k := by
    simp
  have hval : ((finFunctionFinEquiv v).val / 2 ^ k.val) % 2 = (v k).val := by
    have h2 := finFunctionFinEquiv_symm_apply_val (finFunctionFinEquiv v) k
    rw [h1] at h2
    simpa [Nat.mod_eq_of_lt (v k).isLt] using h2.symm
  rw [bitsToNat, Nat.testBit_eq_decide_div_mod_eq, hval]
  cases hv : v k using Fin.cases with
  | zero => decide
  | succ a => fin_cases a; decide

/-- `sDomainPoint` at `(i, v)` equals `finToSDomain` at `bitsToNat v / 2 ^ i`. -/
theorem sDomainPoint_eq_finToSDomain {dim invRate : ℕ} [NeZero invRate]
    (hDom : dim + invRate < 128) (i : Fin 128) (hi : i.val < dim + invRate)
    (v : Fin (dim + invRate) → Fin 2) :
    haveI : Fact (Fintype.card (ZMod 2) = 2) := ⟨ZMod.card 2⟩
    haveI : Fact (Nat.Prime (ringChar (ZMod 2))) := ⟨CharP.prime_ringChar _⟩
    haveI : Fact (LinearIndependent (ZMod 2) gaoMateerBasis) :=
      ⟨linearIndependent_gaoMateerBasis⟩
    haveI : Fact (gaoMateerBasis 0 = 1) := ⟨gaoMateerBasis_zero⟩
    sDomainPoint (ZMod 2) (d := 128) (β' := gaoMateerBasis)
      (fun k => gaoMateerBasisFn_eq k) hDom i v =
      finToSDomain (ZMod 2) gaoMateerBasis hDom i hi
        ⟨bitsToNat v / 2 ^ i.val, by
          have hv := bitsToNat_lt v
          rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← Nat.pow_add,
            Nat.sub_add_cancel hi.le]
          exact hv⟩ := by
  have _ : Fact (Fintype.card (ZMod 2) = 2) := ⟨ZMod.card 2⟩
  have _ : Fact (Nat.Prime (ringChar (ZMod 2))) := ⟨CharP.prime_ringChar _⟩
  have _ : Fact (LinearIndependent (ZMod 2) gaoMateerBasis) :=
    ⟨linearIndependent_gaoMateerBasis⟩
  have _ : Fact (gaoMateerBasis 0 = 1) := ⟨gaoMateerBasis_zero⟩
  apply (sDomain_basis (ZMod 2) gaoMateerBasis hDom i hi).repr.injective
  ext j
  rw [repr_sDomainPoint]
  simp only [finToSDomain, LinearEquiv.apply_symm_apply,
    Finsupp.equivFunOnFinite_symm_apply_apply, finToBinaryCoeffs]
  have hbit : Nat.getBit j.val (bitsToNat v / 2 ^ i.val) =
      if (bitsToNat v).testBit (i.val + j.val) then 1 else 0 := by
    rw [Nat.getBit_eq_testBit, Nat.testBit_div_two_pow, Nat.add_comm j.val i.val]
  rw [hbit, testBit_bitsToNat v ⟨i.val + j.val, by omega⟩]
  cases hv : v ⟨i.val + j.val, by omega⟩ using Fin.cases with
  | zero => simp [finTwoCast]
  | succ a => fin_cases a; simp [finTwoCast]

/-- Domain point `domainPoint gaoMateerBasisFn i v` equals
`gaoMateerPoint (dim + invRate - i) (bitsToNat v / 2 ^ i)`. -/
theorem domainPoint_gaoMateer_eq {dim invRate : ℕ} [NeZero invRate]
    (hDom : dim + invRate < 128) (i : ℕ) (hi : i < dim + invRate)
    (v : Fin (dim + invRate) → Fin 2) :
    domainPoint gaoMateerBasisFn i v =
      gaoMateerPoint (dim + invRate - i) (bitsToNat v / 2 ^ i) := by
  have _ : Fact (Fintype.card (ZMod 2) = 2) := ⟨ZMod.card 2⟩
  have _ : Fact (LinearIndependent (ZMod 2) gaoMateerBasis) :=
    ⟨linearIndependent_gaoMateerBasis⟩
  have _ : Fact (gaoMateerBasis 0 = 1) := ⟨gaoMateerBasis_zero⟩
  have h := congrArg Subtype.val
    (sDomainPoint_eq_finToSDomain hDom ⟨i, by omega⟩ hi v)
  rw [coe_sDomainPoint, finToSDomain_val_eq_gaoMateerPoint] at h
  exact h

/-- `bitsToNat (terminalPointCoords s u) / 2 ^ s.logDimension = u.val`. -/
theorem bitsToNat_terminalPointCoords_div (s : FoldSchedule) (u : Fin (2 ^ s.logInvRate)) :
    bitsToNat (terminalPointCoords s u) / 2 ^ s.logDimension = u.val := by
  apply Nat.eq_of_testBit_eq
  intro k
  rw [Nat.testBit_div_two_pow, Nat.add_comm]
  by_cases hk : k < s.logInvRate
  · have hlt : s.logDimension + k < s.logDomain := by
      unfold FoldSchedule.logDomain; omega
    rw [testBit_bitsToNat _ ⟨s.logDimension + k, hlt⟩]
    unfold terminalPointCoords
    dsimp only
    rw [ite_eq_left (by omega : s.logDimension ≤ s.logDimension + k), Nat.add_sub_cancel_left]
    cases u.val.testBit k <;> rfl
  · have hu0 : u.val.testBit k = false :=
      Nat.testBit_eq_false_of_lt (lt_of_lt_of_le u.isLt
        (Nat.pow_le_pow_right (by omega) (by omega)))
    have hbig : s.logDomain ≤ s.logDimension + k := by
      unfold FoldSchedule.logDomain; omega
    have hv0 : (bitsToNat (terminalPointCoords s u)).testBit (s.logDimension + k) = false :=
      Nat.testBit_eq_false_of_lt (lt_of_lt_of_le (bitsToNat_lt _)
        (Nat.pow_le_pow_right (by omega) hbig))
    rw [hu0, hv0]

/-! ### Agreement between oracle functions and explicit arrays -/

/-- Pointwise agreement of oracle functions `(w₀, w)` with the Rust-layout arrays `(input, folds)`
at every Gao–Mateer domain point. -/
structure OracleAgreesWithArrays (config : AdditiveFri.Config) (input : Array Ghash)
    (folds : Array (Array Ghash))
    (w₀ : Ghash → Fin (2 ^ config.logBatchSize) → Ghash)
    (w : Fin (config.foldArities.length + 1) → Ghash → Ghash) : Prop where
  /-- `w₀` agrees with `input` on every initial-domain point and lane. -/
  init_eq : ∀ (q : Fin (2 ^ config.logLength)) (u : Fin (2 ^ config.logBatchSize)),
    w₀ (gaoMateerPoint config.logLength q.val) u =
      input.getD (q.val * 2 ^ config.logBatchSize + u.val) 0
  /-- `w j` agrees with `folds[j]` on every level-`prefixWidth j` domain point. -/
  fold_eq : ∀ (j : Fin (config.foldArities.length + 1))
      (idx : Fin (2 ^ (config.logLength - (toFoldSchedule config).prefixWidth j.val))),
    w j (gaoMateerPoint (config.logLength - (toFoldSchedule config).prefixWidth j.val) idx.val) =
      (folds.getD j.val #[]).getD idx.val 0

private theorem scheduled_foldLanes_eq_sum : ∀ {b : ℕ} (r_lane : Fin b → Ghash)
    (lanes : Fin (2 ^ b) → Ghash),
    BinaryBasefold.Scheduled.foldLanes b r_lane lanes =
      ∑ u : Fin (2 ^ b), lanes u * ∏ i : Fin b,
        if u.val.testBit i.val then r_lane i else 1 - r_lane i
  | 0, _, lanes => by simp [BinaryBasefold.Scheduled.foldLanes]
  | b + 1, r_lane, lanes => by
    rw [BinaryBasefold.Scheduled.foldLanes, scheduled_foldLanes_eq_sum]
    have hsplit : ∀ f : Fin (2 ^ (b + 1)) → Ghash,
        ∑ u : Fin (2 ^ (b + 1)), f u =
          ∑ u : Fin (2 ^ b), (f ⟨2 * u.val, by omega⟩ + f ⟨2 * u.val + 1, by omega⟩) := fun f => by
      rw [Finset.sum_add_distrib]
      let e : Fin (2 ^ b) ⊕ Fin (2 ^ b) ≃ Fin (2 ^ (b + 1)) :=
        { toFun := fun
            | .inl u => ⟨2 * u.val, by omega⟩
            | .inr u => ⟨2 * u.val + 1, by omega⟩
          invFun := fun v =>
            if v.val % 2 = 0 then .inl ⟨v.val / 2, by omega⟩
            else .inr ⟨v.val / 2, by omega⟩
          left_inv := fun x => by cases x with
            | inl u => simp [Nat.mul_div_right _ (by omega : 0 < 2)]
            | inr u =>
              have h1 : (2 * u.val + 1) % 2 = 1 := by omega
              have h2 : (2 * u.val + 1) / 2 = u.val := by omega
              simp [h1, h2]
          right_inv := fun v => by
            dsimp only
            split_ifs with h
            · exact Fin.ext (by dsimp only; omega)
            · exact Fin.ext (by dsimp only; omega) }
      rw [← Equiv.sum_comp e f, Fintype.sum_sum_type]
      rfl
    rw [hsplit]
    refine Finset.sum_congr rfl fun u _ => ?_
    have h0 : ∀ (i : Fin b), (2 * u.val).testBit (i.val + 1) = u.val.testBit i.val := fun i => by
      rw [Nat.testBit_succ, Nat.mul_div_right _ (by omega : 0 < 2)]
    have h1 : ∀ (i : Fin b), (2 * u.val + 1).testBit (i.val + 1) = u.val.testBit i.val :=
      fun i => by rw [Nat.testBit_succ]; congr 1; omega
    have hbit0 : (2 * u.val).testBit 0 = false := by simp [Nat.testBit_zero]
    have hbit1 : (2 * u.val + 1).testBit 0 = true := by simp [Nat.testBit_zero]
    rw [Fin.prod_univ_succ, Fin.prod_univ_succ]
    simp only [Fin.val_zero, hbit0, hbit1, Bool.false_eq_true, ↓reduceIte, Fin.val_succ, h0, h1,
      Fin.tail]
    ring

/-- Agreement between `BinaryBasefold.Scheduled.foldLanes` and `AdditiveFri.foldLanes`. -/
theorem scheduled_foldLanes_eq_additiveFri {b : ℕ} (r_lane : Fin b → Ghash)
    (lanes : Fin (2 ^ b) → Ghash) :
    BinaryBasefold.Scheduled.foldLanes b r_lane lanes =
      AdditiveFri.foldLanes (Array.ofFn lanes) (Array.ofFn r_lane) := by
  have h := Encoding.foldLanes_eq_evalMle (Array.ofFn r_lane)
    (fun u : Fin (2 ^ (Array.ofFn r_lane).size) => lanes (Fin.cast (by simp) u))
  have hcast : Array.ofFn (fun u : Fin (2 ^ (Array.ofFn r_lane).size) =>
      lanes (Fin.cast (by simp) u)) = Array.ofFn lanes := by
    apply Array.ext
    · simp
    · intro i hi1 hi2; simp
  rw [hcast] at h
  rw [h, CMlPolynomialEval.eval_mle_eq_eval, CMlPolynomialEval.eval,
    Vector.dotProduct_eq_root_dotProduct, scheduled_foldLanes_eq_sum]
  unfold dotProduct
  refine Finset.sum_equiv (finCongr (show 2 ^ b = 2 ^ (Array.ofFn r_lane).size by simp))
    (fun _ => by simp) fun u _ => ?_
  rw [Vector.get_ofFn]
  have hBasis := CMlPolynomialEval.lagrangeBasis_getElem
    (w := Vector.ofFn (fun j : Fin (Array.ofFn r_lane).size =>
      (Array.ofFn r_lane)[j.val]?.getD 0))
    (finCongr (show 2 ^ b = 2 ^ (Array.ofFn r_lane).size by simp) u)
  simp only [Fin.getElem_fin] at hBasis
  rw [Vector.get_eq_getElem, hBasis]
  simp only [finCongr_apply]
  congr 1
  refine Finset.prod_equiv (finCongr (show b = (Array.ofFn r_lane).size by simp))
    (fun _ => by simp) fun i _ => ?_
  simp only [Vector.getElem_ofFn, BitVec.getLsb_eq_getElem, Fin.getElem_fin,
    BitVec.getElem_ofFin, finCongr_apply, Fin.val_cast, Array.getElem?_ofFn, i.isLt,
    ↓reduceDIte, Option.getD_some]

/-! ### Decoding compressed sum-check transcripts into `openingProtocolSpec` -/

/-- Decode a compressed Binius64 sum-check round message against `claim` using
`Sumcheck.Codec.omitCoeff 2` on the Boolean grid `![0, 1]`. -/
def decodeCompressedRound (msg : CompressedSumcheck.RoundMessage Ghash) (claim : Ghash) :
    Message Ghash 2 :=
  (Sumcheck.Codec.omitCoeff (R := Ghash) (deg := 2) 2).decode
    (Sumcheck.Rule.grid (![0, 1] : Fin 2 → Ghash)) claim msg.toCodec

/-- Evaluating `decodeCompressedRound msg claim` at `r` equals `msg.evaluate claim r`. -/
theorem evaluate_decodeCompressedRound (msg : CompressedSumcheck.RoundMessage Ghash)
    (claim r : Ghash) :
    evaluate Ghash 2 (decodeCompressedRound msg claim) r = msg.evaluate claim r :=
  (msg.evaluate_eq_omitCoeff claim r).symm

/-- Every decoded compressed round message satisfies the sum-check check `h(0) + h(1) = claim`. -/
theorem evaluate_decodeCompressedRound_zero_add_one (msg : CompressedSumcheck.RoundMessage Ghash)
    (claim : Ghash) :
    evaluate Ghash 2 (decodeCompressedRound msg claim) 0 +
      evaluate Ghash 2 (decodeCompressedRound msg claim) 1 = claim := by
  rw [evaluate_decodeCompressedRound, evaluate_decodeCompressedRound]
  exact msg.evaluate_zero_add_evaluate_one claim

/-- Build a transcript of `repeatProtocolSpec p n q` matching `Choreo.repeatUp`. -/
def repeatTranscript {p : ℕ → OracleProtocolSpec} : (n : ℕ) → {q : OracleProtocolSpec} →
    ((i : Fin n) → OracleTranscript (p i)) → OracleTranscript q →
    OracleTranscript (repeatProtocolSpec p n q)
  | 0, _, _, tailTr => tailTr
  | n + 1, _, bodyTr, tailTr =>
      repeatTranscript n (fun i => bodyTr i.castSucc)
        (Generic.Transcript.append (p n) (fun _ => _) (bodyTr (Fin.last n)) tailTr)

/-- Running claim after the first `k` compressed sum-check rounds. -/
def runningClaim (target : Ghash) (rounds : Array (CompressedSumcheck.RoundMessage Ghash))
    {N : ℕ} (challenges : Fin N → Ghash) : ℕ → Ghash
  | 0 => target
  | k + 1 =>
    let prev := runningClaim target rounds challenges k
    let msg := rounds.getD k ⟨0, 0⟩
    let ch := if h : k < N then challenges ⟨k, h⟩ else 0
    msg.evaluate prev ch

/-- `runningClaim` matches `CompressedSumcheck.finalClaim` on zipped lists. -/
theorem runningClaim_eq_finalClaim (target : Ghash)
    (rounds : Array (CompressedSumcheck.RoundMessage Ghash)) {N : ℕ}
    (challenges : Fin N → Ghash) (hRounds : rounds.size = N) :
    runningClaim target rounds challenges N =
      CompressedSumcheck.finalClaim target
        (rounds.toList.zip (Array.ofFn challenges).toList) := by
  suffices h : ∀ k ≤ N,
      runningClaim target rounds challenges k =
        CompressedSumcheck.finalClaim target
          ((rounds.toList.zip (Array.ofFn challenges).toList).take k) by
    have hlen : (rounds.toList.zip (Array.ofFn challenges).toList).length = N := by
      simp [hRounds]
    have htake := h N le_rfl
    rwa [List.take_of_length_le hlen.le] at htake
  intro k hk
  induction k with
  | zero => simp [runningClaim, CompressedSumcheck.finalClaim]
  | succ k ih =>
    have hlt : k < N := by omega
    have hlen : (rounds.toList.zip (Array.ofFn challenges).toList).length = N := by
      simp [hRounds]
    have htake : (rounds.toList.zip (Array.ofFn challenges).toList).take (k + 1) =
        (rounds.toList.zip (Array.ofFn challenges).toList).take k ++
          [(rounds.getD k ⟨0, 0⟩, challenges ⟨k, hlt⟩)] := by
      rw [List.take_succ_eq_append_getElem (by omega)]
      congr 2
      simp only [List.getElem_zip, Array.getElem_toList, Array.getElem_ofFn,
        Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (show k < rounds.size by omega),
        Option.getD_some]
    rw [htake, CompressedSumcheck.finalClaim, List.foldl_append, List.foldl_cons, List.foldl_nil]
    change (rounds.getD k ⟨0, 0⟩).evaluate (runningClaim target rounds challenges k)
        (if h : k < N then challenges ⟨k, h⟩ else 0) = _
    rw [dite_eq_left hlt, ih (by omega)]
    rfl

/-- Sum-check round transcript for step `idx` given the running claim at `idx`. -/
def compressedRoundTranscript (target : Ghash)
    (rounds : Array (CompressedSumcheck.RoundMessage Ghash)) {N : ℕ}
    (challenges : Fin N → Ghash) (idx : ℕ) : OracleTranscript (roundProtocolSpec Ghash) :=
  let claim := runningClaim target rounds challenges idx
  let msg := rounds.getD idx ⟨0, 0⟩
  let ch := if h : idx < N then challenges ⟨idx, h⟩ else 0
  ⟨decodeCompressedRound msg claim, ⟨ch, ⟨⟩⟩⟩

/-- Block transcript: `width` compressed sum-check rounds starting at `offset`, then oracle `g`. -/
def compressedBlockTranscript (target : Ghash)
    (rounds : Array (CompressedSumcheck.RoundMessage Ghash)) {N : ℕ}
    (challenges : Fin N → Ghash) (offset width : ℕ) (g : Ghash → Ghash) :
    OracleTranscript (blockProtocolSpec Ghash width) :=
  repeatTranscript width
    (fun j => compressedRoundTranscript target rounds challenges (offset + j.val))
    ⟨g, ⟨⟩⟩

/-- Full `openingProtocolSpec` transcript lifted from compressed sum-check rounds, challenges,
committed oracle functions `w`, terminal constant `c`, and query bit-vectors `queries`. -/
def arrayTranscript (config : AdditiveFri.Config) (target : Ghash)
    (rounds : Array (CompressedSumcheck.RoundMessage Ghash))
    (challenges : Fin (toFoldSchedule config).totalRounds → Ghash)
    (w : Fin (config.foldArities.length + 1) → Ghash → Ghash) (c : Ghash)
    (queries : Fin config.queryCount → Fin (toFoldSchedule config).logDomain → Fin 2) :
    OracleTranscript (openingProtocolSpec config) :=
  let s := toFoldSchedule config
  let laneTr : OracleTranscript (laneFoldProtocolSpec Ghash s) :=
    compressedBlockTranscript target rounds challenges 0 s.logBatchSize (w 0)
  let termTr : OracleTranscript (finalProtocolSpec Ghash s.logTerm) :=
    repeatTranscript s.logTerm
      (fun j => compressedRoundTranscript target rounds challenges
        (s.logBatchSize + s.prefixWidth s.numBlocks + j.val))
      ⟨c, ⟨⟩⟩
  let closingTr : OracleTranscript (queryProtocolSpec s.logDomain s.queryCount) :=
    ⟨queries, ⟨⟩⟩
  let blocksTr :=
    repeatTranscript s.numBlocks
      (fun b : Fin s.numBlocks =>
        compressedBlockTranscript target rounds challenges
          (s.logBatchSize + s.prefixWidth b.val) (s.blockWidth b.val) (w b.succ))
      (Generic.Transcript.append (finalProtocolSpec Ghash s.logTerm)
        (fun _ => queryProtocolSpec s.logDomain s.queryCount) termTr closingTr)
  Generic.Transcript.append (laneFoldProtocolSpec Ghash s) (fun _ => _) laneTr blocksTr

/-! ### Evaluation of `openingProtocol` on `arrayTranscript` -/

private theorem eval_repeatUp_sumcheck {B : OracleBundle} (A : ℕ → Ghash) {N : ℕ}
    (target : Ghash) (rounds : Array (CompressedSumcheck.RoundMessage Ghash))
    (challenges : Fin N → Ghash) (offset : ℕ) :
    ∀ (m : ℕ) (hm : offset + m ≤ N) {Out : OracleBundle} {StmtOut : Type}
      {q : OracleProtocolSpec}
      (tail : (Ghash × (Fin (offset + m) → Ghash)) →
        Choreo .oracle (.base B) Out (Input Ghash 1 N) (Input Ghash 1 N) StmtOut q)
      (tailTr : OracleTranscript q) (d : B.Data),
      let r0 : Fin offset → Ghash := fun i => challenges ⟨i.val, by omega⟩
      let rEnd : Fin (offset + m) → Ghash := fun i => challenges ⟨i.val, by omega⟩
      ((Choreo.repeatUp (m := .oracle)
          (T := fun j => Ghash × (Fin (offset + j) → Ghash))
          (B := fun _ => B) (W := fun _ => Input Ghash 1 N)
          (p := fun _ => roundProtocolSpec Ghash) m
          (fun j y => sumcheckRoundTable (ℓ := N) A (offset + j.val) y)
          tail (runningClaim target rounds challenges offset, r0)).eval d
        (repeatTranscript m
          (fun j => compressedRoundTranscript target rounds challenges (offset + j.val))
          tailTr)).1.all VerifierCheck.holds =
        ((tail (runningClaim target rounds challenges (offset + m), rEnd)).eval d tailTr).1.all
          VerifierCheck.holds ∧
      ((Choreo.repeatUp (m := .oracle)
          (T := fun j => Ghash × (Fin (offset + j) → Ghash))
          (B := fun _ => B) (W := fun _ => Input Ghash 1 N)
          (p := fun _ => roundProtocolSpec Ghash) m
          (fun j y => sumcheckRoundTable (ℓ := N) A (offset + j.val) y)
          tail (runningClaim target rounds challenges offset, r0)).eval d
        (repeatTranscript m
          (fun j => compressedRoundTranscript target rounds challenges (offset + j.val))
          tailTr)).2 =
        ((tail (runningClaim target rounds challenges (offset + m), rEnd)).eval d tailTr).2
  | 0, hm, _, _, _, tail, tailTr, d => by
    simp [Choreo.repeatUp, repeatTranscript]
  | m + 1, hm, _, _, _, tail, tailTr, d => by
    rw [Choreo.repeatUp_succ, repeatTranscript]
    have hstep := eval_repeatUp_sumcheck A target rounds challenges offset m (by omega)
      (fun x => (sumcheckRoundTable (ℓ := N) A (offset + m) x).bind tail)
      (Generic.Transcript.append (roundProtocolSpec Ghash) (fun _ => _)
        (compressedRoundTranscript target rounds challenges (offset + m)) tailTr) d
    have hlt : offset + m < N := by omega
    have hround :
        ((sumcheckRoundTable (ℓ := N) A (offset + m)
            (runningClaim target rounds challenges (offset + m),
              fun i : Fin (offset + m) => challenges ⟨i.val, by omega⟩)).bind tail).eval d
          (Generic.Transcript.append (roundProtocolSpec Ghash) (fun _ => _)
            (compressedRoundTranscript target rounds challenges (offset + m)) tailTr) =
        let claim' := runningClaim target rounds challenges (offset + m + 1)
        let r' : Fin (offset + m + 1) → Ghash := fun i => challenges ⟨i.val, by omega⟩
        let res := (tail (claim', r')).eval d tailTr
        (⟨"sum", true⟩ :: res.1, res.2) := by
      rw [Choreo.eval_bind]
      dsimp only [compressedRoundTranscript]
      simp only [dite_eq_left hlt]
      rw [eval_sumcheckRoundTable, evaluate_decodeCompressedRound_zero_add_one,
        decide_eq_true rfl, evaluate_decodeCompressedRound]
      have hclaim' : (rounds.getD (offset + m) ⟨0, 0⟩).evaluate
          (runningClaim target rounds challenges (offset + m)) (challenges ⟨offset + m, hlt⟩) =
          runningClaim target rounds challenges (offset + m + 1) := by
        simp [runningClaim, dite_eq_left hlt]
      have hr' : Fin.snoc (fun i : Fin (offset + m) => challenges ⟨i.val, by omega⟩)
          (challenges ⟨offset + m, hlt⟩) =
          fun i : Fin (offset + m + 1) => challenges ⟨i.val, by omega⟩ := by
        funext i
        refine Fin.lastCases ?_ (fun j => ?_) i
        · simp [Fin.snoc_last]
        · simp [Fin.snoc_castSucc]
      rw [hclaim', hr']
      rfl
    dsimp only at hstep ⊢
    rw [hround] at hstep
    simp only [List.all_cons, Bool.true_and] at hstep
    exact hstep

private theorem eval_repeatUp_sumcheck_zero {B : OracleBundle} (A : ℕ → Ghash) {N : ℕ}
    (target : Ghash) (rounds : Array (CompressedSumcheck.RoundMessage Ghash))
    (challenges : Fin N → Ghash) :
    ∀ (m : ℕ) (hm : m ≤ N) {Out : OracleBundle} {StmtOut : Type}
      {q : OracleProtocolSpec}
      (tail : (Ghash × (Fin m → Ghash)) →
        Choreo .oracle (.base B) Out (Input Ghash 1 N) (Input Ghash 1 N) StmtOut q)
      (tailTr : OracleTranscript q) (d : B.Data),
      let rEnd : Fin m → Ghash := fun i => challenges ⟨i.val, by omega⟩
      ((Choreo.repeatUp (m := .oracle)
          (T := fun j => Ghash × (Fin j → Ghash))
          (B := fun _ => B) (W := fun _ => Input Ghash 1 N)
          (p := fun _ => roundProtocolSpec Ghash) m
          (fun j y => sumcheckRoundTable (ℓ := N) A j.val y)
          tail (target, ![])).eval d
        (repeatTranscript m
          (fun j => compressedRoundTranscript target rounds challenges j.val)
          tailTr)).1.all VerifierCheck.holds =
        ((tail (runningClaim target rounds challenges m, rEnd)).eval d tailTr).1.all
          VerifierCheck.holds ∧
      ((Choreo.repeatUp (m := .oracle)
          (T := fun j => Ghash × (Fin j → Ghash))
          (B := fun _ => B) (W := fun _ => Input Ghash 1 N)
          (p := fun _ => roundProtocolSpec Ghash) m
          (fun j y => sumcheckRoundTable (ℓ := N) A j.val y)
          tail (target, ![])).eval d
        (repeatTranscript m
          (fun j => compressedRoundTranscript target rounds challenges j.val)
          tailTr)).2 =
        ((tail (runningClaim target rounds challenges m, rEnd)).eval d tailTr).2
  | 0, hm, _, _, _, tail, tailTr, d => by
    have h0 : (fun i : Fin 0 => challenges ⟨i.val, by omega⟩) = ![] := by funext i; exact i.elim0
    simp [Choreo.repeatUp, repeatTranscript, runningClaim, h0]
  | m + 1, hm, _, _, _, tail, tailTr, d => by
    rw [Choreo.repeatUp_succ, repeatTranscript]
    have hstep := eval_repeatUp_sumcheck_zero A target rounds challenges m (by omega)
      (fun x => (sumcheckRoundTable (ℓ := N) A m x).bind tail)
      (Generic.Transcript.append (roundProtocolSpec Ghash) (fun _ => _)
        (compressedRoundTranscript target rounds challenges m) tailTr) d
    have hlt : m < N := by omega
    have hround :
        ((sumcheckRoundTable (ℓ := N) A m
            (runningClaim target rounds challenges m,
              fun i : Fin m => challenges ⟨i.val, by omega⟩)).bind tail).eval d
          (Generic.Transcript.append (roundProtocolSpec Ghash) (fun _ => _)
            (compressedRoundTranscript target rounds challenges m) tailTr) =
        let claim' := runningClaim target rounds challenges (m + 1)
        let r' : Fin (m + 1) → Ghash := fun i => challenges ⟨i.val, by omega⟩
        let res := (tail (claim', r')).eval d tailTr
        (⟨"sum", true⟩ :: res.1, res.2) := by
      rw [Choreo.eval_bind]
      dsimp only [compressedRoundTranscript]
      simp only [dite_eq_left hlt]
      rw [eval_sumcheckRoundTable, evaluate_decodeCompressedRound_zero_add_one,
        decide_eq_true rfl, evaluate_decodeCompressedRound]
      have hclaim' : (rounds.getD m ⟨0, 0⟩).evaluate
          (runningClaim target rounds challenges m) (challenges ⟨m, hlt⟩) =
          runningClaim target rounds challenges (m + 1) := by
        simp [runningClaim, dite_eq_left hlt]
      have hr' : Fin.snoc (fun i : Fin m => challenges ⟨i.val, by omega⟩) (challenges ⟨m, hlt⟩) =
          fun i : Fin (m + 1) => challenges ⟨i.val, by omega⟩ := by
        funext i
        refine Fin.lastCases ?_ (fun j => ?_) i
        · simp [Fin.snoc_last]
        · simp [Fin.snoc_castSucc]
      rw [hclaim', hr']
      rfl
    dsimp only at hstep ⊢
    rw [hround] at hstep
    simp only [List.all_cons, Bool.true_and] at hstep
    exact hstep

private theorem eval_repeatUp_blocks_arrayTranscript (s : FoldSchedule)
    (target : Ghash) (A : ℕ → Ghash)
    (rounds : Array (CompressedSumcheck.RoundMessage Ghash))
    (challenges : Fin s.totalRounds → Ghash)
    (w₀ : Ghash → Fin (2 ^ s.logBatchSize) → Ghash)
    (w : Fin (s.numBlocks + 1) → Ghash → Ghash)
    (n : ℕ) (hn : n ≤ s.numBlocks) {q : OracleProtocolSpec}
    (tail : (Ghash × (Fin (s.logBatchSize + s.prefixWidth n) → Ghash)) →
      Choreo .oracle (.base (scheduledHistorySlot Ghash s.logBatchSize n).bundle)
        OracleBundle.empty (Input Ghash 1 s.totalRounds) (Input Ghash 1 s.totalRounds) Unit q)
    (tailTr : OracleTranscript q) :
    ((Choreo.repeatUp (m := .oracle)
        (T := fun b => Ghash × (Fin (s.logBatchSize + s.prefixWidth b) → Ghash))
        (B := fun b => (scheduledHistorySlot Ghash s.logBatchSize b).bundle)
        (W := fun _ => Input Ghash 1 s.totalRounds)
        (p := fun b => blockProtocolSpec Ghash (s.blockWidth b)) n
        (fun b y => scheduledCommitBlock gaoMateerBasisFn s A b.val y)
        tail (runningClaim target rounds challenges s.logBatchSize,
          fun i : Fin (s.logBatchSize + s.prefixWidth 0) => challenges ⟨i.val, by
            have hi := i.isLt; dsimp [FoldSchedule.prefixWidth] at hi
            unfold FoldSchedule.totalRounds; omega⟩)).eval
      (w₀, fun _ : Fin 1 => w 0)
      (repeatTranscript n
        (fun b : Fin n =>
          compressedBlockTranscript target rounds challenges
            (s.logBatchSize + s.prefixWidth b.val) (s.blockWidth b.val)
            (w ⟨b.val + 1, by omega⟩))
        tailTr)).1.all VerifierCheck.holds =
      ((tail (runningClaim target rounds challenges (s.logBatchSize + s.prefixWidth n),
          fun i : Fin (s.logBatchSize + s.prefixWidth n) => challenges ⟨i.val, by
            have := s.prefixWidth_mono hn
            unfold FoldSchedule.totalRounds FoldSchedule.logDimension; omega⟩)).eval
        (w₀, fun j : Fin (n + 1) => w ⟨j.val, by omega⟩) tailTr).1.all
        VerifierCheck.holds := by
  induction n generalizing q with
  | zero =>
    have hw0 : (fun j : Fin 1 => w ⟨j.val, by omega⟩) = fun _ : Fin 1 => w 0 := by
      funext j; fin_cases j; rfl
    rw [Choreo.repeatUp_zero, hw0]
    rfl
  | succ n ih =>
    rw [Choreo.repeatUp_succ]
    dsimp only [repeatTranscript]
    have hih := ih (by omega)
      (tail := fun x => (scheduledCommitBlock gaoMateerBasisFn s A n x).bind tail)
      (tailTr := Generic.Transcript.append (blockProtocolSpec Ghash (s.blockWidth n)) (fun _ => _)
        (compressedBlockTranscript target rounds challenges
          (s.logBatchSize + s.prefixWidth n) (s.blockWidth n) (w ⟨n + 1, by omega⟩))
        tailTr)
    dsimp only [Fin.val_castSucc, Fin.val_last, Fin.succ]
    refine hih.trans ?_
    rw [Choreo.eval_bind, scheduledCommitBlock_eq_repeatUp]
    have hblk := eval_repeatUp_sumcheck A target rounds challenges
      (s.logBatchSize + s.prefixWidth n) (s.blockWidth n)
      (by
        have := s.prefixWidth_succ_le_logDimension (show n < s.numBlocks by omega)
        dsimp [FoldSchedule.prefixWidth] at this
        unfold FoldSchedule.totalRounds; omega)
      (scheduledCommitTail gaoMateerBasisFn s n) ⟨w ⟨n + 1, by omega⟩, ⟨⟩⟩
      (w₀, fun j : Fin (n + 1) => w ⟨j.val, by omega⟩)
    dsimp only [compressedBlockTranscript] at hblk ⊢
    rw [List.all_append, hblk.1]
    obtain ⟨hb_stmt, hb_data⟩ := Prod.mk.inj hblk.2
    rw [hb_stmt, hb_data]
    have hstmt_eq :
        ((runningClaim target rounds challenges
            (s.logBatchSize + s.prefixWidth n + s.blockWidth n),
          (fun i : Fin (s.logBatchSize + s.prefixWidth n + s.blockWidth n) =>
            challenges ⟨i.val, by
              have := s.prefixWidth_succ_le_logDimension (show n < s.numBlocks by omega)
              dsimp [FoldSchedule.prefixWidth] at this
              unfold FoldSchedule.totalRounds; omega⟩) ∘
            Fin.cast (Nat.add_assoc _ _ _).symm) :
          Ghash × (Fin (s.logBatchSize + s.prefixWidth (n + 1)) → Ghash)) =
        (runningClaim target rounds challenges (s.logBatchSize + s.prefixWidth (n + 1)),
          fun i : Fin (s.logBatchSize + s.prefixWidth (n + 1)) =>
            challenges ⟨i.val, by
              have := s.prefixWidth_succ_le_logDimension (show n < s.numBlocks by omega)
              unfold FoldSchedule.totalRounds; omega⟩) := by
      exact Prod.ext
        (congrArg (runningClaim target rounds challenges) (Nat.add_assoc _ _ _))
        (funext fun i => rfl)
    have hdata_eq :
        (w₀, Fin.snoc (α := fun _ => Ghash → Ghash)
          (fun j : Fin (n + 1) => w ⟨j.val, by omega⟩) (w ⟨n + 1, by omega⟩)) =
        (w₀, fun j : Fin (n + 2) => w ⟨j.val, by omega⟩) := by
      refine Prod.ext rfl (funext fun j => ?_)
      refine Fin.lastCases (by simp) (fun k => by simp) j
    change (true && ((tail _).eval
        (w₀, Fin.snoc (α := fun _ => Ghash → Ghash)
          (fun j : Fin (n + 1) => w ⟨j.val, by omega⟩) (w ⟨n + 1, by omega⟩))
        tailTr).1.all VerifierCheck.holds) = _
    rw [Bool.true_and, hdata_eq]
    exact congrArg (fun st => ((tail st).eval
      (w₀, fun j : Fin (n + 2) => w ⟨j.val, by omega⟩) tailTr).1.all VerifierCheck.holds)
      hstmt_eq

private theorem eval_scheduledBasefold_arrayTranscript (s : FoldSchedule)
    (target : Ghash) (A : ℕ → Ghash)
    (rounds : Array (CompressedSumcheck.RoundMessage Ghash))
    (challenges : Fin s.totalRounds → Ghash)
    (w₀ : Ghash → Fin (2 ^ s.logBatchSize) → Ghash)
    (w : Fin (s.numBlocks + 1) → Ghash → Ghash) (c : Ghash)
    (queries : Fin s.queryCount → Fin s.logDomain → Fin 2) :
    ((scheduledBasefold gaoMateerBasisFn s (target, A)).eval w₀
      (Generic.Transcript.append (laneFoldProtocolSpec Ghash s) (fun _ => _)
        (compressedBlockTranscript target rounds challenges 0 s.logBatchSize (w 0))
        (repeatTranscript s.numBlocks
          (fun b : Fin s.numBlocks =>
            compressedBlockTranscript target rounds challenges
              (s.logBatchSize + s.prefixWidth b.val) (s.blockWidth b.val) (w b.succ))
          (Generic.Transcript.append (finalProtocolSpec Ghash s.logTerm)
            (fun _ => queryProtocolSpec s.logDomain s.queryCount)
            (repeatTranscript s.logTerm
              (fun j => compressedRoundTranscript target rounds challenges
                (s.logBatchSize + s.prefixWidth s.numBlocks + j.val)) ⟨c, ⟨⟩⟩)
            ⟨queries, ⟨⟩⟩)))).1.all VerifierCheck.holds =
      ((scheduledClosingSteps gaoMateerBasisFn s A
          (runningClaim target rounds challenges s.totalRounds,
            challenges, c)).eval (w₀, w) ⟨queries, ⟨⟩⟩).1.all VerifierCheck.holds := by
  rw [scheduledBasefold_eq_repeatUp]
  have hbind := Choreo.eval_bind (laneFoldBlock gaoMateerBasisFn s A (target, ![]))
    (fun y₀ => Choreo.repeatUp (m := .oracle)
      (T := fun b => Ghash × (Fin (s.logBatchSize + s.prefixWidth b) → Ghash))
      (B := fun b => (scheduledHistorySlot Ghash s.logBatchSize b).bundle)
      (W := fun _ => Input Ghash 1 s.totalRounds)
      (p := fun b => blockProtocolSpec Ghash (s.blockWidth b)) s.numBlocks
      (fun b y => scheduledCommitBlock gaoMateerBasisFn s A b.val y)
      (fun y => (terminalBlock gaoMateerBasisFn s A y).bind
        (scheduledClosingSteps gaoMateerBasisFn s A)) y₀)
    w₀ (compressedBlockTranscript target rounds challenges 0 s.logBatchSize (w 0))
    (repeatTranscript s.numBlocks
      (fun b : Fin s.numBlocks =>
        compressedBlockTranscript target rounds challenges
          (s.logBatchSize + s.prefixWidth b.val) (s.blockWidth b.val) (w b.succ))
      (Generic.Transcript.append (finalProtocolSpec Ghash s.logTerm)
        (fun _ => queryProtocolSpec s.logDomain s.queryCount)
        (repeatTranscript s.logTerm
          (fun j => compressedRoundTranscript target rounds challenges
            (s.logBatchSize + s.prefixWidth s.numBlocks + j.val)) ⟨c, ⟨⟩⟩)
        ⟨queries, ⟨⟩⟩))
  refine (congrArg (fun p => p.1.all VerifierCheck.holds) hbind).trans ?_
  dsimp only
  rw [laneFoldBlock_eq_repeatUp]
  have hlane := eval_repeatUp_sumcheck_zero A target rounds challenges s.logBatchSize
    (by unfold FoldSchedule.totalRounds; omega) (laneFoldTail gaoMateerBasisFn s)
    ⟨w 0, ⟨⟩⟩ w₀
  have hlane_tail :
      ((laneFoldTail gaoMateerBasisFn s
          (runningClaim target rounds challenges s.logBatchSize,
            fun i : Fin s.logBatchSize => challenges ⟨i.val, by
              unfold FoldSchedule.totalRounds; omega⟩)).eval w₀ ⟨w 0, ⟨⟩⟩) =
      ([], ((runningClaim target rounds challenges s.logBatchSize,
            fun i : Fin s.logBatchSize => challenges ⟨i.val, by
              unfold FoldSchedule.totalRounds; omega⟩),
          (w₀, fun _ : Fin 1 => w 0))) := rfl
  dsimp only at hlane ⊢
  rw [hlane_tail] at hlane
  have hlane_tr : compressedBlockTranscript target rounds challenges 0 s.logBatchSize (w 0) =
      repeatTranscript s.logBatchSize
        (fun j => compressedRoundTranscript target rounds challenges j.val)
        (q := OracleProtocolSpec.oracle (Ghash → Ghash) OracleInterface.instFunction
          OracleProtocolSpec.done) ⟨w 0, ⟨⟩⟩ := by
    unfold compressedBlockTranscript
    simp only [Nat.zero_add]
  rw [hlane_tr, List.all_append, hlane.1]
  simp only [List.all_nil, Bool.true_and]
  have hlane2 := hlane.2
  dsimp only at hlane2
  obtain ⟨hmid_eq, hdata_eq⟩ := Prod.mk.inj hlane2
  rw [hdata_eq]
  have hmid_eq' : ((Choreo.repeatUp (m := .oracle)
        (T := fun j => Ghash × (Fin j → Ghash))
        (B := fun _ => (interleavedSlot Ghash s.logBatchSize).bundle)
        (W := fun _ => Input Ghash 1 s.totalRounds)
        (p := fun _ => roundProtocolSpec Ghash) s.logBatchSize
        (fun j y => sumcheckRoundTable (ℓ := s.totalRounds) A j.val y)
        (laneFoldTail gaoMateerBasisFn s) (target, ![])).eval w₀
      (repeatTranscript s.logBatchSize
        (fun j => compressedRoundTranscript target rounds challenges j.val)
        (q := OracleProtocolSpec.oracle (Ghash → Ghash) OracleInterface.instFunction
          OracleProtocolSpec.done) ⟨w 0, ⟨⟩⟩)).2.1 =
      (runningClaim target rounds challenges s.logBatchSize,
        fun i : Fin (s.logBatchSize + s.prefixWidth 0) => challenges ⟨i.val, by
          have hi := i.isLt; dsimp [FoldSchedule.prefixWidth] at hi
          unfold FoldSchedule.totalRounds; omega⟩) := hmid_eq
  rw [hmid_eq']
  have hb := eval_repeatUp_blocks_arrayTranscript s target A rounds challenges w₀ w
    s.numBlocks le_rfl
    (fun y => (terminalBlock gaoMateerBasisFn s A y).bind
      (scheduledClosingSteps gaoMateerBasisFn s A))
    (Generic.Transcript.append (finalProtocolSpec Ghash s.logTerm)
      (fun _ => queryProtocolSpec s.logDomain s.queryCount)
      (repeatTranscript s.logTerm
        (fun j => compressedRoundTranscript target rounds challenges
          (s.logBatchSize + s.prefixWidth s.numBlocks + j.val)) ⟨c, ⟨⟩⟩)
      ⟨queries, ⟨⟩⟩)
  refine hb.trans ?_
  rw [Choreo.eval_bind, terminalBlock_eq_repeatUp]
  have hterm := eval_repeatUp_sumcheck A target rounds challenges
    (s.logBatchSize + s.prefixWidth s.numBlocks) s.logTerm
    (by unfold FoldSchedule.totalRounds FoldSchedule.logDimension; omega)
    (terminalTail gaoMateerBasisFn s) ⟨c, ⟨⟩⟩
    (w₀, fun j : Fin (s.numBlocks + 1) => w ⟨j.val, j.isLt⟩)
  dsimp only at hterm ⊢
  rw [List.all_append, hterm.1]
  have hterm2 := hterm.2
  obtain ⟨ht_stmt, ht_data⟩ := Prod.mk.inj hterm2
  rw [ht_stmt, ht_data]
  have hw_id : (fun j : Fin (s.numBlocks + 1) => w ⟨j.val, j.isLt⟩) = w := by
    funext j; rfl
  rw [hw_id]
  have hclaim_eq : runningClaim target rounds challenges
      (s.logBatchSize + s.prefixWidth s.numBlocks + s.logTerm) =
      runningClaim target rounds challenges s.totalRounds := by
    congr 1; unfold FoldSchedule.totalRounds FoldSchedule.logDimension; omega
  have hch_eq : (fun i : Fin (s.logBatchSize + s.prefixWidth s.numBlocks + s.logTerm) =>
      challenges ⟨i.val, by unfold FoldSchedule.totalRounds FoldSchedule.logDimension; omega⟩) ∘
      Fin.cast (Nat.add_assoc _ _ _).symm = challenges := by
    funext i; rfl
  change (true && ((scheduledClosingSteps gaoMateerBasisFn s A
      (runningClaim target rounds challenges
          (s.logBatchSize + s.prefixWidth s.numBlocks + s.logTerm),
        (fun i : Fin (s.logBatchSize + s.prefixWidth s.numBlocks + s.logTerm) =>
          challenges ⟨i.val, by unfold FoldSchedule.totalRounds FoldSchedule.logDimension; omega⟩) ∘
          Fin.cast (Nat.add_assoc _ _ _).symm, c)).eval (w₀, w) ⟨queries, ⟨⟩⟩).1.all
      VerifierCheck.holds) = _
  rw [Bool.true_and, hclaim_eq]
  exact congrArg (fun f =>
    ((scheduledClosingSteps gaoMateerBasisFn s A
        (runningClaim target rounds challenges s.totalRounds, f, c)).eval
      (w₀, w) ⟨queries, ⟨⟩⟩).1.all VerifierCheck.holds) hch_eq

/-- Evaluating `openingProtocol` on `arrayTranscript` passes all compressed sum-check checks and
reduces to `scheduledClosingSteps` at `runningClaim`. -/
theorem eval_openingProtocol_arrayTranscript (config : AdditiveFri.Config)
    (target : Ghash) (A : ℕ → Ghash)
    (rounds : Array (CompressedSumcheck.RoundMessage Ghash))
    (challenges : Fin (toFoldSchedule config).totalRounds → Ghash)
    (w₀ : Ghash → Fin (2 ^ config.logBatchSize) → Ghash)
    (w : Fin (config.foldArities.length + 1) → Ghash → Ghash) (c : Ghash)
    (queries : Fin config.queryCount → Fin (toFoldSchedule config).logDomain → Fin 2) :
    ((openingProtocol config (target, A)).eval w₀
      (arrayTranscript config target rounds challenges w c queries)).1.all VerifierCheck.holds =
      ((scheduledClosingSteps gaoMateerBasisFn (toFoldSchedule config) A
          (runningClaim target rounds challenges (toFoldSchedule config).totalRounds,
            challenges, c)).eval (w₀, w) ⟨queries, ⟨⟩⟩).1.all VerifierCheck.holds :=
  eval_scheduledBasefold_arrayTranscript (toFoldSchedule config) target A rounds challenges
    w₀ w c queries

end Binius.Binius64.Opening
