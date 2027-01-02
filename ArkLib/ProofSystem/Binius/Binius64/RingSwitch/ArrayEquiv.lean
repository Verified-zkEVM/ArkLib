/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen
-/
module

public import ArkLib.ProofSystem.Binius.Binius64.Opening.ArrayEquiv
public import ArkLib.ProofSystem.Binius.Binius64.RingSwitch.Protocol
public import ArkLib.ProofSystem.Binius.Binius64.RingSwitch.Spec

/-!
# Verifier-level equivalence between `ringSwitchProtocol` and the array verifier

Ties the main interactive specification (`Binius64.RingSwitch.ringSwitchProtocol`, composed
from `RingSwitching.PrefixHead` and `Binius64.Opening.openingProtocol`) to the Rust-matching
array verifier (`Binius64.RingSwitch.verify`) via
`Opening.openingVerifier_verifyWith_eq_some_iff_verify`.

## Main definitions

* `Binius.Binius64.RingSwitch.Statement.toPrefixHead`: converts `RingSwitch.Statement` into
  `RingSwitching.PrefixHead.Statement`.
* `Binius.Binius64.RingSwitch.ringSwitchArrayTranscript`: builds a `Transcript` of
  `ringSwitchProtocolSpec` from array-verifier messages, challenges, and oracle evaluations.

## Main statements

* `Binius.Binius64.RingSwitch.foldCoeffs_multiplierSeq_zero`: folding `multiplierSeq` at
  challenges `r` yields `evaluateMultiplier ... r`.
* `Binius.Binius64.RingSwitch.ringSwitchVerifier_verifyWith_eq_some_iff_verify`: exact
  iff equivalence between `ringSwitchVerifier.verifyWith` and `RingSwitch.verify`.

## References

* [Diamond, B. E., and Posen, J., *Polylogarithmic Proofs for Multilinears over
  Binary Towers*][DP24], Constructions 3.1 and 5.1.
* [Binius64 ring-switching verifier][binius64-ring-switch]

[binius64-ring-switch]: https://github.com/binius-zk/binius64/blob/487127b4af96f5d0c0bf2c960fcd0c706ef13b11/crates/verifier/src/ring_switch.rs

Parts of this file were produced with Antigravity, Claude, and Codex.
-/

@[expose] public section

namespace Binius.Binius64.RingSwitch

open Interactive Interactive.Choreo Interaction PFunctor
open Binius.BinaryBasefold Binius.BinaryBasefold.Scheduled
open Binius.Binius64.Opening
open Binius.FRIBinius.Protocol (multiplierSeq)
open RingSwitching.PrefixHead

/-- Convert a `RingSwitch.Statement` to the generic `RingSwitching.PrefixHead.Statement`. -/
def Statement.toPrefixHead {n s : ℕ} (stmt : Statement n s) :
    RingSwitching.PrefixHead.Statement Ghash 7 n s where
  zLow := stmt.packingPoint
  z := stmt.packedPoint
  surplus := stmt.surplusPoint
  nPack := stmt.packedLength
  value := stmt.value

private theorem foldCoeffs_congr_lt {L : Type} [Field L] :
    ∀ {m : ℕ} (r : Fin m → L) (a b : ℕ → L) (k : ℕ),
      (∀ j, j < (k + 1) * 2 ^ m → a j = b j) →
      foldCoeffs m r a k = foldCoeffs m r b k
  | 0, _, _, _, k, h => h k (by omega)
  | m + 1, r, a, b, k, h => by
    rw [foldCoeffs_succ, foldCoeffs_succ]
    refine foldCoeffs_congr_lt (Fin.tail r) _ _ k fun j hj => ?_
    simp only [foldStep]
    have h1 : 2 * j < (k + 1) * 2 ^ (m + 1) := by
      have : (k + 1) * 2 ^ (m + 1) = 2 * ((k + 1) * 2 ^ m) := by ring
      omega
    have h2 : 2 * j + 1 < (k + 1) * 2 ^ (m + 1) := by
      have : (k + 1) * 2 ^ (m + 1) = 2 * ((k + 1) * 2 ^ m) := by ring
      omega
    rw [h (2 * j) h1, h (2 * j + 1) h2]

/-- Folding `multiplierSeq ghashBasis out` at `r` evaluates `evaluateMultiplier` at `r`. -/
theorem foldCoeffs_multiplierSeq_zero {m s : ℕ}
    (out : OutputStatement Ghash 7 m s) (r : Fin m → Ghash) :
    foldCoeffs m r (multiplierSeq ghashBasis out) 0 =
      evaluateMultiplier out.nPack out.z out.surplus out.row r := by
  classical
  let g := multiplierTable out.nPack out.z out.surplus out.row
  let p := ofMultilinearPoly ⟨MvPolynomial.MLE g, MvPolynomial.MLE_mem_restrictDegree g⟩
  have hpeval : ∀ q : Fin m → Ghash, p.val.eval q = MvPolynomial.eval q (MvPolynomial.MLE g) := by
    intro q
    simp only [p, ofMultilinearPoly, CPoly.eval_equiv]
    exact congrArg (MvPolynomial.eval q) (CPoly.polyEquiv.apply_symm_apply _)
  have hcongr : foldCoeffs m r (multiplierSeq ghashBasis out) 0 =
      foldCoeffs m r (lagrangeCoeffs p) 0 := by
    refine foldCoeffs_congr_lt r _ _ 0 fun j hj => ?_
    have hj' : j < 2 ^ m := by simpa using hj
    simp only [multiplierSeq, hj', ↓reduceDIte, lagrangeCoeffs, hpeval]
    have hpt : (fun i : Fin m => if j.testBit i.val then (1 : Ghash) else 0) =
        fun i : Fin m => (finFunctionFinEquiv.symm ⟨j, hj'⟩ i : Ghash) := by
      funext i
      have hval : (finFunctionFinEquiv.symm ⟨j, hj'⟩ i : ℕ) = j / 2 ^ i.val % 2 := by
        simp [finFunctionFinEquiv_symm_apply_val]
      rw [Nat.testBit_eq_decide_div_mod_eq, ← hval]
      generalize finFunctionFinEquiv.symm ⟨j, hj'⟩ i = b
      fin_cases b <;> simp
    rw [hpt, MvPolynomial.MLE_eval_zeroOne]
  rw [hcongr, foldCoeffs_lagrangeCoeffs, hpeval]
  exact (evaluateMultiplier_eq_eval_mle out.nPack out.z out.surplus out.row r).symm

/-- Build a transcript of `ringSwitchProtocolSpec config` from the ring-switching columns,
row challenge, and array opening transcript. -/
def ringSwitchArrayTranscript (config : AdditiveFri.Config) (messages : Messages)
    (row : Fin 7 → Ghash) (challenges : Fin (toFoldSchedule config).totalRounds → Ghash)
    (w : Fin (config.foldArities.length + 1) → Ghash → Ghash) (c : Ghash)
    (queries : Fin config.queryCount → Fin (toFoldSchedule config).logDomain → Fin 2) :
    OracleTranscript (ringSwitchProtocolSpec config) :=
  ⟨messages.columns, row,
    arrayTranscript config (batchColumns messages.columns row)
      messages.opening.rounds challenges w c queries⟩

/-- **Verifier-level equivalence between the main ring-switching protocol and the Rust array
verifier**: for any compatible statement `stmt` and well-sized `(input, messages)` whose
oracle view `(w₀, w)` agrees with `(input, messages.opening.folds)` on the Gao–Mateer
evaluation domains, `ringSwitchVerifier` accepts `ringSwitchArrayTranscript` if and only if
`RingSwitch.verify` accepts and returns `some c`. -/
theorem ringSwitchVerifier_verifyWith_eq_some_iff_verify (config : AdditiveFri.Config) {s : ℕ}
    [NeZero config.logInvRate]
    (stmt : Statement (toFoldSchedule config).totalRounds s)
    (hCompat : compatible stmt config = true)
    (input : Array Ghash) (messages : Messages)
    (hInputSize : input.size = 2 ^ config.logInputLength)
    (hRoundsSize : messages.opening.rounds.size = config.challengeCount)
    (hFoldsMatch : config.foldedWordsMatch messages.opening.folds = true)
    (w₀ : Ghash → Fin (2 ^ config.logBatchSize) → Ghash)
    (w : Fin (config.foldArities.length + 1) → Ghash → Ghash)
    (hAgree : OracleAgreesWithArrays config input messages.opening.folds w₀ w)
    (row : Fin 7 → Ghash)
    (challenges : Fin (toFoldSchedule config).totalRounds → Ghash) (c : Ghash)
    (queries : Fin config.queryCount → Fin (toFoldSchedule config).logDomain → Fin 2) :
    let tr := ringSwitchArrayTranscript config messages row challenges w c queries
    (ringSwitchVerifier config s).verifyWith stmt.toPrefixHead
        (toView (ringSwitchProtocolSpec config) tr)
        (w₀, viewMessages (ringSwitchProtocolSpec config) tr) = some () ↔
      verify stmt config input row (Array.ofFn challenges) messages
        (Array.ofFn fun m => bitsToNat (queries m)) = some c := by
  intro tr
  have hValid : config.IsValid := by
    simp only [compatible, Bool.and_eq_true] at hCompat
    exact hCompat.1.1.1.1
  have hDom : FitsGhash config.logLength := by
    simp only [compatible, Bool.and_eq_true, decide_eq_true_eq] at hCompat
    exact hCompat.1.1.2
  have hve := (Choreo.oracleVerifier_verifyWith_eq (ringSwitchProtocol config s)
    stmt.toPrefixHead w₀ tr).1
  rw [ringSwitchVerifier, hve]
  have hcond :
      ((if ((ringSwitchProtocol config s stmt.toPrefixHead).eval w₀ tr).1.all
            VerifierCheck.holds then
          some ((ringSwitchProtocol config s stmt.toPrefixHead).eval w₀ tr).2.1 else none) =
        some ()) ↔
      ((ringSwitchProtocol config s stmt.toPrefixHead).eval w₀ tr).1.all
        VerifierCheck.holds = true := by
    cases ((ringSwitchProtocol config s stmt.toPrefixHead).eval w₀ tr).1.all
      VerifierCheck.holds <;> simp
  rw [hcond]
  set out : OutputStatement Ghash 7 (toFoldSchedule config).totalRounds s :=
    ⟨stmt.packedPoint, stmt.surplusPoint, stmt.packedLength,
      batchColumns messages.columns row, row⟩
  set trTail := arrayTranscript config (batchColumns messages.columns row)
    messages.opening.rounds challenges w c queries
  have heval :
      ((ringSwitchProtocol config s stmt.toPrefixHead).eval w₀ tr).1.all VerifierCheck.holds =
        (decide (stmt.value = reconstruct stmt.packingPoint messages.columns) &&
          ((openingProtocol config (out.target, multiplierSeq ghashBasis out)).eval
            w₀ trTail).1.all VerifierCheck.holds) := by
    have htr : tr = Generic.Transcript.append (roles := oracleRoles) (headProtocolSpec 7 Ghash)
        (fun _ => openingProtocolSpec config) ⟨messages.columns, row, ⟨⟩⟩ trTail := rfl
    rw [ringSwitchProtocol_eq_bind, htr, Choreo.eval_bind]
    have hhead : (ringSwitchHeadScript config s stmt.toPrefixHead).eval w₀
        ⟨messages.columns, row, ⟨⟩⟩ =
        ([⟨"reconstruct", decide (stmt.value = reconstruct stmt.packingPoint messages.columns)⟩],
          out, w₀) := rfl
    rw [hhead]
    simp only [List.cons_append, List.nil_append, List.all_cons]
    rfl
  rw [heval, Bool.and_eq_true, decide_eq_true_eq]
  have hTailIff :
      ((openingProtocol config (out.target, multiplierSeq ghashBasis out)).eval w₀ trTail).1.all
          VerifierCheck.holds = true ↔
        Opening.verify config gaoMateerTwiddle out.target
          (fun point => (stmt.productClaim out.target row).evaluateMultiplier
            fun i => point[i.val]?.getD 0)
          input (Array.ofFn challenges) messages.opening
          (Array.ofFn fun m => bitsToNat (queries m)) = some c := by
    have hopen := openingVerifier_verifyWith_eq_some_iff_verify config hValid hDom
      out.target (multiplierSeq ghashBasis out)
      (fun point => (stmt.productClaim out.target row).evaluateMultiplier
        fun i => point[i.val]?.getD 0)
      (fun r => by
        have harg : (fun i : Fin (toFoldSchedule config).totalRounds =>
            (Array.ofFn r)[i.val]?.getD 0) = r := by
          funext i
          simp [i.isLt]
        rw [harg]
        exact (foldCoeffs_multiplierSeq_zero out r).symm)
      input messages.opening hInputSize hRoundsSize hFoldsMatch w₀ w hAgree challenges c queries
    have hopen_ve := (Choreo.oracleVerifier_verifyWith_eq (openingProtocol config)
      (out.target, multiplierSeq ghashBasis out) w₀ trTail).1
    dsimp only at hopen
    rw [openingVerifier, hopen_ve] at hopen
    have hopen_cond :
        ((if ((openingProtocol config (out.target, multiplierSeq ghashBasis out)).eval
              w₀ trTail).1.all VerifierCheck.holds then
            some ((openingProtocol config (out.target, multiplierSeq ghashBasis out)).eval
              w₀ trTail).2.1 else none) = some ()) ↔
        ((openingProtocol config (out.target, multiplierSeq ghashBasis out)).eval
          w₀ trTail).1.all VerifierCheck.holds = true := by
      cases ((openingProtocol config (out.target, multiplierSeq ghashBasis out)).eval
        w₀ trTail).1.all VerifierCheck.holds <;> simp
    exact hopen_cond.symm.trans hopen
  rw [hTailIff]
  unfold verify
  simp only [hCompat, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  change (stmt.value = reconstruct stmt.packingPoint messages.columns ∧
      Opening.verify config gaoMateerTwiddle out.target
        (fun point => (stmt.productClaim out.target row).evaluateMultiplier
          fun i => point[i.val]?.getD 0)
        input (Array.ofFn challenges) messages.opening
        (Array.ofFn fun m => bitsToNat (queries m)) = some c) ↔
    (headVerify stmt.packingPoint stmt.value messages.columns row >>= fun target =>
      Opening.verify config gaoMateerTwiddle (stmt.productClaim target row).target
        (fun point => (stmt.productClaim target row).evaluateMultiplier
          fun i => point[i.val]?.getD 0)
        input (Array.ofFn challenges) messages.opening
        (Array.ofFn fun m => bitsToNat (queries m))) = some c
  unfold headVerify RingSwitching.PrefixHead.headVerify
  by_cases hrec : stmt.value = reconstruct stmt.packingPoint messages.columns
  · simp [hrec, out, Statement.productClaim]
  · simp [hrec]

end Binius.Binius64.RingSwitch
