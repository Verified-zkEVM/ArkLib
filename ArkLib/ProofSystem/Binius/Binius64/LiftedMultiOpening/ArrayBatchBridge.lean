/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen
-/

module

public import ArkLib.ProofSystem.Binius.Binius64.LiftedMultiOpening.Protocol
public import ArkLib.ProofSystem.Binius.Binius64.Opening.ArrayBridge
import ArkLib.ProofSystem.Binius.Binius64.Opening.ArrayQueryEquiv
import ArkLib.ProofSystem.Binius.Binius64.Opening.Completeness

/-!
# Batched-to-Single-Oracle Array Bridge for Binius64 Lifted Multi-Opening

Reduces `Binius.Binius64.AdditiveFri.Batch.verify` on committed heterogeneous multi-oracle
codewords to single-oracle `Binius.Binius64.AdditiveFri.verify (suffixFriConfig config)` on the
virtual interleaved array (`virtualInterleavedArray`). Consumed by
`Binius.Binius64.LiftedMultiOpening.ArrayEquiv` to derive verifier-level equivalence directly from
`Binius.Binius64.Opening.openingVerifier_verifyWith_eq_some_iff_verify`.

## Main definitions

* `Binius.Binius64.LiftedMultiOpening.MultiOracleAgreesWithArrays`: pointwise agreement of
  multi-oracle functions `(data, w)` with the Rust-layout arrays `(codewords, folds)` on the
  local and shared Gao–Mateer domains.
* `Binius.Binius64.LiftedMultiOpening.virtualOracleFn`,
  `Binius.Binius64.LiftedMultiOpening.virtualInterleavedArray`: virtual interleaved oracle view
  and explicit array for the shared suffix.

## Main statements

* `Binius.Binius64.LiftedMultiOpening.size_virtualInterleavedArray`,
  `Binius.Binius64.LiftedMultiOpening.oracleAgrees_virtualInterleavedArray`: size and
  `Opening.OracleAgreesWithArrays` agreement for `virtualInterleavedArray`.
* `Binius.Binius64.LiftedMultiOpening.batchVerify_eq_additiveFri_verify`: exact equality between
  `AdditiveFri.Batch.verify` on multi-oracle codewords and `AdditiveFri.verify (suffixFriConfig)`
  on `virtualInterleavedArray`.

## References

* [Diamond, B. E., and Posen, J., *Polylogarithmic Proofs for Multilinears over Binary
  Towers*][DP24], Section 4.

Parts of this file were produced with Antigravity, Claude, and Codex.
-/

@[expose] public section

open Interactive Interactive.Choreo
open Binius.BinaryBasefold Binius.BinaryBasefold.Scheduled
open Binius.BinaryBasefold.LiftedMultiOpening
open Binius.Binius64
open Binius.Binius64.Opening (gaoMateerBasisFn gaoMateerBasisFn_eq toFoldSchedule bitsToNat
  bitsToNat_lt domainPoint_gaoMateer_eq OracleAgreesWithArrays scheduled_foldLanes_eq_additiveFri
  optionT_id_mapM_run arrayMapM_option_eq_some_iff subspaceVanishing_gaoMateerBasisFn_ne_zero)
open scoped BigOperators Binius.Binius64

namespace Binius.Binius64.LiftedMultiOpening

/-! ### `OptionT Id`, arithmetic, and prefix-shift helpers -/

/-- Monadic bind on `OptionT Id` reduces to `Option.bind`. -/
theorem optionT_id_bind_run {α β : Type} (x : OptionT Id α) (f : α → OptionT Id β) :
    (x >>= f).run = x.run.bind (fun a => (f a).run) := by
  cases x with
  | none => rfl
  | some a => rfl

private theorem mul_pow_add_div_eq (a b m : ℕ) (hb : b < m) :
    (a * m + b) / m = a := by
  rw [Nat.mul_comm a m, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hb, Nat.add_zero]

private theorem mul_pow_add_mod_eq (a b m : ℕ) (hb : b < m) :
    (a * m + b) % m = b := by
  rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hb]

private theorem array_extract_self_empty {α : Type} (a : Array α) (i : ℕ) :
    a.extract i i = #[] := by
  apply Array.ext
  · simp
  · intro j h1; simp at h1

private theorem array_extract_append_right {α : Type} (p s : Array α) (a b : ℕ) :
    (p ++ s).extract (p.size + a) (p.size + b) = s.extract a b := by
  apply Array.ext
  · simp only [Array.size_extract, Array.size_append]; omega
  · intro i h1 h2
    simp only [Array.getElem_extract,
      Array.getElem_append_right (by omega : p.size ≤ p.size + a + i)]
    congr 1; omega

private theorem reduceCommittedQueriesM_append_prefix {F : Type} [CommRing F] [DecidableEq F]
    (arities : List ℕ) (twiddle : ℕ → ℕ → F) (read : ℕ → ℕ → OptionT Id F)
    (pref suf : Array F) (round consumed logLength : ℕ) (claims : Array (ℕ × F)) :
    (AdditiveFri.reduceCommittedQueriesM arities twiddle read (pref ++ suf) round
        (pref.size + consumed) logLength claims).run =
      (AdditiveFri.reduceCommittedQueriesM arities twiddle read suf round consumed logLength
        claims).run := by
  induction arities generalizing round consumed logLength claims with
  | nil => rfl
  | cons arity rest ih =>
    unfold AdditiveFri.reduceCommittedQueriesM
    dsimp only
    have h1 : pref.size + consumed + arity = pref.size + (consumed + arity) := by omega
    rw [h1, array_extract_append_right, optionT_id_bind_run, optionT_id_bind_run]
    congr 1; funext nextClaims
    exact ih (round + 1) (consumed + arity) (logLength - arity) nextClaims

private theorem terminalRepetitionDecision_append_prefix {F : Type} [CommRing F] [DecidableEq F]
    (config : AdditiveFri.Batch.Config) (twiddle : ℕ → ℕ → F)
    (terminal pref suf : Array F) (hPref : pref.size = config.maxEarly) :
    AdditiveFri.terminalRepetitionDecision config.toFri twiddle terminal (pref ++ suf) =
      AdditiveFri.terminalRepetitionDecision (suffixFriConfig config) twiddle terminal suf := by
  unfold AdditiveFri.terminalRepetitionDecision
  dsimp only
  have hLogTerm : config.toFri.logTerminalLength = (suffixFriConfig config).logTerminalLength := rfl
  have hCons : config.toFri.logBatchSize + config.toFri.foldArities.sum =
      pref.size + ((suffixFriConfig config).logBatchSize +
        (suffixFriConfig config).foldArities.sum) := by
    simp only [AdditiveFri.Batch.Config.toFri, AdditiveFri.Batch.Config.firstChallengeCount,
      suffixFriConfig, hPref]
    omega
  rw [hLogTerm, hCons, Array.size_append, array_extract_append_right]

private theorem verifyTerminalM_run {F : Type} [CommRing F] [DecidableEq F]
    (cfg : AdditiveFri.Config) (twiddle : ℕ → ℕ → F)
    (terminal ch : Array F) (claims : Array (ℕ × F)) :
    (AdditiveFri.verifyTerminalM (m := Id) cfg twiddle (some terminal) ch claims).run =
      if (terminal.size != 2 ^ cfg.logTerminalLength ||
          !claims.all fun a => terminal[a.1]? == some a.2) = true then none
      else AdditiveFri.terminalRepetitionDecision cfg twiddle terminal ch := by
  unfold AdditiveFri.verifyTerminalM
  rw [optionT_id_bind_run]
  change (if (terminal.size != 2 ^ cfg.logTerminalLength ||
      !claims.all fun a => terminal[a.1]? == some a.2) = true then
    ((failure : OptionT Id Unit) >>= fun _ =>
      OptionT.mk (m := Id) (pure (AdditiveFri.terminalRepetitionDecision cfg twiddle terminal ch)))
  else
    OptionT.mk (m := Id)
      (pure (AdditiveFri.terminalRepetitionDecision cfg twiddle terminal ch))).run = _
  split_ifs <;> rfl

private theorem verifyTerminalM_append_prefix {F : Type} [CommRing F] [DecidableEq F]
    (config : AdditiveFri.Batch.Config) (twiddle : ℕ → ℕ → F)
    (terminal : Array F) (pref suf : Array F)
    (hPref : pref.size = config.maxEarly) (claims : Array (ℕ × F)) :
    (AdditiveFri.verifyTerminalM (m := Id) config.toFri twiddle (some terminal)
        (pref ++ suf) claims).run =
      (AdditiveFri.verifyTerminalM (m := Id) (suffixFriConfig config) twiddle
        (some terminal) suf claims).run := by
  have hLogTerm : config.toFri.logTerminalLength = (suffixFriConfig config).logTerminalLength := rfl
  rw [verifyTerminalM_run, verifyTerminalM_run, hLogTerm,
    terminalRepetitionDecision_append_prefix config twiddle terminal pref suf hPref]

private theorem verifyFoldedQueriesM_append_prefix {F : Type} [CommRing F] [DecidableEq F]
    (config : AdditiveFri.Batch.Config) (twiddle : ℕ → ℕ → F)
    (read : ℕ → ℕ → OptionT Id F) (firstRound : ℕ) (terminal : Array F)
    (pref suf : Array F) (hPref : pref.size = config.maxEarly) (claims : Array (ℕ × F)) :
    (AdditiveFri.verifyFoldedQueriesM (m := Id) config.toFri twiddle read firstRound
        (some terminal) (pref ++ suf) claims).run =
      (AdditiveFri.verifyFoldedQueriesM (m := Id) (suffixFriConfig config) twiddle read firstRound
        (some terminal) suf claims).run := by
  unfold AdditiveFri.verifyFoldedQueriesM
  have hBatch : config.toFri.logBatchSize = pref.size + (suffixFriConfig config).logBatchSize := by
    simp only [AdditiveFri.Batch.Config.toFri, AdditiveFri.Batch.Config.firstChallengeCount,
      suffixFriConfig, hPref]
    omega
  have hArities : config.toFri.foldArities = (suffixFriConfig config).foldArities := rfl
  have hLogLen : config.toFri.logLength = (suffixFriConfig config).logLength := rfl
  rw [optionT_id_bind_run, optionT_id_bind_run]
  have hRed :
      (AdditiveFri.reduceCommittedQueriesM config.toFri.foldArities twiddle read (pref ++ suf)
        firstRound config.toFri.logBatchSize config.toFri.logLength claims).run =
      (AdditiveFri.reduceCommittedQueriesM (suffixFriConfig config).foldArities twiddle read suf
        firstRound (suffixFriConfig config).logBatchSize (suffixFriConfig config).logLength
        claims).run := by
    rw [hArities, hLogLen, hBatch]
    exact reduceCommittedQueriesM_append_prefix (suffixFriConfig config).foldArities twiddle read
      pref suf firstRound (suffixFriConfig config).logBatchSize (suffixFriConfig config).logLength
      claims
  rw [hRed]
  exact congrArg (Option.bind _) (funext fun nextClaims =>
    verifyTerminalM_append_prefix config twiddle terminal pref suf hPref nextClaims)

/-! ### `oracleWeight` and `Scheduled.foldLanes` algebra -/

private theorem oracleWeight_eq_prod {F : Type} [CommRing F] (r : Array F) (idx : ℕ) :
    AdditiveFri.Batch.oracleWeight r idx =
      ∏ j : Fin r.size, if idx.testBit j.val then r[j] else 1 - r[j] := by
  unfold AdditiveFri.Batch.oracleWeight
  rw [← Array.foldl_toList]
  have haux : ∀ (l : List F) (offset : ℕ) (init : F),
      (l.zipIdx offset).foldl (fun acc (p : F × ℕ) =>
        acc * (if idx.testBit p.2 then p.1 else 1 - p.1)) init =
      init * ∏ j : Fin l.length, if idx.testBit (offset + j.val) then l[j] else 1 - l[j] := by
    intro l
    induction l with
    | nil => intro offset init; simp
    | cons x xs ih =>
      intro offset init
      rw [List.zipIdx_cons, List.foldl_cons, ih (offset + 1), mul_assoc]
      congr 1
      have hprod := (Fin.prod_univ_succ (n := xs.length) (fun j : Fin (xs.length + 1) =>
        if idx.testBit (offset + j.val) then (x :: xs)[j] else 1 - (x :: xs)[j])).symm
      refine Eq.trans ?_ hprod
      refine congrArg₂ (· * ·) (by simp) ?_
      refine Finset.prod_congr rfl fun j _ => ?_
      simp only [Fin.val_succ, Fin.getElem_fin, List.getElem_cons_succ,
        show offset + 1 + j.val = offset + (j.val + 1) by omega]
  have hzip : (r.zipIdx).toList = r.toList.zipIdx 0 := by
    apply List.ext_getElem
    · simp
    · intro i h1 h2; simp
  rw [hzip, haux r.toList 0 1, one_mul]
  refine Fintype.prod_equiv (finCongr (by simp)) _ _ fun j => ?_
  simp

private theorem oracleWeight_append {F : Type} [CommRing F] (a b : Array F) (idx : ℕ) :
    AdditiveFri.Batch.oracleWeight (a ++ b) idx =
      AdditiveFri.Batch.oracleWeight a (idx % 2 ^ a.size) *
        AdditiveFri.Batch.oracleWeight b (idx / 2 ^ a.size) := by
  rw [oracleWeight_eq_prod, oracleWeight_eq_prod, oracleWeight_eq_prod]
  have hsz : (a ++ b).size = a.size + b.size := Array.size_append
  rw [Fintype.prod_equiv (finCongr hsz)
      (fun j : Fin (a ++ b).size => if idx.testBit j.val then (a ++ b)[j] else 1 - (a ++ b)[j])
      (fun j : Fin (a.size + b.size) =>
        if idx.testBit j.val then (a ++ b)[j.val]'(by omega) else 1 - (a ++ b)[j.val]'(by omega))
      (fun _ => rfl)]
  rw [Fin.prod_univ_add]
  congr 1
  · refine Finset.prod_congr rfl fun j _ => ?_
    simp only [Fin.val_castAdd, Fin.getElem_fin, Array.getElem_append_left j.isLt,
      Nat.testBit_mod_two_pow, j.isLt, decide_true, Bool.true_and]
  · refine Finset.prod_congr rfl fun j _ => ?_
    simp only [Fin.val_natAdd, Fin.getElem_fin,
      Array.getElem_append_right (by omega : a.size ≤ a.size + j.val),
      Nat.add_sub_cancel_left, Nat.testBit_div_two_pow, Nat.add_comm j.val a.size]

private theorem foldLanes_eq_sum_oracleWeight {F : Type} [Field F] :
    ∀ (b : ℕ) (r : Fin b → F) (vals : Fin (2 ^ b) → F),
      BinaryBasefold.Scheduled.foldLanes b r vals =
        ∑ u : Fin (2 ^ b), AdditiveFri.Batch.oracleWeight (Array.ofFn r) u.val * vals u
  | 0, r, vals => by
    simp [BinaryBasefold.Scheduled.foldLanes, oracleWeight_eq_prod]
  | b + 1, r, vals => by
    rw [BinaryBasefold.Scheduled.foldLanes, foldLanes_eq_sum_oracleWeight b (Fin.tail r)]
    have hsplit : ∑ u : Fin (2 ^ (b + 1)),
        AdditiveFri.Batch.oracleWeight (Array.ofFn r) u.val * vals u =
        ∑ u : Fin (2 ^ b),
          (AdditiveFri.Batch.oracleWeight (Array.ofFn r) (2 * u.val) *
              vals ⟨2 * u.val, by have := u.isLt; rw [Nat.pow_succ]; omega⟩ +
           AdditiveFri.Batch.oracleWeight (Array.ofFn r) (2 * u.val + 1) *
              vals ⟨2 * u.val + 1, by have := u.isLt; rw [Nat.pow_succ]; omega⟩) := by
      have heq : (2 ^ (b + 1) : ℕ) = 2 ^ b * 2 := by rw [Nat.pow_succ]
      let e : Fin (2 ^ b) × Fin 2 ≃ Fin (2 ^ (b + 1)) :=
        finProdFinEquiv.trans (finCongr heq.symm)
      rw [← Fintype.sum_equiv e _
          (fun u : Fin (2 ^ (b + 1)) =>
            AdditiveFri.Batch.oracleWeight (Array.ofFn r) u.val * vals u)
          (fun _ => rfl)]
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Fin.sum_univ_two]
      have hv0 : (e (u, 0)).val = 2 * u.val := by
        change 0 + 2 * u.val = 2 * u.val; omega
      have hv1 : (e (u, 1)).val = 2 * u.val + 1 := by
        change 1 + 2 * u.val = 2 * u.val + 1; omega
      have he0 : e (u, 0) = ⟨2 * u.val, by have := u.isLt; rw [Nat.pow_succ]; omega⟩ :=
        Fin.ext hv0
      have he1 : e (u, 1) = ⟨2 * u.val + 1, by have := u.isLt; rw [Nat.pow_succ]; omega⟩ :=
        Fin.ext hv1
      rw [he0, he1]
    rw [hsplit]
    refine Finset.sum_congr rfl fun u _ => ?_
    have hofFn : Array.ofFn r = #[r 0] ++ Array.ofFn (Fin.tail r) := by
      apply Array.ext
      · simp [Nat.add_comm]
      · intro i h1 h2
        cases i with
        | zero => simp
        | succ i => simp [Fin.tail]
    have h0 := oracleWeight_append #[r 0] (Array.ofFn (Fin.tail r)) (2 * u.val)
    have h1 := oracleWeight_append #[r 0] (Array.ofFn (Fin.tail r)) (2 * u.val + 1)
    rw [← hofFn] at h0 h1
    have h0' : (2 * u.val) % 2 ^ #[r 0].size = 0 ∧ (2 * u.val) / 2 ^ #[r 0].size = u.val := by
      simp [Nat.mul_mod_right, Nat.mul_div_right _ (by omega : 0 < 2)]
    have h1' : (2 * u.val + 1) % 2 ^ #[r 0].size = 1 ∧
        (2 * u.val + 1) / 2 ^ #[r 0].size = u.val := by
      simp only [Array.size_singleton, pow_one]
      exact ⟨by omega, by omega⟩
    rw [h0'.1, h0'.2] at h0
    rw [h1'.1, h1'.2] at h1
    have hw0 : AdditiveFri.Batch.oracleWeight #[r 0] 0 = 1 - r 0 := by
      rw [oracleWeight_eq_prod]; simp
    have hw1 : AdditiveFri.Batch.oracleWeight #[r 0] 1 = r 0 := by
      rw [oracleWeight_eq_prod]; simp
    rw [h0, h1, hw0, hw1]
    ring

private theorem sum_oracleWeight_eq_one {F : Type} [Field F] (a : ℕ) (r : Fin a → F) :
    ∑ u : Fin (2 ^ a), AdditiveFri.Batch.oracleWeight (Array.ofFn r) u.val = 1 := by
  have h := foldLanes_eq_sum_oracleWeight a r (fun _ => (1 : F))
  have hconst : ∀ (n : ℕ) (s : Fin n → F),
      BinaryBasefold.Scheduled.foldLanes n s (fun _ => (1 : F)) = 1 := by
    intro n
    induction n with
    | zero => intro _; rfl
    | succ n ih =>
      intro s
      rw [BinaryBasefold.Scheduled.foldLanes]
      have h1 : (fun _ : Fin (2 ^ n) => (1 - s 0) * (1 : F) + s 0 * 1) = fun _ => 1 := by
        funext _; ring
      rw [h1, ih]
  rw [hconst] at h
  simpa using h.symm

private theorem foldLanes_div_two_pow {F : Type} [Field F] (n a : ℕ) (ha : a ≤ n)
    (r : Fin n → F) (f : Fin (2 ^ a) → F) :
    BinaryBasefold.Scheduled.foldLanes n r
        (fun u => f ⟨u.val / 2 ^ (n - a), by
          have := u.isLt
          rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← pow_add, Nat.add_comm,
            Nat.sub_add_cancel ha]
          exact this⟩) =
      BinaryBasefold.Scheduled.foldLanes a (fun j => r ⟨n - a + j.val, by omega⟩) f := by
  rw [foldLanes_eq_sum_oracleWeight, foldLanes_eq_sum_oracleWeight]
  let d := n - a
  have hn : d + a = n := Nat.sub_add_cancel ha
  let rLo : Fin d → F := fun j => r ⟨j.val, by omega⟩
  let rHi : Fin a → F := fun j => r ⟨d + j.val, by omega⟩
  have hArr : Array.ofFn r = Array.ofFn rLo ++ Array.ofFn rHi := by
    apply Array.ext
    · simp only [Array.size_ofFn, Array.size_append]; omega
    · intro i h1 h2
      by_cases hi : i < d
      · have hlt : i < (Array.ofFn rLo).size := by simpa using hi
        rw [Array.getElem_append_left hlt]
        simp [rLo]
      · have hge : (Array.ofFn rLo).size ≤ i := by simp; omega
        rw [Array.getElem_append_right hge]
        simp only [Array.getElem_ofFn, Array.size_ofFn, rHi]
        congr 1; apply Fin.ext; dsimp only; omega
  have heq : 2 ^ n = 2 ^ a * 2 ^ d := by rw [← pow_add, Nat.add_comm, hn]
  let e : Fin (2 ^ a) × Fin (2 ^ d) ≃ Fin (2 ^ n) :=
    finProdFinEquiv.trans (finCongr heq.symm)
  rw [← Fintype.sum_equiv e _
      (fun u : Fin (2 ^ n) =>
        AdditiveFri.Batch.oracleWeight (Array.ofFn r) u.val *
          f ⟨u.val / 2 ^ (n - a), by
            have := u.isLt
            rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← pow_add, Nat.add_comm,
              Nat.sub_add_cancel ha]
            exact this⟩)
      (fun _ => rfl)]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun hi _ => ?_
  have hterm : ∀ lo : Fin (2 ^ d),
      AdditiveFri.Batch.oracleWeight (Array.ofFn r) (hi.val * 2 ^ d + lo.val) *
        f ⟨(hi.val * 2 ^ d + lo.val) / 2 ^ d, by
          rw [mul_pow_add_div_eq hi.val lo.val (2 ^ d) lo.isLt]; exact hi.isLt⟩ =
      AdditiveFri.Batch.oracleWeight (Array.ofFn rLo) lo.val *
        (AdditiveFri.Batch.oracleWeight (Array.ofFn rHi) hi.val * f hi) := by
    intro lo
    rw [hArr, oracleWeight_append]
    have hsz : (Array.ofFn rLo).size = d := Array.size_ofFn
    have hmod : (hi.val * 2 ^ d + lo.val) % 2 ^ d = lo.val :=
      mul_pow_add_mod_eq hi.val lo.val (2 ^ d) lo.isLt
    have hdiv : (hi.val * 2 ^ d + lo.val) / 2 ^ d = hi.val :=
      mul_pow_add_div_eq hi.val lo.val (2 ^ d) lo.isLt
    have hfin : (⟨(hi.val * 2 ^ d + lo.val) / 2 ^ d, by rw [hdiv]; exact hi.isLt⟩ :
        Fin (2 ^ a)) = hi := Fin.ext hdiv
    rw [hsz, hmod, hfin, hdiv, mul_assoc]
  have hsum : ∑ lo : Fin (2 ^ d),
      AdditiveFri.Batch.oracleWeight (Array.ofFn r) (e (hi, lo)).val *
      f ⟨(e (hi, lo)).val / 2 ^ d, by
        have := (e (hi, lo)).isLt
        rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← pow_add, Nat.add_comm, hn]
        exact this⟩ =
      (∑ lo : Fin (2 ^ d), AdditiveFri.Batch.oracleWeight (Array.ofFn rLo) lo.val) *
        (AdditiveFri.Batch.oracleWeight (Array.ofFn rHi) hi.val * f hi) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun lo _ => ?_
    have hev : (e (hi, lo)).val = hi.val * 2 ^ d + lo.val := by
      change lo.val + 2 ^ d * hi.val = hi.val * 2 ^ d + lo.val; ring
    simpa [hev] using hterm lo
  rw [hsum, sum_oracleWeight_eq_one, one_mul]

/-! ### Multi-oracle array agreement and virtual interleaved array -/

/-- Pointwise agreement between the multi-oracle bundle data `(data, w)` and the explicit
Rust-layout arrays `(codewords, folds)` on the Gao–Mateer evaluation domains. -/
structure MultiOracleAgreesWithArrays (config : AdditiveFri.Batch.Config)
    (codewords folds : Array (Array Ghash))
    (data : (multiOracleBundle Ghash (toLiftedSchedule config)).Data)
    (w : Fin (config.foldArities.length + 1) → Ghash → Ghash) : Prop where
  /-- Each local committed oracle `i` agrees with `codewords[i]` on `S⁽Δᵢ⁾`. -/
  input_eq : ∀ (i : Fin (toLiftedSchedule config).oracles.length)
      (j : Fin (2 ^ (config.toFri.logLength - (toLiftedSchedule config).oracles[i].logLift)))
      (v : Fin (2 ^ (toLiftedSchedule config).oracles[i].logBatchSize)),
      data i (gaoMateerPoint
          (config.toFri.logLength - (toLiftedSchedule config).oracles[i].logLift) j.val) v =
        (codewords.getD i.val #[]).getD
          (j.val * 2 ^ (toLiftedSchedule config).oracles[i].logBatchSize + v.val) 0
  /-- Each committed folded oracle `b` agrees with `folds[b]` on the shared domain. -/
  fold_eq : ∀ (b : Fin (config.foldArities.length + 1))
      (j : Fin (2 ^ (config.toFri.logLength -
        (toFoldSchedule (suffixFriConfig config)).prefixWidth b.val))),
      w b (gaoMateerPoint (config.toFri.logLength -
          (toFoldSchedule (suffixFriConfig config)).prefixWidth b.val) j.val) =
        (folds.getD b.val #[]).getD j.val 0

/-- Virtual interleaved oracle function recast to
`Fin (2 ^ (suffixFriConfig config).logBatchSize)`. -/
def virtualOracleFn (config : AdditiveFri.Batch.Config) (γ : Option Ghash)
    (data : (multiOracleBundle Ghash (toLiftedSchedule config)).Data) :
    Ghash → Fin (2 ^ (suffixFriConfig config).logBatchSize) → Ghash :=
  fun x lane =>
    virtualInterleavedWord (iteratedQuotient gaoMateerBasisFn) (toLiftedSchedule config) γ data x
      (lane.cast (by
        have h := congrArg FoldSchedule.logBatchSize (toLiftedSchedule_suffixSchedule_eq config)
        exact congrArg (2 ^ ·) h.symm))

/-- Explicit virtual interleaved array matching `virtualOracleFn` on `gaoMateerPoint`. -/
def virtualInterleavedArray (config : AdditiveFri.Batch.Config) (γ : Option Ghash)
    (data : (multiOracleBundle Ghash (toLiftedSchedule config)).Data) : Array Ghash :=
  let fri := suffixFriConfig config
  Array.ofFn fun idx : Fin (2 ^ fri.logInputLength) =>
    virtualOracleFn config γ data
      (gaoMateerPoint fri.logLength (idx.val / 2 ^ fri.logBatchSize))
      ⟨idx.val % 2 ^ fri.logBatchSize, Nat.mod_lt _ (Nat.two_pow_pos _)⟩

/-- Length of `virtualInterleavedArray`. -/
theorem size_virtualInterleavedArray (config : AdditiveFri.Batch.Config) (γ : Option Ghash)
    (data : (multiOracleBundle Ghash (toLiftedSchedule config)).Data) :
    (virtualInterleavedArray config γ data).size = 2 ^ (suffixFriConfig config).logInputLength :=
  Array.size_ofFn

/-- `virtualOracleFn` and `w` agree with `virtualInterleavedArray` and `folds` on
`suffixFriConfig config`. -/
theorem oracleAgrees_virtualInterleavedArray (config : AdditiveFri.Batch.Config)
    (codewords folds : Array (Array Ghash)) (γ : Option Ghash)
    (data : (multiOracleBundle Ghash (toLiftedSchedule config)).Data)
    (w : Fin (config.foldArities.length + 1) → Ghash → Ghash)
    (hAgree : MultiOracleAgreesWithArrays config codewords folds data w) :
    OracleAgreesWithArrays (suffixFriConfig config)
      (virtualInterleavedArray config γ data) folds
      (virtualOracleFn config γ data) w where
  init_eq j lane := by
    let fri := suffixFriConfig config
    have hlt : j.val * 2 ^ fri.logBatchSize + lane.val < 2 ^ fri.logInputLength := by
      rw [AdditiveFri.Config.logInputLength, pow_add]
      calc
        j.val * 2 ^ fri.logBatchSize + lane.val
          < j.val * 2 ^ fri.logBatchSize + 2 ^ fri.logBatchSize := Nat.add_lt_add_left lane.isLt _
        _ = (j.val + 1) * 2 ^ fri.logBatchSize := by ring
        _ ≤ 2 ^ fri.logLength * 2 ^ fri.logBatchSize := Nat.mul_le_mul_right _ j.isLt
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by
      rw [size_virtualInterleavedArray]; exact hlt), Option.getD_some]
    unfold virtualInterleavedArray
    rw [Array.getElem_ofFn]
    have hd := mul_pow_add_div_eq j.val lane.val (2 ^ fri.logBatchSize) lane.isLt
    have hm := mul_pow_add_mod_eq j.val lane.val (2 ^ fri.logBatchSize) lane.isLt
    have hfin : (⟨(j.val * 2 ^ fri.logBatchSize + lane.val) % 2 ^ fri.logBatchSize,
        Nat.mod_lt _ (Nat.two_pow_pos _)⟩ : Fin (2 ^ fri.logBatchSize)) = lane := Fin.ext hm
    dsimp only [fri] at hd hfin ⊢
    rw [hd, hfin]
  fold_eq b j := hAgree.fold_eq b j

/-! ### Exact equality of `AdditiveFri.Batch.firstClaimsM` and `AdditiveFri.initialClaimM` -/

private theorem iteratedQuotient_gaoMateerPoint (n Δ : ℕ) [NeZero (n - Δ)]
    (hΔ : Δ ≤ n) (hDom : n < 128) (k : ℕ) (hk : k < 2 ^ n) :
    iteratedQuotient gaoMateerBasisFn Δ (gaoMateerPoint n k) =
      gaoMateerPoint (n - Δ) (k / 2 ^ Δ) := by
  let v : Fin n → Fin 2 := finFunctionFinEquiv.symm ⟨k, hk⟩
  have hbits : bitsToNat v = k := by
    simp [bitsToNat, v]
  have hsub : Δ + (n - Δ) = n := Nat.add_sub_cancel' hΔ
  let v' : Fin (Δ + (n - Δ)) → Fin 2 := fun j => v (j.cast hsub)
  have hdom' : Δ + (n - Δ) < 128 := by omega
  have hβ : ∀ j < Δ, subspaceVanishing gaoMateerBasisFn j (gaoMateerBasisFn j) ≠ 0 :=
    fun j hj => subspaceVanishing_gaoMateerBasisFn_ne_zero j (by unfold ghashDegree; omega)
  have h0 := domainPoint_gaoMateer_eq (dim := Δ) (invRate := n - Δ) hdom' 0 (by
    have := NeZero.pos (n - Δ); omega) v'
  have hΔ' : Δ < Δ + (n - Δ) := by have := NeZero.pos (n - Δ); omega
  have h1 := domainPoint_gaoMateer_eq (dim := Δ) (invRate := n - Δ) hdom' Δ hΔ' v'
  have hbits' : bitsToNat v' = k := by
    have hcast : ∀ (m₁ m₂ : ℕ) (hm : m₂ = m₁) (u : Fin m₁ → Fin 2),
        bitsToNat (fun j : Fin m₂ => u (j.cast hm)) = bitsToNat u := by
      intro m₁ m₂ hm u; subst hm; rfl
    exact (hcast n (Δ + (n - Δ)) hsub v).trans hbits
  have hdp := iteratedQuotient_domainPoint gaoMateerBasisFn Δ hβ (v := v')
  rw [h0, h1, hbits', Nat.pow_zero, Nat.div_one, Nat.sub_zero, hsub] at hdp
  simpa only [Nat.add_sub_cancel_left] using hdp

private theorem readBlockM_codeword_eq {F : Type} (codewords : Array (Array F))
    (oracle start len : ℕ) (hOr : oracle < codewords.size)
    (hLen : start + len ≤ codewords[oracle].size) :
    let read : ℕ → ℕ → OptionT Id F := fun o idx =>
      OptionT.mk (codewords[o]?.bind (·[idx]?))
    (AdditiveFri.readBlockM read oracle start len).run =
      some (Array.ofFn fun v : Fin len => codewords[oracle][start + v.val]'(by omega)) := by
  intro read
  unfold AdditiveFri.readBlockM
  rw [optionT_id_mapM_run, arrayMapM_option_eq_some_iff]
  refine ⟨by simp, fun i hi1 hi2 => ?_⟩
  simp only [Array.size_range'] at hi1
  simp only [Array.getElem_range', Nat.one_mul, Array.getElem_ofFn, read, OptionT.run_mk,
    Array.getElem?_eq_getElem hOr, Option.bind_some,
    Array.getElem?_eq_getElem (by omega : start + i < codewords[oracle].size)]

private theorem readBlockM_virt_eq {F : Type} (virtInput : Array F)
    (start len : ℕ) (hLen : start + len ≤ virtInput.size) :
    let read : ℕ → ℕ → OptionT Id F := fun round idx =>
      OptionT.mk (if round = 0 then virtInput[idx]? else none)
    (AdditiveFri.readBlockM read 0 start len).run =
      some (Array.ofFn fun v : Fin len => virtInput[start + v.val]'(by omega)) := by
  intro read
  unfold AdditiveFri.readBlockM
  rw [optionT_id_mapM_run, arrayMapM_option_eq_some_iff]
  refine ⟨by simp, fun i hi1 hi2 => ?_⟩
  simp only [Array.size_range'] at hi1
  simp only [Array.getElem_range', Nat.one_mul, Array.getElem_ofFn, read, OptionT.run_mk,
    ↓reduceIte, Array.getElem?_eq_getElem (by omega : start + i < virtInput.size)]

private theorem foldLanes_oracle_unmasked (config : AdditiveFri.Batch.Config)
    (codewords : Array (Array Ghash))
    (gamma : Option Ghash) (hGammaSize : gamma.toArray.size = config.maxEarly)
    (scCh : Array Ghash) (hSc : scCh.size = sumcheckChallengeCount config)
    (i : Fin config.oracles.size) (he0 : config.oracles[i].logEarlyBatchSize = 0)
    (k : ℕ)
    (vals : Fin (2 ^ ((toLiftedSchedule config).oracles[i.val]'(by
      simp [toLiftedSchedule])).logBatchSize) → Ghash)
    (hVals : ∀ v, vals v =
      (codewords.getD i.val #[]).getD
        (config.oracles[i].lowerIndex k * 2 ^ config.oracles[i].logBatchSize + v.val) 0) :
    let cfg := toLiftedSchedule config
    let i' : Fin cfg.oracles.length := ⟨i.val, by simp [cfg]⟩
    let first := (gamma.toArray ++ scCh).extract 0 config.firstChallengeCount
    let batchCh := scCh.extract 0 (suffixFriConfig config).logBatchSize
    let laterFn : Fin config.maxLater → Ghash := fun j =>
      batchCh[config.logOracleCount + j.val]'(by
        simp only [batchCh, Array.size_extract, hSc, sumcheckChallengeCount, xVariableCount,
          suffixFriConfig]
        omega)
    BinaryBasefold.Scheduled.foldLanes config.maxLater laterFn
        (fun lat => readVirtualOracleLane (cfg := cfg) i' gamma lat.val vals) =
      AdditiveFri.foldLanes
        (Array.ofFn fun v : Fin (2 ^ config.oracles[i].logBatchSize) =>
          (codewords.getD i.val #[]).getD
            (config.oracles[i].lowerIndex k * 2 ^ config.oracles[i].logBatchSize + v.val) 0)
        (AdditiveFri.Batch.laneChallenges config config.oracles[i] first) := by
  intro cfg i' first batchCh laterFn
  have hOrEq : cfg.oracles[i'] = toOracleLayout config.oracles[i] := by
    simp [cfg, toLiftedSchedule, i']
  have hlLe : config.oracles[i].logLaterBatchSize ≤ config.maxLater :=
    config.logLaterBatchSize_le_maxLater i
  have hBatchEq : config.oracles[i].logBatchSize = config.oracles[i].logLaterBatchSize := by
    unfold AdditiveFri.Batch.OracleLayout.logBatchSize; omega
  have hFirstSz : first.size = config.firstChallengeCount := by
    simp only [first, Array.size_extract, Array.size_append, hGammaSize, hSc,
      AdditiveFri.Batch.Config.firstChallengeCount, sumcheckChallengeCount, xVariableCount]
    omega
  let localVals : Fin (2 ^ config.oracles[i].logLaterBatchSize) → Ghash := fun v =>
    (codewords.getD i.val #[]).getD
      (config.oracles[i].lowerIndex k * 2 ^ config.oracles[i].logBatchSize + v.val) 0
  have hReadEq : (fun lat : Fin (2 ^ config.maxLater) =>
      readVirtualOracleLane (cfg := cfg) i' gamma lat.val vals) =
      fun lat => localVals ⟨lat.val / 2 ^ (config.maxLater - config.oracles[i].logLaterBatchSize),
        by
          have := lat.isLt
          rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← pow_add, Nat.add_comm,
            Nat.sub_add_cancel hlLe]
          exact this⟩ := by
    funext lat
    have he0' : cfg.oracles[i'].logEarlyBatchSize = 0 := by rw [hOrEq]; exact he0
    have hl' : cfg.oracles[i'].logLaterBatchSize = config.oracles[i].logLaterBatchSize := by
      rw [hOrEq]; rfl
    have hmLat : cfg.maxLater = config.maxLater := toLiftedSchedule_maxLater config
    have hidx_lt : 2 ^ cfg.oracles[i'].logEarlyBatchSize *
        (lat.val / 2 ^ (cfg.maxLater - cfg.oracles[i'].logLaterBatchSize)) <
        2 ^ cfg.oracles[i'].logBatchSize := by
      rw [he0', pow_zero, one_mul, hmLat, hl', hOrEq, toOracleLayout, OracleLayout.logBatchSize,
        he0, zero_add]
      have := lat.isLt
      rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← pow_add, Nat.add_comm,
        Nat.sub_add_cancel hlLe]
      exact this
    have hcase : ∀ (g : Option Ghash),
        readVirtualOracleLane (cfg := cfg) i' g lat.val vals =
        vals ⟨2 ^ cfg.oracles[i'].logEarlyBatchSize *
          (lat.val / 2 ^ (cfg.maxLater - cfg.oracles[i'].logLaterBatchSize)), hidx_lt⟩ := by
      intro g
      unfold readVirtualOracleLane
      dsimp only
      split
      · rename_i _ _ h1; exact absurd (he0'.symm.trans h1) (by decide)
      · exact dite_eq_left hidx_lt
    rw [hcase gamma, hVals]
    simp only [localVals, he0', pow_zero, one_mul, hmLat, hl']
  rw [hReadEq, foldLanes_div_two_pow config.maxLater config.oracles[i].logLaterBatchSize hlLe,
    scheduled_foldLanes_eq_additiveFri]
  have hLaneCh : AdditiveFri.Batch.laneChallenges config config.oracles[i] first =
      Array.ofFn (fun j : Fin config.oracles[i].logLaterBatchSize =>
        laterFn ⟨config.maxLater - config.oracles[i].logLaterBatchSize + j.val, by omega⟩) := by
    unfold AdditiveFri.Batch.laneChallenges
    rw [he0, Nat.sub_zero, array_extract_self_empty, Array.empty_append]
    apply Array.ext
    · simp only [Array.size_extract, hFirstSz, AdditiveFri.Batch.Config.firstChallengeCount,
        Array.size_ofFn]
      omega
    · intro j h1 h2
      simp only [Array.size_ofFn] at h2
      simp only [Array.getElem_extract, first, Array.getElem_ofFn, laterFn, batchCh, Nat.zero_add,
        AdditiveFri.Batch.Config.firstChallengeCount]
      have hj : gamma.toArray.size ≤ config.maxEarly + config.logOracleCount + config.maxLater -
          config.oracles[i].logLaterBatchSize + j := by omega
      rw [Array.getElem_append_right hj]
      congr 1; omega
  rw [hLaneCh]
  congr 1
  apply Array.ext
  · simp only [Array.size_ofFn]
    exact congrArg (2 ^ ·) hBatchEq.symm
  · intro j h1 h2
    simp only [Array.getElem_ofFn, localVals]

private theorem foldLanes_oracle_masked (config : AdditiveFri.Batch.Config)
    (codewords : Array (Array Ghash))
    (g : Ghash) (hMaxE : config.maxEarly = 1)
    (scCh : Array Ghash) (hSc : scCh.size = sumcheckChallengeCount config)
    (i : Fin config.oracles.size)
    (he1 : config.oracles[i].logEarlyBatchSize = 1)
    (hl0 : config.oracles[i].logLaterBatchSize = 0)
    (k : ℕ)
    (vals : Fin (2 ^ ((toLiftedSchedule config).oracles[i.val]'(by
      simp [toLiftedSchedule])).logBatchSize) → Ghash)
    (hVals : ∀ v, vals v =
      (codewords.getD i.val #[]).getD
        (config.oracles[i].lowerIndex k * 2 ^ config.oracles[i].logBatchSize + v.val) 0) :
    let cfg := toLiftedSchedule config
    let i' : Fin cfg.oracles.length := ⟨i.val, by simp [cfg]⟩
    let first := ((some g).toArray ++ scCh).extract 0 config.firstChallengeCount
    let batchCh := scCh.extract 0 (suffixFriConfig config).logBatchSize
    let laterFn : Fin config.maxLater → Ghash := fun j =>
      batchCh[config.logOracleCount + j.val]'(by
        simp only [batchCh, Array.size_extract, hSc, sumcheckChallengeCount, xVariableCount,
          suffixFriConfig]
        omega)
    BinaryBasefold.Scheduled.foldLanes config.maxLater laterFn
        (fun lat => readVirtualOracleLane (cfg := cfg) i' (some g) lat.val vals) =
      AdditiveFri.foldLanes
        (Array.ofFn fun v : Fin (2 ^ config.oracles[i].logBatchSize) =>
          (codewords.getD i.val #[]).getD
            (config.oracles[i].lowerIndex k * 2 ^ config.oracles[i].logBatchSize + v.val) 0)
        (AdditiveFri.Batch.laneChallenges config config.oracles[i] first) := by
  intro cfg i' first batchCh laterFn
  have hOrEq : cfg.oracles[i'] = toOracleLayout config.oracles[i] := by
    simp [cfg, toLiftedSchedule, i']
  have hBatchEq : config.oracles[i].logBatchSize = 1 := by
    unfold AdditiveFri.Batch.OracleLayout.logBatchSize; omega
  have hFirstSz : first.size = config.firstChallengeCount := by
    simp only [first, Array.size_extract, Array.size_append, Option.toArray_some,
      Array.size_singleton, hMaxE, hSc, AdditiveFri.Batch.Config.firstChallengeCount,
      sumcheckChallengeCount, xVariableCount]
    omega
  let c0 := (codewords.getD i.val #[]).getD
    (config.oracles[i].lowerIndex k * 2 ^ config.oracles[i].logBatchSize + 0) 0
  let c1 := (codewords.getD i.val #[]).getD
    (config.oracles[i].lowerIndex k * 2 ^ config.oracles[i].logBatchSize + 1) 0
  have hReadEq : (fun lat : Fin (2 ^ config.maxLater) =>
      readVirtualOracleLane (cfg := cfg) i' (some g) lat.val vals) =
      fun _ => (1 - g) * c0 + g * c1 := by
    funext lat
    unfold readVirtualOracleLane
    dsimp only
    have he1' : cfg.oracles[i'].logEarlyBatchSize = 1 := by rw [hOrEq]; exact he1
    have hl0' : cfg.oracles[i'].logLaterBatchSize = 0 := by rw [hOrEq]; exact hl0
    have hmLat : cfg.maxLater = config.maxLater := toLiftedSchedule_maxLater config
    have hdiv0 : lat.val / 2 ^ (cfg.maxLater - cfg.oracles[i'].logLaterBatchSize) = 0 := by
      rw [hmLat, hl0', Nat.sub_zero]
      exact Nat.div_eq_of_lt lat.isLt
    have hb1 : cfg.oracles[i'].logBatchSize = 1 := by
      unfold OracleLayout.logBatchSize; omega
    split
    · rename_i g' hg' _
      cases hg'
      rw [hdiv0, Nat.mul_zero, dite_eq_left (by rw [hb1]; omega),
        dite_eq_left (by rw [hb1]; omega), hVals, hVals]
    · rename_i hne; exact absurd he1' (hne g rfl)
  rw [hReadEq, foldLanes_eq_sum_oracleWeight, ← Finset.sum_mul, sum_oracleWeight_eq_one, one_mul]
  have hLaneCh : AdditiveFri.Batch.laneChallenges config config.oracles[i] first = #[g] := by
    unfold AdditiveFri.Batch.laneChallenges
    rw [he1, hl0, hMaxE, Nat.sub_self, Nat.sub_zero, array_extract_self_empty, Array.append_empty]
    apply Array.ext
    · simp only [Array.size_extract, hFirstSz, AdditiveFri.Batch.Config.firstChallengeCount,
        hMaxE, Array.size_singleton]
      omega
    · intro j h1 h2
      have hj0 : j = 0 := by simp at h2; omega
      subst hj0
      simp only [Array.getElem_extract, first, Nat.zero_add, Option.toArray_some,
        Array.getElem_append_left (by simp : 0 < #[g].size), Array.getElem_singleton]
  rw [hLaneCh]
  have hArr2 : (Array.ofFn fun v : Fin (2 ^ config.oracles[i].logBatchSize) =>
      (codewords.getD i.val #[]).getD
        (config.oracles[i].lowerIndex k * 2 ^ config.oracles[i].logBatchSize + v.val) 0) =
      #[c0, c1] := by
    apply Array.ext
    · simp only [Array.size_ofFn, List.size_toArray, List.length_cons, List.length_nil]
      exact (congrArg (2 ^ ·) hBatchEq).trans (by decide)
    · intro j h1 h2
      have hj : j < 2 := by simpa using h2
      match j with
      | 0 => simp only [Array.getElem_ofFn, c0]; rfl
      | 1 => simp only [Array.getElem_ofFn, c1]; rfl
  rw [hArr2]
  have hFold1 := scheduled_foldLanes_eq_additiveFri (b := 1) (fun _ => g)
    (fun u : Fin (2 ^ 1) => if u.val = 0 then c0 else c1)
  have hA1 : (Array.ofFn fun _ : Fin 1 => g) = #[g] := by
    apply Array.ext
    · simp
    · intro j h1 h2; simp
  have hA2 : (Array.ofFn fun u : Fin (2 ^ 1) => if u.val = 0 then c0 else c1) = #[c0, c1] := by
    apply Array.ext
    · simp
    · intro j h1 h2
      match j with
      | 0 => simp
      | 1 => simp
  rw [hA1, hA2] at hFold1
  rw [← hFold1]
  simp only [BinaryBasefold.Scheduled.foldLanes, Fin.val_zero, ↓reduceIte, Nat.mul_zero,
    Nat.zero_add]
  have hne1 : (1 : ℕ) ≠ 0 := Nat.one_ne_zero
  simp only [hne1, ↓reduceIte]

private theorem sum_trunc_oracles {N M : ℕ} (hNM : N ≤ M) (f : Fin M → Ghash)
    (hf : ∀ idx : Fin M, N ≤ idx.val → f idx = 0) :
    ∑ idx : Fin M, f idx = ∑ i : Fin N, f ⟨i.val, lt_of_lt_of_le i.isLt hNM⟩ := by
  rw [← Finset.sum_subset (s₁ := Finset.univ.image (fun i : Fin N =>
      (⟨i.val, lt_of_lt_of_le i.isLt hNM⟩ : Fin M))) (Finset.subset_univ _)]
  · rw [Finset.sum_image]
    intro a _ b _ hab
    exact Fin.ext (by simpa using congrArg Fin.val hab)
  · intro x _ hx
    apply hf x
    by_contra hlt
    exact hx (Finset.mem_image.mpr ⟨⟨x.val, Nat.lt_of_not_le hlt⟩, Finset.mem_univ _, rfl⟩)

private theorem foldLanes_virt_eq_sum_batch (config : AdditiveFri.Batch.Config)
    [NeZero config.logInvRate]
    (hProfile : hasOpeningProfile config = true) (hDom : FitsGhash config.toFri.logLength)
    (codewords folds : Array (Array Ghash))
    (data : (multiOracleBundle Ghash (toLiftedSchedule config)).Data)
    (w : Fin (config.foldArities.length + 1) → Ghash → Ghash)
    (hAgree : MultiOracleAgreesWithArrays config codewords folds data w)
    (gamma : Option Ghash) (hGamma : gamma.isSome = (config.maxEarly == 1))
    (scCh : Array Ghash) (hSc : scCh.size = sumcheckChallengeCount config)
    (k : ℕ) (hk : k < 2 ^ config.toFri.logLength) :
    let fri := suffixFriConfig config
    let first := (gamma.toArray ++ scCh).extract 0 config.firstChallengeCount
    let outer := AdditiveFri.Batch.oracleWindow config first
    let batchCh := scCh.extract 0 fri.logBatchSize
    let virtBlock := Array.ofFn fun u : Fin (2 ^ fri.logBatchSize) =>
      (virtualInterleavedArray config gamma data)[k * 2 ^ fri.logBatchSize + u.val]'(by
        rw [size_virtualInterleavedArray, AdditiveFri.Config.logInputLength, pow_add]
        calc
          k * 2 ^ fri.logBatchSize + u.val < k * 2 ^ fri.logBatchSize + 2 ^ fri.logBatchSize :=
            Nat.add_lt_add_left u.isLt _
          _ = (k + 1) * 2 ^ fri.logBatchSize := by ring
          _ ≤ 2 ^ fri.logLength * 2 ^ fri.logBatchSize := Nat.mul_le_mul_right _ hk)
    AdditiveFri.foldLanes virtBlock batchCh =
      ∑ i : Fin config.oracles.size,
        AdditiveFri.Batch.oracleWeight outer i.val *
          AdditiveFri.foldLanes
            (Array.ofFn fun v : Fin (2 ^ config.oracles[i].logBatchSize) =>
              (codewords.getD i.val #[]).getD
                (config.oracles[i].lowerIndex k * 2 ^ config.oracles[i].logBatchSize + v.val) 0)
            (AdditiveFri.Batch.laneChallenges config config.oracles[i] first) := by
  intro fri first outer batchCh virtBlock
  have hValid : config.isValid = true := by
    simp only [hasOpeningProfile, Bool.and_eq_true] at hProfile; exact hProfile.1.1
  have hGammaSize : gamma.toArray.size = config.maxEarly := by
    have hle := opening_profile_maxEarly_le config hProfile
    cases gamma with
    | none =>
      simp only [Option.isSome_none, Bool.false_eq, beq_eq_false_iff_ne] at hGamma; simp; omega
    | some _ =>
      have h1 : config.maxEarly = 1 := beq_iff_eq.mp hGamma.symm
      simp [h1]
  have hBatchSz : batchCh.size = fri.logBatchSize := by
    simp only [batchCh, Array.size_extract, hSc, sumcheckChallengeCount, xVariableCount, fri,
      suffixFriConfig]
    omega
  have hFirstSz : first.size = config.firstChallengeCount := by
    simp only [first, Array.size_extract, Array.size_append, hGammaSize, hSc,
      AdditiveFri.Batch.Config.firstChallengeCount, sumcheckChallengeCount, xVariableCount]
    omega
  let batchFn : Fin fri.logBatchSize → Ghash := fun j => batchCh[j.val]'(by omega)
  have hBatchArr : Array.ofFn batchFn = batchCh := by
    apply Array.ext
    · simp [hBatchSz]
    · intro j h1 h2; simp [batchFn]
  have hVirtBlockEq : ∀ u : Fin (2 ^ fri.logBatchSize),
      virtBlock[u.val]'(by simp [virtBlock]) =
        virtualOracleFn config gamma data (gaoMateerPoint fri.logLength k) u := by
    intro u
    dsimp only [virtBlock]
    rw [Array.getElem_ofFn]
    unfold virtualInterleavedArray
    rw [Array.getElem_ofFn]
    have hd := mul_pow_add_div_eq k u.val (2 ^ fri.logBatchSize) u.isLt
    have hm := mul_pow_add_mod_eq k u.val (2 ^ fri.logBatchSize) u.isLt
    have hfin : (⟨(k * 2 ^ fri.logBatchSize + u.val) % 2 ^ fri.logBatchSize,
        Nat.mod_lt _ (Nat.two_pow_pos _)⟩ : Fin (2 ^ fri.logBatchSize)) = u := Fin.ext hm
    dsimp only [fri] at hd hfin ⊢
    rw [hd, hfin]
  rw [← hBatchArr]
  have hSchEq := scheduled_foldLanes_eq_additiveFri batchFn
    (virtualOracleFn config gamma data (gaoMateerPoint fri.logLength k))
  have hBlockArr : (Array.ofFn fun u : Fin (2 ^ fri.logBatchSize) =>
      virtualOracleFn config gamma data (gaoMateerPoint fri.logLength k) u) = virtBlock := by
    apply Array.ext
    · simp [virtBlock]
    · intro j h1 h2
      rw [Array.getElem_ofFn]
      exact (hVirtBlockEq ⟨j, by simpa using h1⟩).symm
  rw [hBlockArr] at hSchEq
  rw [← hSchEq, foldLanes_eq_sum_oracleWeight]
  let nOr := config.logOracleCount
  let mLat := config.maxLater
  have hFriBatch : fri.logBatchSize = nOr + mLat := rfl
  let outerFn : Fin nOr → Ghash := fun j => batchFn ⟨j.val, by omega⟩
  let laterFn : Fin mLat → Ghash := fun j => batchFn ⟨nOr + j.val, by omega⟩
  have hOuterEq : Array.ofFn outerFn = outer := by
    apply Array.ext
    · simp only [Array.size_ofFn, outer, AdditiveFri.Batch.oracleWindow, Array.size_extract,
        hFirstSz, AdditiveFri.Batch.Config.firstChallengeCount, nOr]; omega
    · intro j _ _
      simp only [Array.getElem_ofFn, outerFn, batchFn, batchCh, outer,
        AdditiveFri.Batch.oracleWindow, first, Array.getElem_extract, Nat.zero_add]
      rw [Array.getElem_append_right (by omega : gamma.toArray.size ≤ config.maxEarly + j)]
      congr 1; omega
  have hBatchSplit : Array.ofFn batchFn = Array.ofFn outerFn ++ Array.ofFn laterFn := by
    apply Array.ext
    · simp [hFriBatch]
    · intro j _ _
      by_cases hj : j < nOr
      · rw [Array.getElem_append_left (by simpa using hj)]; simp [outerFn]
      · rw [Array.getElem_append_right (by simp; omega)]
        simp only [Array.getElem_ofFn, Array.size_ofFn, laterFn]
        congr 1; apply Fin.ext; dsimp only; omega
  have heq : 2 ^ fri.logBatchSize = 2 ^ mLat * 2 ^ nOr := by
    rw [hFriBatch, ← pow_add, Nat.add_comm]
  let e : Fin (2 ^ mLat) × Fin (2 ^ nOr) ≃ Fin (2 ^ fri.logBatchSize) :=
    finProdFinEquiv.trans (finCongr heq.symm)
  rw [← Fintype.sum_equiv e _ _ (fun _ => rfl), Fintype.sum_prod_type_right,
    sum_trunc_oracles config.oracle_count_le_pow]
  · refine Finset.sum_congr rfl fun i _ => ?_
    let cfg := toLiftedSchedule config
    let i' : Fin cfg.oracles.length := ⟨i.val, by simp [cfg]⟩
    have hOrEq : cfg.oracles[i'] = toOracleLayout config.oracles[i] := by
      simp [cfg, toLiftedSchedule, i']
    have hLiftLe : config.oracles[i].logLift ≤ config.logDimension := by
      have h := (cfg.opening_profile_oracle (toLiftedSchedule_hasOpeningProfile hProfile) i').1
      rw [toLiftedSchedule_logDimension hValid, hOrEq] at h; exact h
    have hLiftLeLen : config.oracles[i].logLift ≤ config.toFri.logLength := by
      change config.oracles[i].logLift ≤ config.logDimension + config.logInvRate; omega
    have hNeZ : NeZero (config.toFri.logLength - config.oracles[i].logLift) := ⟨by
      have := NeZero.pos config.logInvRate
      change config.logDimension + config.logInvRate - config.oracles[i].logLift ≠ 0; omega⟩
    have hDomPt : iteratedQuotient gaoMateerBasisFn cfg.oracles[i'].logLift
        (gaoMateerPoint fri.logLength k) =
        gaoMateerPoint (config.toFri.logLength - cfg.oracles[i'].logLift)
          (config.oracles[i].lowerIndex k) := by
      rw [hOrEq]
      exact iteratedQuotient_gaoMateerPoint config.toFri.logLength config.oracles[i].logLift
        hLiftLeLen hDom k hk
    have hDataEq : ∀ v : Fin (2 ^ cfg.oracles[i'].logBatchSize),
        data i' (iteratedQuotient gaoMateerBasisFn cfg.oracles[i'].logLift
          (gaoMateerPoint fri.logLength k)) v =
        (codewords.getD i.val #[]).getD
          (config.oracles[i].lowerIndex k * 2 ^ config.oracles[i].logBatchSize + v.val) 0 := by
      intro v; rw [hDomPt]
      have hlt : config.oracles[i].lowerIndex k <
          2 ^ (config.toFri.logLength - cfg.oracles[i'].logLift) := by
        rw [hOrEq]; exact config.oracles[i].lowerIndex_lt hLiftLeLen hk
      rw [hAgree.input_eq i' ⟨config.oracles[i].lowerIndex k, hlt⟩ v]; congr 2
      have hb : cfg.oracles[i'].logBatchSize = config.oracles[i].logBatchSize := by
        rw [hOrEq]; rfl
      exact congrArg (config.oracles[i].lowerIndex k * 2 ^ ·) hb
    have hPull : ∑ lat : Fin (2 ^ mLat),
        AdditiveFri.Batch.oracleWeight (Array.ofFn batchFn)
          (e (lat, ⟨i.val, lt_of_lt_of_le i.isLt config.oracle_count_le_pow⟩)).val *
        virtualOracleFn config gamma data (gaoMateerPoint fri.logLength k)
          (e (lat, ⟨i.val, lt_of_lt_of_le i.isLt config.oracle_count_le_pow⟩)) =
        AdditiveFri.Batch.oracleWeight outer i.val *
          BinaryBasefold.Scheduled.foldLanes mLat laterFn fun lat =>
            readVirtualOracleLane (cfg := cfg) i' gamma lat.val
              (data i' (iteratedQuotient gaoMateerBasisFn cfg.oracles[i'].logLift
                (gaoMateerPoint fri.logLength k))) := by
      rw [foldLanes_eq_sum_oracleWeight, Finset.mul_sum]
      refine Finset.sum_congr rfl fun lat _ => ?_
      have hiLt := lt_of_lt_of_le i.isLt config.oracle_count_le_pow
      have hIdx : (e (lat, ⟨i.val, hiLt⟩)).val = lat.val * 2 ^ nOr + i.val := by
        change i.val + 2 ^ nOr * lat.val = lat.val * 2 ^ nOr + i.val; ring
      have hMod := mul_pow_add_mod_eq lat.val i.val (2 ^ nOr) hiLt
      have hDiv := mul_pow_add_div_eq lat.val i.val (2 ^ nOr) hiLt
      have hW : AdditiveFri.Batch.oracleWeight (Array.ofFn batchFn) (lat.val * 2 ^ nOr + i.val) =
          AdditiveFri.Batch.oracleWeight outer i.val *
            AdditiveFri.Batch.oracleWeight (Array.ofFn laterFn) lat.val := by
        rw [hBatchSplit, oracleWeight_append, Array.size_ofFn, hMod, hDiv, hOuterEq]
      have hVirtVal : virtualOracleFn config gamma data (gaoMateerPoint fri.logLength k)
          (e (lat, ⟨i.val, hiLt⟩)) =
          readVirtualOracleLane (cfg := cfg) i' gamma lat.val
            (data i' (iteratedQuotient gaoMateerBasisFn cfg.oracles[i'].logLift
              (gaoMateerPoint fri.logLength k))) := by
        unfold virtualOracleFn virtualInterleavedWord; dsimp only
        rw [Fin.val_cast, hIdx, toLiftedSchedule_logOracleCount, hMod, hDiv, dite_eq_left i'.isLt]
      rw [hIdx, hW, hVirtVal, mul_assoc]
    rw [hPull]
    congr 1
    rcases opening_profile_layout config hProfile i with ⟨he0, _⟩ | ⟨he1, hl0⟩
    · exact foldLanes_oracle_unmasked config codewords gamma hGammaSize scCh hSc i he0 k _ hDataEq
    · have hMaxE : config.maxEarly = 1 := by
        have h1 := config.logEarlyBatchSize_le_maxEarly i
        have h2 := opening_profile_maxEarly_le config hProfile
        omega
      obtain ⟨g, rfl⟩ : ∃ g, gamma = some g :=
        Option.isSome_iff_exists.mp (by rw [hGamma, hMaxE]; rfl)
      exact foldLanes_oracle_masked config codewords g hMaxE scCh hSc i he1 hl0 k _ hDataEq
  · intro idx hge
    refine Finset.sum_eq_zero fun lat _ => ?_
    have hIdx : (e (lat, idx)).val = lat.val * 2 ^ nOr + idx.val := by
      change idx.val + 2 ^ nOr * lat.val = lat.val * 2 ^ nOr + idx.val; ring
    have hZero : virtualOracleFn config gamma data (gaoMateerPoint fri.logLength k)
        (e (lat, idx)) = 0 := by
      simp only [virtualOracleFn, virtualInterleavedWord, Fin.val_cast, hIdx,
        toLiftedSchedule_logOracleCount, toLiftedSchedule_numOracles]
      have hMod : (lat.val * 2 ^ nOr + idx.val) % 2 ^ nOr = idx.val :=
        mul_pow_add_mod_eq lat.val idx.val (2 ^ nOr) idx.isLt
      exact dite_eq_right (by rw [hMod]; exact Nat.not_lt.mpr hge)
    rw [hZero, mul_zero]

private theorem addOracleClaimsM_step {F : Type} [CommRing F]
    (config : AdditiveFri.Batch.Config) (codewords : Array (Array F))
    (hSizes : AdditiveFri.Batch.inputSizesMatch config codewords = true)
    (hValid : config.isValid = true)
    (challenges outer : Array F) (i : Fin config.oracles.size)
    (queries : Array ℕ) (hq : ∀ k ∈ queries, k < 2 ^ config.toFri.logLength)
    (acc : Fin queries.size → F) :
    let read : ℕ → ℕ → OptionT Id F := fun o idx =>
      OptionT.mk (codewords[o]?.bind (·[idx]?))
    (AdditiveFri.Batch.addOracleClaimsM config read challenges outer (config.oracles[i], i.val)
        (Array.ofFn fun m : Fin queries.size => (queries[m], acc m))).run =
      some (Array.ofFn fun m : Fin queries.size =>
        (queries[m], acc m +
          AdditiveFri.Batch.oracleWeight outer i.val *
            AdditiveFri.foldLanes
              (Array.ofFn fun v : Fin (2 ^ config.oracles[i].logBatchSize) =>
                (codewords.getD i.val #[]).getD
                  (config.oracles[i].lowerIndex queries[m] *
                    2 ^ config.oracles[i].logBatchSize + v.val) 0)
              (AdditiveFri.Batch.laneChallenges config config.oracles[i] challenges))) := by
  intro read
  have hSz : codewords.size = config.oracles.size := by
    simp only [AdditiveFri.Batch.inputSizesMatch, Bool.and_eq_true, beq_iff_eq] at hSizes
    exact hSizes.1
  have hWordSz : (codewords[i.val]'(by omega)).size = config.inputLength config.oracles[i] := by
    simp only [AdditiveFri.Batch.inputSizesMatch, Bool.and_eq_true, beq_iff_eq] at hSizes
    have hAll := Array.all_eq_true_iff_forall_mem.mp hSizes.2
    have hMem : (codewords[i.val]'(by omega), config.oracles[i.val]) ∈
        codewords.zip config.oracles := by
      rw [Array.mem_iff_getElem]
      refine ⟨i.val, by simp [hSz], ?_⟩
      simp
    simpa [beq_iff_eq] using hAll _ hMem
  have hLift : config.oracles[i].logLift ≤ config.toFri.logLength := by
    simp only [AdditiveFri.Batch.Config.isValid, Bool.and_eq_true] at hValid
    have h := Array.all_eq_true_iff_forall_mem.mp hValid.2 _ (Array.getElem_mem i.isLt)
    simp only [decide_eq_true_eq] at h
    have h1 : config.oracles[i].logLift ≤ config.logDimension := h
    change config.oracles[i].logLift ≤ config.logDimension + config.logInvRate
    omega
  unfold AdditiveFri.Batch.addOracleClaimsM
  rw [optionT_id_mapM_run, arrayMapM_option_eq_some_iff]
  refine ⟨by simp, fun m h1 h2 => ?_⟩
  simp only [Array.size_ofFn] at h1
  simp only [Array.getElem_ofFn]
  rw [optionT_id_bind_run]
  have hkm : queries[m] < 2 ^ config.toFri.logLength := hq _ (Array.getElem_mem h1)
  have hBound : config.oracles[i].lowerIndex queries[m] * 2 ^ config.oracles[i].logBatchSize +
      2 ^ config.oracles[i].logBatchSize ≤ (codewords[i.val]'(by omega)).size := by
    rw [hWordSz, AdditiveFri.Batch.Config.inputLength, pow_add]
    have hlt := config.oracles[i].lowerIndex_lt hLift hkm
    calc
      _ = (config.oracles[i].lowerIndex queries[m] + 1) * 2 ^ config.oracles[i].logBatchSize := by
        ring
      _ ≤ _ := Nat.mul_le_mul_right _ hlt
  have hRB := readBlockM_codeword_eq codewords i.val
    (config.oracles[i].lowerIndex queries[m] * 2 ^ config.oracles[i].logBatchSize)
    (2 ^ config.oracles[i].logBatchSize) (by omega) hBound
  change Option.bind (AdditiveFri.readBlockM read i.val
      (config.oracles[i].lowerIndex queries[m] * 2 ^ config.oracles[i].logBatchSize)
      (2 ^ config.oracles[i].logBatchSize)).run _ = _
  rw [hRB, Option.bind_some]
  have hArr :
      (Array.ofFn fun v : Fin (2 ^ config.oracles[i].logBatchSize) =>
        (codewords[i.val]'(by omega))[config.oracles[i].lowerIndex queries[m] *
          2 ^ config.oracles[i].logBatchSize + v.val]'(by omega)) =
      Array.ofFn fun v : Fin (2 ^ config.oracles[i].logBatchSize) =>
        (codewords.getD i.val #[]).getD
          (config.oracles[i].lowerIndex queries[m] * 2 ^ config.oracles[i].logBatchSize + v.val)
          0 := by
    apply Array.ext
    · simp
    · intro v hv1 hv2
      simp only [Array.size_ofFn] at hv1
      simp only [Array.getElem_ofFn, Array.getD_eq_getD_getElem?,
        Array.getElem?_eq_getElem (by omega : i.val < codewords.size), Option.getD_some,
        Array.getElem?_eq_getElem (by omega :
          config.oracles[i].lowerIndex queries[m] * 2 ^ config.oracles[i].logBatchSize + v <
            (codewords[i.val]'(by omega)).size)]
  change some (_, _) = some (_, _)
  rw [hArr]
  simp only [Fin.getElem_fin]

private theorem forIn_yield_append {α β : Type} (l₁ l₂ : List α) (init : β)
    (step : α → β → OptionT Id β) :
    forIn (l₁ ++ l₂) init (fun e c => step e c >>= fun c' => pure (ForInStep.yield c')) =
      (forIn l₁ init (fun e c => step e c >>= fun c' => pure (ForInStep.yield c'))) >>=
        fun mid => forIn l₂ mid (fun e c => step e c >>= fun c' => pure (ForInStep.yield c')) := by
  induction l₁ generalizing init with
  | nil => simp
  | cons x xs ih =>
    simp only [List.cons_append, List.forIn_cons, bind_assoc, LawfulMonad.pure_bind]
    congr 1; funext c'; exact ih c'

private theorem firstClaimsM_eq_initialClaimM (config : AdditiveFri.Batch.Config)
    [NeZero config.logInvRate]
    (hProfile : hasOpeningProfile config = true) (hDom : FitsGhash config.toFri.logLength)
    (codewords folds : Array (Array Ghash))
    (hSizes : AdditiveFri.Batch.inputSizesMatch config codewords = true)
    (data : (multiOracleBundle Ghash (toLiftedSchedule config)).Data)
    (w : Fin (config.foldArities.length + 1) → Ghash → Ghash)
    (hAgree : MultiOracleAgreesWithArrays config codewords folds data w)
    (gamma : Option Ghash) (hGamma : gamma.isSome = (config.maxEarly == 1))
    (scCh : Array Ghash) (hSc : scCh.size = sumcheckChallengeCount config)
    (queries : Array ℕ) (hq : ∀ k ∈ queries, k < 2 ^ config.toFri.logLength) :
    let fri := suffixFriConfig config
    let readIn : ℕ → ℕ → OptionT Id Ghash := fun o idx =>
      OptionT.mk (codewords[o]?.bind (·[idx]?))
    let readVirt : ℕ → ℕ → OptionT Id Ghash := fun round idx =>
      OptionT.mk (if round = 0 then (virtualInterleavedArray config gamma data)[idx]? else none)
    (AdditiveFri.Batch.firstClaimsM config readIn
        ((gamma.toArray ++ scCh).extract 0 config.firstChallengeCount) queries).run =
      (queries.mapM (AdditiveFri.initialClaimM readVirt fri.logLength
        (scCh.extract 0 fri.logBatchSize))).run := by
  intro fri readIn readVirt
  have hValid : config.isValid = true := by
    simp only [hasOpeningProfile, Bool.and_eq_true] at hProfile; exact hProfile.1.1
  have hGammaSize : gamma.toArray.size = config.maxEarly := by
    have hle := opening_profile_maxEarly_le config hProfile
    cases gamma with
    | none =>
      simp only [Option.isSome_none, Bool.false_eq, beq_eq_false_iff_ne] at hGamma; simp; omega
    | some _ =>
      have h1 : config.maxEarly = 1 := beq_iff_eq.mp hGamma.symm
      simp [h1]
  have hFirstSz : ((gamma.toArray ++ scCh).extract 0 config.firstChallengeCount).size =
      config.firstChallengeCount := by
    simp only [Array.size_extract, Array.size_append, hGammaSize, hSc,
      AdditiveFri.Batch.Config.firstChallengeCount, sumcheckChallengeCount, xVariableCount]
    omega
  have hBatchSz : (scCh.extract 0 fri.logBatchSize).size = fri.logBatchSize := by
    simp only [Array.size_extract, hSc, sumcheckChallengeCount, xVariableCount, fri,
      suffixFriConfig]
    omega
  have hQAll : queries.all (· < 2 ^ config.toFri.logLength) = true := by
    rw [Array.all_eq_true_iff_forall_mem]
    intro k hk; exact decide_eq_true (hq k hk)
  let first := (gamma.toArray ++ scCh).extract 0 config.firstChallengeCount
  let outer := AdditiveFri.Batch.oracleWindow config first
  have hRHS : (queries.mapM (AdditiveFri.initialClaimM readVirt fri.logLength
        (scCh.extract 0 fri.logBatchSize))).run =
      some (Array.ofFn fun m : Fin queries.size =>
        (queries[m],
          ∑ i : Fin config.oracles.size,
            AdditiveFri.Batch.oracleWeight outer i.val *
              AdditiveFri.foldLanes
                (Array.ofFn fun v : Fin (2 ^ config.oracles[i].logBatchSize) =>
                  (codewords.getD i.val #[]).getD
                    (config.oracles[i].lowerIndex queries[m] *
                      2 ^ config.oracles[i].logBatchSize + v.val) 0)
                (AdditiveFri.Batch.laneChallenges config config.oracles[i] first))) := by
    rw [optionT_id_mapM_run, arrayMapM_option_eq_some_iff]
    refine ⟨by simp, fun m h1 h2 => ?_⟩
    unfold AdditiveFri.initialClaimM
    have hkm : queries[m] < 2 ^ fri.logLength := hq _ (Array.getElem_mem h1)
    have hge : ¬ queries[m] ≥ 2 ^ fri.logLength := Nat.not_le.mpr hkm
    simp only [hge, ↓reduceIte, hBatchSz]
    rw [optionT_id_bind_run]
    have hBound : queries[m] * 2 ^ fri.logBatchSize + 2 ^ fri.logBatchSize ≤
        (virtualInterleavedArray config gamma data).size := by
      rw [size_virtualInterleavedArray, AdditiveFri.Config.logInputLength, pow_add]
      calc _ = (queries[m] + 1) * 2 ^ fri.logBatchSize := by ring
        _ ≤ _ := Nat.mul_le_mul_right _ hkm
    rw [readBlockM_virt_eq (virtualInterleavedArray config gamma data) _ _ hBound,
      Option.bind_some]
    change some (_, _) = some _
    rw [Option.some.injEq, Array.getElem_ofFn, Prod.mk.injEq]
    exact ⟨rfl, foldLanes_virt_eq_sum_batch config hProfile hDom codewords folds data w hAgree
      gamma hGamma scCh hSc queries[m] hkm⟩
  rw [hRHS]
  unfold AdditiveFri.Batch.firstClaimsM
  have hGuard : (!config.isValid || first.size != config.firstChallengeCount ||
      !queries.all (· < 2 ^ config.toFri.logLength)) = false := by
    have h1 : first.size = config.firstChallengeCount := hFirstSz
    simp [hValid, h1, hQAll]
  change (if (!config.isValid || first.size != config.firstChallengeCount ||
      !queries.all (· < 2 ^ config.toFri.logLength)) = true then failure else
      (forIn (config.oracles.zipIdx) (queries.map fun i => (i, (0 : Ghash))) fun entry claims =>
        AdditiveFri.Batch.addOracleClaimsM config readIn first outer entry claims >>= fun c =>
          pure (ForInStep.yield c)) >>= pure).run = _
  rw [hGuard, ite_eq_right (by decide), _root_.bind_pure, ← Array.forIn_toList]
  have hFor : ∀ (n : ℕ) (hn : n ≤ config.oracles.size),
      (forIn ((config.oracles.zipIdx).toList.take n) (queries.map fun k => (k, (0 : Ghash)))
        fun entry claims =>
          AdditiveFri.Batch.addOracleClaimsM config readIn first outer entry claims >>= fun c =>
            pure (ForInStep.yield c)).run =
      some (Array.ofFn fun m : Fin queries.size =>
        (queries[m],
          ∑ i : Fin n,
            let j : Fin config.oracles.size := ⟨i.val, lt_of_lt_of_le i.isLt hn⟩
            AdditiveFri.Batch.oracleWeight outer j.val *
              AdditiveFri.foldLanes
                (Array.ofFn fun v : Fin (2 ^ config.oracles[j].logBatchSize) =>
                  (codewords.getD j.val #[]).getD
                    (config.oracles[j].lowerIndex queries[m] *
                      2 ^ config.oracles[j].logBatchSize + v.val) 0)
                (AdditiveFri.Batch.laneChallenges config config.oracles[j] first))) := by
    intro n
    induction n with
    | zero =>
      intro _
      simp only [List.take_zero, List.forIn_nil, Finset.univ_eq_empty, Finset.sum_empty]
      change some (queries.map fun k => (k, (0 : Ghash))) = some _
      congr 1
      apply Array.ext
      · simp
      · intro m h1 h2; simp
    | succ n ih =>
      intro hn
      have hlt : n < (config.oracles.zipIdx).toList.length := by simp; omega
      rw [List.take_succ_eq_append_getElem hlt, forIn_yield_append, optionT_id_bind_run,
        ih (by omega), Option.bind_some, List.forIn_cons]
      have hentry : (config.oracles.zipIdx).toList[n]'hlt =
          (config.oracles[n]'(by omega), n) := by simp
      rw [hentry, bind_assoc, optionT_id_bind_run]
      have hstep := addOracleClaimsM_step config codewords hSizes hValid first outer
        ⟨n, by omega⟩ queries hq
        (fun m => ∑ i : Fin n,
          let j : Fin config.oracles.size := ⟨i.val, lt_of_lt_of_le i.isLt (by omega)⟩
          AdditiveFri.Batch.oracleWeight outer j.val *
            AdditiveFri.foldLanes
              (Array.ofFn fun v : Fin (2 ^ config.oracles[j].logBatchSize) =>
                (codewords.getD j.val #[]).getD
                  (config.oracles[j].lowerIndex queries[m] *
                    2 ^ config.oracles[j].logBatchSize + v.val) 0)
              (AdditiveFri.Batch.laneChallenges config config.oracles[j] first))
      have hstep' :
          (AdditiveFri.Batch.addOracleClaimsM config readIn first outer
            (config.oracles[n]'(by omega), n)
            (Array.ofFn fun m : Fin queries.size =>
              (queries[m],
                ∑ i : Fin n,
                  let j : Fin config.oracles.size := ⟨i.val, lt_of_lt_of_le i.isLt (by omega)⟩
                  AdditiveFri.Batch.oracleWeight outer j.val *
                    AdditiveFri.foldLanes
                      (Array.ofFn fun v : Fin (2 ^ config.oracles[j].logBatchSize) =>
                        (codewords.getD j.val #[]).getD
                          (config.oracles[j].lowerIndex queries[m] *
                            2 ^ config.oracles[j].logBatchSize + v.val) 0)
                      (AdditiveFri.Batch.laneChallenges config config.oracles[j] first)))).run =
          some (Array.ofFn fun m : Fin queries.size =>
            (queries[m],
              (∑ i : Fin n,
                let j : Fin config.oracles.size := ⟨i.val, lt_of_lt_of_le i.isLt (by omega)⟩
                AdditiveFri.Batch.oracleWeight outer j.val *
                  AdditiveFri.foldLanes
                    (Array.ofFn fun v : Fin (2 ^ config.oracles[j].logBatchSize) =>
                      (codewords.getD j.val #[]).getD
                        (config.oracles[j].lowerIndex queries[m] *
                          2 ^ config.oracles[j].logBatchSize + v.val) 0)
                    (AdditiveFri.Batch.laneChallenges config config.oracles[j] first)) +
              AdditiveFri.Batch.oracleWeight outer n *
                AdditiveFri.foldLanes
                  (Array.ofFn fun v : Fin (2 ^ (config.oracles[n]'(by omega)).logBatchSize) =>
                    (codewords.getD n #[]).getD
                      ((config.oracles[n]'(by omega)).lowerIndex queries[m] *
                        2 ^ (config.oracles[n]'(by omega)).logBatchSize + v.val) 0)
                  (AdditiveFri.Batch.laneChallenges config (config.oracles[n]'(by omega))
                    first))) := hstep
      rw [hstep', Option.bind_some]
      simp only [LawfulMonad.pure_bind, List.forIn_nil]
      change some _ = some _
      congr 1
      apply Array.ext
      · simp
      · intro m h1 h2
        simp only [Array.getElem_ofFn, Prod.mk.injEq, true_and]
        rw [Fin.sum_univ_castSucc]; rfl
  have hFull := hFor config.oracles.size le_rfl
  rw [show ((config.oracles.zipIdx).toList.take config.oracles.size) =
      (config.oracles.zipIdx).toList from List.take_of_length_le (by simp)] at hFull
  exact hFull

/-- **Batched-to-single-oracle FRI verifier equivalence**: running `AdditiveFri.Batch.verify`
on committed multi-oracle `codewords` with challenges `gamma.toArray ++ scCh` returns the exact
same result as single-oracle `AdditiveFri.verify (suffixFriConfig config)` on
`virtualInterleavedArray config gamma data` with challenges `scCh`. -/
theorem batchVerify_eq_additiveFri_verify (config : AdditiveFri.Batch.Config)
    [NeZero config.logInvRate]
    (hProfile : hasOpeningProfile config = true) (hDom : FitsGhash config.toFri.logLength)
    (codewords folds : Array (Array Ghash))
    (hSizes : AdditiveFri.Batch.inputSizesMatch config codewords = true)
    (hFolds : config.toFri.foldedWordsMatch folds = true)
    (data : (multiOracleBundle Ghash (toLiftedSchedule config)).Data)
    (w : Fin (config.foldArities.length + 1) → Ghash → Ghash)
    (hAgree : MultiOracleAgreesWithArrays config codewords folds data w)
    (gamma : Option Ghash) (hGamma : gamma.isSome = (config.maxEarly == 1))
    (scCh : Array Ghash) (hSc : scCh.size = sumcheckChallengeCount config)
    (queries : Array ℕ) (hQSz : queries.size = config.queryCount)
    (hq : ∀ k ∈ queries, k < 2 ^ config.toFri.logLength) :
    AdditiveFri.Batch.verify config gaoMateerTwiddle codewords (gamma.toArray ++ scCh) folds
        queries =
      AdditiveFri.verify (suffixFriConfig config) gaoMateerTwiddle
        (virtualInterleavedArray config gamma data) scCh folds queries := by
  have hValid : config.isValid = true := by
    simp only [hasOpeningProfile, Bool.and_eq_true] at hProfile; exact hProfile.1.1
  have hGammaSize : gamma.toArray.size = config.maxEarly := by
    have hle := opening_profile_maxEarly_le config hProfile
    cases gamma with
    | none =>
      simp only [Option.isSome_none, Bool.false_eq, beq_eq_false_iff_ne] at hGamma; simp; omega
    | some _ =>
      have h1 : config.maxEarly = 1 := beq_iff_eq.mp hGamma.symm
      simp [h1]
  have hFoldsSuf : (suffixFriConfig config).foldedWordsMatch folds = true := hFolds
  have hValidSuf : (suffixFriConfig config).isValid = true := suffixFriConfig_isValid hValid
  have hCh1 : (gamma.toArray ++ scCh).size = config.toFri.challengeCount := by
    rw [fri_challengeCount, Array.size_append, hGammaSize, hSc]
  have hCh2 : scCh.size = (suffixFriConfig config).challengeCount := by
    rw [hSc]
    dsimp only [sumcheckChallengeCount, xVariableCount, AdditiveFri.Config.challengeCount,
      suffixFriConfig]
    omega
  unfold AdditiveFri.Batch.verify AdditiveFri.verify AdditiveFri.verifyQueries
  simp only [hSizes, hFolds, hFoldsSuf, size_virtualInterleavedArray, bne_self_eq_false,
    Bool.not_true, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
  cases hBack : folds.back? with
  | none => rfl
  | some terminal =>
    simp only [Bind.bind, Option.bind_some]
    unfold AdditiveFri.Batch.verifyQueriesM AdditiveFri.verifyQueriesM
    have hQEq : (suffixFriConfig config).queryCount = config.queryCount := rfl
    simp only [hCh1, hCh2, hQSz, hQEq, hValidSuf, bne_self_eq_false, Bool.not_true, Bool.or_self,
      Bool.false_eq_true, ↓reduceIte]
    change (AdditiveFri.Batch.firstClaimsM (F := Ghash) (m := Id) config _ _ _ >>= _).run =
      (queries.mapM (m := OptionT Id) (AdditiveFri.initialClaimM (F := Ghash) _ _ _) >>= _).run
    rw [optionT_id_bind_run, optionT_id_bind_run]
    have hfc := firstClaimsM_eq_initialClaimM config hProfile hDom codewords folds hSizes data w
      hAgree gamma hGamma scCh hSc queries hq
    have hInitRead :
        (queries.mapM (AdditiveFri.initialClaimM
          (fun round idx => OptionT.mk (m := Id)
            (if round = 0 then (virtualInterleavedArray config gamma data)[idx]?
              else folds[round - 1]?.bind fun word => word[idx]?))
          (suffixFriConfig config).logLength
          (scCh.extract 0 (suffixFriConfig config).logBatchSize))).run =
        (queries.mapM (AdditiveFri.initialClaimM
          (fun round idx => OptionT.mk (m := Id)
            (if round = 0 then (virtualInterleavedArray config gamma data)[idx]? else none))
          (suffixFriConfig config).logLength
          (scCh.extract 0 (suffixFriConfig config).logBatchSize))).run := by
      congr 2
    change Option.bind (AdditiveFri.Batch.firstClaimsM config
        (fun o idx => OptionT.mk (m := Id) (codewords[o]?.bind fun word => word[idx]?))
        ((gamma.toArray ++ scCh).extract 0 config.firstChallengeCount) queries).run _ =
      Option.bind (queries.mapM (AdditiveFri.initialClaimM
        (fun round idx => OptionT.mk (m := Id)
          (if round = 0 then (virtualInterleavedArray config gamma data)[idx]?
            else folds[round - 1]?.bind fun word => word[idx]?))
        (suffixFriConfig config).logLength
        (scCh.extract 0 (suffixFriConfig config).logBatchSize))).run _
    rw [hfc, ← hInitRead]
    cases hC : (queries.mapM (AdditiveFri.initialClaimM
        (fun round idx => OptionT.mk (m := Id)
          (if round = 0 then (virtualInterleavedArray config gamma data)[idx]?
            else folds[round - 1]?.bind fun word => word[idx]?))
        (suffixFriConfig config).logLength
        (scCh.extract 0 (suffixFriConfig config).logBatchSize))).run with
    | none => rfl
    | some claims =>
      simp only [Option.bind_some]
      have hReadEq : ∀ (r : ℕ) (idx : ℕ),
          ((fun (round i : ℕ) => OptionT.mk (m := Id)
            (if round = 0 then (virtualInterleavedArray config gamma data)[i]?
              else folds[round - 1]?.bind fun word => word[i]?)) (r + 1) idx) =
          (fun o i => OptionT.mk (m := Id) (folds[o]?.bind fun word => word[i]?)) r idx := by
        intro r idx; rfl
      have hRedShift : ∀ (arities : List ℕ) (r consumed logLen : ℕ) (cl : Array (ℕ × Ghash)),
          (AdditiveFri.reduceCommittedQueriesM arities gaoMateerTwiddle
            (fun round i => OptionT.mk (m := Id)
              (if round = 0 then (virtualInterleavedArray config gamma data)[i]?
                else folds[round - 1]?.bind fun word => word[i]?))
            scCh (r + 1) consumed logLen cl).run =
          (AdditiveFri.reduceCommittedQueriesM arities gaoMateerTwiddle
            (fun o i => OptionT.mk (m := Id) (folds[o]?.bind fun word => word[i]?))
            scCh r consumed logLen cl).run := by
        intro arities
        induction arities with
        | nil => intro _ _ _ _; rfl
        | cons a rest ih =>
          intro r consumed logLen cl
          unfold AdditiveFri.reduceCommittedQueriesM
          dsimp only
          rw [optionT_id_bind_run, optionT_id_bind_run]
          have hStep : AdditiveFri.reduceClaimM gaoMateerTwiddle
              (fun round i => OptionT.mk (m := Id)
                (if round = 0 then (virtualInterleavedArray config gamma data)[i]?
                  else folds[round - 1]?.bind fun word => word[i]?))
              (r + 1) logLen (scCh.extract consumed (consumed + a)) =
            AdditiveFri.reduceClaimM gaoMateerTwiddle
              (fun o i => OptionT.mk (m := Id) (folds[o]?.bind fun word => word[i]?))
              r logLen (scCh.extract consumed (consumed + a)) := by
            funext p; unfold AdditiveFri.reduceClaimM AdditiveFri.readBlockM
            simp only [hReadEq]
          rw [hStep]
          congr 1; funext cl'
          exact ih (r + 1) (consumed + a) (logLen - a) cl'
      rw [verifyFoldedQueriesM_append_prefix config gaoMateerTwiddle _ 0 terminal
        gamma.toArray scCh hGammaSize claims]
      unfold AdditiveFri.verifyFoldedQueriesM
      rw [optionT_id_bind_run, optionT_id_bind_run]
      congr 1
      exact (hRedShift (suffixFriConfig config).foldArities 0
        (suffixFriConfig config).logBatchSize (suffixFriConfig config).logLength claims).symm

end Binius.Binius64.LiftedMultiOpening
