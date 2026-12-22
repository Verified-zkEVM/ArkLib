/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen
-/
module

public import ArkLib.Interactive.Security.Implications.RoundByRound
public import ArkLib.Interactive.Security.RoundByRound.Tree
public import ArkLib.ProofSystem.Binius.Binius64.PublicEvaluation.Proofs.LocalSoundness
public import ArkLib.ProofSystem.Binius.Binius64.PublicEvaluation.Protocol
import ArkLib.ProofSystem.Binius.Binius64.Opening.Proofs.SumcheckState

/-!
# Soundness of Binius64 public evaluation

This module proves round-by-round soundness (`rbrSoundness`) and non-adaptive soundness
(`nonAdaptiveSoundness`) for `PublicEvaluation.verifier n` on the interaction layer.
The row challenge contributes at most `7 / 2 ^ 128`, and each of the `n` sumcheck
challenges contributes at most `2 / 2 ^ 128`.

## Main definitions

* `Binius.Binius64.PublicEvaluation.roundsRbrError`, `rbrError`: per-node round-by-round
  soundness errors.
* `Binius.Binius64.PublicEvaluation.totalError`: `7 / 2 ^ 128 + n * (2 / 2 ^ 128)`.

## Main statements

* `Binius.Binius64.PublicEvaluation.rbrSoundness`: headline `OracleVerifier.rbrSoundness`.
* `Binius.Binius64.PublicEvaluation.nonAdaptiveSoundness`: headline
  `OracleVerifier.nonAdaptiveSoundness` with error `totalError n`.

## References

* [Diamond, B. E., and Posen, J., *Polylogarithmic Proofs for Multilinears over
  Binary Towers*][DP24]

Parts of this file were produced with Codex, Antigravity, and Claude.
-/

@[expose] public section

namespace Binius.Binius64.PublicEvaluation

open Interactive Interaction OracleSpec OracleComp MvPolynomial PFunctor FreeM
open Interaction.TwoParty.Lens RingSwitching.Packing.ProductSumcheck
open scoped BigOperators ENNReal NNReal

private def residualMatches {n : ℕ} (a p : (Fin n → Fin 2) → Ghash) (target : Ghash)
    (rounds : Array (CompressedSumcheck.RoundMessage Ghash)) (challenges : Array Ghash) : Prop :=
  Opening.roundTarget target rounds challenges =
    some (hypercubeSum n (MLE (fun b => a (b ∘ Fin.rev)) * MLE (fun b => p (b ∘ Fin.rev)))
      challenges.size (fun j => challenges.getD j.val 0))

private theorem prob_residualMatches_push_le {n : ℕ} (a p : (Fin n → Fin 2) → Ghash)
    (target : Ghash) (rounds : Array (CompressedSumcheck.RoundMessage Ghash))
    (challenges : Array Ghash) (message : CompressedSumcheck.RoundMessage Ghash)
    (hShape : rounds.size = challenges.size) (hIndex : challenges.size < n)
    (hBad : ¬ residualMatches a p target rounds challenges) :
    Pr{let c ← $ᵗ Ghash}[
      residualMatches a p target (rounds.push message) (challenges.push c)] ≤
      (2 : ℝ≥0∞) / 2 ^ 128 := by
  let i : Fin n := ⟨challenges.size, hIndex⟩
  have hBefore : ¬ CompressedSumcheck.beforeChallenge i (fun b => a (b ∘ Fin.rev))
      (fun b => p (b ∘ Fin.rev)) (fun j => challenges.getD j.val 0) message
      (CompressedSumcheck.finalClaim target (rounds.toList.zip challenges.toList)) := by
    intro h
    apply hBad
    simpa [residualMatches, Opening.roundTarget, hShape, i] using congrArg some h.1
  have h := prob_roundTarget_push_eq_residual_le i a p target rounds challenges
    message hShape rfl
  rw [ENNReal.coe_div (show (2 : ℝ≥0) ^ 128 ≠ 0 by positivity),
    ENNReal.coe_pow, ENNReal.coe_ofNat] at h
  refine (prEvent_mono _ _ _ ?_).trans h
  intro c hc
  refine ⟨hBefore, ?_⟩
  let H := MLE (fun b => a (b ∘ Fin.rev)) * MLE (fun b => p (b ∘ Fin.rev))
  refine hc.trans (congrArg some (?_ : hypercubeSum n H (challenges.push c).size _ =
    hypercubeSum n H (i.val + 1) _))
  refine (congrArg (fun k => hypercubeSum n H k (fun j => (challenges.push c).getD j.val 0))
    (Array.size_push c)).trans ?_
  rw [Opening.challenge_values_push_eq_snoc]

private theorem residualMatches_empty_iff {n : ℕ} (a p : (Fin n → Fin 2) → Ghash)
    (target : Ghash) :
    residualMatches a p target #[] #[] ↔
      target = ∑ b : Fin n → Fin 2, a (b ∘ Fin.rev) * p (b ∘ Fin.rev) := by
  have hEmpty : (fun j : Fin 0 => (#[] : Array Ghash).getD j.val 0) = Fin.elim0 :=
    funext fun j => j.elim0
  change (some target = some (hypercubeSum n
    (MLE (fun b => a (b ∘ Fin.rev)) * MLE (fun b => p (b ∘ Fin.rev))) 0
    (fun j => (#[] : Array Ghash).getD j.val 0))) ↔ _
  rw [hEmpty, hypercubeSum_zero, Option.some.injEq]
  simp only [eval_mul, MLE_eval_zeroOne]

/-- Per-node round-by-round soundness error for `roundsProtocolSpec`. -/
noncomputable def roundsRbrError :
    (k : ℕ) → ChallengeNode oracleRoles (roundsProtocolSpec k) → ℝ≥0∞
  | 0, ⟨node, _⟩ => node.elim
  | _ + 1, ⟨.inr ⟨_, .inl _⟩, _⟩ => (2 : ℝ≥0∞) / 2 ^ 128
  | k + 1, ⟨.inr ⟨_, .inr ⟨_, rest⟩⟩, h⟩ => roundsRbrError k ⟨rest, h⟩

/-- Per-node round-by-round soundness error for `protocolSpec n`. -/
noncomputable def rbrError (n : ℕ) : ChallengeNode oracleRoles (protocolSpec n) → ℝ≥0∞
  | ⟨.inr ⟨_, .inr ⟨_, .inl _⟩⟩, _⟩ => (7 : ℝ≥0∞) / 2 ^ 128
  | ⟨.inr ⟨_, .inr ⟨_, .inr ⟨_, rest⟩⟩⟩, h⟩ => roundsRbrError n ⟨rest, h⟩

/-- Total non-adaptive soundness error: `7 / 2 ^ 128 + n * (2 / 2 ^ 128)`. -/
noncomputable def totalError (n : ℕ) : ℝ≥0∞ :=
  (7 : ℝ≥0∞) / 2 ^ 128 + n * ((2 : ℝ≥0∞) / 2 ^ 128)

private theorem sum_roundsRbrError :
    ∀ (k : ℕ) (path : Path (roundsProtocolSpec k)),
      ∑ node ∈ challengeNodesOn oracleRoles (roundsProtocolSpec k) path,
        roundsRbrError k node = k * ((2 : ℝ≥0∞) / 2 ^ 128)
  | 0, _ => by
    erw [challengeNodesOn_pure]
    exact (Finset.sum_empty (f := roundsRbrError 0)).trans (by simp)
  | k + 1, ⟨msg, ⟨⟩, rest⟩ => by
    erw [sum_challengeNodesOn_sender (roles := oracleRoles)
        (a := .message (CompressedSumcheck.RoundMessage Ghash)) rfl,
      sum_challengeNodesOn_receiver (roles := oracleRoles) (a := .challenge Ghash) rfl]
    simp only [roundsRbrError]
    rw [sum_roundsRbrError k rest, Nat.cast_succ, add_mul, one_mul, add_comm]

/-- Every path of `protocolSpec n` has the same summed node error `totalError n`. -/
theorem sum_rbrError (n : ℕ) (path : Path (protocolSpec n)) :
    ∑ node ∈ challengeNodesOn oracleRoles (protocolSpec n) path, rbrError n node =
      totalError n := by
  obtain ⟨claim, columns, ⟨⟩, rest⟩ := path
  erw [sum_challengeNodesOn_sender (roles := oracleRoles) (a := .message Ghash) rfl,
    sum_challengeNodesOn_sender (roles := oracleRoles)
      (a := .message (RingSwitch.BasisIndex → Ghash)) rfl,
    sum_challengeNodesOn_receiver (roles := oracleRoles) (a := .challenge (Fin 7 → Ghash)) rfl]
  simp only [rbrError, totalError]
  rw [sum_roundsRbrError n rest]

/-- The path supremum of `rbrError n` equals `totalError n`. -/
theorem iSup_sum_rbrError (n : ℕ) :
    (⨆ path : Path (protocolSpec n),
      ∑ node ∈ challengeNodesOn oracleRoles (protocolSpec n) path, rbrError n node) =
      totalError n := by
  have zeroRounds : ∀ k, Path (roundsProtocolSpec k) := fun k => by
    induction k with
    | zero => exact ⟨⟩
    | succ k ih => exact ⟨(⟨0, 0⟩ : CompressedSumcheck.RoundMessage Ghash), (), ih⟩
  have : Nonempty (Path (protocolSpec n)) :=
    ⟨⟨(0 : Ghash), fun _ => (0 : Ghash), (), zeroRounds n⟩⟩
  simp_rw [sum_rbrError]
  exact ciSup_const

private noncomputable def roundsTree {n : ℕ} (a p : (Fin n → Fin 2) → Ghash) (target : Ghash) :
    (k : ℕ) → (rounds : Array (CompressedSumcheck.RoundMessage Ghash)) →
      (cs : Array Ghash) → rounds.size = cs.size → cs.size + k = n →
      RBRSoundnessTree oracleRoles (roundsProtocolSpec k)
        (residualMatches a p target rounds cs)
        (fun tr =>
          let (msgs, challenges) := roundsViewData (toView (roundsProtocolSpec k) tr)
          residualMatches a p target (rounds ++ msgs.toArray) (cs ++ challenges.toArray))
        (challengeQueryImpl oracleRoles (roundsProtocolSpec k)) (roundsRbrError k)
  | 0, rounds, cs, _, _ =>
    .done fun hBad hAcc => hBad (by simpa [roundsViewData, toView] using hAcc)
  | k + 1, rounds, cs, hShape, hWidth =>
    .messageKeep fun msg =>
      .oracleChallenge (fun c => residualMatches a p target (rounds.push msg) (cs.push c))
        (fun hBad => by
          have hIdx : cs.size < n := by omega
          exact prob_residualMatches_push_le a p target rounds cs msg hShape hIdx hBad)
        (fun c =>
          (roundsTree a p target k (rounds.push msg) (cs.push c)
            (by simp [hShape]) (by simp; omega)).weaken
            (fun hNot h => hNot h)
            (fun tail hAcc => by
              have hEqR : rounds.push msg ++
                (roundsViewData (toView (roundsProtocolSpec k) tail)).1.toArray =
                  rounds ++
                    (msg :: (roundsViewData (toView (roundsProtocolSpec k) tail)).1).toArray := by
                simp
              have hEqC : cs.push c ++
                (roundsViewData (toView (roundsProtocolSpec k) tail)).2.toArray =
                  cs ++ (c :: (roundsViewData (toView (roundsProtocolSpec k) tail)).2).toArray := by
                simp
              have hStep :
                  roundsViewData (toView (roundsProtocolSpec (k + 1)) ⟨msg, c, tail⟩) =
                    (msg :: (roundsViewData (toView (roundsProtocolSpec k) tail)).1,
                      c :: (roundsViewData (toView (roundsProtocolSpec k) tail)).2) := rfl
              rw [hStep] at hAcc
              dsimp only at hAcc
              rw [← hEqR, ← hEqC] at hAcc
              exact hAcc))

private theorem validAcceptance_iff_verify {n : ℕ} (stmt : Statement n)
    (input : OracleBundle.empty.Data)
    (claim : Ghash) (columns : RingSwitch.BasisIndex → Ghash) (row : Fin 7 → Ghash)
    (rest : OracleTranscript (roundsProtocolSpec n)) :
    (verifier n).validAcceptance (stmt, input)
      (⟨claim, columns, row, rest⟩ : OracleTranscript (protocolSpec n)) Set.univ ↔
      let (msgs, cs) := roundsViewData (toView (roundsProtocolSpec n) rest)
      packedLog stmt.words.size = n ∧
        stmt.claimed = extensionFactor n stmt.point * claim ∧
        (verify stmt.words stmt.point row cs.toArray
          ⟨claim, columns, msgs.toArray⟩).isSome = true := by
  let tr : OracleTranscript (protocolSpec n) := ⟨claim, columns, row, rest⟩
  have hVA := OracleVerifier.validAcceptance_iff_verifyWith (verifier n) (stmt, input) tr Set.univ
  dsimp only [Set.mem_univ, and_true] at hVA
  rw [show (⟨claim, columns, row, rest⟩ : OracleTranscript (protocolSpec n)) = tr from rfl, hVA]
  have hV := verifier_verifyWith_eq_verify stmt claim columns row
    (toView (roundsProtocolSpec n) rest) input (viewMessages (protocolSpec n) tr)
  simp only [Set.mem_univ, and_true]
  change (∃ out, (verifier n).verifyWith stmt
    ⟨claim, columns, row, toView (roundsProtocolSpec n) rest⟩
    (input, viewMessages (protocolSpec n) tr) = some out) ↔ _
  rw [hV]
  split
  · rename_i hCond
    constructor
    · rintro ⟨out, hOut⟩
      simp only [Option.map_eq_some_iff] at hOut
      obtain ⟨v, hv, _⟩ := hOut
      exact ⟨hCond.1, hCond.2, by simp [hv]⟩
    · rintro ⟨_, _, hSome⟩
      obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hSome
      exact ⟨(), by simp [hv]⟩
  · rename_i hNot
    constructor
    · rintro ⟨out, hOut⟩; simp at hOut
    · rintro ⟨h1, h2, _⟩; exact (hNot ⟨h1, h2⟩).elim
/-! ### Soundness tree and headline bounds -/

private theorem verify_false_implies_residual {n : ℕ} (stmt : Statement n)
    (input : OracleBundle.empty.Data)
    (hFalse : (stmt, input) ∉ validStatement n)
    (packed : Array Ghash) (hArity : packedLog stmt.words.size = n)
    (hPoint : 7 + n ≤ stmt.point.size) (hPack : RingSwitch.packWitness n stmt.words = some packed)
    (claim : Ghash) (columns : RingSwitch.BasisIndex → Ghash) (row : Fin 7 → Ghash)
    (rest : OracleTranscript (roundsProtocolSpec n)) :
    let (msgs, cs) := roundsViewData (toView (roundsProtocolSpec n) rest)
    let p := RingSwitch.packedTable (n := n) packed
    let z := packedPoint n stmt.point
    let a := RingSwitch.multiplierTable (2 ^ n) z Fin.elim0 row
    (verifier n).validAcceptance (stmt, input) ⟨claim, columns, row, rest⟩ Set.univ →
      claim ≠ RingSwitch.sourceEvaluation (2 ^ n) (packingPoint stmt.point) z Fin.elim0 p ∧
        ∃ target, RingSwitch.headVerify (packingPoint stmt.point) claim columns row = some target ∧
          residualMatches a p target msgs.toArray cs.toArray := by
  dsimp only
  intro hAcc
  obtain ⟨_, hExt, hSome⟩ := (validAcceptance_iff_verify stmt input claim columns row rest).mp hAcc
  obtain ⟨out, hOut⟩ := Option.isSome_iff_exists.mp hSome
  have hPoint' : 7 + packedLog stmt.words.size ≤ stmt.point.size := by rw [hArity]; exact hPoint
  have hPack' : RingSwitch.packWitness (packedLog stmt.words.size) stmt.words = some packed := by
    rw [hArity]; exact hPack
  have hLen := (roundsViewData_lengths (toView (roundsProtocolSpec n) rest)).2
  have hSize : (roundsViewData (toView (roundsProtocolSpec n) rest)).2.toArray.size =
      packedLog stmt.words.size := by simp [hLen, hArity]
  obtain ⟨target, hHead, hRun, _⟩ :=
    (verify_eq_some_iff stmt.words stmt.point row _ _ out packed hPack' hPoint' hSize).mp hOut
  have hClaim : claim ≠ RingSwitch.sourceEvaluation (2 ^ n) (packingPoint stmt.point)
      (packedPoint n stmt.point) Fin.elim0 (RingSwitch.packedTable (n := n) packed) := by
    intro hEq
    apply hFalse
    refine ⟨hArity, ?_⟩
    unfold expectedEvaluation
    dsimp only
    rw [hArity, ite_eq_right (Nat.not_lt.mpr hPoint), hPack, hExt, hEq]
    rfl
  refine ⟨hClaim, target, hHead, ?_⟩
  unfold residualMatches
  have hCsSize : (roundsViewData (toView (roundsProtocolSpec n) rest)).2.toArray.size = n := by
    simp [hLen]
  rw [hCsSize]
  rw [hArity] at hRun
  simpa only [Array.getD_eq_getD_getElem?] using hRun

private noncomputable def roundsTreeFalse :
    (k : ℕ) → {accepts : OracleTranscript (roundsProtocolSpec k) → Prop} →
      (∀ tr, ¬ accepts tr) →
      RBRSoundnessTree oracleRoles (roundsProtocolSpec k) False accepts
        (challengeQueryImpl oracleRoles (roundsProtocolSpec k)) (roundsRbrError k)
  | 0, _, hNo => .done fun _ hAcc => hNo _ hAcc
  | k + 1, _, hNo =>
    .messageKeep fun msg =>
      .oracleChallenge (fun _ => False) (by simp) fun c =>
        roundsTreeFalse k fun tail hAcc => hNo ⟨msg, c, tail⟩ hAcc

private noncomputable def fullTree (n : ℕ) (stmt : Statement n) (input : OracleBundle.empty.Data)
    (hFalse : (stmt, input) ∉ validStatement n) :
    RBRSoundnessTree oracleRoles (protocolSpec n) False
      (fun tr => (verifier n).validAcceptance (stmt, input) tr Set.univ)
      (challengeQueryImpl oracleRoles (protocolSpec n)) (rbrError n) :=
  .messageKeep fun claim =>
    .messageKeep fun columns =>
      match hPack : RingSwitch.packWitness n stmt.words with
      | some packed =>
        if hSetup : packedLog stmt.words.size = n ∧ 7 + n ≤ stmt.point.size then
          let hArity := hSetup.1
          let hPoint := hSetup.2
          let p := RingSwitch.packedTable (n := n) packed
          let z := packedPoint n stmt.point
          let honest := RingSwitch.sourceEvaluation (2 ^ n) (packingPoint stmt.point) z Fin.elim0 p
          if hClaim : claim ≠ honest then
            let a (row : Fin 7 → Ghash) := RingSwitch.multiplierTable (2 ^ n) z Fin.elim0 row
            .oracleChallenge
              (fun row => ∃ target,
                RingSwitch.headVerify (packingPoint stmt.point) claim columns row = some target ∧
                  residualMatches (a row) p target #[] #[])
              (fun _ => by
                have hBound := prob_headVerify_eq_productSum_le (packingPoint stmt.point) z p claim
                  columns hClaim
                rw [ENNReal.coe_div (show (2 : ℝ≥0) ^ 128 ≠ 0 by positivity),
                  ENNReal.coe_pow, ENNReal.coe_ofNat] at hBound
                refine (prEvent_mono _ _ _ ?_).trans hBound
                rintro row ⟨target, hHead, hRes⟩
                rw [residualMatches_empty_iff] at hRes
                exact hHead.trans (congrArg some hRes))
              (fun row =>
                match hHead : RingSwitch.headVerify (packingPoint stmt.point) claim columns row with
                | none =>
                  (roundsTreeFalse n fun rest hAcc =>
                    let h := (verify_false_implies_residual stmt input hFalse
                      packed hArity hPoint hPack claim columns row rest hAcc).2
                    by obtain ⟨_, ht, _⟩ := h; rw [hHead] at ht; nomatch ht).weaken
                    (fun _ h => by simp at h)
                    (fun _ h => h)
                | some target =>
                  (roundsTree (a row) p target n #[] #[] rfl (by simp)).weaken
                    (fun hNot h => hNot ⟨target, rfl, h⟩)
                    (fun rest hAcc => by
                      obtain ⟨_, t, ht, hr⟩ := verify_false_implies_residual stmt input hFalse
                        packed hArity hPoint hPack claim columns row rest hAcc
                      have := Option.some.inj (ht.symm.trans hHead)
                      subst this
                      simpa only [Array.empty_append] using hr))
          else
            .oracleChallenge (fun _ => False) (by simp) fun row =>
              roundsTreeFalse n fun rest hAcc =>
                (verify_false_implies_residual stmt input hFalse packed hArity hPoint hPack
                  claim columns row rest hAcc).1 (not_not.mp hClaim)
        else
          .oracleChallenge (fun _ => False) (by simp) fun row =>
            roundsTreeFalse n fun rest hAcc => by
              apply hSetup
              obtain ⟨hA, _, hSome⟩ :=
                (validAcceptance_iff_verify stmt input claim columns row rest).mp hAcc
              obtain ⟨out, hOut⟩ := Option.isSome_iff_exists.mp hSome
              unfold verify at hOut
              simp only [hA] at hOut
              by_cases hPt : stmt.point.size < 7 + n
              · simp [hPt] at hOut
              · exact ⟨hA, Nat.le_of_not_lt hPt⟩
      | none =>
        .oracleChallenge (fun _ => False) (by simp) fun row =>
          roundsTreeFalse n fun rest hAcc => by
            obtain ⟨hA, _, hSome⟩ :=
              (validAcceptance_iff_verify stmt input claim columns row rest).mp hAcc
            obtain ⟨out, hOut⟩ := Option.isSome_iff_exists.mp hSome
            unfold verify at hOut
            simp only [hA] at hOut
            by_cases hPt : stmt.point.size < 7 + n
            · simp [hPt] at hOut
            · simp [hPt, hPack] at hOut

/-- `verifier n` is round-by-round sound for `validStatement n` with error `7 / 2 ^ 128` at
the row draw and `2 / 2 ^ 128` at each sumcheck challenge. -/
theorem rbrSoundness (n : ℕ) :
    (verifier n).rbrSoundness (validStatement n) Set.univ (rbrError n) := by
  rw [OracleVerifier.rbrSoundness_iff_using]
  exact RBRSoundnessTree.oracleVerifier_rbrSoundnessUsing _ _ _ _ _
    fun z hz => fullTree n z.1 z.2 hz

/-- Under fresh uniform challenges, `verifier n` accepts a statement outside `validStatement n`
with probability at most `7 / 2 ^ 128 + n * (2 / 2 ^ 128)`. -/
theorem nonAdaptiveSoundness (n : ℕ) :
    (verifier n).nonAdaptiveSoundness
      (.ofStateless (challengeQueryImpl oracleRoles (protocolSpec n)))
      (validStatement n) Set.univ (totalError n) := by
  rw [← iSup_sum_rbrError n]
  exact OracleVerifier.nonAdaptiveSoundness_of_rbrSoundnessUsing (rbrSoundness n)

end Binius.Binius64.PublicEvaluation
