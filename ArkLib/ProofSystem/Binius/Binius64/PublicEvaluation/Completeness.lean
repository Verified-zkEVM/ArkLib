/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen
-/
module

public import ArkLib.Interactive.Security.Completeness
public import ArkLib.ProofSystem.Binius.Binius64.PublicEvaluation.Protocol

/-!
# Completeness of Binius64 public evaluation

Every valid public statement is accepted with probability one by the interaction-layer
verifier under any implementation of the verifier challenges.

## Main statements

* `Binius.Binius64.PublicEvaluation.oracleProof_perfectCompleteness`: completeness with
  error `0` of `oracleProof n` on `validStatement n`.

## References

* [Diamond, B. E., and Posen, J., *Polylogarithmic Proofs for Multilinears over
  Binary Towers*][DP24]

Parts of this file were produced with Antigravity, Claude, and Codex.
-/

@[expose] public section

namespace Binius.Binius64.PublicEvaluation

open Interactive Interaction OracleComp OracleSpec PFunctor FreeM Interaction.TwoParty.Lens
open scoped BigOperators ENNReal

private theorem simulate_honestRoundsStrategy {m : Type → Type} [Monad m] [LawfulMonad m]
    {n : ℕ} (impl : QueryImpl unifSpec m) (a p : (Fin n → Fin 2) → Ghash) :
    ∀ (k : ℕ) (challenges : Array Ghash),
      Generic.ProverStrategy.simulate impl (honestRoundsStrategy a p k challenges) =
        honestRoundsStrategy a p k challenges
  | 0, _ => by
    simp only [honestRoundsStrategy, roundsProtocolSpec, OracleProtocolSpec.done,
      Generic.ProverStrategy.simulate, simulateQ_pure]
  | k + 1, challenges => by
    simp only [honestRoundsStrategy, roundsProtocolSpec, OracleProtocolSpec.message,
      OracleProtocolSpec.challenge, Generic.ProverStrategy.simulate, simulateQ_pure,
      LawfulApplicative.map_pure, owner, oracleRoles, Choice.map]
    split
    · congr 3
      funext c
      exact simulate_honestRoundsStrategy impl a p k (challenges.push c)
    · congr 3
      funext c
      exact simulate_honestRoundsStrategy impl a p k (challenges.push c)

private theorem simulate_honestStrategy {m : Type → Type} [Monad m] [LawfulMonad m]
    (n : ℕ) (stmt : Statement n) (impl : QueryImpl unifSpec m) :
    Generic.ProverStrategy.simulate impl (honestStrategy n stmt) = honestStrategy n stmt := by
  unfold honestStrategy
  cases RingSwitch.packWitness n stmt.words with
  | none =>
    simp only [protocolSpec, OracleProtocolSpec.message, OracleProtocolSpec.challenge,
      Generic.ProverStrategy.simulate, simulateQ_pure, LawfulApplicative.map_pure,
      owner, oracleRoles, Choice.map]
    congr 3
    congr 3
    funext row
    exact simulate_honestRoundsStrategy impl _ _ n #[]
  | some packed =>
    simp only [protocolSpec, OracleProtocolSpec.message, OracleProtocolSpec.challenge,
      Generic.ProverStrategy.simulate, simulateQ_pure, LawfulApplicative.map_pure,
      owner, oracleRoles, Choice.map]
    congr 3
    congr 3
    funext row
    exact simulate_honestRoundsStrategy impl _ _ n #[]

private theorem honestRounds_support {m : Type → Type} [Monad m] [LawfulMonad m]
    {n : ℕ} (a p : (Fin n → Fin 2) → Ghash)
    (spec : ∀ {α : Type}, m α → Set α)
    (hPure : ∀ {α : Type} (x : α), spec (pure x) = {x})
    (hBind : ∀ {α β : Type} (x : m α) (f : α → m β) (y : β),
      y ∈ spec (x >>= f) → ∃ a ∈ spec x, y ∈ spec (f a)) :
    ∀ (k : ℕ) (challenges : Array Ghash) (hWidth : challenges.size + k = n)
      (draw : (node : ChallengeNode oracleRoles (roundsProtocolSpec k)) →
        m (challengeSpec oracleRoles (roundsProtocolSpec k) node))
      (res : (_ : OracleTranscript (roundsProtocolSpec k)) ×
        (OracleVerifier.Output Unit OracleBundle.empty × Unit) × Unit),
      res ∈ spec (run (roundsProtocolSpec k) (honestRoundsStrategy a p k challenges)
        (sampler oracleRoles (roundsProtocolSpec k) draw)) →
      let (msgs, cs) := roundsViewData (toView (roundsProtocolSpec k) res.1)
      cs.length = k ∧
        msgs.toArray = Array.ofFn fun i : Fin k =>
          CompressedSumcheck.honestMessage ⟨challenges.size + i.val, by omega⟩ a p
            (fun j => (challenges ++ cs.toArray)[j.val]?.getD 0)
  | 0, _, _, _, ⟨⟨⟩, _, _⟩, _ => by
    refine ⟨rfl, ?_⟩
    exact Array.ext (by simp) (fun i hi => by simp at hi)
  | k + 1, challenges, hWidth, draw, res, hMem => by
    have hIdx : challenges.size < n := by omega
    let msg := CompressedSumcheck.honestMessage ⟨challenges.size, hIdx⟩ a p
      (fun j => challenges[j.val]?.getD 0)
    have hStep :
        run (roundsProtocolSpec (k + 1)) (honestRoundsStrategy a p (k + 1) challenges)
          (sampler oracleRoles (roundsProtocolSpec (k + 1)) draw) =
        (do
          let c ← draw ⟨.inr ⟨msg, .inl ⟨⟩⟩, rfl⟩
          let tail ← run (roundsProtocolSpec k)
            (honestRoundsStrategy a p k (challenges.push c))
            (sampler oracleRoles (roundsProtocolSpec k)
              (fun node => draw ⟨.inr ⟨msg, .inr ⟨⟨⟩, node.val⟩⟩, node.property⟩))
          pure ⟨⟨msg, c, tail.fst⟩, tail.snd⟩) := by
      have hBind := bind_pure
        (run (roundsProtocolSpec (k + 1)) (honestRoundsStrategy a p (k + 1) challenges)
          (sampler oracleRoles (roundsProtocolSpec (k + 1)) draw))
      rw [← hBind]
      simp only [honestRoundsStrategy, hIdx, ↓reduceDIte]
      erw [run_sampler_sender (roles := oracleRoles)
        (a := .message (CompressedSumcheck.RoundMessage Ghash)) rfl, LawfulMonad.pure_bind]
      erw [run_sampler_receiver (roles := oracleRoles) (a := .challenge Ghash) rfl,
        LawfulMonad.pure_bind]
      rfl
    rw [hStep] at hMem
    obtain ⟨c, _, hMem⟩ := hBind _ _ _ hMem
    obtain ⟨tail, hTail, hEq⟩ := hBind _ _ _ hMem
    rw [hPure, Set.mem_singleton_iff] at hEq
    subst hEq
    let c' : Ghash := c
    have ih := honestRounds_support a p spec hPure hBind k (challenges.push c')
      (by simp; omega)
      (fun node => draw ⟨.inr ⟨msg, .inr ⟨⟨⟩, node.val⟩⟩, node.property⟩) tail hTail
    obtain ⟨hLen, hMsgs⟩ := ih
    have hViewEq :
        roundsViewData (toView (roundsProtocolSpec (k + 1)) ⟨msg, c', tail.fst⟩) =
          (msg :: (roundsViewData (toView (roundsProtocolSpec k) tail.fst)).fst,
            c' :: (roundsViewData (toView (roundsProtocolSpec k) tail.fst)).snd) := rfl
    have hMsgsEq := congrArg (fun x => x.toList) hMsgs
    have hTailMsgsLen : (roundsViewData (toView (roundsProtocolSpec k) tail.1)).1.length = k := by
      have := congrArg List.length hMsgsEq
      simpa using this
    rw [show (⟨msg, c, tail.1⟩ : OracleTranscript (roundsProtocolSpec (k + 1))) =
      ⟨msg, c', tail.1⟩ from rfl, hViewEq]
    dsimp only
    refine ⟨by simp [hLen], ?_⟩
    apply Array.ext
    · rw [List.size_toArray, List.length_cons, hTailMsgsLen, Array.size_ofFn]
    · intro idx h1 h2
      rw [Array.size_ofFn] at h2
      cases idx with
      | zero =>
        rw [show (msg :: (roundsViewData (toView (roundsProtocolSpec k) tail.1)).1).toArray[0] =
          msg from rfl, Array.getElem_ofFn]
        dsimp only [msg]
        congr 1
        · funext j
          rw [Array.getElem?_append_left j.isLt]
      | succ i =>
        have hi : i < k := Nat.lt_of_succ_lt_succ h2
        have hGet : (roundsViewData (toView (roundsProtocolSpec k) tail.1)).1[i]'(hTailMsgsLen.symm
          ▸ hi) =
            CompressedSumcheck.honestMessage ⟨challenges.size + 1 + i, by omega⟩ a p
              (fun j => (challenges.push c' ++
                (roundsViewData
                  (toView (roundsProtocolSpec k) tail.1)).2.toArray)[j.val]?.getD 0) := by
          have hE := congrArg (fun l => l[i]?) hMsgsEq
          simp only at hE
          have hL : (roundsViewData (toView (roundsProtocolSpec k) tail.1)).1[i]? =
              some ((roundsViewData (toView (roundsProtocolSpec k) tail.1)).1[i]'(hTailMsgsLen.symm
                ▸ hi)) :=
            getElem?_pos _ i (hTailMsgsLen.symm ▸ hi)
          have hR : (Array.ofFn fun j : Fin k =>
              CompressedSumcheck.honestMessage ⟨(challenges.push c').size + j.val,
                by simp; omega⟩ a p
                (fun l => (challenges.push c' ++
                  (roundsViewData (toView (roundsProtocolSpec k) tail.1)).2.toArray)[l.val]?.getD
                    0)).toList[i]? =
              some (CompressedSumcheck.honestMessage ⟨challenges.size + 1 + i, by omega⟩ a p
                (fun l => (challenges.push c' ++
                  (roundsViewData (toView (roundsProtocolSpec k) tail.1)).2.toArray)[l.val]?.getD
                    0)) := by
            simp only [Array.toList_ofFn, List.getElem?_ofFn, hi, ↓reduceDIte]
            have hIdxEq : (challenges.push c').size + i = challenges.size + 1 + i := by
              rw [Array.size_push]
            refine congrArg some ?_
            exact congrArg (fun j : Fin n =>
                CompressedSumcheck.honestMessage j a p
                  (fun l => (challenges.push c' ++
                    (roundsViewData (toView (roundsProtocolSpec k) tail.1)).2.toArray)[l.val]?.getD
                      0))
              (Fin.ext hIdxEq : (⟨(challenges.push c').size + i, by simp; omega⟩ : Fin n) =
                ⟨challenges.size + 1 + i, by omega⟩)
          exact Option.some.inj (hL.symm.trans (hE.trans hR))
        have hLHS :
            (msg :: (roundsViewData (toView (roundsProtocolSpec k) tail.1)).1).toArray[i + 1] =
              (roundsViewData
                (toView (roundsProtocolSpec k) tail.1)).1[i]'(hTailMsgsLen.symm ▸ hi) := rfl
        rw [hLHS, hGet, Array.getElem_ofFn]
        have hArr :
            challenges.push c' ++
              (roundsViewData (toView (roundsProtocolSpec k) tail.1)).2.toArray =
              challenges ++
                (c' :: (roundsViewData (toView (roundsProtocolSpec k) tail.1)).2).toArray :=
          Array.toList_inj.mp (by simp [Array.toList_append])
        have hIdxEq : challenges.size + 1 + i = challenges.size + (i + 1) := by omega
        have hIdxFin : (⟨challenges.size + 1 + i, by omega⟩ : Fin n) =
            ⟨challenges.size + (i + 1), by omega⟩ := Fin.ext hIdxEq
        rw [hIdxFin, hArr]
/-! ### Honest strategy support and completeness -/

private theorem honestRounds_eq_honestRounds {n : ℕ}
    (a p : (Fin n → Fin 2) → Ghash) (cs : List Ghash) :
    (Array.ofFn fun i : Fin n =>
      CompressedSumcheck.honestMessage ⟨0 + i.val, by omega⟩ a p
        (fun j => ((#[] : Array Ghash) ++ cs.toArray)[j.val]?.getD 0)) =
      CompressedSumcheck.honestRounds a p cs.toArray := by
  unfold CompressedSumcheck.honestRounds
  apply Array.ext
  · simp
  · intro i hi1 hi2
    simp only [Array.getElem_ofFn, Array.empty_append]
    exact congrArg (fun k : Fin n => CompressedSumcheck.honestMessage k a p
      (fun j => cs.toArray[j.val]?.getD 0)) (Fin.ext (Nat.zero_add i))

private def peDraw (n : ℕ) :
    (node : ChallengeNode oracleRoles (protocolSpec n)) →
      OracleComp (unifSpec + challengeSpec oracleRoles (protocolSpec n))
        (challengeSpec oracleRoles (protocolSpec n) node) :=
  fun node => (unifSpec + challengeSpec oracleRoles (protocolSpec n)).query (.inr node)

private theorem honestStrategy_support {n : ℕ} (stmt : Statement n) (packed : Array Ghash)
    (hPack : RingSwitch.packWitness n stmt.words = some packed)
    (res : (_ : OracleTranscript (protocolSpec n)) ×
      (OracleVerifier.Output Unit OracleBundle.empty × Unit) × Unit)
    (hMem : res ∈ support (run (protocolSpec n) (honestStrategy n stmt)
      (sampler oracleRoles (protocolSpec n) (peDraw n)))) :
    let p := RingSwitch.packedTable (n := n) packed
    let z := packedPoint n stmt.point
    let claim := RingSwitch.sourceEvaluation (2 ^ n) (packingPoint stmt.point) z Fin.elim0 p
    let columns := RingSwitch.honestColumns (2 ^ n) z Fin.elim0 p
    ∃ (row : Fin 7 → Ghash) (rest : OracleTranscript (roundsProtocolSpec n)),
      res.1 = ⟨claim, columns, row, rest⟩ ∧
        let (msgs, cs) := roundsViewData (toView (roundsProtocolSpec n) rest)
        cs.length = n ∧
          msgs.toArray = CompressedSumcheck.honestRounds
            (fun b => RingSwitch.multiplierTable (2 ^ n) z Fin.elim0 row (b ∘ Fin.rev))
            (fun b => p (b ∘ Fin.rev)) cs.toArray := by
  let p := RingSwitch.packedTable (n := n) packed
  let z := packedPoint n stmt.point
  let claim := RingSwitch.sourceEvaluation (2 ^ n) (packingPoint stmt.point) z Fin.elim0 p
  let columns := RingSwitch.honestColumns (2 ^ n) z Fin.elim0 p
  have hRun : run (protocolSpec n) (honestStrategy n stmt)
      (sampler oracleRoles (protocolSpec n) (peDraw n)) =
    (do
      let row ← peDraw n ⟨.inr ⟨claim, .inr ⟨columns, .inl ⟨⟩⟩⟩, rfl⟩
      let row' : Fin 7 → Ghash := row
      let tail ← run (roundsProtocolSpec n)
        (honestRoundsStrategy (fun b => RingSwitch.multiplierTable (2 ^ n) z Fin.elim0 row'
          (b ∘ Fin.rev)) (fun b => p (b ∘ Fin.rev)) n #[])
        (sampler oracleRoles (roundsProtocolSpec n)
          (fun node =>
            peDraw n ⟨.inr ⟨claim, .inr ⟨columns, .inr ⟨⟨⟩, node.val⟩⟩⟩, node.property⟩))
      pure ⟨⟨claim, columns, row', tail.fst⟩, tail.snd⟩) := by
    rw [← _root_.bind_pure (run (protocolSpec n) (honestStrategy n stmt)
      (sampler oracleRoles (protocolSpec n) (peDraw n)))]
    simp only [honestStrategy, hPack]
    erw [run_sampler_sender (roles := oracleRoles) (a := .message Ghash) rfl,
      LawfulMonad.pure_bind]
    erw [run_sampler_sender (roles := oracleRoles)
      (a := .message (RingSwitch.BasisIndex → Ghash)) rfl, LawfulMonad.pure_bind]
    erw [run_sampler_receiver (roles := oracleRoles) (a := .challenge (Fin 7 → Ghash)) rfl,
      LawfulMonad.pure_bind]
  rw [hRun] at hMem
  simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hMem
  obtain ⟨row, _, tail, hTail, hEq⟩ := hMem
  subst hEq
  let row' : Fin 7 → Ghash := row
  let a := RingSwitch.multiplierTable (2 ^ n) z Fin.elim0 row'
  have hTail' := honestRounds_support (fun b => a (b ∘ Fin.rev)) (fun b => p (b ∘ Fin.rev))
    (fun c => support c) (fun x => support_pure x)
    (fun x f y hy => by simpa only [mem_support_bind_iff] using hy) n #[] (by simp) _ tail hTail
  obtain ⟨hLen, hMsgs⟩ := hTail'
  refine ⟨row', tail.1, rfl, hLen, ?_⟩
  rw [hMsgs]
  exact honestRounds_eq_honestRounds _ _ _

/-- Every valid public statement is accepted with probability one by `oracleProof n`, for any
implementation of the verifier challenges. -/
theorem oracleProof_perfectCompleteness (n : ℕ)
    (oracle : StatefulOracle unifSpec (challengeSpec oracleRoles (protocolSpec n))) :
    (oracleProof n).completenessWithOracle oracle
      { z | z.1 ∈ validStatement n } Set.univ 0 := by
  let : MeasurableSpace (Outcome oracleRoles (protocolSpec n)
    (fun _ => OracleVerifier.Output Unit OracleBundle.empty × Unit)
    (OracleVerifier.Output Unit OracleBundle.empty)) := ⊤
  rintro ⟨stmt, input⟩ witness hRel
  obtain ⟨hArity, hExp⟩ := hRel
  unfold expectedEvaluation at hExp
  dsimp only at hExp
  rw [hArity] at hExp
  by_cases hLt : stmt.point.size < 7 + n
  · simp [hLt] at hExp
  · have hPoint : 7 + n ≤ stmt.point.size := Nat.le_of_not_lt hLt
    have hPoint' : 7 + packedLog stmt.words.size ≤ stmt.point.size := by rw [hArity]; exact hPoint
    rw [ite_eq_right hLt] at hExp
    cases hPack : RingSwitch.packWitness n stmt.words with
    | none => simp [hPack] at hExp
    | some packed =>
    have hClaim : extensionFactor n stmt.point *
        RingSwitch.sourceEvaluation (2 ^ n) (packingPoint stmt.point)
          (packedPoint n stmt.point) Fin.elim0 (RingSwitch.packedTable packed) = stmt.claimed := by
      simpa [hPack] using hExp
    have hPackRaw :
        RingSwitch.packWitness (packedLog stmt.words.size) stmt.words = some packed := by
      rw [hArity]; exact hPack
    have hPackN : RingSwitch.packWitness n stmt.words = some packed := hPack
    change 1 - 0 ≤ 𝒟[oracle.experiment ((oracleProof n).runOutcome stmt input witness)] _
    rw [OracleReduction.runOutcome, OracleVerifier.run_eq, ← prEvent_eq_evalDist_of_discrete,
      prEvent_eq_one_of_forall_mem_support]
    · simp
    · intro obs hObs
      have hSupp := StatefulOracle.support_experiment_subset _ _ hObs
      simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hSupp
      obtain ⟨res, hRes, rfl⟩ := hSupp
      have hSim := simulate_honestStrategy n stmt
        (⟨fun q => (unifSpec +
            challengeSpec oracleRoles (protocolSpec n)).query (.inl q)⟩ :
          QueryImpl unifSpec
            (OracleComp (unifSpec + challengeSpec oracleRoles (protocolSpec n))))
      change res ∈ support (run (protocolSpec n)
        (Generic.ProverStrategy.simulate _ (honestStrategy n stmt)) _) at hRes
      rw [hSim] at hRes
      have hHon := honestStrategy_support stmt packed hPackN res hRes
      obtain ⟨row, rest, hTr, hLen, hMsgs⟩ := hHon
      let p := RingSwitch.packedTable (n := n) packed
      let z := packedPoint n stmt.point
      let claim := RingSwitch.sourceEvaluation (2 ^ n) (packingPoint stmt.point) z Fin.elim0 p
      let columns := RingSwitch.honestColumns (2 ^ n) z Fin.elim0 p
      let msgs := (roundsViewData (toView (roundsProtocolSpec n) rest)).1
      let cs := (roundsViewData (toView (roundsProtocolSpec n) rest)).2
      have hExt : stmt.claimed = extensionFactor n stmt.point * claim := hClaim.symm
      have hVerify : (verifier n).verifyWith stmt (toView (protocolSpec n) res.1)
          (input, viewMessages (protocolSpec n) res.1) = some () := by
        let tr' : OracleTranscript (protocolSpec n) := ⟨claim, columns, row, rest⟩
        rw [show res.1 = tr' from hTr]
        have hV := verifier_verifyWith_eq_verify stmt claim columns row
          (toView (roundsProtocolSpec n) rest) input (viewMessages (protocolSpec n) tr')
        dsimp only at hV
        refine hV.trans ?_
        rw [ite_eq_left ⟨hArity, hExt⟩]
        have hCsSize : cs.toArray.size = packedLog stmt.words.size := by simp [cs, hLen, hArity]
        have hP := exists_prove_verify stmt.words stmt.point row cs.toArray hPoint' hCsSize
        obtain ⟨packed', messages', hPack', hProve', hVer'⟩ := hP
        have hEqPack : packed' = packed := Option.some.inj (hPack'.symm.trans hPackRaw)
        subst hEqPack
        have hProveRaw : prove stmt.words stmt.point row cs.toArray =
            some ⟨claim, columns, msgs.toArray⟩ := by
          unfold prove
          dsimp only
          rw [hArity]
          have hCond : (decide (stmt.point.size < 7 + n) || cs.toArray.size != n) = false := by
            simp [hLt, hCsSize, hArity]
          rw [hCond]
          change (do
            let packed ← RingSwitch.packWitness n stmt.words
            let table := RingSwitch.packedTable packed
            let z := packedPoint n stmt.point
            pure (⟨RingSwitch.sourceEvaluation (2 ^ n) (packingPoint stmt.point) z Fin.elim0 table,
              RingSwitch.honestColumns (2 ^ n) z Fin.elim0 table,
              CompressedSumcheck.honestRounds
                (fun b => RingSwitch.multiplierTable (2 ^ n) z Fin.elim0 row (b ∘ Fin.rev))
                (fun b => table (b ∘ Fin.rev)) cs.toArray⟩ : Messages)) = _
          rw [hPackN]
          simp only [Option.pure_def]
          exact congrArg (fun r => some (⟨claim, columns, r⟩ : Messages)) hMsgs.symm
        have hEqMsg : messages' = ⟨claim, columns, msgs.toArray⟩ :=
          Option.some.inj (hProve'.symm.trans hProveRaw)
        subst hEqMsg
        rw [hVer']
        rfl
      refine OutputJudgement.ofPair_honest_iff.mpr ⟨((), ()), ?_, rfl, Set.mem_univ _⟩
      change ((verifier n).verifyWith stmt (toView (protocolSpec n) res.1)
        (input, viewMessages (protocolSpec n) res.1)).map (fun t => (t, ())) = some ((), ())
      rw [hVerify]
      rfl

end Binius.Binius64.PublicEvaluation
