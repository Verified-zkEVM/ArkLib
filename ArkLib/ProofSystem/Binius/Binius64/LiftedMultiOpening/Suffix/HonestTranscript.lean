/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen
-/
module

public import ArkLib.ProofSystem.Binius.Binius64.LiftedMultiOpening.Suffix.CommitDepths
public import ArkLib.ProofSystem.Binius.Binius64.LiftedMultiOpening.Suffix.Protocol

/-!
# Honest transcripts of the Binius64 opening

Replay the shared prover schedule with its sumcheck and word computations. The observed
sumcheck messages agree with the executable opening on the same challenges. For the
single-oracle schedule, the replay also identifies the committed words and the query bounds.

## Main definitions

* `Draw`
* `IsHonestWith`
* `transcriptWith`
* `IsHonest`
* `transcript`

## Main statements

* `run_honestStrategyWith_eq`
* `mem_support_transcriptWith`
* `run_honestStrategy_eq`
* `honestRounds_of_isHonest`
* `schedule_honestRounds`

## References

* [Diamond, B. E., and Posen, J., *Polylogarithmic Proofs for Multilinears over
  Binary Towers*][DP24]

Parts of this file were produced with Antigravity, Claude, and Codex.
-/

@[expose] public section

namespace Binius.Binius64.LiftedMultiOpening.Suffix

open Binius.Binius64.Opening

open Interactive Interaction OracleComp OracleSpec
open Interaction.TwoParty.Lens

section Replay

variable {F : Type} [Zero F]

/-- A draw action for each verifier challenge in a schedule. -/
abbrev Draw (m : Type → Type) (F : Type) (moves : List Move) :=
  (q : ChallengeNode oracleRoles (protocolSpecOf F moves)) →
    m (challengeSpec oracleRoles (protocolSpecOf F moves) q)

/-- The transcript's messages and committed words follow the prover's state computations. -/
def IsHonestWith (round : ℕ → Array F → CompressedSumcheck.RoundMessage F)
    (next : ProverState F → Array F) :
    (moves : List Move) → ProverState F → OracleTranscript (protocolSpecOf F moves) → Prop
  | [], _, _ => True
  | .polynomial :: moves, state, ⟨msg, tail⟩ =>
    msg = round state.challenges.size state.challenges ∧
      IsHonestWith round next moves state tail
  | .word n :: moves, state, ⟨f, tail⟩ =>
    let word := next state
    f = (fun i => word[i.val]?.getD 0) ∧
      IsHonestWith round next moves
        { state with previous := some (word, state.challenges.size, n) } tail
  | .fieldChallenge :: moves, state, ⟨c, tail⟩ =>
    IsHonestWith round next moves
      { state with challenges := state.challenges.push c } tail
  | .queryChallenge _ _ :: moves, state, ⟨_, tail⟩ =>
    IsHonestWith round next moves state tail

/-- Replay the supplied prover computations under arbitrary challenge draws. -/
def transcriptWith {m : Type → Type} [Monad m]
    (round : ℕ → Array F → CompressedSumcheck.RoundMessage F) (next : ProverState F → Array F) :
    (moves : List Move) → ProverState F → Draw m F moves →
      m (OracleTranscript (protocolSpecOf F moves))
  | [], _, _ => pure ⟨⟩
  | .polynomial :: moves, state, draw => do
    let msg := round state.challenges.size state.challenges
    let tail ← transcriptWith round next moves state
      (fun q => draw ⟨.inr ⟨msg, q.val⟩, q.property⟩)
    pure ⟨msg, tail⟩
  | .word n :: moves, state, draw => do
    let word := next state
    let tail ← transcriptWith round next moves
      { state with previous := some (word, state.challenges.size, n) }
      (fun q => draw ⟨.inr ⟨⟨⟩, q.val⟩, q.property⟩)
    pure ⟨fun i => word[i.val]?.getD 0, tail⟩
  | .fieldChallenge :: moves, state, draw => do
    let c ← draw ⟨.inl ⟨⟩, rfl⟩
    let tail ← transcriptWith round next moves
      { state with challenges := state.challenges.push c }
      (fun q => draw ⟨.inr ⟨⟨⟩, q.val⟩, q.property⟩)
    pure ⟨c, tail⟩
  | .queryChallenge _ _ :: moves, state, draw => do
    let c ← draw ⟨.inl ⟨⟩, rfl⟩
    let tail ← transcriptWith round next moves state
      (fun q => draw ⟨.inr ⟨⟨⟩, q.val⟩, q.property⟩)
    pure ⟨c, tail⟩

/-- The library runner executes the honest state transition and no private queries. -/
theorem run_honestStrategyWith_eq {m : Type → Type} [Monad m] [LawfulMonad m]
    (impl : QueryImpl unifSpec m)
    (round : ℕ → Array F → CompressedSumcheck.RoundMessage F) (next : ProverState F → Array F) :
    ∀ (moves : List Move) (state : ProverState F) (draw : Draw m F moves),
    run (protocolSpecOf F moves)
        ((honestStrategyWith round next moves state).simulate impl)
        (sampler oracleRoles (protocolSpecOf F moves) draw) =
      (do
        let tr ← transcriptWith round next moves state draw
        pure ⟨tr, (((), ()), ()), ()⟩) := by
  intro moves
  induction moves with
  | nil =>
    intro state draw
    erw [run_pure]
    simp only [honestStrategyWith, transcriptWith, protocolSpecOf, OracleProtocolSpec.done,
      Generic.ProverStrategy.simulate, simulateQ_pure, sampler,
      PureEnd.toStrategy, PureEnd.mapOutput, Interactive.samplerEnd, LawfulMonad.pure_bind]
  | cons move moves ih =>
    intro state draw
    cases move with
    | polynomial =>
      erw [← bind_pure (run _ _ _), run_sampler_sender (show
        Interaction.TwoParty.Lens.owner oracleRoles (OraclePos.message
          (CompressedSumcheck.RoundMessage F)) = .sender from rfl)]
      erw [Generic.ProverStrategy.simulate_node]
      simp only [honestStrategyWith, transcriptWith, simulateQ_pure, LawfulApplicative.map_pure,
        owner, oracleRoles, Choice.map]
      erw [cast_eq, LawfulMonad.pure_bind]
      erw [ih]
      erw [bind_assoc, bind_assoc]
      refine bind_congr fun _ => ?_
      erw [LawfulMonad.pure_bind, LawfulMonad.pure_bind]
      rfl
    | word n =>
      erw [← bind_pure (run _ _ _), run_sampler_sender (show
        Interaction.TwoParty.Lens.owner oracleRoles (OraclePos.oracle (Word F n)
          inferInstance) = .sender from rfl)]
      erw [Generic.ProverStrategy.simulate_node]
      simp only [honestStrategyWith, transcriptWith, simulateQ_pure, LawfulApplicative.map_pure,
        owner, oracleRoles, Choice.map]
      erw [cast_eq, LawfulMonad.pure_bind]
      erw [ih]
      erw [bind_assoc, bind_assoc]
      refine bind_congr fun _ => ?_
      erw [LawfulMonad.pure_bind, LawfulMonad.pure_bind]
      rfl
    | fieldChallenge =>
      erw [← bind_pure (run _ _ _), run_sampler_receiver (show
        Interaction.TwoParty.Lens.owner oracleRoles (OraclePos.challenge F) =
          .receiver from rfl)]
      erw [Generic.ProverStrategy.simulate_node]
      simp only [honestStrategyWith, transcriptWith, simulateQ_pure, LawfulApplicative.map_pure,
        owner, oracleRoles, Choice.map]
      erw [cast_eq, LawfulMonad.pure_bind]
      erw [bind_assoc]
      refine bind_congr fun c => ?_
      erw [ih]
      erw [bind_assoc, bind_assoc]
      refine bind_congr fun _ => ?_
      erw [LawfulMonad.pure_bind, LawfulMonad.pure_bind]
      rfl
    | queryChallenge n count =>
      erw [← bind_pure (run _ _ _), run_sampler_receiver (show
        Interaction.TwoParty.Lens.owner oracleRoles (OraclePos.challenge
          (Fin count → Fin (2 ^ n))) = .receiver from rfl)]
      erw [Generic.ProverStrategy.simulate_node]
      simp only [honestStrategyWith, transcriptWith, simulateQ_pure, LawfulApplicative.map_pure,
        owner, oracleRoles, Choice.map]
      erw [cast_eq, LawfulMonad.pure_bind]
      erw [bind_assoc]
      refine bind_congr fun c => ?_
      erw [ih]
      erw [bind_assoc, bind_assoc]
      refine bind_congr fun _ => ?_
      erw [LawfulMonad.pure_bind, LawfulMonad.pure_bind]
      rfl

/-- Every transcript in the support of replay follows the prover's computations. -/
theorem mem_support_transcriptWith {ι : Type} {spec : OracleSpec ι}
    (round : ℕ → Array F → CompressedSumcheck.RoundMessage F) (next : ProverState F → Array F) :
    ∀ (moves : List Move) (state : ProverState F) (draw : Draw (OracleComp spec) F moves)
      (tr : OracleTranscript (protocolSpecOf F moves)),
      tr ∈ support (transcriptWith round next moves state draw) →
        IsHonestWith round next moves state tr := by
  intro moves
  induction moves with
  | nil =>
    intro state draw tr _
    trivial
  | cons move moves ih =>
    intro state draw tr hTr
    cases move with
    | polynomial =>
      erw [transcriptWith] at hTr
      simp only [mem_support_bind_iff] at hTr
      obtain ⟨tail, hTail, hEq⟩ := hTr
      erw [support_pure, Set.mem_singleton_iff] at hEq
      subst tr
      exact ⟨rfl, ih _ _ _ hTail⟩
    | word n =>
      erw [transcriptWith] at hTr
      simp only [mem_support_bind_iff] at hTr
      obtain ⟨tail, hTail, hEq⟩ := hTr
      erw [support_pure, Set.mem_singleton_iff] at hEq
      subst tr
      exact ⟨rfl, ih _ _ _ hTail⟩
    | fieldChallenge =>
      erw [transcriptWith] at hTr
      simp only [mem_support_bind_iff] at hTr
      obtain ⟨c, _, tail, hTail, hEq⟩ := hTr
      erw [support_pure, Set.mem_singleton_iff] at hEq
      subst tr
      exact ih _ _ _ hTail
    | queryChallenge n count =>
      erw [transcriptWith] at hTr
      simp only [mem_support_bind_iff] at hTr
      obtain ⟨c, _, tail, hTail, hEq⟩ := hTr
      erw [support_pure, Set.mem_singleton_iff] at hEq
      subst tr
      exact ih _ _ _ hTail

end Replay

variable {F : Type} [CommRing F] [BEq F] [LawfulBEq F]

/-- Predicate holding on honest transcripts of the single-oracle opening. -/
abbrev IsHonest (config : AdditiveFri.Config) (twiddle : ℕ → ℕ → F) (input : Array F)
    (multiplier witness : (Fin config.challengeCount → Fin 2) → F) :=
  IsHonestWith (roundMessage config multiplier witness) (nextWord config twiddle input)

/-- Replay the honest single-oracle transcript under arbitrary challenge draws. -/
abbrev transcript {m : Type → Type} [Monad m]
    (config : AdditiveFri.Config) (twiddle : ℕ → ℕ → F) (input : Array F)
    (multiplier witness : (Fin config.challengeCount → Fin 2) → F) :=
  transcriptWith (m := m) (roundMessage config multiplier witness) (nextWord config twiddle input)

/-- The library runner for the honest single-oracle strategy agrees with transcript replay. -/
theorem run_honestStrategy_eq {m : Type → Type} [Monad m] [LawfulMonad m]
    (impl : QueryImpl unifSpec m)
    (config : AdditiveFri.Config) (twiddle : ℕ → ℕ → F) (input : Array F)
    (multiplier witness : (Fin config.challengeCount → Fin 2) → F) :
    ∀ (moves : List Move) (state : ProverState F) (draw : Draw m F moves),
    run (protocolSpecOf F moves)
        ((honestStrategy config twiddle input multiplier witness moves state).simulate impl)
        (sampler oracleRoles (protocolSpecOf F moves) draw) =
      (do
        let tr ← transcript config twiddle input multiplier witness moves state draw
        pure ⟨tr, (((), ()), ()), ()⟩) :=
  run_honestStrategyWith_eq impl _ _

/-- Transcript view summary along a list of opening moves. -/
abbrev observed (moves : List Move) (tr : OracleTranscript (protocolSpecOf F moves)) :
    ViewData F := viewData moves (toView (protocolSpecOf F moves) tr)

private theorem push_append_view {α : Type} (first : Array α) (challenge : α) (rest : List α) :
    first.push challenge ++ rest.toArray = first ++ (challenge :: rest).toArray := by
  rw [List.toArray_cons, Array.push_eq_append, Array.append_assoc]

private theorem roundMessage_append {n : ℕ}
    (multiplier witness : (Fin n → Fin 2) → F)
    (first rest : Array F) :
    sumcheckRoundMessage multiplier witness first.size (first ++ rest) =
      sumcheckRoundMessage multiplier witness first.size first := by
  unfold sumcheckRoundMessage
  split
  · congr 1
    funext i
    rw [Array.getElem?_append_left i.isLt]
  · rfl

private theorem honestRounds {n : ℕ} (wordStep : ProverState F → Array F)
    (multiplier witness : (Fin n → Fin 2) → F) :
    ∀ (moves : List Move) (tr : OracleTranscript (protocolSpecOf F moves))
      (state : ProverState F) (r : ℕ),
      Balanced moves r state.challenges.size →
      IsHonestWith (sumcheckRoundMessage multiplier witness) wordStep moves state tr →
      (observed moves tr).rounds =
        (List.range' r (moves.countP Move.isPolynomial)).map (fun i =>
          sumcheckRoundMessage multiplier witness i
            (state.challenges ++ (observed moves tr).challenges.toArray)) := by
  intro moves
  induction moves with
  | nil =>
    intro tr state r _ _
    rfl
  | cons move moves ih =>
    intro tr state r hb ho
    cases move with
    | polynomial =>
      obtain ⟨msg, tail⟩ := tr
      change r = state.challenges.size ∧ Balanced moves (r + 1) state.challenges.size at hb
      obtain ⟨rfl, hb⟩ := hb
      change msg = sumcheckRoundMessage multiplier witness
          state.challenges.size state.challenges ∧
        IsHonestWith (sumcheckRoundMessage multiplier witness) wordStep moves state tail at ho
      obtain ⟨rfl, ho⟩ := ho
      change _ :: (observed moves tail).rounds =
        (List.range' state.challenges.size
          ((Move.polynomial :: moves).countP Move.isPolynomial)).map
          (fun i => sumcheckRoundMessage multiplier witness i
            (state.challenges ++ (observed moves tail).challenges.toArray))
      simp only [List.countP_cons, Move.isPolynomial, ite_true, List.range'_succ, List.map_cons]
      rw [roundMessage_append, ih tail state _ hb ho]
      rfl
    | word n =>
      obtain ⟨f, tail⟩ := tr
      let word := wordStep state
      let next := { state with previous := some (word, state.challenges.size, n) }
      change f = (fun i => word[i.val]?.getD 0) ∧
        IsHonestWith (sumcheckRoundMessage multiplier witness) wordStep moves next tail at ho
      change (observed moves tail).rounds =
        (List.range' r ((Move.word n :: moves).countP Move.isPolynomial)).map (fun i =>
          sumcheckRoundMessage multiplier witness i
            (state.challenges ++ (observed moves tail).challenges.toArray))
      simpa only [List.countP_cons, Move.isPolynomial, Bool.false_eq_true, ite_false, Nat.add_zero]
        using ih tail next r hb ho.2
    | fieldChallenge =>
      obtain ⟨c, tail⟩ := tr
      let value : F := c
      let next := { state with challenges := state.challenges.push value }
      change Balanced moves r (state.challenges.size + 1) at hb
      have hb' : Balanced moves r next.challenges.size := by
        simpa only [next, Array.size_push] using hb
      have hc : next.challenges ++ (observed moves tail).challenges.toArray =
          state.challenges ++ (value :: (observed moves tail).challenges).toArray :=
        push_append_view _ _ _
      change (observed moves tail).rounds =
        (List.range' r ((Move.fieldChallenge :: moves).countP Move.isPolynomial)).map (fun i =>
          sumcheckRoundMessage multiplier witness i
            (state.challenges ++ (value :: (observed moves tail).challenges).toArray))
      have hStep := ih tail next r hb' ho
      rw [hc] at hStep
      simpa only [List.countP_cons, Move.isPolynomial, Bool.false_eq_true, ite_false, Nat.add_zero]
        using hStep
    | queryChallenge n count =>
      obtain ⟨q, tail⟩ := tr
      change (observed moves tail).rounds =
        (List.range' r ((Move.queryChallenge n count :: moves).countP Move.isPolynomial)).map
          (fun i => sumcheckRoundMessage multiplier witness i
            (state.challenges ++ (observed moves tail).challenges.toArray))
      simpa only [List.countP_cons, Move.isPolynomial, Bool.false_eq_true, ite_false, Nat.add_zero]
        using ih tail state r hb ho

/-! ### Honest sumcheck rounds and trace -/
/-- An honest transcript on a balanced schedule contains the executable sumcheck messages
at the verifier's observed challenge array. -/
theorem honestRounds_of_isHonest {n : ℕ} (wordStep : ProverState F → Array F)
    (multiplier witness : (Fin n → Fin 2) → F) (moves : List Move)
    (tr : OracleTranscript (protocolSpecOf F moves))
    (hBalanced : Balanced moves 0 0) (hCount : moves.countP Move.isPolynomial = n)
    (h : IsHonestWith (sumcheckRoundMessage multiplier witness) wordStep moves ⟨#[], none⟩ tr) :
    let v := viewData moves (toView (protocolSpecOf F moves) tr)
    v.rounds.toArray = CompressedSumcheck.honestRounds multiplier witness v.challenges.toArray := by
  have h' := honestRounds wordStep multiplier witness moves tr ⟨#[], none⟩ 0 hBalanced h
  change (observed moves tr).rounds.toArray = _
  rw [h', hCount, ← List.range_eq_range', CompressedSumcheck.honestRounds]
  apply Array.ext
  · simp only [List.size_toArray, List.length_map, List.length_range, Array.size_ofFn]
  · intro i hLeft hRight
    have hi : i < n := by simpa only [Array.size_ofFn] using hRight
    simp only [List.getElem_toArray, List.getElem_map, List.getElem_range, Array.getElem_ofFn,
      Array.empty_append, sumcheckRoundMessage, dite_eq_left hi]
    exact congrArg (fun j => CompressedSumcheck.honestMessage j multiplier witness
      (fun k => (observed moves tr).challenges.toArray[k.val]?.getD 0))
      (Fin.ext (List.getElem_range (by simpa [List.length_range] using hi)))

/-- The sumcheck messages of an honest single-oracle transcript agree with executable proving. -/
theorem schedule_honestRounds (config : AdditiveFri.Config) (twiddle : ℕ → ℕ → F)
    (input : Array F) (multiplier witness : (Fin config.challengeCount → Fin 2) → F)
    (tr : OracleTranscript (protocolSpecOf F (schedule config)))
    (h : IsHonest config twiddle input multiplier witness (schedule config) ⟨#[], none⟩ tr) :
    let v := observed (schedule config) tr
    v.rounds.toArray = Array.ofFn (fun i : Fin config.challengeCount =>
      CompressedSumcheck.honestMessage i multiplier witness
        (fun j => v.challenges.toArray[j.val]?.getD 0)) :=
  honestRounds_of_isHonest (nextWord config twiddle input) multiplier witness (schedule config)
    tr (schedule_balanced config) (schedule_counts config).1 h

/-- Copy the first `2^n` symbols of `word` into a fixed-length array, zero-padding if needed. -/
def exposeArray (n : ℕ) (word : Array F) : Array F :=
  Array.ofFn fun i : Fin (2 ^ n) => word[i.val]?.getD 0

omit [BEq F] [LawfulBEq F] in
/-- Copying preserves an array that already has length `2^n`. -/
theorem exposeArray_eq (n : ℕ) (word : Array F) (h : word.size = 2 ^ n) :
    exposeArray n word = word := by
  apply Array.ext
  · simp [exposeArray, h]
  · intro i hi hj
    simp [exposeArray, hj]

/-- Evaluate the word sends from the commitment schedule using the challenges in the view. -/
def wordsFromCommits (nextWord : ProverState F → Array F) (challenges : Array F) :
    List (ℕ × ℕ) → Option (Array F × ℕ × ℕ) → List (Array F)
  | [], _ => []
  | (consumed, depth) :: commits, previous =>
    let word := nextWord ⟨challenges.extract 0 consumed, previous⟩
    exposeArray depth word ::
      wordsFromCommits nextWord challenges commits (some (word, consumed, depth))

omit [BEq F] [LawfulBEq F] in
/-- The honest transcript exposes the words obtained by replaying just the word moves. -/
theorem honest_wordsFromCommits (round : ℕ → Array F → CompressedSumcheck.RoundMessage F)
    (nextWord : ProverState F → Array F) :
    ∀ (moves : List Move) (state : ProverState F) (tr : OracleTranscript (protocolSpecOf F moves)),
      IsHonestWith round nextWord moves state tr →
      committedWords moves tr = wordsFromCommits nextWord
        (state.challenges ++
          (viewData moves (toView (protocolSpecOf F moves) tr)).challenges.toArray)
        (commitDepthsFrom state.challenges.size moves) state.previous := by
  intro moves
  induction moves with
  | nil => intro state tr _; rfl
  | cons move moves ih =>
    intro state tr h
    cases move with
    | polynomial =>
      obtain ⟨_, tail⟩ := tr
      exact ih state tail h.2
    | word n =>
      obtain ⟨f, tail⟩ := tr
      let word := nextWord state
      let next := { state with previous := some (word, state.challenges.size, n) }
      let challenges := state.challenges ++ (observed moves tail).challenges.toArray
      change f = (fun i => word[i.val]?.getD 0) ∧
        IsHonestWith round nextWord moves next tail at h
      obtain ⟨rfl, h⟩ := h
      change exposeArray n word :: committedWords moves tail =
        wordsFromCommits nextWord challenges
          ((state.challenges.size, n) :: commitDepthsFrom state.challenges.size moves)
          state.previous
      have hp : challenges.extract 0 state.challenges.size = state.challenges := by
        rw [show challenges = _ from rfl, Array.extract_append_left,
          Array.extract_eq_self_of_le le_rfl]
      have hs : (⟨state.challenges, state.previous⟩ : ProverState F) = state := by
        cases state
        rfl
      rw [wordsFromCommits, hp, hs, ih next tail h]
    | fieldChallenge =>
      obtain ⟨c, tail⟩ := tr
      let value : F := c
      let next := { state with challenges := state.challenges.push value }
      have hc : next.challenges ++ (observed moves tail).challenges.toArray =
          state.challenges ++ (value :: (observed moves tail).challenges).toArray :=
        push_append_view _ _ _
      have hs : next.challenges.size = state.challenges.size + 1 := Array.size_push value
      change committedWords moves tail = wordsFromCommits nextWord
        (state.challenges ++ (value :: (observed moves tail).challenges).toArray)
        (commitDepthsFrom (state.challenges.size + 1) moves) state.previous
      rw [← hc, ← hs]
      exact ih next tail h
    | queryChallenge n count =>
      obtain ⟨_, tail⟩ := tr
      exact ih state tail h

omit [BEq F] [LawfulBEq F] in
private theorem foldTrace_eq_wordsFromCommits (nextWord : ProverState F → Array F)
    (twiddle : ℕ → ℕ → F) (baseLength : ℕ) (challenges : Array F)
    (hNext : ∀ ch word consumed depth, nextWord ⟨ch, some (word, consumed, depth)⟩ =
      AdditiveFri.foldWord twiddle depth word (ch.extract consumed ch.size))
    (arities : List ℕ) (start : ℕ) (word : Array F)
    (hBudget : start + arities.sum ≤ challenges.size) :
    AdditiveFri.foldTrace twiddle challenges arities start (baseLength - start) word =
      word :: wordsFromCommits nextWord challenges
        (((arities.scanl (· + ·) start).drop 1).map
          fun consumed => (consumed, baseLength - consumed))
        (some (word, start, baseLength - start)) := by
  induction arities generalizing start word with
  | nil => simp [AdditiveFri.foldTrace, wordsFromCommits]
  | cons a arities ih =>
    let next := AdditiveFri.foldWord twiddle (baseLength - start) word
      (challenges.extract start (start + a))
    have hEnd : start + a ≤ challenges.size := by simp only [List.sum_cons] at hBudget; omega
    have hSize : (challenges.extract start (start + a)).size = a := by
      rw [Array.size_extract_of_le hEnd]
      omega
    have hDepth : baseLength - start - a = baseLength - (start + a) := by
      omega
    have hNextSize : next.size = 2 ^ (baseLength - (start + a)) := by
      rw [show next = _ from rfl, AdditiveFri.size_foldWord, hSize, hDepth]
    change word :: AdditiveFri.foldTrace twiddle challenges arities (start + a)
      (baseLength - start - a) next = _
    rw [hDepth, ih (start + a) next (by simp only [List.sum_cons] at hBudget; omega)]
    simp only [List.scanl_cons, List.drop_succ_cons, List.drop_zero]
    set times := arities.scanl (· + ·) (start + a) with ht
    have hTimes : times = (start + a) :: times.drop 1 := by
      rw [ht]
      cases arities <;> simp [List.scanl_cons]
    rw [hTimes, List.map_cons, wordsFromCommits]
    have hWord : nextWord
        ⟨challenges.extract 0 (start + a), some (word, start, baseLength - start)⟩ =
        next := by
      rw [hNext]
      rw [Array.size_extract_of_le hEnd, Array.extract_extract]
      simp [next]
    rw [hWord]
    dsimp only
    rw [exposeArray_eq _ _ hNextSize]
    rfl

omit [BEq F] [LawfulBEq F] in
/-- If the first word has the scheduled size, successively folding the intervening
challenges computes exactly the words sent at the scheduled commitment counts. -/
theorem wordsFromCommits_eq_foldTrace (nextWord : ProverState F → Array F)
    (twiddle : ℕ → ℕ → F) (baseLength : ℕ) (challenges : Array F)
    (hNext : ∀ ch word consumed depth, nextWord ⟨ch, some (word, consumed, depth)⟩ =
      AdditiveFri.foldWord twiddle depth word (ch.extract consumed ch.size))
    (arities : List ℕ) (start : ℕ) (word : Array F)
    (hFirst : nextWord ⟨challenges.extract 0 start, none⟩ = word)
    (hSize : word.size = 2 ^ (baseLength - start))
    (hBudget : start + arities.sum ≤ challenges.size) :
    wordsFromCommits nextWord challenges
      ((arities.scanl (· + ·) start).map fun n => (n, baseLength - n)) none =
      AdditiveFri.foldTrace twiddle challenges arities start (baseLength - start) word := by
  have hTimes : arities.scanl (· + ·) start =
      start :: (arities.scanl (· + ·) start).drop 1 := by
    cases arities <;> simp [List.scanl_cons]
  rw [hTimes, List.map_cons, wordsFromCommits, hFirst]
  dsimp only
  rw [exposeArray_eq _ _ hSize]
  exact (foldTrace_eq_wordsFromCommits nextWord twiddle baseLength challenges hNext
    arities start word hBudget).symm

/-- The oracle prover commits to the executable FRI replay words. -/
theorem schedule_honest_words (config : AdditiveFri.Config) (twiddle : ℕ → ℕ → F)
    (input : Array F) (multiplier witness : (Fin config.challengeCount → Fin 2) → F)
    (tr : OracleTranscript (protocolSpecOf F (schedule config)))
    (h : IsHonest config twiddle input multiplier witness (schedule config) ⟨#[], none⟩ tr)
    (hValid : config.isValid = true) :
    committedWords (schedule config) tr =
      AdditiveFri.honestTrace config twiddle input (observed (schedule config)
        tr).challenges.toArray := by
  let challenges := (observed (schedule config) tr).challenges.toArray
  let first :=
    AdditiveFri.foldInterleaved config.logLength input (challenges.extract 0 config.logBatchSize)
  have hChallenges : challenges.size = config.challengeCount := by
    change (observed (schedule config) tr).challenges.toArray.size = _
    rw [List.size_toArray]
    exact (schedule_view_lengths config (toView _ tr)).2.1
  have hBudget : config.logBatchSize + config.foldArities.sum ≤ challenges.size := by
    have hArity := (Bool.and_eq_true_iff.mp hValid).2
    rw [hChallenges, AdditiveFri.Config.challengeCount]
    exact Nat.add_le_add_left (by simpa using hArity) _
  have hDepth : config.logInputLength - config.logBatchSize = config.logLength := by
    simp [AdditiveFri.Config.logInputLength]
  have hFirstSize : first.size = 2 ^ (config.logInputLength - config.logBatchSize) := by
    simp [first, AdditiveFri.foldInterleaved, hDepth]
  rw [honest_wordsFromCommits (roundMessage config multiplier witness)
    (nextWord config twiddle input) _ _ _ h]
  change wordsFromCommits (nextWord config twiddle input) (#[] ++ challenges)
    (commitDepthsFrom 0 (schedule config)) none =
      AdditiveFri.honestTrace config twiddle input challenges
  rw [Array.empty_append, schedule_commit_depths config hValid]
  have hTrace := wordsFromCommits_eq_foldTrace (nextWord config twiddle input) twiddle
    config.logInputLength challenges (fun _ _ _ _ => rfl) config.foldArities config.logBatchSize
    first rfl hFirstSize hBudget
  simpa only [AdditiveFri.honestTrace, first, committedAfter, hDepth] using hTrace

end Binius.Binius64.LiftedMultiOpening.Suffix
