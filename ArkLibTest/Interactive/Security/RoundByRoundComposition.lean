/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/

import ArkLib.Interactive.Security.Composition.RoundByRoundSoundness
import ArkLib.Interactive.Security.Implications.RoundByRound

/-!
# Acceptance tests for `RoundByRoundSoundness` (Slice 4)

1. Plain-mode 2-stage composition via `Verifier.rbrSoundnessUsing_append_of_pure`.
2. Symbolic `n`-stage iterated `StageChain.Composed.ofFinThen` RBR soundness via
   `StageChain.RbrSoundnessStages.ofFinThen` and `StageChain.RbrSoundnessStages.composed`.
3. Symbolic `n`-stage iterated `StageChain.Composed.ofFinThen` RBR knowledge soundness via
   `StageChain.RbrKnowledgeStages.ofFinThen` and `StageChain.RbrKnowledgeStages.composed`.
4. Count-down chains from `StageChain.Composed.iterateDownFree`: their stages from
   `StageChain.RbrSoundnessStages.iterateDown`, error bounds below one from
   `StageChain.RbrSoundnessStages.iterateDown_errorsLE` and `error_le`, challenge counts from
   `card_challengeNodesOn_countdown_le`, and soundness from
   `OracleVerifier.nonAdaptiveSoundness_of_rbrSoundnessUsing_uniform`, checked against concrete
   values.
5. Axiom-cleanliness guards (`Lean.collectAxioms`).
-/

open scoped ENNReal NNReal
open PFunctor FreeM Interactive Interaction Interaction.TwoParty.Lens
  OracleComp OracleSpec

namespace Security.RoundByRoundCompositionTests

/-! ### 1. Plain-mode `Verifier.rbrSoundnessUsing_append_of_pure` test -/

section PlainAppend

abbrev plainGuessProtocolSpec (R : Type) : ProtocolSpec :=
  ProtocolSpec.message R fun _ => ProtocolSpec.challenge R ProtocolSpec.done

def plainGuessVerifier (R : Type) [DecidableEq R] :
    Verifier ([]ₒ : OracleSpec PEmpty.{1}) (plainGuessProtocolSpec R) Bool Bool where
  verify stmt tr := pure (stmt || decide (tr.1 = tr.2.1))

def plainGuessDraw (R : Type) [SampleableType R] :
    QueryImpl (challengeSpec plainRoles (plainGuessProtocolSpec R)) ProbComp :=
  ⟨fun
    | ⟨.inl ⟨⟩, h⟩ => nomatch h
    | ⟨.inr ⟨_, .inl ⟨⟩⟩, _⟩ => (SampleableType.selectElem : ProbComp R)
    | ⟨.inr ⟨_, .inr ⟨⟨⟩, n⟩⟩, _⟩ => n.elim⟩

def plainGuessState (R : Type) [DecidableEq R] :
    StateFunction plainRoles (plainGuessProtocolSpec R) Bool {b | b = true}
      (fun stmt tr => (plainGuessVerifier R).validAcceptanceWithImpl (σ := Unit) QueryImpl.empty
        stmt tr {b | b = true}) where
  toFun {_} pathPrefix history stmt := match pathPrefix with
    | .root _ => stmt = true
    | .down _ (.root _) => stmt = true
    | .down _ (.down _ (.root _)) => (stmt || decide (history.1.val = history.2.1.val)) = true
  emptyTranscript _ h := h
  proverMove pathPrefix _ _ ho hfalse _ := by
    cases pathPrefix with
    | root => exact hfalse
    | down _ tail =>
        cases tail with
        | root => cases ho
        | down _ tail' => cases tail'
  fullTranscript pathPrefix history stmt hfalse hacc := by
    cases pathPrefix with
    | down _ tail =>
        cases tail with
        | down _ tail' =>
            cases tail' with
            | root =>
                rcases history with ⟨⟨x, hx⟩, ⟨⟨r, hr⟩, ⟨⟩⟩⟩
                cases hx
                cases hr
                rw [Verifier.validAcceptance_iff_support] at hacc
                rcases hacc with ⟨_, out, _, hsup, hout⟩
                simp only [plainGuessVerifier, OptionT.run_pure, simulateQ_pure, StateT.run_pure,
                  support_pure, Set.mem_singleton_iff, Prod.mk.injEq, Option.some.injEq,
                  PartialTranscriptAt.complete] at hsup
                have hout' : out = true := hout
                rw [hsup.1] at hout'
                exact hfalse hout'

theorem plainGuess_rbrSoundnessUsing {R : Type} [Fintype R] [DecidableEq R] [SampleableType R] :
    (plainGuessVerifier R).rbrSoundnessUsing ⟨Unit, pure (), QueryImpl.empty⟩
      (plainGuessDraw R) {b | b = true} {b | b = true}
      (fun _ => ((1 : ℝ≥0) / Fintype.card R : ℝ≥0∞)) := by
  refine ⟨plainGuessState R, ?_⟩
  intro stmt hnot a next pathPrefix hr history
  have hstmt : stmt = false := by
    cases stmt <;> simp_all
  cases pathPrefix with
  | root => cases hr
  | down b tail =>
      cases tail with
      | root =>
          let x : R := history.1.val
          have hsample :
              sampleAt plainRoles (plainGuessDraw R) (.down b (.root _)) hr =
                ($ᵗ R : ProbComp R) :=
            LawfulFunctor.id_map _
          rw [hsample]
          refine le_trans (prEvent_mono _ _ (fun r : R => r = x) ?_) ?_
          · intro r ⟨_, hgood⟩
            change (stmt || decide (x = r)) = true at hgood
            simp only [hstmt, Bool.false_or, decide_eq_true_eq] at hgood
            exact hgood.symm
          · rw [SampleableType.prEvent_uniformSample_eq_singleton]
            simp [one_div]
      | down _ tail' => cases tail'

theorem plainTwoStage_rbrSoundnessUsing {R : Type} [Fintype R] [DecidableEq R] [SampleableType R] :
    ((plainGuessVerifier R).append (fun _ => plainGuessVerifier R)).rbrSoundnessUsing
      ⟨Unit, pure (), QueryImpl.empty⟩
      ⟨combineDraw plainRoles (plainGuessProtocolSpec R) (fun _ => plainGuessProtocolSpec R)
        (plainGuessDraw R) (fun _ => plainGuessDraw R)⟩
      {b | b = true} {b | b = true}
      (combineDraw (m := fun _ => ℝ≥0∞) plainRoles (plainGuessProtocolSpec R)
        (fun _ => plainGuessProtocolSpec R)
        (fun _ => ((1 : ℝ≥0) / Fintype.card R : ℝ≥0∞))
        (fun _ _ => ((1 : ℝ≥0) / Fintype.card R : ℝ≥0∞))) :=
  Verifier.rbrSoundnessUsing_append_of_pure (plainGuessVerifier R) (fun _ => plainGuessVerifier R)
    ⟨Unit, pure (), QueryImpl.empty⟩ (fun stmt tr => stmt || decide (tr.1 = tr.2.1))
    (fun _ _ => rfl) plainGuess_rbrSoundnessUsing (fun _ => plainGuess_rbrSoundnessUsing)
    (fun _ _ h => h)

/-- Prefix verifier that rejects (`failure`) when `stmt || decide (x = r)` is false, and accepts
with `true` otherwise. Its designated claim `mid _ _ := true` lies in `{b | b = true}` even on
rejected transcripts. -/
def rejectingPlainVerifier (R : Type) [DecidableEq R] :
    Verifier ([]ₒ : OracleSpec PEmpty.{1}) (plainGuessProtocolSpec R) Bool Bool where
  verify stmt tr := if stmt || decide (tr.1 = tr.2.1) then pure true else failure

def rejectingPlainState (R : Type) [DecidableEq R] :
    StateFunction plainRoles (plainGuessProtocolSpec R) Bool {b | b = true}
      (fun stmt tr => (rejectingPlainVerifier R).validAcceptanceWithImpl
        (σ := Unit) QueryImpl.empty stmt tr {b | b = true}) where
  toFun {_} pathPrefix history stmt := match pathPrefix with
    | .root _ => stmt = true
    | .down _ (.root _) => stmt = true
    | .down _ (.down _ (.root _)) => (stmt || decide (history.1.val = history.2.1.val)) = true
  emptyTranscript _ h := h
  proverMove pathPrefix _ _ ho hfalse _ := by
    cases pathPrefix with
    | root => exact hfalse
    | down _ tail =>
        cases tail with
        | root => cases ho
        | down _ tail' => cases tail'
  fullTranscript pathPrefix history stmt hfalse hacc := by
    cases pathPrefix with
    | down _ tail =>
        cases tail with
        | down _ tail' =>
            cases tail' with
            | root =>
                rcases history with ⟨⟨x, hx⟩, ⟨⟨r, hr⟩, ⟨⟩⟩⟩
                cases hx
                cases hr
                rw [Verifier.validAcceptance_iff_support] at hacc
                rcases hacc with ⟨_, out, _, hsup, _⟩
                simp only [rejectingPlainVerifier, PartialTranscriptAt.complete] at hsup
                split_ifs at hsup with hcond
                · exact hfalse hcond
                · simp only [OptionT.run_failure, simulateQ_pure, StateT.run_pure, support_pure,
                    Set.mem_singleton_iff, Prod.mk.injEq, reduceCtorEq, false_and] at hsup

theorem rejectingPlain_rbrSoundnessUsing {R : Type} [Fintype R] [DecidableEq R] [SampleableType R] :
    (rejectingPlainVerifier R).rbrSoundnessUsing ⟨Unit, pure (), QueryImpl.empty⟩
      (plainGuessDraw R) {b | b = true} {b | b = true}
      (fun _ => ((1 : ℝ≥0) / Fintype.card R : ℝ≥0∞)) := by
  refine ⟨rejectingPlainState R, ?_⟩
  intro stmt hnot a next pathPrefix hr history
  have hstmt : stmt = false := by
    cases stmt <;> simp_all
  cases pathPrefix with
  | root => cases hr
  | down b tail =>
      cases tail with
      | root =>
          let x : R := history.1.val
          have hsample :
              sampleAt plainRoles (plainGuessDraw R) (.down b (.root _)) hr =
                ($ᵗ R : ProbComp R) :=
            LawfulFunctor.id_map _
          rw [hsample]
          refine le_trans (prEvent_mono _ _ (fun r : R => r = x) ?_) ?_
          · intro r ⟨_, hgood⟩
            change (stmt || decide (x = r)) = true at hgood
            simp only [hstmt, Bool.false_or, decide_eq_true_eq] at hgood
            exact hgood.symm
          · rw [SampleableType.prEvent_uniformSample_eq_singleton]
            simp [one_div]
      | down _ tail' => cases tail'

/-- General `Verifier.rbrSoundnessUsing_append` on a prefix verifier that can reject (`failure`),
even though its designated intermediate claim `mid _ _ := true` always lies in `{b | b = true}`. -/
theorem rejectingTwoStage_rbrSoundnessUsing {R : Type} [Fintype R] [DecidableEq R]
    [SampleableType R] :
    ((rejectingPlainVerifier R).append (fun _ => rejectingPlainVerifier R)).rbrSoundnessUsing
      ⟨Unit, pure (), QueryImpl.empty⟩
      ⟨combineDraw plainRoles (plainGuessProtocolSpec R) (fun _ => plainGuessProtocolSpec R)
        (plainGuessDraw R) (fun _ => plainGuessDraw R)⟩
      {b | b = true} {b | b = true}
      (combineDraw (m := fun _ => ℝ≥0∞) plainRoles (plainGuessProtocolSpec R)
        (fun _ => plainGuessProtocolSpec R)
        (fun _ => ((1 : ℝ≥0) / Fintype.card R : ℝ≥0∞))
        (fun _ _ => ((1 : ℝ≥0) / Fintype.card R : ℝ≥0∞))) := by
  refine Verifier.rbrSoundnessUsing_append (rejectingPlainVerifier R)
    (fun _ => rejectingPlainVerifier R) ⟨Unit, pure (), QueryImpl.empty⟩ (fun _ _ => true) ?_
    rejectingPlain_rbrSoundnessUsing (fun _ => rejectingPlain_rbrSoundnessUsing) (fun _ _ h => h)
  intro stmt tr state t final h
  simp only [rejectingPlainVerifier] at h
  split_ifs at h
  · simp only [OptionT.run_pure, simulateQ_pure, StateT.run_pure, support_pure,
      Set.mem_singleton_iff, Prod.mk.injEq, Option.some.injEq] at h
    exact h.1
  · simp only [OptionT.run_failure, simulateQ_pure, StateT.run_pure, support_pure,
      Set.mem_singleton_iff, Prod.mk.injEq, reduceCtorEq, false_and] at h

/-- When the prefix accepts `(true, true)` on `false`, the composite verifier accepts. -/
example :
    let tr₁ : Transcript (plainGuessProtocolSpec Bool) := ⟨true, ⟨true, ()⟩⟩
    let tr₂ : Transcript (plainGuessProtocolSpec Bool) := ⟨true, ⟨true, ()⟩⟩
    ((rejectingPlainVerifier Bool).append
        (fun _ => rejectingPlainVerifier Bool)).validAcceptanceWithImpl
      (σ := Unit) QueryImpl.empty false
      (Generic.Transcript.append (plainGuessProtocolSpec Bool)
        (fun _ => plainGuessProtocolSpec Bool) tr₁ tr₂)
      {b | b = true} := by
  dsimp only
  rw [Verifier.validAcceptance_iff_support]
  refine ⟨(), true, (), ?_, rfl⟩
  rw [Verifier.append_verify, Generic.Transcript.split_append]
  simp [rejectingPlainVerifier]

/-- When the prefix rejects `(true, false)` on `false`, the composite verifier rejects even though
the suffix accepts on `mid = true` and `tr₂ = (true, true)`. -/
example :
    let tr₁ : Transcript (plainGuessProtocolSpec Bool) := ⟨true, ⟨false, ()⟩⟩
    let tr₂ : Transcript (plainGuessProtocolSpec Bool) := ⟨true, ⟨true, ()⟩⟩
    ¬ ((rejectingPlainVerifier Bool).append
        (fun _ => rejectingPlainVerifier Bool)).validAcceptanceWithImpl
      (σ := Unit) QueryImpl.empty false
      (Generic.Transcript.append (plainGuessProtocolSpec Bool)
        (fun _ => plainGuessProtocolSpec Bool) tr₁ tr₂)
      {b | b = true} := by
  dsimp only
  intro h
  obtain ⟨_, _, _, _, _, _, hp, _, _, _⟩ :=
    (rejectingPlainVerifier Bool).validAcceptance_append
      (fun _ => rejectingPlainVerifier Bool) QueryImpl.empty false _ _ {b | b = true} h
  simp [rejectingPlainVerifier] at hp

end PlainAppend

/-! ### 2 & 3. Symbolic `n`-stage `StageChain.Composed.ofFinThen` RBR soundness and knowledge -/

section StageChainIterated

abbrev oracleGuessProtocolSpec (R : Type) : OracleProtocolSpec :=
  OracleProtocolSpec.message R fun _ => OracleProtocolSpec.challenge R OracleProtocolSpec.done

def oracleGuessVerifier (R : Type) [DecidableEq R] :
    OracleVerifier (oracleGuessProtocolSpec R) Bool Bool OracleBundle.empty OracleBundle.empty where
  verify stmt v := pure (stmt || decide (v.1 = v.2.1))
  outputMap _ _ := OracleMap.fst OracleBundle.empty _

def oracleGuessAccepts (R : Type) [DecidableEq R] :
    (oracleGuessVerifier R).Accepts where
  out stmt v _ := stmt || decide (v.1 = v.2.1)
  outQ stmt v := pure (stmt || decide (v.1 = v.2.1))
  simulateQ_outQ _ _ _ := rfl
  accepted _ _ _ _ h := (Option.some.inj h).symm

def oracleGuessDraw (R : Type) [SampleableType R] :
    (c : ChallengeNode oracleRoles (oracleGuessProtocolSpec R)) →
    ProbComp (challengeSpec oracleRoles (oracleGuessProtocolSpec R) c)
  | ⟨.inl ⟨⟩, h⟩ => nomatch h
  | ⟨.inr ⟨_, .inl ⟨⟩⟩, _⟩ => (SampleableType.selectElem : ProbComp R)
  | ⟨.inr ⟨_, .inr ⟨⟨⟩, n⟩⟩, _⟩ => n.elim

def oracleGuessState (R : Type) [DecidableEq R] :
    StateFunction oracleRoles (oracleGuessProtocolSpec R) (Bool × OracleBundle.empty.Data)
      {p | p.1 = true}
      (fun stmt tr => (oracleGuessVerifier R).validAcceptance stmt tr {p | p.1 = true}) where
  toFun {_} pathPrefix history stmt := match pathPrefix with
    | .root _ => stmt.1 = true
    | .down _ (.root _) => stmt.1 = true
    | .down _ (.down _ (.root _)) => (stmt.1 || decide (history.1.val = history.2.1.val)) = true
  emptyTranscript _ h := h
  proverMove pathPrefix _ _ ho hfalse _ := by
    cases pathPrefix with
    | root => exact hfalse
    | down _ tail =>
        cases tail with
        | root => cases ho
        | down _ tail' => cases tail'
  fullTranscript pathPrefix history stmt hfalse hacc := by
    cases pathPrefix with
    | down _ tail =>
        cases tail with
        | down _ tail' =>
            cases tail' with
            | root =>
                rcases history with ⟨⟨x, hx⟩, ⟨⟨r, hr⟩, ⟨⟩⟩⟩
                cases hx
                cases hr
                rw [OracleVerifier.validAcceptance_iff_verifyWith] at hacc
                rcases hacc with ⟨out, hsome, hout⟩
                simp only [OracleVerifier.verifyWith, oracleGuessVerifier, OptionT.run_pure,
                  simulateQ_pure, toView, PartialTranscriptAt.complete,
                  Generic.Transcript.mapMoves, eraseOracle, PathAlong.mapMoves] at hsome
                have hout' : out = true := hout
                rw [← Option.some.inj hsome] at hout'
                exact hfalse hout'

theorem oracleGuess_rbrSoundnessUsing {R : Type} [Fintype R] [DecidableEq R] [SampleableType R] :
    (oracleGuessVerifier R).rbrSoundnessUsing ⟨oracleGuessDraw R⟩
      {p : Bool × OracleBundle.empty.Data | p.1 = true}
      {p : Bool × OracleBundle.empty.Data | p.1 = true}
      (fun _ => ((1 : ℝ≥0) / Fintype.card R : ℝ≥0∞)) := by
  rw [OracleVerifier.rbrSoundnessUsing_iff]
  refine ⟨oracleGuessState R, ?_⟩
  intro stmt hnot a next pathPrefix hr history
  have hstmt : stmt.1 = false := by
    cases h : stmt.1
    · rfl
    · exact (hnot h).elim
  cases pathPrefix with
  | root => cases hr
  | down b tail =>
      cases tail with
      | root =>
          let x : R := history.1.val
          have hsample :
              sampleAt oracleRoles ⟨oracleGuessDraw R⟩ (.down b (.root _)) hr =
                ($ᵗ R : ProbComp R) :=
            LawfulFunctor.id_map _
          rw [hsample]
          refine le_trans (prEvent_mono _ _ (fun r : R => r = x) ?_) ?_
          · intro r ⟨_, hgood⟩
            change (stmt.1 || decide (x = r)) = true at hgood
            simp only [hstmt, Bool.false_or, decide_eq_true_eq] at hgood
            exact hgood.symm
          · rw [SampleableType.prEvent_uniformSample_eq_singleton]
            simp [one_div]
      | down _ tail' => cases tail'

def guessUniformStage (R : Type) [DecidableEq R] [SampleableType R] (n : ℕ) (i : Fin n) :
    StageChain.UniformStage (fun _ : Fin (n + 1) => Bool) (fun _ => OracleBundle.empty) i where
  protocol := oracleGuessProtocolSpec R
  verifier := oracleGuessVerifier R
  draw := oracleGuessDraw R
  accepts := oracleGuessAccepts R

/-- Symbolic `n`-round iterated `StageChain.Composed.ofFinThen` built from `guessUniformStage`. -/
def guessIteratedChain (R : Type) [DecidableEq R] [SampleableType R] (n : ℕ) :
    StageChain.Composed Bool OracleBundle.empty Bool OracleBundle.empty :=
  StageChain.Composed.ofFinThen n (guessUniformStage R n) (.nil OracleBundle.empty)

private theorem combineDraw_const {P : PFunctor} (roles : PFunctor.Lens P rolePoly0)
    {α : Type} (c : α) :
    (protocol₁ : FreeM P Unit) → (protocol₂ : Path protocol₁ → FreeM P Unit) →
    ∀ ch : ChallengeNode roles (protocol₁.append protocol₂),
      combineDraw (m := fun _ => α) roles protocol₁ protocol₂
        (fun _ => c) (fun _ _ => c) ch = c
  | .pure _, _, _ => rfl
  | .liftBind _ _, _, ⟨.inl _, _⟩ => rfl
  | .liftBind _ next, protocol₂, ⟨.inr ⟨b, ch⟩, h⟩ =>
      combineDraw_const roles c (next b) (fun path => protocol₂ ⟨b, path⟩) ⟨ch, h⟩

private theorem combineDraw_const_fn {P : PFunctor} (roles : PFunctor.Lens P rolePoly0)
    {α : Type} (c : α) (protocol₁ : FreeM P Unit) (protocol₂ : Path protocol₁ → FreeM P Unit)
    (f₁ : ChallengeNode roles protocol₁ → α) (hf₁ : f₁ = fun _ => c)
    (f₂ : (path : Path protocol₁) → ChallengeNode roles (protocol₂ path) → α)
    (hf₂ : ∀ path, f₂ path = fun _ => c)
    (ch : ChallengeNode roles (protocol₁.append protocol₂)) :
    combineDraw (m := fun _ => α) roles protocol₁ protocol₂ f₁ f₂ ch = c := by
  subst hf₁
  have hf₂' : f₂ = fun _ _ => c := funext hf₂
  subst hf₂'
  exact combineDraw_const roles c protocol₁ protocol₂ ch

private theorem rbrSoundnessStages_ofFinThen_error_const {StmtOut : Type}
    {outputOracles : OracleBundle} {finalLang : Set (OracleVerifier.Output StmtOut outputOracles)}
    (c : ℝ≥0∞) :
    ∀ (n : ℕ) {S : Fin (n + 1) → Type} {B : Fin (n + 1) → OracleBundle}
      (st : (i : Fin n) → StageChain.UniformStage S B i)
      (L : (i : Fin (n + 1)) → Set (S i × (B i).Data))
      (hsound : ∀ i : Fin n,
        (st i).verifier.rbrSoundnessUsing ⟨(st i).draw⟩ (L i.castSucc) (L i.succ) (fun _ => c))
      (tail : StageChain.Composed (S (Fin.last n)) (B (Fin.last n)) StmtOut outputOracles)
      (tailS : StageChain.RbrSoundnessStages finalLang tail.chain (L (Fin.last n))),
      tailS.error = (fun _ => c) →
      (StageChain.RbrSoundnessStages.ofFinThen n st L (fun _ _ => c) hsound tail tailS).error =
        fun _ => c
  | 0, _, _, _, _, _, _, _, htail => htail
  | n + 1, _, _, st, L, hsound, tail, tailS, htail => by
      ext ch
      exact combineDraw_const_fn oracleRoles c (st 0).protocol _ (fun _ => c) rfl _
        (fun _ => rbrSoundnessStages_ofFinThen_error_const c n
          (fun i => (st i.succ).shift) (fun i => L i.succ) (fun i => hsound i.succ)
          tail tailS htail)
        ch

/-- RBR soundness of `guessIteratedChain R n` for every symbolic `n : ℕ`, with per-node upper
bound `1 / Fintype.card R`. -/
theorem guessIteratedChain_rbrSoundnessUsing {R : Type} [Fintype R] [DecidableEq R]
    [SampleableType R]
    (n : ℕ) :
    (guessIteratedChain R n).verifier.rbrSoundnessUsing
      ⟨(guessIteratedChain R n).chain.draw⟩
      {p : Bool × OracleBundle.empty.Data | p.1 = true}
      {p : Bool × OracleBundle.empty.Data | p.1 = true}
      (fun _ => ((1 : ℝ≥0) / Fintype.card R : ℝ≥0∞)) := by
  let S : StageChain.RbrSoundnessStages {p : Bool × OracleBundle.empty.Data | p.1 = true}
      (guessIteratedChain R n).chain {p : Bool × OracleBundle.empty.Data | p.1 = true} :=
    StageChain.RbrSoundnessStages.ofFinThen n (guessUniformStage R n)
      (fun _ => {p | p.1 = true})
      (fun _ _ => ((1 : ℝ≥0) / Fintype.card R : ℝ≥0∞))
      (fun _ => oracleGuess_rbrSoundnessUsing)
      (.nil OracleBundle.empty) .nil
  have herror : S.error = fun _ => ((1 : ℝ≥0) / Fintype.card R : ℝ≥0∞) :=
    rbrSoundnessStages_ofFinThen_error_const ((1 : ℝ≥0) / Fintype.card R : ℝ≥0∞) n
      (guessUniformStage R n) (fun _ => {p | p.1 = true}) (fun _ => oracleGuess_rbrSoundnessUsing)
      (.nil OracleBundle.empty) .nil (by ext ch; exact ch.val.elim)
  have h := S.composed (guessIteratedChain R n)
  rw [herror] at h
  exact h

def oracleGuessKS (R : Type) [DecidableEq R] :
    KnowledgeStateFunction oracleRoles (oracleGuessProtocolSpec R) (Bool × OracleBundle.empty.Data)
      (fun _ _ => Bool) (fun _ => Bool) (fun stmt w => stmt.1 = true ∧ w = true)
      (fun stmt tr w =>
        (oracleGuessVerifier R).validAcceptance stmt tr {out | out.1 = true ∧ w = true}) where
  Witness _ {_} _ _ := Bool
  toFun stmt {_} pathPrefix history w := match pathPrefix with
    | .root _ => stmt.1 = true ∧ w = true
    | .down _ (.root _) => stmt.1 = true ∧ w = true
    | .down _ (.down _ (.root _)) =>
        (stmt.1 || decide (history.1.val = history.2.1.val)) = true ∧ w = true
  extractRoot _ w := some w
  extractStep _ {_ _} _ _ _ w := w
  extractLeaf _ _ _ w := w
  emptyTranscript _ w h := ⟨w, rfl, h⟩
  proverMove pathPrefix _ _ ho _ _ hgood := by
    cases pathPrefix with
    | root => exact hgood
    | down _ tail =>
        cases tail with
        | root => cases ho
        | down _ tail' => cases tail'
  fullTranscript pathPrefix history stmt _ hacc := by
    cases pathPrefix with
    | down _ tail =>
        cases tail with
        | down _ tail' =>
            cases tail' with
            | root =>
                rcases history with ⟨⟨x, hx⟩, ⟨⟨r, hr⟩, ⟨⟩⟩⟩
                cases hx
                cases hr
                rw [OracleVerifier.validAcceptance_iff_verifyWith] at hacc
                rcases hacc with ⟨out, hsome, hout⟩
                simp only [OracleVerifier.verifyWith, oracleGuessVerifier, OptionT.run_pure,
                  simulateQ_pure, toView, PartialTranscriptAt.complete,
                  Generic.Transcript.mapMoves, eraseOracle, PathAlong.mapMoves] at hsome
                have hout' : out = true := hout.1
                rw [← Option.some.inj hsome] at hout'
                exact ⟨hout', hout.2⟩

theorem oracleGuess_rbrKnowledgeSoundnessUsing {R : Type} [Fintype R] [DecidableEq R]
    [SampleableType R] :
    (oracleGuessVerifier R).rbrKnowledgeSoundnessUsing
      ⟨oracleGuessDraw R⟩
      {q : _ × Bool | q.1.1 = true ∧ q.2 = true}
      {q : _ × Bool | q.1.1 = true ∧ q.2 = true}
        (fun _ => ((1 : ℝ≥0) / Fintype.card R : ℝ≥0∞)) := by
  rw [OracleVerifier.rbrKnowledgeSoundnessUsing_iff]
  refine ⟨oracleGuessKS R, ?_⟩
  intro stmt a next pathPrefix hr history
  cases pathPrefix with
  | root => cases hr
  | down b tail =>
      cases tail with
      | root =>
          let x : R := history.1.val
          have hsample :
              sampleAt oracleRoles ⟨oracleGuessDraw R⟩ (.down b (.root _)) hr =
                ($ᵗ R : ProbComp R) :=
            LawfulFunctor.id_map _
          rw [hsample]
          by_cases hstmt : stmt.1 = true
          · exact le_of_eq_of_le
              (prEvent_eq_zero_of_forall_not _ _ fun _ ⟨w, hbad, hgood⟩ =>
                hbad ⟨hstmt, hgood.2⟩)
              zero_le
          · have hfalse : stmt.1 = false := by
              cases h : stmt.1 <;> simp_all
            refine le_trans (prEvent_mono _ _ (fun r : R => r = x) ?_) ?_
            · rintro r ⟨_, _, hgood⟩
              change (stmt.1 || decide (x = r)) = true ∧ _ = true at hgood
              have hgood' := hgood.1
              simp only [hfalse, Bool.false_or, decide_eq_true_eq] at hgood'
              exact hgood'.symm
            · rw [SampleableType.prEvent_uniformSample_eq_singleton]
              simp [one_div]
      | down _ tail' => cases tail'

private theorem rbrKnowledgeStages_ofFinThen_error_const {StmtOut : Type}
    {outputOracles : OracleBundle} {Wfin : Type}
    {relFin : Set (OracleVerifier.Output StmtOut outputOracles × Wfin)} (c : ℝ≥0∞) :
    ∀ (n : ℕ) {S : Fin (n + 1) → Type} {B : Fin (n + 1) → OracleBundle}
      (st : (i : Fin n) → StageChain.UniformStage S B i)
      (W : Fin (n + 1) → Type)
      (R : (i : Fin (n + 1)) → Set (OracleVerifier.Output (S i) (B i) × W i))
      (hks : ∀ i : Fin n,
        (st i).verifier.rbrKnowledgeSoundnessUsing
          ⟨(st i).draw⟩
          (R i.castSucc) (R i.succ) (fun _ => c))
      (tail : StageChain.Composed (S (Fin.last n)) (B (Fin.last n)) StmtOut outputOracles)
      (tailK : StageChain.RbrKnowledgeStages relFin tail.chain (W (Fin.last n)) (R (Fin.last n))),
      tailK.error = (fun _ => c) →
      (StageChain.RbrKnowledgeStages.ofFinThen n st W R (fun _ _ => c) hks tail tailK).error =
        fun _ => c
  | 0, _, _, _, _, _, _, _, _, htail => htail
  | n + 1, _, _, st, W, R, hks, tail, tailK, htail => by
      ext ch
      exact combineDraw_const_fn oracleRoles c (st 0).protocol _ (fun _ => c) rfl _
        (fun _ => rbrKnowledgeStages_ofFinThen_error_const c n
          (fun i => (st i.succ).shift) (W ∘ Fin.succ) (fun i => R i.succ)
          (fun i => hks i.succ) tail tailK htail)
        ch

/-- RBR knowledge soundness of `guessIteratedChain R n` for every symbolic `n : ℕ`, with non-trivial
`Bool` witness transport and per-node upper bound `1 / Fintype.card R`. -/
theorem guessIteratedChain_rbrKnowledgeSoundnessUsing {R : Type} [Fintype R] [DecidableEq R]
    [SampleableType R] (n : ℕ) :
    (guessIteratedChain R n).verifier.rbrKnowledgeSoundnessUsing
      ⟨(guessIteratedChain R n).chain.draw⟩
      {q : _ × Bool | q.1.1 = true ∧ q.2 = true}
      {q : _ × Bool | q.1.1 = true ∧ q.2 = true}
      (fun _ => ((1 : ℝ≥0) / Fintype.card R : ℝ≥0∞)) := by
  let K : StageChain.RbrKnowledgeStages {q : _ × Bool | q.1.1 = true ∧ q.2 = true}
      (guessIteratedChain R n).chain Bool {q : _ × Bool | q.1.1 = true ∧ q.2 = true} :=
    StageChain.RbrKnowledgeStages.ofFinThen n (guessUniformStage R n)
      (fun _ => Bool) (fun _ => {q | q.1.1 = true ∧ q.2 = true})
      (fun _ _ => ((1 : ℝ≥0) / Fintype.card R : ℝ≥0∞))
      (fun _ => oracleGuess_rbrKnowledgeSoundnessUsing)
      (.nil OracleBundle.empty) .nil
  have herror : K.error = fun _ => ((1 : ℝ≥0) / Fintype.card R : ℝ≥0∞) :=
    rbrKnowledgeStages_ofFinThen_error_const ((1 : ℝ≥0) / Fintype.card R : ℝ≥0∞) n
      (guessUniformStage R n) (fun _ => Bool) (fun _ => {q | q.1.1 = true ∧ q.2 = true})
      (fun _ => oracleGuess_rbrKnowledgeSoundnessUsing) (.nil OracleBundle.empty) .nil
      (by ext ch; exact ch.val.elim)
  have h := K.composed (guessIteratedChain R n)
  rw [herror] at h
  exact h

def taggedGuessVerifier (R : Type) [DecidableEq R] :
    OracleVerifier (oracleGuessProtocolSpec R) (Bool × Bool) (Bool × Bool)
      OracleBundle.empty OracleBundle.empty where
  verify stmt v := pure (stmt.1 || decide (v.1 = v.2.1), stmt.2)
  outputMap _ _ := OracleMap.fst OracleBundle.empty _

def taggedGuessAccepts (R : Type) [DecidableEq R] :
    (taggedGuessVerifier R).Accepts where
  out stmt v _ := (stmt.1 || decide (v.1 = v.2.1), stmt.2)
  outQ stmt v := pure (stmt.1 || decide (v.1 = v.2.1), stmt.2)
  simulateQ_outQ _ _ _ := rfl
  accepted _ _ _ _ h := (Option.some.inj h).symm

def taggedGuessKS (R : Type) [DecidableEq R] {WitIn W : Type}
    (mkIn : Bool → WitIn) (relIn : Bool → WitIn → Prop)
    (hmkIn : ∀ b, relIn b (mkIn b))
    (relOut : Bool → W → Prop) (outTag : W → Bool)
    (houtTag : ∀ b w, relOut b w → outTag w = b) :
    KnowledgeStateFunction oracleRoles (oracleGuessProtocolSpec R)
      ((Bool × Bool) × OracleBundle.empty.Data)
      (fun _ _ => W) (fun _ => WitIn)
      (fun stmt w => stmt.1.1 = true ∧ relIn stmt.1.2 w)
      (fun stmt tr w =>
        (taggedGuessVerifier R).validAcceptance stmt tr
          {out | out.1.1 = true ∧ relOut out.1.2 w}) where
  Witness _ {_} _ _ := Bool
  toFun stmt {_} pathPrefix history b := match pathPrefix with
    | .root _ => stmt.1.1 = true ∧ b = stmt.1.2
    | .down _ (.root _) => stmt.1.1 = true ∧ b = stmt.1.2
    | .down _ (.down _ (.root _)) =>
        (stmt.1.1 || decide (history.1.val = history.2.1.val)) = true ∧ b = stmt.1.2
  extractRoot _ b := some (mkIn b)
  extractStep _ {_ _} _ _ _ b := b
  extractLeaf _ _ _ w := outTag w
  emptyTranscript stmt b h := ⟨mkIn b, rfl, h.1, h.2 ▸ hmkIn stmt.1.2⟩
  proverMove pathPrefix _ _ ho _ _ hgood := by
    cases pathPrefix with
    | root => exact hgood
    | down _ tail =>
        cases tail with
        | root => cases ho
        | down _ tail' => cases tail'
  fullTranscript pathPrefix history stmt w hacc := by
    cases pathPrefix with
    | down _ tail =>
        cases tail with
        | down _ tail' =>
            cases tail' with
            | root =>
                rcases history with ⟨⟨x, hx⟩, ⟨⟨r, hr⟩, ⟨⟩⟩⟩
                cases hx
                cases hr
                rw [OracleVerifier.validAcceptance_iff_verifyWith] at hacc
                rcases hacc with ⟨out, hsome, hout⟩
                simp only [OracleVerifier.verifyWith, taggedGuessVerifier, OptionT.run_pure,
                  simulateQ_pure, toView, PartialTranscriptAt.complete,
                  Generic.Transcript.mapMoves, eraseOracle, PathAlong.mapMoves] at hsome
                have hpair := Option.some.inj hsome
                have hout1 : out.1 = true := hout.1
                have hout2 : out.2 = stmt.1.2 := (congrArg Prod.snd hpair).symm
                rw [← congrArg Prod.fst hpair] at hout1
                exact ⟨hout1, houtTag _ w (hout2 ▸ hout.2)⟩

theorem taggedGuess_rbrKnowledgeSoundnessUsing {R : Type} [Fintype R] [DecidableEq R]
    [SampleableType R] {WitIn W : Type}
    (mkIn : Bool → WitIn) (relIn : Bool → WitIn → Prop)
    (hmkIn : ∀ b, relIn b (mkIn b))
    (relOut : Bool → W → Prop) (outTag : W → Bool)
    (houtTag : ∀ b w, relOut b w → outTag w = b) :
    (taggedGuessVerifier R).rbrKnowledgeSoundnessUsing
      ⟨oracleGuessDraw R⟩
      {q | q.1.1.1 = true ∧ relIn q.1.1.2 q.2}
      {q | q.1.1.1 = true ∧ relOut q.1.1.2 q.2}
      (fun _ => ((1 : ℝ≥0) / Fintype.card R : ℝ≥0∞)) := by
  rw [OracleVerifier.rbrKnowledgeSoundnessUsing_iff]
  refine ⟨taggedGuessKS R mkIn relIn hmkIn relOut outTag houtTag, ?_⟩
  intro stmt a next pathPrefix hr history
  cases pathPrefix with
  | root => cases hr
  | down b tail =>
      cases tail with
      | root =>
          let x : R := history.1.val
          have hsample :
              sampleAt oracleRoles ⟨oracleGuessDraw R⟩ (.down b (.root _)) hr =
                ($ᵗ R : ProbComp R) :=
            LawfulFunctor.id_map _
          rw [hsample]
          by_cases hstmt : stmt.1.1 = true
          · exact le_of_eq_of_le
              (prEvent_eq_zero_of_forall_not _ _ fun _ ⟨w, hbad, hgood⟩ =>
                hbad ⟨hstmt, hgood.2⟩)
              zero_le
          · have hfalse : stmt.1.1 = false := by
              cases h : stmt.1.1 <;> simp_all
            refine le_trans (prEvent_mono _ _ (fun r : R => r = x) ?_) ?_
            · rintro r ⟨_, _, hgood⟩
              change (stmt.1.1 || decide (x = r)) = true ∧ _ = stmt.1.2 at hgood
              have hgood' := hgood.1
              simp only [hfalse, Bool.false_or, decide_eq_true_eq] at hgood'
              exact hgood'.symm
            · rw [SampleableType.prEvent_uniformSample_eq_singleton]
              simp [one_div]
      | down _ tail' => cases tail'

-- Keep the protocols abstract while checking the two witness maps.
private theorem appendTagged {p₁ p₂ : OracleProtocolSpec}
    (V₁ : OracleVerifier p₁ (Bool × Bool) (Bool × Bool) OracleBundle.empty OracleBundle.empty)
    (V₂ : OracleVerifier p₂ (Bool × Bool) (Bool × Bool) OracleBundle.empty OracleBundle.empty)
    (compatible : V₁.OutputCompatibility (fun _ => V₂)) (acc : V₁.Accepts)
    {draw₁ : QueryImpl (challengeSpec oracleRoles p₁) ProbComp}
    {draw₂ : QueryImpl (challengeSpec oracleRoles p₂) ProbComp}
    {ε₁ : ChallengeNode oracleRoles p₁ → ℝ≥0∞}
    {ε₂ : ChallengeNode oracleRoles p₂ → ℝ≥0∞}
    (h₁ : V₁.rbrKnowledgeSoundnessUsing
      draw₁ {q : _ × (Bool × ℕ) | q.1.1.1 = true ∧ q.2 = (q.1.1.2, 1)}
      {q : _ × (ℕ × Bool) | q.1.1.1 = true ∧ q.2 = (1, q.1.1.2)} ε₁)
    (h₂ : V₂.rbrKnowledgeSoundnessUsing
      draw₂ {q : _ × Option Bool | q.1.1.1 = true ∧ q.2 = some q.1.1.2}
      {q : _ × (Bool × Unit) | q.1.1.1 = true ∧ q.2 = (q.1.1.2, ())} ε₂) :
    (V₁.append (fun _ => V₂) compatible).rbrKnowledgeSoundnessUsing
      ⟨combineDraw oracleRoles p₁ (fun _ => p₂) draw₁ (fun _ => draw₂)⟩
      {q : _ × (Bool × ℕ) | q.1.1.1 = true ∧ q.2 = (q.1.1.2, 1)}
      {q : _ × (Bool × ℕ × Unit) | q.1.1.1 = true ∧ q.2 = (q.1.1.2, 1, ())}
      (combineDraw (m := fun _ => ℝ≥0∞) oracleRoles p₁ (fun _ => p₂) ε₁ (fun _ => ε₂)) := by
  rw [OracleVerifier.rbrKnowledgeSoundnessUsing_iff] at h₁ h₂ ⊢
  let gate := fun tr₁ stmt => V₁.validAcceptance stmt tr₁ {y | y = acc.claim stmt tr₁}
  refine Interactive.rbrKnowledgeSoundnessUsing_append oracleRoles
    (protocol₁ := p₁) (protocol₂ := fun _ => p₂)
    (draw₁ := draw₁) (draw₂ := fun _ => draw₂) (ε₁ := ε₁) (ε₂ := fun _ => ε₂)
    (relMid := fun tr₁ stmt w => gate tr₁ stmt ∧ ∃ v : Option Bool,
      ((acc.claim stmt tr₁).1.1 = true ∧ v = some (acc.claim stmt tr₁).1.2) ∧
      (1, v.getD false) = w) h₁ ?_ ?_
  · intro tr₁
    obtain ⟨F, hF⟩ := h₂
    refine ⟨(F.comap (fun stmt => acc.claim stmt tr₁) (fun _ v => (1, v.getD false))
      (fun _ _ w => (w.1, w.2.2))
      (W' := fun _ _ => Bool × ℕ × Unit) (WitIn' := fun _ => ℕ × Bool)
      (validOutput' := fun stmt tr₂ w => (V₁.append (fun _ => V₂) compatible).validAcceptance stmt
        (Generic.Transcript.append p₁ (fun _ => p₂) tr₁ tr₂)
        {out | out.1.1 = true ∧ w = (out.1.2, 1, ())}) ?_).condition (gate tr₁) ?_,
      fun stmt => KnowledgeStateFunction.BoundedAt.condition (hF (acc.claim stmt tr₁))⟩
    · intro stmt tr₂ w h
      obtain ⟨out, ho, ht, hw⟩ :=
        (V₁.validAcceptance_append_split (fun _ => V₂) compatible acc _ stmt tr₁ tr₂ h).2
      exact ⟨out, ho, ht, by rw [hw]⟩
    · intro stmt tr₂ w h
      exact ⟨(V₁.validAcceptance_append_split (fun _ => V₂) compatible acc _ stmt tr₁ tr₂ h).1, h⟩
  · rintro tr₁ stmt _ ⟨hg, v, ⟨ht, rfl⟩, rfl⟩
    obtain ⟨_, ha, rfl⟩ := hg
    exact ⟨_, ha, ht, rfl⟩

private def taggedCompatibility (R₁ R₂ : Type) [DecidableEq R₁] [DecidableEq R₂] :
    (taggedGuessVerifier R₁).OutputCompatibility (fun _ => taggedGuessVerifier R₂) :=
  OracleVerifier.OutputCompatibility.ofQueried _ _
    (fun stmt v => (taggedGuessAccepts R₁).outQ stmt (Generic.Transcript.split _ _ v).1)
    (fun stmt v => (taggedGuessAccepts R₁).out stmt (Generic.Transcript.split _ _ v).1)
    (fun _ _ _ => (taggedGuessAccepts R₁).simulateQ_outQ _ _ _)
    (fun _ _ _ _ h => (taggedGuessAccepts R₁).accepted _ _ _ _ h)

/-- Two-stage heterogeneous `Interactive.rbrKnowledgeSoundnessUsing_append` test with distinct
challenge types, four distinct witness types (`Bool × ℕ`, `ℕ × Bool`, `Option Bool`,
`Bool × ℕ × Unit`), statement-dependent non-constant witness relations, and non-identity witness
maps. -/
theorem twoStageDistinct_rbrKnowledgeSoundnessUsing {R₁ R₂ : Type} [Fintype R₁] [Fintype R₂]
    [DecidableEq R₁] [DecidableEq R₂] [SampleableType R₁] [SampleableType R₂] :
    ((taggedGuessVerifier R₁).append (fun _ => taggedGuessVerifier R₂)
        (taggedCompatibility R₁ R₂)).rbrKnowledgeSoundnessUsing
      ⟨combineDraw oracleRoles (oracleGuessProtocolSpec R₁) (fun _ => oracleGuessProtocolSpec R₂)
        (oracleGuessDraw R₁) (fun _ => oracleGuessDraw R₂)⟩
      {q : _ × (Bool × ℕ) | q.1.1.1 = true ∧ q.2 = (q.1.1.2, 1)}
      {q : _ × (Bool × ℕ × Unit) | q.1.1.1 = true ∧ q.2 = (q.1.1.2, 1, ())}
      (combineDraw (m := fun _ => ℝ≥0∞) oracleRoles (oracleGuessProtocolSpec R₁)
        (fun _ => oracleGuessProtocolSpec R₂)
        (fun _ => ((1 : ℝ≥0) / Fintype.card R₁ : ℝ≥0∞))
        (fun _ _ => ((1 : ℝ≥0) / Fintype.card R₂ : ℝ≥0∞))) := by
  have h₁ := taggedGuess_rbrKnowledgeSoundnessUsing (R := R₁)
    (WitIn := Bool × ℕ) (W := ℕ × Bool)
    (fun b => (b, 1)) (fun b w => w = (b, 1)) (fun _ => rfl)
    (fun b w => w = (1, b)) Prod.snd (fun _ _ h => congrArg Prod.snd h)
  have h₂ := taggedGuess_rbrKnowledgeSoundnessUsing (R := R₂)
    (WitIn := Option Bool) (W := Bool × Unit)
    some (fun b w => w = some b) (fun _ => rfl)
    (fun b w => w = (b, ())) Prod.fst (fun _ _ h => congrArg Prod.fst h)
  exact appendTagged (taggedGuessVerifier R₁) (taggedGuessVerifier R₂)
    (taggedCompatibility R₁ R₂) (taggedGuessAccepts R₁)
    (draw₁ := ⟨oracleGuessDraw R₁⟩) (draw₂ := ⟨oracleGuessDraw R₂⟩)
    (ε₁ := fun _ => ((1 : ℝ≥0) / Fintype.card R₁ : ℝ≥0∞))
    (ε₂ := fun _ => ((1 : ℝ≥0) / Fintype.card R₂ : ℝ≥0∞)) h₁ h₂

/-- Concrete `Fin 2` then `Fin 3` instantiation of `twoStageDistinct_rbrKnowledgeSoundnessUsing`,
checking the distinct error bounds `1 / 2 < 1` and `1 / 3 < 1` at the two challenge nodes. -/
noncomputable def twoStageFin2Fin3Error :
    ChallengeNode oracleRoles ((oracleGuessProtocolSpec (Fin 2)).append
      (fun _ => oracleGuessProtocolSpec (Fin 3))) → ℝ≥0∞ :=
  combineDraw (m := fun _ => ℝ≥0∞) oracleRoles (oracleGuessProtocolSpec (Fin 2))
    (fun _ => oracleGuessProtocolSpec (Fin 3))
    (fun _ => ((1 : ℝ≥0) / Fintype.card (Fin 2) : ℝ≥0∞))
    (fun _ _ => ((1 : ℝ≥0) / Fintype.card (Fin 3) : ℝ≥0∞))

theorem twoStageFin2Fin3_rbrKnowledgeSoundnessUsing :
    ((taggedGuessVerifier (Fin 2)).append (fun _ => taggedGuessVerifier (Fin 3))
        (taggedCompatibility (Fin 2) (Fin 3))).rbrKnowledgeSoundnessUsing
      ⟨combineDraw oracleRoles (oracleGuessProtocolSpec (Fin 2))
        (fun _ => oracleGuessProtocolSpec (Fin 3))
        (oracleGuessDraw (Fin 2)) (fun _ => oracleGuessDraw (Fin 3))⟩
      {q : _ × (Bool × ℕ) | q.1.1.1 = true ∧ q.2 = (q.1.1.2, 1)}
      {q : _ × (Bool × ℕ × Unit) | q.1.1.1 = true ∧ q.2 = (q.1.1.2, 1, ())}
      twoStageFin2Fin3Error :=
  twoStageDistinct_rbrKnowledgeSoundnessUsing (R₁ := Fin 2) (R₂ := Fin 3)

example (x₁ : Fin 2) :
    twoStageFin2Fin3Error ⟨.inr ⟨x₁, .inl ⟨⟩⟩, rfl⟩ = ((1 : ℝ≥0) / 2 : ℝ≥0∞) := by
  simp [twoStageFin2Fin3Error, combineDraw]

example (x₁ : Fin 2) (x₂ : Fin 3) :
    twoStageFin2Fin3Error
      ⟨.inr ⟨x₁, .inr ⟨(), .inr ⟨x₂, .inl ⟨⟩⟩⟩⟩, rfl⟩ = ((1 : ℝ≥0) / 3 : ℝ≥0∞) := by
  simp [twoStageFin2Fin3Error, combineDraw]

example : ((1 : ℝ≥0) / 2 : ℝ≥0∞) < 1 ∧ ((1 : ℝ≥0) / 3 : ℝ≥0∞) < 1 := by
  constructor <;> norm_num

end StageChainIterated

/-! ### 4. Count-down iteration with errors below one

The chain `guessDownChain R k` runs `k` guessing stages. Segment `i` guesses in `R i`, and the
segment added last runs first.
Over `Fin 4` every challenge has error `1 / 4`, every path meets exactly `2` challenges when
`k = 2`, and the soundness error is `2 • (1 / 4) = 1 / 2`. Over `R k = Fin (k + 2)` the two
stages of the `k = 2` chain have different errors, so the node-by-node values check that the
chain's error takes each challenge's error from the stage that draws it. -/

section CountDown

variable (R : ℕ → Type) [∀ k, DecidableEq (R k)] [∀ k, SampleableType (R k)]

/-- Segment `k` of the count-down guessing chain: the guessing stage over `R k`, put in front of
the chain `t` by `StageChain.Composed.consFreeSeg`. -/
def guessDownSeg (k : ℕ)
    (t : StageChain.Composed Bool OracleBundle.empty Bool OracleBundle.empty) (ht : t.Free) :
    (c : StageChain.Composed Bool OracleBundle.empty Bool OracleBundle.empty) × c.Free :=
  StageChain.Composed.consFreeSeg (oracleGuessProtocolSpec (R k)) (oracleGuessVerifier (R k))
    (oracleGuessDraw (R k)) (oracleGuessAccepts (R k))
    (fun _ => OracleMap.fst OracleBundle.empty _) (fun _ => rfl) t ht

/-- The count-down guessing chain with `k` segments in front of the empty chain, built by
`StageChain.Composed.iterateDownFree`. It runs the guess over `R (k - 1)` first and the guess over
`R 0` last. -/
def guessDownChain (k : ℕ) :
    StageChain.Composed Bool OracleBundle.empty Bool OracleBundle.empty :=
  (StageChain.Composed.iterateDownFree (StmtIn := fun _ => Bool)
    (B := fun _ => OracleBundle.empty) (guessDownSeg R) (.nil OracleBundle.empty)
    (StageChain.Composed.nil_free OracleBundle.empty) k).1

/-- The language of every boundary of the guessing chains: the statement is `true`. -/
abbrev guessLang : Set (Bool × OracleBundle.empty.Data) := {p | p.1 = true}

/-- Every path of one guessing stage meets exactly one challenge, by
`card_challengeNodesOn_sender`, `card_challengeNodesOn_receiver` and `challengeNodesOn_pure`. -/
theorem card_challengeNodesOn_oracleGuessProtocolSpec (X : Type)
    (path : Path (oracleGuessProtocolSpec X)) :
    (challengeNodesOn oracleRoles (oracleGuessProtocolSpec X) path).card = 1 := by
  rcases path with ⟨x, ⟨u, ⟨⟩⟩⟩
  rw [card_challengeNodesOn_sender rfl, card_challengeNodesOn_receiver rfl,
    challengeNodesOn_pure]
  rfl

/-- Every path of `guessDownChain R k` meets at most `k` challenges:
`card_challengeNodesOn_countdown_le` with one challenge per stage and none after the last. -/
theorem guessDownChain_card_le (k : ℕ) (path : Path (guessDownChain R k).chain.protocolSpec) :
    (challengeNodesOn oracleRoles (guessDownChain R k).chain.protocolSpec path).card ≤ k := by
  have h := card_challengeNodesOn_countdown_le (roles := oracleRoles)
    (fun k => (guessDownChain R k).chain.protocolSpec) (fun k => oracleGuessProtocolSpec (R k))
    (fun _ => rfl) (fun _ => 1) 0
    (fun k path => (card_challengeNodesOn_oracleGuessProtocolSpec (R k) path).le)
    (fun _ => Nat.le_of_eq rfl) k path
  simpa using h

variable [∀ k, Fintype (R k)]

/-- The RBR stage builder of the count-down guessing chain: the guessing stage over `R k`, with
error `1 / |R k|` from `oracleGuess_rbrSoundnessUsing`, in front of the stages `T`. -/
noncomputable def guessDownStep (k : ℕ)
    (T : StageChain.RbrSoundnessStages guessLang (guessDownChain R k).chain guessLang) :
    StageChain.RbrSoundnessStages guessLang (guessDownChain R (k + 1)).chain guessLang :=
  .cons guessLang (oracleGuessAccepts (R k))
    (fun _ => ((1 : ℝ≥0) / Fintype.card (R k) : ℝ≥0∞)) oracleGuess_rbrSoundnessUsing fun _ => T

/-- The RBR stages of `guessDownChain R k`, built by `StageChain.RbrSoundnessStages.iterateDown`
from `guessDownStep`. -/
noncomputable def guessDownStages : (k : ℕ) →
    StageChain.RbrSoundnessStages guessLang (guessDownChain R k).chain guessLang :=
  StageChain.RbrSoundnessStages.iterateDown (guessDownStep R) .nil

/-- If every stage error `1 / |R k|` is at most `e`, every stage of `guessDownStages R k` has
error at most `e`, by `StageChain.RbrSoundnessStages.iterateDown_errorsLE`. -/
theorem guessDownStages_errorsLE {e : ℝ≥0∞}
    (he : ∀ k, ((1 : ℝ≥0) / Fintype.card (R k) : ℝ≥0∞) ≤ e) (k : ℕ) :
    (guessDownStages R k).StageErrorsLE e :=
  StageChain.RbrSoundnessStages.iterateDown_errorsLE (guessDownStep R) .nil
    (fun k _ hT => ⟨fun _ => he k, fun _ => hT⟩) trivial k

end CountDown

/-- Over `Fin 4`, every stage of the count-down guessing chain has error at most `1 / 4`, for
every number of segments `k`. -/
theorem guessDownFin4_errorsLE (k : ℕ) :
    (guessDownStages (fun _ => Fin 4) k).StageErrorsLE (1 / 4) :=
  guessDownStages_errorsLE _ (fun _ => by simp) k

/-- Over `Fin 4`, the count-down guessing chain's error is at most `1 / 4` at every challenge, by
`StageChain.RbrSoundnessStages.error_le`. -/
theorem guessDownFin4_error_le (k : ℕ)
    (ch : ChallengeNode oracleRoles (guessDownChain (fun _ => Fin 4) k).chain.protocolSpec) :
    (guessDownStages (fun _ => Fin 4) k).error ch ≤ 1 / 4 :=
  (guessDownStages (fun _ => Fin 4) k).error_le (guessDownFin4_errorsLE k) ch

/-- The `1 / 4` bound of `guessDownFin4_error_le` is attained: at the first challenge of the
two-segment chain over `Fin 4`, after the message `x₁`, the error is exactly `1 / 4`. -/
theorem guessDownFin4_error_first (x₁ : Fin 4) :
    (guessDownStages (fun _ => Fin 4) 2).error ⟨.inr ⟨x₁, .inl ⟨⟩⟩, rfl⟩ = 1 / 4 := by
  change ((1 : ℝ≥0) / Fintype.card (Fin 4) : ℝ≥0∞) = 1 / 4
  simp

/-- The `k` bound of `guessDownChain_card_le` is attained: every path of the two-segment chain
over `Fin 4` meets exactly `2` challenges. -/
theorem guessDownFin4_card_two
    (path : Path (guessDownChain (fun _ => Fin 4) 2).chain.protocolSpec) :
    (challengeNodesOn oracleRoles (guessDownChain (fun _ => Fin 4) 2).chain.protocolSpec
      path).card = 2 := by
  rcases path with ⟨x₁, u₁, x₂, u₂, p⟩
  rfl

/-- Soundness of the `k`-segment guessing chain over `Fin 4` with error `k • (1 / 4)`, from the
composed RBR soundness of `guessDownStages`, the bound `guessDownFin4_error_le`, and the count
`guessDownChain_card_le`, through
`OracleVerifier.nonAdaptiveSoundness_of_rbrSoundnessUsing_uniform`. -/
theorem guessDownFin4_nonAdaptiveSoundness (k : ℕ) :
    (guessDownChain (fun _ => Fin 4) k).verifier.nonAdaptiveSoundnessUsing
      ⟨(guessDownChain (fun _ => Fin 4) k).chain.draw⟩ guessLang guessLang
      (k • (1 / 4)) :=
  OracleVerifier.nonAdaptiveSoundness_of_rbrSoundnessUsing_uniform
    ((guessDownStages (fun _ => Fin 4) k).composed (guessDownChain (fun _ => Fin 4) k))
    (guessDownFin4_error_le k) (guessDownChain_card_le _ k)

/-- Soundness of the two-segment guessing chain over `Fin 4` with error
`2 • (1 / 4) = 1 / 2`, which is below one. -/
theorem guessDownFin4_nonAdaptiveSoundness_two :
    (guessDownChain (fun _ => Fin 4) 2).verifier.nonAdaptiveSoundnessUsing
      ⟨(guessDownChain (fun _ => Fin 4) 2).chain.draw⟩ guessLang guessLang
      (1 / 2) := by
  have h4 : (4 : ℝ≥0∞) = 2 * 2 := by norm_num
  have h2 : (2 • (1 / 4 : ℝ≥0∞)) = 1 / 2 := by
    rw [nsmul_eq_mul, Nat.cast_ofNat, h4, one_div, one_div, ENNReal.mul_inv (by simp) (by simp),
      ← mul_assoc, ENNReal.mul_inv_cancel (by simp) (by simp), one_mul]
  simpa only [h2] using guessDownFin4_nonAdaptiveSoundness 2

/-- Routing check, first challenge: in the two-segment chain over `R k = Fin (k + 2)`, the first
stage guesses in `Fin 3`, so the error at its challenge is `1 / 3`, not the second stage's
`1 / 2`. -/
theorem guessDownFinSucc_error_first (x₁ : Fin 3) :
    (guessDownStages (fun k => Fin (k + 2)) 2).error ⟨.inr ⟨x₁, .inl ⟨⟩⟩, rfl⟩ = 1 / 3 := by
  change ((1 : ℝ≥0) / Fintype.card (Fin 3) : ℝ≥0∞) = 1 / 3
  simp

/-- Routing check, second challenge: in the two-segment chain over `R k = Fin (k + 2)`, the second
stage guesses in `Fin 2`, so the error at its challenge is `1 / 2`, not the first stage's
`1 / 3`. -/
theorem guessDownFinSucc_error_second (x₁ : Fin 3) (x₂ : Fin 2) :
    (guessDownStages (fun k => Fin (k + 2)) 2).error
      ⟨.inr ⟨x₁, .inr ⟨(), .inr ⟨x₂, .inl ⟨⟩⟩⟩⟩, rfl⟩ = 1 / 2 := by
  change ((1 : ℝ≥0) / Fintype.card (Fin 2) : ℝ≥0∞) = 1 / 2
  simp

/-- The two routed errors differ, so `guessDownFinSucc_error_first` and
`guessDownFinSucc_error_second` cannot both hold if the stages' errors are swapped. -/
example : (1 / 3 : ℝ≥0∞) ≠ 1 / 2 := by
  intro h
  have h' := congrArg (·⁻¹) h
  simp only [one_div, inv_inv] at h'
  norm_num at h'

end Security.RoundByRoundCompositionTests

/-! ### 5. Axiom checks -/

run_cmd do
  for decl in [``Interactive.StateFunction.append,
      ``Interactive.StateFunction.BoundedAt.append,
      ``Interactive.rbrSoundnessUsing_append,
      ``Interactive.rbrSoundnessUsing_append_of_mid,
      ``Interactive.Verifier.rbrSoundnessUsing_append,
      ``Interactive.Verifier.rbrSoundnessUsing_append_of_pure,
      ``Interactive.OracleVerifier.rbrSoundnessUsing_append,
      ``Interactive.OracleVerifier.rbrKnowledgeSoundnessUsing_append,
      ``Interactive.StageChain.RbrSoundnessStages.rbrSoundnessUsing,
      ``Interactive.StageChain.RbrSoundnessStages.composed,
      ``Interactive.StageChain.RbrSoundnessStages.iterate,
      ``Interactive.StageChain.RbrSoundnessStages.ofFinThen,
      ``Interactive.StageChain.RbrKnowledgeStages.rbrKnowledgeSoundnessUsing,
      ``Interactive.StageChain.RbrKnowledgeStages.composed,
      ``Interactive.StageChain.RbrKnowledgeStages.iterate,
      ``Interactive.StageChain.RbrKnowledgeStages.ofFinThen,
      ``Security.RoundByRoundCompositionTests.plainTwoStage_rbrSoundnessUsing,
      ``Security.RoundByRoundCompositionTests.rejectingTwoStage_rbrSoundnessUsing,
      ``Security.RoundByRoundCompositionTests.guessIteratedChain_rbrSoundnessUsing,
      ``Security.RoundByRoundCompositionTests.guessIteratedChain_rbrKnowledgeSoundnessUsing,
      ``Security.RoundByRoundCompositionTests.twoStageDistinct_rbrKnowledgeSoundnessUsing,
      ``Security.RoundByRoundCompositionTests.twoStageFin2Fin3_rbrKnowledgeSoundnessUsing,
      ``Interactive.StageChain.RbrSoundnessStages.iterateDown,
      ``Interactive.StageChain.RbrSoundnessStages.iterateDown_errorsLE,
      ``Interactive.StageChain.RbrSoundnessStages.error_le,
      ``Interactive.card_challengeNodesOn_countdown_le,
      ``Interactive.OracleVerifier.nonAdaptiveSoundness_of_rbrSoundnessUsing_uniform,
      ``Security.RoundByRoundCompositionTests.guessDownChain_card_le,
      ``Security.RoundByRoundCompositionTests.guessDownStages_errorsLE,
      ``Security.RoundByRoundCompositionTests.guessDownFin4_error_le,
      ``Security.RoundByRoundCompositionTests.guessDownFin4_error_first,
      ``Security.RoundByRoundCompositionTests.guessDownFin4_card_two,
      ``Security.RoundByRoundCompositionTests.guessDownFin4_nonAdaptiveSoundness,
      ``Security.RoundByRoundCompositionTests.guessDownFin4_nonAdaptiveSoundness_two,
      ``Security.RoundByRoundCompositionTests.guessDownFinSucc_error_first,
      ``Security.RoundByRoundCompositionTests.guessDownFinSucc_error_second] do
    for ax in ← Lean.collectAxioms decl do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax} in {decl}"
