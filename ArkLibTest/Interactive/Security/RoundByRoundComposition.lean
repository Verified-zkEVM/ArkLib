/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/

import ArkLib.Interactive.Security.Composition.RoundByRoundSoundness

/-!
# Acceptance tests for `RoundByRoundSoundness` (Slice 4)

1. Plain-mode 2-stage composition via `Verifier.rbrSoundness_append_of_pure`.
2. Symbolic `n`-stage iterated `StageChain.Composed.ofFinThen` RBR soundness via
   `StageChain.RbrSoundnessStages.ofFinThen` and `StageChain.RbrSoundnessStages.composed`.
3. Symbolic `n`-stage iterated `StageChain.Composed.ofFinThen` RBR knowledge soundness via
   `StageChain.RbrKnowledgeStages.ofFinThen` and `StageChain.RbrKnowledgeStages.composed`.
4. Axiom-cleanliness guards (`Lean.collectAxioms`).
-/

open scoped ENNReal NNReal
open PFunctor FreeM Interactive Interaction Interaction.TwoParty.Lens
  OracleComp OracleSpec MeasureTheory

namespace Security.RoundByRoundCompositionTests

private theorem evalDist_selectElem_singleton_le {R : Type} [Fintype R]
    [SampleableType R] (x : R) :
    letI : MeasurableSpace R := ⊤
    𝒟[(SampleableType.selectElem : ProbComp R)] {r : R | r = x} ≤
      ((1 : ℝ≥0) / Fintype.card R : ℝ≥0∞) := by
  classical
  let _ : MeasurableSpace R := ⊤
  rw [SampleableType.evalDist_selectElem_eq_uniform, ProbabilityTheory.uniformOn_univ_apply_setOf]
  have hset : Finset.univ.filter (fun r : R => r = x) = {x} := by
    ext r
    simp
  rw [hset, Finset.card_singleton]
  simp

/-! ### 1. Plain-mode `Verifier.rbrSoundness_append_of_pure` test -/

section PlainAppend

abbrev plainGuessProto (R : Type) : Protocol :=
  Protocol.message R fun _ => Protocol.challenge R Protocol.done

def plainGuessVerifier (R : Type) [DecidableEq R] :
    Verifier ([]ₒ : OracleSpec PEmpty.{1}) (plainGuessProto R) Bool Bool where
  verify stmt tr := pure (stmt || decide (tr.1 = tr.2.1))

def plainGuessDraw (R : Type) [SampleableType R] :
    QueryImpl (challengeSpec plainRoles (plainGuessProto R)) ProbComp :=
  ⟨fun
    | ⟨.inl ⟨⟩, h⟩ => nomatch h
    | ⟨.inr ⟨_, .inl ⟨⟩⟩, _⟩ => (SampleableType.selectElem : ProbComp R)
    | ⟨.inr ⟨_, .inr ⟨⟨⟩, n⟩⟩, _⟩ => n.elim⟩

def plainGuessState (R : Type) [DecidableEq R] :
    StateFunction plainRoles (plainGuessProto R) Bool {b | b = true}
      (fun stmt tr => (plainGuessVerifier R).validAcceptance (σ := Unit) QueryImpl.empty
        stmt tr {b | b = true}) where
  toFun {_} pathPrefix history stmt := match pathPrefix with
    | .root _ => stmt = true
    | .down _ (.root _) => stmt = true
    | .down _ (.down _ (.root _)) => (stmt || decide (history.1.1 = history.2.1.1)) = true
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

theorem plainGuess_rbrSoundness {R : Type} [Fintype R] [DecidableEq R] [SampleableType R] :
    (plainGuessVerifier R).rbrSoundness (σ := Unit) QueryImpl.empty {b | b = true} {b | b = true}
      (plainGuessDraw R) (fun _ => ((1 : ℝ≥0) / Fintype.card R : ℝ≥0∞)) := by
  refine ⟨plainGuessState R, ?_⟩
  intro stmt hnot a next pathPrefix hr history
  have hstmt : stmt = false := by
    cases stmt <;> simp_all
  cases pathPrefix with
  | root => cases hr
  | down b tail =>
      cases tail with
      | root =>
          let x : R := history.1.1
          let _ : MeasurableSpace R := ⊤
          have hsample :
              sampleAt plainRoles (plainGuessDraw R) (.down b (.root _)) hr =
                (SampleableType.selectElem : ProbComp R) :=
            LawfulFunctor.id_map _
          rw [hsample]
          refine le_trans (measure_mono (t := {r : R | r = x}) ?_)
            (evalDist_selectElem_singleton_le x)
          intro r ⟨_, hgood⟩
          change (stmt || decide (x = r)) = true at hgood
          simp only [hstmt, Bool.false_or, decide_eq_true_eq] at hgood
          exact hgood.symm
      | down _ tail' => cases tail'

theorem plainTwoStage_rbrSoundness {R : Type} [Fintype R] [DecidableEq R] [SampleableType R] :
    ((plainGuessVerifier R).append (fun _ => plainGuessVerifier R)).rbrSoundness
      (σ := Unit) QueryImpl.empty {b | b = true} {b | b = true}
      ⟨combineDraw plainRoles (plainGuessProto R) (fun _ => plainGuessProto R)
        (plainGuessDraw R) (fun _ => plainGuessDraw R)⟩
      (combineDraw (m := fun _ => ℝ≥0∞) plainRoles (plainGuessProto R)
        (fun _ => plainGuessProto R)
        (fun _ => ((1 : ℝ≥0) / Fintype.card R : ℝ≥0∞))
        (fun _ _ => ((1 : ℝ≥0) / Fintype.card R : ℝ≥0∞))) :=
  Verifier.rbrSoundness_append_of_pure (plainGuessVerifier R) (fun _ => plainGuessVerifier R)
    QueryImpl.empty (fun stmt tr => stmt || decide (tr.1 = tr.2.1))
    (fun _ _ => rfl) plainGuess_rbrSoundness (fun _ => plainGuess_rbrSoundness)
    (fun _ _ h => h)

/-- Prefix verifier that rejects (`failure`) when `stmt || decide (x = r)` is false, and accepts
with `true` otherwise. Its designated claim `mid _ _ := true` lies in `{b | b = true}` even on
rejected transcripts. -/
def rejectingPlainVerifier (R : Type) [DecidableEq R] :
    Verifier ([]ₒ : OracleSpec PEmpty.{1}) (plainGuessProto R) Bool Bool where
  verify stmt tr := if stmt || decide (tr.1 = tr.2.1) then pure true else failure

def rejectingPlainState (R : Type) [DecidableEq R] :
    StateFunction plainRoles (plainGuessProto R) Bool {b | b = true}
      (fun stmt tr => (rejectingPlainVerifier R).validAcceptance (σ := Unit) QueryImpl.empty
        stmt tr {b | b = true}) where
  toFun {_} pathPrefix history stmt := match pathPrefix with
    | .root _ => stmt = true
    | .down _ (.root _) => stmt = true
    | .down _ (.down _ (.root _)) => (stmt || decide (history.1.1 = history.2.1.1)) = true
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

theorem rejectingPlain_rbrSoundness {R : Type} [Fintype R] [DecidableEq R] [SampleableType R] :
    (rejectingPlainVerifier R).rbrSoundness (σ := Unit) QueryImpl.empty {b | b = true}
      {b | b = true} (plainGuessDraw R) (fun _ => ((1 : ℝ≥0) / Fintype.card R : ℝ≥0∞)) := by
  refine ⟨rejectingPlainState R, ?_⟩
  intro stmt hnot a next pathPrefix hr history
  have hstmt : stmt = false := by
    cases stmt <;> simp_all
  cases pathPrefix with
  | root => cases hr
  | down b tail =>
      cases tail with
      | root =>
          let x : R := history.1.1
          let _ : MeasurableSpace R := ⊤
          have hsample :
              sampleAt plainRoles (plainGuessDraw R) (.down b (.root _)) hr =
                (SampleableType.selectElem : ProbComp R) :=
            LawfulFunctor.id_map _
          rw [hsample]
          refine le_trans (measure_mono (t := {r : R | r = x}) ?_)
            (evalDist_selectElem_singleton_le x)
          intro r ⟨_, hgood⟩
          change (stmt || decide (x = r)) = true at hgood
          simp only [hstmt, Bool.false_or, decide_eq_true_eq] at hgood
          exact hgood.symm
      | down _ tail' => cases tail'

/-- General `Verifier.rbrSoundness_append` on a prefix verifier that can reject (`failure`), even
though its designated intermediate claim `mid _ _ := true` always lies in `{b | b = true}`. -/
theorem rejectingTwoStage_rbrSoundness {R : Type} [Fintype R] [DecidableEq R] [SampleableType R] :
    ((rejectingPlainVerifier R).append (fun _ => rejectingPlainVerifier R)).rbrSoundness
      (σ := Unit) QueryImpl.empty {b | b = true} {b | b = true}
      ⟨combineDraw plainRoles (plainGuessProto R) (fun _ => plainGuessProto R)
        (plainGuessDraw R) (fun _ => plainGuessDraw R)⟩
      (combineDraw (m := fun _ => ℝ≥0∞) plainRoles (plainGuessProto R)
        (fun _ => plainGuessProto R)
        (fun _ => ((1 : ℝ≥0) / Fintype.card R : ℝ≥0∞))
        (fun _ _ => ((1 : ℝ≥0) / Fintype.card R : ℝ≥0∞))) := by
  refine Verifier.rbrSoundness_append (rejectingPlainVerifier R)
    (fun _ => rejectingPlainVerifier R) QueryImpl.empty (fun _ _ => true) ?_
    rejectingPlain_rbrSoundness (fun _ => rejectingPlain_rbrSoundness) (fun _ _ h => h)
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
    let tr₁ : Transcript (plainGuessProto Bool) := ⟨true, ⟨true, ()⟩⟩
    let tr₂ : Transcript (plainGuessProto Bool) := ⟨true, ⟨true, ()⟩⟩
    ((rejectingPlainVerifier Bool).append (fun _ => rejectingPlainVerifier Bool)).validAcceptance
      (σ := Unit) QueryImpl.empty false
      (Generic.Transcript.append (plainGuessProto Bool) (fun _ => plainGuessProto Bool) tr₁ tr₂)
      {b | b = true} := by
  dsimp only
  rw [Verifier.validAcceptance_iff_support]
  refine ⟨(), true, (), ?_, rfl⟩
  rw [Verifier.append_verify, Generic.Transcript.split_append]
  simp [rejectingPlainVerifier]

/-- When the prefix rejects `(true, false)` on `false`, the composite verifier rejects even though
the suffix accepts on `mid = true` and `tr₂ = (true, true)`. -/
example :
    let tr₁ : Transcript (plainGuessProto Bool) := ⟨true, ⟨false, ()⟩⟩
    let tr₂ : Transcript (plainGuessProto Bool) := ⟨true, ⟨true, ()⟩⟩
    ¬ ((rejectingPlainVerifier Bool).append
        (fun _ => rejectingPlainVerifier Bool)).validAcceptance
      (σ := Unit) QueryImpl.empty false
      (Generic.Transcript.append (plainGuessProto Bool) (fun _ => plainGuessProto Bool) tr₁ tr₂)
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

abbrev oracleGuessProto (R : Type) : OracleProtocol :=
  OracleProtocol.message R fun _ => OracleProtocol.challenge R OracleProtocol.done

def oracleGuessVerifier (R : Type) [DecidableEq R] :
    OracleVerifier (oracleGuessProto R) Bool Bool OracleBundle.empty OracleBundle.empty where
  verify stmt v := pure (stmt || decide (v.1 = v.2.1))
  outputMap _ _ := OracleMap.fst OracleBundle.empty _

def oracleGuessAccepts (R : Type) [DecidableEq R] :
    (oracleGuessVerifier R).Accepts where
  out stmt v _ := stmt || decide (v.1 = v.2.1)
  outQ stmt v := pure (stmt || decide (v.1 = v.2.1))
  simulateQ_outQ _ _ _ := rfl
  accepted _ _ _ _ h := (Option.some.inj h).symm

def oracleGuessDraw (R : Type) [SampleableType R] :
    (c : ChallengeNode oracleRoles (oracleGuessProto R)) →
    ProbComp (challengeSpec oracleRoles (oracleGuessProto R) c)
  | ⟨.inl ⟨⟩, h⟩ => nomatch h
  | ⟨.inr ⟨_, .inl ⟨⟩⟩, _⟩ => (SampleableType.selectElem : ProbComp R)
  | ⟨.inr ⟨_, .inr ⟨⟨⟩, n⟩⟩, _⟩ => n.elim

def oracleGuessState (R : Type) [DecidableEq R] :
    StateFunction oracleRoles (oracleGuessProto R) (Bool × OracleBundle.empty.Data)
      {p | p.1 = true}
      (fun stmt tr => (oracleGuessVerifier R).validAcceptance stmt tr {p | p.1 = true}) where
  toFun {_} pathPrefix history stmt := match pathPrefix with
    | .root _ => stmt.1 = true
    | .down _ (.root _) => stmt.1 = true
    | .down _ (.down _ (.root _)) => (stmt.1 || decide (history.1.1 = history.2.1.1)) = true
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

theorem oracleGuess_rbrSoundness {R : Type} [Fintype R] [DecidableEq R] [SampleableType R] :
    (oracleGuessVerifier R).rbrSoundness {p : Bool × OracleBundle.empty.Data | p.1 = true}
      {p : Bool × OracleBundle.empty.Data | p.1 = true} ⟨oracleGuessDraw R⟩
      (fun _ => ((1 : ℝ≥0) / Fintype.card R : ℝ≥0∞)) := by
  rw [OracleVerifier.rbrSoundness_iff]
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
          let x : R := history.1.1
          let _ : MeasurableSpace R := ⊤
          have hsample :
              sampleAt oracleRoles ⟨oracleGuessDraw R⟩ (.down b (.root _)) hr =
                (SampleableType.selectElem : ProbComp R) :=
            LawfulFunctor.id_map _
          rw [hsample]
          refine le_trans (measure_mono (t := {r : R | r = x}) ?_)
            (evalDist_selectElem_singleton_le x)
          intro r ⟨_, hgood⟩
          change (stmt.1 || decide (x = r)) = true at hgood
          simp only [hstmt, Bool.false_or, decide_eq_true_eq] at hgood
          exact hgood.symm
      | down _ tail' => cases tail'

def guessUniformStage (R : Type) [DecidableEq R] [SampleableType R] (n : ℕ) (i : Fin n) :
    StageChain.UniformStage (fun _ : Fin (n + 1) => Bool) (fun _ => OracleBundle.empty) i where
  protocol := oracleGuessProto R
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
        (st i).verifier.rbrSoundness (L i.castSucc) (L i.succ) ⟨(st i).draw⟩ (fun _ => c))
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
theorem guessIteratedChain_rbrSoundness {R : Type} [Fintype R] [DecidableEq R] [SampleableType R]
    (n : ℕ) :
    (guessIteratedChain R n).verifier.rbrSoundness
      {p : Bool × OracleBundle.empty.Data | p.1 = true}
      {p : Bool × OracleBundle.empty.Data | p.1 = true}
      ⟨(guessIteratedChain R n).chain.draw⟩
      (fun _ => ((1 : ℝ≥0) / Fintype.card R : ℝ≥0∞)) := by
  let S : StageChain.RbrSoundnessStages {p : Bool × OracleBundle.empty.Data | p.1 = true}
      (guessIteratedChain R n).chain {p : Bool × OracleBundle.empty.Data | p.1 = true} :=
    StageChain.RbrSoundnessStages.ofFinThen n (guessUniformStage R n)
      (fun _ => {p | p.1 = true})
      (fun _ _ => ((1 : ℝ≥0) / Fintype.card R : ℝ≥0∞))
      (fun _ => oracleGuess_rbrSoundness)
      (.nil OracleBundle.empty) .nil
  have herror : S.error = fun _ => ((1 : ℝ≥0) / Fintype.card R : ℝ≥0∞) :=
    rbrSoundnessStages_ofFinThen_error_const ((1 : ℝ≥0) / Fintype.card R : ℝ≥0∞) n
      (guessUniformStage R n) (fun _ => {p | p.1 = true}) (fun _ => oracleGuess_rbrSoundness)
      (.nil OracleBundle.empty) .nil (by ext ch; exact ch.val.elim)
  have h := S.composed (guessIteratedChain R n)
  rw [herror] at h
  exact h

def oracleGuessKS (R : Type) [DecidableEq R] :
    KnowledgeStateFunction oracleRoles (oracleGuessProto R) (Bool × OracleBundle.empty.Data)
      (fun _ _ => Bool) (fun _ => Bool) (fun stmt w => stmt.1 = true ∧ w = true)
      (fun stmt tr w =>
        (oracleGuessVerifier R).validAcceptance stmt tr {out | out.1 = true ∧ w = true}) where
  Witness _ {_} _ _ := Bool
  toFun stmt {_} pathPrefix history w := match pathPrefix with
    | .root _ => stmt.1 = true ∧ w = true
    | .down _ (.root _) => stmt.1 = true ∧ w = true
    | .down _ (.down _ (.root _)) =>
        (stmt.1 || decide (history.1.1 = history.2.1.1)) = true ∧ w = true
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

theorem oracleGuess_rbrKnowledgeSoundness {R : Type} [Fintype R] [DecidableEq R]
    [SampleableType R] :
    (oracleGuessVerifier R).rbrKnowledgeSoundnessOfNodes
      (WitIn := fun _ => Bool) (W := fun _ _ => Bool)
      (fun stmt w => stmt.1 = true ∧ w = true) (fun _ _ out w => out.1 = true ∧ w = true)
      ⟨oracleGuessDraw R⟩ (fun _ => ((1 : ℝ≥0) / Fintype.card R : ℝ≥0∞)) := by
  rw [OracleVerifier.rbrKnowledgeSoundnessOfNodes_iff_nodes]
  refine ⟨oracleGuessKS R, ?_⟩
  intro stmt a next pathPrefix hr history
  cases pathPrefix with
  | root => cases hr
  | down b tail =>
      cases tail with
      | root =>
          let x : R := history.1.1
          let _ : MeasurableSpace R := ⊤
          have hsample :
              sampleAt oracleRoles ⟨oracleGuessDraw R⟩ (.down b (.root _)) hr =
                (SampleableType.selectElem : ProbComp R) :=
            LawfulFunctor.id_map _
          rw [prefixSampleAt_ofNodes, hsample]
          by_cases hstmt : stmt.1 = true
          · refine le_trans (measure_mono (t := (∅ : Set R)) ?_) (by simp)
            rintro r ⟨w, hbad, hgood⟩
            exact hbad ⟨hstmt, hgood.2⟩
          · have hfalse : stmt.1 = false := by
              cases h : stmt.1 <;> simp_all
            refine le_trans (measure_mono (t := {r : R | r = x}) ?_)
              (evalDist_selectElem_singleton_le x)
            rintro r ⟨_, _, hgood⟩
            change (stmt.1 || decide (x = r)) = true ∧ _ = true at hgood
            have hgood' := hgood.1
            simp only [hfalse, Bool.false_or, decide_eq_true_eq] at hgood'
            exact hgood'.symm
      | down _ tail' => cases tail'

private theorem rbrKnowledgeStages_ofFinThen_error_const {StmtOut : Type}
    {outputOracles : OracleBundle} {Wfin : Type}
    {relFin : OracleVerifier.Output StmtOut outputOracles → Wfin → Prop} (c : ℝ≥0∞) :
    ∀ (n : ℕ) {S : Fin (n + 1) → Type} {B : Fin (n + 1) → OracleBundle}
      (st : (i : Fin n) → StageChain.UniformStage S B i)
      (W : Fin (n + 1) → Type)
      (R : (i : Fin (n + 1)) → OracleVerifier.Output (S i) (B i) → W i → Prop)
      (hks : ∀ i : Fin n,
        (st i).verifier.rbrKnowledgeSoundnessOfNodes
          (WitIn := fun _ => W i.castSucc) (W := fun _ _ => W i.succ)
          (fun stmt w => R i.castSucc stmt w) (fun _ _ out w => R i.succ out w)
          ⟨(st i).draw⟩ (fun _ => c))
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
theorem guessIteratedChain_rbrKnowledgeSoundness {R : Type} [Fintype R] [DecidableEq R]
    [SampleableType R] (n : ℕ) :
    (guessIteratedChain R n).verifier.rbrKnowledgeSoundnessOfNodes
      (WitIn := fun _ => Bool) (W := fun _ _ => Bool)
      (fun stmt w => stmt.1 = true ∧ w = true) (fun _ _ out w => out.1 = true ∧ w = true)
      ⟨(guessIteratedChain R n).chain.draw⟩
      (fun _ => ((1 : ℝ≥0) / Fintype.card R : ℝ≥0∞)) := by
  let K : StageChain.RbrKnowledgeStages (fun out w => out.1 = true ∧ w = true)
      (guessIteratedChain R n).chain Bool (fun out w => out.1 = true ∧ w = true) :=
    StageChain.RbrKnowledgeStages.ofFinThen n (guessUniformStage R n)
      (fun _ => Bool) (fun _ out w => out.1 = true ∧ w = true)
      (fun _ _ => ((1 : ℝ≥0) / Fintype.card R : ℝ≥0∞))
      (fun _ => oracleGuess_rbrKnowledgeSoundness)
      (.nil OracleBundle.empty) .nil
  have herror : K.error = fun _ => ((1 : ℝ≥0) / Fintype.card R : ℝ≥0∞) :=
    rbrKnowledgeStages_ofFinThen_error_const ((1 : ℝ≥0) / Fintype.card R : ℝ≥0∞) n
      (guessUniformStage R n) (fun _ => Bool) (fun _ out w => out.1 = true ∧ w = true)
      (fun _ => oracleGuess_rbrKnowledgeSoundness) (.nil OracleBundle.empty) .nil
      (by ext ch; exact ch.val.elim)
  have h := K.composed (guessIteratedChain R n)
  rw [herror] at h
  exact h

def taggedGuessVerifier (R : Type) [DecidableEq R] :
    OracleVerifier (oracleGuessProto R) (Bool × Bool) (Bool × Bool)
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
    KnowledgeStateFunction oracleRoles (oracleGuessProto R)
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
        (stmt.1.1 || decide (history.1.1 = history.2.1.1)) = true ∧ b = stmt.1.2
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

theorem taggedGuess_rbrKnowledgeSoundness {R : Type} [Fintype R] [DecidableEq R]
    [SampleableType R] {WitIn W : Type}
    (mkIn : Bool → WitIn) (relIn : Bool → WitIn → Prop)
    (hmkIn : ∀ b, relIn b (mkIn b))
    (relOut : Bool → W → Prop) (outTag : W → Bool)
    (houtTag : ∀ b w, relOut b w → outTag w = b) :
    (taggedGuessVerifier R).rbrKnowledgeSoundnessOfNodes
      (WitIn := fun _ => WitIn) (W := fun _ _ => W)
      (fun stmt w => stmt.1.1 = true ∧ relIn stmt.1.2 w)
      (fun _ _ out w => out.1.1 = true ∧ relOut out.1.2 w)
      ⟨oracleGuessDraw R⟩ (fun _ => ((1 : ℝ≥0) / Fintype.card R : ℝ≥0∞)) := by
  rw [OracleVerifier.rbrKnowledgeSoundnessOfNodes_iff_nodes]
  refine ⟨taggedGuessKS R mkIn relIn hmkIn relOut outTag houtTag, ?_⟩
  intro stmt a next pathPrefix hr history
  cases pathPrefix with
  | root => cases hr
  | down b tail =>
      cases tail with
      | root =>
          let x : R := history.1.1
          let _ : MeasurableSpace R := ⊤
          have hsample :
              sampleAt oracleRoles ⟨oracleGuessDraw R⟩ (.down b (.root _)) hr =
                (SampleableType.selectElem : ProbComp R) :=
            LawfulFunctor.id_map _
          rw [prefixSampleAt_ofNodes, hsample]
          by_cases hstmt : stmt.1.1 = true
          · refine le_trans (measure_mono (t := (∅ : Set R)) ?_) (by simp)
            rintro r ⟨w, hbad, hgood⟩
            exact hbad ⟨hstmt, hgood.2⟩
          · have hfalse : stmt.1.1 = false := by
              cases h : stmt.1.1 <;> simp_all
            refine le_trans (measure_mono (t := {r : R | r = x}) ?_)
              (evalDist_selectElem_singleton_le x)
            rintro r ⟨_, _, hgood⟩
            change (stmt.1.1 || decide (x = r)) = true ∧ _ = stmt.1.2 at hgood
            have hgood' := hgood.1
            simp only [hfalse, Bool.false_or, decide_eq_true_eq] at hgood'
            exact hgood'.symm
      | down _ tail' => cases tail'

/-- Two-stage heterogeneous `OracleVerifier.rbrKnowledgeSoundnessOfNodes_append` test with distinct
challenge types, four distinct witness types (`Bool × ℕ`, `ℕ × Bool`, `Option Bool`,
`Bool × ℕ × Unit`), statement-dependent non-constant witness relations, and non-identity witness
maps. -/
theorem twoStageDistinct_rbrKnowledgeSoundness {R₁ R₂ : Type} [Fintype R₁] [Fintype R₂]
    [DecidableEq R₁] [DecidableEq R₂] [SampleableType R₁] [SampleableType R₂] :
    ((taggedGuessVerifier R₁).append (fun _ => taggedGuessVerifier R₂)
        (OracleVerifier.OutputCompatibility.ofQueried _ _
          (fun stmt v => (taggedGuessAccepts R₁).outQ stmt (Generic.Transcript.split _ _ v).1)
          (fun stmt v => (taggedGuessAccepts R₁).out stmt (Generic.Transcript.split _ _ v).1)
          (fun _ _ _ => (taggedGuessAccepts R₁).simulateQ_outQ _ _ _)
          (fun _ _ _ _ h =>
            (taggedGuessAccepts R₁).accepted _ _ _ _ h))).rbrKnowledgeSoundnessOfNodes
      (WitIn := fun _ => Bool × ℕ) (W := fun _ _ => Bool × ℕ × Unit)
      (fun stmt w => stmt.1.1 = true ∧ w = (stmt.1.2, 1))
      (fun _ _ out w => out.1.1 = true ∧ w = (out.1.2, 1, ()))
      ⟨combineDraw oracleRoles (oracleGuessProto R₁) (fun _ => oracleGuessProto R₂)
        (oracleGuessDraw R₁) (fun _ => oracleGuessDraw R₂)⟩
      (combineDraw (m := fun _ => ℝ≥0∞) oracleRoles (oracleGuessProto R₁)
        (fun _ => oracleGuessProto R₂)
        (fun _ => ((1 : ℝ≥0) / Fintype.card R₁ : ℝ≥0∞))
        (fun _ _ => ((1 : ℝ≥0) / Fintype.card R₂ : ℝ≥0∞))) :=
  OracleVerifier.rbrKnowledgeSoundnessOfNodes_append
    (Wmid := fun _ _ => ℕ × Bool) (WitIn₂ := fun _ => Option Bool)
    (W₂ := fun _ _ _ => Bool × Unit)
    (taggedGuessVerifier R₁) (fun _ => taggedGuessVerifier R₂) _ (taggedGuessAccepts R₁)
    (relOut₁ := fun _ _ out w => out.1.1 = true ∧ w = (1, out.1.2))
    (relMid := fun out w => out.1.1 = true ∧ w = some out.1.2)
    (relOut₂ := fun _ _ _ out w => out.1.1 = true ∧ w = (out.1.2, ()))
    (fun _ _ w => (1, w.getD false)) (fun _ _ _ w => (w.1, w.2.2))
    (taggedGuess_rbrKnowledgeSoundness (fun b => (b, 1)) (fun b w => w = (b, 1))
      (fun _ => rfl) (fun b w => w = (1, b)) Prod.snd (fun _ _ h => congrArg Prod.snd h))
    (fun _ => taggedGuess_rbrKnowledgeSoundness some (fun b w => w = some b)
      (fun _ => rfl) (fun b w => w = (b, ())) Prod.fst (fun _ _ h => congrArg Prod.fst h))
    (fun _ _ w h => ⟨h.1, by simp [h.2]⟩)
    (fun _ _ _ _ w h => ⟨h.1, by simp [h.2]⟩)

/-- Concrete `Fin 2` then `Fin 3` instantiation of `twoStageDistinct_rbrKnowledgeSoundness`,
checking the distinct error bounds `1 / 2 < 1` and `1 / 3 < 1` at the two challenge nodes. -/
noncomputable def twoStageFin2Fin3Error :
    ChallengeNode oracleRoles ((oracleGuessProto (Fin 2)).append
      (fun _ => oracleGuessProto (Fin 3))) → ℝ≥0∞ :=
  combineDraw (m := fun _ => ℝ≥0∞) oracleRoles (oracleGuessProto (Fin 2))
    (fun _ => oracleGuessProto (Fin 3))
    (fun _ => ((1 : ℝ≥0) / Fintype.card (Fin 2) : ℝ≥0∞))
    (fun _ _ => ((1 : ℝ≥0) / Fintype.card (Fin 3) : ℝ≥0∞))

theorem twoStageFin2Fin3_rbrKnowledgeSoundness :
    ((taggedGuessVerifier (Fin 2)).append (fun _ => taggedGuessVerifier (Fin 3))
        (OracleVerifier.OutputCompatibility.ofQueried _ _
          (fun stmt v =>
            (taggedGuessAccepts (Fin 2)).outQ stmt (Generic.Transcript.split _ _ v).1)
          (fun stmt v =>
            (taggedGuessAccepts (Fin 2)).out stmt (Generic.Transcript.split _ _ v).1)
          (fun _ _ _ => (taggedGuessAccepts (Fin 2)).simulateQ_outQ _ _ _)
          (fun _ _ _ _ h =>
            (taggedGuessAccepts (Fin 2)).accepted _ _ _ _ h))).rbrKnowledgeSoundnessOfNodes
      (WitIn := fun _ => Bool × ℕ) (W := fun _ _ => Bool × ℕ × Unit)
      (fun stmt w => stmt.1.1 = true ∧ w = (stmt.1.2, 1))
      (fun _ _ out w => out.1.1 = true ∧ w = (out.1.2, 1, ()))
      ⟨combineDraw oracleRoles (oracleGuessProto (Fin 2)) (fun _ => oracleGuessProto (Fin 3))
        (oracleGuessDraw (Fin 2)) (fun _ => oracleGuessDraw (Fin 3))⟩
      twoStageFin2Fin3Error :=
  twoStageDistinct_rbrKnowledgeSoundness (R₁ := Fin 2) (R₂ := Fin 3)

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

end Security.RoundByRoundCompositionTests

/-! ### 4. Axiom checks -/

run_cmd do
  for decl in [``Interactive.StateFunction.append,
      ``Interactive.StateFunction.BoundedAt.append,
      ``Interactive.rbrSoundness_append,
      ``Interactive.rbrSoundness_append_of_mid,
      ``Interactive.Verifier.rbrSoundness_append,
      ``Interactive.Verifier.rbrSoundness_append_of_pure,
      ``Interactive.OracleVerifier.rbrSoundness_append,
      ``Interactive.OracleVerifier.rbrKnowledgeSoundnessOfNodes_append,
      ``Interactive.StageChain.RbrSoundnessStages.rbrSoundness,
      ``Interactive.StageChain.RbrSoundnessStages.composed,
      ``Interactive.StageChain.RbrSoundnessStages.iterate,
      ``Interactive.StageChain.RbrSoundnessStages.ofFinThen,
      ``Interactive.StageChain.RbrKnowledgeStages.rbrKnowledgeSoundness,
      ``Interactive.StageChain.RbrKnowledgeStages.composed,
      ``Interactive.StageChain.RbrKnowledgeStages.iterate,
      ``Interactive.StageChain.RbrKnowledgeStages.ofFinThen,
      ``Security.RoundByRoundCompositionTests.plainTwoStage_rbrSoundness,
      ``Security.RoundByRoundCompositionTests.rejectingTwoStage_rbrSoundness,
      ``Security.RoundByRoundCompositionTests.guessIteratedChain_rbrSoundness,
      ``Security.RoundByRoundCompositionTests.guessIteratedChain_rbrKnowledgeSoundness,
      ``Security.RoundByRoundCompositionTests.twoStageDistinct_rbrKnowledgeSoundness,
      ``Security.RoundByRoundCompositionTests.twoStageFin2Fin3_rbrKnowledgeSoundness] do
    for ax in ← Lean.collectAxioms decl do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax} in {decl}"
