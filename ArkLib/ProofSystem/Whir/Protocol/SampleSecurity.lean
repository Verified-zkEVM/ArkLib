/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import ArkLib.ProofSystem.Whir.Protocol.Level
public import ArkLib.ProofSystem.Whir.Security
public import ArkLib.Interactive.Security.RoundByRound.ChallengeBounds
public import ArkLib.Interactive.Choreo.KnowledgeToPlain

/-!
# From a folded claim to the position sampler

The verifier retains the folding history while it samples the new word. At zero samples the
candidate list already has at most one member. For a positive sample count, the block or
sequence state function excludes two candidates that satisfy all the sampled claims.

## Main definitions

* `Whir.sampleInput` requires agreement with the folded word and the folded claim.
* `Whir.sampleAgreement` fixes the history for the sampling stage.
* `Whir.sampleOutput` is the position relation on the extended claim list.
* `Whir.oodStageKnowledgeStateFunction` restores the history after sampling.
* `Whir.oodStageError` charges a block once or a sequence at its first challenge.

## Main statements

* `Whir.oodStageKnowledgeStateFunction_extractAlong` preserves the witness.
* `Whir.oodStageKnowledgeStateFunction_locallyBounded` bounds every uniform sampler.
* `Whir.oodStage_oracles` shows that every mode preserves both words.

## References

* [Arnon, G., Chiesa, A., Fenzi, G., and Yogev, E., *WHIR: Reed–Solomon Proximity Testing
  with Super-Fast Verification*][ACFY24]
-/

@[expose] public section

namespace Whir

open Interactive Interactive.Choreo OracleComp PFunctor
open scoped Interactive.Choreo.ProtocolNotation ENNReal

variable {F : Type} [Field F] {ι ι' : Type} {k' c' : ℕ} {O : OracleBundle}
  {Ch Idx : Type} (R : FoldingRound F ι (k' + c')) (C : EvaluableCode F (k' + c') ι)
  (A : ℕ) (V : List (R.PreChal × R.Chal) → O.Data → ι → F)
  (S : OutOfDomainSample F (k' + c') Ch Idx) (idx : List Idx)

/-- The sample stage leaves both oracles unchanged, including on dishonest answers. -/
theorem oodStage_oracles (mode : OodMode) (fs : FoldStmt R (k' + c')) (o : O.Data)
    (tr : OracleTranscript (oodStageSpec F Ch idx.length mode)) :
    ((oodStage (B := O) S idx mode fs).eval o tr).2.2 = o := by
  cases mode with
  | none => rfl
  | block s => obtain ⟨_, _, ⟨⟩⟩ := tr; rfl
  | seq s =>
    let p := oodSeqSpec F Ch s idx.length
    obtain ⟨t, u, rfl⟩ : ∃ t u, tr = Generic.Transcript.append p
        (fun _ => OracleProtocolSpec.done) t u := ⟨_, _, (Generic.Transcript.append_split
          p (fun _ => OracleProtocolSpec.done) tr).symm⟩
    simp only [oodStageSpec, oodStage, p]
    rw [Choreo.eval_bind, eval_oodSeq]
    rfl

/-- **The errors of the out-of-domain stage** in the mode `mode`, for `Ls` candidates of the new
word: the collision error of the block, or of the first step of a sequence. -/
noncomputable def oodStageError {n : ℕ} {Chal Idx : Type} [Fintype Chal]
    (P : OutOfDomainSample F n Chal Idx) (len Ls : ℕ) :
    (mode : OodMode) → ChallengeNode oracleRoles (oodStageSpec F Chal len mode) → ℝ≥0∞
  | .none => fun _ => 0
  | .block s =>
    combineDraw (m := fun _ => ℝ≥0∞) oracleRoles (oodBlockSpec F Chal s len)
      (fun _ => OracleProtocolSpec.done)
      (fun _ => ENNReal.ofReal ((P.block s).collisionProbBound Ls)) fun _ _ => 0
  | .seq s =>
    combineDraw (m := fun _ => ℝ≥0∞) oracleRoles (oodSeqSpec F Chal s len)
      (fun _ => OracleProtocolSpec.done)
      (repeatNodes (M := fun _ => ℝ≥0∞) (p := fun _ => oodStepSpec F Chal len) s
        OracleProtocolSpec.done (fun i _ =>
          if i.val = 0 then ENNReal.ofReal (P.collisionProbBound Ls) else 0)
        fun _ => 0) fun _ _ => 0

variable [Fintype ι] [DecidableEq F]

/-- The set of pairs whose witness satisfies the folded claim and agrees with the folded
word on at least `A` points. -/
def sampleInput : Set ((FoldStmt R (k' + c') × O.Data) × (Fin (2 ^ (k' + c')) → F)) :=
  {q | CloseTo C A (V q.1.1.history q.1.2) q.2 ∧ q.1.1.claim.Holds q.2}

@[simp]
theorem mem_sampleInput_iff (x : FoldStmt R (k' + c') × O.Data) (m : Fin (2 ^ (k' + c')) → F) :
    (x, m) ∈ sampleInput R C A V ↔ CloseTo C A (V x.1.history x.2) m ∧ x.1.claim.Holds m :=
  Iff.rfl

/-- Restore the fold history on the sampled list of claims. -/
private def restoreHistory (fs : FoldStmt R (k' + c')) :
    OracleScript (List (LinearClaim F (k' + c'))) O (ReadStmt R) O OracleProtocolSpec.done
      (Fin (2 ^ (k' + c')) → F) (Fin (2 ^ (k' + c')) → F) :=
  protocol
    input cls, oracles o
    output ⟨fs.history, [], none, cls⟩, oracles o

variable [Fintype F] [Fintype ι']
  (D : EvaluableCode F c' ι') (A' : ℕ) (word : O.Data → ι' → Fin (2 ^ k') → F)

/-- The set of pairs for the position sampler, using the word from the retained history. -/
def sampleOutput : Set ((ReadStmt R × O.Data) × (Fin (2 ^ (k' + c')) → F)) :=
  positionsInRel (X := ReadStmt R) (B := O) D k' A' (fun y => word y.2)
    (fun y => y.1.claims) C A (fun y => V y.1.history y.2)

@[simp]
theorem mem_sampleOutput_iff (x : ReadStmt R × O.Data) (m : Fin (2 ^ (k' + c')) → F) :
    (x, m) ∈ sampleOutput R C A V D A' word ↔
      (x, m) ∈ positionsInRel D k' A' (fun y => word y.2) (fun y => y.1.claims)
        C A (fun y => V y.1.history y.2) :=
  Iff.rfl

/-- The property preserved by sampling at a fixed history. -/
def sampleAgreement (fs : FoldStmt R (k' + c')) (o : O.Data) :=
  CloseTo C A (V fs.history o)

/-- The history map identifies the sampling and position relations. -/
private def restoreKnowledge (fs : FoldStmt R (k' + c')) :=
  badEventsKnowledgeStateFunction (restoreHistory (O := O) R fs)
    (oodOutRel D k' A' word (sampleAgreement R C A V fs))
    (sampleOutput R C A V D A' word)
    (fun _ => .done) (fun _ _ w => w) (fun _ _ _ _ h => .inl h)

section Adapter

variable {p : OracleProtocolSpec}
  (s : OracleScript (List (LinearClaim F (k' + c'))) O (List (LinearClaim F (k' + c'))) O p
    (Fin (2 ^ (k' + c')) → F) (Fin (2 ^ (k' + c')) → F))
  (K : ∀ fs, (oracleVerifier s).KnowledgeStateFunction
      (oodInRel (B := O) (k := k') (c := c') (sampleAgreement R C A V fs))
      (oodOutRel D k' A' word (sampleAgreement R C A V fs)))

/-- Select the sampling state function at the input history. -/
private def withHistory :
    (oracleVerifier fun fs : FoldStmt R (k' + c') =>
      (s [fs.claim]).bind (restoreHistory R fs)).KnowledgeStateFunction
      (sampleInput R C A V)
      (sampleOutput R C A V D A' word) :=
  (KnowledgeStateFunction.comapFamily
    (fun fs => bindKnowledgeStateFunction s (restoreHistory R fs) (K fs)
      (restoreKnowledge R C A V D A' word fs))
    (fun x : FoldStmt R (k' + c') × O.Data => x.1) (fun x => ([x.1.claim], x.2))).weakenInput
    fun _ _ h => ⟨h.1, h.2 _ (List.mem_singleton_self _)⟩

private theorem withHistory_extract (hK : ∀ fs x tr w, (K fs).extractAlong x tr w = some w)
    (x : FoldStmt R (k' + c') × O.Data)
    (tr : OracleTranscript (p.append fun _ => OracleProtocolSpec.done))
    (w : Fin (2 ^ (k' + c')) → F) :
    (withHistory R C A V D A' word s K).extractAlong x tr w = some w := by
  unfold withHistory
  erw [KnowledgeStateFunction.extractAlong_weakenInput,
    KnowledgeStateFunction.extractAlong_comapFamily, bindKnowledgeStateFunction_extractAlong_split]
  unfold restoreKnowledge
  erw [badEventsKnowledgeStateFunction_extractAlong, Option.bind_some, hK]

private theorem withHistory_bound (e : ChallengeNode oracleRoles p → ℝ≥0∞)
    (hK : ∀ fs (v : UniformChallenges p), (K fs).LocallyBounded ⟨v.draw⟩ e)
    (u : UniformChallenges (p.append fun _ => OracleProtocolSpec.done)) :
    (withHistory R C A V D A' word s K).LocallyBounded ⟨u.draw⟩
      (combineDraw (m := fun _ => ℝ≥0∞) oracleRoles p
        (fun _ => OracleProtocolSpec.done) e fun _ _ => 0) := by
  intro x
  exact locallyBounded_bindKnowledgeStateFunction_uniform s (restoreHistory R x.1)
    (F₁ := K x.1) (F₂ := restoreKnowledge R C A V D A' word x.1)
    (fun v => hK x.1 v.uniform)
    (fun _ => locallyBounded_badEventsKnowledgeStateFunction (restoreHistory R x.1) _ _
      (fun _ => .done) _ (fun _ => trivial) _)
    u ([x.1.claim], x.2)

end Adapter

/-- Without sampling, uniqueness excludes two candidates. -/
private def noSamples (mode : OodMode) (h : mode.samples = 0)
    (hu : ∀ o, (candidates D k' A' (word o)).card ≤ 1) :=
  badEventsKnowledgeStateFunction (oodStage (B := O) (R := R) S idx mode)
    (sampleInput R C A V) (sampleOutput R C A V D A' word)
    (fun _ => BadEventTree.none _) (fun _ _ w => w) fun x tr w _ hout => by
      have he : ((oodStage (B := O) S idx mode x.1).eval x.2 tr).2 =
          (⟨x.1.history, [], none, [x.1.claim]⟩, x.2) := by
        cases mode with
        | none => rfl
        | block s =>
          change s = 0 at h
          subst s
          obtain ⟨z, ans, ⟨⟩⟩ := tr
          rfl
        | seq s =>
          change s = 0 at h
          subst s
          rfl
      rw [he] at hout
      rcases hout with ⟨hc, hk⟩ | ⟨m, n, hn, hm, hn'⟩
      · exact .inl ⟨hk, hc.2 _ (List.mem_singleton_self _)⟩
      · exact (hn (Finset.card_le_one.mp (hu x.2) m hm.1 n hn'.1)).elim

variable (mode : OodMode) (hi : 0 < mode.samples → CoversIdx idx)
  (hu : mode.samples = 0 → ∀ o, (candidates D k' A' (word o)).card ≤ 1)

/-- Sample the new word with the folded claim as the first pending claim. The output statement
retains the history that defines the virtual old word. -/
@[no_expose] def oodStageKnowledgeStateFunction :
    (oracleVerifier (oodStage (B := O) (R := R) S idx mode)).KnowledgeStateFunction
      (sampleInput R C A V)
      (sampleOutput R C A V D A' word) := by
  cases mode with
  | none => exact noSamples R C A V S idx D A' word .none rfl (hu rfl)
  | block s =>
    cases s with
    | zero => exact noSamples R C A V S idx D A' word (.block 0) rfl (hu rfl)
    | succ s =>
      exact withHistory R C A V D A' word (oodBlock S (s + 1) idx) fun fs =>
        oodBlockKnowledgeStateFunction S _ idx D A' word (sampleAgreement R C A V fs)
          (hi (Nat.succ_pos s))
  | seq s =>
    cases s with
    | zero => exact noSamples R C A V S idx D A' word (.seq 0) rfl (hu rfl)
    | succ s =>
      exact withHistory R C A V D A' word (oodSeq S (s + 1) idx) fun fs =>
        oodSeqKnowledgeStateFunction S idx D A' word (sampleAgreement R C A V fs) _ (Nat.succ_pos s)
          (hi (Nat.succ_pos s))

/-- The sample stage returns the output witness unchanged. -/
theorem oodStageKnowledgeStateFunction_extractAlong
    (x : FoldStmt R (k' + c') × O.Data)
    (tr : OracleTranscript (oodStageSpec F Ch idx.length mode)) (w : Fin (2 ^ (k' + c')) → F) :
    (oodStageKnowledgeStateFunction R C A V S idx D A' word mode hi hu).extractAlong x tr w =
      some w := by
  cases mode with
  | none => exact badEventsKnowledgeStateFunction_extractAlong _ _ _ _ _ _ x tr w
  | block s =>
    cases s with
    | zero => exact badEventsKnowledgeStateFunction_extractAlong _ _ _ _ _ _ x tr w
    | succ s =>
      exact withHistory_extract R C A V D A' word (oodBlock S (s + 1) idx) _
        (fun _ => oodBlockKnowledgeStateFunction_extractAlong S _ idx D A' word _ _) x tr w
  | seq s =>
    cases s with
    | zero => exact badEventsKnowledgeStateFunction_extractAlong _ _ _ _ _ _ x tr w
    | succ s =>
      exact withHistory_extract R C A V D A' word (oodSeq S (s + 1) idx) _
        (fun _ => oodSeqKnowledgeStateFunction_extractAlong S idx D A' word _ _ _ _) x tr w

omit [Field F] [Fintype F] [DecidableEq F] in
private theorem seqSampler (s : ℕ) (q : OracleProtocolSpec) (len : ℕ)
    (u : UniformChallenges
      (repeatProtocolSpec (fun _ => oodStepSpec F Ch len) (s + 1) q)) :
    Nonempty (SampleableType Ch) := by
  induction s generalizing q with
  | zero =>
    obtain ⟨inst, _, _⟩ := uniform_next u
    exact ⟨inst⟩
  | succ s ih => exact ih _ u

private theorem noSamples_bound (h : mode.samples = 0)
    (u : UniformChallenges (oodStageSpec F Ch idx.length mode))
    (e : ChallengeNode oracleRoles (oodStageSpec F Ch idx.length mode) → ℝ≥0∞) :
    (noSamples R C A V S idx D A' word mode h (hu h)).LocallyBounded ⟨u.draw⟩ e := by
  refine KnowledgeStateFunction.LocallyBounded.mono (ε := 0) ?_ (fun _ => bot_le)
  unfold noSamples
  refine locallyBounded_badEventsKnowledgeStateFunction _ _ _ _ _ ?_ _
  exact fun _ => BadEventTree.bounded_none _

/-- A block charges one collision bound. A nonempty sequence charges its first step. -/
theorem oodStageKnowledgeStateFunction_locallyBounded [Fintype Ch] [Fintype Idx]
    (size : ℕ) (hc : 0 < mode.samples → S.CollisionBound)
    (hl : ∀ o, (candidates D k' A' (word o)).card ≤ size)
    (u : UniformChallenges (oodStageSpec F Ch idx.length mode)) :
    (oodStageKnowledgeStateFunction R C A V S idx D A' word mode hi hu).LocallyBounded
      ⟨u.draw⟩ (oodStageError S idx.length size mode) := by
  cases mode with
  | none =>
    exact noSamples_bound R C A V S idx D A' word _ hu rfl u _
  | block s =>
    cases s with
    | zero =>
      exact noSamples_bound R C A V S idx D A' word _ hu rfl u _
    | succ s =>
      refine withHistory_bound R C A V D A' word (oodBlock S (s + 1) idx) _ _ ?_ u
      intro fs v
      obtain ⟨inst, _, rfl⟩ := uniform_next v
      refine locallyBounded_badEventsKnowledgeStateFunction _ _ _ _ _ (fun x => ?_) _
      exact ⟨prob_oodStepBad_le (B := O) (S.block (s + 1)) D A' word
        (OutOfDomainSample.block_collisionBound (hc (Nat.succ_pos s)) _) size x.2 (hl _),
        fun _ _ _ => trivial⟩
  | seq s =>
    cases s with
    | zero =>
      exact noSamples_bound R C A V S idx D A' word _ hu rfl u _
    | succ s =>
      refine withHistory_bound R C A V D A' word (oodSeq S (s + 1) idx) _ _ ?_ u
      intro fs v
      obtain ⟨inst⟩ := seqSampler (F := F) (Ch := Ch) s .done idx.length v
      exact KnowledgeStateFunction.locallyBounded_of_prEvent_eq _
        (draw := ⟨uniformDraw (oodSeqSpec F Ch (s + 1) idx.length)⟩)
        (fun c event => UniformChallenges.prEvent_draw_eq HasUniformChallenges.uniform v c event)
        (oodSeqKnowledgeStateFunction_locallyBounded S idx D A' word (sampleAgreement R C A V fs)
          (hc (Nat.succ_pos s)) _ (Nat.succ_pos s) size hl (hi (Nat.succ_pos s)))

end Whir
