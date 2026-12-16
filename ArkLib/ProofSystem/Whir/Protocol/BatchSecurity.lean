/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import ArkLib.ProofSystem.Whir.Protocol.Level
public import ArkLib.ProofSystem.Whir.Security

/-!
# Batching the claims of a WHIR read statement

The verifier checks the arity in both fixed modes. When the check passes, the claims of the
seed stage are exactly the pending claims. In count mode the pending list itself selects the
schedule. All three modes keep only the new oracle.

## Main definitions

* `Whir.BatchMode.ZeroEvadingAt`, `Whir.BatchMode.ReachableAt` and `Whir.BatchMode.errorAt`
  specify the security conditions and error of the schedule at the actual claim count.
* `Whir.seedClaims` lists the claims that the selected seed stage combines.
* `Whir.seedOnRead` applies the seed state function to those claims and the new oracle.
* `Whir.batchStageKnowledgeStateFunction` also enforces the arity check.

## Main statements

* `Whir.seedClaims_eq` recovers the original pending claims when the check passes.
* `Whir.batchStageKnowledgeStateFunction_extractAlong` returns the output witness unchanged.
* `Whir.batchStageKnowledgeStateFunction_boundedAt` requires reachability only at the given input.

## References

* [Arnon, G., Chiesa, A., Fenzi, G., and Yogev, E., *WHIR: Reed–Solomon Proximity Testing
    with Super-Fast Verification*][ACFY24]
-/

@[expose] public section

namespace Whir

open Interactive Interactive.Choreo OracleComp PFunctor
open scoped ENNReal

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {ι ι' Ch : Type} [Fintype ι']
  {k' c' : ℕ} (k : ℕ) (R : FoldingRound F ι (k' + c')) (C' : EvaluableCode F c' ι')
  (Aout : ℕ)

/-- The schedule selected for `count` pending claims is zero evading. -/
def BatchMode.ZeroEvadingAt [Fintype Ch] (mode : BatchMode F Ch) (count : ℕ) : Prop :=
  match mode with
  | .ofList B | .exact B => B.IsZeroEvading
  | .count S => (S count).IsZeroEvading

/-- The candidate's errors on the pending claims form a reachable vector for the schedule. -/
def BatchMode.ReachableAt {n : ℕ} (mode : BatchMode F Ch)
    (cls : List (LinearClaim F n)) (m : Fin (2 ^ n) → F) : Prop :=
  match mode with
  | .ofList B | .exact B => B.Reachable fun i => (LinearClaim.nth cls i).error m
  | .count S => (S cls.length).Reachable fun i => (cls.get i).error m

/-- The batching error for at most `size` candidates at the given claim count. -/
noncomputable def BatchMode.errorAt [Fintype Ch] (mode : BatchMode F Ch) (count size : ℕ) :
    ℝ≥0∞ :=
  match mode with
  | .ofList B | .exact B => batchError B size
  | .count S => batchError (S count) size

/-- Claims in the input relation of the selected seed stage, before the arity check. -/
def seedClaims {n : ℕ} (mode : BatchMode F Ch)
    (cls : List (LinearClaim F n)) : List (LinearClaim F n) :=
  match mode with
  | .ofList (t := t) _ => cls.take t
  | .exact (t := t) _ => List.ofFn fun i : Fin t => LinearClaim.nth cls i
  | .count _ => cls

omit [Fintype F] [DecidableEq F] [Fintype ι'] in
/-- The arity check ensures that the seed stage accounts for every pending claim. -/
theorem seedClaims_eq (mode : BatchMode F Ch)
    (x : ReadStmt R × (readOracles F ι ι' k k').Data) (tr : OracleTranscript (batchStageSpec Ch))
    (h : ∀ chk ∈ ((batchStage (Bo := (wordSlot F ι k).bundle)
      (Bn := (wordSlot F ι' k').bundle) mode x.1).eval x.2 tr).1, chk.holds = true) :
    seedClaims mode x.1.claims = x.1.claims := by
  obtain ⟨_, ⟨⟩⟩ := tr
  cases mode with
  | @ofList t _ =>
    have hl : x.1.claims.length ≤ t := of_decide_eq_true (h _ List.mem_cons_self)
    exact List.take_of_length_le hl
  | @exact t _ =>
    have hl : x.1.claims.length = t := of_decide_eq_true (h _ List.mem_cons_self)
    unfold seedClaims
    apply List.ext_getElem
    · exact List.length_ofFn.trans hl.symm
    · intro i _ hi
      rw [List.getElem_ofFn]
      exact List.getD_eq_getElem _ _ hi
  | count _ => rfl

/-- The seed stage reads the new oracle and the claims selected by the mode. Acceptance of
the level's batching script implies acceptance of this stage after projecting the oracle. -/
def seedOnRead (mode : BatchMode F Ch) :
    (oracleVerifier (batchStage (Bo := (wordSlot F ι k).bundle)
      (Bn := (wordSlot F ι' k').bundle) (R := R) mode)).KnowledgeStateFunction
      (W := fun _ _ => Fin (2 ^ (k' + c')) → F)
      (batchInRel (S := ReadStmt R) (O := readOracles F ι ι' k k') C' k' Aout (fun y => y.2.2)
        (fun y => seedClaims mode y.1.claims))
      (fun _ _ => batchOutRel (O := (wordSlot F ι' k').bundle) C' k' Aout (fun y => y.2)) := by
  cases mode with
  | @ofList t B =>
    let K := batchSeedOfListKnowledgeStateFunction (O := (wordSlot F ι' k').bundle)
      B C' k' Aout (fun y => y.2) (fun y => y.2) (fun _ _ _ => rfl)
    refine (KnowledgeStateFunction.comapFamily (fun _ : Unit => K)
      (fun _ : ReadStmt R × (readOracles F ι ι' k k').Data => ())
      (fun x => (⟨x.1.claims.take t, List.length_take_le _ _⟩, x.2.2))).restrictOutput ?_
    rintro x ⟨ρ, ⟨⟩⟩ w h
    have hout := (oracleVerifier_validAcceptance_iff _ _ _ _ _).mp h
    have hl : x.1.claims.length ≤ t := of_decide_eq_true (hout.1 _ List.mem_cons_self)
    refine (oracleVerifier_validAcceptance_iff _ _ _ _ _).mpr ⟨fun _ hmem => (nomatch hmem), ?_⟩
    change batchOutRel (O := (wordSlot F ι' k').bundle) C' k' Aout (fun y => y.2)
      (LinearClaim.combine (B.coeffs ρ) (fun i => LinearClaim.nth (x.1.claims.take t) i), x.2.2) w
    rw [List.take_of_length_le hl]
    exact hout.2
  | exact B =>
    let K := batchSeedKnowledgeStateFunction (O := (wordSlot F ι' k').bundle)
      B C' k' Aout (fun y => y.2) (fun y => y.2) (fun _ _ _ => rfl)
    refine (KnowledgeStateFunction.comapFamily (fun _ : Unit => K)
      (fun _ : ReadStmt R × (readOracles F ι ι' k k').Data => ())
      (fun x => (fun i => LinearClaim.nth x.1.claims i, x.2.2))).restrictOutput ?_
    rintro x ⟨ρ, ⟨⟩⟩ w h
    exact (oracleVerifier_validAcceptance_iff _ _ _ _ _).mpr
      ⟨fun _ hmem => (nomatch hmem), ((oracleVerifier_validAcceptance_iff _ _ _ _ _).mp h).2⟩
  | count S =>
    let K := fun cls => batchSeedForKnowledgeStateFunction (C := fun _ => Ch)
      (O := (wordSlot F ι' k').bundle) S C' k' Aout cls (fun y => y.2) (fun y => y.2)
      (fun _ _ => rfl)
    refine (KnowledgeStateFunction.comapFamily K
      (fun x : ReadStmt R × (readOracles F ι ι' k k').Data => x.1.claims)
      (fun x => ((), x.2.2))).restrictOutput ?_
    rintro x ⟨ρ, ⟨⟩⟩ w h
    exact (oracleVerifier_validAcceptance_iff _ _ _ _ _).mpr
      ⟨fun _ hmem => (nomatch hmem), ((oracleVerifier_validAcceptance_iff _ _ _ _ _).mp h).2⟩

/-- The batching stage maps the read relation to the candidate relation for the new word
and its combined claim. The verifier's arity check justifies the change of claim list. -/
def batchStageKnowledgeStateFunction (mode : BatchMode F Ch) :
    (oracleVerifier (batchStage (Bo := (wordSlot F ι k).bundle)
      (Bn := (wordSlot F ι' k').bundle) (R := R) mode)).KnowledgeStateFunction
      (W := fun _ _ => Fin (2 ^ (k' + c')) → F)
      (readOutRel (B := readOracles F ι ι' k k') R C' Aout (fun y => y.2.2))
      (fun _ _ => batchOutRel (O := (wordSlot F ι' k').bundle) C' k' Aout (fun y => y.2)) := by
  refine ((seedOnRead k R C' Aout mode).condition
    (fun x => seedClaims mode x.1.claims = x.1.claims) ?_).weakenInput ?_
  · intro x tr w h
    exact ⟨seedClaims_eq k R mode x tr ((oracleVerifier_validAcceptance_iff _ _ _ _ _).mp h).1, h⟩
  · rintro x w ⟨heq, h⟩
    rw [readOutRel_eq_batchInRel]
    simp only [batchInRel, CandidateRel, heq] at h ⊢
    exact h

/-- The verifier projects its oracle data, while the extractor keeps the message. -/
theorem batchStageKnowledgeStateFunction_extractAlong (mode : BatchMode F Ch)
    (x : ReadStmt R × (readOracles F ι ι' k k').Data)
    (tr : OracleTranscript (batchStageSpec Ch)) (w : Fin (2 ^ (k' + c')) → F) :
    (batchStageKnowledgeStateFunction k R C' Aout mode).extractAlong x tr w = some w := by
  obtain ⟨ρ, ⟨⟩⟩ := tr
  cases mode with
  | @ofList t B =>
    exact batchSeedOfListKnowledgeStateFunction_extractAlong (O := (wordSlot F ι' k').bundle)
      B C' k' Aout (fun y => y.2) (fun y => y.2) (fun _ _ _ => rfl)
      (⟨x.1.claims.take t, List.length_take_le _ _⟩, x.2.2) ⟨ρ, ⟨⟩⟩ w
  | exact B =>
    exact batchSeedKnowledgeStateFunction_extractAlong (O := (wordSlot F ι' k').bundle)
      B C' k' Aout (fun y => y.2) (fun y => y.2) (fun _ _ _ => rfl)
      (fun i => LinearClaim.nth x.1.claims i, x.2.2) ⟨ρ, ⟨⟩⟩ w
  | count S =>
    exact batchSeedForKnowledgeStateFunction_extractAlong (C := fun _ => Ch)
      (O := (wordSlot F ι' k').bundle) S C' k' Aout x.1.claims (fun y => y.2) (fun y => y.2)
      (fun _ _ => rfl) ((), x.2.2) ⟨ρ, ⟨⟩⟩ w

omit [Fintype F] [DecidableEq F] in
private theorem nth_take {n t : ℕ} (cls : List (LinearClaim F n)) (i : Fin t) :
    LinearClaim.nth (cls.take t) i = LinearClaim.nth cls i := by
  unfold LinearClaim.nth
  by_cases h : i.val < cls.length
  · have ht : i.val < (cls.take t).length := by
      rw [List.length_take, Nat.lt_min]
      exact ⟨i.isLt, h⟩
    rw [List.getD_eq_getElem _ _ ht, List.getD_eq_getElem _ _ h, List.getElem_take]
  · have ht : (cls.take t).length ≤ i.val :=
      (List.take_sublist _ _).length_le.trans (Nat.le_of_not_lt h)
    rw [List.getD_eq_default _ _ ht, List.getD_eq_default _ _ (Nat.le_of_not_lt h)]

/-- A uniform seed costs at most `b` when that bound covers the schedule at this input.
The schedule need only cover the error vectors of candidates for the actual new word. -/
theorem batchStageKnowledgeStateFunction_boundedAt [Fintype Ch] (mode : BatchMode F Ch)
    (x : ReadStmt R × (readOracles F ι ι' k k').Data) (size : ℕ) (b : ℝ≥0∞)
    (hz : mode.ZeroEvadingAt x.1.claims.length)
    (hr : ∀ m ∈ candidates C' k' Aout x.2.2, mode.ReachableAt x.1.claims m)
    (hl : (candidates C' k' Aout x.2.2).card ≤ size)
    (hb : mode.errorAt x.1.claims.length size ≤ b)
    (u : UniformChallenges (batchStageSpec Ch)) :
    KnowledgeStateFunction.BoundedAt (batchStageKnowledgeStateFunction k R C' Aout mode)
      ⟨u.draw⟩ (combineDraw (m := fun _ => ℝ≥0∞) oracleRoles (batchSeedSpec Ch)
        (fun _ => OracleProtocolSpec.done) (fun _ => b) fun _ _ => 0) x := by
  let ε := combineDraw (m := fun _ => ℝ≥0∞) oracleRoles (batchSeedSpec Ch)
    (fun _ => OracleProtocolSpec.done) (fun _ => b) fun _ _ => 0
  unfold batchStageKnowledgeStateFunction
  refine KnowledgeStateFunction.BoundedAtPrefixDraw.weakenInput
    (KnowledgeStateFunction.BoundedAtPrefixDraw.condition ?_)
  cases mode with
  | @ofList t B =>
    let y : { cls : List (LinearClaim F (k' + c')) // cls.length ≤ t } ×
        (wordSlot F ι' k').bundle.Data := (⟨x.1.claims.take t, List.length_take_le _ _⟩, x.2.2)
    change KnowledgeStateFunction.BoundedAt
      (batchSeedOfListKnowledgeStateFunction (O := (wordSlot F ι' k').bundle)
        B C' k' Aout (fun y => y.2) (fun y => y.2) (fun _ _ _ => rfl)) ⟨u.draw⟩ ε y
    obtain ⟨inst, _, rfl⟩ := uniform_next u
    unfold batchSeedOfListKnowledgeStateFunction
    refine boundedAt_badEventsKnowledgeStateFunction _ _ _ _ _ _ _ ?_
    refine ⟨(prob_batchSeedOfListBad_le (O := (wordSlot F ι' k').bundle)
      B C' k' Aout (fun y => y.2) hz y ?_ hl).trans hb, fun _ _ => trivial⟩
    intro m hm
    change B.Reachable fun i => (LinearClaim.nth (x.1.claims.take t) i).error m
    simp only [nth_take]
    exact hr m hm
  | @exact t B =>
    let y := (fun i : Fin t => LinearClaim.nth x.1.claims i, x.2.2)
    change KnowledgeStateFunction.BoundedAt
      (batchSeedKnowledgeStateFunction (O := (wordSlot F ι' k').bundle)
        B C' k' Aout (fun y => y.2) (fun y => y.2) (fun _ _ _ => rfl)) ⟨u.draw⟩ ε y
    obtain ⟨inst, _, rfl⟩ := uniform_next u
    unfold batchSeedKnowledgeStateFunction
    refine boundedAt_badEventsKnowledgeStateFunction _ _ _ _ _ _ _ ?_
    exact ⟨(prob_batchSeedBad_le (O := (wordSlot F ι' k').bundle)
      B C' k' Aout (fun y => y.2) hz y hr hl).trans hb, fun _ _ => trivial⟩
  | count S =>
    change KnowledgeStateFunction.BoundedAt
      (batchSeedForKnowledgeStateFunction (C := fun _ => Ch) (O := (wordSlot F ι' k').bundle)
        S C' k' Aout x.1.claims (fun y => y.2) (fun y => y.2) (fun _ _ => rfl))
      ⟨u.draw⟩ ε ((), x.2.2)
    obtain ⟨inst, _, rfl⟩ := uniform_next u
    unfold batchSeedForKnowledgeStateFunction
    refine boundedAt_badEventsKnowledgeStateFunction _ _ _ _ _ _ _ ?_
    exact ⟨(prob_batchSeedForBad_le (C := fun _ => Ch) (O := (wordSlot F ι' k').bundle)
      S C' k' Aout x.1.claims (fun y => y.2) hz ((), x.2.2) hr hl).trans hb,
      fun _ _ => trivial⟩

end Whir
