/-
Copyright (c) 2027 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import ArkLib.Interactive.BCS.BatchCorrectness
public import ArkLib.ToMathlib.Data.ENNReal.Operations

/-!
# Correctness of the opening phase on a fixed path

## Main statements

* `openings_correct` bounds the probability that all honest batches verify, for each source
  transcript and its list of decision reads.

## Implementation notes

Fix the ambient table. The verifier then acts deterministically on each opening transcript.
We can therefore sample the remaining commitments after the first batch interaction.
For this calculation, use a uniform sampler independent of the commitments. Then transfer
the bound to the actual sampler, which can depend on all the commitments.

## References

* [Chiesa, A., and Yogev, E., *Building Cryptographic Proofs from Hash Functions*][ChiesaYogev2024],
  Construction 24.1.1.

Parts of this file were produced with Claude (Anthropic) and Codex (OpenAI).
-/

@[expose] public section

namespace Interactive.BCS

open Interaction PFunctor FreeM Interaction.TwoParty.Lens OracleComp OracleSpec
open FunctionalCommitment
open scoped ENNReal

variable {ι : Type} {ambient : OracleSpec.{0, 0} ι} {p : OracleProtocolSpec}
  (table : QueryImpl ambient Id)

/-- Run an opening interaction and its decision under a fixed ambient table. -/
private def trial (q : ProtocolSpec) (P : OpeningStrategy ambient q)
    (V : Verifier ambient q PUnit PUnit) (draw : Draw q) : ProbComp (Option PUnit) :=
  simulateQ (unifFwdAnswerImpl table) (do
    let z ← Interaction.TwoParty.Lens.run q P
      (sampler plainRoles _ fun i => liftCompLeft (draw i))
    liftCompRight (V.verify ⟨⟩ z.1).run)

/-- A decision in the ambient interface has no remaining private coins. -/
private theorem fixedDecision {α : Type} (program : OracleComp ambient α) :
    simulateQ (unifFwdAnswerImpl table) (liftCompRight program) =
      pure (evalWithAnswerFn table program) :=
  (QueryImpl.simulateQ_add_liftComp_right (unifSpec.passthrough : QueryImpl unifSpec ProbComp)
    (table.liftTarget ProbComp) program).trans (simulateQ_liftTarget table program)

/-- The verdict of an appended trial is the conjunction of the two verdicts. -/
private theorem trial_append (q r : ProtocolSpec) (P : OpeningStrategy ambient q)
    (Q : OpeningStrategy ambient r) (V : Verifier ambient q PUnit PUnit)
    (W : Verifier ambient r PUnit PUnit) (d : Draw q) (e : Draw r) :
    trial table (q.append fun _ => r)
      (Generic.ProverStrategy.append (s₁ := q) (s₂ := fun _ => r) (Out := fun _ => PUnit)
        P fun _ _ => pure Q)
      (V.append (protocol₂ := fun _ => r) fun _ => W)
      ⟨combineDraw plainRoles q (fun _ => r) d fun _ => e⟩ =
    (do
      let x ← trial table q P V d
      let y ← trial table r Q W e
      pure (x.bind fun _ => y)) := by
  let draws := combineDraw plainRoles q (fun _ => r) d fun _ => e
  have prefixEq : prefixDraw plainRoles q (fun _ => r)
      (fun i => liftCompLeft (extraSpec := ambient) (draws i)) =
      fun i => liftCompLeft (d i) := by
    funext i
    rw [prefixDraw_comp plainRoles (m := ProbComp) (m' := OracleComp (unifSpec + ambient))
      (fun x => liftCompLeft x) q (fun _ => r) draws i]
    simp only [draws, prefixDraw_combineDraw]
  have suffixEq : suffixDraw plainRoles q (fun _ => r)
      (fun i => liftCompLeft (extraSpec := ambient) (draws i)) =
      fun _ i => liftCompLeft (e i) := by
    funext path i
    rw [suffixDraw_comp plainRoles (m := ProbComp) (m' := OracleComp (unifSpec + ambient))
      (fun x => liftCompLeft x) q (fun _ => r) draws path i]
    simp only [draws, suffixDraw_combineDraw]
  unfold trial
  erw [plainSampler_append_eq, prefixEq, suffixEq, run_appendSampler]
  simp only [bind_assoc, LawfulMonad.pure_bind, simulateQ_bind, fixedDecision]
  refine bind_congr fun ⟨tr, _, _⟩ => ?_
  refine bind_congr fun ⟨tail, _, _⟩ => ?_
  rw [Verifier.append_verify_transcript, OptionT.run_bind, Option.elimM,
    evalWithAnswerFn_bind]
  cases evalWithAnswerFn table (V.verify ⟨⟩ tr).run with
  | none => rfl
  | some u => cases u; rfl

/-- The second commitment can be sampled after the first interaction because both use
independent coins and neither changes the fixed table. -/
private theorem two_trials {A B : Type}
    (commit : ProbComp A) (more : ProbComp B)
    (head : A → ProbComp (Option PUnit)) (tail : B → ProbComp (Option PUnit))
    {x y : ℝ≥0∞}
    (h : 1 - x ≤ Pr{let ok ← commit >>= head}[ok.isSome])
    (t : 1 - y ≤ Pr{let ok ← more >>= tail}[ok.isSome]) :
    1 - (x + y) ≤ Pr{let ok ← (do
      let a ← commit
      let b ← more
      let left ← head a
      let right ← tail b
      pure (left.bind fun _ => right))}[ok.isSome] := by
  have swap :
      (do
        let a ← commit
        let b ← more
        let left ← head a
        let right ← tail b
        pure (left.bind fun _ => right)) =ᵈ
      (do
        let left ← commit >>= head
        let right ← more >>= tail
        pure (left.bind fun _ => right)) := by
    simp only [bind_assoc]
    exact EvalDistEq.bind_right _ fun a => OracleComp.EvalDistEq.bind_bind_swap more (head a) _
  rw [swap.prEvent_eq]
  refine (ENNReal.one_sub_add_le_mul x y).trans
    (mul_le_prEvent_bind_of_forall _ _ _ _ h ?_)
  rintro (_ | ⟨⟩) hs
  · contradiction
  · simpa only [Option.bind_some, _root_.bind_pure] using t

/-- The experiment with a single uniform sampler chosen before any commitments. -/
private def pathTrial (s : Schemes ambient p) (r : Path p)
    (data : (oracleMessageBundle p r).Data) (c : Claims s r)
    (draw : Draw (openings s r c)) : ProbComp (Option PUnit) := do
  let a ← simulateQ (unifFwdAnswerImpl table) (commitAll s r data)
  trial table (openings s r c) (openProver s r c a.1 a.2 data)
    (openVerifier s r c a.1) draw

/-- In each subtree, choose uniform draws independently of the public commitments and bound
the probability of accepting the entire path. -/
private theorem pathTrial_correct (s : Schemes ambient p) (r : Path p)
    (data : (oracleMessageBundle p r).Data) (qs : List (oracleMessageBundle p r).Query)
    (δ : ℝ≥0∞) (h : BatchCorrect table s δ) :
    ∃ draw : Draw (openings s r (claimsFor s r data qs)), IsUniformDraw draw ∧
      1 - δ ≤ Pr{let ok ← pathTrial table s r data (claimsFor s r data qs) draw}[ok.isSome] := by
  induction p generalizing δ with
  | pure u =>
    cases u
    refine ⟨⟨fun i => nomatch i.val⟩, (fun i => nomatch i.val), ?_⟩
    refine tsub_le_self.trans (le_of_eq ?_)
    symm
    rw [prEvent_eq_one_iff]
    intro z hz
    simp only [pathTrial, commitAll, simulateQ_pure, LawfulMonad.pure_bind, trial, simulateQ_bind,
      mem_support_bind_iff, openVerifier, fixedDecision, mem_support_pure_iff] at hz
    obtain ⟨_, _, rfl⟩ := hz
    rfl
  | liftBind a next ih =>
    cases a with
    | message X =>
      obtain ⟨x, r⟩ := r
      exact ih x (s x) r data qs δ (h x)
    | challenge X =>
      obtain ⟨⟨⟩, r⟩ := r
      exact ih () s r data qs δ h
    | oracle X I =>
      obtain ⟨⟨⟩, r⟩ := r
      obtain ⟨x, y, hle, hx, hy⟩ := h
      let keys := distinct s.1.eqQ qs
      let claim := claimsFor (p := next ()) s.2 r data.2 (qs.filterMap Sum.getRight?)
      let q := s.1.fc.sequentialBatch.openProtocolSpec keys
      let tail := openings (p := next ()) s.2 r claim
      obtain ⟨d, hu⟩ : ∃ d : Draw q, IsUniformDraw d := by
        obtain ⟨_, inst, _⟩ := hx
        exact ⟨_, s.1.batch_uniform keys⟩
      obtain ⟨e, hv, he⟩ := ih () s.2 r data.2 (qs.filterMap Sum.getRight?) y hy
      refine ⟨_, uniform_append q tail d (fun _ => e) hu (fun _ => hv), ?_⟩
      refine (tsub_le_tsub_left hle 1).trans ?_
      have hh := s.1.batch_acceptance table data.1 keys d hu hx
      dsimp only at hh
      rw [simulateQ_bind] at hh
      simp only [pathTrial, commitAll, simulateQ_bind, bind_assoc, simulateQ_pure,
        LawfulMonad.pure_bind, openProver, openVerifier]
      refine (two_trials _ _ _ _ hh he).trans ?_
      refine prEvent_bind_mono_of_forall_le _ _ _ _ _ fun a => ?_
      refine prEvent_bind_mono_of_forall_le _ _ _ _ _ fun b => ?_
      erw [trial_append table q tail]
      exact le_rfl

/-- At fixed data and reads, the probability of accepting every honest batch is at least
`1 - δ`. The challenge sampler can depend on the commitments as long as each draw is uniform. -/
theorem openings_correct (s : Schemes ambient p) (r : Path p)
    (data : (oracleMessageBundle p r).Data) (qs : List (oracleMessageBundle p r).Query)
    (draw : Commitments s r → Draw (openings s r (claimsFor s r data qs)))
    (hu : ∀ cm, IsUniformDraw (draw cm)) (δ : ℝ≥0∞) (h : BatchCorrect table s δ) :
    let c := claimsFor s r data qs
    1 - δ ≤ Pr{let ok ← (simulateQ (unifFwdAnswerImpl table) (do
      let a ← commitAll s r data
      let z ← Interaction.TwoParty.Lens.run (openings s r c) (openProver s r c a.1 a.2 data)
        (sampler plainRoles _ fun i => liftCompLeft (draw a.1 i))
      liftCompRight ((openVerifier s r c a.1).verify ⟨⟩ z.1).run))}[ok.isSome] := by
  intro c
  obtain ⟨d, hd, hacc⟩ := pathTrial_correct table s r data qs δ h
  refine hacc.trans (le_of_eq ?_)
  apply EvalDistEq.prEvent_eq
  rw [pathTrial, simulateQ_bind]
  refine EvalDistEq.bind_right _ fun a => ?_
  rw [trial, simulateQ_bind, simulateQ_bind]
  exact EvalDistEq.bind (uniform_run table _ (openProver s r c a.1 a.2 data)
    d (draw a.1) hd (hu a.1)) fun _ => .refl _

end Interactive.BCS
