/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import ArkLib.Interactive.BCS.BatchCorrectness
public import ArkLib.Interactive.BCS.General.Correctness

/-!
# Correctness of the basic interactive commitments

The commitments of `ArkLib.Interactive.BCS.General.InteractiveCommitment` are correct. The identity
commitment and the commitment that sends the message in the clear have error zero, and a functional
commitment has the error of its honest batch openings.

## Main statements

* `InteractiveCommitment.id_correct`, `InteractiveCommitment.clear_correct`: these commitments are
  correct with error zero.
* `InteractiveCommitment.ofFunctionalCommitment_correct`: a functional commitment whose honest batch
  openings fail with probability at most `δ` is correct with error `δ`.
* `runWithDraws_message`, `runWithDraws_oracle`: a run of a protocol with a single public or oracle
  message is the run of the prover's computation.

## Implementation notes

Every statement is at a fixed table of ambient answers, as in
`ArkLib.Interactive.BCS.General.Correctness`. The hypothesis `BCS.Scheme.BatchCorrect` on a
functional commitment makes two demands beside the error bound.

* The setup returns the public parameters of the scheme without a query or a coin
  (`fc.setup = pure pp`). This is why the interactive commitment can fix them in advance. The
  hypothesis does not cover a functional commitment with sampled public parameters.
* Every challenge type of every single opening protocol has a `SampleableType` instance. The error
  bound is for a batch whose challenges these instances draw. By
  `runWithDraws_toOracle_evalDistEq`, the same bound holds for every other uniform draw, as
  `InteractiveCommitment.Correct` requires.

The identity commitment and the commitment in the clear have no challenges, and their correctness
needs only that answers can be compared.

## References

* [Chiesa, A., and Yogev, E., *Building Cryptographic Proofs from Hash Functions*][ChiesaYogev2024]
* [Chiesa, A., Guan, Z., Knabenhans, C., and Yu, Z.,
  *On the Fiat–Shamir Security of Succinct Arguments from Functional Commitments*][CGKY25]

Parts of this file were produced with Claude (Anthropic).
-/

@[expose] public section

namespace Interactive.BCS.General

open Interaction PFunctor FreeM Interaction.TwoParty.Lens OracleComp OracleSpec
open scoped ENNReal

variable {ι : Type} {ambient : OracleSpec.{0, 0} ι} {X : Type} {I : OracleInterface X}

/-- If the computed or queried answers are the answers of `x`, then `checkClaims` accepts the claims
that are true for `x`. -/
theorem simulateQ_checkClaims {κ ι' : Type} {spec : OracleSpec κ} {spec' : OracleSpec ι'}
    [∀ q, DecidableEq (I.spec q)] (impl : QueryImpl spec (OracleComp spec'))
    (answer : (q : I.Query) → OracleComp spec (I.spec q)) (x : X)
    (h : ∀ q, simulateQ impl (answer q) = pure (I.answer x q)) :
    (queries : List I.Query) →
      simulateQ impl (checkClaims answer queries (I.batch.answer x queries)).run =
        pure (some ⟨⟩)
  | [] => simulateQ_pure _ _
  | q :: rest => by
    have tail := simulateQ_checkClaims impl answer x h rest
    rw [checkClaims, OptionT.run_bind, Option.elimM, simulateQ_bind]
    erw [OptionT.run_monadLift, simulateQ_map, h q]
    refine (bind_map_left _ _ _).trans ((LawfulMonad.pure_bind _ _).trans ?_)
    have accept : guard (I.answer x q = I.batch.answer x (q :: rest) ⟨0, Nat.succ_pos _⟩) =
        (pure () : OptionT (OracleComp spec) Unit) := ite_eq_left rfl
    simp only [Option.elim]
    erw [accept, LawfulMonad.pure_bind]
    exact tail

/-- **A run of a protocol with a single public message.** Let the prover compute the message and
its output with `P`. The run, followed by `g`, is `P` followed by `g` on the transcript that holds
the message, the prover's output and the verifier's unit output. The run draws no challenge. -/
theorem runWithDraws_message {Out β : Type} (P : OracleComp (unifSpec + ambient) (X × Out))
    (draw : ChallengeDraw (.message X fun _ => .done))
    (g : (_ : OracleTranscript (.message X fun _ => .done)) × Out × Unit →
      OracleComp (unifSpec + ambient) β) :
    (runWithDraws (.message X fun _ => .done) (Out := fun _ => Out)
      (do let (x, out) ← P; pure ⟨x, pure out⟩) draw >>= g) =
      P >>= fun z => g ⟨⟨z.1, ⟨⟩⟩, z.2, ()⟩ := by
  unfold runWithDraws
  erw [run_sampler_sender (roles := oracleRoles) (a := .message X)
    (next := fun _ => OracleProtocolSpec.done) rfl, cast_eq, bind_assoc]
  refine bind_congr fun z => ?_
  erw [LawfulMonad.pure_bind, run_done (l := oracleRoles) (OutP := fun _ => Out)
    (OutC := fun _ => Unit) (pure z.2) (pure ()), LawfulMonad.pure_bind]

/-- **A run of a protocol with a single oracle message.** Let the prover compute the message and
its output with `P`. The run, followed by `g`, is `P` followed by `g` on the transcript that holds
the message, the prover's output and the verifier's unit output. The run draws no challenge. -/
theorem runWithDraws_oracle {Out β : Type} (P : OracleComp (unifSpec + ambient) (X × Out))
    (draw : ChallengeDraw (.oracle X I .done))
    (g : (_ : OracleTranscript (.oracle X I .done)) × Out × Unit →
      OracleComp (unifSpec + ambient) β) :
    (runWithDraws (.oracle X I .done) (Out := fun _ => Out)
      (do let (x, out) ← P; pure ⟨x, pure out⟩) draw >>= g) =
      P >>= fun z => g ⟨⟨z.1, ⟨⟩⟩, z.2, ()⟩ := by
  unfold runWithDraws
  erw [run_sampler_sender (roles := oracleRoles) (a := .oracle X I)
    (next := fun _ => OracleProtocolSpec.done) rfl, cast_eq, bind_assoc]
  refine bind_congr fun z => ?_
  erw [LawfulMonad.pure_bind, run_done (l := oracleRoles) (OutP := fun _ => Out)
    (OutC := fun _ => Unit) (pure z.2) (pure ()), LawfulMonad.pure_bind]

/-- A verdict that is always acceptance has error zero. -/
private theorem one_sub_zero_le_prEvent {program : ProbComp (Option PUnit)}
    (h : program = pure (some ⟨⟩)) : 1 - 0 ≤ Pr{let verdict ← program}[verdict.isSome] := by
  refine tsub_le_self.trans (le_of_eq (Eq.symm ?_))
  rw [h, prEvent_eq_one_iff]
  intro z hz
  rw [mem_support_pure_iff] at hz
  rw [hz]
  rfl

namespace InteractiveCommitment

/-- The identity commitment is correct with error zero. -/
theorem id_correct [∀ q, DecidableEq (I.spec q)] (table : QueryImpl ambient Id) :
    (InteractiveCommitment.id ambient X I).Correct table 0 := by
  intro x queries c commitDraw openDraw _ _
  refine one_sub_zero_le_prEvent ?_
  have commit := runWithDraws_oracle (pure (x, PUnit.unit)) commitDraw fun z =>
    runOpening ((InteractiveCommitment.id ambient X I).openProver x z.1 z.2.1 c)
      ((InteractiveCommitment.id ambient X I).openVerifier (toView _ z.1) c) (viewMessages _ z.1)
      (openDraw z.1 z.2.1)
  refine (congrArg (simulateQ (unifFwdAnswerImpl table))
    (commit.trans (LawfulMonad.pure_bind _ _))).trans ?_
  refine (congrArg (simulateQ (unifFwdAnswerImpl table)) (runOpening_done (pure ⟨⟩)
    ((InteractiveCommitment.id ambient X I).openVerifier ⟨⟨⟩, ⟨⟩⟩ c) (x, ()) _)).trans ?_
  erw [LawfulMonad.pure_bind, simulateQ_unifFwdAnswerImpl_liftCompRight]
  refine congrArg pure ?_
  refine (congrArg (evalWithAnswerFn table)
    (simulateQ_checkClaims _ _ x (fun q => ?_) queries)).trans rfl
  exact simulateQ_spec_query _ _

/-- The commitment that sends the message in the clear is correct with error zero. -/
theorem clear_correct [∀ q, DecidableEq (I.spec q)] (table : QueryImpl ambient Id) :
    (clear ambient X I).Correct table 0 := by
  intro x queries c commitDraw openDraw _ _
  refine one_sub_zero_le_prEvent ?_
  have commit := runWithDraws_message (pure (x, PUnit.unit)) commitDraw fun z =>
    runOpening ((clear ambient X I).openProver x z.1 z.2.1 c)
      ((clear ambient X I).openVerifier (toView _ z.1) c) (viewMessages _ z.1)
      (openDraw z.1 z.2.1)
  refine (congrArg (simulateQ (unifFwdAnswerImpl table))
    (commit.trans (LawfulMonad.pure_bind _ _))).trans ?_
  refine (congrArg (simulateQ (unifFwdAnswerImpl table)) (runOpening_done (pure ⟨⟩)
    ((clear ambient X I).openVerifier ⟨x, ⟨⟩⟩ c) () _)).trans ?_
  erw [LawfulMonad.pure_bind, simulateQ_unifFwdAnswerImpl_liftCompRight]
  refine congrArg pure ?_
  exact (congrArg (evalWithAnswerFn table)
    (simulateQ_checkClaims _ _ x (fun q => simulateQ_pure _ _) queries)).trans rfl

end InteractiveCommitment

/-- Reading a prover of a plain protocol as a prover of a protocol without oracle messages does not
change the distribution of its transcript at a fixed table and under uniform challenges. -/
theorem runWithDraws_toOracle_evalDistEq (table : QueryImpl ambient Id) (q : ProtocolSpec)
    (P : ProverStrategy (unifSpec + ambient) q (fun _ => PUnit))
    {draw : ChallengeDraw q.toOracle} {draw' : Draw q} (h : draw.IsUniform)
    (h' : IsUniformDraw draw') {β : Type} (g : Transcript q → OracleComp (unifSpec + ambient) β) :
    simulateQ (unifFwdAnswerImpl table) (do
      let z ← runWithDraws q.toOracle (ProverStrategy.toOracle q P) draw
      g (q.ofViewTranscript (toView _ z.1))) =ᵈ
    simulateQ (unifFwdAnswerImpl table) (do
      let z ← Interaction.TwoParty.Lens.run q P
        (sampler plainRoles q fun i => liftCompLeft (draw' i))
      g z.1) := by
  unfold runWithDraws
  induction q using FreeM.rec with
  | pure u =>
    cases u
    erw [run_done (l := oracleRoles) (OutP := fun _ => PUnit) (OutC := fun _ => Unit) P (pure ()),
      run_done (l := plainRoles) (OutP := fun _ => PUnit) (OutC := fun _ => Unit) P (pure ())]
    exact .refl _
  | liftBind a next ih =>
    cases a with
    | message X =>
      erw [run_sampler_sender (roles := oracleRoles) (a := .message X)
        (next := fun x => ProtocolSpec.toOracle (next x)) rfl,
        run_sampler_sender (roles := plainRoles) (a := .message X) (next := next) rfl,
        cast_eq, cast_eq, ProverStrategy.toOracle, bind_assoc,
        simulateQ_bind, simulateQ_bind]
      case a => exact ()
      refine EvalDistEq.bind_right _ fun x => ?_
      erw [LawfulMonad.pure_bind]
      exact ih x.1 x.2 (h.child x.1)
          (draw' := ⟨fun c => draw' ⟨.inr ⟨x.1, c.val⟩, c.property⟩⟩)
          (fun c => h' ⟨.inr ⟨x.1, c.val⟩, c.property⟩) fun tr => g ⟨x.1, tr⟩
    | challenge C =>
      erw [run_sampler_receiver (roles := oracleRoles) (a := .challenge C)
        (next := fun x => ProtocolSpec.toOracle (next x)) rfl,
        run_sampler_receiver (roles := plainRoles) (a := .challenge C) (next := next) rfl,
        cast_eq, cast_eq, ProverStrategy.toOracle, bind_assoc,
        simulateQ_bind, simulateQ_bind]
      case a => exact ()
      refine EvalDistEq.bind_right _ fun respond => ?_
      erw [LawfulMonad.pure_bind, simulateQ_bind, simulateQ_bind,
        simulateQ_unifFwdAnswerImpl_liftCompLeft, simulateQ_unifFwdAnswerImpl_liftCompLeft]
      have same : draw ⟨.inl ⟨⟩, rfl⟩ =ᵈ draw' ⟨.inl ⟨⟩, rfl⟩ := by
        obtain ⟨a, ha⟩ := h ⟨.inl ⟨⟩, rfl⟩
        obtain ⟨b, hb⟩ := h' ⟨.inl ⟨⟩, rfl⟩
        rw [ha, hb]
        exact SampleableType.uniformSample_eq_dist a b
      exact EvalDistEq.bind same fun c => ih ⟨⟩ (respond c) (h.child ())
          (draw' := ⟨fun i => draw' ⟨.inr ⟨⟨⟩, i.val⟩, i.property⟩⟩)
          (fun i => h' ⟨.inr ⟨⟨⟩, i.val⟩, i.property⟩) fun tr => g ⟨c, tr⟩

/-- A functional commitment is correct with error `δ` if its honest batch openings fail with
probability at most `δ`, in the sense of `BCS.Scheme.BatchCorrect`. -/
theorem InteractiveCommitment.ofFunctionalCommitment_correct (scheme : Scheme ambient I)
    (table : QueryImpl ambient Id) {δ : ℝ≥0∞} (h : scheme.BatchCorrect table δ) :
    (ofFunctionalCommitment scheme.fc scheme.pp).Correct table δ := by
  intro x queries c commitDraw openDraw _ hopen
  have bound := h
  obtain ⟨_, inst, _⟩ := bound
  let draw := scheme.fc.sequentialBatchSampler
    (FunctionalCommitment.ChallengeSampler.uniform scheme.fc) queries
  have uniform : IsUniformDraw draw := scheme.batch_uniform queries
  refine (scheme.batch_acceptance table x queries draw uniform h).trans (le_of_eq ?_)
  have run := congrArg (simulateQ (unifFwdAnswerImpl table))
    (runWithDraws_message (scheme.fc.commit scheme.pp x) commitDraw fun z =>
      runOpening ((ofFunctionalCommitment scheme.fc scheme.pp).openProver x z.1 z.2.1 c)
        ((ofFunctionalCommitment scheme.fc scheme.pp).openVerifier (toView _ z.1) c)
        (viewMessages _ z.1) (openDraw z.1 z.2.1))
  refine Eq.trans (EvalDistEq.prEvent_eq ?_ _)
    (congrArg (fun program : ProbComp (Option PUnit) => Pr{let y ← program}[y.isSome]) run.symm)
  rw [simulateQ_bind, simulateQ_bind]
  refine EvalDistEq.bind_right _ fun ⟨cm, aux⟩ => ?_
  refine (runWithDraws_toOracle_evalDistEq table _ _ (hopen ⟨cm, ⟨⟩⟩ aux) uniform fun tr =>
    liftCompRight ((scheme.fc.sequentialBatch.verifier queries).verify
      (scheme.pp, cm, I.batch.answer x queries) tr).run).symm.trans ?_
  unfold runOpening
  rw [simulateQ_bind, simulateQ_bind]
  refine EvalDistEq.bind_right _ fun z => ?_
  have verdict := AmbientOracleVerifier.ofVerifier_verifyWith (ambient := ambient)
    (inputOracles := oracleMessageBundle (.message scheme.fc.Cm fun _ => .done) ⟨cm, ⟨⟩⟩)
    ⟨fun _ => (scheme.fc.sequentialBatch.verifier queries).verify
      (scheme.pp, cm, I.batch.answer x queries)⟩ PUnit.unit (toView _ z.1) ((), viewMessages _ z.1)
  exact evalDistEq_of_eq (congrArg (fun program : OptionT (OracleComp ambient) PUnit =>
    simulateQ (unifFwdAnswerImpl table) (liftCompRight program.run)) verdict.symm)

end Interactive.BCS.General
