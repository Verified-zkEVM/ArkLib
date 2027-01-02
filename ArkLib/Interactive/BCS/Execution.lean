/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import ArkLib.Interactive.BCS.Interleaving
public import ArkLib.Interactive.Security.RunPrivateDraws
public import ArkLib.Interactive.Security.Adaptive

/-!
# Execution equations for the BCS compiler

The step equations describe the actual effects. Only the last theorem reorders independent
draws. It compares the honest outputs after sampling the source first, as needed for
completeness of the variant of Construction 24.1.1 of [ChiesaYogev2024].

## Main statements

* `verify_eq` identifies the replay and authentication phases.
* `replay_claimsFor` recovers the decision from honest answers.
* `run_compile` compares the compiled run with `sourceThenOpen`.

## Implementation notes

When replay rejects, the compiled verifier skips authentication. The reordered run may
perform the remaining checks because their result and final world state are discarded.

## References

* [Chiesa, A., and Yogev, E., *Building Cryptographic Proofs from Hash Functions*][ChiesaYogev2024],
  Construction 24.1.1.

Parts of this file were produced with Claude (Anthropic) and Codex (OpenAI).
-/

@[expose] public section

namespace Interactive.BCS

open Interaction PFunctor FreeM Interaction.TwoParty.Lens OracleComp OracleSpec
open scoped ENNReal

variable {ι : Type} {ambient : OracleSpec.{0, 0} ι} {p : OracleProtocolSpec}
  {X S T W U : Type} {I : OracleInterface X} {B : OracleBundle}

variable {A D : Type}

/-- A public send forwards the message and selects its own continuation. -/
theorem commitProver_message {next : X → OracleProtocolSpec}
    (s : Schemes ambient (.message X next)) (k : Path (OracleProtocolSpec.message X next) →
      ProtocolSpec)
    (f : (v : ViewTranscript (.message X next)) →
      (oracleMessageBundle _ v.path).Data → Commitments s v.path → Aux s v.path → A →
      ProverStrategy (unifSpec + ambient) (k v.path) (fun _ => D))
    (P : OracleProverStrategy unifSpec (.message X next) (fun _ => A)) :
    commitProver s k f P = (do
      let ⟨x, tail⟩ ← liftComp (show ProbComp _ from P) (unifSpec + ambient)
      pure ⟨x, commitProver (p := next x) (s x) (fun r => k ⟨x, r⟩)
        (fun v => f ⟨x, v⟩) tail⟩) := by
  rfl

/-- At an oracle send the commitment precedes every subsequent action. -/
theorem commitProver_oracle (a : Scheme ambient I) (s : Schemes ambient p)
    (k : Path (OracleProtocolSpec.oracle X I p) → ProtocolSpec)
    (f : (v : ViewTranscript (.oracle X I p)) → (oracleMessageBundle _ v.path).Data →
      Commitments (p := .oracle X I p) (a, s) v.path → Aux (p := .oracle X I p) (a, s) v.path →
      A → ProverStrategy (unifSpec + ambient) (k v.path) (fun _ => D))
    (P : OracleProverStrategy unifSpec (.oracle X I p) (fun _ => A)) :
    commitProver (p := .oracle X I p) (a, s) k f P = (do
      let ⟨x, tail⟩ ← liftComp (show ProbComp _ from P) (unifSpec + ambient)
      let (cm, state) ← a.fc.commit a.pp x
      pure ⟨cm, commitProver s (fun r => k ⟨(), r⟩)
        (fun v d cms aux => f ⟨(), v⟩ (x, d) (cm, cms) (state, aux)) tail⟩) := by
  rfl

/-- The prover acts before the draw and passes the actual challenge to the source. -/
theorem commitProver_challenge (C : Type) (s : Schemes ambient p)
    (k : Path (OracleProtocolSpec.challenge C p) → ProtocolSpec)
    (f : (v : ViewTranscript (.challenge C p)) → (oracleMessageBundle _ v.path).Data →
      Commitments s v.path.2 → Aux s v.path.2 → A →
      ProverStrategy (unifSpec + ambient) (k v.path) (fun _ => D))
    (P : OracleProverStrategy unifSpec (.challenge C p) (fun _ => A)) :
    commitProver (p := .challenge C p) s k f P = (do
      let more ← liftComp (show ProbComp _ from P) (unifSpec + ambient)
      pure fun x => commitProver s (fun r => k ⟨(), r⟩) (fun v => f ⟨x, v⟩) (more x)) := by
  rfl

/-- The source leaf action runs exactly once before the claims. -/
theorem commitProver_done (s : Schemes ambient .done) (q : ProtocolSpec)
    (f : ViewTranscript .done → Unit → Unit → Unit → A →
      ProverStrategy (unifSpec + ambient) q (fun _ => D)) (P : ProbComp A) :
    commitProver s (fun _ => q) f P =
      Strategy.joinSlot (f ⟨⟩ () () () <$> liftComp P (unifSpec + ambient)) := by
  rfl

variable (s : Schemes ambient p) (V : OracleVerifier p S T B .empty)

/-- On a failed replay the verifier makes no ambient call. On success it preserves the
replayed output precisely when every batch verifies. -/
theorem verify_eq (input : S × B.Data) (tr : Transcript (protocol s)) :
    ((verifier s V).verify input tr).run = (do
      let ⟨v, cm, c, proof⟩ := parse s (openingPhase s) tr
      match replay s V input v c with
      | none => pure none
      | some out =>
        let ok ← ((openVerifier s v.path c cm).verify ⟨⟩ proof).run
        return ok.map fun _ => out) := by
  rfl

/-- A successful check supplies the actual decision log, including its accepted output. -/
theorem replay_eq_some_iff (input : S × B.Data) (v : ViewTranscript p)
    (c : Claims s v.path) (out : T) :
    replay s V input v c = some out ↔
      ∃ log, simulateQ (OracleVerifier.replayAnswers (inputOracles := B) (protocol := p)
        (path := v.path) input.2 (answers s v.path c)) (V.verify input.1 v).run.withQueryLog =
          some (some out, log) ∧ exactDomains s v.path c (OracleVerifier.messageReads
            (inputOracles := B) (protocol := p) (path := v.path) log) = true := by
  exact V.checkedReplay_eq_some_iff _ _ _ _ _ _

/-- A lookup in an honest table succeeds at every listed query. -/
theorem lookup_answer (eqQ : DecidableEq I.Query) (x : X) (q : I.Query)
    (qs : List I.Query) (h : q ∈ qs) :
    lookup (I := I) eqQ q qs (I.batch.answer x qs) = some (I.answer x q) := by
  induction qs with
  | nil => cases h
  | cons a qs ih =>
    rw [lookup]
    split
    · subst a
      rfl
    · exact ih ((List.mem_cons.mp h).resolve_left (Ne.symm ‹a ≠ q›))

/-- Honest tables have the prescribed domains and cover all the reads, even repeated ones. -/
theorem claimsFor_spec (r : Path p) (d : (oracleMessageBundle p r).Data)
    (qs : List (oracleMessageBundle p r).Query) :
    exactDomains s r (claimsFor s r d qs) qs = true ∧
      ∀ q ∈ qs, answers s r (claimsFor s r d qs) q =
        some ((oracleMessageBundle p r).answer d q) := by
  induction p with
  | pure => exact ⟨rfl, fun q => nomatch q⟩
  | liftBind a next ih =>
    cases a with
    | message X =>
      obtain ⟨x, r⟩ := r
      exact ih x (s x) r d qs
    | challenge X =>
      obtain ⟨⟨⟩, r⟩ := r
      exact ih () s r d qs
    | oracle X I =>
      obtain ⟨⟨⟩, r⟩ := r
      obtain ⟨he, ha⟩ := ih () s.2 r d.2 (qs.filterMap Sum.getRight?)
      refine ⟨?_, ?_⟩
      · simp only [exactDomains, claimsFor, decide_true, Bool.true_and, he]
      · rintro (q | q) h
        · apply lookup_answer (I := I) s.1.eqQ d.1 q (distinct s.1.eqQ qs)
          let := s.1.eqQ
          exact List.mem_eraseDups.mpr (List.mem_filterMap.mpr ⟨_, h, rfl⟩)
        · exact ha q (List.mem_filterMap.mpr ⟨_, h, rfl⟩)

/-- Honest tables reproduce the full decision even when the source rejects. -/
theorem replay_claimsFor (input : S × B.Data) (v : ViewTranscript p)
    (d : (oracleMessageBundle p v.path).Data) :
    let log := (V.verifyWithLog input.1 v (input.2, d)).2
    let qs := OracleVerifier.messageReads (inputOracles := B) (protocol := p) (path := v.path) log
    replay s V input v (claimsFor s v.path d qs) = V.verifyWith input.1 v (input.2, d) := by
  let qs := OracleVerifier.messageReads (inputOracles := B) (protocol := p) (path := v.path)
    (V.verifyWithLog input.1 v (input.2, d)).2
  exact V.checkedReplay_eq_verifyWith input.1 v input.2 _ _ d
    (claimsFor_spec s v.path d qs).2 (claimsFor_spec s v.path d qs).1

variable [∀ c, SampleableType (challengeSpec oracleRoles p c)]
  [∀ c, SampleableType (challengeSpec plainRoles (protocol s) c)]

/-- Sample the complete source run first, then commit and open in the same ambient world.
Return the prover output and the verdict after authentication. -/
def sourceThenOpen (world : StatefulOracle unifSpec ambient)
    (R : OracleReduction p S B W T .empty U)
    (input : S × B.Data) (w : W) : ProbComp ((T × U) × Option T) := do
  let ⟨tr, out, verdict⟩ ← (StatefulOracle.fresh _).experiment (R.runOutcome input.1 input.2 w)
  let v := toView p tr
  let d := viewMessages p tr
  world.experiment do
    let (cm, aux) ← commitAll s v.path d
    let draw := remaining s (openingPhase s) (challengeQueryImpl plainRoles (protocol s)) v cm
    let ⟨⟨c, proof⟩, result, _⟩ ← Interaction.TwoParty.Lens.run (openingPhase s v.path)
      (finish s R.verifier input v d cm aux out)
      (sampler plainRoles _ fun node => liftComp (draw node) (unifSpec + ambient))
    let ok ← liftComp ((openVerifier s v.path c cm).verify ⟨⟩ proof).run (unifSpec + ambient)
    return (result, ok.bind fun _ => verdict.map Prod.fst)

/-- The actual interleaving and the reordered run have identical output laws for every world. -/
theorem run_compile (world : StatefulOracle unifSpec ambient)
    (R : OracleReduction p S B W T .empty U)
    (input : S × B.Data) (w : W) (event : (T × U) × Option T → Prop) :
    Pr{let z ← (world.prod (.fresh _)).experiment ((compile s R).runOutcome input w)}[event z.2] =
      Pr{let z ← sourceThenOpen s world R input w}[event z] := by
  let test := fun (v : ViewTranscript p) (cm : Commitments s v.path)
      (z : Transcript (openingPhase s v.path)) (out : T × U) => do
    let result ← liftCompRight (extraSpec := unifSpec) (publicSpec := ambient)
      (match replay s R.verifier input v z.1 with
        | none => pure none
        | some y => do
          let ok ← ((openVerifier s v.path z.1 cm).verify ⟨⟩ z.2).run
          pure (ok.map fun _ => y))
    pure (out, result)
  have h := run_commitProver (draw := inferInstanceAs
    (∀ c, SampleableType (challengeSpec plainRoles (protocol s) c)))
    world s (openingPhase s) (finish s R.verifier input)
    (R.prover input.1 input.2 w) test
  rw [← prEvent_map ((world.prod (.fresh _)).experiment ((compile s R).runOutcome input w))
    (fun z => z.2) event, Reduction.runOutcome]
  erw [Verifier.experiment_runWithCoins_ofStateless _ world
    (challengeQueryImpl plainRoles (protocol s)), ← StatefulOracle.experiment_map]
  simp only [_root_.map_bind]
  erw [h.prEvent_eq event]
  apply EvalDistEq.prEvent_eq
  unfold sourceThenOpen OracleReduction.runOutcome
  erw [OracleVerifier.experiment_run_ofStateless _ (challengeQueryImpl oracleRoles p)]
  conv_rhs => rw [bind_assoc]
  refine EvalDistEq.bind (.refl _) fun ⟨tr, out, _⟩ => ?_
  simp only [StatefulOracle.experiment, StatefulOracle.runGame]
  refine EvalDistEq.bind (.refl _) fun st => ?_
  rw [simulateQ_bind, StateT.run'_bind', simulateQ_bind, StateT.run'_bind']
  refine EvalDistEq.bind (.refl _) fun ⟨⟨cm, aux⟩, state⟩ => ?_
  clear h
  dsimp only [openingPhase, ProtocolSpec.message]
  erw [run_sampler_sender (roles := plainRoles) (a := .message _)
    (next := openings s (toView p tr).path) (ProverOut := fun _ => T × U) rfl,
    run_sampler_sender (roles := plainRoles) (a := .message _)
      (next := openings s (toView p tr).path) (ProverOut := fun _ => T × U) rfl, cast_eq]
  dsimp only [finish]
  erw [LawfulMonad.pure_bind, LawfulMonad.pure_bind]
  dsimp only
  conv_lhs => erw [simulateQ_bind, StateT.run'_bind']
  conv_rhs => erw [simulateQ_bind, StateT.run'_bind']
  refine EvalDistEq.bind (.refl _) fun ⟨⟨pr, z, _⟩, state'⟩ => ?_
  dsimp only [test]
  rw [replay_claimsFor]
  cases R.verifier.verifyWith input.1 (toView p tr) (input.2, viewMessages p tr) with
  | none =>
    simp only [liftCompRight, liftComp_pure, simulateQ_bind, simulateQ_pure, StateT.run'_bind',
      LawfulMonad.pure_bind, Option.map_none]
    have hnone {X : Type} (x : Option X) : x.bind (fun _ => (none : Option T)) = none := by
      cases x <;> rfl
    simp only [hnone, StateT.run', StateT.run]
    exact (EvalDistEq.bind_const _ _).symm
  | some val =>
    simp only [liftCompRight, liftComp_bind, liftComp_pure, bind_assoc, LawfulMonad.pure_bind,
      simulateQ_bind, StateT.run'_bind']
    refine EvalDistEq.bind (.refl _) fun ⟨ok, st'⟩ => ?_
    cases ok <;> exact .refl _

end Interactive.BCS
