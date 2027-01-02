/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import ArkLib.ToVCVio.UniformDraws
public import ArkLib.Interactive.BCS.Compiler
public import ArkLib.Interactive.Security.Adaptive

/-!
# Reordering commitments in an honest BCS run

## Main definitions

* `IsUniformDraw` permits a different uniform sampler at each challenge.

## Main statements

* `uniform_split` and `uniform_append` express uniformity at an opening boundary.
* `run_commitProver` samples the source interaction before making any commitments. The
  continuation can observe the parsed transcript, the output and the current oracle state
  through further queries.

## Implementation notes

Only the source strategy and the fresh challenge draws are independent of the ambient
oracle. At each oracle node we move the remaining source interaction before the commitment.
The commitments themselves keep their original order and share the same oracle state.

Parts of this file were produced with Claude (Anthropic) and Codex (OpenAI).
-/

@[expose] public section

namespace Interactive.BCS

open Interaction PFunctor FreeM Interaction.TwoParty.Lens OracleComp OracleSpec

variable {ι : Type} {ambient : OracleSpec.{0, 0} ι} {p : OracleProtocolSpec}
  {A D Z : Type}

/-- Every challenge uses a uniform sampler for its own type. The enumerations may differ.
`Interactive.ChallengeDraw.IsUniform` is the same condition for a draw of an oracle protocol spec,
with the roles `oracleRoles` instead of `plainRoles`. -/
def IsUniformDraw {q : ProtocolSpec} (draw : Draw q) : Prop :=
  ∀ i, ∃ inst : SampleableType (challengeSpec plainRoles q i), draw i = @uniformSample _ inst

/-- The restrictions of a uniform draw to the two parts of an appended protocol are uniform. -/
theorem uniform_split (q tail : ProtocolSpec)
    (draw : Draw (q.append fun _ => tail)) (hu : IsUniformDraw draw) :
    IsUniformDraw (q := q) ⟨prefixDraw plainRoles q (fun _ => tail) draw⟩ ∧
    ∀ path, IsUniformDraw (q := tail) ⟨suffixDraw plainRoles q (fun _ => tail) draw path⟩ := by
  induction q with
  | pure => exact ⟨fun c => c.val.elim, fun _ => hu⟩
  | liftBind a next ih =>
    have child := fun b => ih b ⟨fun c => draw ⟨.inr ⟨b, c.val⟩, c.property⟩⟩
      (fun c => hu ⟨.inr ⟨b, c.val⟩, c.property⟩)
    constructor
    · rintro ⟨x | ⟨b, c⟩, h⟩
      · exact hu ⟨.inl x, h⟩
      · exact (child b).1 ⟨c, h⟩
    · rintro ⟨b, path⟩
      exact (child b).2 path

/-- A uniform prefix followed by a uniform suffix gives uniform challenges throughout. -/
theorem uniform_append (q tail : ProtocolSpec)
    (first : Draw q) (more : Path q → Draw tail) (h₁ : IsUniformDraw first)
    (h₂ : ∀ path, IsUniformDraw (more path)) :
    IsUniformDraw (q := q.append fun _ => tail)
      ⟨combineDraw plainRoles q (fun _ => tail) first (fun path => more path)⟩ := by
  induction q with
  | pure => exact h₂ ⟨⟩
  | liftBind a next ih =>
    rintro ⟨x | ⟨b, c⟩, h⟩
    · exact h₁ ⟨.inl x, h⟩
    · exact ih b ⟨fun c => first ⟨.inr ⟨b, c.val⟩, c.property⟩⟩ (fun path => more ⟨b, path⟩)
        (fun c => h₁ ⟨.inr ⟨b, c.val⟩, c.property⟩) (fun path => h₂ ⟨b, path⟩) ⟨c, h⟩

/-- Execute the current prefix and its continuation from a fixed ambient state. -/
private def fromState (world : StatefulOracle unifSpec ambient) (st : world.State)
    (prog : OracleComp (unifSpec + ambient) Z) : ProbComp Z :=
  (simulateQ world.withImports.impl prog).run' st

/-- Sampling the source leaves the ambient state unchanged. -/
private theorem fromState_lift (world : StatefulOracle unifSpec ambient) (st : world.State)
    (x : ProbComp A) (g : A → OracleComp (unifSpec + ambient) Z) :
    fromState world st (liftComp x (unifSpec + ambient) >>= g) =
      (x >>= fun a => fromState world st (g a)) := by
  rw [fromState, simulateQ_bind, StateT.run'_bind',
    QueryImpl.Stateful.simulateQ_liftComp_run_of_query _ (fun _ _ => rfl), bind_map_left]
  rfl

/-- Move a commitment after a fresh source draw, retaining its resulting state. -/
private theorem fromState_swap (world : StatefulOracle unifSpec ambient) (st : world.State)
    (commit : OracleComp (unifSpec + ambient) A) (source : ProbComp D)
    (f : A → OracleComp (unifSpec + ambient) Z)
    (g : D → A → OracleComp (unifSpec + ambient) Z)
    (ih : ∀ a st', fromState world st' (f a) =ᵈ
      (source >>= fun d => fromState world st' (g d a))) :
    fromState world st (commit >>= f) =ᵈ
      (source >>= fun d => fromState world st (commit >>= g d)) := by
  simp only [fromState, simulateQ_bind, StateT.run'_bind']
  refine EvalDistEq.trans ?_ (OracleComp.EvalDistEq.bind_bind_swap source _ _).symm
  exact EvalDistEq.bind (.refl _) fun ⟨a, st'⟩ => ih a st'

/-- First condition on the initial state so the induction can track intermediate states. -/
private theorem run_commitProver_fromState (world : StatefulOracle unifSpec ambient)
    (s : Schemes ambient p) (k : Path p → ProtocolSpec)
    [source : ∀ c, SampleableType (challengeSpec oracleRoles p c)]
    [draw : ∀ c, SampleableType (challengeSpec plainRoles (commitPhase s k) c)]
    (f : (v : ViewTranscript p) → (oracleMessageBundle p v.path).Data → Commitments s v.path →
      Aux s v.path → A → ProverStrategy (unifSpec + ambient) (k v.path) (fun _ => D))
    (P : OracleProverStrategy unifSpec p (fun _ => A))
    (test : (v : ViewTranscript p) → Commitments s v.path → Transcript (k v.path) → D →
      OracleComp (unifSpec + ambient) Z)
    (st : world.State) :
    fromState world st (do
      let r ← Interaction.TwoParty.Lens.run (commitPhase s k) (commitProver s k f P)
        (sampler plainRoles _ fun c =>
          liftComp (challengeQueryImpl plainRoles (commitPhase s k) c) (unifSpec + ambient))
      let z := parse s k r.1
      test z.1 z.2.1 z.2.2 r.2.1) =ᵈ (do
      let r ← Interaction.TwoParty.Lens.run p P (sampler oracleRoles _
        (challengeQueryImpl oracleRoles p))
      let v := toView p r.1
      let d := viewMessages p r.1
      fromState world st do
        let a ← commitAll s v.path d
        let draws := remaining s k (challengeQueryImpl plainRoles (commitPhase s k)) v a.1
        let z ← Interaction.TwoParty.Lens.run (k v.path) (f v d a.1 a.2 r.2.1)
          (sampler plainRoles _ fun c => liftComp (draws c) (unifSpec + ambient))
        test v a.1 z.1 z.2.1) := by
  induction p using FreeM.rec generalizing source st with
  | pure u =>
    cases u
    erw [commitProver, run_joinSlot, bind_map_left, bind_assoc, fromState_lift]
    erw [run_done (l := oracleRoles) (OutP := fun _ => A) (OutC := fun _ => Unit)
      P (pure ()), bind_assoc]
    refine EvalDistEq.bind (.refl _) fun a => ?_
    simp only [LawfulMonad.pure_bind, commitAll]
    exact .refl _
  | liftBind a next ih =>
    cases a with
    | message X =>
      erw [run_sampler_sender (roles := plainRoles) (a := .message X)
        (next := fun x => commitPhase (p := next x) (s x) fun r => k ⟨x, r⟩) rfl,
        run_sampler_sender (roles := oracleRoles) (a := .message X) (next := next) rfl,
        cast_eq, cast_eq, commitProver, bind_assoc]
      erw [fromState_lift]
      refine EvalDistEq.bind (.refl _) fun x => ?_
      exact ih x.1 (s x.1) (fun r => k ⟨x.1, r⟩)
        (source := fun c => source ⟨.inr ⟨x.1, c.val⟩, c.property⟩)
        (draw := fun c => draw ⟨.inr ⟨x.1, c.val⟩, c.property⟩)
        (fun v => f ⟨x.1, v⟩) x.2 (fun v => test ⟨x.1, v⟩) st
    | challenge C =>
      erw [run_sampler_receiver (roles := plainRoles) (a := .challenge C)
        (next := fun _ => commitPhase (p := next ()) s fun r => k ⟨(), r⟩) rfl,
        run_sampler_receiver (roles := oracleRoles) (a := .challenge C) (next := next) rfl,
        cast_eq, cast_eq, commitProver, bind_assoc]
      erw [fromState_lift]
      refine EvalDistEq.bind (.refl _) fun more => ?_
      erw [fromState_lift]
      refine EvalDistEq.bind (SampleableType.uniformSample_eq_dist (A := C) (draw ⟨.inl ⟨⟩, rfl⟩)
        (source ⟨.inl ⟨⟩, rfl⟩)) fun x => ?_
      exact ih () s (fun r => k ⟨(), r⟩)
        (source := fun c => source ⟨.inr ⟨(), c.val⟩, c.property⟩)
        (draw := fun c => draw ⟨.inr ⟨(), c.val⟩, c.property⟩)
        (fun v => f ⟨x, v⟩) (more x) (fun v => test ⟨x, v⟩) st
    | oracle X I =>
      erw [run_sampler_sender (roles := plainRoles) (a := .message s.1.fc.Cm)
        (next := fun _ => commitPhase (p := next ()) s.2 fun r => k ⟨(), r⟩) rfl,
        run_sampler_sender (roles := oracleRoles) (a := .oracle X I) (next := next) rfl,
        cast_eq, cast_eq, commitProver]
      erw [bind_assoc]
      erw [fromState_lift]
      refine EvalDistEq.bind (.refl _) fun x => ?_
      erw [bind_assoc]
      conv_rhs =>
        arg 2
        ext r
        dsimp only
        arg 3
        erw [commitAll, bind_assoc]
      refine fromState_swap world st _ _ _ _ fun cm st' => ?_
      conv_rhs =>
        arg 2
        ext
        arg 3
        erw [bind_assoc]
      exact ih () s.2 (fun r => k ⟨(), r⟩)
        (source := fun c => source ⟨.inr ⟨(), c.val⟩, c.property⟩)
        (draw := fun c => draw ⟨.inr ⟨cm.1, c.val⟩, c.property⟩)
        (fun v d cms aux => f ⟨(), v⟩ (x.1, d) (cm.1, cms) (cm.2, aux)) x.2
        (fun v cms => test ⟨(), v⟩ (cm.1, cms)) st'

/-- Sampling the source strategy first and committing afterwards preserves the law of every
continuation that observes the public view, commitments, suffix transcript and prover output.
The source challenges and the corresponding compiled challenges are fresh and uniform. -/
theorem run_commitProver (world : StatefulOracle unifSpec ambient)
    (s : Schemes ambient p) (k : Path p → ProtocolSpec)
    [source : ∀ c, SampleableType (challengeSpec oracleRoles p c)]
    [draw : ∀ c, SampleableType (challengeSpec plainRoles (commitPhase s k) c)]
    (f : (v : ViewTranscript p) → (oracleMessageBundle p v.path).Data → Commitments s v.path →
      Aux s v.path → A → ProverStrategy (unifSpec + ambient) (k v.path) (fun _ => D))
    (P : OracleProverStrategy unifSpec p (fun _ => A))
    (test : (v : ViewTranscript p) → Commitments s v.path → Transcript (k v.path) → D →
      OracleComp (unifSpec + ambient) Z) :
    world.experiment (do
      let r ← Interaction.TwoParty.Lens.run (commitPhase s k) (commitProver s k f P)
        (sampler plainRoles _ fun c =>
          liftComp (challengeQueryImpl plainRoles (commitPhase s k) c) (unifSpec + ambient))
      let z := parse s k r.1
      test z.1 z.2.1 z.2.2 r.2.1) =ᵈ (do
      let r ← Interaction.TwoParty.Lens.run p P (sampler oracleRoles _
        (challengeQueryImpl oracleRoles p))
      let v := toView p r.1
      let d := viewMessages p r.1
      world.experiment do
        let a ← commitAll s v.path d
        let draws := remaining s k (challengeQueryImpl plainRoles (commitPhase s k)) v a.1
        let z ← Interaction.TwoParty.Lens.run (k v.path) (f v d a.1 a.2 r.2.1)
          (sampler plainRoles _ fun c => liftComp (draws c) (unifSpec + ambient))
        test v a.1 z.1 z.2.1) := by
  unfold StatefulOracle.experiment StatefulOracle.runGame
  refine EvalDistEq.trans ?_ (OracleComp.EvalDistEq.bind_bind_swap _ world.init _).symm
  exact EvalDistEq.bind (.refl _) fun st => run_commitProver_fromState world s k f P test st

end Interactive.BCS
