/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import ArkLib.Interactive.BCS.Interleaving

/-!
# Correctness of the batches in an honest BCS run

## Main definitions

* `Slot.HonestCommitment` requires joint support of the commitment and its opening state.
* `BatchCorrect` allocates a total error budget along each possible path.
* `Perfect` requires perfect single-opening correctness at each slot.

## Main statements

* `Slot.batch_acceptance` bounds the failure of one honest batch at fixed data and queries.
* `batchCorrect_of_perfect` supplies a zero budget for perfectly correct backends.

## Implementation notes

Fixing the table lets the prover and verifier use the same ambient answers throughout.
The quantitative bound averages over the commitment coins. Only the perfect bound implies
acceptance for each supported commitment and opening state.

## References

* [Chiesa, A., and Yogev, E., *Building Cryptographic Proofs from Hash Functions*][ChiesaYogev2024],
  Construction 24.1.1.

Parts of this file were produced with Claude (Anthropic) and Codex (OpenAI).
-/

@[expose] public section

namespace Interactive.BCS

open Interaction PFunctor FreeM Interaction.TwoParty.Lens OracleComp OracleSpec FunctionalCommitment
open scoped ENNReal

variable {ι : Type} {ambient : OracleSpec.{0, 0} ι}

/-- All uniform challenge draws induce the same law for a fixed-table opening. -/
theorem uniform_run (table : QueryImpl ambient Id) (q : ProtocolSpec)
    (P : OpeningStrategy ambient q) (draw draw' : Draw q)
    (hu : UniformDraw draw) (hu' : UniformDraw draw') :
    simulateQ (unifFwdAnswerImpl table) (Interaction.TwoParty.Lens.run q P
      (sampler plainRoles q fun i => liftCompLeft (draw i))) =ᵈ
    simulateQ (unifFwdAnswerImpl table) (Interaction.TwoParty.Lens.run q P
      (sampler plainRoles q fun i => liftCompLeft (draw' i))) := by
  induction q with
  | pure => exact .refl _
  | liftBind a next ih =>
    cases a with
    | message X =>
      rw [run_node, run_node, sampler_message, sampler_message]
      simp only [owner_plain_message, step, Schedule.seq, LawfulMonad.pure_bind]
      erw [simulateQ_bind, simulateQ_bind]
      refine EvalDistEq.bind_right _ fun ⟨x, tail⟩ => ?_
      rw [simulateQ_bind, simulateQ_bind]
      refine EvalDistEq.bind (ih x tail
        ⟨fun c => draw ⟨.inr ⟨x, c.val⟩, c.property⟩⟩
        ⟨fun c => draw' ⟨.inr ⟨x, c.val⟩, c.property⟩⟩
        (fun c => hu ⟨.inr ⟨x, c.val⟩, c.property⟩)
        (fun c => hu' ⟨.inr ⟨x, c.val⟩, c.property⟩)) fun _ => .refl _
    | challenge X =>
      rw [run_node, run_node, sampler_challenge, sampler_challenge]
      simp only [owner_plain_challenge, bind_map_left, step, Schedule.seq]
      erw [simulateQ_bind, simulateQ_bind]
      refine EvalDistEq.bind_right _ fun more => ?_
      erw [simulateQ_bind, simulateQ_bind, simulateQ_unifFwdAnswerImpl_liftM,
        simulateQ_unifFwdAnswerImpl_liftM]
      have h (i) : draw i =ᵈ draw' i := by
        obtain ⟨a, ha⟩ := hu i
        obtain ⟨b, hb⟩ := hu' i
        rw [ha, hb]
        exact SampleableType.uniformSample_eq_dist a b
      refine EvalDistEq.bind (h ⟨.inl ⟨⟩, rfl⟩) fun x => ?_
      rw [simulateQ_bind, simulateQ_bind]
      exact EvalDistEq.bind (ih () (more x)
        ⟨fun c => draw ⟨.inr ⟨(), c.val⟩, c.property⟩⟩
        ⟨fun c => draw' ⟨.inr ⟨(), c.val⟩, c.property⟩⟩
        (fun c => hu ⟨.inr ⟨(), c.val⟩, c.property⟩)
        (fun c => hu' ⟨.inr ⟨(), c.val⟩, c.property⟩)) fun _ => .refl _

/-- Perfect fixed-oracle correctness applies in particular to a single fixed table. -/
private theorem fixed_correctness {X : Type} {I : OracleInterface X}
    {fc : FunctionalCommitment ambient X I} {chal : fc.ChallengeSampler}
    (table : QueryImpl ambient Id) (ok : fc.FixedOracleCorrectness chal)
    (choosers : Set fc.DataChooser) :
    let w : StatefulOracle unifSpec ambient := .ofStateless (table.liftTarget ProbComp)
    fc.Correctness w.init w.impl chal choosers 0 := by
  intro w chooser _
  rw [tsub_zero]
  refine le_of_eq (Eq.symm ?_)
  change Pr{let b ← w.experiment (fc.correctnessGame chal chooser)}[b = true] = 1
  rw [experiment_ofStateless, prEvent_eq_one_iff]
  intro accepted haccepted
  change accepted ∈ support (simulateQ (unifFwdAnswerImpl table)
    (fc.correctnessGame chal chooser)) at haccepted
  have fixed {α : Type} (program : OracleComp ambient α) :
      simulateQ (unifFwdAnswerImpl table) (liftComp program (unifSpec + ambient)) =
        pure (evalWithAnswerFn table program) :=
    (QueryImpl.simulateQ_add_liftComp_right (unifSpec.passthrough : QueryImpl unifSpec ProbComp)
      (table.liftTarget ProbComp) program).trans (simulateQ_liftTarget table program)
  simp only [correctnessGame, interact, bind_map_left, Verifier.run_verify_liftAmbient,
    simulateQ_bind, simulateQ_map, fixed, mem_support_bind_iff, LawfulApplicative.map_pure,
    mem_support_pure_iff] at haccepted
  obtain ⟨pp, hpp, ⟨data, _⟩, -, committed, hcommitted, query, -, result, hresult,
    rfl⟩ := haccepted
  exact congrArg Option.isSome (ok table pp hpp data committed hcommitted query result hresult)

namespace Slot

variable {X : Type} {I : OracleInterface X} (slot : Slot ambient I)

/-- The honest committer can produce this commitment and auxiliary state together from
`data` at the slot's public parameter with the ambient answers fixed to `table`. -/
def HonestCommitment (table : QueryImpl ambient Id) (data : X)
    (cm : slot.fc.Cm) (aux : slot.fc.Aux) : Prop :=
  (cm, aux) ∈ support (simulateQ (unifFwdAnswerImpl table) (slot.fc.commit slot.pp data))

/-- Every supported honest batch interaction verifies under the same table that produced
the commitment, for any list of queries and any single-opening sampler with perfect correctness. -/
theorem accepts_of_honest (table : QueryImpl ambient Id) (data : X)
    (cm : slot.fc.Cm) (aux : slot.fc.Aux) (queries : List I.Query)
    (chal : slot.fc.ChallengeSampler) (setup : slot.fc.setup = pure slot.pp)
    (ok : slot.fc.FixedOracleCorrectness chal)
    (honest : slot.HonestCommitment table data cm aux) :
    let fc := slot.fc.sequentialBatch
    let answers := I.batch.answer data queries
    Batch.Accepts table (fc.openProtocolSpec queries)
      (fc.prover queries slot.pp cm answers data aux)
      (slot.fc.sequentialBatchSampler chal queries)
      ⟨fun _ => (fc.verifier queries).verify (slot.pp, cm, answers)⟩ := by
  have hpp : slot.pp ∈ support (simulateQ (unifFwdAnswerImpl table) slot.fc.setup) := by
    rw [setup, simulateQ_pure]
    simp
  exact ok.sequentialBatch table slot.pp hpp data (cm, aux) honest queries

/-- With the public parameter fixed by setup, every chooser gets an accepting batch
opening with probability at least `1 - δ` under this table and fresh uniform challenges. -/
def BatchCorrect (table : QueryImpl ambient Id) (δ : ℝ≥0∞) : Prop :=
  slot.fc.setup = pure slot.pp ∧
    ∃ inst : ∀ q c, SampleableType (challengeSpec plainRoles (slot.fc.openProtocolSpec q) c),
      letI := inst
      let world : StatefulOracle unifSpec ambient := .ofStateless (table.liftTarget ProbComp)
      slot.fc.sequentialBatch.Correctness world.init world.impl
        (slot.fc.sequentialBatchSampler (ChallengeSampler.uniform slot.fc)) Set.univ δ

/-- Setup returns the chosen parameter without queries, and every honest single opening
verifies for every fixed table under fresh uniform challenges. -/
def Perfect : Prop :=
  slot.fc.setup = pure slot.pp ∧
    ∃ inst : ∀ q c, SampleableType (challengeSpec plainRoles (slot.fc.openProtocolSpec q) c),
      letI := inst
      slot.fc.FixedOracleCorrectness (ChallengeSampler.uniform slot.fc)

/-- Using a uniform sampler for each single opening gives uniform draws for the batch. -/
theorem batch_uniform
    [inst : ∀ q c, SampleableType (challengeSpec plainRoles (slot.fc.openProtocolSpec q) c)]
    (queries : List I.Query) :
    UniformDraw (slot.fc.sequentialBatchSampler (ChallengeSampler.uniform slot.fc) queries) := by
  induction queries with
  | nil => exact fun i => nomatch i.val
  | cons q qs ih =>
    exact uniform_append (slot.fc.openProtocolSpec q) (Batch.protocol slot.fc qs)
      (ChallengeSampler.uniform slot.fc q)
      (fun _ => slot.fc.sequentialBatchSampler (ChallengeSampler.uniform slot.fc) qs)
      (fun i => ⟨inst q i, rfl⟩) (fun _ => ih)

/-- The constant chooser fixes the data and query list before sampling the commitment.
The bound still averages over the commitment and interaction coins. -/
theorem batch_acceptance (table : QueryImpl ambient Id) (data : X) (queries : List I.Query)
    (draw : Draw (slot.fc.sequentialBatch.openProtocolSpec queries))
    (hu : UniformDraw draw) {δ : ℝ≥0∞} (ok : slot.BatchCorrect table δ) :
    let fc := slot.fc.sequentialBatch
    let answers := I.batch.answer data queries
    (1 : ℝ≥0∞) - δ ≤ Pr{let y ← (simulateQ (unifFwdAnswerImpl table) (do
      let (cm, aux) ← fc.commit slot.pp data
      let z ← Interaction.TwoParty.Lens.run (fc.openProtocolSpec queries)
        (fc.prover queries slot.pp cm answers data aux)
        (sampler plainRoles _ fun i => liftCompLeft (draw i))
      liftCompRight ((fc.verifier queries).verify (slot.pp, cm, answers) z.1).run))}[y.isSome] := by
  intro fc answers
  obtain ⟨setup, inst, bound⟩ := ok
  let w : StatefulOracle unifSpec ambient := .ofStateless (table.liftTarget ProbComp)
  let chal := slot.fc.sequentialBatchSampler (ChallengeSampler.uniform slot.fc)
  let chooser : fc.DataChooser := fun _ => pure (data, fun _ => pure queries)
  have hb := bound chooser (Set.mem_univ _)
  change 1 - δ ≤ Pr{let y ← w.experiment (fc.correctnessGame chal chooser)}[y = true] at hb
  have hs : fc.setup = pure slot.pp := setup
  erw [experiment_ofStateless, correctnessGame, hs, LawfulMonad.pure_bind] at hb
  simp only [chooser, LawfulMonad.pure_bind, interact, bind_map_left,
    Verifier.run_verify_liftAmbient, simulateQ_bind, simulateQ_map] at hb
  refine le_trans hb ?_
  rw [simulateQ_bind]
  refine prEvent_bind_mono_of_forall_le _ _ _ _ _ fun ⟨cm, aux⟩ => ?_
  dsimp only
  rw [simulateQ_bind, ← _root_.map_bind, prEvent_map]
  have eq := uniform_run table (fc.openProtocolSpec queries)
    (fc.prover queries slot.pp cm answers data aux) (chal queries) draw
    (slot.batch_uniform queries) hu
  exact (EvalDistEq.bind eq (fun z => EvalDistEq.refl
    (simulateQ (unifFwdAnswerImpl table)
      (liftCompRight ((fc.verifier queries).verify (slot.pp, cm, answers) z.1).run)))).prEvent_eq
        (fun y => y.isSome) |>.le

end Slot

/-- A total batch error budget at a fixed table. Every public branch must satisfy the
budget, and each oracle move splits it between its own batch and the remaining moves. -/
def BatchCorrect (table : QueryImpl ambient Id) :
    {p : OracleProtocolSpec} → Schemes ambient p → ℝ≥0∞ → Prop
  | .pure _, _, _ => True
  | .liftBind (.message _) next, s, δ => ∀ x, BatchCorrect table (p := next x) (s x) δ
  | .liftBind (.challenge _) next, s, δ => BatchCorrect table (p := next ()) s δ
  | .liftBind (.oracle _ _) next, s, δ =>
    ∃ head tail, head + tail ≤ δ ∧ Slot.BatchCorrect s.1 table head ∧
      BatchCorrect table (p := next ()) s.2 tail

/-- Every slot on every public branch has perfect single-opening correctness. -/
def Perfect : {p : OracleProtocolSpec} → Schemes ambient p → Prop
  | .pure _, _ => True
  | .liftBind (.message _) next, s => ∀ x, Perfect (p := next x) (s x)
  | .liftBind (.challenge _) next, s => Perfect (p := next ()) s
  | .liftBind (.oracle _ _) next, s => Slot.Perfect s.1 ∧ Perfect (p := next ()) s.2

variable {p : OracleProtocolSpec} (s : Schemes ambient p)

/-- Perfect single openings give zero total batch error for every fixed answer table. -/
theorem batchCorrect_of_perfect (ok : Perfect s) (table : QueryImpl ambient Id) :
    BatchCorrect table s 0 := by
  induction p with
  | pure => trivial
  | liftBind a next ih =>
    cases a with
    | message X => exact fun x => ih x (s x) (ok x)
    | challenge X => exact ih () s ok
    | oracle X I =>
      obtain ⟨⟨setup, inst, single⟩, tail⟩ := ok
      refine ⟨0, 0, by simp, ⟨setup, inst, ?_⟩, ih () s.2 tail⟩
      exact fixed_correctness table single.sequentialBatch Set.univ

end Interactive.BCS
