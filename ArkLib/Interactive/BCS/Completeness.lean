/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks, Quang Dao
-/
module

public import ArkLib.Interactive.BCS.Execution
public import ArkLib.Interactive.BCS.OpeningCorrectness
public import ArkLib.ToVCVio.RandomOracleLowerBound
public import ArkLib.Interactive.Security.Completeness

/-!
# Completeness of interactive BCS

For each related input, the honest prover and verifier must agree on the output statement,
and the prover must return a related witness. The bounds below allow the source reduction
and the batch openings to fail. The errors add along a path.

Public branches can share one opening budget even when a commitment reveals the branch.
The honest source never reads the commitments or the commitment coins. By `run_commitProver`,
we can therefore sample the entire source run first. Conditional on each run, the path,
data and read list are fixed, and the same opening bound holds over fresh commitment and
opening coins. This argument does not justify taking a maximum over adversarially selected games.

## Main statements

* `compile_completeness_fixed` adds the source and opening errors under a fixed table.
* `compile_completeness_of_fixed` transfers a common bound to a lazy random oracle.
* `compile_completeness_of_perfectlyCorrect` preserves the source error with perfect openings.

## Implementation notes

First fix the ambient answers. The relation `Scheme.HonestCommitment` uses this same table
for commitment and opening. Under perfect single-opening correctness, sequential batches
cost zero error. The separate cache theorem transfers a common lower bound for all fixed
tables extending the initial cache to a lazy random oracle.

## References

* [Chiesa, A., and Yogev, E., *Building Cryptographic Proofs from Hash Functions*][ChiesaYogev2024],
  Construction 24.1.1.

Parts of this file were produced with Claude (Anthropic) and Codex (OpenAI).
-/

@[expose] public section

namespace Interactive.BCS

open Interaction PFunctor FreeM OracleComp OracleSpec FunctionalCommitment
open scoped ENNReal

variable {ι : Type} {ambient : OracleSpec.{0, 0} ι}

variable {p : OracleProtocolSpec} (s : Schemes ambient p)
  {S W T U : Type} {B : OracleBundle}

open Interaction.TwoParty.Lens

/-- Every draw in the suffix is a restriction of an original uniform draw. -/
theorem remaining_uniform (k : Path p → ProtocolSpec) (draw : Draw (commitPhase s k))
    (h : IsUniformDraw draw) (v : ViewTranscript p) (cm : Commitments s v.path) :
    IsUniformDraw (remaining s k draw v cm) := by
  induction p with
  | pure => exact h
  | liftBind a next ih =>
    cases a with
    | message X =>
      obtain ⟨x, v⟩ := v
      exact ih x (s x) (fun r => k ⟨x, r⟩)
        ⟨fun i => draw ⟨.inr ⟨x, i.val⟩, i.property⟩⟩
        (fun i => h ⟨.inr ⟨x, i.val⟩, i.property⟩) v cm
    | challenge X =>
      obtain ⟨x, v⟩ := v
      exact ih () s (fun r => k ⟨(), r⟩)
        ⟨fun i => draw ⟨.inr ⟨(), i.val⟩, i.property⟩⟩
        (fun i => h ⟨.inr ⟨(), i.val⟩, i.property⟩) v cm
    | oracle X I =>
      obtain ⟨⟨⟩, v⟩ := v
      exact ih () s.2 (fun r => k ⟨(), r⟩)
        ⟨fun i => draw ⟨.inr ⟨cm.1, i.val⟩, i.property⟩⟩
        (fun i => h ⟨.inr ⟨cm.1, i.val⟩, i.property⟩) v cm.2

/-- Fresh draws for the opening protocols after the claims message. -/
private def openingDraw (v : ViewTranscript p) (c : Claims s v.path)
    (draw : Draw (protocol s)) (cm : Commitments s v.path) : Draw (openings s v.path c) :=
  ⟨fun i => remaining s (openingPhase s) draw v cm ⟨.inr ⟨c, i.val⟩, i.property⟩⟩

/-- The last step of the reordered run keeps the output and its witness. Only the
authentication checks can change the verdict, and then only to rejection. -/
private theorem finish_eq (V : OracleVerifier p S T B .empty) (x : S × B.Data)
    (v : ViewTranscript p) (d : (oracleMessageBundle p v.path).Data)
    (out : (T × Unit) × U) (verdict : Option (T × Unit)) (draw : Draw (protocol s)) :
    let qs := OracleVerifier.messageReads (inputOracles := B) (protocol := p) (path := v.path)
      (V.verifyWithLog x.1 v (x.2, d)).2
    let c := claimsFor s v.path d qs
    (do
      let (cm, aux) ← commitAll s v.path d
      let draw := remaining s (openingPhase s) draw v cm
      let ⟨⟨c, proof⟩, result, _⟩ ← Interaction.TwoParty.Lens.run (openingPhase s v.path)
        (finish s V x v d cm aux out)
        (sampler plainRoles _ fun node => liftComp (draw node) (unifSpec + ambient))
      let ok ← liftComp ((openVerifier s v.path c cm).verify ⟨⟩ proof).run (unifSpec + ambient)
      return (result, ok.bind fun _ => verdict.map Prod.fst)) =
    (fun ok : Option PUnit => ((out.1.1, out.2), ok.bind fun _ => verdict.map Prod.fst)) <$>
      (do
        let a ← commitAll s v.path d
        let z ← Interaction.TwoParty.Lens.run (openings s v.path c)
          (openProver s v.path c a.1 a.2 d)
          (sampler plainRoles _ fun i => liftCompLeft (openingDraw s v c draw a.1 i))
        liftCompRight ((openVerifier s v.path c a.1).verify ⟨⟩ z.1).run) := by
  simp only [_root_.map_bind]
  refine bind_congr fun ⟨cm, aux⟩ => ?_
  dsimp only [openingPhase, ProtocolSpec.message]
  erw [run_sampler_sender (roles := plainRoles) (a := .message _)
    (next := openings s v.path) (ProverOut := fun _ => T × U) rfl, cast_eq]
  dsimp only [finish]
  erw [LawfulMonad.pure_bind]
  dsimp only
  erw [run_mapOutput_focal, bind_map_left]
  refine bind_congr fun ⟨tr, result, _⟩ => ?_
  rw [map_eq_pure_bind]
  rfl

variable
  (R : OracleReduction p S B W T .empty U)
  [∀ c, SampleableType (challengeSpec oracleRoles p c)]
  [sampleable : ∀ c, SampleableType (challengeSpec plainRoles (protocol s) c)]
  (input : Set ((S × B.Data) × W)) (output : Set (T × U)) (ε δ : ℝ≥0∞)

/-- Under fixed ambient answers, each related input gives acceptance, agreement and an
output in the relation with probability at least `1 - (ε + δ)`. Here `ε` bounds the source
error and `δ` bounds the total batch error. -/
theorem compile_completeness_fixed (table : QueryImpl ambient Id)
    (source : R.completeness input {z | (z.1.1, z.2) ∈ output} ε)
    (batches : BatchCorrect table s δ) :
    (compile s R).completeness (.ofStateless (table.liftTarget ProbComp))
      input output (ε + δ) := by
  let : MeasurableSpace (Outcome plainRoles (protocol s) (fun _ => T × U) T) := ⊤
  let : MeasurableSpace (Outcome oracleRoles p (fun _ => (T × Unit) × U) (T × Unit)) := ⊤
  intro x wit hx
  let world := StatefulOracle.ofStateless (table.liftTarget ProbComp)
  let event := fun z : (T × U) × Option T =>
    ∃ t, z.2 = some t ∧ z.1.1 = t ∧ (t, z.1.2) ∈ output
  change _ ≤ 𝒟[(world.prod (.fresh _)).experiment ((compile s R).runOutcome x wit)]
    {z | OutputJudgement.ofPair.honest output z}
  rw [← prEvent_eq_evalDist_of_discrete]
  refine le_trans ?_ (prEvent_mono_of_support _ (fun z => event z.2) _
    fun _ _ => OutputJudgement.ofPair_honest_iff.mpr)
  rw [run_compile s world R x wit event]
  let rel := {z : (T × Unit) × U | (z.1.1, z.2) ∈ output}
  let src := (StatefulOracle.fresh _).experiment (R.runOutcome x.1 x.2 wit)
  have hs : 1 - ε ≤ Pr{let z ← src}[OutputJudgement.ofPair.honest rel z] := by
    rw [prEvent_eq_evalDist_of_discrete]
    exact source x wit hx
  have fail : Pr{let z ← src}[¬ OutputJudgement.ofPair.honest rel z] ≤ ε := by
    rw [prEvent_not_eq_one_sub]
    exact (tsub_le_tsub_left hs 1).trans tsub_tsub_le
  suffices h : Pr{let z ← sourceThenOpen s world R x wit}[¬ event z] ≤ ε + δ by
    rw [prEvent_not_eq_one_sub] at h
    exact (tsub_le_tsub_left h 1).trans tsub_tsub_le
  refine le_trans ?_ (add_le_add_left fail δ)
  unfold sourceThenOpen
  refine prEvent_bind_le_prEvent_add _ _ _ _ ?_
  rintro ⟨tr, out, verdict⟩ h
  obtain ⟨y, rfl, hy, ho⟩ := OutputJudgement.ofPair_honest_iff.mp (not_not.mp h)
  let v := toView p tr
  let d := viewMessages p tr
  let qs := OracleVerifier.messageReads (inputOracles := B) (protocol := p) (path := v.path)
    (R.verifier.verifyWithLog x.1 v (x.2, d)).2
  let c := claimsFor s v.path d qs
  let draw := challengeQueryImpl plainRoles (protocol s)
  have hu : ∀ cm, IsUniformDraw (openingDraw s v c draw cm) := fun cm i =>
    remaining_uniform s (openingPhase s) draw (fun j => ⟨sampleable j, rfl⟩) v cm
      ⟨.inr ⟨c, i.val⟩, i.property⟩
  have ok := openings_correct table s v.path d qs (openingDraw s v c draw) hu δ batches
  dsimp only
  erw [finish_eq s R.verifier x v d out (some y) draw, experiment_ofStateless, simulateQ_map,
    prEvent_map, prEvent_not_eq_one_sub]
  refine le_trans (tsub_le_tsub_left (ok.trans ?_) 1) tsub_tsub_le
  refine prEvent_mono_of_support _ _ _ fun o _ he => ?_
  cases o with
  | none => cases he
  | some _ => exact ⟨y.1, rfl, congrArg Prod.fst hy, ho⟩

variable [DecidableEq ι] [∀ q, SampleableType (ambient q)] (cache : ambient.QueryCache)

omit [∀ c, SampleableType (challengeSpec oracleRoles p c)] in
/-- A common completeness error for all tables extending `cache` also bounds the error
with a lazy random oracle started from that cache. -/
theorem compile_completeness_of_fixed
    (fixed : ∀ table : QueryImpl ambient Id, cache.AgreesWithFn table →
      (compile s R).completeness (.ofStateless (table.liftTarget ProbComp)) input output ε) :
    (compile s R).completeness (.ofHandler ambient.randomOracle cache) input output ε := by
  let : MeasurableSpace (Outcome plainRoles (protocol s) (fun _ => T × U) T) := ⊤
  intro x wit hx
  let draw := challengeQueryImpl plainRoles (protocol s)
  let prog := (compile s R).runOutcome x wit
  let event := (OutputJudgement.ofPair (protocol := protocol s) (roles := plainRoles)).honest output
  let lazyWorld : StatefulOracle unifSpec ambient := .ofHandler ambient.randomOracle cache
  change 1 - ε ≤ 𝒟[(lazyWorld.prod (.ofStateless draw)).experiment prog] {z | event z}
  rw [← prEvent_eq_evalDist_of_discrete, experiment_drawChallenges]
  have bound := le_prEvent_romImpl_of_forall_tables (simulateQ (drawChallenges draw) prog)
    event cache (1 - ε) (by
      intro table agrees
      let w := StatefulOracle.ofStateless (table.liftTarget ProbComp)
      have h : 1 - ε ≤ Pr{let z ← (w.prod (.ofStateless draw)).experiment prog}[event z] := by
        rw [prEvent_eq_evalDist_of_discrete]
        exact fixed table agrees x wit hx
      rw [experiment_drawChallenges, experiment_ofStateless] at h
      exact h)
  simp only [lazyWorld, StatefulOracle.experiment, StatefulOracle.runGame,
    StatefulOracle.ofHandler, LawfulMonad.pure_bind]
  exact bound

/-- From any starting cache the lazy random oracle gives completeness error at most
`ε + δ` if all extending tables have the same total batch budget `δ`. -/
theorem compile_completeness
    (source : R.completeness input {z | (z.1.1, z.2) ∈ output} ε)
    (batches : ∀ table : QueryImpl ambient Id, cache.AgreesWithFn table →
      BatchCorrect table s δ) :
    (compile s R).completeness (.ofHandler ambient.randomOracle cache)
      input output (ε + δ) := by
  exact compile_completeness_of_fixed s R input output (ε + δ) cache fun table h =>
    compile_completeness_fixed s R input output ε δ table source (batches table h)

/-- From any starting cache, perfectly correct single openings preserve the source completeness
error. The prover must still return a witness related to the exact output that the verifier
accepts. -/
theorem compile_completeness_of_perfectlyCorrect
    (source : R.completeness input {z | (z.1.1, z.2) ∈ output} ε) (ok : PerfectlyCorrect s) :
    (compile s R).completeness (.ofHandler ambient.randomOracle cache) input output ε := by
  simpa only [add_zero] using compile_completeness s R input output ε 0 cache source
    (fun table _ => batchCorrect_of_perfectlyCorrect s ok table)

end Interactive.BCS
