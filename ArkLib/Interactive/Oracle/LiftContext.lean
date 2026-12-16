/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import ArkLib.Interactive.LiftContext
public import ArkLib.Interactive.Composition

/-!
# Lifting oracle verifiers into a larger context

A protocol is often proved secure for a small statement and then used inside a larger one, for
example a sumcheck run as one step of a bigger IOP. Lifting the context embeds the inner verifier
in the outer statement. For an oracle verifier the oracles must be translated too. An oracle
statement lens does this: it adds two oracle maps to a statement lens.

* **Input map.** It answers the inner input oracles from the outer ones.
* **Output map.** It builds the outer output oracles from the outer inputs and the inner
  outputs.

`OracleStatementLens.virtual` is the lens for a virtual oracle: its input map computes the inner
oracles from the outer ones and the statement, and its output map passes the outer oracles on.

Both maps see the outer input statement, and the output map also sees the path of the protocol spec.
Neither sees the verifier's view or the challenge values directly. The path of the protocol spec
records the prover's public messages, however, and a prover message may depend on earlier
challenges. The output map can therefore depend on challenges through the public messages in the
path.

`OracleVerifier.liftContext` runs the inner decision with its queries to the inner input oracles
answered through the input map and its queries to the path's oracle messages unchanged, and it
lifts an accepted output statement. The verifier still queries oracles only in its decision. The
lifted output oracles are the lens's output map applied to the outer input oracles and the inner
output oracles, which `OracleMap.pair` puts together.

The statement lens `OracleStatementLens.toStatementLens` acts on statements paired with their
oracle data. A lifted run is the inner run with its output lifted along it
(`OracleVerifier.liftContext_run`). The conditions and transfers of
`ArkLib.Interactive.LiftContext` therefore apply with the compatibility predicate
`OracleVerifier.Compatible`.

## Main definitions

* `OracleMap.pair`: two oracle maps from the same input bundle, as one map to the sum of their
  output bundles.
* `OracleStatementLens`: a statement lens with an input map and an output map for the oracles.
* `OracleStatementLens.toStatementLens`, `OracleStatementLens.toExtractorLens`: the statement
  lens and the extractor lens on statements paired with their oracle data.
* `OracleStatementLens.virtual`: the lens of a virtual oracle.
* `OracleVerifier.liftContext`: the inner oracle verifier, lifted along an oracle statement lens.
* `OracleVerifier.Compatible`: the inner outputs that the decision can return on an input.

## Main statements

* `OracleVerifier.liftContext_verifyWith`, `OracleVerifier.liftContext_run`: the lifted decision
  and the lifted run are the inner ones on the projected input, with the output lifted.
* `OracleVerifier.validAcceptance_liftContext`: the lifted decision accepts an output in an
  event exactly when the inner decision accepts an output whose lift is in the event.
* `OracleVerifier.liftContext_completeness`, `OracleVerifier.liftContext_nonAdaptiveSoundness`,
  `OracleVerifier.liftContext_rbrSoundnessUsing`,
  `OracleVerifier.liftContext_rbrKnowledgeSoundnessPrefixDraw`: completeness, soundness,
  round-by-round soundness and round-by-round knowledge soundness transfer along a lens that
  satisfies the matching condition, with the same error.
-/

@[expose] public section

namespace Interactive

open Interaction

open PFunctor FreeM Interaction.TwoParty.Lens OracleComp
open scoped ENNReal

/-! ### Oracle statement lenses -/

/-- Two oracle maps from the same input bundle, as one oracle map to the sum of their output
bundles. Its data is the pair of the two outputs' data, and it answers each query by the map of
the bundle that the query asks. -/
def OracleMap.pair {In : OracleBundle} {Mid : OracleBundle}
    {Out : OracleBundle} (h : OracleMap In Mid) (g : OracleMap In Out) :
    OracleMap In (Mid.sum Out) where
  f x := (h.f x, g.f x)
  impl := ⟨fun
    | .inl q => h.impl q
    | .inr q => g.impl q⟩
  law x q := by
    cases q with
    | inl q => exact h.law x q
    | inr q => exact g.law x q

/-- A statement lens with oracle maps for the input and output oracles. The input map answers
inner input queries from outer input data. The output map builds the outer output oracles from
the outer input oracles and the inner output oracles.

The input map receives the outer input statement. The output map receives the outer input
statement and the path of the protocol spec. Neither receives the verifier's view, and the path of
the protocol spec erases the challenge values. The path does keep the prover's public messages,
which may depend on earlier challenges. A lifted output oracle can therefore depend on a challenge
through the inner output oracle data (`OracleVerifier.outputMap` receives the view) or through a
public message in the path. -/
structure OracleStatementLens (protocol : OracleProtocolSpec) (OuterIn : Type)
    (InnerIn : Type) (OuterOut InnerOut : Type)
    (inputsO : OracleBundle) (inputsI : OracleBundle)
    (outputsO : OracleBundle)
    (outputsI : OracleBundle) where
  /-- The statement part. -/
  stmt : StatementLens protocol OuterIn InnerIn OuterOut InnerOut
  /-- Inner input oracles, answered from outer input oracles. -/
  projOracle : OuterIn → OracleMap inputsO inputsI
  /-- Outer output oracles, built from outer input oracles and inner output oracles. The map
  receives the outer input statement and the path of the protocol spec, not the verifier's view. It
  sees no challenge value directly, but the public messages in the path may depend on challenges. -/
  liftOracle : OuterIn → (path : Path protocol) →
    OracleMap (inputsO.sum outputsI) outputsO

namespace OracleStatementLens

variable {protocol : OracleProtocolSpec} {OuterIn : Type} {InnerIn : Type}
  {OuterOut InnerOut : Type}
  {inputsO : OracleBundle} {inputsI : OracleBundle}
  {outputsO : OracleBundle}
  {outputsI : OracleBundle}

/-- The statement lens on statements paired with their oracle data. It projects the statement with
`stmt.proj` and the data with the input map, and it lifts the output statement with `stmt.lift`
and the output data with the output map. -/
def toStatementLens
    (lens : OracleStatementLens protocol OuterIn InnerIn OuterOut InnerOut inputsO inputsI outputsO
      outputsI) :
    StatementLens protocol (OuterIn × inputsO.Data) (InnerIn × inputsI.Data)
      (OracleVerifier.Output OuterOut outputsO) (OracleVerifier.Output InnerOut outputsI) where
  proj x := (lens.stmt.proj x.1, (lens.projOracle x.1).f x.2)
  lift x path' o := (lens.stmt.lift x.1 path' o.1, (lens.liftOracle x.1 path').f (x.2, o.2))

/-- The oracle map that answers the queries of an inner decision at the path `path` from the outer
oracles: queries to the inner input oracles go through the input map, and queries to the oracle
messages stay as they are. -/
def inputRoute
    (lens : OracleStatementLens protocol OuterIn InnerIn OuterOut InnerOut inputsO inputsI outputsO
      outputsI) (stmt : OuterIn) (path : Path protocol) :
    OracleMap (pathBundle inputsO protocol path) (pathBundle inputsI protocol path) :=
  (lens.projOracle stmt).par (OracleMap.id _)

/-- The input route maps the input data with the input map and keeps the oracle messages. -/
theorem inputRoute_f
    (lens : OracleStatementLens protocol OuterIn InnerIn OuterOut InnerOut inputsO inputsI outputsO
      outputsI) (stmt : OuterIn) (path : Path protocol) (data : inputsO.Data)
    (messages : (oracleMessageBundle protocol path).Data) :
    (lens.inputRoute stmt path).f (data, messages) = ((lens.projOracle stmt).f data, messages) :=
  rfl

/-- The extractor lens on statements paired with their oracle data: the statement lens
`toStatementLens` with the given maps of witnesses. -/
def toExtractorLens
    (lens : OracleStatementLens protocol OuterIn InnerIn OuterOut InnerOut inputsO inputsI outputsO
      outputsI)
    {OuterWitIn : OuterIn × inputsO.Data → Type} {InnerWitIn : InnerIn × inputsI.Data → Type}
    {OuterWitOut : OuterIn × inputsO.Data → OracleTranscript protocol → Type}
    {InnerWitOut : InnerIn × inputsI.Data → OracleTranscript protocol → Type}
    (witOutProj : ∀ x tr, OuterWitOut x tr → InnerWitOut (lens.toStatementLens.proj x) tr)
    (witInLift : ∀ x tr, OuterWitOut x tr → InnerWitIn (lens.toStatementLens.proj x) →
      OuterWitIn x) :
    ExtractorLens oracleRoles protocol (OuterIn × inputsO.Data) (InnerIn × inputsI.Data)
      (OracleVerifier.Output OuterOut outputsO) (OracleVerifier.Output InnerOut outputsI)
      OuterWitIn InnerWitIn OuterWitOut InnerWitOut where
  stmt := lens.toStatementLens
  witOutProj := witOutProj
  witInLift := witInLift

/-- The lens of a virtual oracle: its input map computes the inner input oracles from the outer
ones with the oracle map `virt`, which may depend on the outer statement. Its output oracles are
the outer input oracles, and its output statement pairs the outer input statement with the inner
output statement. -/
def virtual {protocol : OracleProtocolSpec} {StmtIn Si : Type} {StmtOut : Type}
    {Bo Bi : OracleBundle} {outsI : OracleBundle} (proj : StmtIn → Si)
    (virt : StmtIn → OracleMap Bo Bi) :
    OracleStatementLens protocol StmtIn Si (StmtIn × StmtOut) StmtOut Bo Bi
      Bo outsI where
  stmt := ⟨proj, fun x _ t => (x, t)⟩
  projOracle := virt
  liftOracle _ _ := OracleMap.fst _ _

end OracleStatementLens

namespace OracleVerifier

/-! ### The lifted verifier -/

section Lift

variable {protocol : OracleProtocolSpec} {OuterIn : Type} {InnerIn : Type}
  {OuterOut InnerOut : Type}
  {inputsO : OracleBundle} {inputsI : OracleBundle}
  {outputsO : OracleBundle}
  {outputsI : OracleBundle}

/-- The oracle verifier `V`, lifted along `lens`. The lifted decision runs the decision of `V` on
the projected statement, answers its queries to the inner input oracles through the lens's input
map, and lifts an accepted statement with `lens.stmt.lift`. The lifted output oracles are the
lens's output map applied to the outer input oracles and to the output oracles of `V`, which are
computed from the inner input oracles. -/
def liftContext
    (lens : OracleStatementLens protocol OuterIn InnerIn OuterOut InnerOut inputsO inputsI outputsO
      outputsI)
    (V : OracleVerifier protocol InnerIn InnerOut inputsI outputsI) :
    OracleVerifier protocol OuterIn OuterOut inputsO outputsO where
  verify stmt v := lens.stmt.lift stmt v.path <$> OptionT.mk
    (simulateQ (lens.inputRoute stmt v.path).impl (V.verify (lens.stmt.proj stmt) v).run)
  outputMap stmt v := (lens.liftOracle stmt v.path).comp
    ((OracleMap.fst inputsO _).pair
      ((V.outputMap (lens.stmt.proj stmt) v).comp (lens.inputRoute stmt v.path)))

/-- With its oracle queries answered from `data`, the lifted decision is the decision of `V` on the
inner data `(lens.inputRoute stmt v.path).f data`, with an accepted statement lifted. -/
theorem liftContext_verifyWith
    (lens : OracleStatementLens protocol OuterIn InnerIn OuterOut InnerOut inputsO inputsI outputsO
      outputsI)
    (V : OracleVerifier protocol InnerIn InnerOut inputsI outputsI) (stmt : OuterIn)
    (v : ViewTranscript protocol) (data : (pathBundle inputsO protocol v.path).Data) :
    (V.liftContext lens).verifyWith stmt v data =
      (V.verifyWith (lens.stmt.proj stmt) v ((lens.inputRoute stmt v.path).f data)).map
        (lens.stmt.lift stmt v.path) := by
  unfold verifyWith liftContext
  rw [OptionT.run_map, OptionT.run_mk, simulateQ_map, OracleMap.simulate_eq]
  rfl

/-- The lifted output data is the lens's output map applied to the outer input data and to the
output data of `V` on the inner data. -/
theorem liftContext_outputMap_f
    (lens : OracleStatementLens protocol OuterIn InnerIn OuterOut InnerOut inputsO inputsI outputsO
      outputsI)
    (V : OracleVerifier protocol InnerIn InnerOut inputsI outputsI) (stmt : OuterIn)
    (v : ViewTranscript protocol) (data : (pathBundle inputsO protocol v.path).Data) :
    ((V.liftContext lens).outputMap stmt v).f data =
      (lens.liftOracle stmt v.path).f
        (data.1, (V.outputMap (lens.stmt.proj stmt) v).f ((lens.inputRoute stmt v.path).f
          data)) :=
  rfl

/-- An inner output, with its output data, is compatible with an inner input and its data at a
path when the decision returns the statement on some view transcript with that path and some
oracle messages along it, and the data is the output map's value there. -/
def Compatible (V : OracleVerifier protocol InnerIn InnerOut inputsI outputsI)
    (stmt : InnerIn × inputsI.Data) (path : Path protocol)
    (t : OracleVerifier.Output InnerOut outputsI) : Prop :=
  ∃ v : ViewTranscript protocol, v.path = path ∧
    ∃ msgs : (oracleMessageBundle protocol v.path).Data,
      V.verifyWith stmt.1 v (stmt.2, msgs) = some t.1 ∧
        t.2 = (V.outputMap stmt.1 v).f (stmt.2, msgs)

end Lift

/-! ### Runs of a lifted verifier -/

section Run

variable {ι : Type} {spec : OracleSpec.{0, 0} ι}
  {protocol : OracleProtocolSpec} {OuterIn : Type} {InnerIn : Type}
  {OuterOut InnerOut : Type}
  {inputsO : OracleBundle} {inputsI : OracleBundle}
  {outputsO : OracleBundle}
  {outputsI : OracleBundle}
  {ProverOut : OracleTranscript protocol → Type}

/-- The run of a lifted oracle verifier against any prover is the run of `V` on the projected
statement and input data, with an accepted statement and its output data lifted. -/
theorem liftContext_run
    (lens : OracleStatementLens protocol OuterIn InnerIn OuterOut InnerOut inputsO inputsI outputsO
      outputsI)
    (V : OracleVerifier protocol InnerIn InnerOut inputsI outputsI) (stmt : OuterIn)
    (data : inputsO.Data) (prover : OracleProverStrategy spec protocol ProverOut) :
    (V.liftContext lens).run stmt data prover =
      (fun obs => ⟨obs.1, obs.2.1,
          obs.2.2.map (lens.toStatementLens.lift (stmt, data) obs.1.path)⟩) <$>
        V.run (lens.stmt.proj stmt) ((lens.projOracle stmt).f data) prover := by
  rw [run_eq, run_eq]
  simp only [_root_.map_bind]
  refine bind_congr fun r => ?_
  obtain ⟨tr, out, ⟨⟩⟩ := r
  rw [LawfulApplicative.map_pure]
  simp only [liftContext_verifyWith, Option.map_map, OracleStatementLens.inputRoute_f]
  cases V.verifyWith (lens.stmt.proj stmt) (toView protocol tr)
      ((lens.projOracle stmt).f data, viewMessages protocol tr) with
  | none => rfl
  | some t =>
    simp only [Function.comp_apply, Option.map_some, liftContext_outputMap_f, toView_path]
    rfl

/-- Running against a prover with a mapped output maps the prover output of the outcome. -/
theorem run_mapOutput (V : OracleVerifier protocol InnerIn InnerOut inputsI outputsI)
    (stmt : InnerIn) (data : inputsI.Data) {A B : OracleTranscript protocol → Type}
    (f : ∀ tr, A tr → B tr) (prover : OracleProverStrategy spec protocol A) :
    V.run stmt data (Strategy.mapOutput f prover) =
      (fun obs => ⟨obs.1, f obs.1 obs.2.1, obs.2.2⟩) <$> V.run stmt data prover := by
  rw [run_eq, run_eq, Generic.ProverStrategy.simulate_mapOutput, run_mapOutput_focal]
  simp only [map_eq_bind_pure_comp, bind_assoc]
  refine bind_congr fun r => ?_
  obtain ⟨tr, a, ⟨⟩⟩ := r
  simp

/-- Every accepted output of a run, with its output data, is compatible with the input statement
and data. -/
theorem compatible_of_mem_support_run
    (V : OracleVerifier protocol InnerIn InnerOut inputsI outputsI) (stmt : InnerIn)
    (data : inputsI.Data) (prover : OracleProverStrategy spec protocol ProverOut)
    {obs : Outcome oracleRoles protocol ProverOut (OracleVerifier.Output InnerOut outputsI)}
    (h : obs ∈ support (V.run stmt data prover))
    {t : OracleVerifier.Output InnerOut outputsI}
    (ht : obs.2.2 = some t) : V.Compatible (stmt, data) obs.1.path t := by
  rw [run_eq] at h
  simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at h
  obtain ⟨⟨tr, out, ⟨⟩⟩, -, rfl⟩ := h
  obtain ⟨t', hv, rfl⟩ := Option.map_eq_some_iff.mp ht
  exact ⟨toView protocol tr, toView_path protocol tr, viewMessages protocol tr, hv, rfl⟩

end Run

/-! ### Security transfers -/

section Security

variable {protocol : OracleProtocolSpec}
  {OuterIn : Type} {InnerIn : Type} {OuterOut InnerOut : Type}
  {inputsO : OracleBundle} {inputsI : OracleBundle}
  {outputsO : OracleBundle}
  {outputsI : OracleBundle}

/-- An output that the decision accepts with on a transcript, with its output data there, is
compatible with the input. -/
theorem compatible_of_decisionOn_eq_some
    (V : OracleVerifier protocol InnerIn InnerOut inputsI outputsI)
    (stmt : InnerIn × inputsI.Data) (tr : OracleTranscript protocol)
    {t : OracleVerifier.Output InnerOut outputsI} (h : V.decisionOn stmt tr = some t) :
    V.Compatible stmt tr.path t := by
  obtain ⟨t', hv, rfl⟩ := Option.map_eq_some_iff.mp h
  exact ⟨toView protocol tr, toView_path protocol tr, viewMessages protocol tr, hv, rfl⟩

/-- The lifted decision accepts an output in the outer output language exactly when the inner
decision on the projected statement and data accepts an output whose lift is in that language. -/
theorem validAcceptance_liftContext
    (lens : OracleStatementLens protocol OuterIn InnerIn OuterOut InnerOut inputsO inputsI outputsO
      outputsI)
    (V : OracleVerifier protocol InnerIn InnerOut inputsI outputsI) (stmt : OuterIn × inputsO.Data)
    (tr : OracleTranscript protocol)
    (outerOutputLanguage : Set (OracleVerifier.Output OuterOut outputsO)) :
    (V.liftContext lens).validAcceptance stmt tr outerOutputLanguage ↔
      V.validAcceptance (lens.toStatementLens.proj stmt) tr
        {t | lens.toStatementLens.lift stmt tr.path t ∈ outerOutputLanguage} := by
  rw [validAcceptance_iff_verifyWith, validAcceptance_iff_verifyWith]
  simp only [liftContext_verifyWith, liftContext_outputMap_f, toView_path, Option.map_eq_some_iff,
    Set.mem_ofPred_eq]
  constructor
  · rintro ⟨_, ⟨t, ht, rfl⟩, hL⟩
    exact ⟨t, ht, hL⟩
  · rintro ⟨t, ht, hL⟩
    exact ⟨_, ⟨t, ht, rfl⟩, hL⟩

/-- If `V` is sound with error `ε` and the statement lens on statements with oracle data is sound
for `V.Compatible`, the lifted verifier is sound with the same error. -/
theorem liftContext_nonAdaptiveSoundness
    (lens : OracleStatementLens protocol OuterIn InnerIn OuterOut InnerOut inputsO inputsI outputsO
      outputsI)
    (V : OracleVerifier protocol InnerIn InnerOut inputsI outputsI)
    (oracle : StatefulOracle unifSpec (challengeSpec oracleRoles protocol))
    {outerLanguage : Set (OuterIn × inputsO.Data)}
    {innerLanguage : Set (InnerIn × inputsI.Data)}
    {outerOutputLanguage : Set (OracleVerifier.Output OuterOut outputsO)}
    {innerOutputLanguage : Set (OracleVerifier.Output InnerOut outputsI)}
      {ε : ℝ≥0∞}
    (hlens : lens.toStatementLens.IsSound outerLanguage innerLanguage outerOutputLanguage
      innerOutputLanguage V.Compatible)
    (h : V.nonAdaptiveSoundness oracle innerLanguage innerOutputLanguage ε) :
    (V.liftContext lens).nonAdaptiveSoundness oracle outerLanguage outerOutputLanguage ε := by
  rw [nonAdaptiveSoundness_iff] at h ⊢
  intro ProverOut stmt hlang p
  let : MeasurableSpace (Outcome oracleRoles protocol ProverOut
    (OracleVerifier.Output OuterOut outputsO)) := ⊤
  let : MeasurableSpace (Outcome oracleRoles protocol ProverOut
    (OracleVerifier.Output InnerOut outputsI)) := ⊤
  have hI := h ProverOut (lens.toStatementLens.proj stmt) (hlens.proj_sound stmt hlang) p
  refine le_trans ?_ hI
  rw [liftContext_run, StatefulOracle.experiment_map]
  rw [← prEvent_eq_evalDist_of_discrete, ← prEvent_eq_evalDist_of_discrete]
  refine prEvent_map_le_of_support _ _ _ _ fun obs hobs => ?_
  rintro ⟨t, ht, hout⟩
  obtain ⟨t', ht', rfl⟩ := Option.map_eq_some_iff.mp ht
  refine ⟨t', ht', hlens.lift_sound stmt _ t' hlang ?_ hout⟩
  exact compatible_of_mem_support_run _ _ _ p
    (StatefulOracle.support_experiment_subset oracle _ hobs) ht'

/-- If `V` with the given honest prover is complete with error `ε` and the context lens on
statements with oracle data is complete for `V.Compatible`, the lifted verifier with the lifted
prover is complete with the same error. With `ε = 0` this is the transfer of perfect
completeness. -/
theorem liftContext_completeness {OuterWit InnerWit OuterWitOut InnerWitOut : Type}
    (lens : OracleStatementLens protocol OuterIn InnerIn OuterOut InnerOut inputsO inputsI
      outputsO outputsI)
    (witLens : WitnessLens oracleRoles protocol (OuterIn × inputsO.Data) OuterWit InnerWit
      (OracleVerifier.Output OuterOut outputsO × OuterWitOut)
      (OracleVerifier.Output InnerOut outputsI × InnerWitOut))
    (V : OracleVerifier protocol InnerIn InnerOut inputsI outputsI)
    (prover : InnerIn × inputsI.Data → InnerWit →
      OracleProverStrategy unifSpec protocol
        fun _ => OracleVerifier.Output InnerOut outputsI × InnerWitOut)
    (oracle : StatefulOracle unifSpec (challengeSpec oracleRoles protocol))
    {inputO : Set ((OuterIn × inputsO.Data) × OuterWit)}
    {inputI : Set ((InnerIn × inputsI.Data) × InnerWit)}
    {outputO : Set (OracleVerifier.Output OuterOut outputsO × OuterWitOut)}
    {outputI : Set (OracleVerifier.Output InnerOut outputsI × InnerWitOut)} {ε : ℝ≥0∞}
    (hlens : ContextLens.IsComplete ⟨lens.toStatementLens, witLens⟩ inputO inputI
      ((OutputJudgement.ofPair (roles := oracleRoles) (protocol := protocol)).honest outputO)
      ((OutputJudgement.ofPair (roles := oracleRoles) (protocol := protocol)).honest outputI)
      V.Compatible)
    (h : letI : MeasurableSpace (Outcome oracleRoles protocol
          (fun _ => OracleVerifier.Output InnerOut outputsI × InnerWitOut)
          (OracleVerifier.Output InnerOut outputsI)) := ⊤
      Interactive.completeness inputI outputI OutputJudgement.ofPair
        (fun x w => 𝒟[oracle.experiment (V.run x.1 x.2 (prover x w))]) ε) :
    letI : MeasurableSpace (Outcome oracleRoles protocol
        (fun _ => OracleVerifier.Output OuterOut outputsO × OuterWitOut)
        (OracleVerifier.Output OuterOut outputsO)) := ⊤
    Interactive.completeness inputO outputO OutputJudgement.ofPair
      (fun x w => 𝒟[oracle.experiment ((V.liftContext lens).run x.1 x.2
        (Generic.ProverStrategy.liftContext lens.toStatementLens.proj witLens prover x w))]) ε := by
  let : MeasurableSpace (Outcome oracleRoles protocol
    (fun _ => OracleVerifier.Output OuterOut outputsO × OuterWitOut)
    (OracleVerifier.Output OuterOut outputsO)) := ⊤
  let : MeasurableSpace (Outcome oracleRoles protocol
    (fun _ => OracleVerifier.Output InnerOut outputsI × InnerWitOut)
    (OracleVerifier.Output InnerOut outputsI)) := ⊤
  intro stmt w hrel
  have hI := h _ _ (hlens.proj_complete stmt w hrel)
  dsimp only [Generic.ProverStrategy.liftContext] at hI ⊢
  rw [liftContext_run, run_mapOutput, Functor.map_map, StatefulOracle.experiment_map]
  rw [← prEvent_eq_evalDist_of_discrete] at hI ⊢
  refine le_trans hI (prEvent_le_map_of_support _ _ _ _ fun obs hobs hhon => ?_)
  obtain ⟨tr, o, verdict⟩ := obs
  cases verdict with
  | none =>
    obtain ⟨t, ht, _⟩ := hhon
    exact absurd ht (by simp [OutputJudgement.ofOutcome])
  | some t =>
    refine hlens.lift_complete stmt w hrel tr o t ?_ hhon
    exact compatible_of_mem_support_run _ _ _ _
      (StatefulOracle.support_experiment_subset _ _ hobs) rfl

/-- If `V` is round-by-round sound with error `ε` and the statement lens on statements with oracle
data is sound for `V.Compatible`, the lifted verifier is round-by-round sound with the same draw
and error. -/
theorem liftContext_rbrSoundnessUsing
    (lens : OracleStatementLens protocol OuterIn InnerIn OuterOut InnerOut inputsO inputsI outputsO
      outputsI)
    (V : OracleVerifier protocol InnerIn InnerOut inputsI outputsI)
    {outerLanguage : Set (OuterIn × inputsO.Data)}
    {innerLanguage : Set (InnerIn × inputsI.Data)}
    {outerOutputLanguage : Set (OracleVerifier.Output OuterOut outputsO)}
    {innerOutputLanguage : Set (OracleVerifier.Output InnerOut outputsI)}
    {draw : QueryImpl (challengeSpec oracleRoles protocol) ProbComp}
    {ε : ChallengeNode oracleRoles protocol → ℝ≥0∞}
    (hlens : lens.toStatementLens.IsSound outerLanguage innerLanguage outerOutputLanguage
      innerOutputLanguage V.Compatible)
    (h : V.rbrSoundnessUsing innerLanguage innerOutputLanguage draw ε) :
    (V.liftContext lens).rbrSoundnessUsing outerLanguage outerOutputLanguage draw ε := by
  rw [rbrSoundnessUsing_iff] at h ⊢
  refine rbrSoundnessUsing_liftContext lens.toStatementLens.proj hlens.proj_sound
    (fun x tr hlang hacc => ?_) h
  rw [validAcceptance_liftContext] at hacc
  obtain ⟨t, hdecision, hout⟩ := hacc
  exact ⟨t, hdecision, hlens.lift_sound x _ _ hlang
    (V.compatible_of_decisionOn_eq_some _ tr hdecision) hout⟩

/-- If `V` is round-by-round knowledge sound with error `ε` and the extractor lens on statements
with oracle data is knowledge sound for `V.Compatible`, the lifted verifier is round-by-round
knowledge sound with the same draw and error. The inner input witness type at each projected
statement is nonempty so that the lens's second disjunct, which makes every lifted inner witness
valid, supplies an outer witness. -/
theorem liftContext_rbrKnowledgeSoundnessPrefixDraw
    {OuterWitIn : OuterIn × inputsO.Data → Type} {InnerWitIn : InnerIn × inputsI.Data → Type}
    {OuterWitOut : OuterIn × inputsO.Data → OracleTranscript protocol → Type}
    {InnerWitOut : InnerIn × inputsI.Data → OracleTranscript protocol → Type}
    (lens : OracleStatementLens protocol OuterIn InnerIn OuterOut InnerOut inputsO inputsI outputsO
      outputsI)
    [∀ stmt, Nonempty (InnerWitIn (lens.toStatementLens.proj stmt))]
    (witOutProj : ∀ x tr, OuterWitOut x tr → InnerWitOut (lens.toStatementLens.proj x) tr)
    (witInLift : ∀ x tr, OuterWitOut x tr → InnerWitIn (lens.toStatementLens.proj x) →
      OuterWitIn x)
    (V : OracleVerifier protocol InnerIn InnerOut inputsI outputsI)
    {relInO : (stmt : OuterIn × inputsO.Data) → OuterWitIn stmt → Prop}
    {relInI : (stmt : InnerIn × inputsI.Data) → InnerWitIn stmt → Prop}
    {relOutO : (stmt : OuterIn × inputsO.Data) → (tr : OracleTranscript protocol) →
      OracleVerifier.Output OuterOut outputsO → OuterWitOut stmt tr → Prop}
    {relOutI : (stmt : InnerIn × inputsI.Data) → (tr : OracleTranscript protocol) →
      OracleVerifier.Output InnerOut outputsI → InnerWitOut stmt tr → Prop}
    {draw : PrefixDraw viewRoles ProbComp protocol} {ε : PrefixError oracleRoles protocol}
    (hlens : (lens.toExtractorLens witOutProj witInLift).IsKnowledgeSound
      relInO relInI relOutO relOutI V.Compatible)
    (h : V.rbrKnowledgeSoundnessPrefixDraw relInI relOutI draw ε) :
    (V.liftContext lens).rbrKnowledgeSoundnessPrefixDraw relInO relOutO draw ε := by
  rw [rbrKnowledgeSoundnessPrefixDraw_iff] at h ⊢
  refine rbrKnowledgeSoundnessPrefixDraw_liftContext lens.toStatementLens.proj witOutProj witInLift
    hlens.lift_knowledgeSound (fun x tr wo hacc => ?_) h
  rw [validAcceptance_liftContext] at hacc
  obtain ⟨t, hdecision, hout⟩ := hacc
  exact (hlens.proj_knowledgeSound x tr _ wo
    (V.compatible_of_decisionOn_eq_some _ tr hdecision) hout).imp
    (fun hI => ⟨t, hdecision, hI⟩) id

end Security

end OracleVerifier

end Interactive
