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

Both maps see the outer input statement, and the output map also sees the shape path. Neither
sees the verifier's view or the challenge values directly. The shape path records the prover's
public messages, however, and a prover message may depend on earlier challenges. The output map
can therefore depend on challenges through the public messages in the path.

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

* `OracleVerifier.liftContext_decideWith`, `OracleVerifier.liftContext_run`: the lifted decision
  and the lifted run are the inner ones on the projected input, with the output lifted.
* `OracleVerifier.validAcceptance_liftContext`: the lifted decision accepts an output in an
  event exactly when the inner decision accepts an output whose lift is in the event.
* `OracleVerifier.liftContext_completeness`, `OracleVerifier.liftContext_soundness`,
  `OracleVerifier.liftContext_rbrSoundness`, `OracleVerifier.liftContext_rbrKnowledgeSoundness`:
  completeness, soundness, round-by-round soundness and round-by-round knowledge soundness
  transfer along a lens that satisfies the matching condition, with the same error.
-/

@[expose] public section

namespace Interactive

open Interaction

open PFunctor FreeM Interaction.TwoParty.Lens OracleComp Oracle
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
statement and the shape path. Neither receives the verifier's view, and the shape path erases the
challenge values. The path does keep the prover's public messages, which may depend on earlier
challenges. A lifted output oracle can therefore depend on a challenge through the inner output
oracle data (`OracleVerifier.outputMap` receives the view) or through a public message in the
path. -/
structure OracleStatementLens (protocol : OracleProtocol) (OuterIn : Type)
    (InnerIn : Type) (OuterOut InnerOut : Path protocol → Type)
    (inputsO : OracleBundle) (inputsI : OracleBundle)
    (outputsO : Path protocol → OracleBundle)
    (outputsI : Path protocol → OracleBundle) where
  /-- The statement part. -/
  stmt : StatementLens protocol OuterIn InnerIn OuterOut InnerOut
  /-- Inner input oracles, answered from outer input oracles. -/
  projOracle : OuterIn → OracleMap inputsO inputsI
  /-- Outer output oracles, built from outer input oracles and inner output oracles. The map
  receives the outer input statement and the shape path, not the verifier's view. It sees no
  challenge value directly, but the public messages in the path may depend on challenges. -/
  liftOracle : OuterIn → (path : Path protocol) →
    OracleMap (inputsO.sum (outputsI path)) (outputsO path)

namespace OracleStatementLens

variable {protocol : OracleProtocol} {OuterIn : Type} {InnerIn : Type}
  {OuterOut InnerOut : Path protocol → Type}
  {inputsO : OracleBundle} {inputsI : OracleBundle}
  {outputsO : Path protocol → OracleBundle}
  {outputsI : Path protocol → OracleBundle}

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

/-- The extractor lens on statements paired with their oracle data: the statement lens
`toStatementLens` with the given maps of witnesses. -/
def toExtractorLens
    (lens : OracleStatementLens protocol OuterIn InnerIn OuterOut InnerOut inputsO inputsI outputsO
      outputsI)
    {OuterWitIn : OuterIn × inputsO.Data → Type} {InnerWitIn : InnerIn × inputsI.Data → Type}
    {OuterWitOut : OuterIn × inputsO.Data → Generic.Transcript oracleRoles protocol → Type}
    {InnerWitOut : InnerIn × inputsI.Data → Generic.Transcript oracleRoles protocol → Type}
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
def virtual {protocol : OracleProtocol} {StmtIn Si : Type} {StmtOut : Path protocol → Type}
    {Bo Bi : OracleBundle} {outsI : Path protocol → OracleBundle} (proj : StmtIn → Si)
    (virt : StmtIn → OracleMap Bo Bi) :
    OracleStatementLens protocol StmtIn Si (fun path => StmtIn × StmtOut path) StmtOut Bo Bi
      (fun _ => Bo) outsI where
  stmt := ⟨proj, fun x _ t => (x, t)⟩
  projOracle := virt
  liftOracle _ _ := OracleMap.fst _ _

end OracleStatementLens

namespace OracleVerifier

/-! ### The lifted verifier -/

section Lift

variable {ι : Type} {ambient : OracleSpec.{0, 0} ι}
  {protocol : OracleProtocol} {OuterIn : Type} {InnerIn : Type}
  {OuterOut InnerOut : Path protocol → Type}
  {inputsO : OracleBundle} {inputsI : OracleBundle}
  {outputsO : Path protocol → OracleBundle}
  {outputsI : Path protocol → OracleBundle}

/-- The oracle verifier `V`, lifted along `lens`. The lifted decision runs the decision of `V` on
the projected statement, answers its queries to the inner input oracles through the lens's input
map, and lifts an accepted statement with `lens.stmt.lift`. The lifted output oracles are the
lens's output map applied to the outer input oracles and to the output oracles of `V`, which are
computed from the inner input oracles. -/
def liftContext
    (lens : OracleStatementLens protocol OuterIn InnerIn OuterOut InnerOut inputsO inputsI outputsO
      outputsI)
    (V : OracleVerifier ambient protocol InnerIn InnerOut inputsI outputsI) :
    OracleVerifier ambient protocol OuterIn OuterOut inputsO outputsO where
  decide stmt path v := lens.stmt.lift stmt path <$> OptionT.mk
    (simulateQ ((lens.inputRoute stmt path).withAmbient ambient)
      (V.decide (lens.stmt.proj stmt) path v).run)
  outputMap stmt path v := (lens.liftOracle stmt path).comp
    ((OracleMap.fst inputsO _).pair
      ((V.outputMap (lens.stmt.proj stmt) path v).comp (lens.inputRoute stmt path)))

/-- With its oracle queries answered from `data`, the lifted decision is the decision of `V` on the
inner data `(lens.inputRoute stmt path).f data`, with an accepted statement lifted. -/
theorem liftContext_decideWith
    (lens : OracleStatementLens protocol OuterIn InnerIn OuterOut InnerOut inputsO inputsI outputsO
      outputsI)
    (V : OracleVerifier ambient protocol InnerIn InnerOut inputsI outputsI) (stmt : OuterIn)
    (path : Path protocol) (v : View protocol path) (data : (pathBundle inputsO protocol
      path).Data) :
    (V.liftContext lens).decideWith stmt path v data =
      Option.map (lens.stmt.lift stmt path) <$>
        V.decideWith (lens.stmt.proj stmt) path v ((lens.inputRoute stmt path).f data) := by
  simp only [decideWith, liftContext, OptionT.run_map, OptionT.run_mk, simulateQ_map]
  congr 1
  exact OracleMap.simulate_withAmbient (lens.inputRoute stmt path) data _

/-- The lifted output data is the lens's output map applied to the outer input data and to the
output data of `V` on the inner data. -/
theorem liftContext_outputMap_f
    (lens : OracleStatementLens protocol OuterIn InnerIn OuterOut InnerOut inputsO inputsI outputsO
      outputsI)
    (V : OracleVerifier ambient protocol InnerIn InnerOut inputsI outputsI) (stmt : OuterIn)
    (path' : Path protocol) (v : View protocol path') (data : (pathBundle inputsO protocol
      path').Data) :
    ((V.liftContext lens).outputMap stmt path' v).f data =
      (lens.liftOracle stmt path').f
        (data.1, (V.outputMap (lens.stmt.proj stmt) path' v).f ((lens.inputRoute stmt path').f
          data)) :=
  rfl

/-- An inner output, with its output data, is compatible with an inner input and its data at a
path when the decision can return the statement on some view and oracle messages of that path,
and the data is the output map's value there. -/
def Compatible (V : OracleVerifier ambient protocol InnerIn InnerOut inputsI outputsI)
    (stmt : InnerIn × inputsI.Data) (path : Path protocol) (t : OracleVerifier.Output InnerOut
      outputsI path) :
    Prop :=
  ∃ (v : View protocol path) (msgs : (oracleMessageBundle protocol path).Data),
    some t.1 ∈ support (V.decideWith stmt.1 path v (stmt.2, msgs)) ∧
      t.2 = (V.outputMap stmt.1 path v).f (stmt.2, msgs)

end Lift

/-! ### Runs of a lifted verifier -/

section Run

variable {ι : Type} {ambient : OracleSpec.{0, 0} ι}
  {protocol : OracleProtocol} {OuterIn : Type} {InnerIn : Type}
  {OuterOut InnerOut : Path protocol → Type}
  {inputsO : OracleBundle} {inputsI : OracleBundle}
  {outputsO : Path protocol → OracleBundle}
  {outputsI : Path protocol → OracleBundle}
  {ProverOut : Generic.Transcript oracleRoles protocol → Type}

/-- The run of a lifted oracle verifier against any prover is the run of `V` on the projected
statement and input data, with an accepted statement and its output data lifted. -/
theorem liftContext_run
    (lens : OracleStatementLens protocol OuterIn InnerIn OuterOut InnerOut inputsO inputsI outputsO
      outputsI)
    (V : OracleVerifier ambient protocol InnerIn InnerOut inputsI outputsI) (stmt : OuterIn)
    (data : inputsO.Data) (prover : Generic.Prover oracleRoles ambient protocol ProverOut) :
    (V.liftContext lens).run stmt data prover =
      (fun obs => ⟨obs.1, obs.2.1,
          obs.2.2.map (lens.toStatementLens.lift (stmt, data) obs.1.path)⟩) <$>
        V.run (lens.stmt.proj stmt) ((lens.projOracle stmt).f data) prover := by
  rw [run_eq_decideWith, run_eq_decideWith]
  simp only [liftContext_decideWith, simulateQ_map]
  simp only [map_eq_bind_pure_comp, bind_assoc]
  refine bind_congr fun r => ?_
  obtain ⟨tr, out, ⟨⟩⟩ := r
  refine bind_congr fun o => ?_
  cases o <;> rfl

/-- Running against a prover with a mapped output maps the prover output of the outcome. -/
theorem run_mapOutput (V : OracleVerifier ambient protocol InnerIn InnerOut inputsI outputsI)
    (stmt : InnerIn) (data : inputsI.Data) {A B : Generic.Transcript oracleRoles protocol → Type}
    (f : ∀ tr, A tr → B tr) (prover : Generic.Prover oracleRoles ambient protocol A) :
    V.run stmt data (Strategy.mapOutput f prover) =
      (fun obs => ⟨obs.1, f obs.1 obs.2.1, obs.2.2⟩) <$> V.run stmt data prover := by
  rw [run_eq_decideWith, run_eq_decideWith, Generic.Prover.simulate_mapOutput, run_mapOutput_focal]
  simp only [map_eq_bind_pure_comp, bind_assoc]
  refine bind_congr fun r => ?_
  obtain ⟨tr, a, ⟨⟩⟩ := r
  simp

/-- Every accepted output of a run, with its output data, is compatible with the input statement
and data. -/
theorem compatible_of_mem_support_run
    (V : OracleVerifier ambient protocol InnerIn InnerOut inputsI outputsI) (stmt : InnerIn)
    (data : inputsI.Data) (prover : Generic.Prover oracleRoles ambient protocol ProverOut)
    {obs : Outcome oracleRoles protocol ProverOut (OracleVerifier.Output InnerOut outputsI)}
    (h : obs ∈ support (V.run stmt data prover))
    {t : OracleVerifier.Output InnerOut outputsI obs.1.path}
    (ht : obs.2.2 = some t) : V.Compatible (stmt, data) obs.1.path t := by
  rw [run_eq_decideWith] at h
  simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at h
  obtain ⟨⟨tr, out, ⟨⟩⟩, -, verdict, hv, rfl⟩ := h
  obtain ⟨t', rfl, rfl⟩ := Option.map_eq_some_iff.mp ht
  exact ⟨toView protocol tr, oracleMessages protocol tr, support_simulateQ_subset _ _ hv, rfl⟩

end Run

/-! ### Security transfers -/

section Security

variable {ι σ : Type} {ambient : OracleSpec ι} {protocol : OracleProtocol}
  {OuterIn : Type} {InnerIn : Type} {OuterOut InnerOut : Path protocol → Type}
  {inputsO : OracleBundle} {inputsI : OracleBundle}
  {outputsO : Path protocol → OracleBundle}
  {outputsI : Path protocol → OracleBundle}

/-- Every statement that the decision can accept on a transcript, with its ambient queries
answered by a stateful handler, is compatible with the input, together with the output data on
that transcript. -/
theorem compatible_of_mem_support_simulateQ
    (V : OracleVerifier ambient protocol InnerIn InnerOut inputsI outputsI)
    (impl : QueryImpl ambient (StateT σ ProbComp)) (stmt : InnerIn × inputsI.Data)
    (tr : Generic.Transcript oracleRoles protocol) {state final : σ} {t : InnerOut tr.path}
    (h : (some t, final) ∈ support ((simulateQ impl (V.decideWith stmt.1 tr.path
      (toView protocol tr) (stmt.2, oracleMessages protocol tr))).run state)) :
    V.Compatible stmt tr.path
      (t, (V.outputMap stmt.1 tr.path (toView protocol tr)).f (stmt.2, oracleMessages protocol
        tr)) :=
  ⟨toView protocol tr, oracleMessages protocol tr, mem_support_of_mem_support_simulateQ_run impl _
    state h, rfl⟩

/-- The lifted decision accepts an output in the outer output language with positive probability
exactly when the inner decision on the projected statement and data accepts an output whose lift
is in that language with positive probability. -/
theorem validAcceptance_liftContext
    (lens : OracleStatementLens protocol OuterIn InnerIn OuterOut InnerOut inputsO inputsI outputsO
      outputsI)
    (V : OracleVerifier ambient protocol InnerIn InnerOut inputsI outputsI)
    (impl : QueryImpl ambient (StateT σ ProbComp)) (stmt : OuterIn × inputsO.Data)
    (tr : Generic.Transcript oracleRoles protocol)
    (outerOutputLanguage : Set (OracleVerifier.Output OuterOut outputsO tr.path)) :
    (V.liftContext lens).validAcceptance impl stmt tr outerOutputLanguage ↔
      V.validAcceptance impl (lens.toStatementLens.proj stmt) tr
        {t | lens.toStatementLens.lift stmt tr.path t ∈ outerOutputLanguage} := by
  rw [validAcceptance_iff_support, validAcceptance_iff_support]
  simp only [liftContext_decideWith, simulateQ_map, StateT.run_map, _root_.support_map,
    Set.mem_image,
    Prod.mk.injEq]
  constructor
  · rintro ⟨state, t, final, ⟨⟨o, final'⟩, hmem, ho, rfl⟩, ht⟩
    obtain ⟨t', rfl, rfl⟩ := Option.map_eq_some_iff.mp ho
    exact ⟨state, t', final', hmem, ht⟩
  · rintro ⟨state, t, final, hmem, ht⟩
    exact ⟨state, _, final, ⟨⟨some t, final⟩, hmem, rfl, rfl⟩, ht⟩

/-- The statement lens acts on the same run after embedding the verifier beside coins. -/
private theorem liftContext_liftWorld_run {ProverOut : Generic.Transcript oracleRoles protocol →
    Type}
    (lens : OracleStatementLens protocol OuterIn InnerIn OuterOut InnerOut inputsO inputsI outputsO
      outputsI)
    (V : OracleVerifier ambient protocol InnerIn InnerOut inputsI outputsI) (stmt : OuterIn)
    (data : inputsO.Data) (prover : Generic.Prover oracleRoles (unifSpec + ambient) protocol
      ProverOut) :
    ((V.liftContext lens).liftWorld (ambient := unifSpec + ambient)).run stmt data prover =
      (fun obs => ⟨obs.1, obs.2.1,
          obs.2.2.map (lens.toStatementLens.lift (stmt, data) obs.1.path)⟩) <$>
        (V.liftWorld (ambient := unifSpec + ambient)).run (lens.stmt.proj stmt)
          ((lens.projOracle stmt).f data) prover := by
  rw [run_eq_decideWith, run_eq_decideWith]
  simp only [decideWith_liftWorld_coins, liftContext_decideWith, liftComp_map, simulateQ_map]
  simp only [map_eq_bind_pure_comp, bind_assoc]
  refine bind_congr fun r => ?_
  obtain ⟨tr, out, ⟨⟩⟩ := r
  refine bind_congr fun o => ?_
  cases o <;> rfl

/-- A verdict reachable through the world embedding is compatible with the original verifier. -/
theorem Compatible.of_liftWorld_coins
    {V : OracleVerifier ambient protocol InnerIn InnerOut inputsI outputsI} {stmt path t}
    (h : (V.liftWorld (ambient := unifSpec + ambient)).Compatible stmt path t) :
    V.Compatible stmt path t := by
  obtain ⟨view, msgs, hv, hd⟩ := h
  rw [decideWith_liftWorld_coins] at hv
  exact ⟨view, msgs, mem_support_of_mem_support_liftComp _ _ _ hv, hd⟩

/-- If `V` is sound with error `ε` and the statement lens on statements with oracle data is sound
for `V.Compatible`, the lifted verifier is sound with the same error. -/
theorem liftContext_soundness
    (lens : OracleStatementLens protocol OuterIn InnerIn OuterOut InnerOut inputsO inputsI outputsO
      outputsI)
    (V : OracleVerifier ambient protocol InnerIn InnerOut inputsI outputsI)
    (oracle : StatefulOracle unifSpec (ambient + challengeSpec oracleRoles protocol))
    {outerLanguage : Set (OuterIn × inputsO.Data)}
    {innerLanguage : Set (InnerIn × inputsI.Data)}
    {outerOutputLanguage : (path : Path protocol) →
      Set (OracleVerifier.Output OuterOut outputsO path)}
    {innerOutputLanguage : (path : Path protocol) →
      Set (OracleVerifier.Output InnerOut outputsI path)}
      {ε : ℝ≥0∞}
    (hlens : lens.toStatementLens.IsSound outerLanguage innerLanguage outerOutputLanguage
      innerOutputLanguage V.Compatible)
    (h : V.soundness oracle innerLanguage innerOutputLanguage ε) :
    (V.liftContext lens).soundness oracle outerLanguage outerOutputLanguage ε := by
  rw [soundness_iff_soundnessUsing] at h ⊢
  intro ProverOut stmt hlang p
  have hlangI := hlens.proj_sound stmt hlang
  refine le_trans ?_ (h ProverOut (lens.toStatementLens.proj stmt) hlangI p)
  rw [liftContext_liftWorld_run]
  dsimp only
  rw [OracleComp.reassocRight, simulateQ_map, StatefulOracle.experiment_map]
  refine prEvent_map_le_of_support _ _ _ _ fun obs hobs => ?_
  rintro ⟨t, ht, hout⟩
  obtain ⟨t', ht', rfl⟩ := Option.map_eq_some_iff.mp ht
  refine ⟨t', ht', hlens.lift_sound stmt _ t' hlang ?_ hout⟩
  let V' := V.liftWorld (ambient := unifSpec + ambient)
  let inner := V'.run (lens.stmt.proj stmt.1) ((lens.projOracle stmt.1).f stmt.2) p
  have hstage := StatefulOracle.support_experiment_subset oracle
    (simulateQ QueryImpl.reassocRight inner) hobs
  have hrun := support_simulateQ_subset QueryImpl.reassocRight inner hstage
  have hc := V'.compatible_of_mem_support_run _ _ p hrun ht'
  exact Compatible.of_liftWorld_coins (V := V) hc

/-- The private-coin run with a lifted context maps the inner run on the projected statement
and oracle data. It applies `f` to the prover output and the statement lens to accepted verdicts. -/
private theorem liftContext_runWithCoins_mapOutput {A B : Generic.Transcript oracleRoles protocol →
    Type}
    (lens : OracleStatementLens protocol OuterIn InnerIn OuterOut InnerOut inputsO inputsI outputsO
      outputsI)
    (V : OracleVerifier ambient protocol InnerIn InnerOut inputsI outputsI) (stmt : OuterIn)
    (data : inputsO.Data) (p : Generic.Prover oracleRoles (unifSpec + ambient) protocol A) (f : ∀
      tr,
      A tr → B tr) :
    (V.liftContext lens).runWithCoins stmt data (Strategy.mapOutput f p) =
      (fun obs => ⟨obs.1, f obs.1 obs.2.1,
        obs.2.2.map (lens.toStatementLens.lift (stmt, data) obs.1.path)⟩) <$>
        V.runWithCoins (lens.stmt.proj stmt) ((lens.projOracle stmt).f data) p := by
  rw [(V.liftContext lens).runWithCoins_eq_reassocRight _ _ _ (OracleSpec.SubSpec.identity _),
    V.runWithCoins_eq_reassocRight _ _ _ (OracleSpec.SubSpec.identity _)]
  simp only [liftWorld_self, liftContext_liftWorld_run, run_mapOutput, Functor.map_map,
    simulateQ_map]

/-- Each accepting outcome in the support of `runWithCoins` has a verdict compatible with
the verifier at the input statement, oracle data and transcript path. -/
private theorem compatible_of_mem_support_runWithCoins {ProverOut : Generic.Transcript oracleRoles
    protocol
    → Type}
    (V : OracleVerifier ambient protocol InnerIn InnerOut inputsI outputsI) (stmt : InnerIn)
    (data : inputsI.Data) (p : Generic.Prover oracleRoles (unifSpec + ambient) protocol ProverOut)
    {obs : Outcome oracleRoles protocol ProverOut (OracleVerifier.Output InnerOut outputsI)}
    (h : obs ∈ support (V.runWithCoins stmt data p)) {t} (hv : obs.2.2 = some t) :
    V.Compatible (stmt, data) obs.1.path t := by
  rw [V.runWithCoins_eq_reassocRight _ _ _ (OracleSpec.SubSpec.identity _), liftWorld_self] at h
  exact Compatible.of_liftWorld_coins
    (compatible_of_mem_support_run _ _ _ _ (support_simulateQ_subset _ _ h) hv)

/-- If `V` with the given honest prover is complete with error `ε` and the context lens on
statements with oracle data is complete for `V.Compatible`, the lifted verifier with the lifted
prover is complete with the same error. With `ε = 0` this is the transfer of perfect
completeness. -/
theorem liftContext_completeness {OuterWit : OuterIn × inputsO.Data → Type}
    {InnerWit : InnerIn × inputsI.Data → Type}
    {OuterO InnerO : Generic.Transcript oracleRoles protocol → Type}
    (lens : OracleStatementLens protocol OuterIn InnerIn OuterOut InnerOut inputsO inputsI outputsO
      outputsI)
    (witLens : WitnessLens oracleRoles protocol lens.toStatementLens.proj OuterWit InnerWit OuterO
      InnerO)
    (V : OracleVerifier ambient protocol InnerIn InnerOut inputsI outputsI)
    (prover : (stmt : InnerIn × inputsI.Data) → InnerWit stmt →
      Generic.Prover oracleRoles (unifSpec + ambient) protocol InnerO)
    (oracle : StatefulOracle unifSpec (ambient + challengeSpec oracleRoles protocol))
    {inputO : Relation (OuterIn × inputsO.Data)}
    {inputI : Relation (InnerIn × inputsI.Data)}
    {outputO : Relation.Family (Path protocol) (OracleVerifier.Output OuterOut outputsO)}
    {outputI : Relation.Family (Path protocol) (OracleVerifier.Output InnerOut outputsI)}
    {readStatementO : ∀ tr, OuterO tr → Option (OracleVerifier.Output OuterOut outputsO tr.path)}
    {readStatementI : ∀ tr, InnerO tr → Option (OracleVerifier.Output InnerOut outputsI tr.path)}
    {readWitnessO :
      ∀ obs : Outcome oracleRoles protocol OuterO (OracleVerifier.Output OuterOut outputsO), ∀ t,
      obs.2.2 = some t → Option ((outputO (Generic.Transcript.path obs.1)).Witness t)}
    {readWitnessI :
      ∀ obs : Outcome oracleRoles protocol InnerO (OracleVerifier.Output InnerOut outputsI), ∀ t,
      obs.2.2 = some t → Option ((outputI (Generic.Transcript.path obs.1)).Witness t)}
    {witnessO : ∀ stmt, inputO.Witness stmt → OuterWit stmt}
    {witnessI : ∀ stmt, inputI.Witness stmt → InnerWit stmt} {ε : ℝ≥0∞}
    (hlens : ContextLens.IsComplete ⟨lens.toStatementLens, witLens⟩ inputO inputI witnessO witnessI
      (OutputJudgement.ofOutcome outputO readStatementO
        readWitnessO).honest
      (OutputJudgement.ofOutcome outputI readStatementI
        readWitnessI).honest V.Compatible)
    (h : letI : MeasurableSpace (Outcome oracleRoles protocol InnerO
          (OracleVerifier.Output InnerOut outputsI)) := ⊤
      Interactive.completeness inputI outputI
        (OutputJudgement.ofOutcome outputI readStatementI
          readWitnessI)
        (fun x w => 𝒟[oracle.experiment
          (V.runWithCoins x.1 x.2 (prover x (witnessI x w)))]) ε) :
    letI : MeasurableSpace (Outcome oracleRoles protocol OuterO
        (OracleVerifier.Output OuterOut outputsO)) := ⊤
    Interactive.completeness inputO outputO
      (OutputJudgement.ofOutcome outputO readStatementO
        readWitnessO)
      (fun x w => 𝒟[oracle.experiment ((V.liftContext lens).runWithCoins x.1 x.2
        (Generic.Prover.liftContext lens.toStatementLens.proj witLens prover x (witnessO x w)))]) ε
          := by
  let : MeasurableSpace
      (Outcome oracleRoles protocol OuterO (OracleVerifier.Output OuterOut outputsO)) := ⊤
  let : MeasurableSpace
      (Outcome oracleRoles protocol InnerO (OracleVerifier.Output InnerOut outputsI)) := ⊤
  intro stmt w hrel
  obtain ⟨w', hrel', hw'⟩ := hlens.proj_complete stmt w hrel
  have hI := h _ w' hrel'
  dsimp only [Generic.Prover.liftContext] at hI ⊢
  rw [hw'] at hI
  rw [liftContext_runWithCoins_mapOutput, StatefulOracle.experiment_map]
  rw [← prEvent_eq_evalDist_of_discrete] at hI ⊢
  refine le_trans hI (prEvent_le_map_of_support _ _ _ _ fun obs hobs hhon => ?_)
  obtain ⟨tr, o, verdict⟩ := obs
  cases verdict with
  | none =>
    obtain ⟨t, ht, _⟩ := hhon
    exact absurd ht (by simp [OutputJudgement.ofOutcome])
  | some t =>
    refine hlens.lift_complete stmt w hrel tr o t ?_ hhon
    exact compatible_of_mem_support_runWithCoins _ _ _ _
      (StatefulOracle.support_experiment_subset _ _ hobs) rfl

/-- If `V` is round-by-round sound with error `ε` and the statement lens on statements with oracle
data is sound for `V.Compatible`, the lifted verifier is round-by-round sound with the same draw
and error. -/
theorem liftContext_rbrSoundness [Nonempty σ]
    (lens : OracleStatementLens protocol OuterIn InnerIn OuterOut InnerOut inputsO inputsI outputsO
      outputsI)
    (V : OracleVerifier ambient protocol InnerIn InnerOut inputsI outputsI)
    (impl : QueryImpl ambient (StateT σ ProbComp))
    {outerLanguage : Set (OuterIn × inputsO.Data)}
    {innerLanguage : Set (InnerIn × inputsI.Data)}
    {outerOutputLanguage : (path : Path protocol) →
      Set (OracleVerifier.Output OuterOut outputsO path)}
    {innerOutputLanguage : (path : Path protocol) →
      Set (OracleVerifier.Output InnerOut outputsI path)}
    {draw : QueryImpl (challengeSpec oracleRoles protocol) ProbComp}
    {ε : ChallengeNode oracleRoles protocol → ℝ≥0∞}
    (hlens : lens.toStatementLens.IsSound outerLanguage innerLanguage outerOutputLanguage
      innerOutputLanguage V.Compatible)
    (h : V.rbrSoundness impl innerLanguage innerOutputLanguage draw ε) :
    (V.liftContext lens).rbrSoundness impl outerLanguage outerOutputLanguage draw ε := by
  refine rbrSoundness_liftContext lens.toStatementLens.proj hlens.proj_sound
    (fun x tr hlang hacc => ?_) h
  rw [validAcceptance_liftContext, validAcceptance_iff_support] at hacc
  rw [validAcceptance_iff_support]
  obtain ⟨state, t, final, hmem, hout⟩ := hacc
  exact ⟨state, t, final, hmem, hlens.lift_sound x _ _ hlang
    (V.compatible_of_mem_support_simulateQ impl _ tr hmem) hout⟩

/-- If `V` is round-by-round knowledge sound with error `ε` and the extractor lens on statements
with oracle data is knowledge sound for `V.Compatible`, the lifted verifier is round-by-round
knowledge sound with the same draw and error. The inner input witness type at each projected
statement is nonempty so that the lens's second disjunct, which makes every lifted inner witness
valid, supplies an outer witness. -/
theorem liftContext_rbrKnowledgeSoundness [Nonempty σ]
    {OuterWitIn : OuterIn × inputsO.Data → Type} {InnerWitIn : InnerIn × inputsI.Data → Type}
    {OuterWitOut : OuterIn × inputsO.Data → Generic.Transcript oracleRoles protocol → Type}
    {InnerWitOut : InnerIn × inputsI.Data → Generic.Transcript oracleRoles protocol → Type}
    (lens : OracleStatementLens protocol OuterIn InnerIn OuterOut InnerOut inputsO inputsI outputsO
      outputsI)
    [∀ stmt, Nonempty (InnerWitIn (lens.toStatementLens.proj stmt))]
    (witOutProj : ∀ x tr, OuterWitOut x tr → InnerWitOut (lens.toStatementLens.proj x) tr)
    (witInLift : ∀ x tr, OuterWitOut x tr → InnerWitIn (lens.toStatementLens.proj x) →
      OuterWitIn x)
    (V : OracleVerifier ambient protocol InnerIn InnerOut inputsI outputsI)
    (impl : QueryImpl ambient (StateT σ ProbComp))
    {relInO : (stmt : OuterIn × inputsO.Data) → OuterWitIn stmt → Prop}
    {relInI : (stmt : InnerIn × inputsI.Data) → InnerWitIn stmt → Prop}
    {relOutO : (stmt : OuterIn × inputsO.Data) → (tr : Generic.Transcript oracleRoles protocol) →
      OracleVerifier.Output OuterOut outputsO tr.path → OuterWitOut stmt tr → Prop}
    {relOutI : (stmt : InnerIn × inputsI.Data) → (tr : Generic.Transcript oracleRoles protocol) →
      OracleVerifier.Output InnerOut outputsI tr.path → InnerWitOut stmt tr → Prop}
    {draw : PrefixDraw viewRoles ProbComp protocol} {ε : PrefixError oracleRoles protocol}
    (hlens : (lens.toExtractorLens witOutProj witInLift).IsKnowledgeSound
      relInO relInI relOutO relOutI V.Compatible)
    (h : V.rbrKnowledgeSoundness impl relInI relOutI draw ε) :
    (V.liftContext lens).rbrKnowledgeSoundness impl relInO relOutO draw ε := by
  refine rbrKnowledgeSoundness_liftContext lens.toStatementLens.proj witOutProj witInLift
    hlens.lift_knowledgeSound (fun x tr wo hacc => ?_) h
  rw [validAcceptance_liftContext, validAcceptance_iff_support] at hacc
  obtain ⟨state, t, final, hmem, hout⟩ := hacc
  refine (hlens.proj_knowledgeSound x tr _ wo
    (V.compatible_of_mem_support_simulateQ impl _ tr hmem) hout).imp (fun hI => ?_) id
  rw [validAcceptance_iff_support]
  exact ⟨state, t, final, hmem, hI⟩

end Security

end OracleVerifier

end Interactive
