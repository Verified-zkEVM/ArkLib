/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import ArkLib.Interactive.StageChain.Composed
public import ArkLib.Interactive.Security.Composition.Completeness

/-!
# Completeness of stage chains

This file proves a stage chain complete from the completeness of each stage, by induction on the
chain with `OracleReduction.append_completeness` at every boundary.

The experiment uses coins, world, then challenges. Each verifier's embedding uses the world slot.

A chain's reduction is the nested append of its stages, so the induction step is one application
of `OracleReduction.append_completeness`: the first stage is the prefix and the rest of the chain
at each prefix path is the suffix. The step needs the two hypotheses of that theorem at every
boundary. Its `hglue` holds by construction here, since each stage's prover hands its output
witness to the next stage unchanged. Its `hreorder` is collected as `Reorders`.

## Main definitions

* `StageChain.Provers final c Win rel`: an honest prover and an error for each stage of the chain
  `c`, starting from the relation `rel` with witnesses of type `Win` and ending at the final
  relation `final`.
* `StageChain.Provers.reduction`: the chain as one oracle reduction.
* `StageChain.Provers.error`: the error of the chain, the first stage's error plus the largest
  error of the rest of the chain over the first stage's paths.
* `StageChain.Provers.Complete`: every stage is complete from every start state.
* `StageChain.Provers.Reorders`: the hypothesis `hreorder` of `OracleReduction.append_completeness`
  at every boundary.
* `StageChain.PureDecisions`: no stage decision makes an ambient query.
* `StageChain.Provers.iterate`: provers for `StageChain.Composed.iterate` and
  `StageChain.Composed.ofFinThen`, from one prover builder per segment.

## Main statements

* `StageChain.Provers.completeness`: a chain is complete with error `Ps.error` if it satisfies
  `Complete` and `Reorders`.
* `StageChain.Provers.completeness_of_stateless`, `StageChain.Provers.completeness_of_pure`: the
  same, with `Reorders` discharged for a stateless ambient implementation or for `PureDecisions`.
* `StageChain.Provers.reduction_cons`: the chain's reduction is the nested
  `OracleReduction.append` of its stages.
* `StageChain.Provers.complete_cons`, `StageChain.Provers.error_cons`: unfolding `Complete` and
  `error` at a chain that is not syntactically a `cons`.
* `StageChain.Provers.iterate_induction`: induction over `iterate` at symbolic length.

## Implementation notes

The error takes a supremum because the stages after the first may differ from one prefix path to
another, and the composed bound must hold on every path.

Each stage must be complete from every start state, since it runs from whatever ambient state the
earlier stages left.

The relations and witness types at each boundary are fixed. `OracleReduction.append_completeness`
takes one intermediate relation on the plain intermediate statement type. So the provers of the
rest of a chain start from the same relation at every path of the first stage, and every leaf of
the chain ends at the final relation `final`. The type `Provers` records both as indices. A
stage's prover takes a witness of type `Win` and hands over one of type `Wmid` for every path and
intermediate statement.
-/

@[expose] public section

open scoped ENNReal

namespace Interactive
open Interaction
open PFunctor FreeM Interaction.TwoParty.Lens OracleComp Oracle MeasureTheory

variable {ι σ : Type} {ambient : OracleSpec.{0, 0} ι}

/-! ### Provers for the stages of a chain -/

/-- **Provers for a stage chain**, parallel to its stages, for the final relation `final` with
witnesses of type `Wfin`. The indices are the chain, the witness type `Win` it starts from and the
relation `rel` it starts from. A stage carries an honest prover that hands over its output claim
with a witness of type `Wmid`, and its completeness error. The provers of the rest of the chain
start from the same relation `relMid` at every path. The empty chain starts from `final`. -/
inductive StageChain.Provers {StmtOut : Type} {outputOracles : OracleBundle} {Wfin : Type}
    (final : StmtOut × outputOracles.Data → Wfin → Prop) :
    {StmtIn : Type} → {B : OracleBundle} → StageChain ambient StmtIn B StmtOut outputOracles →
      (Win : Type) → (StmtIn × B.Data → Win → Prop) → Type 1
  | nil : Provers final (StageChain.nil (StmtIn := StmtOut) outputOracles) Wfin final
  | cons {StmtIn : Type} {B : OracleBundle} {protocol : OracleProtocol} {StmtMid : Type}
      {middle : OracleBundle} {V : OracleVerifier ambient protocol StmtIn StmtMid B middle}
      {draw : (c : ChallengeNode oracleRoles protocol) → OracleComp ambient (challengeSpec
        oracleRoles protocol c)}
      {rest : (path : Path protocol) → StageChain ambient StmtMid middle StmtOut outputOracles}
      {Win Wmid : Type} {relMid : StmtMid × middle.Data → Wmid → Prop}
      (rel : StmtIn × B.Data → Win → Prop)
      (prover : (stmt : StmtIn) → (data : B.Data) → Win →
        OracleProverStrategy (unifSpec + ambient) protocol fun _ =>
        (_ : OracleVerifier.Output StmtMid middle) × Wmid)
      (ε : ℝ≥0∞) (next : (path : Path protocol) → Provers final (rest path) Wmid relMid) :
      Provers final (.cons protocol V draw rest) Win rel

namespace StageChain.Provers

variable {StmtOut : Type} {outputOracles : OracleBundle} {Wfin : Type}
  {final : StmtOut × outputOracles.Data → Wfin → Prop}

/-- The relation the chain starts from: the first stage's, or the final relation for no
stages. -/
abbrev relIn {StmtIn : Type} {B : OracleBundle}
    {c : StageChain ambient StmtIn B StmtOut outputOracles} {Win : Type}
    {rel : StmtIn × B.Data → Win → Prop} (_ : Provers final c Win rel) :
    StmtIn × B.Data → Win → Prop :=
  rel

/-- The relation the chain starts from, as a relation. -/
abbrev input {StmtIn : Type} {B : OracleBundle}
    {c : StageChain ambient StmtIn B StmtOut outputOracles} {Win : Type}
    {rel : StmtIn × B.Data → Win → Prop} (Ps : Provers final c Win rel) :
    Relation (StmtIn × B.Data) :=
  Relation.ofRel Ps.relIn

/-- The output of the chain prover after a full transcript: the final claim with a final
witness, read at the last stage. -/
def Out : {StmtIn : Type} → {B : OracleBundle} →
    {c : StageChain ambient StmtIn B StmtOut outputOracles} → {Win : Type} →
    {rel : StmtIn × B.Data → Win → Prop} →
    Provers final c Win rel → OracleTranscript c.protocol → Type
  | _, _, _, _, _, .nil => fun _ => (_ : StmtOut × outputOracles.Data) × Wfin
  | _, _, .cons _ _ _ rest, _, _, .cons _ _ _ next =>
    splitOut (protocol₂ := fun path' => (rest path').protocol) fun path' => (next path').Out

/-- The final relation of the chain, on the final claims. -/
abbrev output {StmtIn : Type} {B : OracleBundle}
    {c : StageChain ambient StmtIn B StmtOut outputOracles} {Win : Type}
    {rel : StmtIn × B.Data → Win → Prop} (_ : Provers final c Win rel) :
    Relation (OracleVerifier.Output StmtOut outputOracles) :=
  Relation.ofRel final

/-- Read the final claim from the chain prover's output. -/
def readStatement : {StmtIn : Type} → {B : OracleBundle} →
    {c : StageChain ambient StmtIn B StmtOut outputOracles} → {Win : Type} →
    {rel : StmtIn × B.Data → Win → Prop} → (Ps : Provers final c Win rel) →
    ∀ tr, Ps.Out tr → Option (OracleVerifier.Output StmtOut outputOracles)
  | _, _, _, _, _, .nil => fun _ o => some o.1
  | _, _, .cons _ _ _ rest, _, _, .cons _ _ _ next =>
    splitReadStatement (protocol₂ := fun path => (rest path).protocol) fun path =>
      (next path).readStatement

/-- Read the final witness from the chain prover's output. -/
def readWitness : {StmtIn : Type} → {B : OracleBundle} →
    {c : StageChain ambient StmtIn B StmtOut outputOracles} → {Win : Type} →
    {rel : StmtIn × B.Data → Win → Prop} → (Ps : Provers final c Win rel) →
    ∀ obs : Outcome oracleRoles c.protocol Ps.Out (OracleVerifier.Output StmtOut outputOracles),
      ∀ t, obs.2.2 = some t → Option ((Relation.ofRel final).Witness t)
  | _, _, _, _, _, .nil => fun obs _ _ => some obs.2.1.2
  | _, _, .cons _ _ _ rest, _, _, .cons _ _ _ next =>
    splitReadWitness (protocol₂ := fun path => (rest path).protocol) (Relation.ofRel final)
      fun path => (next path).readWitness

/-- The chain prover: each stage's prover, then the provers of the rest from the claim and the
witness that the stage hands over. This is the prover of `OracleReduction.append`. -/
def prover : {StmtIn : Type} → {B : OracleBundle} →
    {c : StageChain ambient StmtIn B StmtOut outputOracles} → {Win : Type} →
    {rel : StmtIn × B.Data → Win → Prop} → (Ps : Provers final c Win rel) →
    (stmt : StmtIn) → (data : B.Data) → Win →
      OracleProverStrategy (unifSpec + ambient) c.protocol Ps.Out
  | _, _, _, _, _, .nil, stmt, data, w =>
    show OracleComp (unifSpec + ambient) _ from pure ⟨(stmt, data), w⟩
  | _, _, .cons _ _ _ rest, _, _, .cons _ P _ next, stmt, data, w =>
    Generic.ProverStrategy.append (s₂ := fun path => (rest path).protocol)
      (P stmt data w) fun tr mid =>
      pure (Strategy.mapOutput (fun tail => splitOut.ofAppend (fun path => (next path).Out) tr tail)
        ((next (Generic.Transcript.path tr)).prover mid.1.1 mid.1.2 mid.2))

/-- The chain as one oracle reduction: the chain prover and the composed verifier. -/
def reduction {StmtIn : Type} {B : OracleBundle}
    {c : StageChain ambient StmtIn B StmtOut outputOracles} {Win : Type}
    {rel : StmtIn × B.Data → Win → Prop} (Ps : Provers final c Win rel) (e : c.Compatibility) :
    OracleReduction ambient c.protocol StmtIn B (fun _ => Win) StmtOut outputOracles Ps.Out :=
  ⟨Ps.prover, c.verifier e⟩

/-- The completeness error of the chain: the first stage's error plus the largest error of the
rest over the first stage's paths. -/
noncomputable def error : {StmtIn : Type} → {B : OracleBundle} →
    {c : StageChain ambient StmtIn B StmtOut outputOracles} → {Win : Type} →
    {rel : StmtIn × B.Data → Win → Prop} → Provers final c Win rel → ℝ≥0∞
  | _, _, _, _, _, .nil => 0
  | _, _, _, _, _, .cons _ _ ε next => ε + ⨆ path, (next path).error

section cons

variable {StmtIn : Type} {B : OracleBundle} {protocol : OracleProtocol} {StmtMid : Type}
  {middle : OracleBundle} {V : OracleVerifier ambient protocol StmtIn StmtMid B middle}
  {draw : (c : ChallengeNode oracleRoles protocol) → OracleComp ambient (challengeSpec oracleRoles
    protocol c)}
  {rest : (path : Path protocol) → StageChain ambient StmtMid middle StmtOut outputOracles}
  {Win Wmid : Type} {relMid : StmtMid × middle.Data → Wmid → Prop}

/-- The first stage of a chain as an oracle reduction: its prover and its verifier. -/
abbrev stage (V : OracleVerifier ambient protocol StmtIn StmtMid B middle)
    (P : (stmt : StmtIn) → (data : B.Data) → Win →
      OracleProverStrategy (unifSpec + ambient) protocol fun _ =>
        (_ : OracleVerifier.Output StmtMid middle) × Wmid) :
    OracleReduction ambient protocol StmtIn B (fun _ => Win) StmtMid middle
      (fun _ => (_ : OracleVerifier.Output StmtMid middle) × Wmid) :=
  ⟨P, V⟩

/-- The chain reduction of a chain with a first stage is the append of that stage and the chain
reductions of the rest. -/
theorem reduction_cons (rel : StmtIn × B.Data → Win → Prop)
    (P : (stmt : StmtIn) → (data : B.Data) → Win →
      OracleProverStrategy (unifSpec + ambient) protocol fun _ =>
        (_ : OracleVerifier.Output StmtMid middle) × Wmid)
    (ε : ℝ≥0∞) (next : (path' : Path protocol) → Provers final (rest path') Wmid relMid)
    (e : ∀ path', (rest path').Compatibility)
    (compatible : OracleVerifier.OutputCompatibility V fun path' => (rest path').verifier
      (e path')) :
    (Provers.cons (V := V) (draw := draw) rel P ε next).reduction ⟨e, compatible⟩ =
      (stage V P).append (fun path' => (next path').reduction (e path')) compatible :=
  rfl

end cons

/-! ### Chain completeness -/

/-- **Every stage is complete**, for the ambient implementation `impl`, from every start state
and for every challenge sampler. A stage is complete from its relation to the relation that the
rest of the chain starts from, reading the handed-over witness from the prover's output. -/
def Complete (impl : QueryImpl ambient (StateT σ ProbComp)) :
    {StmtIn : Type} → {B : OracleBundle} →
    {c : StageChain ambient StmtIn B StmtOut outputOracles} → {Win : Type} →
    {rel : StmtIn × B.Data → Win → Prop} → Provers final c Win rel → Prop
  | _, _, _, _, _, .nil => True
  | _, _, .cons protocol V _ _, _, _, .cons (relMid := relMid) rel P ε next =>
    (∀ (init : ProbComp σ) (challenges : QueryImpl (challengeSpec oracleRoles protocol) ProbComp),
      (stage V P).completeness
        ((StatefulOracle.mk _ init impl).prod (.ofStateless challenges)) (Relation.ofRel rel)
        (Relation.ofRel relMid) (fun _ o => some o.1)
        (fun obs _ _ => some obs.2.1.2) (fun _ w => w)
        ε) ∧
    ∀ path, (next path).Complete impl

/-- The error of a chain with a first stage: the stage's error plus the largest error of the
rest. -/
theorem error_cons {StmtIn : Type} {B : OracleBundle} {protocol : OracleProtocol}
    {StmtMid : Type} {middle : OracleBundle}
    {V : OracleVerifier ambient protocol StmtIn StmtMid B middle}
    {draw : (c : ChallengeNode oracleRoles protocol) → OracleComp ambient (challengeSpec
      oracleRoles protocol c)}
    {rest : (path' : Path protocol) → StageChain ambient StmtMid middle StmtOut outputOracles}
    {Win Wmid : Type} {relMid : StmtMid × middle.Data → Wmid → Prop}
    (rel : StmtIn × B.Data → Win → Prop)
    (P : (stmt : StmtIn) → (data : B.Data) → Win →
      OracleProverStrategy (unifSpec + ambient) protocol fun _ =>
        (_ : OracleVerifier.Output StmtMid middle) × Wmid)
    (ε : ℝ≥0∞) (next : (path' : Path protocol) → Provers final (rest path') Wmid relMid) :
    (Provers.cons (V := V) (draw := draw) rel P ε next).error =
      ε + ⨆ path', (next path').error := by
  rw [error]

/-- A chain with a first stage is complete when the stage is complete from every start state
and the rest is complete at every path. -/
theorem complete_cons (impl : QueryImpl ambient (StateT σ ProbComp)) {StmtIn : Type}
    {B : OracleBundle} {protocol : OracleProtocol} {StmtMid : Type} {middle : OracleBundle}
    {V : OracleVerifier ambient protocol StmtIn StmtMid B middle}
    {draw : (c : ChallengeNode oracleRoles protocol) → OracleComp ambient (challengeSpec
      oracleRoles protocol c)}
    {rest : (path : Path protocol) → StageChain ambient StmtMid middle StmtOut outputOracles}
    {Win Wmid : Type} {relMid : StmtMid × middle.Data → Wmid → Prop}
    (rel : StmtIn × B.Data → Win → Prop)
    (P : (stmt : StmtIn) → (data : B.Data) → Win →
      OracleProverStrategy (unifSpec + ambient) protocol fun _ =>
        (_ : OracleVerifier.Output StmtMid middle) × Wmid)
    (ε : ℝ≥0∞) (next : (path : Path protocol) → Provers final (rest path) Wmid relMid)
    (hstage : ∀ (init : ProbComp σ) (challenges : QueryImpl (challengeSpec oracleRoles protocol)
      ProbComp),
      (stage V P).completeness
        ((StatefulOracle.mk _ init impl).prod (.ofStateless challenges)) (Relation.ofRel rel)
        (Relation.ofRel relMid) (fun _ o => some o.1)
        (fun obs _ _ => some obs.2.1.2) (fun _ w => w) ε)
    (hnext : ∀ path, (next path).Complete impl) :
    (Provers.cons (V := V) (draw := draw) rel P ε next).Complete impl := by
  rw [Complete]
  exact ⟨hstage, hnext⟩

/-- **The decision order does not matter at any boundary**: for the ambient implementation
`impl`, every start state and every challenge sampler, the composed run of the first stage and
the rest has the distribution of the run that takes the first stage's decision at the boundary.
This is the hypothesis `hreorder` of `OracleReduction.append_completeness`, at every boundary. -/
def Reorders (impl : QueryImpl ambient (StateT σ ProbComp)) :
    {StmtIn : Type} → {B : OracleBundle} →
    {c : StageChain ambient StmtIn B StmtOut outputOracles} → {Win : Type} →
    {rel : StmtIn × B.Data → Win → Prop} → Provers final c Win rel → c.Compatibility → Prop
  | _, _, _, _, _, .nil, _ => True
  | _, _, .cons protocol V _ rest, Win, _, .cons rel P _ next, e =>
    (∀ (init : ProbComp σ)
      (challenges : QueryImpl
        (challengeSpec oracleRoles (protocol.append fun path => (rest path).protocol)) ProbComp)
      (stmt : _) (w : Win), rel stmt w →
      ((StatefulOracle.mk _ init impl).prod (.ofStateless challenges)).experiment
          (((stage V P).append (fun path => (next path).reduction (e.1 path)) e.2).runOutcome
            stmt.1 stmt.2 w) =ᵈ
        ((StatefulOracle.mk _ init impl).prod (.ofStateless challenges)).experiment
          ((stage V P).appendBoundaryRun (fun path => (next path).reduction (e.1 path))
            stmt.1 stmt.2 w)) ∧
    ∀ path, (next path).Reorders impl (e.1 path)

/-- The chain of no stages runs to one outcome: the verifier accepts the input claim and the
prover hands over the input claim with the input witness. -/
theorem nil_runOutcome (final : StmtOut × outputOracles.Data → Wfin → Prop)
    (stmt : StmtOut) (data : outputOracles.Data) (w : Wfin) :
    ((Provers.nil (ambient := ambient) (final := final)).reduction ⟨⟩).runOutcome stmt data w =
      pure ⟨⟨⟩, ⟨(stmt, data), w⟩, some (stmt, data)⟩ := by
  rw [OracleReduction.runOutcome, OracleVerifier.runWithCoins_eq_decideOn]
  simp only [TwoParty.Lens.run, Generic.ProverStrategy.simulate, reduction, prover,
    StageChain.protocol]
  erw [Interaction.TwoParty.Lens.runWith_pure (m := OracleComp
    (unifSpec + (ambient + challengeSpec oracleRoles
      (StageChain.nil (ambient := ambient) (StmtIn := StmtOut) outputOracles).protocol)))]
  rfl

/-- The chain of no stages is complete with error `0`: it accepts its input claim, and the prover
hands over the input witness. -/
theorem nil_completeness (final : StmtOut × outputOracles.Data → Wfin → Prop)
    (oracle : StatefulOracle unifSpec (ambient + challengeSpec oracleRoles
      (StageChain.nil (ambient := ambient) (StmtIn := StmtOut) outputOracles).protocol)) :
    ((Provers.nil (ambient := ambient) (final := final)).reduction ⟨⟩).completeness oracle
      (Provers.nil (ambient := ambient) (final := final)).input
      (Provers.nil (ambient := ambient) (final := final)).output
      (Provers.nil (ambient := ambient) (final := final)).readStatement
      (Provers.nil (ambient := ambient) (final := final)).readWitness (fun _ w => w) 0 := by
  let : MeasurableSpace (Outcome oracleRoles
    (StageChain.nil (ambient := ambient) (StmtIn := StmtOut) outputOracles).protocol
    (Provers.nil (ambient := ambient) (final := final)).Out
    (OracleVerifier.Output StmtOut outputOracles)) := ⊤
  refine fun stmt w hrel => ?_
  change 1 - 0 ≤ 𝒟[oracle.experiment
    (((Provers.nil (ambient := ambient) (final := final)).reduction ⟨⟩).runOutcome stmt.1 stmt.2
      w)] _
  rw [nil_runOutcome final stmt.1 stmt.2 w]
  rw [← prEvent_eq_evalDist_of_discrete, prEvent_eq_one_of_forall_mem_support]
  · simp
  · intro obs hobs
    have hobs := StatefulOracle.support_experiment_subset _ _ hobs
    simp only [support_pure, Set.mem_singleton_iff] at hobs
    subst hobs
    exact ⟨(stmt.1, stmt.2), rfl, rfl, w, rfl, hrel⟩

/-- **Chain completeness.** If every stage is complete and the decision order does not matter at
any boundary, the chain reduction is complete from the chain's first relation to its final
relation, with error `Ps.error`. -/
theorem completeness {StmtIn : Type} {B : OracleBundle}
    {c : StageChain ambient StmtIn B StmtOut outputOracles} {Win : Type}
    {rel : StmtIn × B.Data → Win → Prop} (Ps : Provers final c Win rel) :
    ∀ (world : StatefulOracle unifSpec ambient) (e : c.Compatibility),
      Ps.Complete world.impl → Ps.Reorders world.impl e →
      ∀ (challenges : QueryImpl (challengeSpec oracleRoles c.protocol) ProbComp),
        (Ps.reduction e).completeness (world.prod (.ofStateless challenges))
          Ps.input Ps.output Ps.readStatement Ps.readWitness (fun _ w => w) Ps.error := by
  induction Ps with
  | nil =>
    intro world _ _ _ challenges
    exact nil_completeness final (world.prod (.ofStateless challenges))
  | @cons StmtIn B protocol StmtMid middle V draw rest Win Wmid relMid rel P ε next ih =>
    intro world e hc hr challenges
    rw [Complete] at hc
    rw [Reorders] at hr
    have h := OracleReduction.append_completeness (stage V P)
      (fun path => (next path).reduction (e.1 path))
      e.2 world challenges (Relation.ofRel rel) (Relation.ofRel relMid)
      (Relation.ofRel final) (fun obs _ _ => some obs.2.1.2) (fun path =>
        (next path).readStatement)
      (fun path => (next path).readWitness) (fun _ w => w) (fun _ _ w => w)
      (ε₁ := ε) (ε₂ := ⨆ path, (next path).error) ?hreorder (fun _ _ _ _ h _ => (Option.some.inj
        h).symm)
      ?h1 ?h2
    case hreorder => exact hr.1 world.init challenges
    case h1 => exact hc.1 world.init _
    case h2 =>
      exact fun path state => OracleReduction.completeness_mono
        (ih path { world with init := pure state } (e.1 path) (hc.2 path) (hr.2 path) _)
          (le_iSup (fun path => (next path).error) path)
    exact h

/-! ### Discharging the order condition -/

/-- With an ambient implementation that keeps no state, the decision order does not matter at any
boundary. -/
theorem reorders_of_stateless (g : QueryImpl ambient ProbComp) {StmtIn : Type} {B : OracleBundle}
    {c : StageChain ambient StmtIn B StmtOut outputOracles} {Win : Type}
    {rel : StmtIn × B.Data → Win → Prop} (Ps : Provers final c Win rel) :
    ∀ e : c.Compatibility, Ps.Reorders (g.liftTarget (StateT σ ProbComp)) e := by
  induction Ps with
  | nil => intro _; trivial
  | @cons StmtIn B protocol StmtMid middle V draw rest Win Wmid relMid rel P ε next ih =>
    intro e
    rw [Reorders]
    refine ⟨fun init challenges stmt w _ => ?_, fun path' => ih path' (e.1 path')⟩
    have h := OracleReduction.appendBoundaryRun_evalDistEq_of_stateless (stage V P)
      (fun path' => (next path').reduction (e.1 path')) e.2 stmt.1 stmt.2 w init g challenges
    exact h

/-- Every stage decision of the chain makes no ambient query: on every statement, path, view and
oracle data it is a pure result. -/
def _root_.Interactive.StageChain.PureDecisions :
    {StmtIn : Type} → {B : OracleBundle} → StageChain ambient StmtIn B StmtOut outputOracles →
      Prop
  | _, _, .nil _ => True
  | _, _, .cons _ V _ rest =>
    (∀ stmt path v d, ∃ r, V.decideWith stmt path v d = pure r) ∧ ∀ path, (rest path).PureDecisions

/-- When no stage decision makes an ambient query, the decision order does not matter at any
boundary, for every ambient implementation. -/
theorem reorders_of_pure (impl : QueryImpl ambient (StateT σ ProbComp)) {StmtIn : Type}
    {B : OracleBundle} {c : StageChain ambient StmtIn B StmtOut outputOracles} {Win : Type}
    {rel : StmtIn × B.Data → Win → Prop} (Ps : Provers final c Win rel) :
    c.PureDecisions → ∀ e : c.Compatibility, Ps.Reorders impl e := by
  induction Ps with
  | nil => intro _ _; trivial
  | @cons StmtIn B protocol StmtMid middle V draw rest Win Wmid relMid rel P ε next ih =>
    intro h e
    rw [StageChain.PureDecisions] at h
    rw [Reorders]
    refine ⟨fun init challenges stmt w _ => ?_, fun path => ih path (h.2 path) (e.1 path)⟩
    rw [OracleReduction.appendBoundaryRun_eq_of_pure (stage V P)
      (fun path => (next path).reduction (e.1 path)) e.2 stmt.1 stmt.2 w (h.1 stmt.1)]

/-- **Chain completeness with a stateless ambient implementation.** If every stage is complete
under the ambient implementation `g`, the chain reduction is complete with error `Ps.error`. The
decision-order condition holds by `reorders_of_stateless`. -/
theorem completeness_of_stateless (g : QueryImpl ambient ProbComp) {StmtIn : Type}
    {B : OracleBundle} {c : StageChain ambient StmtIn B StmtOut outputOracles} {Win : Type}
    {rel : StmtIn × B.Data → Win → Prop} (Ps : Provers final c Win rel)
    (e : c.Compatibility) (hc : Ps.Complete (g.liftTarget (StateT σ ProbComp)))
    (init : ProbComp σ) (challenges : QueryImpl (challengeSpec oracleRoles c.protocol) ProbComp) :
    (Ps.reduction e).completeness
      ((StatefulOracle.mk σ init (g.liftTarget _)).prod (.ofStateless challenges)) Ps.input
      Ps.output Ps.readStatement Ps.readWitness (fun _ w => w) Ps.error :=
  completeness Ps ⟨σ, init, g.liftTarget _⟩ e hc (reorders_of_stateless g Ps e) challenges

/-- **Chain completeness when no stage decision makes an ambient query.** If every stage is
complete under `world` and every stage decision is pure, the chain reduction is complete with
error `Ps.error`. The decision-order condition holds by `reorders_of_pure`. -/
theorem completeness_of_pure (world : StatefulOracle unifSpec ambient) {StmtIn : Type}
    {B : OracleBundle} {c : StageChain ambient StmtIn B StmtOut outputOracles} {Win : Type}
    {rel : StmtIn × B.Data → Win → Prop} (Ps : Provers final c Win rel)
    (e : c.Compatibility) (hpure : c.PureDecisions) (hc : Ps.Complete world.impl)
    (challenges : QueryImpl (challengeSpec oracleRoles c.protocol) ProbComp) :
    (Ps.reduction e).completeness (world.prod (.ofStateless challenges)) Ps.input Ps.output
      Ps.readStatement Ps.readWitness (fun _ w => w) Ps.error :=
  completeness Ps world e hc (reorders_of_pure world.impl Ps hpure e) challenges

/-! ### Provers for iterated chains -/

/-- Provers for `StageChain.Composed.iterate n seg tail`. The segment provers `segP i` extend
provers of a chain `t` to provers of `seg i t`, with witnesses of type `W i.castSucc` and the
relation `R i.castSucc` before segment `i`, and `W i.succ` and `R i.succ` after it. -/
def iterate : (n : ℕ) → {S : Fin (n + 1) → Type} → {B : Fin (n + 1) → OracleBundle} →
    {W : Fin (n + 1) → Type} → {R : (i : Fin (n + 1)) → S i × (B i).Data → W i → Prop} →
    (seg : (i : Fin n) →
      StageChain.Composed ambient (S i.succ) (B i.succ) StmtOut outputOracles →
      StageChain.Composed ambient (S i.castSucc) (B i.castSucc) StmtOut outputOracles) →
    (segP : (i : Fin n) →
      (t : StageChain.Composed ambient (S i.succ) (B i.succ) StmtOut outputOracles) →
      Provers final t.chain (W i.succ) (R i.succ) →
        Provers final (seg i t).chain (W i.castSucc) (R i.castSucc)) →
    (tail : StageChain.Composed ambient (S (Fin.last n)) (B (Fin.last n)) StmtOut outputOracles) →
    Provers final tail.chain (W (Fin.last n)) (R (Fin.last n)) →
    Provers final (StageChain.Composed.iterate n seg tail).chain (W 0) (R 0)
  | 0, _, _, _, _, _, _, _, tailP => tailP
  | n + 1, S, B, W, R, seg, segP, tail, tailP =>
    segP 0 _ (iterate n (S := S ∘ Fin.succ) (B := B ∘ Fin.succ) (W := W ∘ Fin.succ)
      (R := fun i => R i.succ) (fun i => seg i.succ) (fun i => segP i.succ) tail tailP)

/-- **Induction over iterated provers.** A property `P i t Pt` of provers `Pt` for a chain `t`
at boundary `i` holds of the iterated provers if it holds of the tail provers and every segment
prover keeps it. -/
theorem iterate_induction :
    (n : ℕ) → {S : Fin (n + 1) → Type} → {B : Fin (n + 1) → OracleBundle} →
    {W : Fin (n + 1) → Type} → {R : (i : Fin (n + 1)) → S i × (B i).Data → W i → Prop} →
    (seg : (i : Fin n) →
      StageChain.Composed ambient (S i.succ) (B i.succ) StmtOut outputOracles →
      StageChain.Composed ambient (S i.castSucc) (B i.castSucc) StmtOut outputOracles) →
    (segP : (i : Fin n) →
      (t : StageChain.Composed ambient (S i.succ) (B i.succ) StmtOut outputOracles) →
      Provers final t.chain (W i.succ) (R i.succ) →
        Provers final (seg i t).chain (W i.castSucc) (R i.castSucc)) →
    (P : (i : Fin (n + 1)) →
      (t : StageChain.Composed ambient (S i) (B i) StmtOut outputOracles) →
      Provers final t.chain (W i) (R i) → Prop) →
    (∀ i t (Pt : Provers final t.chain (W i.succ) (R i.succ)), P i.succ t Pt →
      P i.castSucc (seg i t) (segP i t Pt)) →
    (tail : StageChain.Composed ambient (S (Fin.last n)) (B (Fin.last n)) StmtOut outputOracles) →
    (tailP : Provers final tail.chain (W (Fin.last n)) (R (Fin.last n))) →
    P (Fin.last n) tail tailP →
    P 0 (StageChain.Composed.iterate n seg tail) (iterate n seg segP tail tailP)
  | 0, _, _, _, _, _, _, _, _, _, _, htail => htail
  | n + 1, S, B, W, R, seg, segP, P, hseg, tail, tailP, htail =>
    hseg 0 _ _ (iterate_induction n (S := S ∘ Fin.succ) (B := B ∘ Fin.succ)
      (W := W ∘ Fin.succ) (R := fun i => R i.succ) (fun i => seg i.succ) (fun i => segP i.succ)
      (fun i => P i.succ) (fun i t Pt => hseg i.succ t Pt) tail tailP htail)

end StageChain.Provers

end Interactive
