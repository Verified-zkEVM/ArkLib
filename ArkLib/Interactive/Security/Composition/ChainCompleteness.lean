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

This file proves completeness of a stage chain from the completeness of each stage, by induction
on the chain with `OracleReduction.append_completeness` at every boundary. The errors add up
along each path of stages.

`StageChain.Provers c Win Wfin` gives, parallel to the stages of the chain `c`, an honest prover
for each stage, the relation that the stage starts from and the stage's completeness error. The
witness types are constant at each boundary: a stage's prover takes a witness of type `Win` and
hands over its output claim together with a witness of the next stage's type. The empty chain
carries the final relation.

`StageChain.Provers.reduction Ps e` is the chain as one oracle reduction: the provers composed
with `Prover.append`, and the composed verifier `c.verifier e`. It is the nested
`OracleReduction.append` of the stages (`reduction_cons`).

`StageChain.Provers.Complete` says that every stage is complete for its own relations, from every
start state. `StageChain.Provers.Reorders` says that at every boundary, taking the prefix decision
at the boundary does not change the distribution of the composed run, which is the hypothesis
`hreorder` of `OracleReduction.append_completeness`. `StageChain.Provers.completeness` derives the
completeness of the whole chain from both, with error `Ps.error`: the first stage's error plus the
largest error of the stages after it.

The boundary lemmas behind `OracleReduction.append_completeness_of_stateless` and `_of_pure`
discharge `Reorders` at every boundary. `completeness_of_stateless` covers an ambient
implementation that keeps no state, and `completeness_of_pure` covers a chain whose stage
decisions make no ambient query (`StageChain.PureDecisions`).

`StageChain.Provers.iterate` gives provers for `StageChain.Composed.iterate` and
`StageChain.Composed.ofFinThen` from one prover builder per segment, and
`StageChain.Provers.iterate_induction` proves properties of them at symbolic length.
-/

@[expose] public section

open scoped ENNReal

namespace Interactive
open Interaction
open PFunctor FreeM Interaction.TwoParty.Lens OracleComp Oracle MeasureTheory

variable {ι σ : Type} {ambient : OracleSpec.{0, 0} ι}

/-! ### Completeness with a larger error -/

/-- Completeness of an oracle reduction with error `ε` gives completeness with any larger error. -/
theorem OracleReduction.completeness_mono {s : OracleProtocol} {S : Type} {T : Path s → Type}
    {inputs : OracleBundle} {W : S × inputs.Data → Type} {outputs : Path s → OracleBundle}
    {Out : Transcript oracleSig s → Type}
    {R : OracleReduction ambient s S inputs W T outputs Out} {init : ProbComp σ}
    {impl : QueryImpl ambient (StateT σ ProbComp)}
    {challenges : QueryImpl (challengeSpec oracleSig s) ProbComp}
    {input : PromiseRelation (S × inputs.Data)}
    {output : PromiseRelation.Family (Path s) (OracleVerifier.Output T outputs)}
    {readStatement : ∀ tr, Out tr → OracleVerifier.Output T outputs tr.path}
    {readWitness : ∀ obs : Outcome oracleSig s Out (OracleVerifier.Output T outputs), ∀ t,
      obs.2.2 = some t → (output (Transcript.path obs.1)).Witness t}
    {witness : ∀ stmt, input.Witness stmt → W stmt} {ε ε' : ℝ≥0∞}
    (h : R.completeness init impl challenges input output readStatement readWitness witness ε)
    (hε : ε ≤ ε') :
    R.completeness init impl challenges input output readStatement readWitness witness ε' :=
  ⟨h.1, fun stmt wit hrel => (tsub_le_tsub_left hε 1).trans (h.2 stmt wit hrel)⟩

/-! ### Provers for the stages of a chain -/

/-- A relation with the witness type `W` at every statement and the trivial promise. -/
abbrev PromiseRelation.ofRel {S W : Type} (rel : S → W → Prop) : PromiseRelation S where
  Witness _ := W
  rel := rel

/-- **Provers for a stage chain**, parallel to its stages. A stage carries the relation it starts
from, with witnesses of type `Win`, an honest prover that hands over its output claim with a
witness of type `Wmid`, and its completeness error. The empty chain carries the final relation,
with witnesses of type `Wfin`. -/
inductive StageChain.Provers :
    {S : Type} → {B : OracleBundle} → StageChain ambient S B → Type → Type → Type 1
  | nil {S : Type} {B : OracleBundle} {W : Type} (rel : S × B.Data → W → Prop) :
      Provers (StageChain.nil (S := S) B) W W
  | cons {S : Type} {B : OracleBundle} {s : OracleProtocol} {T : Path s → Type}
      {middle : Path s → OracleBundle} {V : OracleVerifier ambient s S T B middle}
      {draw : (c : ChallengeNode oracleSig s) → OracleComp ambient (challengeSpec oracleSig s c)}
      {rest : (p : Path s) → StageChain ambient (T p) (middle p)} {Win Wmid Wfin : Type}
      (rel : S × B.Data → Win → Prop)
      (prover : (stmt : S) → (data : B.Data) → Win →
        OracleProver ambient s fun tr => (_ : OracleVerifier.Output T middle tr.path) × Wmid)
      (ε : ℝ≥0∞) (next : (p : Path s) → Provers (rest p) Wmid Wfin) :
      Provers (.cons s V draw rest) Win Wfin

namespace StageChain.Provers

/-- The relation the chain starts from: the first stage's, or the final relation for no
stages. -/
def relIn : {S : Type} → {B : OracleBundle} → {c : StageChain ambient S B} → {Win Wfin : Type} →
    Provers c Win Wfin → S × B.Data → Win → Prop
  | _, _, _, _, _, .nil rel => rel
  | _, _, _, _, _, .cons rel _ _ _ => rel

/-- The relation the chain starts from, as a promise relation. -/
abbrev input {S : Type} {B : OracleBundle} {c : StageChain ambient S B} {Win Wfin : Type}
    (Ps : Provers c Win Wfin) : PromiseRelation (S × B.Data) :=
  PromiseRelation.ofRel Ps.relIn

/-- The output of the chain prover after a full transcript: the final claim with a final
witness, read at the last stage. -/
def Out : {S : Type} → {B : OracleBundle} → {c : StageChain ambient S B} → {Win Wfin : Type} →
    Provers c Win Wfin → Transcript oracleSig c.protocol → Type
  | S, B, _, _, Wfin, .nil _ => fun _ => (_ : S × B.Data) × Wfin
  | _, _, .cons _ _ _ rest, _, _, .cons _ _ _ next =>
    splitOut (s₂ := fun p => (rest p).protocol) fun p => (next p).Out

/-- The final relation at each path of the chain: the empty chain's relation at the last stage. -/
def output : {S : Type} → {B : OracleBundle} → {c : StageChain ambient S B} →
    {Win Wfin : Type} → Provers c Win Wfin →
    PromiseRelation.Family (Path c.protocol) (OracleVerifier.Output c.Out c.outputs)
  | _, _, _, _, _, .nil rel => fun _ => PromiseRelation.ofRel rel
  | _, _, .cons _ _ _ rest, _, _, .cons _ _ _ next =>
    splitRelation (s₂ := fun p => (rest p).protocol) fun p => (next p).output

/-- Read the final claim from the chain prover's output. -/
def readStatement : {S : Type} → {B : OracleBundle} → {c : StageChain ambient S B} →
    {Win Wfin : Type} → (Ps : Provers c Win Wfin) →
    ∀ tr, Ps.Out tr → OracleVerifier.Output c.Out c.outputs tr.path
  | _, _, _, _, _, .nil _ => fun _ o => o.1
  | _, _, .cons _ _ _ rest, _, _, .cons _ _ _ next =>
    splitReadStatement (s₂ := fun p => (rest p).protocol) fun p => (next p).readStatement

/-- Read the final witness from the chain prover's output. -/
def readWitness : {S : Type} → {B : OracleBundle} → {c : StageChain ambient S B} →
    {Win Wfin : Type} → (Ps : Provers c Win Wfin) →
    ∀ obs : Outcome oracleSig c.protocol Ps.Out (OracleVerifier.Output c.Out c.outputs), ∀ t,
      obs.2.2 = some t → (Ps.output (Transcript.path obs.1)).Witness t
  | _, _, _, _, _, .nil _ => fun obs _ _ => obs.2.1.2
  | _, _, .cons _ _ _ rest, _, _, .cons _ _ _ next =>
    splitReadWitness (s₂ := fun p => (rest p).protocol) (fun p => (next p).output)
      fun p => (next p).readWitness

/-- The chain prover: each stage's prover, then the provers of the rest from the claim and the
witness that the stage hands over. This is the prover of `OracleReduction.append`. -/
def prover : {S : Type} → {B : OracleBundle} → {c : StageChain ambient S B} →
    {Win Wfin : Type} → (Ps : Provers c Win Wfin) →
    (stmt : S) → (data : B.Data) → Win → OracleProver ambient c.protocol Ps.Out
  | _, _, _, _, _, .nil _, stmt, data, w =>
    show OracleComp ambient _ from pure ⟨(stmt, data), w⟩
  | _, _, .cons _ _ _ rest, _, _, .cons _ P _ next, stmt, data, w =>
    Prover.append (s₂ := fun p => (rest p).protocol) (P stmt data w) fun tr mid =>
      pure (Strategy.mapOutput (fun tail => splitOut.ofAppend (fun p => (next p).Out) tr tail)
        ((next (Transcript.path tr)).prover mid.1.1 mid.1.2 mid.2))

/-- The chain as one oracle reduction: the chain prover and the composed verifier. -/
def reduction {S : Type} {B : OracleBundle} {c : StageChain ambient S B} {Win Wfin : Type}
    (Ps : Provers c Win Wfin) (e : c.Compatibility) :
    OracleReduction ambient c.protocol S B (fun _ => Win) c.Out c.outputs Ps.Out :=
  ⟨Ps.prover, c.verifier e⟩

/-- The completeness error of the chain: the first stage's error plus the largest error of the
rest over the first stage's paths. -/
noncomputable def error : {S : Type} → {B : OracleBundle} → {c : StageChain ambient S B} →
    {Win Wfin : Type} → Provers c Win Wfin → ℝ≥0∞
  | _, _, _, _, _, .nil _ => 0
  | _, _, _, _, _, .cons _ _ ε next => ε + ⨆ p, (next p).error

section cons

variable {S : Type} {B : OracleBundle} {s : OracleProtocol} {T : Path s → Type}
  {middle : Path s → OracleBundle} {V : OracleVerifier ambient s S T B middle}
  {draw : (c : ChallengeNode oracleSig s) → OracleComp ambient (challengeSpec oracleSig s c)}
  {rest : (p : Path s) → StageChain ambient (T p) (middle p)} {Win Wmid Wfin : Type}

/-- The first stage of a chain as an oracle reduction: its prover and its verifier. -/
abbrev stage (V : OracleVerifier ambient s S T B middle)
    (P : (stmt : S) → (data : B.Data) → Win →
      OracleProver ambient s fun tr => (_ : OracleVerifier.Output T middle tr.path) × Wmid) :
    OracleReduction ambient s S B (fun _ => Win) T middle
      (fun tr => (_ : OracleVerifier.Output T middle tr.path) × Wmid) :=
  ⟨P, V⟩

/-- The chain reduction of a chain with a first stage is the append of that stage and the chain
reductions of the rest. -/
theorem reduction_cons (rel : S × B.Data → Win → Prop)
    (P : (stmt : S) → (data : B.Data) → Win →
      OracleProver ambient s fun tr => (_ : OracleVerifier.Output T middle tr.path) × Wmid)
    (ε : ℝ≥0∞) (next : (p : Path s) → Provers (rest p) Wmid Wfin)
    (e : ∀ p, (rest p).Compatibility)
    (compatible : OracleVerifier.OutputCompatibility V fun p => (rest p).verifier (e p)) :
    (Provers.cons (V := V) (draw := draw) rel P ε next).reduction ⟨e, compatible⟩ =
      (stage V P).append (fun p => (next p).reduction (e p)) compatible :=
  rfl

end cons

/-! ### Chain completeness -/

/-- **Every stage is complete**, for the ambient implementation `impl`, from every start state
and for every challenge sampler. A stage is complete from its relation to the relation of the
next stage at each path, reading the handed-over witness from the prover's output. -/
def Complete (impl : QueryImpl ambient (StateT σ ProbComp)) :
    {S : Type} → {B : OracleBundle} → {c : StageChain ambient S B} → {Win Wfin : Type} →
    Provers c Win Wfin → Prop
  | _, _, _, _, _, .nil _ => True
  | _, _, .cons s V _ _, _, _, .cons rel P ε next =>
    (∀ (init : ProbComp σ) (challenges : QueryImpl (challengeSpec oracleSig s) ProbComp),
      (stage V P).completeness init impl challenges (PromiseRelation.ofRel rel)
        (fun p => (next p).input) (fun _ o => o.1) (fun obs _ _ => obs.2.1.2) (fun _ w => w)
        ε) ∧
    ∀ p, (next p).Complete impl

/-- The error of a chain with a first stage: the stage's error plus the largest error of the
rest. -/
theorem error_cons {S : Type} {B : OracleBundle} {s : OracleProtocol} {T : Path s → Type}
    {middle : Path s → OracleBundle} {V : OracleVerifier ambient s S T B middle}
    {draw : (c : ChallengeNode oracleSig s) → OracleComp ambient (challengeSpec oracleSig s c)}
    {rest : (p : Path s) → StageChain ambient (T p) (middle p)} {Win Wmid Wfin : Type}
    (rel : S × B.Data → Win → Prop)
    (P : (stmt : S) → (data : B.Data) → Win →
      OracleProver ambient s fun tr => (_ : OracleVerifier.Output T middle tr.path) × Wmid)
    (ε : ℝ≥0∞) (next : (p : Path s) → Provers (rest p) Wmid Wfin) :
    (Provers.cons (V := V) (draw := draw) rel P ε next).error = ε + ⨆ p, (next p).error := by
  rw [error]

/-- A chain with a first stage is complete when the stage is complete from every start state
and the rest is complete at every path. -/
theorem complete_cons (impl : QueryImpl ambient (StateT σ ProbComp)) {S : Type}
    {B : OracleBundle} {s : OracleProtocol} {T : Path s → Type}
    {middle : Path s → OracleBundle} {V : OracleVerifier ambient s S T B middle}
    {draw : (c : ChallengeNode oracleSig s) → OracleComp ambient (challengeSpec oracleSig s c)}
    {rest : (p : Path s) → StageChain ambient (T p) (middle p)} {Win Wmid Wfin : Type}
    (rel : S × B.Data → Win → Prop)
    (P : (stmt : S) → (data : B.Data) → Win →
      OracleProver ambient s fun tr => (_ : OracleVerifier.Output T middle tr.path) × Wmid)
    (ε : ℝ≥0∞) (next : (p : Path s) → Provers (rest p) Wmid Wfin)
    (hstage : ∀ (init : ProbComp σ) (challenges : QueryImpl (challengeSpec oracleSig s) ProbComp),
      (stage V P).completeness init impl challenges (PromiseRelation.ofRel rel)
        (fun p => (next p).input) (fun _ o => o.1) (fun obs _ _ => obs.2.1.2) (fun _ w => w) ε)
    (hnext : ∀ p, (next p).Complete impl) :
    (Provers.cons (V := V) (draw := draw) rel P ε next).Complete impl := by
  rw [Complete]
  exact ⟨hstage, hnext⟩

/-- **The decision order does not matter at any boundary**: for the ambient implementation
`impl`, every start state and every challenge sampler, the composed run of the first stage and
the rest has the distribution of the run that takes the first stage's decision at the boundary.
This is the hypothesis `hreorder` of `OracleReduction.append_completeness`, at every boundary. -/
def Reorders (impl : QueryImpl ambient (StateT σ ProbComp)) :
    {S : Type} → {B : OracleBundle} → {c : StageChain ambient S B} → {Win Wfin : Type} →
    Provers c Win Wfin → c.Compatibility → Prop
  | _, _, _, _, _, .nil _, _ => True
  | _, _, .cons s V _ rest, Win, _, .cons rel P _ next, e =>
    (∀ (init : ProbComp σ)
      (challenges : QueryImpl
        (challengeSpec oracleSig (s.append fun p => (rest p).protocol)) ProbComp)
      (stmt : _) (w : Win), rel stmt w →
      experiment init impl challenges
          (((stage V P).append (fun p => (next p).reduction (e.1 p)) e.2).runOutcome
            stmt.1 stmt.2 w) =ᵈ
        experiment init impl challenges
          ((stage V P).appendBoundaryRun (fun p => (next p).reduction (e.1 p)) stmt.1 stmt.2
            w)) ∧
    ∀ p, (next p).Reorders impl (e.1 p)

/-- The chain of no stages runs to one outcome: the verifier accepts the input claim and the
prover hands over the input claim with the input witness. -/
theorem nil_runOutcome {S : Type} {B : OracleBundle} {W : Type} (rel : S × B.Data → W → Prop)
    (stmt : S) (data : B.Data) (w : W) :
    ((Provers.nil (ambient := ambient) rel).reduction ⟨⟩).runOutcome stmt data w =
      pure ⟨⟨⟩, ⟨(stmt, data), w⟩, some (stmt, data)⟩ := by
  rw [OracleReduction.runOutcome, OracleVerifier.run_eq]
  simp only [TwoParty.Lens.run, Prover.simulate, reduction, prover, StageChain.protocol]
  erw [Interaction.TwoParty.Lens.runWith_pure (m := OracleComp
    (ambient + challengeSpec oracleSig (StageChain.nil (ambient := ambient) (S := S) B).protocol))]
  rfl

/-- The chain of no stages is complete with error `0`: it accepts its input claim, and the prover
hands over the input witness. -/
theorem nil_completeness {S : Type} {B : OracleBundle} {W : Type} (rel : S × B.Data → W → Prop)
    (impl : QueryImpl ambient (StateT σ ProbComp)) (init : ProbComp σ)
    (challenges : QueryImpl (challengeSpec oracleSig (StageChain.nil (ambient := ambient)
      (S := S) B).protocol) ProbComp) :
    ((Provers.nil (ambient := ambient) rel).reduction ⟨⟩).completeness init impl challenges
      (Provers.nil (ambient := ambient) rel).input (Provers.nil (ambient := ambient) rel).output
      (Provers.nil (ambient := ambient) rel).readStatement
      (Provers.nil (ambient := ambient) rel).readWitness (fun _ w => w) 0 := by
  let : MeasurableSpace (Outcome oracleSig (StageChain.nil (ambient := ambient) (S := S) B).protocol
    (Provers.nil (ambient := ambient) rel).Out
    (OracleVerifier.Output (StageChain.nil (ambient := ambient) (S := S) B).Out
      (StageChain.nil (ambient := ambient) (S := S) B).outputs)) := ⊤
  refine ⟨MeasurableSpace.measurableSet_top, fun stmt w hrel => ?_⟩
  change 1 - 0 ≤ 𝒟[experiment init impl challenges
    (((Provers.nil (ambient := ambient) rel).reduction ⟨⟩).runOutcome stmt.1 stmt.2 w)] _
  rw [nil_runOutcome rel stmt.1 stmt.2 w]
  rw [← prEvent_eq_evalDist_of_discrete, prEvent_eq_one_of_forall_mem_support]
  · simp
  · intro obs hobs
    have hobs := support_experiment_subset _ _ _ _ hobs
    simp only [support_pure, Set.mem_singleton_iff] at hobs
    subst hobs
    exact ⟨(stmt.1, stmt.2), rfl, rfl, hrel⟩

/-- **Chain completeness.** If every stage is complete and the decision order does not matter at
any boundary, the chain reduction is complete from the chain's first relation to its final
relation, with error `Ps.error`. -/
theorem completeness (impl : QueryImpl ambient (StateT σ ProbComp)) {S : Type} {B : OracleBundle}
    {c : StageChain ambient S B} {Win Wfin : Type} (Ps : Provers c Win Wfin) :
    ∀ (e : c.Compatibility), Ps.Complete impl → Ps.Reorders impl e →
    ∀ (init : ProbComp σ) (challenges : QueryImpl (challengeSpec oracleSig c.protocol) ProbComp),
      (Ps.reduction e).completeness init impl challenges Ps.input Ps.output Ps.readStatement
        Ps.readWitness (fun _ w => w) Ps.error := by
  induction Ps with
  | nil rel =>
    intro _ _ _ init challenges
    exact nil_completeness rel impl init challenges
  | @cons S B s T middle V draw rest Win Wmid Wfin rel P ε next ih =>
    intro e hc hr init challenges
    rw [Complete] at hc
    rw [Reorders] at hr
    have h := OracleReduction.append_completeness (stage V P)
      (fun p => (next p).reduction (e.1 p))
      e.2 init impl challenges (PromiseRelation.ofRel rel) (fun p => (next p).input)
      (fun p => (next p).output) (fun obs _ _ => obs.2.1.2) (fun p => (next p).readStatement)
      (fun p => (next p).readWitness) (fun _ w => w) (fun _ _ w => w)
      (ε₁ := ε) (ε₂ := ⨆ p, (next p).error) ?hreorder (fun _ _ _ _ => rfl)
      ?h1 ?h2
    case hreorder => exact hr.1 init challenges
    case h1 => exact hc.1 init _
    case h2 =>
      exact fun p state => OracleReduction.completeness_mono
        (ih p (e.1 p) (hc.2 p) (hr.2 p) (pure state) _) (le_iSup (fun p => (next p).error) p)
    exact h

/-! ### Discharging the order condition -/

/-- With an ambient implementation that keeps no state, the decision order does not matter at any
boundary. -/
theorem reorders_of_stateless (g : QueryImpl ambient ProbComp) {S : Type} {B : OracleBundle}
    {c : StageChain ambient S B} {Win Wfin : Type} (Ps : Provers c Win Wfin) :
    ∀ e : c.Compatibility, Ps.Reorders (g.liftTarget (StateT σ ProbComp)) e := by
  induction Ps with
  | nil rel => intro _; trivial
  | @cons S B s T middle V draw rest Win Wmid Wfin rel P ε next ih =>
    intro e
    rw [Reorders]
    refine ⟨fun init challenges stmt w _ => ?_, fun p => ih p (e.1 p)⟩
    have h := OracleReduction.appendBoundaryRun_evalDistEq_of_stateless (stage V P)
      (fun p => (next p).reduction (e.1 p)) e.2 stmt.1 stmt.2 w init g challenges
    exact h

/-- Every stage decision of the chain makes no ambient query: on every statement, path, view and
oracle data it is a pure result. -/
def _root_.Interactive.StageChain.PureDecisions :
    {S : Type} → {B : OracleBundle} → StageChain ambient S B → Prop
  | _, _, .nil _ => True
  | _, _, .cons _ V _ rest =>
    (∀ stmt p v d, ∃ r, V.decideWith stmt p v d = pure r) ∧ ∀ p, (rest p).PureDecisions

/-- When no stage decision makes an ambient query, the decision order does not matter at any
boundary, for every ambient implementation. -/
theorem reorders_of_pure (impl : QueryImpl ambient (StateT σ ProbComp)) {S : Type}
    {B : OracleBundle} {c : StageChain ambient S B} {Win Wfin : Type} (Ps : Provers c Win Wfin) :
    c.PureDecisions → ∀ e : c.Compatibility, Ps.Reorders impl e := by
  induction Ps with
  | nil rel => intro _ _; trivial
  | @cons S B s T middle V draw rest Win Wmid Wfin rel P ε next ih =>
    intro h e
    rw [StageChain.PureDecisions] at h
    rw [Reorders]
    refine ⟨fun init challenges stmt w _ => ?_, fun p => ih p (h.2 p) (e.1 p)⟩
    rw [OracleReduction.appendBoundaryRun_eq_of_pure (stage V P)
      (fun p => (next p).reduction (e.1 p)) e.2 stmt.1 stmt.2 w (h.1 stmt.1)]

/-- **Chain completeness with a stateless ambient implementation.** -/
theorem completeness_of_stateless (g : QueryImpl ambient ProbComp) {S : Type} {B : OracleBundle}
    {c : StageChain ambient S B} {Win Wfin : Type} (Ps : Provers c Win Wfin)
    (e : c.Compatibility) (hc : Ps.Complete (g.liftTarget (StateT σ ProbComp)))
    (init : ProbComp σ) (challenges : QueryImpl (challengeSpec oracleSig c.protocol) ProbComp) :
    (Ps.reduction e).completeness init (g.liftTarget (StateT σ ProbComp)) challenges Ps.input
      Ps.output Ps.readStatement Ps.readWitness (fun _ w => w) Ps.error :=
  completeness _ Ps e hc (reorders_of_stateless g Ps e) init challenges

/-- **Chain completeness when no stage decision makes an ambient query.** -/
theorem completeness_of_pure (impl : QueryImpl ambient (StateT σ ProbComp)) {S : Type}
    {B : OracleBundle} {c : StageChain ambient S B} {Win Wfin : Type} (Ps : Provers c Win Wfin)
    (e : c.Compatibility) (hpure : c.PureDecisions) (hc : Ps.Complete impl)
    (init : ProbComp σ) (challenges : QueryImpl (challengeSpec oracleSig c.protocol) ProbComp) :
    (Ps.reduction e).completeness init impl challenges Ps.input Ps.output Ps.readStatement
      Ps.readWitness (fun _ w => w) Ps.error :=
  completeness impl Ps e hc (reorders_of_pure impl Ps hpure e) init challenges

/-! ### Provers for iterated chains -/

/-- Provers for `StageChain.Composed.iterate n seg tail`. The segment provers `segP i` extend
provers of a chain `t` to provers of `seg i t`, with witnesses of type `W i.castSucc` before
segment `i` and `W i.succ` after it. -/
def iterate : (n : ℕ) → {S : Fin (n + 1) → Type} → {B : Fin (n + 1) → OracleBundle} →
    {W : Fin (n + 1) → Type} → {Wfin : Type} →
    (seg : (i : Fin n) → StageChain.Composed ambient (S i.succ) (B i.succ) →
      StageChain.Composed ambient (S i.castSucc) (B i.castSucc)) →
    (segP : (i : Fin n) → (t : StageChain.Composed ambient (S i.succ) (B i.succ)) →
      Provers t.chain (W i.succ) Wfin → Provers (seg i t).chain (W i.castSucc) Wfin) →
    (tail : StageChain.Composed ambient (S (Fin.last n)) (B (Fin.last n))) →
    Provers tail.chain (W (Fin.last n)) Wfin →
    Provers (StageChain.Composed.iterate n seg tail).chain (W 0) Wfin
  | 0, _, _, _, _, _, _, _, tailP => tailP
  | n + 1, S, B, W, _, seg, segP, tail, tailP =>
    segP 0 _ (iterate n (S := S ∘ Fin.succ) (B := B ∘ Fin.succ) (W := W ∘ Fin.succ)
      (fun i => seg i.succ) (fun i => segP i.succ) tail tailP)

/-- **Induction over iterated provers.** A property `P i t Pt` of provers `Pt` for a chain `t`
at boundary `i` holds of the iterated provers if it holds of the tail provers and every segment
prover keeps it. -/
theorem iterate_induction :
    (n : ℕ) → {S : Fin (n + 1) → Type} → {B : Fin (n + 1) → OracleBundle} →
    {W : Fin (n + 1) → Type} → {Wfin : Type} →
    (seg : (i : Fin n) → StageChain.Composed ambient (S i.succ) (B i.succ) →
      StageChain.Composed ambient (S i.castSucc) (B i.castSucc)) →
    (segP : (i : Fin n) → (t : StageChain.Composed ambient (S i.succ) (B i.succ)) →
      Provers t.chain (W i.succ) Wfin → Provers (seg i t).chain (W i.castSucc) Wfin) →
    (P : (i : Fin (n + 1)) → (t : StageChain.Composed ambient (S i) (B i)) →
      Provers t.chain (W i) Wfin → Prop) →
    (∀ i t (Pt : Provers t.chain (W i.succ) Wfin), P i.succ t Pt →
      P i.castSucc (seg i t) (segP i t Pt)) →
    (tail : StageChain.Composed ambient (S (Fin.last n)) (B (Fin.last n))) →
    (tailP : Provers tail.chain (W (Fin.last n)) Wfin) → P (Fin.last n) tail tailP →
    P 0 (StageChain.Composed.iterate n seg tail) (iterate n seg segP tail tailP)
  | 0, _, _, _, _, _, _, _, _, _, _, htail => htail
  | n + 1, S, B, W, _, seg, segP, P, hseg, tail, tailP, htail =>
    hseg 0 _ _ (iterate_induction n (S := S ∘ Fin.succ) (B := B ∘ Fin.succ)
      (W := W ∘ Fin.succ) (fun i => seg i.succ) (fun i => segP i.succ) (fun i => P i.succ)
      (fun i t Pt => hseg i.succ t Pt) tail tailP htail)

end StageChain.Provers

end Interactive
