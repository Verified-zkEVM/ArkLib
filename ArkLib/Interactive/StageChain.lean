/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import ArkLib.Interactive.Oracle.Reassociation
public import VCVio.OracleComp.EvalDist

/-!
# Finite heterogeneous stage composition

A finite chain of passive oracle verifiers composes into one passive oracle verifier through
right-associated `OracleVerifier.append`: the first stage is appended to the composed rest.
The first stage has a fixed protocol. The path of the stages before a later stage selects it.
That path records the prover's public messages and nothing else, so only those messages directly
select a later stage. Challenges, oracle messages and earlier verdicts do not select it directly.
A prover can choose its messages after seeing a challenge, so a challenge can still affect the
choice of a later stage through the prover. The statement types and oracle bundles at the stage
boundaries may all differ, and may depend on the same paths.

The structural restrictions on a stage are these: every bundle query happens in the final decision,
and each challenge comes from a draw program indexed by the challenge node,
`(c : ChallengeNode oracleRoles protocol) → OracleComp ambient _`. A draw program reads neither the
input oracles nor the oracle messages. The types do not make the challenges public-coin. A draw
runs in `OracleComp ambient`, the interface the prover also uses, so under a stateful
interpretation of `ambient` a draw can return a value that the prover wrote. A client that needs
public-coin challenges, for example uniformly random verifier messages, states that as a separate
condition on the draws and on the interpretation of `ambient`.

The composed execution runs the interactions of all stages, then folds the decisions. Each
stage's decision receives the statement that the previous decision accepted, and a rejection makes
the composite reject. A rejecting decision does not skip any interaction. `StageChain.run` is the
core run `OracleVerifier.run` of the composed verifier, with the challenge queries answered by the
stages' draws. `StageChain.run_cons` states that it is the run of the binary append of the first
stage and the composed rest. `OracleVerifier.run_append` splits that run into the two interactions
and the two decisions.
`StageChain.then` concatenates two chains. `StageChain.decideOn_then` and
`StageChain.outputOn_then` split a chain at any stage: on every run, the composed verifier of a
concatenation decides and exports output data as the append of the composed verifiers of its two
parts.

A chain is given in two parts. `StageChain` is the plan: the protocols, verifiers and draws of the
stages. `StageChain.Compatibility` is the evidence: at every boundary, an
`OracleVerifier.OutputCompatibility` certificate between the stage's verifier and the composed
verifier of the stages after it. `StageChain.verifier` builds the composed verifier from both, by
recursion on the plan. The certificates are general, so output maps may read the input statement.
`OutputCompatibility.ofStatement` gives a certificate from a function of the input statement, the
composed path and the view that every accepted intermediate statement equals.
`StageChain.StatementFree` is the special case in which no output map reads its input statement.
`StageChain.compose` computes the evidence from the plan instead of storing it in the plan's
constructors. The inductive type then does not refer to the verifier computed from it.

Every oracle bundle of a chain has its queries, responses and data in `Type`.

The invariant lemmas `StageChain.decideWith_accepts_of_deterministic`,
`StageChain.decideWith_accepts_of_onSupport` and `StageChain.decideWith_accepts_of_almostSurely`
derive a property of the composed decision from one hypothesis per stage boundary. They concern the
fold of the decisions after all interactions. The almost-sure lemma reads probabilities from the
`OracleSpec.AnswerMeasure` instance on `ambient`, which is a chosen measure on the ambient answers.
-/

@[expose] public section

namespace Interactive

open Interaction

open PFunctor FreeM Interaction.TwoParty.Lens OracleComp Oracle

namespace OracleVerifier

section Adapters

variable {ι : Type} {ambient : OracleSpec ι} {protocol : OracleProtocol} {StmtIn : Type}
  {StmtOut : Path protocol → Type} {inputOracles inputOracles' : OracleBundle}
  {outputOracles : Path protocol → OracleBundle}
  {outputOracles' : Path protocol → OracleBundle}

/-- Read the inputs through an oracle map from other inputs. The decision routes its input queries
through the map, and the output map reads the mapped input data. -/
def comapInputs (V : OracleVerifier ambient protocol StmtIn StmtOut inputOracles outputOracles)
    (r : OracleMap inputOracles' inputOracles) :
    OracleVerifier ambient protocol StmtIn StmtOut inputOracles' outputOracles where
  decide stmt path' v := OptionT.mk
    (simulateQ ((r.par (OracleMap.id _)).withAmbient ambient) (V.decide stmt path' v).run)
  outputMap stmt path' v := (V.outputMap stmt path' v).comp (r.par (OracleMap.id _))

/-- Export the outputs through an oracle map at every path. The decision is unchanged. -/
def mapOutputs (V : OracleVerifier ambient protocol StmtIn StmtOut inputOracles outputOracles)
    (r : (path : Path protocol) → OracleMap (outputOracles path) (outputOracles' path)) :
    OracleVerifier ambient protocol StmtIn StmtOut inputOracles outputOracles' where
  decide := V.decide
  outputMap stmt path v := (r path).comp (V.outputMap stmt path v)

/-- Reading the inputs through an oracle map decides as the original verifier on the mapped data.
-/
theorem comapInputs_decideWith (V : OracleVerifier ambient protocol StmtIn StmtOut inputOracles
    outputOracles)
    (r : OracleMap inputOracles' inputOracles) (stmt : StmtIn)
    (path : Path protocol) (v : View protocol path) (data : (pathBundle inputOracles' protocol
      path).Data) :
    (V.comapInputs r).decideWith stmt path v data = V.decideWith stmt path v (r.f data.1, data.2) :=
  OracleMap.simulate_withAmbient (r.par (OracleMap.id _)) data _

/-- Reading the inputs through an oracle map exports the original output data of the mapped data.
-/
theorem comapInputs_outputData (V : OracleVerifier ambient protocol StmtIn StmtOut inputOracles
    outputOracles)
    (r : OracleMap inputOracles' inputOracles) (stmt : StmtIn)
    (path : Path protocol) (v : View protocol path) (data : (pathBundle inputOracles' protocol
      path).Data) :
    ((V.comapInputs r).outputMap stmt path v).f data =
      (V.outputMap stmt path v).f (r.f data.1, data.2) := rfl

/-- Exporting the outputs through oracle maps keeps the decision. -/
theorem mapOutputs_decideWith (V : OracleVerifier ambient protocol StmtIn StmtOut inputOracles
    outputOracles)
    (r : (path : Path protocol) → OracleMap (outputOracles path) (outputOracles' path)) :
    (V.mapOutputs r).decideWith = V.decideWith := rfl

/-- Exporting the outputs through oracle maps applies them to the original output data. -/
theorem mapOutputs_outputData (V : OracleVerifier ambient protocol StmtIn StmtOut inputOracles
    outputOracles)
    (r : (path : Path protocol) → OracleMap (outputOracles path) (outputOracles' path))
      (stmt : StmtIn) (path : Path protocol) (v : View protocol path)
    (data : (pathBundle inputOracles protocol path).Data) :
    ((V.mapOutputs r).outputMap stmt path v).f data = (r path).f ((V.outputMap stmt path v).f
      data) :=
  rfl

end Adapters

/-- Reading the inputs through an oracle map runs as the original verifier on the mapped input
data. The equality holds after the decision's bundle queries are answered from the supplied data.
It does not count the source queries that the map issues for each routed query; a bound on those
is a separate statement. -/
theorem comapInputs_run {ι : Type} {ambient : OracleSpec ι} {protocol : OracleProtocol}
    {StmtIn : Type} {StmtOut : Path protocol → Type} {inputOracles inputOracles' : OracleBundle}
    {outputOracles : Path protocol → OracleBundle}
    {ProverOut : Generic.Transcript oracleRoles protocol → Type}
    (V : OracleVerifier ambient protocol StmtIn StmtOut inputOracles outputOracles)
    (r : OracleMap inputOracles' inputOracles) (stmt : StmtIn)
    (data : inputOracles'.Data) (prover : Generic.Prover oracleRoles ambient protocol ProverOut) :
    (V.comapInputs r).run stmt data prover = V.run stmt (r.f data) prover := by
  rw [OracleVerifier.run_eq, OracleVerifier.run_eq]
  refine _root_.bind_congr fun z => ?_
  obtain ⟨tr, out, _⟩ := z
  change (simulateQ _ (OptionT.mk (simulateQ ((r.par (OracleMap.id _)).withAmbient ambient)
    (V.decide stmt _ _).run)).run >>= _) = _
  rw [OptionT.run_mk, OracleMap.simulate_withAmbient_addLift]
  rfl

variable {ι : Type} {ambient : OracleSpec ι}
  {inputOracles : OracleBundle}
  {protocol₁ : OracleProtocol} {protocol₂ : Path protocol₁ → OracleProtocol} {StmtIn : Type}
  {StmtOut : Path protocol₁ → Type} {U : (path : Path protocol₁) → Path (protocol₂ path) → Type}
  {middle : Path protocol₁ → OracleBundle}
  {outputOracles : (path₁ : Path protocol₁) → Path (protocol₂ path₁) → OracleBundle}

/-- The output map of an appended verifier whose component output maps do not read their input
statements. The prefix map routes the inputs, and the suffix map reads the routed inputs and the
suffix messages. -/
def appendOutputMap
    (map₁ : (path : Path protocol₁) → View protocol₁ path →
      OracleMap (pathBundle inputOracles protocol₁ path) (middle path))
    (map₂ : (path₁ : Path protocol₁) → (path₂ : Path (protocol₂ path₁)) → View (protocol₂ path₁)
      path₂ →
      OracleMap (pathBundle (middle path₁) (protocol₂ path₁) path₂) (outputOracles path₁ path₂))
    (path : Path (protocol₁.append protocol₂)) (v : View (protocol₁.append protocol₂) path) :
    OracleMap (pathBundle inputOracles (protocol₁.append protocol₂) path) (splitOutputs
      outputOracles path) :=
  (map₂ (Path.split protocol₁ protocol₂ path).1 (Path.split protocol₁ protocol₂ path).2
    (View.split protocol₁ protocol₂ path v).2).comp
    (((map₁ (Path.split protocol₁ protocol₂ path).1 (View.split protocol₁ protocol₂ path v).1).par
      (OracleMap.id (oracleMessageBundle _ (Path.split protocol₁ protocol₂ path).2))).comp
      (splitPathBundle (inputOracles := inputOracles) path))

/-- Compatibility when neither output map reads its input statement. The composite output map is
`appendOutputMap`, so it reads neither the input statement nor the intermediate one. -/
def OutputCompatibility.ofStatementFree (V₁ : OracleVerifier ambient protocol₁ StmtIn StmtOut
    inputOracles middle)
    (V₂ : (path : Path protocol₁) → OracleVerifier ambient (protocol₂ path) (StmtOut path) (U path)
      (middle path) (outputOracles path))
    (map₁ : (path : Path protocol₁) → View protocol₁ path →
      OracleMap (pathBundle inputOracles protocol₁ path) (middle path))
    (h₁ : ∀ stmt, V₁.outputMap stmt = map₁)
    (map₂ : (path₁ : Path protocol₁) → (path₂ : Path (protocol₂ path₁)) → View (protocol₂ path₁)
      path₂ →
      OracleMap (pathBundle (middle path₁) (protocol₂ path₁) path₂) (outputOracles path₁ path₂))
    (h₂ : ∀ path₁ mid, (V₂ path₁).outputMap mid = map₂ path₁) :
    OutputCompatibility V₁ V₂ where
  outputMap _ := appendOutputMap map₁ map₂
  agrees stmt path v data mid _ := by
    simp only [appendOutputMap, suffixRoute, h₁, h₂]
    rfl

section DecisionLemmas

variable (V₁ : OracleVerifier ambient protocol₁ StmtIn StmtOut inputOracles middle)
  (V₂ : (path : Path protocol₁) → OracleVerifier ambient (protocol₂ path) (StmtOut path) (U path)
    (middle path) (outputOracles path))
  (compatible : OutputCompatibility V₁ V₂) (stmt : StmtIn) (path : Path (protocol₁.append
    protocol₂))
  (v : View (protocol₁.append protocol₂) path) (data : (pathBundle inputOracles (protocol₁.append
    protocol₂) path).Data)

/-- A rejecting prefix decision makes the appended decision reject. Both interactions have run
before either decision; only the suffix decision is skipped. -/
theorem append_decideWith_of_reject
    (h : V₁.decideWith stmt (Path.split protocol₁ protocol₂ path).1 (View.split protocol₁ protocol₂
      path v).1
      ((prefixRoute (inputOracles := inputOracles) path).f data) = pure none) :
    (V₁.append V₂ compatible).decideWith stmt path v data = pure none := by
  rw [append_decideWith, h, LawfulMonad.pure_bind]

/-- A deterministic acceptance propagates: if the prefix decision accepts `mid` and the suffix
decision accepts `out` from `mid`, the appended decision accepts `out`. -/
theorem append_decideWith_of_accept (mid : StmtOut (Path.split protocol₁ protocol₂ path).1)
    (out : U (Path.split protocol₁ protocol₂ path).1 (Path.split protocol₁ protocol₂ path).2)
    (h : V₁.decideWith stmt (Path.split protocol₁ protocol₂ path).1 (View.split protocol₁ protocol₂
      path v).1
      ((prefixRoute (inputOracles := inputOracles) path).f data) = pure (some mid))
    (hrest : (V₂ (Path.split protocol₁ protocol₂ path).1).decideWith mid (Path.split protocol₁
      protocol₂ path).2
      (View.split protocol₁ protocol₂ path v).2 ((suffixRoute V₁ stmt path v).f data) = pure
        (some out)) :
    (V₁.append V₂ compatible).decideWith stmt path v data = pure (some out) := by
  rw [append_decideWith, h, LawfulMonad.pure_bind]
  exact hrest

/-- An invariant propagates over the support. Suppose every possible prefix result is an accepted
statement satisfying `Mid`, and every possible suffix result from such a statement is an accepted
statement satisfying `Post`. Then so is every possible result of the appended decision. -/
theorem append_decideWith_accepts_of_onSupport (Mid : StmtOut (Path.split protocol₁ protocol₂
    path).1 → Prop)
    (Post : U (Path.split protocol₁ protocol₂ path).1 (Path.split protocol₁ protocol₂ path).2 →
      Prop)
    (h : ∀ r ∈ support (V₁.decideWith stmt (Path.split protocol₁ protocol₂ path).1
      (View.split protocol₁ protocol₂ path v).1
      ((prefixRoute (inputOracles := inputOracles) path).f data)), ∃ mid, r = some mid ∧ Mid mid)
    (hrest : ∀ mid, Mid mid →
      ∀ r ∈ support ((V₂ (Path.split protocol₁ protocol₂ path).1).decideWith mid
        (Path.split protocol₁ protocol₂ path).2
        (View.split protocol₁ protocol₂ path v).2 ((suffixRoute V₁ stmt path v).f data)),
        ∃ out, r = some out ∧ Post out) :
    ∀ r ∈ support ((V₁.append V₂ compatible).decideWith stmt path v data),
      ∃ out, r = some out ∧ Post out := by
  intro r hr
  rw [append_decideWith] at hr
  simp only [mem_support_bind_iff] at hr
  obtain ⟨first, hfirst, hr⟩ := hr
  obtain ⟨mid, rfl, hmid⟩ := h first hfirst
  exact hrest mid hmid r hr

/-- An invariant propagates almost surely. The prefix decision accepts with `Mid` almost surely.
From every statement satisfying `Mid`, the suffix decision accepts with `Post` almost surely.
Then the appended decision accepts with `Post` almost surely. The ambient oracles carry an answer
measure, and both statement spaces are measurable and discrete. -/
theorem append_decideWith_accepts_of_almostSurely [ambient.AnswerMeasure]
    [MeasurableSpace (StmtOut (Path.split protocol₁ protocol₂ path).1)]
    [DiscreteMeasurableSpace (StmtOut (Path.split protocol₁ protocol₂ path).1)]
    [MeasurableSpace (U (Path.split protocol₁ protocol₂ path).1 (Path.split protocol₁ protocol₂
      path).2)]
    [DiscreteMeasurableSpace (U (Path.split protocol₁ protocol₂ path).1 (Path.split protocol₁
      protocol₂ path).2)]
    (Mid : StmtOut (Path.split protocol₁ protocol₂ path).1 → Prop)
    (Post : U (Path.split protocol₁ protocol₂ path).1 (Path.split protocol₁ protocol₂ path).2 →
      Prop)
    (h : 𝒟[V₁.decideWith stmt (Path.split protocol₁ protocol₂ path).1 (View.split protocol₁
      protocol₂ path v).1
      ((prefixRoute (inputOracles := inputOracles) path).f data)] {r | ∃ mid, r = some mid ∧ Mid
        mid} = 1)
    (hrest : ∀ mid, Mid mid →
      𝒟[(V₂ (Path.split protocol₁ protocol₂ path).1).decideWith mid (Path.split protocol₁ protocol₂
        path).2
        (View.split protocol₁ protocol₂ path v).2 ((suffixRoute V₁ stmt path v).f data)]
        {r | ∃ out, r = some out ∧ Post out} = 1) :
    𝒟[(V₁.append V₂ compatible).decideWith stmt path v data]
      {r | ∃ out, r = some out ∧ Post out} = 1 := by
  rw [append_decideWith]
  refine OracleComp.evalDist_bind_apply_eq_one_of_ae _ _ MeasurableSet.of_discrete ?_
  filter_upwards [(MeasureTheory.ae_iff_prob_eq_one Measurable.of_discrete).mpr h] with r hr
  obtain ⟨mid, rfl, hmid⟩ := hr
  exact hrest mid hmid

end DecisionLemmas

end OracleVerifier

/-! ## Chains of stages -/

/-- The plan of a finite chain of passive oracle verifiers from the input statement type `StmtIn`
and the input oracle bundle `inputOracles`.

`nil` is the empty chain. `cons protocol V draw rest` runs the protocol `protocol`, whose
challenges are answered by `draw`, and then, at each path `path` of `protocol`, the chain
`rest path`. The verifier `V` accepts a statement of type `StmtOut path` with the oracle bundle
`middle path`, which are the inputs of `rest path`. The draw is any program over `ambient` indexed
by the challenge node. Public-coin sampling is not part of this type; a client that needs it states
it separately. Statement types lie in `Type`, and every oracle bundle of the chain has its queries
in `Type`. `StageChain.Compatibility` gives the evidence that composes the verifiers. -/
inductive StageChain {ι : Type} (ambient : OracleSpec ι) :
    (StmtIn : Type) → OracleBundle → Type 1 where
  /-- No stages. -/
  | nil {StmtIn : Type} (inputOracles : OracleBundle) :
      StageChain ambient StmtIn inputOracles
  /-- A first stage, then the remaining stages selected by its path. -/
  | cons {StmtIn : Type} {inputOracles : OracleBundle}
      (protocol : OracleProtocol) {StmtOut : Path protocol → Type} {middle : Path protocol →
        OracleBundle}
      (verifier : OracleVerifier ambient protocol StmtIn StmtOut inputOracles middle)
      (draw : (c : ChallengeNode oracleRoles protocol) → OracleComp ambient (challengeSpec
        oracleRoles protocol
        c))
      (rest : (path : Path protocol) → StageChain ambient (StmtOut path) (middle path)) :
      StageChain ambient StmtIn inputOracles

namespace StageChain

variable {ι : Type} {ambient : OracleSpec ι}

/-- The composed protocol: the first stage's protocol, followed at each of its paths by the
composed protocol of the remaining stages. -/
def protocol {StmtIn : Type} {inputOracles : OracleBundle} :
    StageChain ambient StmtIn inputOracles → OracleProtocol
  | .nil _ => .pure ⟨⟩
  | .cons protocol' _ _ rest => protocol'.append fun path' => (rest path').protocol

/-- The composed output statement type at a path. It is the input statement type for no stages,
and otherwise the output of the remaining stages at the split path. -/
def Out {StmtIn : Type} {inputOracles : OracleBundle} :
    (c : StageChain ambient StmtIn inputOracles) → Path c.protocol → Type
  | .nil _, _ => StmtIn
  | .cons _ _ _ rest, path' =>
    splitFamily (protocol₂ := fun path' => (rest path').protocol) (fun path₁ => (rest path₁).Out)
      path'

/-- The composed output oracle bundle at a path. It is the inputs for no stages, and otherwise the
output bundle of the remaining stages at the split path. -/
def outputs {StmtIn : Type} {inputOracles : OracleBundle} :
    (c : StageChain ambient StmtIn inputOracles) → Path c.protocol → OracleBundle
  | .nil inputOracles, _ => inputOracles
  | .cons protocol _ _ rest, path =>
    (rest (Path.split protocol (fun path => (rest path).protocol) path).1).outputs
      (Path.split protocol (fun path => (rest path).protocol) path).2

/-- The verifier of no stages: it accepts the input statement and exports the inputs. -/
def nilVerifier {StmtIn : Type} (inputOracles : OracleBundle) :
    OracleVerifier ambient (nil (ambient := ambient) (StmtIn := StmtIn) inputOracles).protocol
      StmtIn
      (nil (ambient := ambient) (StmtIn := StmtIn) inputOracles).Out inputOracles
      (nil (ambient := ambient) (StmtIn := StmtIn) inputOracles).outputs where
  decide stmt _ _ := pure stmt
  outputMap _ _ _ := OracleMap.fst _ _

/-- The evidence type of a chain together with the composed verifier it determines. For no stages
there is no evidence. For a first stage, the evidence has two parts: evidence for the remaining
stages at each path, and a compatibility certificate between the first stage's verifier and the
composed verifiers of the rest. The composed verifier is their binary append. -/
def compose {StmtIn : Type} {inputOracles : OracleBundle} :
    (c : StageChain ambient StmtIn inputOracles) →
      (E : Type 1) × (E → OracleVerifier ambient c.protocol StmtIn c.Out inputOracles c.outputs)
  | .nil inputOracles => ⟨PUnit, fun _ => nilVerifier inputOracles⟩
  | .cons _ V _ rest =>
    ⟨(e : ∀ path, (rest path).compose.1) ×
        OracleVerifier.OutputCompatibility V fun path => (rest path).compose.2 (e path),
      fun e => V.append (protocol₂ := fun path => (rest path).protocol)
        (fun path => (rest path).compose.2 (e.1 path)) e.2⟩

/-- The evidence that composes a chain: an output compatibility certificate at every stage
boundary. -/
abbrev Compatibility {StmtIn : Type} {inputOracles : OracleBundle} (c : StageChain ambient StmtIn
    inputOracles) :
    Type 1 :=
  c.compose.1

/-- The composed passive oracle verifier of a chain with its compatibility evidence. -/
def verifier {StmtIn : Type} {inputOracles : OracleBundle}
    (c : StageChain ambient StmtIn inputOracles) (e : c.Compatibility) :
    OracleVerifier ambient c.protocol StmtIn c.Out inputOracles c.outputs :=
  c.compose.2 e

/-- The composed challenge implementation, which combines the stages' draws along the path of the
earlier stages. -/
def draw {StmtIn : Type} {inputOracles : OracleBundle} :
    (c : StageChain ambient StmtIn inputOracles) → (ch : ChallengeNode oracleRoles c.protocol) →
      OracleComp ambient (challengeSpec oracleRoles c.protocol ch)
  | .nil _, ch => ch.val.elim
  | .cons protocol _ draw₁ rest, ch =>
    combineDraw oracleRoles protocol (fun path => (rest path).protocol) draw₁ (fun path =>
      (rest path).draw) ch

/-- The composed challenge queries answered by the stages' draws; shared queries stay shared. -/
def challengeImpl {StmtIn : Type} {inputOracles : OracleBundle}
    (c : StageChain ambient StmtIn inputOracles) :
    QueryImpl (ambient + challengeSpec oracleRoles c.protocol) (OracleComp ambient) :=
  QueryImpl.id' ambient + QueryImpl.mk c.draw

/-- Run every stage's interaction against a prover of the composed protocol, then fold the
decisions. The verdict is the composed accepted statement with the composed output data, or
`none` if a decision rejects. -/
def run {StmtIn : Type} {inputOracles : OracleBundle}
    (c : StageChain ambient StmtIn inputOracles) (e : c.Compatibility) (stmt : StmtIn)
      (data : inputOracles.Data)
    {ProverOut : Generic.Transcript oracleRoles c.protocol → Type}
    (prover : Generic.Prover oracleRoles ambient c.protocol ProverOut) :
    OracleComp ambient
      (Outcome oracleRoles c.protocol ProverOut (OracleVerifier.Output c.Out c.outputs)) :=
  simulateQ c.challengeImpl ((c.verifier e).run stmt data prover)

/-! ## Statement-free output maps -/

/-- Output maps that do not read the input statement, for every stage of a chain. At a first
stage, this is a map with the equation that the stage's output map is that map at every
statement, together with such maps for the remaining stages at each path. -/
def StatementFree {StmtIn : Type} {inputOracles : OracleBundle} : StageChain ambient StmtIn
    inputOracles → Type
  | .nil _ => PUnit
  | @StageChain.cons _ _ _ inputOracles protocol _ middle V _ rest =>
    (map : (path : Path protocol) → View protocol path →
        OracleMap (pathBundle inputOracles protocol path) (middle path)) ×'
      (∀ stmt, V.outputMap stmt = map) ×' ∀ path, (rest path).StatementFree

/-- The composed output map of statement-free stage maps. For no stages it forwards the inputs;
otherwise it is `appendOutputMap` of the first stage's map and the composed map of the rest. -/
def StatementFree.map {StmtIn : Type} {inputOracles : OracleBundle} :
    (c : StageChain ambient StmtIn inputOracles) → c.StatementFree → (path : Path c.protocol) →
      View c.protocol path →
        OracleMap (pathBundle inputOracles c.protocol path) (c.outputs path)
  | .nil _, _, _, _ => OracleMap.fst _ _
  | .cons _ _ _ rest, m, path, v =>
    OracleVerifier.appendOutputMap (protocol₂ := fun path => (rest path).protocol) m.1
      (fun path₁ => StatementFree.map (rest path₁) (m.2.2 path₁)) path v

/-- The compatibility evidence of statement-free stage maps, with the equation that the composed
verifier's output map is `StatementFree.map` at every statement. -/
def StatementFree.certify {StmtIn : Type} {inputOracles : OracleBundle} :
    (c : StageChain ambient StmtIn inputOracles) → (m : c.StatementFree) →
      {e : c.Compatibility // ∀ stmt, (c.verifier e).outputMap stmt = StatementFree.map c m}
  | .nil _, _ => ⟨⟨⟩, fun _ => rfl⟩
  | .cons _ V _ rest, m =>
    ⟨⟨fun path => (certify (rest path) (m.2.2 path)).1,
      OracleVerifier.OutputCompatibility.ofStatementFree V _ m.1 m.2.1
        (fun path => StatementFree.map (rest path) (m.2.2 path))
        fun path => (certify (rest path) (m.2.2 path)).2⟩, fun _ => rfl⟩

/-- The compatibility evidence of statement-free stage maps. -/
abbrev StatementFree.compatibility {StmtIn : Type} {inputOracles : OracleBundle}
    {c : StageChain ambient StmtIn inputOracles} (m : c.StatementFree) :
    c.Compatibility :=
  (StatementFree.certify c m).1

/-- With statement-free stage maps, the composed output map does not read the input statement. -/
theorem StatementFree.outputMap_eq {StmtIn : Type} {inputOracles : OracleBundle}
    {c : StageChain ambient StmtIn inputOracles} (m : c.StatementFree)
    (stmt : StmtIn) : (c.verifier m.compatibility).outputMap stmt = StatementFree.map c m :=
  (StatementFree.certify c m).2 stmt

section CompositionLemmas

variable {StmtIn : Type} {inputOracles : OracleBundle}
  (protocol' : OracleProtocol) {StmtOut : Path protocol' → Type} {middle : Path protocol' →
    OracleBundle}
  (V : OracleVerifier ambient protocol' StmtIn StmtOut inputOracles middle)
  (draw₁ : (c : ChallengeNode oracleRoles protocol') → OracleComp ambient (challengeSpec
    oracleRoles protocol' c))
  (rest : (path : Path protocol') → StageChain ambient (StmtOut path) (middle path))
  (e : (path : Path protocol') → (rest path).Compatibility)
  (compatible : OracleVerifier.OutputCompatibility V fun path => (rest path).verifier (e path))

/-- The composed protocol of a chain with a first stage. -/
@[simp] theorem protocol_cons :
    (cons protocol' V draw₁ rest).protocol = protocol'.append fun path => (rest path).protocol :=
      rfl

/-- The composed verifier of a chain with a first stage is a binary append. It appends that
stage's verifier and the composed verifiers of the rest, with the certificate of the evidence. -/
theorem verifier_cons :
    (cons protocol' V draw₁ rest).verifier ⟨e, compatible⟩ =
      V.append (fun path => (rest path).verifier (e path)) compatible := rfl

/-- The composed draws of a chain with a first stage combine that stage's draws with the composed
draws of the rest. -/
theorem draw_cons :
    (cons protocol' V draw₁ rest).draw =
      combineDraw oracleRoles protocol' (fun path => (rest path).protocol) draw₁ fun path =>
        (rest path).draw := rfl

/-- The run of a chain with a first stage is the core run of a binary append. It appends that
stage's verifier and the composed rest, and the combined draws answer the challenges.
`OracleVerifier.run_append` splits it into the first stage's interaction, the rest's interaction,
the first decision and, after its acceptance only, the rest's decision. This is the split after
the first stage, not a split at an arbitrary stage. -/
theorem run_cons (stmt : StmtIn) (data : inputOracles.Data)
    {ProverOut : Generic.Transcript oracleRoles (protocol'.append fun path => (rest path).protocol)
      → Type}
    (prover : Generic.Prover oracleRoles ambient (protocol'.append fun path => (rest path).protocol)
      ProverOut) :
    (cons protocol' V draw₁ rest).run ⟨e, compatible⟩ stmt data prover =
      simulateQ (QueryImpl.id' ambient + QueryImpl.mk
          (combineDraw oracleRoles protocol' (fun path => (rest path).protocol) draw₁ fun path =>
            (rest path).draw))
        ((V.append (fun path => (rest path).verifier (e path)) compatible).run stmt data prover) :=
          rfl

/-- A rejecting first decision makes the composed decision reject. The interactions of the
remaining stages have already run; only their decisions are skipped. -/
theorem decideWith_cons_of_reject (stmt : StmtIn) (path' : Path (protocol'.append fun path' =>
    (rest path').protocol))
    (v : View _ path') (data : (pathBundle inputOracles (protocol'.append fun path' =>
      (rest path').protocol) path').Data)
    (h : V.decideWith stmt (Path.split protocol' _ path').1 (View.split protocol' _ path' v).1
      ((OracleVerifier.prefixRoute (inputOracles := inputOracles) path').f data) = pure none) :
    ((cons protocol' V draw₁ rest).verifier ⟨e, compatible⟩).decideWith stmt path' v data = pure
      none :=
  OracleVerifier.append_decideWith_of_reject V _ compatible stmt path' v data h

end CompositionLemmas

/-- With no stages, the composed decision accepts the input statement. -/
@[simp] theorem decideWith_nil {StmtIn : Type} (inputOracles : OracleBundle)
    (e : (nil (ambient := ambient) (StmtIn := StmtIn) inputOracles).Compatibility) (stmt : StmtIn)
    (path' : Path (nil (ambient := ambient) (StmtIn := StmtIn) inputOracles).protocol)
      (v : View _ path')
    (data : (pathBundle inputOracles (nil (ambient := ambient) (StmtIn := StmtIn)
      inputOracles).protocol path').Data) :
    ((nil (ambient := ambient) (StmtIn := StmtIn) inputOracles).verifier e).decideWith stmt path' v
      data =
      pure (some stmt) := by
  simp only [OracleVerifier.decideWith, verifier, compose, nilVerifier]
  exact simulateQ_pure _ _

/-- With no stages, the composed output data is the input data. -/
@[simp] theorem outputData_nil {StmtIn : Type} (inputOracles : OracleBundle)
    (e : (nil (ambient := ambient) (StmtIn := StmtIn) inputOracles).Compatibility) (stmt : StmtIn)
    (path' : Path (nil (ambient := ambient) (StmtIn := StmtIn) inputOracles).protocol)
      (v : View _ path')
    (data : (pathBundle inputOracles (nil (ambient := ambient) (StmtIn := StmtIn)
      inputOracles).protocol path').Data) :
    (((nil (ambient := ambient) (StmtIn := StmtIn) inputOracles).verifier e).outputMap stmt path'
      v).f data =
      data.1 := rfl

/-- A chain of one stage decides as that stage: its composed decision is the stage's decision at
the split path, on the data that `prefixRoute` selects. -/
theorem decideWith_one {StmtIn : Type} {inputOracles : OracleBundle}
    (protocol : OracleProtocol) {StmtOut : Path protocol → Type} {middle : Path protocol →
      OracleBundle}
    (V : OracleVerifier ambient protocol StmtIn StmtOut inputOracles middle)
    (draw₁ : (c : ChallengeNode oracleRoles protocol) → OracleComp ambient (challengeSpec
      oracleRoles protocol c))
    (e : (path : Path protocol) → (nil (ambient := ambient) (StmtIn := StmtOut path)
      (middle path)).Compatibility)
    (compatible : OracleVerifier.OutputCompatibility V fun path =>
      (nil (ambient := ambient) (StmtIn := StmtOut path) (middle path)).verifier (e path))
    (stmt : StmtIn)
    (path : Path (protocol.append fun path => (nil (ambient := ambient) (StmtIn := StmtOut path)
      (middle path)).protocol))
    (v : View _ path) (data : (pathBundle inputOracles
      (protocol.append fun path => (nil (ambient := ambient) (StmtIn := StmtOut path)
        (middle path)).protocol) path).Data) :
    ((cons protocol V draw₁ fun path => nil (middle path)).verifier ⟨e, compatible⟩).decideWith
      stmt path v data =
      V.decideWith stmt (Path.split protocol _ path).1 (View.split protocol _ path v).1
        ((OracleVerifier.prefixRoute (inputOracles := inputOracles) path).f data) := by
  refine (OracleVerifier.append_decideWith V _ compatible stmt path v data).trans ?_
  refine (_root_.bind_congr fun r => ?_).trans (_root_.bind_pure _)
  cases r with
  | none => rfl
  | some mid => exact decideWith_nil _ _ _ _ _ _

/-! ## Invariants over a chain -/

/-- A property at every stage boundary of a chain. `P` gives it on the boundary statement type,
indexed by the paths of the stages up to that boundary. For a first stage, it is the property at
that stage's output at each of its paths, together with the properties of the remaining stages
there. The boundary before the first stage is not included. -/
def Boundaries (P : Type → Type) {StmtIn : Type} {inputOracles : OracleBundle} :
    StageChain ambient StmtIn inputOracles → Type
  | .nil _ => PUnit
  | @StageChain.cons _ _ _ _ protocol StmtOut _ _ _ rest =>
    ((path' : Path protocol) → P (StmtOut path')) × ((path' : Path protocol) →
      (rest path').Boundaries P)

/-- The property at the final boundary of a chain at a composed path. It is the entry property
for no stages, and otherwise the final property of the remaining stages at the split path. -/
def Boundaries.final {P : Type → Type} {StmtIn : Type} {inputOracles : OracleBundle} :
    (c : StageChain ambient StmtIn inputOracles) → P StmtIn → c.Boundaries P → (path' : Path
      c.protocol) → P (c.Out path')
  | .nil _, pre, _, _ => pre
  | .cons protocol _ _ rest, _, b, path' =>
    final (rest (Path.split protocol (fun path' => (rest path').protocol) path').1)
      (b.1 (Path.split protocol (fun path' => (rest path').protocol) path').1)
      (b.2 (Path.split protocol (fun path' => (rest path').protocol) path').1)
      (Path.split protocol (fun path' => (rest path').protocol) path').2

/-- Every stage decision deterministically accepts a statement satisfying the predicate after it.
This holds from every input statement satisfying the predicate before it, at every path, view and
bundle data. -/
def AcceptsDeterministically {StmtIn : Type} {inputOracles : OracleBundle} :
    (c : StageChain ambient StmtIn inputOracles) → (StmtIn → Prop) → c.Boundaries (· → Prop) → Prop
  | .nil _, _, _ => True
  | .cons _ V _ rest, pre, b =>
    (∀ stmt, pre stmt → ∀ path' v data,
      ∃ mid, V.decideWith stmt path' v data = pure (some mid) ∧ b.1 path' mid) ∧
    ∀ path', (rest path').AcceptsDeterministically (b.1 path') (b.2 path')

/-- Every possible result of every stage decision is an accepted statement satisfying the
predicate after it. This holds from every input statement satisfying the predicate before it, at
every path, view and bundle data. -/
def AcceptsOnSupport {StmtIn : Type} {inputOracles : OracleBundle} :
    (c : StageChain ambient StmtIn inputOracles) → (StmtIn → Prop) → c.Boundaries (· → Prop) → Prop
  | .nil _, _, _ => True
  | .cons _ V _ rest, pre, b =>
    (∀ stmt, pre stmt → ∀ path v data, ∀ r ∈ support (V.decideWith stmt path v data),
      ∃ mid, r = some mid ∧ b.1 path mid) ∧
    ∀ path, (rest path).AcceptsOnSupport (b.1 path) (b.2 path)

/-- The deterministic chain lemma. Suppose every stage decision deterministically accepts a
statement satisfying its boundary predicate. The composed decision folds the stage decisions after
all interactions. It then deterministically accepts a statement satisfying the final predicate. -/
theorem decideWith_accepts_of_deterministic {StmtIn : Type} {inputOracles : OracleBundle} :
    (c : StageChain ambient StmtIn inputOracles) → (e : c.Compatibility) → (pre : StmtIn → Prop) →
      (b : c.Boundaries (· → Prop)) → c.AcceptsDeterministically pre b → (stmt : StmtIn)
        → pre stmt →
      (path : Path c.protocol) → (v : View c.protocol path) →
      (data : (pathBundle inputOracles c.protocol path).Data) →
      ∃ out, (c.verifier e).decideWith stmt path v data = pure (some out) ∧
        Boundaries.final c pre b path out
  | .nil _, e, _, _, _, stmt, hstmt, path, v, data => ⟨stmt, decideWith_nil _ e stmt path v data,
    hstmt⟩
  | .cons protocol V _ rest, e, _, b, h, stmt, hstmt, path, v, data => by
    obtain ⟨mid, hmid, hpred⟩ := h.1 stmt hstmt (Path.split protocol _ path).1 (View.split protocol
      _ path v).1
      ((OracleVerifier.prefixRoute (inputOracles := inputOracles) path).f data)
    obtain ⟨out, hout, hfinal⟩ := decideWith_accepts_of_deterministic (rest (Path.split protocol _
      path).1)
      (e.1 (Path.split protocol _ path).1) (b.1 (Path.split protocol _ path).1) (b.2
        (Path.split protocol _ path).1)
      (h.2 (Path.split protocol _ path).1) mid hpred (Path.split protocol _ path).2
        (View.split protocol _ path v).2
      ((OracleVerifier.suffixRoute V stmt path v).f data)
    exact ⟨out, OracleVerifier.append_decideWith_of_accept V _ e.2 stmt path v data mid out
      hmid hout, hfinal⟩

/-- The support chain lemma. Suppose every possible result of every stage decision is an accepted
statement satisfying its boundary predicate. The composed decision is the fold of the stage
decisions after all interactions. Then every possible result of the composed decision is an
accepted statement satisfying the final predicate. -/
theorem decideWith_accepts_of_onSupport {StmtIn : Type} {inputOracles : OracleBundle} :
    (c : StageChain ambient StmtIn inputOracles) → (e : c.Compatibility) → (pre : StmtIn → Prop) →
      (b : c.Boundaries (· → Prop)) → c.AcceptsOnSupport pre b → (stmt : StmtIn) → pre stmt →
      (path : Path c.protocol) → (v : View c.protocol path) →
      (data : (pathBundle inputOracles c.protocol path).Data) →
      ∀ r ∈ support ((c.verifier e).decideWith stmt path v data),
        ∃ out, r = some out ∧ Boundaries.final c pre b path out
  | .nil _, e, _, _, _, stmt, hstmt, path, v, data => by
    intro r hr
    rw [decideWith_nil] at hr
    exact ⟨stmt, OracleComp.eq_of_mem_support_pure _ hr, hstmt⟩
  | .cons protocol V _ rest, e, _, b, h, stmt, hstmt, path, v, data =>
    OracleVerifier.append_decideWith_accepts_of_onSupport V _ e.2 stmt path v data
      (b.1 (Path.split protocol _ path).1) _
      (h.1 stmt hstmt (Path.split protocol _ path).1 (View.split protocol _ path v).1
        ((OracleVerifier.prefixRoute (inputOracles := inputOracles) path).f data))
      fun mid hmid => decideWith_accepts_of_onSupport (rest (Path.split protocol _ path).1)
        (e.1 (Path.split protocol _ path).1) (b.1 (Path.split protocol _ path).1) (b.2
          (Path.split protocol _ path).1)
        (h.2 (Path.split protocol _ path).1) mid hmid (Path.split protocol _ path).2
          (View.split protocol _ path v).2
        ((OracleVerifier.suffixRoute V stmt path v).f data)

/-- An event on a type with a discrete measurable structure, which the almost-sure chain lemma
carries at every stage boundary. -/
structure DiscreteEvent (α : Type) where
  /-- The measurable structure. -/
  measurableSpace : MeasurableSpace α
  /-- Every set is measurable. -/
  discrete : @DiscreteMeasurableSpace α measurableSpace
  /-- The event. -/
  holds : α → Prop

/-- Every stage decision accepts a statement in the event after it almost surely. This holds from
every input statement satisfying the predicate before it, at every path, view and bundle data.
Each boundary event carries the measurable structure of its statement type. -/
def AcceptsAlmostSurely [ambient.AnswerMeasure] {StmtIn : Type} {inputOracles : OracleBundle} :
    (c : StageChain ambient StmtIn inputOracles) → (StmtIn → Prop) → c.Boundaries DiscreteEvent →
      Prop
  | .nil _, _, _ => True
  | .cons _ V _ rest, pre, b =>
    (∀ stmt, pre stmt → ∀ path v data,
      letI := (b.1 path).measurableSpace
      𝒟[V.decideWith stmt path v data] {r | ∃ mid, r = some mid ∧ (b.1 path).holds mid} = 1) ∧
    ∀ path, (rest path).AcceptsAlmostSurely (b.1 path).holds (b.2 path)

/-- The almost-sure chain lemma. Suppose every stage decision accepts a statement in its boundary
event almost surely. Then the composed decision, the fold of the stage decisions after all
interactions, accepts a statement in the final event almost surely. The boundary events carry the
discrete measurable structures, and the entry event `pre` gives the structure of the input
statement type.

Probabilities are taken under the `OracleSpec.AnswerMeasure` instance on `ambient`: each ambient
query is answered independently from the measure that instance chooses for it. The lemma can hold
when the support lemma fails, because a rejection can lie in the structural support of a decision
and still have probability zero under the chosen measure. It describes a stateless ambient
interpretation. A persistent runtime with private state needs its own compatibility statement or
invariant relating it to the chosen measure. -/
theorem decideWith_accepts_of_almostSurely [ambient.AnswerMeasure] {StmtIn : Type}
    {inputOracles : OracleBundle} :
    (c : StageChain ambient StmtIn inputOracles) → (e : c.Compatibility) → (pre : DiscreteEvent
      StmtIn) →
      (b : c.Boundaries DiscreteEvent) → c.AcceptsAlmostSurely pre.holds b → (stmt : StmtIn) →
      pre.holds stmt → (path : Path c.protocol) → (v : View c.protocol path) →
      (data : (pathBundle inputOracles c.protocol path).Data) →
      letI := (Boundaries.final c pre b path).measurableSpace
      𝒟[(c.verifier e).decideWith stmt path v data]
        {r | ∃ out, r = some out ∧ (Boundaries.final c pre b path).holds out} = 1
  | .nil _, e, pre, _, _, stmt, hstmt, path, v, data => by
    have key : ∀ {α : Type} (_ : MeasurableSpace α) (x : OracleComp ambient (Option α)) (a : α)
        (P : α → Prop), x = pure (some a) → P a → 𝒟[x] {r | ∃ out, r = some out ∧ P out} = 1 := by
      intro α _ x a P hx ha
      subst hx
      rw [evalDist_pure]
      exact MeasureTheory.Measure.dirac_apply_of_mem ⟨a, rfl, ha⟩
    exact key _ _ stmt _ (decideWith_nil _ e stmt path v data) hstmt
  | .cons protocol' V _ rest, e, pre, b, h, stmt, hstmt, path, v, data => by
    let _ := (b.1 (Path.split protocol' _ path).1).measurableSpace
    have := (b.1 (Path.split protocol' _ path).1).discrete
    let _ : MeasurableSpace ((rest (Path.split protocol' _ path).1).Out (Path.split protocol' _
      path).2) :=
      (Boundaries.final (rest (Path.split protocol' _ path).1) (b.1 (Path.split protocol' _ path).1)
        (b.2 (Path.split protocol' _ path).1) (Path.split protocol' _ path).2).measurableSpace
    have : DiscreteMeasurableSpace ((rest (Path.split protocol' _ path).1).Out
      (Path.split protocol' _ path).2) :=
      (Boundaries.final (rest (Path.split protocol' _ path).1) (b.1 (Path.split protocol' _ path).1)
        (b.2 (Path.split protocol' _ path).1) (Path.split protocol' _ path).2).discrete
    exact OracleVerifier.append_decideWith_accepts_of_almostSurely V _ e.2 stmt path v data
      (b.1 (Path.split protocol' _ path).1).holds _
      (h.1 stmt hstmt (Path.split protocol' _ path).1 (View.split protocol' _ path v).1
        ((OracleVerifier.prefixRoute (inputOracles := inputOracles) path).f data))
      fun mid hmid => decideWith_accepts_of_almostSurely (rest (Path.split protocol' _ path).1)
        (e.1 (Path.split protocol' _ path).1) (b.1 (Path.split protocol' _ path).1) (b.2
          (Path.split protocol' _ path).1)
        (h.2 (Path.split protocol' _ path).1) mid hmid (Path.split protocol' _ path).2
          (View.split protocol' _ path v).2
        ((OracleVerifier.suffixRoute V stmt path v).f data)

/-! ## Splitting a chain at any stage

`StageChain.then` concatenates a chain `c` with a suffix `k`, which gives a chain at every leaf of
`c`. `StageChain.protocol_then` states that the composed protocol of the concatenation is the
append of the composed protocol of `c` and the composed protocols of the suffix chains.
`StageChain.decideOn_then` and `StageChain.outputOn_then` split the composed verifier of the
concatenation: on a run, it decides and exports output data as the append of the composed
verifier of `c` and the composed verifiers of the suffix chains. The concatenation and the two
parts carry their own compatibility evidence. The certificate at the boundary between `c` and the
suffix is new in the concatenation. The evidence of the concatenation is not built from the
evidence of the parts. -/

section Then

attribute [local implicit_reducible] projectPathAlong projectPathAlongLocalMap
  Displayed.LocalMap.toHom Displayed.LocalMap.toHomFun

/-- A chain to run after the chain `c`, given at every leaf of `c`. With no stages it is a chain
from the input statement type and the inputs. With a first stage it is a suffix of the remaining
stages at each path of that stage. `suffixAt` reads the chain at a leaf path, and `Suffix.ofFun`
builds a suffix from a chain at every leaf path. -/
def Suffix {StmtIn : Type} {inputOracles : OracleBundle} :
    StageChain ambient StmtIn inputOracles → Type 1
  | .nil (StmtIn := StmtIn) inputOracles => StageChain ambient StmtIn inputOracles
  | .cons protocol _ _ rest => (path' : Path protocol) → (rest path').Suffix

/-- The chain of a suffix at a leaf path of `c`. It starts from the composed output statement type
and the composed output bundle of `c` at that path. -/
def suffixAt {StmtIn : Type} {inputOracles : OracleBundle} :
    (c : StageChain ambient StmtIn inputOracles) → c.Suffix → (path : Path c.protocol) →
      StageChain ambient (c.Out path) (c.outputs path)
  | .nil _, k, _ => k
  | .cons protocol _ _ rest, k, path =>
    (rest (Path.split protocol (fun path => (rest path).protocol) path).1).suffixAt
      (k (Path.split protocol (fun path => (rest path).protocol) path).1)
      (Path.split protocol (fun path => (rest path).protocol) path).2

/-- Concatenation: the stages of `c`, followed at each leaf by the chain of the suffix there. -/
def «then» {StmtIn : Type} {inputOracles : OracleBundle} :
    (c : StageChain ambient StmtIn inputOracles) → c.Suffix → StageChain ambient StmtIn inputOracles
  | .nil _, k => k
  | .cons protocol' V draw rest, k => .cons protocol' V draw fun path => (rest path).then (k path)

/-- The composed protocol of a concatenation is the composed protocol of the prefix chain,
followed at each leaf by the composed protocol of the suffix there. -/
theorem protocol_then {StmtIn : Type} {inputOracles : OracleBundle} :
    (c : StageChain ambient StmtIn inputOracles) → (k : c.Suffix) →
      (c.then k).protocol = c.protocol.append fun path => (c.suffixAt k path).protocol
  | .nil _, _ => rfl
  | .cons protocol _ _ rest, k =>
    (congrArg protocol.append (funext fun path => protocol_then (rest path) (k path))).trans
      (append_append_split protocol (fun path => (rest path).protocol)
        fun path q => ((rest path).suffixAt (k path) q).protocol).symm

/-- Concatenating after no stages gives the suffix. -/
@[simp] theorem nil_then {StmtIn : Type} (inputOracles : OracleBundle)
    (k : (nil (ambient := ambient) (StmtIn := StmtIn) inputOracles).Suffix) :
    (nil inputOracles).then k = k := rfl

/-- The suffix with no stages at every leaf. -/
def Suffix.nil {StmtIn : Type} {inputOracles : OracleBundle} :
    (c : StageChain ambient StmtIn inputOracles) → c.Suffix
  | .nil inputOracles => StageChain.nil inputOracles
  | .cons _ _ _ rest => fun path => Suffix.nil (rest path)

/-- Concatenating no stages at every leaf gives the chain. -/
@[simp] theorem then_suffixNil {StmtIn : Type} {inputOracles : OracleBundle} :
    (c : StageChain ambient StmtIn inputOracles) → c.then (Suffix.nil c) = c
  | .nil _ => rfl
  | .cons protocol V draw rest => congrArg (cons protocol V draw)
    (funext fun path => then_suffixNil (rest path))

/-- The suffix with no stages has no stages at every leaf. -/
@[simp] theorem suffixAt_suffixNil {StmtIn : Type} {inputOracles : OracleBundle} :
    (c : StageChain ambient StmtIn inputOracles) → (path : Path c.protocol) →
      c.suffixAt (Suffix.nil c) path = .nil (c.outputs path)
  | .nil _, _ => rfl
  | .cons _ _ _ rest, _ => suffixAt_suffixNil (rest _) _


/-- The decision of a composed verifier does not depend on the compatibility evidence. -/
theorem decide_verifier {StmtIn : Type} {inputOracles : OracleBundle} :
    (c : StageChain ambient StmtIn inputOracles) → (e e' : c.Compatibility) →
      (c.verifier e).decide = (c.verifier e').decide
  | .nil _, _, _ => rfl
  | .cons _ V _ rest, e, e' =>
    OracleVerifier.append_decide_congr V e.2 e'.2 fun path => decide_verifier (rest path)
      (e.1 path) (e'.1 path)

/-- The decision of a concatenation on a run, packaged with its statement type, and the equality of
that statement type with the suffix's. This is the induction behind `decideOn_then`. -/
theorem then_decideOn_sigma {StmtIn : Type} {inputOracles : OracleBundle} :
    (c : StageChain ambient StmtIn inputOracles) → (k : c.Suffix) →
    (tr₁ : Generic.Transcript oracleRoles c.protocol) →
    (tr₂ : Generic.Transcript oracleRoles (c.suffixAt k tr₁.path).protocol) →
    (tr : Generic.Transcript oracleRoles (c.then k).protocol) →
    HEq tr (Generic.Transcript.append c.protocol (fun path => (c.suffixAt k path).protocol) tr₁ tr₂)
      →
    (c.then k).Out tr.path = (c.suffixAt k tr₁.path).Out tr₂.path ∧
    ∀ (e : (c.then k).Compatibility) (e₁ : c.Compatibility)
      (ek : (c.suffixAt k tr₁.path).Compatibility) (stmt : StmtIn) (data : inputOracles.Data),
      (⟨_, ((c.then k).verifier e).decideOn stmt data tr⟩ :
        (β : Type) × OracleComp ambient (Option β)) =
      ⟨_, (c.verifier e₁).decideOn stmt data tr₁ >>= fun
        | none => pure none
        | some mid => ((c.suffixAt k tr₁.path).verifier ek).decideOn mid
            ((c.verifier e₁).outputOn stmt data tr₁) tr₂⟩
  | .nil _, k, tr₁, tr₂, tr, h => by
    obtain rfl : tr = tr₂ := eq_of_heq h
    refine ⟨rfl, fun e e₁ ek stmt data => congrArg (Sigma.mk _) ?_⟩
    refine (congrFun (congrFun (congrFun (OracleVerifier.decideOn_eq_of_decide_eq
      (decide_verifier k e ek)) stmt) data) tr).trans ?_
    have h0 : ((nil (ambient := ambient) (StmtIn := StmtIn) _).verifier e₁).decideOn stmt data tr₁ =
        pure (some stmt) := decideWith_nil _ _ _ _ _ _
    rw [h0]
    symm
    exact LawfulMonad.pure_bind (m := OracleComp ambient) (some stmt) _
  | .cons protocol V draw rest, k, tr₁, tr₂, tr, h => by
    obtain ⟨trA, trB, rfl⟩ : ∃ a b, tr₁ = Generic.Transcript.append protocol (fun path =>
      (rest path).protocol) a b :=
      ⟨_, _, (Generic.Transcript.append_split _ _ tr₁).symm⟩
    obtain ⟨trA', trC, rfl⟩ :
        ∃ a b, tr = Generic.Transcript.append protocol (fun path => ((rest path).then (k
          path)).protocol)
          a b :=
      ⟨_, _, (Generic.Transcript.append_split _ _ tr).symm⟩
    have hz := Generic.Transcript.split_path_append protocol (fun path => (rest path).protocol) trA
      trB
    obtain ⟨tr₂', htr₂⟩ : ∃ x : Generic.Transcript oracleRoles
        ((rest trA.path).suffixAt (k trA.path) trB.path).protocol, HEq tr₂ x :=
      ⟨_, (cast_heq (congrArg (fun z : (path : Path protocol) × Path (rest path).protocol =>
        Generic.Transcript oracleRoles ((rest z.1).suffixAt (k z.1) z.2).protocol) hz) tr₂).symm⟩
    have hTA := Generic.Transcript.append_append_heq protocol (fun path => (rest path).protocol)
      (fun path q => ((rest path).suffixAt (k path) q).protocol) trA trB tr₂ tr₂' htr₂
    obtain ⟨hA, hC⟩ := Generic.Transcript.eq_and_heq_of_append_heq
      (funext fun path => protocol_then (rest path) (k path)) (h.trans hTA)
    subst trA'
    obtain ⟨ihOut, ih⟩ := then_decideOn_sigma (rest trA.path) (k trA.path) trB tr₂' trC hC
    have hX : (⟨Path.split protocol (fun path => (rest path).protocol)
        (Generic.Transcript.append protocol (fun path => (rest path).protocol) trA trB).path, tr₂⟩ :
        (z : (path : Path protocol) × Path (rest path).protocol) ×
          Generic.Transcript oracleRoles ((rest z.1).suffixAt (k z.1) z.2).protocol) =
        ⟨⟨trA.path, trB.path⟩, tr₂'⟩ :=
      Sigma.ext hz htr₂
    have hOutR := congrArg (fun X : (z : (path : Path protocol) × Path (rest path).protocol) ×
        Generic.Transcript oracleRoles ((rest z.1).suffixAt (k z.1) z.2).protocol =>
      ((rest X.1.1).suffixAt (k X.1.1) X.1.2).Out X.2.path) hX
    have hOutL := congrArg (fun z : (path : Path protocol) × Path ((rest path).then
      (k path)).protocol =>
      ((rest z.1).then (k z.1)).Out z.2)
      (Generic.Transcript.split_path_append protocol (fun path => ((rest path).then (k
        path)).protocol)
        trA trC)
    refine ⟨hOutL.trans (ihOut.trans hOutR.symm), fun e e₁ ek stmt data => ?_⟩
    obtain ⟨ek', hek⟩ : ∃ x : ((rest trA.path).suffixAt (k trA.path) trB.path).Compatibility,
        HEq ek x :=
      ⟨_, (cast_heq (congrArg (fun z : (path : Path protocol) × Path (rest path).protocol =>
        ((rest z.1).suffixAt (k z.1) z.2).Compatibility) hz) ek).symm⟩
    have hct := OracleVerifier.append_decideOn_bind
      (Y := fun path q => Generic.Transcript oracleRoles ((rest path).suffixAt (k path) q).protocol
        ×
        ((rest path).suffixAt (k path) q).Compatibility)
      (Z := fun path q y => ((rest path).suffixAt (k path) q).Out y.1.path)
      V (fun path => (rest path).verifier (e₁.1 path)) e₁.2
      (fun path q y mid d => (((rest path).suffixAt (k path) q).verifier y.2).decideOn mid d y.1)
      stmt data trA trB (tr₂, ek) (tr₂', ek')
      (heq_prod_mk (Y₁ := fun z : (path : Path protocol) × Path (rest path).protocol =>
          Generic.Transcript oracleRoles ((rest z.1).suffixAt (k z.1) z.2).protocol)
        (Y₂ := fun z : (path : Path protocol) × Path (rest path).protocol =>
          ((rest z.1).suffixAt (k z.1) z.2).Compatibility) hz htr₂ hek)
    have hl := OracleVerifier.append_decideOn_sigma V
      (fun path => ((rest path).then (k path)).verifier (e.1 path)) e.2 stmt data trA trC
    refine hl.trans (Eq.trans ?_ (Eq.trans hct.symm ?_))
    · refine sigma_bind_congr ihOut _ fun o => ?_
      cases o with
      | none => exact sigma_pure_none ihOut
      | some m =>
        refine (ih (e.1 trA.path) (e₁.1 trA.path) ek' m (V.outputOn stmt data trA)).trans ?_
        refine congrArg (Sigma.mk _) (congrArg (_ >>= ·) (funext fun o' => ?_))
        cases o' <;> rfl
    · refine congrArg (Sigma.mk _) (congrArg (_ >>= ·) (funext fun o => ?_))
      cases o <;> rfl


/-- On a run that the composed verifier accepts, the composed output data does not depend on the
compatibility evidence. -/
theorem outputOn_eq_of_accepts {StmtIn : Type} {inputOracles : OracleBundle} :
    (c : StageChain ambient StmtIn inputOracles) → (e e' : c.Compatibility) → (stmt : StmtIn) →
    (data : inputOracles.Data) → (tr : Generic.Transcript oracleRoles c.protocol) →
    (∃ out, some out ∈ support ((c.verifier e).decideOn stmt data tr)) →
    (c.verifier e).outputOn stmt data tr = (c.verifier e').outputOn stmt data tr
  | .nil _, _, _, _, _, _, _ => rfl
  | .cons protocol V _ rest, e, e', stmt, data, tr, hacc => by
    obtain ⟨trA, trB, rfl⟩ : ∃ a b, tr = Generic.Transcript.append protocol (fun path =>
      (rest path).protocol) a b :=
      ⟨_, _, (Generic.Transcript.append_split _ _ tr).symm⟩
    obtain ⟨out, hout⟩ := hacc
    obtain ⟨out', -, hout'⟩ := exists_mem_support_of_sigma_eq
      (OracleVerifier.append_decideOn_sigma V (fun path => (rest path).verifier (e.1 path))
        e.2 stmt data
        trA trB) hout
    rw [mem_support_bind_iff] at hout'
    obtain ⟨o, ho, hout'⟩ := hout'
    cases o with
    | none => simp at hout'
    | some m =>
      exact eq_of_heq (((OracleVerifier.append_outputOn V _ e.2 stmt data trA trB m ho).trans
        (heq_of_eq (outputOn_eq_of_accepts (rest trA.path) (e.1 _) (e'.1 _) m
          (V.outputOn stmt data trA) trB ⟨out', hout'⟩))).trans
        (OracleVerifier.append_outputOn V _ e'.2 stmt data trA trB m ho).symm)

/-- The output data of a concatenation on a run, once the prefix chain accepts `mid` and the
suffix chain accepts from `mid`, is the output data of the suffix chain. This is the statement
behind `outputOn_then`. -/
theorem then_outputOn_heq {StmtIn : Type} {inputOracles : OracleBundle} :
    (c : StageChain ambient StmtIn inputOracles) → (k : c.Suffix) →
    (tr₁ : Generic.Transcript oracleRoles c.protocol) →
    (tr₂ : Generic.Transcript oracleRoles (c.suffixAt k tr₁.path).protocol) →
    (tr : Generic.Transcript oracleRoles (c.then k).protocol) →
    HEq tr (Generic.Transcript.append c.protocol (fun path' => (c.suffixAt k path').protocol) tr₁
      tr₂) →
    ∀ (e : (c.then k).Compatibility) (e₁ : c.Compatibility)
      (ek : (c.suffixAt k tr₁.path).Compatibility) (stmt : StmtIn) (data : inputOracles.Data)
      (mid : c.Out tr₁.path), some mid ∈ support ((c.verifier e₁).decideOn stmt data tr₁) →
      (∃ out, some out ∈ support (((c.suffixAt k tr₁.path).verifier ek).decideOn mid
        ((c.verifier e₁).outputOn stmt data tr₁) tr₂)) →
      HEq (((c.then k).verifier e).outputOn stmt data tr)
        (((c.suffixAt k tr₁.path).verifier ek).outputOn mid
          ((c.verifier e₁).outputOn stmt data tr₁) tr₂)
  | .nil _, k, tr₁, tr₂, tr, h => by
    obtain rfl : tr = tr₂ := eq_of_heq h
    intro e e₁ ek stmt data mid hmid hacc
    have h0 : ((nil (ambient := ambient) (StmtIn := StmtIn) _).verifier e₁).decideOn stmt data tr₁ =
        pure (some stmt) := decideWith_nil _ _ _ _ _ _
    rw [h0] at hmid
    obtain rfl : mid = stmt := Option.some.inj (eq_of_mem_support_pure hmid)
    exact heq_of_eq (outputOn_eq_of_accepts k ek e _ _ _ hacc).symm
  | .cons protocol V _ rest, k, tr₁, tr₂, tr, h => by
    intro e e₁ ek stmt data mid hmid hacc
    obtain ⟨trA, trB, rfl⟩ : ∃ a b, tr₁ = Generic.Transcript.append protocol (fun path' =>
      (rest path').protocol) a b :=
      ⟨_, _, (Generic.Transcript.append_split _ _ tr₁).symm⟩
    obtain ⟨trA', trC, rfl⟩ :
        ∃ a b, tr = Generic.Transcript.append protocol (fun path' => ((rest path').then
          (k path')).protocol) a b :=
      ⟨_, _, (Generic.Transcript.append_split _ _ tr).symm⟩
    have hz := Generic.Transcript.split_path_append protocol (fun path' => (rest path').protocol)
      trA trB
    obtain ⟨tr₂', htr₂⟩ : ∃ x : Generic.Transcript oracleRoles
        ((rest trA.path).suffixAt (k trA.path) trB.path).protocol, HEq tr₂ x :=
      ⟨_, (cast_heq (congrArg (fun z : (path' : Path protocol) × Path (rest path').protocol =>
        Generic.Transcript oracleRoles ((rest z.1).suffixAt (k z.1) z.2).protocol) hz) tr₂).symm⟩
    have hTA := Generic.Transcript.append_append_heq protocol (fun path' => (rest path').protocol)
      (fun path' q => ((rest path').suffixAt (k path') q).protocol) trA trB tr₂ tr₂' htr₂
    obtain ⟨hA, hC⟩ := Generic.Transcript.eq_and_heq_of_append_heq
      (funext fun path' => protocol_then (rest path') (k path')) (h.trans hTA)
    subst trA'
    obtain ⟨ek', hek⟩ : ∃ x : ((rest trA.path).suffixAt (k trA.path) trB.path).Compatibility,
        HEq ek x :=
      ⟨_, (cast_heq (congrArg (fun z : (path' : Path protocol) × Path (rest path').protocol =>
        ((rest z.1).suffixAt (k z.1) z.2).Compatibility) hz) ek).symm⟩
    obtain ⟨mid', hmid', hsupp⟩ := exists_mem_support_of_sigma_eq
      (OracleVerifier.append_decideOn_sigma V (fun path' => (rest path').verifier (e₁.1 path'))
        e₁.2 stmt
        data trA trB) hmid
    rw [mem_support_bind_iff] at hsupp
    obtain ⟨o, ho, hsupp⟩ := hsupp
    cases o with
    | none => simp at hsupp
    | some m =>
      have hd := OracleVerifier.append_outputOn V (fun path' => (rest path').verifier (e₁.1 path'))
        e₁.2
        stmt data trA trB m ho
      have hX : (⟨Path.split protocol (fun path' => (rest path').protocol)
          (Generic.Transcript.append protocol (fun path' => (rest path').protocol) trA trB).path,
          (tr₂, ek, mid, ((cons protocol V _ rest).verifier e₁).outputOn stmt data
            (Generic.Transcript.append protocol (fun path' => (rest path').protocol) trA trB))⟩ :
          (z : (path' : Path protocol) × Path (rest path').protocol) ×
            Generic.Transcript oracleRoles ((rest z.1).suffixAt (k z.1) z.2).protocol ×
            ((rest z.1).suffixAt (k z.1) z.2).Compatibility × (rest z.1).Out z.2 ×
            ((rest z.1).outputs z.2).Data) =
          ⟨⟨trA.path, trB.path⟩, (tr₂', ek', mid',
            ((rest trA.path).verifier (e₁.1 _)).outputOn m (V.outputOn stmt data trA) trB)⟩ :=
        Sigma.ext hz (heq_tuple4
          (Y₁ := fun z : (path' : Path protocol) × Path (rest path').protocol =>
            Generic.Transcript oracleRoles ((rest z.1).suffixAt (k z.1) z.2).protocol)
          (Y₂ := fun z : (path' : Path protocol) × Path (rest path').protocol =>
            ((rest z.1).suffixAt (k z.1) z.2).Compatibility)
          (Y₃ := fun z : (path' : Path protocol) × Path (rest path').protocol => (rest z.1).Out z.2)
          (Y₄ := fun z : (path' : Path protocol) × Path (rest path').protocol =>
            ((rest z.1).outputs z.2).Data) hz htr₂ hek hmid' hd)
      have hacc' := (congrArg (fun X : (z : (path' : Path protocol) × Path (rest path').protocol) ×
            Generic.Transcript oracleRoles ((rest z.1).suffixAt (k z.1) z.2).protocol ×
            ((rest z.1).suffixAt (k z.1) z.2).Compatibility × (rest z.1).Out z.2 ×
            ((rest z.1).outputs z.2).Data =>
          ∃ out, some out ∈ support ((((rest X.1.1).suffixAt (k X.1.1) X.1.2).verifier
            X.2.2.1).decideOn X.2.2.2.1 X.2.2.2.2 X.2.1)) hX).mp hacc
      refine (OracleVerifier.append_outputOn V (fun path' => ((rest path').then (k path')).verifier
        (e.1 path'))
        e.2 stmt data trA trC m ho).trans ((then_outputOn_heq (rest trA.path) (k trA.path) trB
          tr₂' trC hC (e.1 _) (e₁.1 _) ek' m (V.outputOn stmt data trA) mid' hsupp hacc').trans ?_)
      exact (congr_arg_heq (fun X : (z : (path' : Path protocol) × Path (rest path').protocol) ×
            Generic.Transcript oracleRoles ((rest z.1).suffixAt (k z.1) z.2).protocol ×
            ((rest z.1).suffixAt (k z.1) z.2).Compatibility × (rest z.1).Out z.2 ×
            ((rest z.1).outputs z.2).Data =>
          (((rest X.1.1).suffixAt (k X.1.1) X.1.2).verifier X.2.2.1).outputOn X.2.2.2.1
            X.2.2.2.2 X.2.1) hX).symm


/-- The suffix that runs the chain `k path` at each leaf path `path` of `c`. -/
def Suffix.ofFun {StmtIn : Type} {inputOracles : OracleBundle} :
    (c : StageChain ambient StmtIn inputOracles) →
      ((path' : Path c.protocol) → StageChain ambient (c.Out path') (c.outputs path')) → c.Suffix
  | .nil _, k => k ⟨⟩
  | .cons protocol _ _ rest, k => fun path₁ => Suffix.ofFun (rest path₁) fun path₂ =>
    cast (congrArg (fun z : (path' : Path protocol) × Path (rest path').protocol =>
        StageChain ambient ((rest z.1).Out z.2) ((rest z.1).outputs z.2))
      (Path.split_append protocol (fun path' => (rest path').protocol) path₁ path₂))
      (k (Path.append protocol (fun path' => (rest path').protocol) path₁ path₂))

/-- The suffix built from a chain at every leaf path gives back that chain at each leaf path. -/
@[simp] theorem suffixAt_ofFun {StmtIn : Type} {inputOracles : OracleBundle} :
    (c : StageChain ambient StmtIn inputOracles) →
    (k : (path : Path c.protocol) → StageChain ambient (c.Out path) (c.outputs path)) →
    (path : Path c.protocol) → c.suffixAt (Suffix.ofFun c k) path = k path
  | .nil _, _, ⟨⟩ => rfl
  | .cons protocol _ _ rest, k, path =>
    (suffixAt_ofFun (rest _) _ _).trans
      (eq_of_heq ((cast_heq _ _).trans
        (congr_arg_heq k (Path.append_split protocol (fun path => (rest path).protocol) path))))

/-- The final decision type of a concatenation on a run is the final decision type of the suffix
chain on the suffix part of the run. -/
theorem Out_then {StmtIn : Type} {inputOracles : OracleBundle} (c : StageChain ambient StmtIn
    inputOracles) (k : c.Suffix)
    (tr₁ : Generic.Transcript oracleRoles c.protocol)
    (tr₂ : Generic.Transcript oracleRoles (c.suffixAt k tr₁.path).protocol)
    (tr : Generic.Transcript oracleRoles (c.then k).protocol)
    (h : HEq tr (Generic.Transcript.append c.protocol (fun path => (c.suffixAt k path).protocol) tr₁
      tr₂)) :
    (c.then k).Out tr.path = (c.suffixAt k tr₁.path).Out tr₂.path :=
  (then_decideOn_sigma c k tr₁ tr₂ tr h).1

/-- Split a stage chain at any stage, for the final decision. The composed verifier of the
concatenation `c.then k` decides on a run `tr` as the append of the composed verifier of `c` and
the composed verifiers of the suffix chains decides on the corresponding run of the appended
protocol. The hypothesis `h` transports `tr` along `protocol_then`. The concatenation and the two
parts carry their own compatibility evidence, and the decision does not depend on it. -/
theorem decideOn_then {StmtIn : Type} {inputOracles : OracleBundle} (c : StageChain ambient StmtIn
    inputOracles)
    (k : c.Suffix)
    (e : (c.then k).Compatibility) (e₁ : c.Compatibility)
    (ek : (path : Path c.protocol) → (c.suffixAt k path).Compatibility)
    (compatible : OracleVerifier.OutputCompatibility (c.verifier e₁)
      fun path => (c.suffixAt k path).verifier (ek path))
    (stmt : StmtIn) (data : inputOracles.Data) (tr₁ : Generic.Transcript oracleRoles c.protocol)
    (tr₂ : Generic.Transcript oracleRoles (c.suffixAt k tr₁.path).protocol)
    (tr : Generic.Transcript oracleRoles (c.then k).protocol)
    (h : HEq tr (Generic.Transcript.append c.protocol (fun path => (c.suffixAt k path).protocol) tr₁
      tr₂)) :
    HEq (((c.then k).verifier e).decideOn stmt data tr)
      (((c.verifier e₁).append (fun path => (c.suffixAt k path).verifier (ek path))
        compatible).decideOn
        stmt data (Generic.Transcript.append c.protocol (fun path => (c.suffixAt k path).protocol)
          tr₁ tr₂)) := by
  have hl := (then_decideOn_sigma c k tr₁ tr₂ tr h).2 e e₁ (ek tr₁.path) stmt data
  have hr := OracleVerifier.append_decideOn_sigma (c.verifier e₁)
    (fun path => (c.suffixAt k path).verifier (ek path)) compatible stmt data tr₁ tr₂
  refine (Sigma.mk.inj_iff.mp (hl.trans (Eq.trans ?_ hr.symm))).2
  refine congrArg (Sigma.mk _) (congrArg (_ >>= ·) (funext fun o => ?_))
  cases o <;> rfl

/-- Split a stage chain at any stage, for the output data. On a run that the concatenation
accepts, the composed verifier of `c.then k` exports the same output data as the append of the
composed verifier of `c` and the composed verifiers of the suffix chains on the corresponding run
of the appended protocol. -/
theorem outputOn_then {StmtIn : Type} {inputOracles : OracleBundle} (c : StageChain ambient StmtIn
    inputOracles)
    (k : c.Suffix)
    (e : (c.then k).Compatibility) (e₁ : c.Compatibility)
    (ek : (path : Path c.protocol) → (c.suffixAt k path).Compatibility)
    (compatible : OracleVerifier.OutputCompatibility (c.verifier e₁)
      fun path => (c.suffixAt k path).verifier (ek path))
    (stmt : StmtIn) (data : inputOracles.Data) (tr₁ : Generic.Transcript oracleRoles c.protocol)
    (tr₂ : Generic.Transcript oracleRoles (c.suffixAt k tr₁.path).protocol)
    (tr : Generic.Transcript oracleRoles (c.then k).protocol)
    (h : HEq tr (Generic.Transcript.append c.protocol (fun path => (c.suffixAt k path).protocol) tr₁
      tr₂))
    (hacc : ∃ out, some out ∈ support (((c.then k).verifier e).decideOn stmt data tr)) :
    HEq (((c.then k).verifier e).outputOn stmt data tr)
      (((c.verifier e₁).append (fun path => (c.suffixAt k path).verifier (ek path))
        compatible).outputOn
        stmt data (Generic.Transcript.append c.protocol (fun path => (c.suffixAt k path).protocol)
          tr₁ tr₂)) := by
  obtain ⟨out, hout⟩ := hacc
  obtain ⟨out', -, hout'⟩ := exists_mem_support_of_sigma_eq
    ((then_decideOn_sigma c k tr₁ tr₂ tr h).2 e e₁ (ek tr₁.path) stmt data) hout
  rw [mem_support_bind_iff] at hout'
  obtain ⟨o, ho, hout'⟩ := hout'
  cases o with
  | none => simp at hout'
  | some mid =>
    exact (then_outputOn_heq c k tr₁ tr₂ tr h e e₁ (ek tr₁.path) stmt data mid ho
      ⟨out', hout'⟩).trans (OracleVerifier.append_outputOn (c.verifier e₁)
        (fun path => (c.suffixAt k path).verifier (ek path)) compatible stmt data tr₁ tr₂ mid
          ho).symm


end Then

end StageChain

end Interactive
