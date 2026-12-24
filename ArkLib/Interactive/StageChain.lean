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
boundaries may all differ. They are plain types, not families over paths: the chain is indexed by
its final statement type and output bundle, and every later stage selected at a boundary starts
from the same statement type and bundle.

The structural restrictions on a stage are these: every bundle query happens in the final decision,
and each challenge comes from a draw program indexed by the challenge node,
`(c : ChallengeNode oracleRoles protocol) → ProbComp _`. A draw program reads neither the input
oracles, the oracle messages nor the prover's state: it is a probabilistic computation on its own.
The types do not make the challenges uniform. A client that needs uniformly random verifier
messages states that as a separate condition on the draws. The prover runs over its private coins
`unifSpec`.

The composed execution runs the interactions of all stages, then folds the decisions. Each
stage's decision receives the statement that the previous decision accepted, and a rejection makes
the composite reject. A rejecting decision does not skip any interaction. `StageChain.run` is the
core run `OracleVerifier.run` of the composed verifier, with the challenge queries answered by the
stages' draws. `StageChain.run_cons` states that it is the run of the binary append of the first
stage and the composed rest. `OracleVerifier.run_append` splits that run into the two interactions
and the two decisions.
`StageChain.then` concatenates two chains. `StageChain.verifyOn_then` and
`StageChain.outputOn_then` split a chain at any stage: on every run, the composed verifier of a
concatenation decides and exports output data as the append of the composed verifiers of its two
parts.

A chain is given in two parts. `StageChain` is the plan: the protocols, verifiers and draws of the
stages. `StageChain.Compatibility` is the evidence: at every boundary, an
`OracleVerifier.OutputCompatibility` certificate between the stage's verifier and the composed
verifier of the stages after it. `StageChain.verifier` builds the composed verifier from both, by
recursion on the plan. The certificates are general, so output maps may read the input statement.
`OutputCompatibility.ofStatement` gives a certificate from a function of the input statement and
the composed view that every accepted intermediate statement equals.
`StageChain.StatementFree` is the special case in which no output map reads its input statement.
`StageChain.compose` computes the evidence from the plan instead of storing it in the plan's
constructors. The inductive type then does not refer to the verifier computed from it.

Every oracle bundle of a chain has its queries, responses and data in `Type`.

The invariant lemma `StageChain.verifyWith_accepts_of_deterministic` derives a property of the
composed decision from one hypothesis per stage boundary. It concerns the fold of the decisions
after all interactions. A decision makes no query outside the input oracles and the oracle
messages, so once those are answered it is a value.
-/

@[expose] public section

namespace Interactive

open Interaction

open PFunctor FreeM Interaction.TwoParty.Lens OracleComp

namespace OracleVerifier

section Adapters

variable {protocol : OracleProtocolSpec} {StmtIn : Type}
  {StmtOut : Type} {inputOracles inputOracles' : OracleBundle}
  {outputOracles : OracleBundle}
  {outputOracles' : OracleBundle}

/-- Read the inputs through an oracle map from other inputs. The decision routes its input queries
through the map, and the output map reads the mapped input data. -/
def comapInputs (V : OracleVerifier protocol StmtIn StmtOut inputOracles outputOracles)
    (r : OracleMap inputOracles' inputOracles) :
    OracleVerifier protocol StmtIn StmtOut inputOracles' outputOracles where
  verify stmt v := OptionT.mk
    (simulateQ (r.par (OracleMap.id _)).impl (V.verify stmt v).run)
  outputMap stmt v := (V.outputMap stmt v).comp (r.par (OracleMap.id _))

/-- Export the outputs through an oracle map at every path. The decision is unchanged. -/
def mapOutputs (V : OracleVerifier protocol StmtIn StmtOut inputOracles outputOracles)
    (r : (path : Path protocol) → OracleMap outputOracles outputOracles') :
    OracleVerifier protocol StmtIn StmtOut inputOracles outputOracles' where
  verify := V.verify
  outputMap stmt v := (r v.path).comp (V.outputMap stmt v)

/-- Reading the inputs through an oracle map decides as the original verifier on the mapped data.
-/
theorem comapInputs_verifyWith (V : OracleVerifier protocol StmtIn StmtOut inputOracles
    outputOracles)
    (r : OracleMap inputOracles' inputOracles) (stmt : StmtIn)
    (v : ViewTranscript protocol) (data : (pathBundle inputOracles' protocol v.path).Data) :
    (V.comapInputs r).verifyWith stmt v data = V.verifyWith stmt v (r.f data.1, data.2) := by
  unfold verifyWith comapInputs
  rw [OptionT.run_mk]
  exact OracleMap.simulate_eq (r.par (OracleMap.id _)) data _

/-- Reading the inputs through an oracle map exports the original output data of the mapped data.
-/
theorem comapInputs_outputData (V : OracleVerifier protocol StmtIn StmtOut inputOracles
    outputOracles)
    (r : OracleMap inputOracles' inputOracles) (stmt : StmtIn)
    (v : ViewTranscript protocol) (data : (pathBundle inputOracles' protocol v.path).Data) :
    ((V.comapInputs r).outputMap stmt v).f data =
      (V.outputMap stmt v).f (r.f data.1, data.2) := rfl

/-- Exporting the outputs through oracle maps keeps the decision. -/
theorem mapOutputs_verifyWith (V : OracleVerifier protocol StmtIn StmtOut inputOracles
    outputOracles)
    (r : (path : Path protocol) → OracleMap outputOracles outputOracles') :
    (V.mapOutputs r).verifyWith = V.verifyWith := rfl

/-- Exporting the outputs through oracle maps applies them to the original output data. -/
theorem mapOutputs_outputData (V : OracleVerifier protocol StmtIn StmtOut inputOracles
    outputOracles)
    (r : (path : Path protocol) → OracleMap outputOracles outputOracles')
      (stmt : StmtIn) (v : ViewTranscript protocol)
    (data : (pathBundle inputOracles protocol v.path).Data) :
    ((V.mapOutputs r).outputMap stmt v).f data = (r v.path).f ((V.outputMap stmt v).f data) :=
  rfl

end Adapters

/-- Reading the inputs through an oracle map runs as the original verifier on the mapped input
data. The equality holds after the decision's bundle queries are answered from the supplied data.
It does not count the source queries that the map issues for each routed query; a bound on those
is a separate statement. -/
theorem comapInputs_run {ι : Type} {spec : OracleSpec ι} {protocol : OracleProtocolSpec}
    {StmtIn : Type} {StmtOut : Type} {inputOracles inputOracles' : OracleBundle}
    {outputOracles : OracleBundle}
    {ProverOut : OracleTranscript protocol → Type}
    (V : OracleVerifier protocol StmtIn StmtOut inputOracles outputOracles)
    (r : OracleMap inputOracles' inputOracles) (stmt : StmtIn)
    (data : inputOracles'.Data) (prover : OracleProverStrategy spec protocol ProverOut) :
    (V.comapInputs r).run stmt data prover = V.run stmt (r.f data) prover := by
  rw [OracleVerifier.run_eq, OracleVerifier.run_eq]
  refine _root_.bind_congr fun z => ?_
  obtain ⟨tr, out, _⟩ := z
  simp only [comapInputs_verifyWith]
  rfl

variable {inputOracles : OracleBundle}
  {protocol₁ : OracleProtocolSpec} {protocol₂ : Path protocol₁ → OracleProtocolSpec} {StmtIn : Type}
  {StmtOut : Type} {U : Type}
  {middle : OracleBundle}
  {outputOracles : OracleBundle}

/-- The output map of an appended verifier whose component output maps do not read their input
statements. The prefix map routes the inputs, and the suffix map reads the routed inputs and the
suffix messages. -/
def appendOutputMap
    (map₁ : (v : ViewTranscript protocol₁) →
      OracleMap (pathBundle inputOracles protocol₁ v.path) middle)
    (map₂ : (path₁ : Path protocol₁) → (v : ViewTranscript (protocol₂ path₁)) →
      OracleMap (pathBundle middle (protocol₂ path₁) v.path) outputOracles)
    (v : ViewTranscript (protocol₁.append protocol₂)) :
    OracleMap (pathBundle inputOracles (protocol₁.append protocol₂) v.path) outputOracles :=
  (map₂ (Generic.Transcript.split protocol₁ protocol₂ v).1.path
    (Generic.Transcript.split protocol₁ protocol₂ v).2).comp
    (((map₁ (Generic.Transcript.split protocol₁ protocol₂ v).1).par
      (OracleMap.id
        (oracleMessageBundle _ (Generic.Transcript.split protocol₁ protocol₂ v).2.path))).comp
      (splitPathBundle (inputOracles := inputOracles) v))

/-- Compatibility when neither output map reads its input statement. The composite output map is
`appendOutputMap`, so it reads neither the input statement nor the intermediate one. -/
def OutputCompatibility.ofStatementFree (V₁ : OracleVerifier protocol₁ StmtIn StmtOut
    inputOracles middle)
    (V₂ : (path : Path protocol₁) → OracleVerifier (protocol₂ path) StmtOut U
      middle outputOracles)
    (map₁ : (v : ViewTranscript protocol₁) →
      OracleMap (pathBundle inputOracles protocol₁ v.path) middle)
    (h₁ : ∀ stmt, V₁.outputMap stmt = map₁)
    (map₂ : (path₁ : Path protocol₁) → (v : ViewTranscript (protocol₂ path₁)) →
      OracleMap (pathBundle middle (protocol₂ path₁) v.path) outputOracles)
    (h₂ : ∀ path₁ mid, (V₂ path₁).outputMap mid = map₂ path₁) :
    OutputCompatibility V₁ V₂ where
  outputMap _ := appendOutputMap map₁ map₂
  agrees stmt v data mid _ := by
    simp only [appendOutputMap, suffixRoute, h₁, h₂]
    rfl

section DecisionLemmas

variable (V₁ : OracleVerifier protocol₁ StmtIn StmtOut inputOracles middle)
  (V₂ : (path : Path protocol₁) → OracleVerifier (protocol₂ path) StmtOut U
    middle outputOracles)
  (compatible : OutputCompatibility V₁ V₂) (stmt : StmtIn)
  (v : ViewTranscript (protocol₁.append protocol₂))
  (data : (pathBundle inputOracles (protocol₁.append protocol₂) v.path).Data)

/-- A rejecting prefix decision makes the appended decision reject. Both interactions have run
before either decision; only the suffix decision is skipped. -/
theorem append_verifyWith_of_reject
    (h : V₁.verifyWith stmt (Generic.Transcript.split protocol₁ protocol₂ v).1
      ((prefixRoute (inputOracles := inputOracles) v).f data) = none) :
    (V₁.append V₂ compatible).verifyWith stmt v data = none := by
  rw [append_verifyWith, h]
  rfl

/-- An acceptance propagates: if the prefix decision accepts `mid` and the suffix
decision accepts `out` from `mid`, the appended decision accepts `out`. -/
theorem append_verifyWith_of_accept (mid : StmtOut)
    (out : U)
    (h : V₁.verifyWith stmt (Generic.Transcript.split protocol₁ protocol₂ v).1
      ((prefixRoute (inputOracles := inputOracles) v).f data) = some mid)
    (hrest : (V₂ (Generic.Transcript.split protocol₁ protocol₂ v).1.path).verifyWith mid
      (Generic.Transcript.split protocol₁ protocol₂ v).2 ((suffixRoute V₁ stmt v).f data) =
        some out) :
    (V₁.append V₂ compatible).verifyWith stmt v data = some out := by
  rw [append_verifyWith, h]
  exact hrest

end DecisionLemmas

end OracleVerifier

/-! ## Chains of stages -/

/-- The plan of a finite chain of passive oracle verifiers from the input statement type `StmtIn`
and the input oracle bundle `inputOracles` to the output statement type `StmtOut` and the output
oracle bundle `outputOracles`.

`nil` is the empty chain, whose output is its input. `cons protocol V draw rest` runs the protocol
`protocol`, whose challenges are answered by `draw`, and then, at each path `path` of `protocol`,
the chain `rest path`. The verifier `V` accepts a statement of type `StmtMid` with the oracle
bundle `middle`, which are the inputs of every `rest path`. Every `rest path` has the output types
of the whole chain. The draw is any probabilistic computation indexed by the challenge node.
Uniform sampling is not part of this type; a client that needs it states it separately. Statement
types lie in `Type`, and every oracle bundle of the chain has its queries in `Type`.
`StageChain.Compatibility` gives the evidence that composes the verifiers. -/
inductive StageChain :
    (StmtIn : Type) → OracleBundle → (StmtOut : Type) → OracleBundle → Type 1 where
  /-- No stages. -/
  | nil {StmtIn : Type} (inputOracles : OracleBundle) :
      StageChain StmtIn inputOracles StmtIn inputOracles
  /-- A first stage, then the remaining stages selected by its path. -/
  | cons {StmtIn : Type} {inputOracles : OracleBundle}
      (protocol : OracleProtocolSpec) {StmtMid : Type} {middle : OracleBundle}
      {StmtOut : Type} {outputOracles : OracleBundle}
      (verifier : OracleVerifier protocol StmtIn StmtMid inputOracles middle)
      (draw : (c : ChallengeNode oracleRoles protocol) → ProbComp (challengeSpec
        oracleRoles protocol c))
      (rest : (path : Path protocol) → StageChain StmtMid middle StmtOut outputOracles) :
      StageChain StmtIn inputOracles StmtOut outputOracles

namespace StageChain

/-- The composed protocol spec: the first stage's protocol spec, followed at each of its paths by
the composed protocol spec of the remaining stages. -/
def protocolSpec {StmtIn : Type} {inputOracles : OracleBundle} {StmtOut : Type}
    {outputOracles : OracleBundle} :
    StageChain StmtIn inputOracles StmtOut outputOracles → OracleProtocolSpec
  | .nil _ => .pure ⟨⟩
  | .cons protocol' _ _ rest => protocol'.append fun path' => (rest path').protocolSpec

/-- The verifier of no stages: it accepts the input statement and exports the inputs. -/
def nilVerifier {StmtIn : Type} (inputOracles : OracleBundle) :
    OracleVerifier (nil (StmtIn := StmtIn) inputOracles).protocolSpec
      StmtIn StmtIn inputOracles inputOracles where
  verify stmt _ := pure stmt
  outputMap _ _ := OracleMap.fst _ _

/-- The evidence type of a chain together with the composed verifier it determines. For no stages
there is no evidence. For a first stage, the evidence has two parts: evidence for the remaining
stages at each path, and a compatibility certificate between the first stage's verifier and the
composed verifiers of the rest. The composed verifier is their binary append. -/
def compose {StmtIn : Type} {inputOracles : OracleBundle} {StmtOut : Type}
    {outputOracles : OracleBundle} :
    (c : StageChain StmtIn inputOracles StmtOut outputOracles) →
      (E : Type 1) × (E → OracleVerifier c.protocolSpec StmtIn StmtOut inputOracles
        outputOracles)
  | .nil inputOracles => ⟨PUnit, fun _ => nilVerifier inputOracles⟩
  | .cons _ V _ rest =>
    ⟨(e : ∀ path, (rest path).compose.1) ×
        OracleVerifier.OutputCompatibility V fun path => (rest path).compose.2 (e path),
      fun e => V.append (protocol₂ := fun path => (rest path).protocolSpec)
        (fun path => (rest path).compose.2 (e.1 path)) e.2⟩

/-- The evidence that composes a chain: an output compatibility certificate at every stage
boundary. -/
abbrev Compatibility {StmtIn : Type} {inputOracles : OracleBundle} {StmtOut : Type}
    {outputOracles : OracleBundle}
    (c : StageChain StmtIn inputOracles StmtOut outputOracles) :
    Type 1 :=
  c.compose.1

/-- The composed passive oracle verifier of a chain with its compatibility evidence. -/
def verifier {StmtIn : Type} {inputOracles : OracleBundle} {StmtOut : Type}
    {outputOracles : OracleBundle}
    (c : StageChain StmtIn inputOracles StmtOut outputOracles) (e : c.Compatibility) :
    OracleVerifier c.protocolSpec StmtIn StmtOut inputOracles outputOracles :=
  c.compose.2 e

/-- The composed challenge implementation, which combines the stages' draws along the path of the
earlier stages. -/
def draw {StmtIn : Type} {inputOracles : OracleBundle} {StmtOut : Type}
    {outputOracles : OracleBundle} :
    (c : StageChain StmtIn inputOracles StmtOut outputOracles) →
      (ch : ChallengeNode oracleRoles c.protocolSpec) →
      ProbComp (challengeSpec oracleRoles c.protocolSpec ch)
  | .nil _, ch => ch.val.elim
  | .cons protocol _ draw₁ rest, ch =>
    combineDraw oracleRoles protocol (fun path => (rest path).protocolSpec) draw₁ (fun path =>
      (rest path).draw) ch

/-- The prover's coin queries answered by fresh coins, and the composed challenge queries answered
by the stages' draws. -/
def challengeImpl {StmtIn : Type} {inputOracles : OracleBundle} {StmtOut : Type}
    {outputOracles : OracleBundle}
    (c : StageChain StmtIn inputOracles StmtOut outputOracles) :
    QueryImpl (unifSpec + challengeSpec oracleRoles c.protocolSpec) ProbComp :=
  QueryImpl.id' unifSpec + QueryImpl.mk c.draw

/-- Run every stage's interaction against a prover of the composed protocol, then fold the
decisions. The verdict is the composed accepted statement with the composed output data, or
`none` if a decision rejects. -/
def run {StmtIn : Type} {inputOracles : OracleBundle} {StmtOut : Type}
    {outputOracles : OracleBundle}
    (c : StageChain StmtIn inputOracles StmtOut outputOracles) (e : c.Compatibility)
      (stmt : StmtIn)
      (data : inputOracles.Data)
    {ProverOut : OracleTranscript c.protocolSpec → Type}
    (prover : OracleProverStrategy unifSpec c.protocolSpec ProverOut) :
    ProbComp
      (Outcome oracleRoles c.protocolSpec ProverOut
        (OracleVerifier.Output StmtOut outputOracles)) :=
  simulateQ c.challengeImpl ((c.verifier e).run stmt data prover)

/-! ## Statement-free output maps -/

/-- Output maps that do not read the input statement, for every stage of a chain. At a first
stage, this is a map with the equation that the stage's output map is that map at every
statement, together with such maps for the remaining stages at each path. -/
def StatementFree {StmtIn : Type} {inputOracles : OracleBundle} {StmtOut : Type}
    {outputOracles : OracleBundle} :
    StageChain StmtIn inputOracles StmtOut outputOracles → Type
  | .nil _ => PUnit
  | @StageChain.cons _ inputOracles protocol _ middle _ _ V _ rest =>
    (map : (v : ViewTranscript protocol) →
        OracleMap (pathBundle inputOracles protocol v.path) middle) ×'
      (∀ stmt, V.outputMap stmt = map) ×' ∀ path, (rest path).StatementFree

/-- The composed output map of statement-free stage maps. For no stages it forwards the inputs;
otherwise it is `appendOutputMap` of the first stage's map and the composed map of the rest. -/
def StatementFree.map {StmtIn : Type} {inputOracles : OracleBundle} {StmtOut : Type}
    {outputOracles : OracleBundle} :
    (c : StageChain StmtIn inputOracles StmtOut outputOracles) → c.StatementFree →
      (v : ViewTranscript c.protocolSpec) →
        OracleMap (pathBundle inputOracles c.protocolSpec v.path) outputOracles
  | .nil _, _, _ => OracleMap.fst _ _
  | .cons _ _ _ rest, m, v =>
    OracleVerifier.appendOutputMap (protocol₂ := fun path => (rest path).protocolSpec) m.1
      (fun path₁ => StatementFree.map (rest path₁) (m.2.2 path₁)) v

/-- The compatibility evidence of statement-free stage maps, with the equation that the composed
verifier's output map is `StatementFree.map` at every statement. -/
def StatementFree.certify {StmtIn : Type} {inputOracles : OracleBundle} {StmtOut : Type}
    {outputOracles : OracleBundle} :
    (c : StageChain StmtIn inputOracles StmtOut outputOracles) → (m : c.StatementFree) →
      {e : c.Compatibility // ∀ stmt, (c.verifier e).outputMap stmt = StatementFree.map c m}
  | .nil _, _ => ⟨⟨⟩, fun _ => rfl⟩
  | .cons _ V _ rest, m =>
    ⟨⟨fun path => (certify (rest path) (m.2.2 path)).val,
      OracleVerifier.OutputCompatibility.ofStatementFree V _ m.1 m.2.1
        (fun path => StatementFree.map (rest path) (m.2.2 path))
        fun path => (certify (rest path) (m.2.2 path)).property⟩, fun _ => rfl⟩

/-- The compatibility evidence of statement-free stage maps. -/
abbrev StatementFree.compatibility {StmtIn : Type} {inputOracles : OracleBundle} {StmtOut : Type}
    {outputOracles : OracleBundle}
    {c : StageChain StmtIn inputOracles StmtOut outputOracles}
    (m : c.StatementFree) :
    c.Compatibility :=
  (StatementFree.certify c m).val

/-- With statement-free stage maps, the composed output map does not read the input statement. -/
theorem StatementFree.outputMap_eq {StmtIn : Type} {inputOracles : OracleBundle} {StmtOut : Type}
    {outputOracles : OracleBundle}
    {c : StageChain StmtIn inputOracles StmtOut outputOracles}
    (m : c.StatementFree)
    (stmt : StmtIn) : (c.verifier m.compatibility).outputMap stmt = StatementFree.map c m :=
  (StatementFree.certify c m).property stmt

section CompositionLemmas

variable {StmtIn : Type} {inputOracles : OracleBundle} {StmtOut : Type}
  {outputOracles : OracleBundle}
  (protocol' : OracleProtocolSpec) {StmtMid : Type} {middle : OracleBundle}
  (V : OracleVerifier protocol' StmtIn StmtMid inputOracles middle)
  (draw₁ : (c : ChallengeNode oracleRoles protocol') → ProbComp (challengeSpec
    oracleRoles protocol' c))
  (rest : (path : Path protocol') → StageChain StmtMid middle StmtOut outputOracles)
  (e : (path : Path protocol') → (rest path).Compatibility)
  (compatible : OracleVerifier.OutputCompatibility V fun path => (rest path).verifier (e path))

/-- The composed protocol of a chain with a first stage. -/
@[simp] theorem protocolSpec_cons :
    (cons protocol' V draw₁ rest).protocolSpec =
      protocol'.append fun path => (rest path).protocolSpec :=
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
      combineDraw oracleRoles protocol' (fun path => (rest path).protocolSpec) draw₁ fun path =>
        (rest path).draw := rfl

/-- The run of a chain with a first stage is the core run of a binary append. It appends that
stage's verifier and the composed rest, and the combined draws answer the challenges.
`OracleVerifier.run_append` splits it into the first stage's interaction, the rest's interaction,
the first decision and, after its acceptance only, the rest's decision. This is the split after
the first stage, not a split at an arbitrary stage. -/
theorem run_cons (stmt : StmtIn) (data : inputOracles.Data)
    {ProverOut : OracleTranscript (protocol'.append fun path => (rest path).protocolSpec) → Type}
    (prover : OracleProverStrategy unifSpec (protocol'.append fun path => (rest path).protocolSpec)
      ProverOut) :
    (cons protocol' V draw₁ rest).run ⟨e, compatible⟩ stmt data prover =
      simulateQ (QueryImpl.id' unifSpec + QueryImpl.mk
          (combineDraw oracleRoles protocol' (fun path => (rest path).protocolSpec) draw₁
            fun path =>
            (rest path).draw))
        ((V.append (fun path => (rest path).verifier (e path)) compatible).run stmt data prover) :=
          rfl

/-- A rejecting first decision makes the composed decision reject. The interactions of the
remaining stages have already run; only their decisions are skipped. -/
theorem verifyWith_cons_of_reject (stmt : StmtIn)
    (v : ViewTranscript (protocol'.append fun path' => (rest path').protocolSpec))
    (data : (pathBundle inputOracles (protocol'.append fun path' =>
      (rest path').protocolSpec) v.path).Data)
    (h : V.verifyWith stmt (Generic.Transcript.split protocol' _ v).1
      ((OracleVerifier.prefixRoute (inputOracles := inputOracles) v).f data) = none) :
    ((cons protocol' V draw₁ rest).verifier ⟨e, compatible⟩).verifyWith stmt v data = none :=
  OracleVerifier.append_verifyWith_of_reject V _ compatible stmt v data h

end CompositionLemmas

/-- With no stages, the composed decision accepts the input statement. -/
@[simp] theorem verifyWith_nil {StmtIn : Type} (inputOracles : OracleBundle)
    (e : (nil (StmtIn := StmtIn) inputOracles).Compatibility) (stmt : StmtIn)
    (v : ViewTranscript (nil (StmtIn := StmtIn) inputOracles).protocolSpec)
    (data : (pathBundle inputOracles (nil (StmtIn := StmtIn)
      inputOracles).protocolSpec v.path).Data) :
    ((nil (StmtIn := StmtIn) inputOracles).verifier e).verifyWith stmt v data = some stmt :=
  rfl

/-- With no stages, the composed output data is the input data. -/
@[simp] theorem outputData_nil {StmtIn : Type} (inputOracles : OracleBundle)
    (e : (nil (StmtIn := StmtIn) inputOracles).Compatibility) (stmt : StmtIn)
    (v : ViewTranscript (nil (StmtIn := StmtIn) inputOracles).protocolSpec)
    (data : (pathBundle inputOracles (nil (StmtIn := StmtIn)
      inputOracles).protocolSpec v.path).Data) :
    (((nil (StmtIn := StmtIn) inputOracles).verifier e).outputMap stmt
      v).f data =
      data.1 := rfl

/-- A chain of one stage decides as that stage: its composed decision is the stage's decision at
the split path, on the data that `prefixRoute` selects. -/
theorem verifyWith_one {StmtIn : Type} {inputOracles : OracleBundle}
    (protocol : OracleProtocolSpec) {StmtOut : Type} {middle : OracleBundle}
    (V : OracleVerifier protocol StmtIn StmtOut inputOracles middle)
    (draw₁ : (c : ChallengeNode oracleRoles protocol) → ProbComp (challengeSpec
      oracleRoles protocol c))
    (e : (path : Path protocol) → (nil (StmtIn := StmtOut)
      middle).Compatibility)
    (compatible : OracleVerifier.OutputCompatibility V fun path =>
      (nil (StmtIn := StmtOut) middle).verifier (e path))
    (stmt : StmtIn)
    (v : ViewTranscript (protocol.append fun _ => (nil (StmtIn := StmtOut)
      middle).protocolSpec))
    (data : (pathBundle inputOracles
      (protocol.append fun _ => (nil (StmtIn := StmtOut)
        middle).protocolSpec) v.path).Data) :
    ((cons protocol V draw₁ fun _ => nil middle).verifier ⟨e, compatible⟩).verifyWith
      stmt v data =
      V.verifyWith stmt (Generic.Transcript.split protocol _ v).1
        ((OracleVerifier.prefixRoute (inputOracles := inputOracles) v).f data) := by
  refine (OracleVerifier.append_verifyWith V _ compatible stmt v data).trans ?_
  cases V.verifyWith stmt (Generic.Transcript.split protocol _ v).1
      ((OracleVerifier.prefixRoute (inputOracles := inputOracles) v).f data) <;> rfl

/-! ## Invariants over a chain -/

/-- A property at every stage boundary of a chain. `P` gives it on the boundary statement type,
indexed by the paths of the stages up to that boundary. For a first stage, it is the property at
that stage's output at each of its paths, together with the properties of the remaining stages
there. The boundary before the first stage is not included. -/
def Boundaries (P : Type → Type) {StmtIn : Type} {inputOracles : OracleBundle} {StmtOut : Type}
    {outputOracles : OracleBundle} :
    StageChain StmtIn inputOracles StmtOut outputOracles → Type
  | .nil _ => PUnit
  | @StageChain.cons _ _ protocol StmtMid _ _ _ _ _ rest =>
    ((path' : Path protocol) → P StmtMid) × ((path' : Path protocol) →
      (rest path').Boundaries P)

/-- The property at the final boundary of a chain at a composed path. It is the entry property
for no stages, and otherwise the final property of the remaining stages at the split path. -/
def Boundaries.final {P : Type → Type} {StmtIn : Type} {inputOracles : OracleBundle}
    {StmtOut : Type} {outputOracles : OracleBundle} :
    (c : StageChain StmtIn inputOracles StmtOut outputOracles) → P StmtIn →
      c.Boundaries P → (path' : Path c.protocolSpec) → P StmtOut
  | .nil _, pre, _, _ => pre
  | .cons protocol _ _ rest, _, b, path' =>
    final (rest (Path.split protocol (fun path' => (rest path').protocolSpec) path').1)
      (b.1 (Path.split protocol (fun path' => (rest path').protocolSpec) path').1)
      (b.2 (Path.split protocol (fun path' => (rest path').protocolSpec) path').1)
      (Path.split protocol (fun path' => (rest path').protocolSpec) path').2

/-- The final property of a chain with a first stage at the path of a view transcript is the final
property of the remaining stages, read at the paths of the two parts of the split transcript. -/
theorem Boundaries.final_cons {P : Type → Type} {StmtIn : Type} {inputOracles : OracleBundle}
    {StmtMid : Type} {middle : OracleBundle} {StmtOut : Type} {outputOracles : OracleBundle}
    (protocol : OracleProtocolSpec)
    (V : OracleVerifier protocol StmtIn StmtMid inputOracles middle)
    (draw : (c : ChallengeNode oracleRoles protocol) → ProbComp (challengeSpec
      oracleRoles protocol c))
    (rest : (path : Path protocol) → StageChain StmtMid middle StmtOut outputOracles)
    (pre : P StmtIn) (b : (cons protocol V draw rest).Boundaries P)
    (v : ViewTranscript (cons protocol V draw rest).protocolSpec) :
    Boundaries.final (cons protocol V draw rest) pre b v.path =
      Boundaries.final
        (rest (Generic.Transcript.split protocol (fun path => (rest path).protocolSpec) v).1.path)
        (b.1 (Generic.Transcript.split protocol (fun path => (rest path).protocolSpec) v).1.path)
        (b.2 (Generic.Transcript.split protocol (fun path => (rest path).protocolSpec) v).1.path)
        (Generic.Transcript.split protocol (fun path => (rest path).protocolSpec) v).2.path :=
  congrArg (fun z : (path : Path protocol) × Path (rest path).protocolSpec =>
      Boundaries.final (rest z.1) (b.1 z.1) (b.2 z.1) z.2)
    (Generic.Transcript.split_paths_eq v).symm

/-- Every stage decision accepts a statement satisfying the predicate after it.
This holds from every input statement satisfying the predicate before it, at every view transcript
and bundle data. -/
def AcceptsDeterministically {StmtIn : Type} {inputOracles : OracleBundle} {StmtOut : Type}
    {outputOracles : OracleBundle} :
    (c : StageChain StmtIn inputOracles StmtOut outputOracles) → (StmtIn → Prop) →
      c.Boundaries (· → Prop) → Prop
  | .nil _, _, _ => True
  | .cons _ V _ rest, pre, b =>
    (∀ stmt, pre stmt → ∀ v data,
      ∃ mid, V.verifyWith stmt v data = some mid ∧ b.1 v.path mid) ∧
    ∀ path', (rest path').AcceptsDeterministically (b.1 path') (b.2 path')

/-- The chain lemma. Suppose every stage decision accepts a statement satisfying its boundary
predicate. The composed decision folds the stage decisions after all interactions. It then accepts
a statement satisfying the final predicate. -/
theorem verifyWith_accepts_of_deterministic {StmtIn : Type} {inputOracles : OracleBundle}
    {StmtOut : Type} {outputOracles : OracleBundle} :
    (c : StageChain StmtIn inputOracles StmtOut outputOracles) → (e : c.Compatibility) →
      (pre : StmtIn → Prop) →
      (b : c.Boundaries (· → Prop)) → c.AcceptsDeterministically pre b → (stmt : StmtIn)
        → pre stmt →
      (v : ViewTranscript c.protocolSpec) →
      (data : (pathBundle inputOracles c.protocolSpec v.path).Data) →
      ∃ out, (c.verifier e).verifyWith stmt v data = some out ∧
        Boundaries.final c pre b v.path out
  | .nil _, e, _, _, _, stmt, hstmt, v, data => ⟨stmt, verifyWith_nil _ e stmt v data, hstmt⟩
  | .cons protocol V _ rest, e, pre, b, h, stmt, hstmt, v, data => by
    let views := Generic.Transcript.split protocol (fun path => (rest path).protocolSpec) v
    obtain ⟨mid, hmid, hpred⟩ := h.1 stmt hstmt views.1
      ((OracleVerifier.prefixRoute (inputOracles := inputOracles) v).f data)
    obtain ⟨out, hout, hfinal⟩ := verifyWith_accepts_of_deterministic (rest views.1.path)
      (e.1 views.1.path) (b.1 views.1.path) (b.2 views.1.path) (h.2 views.1.path) mid hpred
      views.2 ((OracleVerifier.suffixRoute V stmt v).f data)
    refine ⟨out, OracleVerifier.append_verifyWith_of_accept V _ e.2 stmt v data mid out
      hmid hout, ?_⟩
    rw [Boundaries.final_cons]
    exact hfinal

/-! ## Splitting a chain at any stage

`StageChain.then` concatenates a chain `c` with a suffix `k`, which gives a chain at every leaf of
`c`. `StageChain.protocolSpec_then` states that the composed protocol spec of the concatenation is
the append of the composed protocol spec of `c` and the composed protocol specs of the suffix
chains. `StageChain.verifyOn_then` and `StageChain.outputOn_then` split the composed verifier of the
concatenation: on a run, it decides and exports output data as the append of the composed verifier
of `c` and the composed verifiers of the suffix chains. The concatenation and the two parts carry
their own compatibility evidence. The certificate at the boundary between `c` and the suffix is new
in the concatenation. The evidence of the concatenation is not built from the evidence of the parts.
-/

section Then


attribute [local implicit_reducible] projectPathAlong projectPathAlongLocalMap
  Displayed.LocalMap.toHom Displayed.LocalMap.toHomFun

/-- A chain to run after the chain `c`, given at every leaf of `c`, from the output types of `c`
to `StmtOut` and `outputOracles`. With no stages it is a chain from the input statement type and
the inputs. With a first stage it is a suffix of the remaining stages at each path of that stage.
`suffixAt` reads the chain at a leaf path, and `Suffix.ofFun` builds a suffix from a chain at
every leaf path. -/
def Suffix {StmtIn : Type} {inputOracles : OracleBundle} {StmtMid : Type} {middle : OracleBundle}
    (StmtOut : Type)
    (outputOracles : OracleBundle) :
    StageChain StmtIn inputOracles StmtMid middle → Type 1
  | .nil (StmtIn := StmtIn) inputOracles =>
    StageChain StmtIn inputOracles StmtOut outputOracles
  | .cons protocol _ _ rest => (path' : Path protocol) → (rest path').Suffix StmtOut outputOracles

/-- The chain of a suffix at a leaf path of `c`. It starts from the output statement type and the
output bundle of `c`. -/
def suffixAt {StmtIn : Type} {inputOracles : OracleBundle} {StmtOut : Type}
    {outputOracles : OracleBundle} {StmtMid : Type} {middle : OracleBundle} :
    (c : StageChain StmtIn inputOracles StmtMid middle) →
      c.Suffix StmtOut outputOracles → (path : Path c.protocolSpec) →
      StageChain StmtMid middle StmtOut outputOracles
  | .nil _, k, _ => k
  | .cons protocol _ _ rest, k, path =>
    (rest (Path.split protocol (fun path => (rest path).protocolSpec) path).1).suffixAt
      (k (Path.split protocol (fun path => (rest path).protocolSpec) path).1)
      (Path.split protocol (fun path => (rest path).protocolSpec) path).2

/-- Concatenation: the stages of `c`, followed at each leaf by the chain of the suffix there. -/
def «then» {StmtIn : Type} {inputOracles : OracleBundle} {StmtOut : Type}
    {outputOracles : OracleBundle} {StmtMid : Type} {middle : OracleBundle} :
    (c : StageChain StmtIn inputOracles StmtMid middle) →
      c.Suffix StmtOut outputOracles → StageChain StmtIn inputOracles StmtOut outputOracles
  | .nil _, k => k
  | .cons protocol' V draw rest, k => .cons protocol' V draw fun path => (rest path).then (k path)

/-- The composed protocol spec of a concatenation is the composed protocol spec of the prefix
chain, followed at each leaf by the composed protocol spec of the suffix there. -/
theorem protocolSpec_then {StmtIn : Type} {inputOracles : OracleBundle} {StmtOut : Type}
    {outputOracles : OracleBundle} {StmtMid : Type} {middle : OracleBundle} :
    (c : StageChain StmtIn inputOracles StmtMid middle) →
    (k : c.Suffix StmtOut outputOracles) →
      (c.then k).protocolSpec = c.protocolSpec.append fun path => (c.suffixAt k path).protocolSpec
  | .nil _, _ => rfl
  | .cons protocol _ _ rest, k =>
    (congrArg protocol.append (funext fun path => protocolSpec_then (rest path) (k path))).trans
      (append_append_split protocol (fun path => (rest path).protocolSpec)
        fun path q => ((rest path).suffixAt (k path) q).protocolSpec).symm

/-- Concatenating after no stages gives the suffix. -/
@[simp] theorem nil_then {StmtIn : Type} {StmtOut : Type} {outputOracles : OracleBundle}
    (inputOracles : OracleBundle)
    (k : (nil (StmtIn := StmtIn) inputOracles).Suffix StmtOut
      outputOracles) :
    (nil inputOracles).then k = k := rfl

/-- The suffix with no stages at every leaf. -/
def Suffix.nil {StmtIn : Type} {inputOracles : OracleBundle} {StmtMid : Type}
    {middle : OracleBundle} :
    (c : StageChain StmtIn inputOracles StmtMid middle) → c.Suffix StmtMid middle
  | .nil inputOracles => StageChain.nil inputOracles
  | .cons _ _ _ rest => fun path => Suffix.nil (rest path)

/-- Concatenating no stages at every leaf gives the chain. -/
@[simp] theorem then_suffixNil {StmtIn : Type} {inputOracles : OracleBundle} {StmtMid : Type}
    {middle : OracleBundle} :
    (c : StageChain StmtIn inputOracles StmtMid middle) → c.then (Suffix.nil c) = c
  | .nil _ => rfl
  | .cons protocol V draw rest => congrArg (cons protocol V draw)
    (funext fun path => then_suffixNil (rest path))

/-- The suffix with no stages has no stages at every leaf. -/
@[simp] theorem suffixAt_suffixNil {StmtIn : Type} {inputOracles : OracleBundle} {StmtMid : Type}
    {middle : OracleBundle} :
    (c : StageChain StmtIn inputOracles StmtMid middle) → (path : Path c.protocolSpec) →
      c.suffixAt (Suffix.nil c) path = .nil middle
  | .nil _, _ => rfl
  | .cons _ _ _ rest, _ => suffixAt_suffixNil (rest _) _


/-- The decision of a composed verifier does not depend on the compatibility evidence. -/
theorem verify_verifier {StmtIn : Type} {inputOracles : OracleBundle} {StmtOut : Type}
    {outputOracles : OracleBundle} :
    (c : StageChain StmtIn inputOracles StmtOut outputOracles) → (e e' : c.Compatibility) →
      (c.verifier e).verify = (c.verifier e').verify
  | .nil _, _, _ => rfl
  | .cons _ V _ rest, e, e' =>
    OracleVerifier.append_verify_congr V e.2 e'.2 fun path => verify_verifier (rest path)
      (e.1 path) (e'.1 path)

/-- The decision of a concatenation on a run, packaged with its statement type. This is the
induction behind `verifyOn_then`. -/
theorem then_verifyOn_sigma {StmtIn : Type} {inputOracles : OracleBundle} {StmtOut : Type}
    {outputOracles : OracleBundle} {StmtMid : Type} {middle : OracleBundle} :
    (c : StageChain StmtIn inputOracles StmtMid middle) →
    (k : c.Suffix StmtOut outputOracles) →
    (tr₁ : OracleTranscript c.protocolSpec) →
    (tr₂ : OracleTranscript (c.suffixAt k tr₁.path).protocolSpec) →
    (tr : OracleTranscript (c.then k).protocolSpec) →
    HEq tr (Generic.Transcript.append c.protocolSpec
      (fun path => (c.suffixAt k path).protocolSpec) tr₁ tr₂) →
    ∀ (e : (c.then k).Compatibility) (e₁ : c.Compatibility)
      (ek : (c.suffixAt k tr₁.path).Compatibility) (stmt : StmtIn) (data : inputOracles.Data),
      (⟨_, ((c.then k).verifier e).verifyOn stmt data tr⟩ :
        (β : Type) × Option β) =
      ⟨_, ((c.verifier e₁).verifyOn stmt data tr₁).bind fun mid =>
        ((c.suffixAt k tr₁.path).verifier ek).verifyOn mid
          ((c.verifier e₁).outputOn stmt data tr₁) tr₂⟩
  | .nil _, k, tr₁, tr₂, tr, h => by
    obtain rfl : tr = tr₂ := eq_of_heq h
    intro e e₁ ek stmt data
    exact congrArg (Sigma.mk _) (congrFun (congrFun (congrFun
      (OracleVerifier.verifyOn_eq_of_verify_eq (verify_verifier k e ek)) stmt) data) tr)
  | .cons protocol V draw rest, k, tr₁, tr₂, tr, h => by
    obtain ⟨trA, trB, rfl⟩ : ∃ a b, tr₁ = Generic.Transcript.append protocol (fun path =>
      (rest path).protocolSpec) a b :=
      ⟨_, _, (Generic.Transcript.append_split _ _ tr₁).symm⟩
    obtain ⟨trA', trC, rfl⟩ :
        ∃ a b, tr = Generic.Transcript.append protocol
          (fun path => ((rest path).then (k path)).protocolSpec)
          a b :=
      ⟨_, _, (Generic.Transcript.append_split _ _ tr).symm⟩
    have hz := Generic.Transcript.split_path_append protocol
      (fun path => (rest path).protocolSpec) trA trB
    obtain ⟨tr₂', htr₂⟩ : ∃ x : OracleTranscript
        ((rest trA.path).suffixAt (k trA.path) trB.path).protocolSpec, HEq tr₂ x :=
      ⟨_, (cast_heq (congrArg (fun z : (path : Path protocol) × Path (rest path).protocolSpec =>
        OracleTranscript ((rest z.1).suffixAt (k z.1) z.2).protocolSpec) hz) tr₂).symm⟩
    have hTA := Generic.Transcript.append_append_heq protocol (fun path => (rest path).protocolSpec)
      (fun path q => ((rest path).suffixAt (k path) q).protocolSpec) trA trB tr₂ tr₂' htr₂
    obtain ⟨hA, hC⟩ := Generic.Transcript.eq_and_heq_of_append_heq
      (funext fun path => protocolSpec_then (rest path) (k path)) (h.trans hTA)
    subst trA'
    have ih := then_verifyOn_sigma (rest trA.path) (k trA.path) trB tr₂' trC hC
    intro e e₁ ek stmt data
    obtain ⟨ek', hek⟩ : ∃ x : ((rest trA.path).suffixAt (k trA.path) trB.path).Compatibility,
        HEq ek x :=
      ⟨_, (cast_heq (congrArg (fun z : (path : Path protocol) × Path (rest path).protocolSpec =>
        ((rest z.1).suffixAt (k z.1) z.2).Compatibility) hz) ek).symm⟩
    have hct := OracleVerifier.append_verifyOn_bind
      (Y := fun path q => OracleTranscript ((rest path).suffixAt (k path) q).protocolSpec ×
        ((rest path).suffixAt (k path) q).Compatibility)
      (Z := fun _ _ _ => StmtOut)
      V (fun path => (rest path).verifier (e₁.1 path)) e₁.2
      (fun path q y mid d => (((rest path).suffixAt (k path) q).verifier y.2).verifyOn mid d y.1)
      stmt data trA trB (tr₂, ek) (tr₂', ek')
      (heq_prod_mk (Y₁ := fun z : (path : Path protocol) × Path (rest path).protocolSpec =>
          OracleTranscript ((rest z.1).suffixAt (k z.1) z.2).protocolSpec)
        (Y₂ := fun z : (path : Path protocol) × Path (rest path).protocolSpec =>
          ((rest z.1).suffixAt (k z.1) z.2).Compatibility) hz htr₂ hek)
    have hl := OracleVerifier.append_verifyOn_sigma V
      (fun path => ((rest path).then (k path)).verifier (e.1 path)) e.2 stmt data trA trC
    refine hl.trans (Eq.trans ?_ hct.symm)
    exact sigma_bind_congr rfl _ fun m =>
      ih (e.1 trA.path) (e₁.1 trA.path) ek' m (V.outputOn stmt data trA)


/-- On a run that the composed verifier accepts, the composed output data does not depend on the
compatibility evidence. -/
theorem outputOn_eq_of_accepts {StmtIn : Type} {inputOracles : OracleBundle} {StmtOut : Type}
    {outputOracles : OracleBundle} :
    (c : StageChain StmtIn inputOracles StmtOut outputOracles) → (e e' : c.Compatibility) →
      (stmt : StmtIn) →
    (data : inputOracles.Data) → (tr : OracleTranscript c.protocolSpec) →
    (∃ out, (c.verifier e).verifyOn stmt data tr = some out) →
    (c.verifier e).outputOn stmt data tr = (c.verifier e').outputOn stmt data tr
  | .nil _, _, _, _, _, _, _ => rfl
  | .cons protocol V _ rest, e, e', stmt, data, tr, hacc => by
    obtain ⟨trA, trB, rfl⟩ : ∃ a b, tr = Generic.Transcript.append protocol (fun path =>
      (rest path).protocolSpec) a b :=
      ⟨_, _, (Generic.Transcript.append_split _ _ tr).symm⟩
    obtain ⟨out, hout⟩ := hacc
    obtain ⟨out', -, hout'⟩ := exists_eq_some_of_sigma_eq
      (OracleVerifier.append_verifyOn_sigma V (fun path => (rest path).verifier (e.1 path))
        e.2 stmt data trA trB) hout
    obtain ⟨m, ho, hout'⟩ := Option.bind_eq_some_iff.mp hout'
    exact ((OracleVerifier.append_outputOn V _ e.2 stmt data trA trB m ho).trans
      (outputOn_eq_of_accepts (rest trA.path) (e.1 _) (e'.1 _) m
        (V.outputOn stmt data trA) trB ⟨out', hout'⟩)).trans
      (OracleVerifier.append_outputOn V _ e'.2 stmt data trA trB m ho).symm

/-- The output data of a concatenation on a run, once the prefix chain accepts `mid` and the
suffix chain accepts from `mid`, is the output data of the suffix chain. This is the statement
behind `outputOn_then`. -/
theorem then_outputOn_of_accepts {StmtIn : Type} {inputOracles : OracleBundle} {StmtOut : Type}
    {outputOracles : OracleBundle} {StmtMid : Type} {middle : OracleBundle} :
    (c : StageChain StmtIn inputOracles StmtMid middle) →
    (k : c.Suffix StmtOut outputOracles) →
    (tr₁ : OracleTranscript c.protocolSpec) →
    (tr₂ : OracleTranscript (c.suffixAt k tr₁.path).protocolSpec) →
    (tr : OracleTranscript (c.then k).protocolSpec) →
    HEq tr (Generic.Transcript.append c.protocolSpec
      (fun path' => (c.suffixAt k path').protocolSpec) tr₁ tr₂) →
    ∀ (e : (c.then k).Compatibility) (e₁ : c.Compatibility)
      (ek : (c.suffixAt k tr₁.path).Compatibility) (stmt : StmtIn) (data : inputOracles.Data)
      (mid : StmtMid), (c.verifier e₁).verifyOn stmt data tr₁ = some mid →
      (∃ out, ((c.suffixAt k tr₁.path).verifier ek).verifyOn mid
        ((c.verifier e₁).outputOn stmt data tr₁) tr₂ = some out) →
      ((c.then k).verifier e).outputOn stmt data tr =
        ((c.suffixAt k tr₁.path).verifier ek).outputOn mid
          ((c.verifier e₁).outputOn stmt data tr₁) tr₂
  | .nil _, k, tr₁, tr₂, tr, h => by
    obtain rfl : tr = tr₂ := eq_of_heq h
    intro e e₁ ek stmt data mid hmid hacc
    obtain rfl : mid = stmt := (Option.some.inj hmid).symm
    exact (outputOn_eq_of_accepts k ek e _ _ _ hacc).symm
  | .cons protocol V _ rest, k, tr₁, tr₂, tr, h => by
    intro e e₁ ek stmt data mid hmid hacc
    obtain ⟨trA, trB, rfl⟩ : ∃ a b, tr₁ = Generic.Transcript.append protocol (fun path' =>
      (rest path').protocolSpec) a b :=
      ⟨_, _, (Generic.Transcript.append_split _ _ tr₁).symm⟩
    obtain ⟨trA', trC, rfl⟩ :
        ∃ a b, tr = Generic.Transcript.append protocol (fun path' => ((rest path').then
          (k path')).protocolSpec) a b :=
      ⟨_, _, (Generic.Transcript.append_split _ _ tr).symm⟩
    have hz := Generic.Transcript.split_path_append protocol
      (fun path' => (rest path').protocolSpec) trA trB
    obtain ⟨tr₂', htr₂⟩ : ∃ x : OracleTranscript
        ((rest trA.path).suffixAt (k trA.path) trB.path).protocolSpec, HEq tr₂ x :=
      ⟨_, (cast_heq (congrArg (fun z : (path' : Path protocol) × Path (rest path').protocolSpec =>
        OracleTranscript ((rest z.1).suffixAt (k z.1) z.2).protocolSpec) hz) tr₂).symm⟩
    have hTA := Generic.Transcript.append_append_heq protocol
      (fun path' => (rest path').protocolSpec)
      (fun path' q => ((rest path').suffixAt (k path') q).protocolSpec) trA trB tr₂ tr₂' htr₂
    obtain ⟨hA, hC⟩ := Generic.Transcript.eq_and_heq_of_append_heq
      (funext fun path' => protocolSpec_then (rest path') (k path')) (h.trans hTA)
    subst trA'
    obtain ⟨ek', hek⟩ : ∃ x : ((rest trA.path).suffixAt (k trA.path) trB.path).Compatibility,
        HEq ek x :=
      ⟨_, (cast_heq (congrArg (fun z : (path' : Path protocol) × Path (rest path').protocolSpec =>
        ((rest z.1).suffixAt (k z.1) z.2).Compatibility) hz) ek).symm⟩
    obtain ⟨mid', hmid', hsupp⟩ := exists_eq_some_of_sigma_eq
      (OracleVerifier.append_verifyOn_sigma V (fun path' => (rest path').verifier (e₁.1 path'))
        e₁.2 stmt data trA trB) hmid
    obtain ⟨m, ho, hsupp⟩ := Option.bind_eq_some_iff.mp hsupp
    have hd := OracleVerifier.append_outputOn V (fun path' => (rest path').verifier (e₁.1 path'))
      e₁.2 stmt data trA trB m ho
    have hX : (⟨Path.split protocol (fun path' => (rest path').protocolSpec)
        (Generic.Transcript.append protocol (fun path' => (rest path').protocolSpec) trA trB).path,
        (tr₂, ek, mid, ((cons protocol V _ rest).verifier e₁).outputOn stmt data
          (Generic.Transcript.append protocol (fun path' => (rest path').protocolSpec) trA trB))⟩ :
        (z : (path' : Path protocol) × Path (rest path').protocolSpec) ×
          OracleTranscript ((rest z.1).suffixAt (k z.1) z.2).protocolSpec ×
          ((rest z.1).suffixAt (k z.1) z.2).Compatibility × StmtMid × middle.Data) =
        ⟨⟨trA.path, trB.path⟩, (tr₂', ek', mid',
          ((rest trA.path).verifier (e₁.1 _)).outputOn m (V.outputOn stmt data trA) trB)⟩ :=
      Sigma.ext hz (heq_tuple4
        (Y₁ := fun z : (path' : Path protocol) × Path (rest path').protocolSpec =>
          OracleTranscript ((rest z.1).suffixAt (k z.1) z.2).protocolSpec)
        (Y₂ := fun z : (path' : Path protocol) × Path (rest path').protocolSpec =>
          ((rest z.1).suffixAt (k z.1) z.2).Compatibility)
        (Y₃ := fun _ => StmtMid) (Y₄ := fun _ => middle.Data) hz htr₂ hek hmid'
        (heq_of_eq hd))
    have hacc' := (congrArg (fun X : (z : (path' : Path protocol) × Path
      (rest path').protocolSpec) ×
          OracleTranscript ((rest z.1).suffixAt (k z.1) z.2).protocolSpec ×
          ((rest z.1).suffixAt (k z.1) z.2).Compatibility × StmtMid × middle.Data =>
        ∃ out, (((rest X.1.1).suffixAt (k X.1.1) X.1.2).verifier
          X.2.2.1).verifyOn X.2.2.2.1 X.2.2.2.2 X.2.1 = some out) hX).mp hacc
    refine (OracleVerifier.append_outputOn V (fun path' => ((rest path').then (k path')).verifier
      (e.1 path'))
      e.2 stmt data trA trC m ho).trans ((then_outputOn_of_accepts (rest trA.path) (k trA.path)
        trB tr₂' trC hC (e.1 _) (e₁.1 _) ek' m (V.outputOn stmt data trA) mid' hsupp
        hacc').trans ?_)
    exact eq_of_heq <| HEq.symm <| congr_arg_heq
      (fun X : (z : (path' : Path protocol) × Path (rest path').protocolSpec) ×
          OracleTranscript ((rest z.1).suffixAt (k z.1) z.2).protocolSpec ×
          ((rest z.1).suffixAt (k z.1) z.2).Compatibility × StmtMid × middle.Data =>
        (((rest X.1.1).suffixAt (k X.1.1) X.1.2).verifier X.2.2.1).outputOn X.2.2.2.1
          X.2.2.2.2 X.2.1) hX


/-- The suffix that runs the chain `k path` at each leaf path `path` of `c`. -/
def Suffix.ofFun {StmtIn : Type} {inputOracles : OracleBundle} {StmtOut : Type}
    {outputOracles : OracleBundle} {StmtMid : Type} {middle : OracleBundle} :
    (c : StageChain StmtIn inputOracles StmtMid middle) →
      ((path' : Path c.protocolSpec) → StageChain StmtMid middle StmtOut outputOracles) →
      c.Suffix StmtOut outputOracles
  | .nil _, k => k ⟨⟩
  | .cons protocol _ _ rest, k => fun path₁ => Suffix.ofFun (rest path₁) fun path₂ =>
    k (Path.append protocol (fun path' => (rest path').protocolSpec) path₁ path₂)

/-- The suffix built from a chain at every leaf path gives back that chain at each leaf path. -/
@[simp] theorem suffixAt_ofFun {StmtIn : Type} {inputOracles : OracleBundle} {StmtOut : Type}
    {outputOracles : OracleBundle} {StmtMid : Type} {middle : OracleBundle} :
    (c : StageChain StmtIn inputOracles StmtMid middle) →
    (k : (path : Path c.protocolSpec) → StageChain StmtMid middle StmtOut outputOracles) →
    (path : Path c.protocolSpec) → c.suffixAt (Suffix.ofFun c k) path = k path
  | .nil _, _, ⟨⟩ => rfl
  | .cons protocol _ _ rest, k, path =>
    (suffixAt_ofFun (rest _) _ _).trans
      (congrArg k (Path.append_split protocol (fun path => (rest path).protocolSpec) path))

/-- Split a stage chain at any stage, for the final decision. The composed verifier of the
concatenation `c.then k` decides on a run `tr` as the append of the composed verifier of `c` and the
composed verifiers of the suffix chains decides on the corresponding run of the appended protocol.
The hypothesis `h` transports `tr` along `protocolSpec_then`. The concatenation and the two parts
carry their own compatibility evidence, and the decision does not depend on it. -/
theorem verifyOn_then {StmtIn : Type} {inputOracles : OracleBundle} {StmtOut : Type}
    {outputOracles : OracleBundle} {StmtMid : Type} {middle : OracleBundle}
    (c : StageChain StmtIn inputOracles StmtMid middle)
    (k : c.Suffix StmtOut outputOracles) (e : (c.then k).Compatibility)
    (e₁ : c.Compatibility) (ek : (path : Path c.protocolSpec) → (c.suffixAt k path).Compatibility)
    (compatible : OracleVerifier.OutputCompatibility (c.verifier e₁)
      fun path => (c.suffixAt k path).verifier (ek path))
    (stmt : StmtIn) (data : inputOracles.Data) (tr₁ : OracleTranscript c.protocolSpec)
    (tr₂ : OracleTranscript (c.suffixAt k tr₁.path).protocolSpec)
    (tr : OracleTranscript (c.then k).protocolSpec)
    (h : HEq tr (Generic.Transcript.append c.protocolSpec
      (fun path => (c.suffixAt k path).protocolSpec) tr₁ tr₂)) :
    ((c.then k).verifier e).verifyOn stmt data tr =
      ((c.verifier e₁).append (fun path => (c.suffixAt k path).verifier (ek path))
        compatible).verifyOn
        stmt data (Generic.Transcript.append c.protocolSpec
          (fun path => (c.suffixAt k path).protocolSpec)
          tr₁ tr₂) := by
  have hl := then_verifyOn_sigma c k tr₁ tr₂ tr h e e₁ (ek tr₁.path) stmt data
  have hr := OracleVerifier.append_verifyOn_sigma (c.verifier e₁)
    (fun path => (c.suffixAt k path).verifier (ek path)) compatible stmt data tr₁ tr₂
  exact eq_of_heq (Sigma.mk.inj_iff.mp (hl.trans hr.symm)).2

/-- Split a stage chain at any stage, for the output data. On a run that the concatenation
accepts, the composed verifier of `c.then k` exports the same output data as the append of the
composed verifier of `c` and the composed verifiers of the suffix chains on the corresponding run
of the appended protocol. -/
theorem outputOn_then {StmtIn : Type} {inputOracles : OracleBundle} {StmtOut : Type}
    {outputOracles : OracleBundle} {StmtMid : Type} {middle : OracleBundle}
    (c : StageChain StmtIn inputOracles StmtMid middle)
    (k : c.Suffix StmtOut outputOracles) (e : (c.then k).Compatibility)
    (e₁ : c.Compatibility) (ek : (path : Path c.protocolSpec) → (c.suffixAt k path).Compatibility)
    (compatible : OracleVerifier.OutputCompatibility (c.verifier e₁)
      fun path => (c.suffixAt k path).verifier (ek path))
    (stmt : StmtIn) (data : inputOracles.Data) (tr₁ : OracleTranscript c.protocolSpec)
    (tr₂ : OracleTranscript (c.suffixAt k tr₁.path).protocolSpec)
    (tr : OracleTranscript (c.then k).protocolSpec)
    (h : HEq tr (Generic.Transcript.append c.protocolSpec
      (fun path => (c.suffixAt k path).protocolSpec) tr₁ tr₂))
    (hacc : ∃ out, ((c.then k).verifier e).verifyOn stmt data tr = some out) :
    ((c.then k).verifier e).outputOn stmt data tr =
      ((c.verifier e₁).append (fun path => (c.suffixAt k path).verifier (ek path))
        compatible).outputOn
        stmt data (Generic.Transcript.append c.protocolSpec
          (fun path => (c.suffixAt k path).protocolSpec)
          tr₁ tr₂) := by
  obtain ⟨out, hout⟩ := hacc
  obtain ⟨out', -, hout'⟩ := exists_eq_some_of_sigma_eq
    (then_verifyOn_sigma c k tr₁ tr₂ tr h e e₁ (ek tr₁.path) stmt data) hout
  obtain ⟨mid, ho, hout'⟩ := Option.bind_eq_some_iff.mp hout'
  exact (then_outputOn_of_accepts c k tr₁ tr₂ tr h e e₁ (ek tr₁.path) stmt data mid ho
    ⟨out', hout'⟩).trans (OracleVerifier.append_outputOn (c.verifier e₁)
      (fun path => (c.suffixAt k path).verifier (ek path)) compatible stmt data tr₁ tr₂ mid
        ho).symm


end Then

end StageChain

end Interactive
