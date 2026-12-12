/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import ArkLib.Interactive.StageChain
public import ArkLib.Interactive.Oracle.Accepts

/-!
# Composed stage chains

This file bundles a `StageChain` with its compatibility evidence and the statement its verifier
accepts, and builds such chains from stages, so that a protocol written as a chain needs no
hand-written compatibility certificate.

A `StageChain` composes stages by appending their verifiers, and each boundary needs an
`OracleVerifier.OutputCompatibility` certificate. A `StageChain.Composed` carries these
certificates and an `OracleVerifier.Accepts` record for the whole chain. `cons` builds the
certificate of a new first stage from the stage's own `Accepts` record
(`OutputCompatibility.ofQueried`) and the record of the composed chain from both, so the evidence
grows with the chain.

## Main definitions

* `StageChain.Composed`: a stage chain with its `Compatibility` and its `OracleVerifier.Accepts`.
* `StageChain.Composed.nil`, `StageChain.Composed.cons`: the empty chain, which accepts its input
  statement, and a first stage before a composed chain at each of its paths.
* `StageChain.Composed.consFree`, `StageChain.Composed.Free`: `cons` for stages whose output maps
  do not read the statement, and the evidence that a chain is of this kind.
* `StageChain.Composed.lift`: a composed chain lifted through an oracle statement lens
  (`OracleVerifier.liftContext`), followed by a composed chain at each path.
* `StageChain.Composed.iterate n seg tail`: `n` chain segments before `tail`.
* `StageChain.UniformStage`, `StageChain.Composed.ofFinThen`: `iterate` where each segment is one
  stage.
* `StageChain.Composed.iterateDownFree seg tail tailFree k`: the count-down iteration, the chain
  after `k` calls of the segment builders `seg` in front of the `Free` chain `tail`, indexed by
  `k : ℕ` and returned with its `Free` evidence.
* `StageChain.Composed.consFreeSeg`: the segment that puts one `consFree` stage in front of a
  `Free` chain.
* `StageChain.Composed.append`, `StageChain.Composed.appendFree`: one composed chain, then
  another whose input types are the first chain's output types, with the boundary certificate of
  `cons` or of `consFree`.
* `StageChain.Composed.appendFree_free`: the `Free` evidence of `appendFree`.

## Main statements

* `StageChain.Composed.iterate_zero`, `StageChain.Composed.iterate_succ`: unfolding `iterate`.
* `StageChain.Composed.iterateDownFree_zero`, `StageChain.Composed.iterateDownFree_succ`:
  unfolding the count-down iteration.
* `StageChain.Composed.protocolSpec_append`, `StageChain.Composed.draw_append`,
  `StageChain.Composed.verifier_append`, `StageChain.Composed.out_append`,
  `StageChain.Composed.outputData_append`: the protocol, draws, verifier, designated output
  statement and output data of an appended chain in terms of its two parts.
* `StageChain.Composed.chain_appendFree`, `StageChain.Composed.verifier_appendFree`,
  `StageChain.Composed.outputMap_appendFree`, `StageChain.Composed.outputData_appendFree`:
  `appendFree` builds the chain of `append`, with the statement-free output map
  `appendOutputMap` and the same output data.

## Implementation notes

Through `cons`, a query to the composite output oracles first runs the accepted-statement program
of every earlier stage, since each boundary recomputes its intermediate statement. `consFree`
uses `OutputCompatibility.ofStatementFree` instead, which skips that program: a query then makes
only the queries of the composed output maps (`appendOutputMap`). Use it for stages whose output
maps ignore the statement. `Free` records only that the output maps ignore the statement, not
how many queries they make; a chain of single-query maps, such as Sum-check's, answers each query
with one query to its input oracles.

`append c₁ c₂` is `cons` with the whole chain `c₁` as its first stage, as `lift` treats a lifted
chain. Its protocol, draws and verifier are then the binary appends of those of `c₁` and `c₂` by
definition, and the security of the appended chain follows from that of its parts through the
`cons` case of the chain theorems (`StageChain.Provers.append`,
`StageChain.RbrSoundnessStages.append` and `StageChain.RbrKnowledgeStages.append`). The flat
concatenation `StageChain.then` builds the same stages without nesting, but a `Composed` chain
would then need a new certificate at every boundary of `c₁`, between its stage and the stages of
`c₁` after it followed by `c₂`. The certificates of `c₁` relate its stages to the stages after
them in `c₁` alone, and `StageChain.verifyOn_then` and `StageChain.outputOn_then` relate the two
only on data, not on the queries that an `OutputCompatibility` certificate answers.

`iterate` indexes statements and bundles by the `n + 1` boundaries, as
`StmtIn : Fin (n + 1) → Type`. Segment `i` turns a chain from boundary `i.succ` into a chain from
boundary `i.castSucc`, so the chain is built from the tail backwards, and a segment may itself be
several stages.

A composed chain carries its output statement type and output bundle as indices, so
`ofFinThen n st tail` has the output types of `tail` by definition, also at symbolic `n`.

`iterateDownFree` serves protocols whose input type depends on how many stages remain, such as
Sum-check, where the input oracle is a polynomial in as many variables as rounds remain. Its
boundary `k : ℕ` is the chain after `k` segments, and segment `k` turns the chain at boundary `k`
into the chain at boundary `k + 1`. The families are indexed by `ℕ` rather than by
`Fin (n + 1)`, so the chain at boundary `k + 1` unfolds by definition to segment `k` in front of the
chain at boundary `k`. `iterate` instead reindexes its families by `Fin.succ` at each step, so a
family such as `fun i : Fin (n + 1) => input (n - i)` needs casts between `n - i.succ + 1` and
`n - i`. The count-down form has none.
-/

@[expose] public section

namespace Interactive
open Interaction
open PFunctor FreeM Interaction.TwoParty.Lens OracleComp

/-- A stage chain from `StmtIn` and `B` to `StmtOut` and `outputOracles`, with its compatibility
evidence and what its composed verifier accepts. -/
structure StageChain.Composed (StmtIn : Type) (B : OracleBundle)
    (StmtOut : Type) (outputOracles : OracleBundle) : Type 1 where
  /-- The stages. -/
  chain : StageChain StmtIn B StmtOut outputOracles
  /-- The compatibility evidence at every stage boundary. -/
  compatibility : chain.Compatibility
  /-- What the composed verifier accepts. -/
  accepts : OracleVerifier.Accepts (chain.verifier compatibility)

namespace StageChain.Composed

variable {StmtOut : Type} {outputOracles : OracleBundle}

/-- The composed verifier of a composed chain. -/
abbrev verifier {StmtIn : Type} {B : OracleBundle}
    (c : StageChain.Composed StmtIn B StmtOut outputOracles) :
    OracleVerifier c.chain.protocolSpec StmtIn StmtOut B outputOracles :=
  c.chain.verifier c.compatibility

/-- The accepted statement of a composed chain, from the statement, view and path data. -/
abbrev out {StmtIn : Type} {B : OracleBundle}
    (c : StageChain.Composed StmtIn B StmtOut outputOracles) :=
  c.accepts.out

/-- The empty chain. It accepts its input statement. -/
def nil {StmtIn : Type} (B : OracleBundle) : StageChain.Composed StmtIn B StmtIn B where
  chain := .nil B
  compatibility := ⟨⟩
  accepts :=
    { out stmt _ _ := stmt
      outQ stmt _ := pure stmt
      simulateQ_outQ _ _ _ := rfl
      accepted _ _ _ _ h := (Option.some.inj h).symm }

/-- **A first stage, then a composed chain at each of its paths.** The first stage is a verifier
with what it accepts. The compatibility certificate is `OutputCompatibility.ofAccepts`, so the
first stage's accepted statement may depend on query answers and the rest may read it in its
output maps. The whole chain accepts what the rest accepts from the first stage's accepted
statement, with the data routed by `prefixRoute` and `suffixRoute`. -/
def cons {StmtIn : Type} {B : OracleBundle} (protocol : OracleProtocolSpec) {StmtMid : Type}
    {middle : OracleBundle} (V : OracleVerifier protocol StmtIn StmtMid B middle)
    (draw : (c : ChallengeNode oracleRoles protocol) → ProbComp (challengeSpec
      oracleRoles protocol c))
    (acc : OracleVerifier.Accepts V)
    (rest : (path' : Path protocol) → StageChain.Composed StmtMid middle StmtOut
      outputOracles) :
    StageChain.Composed StmtIn B StmtOut outputOracles where
  chain := .cons protocol V draw fun path' => (rest path').chain
  compatibility := ⟨fun path' => (rest path').compatibility,
    OracleVerifier.OutputCompatibility.ofAccepts _ _ acc⟩
  accepts :=
    { out stmt v data :=
        (rest (Generic.Transcript.split protocol _ v).1.path).out
          (acc.out stmt (Generic.Transcript.split _ _ v).1
            ((OracleVerifier.prefixRoute (protocol₂ := fun path' => (rest path').chain.protocolSpec)
              v).f data))
          (Generic.Transcript.split _ _ v).2
          ((OracleVerifier.suffixRoute (protocol₂ := fun path' => (rest path').chain.protocolSpec)
            V stmt v).f
            data)
      outQ stmt v := do
        let m ← simulateQ
          (OracleVerifier.prefixRoute (protocol₂ := fun path' => (rest path').chain.protocolSpec)
            v).impl
          (acc.outQ stmt (Generic.Transcript.split _ _ v).1)
        simulateQ
          (OracleVerifier.suffixRoute (protocol₂ := fun path' => (rest path').chain.protocolSpec)
            V stmt v).impl
          ((rest _).accepts.outQ m (Generic.Transcript.split _ _ v).2)
      simulateQ_outQ stmt v data := (OracleMap.simulate_bind_route _ _ data _ _).trans (by
        rw [acc.simulateQ_outQ]
        exact (rest _).accepts.simulateQ_outQ _ _ _)
      accepted stmt v data t h := by
        erw [StageChain.verifier_cons, OracleVerifier.append_verifyWith] at h
        obtain ⟨m, hr, h⟩ := Option.bind_eq_some_iff.mp h
        cases acc.accepted _ _ _ _ hr
        exact (rest _).accepts.accepted _ _ _ _ h }

/-- **Lifting.** A composed chain, treated as one stage and lifted through an oracle statement
lens with `OracleVerifier.liftContext`, then a composed chain at each path. The lifted stage
accepts the lens's lift of the inner accepted statement (`OracleVerifier.Accepts.lift`). -/
abbrev lift {StmtIn Si InnerOut : Type} {Bo Bi outputsI : OracleBundle}
    (inner : StageChain.Composed Si Bi InnerOut outputsI) {OuterOut : Type}
    {outputsO : OracleBundle}
    (lens : OracleStatementLens inner.chain.protocolSpec StmtIn Si OuterOut InnerOut Bo Bi outputsO
      outputsI)
    (rest : (path : Path inner.chain.protocolSpec) →
      StageChain.Composed OuterOut outputsO StmtOut outputOracles) :
    StageChain.Composed StmtIn Bo StmtOut outputOracles :=
  .cons inner.chain.protocolSpec (inner.verifier.liftContext lens) inner.chain.draw
    (inner.accepts.lift lens) rest

/-! ### Statement-free boundaries -/

/-- A composed chain whose composed output map does not read the input statement. -/
structure Free {StmtIn : Type} {B : OracleBundle}
    (c : StageChain.Composed StmtIn B StmtOut outputOracles) where
  /-- The composed output map. -/
  map : (v : ViewTranscript c.chain.protocolSpec) →
    OracleMap (pathBundle B c.chain.protocolSpec v.path) outputOracles
  /-- The composed verifier's output map is `map` at every statement. -/
  eq : ∀ stmt, c.verifier.outputMap stmt = map

/-- The empty chain forwards its inputs whatever the statement. -/
def nil_free {StmtIn : Type} (B : OracleBundle) :
    (nil (StmtIn := StmtIn) B).Free :=
  ⟨fun _ => OracleMap.fst _ _, fun _ => rfl⟩

/-- **A boundary with no queried statement.** `StageChain.Composed.cons` with the certificate
`OutputCompatibility.ofStatementFree` instead of `ofQueried`, for a first verifier whose output map
`map` does not read the statement and a rest that is `Free` at every path. The composite output map
is `appendOutputMap`, so a query to an output oracle makes the queries of `map` and of the rest's
output map, while `ofQueried` first runs the first stage's accepted-statement program. The chain
accepts what `cons` accepts, since the two composites decide alike. -/
def consFree {StmtIn : Type} {B : OracleBundle} (protocol : OracleProtocolSpec) {StmtMid : Type}
    {middle : OracleBundle} (V : OracleVerifier protocol StmtIn StmtMid B middle)
    (draw : (c : ChallengeNode oracleRoles protocol) → ProbComp (challengeSpec
      oracleRoles protocol c))
    (acc : OracleVerifier.Accepts V)
    (map : (v : ViewTranscript protocol) → OracleMap (pathBundle B protocol v.path) middle)
    (hmap : ∀ stmt, V.outputMap stmt = map)
    (rest : (path : Path protocol) → StageChain.Composed StmtMid middle StmtOut
      outputOracles)
    (free : ∀ path, (rest path).Free) :
    StageChain.Composed StmtIn B StmtOut outputOracles where
  chain := .cons protocol V draw fun path => (rest path).chain
  compatibility := ⟨fun path => (rest path).compatibility,
    OracleVerifier.OutputCompatibility.ofStatementFree V _ map hmap (fun path => (free path).map)
      fun path => (free path).eq⟩
  accepts := OracleVerifier.Accepts.ofVerify (V := (cons protocol V draw acc rest).verifier) rfl
    (cons protocol V draw acc rest).accepts

/-- A `consFree` chain is itself `Free`, so `consFree` composes. -/
def consFree_free {StmtIn : Type} {B : OracleBundle} (protocol : OracleProtocolSpec)
    {StmtMid : Type}
    {middle : OracleBundle} (V : OracleVerifier protocol StmtIn StmtMid B middle)
    (draw : (c : ChallengeNode oracleRoles protocol) → ProbComp (challengeSpec
      oracleRoles protocol c))
    (acc : OracleVerifier.Accepts V)
    (map : (v : ViewTranscript protocol) → OracleMap (pathBundle B protocol v.path) middle)
    (hmap : ∀ stmt, V.outputMap stmt = map)
    (rest : (path : Path protocol) → StageChain.Composed StmtMid middle StmtOut
      outputOracles)
    (free : ∀ path, (rest path).Free) :
    (consFree protocol V draw acc map hmap rest free).Free :=
  ⟨OracleVerifier.appendOutputMap (protocol₂ := fun path => (rest path).chain.protocolSpec) map
    fun path => (free path).map, fun _ => rfl⟩

/-! ### Iteration -/

/-- `n` chain segments, then the chain `tail`. Segment `i` turns a chain from boundary `i.succ`
into a chain from boundary `i.castSucc`, so a segment can itself be a chain of stages. -/
def iterate : (n : ℕ) → {StmtIn : Fin (n + 1) → Type} → {B : Fin (n + 1) → OracleBundle} →
    ((i : Fin n) → StageChain.Composed (StmtIn i.succ) (B i.succ) StmtOut outputOracles →
      StageChain.Composed (StmtIn i.castSucc) (B i.castSucc) StmtOut outputOracles) →
    StageChain.Composed (StmtIn (Fin.last n)) (B (Fin.last n)) StmtOut outputOracles →
      StageChain.Composed (StmtIn 0) (B 0) StmtOut outputOracles
  | 0, _, _, _, tail => tail
  | n + 1, StmtIn, B, seg, tail =>
    seg 0 (iterate n (StmtIn := StmtIn ∘ Fin.succ) (B := B ∘ Fin.succ) (fun i => seg i.succ) tail)

/-- Zero segments followed by `tail` is `tail`. -/
@[simp] theorem iterate_zero {StmtIn : Fin 1 → Type} {B : Fin 1 → OracleBundle}
    (seg : (i : Fin 0) → StageChain.Composed (StmtIn i.succ) (B i.succ)
      StmtOut outputOracles →
      StageChain.Composed (StmtIn i.castSucc) (B i.castSucc) StmtOut outputOracles)
    (tail : StageChain.Composed (StmtIn (Fin.last 0)) (B (Fin.last 0))
      StmtOut outputOracles) :
    iterate 0 seg tail = tail := rfl

/-- `n + 1` segments followed by `tail` is segment `0` applied to the remaining `n` segments,
reindexed by `Fin.succ`, followed by `tail`. -/
theorem iterate_succ (n : ℕ) {StmtIn : Fin (n + 2) → Type} {B : Fin (n + 2) → OracleBundle}
    (seg : (i : Fin (n + 1)) → StageChain.Composed (StmtIn i.succ) (B i.succ)
      StmtOut outputOracles →
      StageChain.Composed (StmtIn i.castSucc) (B i.castSucc) StmtOut outputOracles)
    (tail : StageChain.Composed (StmtIn (Fin.last (n + 1))) (B (Fin.last (n + 1)))
      StmtOut outputOracles) :
    iterate (n + 1) seg tail =
      seg 0 (iterate n (StmtIn := StmtIn ∘ Fin.succ) (B := B ∘ Fin.succ) (fun i => seg i.succ)
        tail) :=
  rfl

section iterateDown

variable {StmtIn : ℕ → Type} {B : ℕ → OracleBundle}

/-- **Count-down iteration.** The chain after `k` calls of the segment builders in front of
`tail`. Boundary `k` has input statement `StmtIn k` and input bundle `B k`, and `seg k` turns the
chain at boundary `k` into the chain at boundary `k + 1`, usually by putting stages in front
(`consFreeSeg`). So `iterateDownFree seg tail tailFree (k + 1)` is `seg k` applied to the
iteration at `k` by definition, which lets a protocol whose input type depends on the number of
remaining stages be written without casts. `iterate` is the `Fin`-indexed counterpart, which
counts boundaries from the front.

Each boundary carries the chain together with its `Free` evidence, because `consFree` needs the
evidence of the chain it puts a stage in front of. A boundary that `consFreeSeg` introduces uses
`OutputCompatibility.ofStatementFree`, so a query to the output oracles does not rerun the
verifier in front of that boundary. A chain that starts from `.nil` and is built only by
`consFreeSeg` therefore answers each output query without rerunning any of its verifiers. This
does not extend to an arbitrary `tail`: a boundary inside `tail` built with
`OutputCompatibility.ofQueried` still recomputes its accepted statement. Since a builder may add
no stage, `k` counts calls of `seg` and need not be the number of stages. -/
def iterateDownFree
    (seg : (k : ℕ) → (t : StageChain.Composed (StmtIn k) (B k) StmtOut outputOracles) → t.Free →
      (c : StageChain.Composed (StmtIn (k + 1)) (B (k + 1)) StmtOut outputOracles) × c.Free)
    (tail : StageChain.Composed (StmtIn 0) (B 0) StmtOut outputOracles) (tailFree : tail.Free) :
    (k : ℕ) → (c : StageChain.Composed (StmtIn k) (B k) StmtOut outputOracles) × c.Free
  | 0 => ⟨tail, tailFree⟩
  | k + 1 => seg k (iterateDownFree seg tail tailFree k).1 (iterateDownFree seg tail tailFree k).2

/-- With no segments left, the statement-free count-down iteration is `tail`. -/
@[simp] theorem iterateDownFree_zero
    (seg : (k : ℕ) → (t : StageChain.Composed (StmtIn k) (B k) StmtOut outputOracles) → t.Free →
      (c : StageChain.Composed (StmtIn (k + 1)) (B (k + 1)) StmtOut outputOracles) × c.Free)
    (tail : StageChain.Composed (StmtIn 0) (B 0) StmtOut outputOracles) (tailFree : tail.Free) :
    iterateDownFree seg tail tailFree 0 = ⟨tail, tailFree⟩ := rfl

/-- With `k + 1` segments left, the statement-free count-down iteration is segment `k` applied to
the iteration with `k` segments left. -/
theorem iterateDownFree_succ
    (seg : (k : ℕ) → (t : StageChain.Composed (StmtIn k) (B k) StmtOut outputOracles) → t.Free →
      (c : StageChain.Composed (StmtIn (k + 1)) (B (k + 1)) StmtOut outputOracles) × c.Free)
    (tail : StageChain.Composed (StmtIn 0) (B 0) StmtOut outputOracles) (tailFree : tail.Free)
    (k : ℕ) :
    iterateDownFree seg tail tailFree (k + 1) =
      seg k (iterateDownFree seg tail tailFree k).1 (iterateDownFree seg tail tailFree k).2 :=
  rfl

end iterateDown

/-- **One `consFree` stage as a segment.** The stage `V`, then the `Free` chain `t` at every path,
with the `Free` evidence `consFree_free` of the result. This is the segment shape that
`iterateDownFree` takes, for protocols whose later stages do not depend on the first stage's
path. -/
def consFreeSeg {StmtIn : Type} {B : OracleBundle} (protocol : OracleProtocolSpec) {StmtMid : Type}
    {middle : OracleBundle} (V : OracleVerifier protocol StmtIn StmtMid B middle)
    (draw : (c : ChallengeNode oracleRoles protocol) → ProbComp (challengeSpec
      oracleRoles protocol c))
    (acc : OracleVerifier.Accepts V)
    (map : (v : ViewTranscript protocol) → OracleMap (pathBundle B protocol v.path) middle)
    (hmap : ∀ stmt, V.outputMap stmt = map)
    (t : StageChain.Composed StmtMid middle StmtOut outputOracles) (ht : t.Free) :
    (c : StageChain.Composed StmtIn B StmtOut outputOracles) × c.Free :=
  ⟨consFree protocol V draw acc map hmap (fun _ => t) (fun _ => ht),
    consFree_free protocol V draw acc map hmap (fun _ => t) (fun _ => ht)⟩

/-! ### Appending composed chains -/

section append

variable {StmtIn StmtMid : Type} {B middle : OracleBundle}

/-- **One composed chain, then another.** The chain `c₁`, run as one stage, then the chain `c₂` at
every path of `c₁`. The input types of `c₂` are the output types of `c₁`. This is `cons` with the
composed verifier of `c₁` as the first stage and what `c₁` accepts as its certificate. The
protocol, the draws and the verifier are therefore the binary appends of those of `c₁` and `c₂` by
definition (`protocolSpec_append`, `draw_append`, `verifier_append`). The boundary certificate is
`OutputCompatibility.ofAccepts`: a query to the output oracles first runs the accepted-statement
program of `c₁`. `appendFree` builds the same chain without that program when both parts are
`Free`. -/
def append (c₁ : StageChain.Composed StmtIn B StmtMid middle)
    (c₂ : StageChain.Composed StmtMid middle StmtOut outputOracles) :
    StageChain.Composed StmtIn B StmtOut outputOracles :=
  cons c₁.chain.protocolSpec c₁.verifier c₁.chain.draw c₁.accepts fun _ => c₂

/-- **One `Free` composed chain, then another.** `append` with the certificate
`OutputCompatibility.ofStatementFree` of `consFree` at the boundary, for chains whose composed
output maps do not read the statement. A query to the output oracles makes only the queries of the
two composed output maps (`outputMap_appendFree`), and the result is again `Free`
(`appendFree_free`). The chain itself is that of `append` (`chain_appendFree`). The provers and
security certificates of `append` therefore serve it too. -/
def appendFree (c₁ : StageChain.Composed StmtIn B StmtMid middle) (h₁ : c₁.Free)
    (c₂ : StageChain.Composed StmtMid middle StmtOut outputOracles) (h₂ : c₂.Free) :
    StageChain.Composed StmtIn B StmtOut outputOracles :=
  consFree c₁.chain.protocolSpec c₁.verifier c₁.chain.draw c₁.accepts h₁.map h₁.eq (fun _ => c₂)
    fun _ => h₂

/-- Appending two `Free` chains with `appendFree` gives a `Free` chain. The result can be appended
again with `appendFree` and can be the tail of `iterateDownFree`. -/
def appendFree_free (c₁ : StageChain.Composed StmtIn B StmtMid middle) (h₁ : c₁.Free)
    (c₂ : StageChain.Composed StmtMid middle StmtOut outputOracles) (h₂ : c₂.Free) :
    (appendFree c₁ h₁ c₂ h₂).Free :=
  consFree_free c₁.chain.protocolSpec c₁.verifier c₁.chain.draw c₁.accepts h₁.map h₁.eq
    (fun _ => c₂)
    fun _ => h₂

variable (c₁ : StageChain.Composed StmtIn B StmtMid middle)
  (c₂ : StageChain.Composed StmtMid middle StmtOut outputOracles)

/-- `append` and `appendFree` build the same chain of stages. They differ only in the boundary
certificate. -/
@[simp] theorem chain_appendFree (h₁ : c₁.Free) (h₂ : c₂.Free) :
    (appendFree c₁ h₁ c₂ h₂).chain = (c₁.append c₂).chain :=
  rfl

/-- The protocol of an appended chain is the protocol of `c₁`, followed at every path by the
protocol of `c₂`. -/
theorem protocolSpec_append :
    (c₁.append c₂).chain.protocolSpec = c₁.chain.protocolSpec.append fun _ =>
    c₂.chain.protocolSpec :=
  rfl

/-- The draws of an appended chain combine the draws of `c₁` with those of `c₂`. -/
theorem draw_append :
    (c₁.append c₂).chain.draw =
      combineDraw oracleRoles c₁.chain.protocolSpec (fun _ => c₂.chain.protocolSpec) c₁.chain.draw
        fun _ => c₂.chain.draw :=
  rfl

/-- The verifier of an appended chain is the binary append of the verifiers of `c₁` and `c₂`,
with the certificate given by what `c₁` accepts. -/
theorem verifier_append :
    (c₁.append c₂).verifier =
      c₁.verifier.append (fun _ => c₂.verifier)
        (OracleVerifier.OutputCompatibility.ofAccepts _ _ c₁.accepts) :=
  rfl

/-- The verifier of a statement-free appended chain is the binary append of the verifiers of `c₁`
and `c₂`, with the certificate built from their statement-free output maps. -/
theorem verifier_appendFree (h₁ : c₁.Free) (h₂ : c₂.Free) :
    (appendFree c₁ h₁ c₂ h₂).verifier =
      c₁.verifier.append (fun _ => c₂.verifier)
        (OracleVerifier.OutputCompatibility.ofStatementFree _ _ h₁.map h₁.eq (fun _ => h₂.map)
          fun _ => h₂.eq) :=
  rfl

/-- The designated output statement of an appended chain is that of `c₂`, computed from the
designated output statement of `c₁`. The view and the data are split between the two parts by
`Generic.Transcript.split`, `prefixRoute` and `suffixRoute`. Like every `out`, it is defined on
every transcript, including those the verifier rejects. `OracleVerifier.append_verifyWith` gives
the decision, and with it the condition under which `c₂` runs from the statement of `c₁`. -/
theorem out_append (stmt : StmtIn) (v : ViewTranscript (c₁.append c₂).chain.protocolSpec)
    (data : (pathBundle B (c₁.append c₂).chain.protocolSpec v.path).Data) :
    (c₁.append c₂).out stmt v data =
      c₂.out
        (c₁.out stmt (Generic.Transcript.split c₁.chain.protocolSpec
          (fun _ => c₂.chain.protocolSpec) v).1
          ((OracleVerifier.prefixRoute (protocol₂ := fun _ => c₂.chain.protocolSpec) v).f data))
        (Generic.Transcript.split c₁.chain.protocolSpec (fun _ => c₂.chain.protocolSpec) v).2
        ((OracleVerifier.suffixRoute (protocol₂ := fun _ => c₂.chain.protocolSpec) c₁.verifier stmt
          v).f data) :=
  rfl

/-- A statement-free appended chain has the designated output statement of `append`, on every
transcript. The two chains also make the same decision, since `OracleVerifier.append` takes its
decision from the component verifiers alone and only its output map from the certificate. -/
theorem out_appendFree (h₁ : c₁.Free) (h₂ : c₂.Free) :
    (appendFree c₁ h₁ c₂ h₂).out = (c₁.append c₂).out :=
  rfl

/-- The output data of an appended chain is the output data of `c₂`, at the designated output
statement of `c₁`, on the data that `suffixRoute` hands to `c₂`. -/
theorem outputData_append (stmt : StmtIn) (v : ViewTranscript (c₁.append c₂).chain.protocolSpec)
    (data : (pathBundle B (c₁.append c₂).chain.protocolSpec v.path).Data) :
    ((c₁.append c₂).verifier.outputMap stmt v).f data =
      (c₂.verifier.outputMap
          (c₁.out stmt
            (Generic.Transcript.split c₁.chain.protocolSpec (fun _ => c₂.chain.protocolSpec) v).1
            ((OracleVerifier.prefixRoute (protocol₂ := fun _ => c₂.chain.protocolSpec) v).f data))
          (Generic.Transcript.split c₁.chain.protocolSpec (fun _ => c₂.chain.protocolSpec) v).2).f
        ((OracleVerifier.suffixRoute (protocol₂ := fun _ => c₂.chain.protocolSpec) c₁.verifier stmt
          v).f data) :=
  rfl

/-- The output map of a statement-free appended chain is `appendOutputMap` of the composed output
maps of the two parts, at every statement. It reads neither the input statement nor the designated
output statement of `c₁`. -/
theorem outputMap_appendFree (h₁ : c₁.Free) (h₂ : c₂.Free) (stmt : StmtIn) :
    (appendFree c₁ h₁ c₂ h₂).verifier.outputMap stmt =
      OracleVerifier.appendOutputMap (protocol₂ := fun _ => c₂.chain.protocolSpec) h₁.map
        fun _ => h₂.map :=
  rfl

/-- The output data of a statement-free appended chain is that of `append`: the output data of
`c₂` on the data that `suffixRoute` hands to it, at any statement of `c₂`, in particular at the
designated output statement of `c₁`. -/
theorem outputData_appendFree (h₁ : c₁.Free) (h₂ : c₂.Free) (stmt : StmtIn)
    (v : ViewTranscript (c₁.append c₂).chain.protocolSpec)
    (data : (pathBundle B (c₁.append c₂).chain.protocolSpec v.path).Data) :
    ((appendFree c₁ h₁ c₂ h₂).verifier.outputMap stmt v).f data =
      ((c₁.append c₂).verifier.outputMap stmt v).f data := by
  rw [outputMap_appendFree, outputData_append, h₂.eq]
  simp only [OracleVerifier.appendOutputMap, OracleVerifier.suffixRoute, h₁.eq]
  rfl

end append

end StageChain.Composed

/-- Stage `i` of `n` uniform stages: a protocol with a verifier from `StmtIn i.castSucc` and
`B i.castSucc` to `StmtIn i.succ` and `B i.succ` at every path, its challenge draws, and what the
verifier accepts. -/
structure StageChain.UniformStage {n : ℕ} (StmtIn : Fin (n + 1)
    → Type)
    (B : Fin (n + 1) → OracleBundle) (i : Fin n) where
  /-- The stage's protocol. -/
  protocol : OracleProtocolSpec
  /-- The stage's verifier. -/
  verifier : OracleVerifier protocol (StmtIn i.castSucc) (StmtIn i.succ)
    (B i.castSucc) (B i.succ)
  /-- The stage's challenge draws. -/
  draw : (c : ChallengeNode oracleRoles protocol) →
    ProbComp (challengeSpec oracleRoles protocol c)
  /-- What the stage's verifier accepts. -/
  accepts : OracleVerifier.Accepts verifier

namespace StageChain.UniformStage

variable {StmtOut : Type} {outputOracles : OracleBundle}

/-- A uniform stage as a chain segment: the stage, then `tail` at every path. -/
abbrev seg {n : ℕ} {StmtIn : Fin (n + 1) → Type} {B : Fin (n + 1) → OracleBundle} {i : Fin n}
    (st : StageChain.UniformStage StmtIn B i)
    (tail : StageChain.Composed (StmtIn i.succ) (B i.succ) StmtOut outputOracles) :
    StageChain.Composed (StmtIn i.castSucc) (B i.castSucc) StmtOut outputOracles :=
  .cons st.protocol st.verifier st.draw st.accepts fun _ => tail

/-- A uniform stage at index `i.succ`, seen at index `i` of the shifted families. -/
abbrev shift {n : ℕ} {StmtIn : Fin (n + 2) → Type} {B : Fin (n + 2) → OracleBundle} {i : Fin n}
    (st : StageChain.UniformStage StmtIn B i.succ) :
    StageChain.UniformStage (StmtIn ∘ Fin.succ) (B ∘ Fin.succ) i :=
  ⟨st.protocol, st.verifier, st.draw, st.accepts⟩

end StageChain.UniformStage

namespace StageChain.Composed

variable {StmtOut : Type} {outputOracles : OracleBundle}

/-- `n` uniform stages, then the chain `tail`. -/
abbrev ofFinThen (n : ℕ) {StmtIn : Fin (n + 1) → Type} {B : Fin (n + 1) → OracleBundle}
    (st : (i : Fin n) → StageChain.UniformStage StmtIn B i)
    (tail : StageChain.Composed (StmtIn (Fin.last n)) (B (Fin.last n))
      StmtOut outputOracles) :
    StageChain.Composed (StmtIn 0) (B 0) StmtOut outputOracles :=
  iterate n (fun i => (st i).seg) tail

/-- Zero uniform stages followed by `tail` is `tail`. -/
theorem ofFinThen_zero {StmtIn : Fin 1 → Type} {B : Fin 1 → OracleBundle}
    (st : (i : Fin 0) → StageChain.UniformStage StmtIn B i)
    (tail : StageChain.Composed (StmtIn (Fin.last 0)) (B (Fin.last 0))
      StmtOut outputOracles) :
    ofFinThen 0 st tail = tail := rfl

/-- `n + 1` uniform stages followed by `tail` is stage `0` as a segment, followed by the
remaining `n` stages, shifted to the families reindexed by `Fin.succ`, and then `tail`. -/
theorem ofFinThen_succ (n : ℕ) {StmtIn : Fin (n + 2) → Type} {B : Fin (n + 2) → OracleBundle}
    (st : (i : Fin (n + 1)) → StageChain.UniformStage StmtIn B i)
    (tail : StageChain.Composed (StmtIn (Fin.last (n + 1))) (B (Fin.last (n + 1)))
      StmtOut outputOracles) :
    ofFinThen (n + 1) st tail = (st 0).seg (ofFinThen n (fun i => (st i.succ).shift) tail) :=
  rfl

end StageChain.Composed

end Interactive
