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
* `StageChain.Composed.iterateDown seg tail k`: the count-down iteration, a chain with `k` segments
  left before `tail`, indexed by `k : ℕ`.
* `StageChain.Composed.iterateDownFree`, `StageChain.Composed.consFreeSeg`: `iterateDown` for
  segments that keep a chain `Free`, returning each chain with its `Free` evidence, and the
  segment that puts one `consFree` stage in front.

## Main statements

* `StageChain.Composed.iterate_zero`, `StageChain.Composed.iterate_succ`: unfolding `iterate`.
* `OracleVerifier.Accepts.comapInputs`: transport `OracleVerifier.Accepts` through
  `OracleVerifier.comapInputs`.
* `StageChain.Composed.iterateDown_zero`, `StageChain.Composed.iterateDown_succ` and their
  `iterateDownFree` versions: unfolding the count-down iterations.

## Implementation notes

Through `cons`, a query to the composite output oracles first runs the accepted-statement program
of every earlier stage, since each boundary recomputes its intermediate statement. `consFree`
uses `OutputCompatibility.ofStatementFree` instead, and a query then costs one query. Use it for
stages whose output maps ignore the statement.

`iterate` indexes statements and bundles by the `n + 1` boundaries, as
`StmtIn : Fin (n + 1) → Type`. Segment `i` turns a chain from boundary `i.succ` into a chain from
boundary `i.castSucc`, so the chain is built from the tail backwards, and a segment may itself be
several stages.

A composed chain carries its output statement type and output bundle as indices, so
`ofFinThen n st tail` has the output types of `tail` by definition, also at symbolic `n`.

`iterateDown` serves protocols whose input type depends on how many stages remain, such as
Sum-check, where the input oracle is a polynomial in as many variables as rounds remain. Its
boundary `k : ℕ` is the chain with `k` segments left, and segment `k` turns the chain at boundary
`k` into the chain at boundary `k + 1`. The families are indexed by `ℕ` rather than by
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
    OracleVerifier c.chain.protocol StmtIn StmtOut B outputOracles :=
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
with what it accepts. The compatibility certificate is `OutputCompatibility.ofQueried`, so the
first stage's accepted statement may depend on query answers and the rest may read it in its
output maps. The whole chain accepts what the rest accepts from the first stage's accepted
statement, with the data routed by `prefixRoute` and `suffixRoute`. -/
def cons {StmtIn : Type} {B : OracleBundle} (protocol : OracleProtocol) {StmtMid : Type}
    {middle : OracleBundle} (V : OracleVerifier protocol StmtIn StmtMid B middle)
    (draw : (c : ChallengeNode oracleRoles protocol) → ProbComp (challengeSpec
      oracleRoles protocol c))
    (acc : OracleVerifier.Accepts V)
    (rest : (path' : Path protocol) → StageChain.Composed StmtMid middle StmtOut
      outputOracles) :
    StageChain.Composed StmtIn B StmtOut outputOracles where
  chain := .cons protocol V draw fun path' => (rest path').chain
  compatibility := ⟨fun path' => (rest path').compatibility,
    OracleVerifier.OutputCompatibility.ofQueried _ _
      (fun stmt v => acc.outQ stmt (Generic.Transcript.split _ _ v).1)
      (fun stmt v => acc.out stmt (Generic.Transcript.split _ _ v).1)
      (fun _ _ _ => acc.simulateQ_outQ _ _ _) fun _ _ _ _ h => acc.accepted _ _ _ _ h⟩
  accepts :=
    { out stmt v data :=
        (rest (Generic.Transcript.split protocol _ v).1.path).out
          (acc.out stmt (Generic.Transcript.split _ _ v).1
            ((OracleVerifier.prefixRoute (protocol₂ := fun path' => (rest path').chain.protocol)
              v).f data))
          (Generic.Transcript.split _ _ v).2
          ((OracleVerifier.suffixRoute (protocol₂ := fun path' => (rest path').chain.protocol)
            V stmt v).f
            data)
      outQ stmt v := do
        let m ← simulateQ
          (OracleVerifier.prefixRoute (protocol₂ := fun path' => (rest path').chain.protocol)
            v).impl
          (acc.outQ stmt (Generic.Transcript.split _ _ v).1)
        simulateQ
          (OracleVerifier.suffixRoute (protocol₂ := fun path' => (rest path').chain.protocol)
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
    (lens : OracleStatementLens inner.chain.protocol StmtIn Si OuterOut InnerOut Bo Bi outputsO
      outputsI)
    (rest : (path : Path inner.chain.protocol) →
      StageChain.Composed OuterOut outputsO StmtOut outputOracles) :
    StageChain.Composed StmtIn Bo StmtOut outputOracles :=
  .cons inner.chain.protocol (inner.verifier.liftContext lens) inner.chain.draw
    (inner.accepts.lift lens) rest

/-! ### Statement-free boundaries -/

/-- A composed chain whose composed output map does not read the input statement. -/
structure Free {StmtIn : Type} {B : OracleBundle}
    (c : StageChain.Composed StmtIn B StmtOut outputOracles) where
  /-- The composed output map. -/
  map : (v : ViewTranscript c.chain.protocol) →
    OracleMap (pathBundle B c.chain.protocol v.path) outputOracles
  /-- The composed verifier's output map is `map` at every statement. -/
  eq : ∀ stmt, c.verifier.outputMap stmt = map

/-- The empty chain forwards its inputs whatever the statement. -/
def nil_free {StmtIn : Type} (B : OracleBundle) :
    (nil (StmtIn := StmtIn) B).Free :=
  ⟨fun _ => OracleMap.fst _ _, fun _ => rfl⟩

/-- **A boundary with no queried statement.** `StageChain.Composed.cons` with the certificate
`OutputCompatibility.ofStatementFree` instead of `ofQueried`, for a first verifier whose output map
`map` does not read the statement and a rest that is `Free` at every path. The composite output map
is `appendOutputMap`, so a query to an output oracle makes one query, while `ofQueried` first runs
the first stage's accepted-statement program. The chain accepts what `cons` accepts, since the two
composites decide alike. -/
def consFree {StmtIn : Type} {B : OracleBundle} (protocol : OracleProtocol) {StmtMid : Type}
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
def consFree_free {StmtIn : Type} {B : OracleBundle} (protocol : OracleProtocol) {StmtMid : Type}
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
  ⟨OracleVerifier.appendOutputMap (protocol₂ := fun path => (rest path).chain.protocol) map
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

/-- **Count-down iteration.** The chain with `k` segments left before `tail`. Boundary `k` has
input statement `StmtIn k` and input bundle `B k`, and segment `k` turns the chain at boundary `k`
into the chain at boundary `k + 1` by putting stages in front. So `iterateDown seg tail (k + 1)` is
`seg k (iterateDown seg tail k)` by definition, which lets a protocol whose input type depends on
the number of remaining stages be written without casts. `iterate` is the `Fin`-indexed
counterpart, which counts boundaries from the front. -/
def iterateDown {StmtIn : ℕ → Type} {B : ℕ → OracleBundle}
    (seg : (k : ℕ) → StageChain.Composed (StmtIn k) (B k) StmtOut outputOracles →
      StageChain.Composed (StmtIn (k + 1)) (B (k + 1)) StmtOut outputOracles)
    (tail : StageChain.Composed (StmtIn 0) (B 0) StmtOut outputOracles) :
    (k : ℕ) → StageChain.Composed (StmtIn k) (B k) StmtOut outputOracles
  | 0 => tail
  | k + 1 => seg k (iterateDown seg tail k)

section iterateDown

variable {StmtIn : ℕ → Type} {B : ℕ → OracleBundle}

/-- With no segments left, the count-down iteration is `tail`. -/
@[simp] theorem iterateDown_zero
    (seg : (k : ℕ) → StageChain.Composed (StmtIn k) (B k) StmtOut outputOracles →
      StageChain.Composed (StmtIn (k + 1)) (B (k + 1)) StmtOut outputOracles)
    (tail : StageChain.Composed (StmtIn 0) (B 0) StmtOut outputOracles) :
    iterateDown seg tail 0 = tail := rfl

/-- With `k + 1` segments left, the count-down iteration is segment `k` in front of the iteration
with `k` segments left. -/
theorem iterateDown_succ
    (seg : (k : ℕ) → StageChain.Composed (StmtIn k) (B k) StmtOut outputOracles →
      StageChain.Composed (StmtIn (k + 1)) (B (k + 1)) StmtOut outputOracles)
    (tail : StageChain.Composed (StmtIn 0) (B 0) StmtOut outputOracles) (k : ℕ) :
    iterateDown seg tail (k + 1) = seg k (iterateDown seg tail k) := rfl

/-- **Count-down iteration of statement-free segments.** `iterateDown` for segments that take a
`Free` chain to a `Free` chain, such as `consFreeSeg`. Each boundary carries the chain together
with its `Free` evidence, because `consFree` needs the evidence of the chain it puts a stage in
front of. Every boundary then uses `OutputCompatibility.ofStatementFree`, so a query to the output
oracles of the whole chain costs one query, however many stages it has. -/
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
def consFreeSeg {StmtIn : Type} {B : OracleBundle} (protocol : OracleProtocol) {StmtMid : Type}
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

end StageChain.Composed

/-- Stage `i` of `n` uniform stages: a protocol with a verifier from `StmtIn i.castSucc` and
`B i.castSucc` to `StmtIn i.succ` and `B i.succ` at every path, its challenge draws, and what the
verifier accepts. -/
structure StageChain.UniformStage {n : ℕ} (StmtIn : Fin (n + 1)
    → Type)
    (B : Fin (n + 1) → OracleBundle) (i : Fin n) where
  /-- The stage's protocol. -/
  protocol : OracleProtocol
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

/-- Transport `OracleVerifier.Accepts` through `OracleVerifier.comapInputs`. -/
def OracleVerifier.Accepts.comapInputs {protocol : OracleProtocol} {StmtIn StmtOut : Type}
    {In In' Out : OracleBundle}
    {V : OracleVerifier protocol StmtIn StmtOut In Out}
    (acc : V.Accepts) (r : OracleMap In' In) :
    (V.comapInputs r).Accepts where
  out stmt v data := acc.out stmt v (r.f data.1, data.2)
  outQ stmt v := simulateQ (r.par (OracleMap.id _)).impl (acc.outQ stmt v)
  simulateQ_outQ stmt v data :=
    (OracleMap.simulate_eq (r.par (OracleMap.id _)) data _).trans
      (acc.simulateQ_outQ stmt v (r.f data.1, data.2))
  accepted stmt v data t h := by
    rw [OracleVerifier.comapInputs_verifyWith] at h
    exact acc.accepted stmt v (r.f data.1, data.2) t h

end Interactive
