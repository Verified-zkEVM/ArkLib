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

## Main statements

* `StageChain.Composed.iterate_zero`, `StageChain.Composed.iterate_succ`: unfolding `iterate`.
* `StageChain.Composed.ofFinThen_Out`, `StageChain.Composed.ofFinThen_outputs`: `n` uniform
  stages before a tail with a constant output type have that output type, at symbolic `n`.

## Implementation notes

Through `cons`, a query to the composite output oracles first runs the accepted-statement program
of every earlier stage, since each boundary recomputes its intermediate statement. `consFree`
uses `OutputCompatibility.ofStatementFree` instead, and a query then costs one query. Use it for
stages whose output maps ignore the statement.

`iterate` indexes statements and bundles by the `n + 1` boundaries, as
`StmtIn : Fin (n + 1) → Type`. Segment `i` turns a chain from boundary `i.succ` into a chain from
boundary `i.castSucc`, so the chain is built from the tail backwards, and a segment may itself be
several stages.

The output type of `ofFinThen n st tail` is not definitionally the tail's at symbolic `n`. A lens
that lifts such a chain casts along `ofFinThen_Out` and `ofFinThen_outputs`.
-/

@[expose] public section

namespace Interactive
open Interaction
open PFunctor FreeM Interaction.TwoParty.Lens OracleComp Oracle

variable {ι : Type} {ambient : OracleSpec.{0, 0} ι}

/-- A stage chain with its compatibility evidence and what its composed verifier accepts. -/
structure StageChain.Composed (ambient : OracleSpec.{0, 0} ι) (StmtIn : Type) (B : OracleBundle) :
    Type 1 where
  /-- The stages. -/
  chain : StageChain ambient StmtIn B
  /-- The compatibility evidence at every stage boundary. -/
  compatibility : chain.Compatibility
  /-- What the composed verifier accepts. -/
  accepts : OracleVerifier.Accepts (chain.verifier compatibility)

namespace StageChain.Composed

/-- The composed verifier of a composed chain. -/
abbrev verifier {StmtIn : Type} {B : OracleBundle} (c : StageChain.Composed ambient StmtIn B) :
    OracleVerifier ambient c.chain.protocol StmtIn c.chain.Out B c.chain.outputs :=
  c.chain.verifier c.compatibility

/-- The accepted statement of a composed chain, from the statement, view and path data. -/
abbrev out {StmtIn : Type} {B : OracleBundle} (c : StageChain.Composed ambient StmtIn B) :=
  c.accepts.out

/-- The empty chain. It accepts its input statement. -/
def nil {StmtIn : Type} (B : OracleBundle) : StageChain.Composed ambient StmtIn B where
  chain := .nil B
  compatibility := ⟨⟩
  accepts :=
    { out stmt _ _ _ := stmt
      outQ stmt _ _ := pure stmt
      simulateQ_outQ _ _ _ _ := rfl
      accepted stmt path v data t h := by
        erw [StageChain.decideWith_nil] at h
        exact Option.some.inj (eq_of_mem_support_pure _ h) }

/-- **A first stage, then a composed chain at each of its paths.** The first stage is a verifier
with what it accepts. The compatibility certificate is `OutputCompatibility.ofQueried`, so the
first stage's accepted statement may depend on query answers and the rest may read it in its
output maps. The whole chain accepts what the rest accepts from the first stage's accepted
statement, with the data routed by `prefixRoute` and `suffixRoute`. -/
def cons {StmtIn : Type} {B : OracleBundle} (protocol : OracleProtocol) {StmtOut : Path protocol →
    Type}
    {middle : Path protocol → OracleBundle} (V : OracleVerifier ambient protocol StmtIn StmtOut B
      middle)
    (draw : (c : ChallengeNode oracleRoles protocol) → OracleComp ambient (challengeSpec
      oracleRoles protocol c))
    (acc : OracleVerifier.Accepts V)
    (rest : (path' : Path protocol) → StageChain.Composed ambient (StmtOut path') (middle path')) :
    StageChain.Composed ambient StmtIn B where
  chain := .cons protocol V draw fun path' => (rest path').chain
  compatibility := ⟨fun path' => (rest path').compatibility,
    OracleVerifier.OutputCompatibility.ofQueried _ _
      (fun stmt path' v => acc.outQ stmt _ (View.split _ _ path' v).1)
      (fun stmt path' v => acc.out stmt _ (View.split _ _ path' v).1)
      (fun _ _ _ _ => acc.simulateQ_outQ _ _ _ _) fun _ _ _ _ _ h => acc.accepted _ _ _ _ _ h⟩
  accepts :=
    { out stmt path' v data :=
        (rest (Path.split protocol _ path').1).out
          (acc.out stmt _ (View.split _ _ path' v).1
            ((OracleVerifier.prefixRoute (protocol₂ := fun path' => (rest path').chain.protocol)
              path').f data))
          (Path.split protocol _ path').2 (View.split _ _ path' v).2
          ((OracleVerifier.suffixRoute (protocol₂ := fun path' => (rest path').chain.protocol)
            V stmt path' v).f
            data)
      outQ stmt path' v := do
        let m ← simulateQ
          (OracleVerifier.prefixRoute (protocol₂ := fun path' => (rest path').chain.protocol)
            path').impl
          (acc.outQ stmt _ (View.split _ _ path' v).1)
        simulateQ
          (OracleVerifier.suffixRoute (protocol₂ := fun path' => (rest path').chain.protocol)
            V stmt path' v).impl
          ((rest _).accepts.outQ m _ (View.split _ _ path' v).2)
      simulateQ_outQ stmt path' v data := (OracleMap.simulate_bind_route _ _ data _ _).trans (by
        rw [acc.simulateQ_outQ]
        exact (rest _).accepts.simulateQ_outQ _ _ _ _)
      accepted stmt path' v data t h := by
        erw [StageChain.verifier_cons, OracleVerifier.append_decideWith, mem_support_bind_iff] at h
        obtain ⟨r, hr, h⟩ := h
        cases r with
        | none => exact (Option.some_ne_none t (eq_of_mem_support_pure _ h)).elim
        | some m =>
          cases acc.accepted _ _ _ _ _ hr
          exact (rest _).accepts.accepted _ _ _ _ _ h }

/-- **Lifting.** A composed chain, treated as one stage and lifted through an oracle statement
lens with `OracleVerifier.liftContext`, then a composed chain at each path. The lifted stage
accepts the lens's lift of the inner accepted statement (`OracleVerifier.Accepts.lift`). -/
abbrev lift {StmtIn Si : Type} {Bo Bi : OracleBundle} (inner : StageChain.Composed ambient Si Bi)
    {OuterOut : Path inner.chain.protocol → Type}
    {outputsO : Path inner.chain.protocol → OracleBundle}
    (lens : OracleStatementLens inner.chain.protocol StmtIn Si OuterOut inner.chain.Out Bo Bi
      outputsO
      inner.chain.outputs)
    (rest : (path : Path inner.chain.protocol) →
      StageChain.Composed ambient (OuterOut path) (outputsO path)) :
    StageChain.Composed ambient StmtIn Bo :=
  .cons inner.chain.protocol (inner.verifier.liftContext lens) inner.chain.draw
    (inner.accepts.lift lens) rest

/-! ### Statement-free boundaries -/

/-- A composed chain whose composed output map does not read the input statement. -/
structure Free {StmtIn : Type} {B : OracleBundle} (c : StageChain.Composed ambient StmtIn B) where
  /-- The composed output map. -/
  map : (path : Path c.chain.protocol) → View c.chain.protocol path →
    OracleMap (pathBundle B c.chain.protocol path) (c.chain.outputs path)
  /-- The composed verifier's output map is `map` at every statement. -/
  eq : ∀ stmt, c.verifier.outputMap stmt = map

/-- The empty chain forwards its inputs whatever the statement. -/
def nil_free {StmtIn : Type} (B : OracleBundle) : (nil (ambient := ambient) (StmtIn := StmtIn)
    B).Free :=
  ⟨fun _ _ => OracleMap.fst _ _, fun _ => rfl⟩

/-- **A boundary with no queried statement.** `StageChain.Composed.cons` with the certificate
`OutputCompatibility.ofStatementFree` instead of `ofQueried`, for a first verifier whose output map
`map` does not read the statement and a rest that is `Free` at every path. The composite output map
is `appendOutputMap`, so a query to an output oracle makes one query, while `ofQueried` first runs
the first stage's accepted-statement program. The chain accepts what `cons` accepts, since the two
composites decide alike. -/
def consFree {StmtIn : Type} {B : OracleBundle} (protocol : OracleProtocol) {StmtOut : Path
    protocol → Type}
    {middle : Path protocol → OracleBundle} (V : OracleVerifier ambient protocol StmtIn StmtOut B
      middle)
    (draw : (c : ChallengeNode oracleRoles protocol) → OracleComp ambient (challengeSpec
      oracleRoles protocol c))
    (acc : OracleVerifier.Accepts V)
    (map : (path : Path protocol) → View protocol path → OracleMap (pathBundle B protocol path)
      (middle path))
    (hmap : ∀ stmt, V.outputMap stmt = map)
    (rest : (path : Path protocol) → StageChain.Composed ambient (StmtOut path) (middle path))
    (free : ∀ path, (rest path).Free) :
    StageChain.Composed ambient StmtIn B where
  chain := .cons protocol V draw fun path => (rest path).chain
  compatibility := ⟨fun path => (rest path).compatibility,
    OracleVerifier.OutputCompatibility.ofStatementFree V _ map hmap (fun path => (free path).map)
      fun path => (free path).eq⟩
  accepts := OracleVerifier.Accepts.ofDecide (V := (cons protocol V draw acc rest).verifier) rfl
    (cons protocol V draw acc rest).accepts

/-- A `consFree` chain is itself `Free`, so `consFree` composes. -/
def consFree_free {StmtIn : Type} {B : OracleBundle} (protocol : OracleProtocol) {StmtOut : Path
    protocol → Type}
    {middle : Path protocol → OracleBundle} (V : OracleVerifier ambient protocol StmtIn StmtOut B
      middle)
    (draw : (c : ChallengeNode oracleRoles protocol) → OracleComp ambient (challengeSpec
      oracleRoles protocol c))
    (acc : OracleVerifier.Accepts V)
    (map : (path : Path protocol) → View protocol path → OracleMap (pathBundle B protocol path)
      (middle path))
    (hmap : ∀ stmt, V.outputMap stmt = map)
    (rest : (path : Path protocol) → StageChain.Composed ambient (StmtOut path) (middle path))
    (free : ∀ path, (rest path).Free) :
    (consFree protocol V draw acc map hmap rest free).Free :=
  ⟨OracleVerifier.appendOutputMap (protocol₂ := fun path => (rest path).chain.protocol) map
    fun path => (free path).map, fun _ => rfl⟩

/-! ### Iteration -/

/-- `n` chain segments, then the chain `tail`. Segment `i` turns a chain from boundary `i.succ`
into a chain from boundary `i.castSucc`, so a segment can itself be a chain of stages. -/
def iterate : (n : ℕ) → {StmtIn : Fin (n + 1) → Type} → {B : Fin (n + 1) → OracleBundle} →
    ((i : Fin n) → StageChain.Composed ambient (StmtIn i.succ) (B i.succ) →
      StageChain.Composed ambient (StmtIn i.castSucc) (B i.castSucc)) →
    StageChain.Composed ambient (StmtIn (Fin.last n)) (B (Fin.last n)) →
      StageChain.Composed ambient (StmtIn 0) (B 0)
  | 0, _, _, _, tail => tail
  | n + 1, StmtIn, B, seg, tail =>
    seg 0 (iterate n (StmtIn := StmtIn ∘ Fin.succ) (B := B ∘ Fin.succ) (fun i => seg i.succ) tail)

/-- Zero segments followed by `tail` is `tail`. -/
@[simp] theorem iterate_zero {StmtIn : Fin 1 → Type} {B : Fin 1 → OracleBundle}
    (seg : (i : Fin 0) → StageChain.Composed ambient (StmtIn i.succ) (B i.succ) →
      StageChain.Composed ambient (StmtIn i.castSucc) (B i.castSucc))
    (tail : StageChain.Composed ambient (StmtIn (Fin.last 0)) (B (Fin.last 0))) :
    iterate 0 seg tail = tail := rfl

/-- `n + 1` segments followed by `tail` is segment `0` applied to the remaining `n` segments,
reindexed by `Fin.succ`, followed by `tail`. -/
theorem iterate_succ (n : ℕ) {StmtIn : Fin (n + 2) → Type} {B : Fin (n + 2) → OracleBundle}
    (seg : (i : Fin (n + 1)) → StageChain.Composed ambient (StmtIn i.succ) (B i.succ) →
      StageChain.Composed ambient (StmtIn i.castSucc) (B i.castSucc))
    (tail : StageChain.Composed ambient (StmtIn (Fin.last (n + 1))) (B (Fin.last (n + 1)))) :
    iterate (n + 1) seg tail =
      seg 0 (iterate n (StmtIn := StmtIn ∘ Fin.succ) (B := B ∘ Fin.succ) (fun i => seg i.succ)
        tail) :=
  rfl

end StageChain.Composed

/-- Stage `i` of `n` uniform stages: a protocol with a verifier from `StmtIn i.castSucc` and
`B i.castSucc` to `StmtIn i.succ` and `B i.succ` at every path, its challenge draws, and what the
verifier accepts. -/
structure StageChain.UniformStage {n : ℕ} (ambient : OracleSpec.{0, 0} ι) (StmtIn : Fin (n + 1)
    → Type)
    (B : Fin (n + 1) → OracleBundle) (i : Fin n) where
  /-- The stage's protocol. -/
  protocol : OracleProtocol
  /-- The stage's verifier. -/
  verifier : OracleVerifier ambient protocol (StmtIn i.castSucc) (fun _ => StmtIn i.succ)
    (B i.castSucc)
    (fun _ => B i.succ)
  /-- The stage's challenge draws. -/
  draw : (c : ChallengeNode oracleRoles protocol) →
    OracleComp ambient (challengeSpec oracleRoles protocol c)
  /-- What the stage's verifier accepts. -/
  accepts : OracleVerifier.Accepts verifier

namespace StageChain.UniformStage

/-- A uniform stage as a chain segment: the stage, then `tail` at every path. -/
abbrev seg {n : ℕ} {StmtIn : Fin (n + 1) → Type} {B : Fin (n + 1) → OracleBundle} {i : Fin n}
    (st : StageChain.UniformStage ambient StmtIn B i)
    (tail : StageChain.Composed ambient (StmtIn i.succ) (B i.succ)) :
    StageChain.Composed ambient (StmtIn i.castSucc) (B i.castSucc) :=
  .cons st.protocol st.verifier st.draw st.accepts fun _ => tail

/-- A uniform stage at index `i.succ`, seen at index `i` of the shifted families. -/
abbrev shift {n : ℕ} {StmtIn : Fin (n + 2) → Type} {B : Fin (n + 2) → OracleBundle} {i : Fin n}
    (st : StageChain.UniformStage ambient StmtIn B i.succ) :
    StageChain.UniformStage ambient (StmtIn ∘ Fin.succ) (B ∘ Fin.succ) i :=
  ⟨st.protocol, st.verifier, st.draw, st.accepts⟩

end StageChain.UniformStage

namespace StageChain.Composed

/-- `n` uniform stages, then the chain `tail`. -/
abbrev ofFinThen (n : ℕ) {StmtIn : Fin (n + 1) → Type} {B : Fin (n + 1) → OracleBundle}
    (st : (i : Fin n) → StageChain.UniformStage ambient StmtIn B i)
    (tail : StageChain.Composed ambient (StmtIn (Fin.last n)) (B (Fin.last n))) :
    StageChain.Composed ambient (StmtIn 0) (B 0) :=
  iterate n (fun i => (st i).seg) tail

/-- Zero uniform stages followed by `tail` is `tail`. -/
theorem ofFinThen_zero {StmtIn : Fin 1 → Type} {B : Fin 1 → OracleBundle}
    (st : (i : Fin 0) → StageChain.UniformStage ambient StmtIn B i)
    (tail : StageChain.Composed ambient (StmtIn (Fin.last 0)) (B (Fin.last 0))) :
    ofFinThen 0 st tail = tail := rfl

/-- `n + 1` uniform stages followed by `tail` is stage `0` as a segment, followed by the
remaining `n` stages, shifted to the families reindexed by `Fin.succ`, and then `tail`. -/
theorem ofFinThen_succ (n : ℕ) {StmtIn : Fin (n + 2) → Type} {B : Fin (n + 2) → OracleBundle}
    (st : (i : Fin (n + 1)) → StageChain.UniformStage ambient StmtIn B i)
    (tail : StageChain.Composed ambient (StmtIn (Fin.last (n + 1))) (B (Fin.last (n + 1)))) :
    ofFinThen (n + 1) st tail = (st 0).seg (ofFinThen n (fun i => (st i.succ).shift) tail) :=
  rfl

/-- **Output type of `ofFinThen`.** When the tail's output statement type is `StmtIn (Fin.last n)`
at every path, so is the output statement type of `n` uniform stages followed by the tail, at
symbolic `n`. -/
theorem ofFinThen_Out : (n : ℕ) → {StmtIn : Fin (n + 1) → Type} →
    {B : Fin (n + 1) → OracleBundle} → (st : (i : Fin n) → StageChain.UniformStage ambient StmtIn B
      i) →
    (tail : StageChain.Composed ambient (StmtIn (Fin.last n)) (B (Fin.last n))) →
    (∀ path', tail.chain.Out path' = StmtIn (Fin.last n)) →
    ∀ path', (ofFinThen n st tail).chain.Out path' = StmtIn (Fin.last n)
  | 0, _, _, _, _, htail, path' => htail path'
  | n + 1, StmtIn, B, st, tail, htail, path' =>
    ofFinThen_Out n (StmtIn := StmtIn ∘ Fin.succ) (B := B ∘ Fin.succ) (fun i => (st i.succ).shift)
      tail
      htail (Path.split _ _ path').2

/-- **Output bundle of `ofFinThen`.** When the tail's output oracle bundle is `B (Fin.last n)` at
every path, so is the output bundle of `n` uniform stages followed by the tail, at symbolic `n`. -/
theorem ofFinThen_outputs : (n : ℕ) → {StmtIn : Fin (n + 1) → Type} →
    {B : Fin (n + 1) → OracleBundle} → (st : (i : Fin n) → StageChain.UniformStage ambient StmtIn B
      i) →
    (tail : StageChain.Composed ambient (StmtIn (Fin.last n)) (B (Fin.last n))) →
    (∀ path, tail.chain.outputs path = B (Fin.last n)) →
    ∀ path, (ofFinThen n st tail).chain.outputs path = B (Fin.last n)
  | 0, _, _, _, _, htail, path => htail path
  | n + 1, StmtIn, B, st, tail, htail, path =>
    ofFinThen_outputs n (StmtIn := StmtIn ∘ Fin.succ) (B := B ∘ Fin.succ) (fun i =>
      (st i.succ).shift) tail
      htail (Path.split _ _ path).2

end StageChain.Composed

end Interactive
