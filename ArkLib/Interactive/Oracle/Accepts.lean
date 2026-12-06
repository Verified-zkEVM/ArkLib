/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import ArkLib.Interactive.Oracle.LiftContext
public import ArkLib.Interactive.Oracle.Reassociation

/-!
# What an oracle verifier accepts

This file records the statement that an oracle verifier accepts, so that the output map of a
later verifier can compute it.

When two oracle verifiers are appended, the composed verifier needs one output map, and the
suffix's output map depends on the intermediate statement that the prefix accepted
(`OracleVerifier.OutputCompatibility`). An output map sees the input statement, the path, the
view and the input oracles, but not that intermediate statement. It must therefore recompute it,
and it can do so only by querying the input oracles. `OracleVerifier.Accepts V` supplies such a
recomputation for `V`: a query program `outQ` together with its value `out` on given oracle data,
and a proof that every statement the decision of `V` can accept is that value.

## Main definitions

* `OracleVerifier.Accepts V`: the accepted statement as a value `out` and as a query program
  `outQ`, with the equation stating that answering `outQ` from the data gives `out`, and the proof
  that every accepted statement is `out`.
* `OracleVerifier.Accepts.ofDecide`: transfer to a verifier with the same decision.
* `OracleVerifier.Accepts.claim`: the accepted statement and the output data on a full
  transcript.
* `OracleVerifier.Accepts.lift`: transfer along `OracleVerifier.liftContext`.
* `OracleMap.bind`: run a query program, then the oracle map that its value selects.
* `OracleVerifier.OutputCompatibility.ofQueried`: an `OutputCompatibility` of two appended
  verifiers, built from a query program for the prefix's accepted statement. Its output map
  computes that statement with `OracleMap.bind` and continues with the suffix's output map.

## Main statements

* `OracleVerifier.Accepts.eq_claim`: every statement the decision accepts is the statement of
  `claim`.
* `OracleMap.simulate_bind_route`: a program that runs two query programs, each through an oracle
  map, is answered by answering each from the data its map computes.

## Implementation notes

`Accepts` keeps the accepted statement in two forms. With the function `out`, the field
`accepted` names the accepted statement without running a program. The query program `outQ` is
what an output map can run. The equation `simulateQ_outQ` relates the two forms. The agreement
condition
of `OutputCompatibility.ofQueried` holds by rewriting with `accepted`.
-/

@[expose] public section

namespace Interactive
open Interaction
open PFunctor FreeM Interaction.TwoParty.Lens OracleComp Oracle

/-- Run a query program for a value, then continue with the oracle map that the value selects.
The data map uses `val`, the value of the program on the data. -/
def OracleMap.bind {In Out : OracleBundle} {α : Type}
    (prog : OracleComp In.spec α) (val : In.Data → α)
    (hval : ∀ x, simulateQ (In.answer x) prog = val x) (k : α → OracleMap In Out) :
    OracleMap In Out where
  f x := (k (val x)).f x
  impl := ⟨fun q => prog >>= fun a => (k a).impl q⟩
  law x q := by
    rw [simulateQ_bind, hval x]
    exact (k (val x)).law x q

/-- Consider a program that runs `P` with its queries answered by `r₁` and then `Q` with its
queries answered by `r₂`. Answering it from the data `x` gives the value of `Q` at the value of
`P`, where `P` is answered from `r₁.f x` and `Q` from `r₂.f x`. -/
theorem OracleMap.simulate_bind_route {In M₁ M₂ : OracleBundle} {α β : Type}
    (r₁ : OracleMap In M₁) (r₂ : OracleMap In M₂) (x : In.Data) (P : OracleComp M₁.spec α)
    (Q : α → OracleComp M₂.spec β) :
    simulateQ (In.answer x) (simulateQ r₁.impl P >>= fun a => simulateQ r₂.impl (Q a)) =
      simulateQ (M₂.answer (r₂.f x)) (Q (simulateQ (M₁.answer (r₁.f x)) P)) := by
  rw [simulateQ_bind, r₁.simulate_eq]
  exact r₂.simulate_eq x _

namespace OracleVerifier

variable {ι : Type} {ambient : OracleSpec.{0, 0} ι}

/-- An `OutputCompatibility` of `V₁` and `V₂` from an intermediate statement that a query program
computes from the prefix's oracles. The composed output map runs the program `midQ`, with its
queries answered through `prefixRoute`, and applies the suffix's output map at the resulting
statement, with its queries answered through `suffixRoute`. The hypothesis `simulateQ_midQ` says
that `midQ`
computes `mid`, and `accepted` says that every statement the prefix decision can accept is `mid`.
`OutputCompatibility.ofStatement` is the case of a program without queries. -/
def OutputCompatibility.ofQueried {inputOracles : OracleBundle} {protocol₁ : OracleProtocol}
    {protocol₂ : Path protocol₁ → OracleProtocol} {StmtIn : Type} {StmtOut : Path protocol₁ → Type}
    {U : (path' : Path protocol₁) → Path (protocol₂ path') → Type} {middle : Path protocol₁ →
      OracleBundle}
    {outputOracles : (path₁ : Path protocol₁) → Path (protocol₂ path₁) → OracleBundle}
    (V₁ : OracleVerifier ambient protocol₁ StmtIn StmtOut inputOracles middle)
    (V₂ : (path' : Path protocol₁) → OracleVerifier ambient (protocol₂ path') (StmtOut path')
      (U path') (middle path') (outputOracles path'))
    (midQ : StmtIn → (path' : Path (protocol₁.append protocol₂)) → View (protocol₁.append
      protocol₂) path' →
      OracleComp (pathBundle inputOracles protocol₁ (Path.split protocol₁ protocol₂ path').1).spec
        (StmtOut (Path.split protocol₁ protocol₂ path').1))
    (mid : StmtIn → (path' : Path (protocol₁.append protocol₂)) → View (protocol₁.append protocol₂)
      path' →
      (pathBundle inputOracles protocol₁ (Path.split protocol₁ protocol₂ path').1).Data → StmtOut
        (Path.split protocol₁ protocol₂ path').1)
    (simulateQ_midQ : ∀ stmt path' v data, simulateQ ((pathBundle inputOracles protocol₁
      (Path.split protocol₁ protocol₂
      path').1).answer data)
      (midQ stmt path' v) = mid stmt path' v data)
    (accepted : ∀ stmt path' v data t,
      some t ∈ support (V₁.decideWith stmt (Path.split protocol₁ protocol₂ path').1
        (View.split protocol₁ protocol₂ path' v).1
        ((prefixRoute (inputOracles := inputOracles) path').f data)) →
      t = mid stmt path' v ((prefixRoute (inputOracles := inputOracles) path').f data)) :
    OutputCompatibility V₁ V₂ where
  outputMap stmt path' v :=
    OracleMap.bind (simulateQ (prefixRoute (inputOracles := inputOracles) path').impl
      (midQ stmt path' v))
      (fun data => mid stmt path' v ((prefixRoute (inputOracles := inputOracles) path').f data))
      (fun data => ((prefixRoute path').simulate_eq data _).trans (simulateQ_midQ _ _ _ _))
      fun m => ((V₂ (Path.split protocol₁ protocol₂ path').1).outputMap m (Path.split protocol₁
        protocol₂ path').2
        (View.split protocol₁ protocol₂ path' v).2).comp (suffixRoute V₁ stmt path' v)
  agrees stmt path' v data t h := by
    rw [accepted stmt path' v data t h]
    rfl

/-- **What a verifier accepts.** The accepted statement `out` as a function of the input
statement, the shape path, the view and the path data; the query program `outQ` that computes it
from the path bundle (`simulateQ_outQ`); and the fact that every statement the decision can accept
is `out`
(`accepted`). -/
structure Accepts {protocol : OracleProtocol} {StmtIn : Type} {StmtOut : Path protocol → Type} {B :
    OracleBundle}
    {outs : Path protocol → OracleBundle} (V : OracleVerifier ambient protocol StmtIn StmtOut B
      outs) : Type where
  /-- The accepted statement. -/
  out : StmtIn → (path' : Path protocol) → View protocol path' → (pathBundle B protocol path').Data
    → StmtOut path'
  /-- A query program that computes the accepted statement from the path bundle. -/
  outQ : StmtIn → (path' : Path protocol) → View protocol path' → OracleComp (pathBundle B protocol
    path').spec (StmtOut path')
  /-- Answering `outQ` from the path data gives `out`. -/
  simulateQ_outQ : ∀ stmt path v data,
    simulateQ ((pathBundle B protocol path).answer data) (outQ stmt path v) = out stmt path v data
  /-- Every statement the decision can accept is `out`. -/
  accepted : ∀ stmt path v data t,
    some t ∈ support (V.decideWith stmt path v data) → t = out stmt path v data

namespace Accepts

variable {protocol : OracleProtocol} {StmtIn : Type} {StmtOut : Path protocol → Type} {B :
    OracleBundle}
  {outs : Path protocol → OracleBundle}

/-- Transfer `Accepts` to a verifier `V'` with the same decision as `V` (`decideWith`). What a
verifier accepts depends only on its decision. For example, two appended verifiers that differ
only in their `OutputCompatibility` decide alike. -/
def ofDecide {V V' : OracleVerifier ambient protocol StmtIn StmtOut B outs} (h : V'.decideWith =
    V.decideWith)
    (acc : Accepts V) : Accepts V' where
  out := acc.out
  outQ := acc.outQ
  simulateQ_outQ := acc.simulateQ_outQ
  accepted stmt path v data t ht := acc.accepted stmt path v data t (h ▸ ht)

/-- The output a verifier claims on a full transcript: the accepted statement `acc.out` on the
transcript's view and data, with the output oracle data. -/
def claim {V : OracleVerifier ambient protocol StmtIn StmtOut B outs} (acc : Accepts V)
    (x : StmtIn × B.Data)
    (tr : Generic.Transcript oracleRoles protocol) : Output StmtOut outs tr.path :=
  (acc.out x.1 tr.path (toView _ tr) (x.2, oracleMessages _ tr), V.outputOn x.1 x.2 tr)

/-- Every statement the decision can accept on a full transcript is the claim's statement. -/
theorem eq_claim {V : OracleVerifier ambient protocol StmtIn StmtOut B outs} (acc : Accepts V)
    (x : StmtIn × B.Data)
    (tr : Generic.Transcript oracleRoles protocol) (t : StmtOut tr.path) (h : some t ∈ support
      (V.decideOn x.1 x.2 tr)) :
    t = (acc.claim x tr).1 :=
  acc.accepted _ _ _ _ _ h

/-- What a lifted verifier accepts: the lens's lift of the statement that the inner verifier
accepts on the inner input data, which the lens's input map computes from the outer data. -/
def lift {Si : Type} {Ti : Path protocol → Type} {Bi : OracleBundle} {outsI : Path protocol →
    OracleBundle}
    {V : OracleVerifier ambient protocol Si Ti Bi outsI} (accI : Accepts V)
    (lens : OracleStatementLens protocol StmtIn Si StmtOut Ti B Bi outs outsI) :
    Accepts (V.liftContext lens) where
  out stmt path v data :=
    lens.stmt.lift stmt path (accI.out (lens.stmt.proj stmt) path v ((lens.inputRoute stmt path).f
      data))
  outQ stmt path v := lens.stmt.lift stmt path <$>
    simulateQ (lens.inputRoute stmt path).impl (accI.outQ (lens.stmt.proj stmt) path v)
  simulateQ_outQ stmt path v data := by
    rw [simulateQ_map, OracleMap.simulate_eq, accI.simulateQ_outQ]
    rfl
  accepted stmt path v data t h := by
    rw [liftContext_decideWith, _root_.support_map] at h
    obtain ⟨r, hr, h⟩ := h
    cases r with
    | none => simp at h
    | some m =>
      cases Option.some.inj h
      rw [accI.accepted _ _ _ _ _ hr]

end Accepts

end OracleVerifier

end Interactive
