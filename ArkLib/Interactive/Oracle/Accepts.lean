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
(`OracleVerifier.OutputCompatibility`). An output map sees the input statement, the view
transcript and the input oracles, but not that intermediate statement. It must therefore
recompute it, and it can do so only by querying the input oracles. `OracleVerifier.Accepts V`
supplies such a recomputation for `V`: a query program `outQ` together with its value `out` on
given oracle data, and a proof that every statement the decision of `V` accepts is that value.

## Main definitions

* `OracleVerifier.Accepts V`: the accepted statement as a value `out` and as a query program
  `outQ`, with the equation stating that answering `outQ` from the data gives `out`, and the proof
  that every accepted statement is `out`.
* `OracleVerifier.Accepts.ofVerify`: transfer to a verifier with the same decision.
* `OracleVerifier.Accepts.ofStatement`: the certificate of a verifier whose accepted statement is
  a function of the input statement and the view, with a query program that makes no query.
* `OracleVerifier.Accepts.claim`: the accepted statement and the output data on a full
  transcript.
* `OracleVerifier.Accepts.lift`: transfer along `OracleVerifier.liftContext`.
* `OracleMap.bind`: run a query program, then the oracle map that its value selects.
* `OracleVerifier.OutputCompatibility.ofQueried`: an `OutputCompatibility` of two appended
  verifiers, built from a query program for the prefix's accepted statement. Its output map
  computes that statement with `OracleMap.bind` and continues with the suffix's output map.
* `OracleVerifier.OutputCompatibility.ofAccepts`: the case of `ofQueried` whose query program is
  the one of an acceptance certificate of the prefix.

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
open PFunctor FreeM Interaction.TwoParty.Lens OracleComp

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

/-- An `OutputCompatibility` of `V₁` and `V₂` from an intermediate statement that a query program
computes from the prefix's oracles. The composed output map runs the program `midQ`, with its
queries answered through `prefixRoute`, and applies the suffix's output map at the resulting
statement, with its queries answered through `suffixRoute`. The hypothesis `simulateQ_midQ` says
that `midQ`
computes `mid`, and `accepted` says that every statement the prefix decision accepts is `mid`.
`OutputCompatibility.ofStatement` is the case of a program without queries. -/
def OutputCompatibility.ofQueried {inputOracles : OracleBundle} {protocol₁ : OracleProtocol}
    {protocol₂ : Path protocol₁ → OracleProtocol} {StmtIn : Type} {StmtOut : Type}
    {U : Type} {middle : OracleBundle}
    {outputOracles : OracleBundle}
    (V₁ : OracleVerifier protocol₁ StmtIn StmtOut inputOracles middle)
    (V₂ : (path' : Path protocol₁) → OracleVerifier (protocol₂ path') StmtOut
      U middle outputOracles)
    (midQ : StmtIn → (v : ViewTranscript (protocol₁.append protocol₂)) →
      OracleComp (pathBundle inputOracles protocol₁
        (Generic.Transcript.split protocol₁ protocol₂ v).1.path).spec StmtOut)
    (mid : StmtIn → (v : ViewTranscript (protocol₁.append protocol₂)) →
      (pathBundle inputOracles protocol₁
        (Generic.Transcript.split protocol₁ protocol₂ v).1.path).Data → StmtOut)
    (simulateQ_midQ : ∀ stmt v data, simulateQ ((pathBundle inputOracles protocol₁
      (Generic.Transcript.split protocol₁ protocol₂ v).1.path).answer data)
      (midQ stmt v) = mid stmt v data)
    (accepted : ∀ stmt v data t,
      V₁.verifyWith stmt (Generic.Transcript.split protocol₁ protocol₂ v).1
        ((prefixRoute (inputOracles := inputOracles) v).f data) = some t →
      t = mid stmt v ((prefixRoute (inputOracles := inputOracles) v).f data)) :
    OutputCompatibility V₁ V₂ where
  outputMap stmt v :=
    OracleMap.bind (simulateQ (prefixRoute (inputOracles := inputOracles) v).impl (midQ stmt v))
      (fun data => mid stmt v ((prefixRoute (inputOracles := inputOracles) v).f data))
      (fun data => ((prefixRoute v).simulate_eq data _).trans (simulateQ_midQ _ _ _))
      fun m => ((V₂ (Generic.Transcript.split protocol₁ protocol₂ v).1.path).outputMap m
        (Generic.Transcript.split protocol₁ protocol₂ v).2).comp (suffixRoute V₁ stmt v)
  agrees stmt v data t h := by
    rw [accepted stmt v data t h]
    rfl

/-- **What a verifier accepts.** The accepted statement `out` as a function of the input
statement, the view transcript and the path data; the query program `outQ` that computes it
from the path bundle (`simulateQ_outQ`); and the fact that every statement the decision accepts
is `out`
(`accepted`). -/
structure Accepts {protocol : OracleProtocol} {StmtIn : Type} {StmtOut : Type} {B :
    OracleBundle}
    {outs : OracleBundle} (V : OracleVerifier protocol StmtIn StmtOut B
      outs) : Type where
  /-- The accepted statement. -/
  out : StmtIn → (v : ViewTranscript protocol) → (pathBundle B protocol v.path).Data → StmtOut
  /-- A query program that computes the accepted statement from the path bundle. -/
  outQ : StmtIn → (v : ViewTranscript protocol) → OracleComp (pathBundle B protocol v.path).spec
    StmtOut
  /-- Answering `outQ` from the path data gives `out`. -/
  simulateQ_outQ : ∀ stmt v data,
    simulateQ ((pathBundle B protocol v.path).answer data) (outQ stmt v) = out stmt v data
  /-- Every statement the decision accepts is `out`. -/
  accepted : ∀ stmt v data t,
    V.verifyWith stmt v data = some t → t = out stmt v data

namespace Accepts

variable {protocol : OracleProtocol} {StmtIn : Type} {StmtOut : Type} {B :
    OracleBundle}
  {outs : OracleBundle}

/-- Transfer `Accepts` to a verifier `V'` with the same decision as `V` (`verifyWith`). What a
verifier accepts depends only on its decision. For example, two appended verifiers that differ
only in their `OutputCompatibility` decide alike. -/
def ofVerify {V V' : OracleVerifier protocol StmtIn StmtOut B outs} (h : V'.verifyWith =
    V.verifyWith)
    (acc : Accepts V) : Accepts V' where
  out := acc.out
  outQ := acc.outQ
  simulateQ_outQ := acc.simulateQ_outQ
  accepted stmt v data t ht := acc.accepted stmt v data t (by rw [← h]; exact ht)

/-- **A certificate whose accepted statement makes no query.** If a function `out` of the input
statement and the view gives every statement the decision of `V` accepts, its query program is
`pure (out stmt v)`. A later output map that recomputes the accepted statement through
`OutputCompatibility.ofAccepts` then makes no query to the oracles of `V` for it. A stage that
accepts its input statement, for example, has `out stmt v = stmt`. -/
def ofStatement (V : OracleVerifier protocol StmtIn StmtOut B outs)
    (out : StmtIn → ViewTranscript protocol → StmtOut)
    (accepted : ∀ stmt v data t, V.verifyWith stmt v data = some t → t = out stmt v) :
    Accepts V where
  out stmt v _ := out stmt v
  outQ stmt v := pure (out stmt v)
  simulateQ_outQ _ _ _ := simulateQ_pure _ _
  accepted := accepted

/-- The output a verifier claims on a full transcript: the accepted statement `acc.out` on the
transcript's view and data, with the output oracle data. -/
def claim {V : OracleVerifier protocol StmtIn StmtOut B outs} (acc : Accepts V)
    (x : StmtIn × B.Data)
    (tr : OracleTranscript protocol) : Output StmtOut outs :=
  (acc.out x.1 (toView _ tr) (x.2, viewMessages _ tr), V.outputOn x.1 x.2 tr)

/-- Every statement the decision accepts on a full transcript is the claim's statement. -/
theorem eq_claim {V : OracleVerifier protocol StmtIn StmtOut B outs} (acc : Accepts V)
    (x : StmtIn × B.Data)
    (tr : OracleTranscript protocol) (t : StmtOut) (h : V.verifyOn x.1 x.2 tr = some t) :
    t = (acc.claim x tr).1 :=
  acc.accepted _ _ _ _ h

/-- What a lifted verifier accepts: the lens's lift of the statement that the inner verifier
accepts on the inner input data, which the lens's input map computes from the outer data. -/
def lift {Si : Type} {Ti : Type} {Bi : OracleBundle} {outsI : OracleBundle}
    {V : OracleVerifier protocol Si Ti Bi outsI} (accI : Accepts V)
    (lens : OracleStatementLens protocol StmtIn Si StmtOut Ti B Bi outs outsI) :
    Accepts (V.liftContext lens) where
  out stmt v data :=
    lens.stmt.lift stmt v.path (accI.out (lens.stmt.proj stmt) v
      ((lens.inputRoute stmt v.path).f data))
  outQ stmt v := lens.stmt.lift stmt v.path <$>
    simulateQ (lens.inputRoute stmt v.path).impl (accI.outQ (lens.stmt.proj stmt) v)
  simulateQ_outQ stmt v data := by
    rw [simulateQ_map, OracleMap.simulate_eq, accI.simulateQ_outQ]
    rfl
  accepted stmt v data t h := by
    rw [liftContext_verifyWith] at h
    obtain ⟨m, hm, rfl⟩ := Option.map_eq_some_iff.mp h
    rw [accI.accepted _ _ _ _ hm]

end Accepts

/-- **The `OutputCompatibility` given by what the prefix accepts.** For any prefix verifier `V₁`
with an acceptance certificate `acc`, and any suffix verifiers `V₂`, this is
`OutputCompatibility.ofQueried` with the intermediate statement computed by `acc`: the composed
output map runs `acc.outQ` on the prefix part of the view, and applies the suffix's output map at
the statement it returns. -/
def OutputCompatibility.ofAccepts {inputOracles : OracleBundle} {protocol₁ : OracleProtocol}
    {protocol₂ : Path protocol₁ → OracleProtocol} {StmtIn StmtOut U : Type}
    {middle outputOracles : OracleBundle}
    (V₁ : OracleVerifier protocol₁ StmtIn StmtOut inputOracles middle)
    (V₂ : (path' : Path protocol₁) → OracleVerifier (protocol₂ path') StmtOut
      U middle outputOracles)
    (acc : Accepts V₁) :
    OutputCompatibility V₁ V₂ :=
  OutputCompatibility.ofQueried V₁ V₂
    (fun stmt v => acc.outQ stmt (Generic.Transcript.split protocol₁ protocol₂ v).1)
    (fun stmt v => acc.out stmt (Generic.Transcript.split protocol₁ protocol₂ v).1)
    (fun _ _ _ => acc.simulateQ_outQ _ _ _) fun _ _ _ _ h => acc.accepted _ _ _ _ h

end OracleVerifier

end Interactive
